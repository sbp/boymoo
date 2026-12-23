import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdirSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { performance } from 'node:perf_hooks';
import { fixtures } from './test-modules.mjs';

const steps = 1_000_000;
const timeout = 10_000;
const stopKinds = ['exit', 'malformed', 'invalid', 'unsupported', 'link', 'trap', 'fuel', 'frame'];

// Runs one module with Node's WASI host and reports its stop on descriptor 3.
async function nodeWorker(file) {
  const bytes = readFileSync(file);
  const valid = WebAssembly.validate(bytes);
  let module;
  try {
    module = new WebAssembly.Module(bytes);
  } catch (error) {
    if (!(error instanceof WebAssembly.CompileError)) throw error;
    assert.equal(valid, false, 'WebAssembly.validate accepted a module rejected by compilation');
    writeFileSync(3, JSON.stringify({ kind: 'compile-error' }));
    return;
  }
  assert.equal(valid, true, 'WebAssembly.validate rejected a module accepted by compilation');

  const { WASI } = await import('node:wasi');
  const wasi = new WASI({ version: 'preview1', returnOnExit: true });
  let stop;
  try {
    const instance = new WebAssembly.Instance(module, wasi.getImportObject());
    stop = { kind: 'exit', code: wasi.start(instance) >>> 0 };
  } catch (error) {
    if (error instanceof WebAssembly.RuntimeError) stop = { kind: 'trap' };
    else if (error instanceof WebAssembly.LinkError) stop = { kind: 'link' };
    else throw error;
  }
  writeFileSync(3, JSON.stringify(stop));
}

// Runs a bounded child process and keeps the guest byte streams separate.
function child(command, args, input, stdio = 'pipe', timeLimit = timeout) {
  const run = spawnSync(command, args, { input, stdio, timeout: timeLimit, maxBuffer: 8 * 1024 * 1024 });
  if (run.error) throw run.error;
  assert.equal(run.signal, null, `${command} received ${run.signal}`);
  return run;
}

// Observes Node's stop and the guest's standard output and standard error.
function nodeBehaviour(file, input, scratch, limitFileSize = false, timeLimit = timeout) {
  const stdin = join(scratch, 'stdin');
  const stdout = join(scratch, 'stdout');
  const stderr = join(scratch, 'stderr');
  writeFileSync(stdin, input);

  const descriptors = [];
  let run;
  try {
    descriptors.push(openSync(stdin, 'r'));
    descriptors.push(openSync(stdout, 'w'));
    descriptors.push(openSync(stderr, 'w'));
    const args = ['--no-warnings', process.argv[1], '--worker', file];
    const stdio = [...descriptors, 'pipe'];
    run = limitFileSize
      ? child('sh', ['-c', 'ulimit -f 64\nexec "$@"', 'wasi-output', process.execPath, ...args],
        undefined, stdio, timeLimit)
      : child(process.execPath, args, undefined, stdio, timeLimit);
  } finally {
    descriptors.forEach(closeSync);
  }
  const errors = readFileSync(stderr);
  assert.equal(run.status, 0, errors.toString());
  return { stop: JSON.parse(run.output[3]), stdout: readFileSync(stdout), stderr: errors };
}

// Sends a framed request to the compiled theory and returns its response bytes.
function simulatorReply(simulator, file, input, budget, timeLimit = timeout) {
  const header = Buffer.alloc(12);
  header.writeUInt32LE(file.length, 0);
  header.writeUInt32LE(input.length, 4);
  header.writeUInt32LE(budget, 8);
  const run = child(simulator, [], Buffer.concat([header, file, input]), 'pipe', timeLimit);
  assert.equal(run.status, 0, run.stderr.toString());
  assert.equal(run.stderr.length, 0, run.stderr.toString());
  return run.stdout;
}

// Decodes the ordinary response, including outputs from a non-exit stop.
function modelObservation(frame) {
  assert.ok(frame.length >= 13, 'truncated simulator response');
  const kind = stopKinds[frame[0]];
  assert.ok(kind && kind !== 'frame', 'simulator rejected the request frame');
  const code = frame.readUInt32LE(1);
  const stdoutLength = frame.readUInt32LE(5);
  const stderrLength = frame.readUInt32LE(9);
  const split = 13 + stdoutLength;
  assert.equal(frame.length, split + stderrLength, 'inconsistent simulator response lengths');
  return {
    stop: kind === 'exit' ? { kind, code } : { kind },
    stdout: frame.subarray(13, split),
    stderr: frame.subarray(split),
  };
}

function modelBehaviour(simulator, file, input, budget = steps) {
  return modelObservation(simulatorReply(simulator, file, input, budget));
}

// Compares each module with its expected observation and optionally the theory.
function compareModules(scratch, simulator) {
  const path = join(scratch, 'fixture.wasm');
  const tests = fixtures().filter((test) => !test.nodePlatform || test.nodePlatform === process.platform);
  for (const test of tests) {
    const input = Buffer.from(test.input ?? []);
    writeFileSync(path, test.file);
    const reference = nodeBehaviour(path, input, scratch, test.limitNodeFileSize);
    assert.deepEqual(reference, {
      stop: test.stop, stdout: Buffer.from(test.stdout ?? []), stderr: Buffer.from(test.stderr ?? []),
    }, `${test.label} in Node`);
    if (simulator) {
      assert.deepEqual(modelBehaviour(simulator, test.file, input, test.modelSteps), {
        stop: test.modelStop ?? reference.stop,
        stdout: test.modelStdout ? Buffer.from(test.modelStdout) : reference.stdout,
        stderr: reference.stderr,
      }, test.label);
    }
  }
  console.log(`${tests.length} module checks passed`);
}

// Compares the WebAssembly seed with the native Alpha seed on short programs.
function compareSeeds(wasm, macos, scratch, simulator) {
  const file = readFileSync(wasm);
  const programs = [
    ['literal output', '65 .\n0 .\n255 .\n', []],
    ['input bytes', 'pos = ()\nseek = ()\npos + 1\n+ pos " 0 ? seek\npos + 1\n' +
      '+ pos " .\n+ pos + 1 " .\n+ pos + 2 " .\n', [255, 0, 65]],
    ['invalid command', '65 .\n7 !\n', []],
  ];
  for (const [label, source, bytes] of programs) {
    const input = Buffer.concat([Buffer.from(source + '\0'), Buffer.from(bytes)]);
    const native = child(macos, [], input);
    const reference = nodeBehaviour(wasm, input, scratch);
    assert.deepEqual(reference, {
      stop: { kind: 'exit', code: native.status }, stdout: native.stdout, stderr: native.stderr,
    }, `Alpha seed ${label} in Node`);
    if (simulator) {
      assert.deepEqual(modelBehaviour(simulator, file, input), reference, `Alpha seed ${label} in the theory`);
    }
  }
  console.log(`${programs.length} Alpha seed checks passed`);
}

// Runs an Alpha program followed by the zero delimiter and its input.
function runAlpha(macos, source, input, timeLimit = timeout) {
  const run = child(macos, [], Buffer.concat([source, Buffer.from([0]), input]), 'pipe', timeLimit);
  assert.equal(run.status, 0, run.stderr.toString());
  return run.stdout;
}

// Translates a small Gamma program through the bootstrap's WebAssembly writer.
function compareWriter(betaTranslator, gammaWriter, macos, scratch, simulator) {
  const translator = runAlpha(macos, readFileSync(betaTranslator), readFileSync(gammaWriter));
  const source = 'wasm\nproc main unused\n  get value\n  put value\n  err 90\n  stop 17\nend\n';
  const path = join(scratch, 'writer.wasm');
  const file = runAlpha(macos, translator, Buffer.from(source));
  const input = Buffer.from([255]);
  writeFileSync(path, file);
  const reference = nodeBehaviour(path, input, scratch);
  assert.deepEqual(reference, {
    stop: { kind: 'exit', code: 17 }, stdout: Buffer.from([255]), stderr: Buffer.from([90]),
  }, 'bootstrap writer in Node');
  if (simulator) assert.deepEqual(modelBehaviour(simulator, file, input), reference, 'bootstrap writer in the theory');
  console.log('Bootstrap writer check passed');
}

// Supplies a Core program and its expected input and output observations.
function coreCase(bootstrap, label) {
  const result = (input, stdout, code = 0, stderr = Buffer.alloc(0)) =>
    ({ input, expected: { stop: { kind: 'exit', code }, stdout, stderr } });
  if (label === 'identity') {
    const identity = Buffer.from('(defun ACL2::F (ACL2::X) ACL2::X)\n(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::F))\n');
    const payload = Buffer.from([0, 255, 65, 10]);
    return result(Buffer.concat([identity, payload]), payload);
  }
  if (label === 'reader-error') {
    return result(Buffer.from('#Z\n'), Buffer.alloc(0), 2,
      Buffer.from('core: the input is not program text that core reads\n'));
  }
  const fixtures = { small: 'small.expected', natives: 'natives.out', sha256: 'sha256.out' };
  assert.ok(Object.hasOwn(fixtures, label), `Unknown Core fixture ${label}`);
  const directory = join(bootstrap, 'test', 'cases');
  return result(readFileSync(join(directory, `${label}.input`)), readFileSync(join(directory, fixtures[label])));
}

// Builds core.wasm and compares selected Core programs within one wall-clock budget.
function compareCore(bootstrap, simulator, labels) {
  const deadline = performance.now() + 295_000;
  const budget = Number(process.env.WASM_CORE_STEPS ?? 0xffffffff);
  assert.ok(Number.isInteger(budget) && budget >= 0 && budget <= 0xffffffff,
    'WASM_CORE_STEPS must be an unsigned 32-bit instruction budget');
  const remainingTime = () => {
    const remaining = Math.floor(deadline - performance.now());
    assert.ok(remaining > 0, 'Core check reached its wall-clock budget');
    return remaining;
  };
  const elapsed = (start) => ((performance.now() - start) / 1000).toFixed(3);
  const macos = join(bootstrap, 'alpha.macos');
  mkdirSync('build/isa/wasm', { recursive: true });
  const directory = mkdtempSync('build/isa/wasm/core-');

  let start = performance.now();
  const translator = runAlpha(macos, readFileSync(join(bootstrap, 'beta-to-alpha.alpha')),
    readFileSync(join(bootstrap, 'gamma-to-native.beta')), remainingTime());
  writeFileSync(join(directory, 'gamma-to-native.alpha'), translator);
  console.log(`Beta translation produced ${translator.length} bytes in ${elapsed(start)} s`);
  start = performance.now();
  const file = runAlpha(macos, translator, Buffer.concat([
    Buffer.from('wasm\n'), readFileSync(join(bootstrap, 'core.gamma')),
  ]), remainingTime());
  const path = join(directory, 'core.wasm');
  writeFileSync(path, file);
  console.log(`Gamma compilation produced ${file.length} bytes in ${elapsed(start)} s at ${path}`);

  for (const label of labels) {
    const { input, expected } = coreCase(bootstrap, label);
    start = performance.now();
    const reference = nodeBehaviour(path, input, directory, false, remainingTime());
    const nodeTime = elapsed(start);
    assert.deepEqual(reference, expected, `${label} in Node`);
    start = performance.now();
    let response;
    try {
      response = simulatorReply(simulator, file, input, budget, remainingTime());
    } catch (error) {
      if (error.code !== 'ETIMEDOUT') throw error;
      console.error(`${label} matched its expected output in Node in ${nodeTime} s. ` +
        `The simulator reached the wall limit after ${elapsed(start)} s.`);
      process.exitCode = 1;
      return;
    }
    const comparedTime = elapsed(start);
    assert.ok(response.length >= 17, 'truncated counted simulator response');
    const used = response.readUInt32LE(0);
    const observation = modelObservation(response.subarray(4));
    const exit = observation.stop.kind === 'exit' ? `exit ${observation.stop.code}` : observation.stop.kind;
    console.log(`${label} used ${used} instructions, Node ${nodeTime} s, model ${comparedTime} s, ` +
      `${exit}, ${observation.stdout.length} stdout bytes and ${observation.stderr.length} stderr bytes`);
    assert.deepEqual(observation.stop, reference.stop, `${label} stop`);
    assert.deepEqual(observation, reference, label);
  }
}

// Selects reference-only or differential execution and optional seed checks.
function main(args) {
  let referenceOnly = false;
  let simulator;
  let seeds;
  let writer;
  for (let index = 0; index < args.length; index++) {
    const option = args[index];
    if (option === '--reference-only') referenceOnly = true;
    else if (option === '--simulator' && args[index + 1]) simulator = args[++index];
    else if (option === '--seeds' && args[index + 1] && args[index + 2]) {
      seeds = [args[++index], args[++index]];
    } else if (option === '--writer' && args[index + 1] && args[index + 2]) {
      writer = [args[++index], args[++index]];
    } else {
      throw new Error(`Unknown or incomplete option ${option}`);
    }
  }
  assert.notEqual(referenceOnly, Boolean(simulator),
    'Usage: node isa/wasm/differential.mjs (--reference-only | --simulator FILE) ' +
    '[--seeds WASM MACOS [--writer BETA GAMMA]]');
  assert.ok(!writer || seeds, '--writer uses the macOS seed from --seeds');

  mkdirSync('build/isa/wasm', { recursive: true });
  const scratch = mkdtempSync('build/isa/wasm/node-');
  try {
    compareModules(scratch, simulator);
    if (seeds) compareSeeds(...seeds, scratch, simulator);
    if (writer) compareWriter(...writer, seeds[1], scratch, simulator);
  } finally {
    rmSync(scratch, { recursive: true });
  }
}

if (process.argv[2] === '--worker') {
  await nodeWorker(process.argv[3]);
} else if (process.argv[2] === '--core') {
  const [bootstrap, simulator, ...labels] = process.argv.slice(3);
  assert.ok(bootstrap && simulator && labels.length,
    'Usage: node isa/wasm/differential.mjs --core BOOTSTRAP COUNTED_SIMULATOR CASE ...');
  compareCore(bootstrap, simulator, labels);
} else main(process.argv.slice(2));
