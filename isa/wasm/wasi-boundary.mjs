import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdirSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { WASI } from 'node:wasi';
import { body, constant, i32, name, section, type, uleb, vector, wasm } from './module-test-binary.mjs';

const page = 65536;
const timeout = 8000;
const abiName = 'wasi_snapshot_preview1';

// Builds a reactor that passes the signed JavaScript i32 representation through Wasm.
function ioModule(pages) {
  const signature = type([i32, i32, i32, i32], [i32]);
  const imports = ['fd_read', 'fd_write'].map((item) => [...name(abiName), ...name(item), 0, 0]);
  const exports = [[...name('memory'), 2, 0], [...name('read'), 0, 2], [...name('write'), 0, 3]];
  const code = [0, 1].map((index) => body([0x20, 0, 0x20, 1, 0x20, 2, 0x20, 3, 0x10, index]));
  return new WebAssembly.Module(wasm([
    section(1, vector([signature])), section(2, vector(imports)), section(3, vector([0, 0])),
    section(5, vector([[0, ...uleb(pages)]])), section(7, vector(exports)), section(10, vector(code)),
  ]));
}

// This observes errno, the result word, one buffer byte and the output stream.
function probeIO(module, directory, operation, {
  fd = operation === 'read' ? 0 : 1,
  table = 0, vectors = [[32, 1]], count = vectors.length, result = 16,
  spot = 32, deny = false,
} = {}) {
  const input = join(directory, 'input');
  const output = join(directory, 'output');
  const errors = join(directory, 'errors');
  writeFileSync(input, 'Z');
  const descriptors = [];
  try {
    descriptors.push(openSync(input, 'r'));
    descriptors.push(openSync(output, 'w'));
    descriptors.push(openSync(errors, 'w'));
    const wasi = new WASI({ version: 'preview1', returnOnExit: true,
      stdin: descriptors[0], stdout: descriptors[1], stderr: descriptors[2] });
    const imports = wasi.getImportObject();
    const instance = new WebAssembly.Instance(module, imports);
    wasi.initialize(instance);
    const memory = new DataView(instance.exports.memory.buffer);
    if (table + vectors.length * 8 <= memory.byteLength) {
      for (const [index, [start, length]] of vectors.entries()) {
        memory.setUint32(table + index * 8, start, true);
        memory.setUint32(table + index * 8 + 4, length, true);
      }
    }
    const resultInBounds = result + 4 <= memory.byteLength;
    if (resultInBounds) memory.setUint32(result, 123, true);
    memory.setUint8(spot, 65);
    if (deny) assert.equal(imports[abiName].fd_fdstat_set_rights(fd, 0n, 0n), 0);

    const errno = instance.exports[operation](fd, table, count, result);
    return {
      errno, result: resultInBounds ? memory.getUint32(result, true) : null,
      byte: memory.getUint8(spot), output: readFileSync(output).toString('hex'),
    };
  } finally {
    descriptors.forEach(closeSync);
  }
}

// Checks both I/O imports with read-only stdin and write-only stdout and stderr.
function ordinaryCases(directory) {
  const module = ioModule(1);
  const cases = [
    ['valid', {}, 0, 1],
    ['unopened descriptor', { fd: 3 }, 8],
    ['highest positive descriptor', { fd: 0x7fffffff }, 8],
    ['descriptor with the high bit set', { fd: 0xffffffff }, 28],
    ['opposite open mode', (operation) => ({ fd: operation === 'read' ? 1 : 0 }), 8],
    ['removed I/O capability', { deny: true }, 76],
    ['unopened descriptor with zero vectors', { fd: 3, count: 0 }, 8],
    ['opposite open mode with zero vectors', (operation) => ({ fd: operation === 'read' ? 1 : 0, count: 0 }), 0, 0],
    ['removed I/O capability with zero vectors', { deny: true, count: 0 }, 76],
    ['invalid vector table', { table: page - 6 }, 61],
    ['invalid result word', { result: page - 3 }, 61, null],
    ['invalid buffer address', { vectors: [[page, 1]] }, 61],
    ['buffer extending beyond memory', { vectors: [[page - 1, 2]] }, 61],
    ['invalid table extent', { count: page / 8 + 1 }, 61],
    ['count argument with the high bit set', { count: 0x80000000 }, 28],
    ['last result word', { result: page - 4 }, 0, 1],
    ['empty table within memory', { table: page - 1, count: 0 }, 0, 0],
    ['empty table at end of memory', { table: page, count: 0 }, 61],
    ['empty buffer at end of memory', { vectors: [[page, 0]] }, 61],
    ['unaligned table and result', { table: 1, result: 17 }, 0, 1],
    ['unopened descriptor and invalid result', { fd: 3, result: page - 3 }, 61, null],
    ['table argument with the high bit set', { table: 0x80000000 }, 28],
    ['result argument with the high bit set', { result: 0xffffffff }, 28, null],
  ];
  for (const [label, options, errno, result = 123] of cases) {
    for (const operation of ['read', 'write']) {
      const observed = probeIO(module, directory, operation,
        typeof options === 'function' ? options(operation) : options);
      assert.deepEqual(observed, {
        errno, result, byte: result === 1 && operation === 'read' ? 90 : 65,
        output: result === 1 && operation === 'write' ? '41' : '',
      }, `${operation} with ${label}`);
    }
    console.log(`${label}: ${errno} for read and write`);
  }
}

// Checks unsigned guest addresses and isolates native aggregate limits.
function largeMemoryCases(directory) {
  const module = ioModule(63521);
  const upper = 0x80000000;
  for (const operation of ['read', 'write']) {
    const rejected = { errno: 28, result: 123, byte: 65, output: '' };
    assert.deepEqual(probeIO(module, directory, operation, { table: upper }), rejected);
    assert.deepEqual(probeIO(module, directory, operation, { result: upper }), rejected);
    assert.deepEqual(probeIO(module, directory, operation, { vectors: [[upper, 1]], spot: upper }), {
      errno: 0, result: 1, byte: operation === 'read' ? 90 : 65,
      output: operation === 'write' ? '41' : '',
    });
  }
  console.log('Both calls reject in-bounds high-bit table and result arguments and accept high-bit buffer fields');

  for (const sizes of [[0x40000000, 0x40000000], [0x60000000, 0x60000000, 0x60000000]]) {
    const capacity = sizes.reduce((sum, size) => sum + size, 0);
    const vectors = sizes.map((size) => [1024, size]);
    for (const operation of ['read', 'write']) {
      const observed = probeIO(module, directory, operation, { vectors, spot: 1024, result: 32 });
      if (process.platform === 'darwin') {
        assert.deepEqual(observed, { errno: 28, result: 123, byte: 65, output: '' });
      }
      console.log(`${operation} capacity ${capacity}: ${observed.errno}`);
    }
  }
}

// Builds a command that traps if proc_exit returns to the next instruction.
function exitModule(code, { coreStart = false, memory = true } = {}) {
  const exports = [[...name('_start'), 0, 1]];
  if (memory) exports.push([...name('memory'), 2, 0]);
  return wasm([
    section(1, vector([type([i32]), type()])),
    section(2, vector([[...name(abiName), ...name('proc_exit'), 0, 0]])), section(3, vector([1])),
    memory ? section(5, vector([[0, 1]])) : [],
    section(7, vector(exports)), coreStart ? section(8, [1]) : [],
    section(10, vector([body([...constant(i32, BigInt.asIntN(32, BigInt(code))), 0x10, 0, 0x00])])),
  ]);
}

// Runs in its own process so that Node may exit the process normally.
function exitWorker(returnOnExit) {
  const wasi = new WASI({ version: 'preview1', returnOnExit });
  const module = new WebAssembly.Module(readFileSync(0));
  try {
    const instance = new WebAssembly.Instance(module, wasi.getImportObject());
    console.log(JSON.stringify({ code: wasi.start(instance) }));
  } catch (error) {
    const exception = error?.name ?? typeof error;
    const message = error instanceof WebAssembly.RuntimeError ? error.message : undefined;
    console.log(JSON.stringify({ exception, message }));
  }
}

// Exercises the JavaScript return hook, native exit and instantiation boundary.
function exitCases() {
  const run = (file, mode) => {
    const child = spawnSync(process.execPath, ['--no-warnings', process.argv[1], mode], { input: file, timeout });
    if (child.error) throw child.error;
    assert.equal(child.signal, null);
    assert.equal(child.stderr.length, 0, child.stderr.toString());
    return { status: child.status, value: child.stdout.length ? JSON.parse(child.stdout) : null };
  };
  for (const code of [0, 0x12345678, 0x80000000, 0xffffffff]) {
    const file = exitModule(code);
    assert.deepEqual(run(file, '--return-exit'), { status: 0, value: { code: code | 0 } });
    const native = code <= 0x7fffffff ? { status: code & 255, value: null }
      : { status: 0, value: { exception: 'RuntimeError', message: 'unreachable' } };
    assert.deepEqual(run(file, '--process-exit'), native);
    console.log(`proc_exit ${code}: JavaScript ${code | 0}, native ${native.value?.exception ?? native.status}`);
  }
  assert.deepEqual(run(exitModule(17, { coreStart: true }), '--return-exit'),
    { status: 0, value: { exception: 'symbol' } });
  assert.deepEqual(run(exitModule(17, { memory: false }), '--return-exit'),
    { status: 0, value: { exception: 'TypeError' } });
  console.log('proc_exit in Core start throws the exit token; the Node command API requires exported memory');
}

function main() {
  console.log(`Node ${process.version}, ${process.platform}, uvwasi ${process.versions.uvwasi}`);
  mkdirSync('build/isa/wasm', { recursive: true });
  const directory = mkdtempSync('build/isa/wasm/wasi-boundary-');
  try {
    ordinaryCases(directory);
    const child = spawnSync('sh', ['-c', 'ulimit -f 64\nexec "$@"', 'wasi-capacity',
      process.execPath, '--no-warnings', process.argv[1], '--large-memory', directory],
    { stdio: 'inherit', timeout });
    if (child.error) throw child.error;
    assert.equal(child.status, 0);
    exitCases();
  } finally {
    rmSync(directory, { recursive: true });
  }
}

switch (process.argv[2]) {
  case '--large-memory': largeMemoryCases(process.argv[3]); break;
  case '--return-exit': exitWorker(true); break;
  case '--process-exit': exitWorker(false); break;
  default: main();
}
