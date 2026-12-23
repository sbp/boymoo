import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import {
  i32, i64, end, drop, nop, uleb, vector, name, section, wasm,
  type, body, constant, oneFunction, memories, numericGroups, memoryLoads, memoryStores,
} from './module-test-binary.mjs'

const checkExport = section(7, [1, ...name('check'), 0, 0])

// This exports the first function of an execution fixture.
function execution(label, instructions, options = {}, trap) {
  const context = options.beforeCode ?? []
  const beforeCode = [
    ...context.filter(([id]) => id < 7), checkExport,
    ...context.filter(([id]) => id > 7),
  ]
  return { label, bytes: oneFunction(instructions, { ...options, beforeCode }), trap }
}

// This covers each integer numeric opcode with distinct result witnesses.
function numericExecution() {
  return numericGroups.flatMap(([first, last, operands, results]) => {
    const operandType = operands[0]
    const negative = operandType === i32 ? -0x789ab : -0x123456789abcden
    const inputs = operands.length === 1
      ? [[0], [negative], [0x1234]]
      : [[negative, 7], [7, negative], [7, 7]]
    return Array.from({ length: last - first + 1 }, (_, index) => first + index)
      .flatMap((op) => inputs.map((args, index) => execution(
        'numeric ' + op.toString(16) + ' witness ' + index,
        [...args.flatMap((value) => constant(operandType, value)), op],
        { results },
      )))
  })
}

// These memories have different data at the effective test address, three.
const loadedMemories = [
  section(5, [2, 0, 1, 0, 2]),
  section(11, vector([
    [0, ...constant(i32, 3), end, ...vector([0x80, 0xf0, 0xe0, 0x90, 7, 8, 9, 10])],
    [2, 1, ...constant(i32, 3), end, ...vector([0x81, 0xfe, 0xfd, 0x84, 1, 2, 3, 4])],
  ])),
]

// This checks implicit and explicit indices for every integer memory access.
function memoryExecution() {
  return [[memoryLoads, false], [memoryStores, true]].flatMap(([rows, store]) =>
    rows.flatMap(([op, valueType, alignment]) => [0, 1].map((index) => {
      const immediate = index ? [alignment | 64, index, 2] : [alignment, 2]
      const storeValue = valueType === i32 ? 0x12345678 : 0x1122334455667788n
      const operands = store ? [...constant(i32, 1), ...constant(valueType, storeValue)]
        : constant(i32, 1)
      const readback = store ? [...constant(i32, 1), 0x29, ...immediate] : []
      return execution('memory access ' + op.toString(16) + ' memory ' + index,
        [...operands, op, ...immediate, ...readback], {
          results: [store ? i64 : valueType],
          beforeCode: [loadedMemories[0]], afterCode: [loadedMemories[1]],
        })
    })))
}

// This builds the direct and indirect call witnesses.
function callExecution() {
  const signatures = section(1, vector([type([], [i32]), type([i32], [i32])]))
  const functions = section(3, [2, 0, 1])
  const callee = body([0x20, 0, 0x41, 1, 0x6a])
  const recursive = body([
    0x20, 0, 0x41, 4, 0x6c, 0x21, 1,
    0x20, 1, 0x20, 0, 0x36, 2, 0,
    0x20, 0, 0x45, 0x04, i32,
    0x41, 0,
    0x05,
    0x20, 0, 0x41, 1, 0x6b, 0x10, 1,
    0x20, 1, 0x28, 2, 0, 0x6a,
    end,
  ], [[1, i32]])
  const tables = section(4, vector([[0x70, 0, 1], [0x70, 0, 1]]))
  const elements = section(9, vector([[6, 1, 0x41, 0, end, 0x70, 1, 0xd2, 1, end]]))
  return [
    {
      label: 'call',
      bytes: wasm([
        signatures, functions, checkExport,
        section(10, vector([body([0x41, 9, 0x10, 1]), callee])),
      ]),
    },
    {
      label: 'call_indirect',
      bytes: wasm([
        signatures, functions, tables, checkExport, elements,
        section(10, vector([body([0x41, 9, 0x41, 0, 0x11, 1, 1]), callee])),
      ]),
    },
    {
      label: 'recursive call retains caller locals and memory',
      bytes: wasm([
        signatures, functions, memories(1), checkExport,
        section(10, vector([body([0x41, 4, 0x10, 1]), recursive])),
      ]),
    },
  ]
}

// This checks control and parametric dispatch, with both conditional outcomes.
function controlExecution() {
  const i32Result = { results: [i32] }
  return [
    execution('unreachable', [0], {}, 'UNREACHABLE'),
    execution('nop', [nop, 0x41, 3], i32Result),
    execution('block', [0x41, 5, 0x02, 1, 0xad, end],
      { results: [i64], additionalTypes: [type([i32], [i64])] }),
    execution('loop', [
      0x41, 3, 0x03, 1, 0x41, 1, 0x6b, 0x22, 0, 0x20, 0, 0x0d, 0, end,
    ], { ...i32Result, additionalTypes: [type([i32], [i32])], locals: [[1, i32]] }),
    ...[0, 1].map((condition) => execution('if ' + condition, [
      0x42, 3, 0x41, condition, 0x04, 1, 0x42, 9, 0x7c, 0x05, 0x42, 0x77, 0x7c, end,
    ], { results: [i64], additionalTypes: [type([i64], [i64])] })),
    execution('br', [0x41, 7, 0x0c, 0, 0x41, 8], i32Result),
    ...[0, 1].map((condition) => execution('br_if ' + condition,
      [0x41, 11, 0x41, condition, 0x0d, 0, drop, 0x41, 13], i32Result)),
    ...[0, 1].map((selector) => execution('br_table ' + selector, [
      0x02, i32, 0x41, 11, 0x41, selector, 0x0e, 1, 0, 1, end, 0x41, 5, 0x6a,
    ], i32Result)),
    execution('return', [0x42, 7, 0x0f, 0x42, 8], { results: [i64] }),
    ...callExecution(),
    execution('drop', [0x41, 9, 0x42, 17, drop], i32Result),
    ...[0, 1].map((condition) => execution('select ' + condition,
      [0x41, 9, 0x41, 17, 0x41, condition, 0x1b], i32Result)),
    ...[0, 1].map((condition) => execution('select_t ' + condition,
      [0x42, 9, 0x42, 17, 0x41, condition, 0x1c, 1, i64], { results: [i64] })),
  ]
}

// This checks indexed variables, constants and the bulk memory instructions.
function indexedExecution() {
  const globals = section(6, vector([[i64, 1, 0x42, 51, end]]))
  const options = { results: [i32], beforeCode: [loadedMemories[0]], afterCode: [loadedMemories[1]] }
  const passive = section(11, vector([[1, 3, 10, 20, 30]]))
  const dataCount = section(12, [1])
  const withData = { beforeCode: [memories(2), dataCount], afterCode: [passive] }
  return [
    execution('i32.const', constant(i32, -0x234567), { results: [i32] }),
    execution('i64.const', constant(i64, -0x23456789abcden), { results: [i64] }),
    execution('local.get', [0x20, 1], { results: [i64], locals: [[1, i32], [1, i64]] }),
    execution('local.set', [0x41, 35, 0x21, 0, 0x20, 0],
      { results: [i32], locals: [[1, i32]] }),
    execution('local.tee', [0x42, 27, 0x22, 1, 0x20, 1, 0x7c],
      { results: [i64], locals: [[1, i32], [1, i64]] }),
    execution('global.get', [0x23, 0], { results: [i64], beforeCode: [globals] }),
    execution('global.set', [0x42, 7, 0x24, 0, 0x23, 0],
      { results: [i64], beforeCode: [globals] }),
    execution('memory.size', [0x3f, 1], options),
    execution('memory.grow', [0x41, 1, 0x40, 1], options),
    execution('memory.copy', [
      0x41, 4, 0x41, 3, 0x41, 4, 0xfc, 10, 1, 0, 0x41, 4, 0x28, 0x42, 1, 0,
    ], options),
    execution('memory.fill', [
      0x41, 4, 0x41, 7, 0x41, 4, 0xfc, 11, 1, 0x41, 4, 0x28, 0x42, 1, 0,
    ], options),
    execution('memory.init', [
      0x41, 4, 0x41, 0, 0x41, 3, 0xfc, 8, 0, 1, 0x41, 4, 0x2d, 0x40, 1, 1,
    ], { ...withData, results: [i32] }),
    execution('data.drop', [
      0xfc, 9, 0, 0x41, 4, 0x41, 0, 0x41, 1, 0xfc, 8, 0, 1,
    ], withData, 'DATA-OUT-OF-BOUNDS'),
  ]
}

// This represents Node's completed integer results in the checker's format.
function referenceResults(values) {
  const record = Buffer.alloc(1 + 9 * values.length)
  record[0] = 'R'.charCodeAt(0)
  for (const [index, value] of values.entries()) {
    const offset = 1 + 9 * index
    record[offset] = typeof value === 'bigint' ? 64 : 32
    record.writeBigUInt64LE(BigInt.asUintN(record[offset], BigInt(value)), offset + 1)
  }
  return record
}

// This compares a decoded and executed function with its Node result or trap.
function compare(checker, { label, bytes, trap }) {
  const module = new WebAssembly.Module(bytes)
  const { check } = new WebAssembly.Instance(module).exports
  const actual = spawnSync(checker, [], { input: bytes, timeout: 5000, maxBuffer: 1 << 20 })
  if (actual.error) throw actual.error
  assert.equal(actual.status, 0, label + ': ' + actual.stderr.toString())
  if (trap) {
    assert.throws(check, WebAssembly.RuntimeError)
    assert.equal(actual.stdout.toString(), 'T' + trap)
  } else {
    const value = check()
    const values = Array.isArray(value) ? value : value === undefined ? [] : [value]
    assert.deepEqual(actual.stdout, referenceResults(values))
  }
}

const checker = process.argv[2]
if (!checker) throw new Error('Usage: node isa/wasm/check-module-execution.mjs CHECKER')
const cases = [...numericExecution(), ...memoryExecution(), ...controlExecution(), ...indexedExecution()]
let failed = 0
for (const fixture of cases) {
  try {
    compare(checker, fixture)
  } catch (error) {
    failed++
    console.error(fixture.label + ' ' + fixture.bytes.toString('hex') + '\n' + error.message)
  }
}
if (failed) process.exitCode = 1
console.log('Executed ' + (cases.length - failed) + ' of ' + cases.length + ' module fixtures against Node ' +
  process.versions.node + '.')
