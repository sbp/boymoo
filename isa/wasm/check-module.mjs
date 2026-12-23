import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

import {
  i32, i64, end, drop, nop, uleb, sleb, vector, name, section, wasm,
  type, body, constant, oneFunction, memories, numericGroups, memoryLoads, memoryStores,
} from './module-test-binary.mjs'

// This gives a case with its expected model status and Node validity.
function example(label, bytes, status = 'O', nodeAccepts = status === 'O') {
  return { label, bytes, status, nodeAccepts }
}

// This exercises every immediate-free integer numeric opcode with and
// without its operands.
function numericExamples() {
  return numericGroups.flatMap(([first, last, operands, results]) =>
    Array.from({ length: last - first + 1 }, (_, index) => first + index)
      .flatMap((opcode) => {
        const label = 'integer opcode ' + opcode.toString(16)
        const args = operands.flatMap((valueType) => constant(valueType))
        const wrong = operands.flatMap((valueType) => constant(valueType === i32 ? i64 : i32))
        return [
          example(label, oneFunction([...args, opcode], { results })),
          example(label + ' without operands', oneFunction([opcode], { results }), 'I'),
          example(label + ' with wrong operand types',
            oneFunction([...wrong, opcode], { results }), 'I'),
        ]
      }),
  )
}

// This exercises both memory-index forms of each integer load and store.
function memoryExamples(rows, store) {
  return rows.flatMap(([opcode, valueType, alignment]) => {
    const label = 'integer memory opcode ' + opcode.toString(16)
    const args = [...constant(i32), ...(store ? constant(valueType) : [])]
    const results = store ? [] : [valueType]
    const indexed = { beforeCode: [memories(2)], results }
    return [
      example(label + ' implicit memory', oneFunction(
        [...args, opcode, alignment, 0], { beforeCode: [memories(1)], results })),
      example(label + ' explicit memory', oneFunction(
        [...args, opcode, alignment | 0x40, 1, 0], indexed)),
      example(label + ' excessive alignment', oneFunction(
        [...args, opcode, alignment + 1, 0], indexed), 'I'),
      example(label + ' missing memory', oneFunction(
        [...args, opcode, alignment | 0x40, 2, 0], indexed), 'I'),
    ]
  })
}

// This checks the range and legal padding of a memory32 immediate.
function memoryImmediateExamples() {
  const load = (immediate) => oneFunction([0x41, 0, 0x28, ...immediate], {
    beforeCode: [memories(2)], results: [i32],
  })
  return [
    example('memory32 offset at its upper bound', load([2, ...uleb(0xffffffff)])),
    example('memory32 offset exceeds its upper bound', load([66, 1, ...uleb(0x100000000)]), 'M'),
    example('memory32 offset with five digits', load([2, 0x80, 0x80, 0x80, 0x80, 0])),
    example('memory32 offset with six digits', load([2, 0x80, 0x80, 0x80, 0x80, 0x80, 0]), 'M'),
    example('padded memory alignment and index', load([0xc2, 0, 0x81, 0, 4])),
    example('memory alignment with a high bit set', load([0x82, 1, 0]), 'I'),
  ]
}

// This checks control typing, including parameterized blocks and polymorphism.
function controlExamples() {
  const swapType = type([i32, i64], [i64, i32])
  const swapArgs = [0x41, 7, 0x42, 8]
  const swapBody = [drop, drop, 0x42, 8, 0x41, 7]
  const typed = { results: [i64, i32], additionalTypes: [swapType] }
  return [
    example('empty block', oneFunction([0x02, 0x40, nop, end])),
    example('padded signed block index', oneFunction(
      [...swapArgs, 0x02, 0x81, 0, ...swapBody, end], typed)),
    example('padded inline block type is malformed', oneFunction([0x02, 0xff, 0x7f, end]), 'M'),
    example('block type index out of bounds', oneFunction([0x02, 1, end]), 'I'),
    example('loop branch takes its parameter', oneFunction(
      [0x42, 0, 0x03, 1, 0x0c, 0, end],
      { results: [i32], additionalTypes: [type([i64], [i32])] })),
    example('loop branch parameter has wrong type', oneFunction(
      [0x42, 0, 0x03, 1, drop, 0x41, 0, 0x0c, 0, end],
      { results: [i32], additionalTypes: [type([i64], [i32])] }), 'I'),
    example('if with block parameters and two results', oneFunction(
      [...swapArgs, 0x41, 1, 0x04, 1, ...swapBody, 0x05, ...swapBody, end], typed)),
    example('if without else has identity else', oneFunction(
      [0x41, 3, 0x41, 1, 0x04, 1, end],
      { results: [i32], additionalTypes: [type([i32], [i32])] })),
    example('if without else cannot produce a result from an empty stack',
      oneFunction([0x41, 1, 0x04, i32, 0x41, 0, end], { results: [i32] }), 'I'),
    example('else in loop', oneFunction([0x03, 0x40, 0x05, end]), 'M'),
    example('two else delimiters', oneFunction([0x41, 1, 0x04, 0x40, 0x05, 0x05, end]), 'M'),
    example('unterminated block', oneFunction([0x02, 0x40]), 'M'),
    example('branch at function boundary', oneFunction([0x41, 0, 0x0c, 0], { results: [i32] })),
    example('branch label out of bounds', oneFunction([0x0c, ...uleb(0xffffffff)], {}), 'I'),
    example('branch if preserves label operands', oneFunction(
      [0x02, i32, 0x41, 4, 0x41, 0, 0x0d, 0, end], { results: [i32] })),
    example('branch table with two equal target signatures', oneFunction(
      [0x02, i32, 0x02, i32, 0x41, 4, 0x41, 0, 0x0e, 1, 0, 1, end, end],
      { results: [i32] })),
    example('branch table with no explicit targets', oneFunction([0x41, 0, 0x0e, 0, 0])),
    example('branch table with a missing default', oneFunction([0x41, 0, 0x0e, 0, 1]), 'I'),
    example('branch table rejects mismatched reachable label types', oneFunction(
      [0x02, i32, 0x02, i64, 0x42, 0, 0x41, 0, 0x0e, 1, 0, 1, end, drop, 0x41, 0, end, drop]), 'I'),
    // Core 2.0 requires the default label's type sequence at every target.
    example('different branch-table signatures in unreachable code', oneFunction(
      [0x02, i32, 0x02, i64, 0x00, 0x0e, 1, 0, 1, end, drop, 0x41, 0, end, drop]), 'I', true),
    example('return with one result', oneFunction([0x42, 0, 0x0f], { results: [i64] })),
    example('return without its result', oneFunction([0x0f], { results: [i64] }), 'I'),
    example('polymorphic operands after unreachable', oneFunction([0x00, 0x6a, drop])),
    example('block needs its own operands after unreachable',
      oneFunction([0x00, 0x02, 0x40, 0x6a, drop, end]), 'I'),
    example('unreachable does not discard a later surplus value',
      oneFunction([0x00, 0x41, 0]), 'I'),
    example('polymorphic untyped select result', oneFunction([0x00, 0x1b, 0x42, 0, 0x7c, drop])),
    example('untyped select requires matching types', oneFunction(
      [0x41, 0, 0x42, 0, 0x41, 0, 0x1b, drop]), 'I'),
    example('typed select', oneFunction([0x42, 3, 0x42, 4, 0x41, 0, 0x1c, 1, i64, drop])),
    example('typed select with empty vector', oneFunction([0x00, 0x1c, 0, drop]), 'I'),
    example('typed select with two types', oneFunction([0x00, 0x1c, 2, i64, i64, drop]), 'I'),
    example('drop requires an operand', oneFunction([drop]), 'I'),
  ]
}

// This checks that long control nesting is processed with explicit frames.
function nestedControlExample() {
  const depth = 20000
  const blocks = Array.from({ length: depth }, () => [0x02, 0x40]).flat()
  return example('deeply nested blocks', oneFunction([...blocks, ...Array(depth).fill(end)]))
}

// This checks section order, names and index spaces.
function moduleExamples() {
  const typeSection = section(1, vector([type()]))
  const functionSection = section(3, [1, 0])
  const codeSection = section(10, vector([body([])]))
  const globals = section(6, vector([
    [i32, 0, ...constant(i32), end],
    [i64, 1, ...constant(i64), end],
  ]))
  const utf8Exports = ['', '\0', 'A', 'a', 'ä', '中', '😀', '\uFEFF', '\u{10FFFF}']
  const moduleName = name('環境')
  const importEntry = (field, descriptor) => [...moduleName, ...name(field), ...descriptor]
  const imports = section(2, vector([
    importEntry('関数', [0, 0]), importEntry('表', [1, 0x70, 0, 1]),
    importEntry('記憶', [2, 0, 1]), importEntry('定数', [3, i32, 0]),
  ]))
  return [
    example('empty module', wasm()),
    example('truncated header', wasm().subarray(0, 7), 'M'),
    example('wrong version', Buffer.from([0, 97, 115, 109, 2, 0, 0, 0]), 'M'),
    example('truncated section length', wasm([[1, 0x80]]), 'M'),
    example('truncated section payload', wasm([[1, 2, 0]]), 'M'),
    example('section has unconsumed bytes', wasm([section(1, [0, 0])]), 'M'),
    example('function and code counts disagree', wasm([typeSection, functionSection]), 'M'),
    example('body has unconsumed bytes', wasm([
      typeSection, functionSection, section(10, [1, 3, 0, end, nop]),
    ]), 'M'),
    example('missing code terminator', wasm([
      typeSection, functionSection, section(10, [1, 2, 0, nop]),
    ]), 'M'),
    example('duplicate standard section', wasm([typeSection, typeSection]), 'M'),
    example('standard sections out of order', wasm([memories(0), typeSection]), 'M'),
    example('unknown section', wasm([[0xff, 0]]), 'M'),
    example('custom sections in any position', wasm([
      section(0, [...name('name'), 0xff]), typeSection,
      section(0, [...name(''), 0xff, 0x80]), functionSection, codeSection,
      section(0, [...name('name'), 0]),
    ])),
    example('invalid custom name', wasm([section(0, [1, 0xc0])]), 'M'),
    example('padded unsigned section size', wasm([[1, 0x84, 0, 1, 0x60, 0, 0]])),
    example('nonzero unused size bits', wasm([[1, 0x80, 0x80, 0x80, 0x80, 0x10]]), 'M'),
    example('all four import descriptors', wasm([
      typeSection, imports, section(7, vector([
        [...name('function'), 0, 0], [...name('table'), 1, 0],
        [...name('memory'), 2, 0], [...name('global'), 3, 0],
      ])),
    ])),
    example('function import type index out of bounds', wasm([
      typeSection, section(2, vector([importEntry('f', [0, 1])])),
    ]), 'I'),
    example('defined function type index out of bounds',
      wasm([typeSection, section(3, [1, 1]), codeSection]), 'I'),
    example('defined function follows the imported function space', oneFunction(
      [0x41, 2, 0x10, 0, drop, 0x10, 1],
      { additionalTypes: [type([i32], [i32])],
        imports: [section(2, vector([importEntry('f', [0, 1])]))] })),
    example('call requires the imported function argument', oneFunction(
      [0x10, 0, drop],
      { additionalTypes: [type([i32], [i32])],
        imports: [section(2, vector([importEntry('f', [0, 1])]))] }), 'I'),
    example('called function index out of bounds', oneFunction([0x10, 1]), 'I'),
    example('duplicate export names', oneFunction([], { beforeCode: [
      section(7, vector([['x', 0], ['x', 0]].map(([text, index]) => [...name(text), 0, index]))),
    ] }), 'I'),
    example('UTF-8 export names', oneFunction([], { beforeCode: [
      section(7, vector(utf8Exports.map((text) => [...name(text), 0, 0]))),
    ] })),
    ...[[0xc0, 0x80], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80],
      [0xe2, 0x82], [0x80], [0xe0, 0x80, 0x80], [0xf0, 0x80, 0x80, 0x80]]
      .map((utf8) => example('invalid UTF-8 ' + Buffer.from(utf8).toString('hex'),
        oneFunction([], { beforeCode: [section(7, [1, ...vector(utf8), 0, 0])] }), 'M')),
    example('export function index out of bounds', oneFunction([], { beforeCode: [
      section(7, [1, ...name('invalid'), 0, 1]),
    ] }), 'I'),
    example('start function with no parameters or results',
      oneFunction([], { beforeCode: [section(8, [0])] })),
    example('start function has a parameter', oneFunction([], {
      parameters: [i32], beforeCode: [section(8, [0])],
    }), 'I'),
    example('start function index out of bounds', oneFunction([], {
      beforeCode: [section(8, [1])],
    }), 'I'),
    example('start can name an imported function', wasm([
      typeSection, section(2, vector([importEntry('start', [0, 0])])), section(8, [0]),
    ])),
    example('memory32 upper page bound', wasm([section(5, [1, 0, ...uleb(65536)])])),
    example('memory32 exceeds upper page bound', wasm([
      section(5, [1, 0, ...uleb(65537)]),
    ]), 'I'),
    example('memory maximum is smaller than its minimum',
      wasm([section(5, [1, 1, 1, 0])]), 'I'),
    example('table maximum is smaller than its minimum',
      wasm([section(4, [1, 0x70, 1, 1, 0])]), 'I'),
    example('read and set integer globals',
      oneFunction([0x23, 0, 0xad, 0x24, 1, 0x23, 1, drop], { beforeCode: [globals] })),
    example('immutable global cannot be set',
      oneFunction([0x41, 0, 0x24, 0], { beforeCode: [globals] }), 'I'),
    example('mutable global set requires its type',
      oneFunction([0x41, 0, 0x24, 1], { beforeCode: [globals] }), 'I'),
    example('global initializer can read an imported immutable', wasm([
      section(2, vector([importEntry('g', [3, i32, 0])])),
      section(6, [1, i32, 0, 0x23, 0, end]),
    ])),
    example('global initializer cannot read an imported mutable', wasm([
      section(2, vector([importEntry('g', [3, i32, 1])])),
      section(6, [1, i32, 0, 0x23, 0, end]),
    ]), 'I'),
    example('global initializer type must match the declared type',
      wasm([section(6, [1, i32, 0, 0x42, 0, end])]), 'I'),
    // Core 2.0 allows one constant or an imported immutable global.get in an integer initializer.
    example('extended integer constant expression', wasm([
      section(6, [1, i32, 0, 0x41, 0, 0x41, 0, 0x6a, end]),
    ]), 'I', true),
    example('extended immutable defined-global initializer', wasm([
      section(6, [2, i32, 0, 0x41, 0, end, i32, 0, 0x23, 0, end]),
    ]), 'I', true),
    example('parameter and grouped locals have distinct types', oneFunction(
      [0x20, 0, 0x21, 1, 0x20, 1, 0x22, 2, drop, 0x42, 0, 0x21, 3],
      { parameters: [i32], locals: [[0, i64], [2, i32], [1, i64]] })),
    example('local index out of bounds', oneFunction([0x20, 1, drop], {
      locals: [[1, i32]],
    }), 'I'),
    example('too many locals in a code entry', oneFunction([], {
      locals: [[0xffffffff, i32], [1, i32]],
    }), 'M'),
  ]
}

// This checks legacy and expression element encodings and indirect calls.
function elementExamples() {
  const table = section(4, vector([[0x70, 0, 2], [0x70, 0, 2]]))
  const offset = [0x41, 0, end]
  const functions = [1, 0]
  const expressions = [2, 0xd2, 0, end, 0xd0, 0x70, end]
  const encodings = [
    [0, ...offset, ...functions],
    [1, 0, ...functions],
    [2, 1, ...offset, 0, ...functions],
    [3, 0, ...functions],
    [4, ...offset, ...expressions],
    [5, 0x70, ...expressions],
    [6, 1, ...offset, 0x70, ...expressions],
    [7, 0x70, ...expressions],
  ]
  const withElements = (encoded) => [table, section(9, vector([encoded]))]
  return [
    ...encodings.map((encoded, mode) => example('element mode ' + mode,
      oneFunction([], { beforeCode: withElements(encoded) }))),
    example('indirect call through the second table',
      oneFunction([0x41, 0, 0x11, 0, 1], { beforeCode: withElements(encodings[2]) })),
    example('indirect call with invalid table index',
      oneFunction([0x41, 0, 0x11, 0, 2], { beforeCode: [table] }), 'I'),
    example('indirect call with invalid type index',
      oneFunction([0x41, 0, 0x11, 1, 0], { beforeCode: [table] }), 'I'),
    example('indirect call requires an i32 table selector',
      oneFunction([0x42, 0, 0x11, 0, 0], { beforeCode: [table] }), 'I'),
    example('active element refers to an absent table',
      oneFunction([], { beforeCode: [section(9, vector([encodings[0]]))] }), 'I'),
    example('active element can exceed table at instantiation',
      oneFunction([], { beforeCode: withElements([0, 0x41, 3, end, ...functions]) })),
    example('element initializer names an absent function',
      oneFunction([], { beforeCode: withElements([0, ...offset, 1, 1]) }), 'I'),
    example('element initializer must produce a function reference',
      oneFunction([], { beforeCode: withElements([4, ...offset, 1, 0x41, 0, end]) }), 'I'),
  ]
}

// This checks data modes, their count and the bulk memory immediates.
function dataExamples() {
  const dataCount = section(12, [1])
  const passive = section(11, [1, 1, 2, 0xff, 0x80])
  const active = section(11, [1, 0, 0x41, 0, end, 2, 0xff, 0])
  const activeOther = section(11, [1, 2, 1, 0x41, 0, end, 2, 0xff, 0])
  const args = [0x41, 0, 0x41, 0, 0x41, 1]
  return [
    example('passive data segment', wasm([passive])),
    example('active data segment', wasm([memories(1), active])),
    example('active data segment for the second memory', wasm([memories(2), activeOther])),
    example('active data segment for an absent memory', wasm([memories(1), activeOther]), 'I'),
    example('active data offset is i64', wasm([
      memories(1), section(11, [1, 0, 0x42, 0, end, 0]),
    ]), 'I'),
    example('active data may exceed memory at instantiation', wasm([
      memories(1), section(11, [1, 0, ...constant(i32, 65536), end, 1, 0]),
    ])),
    example('data count matches data section', wasm([dataCount, passive])),
    example('data count must match the data section', wasm([section(12, [0]), passive]), 'M'),
    example('data count must precede code', oneFunction([], { afterCode: [dataCount, passive] }), 'M'),
    example('data count can be zero without a data section', wasm([section(12, [0])])),
    example('memory.init and data.drop', oneFunction(
      [...args, 0xfc, 8, 0, 1, 0xfc, 9, 0],
      { beforeCode: [memories(2), dataCount], afterCode: [passive] })),
    example('memory.init requires a valid memory index', oneFunction(
      [...args, 0xfc, 8, 0, 1],
      { beforeCode: [memories(1), dataCount], afterCode: [passive] }), 'I'),
    example('data.drop requires a valid data index',
      oneFunction([0xfc, 9, 1], { beforeCode: [dataCount], afterCode: [passive] }), 'I'),
    example('data.drop requires the data count section',
      oneFunction([0x00, 0xfc, 9, 0], { afterCode: [passive] }), 'I'),
    example('memory.copy across memories with padded opcode',
      oneFunction([...args, 0xfc, 0x8a, 0, 1, 0], { beforeCode: [memories(2)] })),
    example('memory.copy requires a valid source index',
      oneFunction([...args, 0xfc, 10, 0, 1], { beforeCode: [memories(1)] }), 'I'),
    example('memory.fill, memory.size and memory.grow preserve memory indices',
      oneFunction([...args, 0xfc, 11, 1, 0x3f, 0x81, 0, 0x40, 1, drop],
        { beforeCode: [memories(2)] })),
    example('memory.grow requires an i32 limit change',
      oneFunction([0x42, 0, 0x40, 0, drop], { beforeCode: [memories(1)] }), 'I'),
    example('memory.size requires a valid memory index',
      oneFunction([0x3f, 2, drop], { beforeCode: [memories(2)] }), 'I'),
  ]
}

// This checks bounded signed encodings, including legal padding.
function integerEncodingExamples() {
  return [[32, i32], [64, i64]].flatMap(([width, valueType]) => {
    const result = { results: [valueType] }
    const opcode = valueType === i32 ? 0x41 : 0x42
    const finalBits = width % 7
    const limit = Math.ceil(width / 7)
    const minimum = -(1n << BigInt(width - 1))
    const maximum = -minimum - 1n
    const prefix = Array(limit - 1).fill(0x80)
    return [
      ...[minimum, maximum, -1n, 0n, 64n, -65n].map((integer) =>
        example('i' + width + ' literal ' + integer,
          oneFunction(constant(valueType, integer), result))),
      example('i' + width + ' padded signed zero',
        oneFunction([opcode, ...prefix, 0], result)),
      example('i' + width + ' padded signed minus one',
        oneFunction([opcode, ...Array(limit - 1).fill(0xff), 0x7f], result)),
      example('i' + width + ' invalid positive sign extension',
        oneFunction([opcode, ...prefix, 1 << finalBits - 1], result), 'M'),
      example('i' + width + ' invalid negative sign extension',
        oneFunction([opcode, ...prefix, 127 - (1 << finalBits - 1)], result), 'M'),
      example('i' + width + ' too many integer digits',
        oneFunction([opcode, ...prefix, 0x80, 0], result), 'M'),
    ]
  })
}

// This checks known unsupported core forms and reserved opcode bytes.
function unsupportedExamples() {
  return [
    example('floating-point value type', oneFunction([], { parameters: [0x7d] }), 'U', true),
    example('floating-point instruction', oneFunction([0x43, 0, 0, 0, 0, drop]), 'U', true),
    example('vector instruction', oneFunction([0xfd, 12, ...Array(16).fill(0), drop]),
      'U', true),
    example('executable reference instruction', oneFunction([0xd0, 0x70, drop]), 'U', true),
    example('external reference table', wasm([section(4, [1, 0x6f, 0, 0])]), 'U', true),
    example('table size instruction', oneFunction([0xfc, 16, 0, drop], {
      beforeCode: [section(4, [1, 0x70, 0, 0])],
    }), 'U', true),
    example('reserved opcode byte', oneFunction([0xff]), 'M'),
  ]
}

const kinds = ['function', 'table', 'memory', 'global']

// This reads the module checker's import and export records.
function readRecords(bytes) {
  let offset = 1
  const length = () => {
    const value = bytes.readUInt32LE(offset)
    offset += 4
    return value
  }
  const text = () => {
    const size = length()
    const value = bytes.toString('utf8', offset, offset + size)
    offset += size
    return value
  }
  const imports = Array.from({ length: length() }, () => {
    const kind = kinds[bytes[offset++]]
    return { kind, module: text(), name: text() }
  })
  const exports = Array.from({ length: length() }, () => {
    const kind = kinds[bytes[offset++]]
    return { kind, name: text() }
  })
  assert.equal(offset, bytes.length)
  return { imports, exports }
}

// This compares validity, model status and any available import/export records.
function compare(binary, { label, bytes, status, nodeAccepts }) {
  assert.equal(WebAssembly.validate(bytes), nodeAccepts, label + ' Node validation')
  let compiled = null
  if (nodeAccepts) {
    compiled = new WebAssembly.Module(bytes)
  } else {
    assert.throws(() => new WebAssembly.Module(bytes), WebAssembly.CompileError, label)
  }
  const result = spawnSync(binary, [], { input: bytes, timeout: 10000, maxBuffer: 1 << 20 })
  if (result.error) {
    throw result.error
  }
  assert.equal(result.status, 0, label + ' model exit status: ' + result.stderr.toString())
  assert.equal(result.stdout.subarray(0, 1).toString(), status, label + ' model status')
  if (status === 'O') {
    const { imports, exports } = readRecords(result.stdout)
    assert.deepEqual(imports, WebAssembly.Module.imports(compiled), label + ' imports')
    assert.deepEqual(exports, WebAssembly.Module.exports(compiled), label + ' exports')
  } else {
    assert.equal(result.stdout.length, 1, label + ' failure record length')
  }
}

// This supplies the section, instruction and typing fixtures.
export function moduleValidationCases() {
  return [
    ...numericExamples(), ...memoryExamples(memoryLoads, false),
    ...memoryExamples(memoryStores, true), ...memoryImmediateExamples(),
    ...controlExamples(), nestedControlExample(),
    ...moduleExamples(), ...elementExamples(), ...dataExamples(),
    ...integerEncodingExamples(), ...unsupportedExamples(),
  ]
}

// This runs the generated cases and any module files supplied as arguments.
function main([binary, ...paths]) {
  if (!binary) {
    throw new Error('Usage: node isa/wasm/check-module.mjs CHECKER [MODULE ...]')
  }
  const cases = [...moduleValidationCases(), ...paths.map((path) => example(path, readFileSync(path)))]
  for (const fixture of cases) {
    compare(binary, fixture)
  }
  console.log('Checked ' + cases.length + ' module binaries against Node ' + process.versions.node + '.')
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2))
}
