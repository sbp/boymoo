import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import {
  i32, i64, end, drop, uleb, vector, name, section, wasm, type, body,
  constant, oneFunction, memoryLoads, memoryStores,
} from './module-test-binary.mjs'

const seed = 0x71bd920d
let randomState = seed

// This draws one word from the fixed-seed xorshift sequence.
function randomWord() {
  randomState ^= randomState << 13
  randomState ^= randomState >>> 17
  randomState ^= randomState << 5
  return BigInt(randomState >>> 0)
}

// This supplies every bit position of an integer operand to the generator.
function randomBits(width) {
  return width === 32 ? randomWord() : (randomWord() << 32n) | randomWord()
}

const wordWidth = (valueType) => valueType === i32 ? 32 : 64
const modulus = (width) => 1n << BigInt(width)
const mask = (width) => modulus(width) - 1n
const minimumSignedBits = (width) => modulus(width) >> 1n
const push = (valueType, value) => constant(valueType, BigInt.asIntN(wordWidth(valueType), BigInt(value)))
const i32s = (...values) => values.flatMap((value) => push(i32, value))
const page = 65536
const checkExport = [ ...name('check'), 0, 0 ]
const exported = (...exports) => section(7, vector([checkExport, ...exports]))

// This builds a module whose defined function zero is the comparison entry.
function fixture(label, instructions, {
  results = [], locals = [], additionalTypes = [], beforeCode = [], afterCode = [], trap, expected,
  observations = 1,
} = {}) {
  const bytes = oneFunction(instructions, {
    results, locals, additionalTypes, beforeCode: [ ...beforeCode, exported() ], afterCode,
  })
  return { label, bytes, trap, expected, observations }
}

// These bit patterns neighbor the unsigned and signed arithmetic boundaries.
function edgeWords(width) {
  const high = minimumSignedBits(width)
  const all = mask(width)
  return [0n, 1n, 2n, 3n, high - 1n, high, high + 1n, all - 1n, all,
    all / 3n, all ^ (all / 3n)]
}

// This returns one result per operand tuple and keeps each module's fuel small.
function numericBatches(label, op, operandTypes, resultType, tuples) {
  const batchSize = 64
  const cases = []
  for (let offset = 0; offset < tuples.length; offset += batchSize) {
    const batch = tuples.slice(offset, offset + batchSize)
    const instructions = batch.flatMap((operands) => [
      ...operands.flatMap((bits, index) => push(operandTypes[index], bits)), op,
    ])
    cases.push(fixture(`${label} operands ${offset} through ${offset + batch.length - 1}`, instructions, {
      results: batch.map(() => resultType), observations: batch.length,
    }))
  }
  return cases
}

// This tests both signs and widths of division and remainder, including traps.
function divisionCases() {
  const cases = []
  for (const valueType of [i32, i64]) {
    const width = wordWidth(valueType)
    const first = valueType === i32 ? 0x6d : 0x7f
    const edges = edgeWords(width)
    const random = Array.from({ length: 64 }, () => [randomBits(width), randomBits(width)])
    const smallDivisors = Array.from({ length: 32 }, (_, index) => [
      randomBits(width), BigInt.asUintN(width, BigInt(index % 16 - 8)),
    ])
    const pairs = [...edges.flatMap((left) => edges.map((right) => [left, right])), ...random, ...smallDivisors]
    for (const [index, operation] of ['div_s', 'div_u', 'rem_s', 'rem_u'].entries()) {
      const op = first + index
      const label = `i${width}.${operation}`
      const overflows = (left, right) => index === 0 && left === minimumSignedBits(width) && right === mask(width)
      const returning = pairs.filter(([left, right]) => right !== 0n && !overflows(left, right))
      cases.push(...numericBatches(label, op, [valueType, valueType], valueType, returning))
      for (const dividend of [0n, 1n, minimumSignedBits(width), mask(width), randomBits(width)]) {
        cases.push(fixture(`${label} divides ${dividend} by zero`,
          [ ...push(valueType, dividend), ...push(valueType, 0), op ],
          { results: [valueType], trap: 'INTEGER-DIVIDE-BY-ZERO' }))
      }
      if (index === 0) {
        cases.push(fixture(`${label} least integer by minus one`,
          [ ...push(valueType, minimumSignedBits(width)), ...push(valueType, -1), op ],
          { results: [valueType], trap: 'INTEGER-OVERFLOW' }))
      }
      if (index === 2) {
        cases.push(fixture(`${label} least integer by minus one is zero`,
          [ ...push(valueType, minimumSignedBits(width)), ...push(valueType, -1), op ],
          { results: [valueType], expected: [valueType === i32 ? 0 : 0n] }))
      }
    }
  }
  return cases
}

// This samples zero bits, isolated bits and masked shift counts.
function countAndShiftCases() {
  const cases = []
  for (const valueType of [i32, i64]) {
    const width = wordWidth(valueType)
    const edges = edgeWords(width)
    const bits = Array.from({ length: width }, (_, position) => 1n << BigInt(position))
    const unary = [...edges, ...bits, ...bits.map((bit) => mask(width) ^ bit),
      ...Array.from({ length: 48 }, () => randomBits(width))].map((value) => [value])
    const firstCount = valueType === i32 ? 0x67 : 0x79
    for (const [index, operation] of ['clz', 'ctz', 'popcnt'].entries()) {
      cases.push(...numericBatches(`i${width}.${operation}`, firstCount + index, [valueType], valueType, unary))
    }
    const firstShift = valueType === i32 ? 0x74 : 0x86
    const counts = [0n, 1n, BigInt(width - 1), BigInt(width), BigInt(width + 1),
      BigInt(2 * width - 1), BigInt(2 * width), BigInt(2 * width + 1),
      minimumSignedBits(width), mask(width)]
    const tuples = [...edges.flatMap((value) => counts.map((count) => [value, count])),
      ...Array.from({ length: 64 }, () => [randomBits(width), randomBits(width)])]
    for (const [index, operation] of ['shl', 'shr_s', 'shr_u', 'rotl', 'rotr'].entries()) {
      cases.push(...numericBatches(`i${width}.${operation}`, firstShift + index, [valueType, valueType],
        valueType, tuples))
    }
  }
  return cases
}

// This varies both the sign field and the bits discarded by a conversion.
function conversionCases() {
  const operations = [
    [0xa7, i64, i32, 32, 'i32.wrap_i64'],
    [0xac, i32, i64, 32, 'i64.extend_i32_s'],
    [0xad, i32, i64, 32, 'i64.extend_i32_u'],
    [0xc0, i32, i32, 8, 'i32.extend8_s'],
    [0xc1, i32, i32, 16, 'i32.extend16_s'],
    [0xc2, i64, i64, 8, 'i64.extend8_s'],
    [0xc3, i64, i64, 16, 'i64.extend16_s'],
    [0xc4, i64, i64, 32, 'i64.extend32_s'],
  ]
  return operations.flatMap(([op, operand, result, sourceWidth, label]) => {
    const width = wordWidth(operand)
    const highBits = mask(width) ^ mask(sourceWidth)
    const edges = edgeWords(sourceWidth)
    const tuples = [...edgeWords(width), ...edges, ...edges.map((value) => highBits | value),
      ...Array.from({ length: 48 }, () => randomBits(width))].map((value) => [value])
    return numericBatches(label, op, [operand], result, tuples)
  })
}

// This declares each memory32 with its minimum and optional maximum.
function memorySection(limits) {
  return section(5, vector(limits.map(([minimum, maximum]) => maximum === undefined
    ? [0, ...uleb(minimum)]
    : [1, ...uleb(minimum), ...uleb(maximum)])))
}

// This places the same initial bytes in the model and reference memories.
function activeData(segments) {
  return section(11, vector(segments.map(([index, address, bytes]) => [
    ...(index === 0 ? [0] : [2, ...uleb(index)]), ...push(i32, address), end, ...vector(bytes),
  ])))
}

// This encodes an implicit memory zero or an explicit memory32 memarg.
function memarg(alignment, offset = 0, index = 0) {
  return index === 0
    ? [alignment, ...uleb(offset)]
    : [alignment | 64, ...uleb(index), ...uleb(offset)]
}

const readByte = (address, index = 0) => [...push(i32, address), 0x2d, ...memarg(0, 0, index)]
const memoryTrap = 'MEMORY-OUT-OF-BOUNDS'
const caseTrap = (options, trap = memoryTrap) => ({ ...options, trap })

// This puts every integer load and store at the last fitting byte range.
function accessCases() {
  const cases = []
  const endBytes = Array.from({ length: 16 }, () => Number(randomWord() & 255n))
  endBytes[15] = 0x80
  const options = {
    beforeCode: [memorySection([[1], [1]])],
    afterCode: [activeData([[0, page - endBytes.length, endBytes],
      [1, page - endBytes.length, endBytes.map((value) => value ^ 0xff)]])],
  }
  for (const [op, valueType, alignment] of memoryLoads) {
    const last = page - (1 << alignment)
    const result = { ...options, results: [valueType] }
    const label = `load ${op.toString(16)}`
    cases.push(fixture(`${label} last fitting range`,
      [...push(i32, last - 1), op, ...memarg(alignment, 1)], result))
    cases.push(fixture(`${label} last fitting range in memory one`,
      [...push(i32, last), op, ...memarg(alignment, 0, 1)], result))
    cases.push(fixture(`${label} one byte past its bound`,
      [...push(i32, last + 1), op, ...memarg(alignment)], caseTrap(result)))
    cases.push(fixture(`${label} effective address above 2^32`,
      [...push(i32, -1), op, ...memarg(alignment, 2)], caseTrap(result)))
  }
  for (const [op, valueType, alignment] of memoryStores) {
    const size = 1 << alignment
    const last = page - size
    const value = push(valueType, randomBits(wordWidth(valueType)))
    const label = `store ${op.toString(16)}`
    const readback = (index) => Array.from({ length: size + 1 },
      (_, n) => readByte(last - 1 + n, index)).flat()
    const results = Array(size + 1).fill(i32)
    cases.push(fixture(`${label} last fitting range and neighbor`,
      [...push(i32, last - 1), ...value, op, ...memarg(alignment, 1), ...readback(0)],
      { ...options, results }))
    cases.push(fixture(`${label} last fitting range in memory one`,
      [...push(i32, last), ...value, op, ...memarg(alignment, 0, 1), ...readback(1)],
      { ...options, results }))
    cases.push(fixture(`${label} one byte past its bound`,
      [...push(i32, last + 1), ...value, op, ...memarg(alignment)], caseTrap(options)))
    cases.push(fixture(`${label} effective address exactly 2^32`,
      [...push(i32, -1), ...value, op, ...memarg(alignment, 1)], caseTrap(options)))
    cases.push(fixture(`${label} effective address above 2^32`,
      [...push(i32, -1), ...value, op, ...memarg(alignment, 2)], caseTrap(options)))
  }
  return cases
}

const memorySize = (index = 0) => [0x3f, ...uleb(index)]
const memoryGrow = (amount, index = 0) => [...push(i32, amount), 0x40, ...uleb(index)]

// This observes growth results, current sizes, and initial and newly added bytes.
function growthCases() {
  return [
    fixture('memory size, grow success, zero grow and declared-limit refusal', [
      ...memorySize(), ...memoryGrow(1), ...memorySize(),
      ...readByte(page - 1), ...readByte(page),
      ...memoryGrow(0), ...memoryGrow(2), ...memoryGrow(-1), ...memorySize(),
    ], {
      results: Array(9).fill(i32), beforeCode: [memorySection([[1, 2]])],
      afterCode: [activeData([[0, page - 1, [0x99]]])],
      expected: [1, 1, 2, 0x99, 0, 2, -1, -1, 2], observations: 9,
    }),
    fixture('growth from zero with independent memory indices', [
      ...memorySize(), ...memorySize(1), ...memoryGrow(1, 1),
      ...memorySize(), ...memorySize(1), ...memoryGrow(1), ...memorySize(),
    ], {
      results: Array(7).fill(i32), beforeCode: [memorySection([[0, 0], [0, 1]])],
      expected: [0, 0, 0, 0, 1, -1, 0], observations: 7,
    }),
  ]
}

const memoryFill = (address, value, size, index = 0) => [
  ...i32s(address, value, size), 0xfc, 11, ...uleb(index),
]
const memoryCopy = (dst, src, count, dstIndex = 0, srcIndex = 0) => [
  ...i32s(dst, src, count), 0xfc, 10, ...uleb(dstIndex), ...uleb(srcIndex),
]

// This checks both sides of the half-open bounds of bulk memory operations.
function bulkCases() {
  const options = {
    beforeCode: [memorySection([[1], [1]])],
    afterCode: [activeData([[0, page - 8, [1, 2, 3, 4, 5, 6, 7, 8]],
      [1, page - 4, [0x11, 0x22, 0x33, 0x44]]])],
  }
  return [
    fixture('fill of zero bytes at the exclusive endpoint', memoryFill(page, 0x9876, 0), options),
    fixture('fill of zero bytes past the exclusive endpoint', memoryFill(page + 1, 0, 0), caseTrap(options)),
    fixture('fill ending at the exclusive endpoint', [
      ...memoryFill(page - 2, 0x9876, 2), ...readByte(page - 3), ...readByte(page - 2), ...readByte(page - 1),
    ], { ...options, results: [i32, i32, i32] }),
    fixture('fill with a length larger than memory', memoryFill(0, 0, -1), caseTrap(options)),
    fixture('fill crossing the bound', memoryFill(page - 1, 0x80, 2), caseTrap(options)),
    fixture('copy of zero bytes at both exclusive endpoints', memoryCopy(page, page, 0, 1, 0), options),
    fixture('copy of zero bytes past its source', memoryCopy(page, page + 1, 0), caseTrap(options)),
    fixture('copy of zero bytes past its destination', memoryCopy(page + 1, page, 0), caseTrap(options)),
    fixture('copy crossing its source bound', memoryCopy(0, page - 1, 2), caseTrap(options)),
    fixture('copy crossing its destination bound', memoryCopy(page - 1, 0, 2), caseTrap(options)),
    fixture('overlap to higher addresses at the bound', [
      ...memoryCopy(page - 4, page - 6, 4),
      ...Array.from({ length: 8 }, (_, index) => readByte(page - 8 + index)).flat(),
    ], { ...options, results: Array(8).fill(i32) }),
    fixture('overlap to lower addresses at the bound', [
      ...memoryCopy(page - 6, page - 4, 4),
      ...Array.from({ length: 8 }, (_, index) => readByte(page - 8 + index)).flat(),
    ], { ...options, results: Array(8).fill(i32) }),
    fixture('cross-memory copy ending at both bounds', [
      ...memoryCopy(page - 4, page - 4, 4, 0, 1),
      ...push(i32, page - 4), 0x28, ...memarg(2),
    ], { ...options, results: [i32] }),
  ]
}

const localGet = (index) => [0x20, ...uleb(index)]
const localSet = (index) => [0x21, ...uleb(index)]
const call = (index) => [0x10, ...uleb(index)]

// This checks that a branch table selects its default for every large selector.
function branchTableCases() {
  return [0, 1, 2, 0x80000000, 0xffffffff].map((selector) => fixture(`branch table selector ${selector}`, [
    0x02, ...uleb(1), ...push(i32, 13), ...push(i64, 17), ...push(i32, selector),
    0x0e, ...vector([[0], [1]]), 1, end, ...push(i64, 5), 0x7c,
  ], {
    results: [i32, i64], additionalTypes: [type([], [i32, i64])],
    expected: [13, selector === 0 ? 22n : 17n],
  }))
}

// This checks that block inputs, loop branch inputs, and result orders differ.
function structuredCases() {
  const parameters = [i32, i64]
  const results = [i64, i32, i64]
  const locals = [[1, i32], [1, i64]]
  const options = { results, locals, additionalTypes: [type(parameters, results)] }
  const saveInputs = [...localSet(1), ...localSet(0)]
  const resultFromInputs = [...localGet(1), ...localGet(0), ...push(i64, 99)]
  return [
    fixture('block with a saved outer operand and several results', [
      ...push(i32, 5), ...push(i32, -6), ...push(i64, 17), 0x02, 1,
      ...saveInputs, ...resultFromInputs, end,
    ], { ...options, results: [i32, ...results], expected: [5, 17n, -6, 99n] }),
    ...[1, 2, 5, 17].map((iterations) => fixture(`loop with two branch inputs and three results (${iterations})`, [
      ...push(i32, iterations), ...push(i64, 23), 0x03, 1, ...saveInputs,
      ...localGet(0), ...push(i32, 1), 0x6b, 0x22, 0,
      ...localGet(1), ...push(i64, 7), 0x7c, ...localGet(0), 0x0d, 0,
      ...saveInputs, ...resultFromInputs, end,
    ], { ...options, expected: [23n + 7n * BigInt(iterations), 0, 99n] })),
    ...[0, 1, 0xffffffff].map((condition) => fixture(`if with parameters and three results (${condition})`, [
      ...push(i32, -8), ...push(i64, 29), ...push(i32, condition), 0x04, 1,
      ...saveInputs, ...resultFromInputs, 0x05,
      ...saveInputs, ...localGet(1), ...push(i64, -5), 0x7c,
      ...localGet(0), ...push(i64, -1), end,
    ], { ...options, expected: condition ? [29n, -8, 99n] : [24n, -8, -1n] })),
    fixture('unreachable in the selected arm', [0x41, 1, 0x04, 0x40, 0x00, end], { trap: 'UNREACHABLE' }),
  ]
}

// This checks the missing element, signature mismatch, and table bound cases.
function indirectCases() {
  const table = section(4, vector([[0x70, 0, 2]]))
  const elements = section(9, vector([[0, ...push(i32, 0), end, ...vector([[1]])]]))
  return [
    ['matching entry', 0, i32, undefined],
    ['missing element', 1, i32, 'INDIRECT-CALL-NULL'],
    ['mismatched type', 0, i64, 'INDIRECT-CALL-TYPE-MISMATCH'],
    ['out-of-bounds selector', 2, i32, 'TABLE-OUT-OF-BOUNDS'],
  ].map(([label, selector, calleeResult, trap]) => ({
    label: `call_indirect ${label}`,
    trap,
    observations: 1,
    bytes: wasm([
      section(1, vector([type([], [i32]), type([], [calleeResult])])),
      section(3, vector([[0], [1]])), table, exported(), elements,
      section(10, vector([
        body([...push(i32, selector), 0x11, 0, 0]), body(push(calleeResult, 81)),
      ])),
    ]),
  }))
}

// The first global counts entered activations. The second is the number
// of calls still requested, including the current activation on entry.
function recursionModule(requested) {
  const globals = section(6, vector([
    [i32, 1, ...push(i32, 0), end], [i32, 1, ...push(i32, requested), end],
  ]))
  return oneFunction([
    0x23, 0, ...push(i32, 1), 0x6a, 0x24, 0,
    0x23, 1, ...push(i32, 1), 0x6b, 0x24, 1,
    0x23, 1, 0x04, 0x40, ...call(0), drop, end, 0x23, 0,
  ], {
    results: [i32], beforeCode: [globals, exported(
      [...name('counter'), 3, 0], [...name('remaining'), 3, 1],
    )],
  })
}

// This uses the published checker format for raw integer result bits.
function integerRecord(values, prefix = 'R') {
  const result = Buffer.alloc(1 + 9 * values.length)
  result[0] = prefix.charCodeAt(0)
  for (const [index, value] of values.entries()) {
    const offset = 1 + 9 * index
    const width = typeof value === 'bigint' ? 64 : 32
    result[offset] = width
    result.writeBigUInt64LE(BigInt.asUintN(width, BigInt(value)), offset + 1)
  }
  return result
}

// This runs one bounded simulator process and returns its observation.
function model(checker, bytes) {
  const run = spawnSync(checker, [], { input: bytes, timeout: 15000, maxBuffer: 1 << 20 })
  if (run.error) throw run.error
  assert.equal(run.status, 0, run.stderr.toString())
  assert.equal(run.stderr.length, 0, run.stderr.toString())
  return run.stdout
}

// This compares raw values and checks the model's precise trap reason.
function compare(checker, { bytes, trap, expected }) {
  assert.ok(WebAssembly.validate(bytes), 'Node did not validate the fixture')
  const { check } = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports
  const output = model(checker, bytes)
  if (trap) {
    assert.throws(check, WebAssembly.RuntimeError)
    assert.equal(output.toString(), 'T' + trap)
    return
  }
  const result = check()
  const values = Array.isArray(result) ? result : result === undefined ? [] : [result]
  if (expected) assert.deepEqual(values, expected)
  assert.deepEqual(output, integerRecord(values))
}

// This samples the same engine invocation site on the two sides of its limit.
function referenceDepth(exports, requested) {
  exports.counter.value = 0
  exports.remaining.value = requested
  try {
    return { exhausted: false, count: exports.check() }
  } catch (error) {
    if (!(error instanceof RangeError) || !/call stack/i.test(error.message)) throw error
    return { exhausted: true, count: exports.counter.value }
  }
}

// This selects the measured engine limit explicitly in the model's request.
function compareRecursion(checker) {
  const requested = 1000000
  const reference = new WebAssembly.Instance(new WebAssembly.Module(recursionModule(requested))).exports
  const measured = referenceDepth(reference, requested)
  assert.ok(measured.exhausted, 'Node did not exhaust its call stack')
  assert.ok(measured.count > 1 && measured.count < 50000, 'Node depth is outside the comparison budget')
  const depth = measured.count
  const header = Buffer.alloc(4)
  header.writeUInt32LE(depth)
  for (const count of [depth - 1, depth, depth + 1, requested]) {
    const exhausted = count > depth
    const expected = Math.min(count, depth)
    assert.deepEqual(referenceDepth(reference, count), { exhausted, count: expected })
    const output = model(checker, Buffer.concat([header, recursionModule(count)]))
    assert.deepEqual(output, exhausted ? integerRecord([depth, depth], 'E') : integerRecord([expected]))
  }
  const zero = model(checker, Buffer.concat([Buffer.alloc(4), recursionModule(1)]))
  assert.deepEqual(zero, integerRecord([0, 0], 'E'))
  console.log(`Node stopped at call depth ${depth}. The configured model matched all four boundary calls.`)
}

const [checker, limitChecker] = process.argv.slice(2)
if (!checker || !limitChecker) {
  throw new Error('Usage: node --liftoff-only --stack-size=512 isa/wasm/check-execution-edges.mjs CHECKER LIMIT-CHECKER')
}

const specimens = [
  ...divisionCases(), ...countAndShiftCases(), ...conversionCases(),
  ...accessCases(), ...growthCases(), ...bulkCases(),
  ...branchTableCases(), ...structuredCases(), ...indirectCases(),
]
let failures = 0
let observations = 0
for (const specimen of specimens) {
  try {
    compare(checker, specimen)
    observations += specimen.observations
  } catch (error) {
    failures++
    console.error(`${specimen.label}\n${specimen.bytes.toString('hex')}\n${error.message}`)
  }
}
try {
  compareRecursion(limitChecker)
} catch (error) {
  failures++
  console.error(`Call stack comparison\n${error.message}`)
}
console.log(`${observations} observations across ${specimens.length} modules with Node ${process.versions.node}` +
  ` and seed 0x${seed.toString(16)}. Failures ${failures}.`)
if (failures) process.exitCode = 1
