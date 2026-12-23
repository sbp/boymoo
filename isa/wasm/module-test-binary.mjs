export const i32 = 0x7f
export const i64 = 0x7e
export const end = 0x0b
export const drop = 0x1a
export const nop = 0x01

// This encodes a natural number in unsigned little-endian base 128.
export function uleb(number) {
  const value = BigInt(number)
  return value < 128n ? [Number(value)] : [Number(value & 127n) | 128, ...uleb(value >> 7n)]
}

// This encodes an integer in signed little-endian base 128.
export function sleb(number) {
  const value = BigInt(number)
  const byte = Number(value & 127n)
  const high = value >> 7n
  const last = high === 0n && byte < 64 || high === -1n && byte >= 64
  return last ? [byte] : [byte | 128, ...sleb(high)]
}

// This prefixes a vector of encodings with its element count.
export function vector(items) {
  return [...uleb(items.length), ...items.flat()]
}

// This prefixes a UTF-8 name with its byte count.
export function name(text) {
  return vector([...Buffer.from(text, 'utf8')])
}

// This frames a section with its identifier and byte count.
export function section(id, bytes) {
  return [id, ...vector(bytes)]
}

// This frames a binary module.
export function wasm(sections = []) {
  return Buffer.from([0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat()])
}

// This encodes a function type from its parameters and results.
export function type(parameters = [], results = []) {
  return [0x60, ...vector(parameters), ...vector(results)]
}

// This encodes one function body with its local declarations.
export function body(instructions, locals = []) {
  const declarations = locals.map(([count, valueType]) => [...uleb(count), valueType])
  return vector([...vector(declarations), ...instructions, end])
}

// This encodes an integer constant.
export function constant(valueType, number = 0) {
  return [valueType === i32 ? 0x41 : 0x42, ...sleb(number)]
}

// This assembles a module with one function and optional context sections.
export function oneFunction(instructions, {
  parameters = [], results = [], locals = [], additionalTypes = [],
  imports = [], beforeCode = [], afterCode = [],
} = {}) {
  return wasm([
    section(1, vector([type(parameters, results), ...additionalTypes])),
    ...imports, section(3, [1, 0]), ...beforeCode,
    section(10, vector([body(instructions, locals)])), ...afterCode,
  ])
}

// This declares the given number of memory32 instances, each with one page.
export function memories(count) {
  return section(5, vector(Array.from({ length: count }, () => [0, 1])))
}

// These are the integer opcode intervals and their operand and result types.
export const numericGroups = [
  [0x45, 0x45, [i32], [i32]],
  [0x46, 0x4f, [i32, i32], [i32]],
  [0x50, 0x50, [i64], [i32]],
  [0x51, 0x5a, [i64, i64], [i32]],
  [0x67, 0x69, [i32], [i32]],
  [0x6a, 0x78, [i32, i32], [i32]],
  [0x79, 0x7b, [i64], [i64]],
  [0x7c, 0x8a, [i64, i64], [i64]],
  [0xa7, 0xa7, [i64], [i32]],
  [0xac, 0xad, [i32], [i64]],
  [0xc0, 0xc1, [i32], [i32]],
  [0xc2, 0xc4, [i64], [i64]],
]

// Each entry gives an integer memory opcode, the value type and alignment.
export const memoryLoads = [
  [0x28, i32, 2], [0x29, i64, 3],
  [0x2c, i32, 0], [0x2d, i32, 0], [0x2e, i32, 1], [0x2f, i32, 1],
  [0x30, i64, 0], [0x31, i64, 0], [0x32, i64, 1], [0x33, i64, 1],
  [0x34, i64, 2], [0x35, i64, 2],
]
export const memoryStores = [
  [0x36, i32, 2], [0x37, i64, 3],
  [0x3a, i32, 0], [0x3b, i32, 1], [0x3c, i64, 0], [0x3d, i64, 1], [0x3e, i64, 2],
]
