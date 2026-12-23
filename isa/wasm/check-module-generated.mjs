import { spawnSync } from 'node:child_process'
import { performance } from 'node:perf_hooks'
import {
  i32, i64, end, drop, uleb, vector, section, constant, oneFunction,
  memories, numericGroups, memoryLoads, memoryStores,
} from './module-test-binary.mjs'

const seed = 0x6f4a1c2d
const types = [i32, i64]

// This returns a repeatable stream of unsigned words.
function generator(initial) {
  let word = initial >>> 0
  return () => {
    word ^= word << 13
    word ^= word >>> 17
    word ^= word << 5
    return word >>> 0
  }
}

// This picks an item from a nonempty list.
function choose(items, next) {
  return items[next() % items.length]
}

// This gives an arbitrary signed bit pattern of the requested type.
function integerLiteral(type, next) {
  if (type === i32) return next() | 0
  return BigInt.asIntN(64, (BigInt(next()) << 32n) | BigInt(next()))
}

// This encodes an integer memory argument with its selected memory index.
function memarg(alignment, memory, offset, explicit) {
  return explicit || memory !== 0
    ? [...uleb(alignment | 64), ...uleb(memory), ...uleb(offset)]
    : [...uleb(alignment), ...uleb(offset)]
}

// This builds an expression with no input operands and exactly one result.
function expression(result, depth, context, next) {
  const locals = context.localTypes.flatMap((type, index) => type === result ? [index] : [])
  const globals = context.globals.flatMap(({ type }, index) => type === result ? [index] : [])
  const make = (type) => expression(type, depth - 1, context, next)
  const choice = next() % (depth === 0 ? 3 : 11)
  switch (choice) {
    case 1:
      if (locals.length) return [0x20, ...uleb(choose(locals, next))]
      break
    case 2:
      if (globals.length) return [0x23, ...uleb(choose(globals, next))]
      break
    case 3: {
      const [first, last, args] = choose(numericGroups.filter(([, , , results]) => results[0] === result), next)
      return [...args.flatMap(make), first + next() % (last - first + 1)]
    }
    case 4: {
      const [op, , bound] = choose(memoryLoads.filter(([, type]) => type === result), next)
      return [...make(i32), op, ...memarg(next() % (bound + 1), next() % context.memoryCount,
        next() % 256, Boolean(next() & 1))]
    }
    case 5:
      return [0x02, result, ...make(result), end]
    case 6:
      return [...make(i32), 0x04, result, ...make(result), 0x05, ...make(result), end]
    case 7:
      return [...make(result), ...make(result), ...make(i32), 0x1c, 1, result]
    case 8:
      return [0x02, result, ...make(result), ...make(i32), 0x0d, 0, end]
    case 9:
      return [0x02, result, ...make(result), ...make(i32), 0x0e, 1, 0, 0, end]
    case 10:
      return [0x03, result, ...make(result), end]
  }
  return constant(result, integerLiteral(result, next))
}

// This chooses function, local, global and memory declarations.
function functionContext(next) {
  const parameters = Array.from({ length: next() % 5 }, () => choose(types, next))
  const locals = Array.from({ length: 1 + next() % 4 },
    () => [1 + next() % 5, choose(types, next)])
  const localTypes = [...parameters, ...locals.flatMap(([count, type]) => Array(count).fill(type))]
  const globals = Array.from({ length: 2 + next() % 3 }, (_, index) => ({
    type: choose(types, next), mutable: index !== 0,
  }))
  const memoryCount = 1 + next() % 2
  const results = Array.from({ length: next() % 3 }, () => choose(types, next))
  const beforeCode = [
    memories(memoryCount),
    section(6, vector(globals.map(({ type, mutable }) =>
      [type, Number(mutable), ...constant(type, integerLiteral(type, next)), end]))),
  ]
  return { parameters, locals, localTypes, globals, memoryCount, results, beforeCode }
}

// This balances the operands of variable writes, a store and result expressions.
function validBody(context, next) {
  const local = next() % context.localTypes.length
  const global = 1 + next() % (context.globals.length - 1)
  const [store, storedType, alignment] = choose(memoryStores, next)
  const depth = 2 + next() % 4
  return [
    ...expression(context.localTypes[local], depth, context, next), 0x21, ...uleb(local),
    ...expression(context.globals[global].type, depth, context, next), 0x24, ...uleb(global),
    ...expression(i32, depth, context, next),
    ...expression(storedType, depth, context, next),
    store, ...memarg(next() % (alignment + 1), next() % context.memoryCount,
      next() % 256, Boolean(next() & 1)),
    ...context.results.flatMap((type) => expression(type, depth, context, next)),
  ]
}

// Each mutation adds one typing violation. The section and body lengths are
// written from the resulting bytes. Names identify the relevant Core rule.
function cases(number, next) {
  const context = functionContext(next)
  const body = validBody(context, next)
  const blockDepth = 1 + next() % 7
  const [load, , alignment] = choose(memoryLoads, next)
  const variants = [
    ['valid', true, [], 'Every expression leaves its declared integer results.'],
    ['stack underflow', false, [drop], 'drop requires one operand at the reachable function entry.'],
    ['surplus stack value', false, constant(i32, 9), 'The function ends with exactly its result types.'],
    ['integer operand type', false, [...constant(i64, 9), 0x67, drop],
      'i32.clz requires i32 on the reachable operand stack.'],
    ['branch label depth', false, [
      ...Array.from({ length: blockDepth }, () => [0x02, 0x40]).flat(),
      0x0c, ...uleb(blockDepth + 1 + next() % 4), ...Array(blockDepth).fill(end),
    ], 'br requires a defined label, counting the implicit function label.'],
    ['local index', false, [0x20, ...uleb(context.localTypes.length + next() % 7), drop],
      'local.get requires an index from parameters and declared locals.'],
    ['global index', false, [0x23, ...uleb(context.globals.length + next() % 7), drop],
      'global.get requires a defined global type.'],
    ['load alignment', false, [
      ...constant(i32), load, ...memarg(alignment + 1, next() % context.memoryCount,
        next() % 256, Boolean(next() & 1)), drop,
    ], 'The load alignment exponent cannot exceed the storage width bound.'],
    ['memory index', false, [
      ...constant(i32), load, ...memarg(alignment, context.memoryCount + next() % 5, 0, true), drop,
    ], 'The indexed load requires a defined memory.'],
    ['immutable global', false, [
      ...constant(context.globals[0].type), 0x24, 0,
    ], 'global.set requires a mutable global.'],
    ['else result type', false, [
      ...constant(i32, 1), 0x04, i32, ...constant(i32), 0x05, ...constant(i64), end, drop,
    ], 'Both arms of if must produce the block result type.'],
  ]
  return variants.map(([kind, accept, prefix, rule]) => ({
    number, kind, accept, rule, bytes: oneFunction([...prefix, ...body], context),
  }))
}

// This obtains the model verdict without running a generated function.
function modelStatus(checker, bytes) {
  const child = spawnSync(checker, [], { input: bytes, timeout: 5000, maxBuffer: 1 << 20 })
  if (child.error) throw child.error
  if (child.status !== 0) throw new Error('Module checker: ' + child.stderr.toString())
  return child.stdout.subarray(0, 1).toString()
}

// This includes a reference diagnostic only for a disagreement.
function referenceRejection(bytes) {
  try {
    new WebAssembly.Module(bytes)
    return null
  } catch (error) {
    return error.message
  }
}

const checker = process.argv[2]
if (!checker) throw new Error('Usage: node isa/wasm/check-module-generated.mjs CHECKER')
const next = generator(seed)
const started = performance.now()
let count = 0
let conflicts = 0
for (let number = 0; number < 256; number++) {
  for (const { kind, accept, rule, bytes } of cases(number, next)) {
    if (performance.now() - started > 240000) throw new Error('Comparison exceeded four minutes')
    count++
    const node = WebAssembly.validate(bytes)
    const model = modelStatus(checker, bytes)
    if (node !== accept || model !== (accept ? 'O' : 'I')) {
      conflicts++
      console.error(JSON.stringify({
        seed: seed.toString(16), number, kind, rule,
        coreAccepts: accept, nodeAccepts: node, modelStatus: model,
        nodeRejection: node ? null : referenceRejection(bytes), bytes: bytes.toString('hex'),
      }))
    }
  }
}
const seconds = ((performance.now() - started) / 1000).toFixed(2)
console.log('Compared ' + count + ' modules from seed ' + seed.toString(16) + ' with Node ' +
  process.versions.node + ' in ' + seconds + ' s. Disagreements: ' + conflicts + '.')
if (conflicts) process.exitCode = 1
