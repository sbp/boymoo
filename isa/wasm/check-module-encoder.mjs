import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { moduleValidationCases } from './check-module.mjs'

// This uses the model to decode and then encode a binary module.
function encode(checker, bytes, label) {
  const child = spawnSync(checker, [], { input: bytes, timeout: 10000, maxBuffer: 1 << 24 })
  if (child.error) throw new Error(label + ': ' + child.error.message, { cause: child.error })
  assert.equal(child.status, 0, label + ': ' + child.stderr.toString())
  assert.equal(child.stdout.subarray(0, 1).toString(), 'O', label + ' encoder status')
  return child.stdout.subarray(1)
}

// This compares the encoded bytes and Node's module observations.
function check(checker, fixture) {
  const { label, bytes } = fixture
  const original = new WebAssembly.Module(bytes)
  const encoded = encode(checker, bytes, label)
  const roundTrip = new WebAssembly.Module(encoded)
  assert.deepEqual(WebAssembly.Module.imports(roundTrip), WebAssembly.Module.imports(original),
    label + ' imports')
  assert.deepEqual(WebAssembly.Module.exports(roundTrip), WebAssembly.Module.exports(original),
    label + ' exports')
  for (const name of ['', 'name']) {
    assert.deepEqual(WebAssembly.Module.customSections(roundTrip, name).map((section) => Buffer.from(section)),
      WebAssembly.Module.customSections(original, name).map((section) => Buffer.from(section)),
      label + ' custom sections')
  }
  assert.deepEqual(encode(checker, encoded, label), encoded, label + ' encoding idempotence')
}

const [, , checker, ...paths] = process.argv
if (!checker) throw new Error('Usage: node isa/wasm/check-module-encoder.mjs CHECKER [MODULE ...]')
const fixtures = [
  ...moduleValidationCases().filter(({ status }) => status === 'O'),
  ...paths.map((path) => ({ label: path, bytes: readFileSync(path) })),
]
for (const fixture of fixtures) check(checker, fixture)
console.log('Encoded and checked ' + fixtures.length + ' modules against Node ' + process.versions.node + '.')
