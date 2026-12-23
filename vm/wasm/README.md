# WebAssembly and WASI preview 1

Run these commands from the repository root. On 2026-12-23 both WASI
engines wrote `ihgfedcba` to standard output and `wasm instructions 61
peak-bytes 424` to standard error. The inspector accepted the file. On
2026-12-23 the two test commands passed 29 and 12 modules respectively,
including repeated tail arguments, deep calls, collection, arithmetic and
refusal. The twelve numeric modules checked 7,196 results. Each comparison
branches to a trap on failure. On 2026-12-23 the last command measured
12,908 canonical bytes of Gamma, of which 1,932 are `enter.gamma`. See
`vm/runtime/README.md` for the shared code and its sizes.

```sh
mkdir -p build/vm/wasm
p=build/vm/wasm/reverse.wasm
sh vm/build.sh wasm vm/resource/reverse.vm "$p"
printf abcdefghi | node --no-warnings vm/wasm/run.mjs "$p"
printf abcdefghi | wasmedge "$p"
wasm-validate "$p"
python3 -B vm/test-fast.py --target wasm
python3 -B vm/test-fast.py --target wasm --arithmetic --registers
grep -h '^brnil 2 ' build/vm/fast-tests/wasm/arithmetic-*.vm \
                    build/vm/fast-tests/wasm/register-*.vm | wc -l
python3 -B vm/tools/count.py vm/wasm/*.gamma
```

## From module to bytes

The build takes a well-formed Kestrel module and an output path.
The [bootstrap](../README.md#building-from-the-seeds) has compiled the
Gamma runtime for WebAssembly and the Gamma emitter for the build host.
The emitter reads the runtime template followed by the module.
The sole run-time file is the resulting WASI command.

* `bytes.gamma` emits opcodes, immediates and memory offsets. It emits
  signed LEB128 for integer constants and unsigned LEB128 for indices.
  Section and body lengths occupy five bytes each so they can be filled
  once their final sizes are known.
* `blocks.gamma` assigns a typed function and a positive table slot to
  each basic block. The function takes no arguments and returns the
  next slot as an i64. Zero signals completion. The generated gate calls
  these functions in a loop with `call_indirect`. Each loop iteration
  ends with the callee already returned. Recursion in Kestrel therefore
  uses the guest stack in linear memory with bounded WebAssembly call
  depth.
* `ops.gamma` specializes tagged arithmetic, comparison, equality,
  projections and pairs. Equality that it cannot decide and arithmetic
  that it begins and cannot finish call `enter` with the address of the
  operand record and the operands. Any other case, such as a reciprocal,
  calls `slow` with the address. An odd address requests only a collection
  check, for a pair or a result of arithmetic that is already in place.
  The generated code selects each successor and charges the whole block
  exactly once.
* `enter.gamma` is not part of the emitter but of the runtime, for
  WebAssembly alone. Its procedure `enter` calls `small` or `same`, stores
  the result and calls `slow` for a collection if one is due. `small` has
  its own [short way](../FAST.md#integers-of-one-and-two-limbs) for
  integers of one or two limbs, in three words in two's complement, and
  leaves the rest to `arithmetic`.
* `link.gamma` preserves the type, import, memory and export sections. It
  extends the function and code vectors, replaces the gate body, inserts
  the function table and active elements, and adds a data segment holding
  the initialized header, constant pool and module records. It also writes
  a body of its own over that of the runtime procedure `nrow`, the loop
  over the limbs of integers, which stays the definition. An engine can
  keep the variables of both in registers, but Gamma has no unsigned
  comparison, and with one the carries take less. The source is
  [nrow.wat](routines/nrow.wat). `sh vm/native/routines.sh wasm` compares
  it with the emitter's bytes, for which it needs `wat2wasm`.

The emitter depends on the bootstrap layout, and refuses a runtime with
another checksum than the one it was written for. Three WASI imports
precede `_start` and two character helpers. Function 6 is the first Gamma
procedure, `gate`. Function 24 is `sample` and function 26 `nrow`. The two
last functions of the template are `slow` and `main`, and `enter` is the
fifth from the end. Type 5 is the block signature. A memory instruction
uses an i32 base and a static displacement that includes 65,536 bytes for
the reserved page. One iovec at address 16 and its count at 24 serve bulk
I/O. Gamma's one-byte output uses the first 16 bytes. The initial memory
is 63,521 pages, covering the arena through its stack limit. An engine
must support that linear address space, bulk memory, indirect calls and
the generated module's function and table sizes.

## Block interface

Local 0 caches the frame offset. Locals 1 through 3 are i64 temporaries.
The stack frame starts 16 bytes before register zero. Its first word
packs a return slot in the low half and the caller's destination byte
offset in the high half. Its second word holds the caller's frame
offset. The entry continuation is zero. A slot alone is smaller than the
first heap address. With a nonzero high half the packed word exceeds
the entire arena. A saved frame pointer lies above both heap spaces.
The collector can therefore scan the control words with the registers.

A call writes the two control words after the caller's last register
and puts the arguments into the new frame. A tail transfer keeps the
control words and replaces the registers. Both evaluate every source
before storing the first destination. At most 64 arguments use the
WebAssembly operand stack for this step. Larger argument vectors use
scratch at arena offset 0x30000000. Any remaining registers become
NIL. A return reads the current answer before restoring the caller and
writing its destination. The outer return instead publishes the answer
at arena offset 80.

A block increments the instruction count on entry and checks the signed
limit. Calls, tail transfers and returns sample the current peak before
changing the frame. The runtime samples before collecting and before
possible refusal. Thus even a tail transfer to a smaller frame preserves
the previous maximum. The register array in memory is current whenever
collection is possible. Temporaries from before a collection are dead
on reentry to generated code.

## Model checks

Run from the repository root. On 2026-12-23 the compiled decoder and
validator in `isa/wasm` accepted the compiler test's 26 files and reported
the expected three imports and two exports. Only the nine named
small tests in `model.py` run through the ISA execution model.
All nine matched the expected exit status, output and both counts.
They cover reversal, tail permutation, zero-width frames, a large
argument list, sequences, symbols, a hidden package, an explicit trap
and a nonstring final result.

```sh
python3 -B vm/test-compiler.py --run
sh vm/wasm/model.sh build/vm/compiler-tests
```

Omit the final argument to check only the small tests. The script uses
the bootstrap Light compiler for `BOYMOO-ISA::WASM-MODULE-CHECK-MAIN`
and `BOYMOO-ISA::WASM-MAIN`. Each simulated example has a budget of
one million WebAssembly steps. The test compares the framed bytes sent
back by the model, including diagnostic text. Kestrel's instruction
counter is part of that text. The model's own step budget is separate.

## Reproducible executables

After `python3 -B vm/test-compiler.py --run`, run the commands below from
the repository root. On 2026-12-23 the 26 independent invocations of the
WebAssembly emitter produced files byte-for-byte identical to those of
the test.

```sh
set -eu
mkdir -p build/vm/wasm/rebuilt
for module in build/vm/compiler-tests/*.vm
do
  file=build/vm/wasm/rebuilt/module.wasm
  sh vm/build.sh wasm "$module" "$file"
  cmp "$file" "${module%.vm}.wasm"
done
```
