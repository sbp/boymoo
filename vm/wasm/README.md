# WebAssembly and WASI preview 1

Run these commands from the repository root. On 2026-12-25 both WASI
engines wrote `ihgfedcba` to standard output and `wasm instructions 61
peak-bytes 424` to standard error. The inspector accepted the file. On
2026-12-25 the two test commands passed 31 and 12 modules respectively,
including repeated tail arguments, deep calls, collection, arithmetic and
refusal. The twelve numeric modules checked 7,196 results. Each comparison
branches to a trap on failure. On 2026-12-25 the last command measured
15,006 canonical bytes of Gamma, of which 1,932 are `enter.gamma`. See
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
The emitter reads the runtime template followed by the module into
128 MiB at arena offset 0x10000000. It can write up to 512 MiB of
WebAssembly at offset 0x20000000.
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
  projections and pairs. It packs two unsigned 32-bit fields in one
  word, lowers the collection threshold by eight and advances the free
  offset by eight. For a wider field it calls `pair` directly. This
  advances the offset by 24 and raises the threshold by eight. Both
  paths store the result before checking for collection. A projection
  reads one half and, if that half is 54, reads the corresponding full
  word behind the header of the wide pair. The `stringlt` instruction
  calls `earlier` directly with the two operands. An equality or an
  arithmetic operation that the block cannot finish calls `enter` with
  the address of the operand record and the operands. Other operations,
  such as a reciprocal, call `slow` with the address. An odd address
  requests only a collection check for a result already in place.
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
  the initialized header, constant pool and module records. It also
  supplies two bodies of its own. The first, `compact`, closes the gaps
  in the heap. The second, `nrow`, loops over the limbs of integers.
  Their Gamma texts define the results.

The sources of the two bodies are [compact.wat](routines/compact.wat) and
[nrow.wat](routines/nrow.wat). They use instructions of WebAssembly that
Gamma does not have. `compact` finds the next marked object by counting
zeros, counts earlier marks with `i64.popcnt`, clears the marks with
`memory.fill` and moves an object with
`memory.copy` before it adjusts the references in it. `nrow` compares
words without a sign, so that a carry takes fewer instructions.
`sh vm/native/routines.sh wasm` compares both sources with the emitter's
bytes. On 2026-12-25 `wat2wasm` gave the same 821 and 258 bytes
respectively. On a Mac without it the command says that it did not
compare them.

The emitter depends on the bootstrap layout and refuses a runtime with
another checksum than the one it was written for. Three WASI imports
precede `_start` and two character helpers. Function 6 is the first Gamma
procedure, `gate`. Function 21 is `pair`, 31 is `sample`, 40 is `compact`
and 41 is `nrow`. Counting back from the first block, `earlier` is twelfth,
`enter` eighth, `slow` second and `main` last in the runtime template.
Type 5 is the block signature. A memory instruction
uses an i32 base and a static displacement that includes 65,536 bytes for
the reserved page. One iovec at address 16 and its count at 24 serve bulk
I/O. Gamma's one-byte output uses the first 16 bytes. The initial memory
is 63,521 pages, covering the arena through its stack limit. An engine
must support that linear address space, bulk memory, indirect calls and
the generated module's function and table sizes.

The following command numbers the Gamma procedures in the runtime
in the order of the bootstrap. On 2026-12-25 they ran from 6 to 104.

```sh
grep -h '^proc ' vm/runtime/globals.gamma vm/runtime/gate.gamma \
  vm/runtime/base.gamma vm/runtime/numbers.gamma vm/runtime/layout.gamma \
  vm/runtime/primitives.gamma vm/wasm/enter.gamma vm/runtime/execute.gamma \
  vm/runtime/main.gamma | awk '{print NR + 5, $0}'
```

## Block interface

Local 0 caches the frame offset. Locals 1 through 3 are i64 temporaries.
The stack frame starts 16 bytes before register zero. Its first word
packs a return slot in the low half and the caller's destination byte
offset in the high half. Its second word holds the caller's frame
offset. The entry continuation is zero. A slot alone is smaller than the
first heap address. With a nonzero high half the packed word exceeds
the entire arena. A saved frame pointer lies above the heap.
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

## The collector

The heap runs from offset 0x40000000 up to 0xd0000000. Every reference
fits in 32 bits. A pair needs three words only for an immediate integer
that does not fit in a half, so every survivor keeps its width.

[`compact`](routines/compact.wat) follows the [shared
procedure](../runtime/README.md#the-collector). On the way down it
marks the objects that the frames reach and counts their charge in
64 bits. For each survivor it marks every word in the block of 512
bytes where the object starts. It makes a mask with one low bit set
for each word of the object, up to 64 bits, and shifts the mask left
to the start of the object. The shift drops the bits beyond the block.

On the way up the first survivor starting in each group of 1,024 blocks
sets the base of the group to its destination. The first starting in
each block sets the goal of the block to its distance in words from that
base. To relocate a reference, the routine counts the marks below the
target's bit in its block. This count plus the goal is the new distance
from the base, in words. The tag stays the same.

Both passes use the same loop over slots. A slot holds a value in a
frame or an object. Each field of a packed pair takes a half, every
other slot a whole word. The test for a reference examines the full
value, even when only the low half looks like an address. The new
reference always fits in the low 32 bits. Writing just those bits
preserves the other field of a packed pair or the high zero bits of
a whole word.

The first visit is to the frames to mark the roots. In the upward
pass the routine moves each survivor before updating its slots. All
the objects that it can refer to lie below it and already have their
places. The frames come last. If nothing died, the first pass suffices.

## Model checks

Run from the repository root. On 2026-12-25 the compiled decoder and
validator in `isa/wasm` accepted the compiler test's 27 files and reported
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
the repository root. On 2026-12-25 the 27 independent invocations of the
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
