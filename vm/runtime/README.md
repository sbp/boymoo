# Kestrel's shared runtime

The five targets use the same representation and collector. Each build
feeds two sequences of Gamma files to the bootstrap compiler. Both start
with `globals.gamma`, the first procedure, `gate`, and then `base.gamma`,
`numbers.gamma` and `layout.gamma`, in that order.

* The compiler also gets `loader.gamma` and the target emitter. It reads
  the module once, places immutable values in an arena, assigns target
  continuations, emits code and writes the initialized data. Its gate is
  that of [the bootstrap](../bootstrap/gate.gamma), made fast by
  [a tool](../bootstrap/shim.gamma).
* The executable gets `primitives.gamma`, a target label named `banner`
  and `execute.gamma`. For WebAssembly alone
  [`enter.gamma`](../wasm/enter.gamma) comes before the label. The gate of
  the executable, in `gate.gamma`, only reserves room. The emitter
  replaces its body with the target interface, and the bodies of some
  other procedures with [machine
  code](../FAST.md#machine-code-in-place-of-gamma). The executable starts
  with the program's input stream and an initialized module image.

The first three commands below gave 19,777 canonical bytes for the runtime
sequence without the label and `enter.gamma`, 17,802 for the compiler
sequence before the emitter and 13,856 in common on 2026-12-23. The last
one gave 1,932 for `enter.gamma`. Run from the repository root.

```sh
r=vm/runtime
set -- "$r/globals.gamma" "$r/base.gamma" "$r/numbers.gamma" "$r/layout.gamma"
python3 -B vm/tools/count.py "$@" "$r/gate.gamma" "$r/primitives.gamma" "$r/execute.gamma"
python3 -B vm/tools/count.py "$@" vm/bootstrap/gate.gamma "$r/loader.gamma"
python3 -B vm/tools/count.py "$@"
python3 -B vm/tools/count.py vm/wasm/enter.gamma
```

## Arena

An arena address is a byte offset held in a 64-bit word. Every target
uses little-endian words. The fixed regions are host limits. Only the
occupied part of the current heap and Kestrel stack enters the guest
space account in `vm/SPEC.md`.

| Start in hex | Use |
|---|---|
| 00000000 | Gamma globals, followed by literal data |
| 00200000 | Input, strictly less than 126 MiB |
| 08000000 | Numeric scratch up to 10000000 |
| 0fffff00 | Initial header, consumed before runtime scratch is used |
| 10000000 | Immutable module tables up to 20000000 |
| 20000000 | Compiler code buffer up to 30000000 |
| 30000000 | Structural equality scratch up to 40000000 |
| 40000000 | First heap space |
| 88000000 | Second heap space |
| d0000000 | Frames, with exclusive limit f8000000 |

In the compiler the input region holds the serialized module and, for
some emitters, the runtime template. The host needs enough space for
its representation and scratch. A limit failure is outside the guest
refusal semantics.

### Module tables

`load` assumes well-formed Kestrel. Every function record consists of
its entry, arity, register count, pointer to instruction rows and row
count. A row is eight words, in order.

1. Target continuation when this row needs one.
2. Numeric opcode, indexed from one in `layout.gamma`.
3. Destination, first branch or return operand, or zero when absent.
4. First source, conditional target or callee record pointer.
5. Second source or argument vector pointer.
6. Third source or argument count.
7. Number of steps to charge on block entry, zero elsewhere.
8. Pointer to the enclosing function record.

Argument vectors contain signed source indices. Negative sources denote
constants. Branch targets start as row indices in the current function.
The emitter resolves the control flow at build time. A runtime helper may
read an operand record selected by emitted code.

`pack` writes a 256-byte header immediately before the tables. Header
offsets mirror Gamma global positions. It records the initial continuation
at 16, static values at 112 through 144, the three directory addresses
and lengths at 168 through 208 and the outer return at 224. The segment
ends at the compiler's allocation cursor.

### Entry and primitives

The first two globals hold the byte count and buffer address for
`gate(0)` and `gate(1)`. These read standard input and write standard
output, returning the transfer size. The startup call `gate(2)` makes
the module segment available. With an active data segment this call
returns zero immediately. The runtime restores the header, constructs a
fresh input string and initializes the entry frame.

`gate(text)` enters generated code. Zero means that the outer return has
placed its value in `answer`. One indicates host exhaustion. An even row
address requests `slow` for one primitive. An odd address requests only
the collection check, for a result that is already in its destination: a
pair, on x64 a string made from a list, and on AArch64, RV64 and
WebAssembly also a result of arithmetic. Generated code need not return to
the main loop with every request. On x64 it calls `slow` itself, and
`same` for equality. On WebAssembly it calls the procedure `enter` in
[`enter.gamma`](../wasm/enter.gamma) for equality and for arithmetic other
than a reciprocal or the making of a complex number, and `slow` for the
rest. On AArch64 and RV64 it
[completes](../FAST.md#machine-code-in-place-of-gamma) most rows of
arithmetic, and the equality of two large integers, without `slow`, and
returns with any other row. The runtime takes the current frame from
offset 24 and the allocation cursor from 32. The counters `ticks` and
`peak` occupy offsets 40 and 48. Offsets 56, 64 and 72 hold the threshold
address, current heap base and allocation limit. The return value occupies
80. The runtime reports counts on standard error on both success and
refusal.

## Values and storage

NIL is zero and T is eight. A small integer x has word 2x + 1 and a
character of code c has word 8c + 4. A pair has two consecutive words
and its reference is the address of the first plus two. A box has an
aligned reference and a header with the size above its low byte. Low
bytes 6, 14, 22, 30, 38 and 46 mean a string, positive or negative
large integer, fraction, complex number and symbol, respectively.
The size counts string bytes or payload words. Other than integer
limbs and string bytes, payload words are values.

Arithmetic works on numbers in the form of an integer box, a header and
64-bit limbs. A large operand is used where it lies, and a small one is
written to scratch in the same form. `arithmetic` is the short way for
two integers. It has the result built at the allocation cursor, or in
scratch if the heap might not have room, and `npack` drops the zero limbs
at the top, then returns an immediate or makes the box permanent.
`ngeneral` takes every other case. `nexport` reduces a rational before
exporting its parts. Internal products, quotients and remainders incur no
heap charge. Numeric projections can reuse fields of an existing value.
On every target many operations on integers of one or two limbs are done
[before that](../FAST.md#integers-of-one-and-two-limbs), without
`arithmetic`.

A comparison of headers, not of sizes, decides where a result is built. It
takes the sum of the headers of the two operands or, for a shift, the
header of the operand after whole limbs have been added or dropped. A
header is 256 for each limb plus its low byte. If the number is at most
the count of free bytes in the heap, the result is built at the allocation
cursor. Otherwise it is built in the 128 MiB of numeric scratch, behind 32
bytes for small operands, or 16 in a shift with an operand that is no
integer, and takes a header, the limbs counted and one for the last carry.
The heap never has the free bytes for more than 36 MiB of limbs, so the
longest results are all built in scratch. The operands of a sum, product
or exclusive or of integers can therefore have at most 2^24 − 6 limbs
together, and an operand shifted by an integer, with the whole limbs of
the shift, as many, even when the heap has room for the result. A right
shift or an exclusive or also needs room in scratch for a copy of each
negative operand, a comparison may need it for one operand, and all work
on fractions and complex numbers takes place there. A program that lacks
the room stops with status 3. The time of a product grows with the product
of the two lengths, and that of reducing a fraction with the square of the
length.

A frame starts with two control words followed by all its registers.
Control words must be distinguishable from references into the current
heap. The copying collector scans every word of every frame, then scans
the growing destination in address order. A copied object leaves marker
254 and the new address in its first source word. No value or ordinary
header can have that low byte. A repeated visit follows the forwarding
address, preserving sharing. Scanning skips raw string and integer data.
On completion the spaces exchange roles and the next threshold is
the new base plus the larger of 8 MiB and twice the surviving bytes.

A block charge ends at a transfer or possible refusal, or before a jump
target. Between frame changes and collections, occupied bytes can only
increase. Sampling before a frame can shrink, before a collection and
at refusal or return therefore preserves all possible maxima. Check
collection only after the whole result is visible in the destination
register. A suspended caller still has its original destination value
among the roots.
