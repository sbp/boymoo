# Kestrel's shared runtime

The five targets share one text of the runtime. WebAssembly has addresses
of 32 bits, so what this guide says about places above 4 GiB concerns the
four native targets alone. Each build feeds two sequences of Gamma files to
the bootstrap compiler. Both start
with `globals.gamma`, the first procedure, `gate`, and then `base.gamma`,
`numbers.gamma` and `layout.gamma`, in that order.

* The compiler also gets `loader.gamma` and the target emitter. It reads
  the module once, places immutable values in an arena, assigns target
  continuations, emits code and writes the initialized data. Its gate is
  that of [the bootstrap](../bootstrap/gate.gamma), made fast by
  [a tool](../bootstrap/shim.gamma).
* The executable gets `primitives.gamma`, a target label named `banner`,
  `execute.gamma` and `main.gamma`. For WebAssembly alone
  [`enter.gamma`](../wasm/enter.gamma) comes before the label. The gate of
  the executable, in `gate.gamma`, only reserves room. The emitter
  replaces its body with the target interface, and the bodies of some
  other procedures with [machine
  code](../FAST.md#machine-code-in-place-of-gamma). The executable starts
  with the program's input stream and an initialized module image.

The first three commands below gave 26,265 canonical bytes for the runtime
sequence without the label and `enter.gamma`, 21,076 for the compiler
sequence before the emitter and 17,128 in common on 2026-12-25. The last
one gave 1,932 for `enter.gamma`. Run from the repository root.

```sh
r=vm/runtime
set -- "$r/globals.gamma" "$r/base.gamma" "$r/numbers.gamma" "$r/layout.gamma"
python3 -B vm/tools/count.py "$@" "$r/gate.gamma" "$r/primitives.gamma" "$r/execute.gamma" "$r/main.gamma"
python3 -B vm/tools/count.py "$@" vm/bootstrap/gate.gamma "$r/loader.gamma"
python3 -B vm/tools/count.py "$@"
python3 -B vm/tools/count.py vm/wasm/enter.gamma
```

## Arena

An arena address is a byte offset held in a 64-bit word. Every target
uses little-endian words. The fixed regions are host limits. Only the
objects in the heap and the occupied part of Kestrel's stack enter the
account of `vm/SPEC.md`. [What the process
takes](#the-account-and-the-memory-of-the-process) is another number.

| Start in hex | Use |
|---|---|
| 00000000 | Gamma globals, followed by literal data |
| 00100000 | Header of the module image, consumed at the start |
| 00100100 | Immutable module tables up to 10000000 |
| 10000000 | In the compiler, the runtime template and the module |
| 18000000 | Numeric scratch up to 20000000. In a collection the bases, and from 18100000 the goals |
| 20000000 | In the compiler, the code up to 30000000 |
| 30000000 | Scratch for structural equality up to 40000000, and in a collection the marks |
| 40000000 | Heap, with exclusive limit E |
| E | Frames, 640 MiB |
| E + 28000000 | The three tables of a collection when 16 GiB of the heap or more are in use |

E is d0000000 in the smallest arena, which has 2,304 MiB of heap. It is the
only one on WebAssembly. On the other targets a program can have a heap of
4, 8, 16, 32 or 64 GiB. [The size of the heap](#the-size-of-the-heap) tells
how it is chosen. The global `ceiling` holds E, and `bound` the smaller of E
and 4 GiB, which is the limit for the allocations that generated code does
itself.

An executable reads its input straight into the heap, after the eight
bytes for the string header. The string can fill the heap. The reader
asks for at most 1 GiB at a time. At the end of the heap it can still
ask for one byte at the base of the stack, before there is a frame.
If that byte arrives, the program stops with status 3. A read error
gives status 2.

The tools that read at 0x10000000 have a separate limit. The input of an
emitter, the runtime template and the module, must be shorter than 128 MiB,
and that of the bootstrap compiler and of the fixed machine than 126 MiB.
The host needs enough space for its representation and scratch. A limit
failure is outside the guest refusal semantics.

### The size of the heap

A native program chooses its heap once, before reading any input. On
Linux it asks `sysinfo` for the size of physical memory and on macOS
it asks `sysctl`. It takes the first row whose whole arena fits in
half that memory. Swap space does not enter the calculation. For
example, a machine with 16 GiB of RAM can take the row for 4 GiB.

| Heap in GiB | Arena in MiB |
|---:|---:|
| 64 | 68,624 |
| 32 | 35,344 |
| 16 | 18,704 |
| 8 | 10,384 |
| 4 | 6,224 |

For H GiB of heap the mapping takes (65 H + 129) units of 16 MiB.
This allows 1 GiB below the heap, 640 MiB of frames and 400 MiB
plus one bit per heap word for the collector.

Linux first tries to map 128 GiB. It keeps the arena at the start
of that mapping and releases the rest. The request and the fallback
both use `MAP_NORESERVE`. A system that charges the full request
against a smaller commitment limit will refuse the first mapping.
An address space limit can have the same effect even when the arena
alone would fit. macOS requests the arena directly.

If the query fails, no row fits or a mapping operation fails, the
program asks for 3,970 MiB, with 2,304 MiB of heap. If this request
also fails, the process exits with status 1 before running the program.

Two machines can choose different heap sizes. Programs running together
each see the memory of the whole machine. Even a single process can be
subject to a smaller limit, for example in a container. If the system supplies
the pages as the program touches them, an allocation that exceeds the
chosen heap or a call that exceeds the frames stops the program with
status 3. The mapping alone gives no such guarantee. The system can
kill the process first, and a loop that reuses space can run forever.

The size calculation and the checks at allocation and call sites can
be inspected with these commands, run on 2026-12-25.

```sh
sed -n '/A plus after a native target/,/ordinary request.*zero/p' bootstrap/gamma-to-native.beta
sed -n '/^proc alloc /,/^end$/p' vm/runtime/base.gamma
sed -n '/^proc require /,/^end$/p' vm/x64/emit.gamma
```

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
returns zero immediately. The runtime restores the header, reads the input
behind the header of a string at the bottom of the heap and initializes
the entry frame.

`gate(text)` enters generated code. Zero means that the outer return has
placed its value in `answer`. One indicates host exhaustion. An even row
address requests `slow` for one primitive. An odd address requests only
the collection check, for a result that is already in its destination: a
pair, on x64 a string made from a list, and on AArch64, RV64 and
WebAssembly also a result of arithmetic. Generated code need not return to
the main loop with every request. On every target it makes pairs without
`slow` and calls `earlier` for STRING<. On x64 it calls `slow` itself, and
`same` for equality. On WebAssembly it calls the procedure `enter` in
[`enter.gamma`](../wasm/enter.gamma) for equality and for arithmetic other
than a reciprocal or the making of a complex number, and `slow` for the
rest. On AArch64 and RV64 it
[completes](../FAST.md#machine-code-in-place-of-gamma) most rows of
arithmetic, and the equality of two large integers, without `slow`, and
returns to the main loop with the rest. The runtime takes the current
frame from offset 24 and the allocation cursor `free` from 32. The
counters `ticks` and `peak` occupy offsets 40 and 48. Offsets 56, 64 and
72 hold the `threshold`, the `quota` and the `ceiling`, 80 the return value
and 104 the `bound`. The runtime reports counts on standard error on both
success and refusal.

## Values and storage

A value is a word. NIL is zero and T is eight. A small integer x has word
2x + 1 and a character of code c has word 8c + 4. Any other value is a
reference to an object: the address of its first word, which is a multiple
of 8, plus 2 for a pair, or plus 6 for a [near pair](#near-pairs). So the
three low bits of a value tell what it is.

| Low bits | Value |
|---|---|
| 1 | Integer |
| 100 | Character, below 2048 |
| 000 | NIL, T or a box |
| 010 | Pair |
| 110 | Near pair |

A box is an object that is no pair. It begins with a header, which holds
a size above its low byte. Low bytes 6, 14, 22, 30, 38 and 46 mean a
string, positive or negative large integer, fraction, complex number and
symbol, respectively. The size counts string bytes or payload words. Other
than integer limbs and string bytes, payload words are values.

A pair made below 4 GiB is **packed** if both fields fit 32 bits. It is then one
word, with the first field in the low half and the second in the high half.
References point down, so only an immediate integer that is negative or at
least 2^31 does not fit there. A pair with a field that does not fit is
**wide**: the word 3600000036 in hexadecimal and then both fields as whole
words. Either half of that word is 54, whose three low bits are 6. Every
header ends in these bits and no half of a pair does. So CAR reads the low
half of the first word and CDR the high one, and only if it finds 54 there
the second or the third word.

### Near pairs

A pair of one word at 4 GiB or above is a *near pair*. A half cannot hold the
address of an object that also lies there. It holds a distance instead. Let
p be the reference to the pair and r a field, both with their low bits. The
half for r is

* r itself if r is an immediate integer or below 2^32, and
* 4(p - r) + 2052 otherwise.

It must be below 2^32, so p - r can be at most 1,073,741,310. If a field is a
reference farther away, or an immediate integer that needs more than 32 bits,
the pair is wide.

The second number ends in the bits 100, since the low bits of p are 6 and
those of r are 0, 2 or 6. It is at least 2052, so it is no character and no
other value either. A half h that ends in 100 and is greater than 2047 stands
for p - (h - 2052)/4. The low bits need no treatment of their own, since the
difference contains them. No half ends in 6, so the first word of an object
tells whether it is a pair of one word, a wide pair or a box, as it does below
4 GiB.

Every pair of one word above has the low bits 6 in the references to it, even
if both halves are plain values. So CAR and CDR know from the reference whether
a half can be a distance. For a reference that ends in 2 they need no other
test than below 4 GiB. If the heap ends at or below 4 GiB, no value ends in 6.

Equal pairs need not have the same form: one can be packed or near and the
other wide. The halves of two near pairs can be equal while their fields
differ. So `same` compares the words of two pairs only if both are packed, and
fields otherwise.

**A reference in an object points to a lower address.** No object ever
changes, and new ones go to the top of the heap. A primitive that makes
several makes the parts first: the numerator and the denominator before
the fraction, and the last pair of a list before the others. For a list
from `coerce` or `subseq`, `spine` therefore puts the first element at the
highest address. The [collector](#the-collector) depends on this order.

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
the count of free bytes in the first 2,304 MiB of the heap, the result is
built at the allocation cursor. Otherwise it is built in the 128 MiB of
numeric scratch, behind 32 bytes for small operands, or 16 in a shift with
an operand that is no integer, and takes a header, the limbs counted and one
for the last carry. If that is too much for scratch, a larger heap can still
take the result at the cursor, provided that the number is at most the count of
all free bytes. At most 72 MiB of limbs pass the first test in an empty heap,
so results longer than that use scratch while they fit there. In the smallest
heap the operands of a sum, product or exclusive or of integers can therefore
have at most 2^24 − 6 limbs together, and an operand shifted by an integer,
with the whole limbs of the shift, as many, even when the heap has room for the
result. In a larger one they can have about one limb for every 256 free bytes. A right
shift or an exclusive or also needs room in scratch for a copy of each
negative operand, a comparison may need it for one operand, and all work
on fractions and complex numbers takes place there. A program that lacks
the room stops with status 3. The time of a product grows with the product
of the two lengths, and that of reducing a fraction with the square of the
length.

A frame starts with two control words followed by all its registers.
A control word must not look like a reference into the heap, since a
collection reads it as if it were a value. The first is a continuation,
an address or an offset in the code, which lies below the heap, and the
second is zero. On WebAssembly the first is the slot of a block in a table,
with the offset of the destination register in the high half. It is below
the heap if this offset is zero, and otherwise above 2^32. The second is
there the address of the caller's frame, which lies above the heap.

A block charge ends at a transfer or possible refusal, or before a jump
target. Between frame changes and collections, occupied bytes can only
increase. Sampling before a frame can shrink, before a collection and
at refusal or return therefore preserves all possible maxima. Check
collection only after the whole result is visible in the destination
register. A suspended caller still has its original destination value
among the roots.

## The account and the memory of the process

`vm/SPEC.md` charges 16 bytes for a pair, whatever its form, and for any
other object what it takes here. The runtime keeps no count of the
charges. Three globals give it: `free`, the end of the occupied heap,
`quota`, the charge at which the next collection is due, and `threshold`,
the address that `free` has reached when it is due. The charge of the heap
is

    quota - (threshold - free).

An object that takes what it is charged moves `free` alone. A pair of one word
moves `free` up by 8 and `threshold` down by 8, a wide one `free` up by 24
and `threshold` up by 8. The distance between them falls by 16 for both.
So a comparison of `free` with `threshold` after an instruction is the
test of `vm/SPEC.md`, whether the charge has reached the limit. One
instruction that makes a long list can move `threshold` below 0, so
`slow` compares signed words. A collection finds the charge u of what
survives and sets `quota` to the larger of 8 MiB and 2u and `threshold` to
`free` + `quota` - u.

The number P after `peak-bytes` is the peak of this account, and not the
memory that the process takes. For that the following holds.

* A wide pair takes 3/2 of its charge, a pair of one word half, and
  everything else what it is charged. So the frames and the occupied heap never take
  more than 3/2 P together, and no more than P in a program without wide
  pairs. The [books on the
  account](../account/README.md#from-the-charge-to-the-memory-in-use) prove
  this.
* A collection needs tables of 5/256 of the occupied heap: one bit for each
  word and 16 bits for each 512 bytes. They come with 8 bytes for each
  512 KiB and are rounded up.
* Memory once used is not given back to the system, and the frames can be
  largest at one time and the heap at another. So the process keeps up to
  5/2 P for both, and the tables.
* The runtime, the generated code and the module tables come to this, and
  the scratch, as far as a program needs it for large numbers and for the
  equality of deep values. The system counts whole pages.

## The collector

The procedure `collect` takes a sample of the peak, calls `compact` when a
collection is due and sets the next threshold. `compact` keeps the objects that the frames reach
and closes the gaps between them, in the one heap and in the order in
which they were made. It needs three tables, but no stack, queue or second
heap, because references point down. The heap is divided into *blocks* of
512 bytes and *groups* of 1,024 blocks.

| Table | Entry | Contents |
|---|---|---|
| Marks | 64 bits for a block | A bit for each word of a live object, in the block where the object starts |
| Goals | 16 bits for a block | Where the first live object that starts in the block goes, in words from the base of the group |
| Bases | 64 bits for a group | Where the first live object that starts in the group goes |

**The pass down** goes through the heap from the top. When it comes to an
object it has seen all that can refer to it, the frames and the live
objects above. So the object lives if its first word has a mark. The pass
then marks the other words that the object will still have, as far as they
lie in the same block, and the first word of each object that it refers to.
It adds up the charge and the size of what lives. If nothing died and no
pair becomes smaller, there is no second pass.

**The pass up** starts at the bottom and moves each live object down to its
place, right behind the one before it. At the first live object that starts in
a block it writes the goal of the block, and at the first in a group the base.
When it moves an object it replaces the references in it. The new place of an
object x is

    base + 8 (goal + marks before x in its block).

This is right because the words with a mark before x are those of the live
objects between the one that has the goal and x. All of them start in the same
block and end before x. An object that began in an earlier block has no
mark in this one, and the goal takes account of it. References point down, so
every entry that the pass needs is written by then. The references in the
frames come last. Everything live below an object has moved before it, so no
object is written over one that has yet to move.

The offset of x in its block is 8 times the number of words before it. So the
routines subtract from it the words *without* a mark, and in a block that has
none before x there is nothing to count. The difference of two places in a
group is less than 512 KiB, so a goal fits 16 bits.

**A collection can come early.** What died since the last collection stays
charged and keeps its place until the next one is due. The heap can be full
before that. So `collect` is also called when the space left might run out: it
sets `quota` to the charge that is certain to leave a quarter of the space, if
that is less than the charge `due` by the rule of the specification. When less
than 1/64 of the heap is left it calls `compact`. The charge stays what it was,
and so do the peak and the place of the next collection in the specification. An
instruction whose string or list finds no room has made nothing yet. `slow` lets
`again` compact the heap and repeats it, unless that gains less than 1/128 of the
heap.

There is an end to this. If an early collection leaves less than 1/64 of the heap,
there is no other one until the next is due by the specification, except for a
string or list. A pair or a number that finds no room then stops the program
with status 3, even if much has died since. So does an integer that needs more
than a quarter of the space left.

**Pairs change their form in a collection.** Two objects never move apart, since
the space between them can only shrink. So a near pair whose place stays above
4 GiB remains one. Its distances are worked out anew from the new places. A
near pair that comes to lie below 4 GiB becomes a packed one, and
references to it end in 2 from then on. All that it refers to lies below it, so
its fields fit. A wide pair becomes a pair of one word if halves could have held
its fields where it was before the collection. The pass down decides this, since
the marks must show the new size, and the pass up decides by the same words. The
move itself can bring the fields into reach. Then the pair stays wide until the
next collection.

Where 512 bytes of the heap hold no mark, both passes skip them at once.
The time of a collection grows with the frames, the live objects and,
through the tables alone, the heap.

The use of the order of references is due to Fisher (1974). Marks for all live
words with a table of places for blocks are due to Abuaiadh and others (2004)
and to Kermany and Petrank (2006).

* D. A. Fisher. Bounded workspace garbage collection in an address-order
  preserving list processing environment. Information Processing Letters
  3(1), 1974.
* D. Abuaiadh, Y. Ossia, E. Petrank, U. Silbershtein. An efficient parallel
  heap compaction algorithm. OOPSLA, 2004.
* H. Kermany, E. Petrank. The Compressor: concurrent, incremental, and parallel
  compaction. PLDI, 2006.

All five targets run [machine
code](../FAST.md#machine-code-in-place-of-gamma) for `compact`. The Gamma
text defines the result. The native routines handle objects above
4 GiB as well. On [WebAssembly](../wasm/README.md#the-collector)
all references fit in a half and no pair changes its width.
The [books on the account](../account/README.md) prove
properties of models of both passes and of the account.

`sh vm/account/trace.sh` compares the heap and the frames after a collection
by the Gamma text, byte for byte, with what they must be. `python3 -B
vm/test-heap.py --target TARGET` compares executables with a model of the
abstract machine, including under rules that collect at nearly every
allocation. With `--faults` it runs the Gamma text of `compact`, first as
written and then with faults that the programs must detect. `python3 -B
vm/test-large.py --target TARGET` tests [near pairs](#near-pairs) and all that
depends on addresses above 4 GiB.
