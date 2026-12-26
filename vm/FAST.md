# Compiling Kestrel for x86-64 and RV64

The compiler takes a [Kestrel module](SPEC.md) and writes a standalone
ELF executable for Linux. It resolves every transfer and emits the
program's machine instructions during the build. The executable contains
the runtime and initialized module data. It reads only the program's
input on standard input, including any zero bytes. It writes the answer
on standard output and reports both exact counts on standard error.

Build and run the [reversal example](resource/README.md) from the
repository root.

```sh
for t in x64 rv64
do
  sh vm/build.sh "$t" vm/resource/reverse.vm build/vm/"$t"-reverse
done
printf abcdefghi | build/vm/x64-reverse
printf '\n'
printf abcdefghi | qemu-riscv64 -cpu rv64i,zmmul=true build/vm/rv64-reverse
printf '\n'
```

On 2026-12-24 both wrote `ihgfedcba`. Their diagnostics were
`x64 instructions 61 peak-bytes 424` and
`rv64 instructions 61 peak-bytes 424`.

## Building and linking

The [bootstrap](README.md#building-from-the-seeds) compiles the runtime
for each target and the emitter for the build host, both from Gamma. The
[build script](build.sh) supplies the runtime image followed by the
module to the emitter. The first procedure of every Gamma program,
`gate`, is its interface to the system. The runtime
[reserves it](runtime/gate.gamma) for the emitter to fill. A program for
the build host has a [plain one](bootstrap/gate.gamma), which reads and
writes a byte at a time through what Gamma provides on every target.
[A tool](bootstrap/shim.gamma) checks the start of that procedure and
puts system calls over it that move whole buffers. On 2026-12-22 an
emitter built a 1.0 MB executable in 0.03 seconds with it on Apple
silicon, and in 5.6 seconds without. [DETAILS.md](DETAILS.md) lists the
tools.

The [reader](runtime/loader.gamma) constructs immutable data, function
descriptors and instruction records. [The linker](native/link.gamma)
calculates native addresses from the file length of the runtime image,
the ELF load address 65536 and the size of each template. It walks every
function twice. The first traversal assigns entries for frame setup
and for each row. A branch to row zero skips frame setup. The second
traversal checks the assigned addresses and writes the final references.
Control transfers have fixed size at both traversals, even to forward
targets. The compiler appends the code, alignment padding and the
initialized arena image, and sets the load segment's file and memory sizes.

Both executables have a target-specific interface at the first procedure
of the runtime. Requests zero and one read and write a buffer. Request
two installs the appended data into a fresh arena. Before that, the first
instructions of the program have [chosen the size of the
heap](runtime/README.md#the-size-of-the-heap) and mapped the arena. The
bootstrap compiler writes them, as in every Gamma program, but for a runtime
it takes a plus sign after the name of the target. Then it makes the choice
of the size and lets Gamma use addresses of 64 bits, where other Gamma
programs use the low 32. The runtime restores
the header, reads the input and enters generated code. The module text
and compiler are unnecessary at run time. The executable segment stays
readable and executable. Writes to the arena use a separate mapping.

## Machine code in place of Gamma

The Gamma compiler keeps every variable in memory, and Gamma has neither
the upper half of a product nor a carry. An emitter can therefore write
machine code of its own over a procedure of the runtime. The Gamma text
stays the definition, and the code of every target that has no such body.

| Procedure | Targets | The machine code |
|---|---|---|
| [`nrow`](runtime/numbers.gamma), the loop over the limbs of integers | all five | The same results and order of writes as the Gamma text. |
| [`compact`](runtime/base.gamma), which closes the gaps in the heap | all five | The same heap, frames and result at the end. |
| [`head` and `tail`](runtime/base.gamma) | x64 | The code of the instructions `car` and `cdr`. |
| [`same`](runtime/primitives.gamma) and [`copybytes`](runtime/base.gamma), structural equality and the copying of bytes | x64 | The same algorithm, results and order of writes. `same` changes no register but RAX and RCX, since generated code calls it. |
| [`slow`](runtime/execute.gamma), which completes a primitive | x64 | The same algorithm, but for arithmetic on small operands, as below. |

Four routines do the work of `compact`, since the two AArch64 targets share
one. To run its Gamma text instead, on any target, make the tools with
`python3 -B vm/tools/altered.py OUT --gamma` and run
`sh vm/build.sh TARGET MODULE EXECUTABLE` in the directory OUT.

On AArch64 and RV64 the emitter also adds code named `entry`, which takes
the place of no procedure. With it generated code completes a row of
arithmetic itself: it takes the sample of the peak, calls the procedure
`arithmetic` and stores the result. It also decides the equality of two
large integers without the runtime. It makes the wide pairs, and makes and
reads the [near pairs](runtime/README.md#near-pairs). A row that
neither this code nor the program's own can complete goes back to the main
loop of the runtime, which calls `slow`. On AArch64 the reciprocal and the
making of a complex number are such rows. An odd row goes there too, when a
collection is due.

### Integers of one and two limbs

A limb is a word of 64 bits of the magnitude. Before they call
`arithmetic`, `slow` on x64, `entry` on AArch64 and RV64 and the procedure
`small` of [the runtime for WebAssembly](wasm/enter.gamma) do these cases
of two integers themselves. A small integer counts as one limb.

| | x64, a64, macos, rv64 | wasm |
|---|---|---|
| Sum, negation, exclusive or, comparison | at most two limbs each | at most two limbs each |
| Product | one limb each, neither negative | one limb each, of any sign, or −2^64 as the second operand |
| Shift of at most two limbs | by −127 to 64 bits | by −127 to 64 bits |
| The result, if it is an integer | at most two limbs | at most three limbs |

This is not the algorithm of `arithmetic`. An integer is held in three
words in two's complement, and nothing is written to the heap before the
result is known. The contract is that the short way gives exactly the
result that `arithmetic` would, the same immediate or a box with the same
words at the same place, or passes the operands on to it untouched. It
passes them on in every case that is not in the table, and also if the
heap might not have room for the result.

### Sources and checks

The [shared text](native/routines.gamma) for x64, AArch64 and RV64 finds
each procedure by its position in the runtime's sources, counting
procedure starts, and fills the rest of the old body with traps. The
[linker](wasm/link.gamma) for WebAssembly does the same with its
functions.

The sources are in `routines` in the folder of a target, such as [those
of x64](x64/routines), in assembly language or, for WebAssembly, in its
text format. Each is named after what it holds and says at its head what
it does and expects. From the repository root, `sh vm/native/routines.sh
TARGET` assembles them and compares the result with the bytes in the
emitter. This takes an [assembler](DETAILS.md) for TARGET. Without one
the command fails, but for RV64 and WebAssembly on a Mac, where it says
that it did not compare the bytes. A Mac's `cc` serves for x64 and
AArch64. The emitter refuses a runtime image whose checksum is not the
one it was written for, and the same command tries that with one altered
byte. After any change to the runtime's Gamma sources, review the
routines and the procedure numbers against them, then record the new
checksums.

Nothing about this machine code is proved, nor about the Gamma text of
arithmetic. The [tests](#tests-of-arithmetic) compare results.

## Generated code

| Role | [x64](x64/emit.gamma) | [rv64](rv64/emit.gamma) |
|---|---|---|
| Arena base | R15 | x9 |
| Address of current register zero | RBX | x18 |
| Free offset | R12 | x19 |
| Instructions charged | R13 | x20 |
| Saved peak | R14 | x21 |
| Collection threshold | R10 | x22 |
| Stack address less the quota | R11 | x23 |
| Bound of the heap for generated code | R9 | x30 |
| End of the heap, end of the frames | in the arena, R8 | x24, x25 |
| First operand and result | RAX | x10 |
| Deferred row | RDI | x17 |
| Tags of a pair and of a near pair, 2 and 6 | in the code | x28, x3 |
| Address below all references, for EQUAL | in the code | x27 |

On x64 each pair of hexadecimal digits in `seq` represents one byte.
A question mark followed by a condition digit emits a conditional jump
to the primitive evaluator. An exclamation mark with a condition digit
branches to the host limit exit. For example, `4801c8?0` adds RCX to
RAX and jumps to the evaluator on signed overflow. Branch displacements
are relative to the following instruction. Short register addressing
uses signed byte displacements when the slot index is below 16.

On RV64 each instruction occupies four bytes. `ri`, `rr`, `sd` and
`test` place register, function, immediate and displacement fields.
LUI and JALR reach any row in two instructions. Adding 2048 before
extracting the upper part compensates for sign extension of the low
twelve bits. The same split supports long frame offsets. Multiplication
uses MUL and MULH from Zmmul to check that the doubled product fits in
a signed word. Division runs in the shared number routines.

On both targets, a call reserves a fresh frame, copies the arguments
and saves a continuation address in its first control word. The
continuation knows the caller's width and destination. The second word
is zero. A tail transfer keeps the control words and replaces the frame.
On x64 the transfer temporarily pushes every changing argument and pops
the words in reverse order. On RV64 the emitter checks for an earlier
write to a later source. When there is such an overlap, it stages
the changed arguments in scratch memory before installing any of them.
At entry, all slots beyond the arguments receive NIL. A loop clears
more than sixteen slots. Guest recursion does not retain host frames.

Straight-line instructions implement common projections, comparisons,
packed pairs, byte indexing and small integer operations. They allocate below
the smaller of 4 GiB and the end of the heap. A cons tests by one shift whether
both fields fit 32 bits, and whether 8 more bytes stay below this bound. If so
it writes one word, adds 8 to the free offset and takes 8 from the threshold.
In every other case it calls a few instructions that a program has once. They
make a [wide pair](runtime/README.md#values-and-storage), add 24 to the free
offset and 8 to the threshold, or above 4 GiB a [near
pair](runtime/README.md#near-pairs) if halves can hold the fields. Without room
they leave for the host limit exit. What follows is the same for all.

A projection tests the low three bits of the reference. If they are 010, it
loads half of the pair's first word and compares it, or on x64 its low byte,
with 54. Only if they agree, in a wide pair, does it load another word. If the
bits are 110, code that a program has once loads the half and works out the
reference from a distance.
Any other value is an atom and gives NIL. Since only the bits 110 tell of a near
pair, the ways for packed and wide pairs contain no test for it. CONSP tests
two bits, which are 10 for every pair.

STRING< calls the procedure `earlier` of the [runtime](runtime/primitives.gamma)
directly, since it allocates nothing. On x64 two short loops also make a
string from a list of characters. For a list with a near pair they are repeated
in a form that reads every kind of pair.

At a guard failure the operands remain available through the original
registers. An even row offset asks the procedure `slow` of the
[runtime](runtime/execute.gamma) to complete the primitive. An odd offset
signals a result that is already installed in its destination, with a
collection due: a pair, on x64 a string made from a list, and on RV64, as
on AArch64 and WebAssembly, also a result of arithmetic. The runtime
resumes at the successor without repeating a store or an allocation.
Interface results zero and one indicate final return and host exhaustion
respectively. On RV64 a row that [the added
code](#machine-code-in-place-of-gamma) does not complete goes back to the
runtime's main loop, which calls `slow`. On x64 the generated code calls
`slow` itself and then enters again as from that loop, and `slow` calls
`arithmetic` without going through `primitive`. An x64 EQUAL that needs the
values themselves calls `same`, which allocates nothing and changes only
RAX and RCX. No state of the program is there at that point.

On x64, EQUAL gives NIL without the evaluator when the tags, the header
tags or the string lengths of its operands differ. It also gives NIL for
two different constants of the module other than strings. That is right
only if no value has two records. The [linker](native/link.gamma) checks
the records before it translates the module, including symbol records
that name NIL or T. If two of them denote one value, or if there is no
room for the check, this last rule is dropped. Two different constants
that are both pairs or both boxed then go to the evaluator, like any
other such operands. Strings are excluded because the name of a symbol
is a string outside the constant records.

## Exact counts

The translator marks the first instruction, every branch target and
the instruction after each transfer or potentially refusing operation.
A backwards scan counts the instructions from one mark to the next,
including the first and excluding the next. At each mark the generated
code adds this count to R13 or x20 and checks for overflow. Every entry into
such a block starts at its mark. A branch, a call, a return or a refusal
can only occur at its last instruction. A collection or a call to the
primitive evaluator can pause the block and resume it at the next
instruction without a second charge. The [block theorem](account/README.md)
shows that this gives one step per instruction on every trace satisfying
the entry and exit conditions. At an interruption, subtract the number
of unexecuted instructions already charged in the current block.
The [prefix theorem](account/README.md#reading-the-counter-at-an-interruption)
justifies this correction without assuming that the program terminates.
The [reversal theorem](account/README.md#the-block-counter-on-the-reversal-program)
derives the marks and block charges from both functions and sums
them over the executed rows.
The [expression theorem](account/README.md#block-charges-on-a-compiled-expression)
derives valid block traces directly from resolved numeric jumps.
It equates entry charges with the length of every successful trace
of the expression executor, counting an application as one row.
The [compiled example](account/README.md#exact-paths-through-a-compiled-expression)
checks the exact address sequence through nested conditionals and
shows how a block can straddle the end of an expression.

## Representation and collection

The [guide to the runtime](runtime/README.md) describes the words of
values, objects and frames, the account and the collector. The generated
code depends on it in three ways.

* The charge of the heap is the quota less what is left from the free
  offset to the threshold. So a sample of the peak adds and subtracts
  registers, and no instruction counts bytes.
* A collection moves objects, so the program keeps no reference in a
  machine register across one. It leaves its state in the arena and
  enters again, and all its values are in the frames.
* A collection takes every word of a frame for a value. So a new frame gets
  NIL in every register that has no argument, and no control word looks
  like a reference into the heap.

The [books on the account](account/README.md) are about models of this in
ACL2. They prove that a collection keeps [exactly the objects that the
frames reach](account/README.md#why-the-marks-are-exactly-the-reachable-identities),
in [one pass](account/README.md#one-pass-from-the-newest-object-to-the-oldest)
from the newest to the oldest. The [marks and
tables](account/README.md#tables-and-pairs) give each survivor its
place and each reference its new value. [The
move](account/README.md#sliding-within-one-space) writes over nothing that is
still to be read. The [three
registers](account/README.md#the-charge-from-three-registers) give the
charge of the specification at every instruction of a history, and
therefore the same peak and the same collections.

The [number routines](runtime/numbers.gamma) work on the 64-bit limbs of
an integer where it lies, and build the result at the allocation cursor,
where it stays, or in [scratch](runtime/README.md#values-and-storage) if
the heap might not have room. Every sum, difference, product and shift
that they compute is made of calls of one loop, `nrow`. The [primitive
evaluator](runtime/primitives.gamma) implements the remaining operations,
including symbol lookup, sequence operations and structural equality. Only
a canonical result enters the guest account. A primitive writes its
destination before the collector examines the roots. Only a string or list that
finds no room is made after a compaction, before which nothing was written.

## Limits and proof boundary

Sampling the peak can be deferred while the total charge is
nondecreasing. The runtime samples before collecting. Generated code
samples before return and before transfer to a narrower frame. A
possible refusal also observes the current peak. The [sampling
theorem](account/README.md#sampling-peak-occupancy) proves the rule for
arbitrary occupancy traces. The [schedule
proof](account/README.md#deriving-the-sampling-schedule-from-allocations)
derives this rule on cursor histories from nonnegative fresh allocation
charges. Refinement of the machine code and concrete collector remains open.

The [arena layout](runtime/README.md) gives the individual bounds.
The compiler's runtime template plus module must fit strictly below
128 MiB. A program reads its input into the heap, where the bytes
and the eight-byte string header must fit. The heap and the stack
have independent limits.
Very wide x64 tail transfers also require host stack space for the
changing arguments. On RV64 a staged argument vector must fit the
scratch area. All effective addresses, displacements and counter
increments must fit their encodings. The diagnostic on host exhaustion
is outside the IR's result and refusal semantics.

The [back-end proof plan](BACKEND-PROOFS.md) identifies the conditions
that remain to be established for arbitrary files. Its x64 and RV64
pilots check move, branch and jump templates against the corresponding
ISA books on bytes extracted from a compiled executable.

## Independent tests

Run from the repository root. The test driver constructs each module and
checks its standalone executable against independently calculated output,
exit status, instruction count and peak bytes. The machine must run both
targets, as x86-64 Linux does with `qemu-riscv64`. Both passed all 43
modules on 2026-12-24.

```sh
for t in x64 rv64
do
  python3 -B vm/test-fast.py --target "$t"
  python3 -B vm/test-fast.py --target "$t" --arithmetic --registers
done
```

| Case | What it exercises | Instructions | Peak bytes |
|---|---|---:|---:|
| numbers | Integer boundaries, shifts, exact fractions, complex arithmetic and projections | 319 | 2,104 |
| recursion | 150,001 mutually recursive calls with aliased argument and destination | 750,009 | 7,200,112 |
| permutation | Swapped and repeated tail arguments and clearing an unused register | 11 | 72 |
| suspended | A suspended caller whose destination is the sole root for the input at collection | 14 | 9,437,248 |
| indexing | Register indices and shifts, list and string bounds and character conversions | 37 | 128 |
| types | Type tests and equality on all ordered pairs of seventeen values | 1,471 | 64 |
| wide | Twenty registers and a run of two hundred successive additions | 204 | 184 |
| clear-63 | Reusing a tail frame with 63 occupied slots to clear | 130 | 696 |
| clear-64 | Clearing exactly 64 slots at entry | 132 | 704 |
| clear-65 | Clearing 65 slots with a loop | 134 | 712 |
| clear-256 | Clearing 256 slots with a loop | 516 | 2,240 |
| many-args | Changing a frame from 257 to 322 registers and permuting and duplicating arguments | 772 | 2,632 |
| padding | Checking equality and inequality for 24 string lengths in reused space after two collections | 124 | 8,388,648 |
| octets | Converting every byte to a character and back and indexing both a string and a list | 2,307 | 4,688 |
| refusal | A backward branch to instruction zero and a trap | 13 | 56 |
| return-cons | Refusing a nonstring result after constructing a cons | 2 | 56 |
| hidden-home | Refusing a symbol's hidden package in a 70-register callee | 3 | 616 |
| hidden-witness | Refusing a package witness after an allocation | 2 | 64 |
| empty-frames | Calling two functions that have no registers and returning a constant | 4 | 56 |
| sharing | A shared cons graph with a symbol, an input string and boxed numeric parts across two collections | 21 | 18,874,440 |
| sequences | Padding, negative and fractional bounds and an aliased subsequence result | 5 | 232 |
| strings | Joining and comparing all ordered pairs of 25 values, strings and others, and joining lists with and without a proper end | 4,014 | 87,528 |
| joins | Joining a list of a million strings, of which a collection keeps every pair, and then the result and another string | 4,000,009 | 19,000,072 |
| symbols | Imports of NIL and T, equal fresh symbols and a package witness | 17 | 144 |
| hidden | A refused request for the imports of a hidden package | 2 | 80 |
| alias-nil | Two equal pairs, one of which names NIL by a symbol record | 5 | 48 |
| alias-t | The same for T | 5 | 48 |
| repeated | Two records of one pair | 3 | 48 |
| different | Two pairs that differ in one field | 3 | 48 |
| capacity | A collection threshold above the occupied heap | 3 | 12,582,944 |
| deep | Comparing two independent nested values across a collection and checking the outer cdr last | 1,310,730 | 8,388,728 |

The second command includes the arithmetic tests. A fixed seed
generates signed integers, fractions and complex
numbers, including values near powers of two. Python's integer and
fraction operations supply the expected results. Each module checks 240
results, using one primitive, one equality and one conditional branch
per result. It then returns the empty input. Each group is small enough
that its exact peak is the sum of the initial occupancy and the charges
for all constructed results. On 2026-12-24 both machines passed all ten
groups with 721 instructions per group and matching byte charges.

The register tests exercise the same arithmetic with the destination
in a source register. Each binary
operation uses a register on the left, the right and then both sides.
Where both operands occupy registers, the destination alternates
between them. The shifts include overwriting a register that holds
the shift count. Both machines passed on 2026-12-24.

| Case | Results checked | Instructions | Peak bytes |
|---|---:|---:|---:|
| register-edges | 4,480 | 20,161 | 46,416 |
| register-parts | 316 | 1,405 | 5,848 |

The [primitive test](proofs/answers/README.md#which-calls-can-refuse)
compares all 41 operations with explicit expectations, both in the
compiled logic equations and through compiled Core programs on x64,
RV64, AArch64 Linux and WebAssembly. It includes package refusals.

## Tests of arithmetic

Run from the repository root. The test needs the
[reference machine](reference/README.md) and runs on any target that this
machine runs.

```sh
python3 -B vm/test-arithmetic.py --target TARGET
```

Python computes the value of each case but in `limits`, and the program
compares it with its own result. The value is a constant of the program,
except in `stream`. The output, the exit status and both counts must be
right. The counts follow from the values or come from the reference
machine. The test has these parts, which `--only PART` and `--skip PART`
select. The programs of `limits` and `ceiling` get the smallest heap, 2,304 MiB,
on every machine.

| Part | Cases |
|---|---|
| `edges` | Pairs of integers next to the ends of a small integer and of whole limbs. |
| `words` | Products and shifts that make carries, and integers of one and two limbs with results near one, two and three limbs. |
| `random` | Random integers, the first operand of up to forty limbs and the second often close to it, as constants and as new objects, and constants of up to eighty limbs. |
| `fractions` | Fractions and complex numbers, and fractions to reduce by common factors of several kinds. |
| `types` | Operands that are no numbers, some of which look like the header of a large integer in memory, the bounds of substrings, and equality of numbers and of pairs that hold them. |
| `collections` | Results built in space that a collection has left full of ones, and one program with a collection at twenty different points. |
| `stream` | Random cases, with integers of up to some three hundred limbs, that a program reads from its input with their values. It builds the numbers from their bytes and parts with operations of its own. It also writes the bytes of the integers that it computes, and Python compares them. |
| `stack` | A loop over 144 selected cases that take different ways through the runtime, in a machine stack of 256 KiB except on WebAssembly. |
| `limits` | Results too long to fit, including a join of 4,096 references to one string of 1 MiB. Its length of 2^32 bytes must stop the program. For substrings of 16 and 128 MiB and integers near the longest that fit [scratch](runtime/README.md#values-and-storage), the program checks properties of the results and the test checks their storage. |
| `ceiling` | The longest input and one byte more, frames that fill their 640 MiB and one register more, the longest string and one byte more, the farthest shift to the left of an integer of one limb and one bit more, and a heap with room for exactly a packed pair, a wide pair or the results of arithmetic, or one word less. What does not fit must stop the program. This part takes some 2.5 GB of memory. |

A program that must stop has to end with status 3 and to write nothing,
which does not tell the instruction that stopped it. Right results do not
tell which way through the runtime computed them. The tests do not measure
time. A seed fixes the random cases, and `--seed N` gives others. On
2026-12-24 every part passed for every target but macOS on x86-64 Linux.

## Rebuilding from the saved modules

After `python3 -B vm/test-compiler.py --run`, run this check from the
repository root, on a machine that runs both targets. On 2026-12-24 the 54
executable files rebuilt from the saved modules compared byte for byte
with those of the test. The check uses the runtimes and emitters that the
bootstrap left in `build/vm/tools`.

```sh
set -eu
d=build/vm/answers/relink
mkdir -p "$d"
for t in x64 rv64; do
  n=0
  for module in build/vm/compiler-tests/*.vm; do
    sh vm/build.sh "$t" "$module" "$d/$t"
    cmp "$d/$t" "${module%.vm}.$t"
    n=$((n+1))
  done
  echo "$t $n binaries identical"
done
```
