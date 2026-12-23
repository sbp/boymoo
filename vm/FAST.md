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

On 2026-12-15 both wrote `ihgfedcba`. Their diagnostics were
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
two installs the appended data into a fresh arena. The runtime restores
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
| [`same`](runtime/primitives.gamma) and [`copybytes`](runtime/base.gamma), structural equality and the copying of bytes | x64 | The same algorithm, results and order of writes. `same` changes no register but RAX and RCX, since generated code calls it. |
| [`slow`](runtime/execute.gamma), which completes a primitive | x64 | The same algorithm, but for arithmetic on small operands, as below. |

On AArch64 and RV64 the emitter also adds code named `entry`, which takes
the place of no procedure. With it generated code completes a row of
arithmetic itself: it takes the sample of the peak, calls the procedure
`arithmetic` and stores the result. It also decides the equality of two
large integers without the runtime. Every other row goes back to the main
loop of the runtime, which calls `slow`. On AArch64 so do the reciprocal
and the making of a complex number. An odd row does too, when a collection
is due.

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
| Stack address plus heap base offset | R11 | x23 |
| Heap and stack bounds | R9, R8 | x24, x25 |
| First operand and result | RAX | x10 |
| Deferred row | RDI | x17 |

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

Straight-line instructions implement common projections, comparisons, cons
construction, byte indexing and small integer operations. On x64 two short
loops also make a string from a list of characters. At a guard failure the
operands remain available through the original registers. An even row
offset asks the procedure `slow` of the [runtime](runtime/execute.gamma)
to complete the primitive. An odd offset signals a result that is already
installed in its destination, with a collection due: a pair, on x64 a
string made from a list, and on RV64, as on AArch64 and WebAssembly, also
a result of arithmetic. The runtime resumes at the successor without
repeating a store or an allocation. Interface results zero and one
indicate final return and host exhaustion respectively. On RV64 a row that
[the added code](#machine-code-in-place-of-gamma) does not complete goes
back to the runtime's main loop, which calls `slow`. On x64 the generated
code calls `slow` itself and then enters again as from that loop, and
`slow` calls `arithmetic` without going through `primitive`. An x64 EQUAL
that needs the values themselves calls `same`, which allocates nothing and
changes only RAX and RCX. No state of the program is there at that point.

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

One word holds a value. An odd word encodes the signed integer obtained
by an arithmetic shift right one place. A character is eight times its
code plus four. A cons is the arena offset of two consecutive words
plus two. Other references are aligned offsets. NIL and T have reserved
values zero and eight. A box holds a header followed by its fields,
limbs or bytes. The header's low three bits are six. No datum has
that tag.

The [runtime](runtime/base.gamma) advances a cursor by the exact size
of each allocation. The distance from the heap base measures the guest
heap charge, including dead objects. The collector copies from one area
to another, starting from every occupied stack word. Control words are
zero or refer to the code region, so neither points into the heap. The
collector first scans the stack, then follows the same word loop
through the growing copy in address order. In the copy, a string or
integer header skips the entire raw payload. The other headers precede
two value fields. A cons needs no header because both words are
values. Stack words are never treated as headers.
The [word scan proof](account/README.md#scanning-the-words-in-the-copy)
shows that for correctly classified words, this loop visits exactly
the dynamic fields in order and leaves the following words untouched.

A copied object leaves a forwarding header with low byte 254 and its
new offset at the source address. Multiple references therefore share
one copy. The occupied source interval bounds the size of the copy
because each first visit copies one object and each later visit
copies nothing. Static objects cannot point into dynamic space.

The [reachability proof](account/README.md) characterizes the live set
as the least set containing all roots and closed under the fields of its
objects. A scan from newest to oldest and a first-in, first-out traversal
both compute this set. The forwarding theorem equates the sum charged
on first visits in a completed traversal with the result of that scan.
The [order theorem](account/README.md#physical-order-after-copying)
allows the rows in memory to be rearranged between collections.
The [space theorem](account/README.md#space-for-the-copy) bounds
the amount copied by the occupied source size at every prefix of
the traversal when all object widths are nonnegative.
The [cursor proof](account/README.md#from-the-cursor-to-complete-resource-reports)
combines these results with the logical collection rule. It covers
complete histories, including thresholds and charges after collection.

The [number routines](runtime/numbers.gamma) work on the 64-bit limbs of
an integer where it lies, and build the result at the allocation cursor,
where it stays, or in [scratch](runtime/README.md#values-and-storage) if
the heap might not have room. Every sum, difference, product and shift
that they compute is made of calls of one loop, `nrow`. The [primitive
evaluator](runtime/primitives.gamma) implements the remaining operations,
including symbol lookup, sequence operations and structural equality. Only
a canonical result enters the guest account. A primitive writes its
destination before the collector examines the roots.

## Limits and proof boundary

Sampling the peak can be deferred while the total charge is
nondecreasing. The runtime samples before collecting. Generated code
samples before return and before transfer to a narrower frame. A
possible refusal also observes the current peak. The [sampling
theorem](account/README.md) proves the rule for arbitrary occupancy
traces. The [schedule proof](account/README.md#deriving-the-sampling-schedule-from-allocations)
derives this rule on cursor histories from nonnegative fresh allocation
charges. Refinement of the machine code and concrete collector remains open.

The [arena layout](runtime/README.md) gives the individual bounds.
The compiler's runtime template plus module must fit strictly below
126 MiB, and separately the program input must fit strictly below
126 MiB. The stack and both copying areas have independent limits.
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
targets, as x86-64 Linux does with `qemu-riscv64`. Both passed all 41
modules on 2026-12-23.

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
for all constructed results. On 2026-12-23 both machines passed all ten
groups with 721 instructions per group and matching byte charges.

The register tests exercise the same arithmetic with the destination
in a source register. Each binary
operation uses a register on the left, the right and then both sides.
Where both operands occupy registers, the destination alternates
between them. The shifts include overwriting a register that holds
the shift count. Both machines passed on 2026-12-23.

| Case | Results checked | Instructions | Peak bytes |
|---|---:|---:|---:|
| register-edges | 4,480 | 20,161 | 46,416 |
| register-parts | 316 | 1,405 | 5,848 |

The [primitive test](proofs/answers/README.md#which-calls-can-refuse)
compares all 38 operations with explicit expectations, both in the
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
select.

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
| `limits` | Results that are too long, which must stop the program. Then substrings of 16 and 128 MiB and integers near the longest that fit [scratch](runtime/README.md#values-and-storage). Python does not compute these: the program checks a few properties of them, and the test their storage. |
| `ceiling` | A heap that has room for exactly the results, or for one word less, which must stop the program. This part takes some 2 GB of memory. |

A program that must stop has to end with status 3 and to write nothing,
which does not tell the instruction that stopped it. Right results do not
tell which way through the runtime computed them. The tests do not measure
time. A seed fixes the random cases, and `--seed N` gives others. On
2026-12-23 every part passed for macOS and WebAssembly on a Mac with Apple
silicon, and for every target but macOS on x86-64 Linux.

## Rebuilding from the saved modules

After `python3 -B vm/test-compiler.py --run`, run this check from the
repository root, on a machine that runs both targets. On 2026-12-23 the 52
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
