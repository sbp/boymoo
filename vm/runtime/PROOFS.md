# Shared proof obligations

## Contract

Take a well-formed module and input under `vm/SPEC.md`. Relate an
abstract machine state to an arena and control state at each generated
block boundary. Require an initial zeroed arena, enough space for every
region and scratch operation, no counter overflow and successful host
I/O. The target proof supplies these conditions at startup or records
the corresponding implementation limit as a hypothesis. The result
should cover these observations.

* At every boundary the two machines have executed the same number
  of steps, with the same logical maximum up to that point. Represent
  a pending maximum by the larger of the stored peak and present
  occupancy. Inside a block a separate index records how many steps of
  its prepaid charge remain.
* Returning a string produces exactly those bytes and status zero.
  Refusal produces no output bytes and status one. In either case
  the diagnostic consists of the target label, the prescribed decimal
  counters and a line feed.
* Every finite prefix that fits the implementation extends this relation,
  including executions that repeatedly replace the top frame. Host
  exhaustion is a separate outcome. A fixed finite arena cannot support
  an unconditional termination or divergence equivalence.

The common theorem is conditional on a correct target interface. That
interface includes entry, generated control flow, fast primitive paths,
calls into Gamma, reentry, the two streams and exit. A proof for actual
files needs a target theorem discharging these conditions, including the
meaning of each emitted Gamma body. The code with a source in
`vm/TARGET/routines` is machine code in place of compiled Gamma (see
`vm/FAST.md`), or an addition to it on AArch64 and RV64. A proof there must relate
the first to the Gamma text of its procedure. For the short way with
integers of one and two limbs, which is another algorithm, and is in Gamma
on WebAssembly, it must show that the result is that of `arithmetic`, with
the same words at the same place and the same charge.

## Components and estimate

A kLOC here is a thousand lines of maintained definitions, statements
and proof scripts. Generated certificates are excluded. Person-weeks
use a planning assumption of 250 reviewed lines per week. The ranges
are estimates for a mechanization with reusable arithmetic rewrites
and symbolic execution rules. Charge these components once across
all targets.

| Component | kLOC | Person-weeks | Main result |
|---|---:|---:|---|
| Gamma subset | 5–9 | 20–36 | Model procedure calls, locals, loops, globals, 64-bit arithmetic, memory and effects. Relate the shared source files to their parsed definitions. |
| Module image and blocks | 3–6 | 12–24 | Relate well-formed text to values, descriptors and operand vectors. Show that every transfer lands on a leader and each charge ends at the next leader or terminal operation. |
| Representation and allocation | 5–9 | 20–36 | Establish disjoint regions, exact widths, canonical tags, fresh identity and preservation under disjoint writes. |
| Collector | 7–13 | 28–52 | Verify the marks, goals, bases, root coverage, both passes and threshold reset. |
| Arithmetic | 12–24 | 48–96 | Prove signed limb operations, division, gcd, shifts, infinite signed xor, rational normalization, complex arithmetic and exact allocation of results. |
| Other primitives | 6–12 | 24–48 | Prove structural equality, strings and lists, character codes, symbol construction, package lookup, sharing and refusal. |
| Accounting | 3–6 | 12–24 | Relate deferred maxima and block charges to instruction samples, including refusal and suspended frames. |
| Runtime protocol | 3–5 | 12–20 | Compose startup, input string, call and result protocol, partial writes, decimal output, status and the induction over block runs. |
| **Shared total** | **44–84** | **176–336** | |

The estimate includes a semantic model of the Gamma subset used here.
A checked correspondence between that model and each target's
runtime bytes belongs to the target estimate. A verified compiler for
arbitrary Gamma programs, or a proof of the tools that built the host
compiler, would have wider scope. An alternative for a file theorem
is to check the emitted code and data against the module and a fixed
runtime contract after each translation. That approach can remove the
host compiler from the trusted base of each accepted instance. It
requires a separate completeness argument to show every compiler
success is accepted.

## Invariants behind the estimate

Associate each allocation with one interval. The intervals fill
the heap from its base in allocation order. A heap row gives the
identity of the allocation, its charge and the identities of the
objects it references, in field order. The identity can include
immutable data. Dynamic references in frames and fields must name
allocations in the heap. Each reference in a heap row points to an
older allocation. Two lists of identities specify which pairs are packed
and which are wide. Either kind costs sixteen bytes.

The following results hold for the models in `vm/account`.

* `KAH-READ` and `KAH-READ-HALF` recover both fields from a pair
  made from words whose last three bits differ from 6. `KAH-WHOLE`
  gives both readings of a wide pair for unrestricted fields.
  `KAH-BYTE` rules out the low byte of the mark in a legal half.
  `KAH-PACKED` and `KAH-APART` distinguish packed pairs, wide pairs
  and boxes. `KAH-WIDTH-PAIR` and `KAH-WIDTH-BOX` give the physical
  width of each from its first word.
* The descending scan starts with the frame roots and visits the
  fields of each marked object. Each object has its final mark by
  the time the scan reaches it. The marks form the least closed set
  containing the roots. `KAC-SURVIVE` gives exactly the marked rows
  in their original order. `KAC-LIVE-EXACT` gives their charge.
  By `KAC-BALANCE` this is their physical size plus eight bytes per
  packed pair minus eight bytes per wide pair.
* `KAD-TARGET` places the target of any root or live edge among
  the survivors. `KAD-BELOW` gives strict descent of object addresses
  for positive widths. The second pass reads and writes in increasing
  address order. For fixed widths `KAG-WRITE` puts each destination at
  or below its source, even inside a single moving object. `KAY-RETAIN`
  bounds the space below an object also when some survivors shrink.
* On native targets `KAD-WITHIN` puts a tagged reference within
  its row if the row is wider than six bytes. `KAN-BOTH` shows
  that a near pair stores two legal halves in one word and both
  readers recover the fields. `KAN-CROSSING` covers a move below
  the line for fixed widths. `KAY-PRESERVE` allows a high target
  to become a near pair when each survivor keeps or reduces its
  width. `KAN-MIXED` gives the remaining field comparisons of one
  equality step, for any two forms of pair.
* For the collector `KAK-MARKS` gives the marks left by the
  downward pass in each block. `KAK-GOALS` adds the count of earlier
  marks to the goal written by the upward pass to recover the new
  place of each survivor. `KAK-TOTAL` gives the final size in words.
  `KAK-REFERENCE` uses both passes to calculate the tagged address
  for a root or a live edge. `KAK-FITS` bounds the goal within its
  group and `KAK-GAPS` justifies counting the unmarked words.
  `KAK-ROUTINE` proves the four arithmetic steps of `ones` count
  the bits of a word of 64 bits, with masks modelled by remainders
  in each field and shifts by division. `KAK-PREFIX` uses that
  result on the complemented marks with the bit for the survivor
  at the top and zeros below the bits of the block. The count of
  gaps gives the same offset as counting the earlier marks.
* On WebAssembly both kinds of pair have tag 2. Every reference
  fits in a half, even when the object that holds it lies near
  the end of the heap. The tables therefore use the same widths
  for both layouts. The count used in `KAK-NEW` is the number of
  earlier marks, as in the WebAssembly routine.
* `KAQ-CHARGE` and `KAQ-TEST` give the heap charge as
  `quota - threshold + free` and the collection test as
  `free >= threshold`. For histories of ordered heaps,
  `KAQ-HISTORY` equates the account read from these registers
  with the specification. If frame and object charges are
  nonnegative, `KAQ-MEMORY` bounds the space taken by frames and
  heap at each instruction, before any collection, by three halves
  of the specified peak. Without wide pairs, `KAQ-NARROW` bounds
  the size of the heap by its charge, so the specified peak itself
  suffices for frames and heap together.

To apply the models to the collectors, show that the words in frames
and object fields give exactly the required roots and edges. Show that
`inheap` recognizes dynamic references and excludes control words,
immediates and static references. Justify bitmap searches, the choice
of pair widths and tags, the witnesses for legal halves, and every
machine bound on addresses, counters, shifts and table indices.
Justify overlapping moves when a pair shrinks, and relate the
arithmetic of `ones` to the operations of each machine.
On WebAssembly justify counting the earlier marks by `i64.popcnt`
and show that a half-word store preserves the other half. The early return
when nothing can be reclaimed, the equality stack, the Gamma loops
and the emitted instructions still need implementation proofs.

The estimate allows for the memory representation, loop invariants
and composition. The 33 procedures of `numbers.gamma` have separate
exactness, normalization and space obligations. A few hundred lines
apiece plus larger inductions for the greatest common divisor, signed
operations and normalization give the arithmetic range. The lower
estimates assume common loop and memory lemmas work across procedures.

Run from the repository root. On 2026-12-25 the compiled checker
accepted the collector, pair and quota books. The ten account books
below occupied 9,847 lines. The nine shared Gamma sources occupied
2,311 lines with 108 procedures. WebAssembly adds the 154 lines and
two procedures of `vm/wasm/enter.gamma`. See `vm/runtime/README.md`
for source sizes and build commands.

```sh
sh vm/account/check.sh
sh vm/account/check.sh --address
sh vm/account/check.sh --distance
sh vm/account/check.sh --early
wc -l vm/runtime/*.gamma vm/wasm/enter.gamma
grep -c '^proc ' vm/runtime/*.gamma vm/wasm/enter.gamma
for book in heap closure cursor space address pairs quota distance tables early
do
  cat "vm/account/$book.statements" "vm/account/$book.structured"
done | wc -l
```
