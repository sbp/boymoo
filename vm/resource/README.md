# Reversal with exact costs

[reverse.core](reverse.core) reverses a string of arbitrary bytes.
The [compiled module](reverse.vm) has two functions. For an input of
length n, write B for the cost of one string, including the header
and padding. The result holds even when collection occurs.

```text
B            = 8 + 8 ceil(n/8)
instructions = 7 + 6n
peak bytes   = 88 + 2B + 32n
```

Run `sh vm/check.sh --translation` from the repository root for
the [full theorem](actual.statements). On 2026-12-24 the compiled
checker accepted `KRM-TRANSLATION`. It ties the compiler's output to
the instruction rows, proves agreement with the Core function for
every input and proves both formulas with sparse sampling.

The ACL2 event [`KF-PROGRAM-EXACT`](cross.statements) states the
returned string and both costs for this module. From the repository
root, run `sh vm/check.sh`. On 2026-12-24 the compiled checker
accepted the complete resource book. Its proof relates three descriptions
of the same computation.

The [register interpreter](rows.statements) supplies the executed
instructions, their operands and the result of each transfer.
`KY-PROGRAM-EXACT` in [run.statements](run.statements)
states this formula for execution by blocks, with an explicit heap,
threshold and collection rule. The event `K-PROGRAM-EXACT` in
[reverse.statements](reverse.statements) states the same formula
for an additive account. `KY-AGREEMENT` equates the two functions on
every input. Both return the pair of counts.

`K-CHARS` converts the input to
a list of characters, `K-SIZE` counts its conses, and `K-STORAGE` adds
a header to the payload computed by charging eight bytes on the first
character and again as each group of eight fills and another starts.

## Why these are the executed instructions

Function 0 keeps the input string in register 0. The first lambda binds
the converted list to register 1. The second takes the result of a call
as its argument, leaving the caller suspended until that value arrives
in register 2. Its three instructions appear in `K-ENTRY-CODE`.
Function 1 takes the unprocessed suffix X in register 0 and the reversed
prefix A in register 1. Its execution splits as follows.

| PCs | Condition | Effect |
|---|---|---|
| 0, 1 | Always | Test whether X is a cons and branch to 6 if false. |
| 2, 3, 4, 5 | X is a cons | Read the tail and head, cons the head onto A, and transfer to the same function on the tail and the new accumulator. |
| 6, 7 | X is empty | Convert A to a string and return it. |

Each transfer shortens X by one and prepends its first character to A.
By induction the ordered sequence consisting of the reverse of A followed
by X is the original input. Thus on exit A contains exactly the input
backwards. `K-FINISH` models this accumulator. `K-OUTPUT-LENGTH` proves
that its length on exit is the sum of the two argument lengths, hence n
from the initial call. The output costs B.

## From instruction rows to reachable objects

`KF-EXEC` executes a sequence of instructions up to and including the
first call, tail transfer or return. Its program counter is a suffix
of the complete function. A taken branch fetches a new suffix by
indexing the function from the beginning. The interpreter records
the trace, the stopping instruction and all register values at the
transfer. A list as long as the instruction tape bounds execution
within one activation, since the branch only goes forward.

The [row proofs](rows.structured) establish the following facts.

* `KF-ENTRY` gives the suspended caller with registers S, the
  characters of S and NIL. `KF-INITIAL` reads the call arguments
  from those registers and the constant pool.
* `KF-STEP` derives the six-row trace for nonempty X and the four
  registers X, A, cdr of X and the new accumulator. The last write
  before transfer is the cons. `KF-ARGUMENTS` proves that the next
  frame receives the last two values, in order.
* `KF-EXIT` gives the four-row trace on reaching the end of X.
  `KF-RESULT` identifies the result of converting A to a string.
  `KF-RESUMED` and `KF-DELIVER` show that the entry returns the
  value written to its destination.

The [composition proof](cross.structured) uses these facts to run
one frame after another. `KF-WALK` follows the transfer selected by
the executed instructions. A separate list limits the number of tail
transfers. The proof uses X itself for that limit. Each tail transfer
consumes one cons and the exit path needs none.

`KF-PUSH` obtains the new heap record from register 3. `KF-ROOTS`
uses the same four slots to supply the collector, assigning the
input-list tag to slots 0 and 2, the accumulator tag to 1 and 3.
`KF-COLLECTION` identifies this transition with `KY-NEXT`.
On exit, `KF-STRING` computes the new string charge from the actual
accumulator in slot 1. The [padding proof](pad.structured) proves equal
charges on equal-length lists for every initial number of free bytes.
`KZ-OUTPUT` specializes this result to the complete accumulator.

`KF-AGREEMENT` now proves the register execution has the block costs.
`KF-VALUE` proves the returned value on that same sequence of calls.
`KF-OBSERVATION` combines them with the entry and the return.

## Why summing allocations gives the peak

Both frames are present at the final conversion. They cost 40 and 48
bytes. Every tail transfer replaces the 48-byte frame with a frame of
the same size. No frame has been popped yet.

All allocated objects are reachable at every possible collection up
to and including that conversion.

1. The input string and every cons of the input list remain accessible
   through the suspended entry frame.
2. Before the loop, A is NIL. After each cons, register 3 of function 1
   points to the new cons and through it to every earlier accumulator
   cell. The tail transfer places that reference in register 1 and
   clears registers 2 and 3.
3. The final conversion writes register 2 while register 1 still holds
   the complete accumulator. The output string joins the live objects.

A collection therefore removes zero bytes throughout that interval.
No allocation or frame growth follows it. The sample after the last
conversion realizes the peak, even for empty input. This permits an
additive accounting of heap allocations and frame pushes in any order.
In particular, grouping the caller's return with its other instructions
does not move any chargeable allocation.

## Retention under collection

[live.statements](live.statements) uses the same heap records and
collector as the copy program below. The strings have identities 0 and
1. A list cell has identity `(tag . suffix)`, with tag 0 for the input
list and 1 for the accumulator. The suffix starts at that cell.
Successive suffixes have different lengths and the tags separate the
two lists, so equal contents cause no collision. The only possible
reference in a cell is its tail. Each tail is older than its parent.

`KR-HEAP` builds the two lists over the input string. At entry both
lists are empty. After the first conversion the input list is complete
and the accumulator is empty. Each loop allocation prepends one
accumulator cell. The output string is the last allocation.

* `KR-PASS` checks that each row is marked when the collector visits it.
  `KR-COLLECT-ALL` proves that a successful pass gives back exactly
  the original heap, with the new threshold computed on its full size.
* `KR-PASS-CHAIN` proves by induction that a marked head suffices to
  pass an entire list. Each cell marks its successor. All marks for
  other objects survive this traversal.
* `KR-BOTH` proves that the two list heads and the input string suffice
  for the whole heap. An empty list requires no root. `KR-OUTPUT`
  covers the last conversion with the output also rooted. Both theorems
  permit arbitrary additional roots.

Run `sh vm/check.sh` from the repository root. On 2026-12-24 the
checker accepted these events in the resource book.

## Execution with collection

The [block execution proof](run.structured) carries the current heap
and threshold from one allocation to the next. Heap growth can trigger
collection at initialization, on conversion to a list, on a loop cons
or on output conversion. Between allocations the heap remains below
its threshold. A collection on the last conversion cannot affect the
peak, since only two returns follow.

| Point | Sample taken | Subsequent state |
|---|---|---|
| Entry | 40 + input charge | `KY-INPUT` applies the threshold test to the input alone. |
| List conversion | 40 + total after all list cells are added | `KY-ENTER` checks the heap rooted by the input string and list. |
| Call | 88 + total after the conversion's collection test | The active frame starts with the whole list and NIL. |
| Loop cons | 88 + total including the new cell | `KY-NEXT` checks the heap with the two frames' roots. The tail transfer starts the next iteration. |
| Output conversion | 88 + total including the output string | The remaining instructions return that string. |

`KY-REGS` includes the input, its list and the newest accumulator.
`KY-EXTRA` supplies the three other callee slots at the cons.
`KY-STEP-HEAP` proves that after checking the threshold, the heap is
the previous heap extended by one cell. The next threshold is still
passed to the recursive call. Nothing in the induction predicts which
iteration will collect.

`KY-BOUND` gives a lower bound on the peak of a suffix, namely the
charge of the state at its start. The next iteration therefore covers
the pre-collection sample of the cons, because all those objects were
retained. `KY-WALK-EXACT` proves by induction that the loop peak is
the final conversion sample and that the time is the block count.
`KY-CALL-PEAK` shows that the call sample covers both earlier samples.
`KY-AGREEMENT` composes these results with the additive calculation.

## A sample at every instruction

The [history book](history.statements) feeds this same computation to
the [general account](identity.md). The history has one row just before
each instruction, including every branch, transfer and return. Every
row supplies the stack charge and any objects allocated on the way to
that row. At each collection point it also supplies the register roots.
The general account takes all the samples and applies its threshold
test on every row.

At entry the heap receives one input string. The next row prepends the
entire sequence of cons records for the list conversion. The call adds
48 to the stack charge. From then on, `KG-TRACE` uses the register
interpreter's executed rows, live registers, transfer instruction and
outgoing arguments. The trace of a loop block ends in either a tail
transfer or a return. In both paths only the penultimate instruction
allocates. The fresh object therefore appears in the transfer's row.
The final row is the caller's return with just its 40-byte frame.

1. `KG-FIRST` gives the cost of one row followed by any continuation.
   The peak includes the full charge of the new records before any
   collection. `KG-SPACE` shows that when all objects are reachable
   the next threshold exceeds the charge of this same heap.
2. Between allocations the collector ignores the roots since the heap
   is below threshold. The history supplies empty root lists there.
   `KG-PAUSE` proves that every such row still adds a step, and that
   the peak of the continuation suffices when it covers the current
   occupancy. `KG-BLOCK-COST` proves this bound using the positive
   charge of the fresh object.
3. `KG-FINAL` includes the collection test for the output and both
   returns. The final caller has dropped the callee and its accumulator.
   Its sample cannot exceed that taken before popping the callee.
4. `KG-AGREEMENT` relates the entire loop history to `KY-WALK`. The
   history includes the caller's final return, which the block model
   counts in the entry trace. `KG-EQUIVALENT` accounts for the two
   remaining entry instructions and proves equality of the costs.
5. `KG-PROGRAM-EXACT` gives the closed forms for the first two fields
   of `KV-RUN` on this history. The name independence theorem also
   applies to its complete sequence of samples.

## Deriving the allocation sites

The [instruction accounting book](sites.statements) derives the
history by executing the tape. `KK-ROWS` follows the branch and
register rules of `KF-EXEC`. After each ordinary instruction it uses
the opcode and register values to compute an accounting row.

* `KK-CONS` reads the new cell from the destination after the write.
* `KK-CONVERT` reads the target type before the write. A conversion
  to LIST allocates the chain in the destination. A conversion to
  STRING uses the list in the source register for the string charge.
* Other non-transfer instructions in these functions allocate nothing.
  Their rows still carry the current stack charge.
* Entry to the loop function adds a row for the transfer, using the
  sizes of both frames. `KK-TURN` follows the transfer kind and the
  actual argument vector. On return it supplies the final caller row.

`KK-STEP` and `KK-EXIT` check both paths, including the instruction
positions of the cons and the final string conversion. `KK-LOOP`
combines any number of blocks. `KK-SITES` proves that this execution
and `KG-HISTORY` give identical lists of rows, including all stack
charges, fresh records and supplied roots. `KK-PROGRAM-EXACT` states
the result and both cost formulas for this execution.

## Relating the formulas to ordinary lengths

The [length book](length.statements) defines reversal independently
of the tail loop. `KN-REVERSE` appends the first element to the
reversal of the remainder. `KN-FINISH` proves that the accumulator
algorithm returns this reversed list followed by its initial
accumulator. `KN-LENGTH` identifies the size function with LEN.

Let n be the length of the input character list. `KN-WORDS` emits
one marker for each new word of payload. Let w be the length of the
result with no space initially available. `KN-WHOLE` identifies the
charged payload with 8w. `KN-PADDING` gives 8w = n + r, where r is
one of 0 through 7. Thus w is exactly ceil(n/8). The final event
`KN-EXACT` gives the reversed bytes, 7 + 6n instructions and
104 + 16w + 32n peak bytes for `KK-REPORT`.

Run `sh vm/check.sh --history` from the repository root.
On 2026-12-24 the compiled checker accepted the book. Its statements,
[history proof](history.structured), [instruction proof](sites.structured)
and [length proof](length.structured) added 44,275 canonical bytes.
The entire book with its dependencies measured 155,258 canonical bytes
and the certificate measured 306,882.

## Counting whole blocks and keeping a running charge

The [combined theorem](valid.statements) uses two ways to reduce
accounting work. The instruction counter adds the length of a basic
block at its entry. The heap counter adds the charge of the fresh
objects to a running total. A collection sets this total to the charge
of the survivors.

`KRO-EXACT` proves that this combination gives the same reversed
string, 7 + 6n instructions and 104 + 32n + 16 ceil(n/8) peak bytes
for every input. Here n is the length of the input in bytes.
The block proof in `account/reversal.statements` computes block marks
from the opcode numbers and aligns the executed rows with those marks.
The heap calculation uses the rows of `KK-HISTORY`.

The proof of the heap calculation has three parts.

1. The [freshness book](fresh.statements) proves `KRO-HEAP` and
   `KRO-FINAL`. The two string identities are distinct atoms. Each
   list cell has a pair as its identity, with a different tag for
   each list. Within a list the suffix identifying a new cell is
   strictly longer than every suffix in the tail. Thus no older
   record has the new identity or refers to it. This argument also
   covers repeated input bytes and lists with equal contents.
2. The [validity proof](valid.structured) checks the heap before
   every collection test. A nonallocating step during the loop leaves
   the heap below threshold. A cons extends the accumulator with one
   fresh record. The entry and exit conversions account for the input
   cells and the output string. `KRO-VALID` proves the allocation order
   condition for the full execution, starting in the empty heap.
3. `KRO-PHYSICAL` uses that condition in `KAC-PHYSICAL`. The
   runtime can name the objects otherwise, by a sequence of swaps, store
   the pairs in 8 or 24 bytes in any way, and change its root lists
   subject to the [coverage test](identity.md). The entire sample
   sequence agrees, including the collection decisions and
   thresholds. `KRO-EXACT` combines the peak from these samples with
   the block count and the register result.

On 2026-12-24 `sh vm/check.sh --physical` at the repository root
checked these results. The statements and proofs add 21,203 canonical
bytes. The full book measures 229,005 bytes and its certificate
549,112. The theorem concerns the block counter and collector models.
It leaves the translation of the module into machine code and the realization
of these models in that code open.

## Checking the complete translation of this program

The `--translation` command compiles [reverse.core](reverse.core) and
compares the output with [reverse.vm](reverse.vm) byte for byte. It
includes the two Core definitions verbatim in the checked book, checks
the entry declaration and inserts the emitted lines as a list of
strings named `KRM-LISTING`. This step only quotes lines. It does
not parse operands or identify branch targets.

The [serialization proof](actual.structured) works in the other
direction. `KRM-EMIT` starts with the pool and two instruction tapes
used by the interpreter. It emits the fixed module header, the
constant records, the function headers with calculated instruction
counts, and every instruction. Its vocabulary is restricted to this
module, including the two symbol constants and single-digit operand
magnitudes. `KRM-WIRE` proves equality to all 18 lines of the listing.

The [sampling proof](width.structured) establishes nonnegative fresh
allocation charges at every step. `KRW-EXACT` applies
`KAS-REDUCED` to the collector of the runtime. It suffices to observe
occupancy at collections, before decreases of the stack and at the
last instruction. Any extra observations are allowed.

The single equation in `KRM-TRANSLATION` compares four fields.
The first is the listing just proved equal by `KRM-WIRE`. The
second is the register result, proved equal to the call
`(KR-REVERSE S)` from the original Core program. The last two
are the block counter and the sparse peak, equated to the formulas
above. The theorem quantifies over the input, the object renaming,
the layouts of the pairs, candidate root lists and extra observation flags.
This validates one translation. A proof for arbitrary source programs
would additionally have to establish what the compiler emits.

The runtime keeps no count of the bytes charged. It reads the charge off
three registers, which the [quota
book](../account/README.md#the-charge-from-three-registers) models.
`KRM-RUNTIME` carries the two formulas to this account. The steps and the
peak that the registers give for this program are 7 + 6n and
104 + 32n + 16 ceil(n/8), for every input, every address at which the heap
begins and every choice of the pairs that take 8 bytes and those that take
24. The proof applies `KAQ-EXACT`, whose hypothesis on the history is
`KRO-VALID`. The same two steps serve any program with an exact cost.

On 2026-12-24 `sh vm/check.sh --translation` reported 14,724
canonical bytes for the two Core functions, the listing and the
additional statements and proofs. The book with all dependencies
measured 299,584 bytes and its certificate measured 684,827.

## Checked calculation and boundary

`K-BLOCK` counts each instruction in a quoted trace and uses `K-BYTES`
for allocations and frame pushes. Three block theorems evaluate the
entry, loop and exit paths. `K-WALK-EXACT` is an induction on the suffix
with arbitrary accumulator. It proves 6n + 4 instructions and 16n + B
new bytes from the loop with n characters left and a final string of B
bytes. `K-REVERSE-EXACT` combines this with the initial state, conversion,
call and return. `K-PROGRAM-EXACT` substitutes the input-dependent costs.

The checker establishes the recurrences, their closed forms, accumulator
length, retention given the stated roots and termination obligations. In
[bridge.statements](bridge.statements), `KR-CHAIN-BYTES` gives the heap
increase from building a list over any existing heap.
`KR-PEAK-AT-OUTPUT` proves that the peak in `K-PROGRAM` equals the
charge of the two frames plus the sum of the actual object charges in
`KR-LAST-HEAP`, with the complete accumulator from `K-FINISH`. The proof
uses the fixed functions, frame widths and root tags of this program.
Its interpreter implements just the instructions needed for this
example. General module decoding and the host implementations remain
outside the proof. From the repository root on 2026-12-24,
`python3 -B vm/resource/test.py --modules` checked the full tape,
constant pool and quoted traces against the example module, and the copy
instructions against the second module.

Run from the repository root. On 2026-12-24 the compiler emitted
the exact bytes of `reverse.vm` and the checker reported
`check: accepted`. The two sources measured 2,859 and 5,006 canonical
bytes and the resulting certificate measured 15,517.

```sh
sh vm/resource/check.sh
python3 vm/tools/size.py vm/resource/reverse.statements \
  vm/resource/reverse.structured build/vm/resource/reverse.proofs
```

## Boundary tests

From the repository root, `python3 -B vm/resource/test.py` compiles the
four modules for x64, AArch64 Linux, RV64 and WebAssembly. It checks
output, instruction count and peak bytes in 16 cases per target. For
reversal of 530,000 bytes the predictions are 3,180,007 instructions and
18,020,104 bytes.
`python3 -B vm/resource/test.py --native` also compiles `reverse.core`
with the native compiler and checks all ten reversal outputs. On
2026-12-24 all 16 predictions and all ten native comparisons passed.

* [threshold.vm](threshold.vm) makes two successive full copies,
  overwriting the only reference each time. The frame costs 24. With
  B = 4,194,296, the first copy leaves 2B below the threshold so the
  second peaks at 24 + 3B. With B = 4,194,304, the first copy reaches
  the threshold exactly and discards the original. The next peak is
  only 24 + 2B. This checks both comparison direction and sample order.
* [roots.vm](roots.vm) uses B = 4,194,304. The suspended caller holds
  the input in the destination of the call. The first padded string
  triggers collection at 2B, retaining both strings. The third triggers
  collection at 4B. The caller still holds the input, and the callee
  holds the first and third strings. Thus 3B survives, and the next
  threshold is 6B. The last two allocations take the total to 5B.
  With both frames the peak is 72 + 5B = 20,971,592.
* [shared.vm](shared.vm) keeps two references to one input string,
  one direct and one through a cons. Both suffice together and the
  cons suffices alone, as proved in the [root book](identity.md).

## The copy program with collection

The ACL2 event `KX-EXACT` in [threshold.statements](threshold.statements)
gives the exact resources of [threshold.vm](threshold.vm). Let B be
the padded byte charge of the input including its header. The function
`KX-PROGRAM` returns the following pair for every positive charge.

```text
instructions = 3
peak bytes   = 24 + 3B    if 2B < 8,388,608
             = 24 + 2B    otherwise
```

This example keeps one register. The instruction `subseq 0 0 -3 -1`
uses the integer 0 and NIL from the module as the starting index and
end. The entire string is copied into its own register. Both copies and
the input have the same contents, yet each is a different heap object.
Only the newest is reachable from the single register at a sample.
The following return writes those contents with no further allocation.

The cost interpreter `KX-RUN` recognizes these two instructions. A
state pairs a heap of allocation records with its current threshold.
The only information it needs about a string is its allocation identity
and byte charge. Each recursive step samples the one-register frame
and the whole heap before collection, runs the threshold test, and
copies the retained newest string. A collection uses the actual
`KH-MARK` and `KH-SCAN` functions of the heap theorem in `vm/account/README.md`
to retain marked objects and set the next threshold from the survivor
charge. No suffix of the trace follows the return, so collection at the
final sample cannot change the measured maximum.

`KX-COLLECT-ENTRY` and `KX-COLLECT-PAIR` give the retained heap and
new threshold in each possible nonterminal collection. Collection at
entry retains the input. If this happens then B already meets the
threshold and the next limit is 2B. `KX-FIRST-COPY` computes the
two-object state. `KX-FINAL-TWO` proves that its continuation costs two
steps and peaks at the larger of that state and the last sample.
`KX-EXACT` combines these facts, including the case of an input that
triggers collection at entry. The separate closed evaluations
`KX-BELOW-EXAMPLE` and `KX-AT-EXAMPLE` test the boundary itself.

The correspondence from a full slice to a fresh string of equal length
is a direct use of the primitive specification. The proof checks the
execution on this size abstraction, including reclamation and sample
order. Deriving host string operations remains outside this proof.
`K-INPUT-POSITIVE` proves that the padded charge of a string is strictly
positive. Substitution for B then gives `KX-STRING-EXACT` without any
size hypothesis. The joint book includes both results.

For a small independent check, run the following commands from
the repository root. The second command selects the dependencies
of the result for all strings from the resource book. On 2026-12-24
the checker accepted the selected book with an empty library at
16,158 source bytes and 23,996 certificate bytes.

```sh
sh vm/check.sh
python3 -B vm/lowering/image/audit.py build/vm/check/resources KX-STRING-EXACT
```

Run from the root. On 2026-12-24 both groups gave `check: accepted`.
The additional statements and proof measured 3,266 and 8,139 canonical
bytes.

```sh
sh vm/check.sh
python3 -B vm/tools/size.py vm/resource/threshold.statements vm/resource/threshold.structured
```

## Repeated collection at a fixed peak

[cycle.core](cycle.core) copies the string in its second argument once
per input byte. The first copy pads the input with zero bytes to
8,388,600 bytes. Every subsequent copy has the same length. For n input
bytes, at least five, with the input charge B strictly less than
8,388,608 bytes, [`KCC-EXACT`](cycle.statements) gives

```text
instructions = 5 + 5n
peak bytes   = 33,554,480
```

In the [compiled module](cycle.vm), the two entry instructions obtain n
and transfer to a four-register frame. The loop executes a zero test
and branch, followed by either a return or three more instructions.
They decrement the counter, copy the string and transfer to the next
iteration. In this range the counter and its decrement are immediate.
The frame charge is 48 bytes and never grows in the loop. Each copy
allocates M = 8,388,608 bytes including the header. At the collection
test the old and new strings are in registers 1 and 3. No other string
is reachable.

| Copy | Heap before collection test | Heap after test | Threshold after test |
|---|---:|---:|---:|
| 1 | B + M | B + M | 2B + 2M |
| 2 | B + 2M | B + 2M | 2B + 2M |
| 3 | B + 3M | 2M | 4M |
| 4 | 3M | 3M | 4M |
| 5 | 4M | 2M | 4M |

Copy 2 falls short of its threshold by B. Copy 3 exceeds it by M − B.
The third collection test leaves the same state as the fifth, up to
the names of the two survivors. The fourth and fifth lines then repeat.
Every additional pair of iterations therefore allocates and reclaims
16,777,216 bytes while leaving the peak unchanged.

The [proof](cycle.structured) uses a list X of iteration markers with
one marker per byte, plus the charge B. It proves the formula for
every such list with at least five markers and every positive numeric B
below M, independently of one another. `KCC-TIME` counts the quoted
instruction paths. `KCC-WALK` carries a heap of individual string
records, the threshold and the peak. `KCC-CHECK` calls the same marking
and retention functions as the other worked examples. After each
collection of four objects, it exchanges identities 3 and 1, and 2 and
0, throughout the surviving state. The [permutation theorem](identity.md)
justifies using local names this way. `KCC-STABLE` proves by induction
that the two states alternate without increasing the peak.
`KCC-SCHEDULE` establishes the complete sequence of collection
decisions for every length with B in this range. The first, third and
every subsequent odd-numbered copy trigger collection. The
`KCC-STRING-EXACT` event substitutes the actual character list and
its padded charge for the two parameters of `KCC-EXACT`.

This size model takes the path and the two roots at each copy from
the register layout. The countdown and the padded string contents are
reasoned about directly. The checker verifies the event for the size
model. Run the following from the repository root.

```sh
sh vm/resource/check-cycle.sh
python3 -B vm/resource/cycle.py
```

On 2026-12-24 the compiler emitted the exact example module and the
checker accepted the proof. The added source measured 26,102 canonical
bytes and the certificate including dependencies measured 223,079.
The test checked the quoted paths against the module. For nine inputs
of lengths 0 to 17 it checked all output bytes against native execution
and both machines. It also checked both counts, including the first
four iterations before the peak stabilizes.

## Executing the proof definitions

The [model test](model.py) extracts the definitions called by a short
driver directly from the statement books. It builds the driver and
those definitions as one native program and one Kestrel module. The
driver evaluates `KK-REPORT`, `KY-PROGRAM`, `KN-REVERSE`,
`KCC-PROGRAM` and `KCC-FLAGS`. It returns the reversed bytes, the
two sets of counts and the complete sequence of collection decisions
for the copy loop. The model stores a record for each string. It needs
no payload buffer for any of the 8 MiB copies.

Run `python3 -B vm/resource/model.py` from the repository root and both
VMs built. On 2026-12-24 all three executions agreed with the formulas
on 19 inputs from 0 to 256 bytes. For the input containing every byte
value, the two VMs reported 86,535,909 instructions and 3,800,920 peak
bytes for executing the model itself. These are separate from the
predicted costs of the programs that it models.

## Measuring shared objects by their effect on the peak

[graphs.py](graphs.py) makes a module that constructs two equal strings,
two symbols, a complex number with equal fractional parts and a pair
reachable through both fields of another pair. The two fractions are
fresh. Each contains a 65-bit numerator and a 63-bit denominator, so
each costs 24 + 24 + 16 = 64 bytes. All objects together cost
32 + 48 + 24 + 128 + 32 = 264 bytes.

The eight input bits select which of eight registers continue to point
into this graph. The test associates each register with a set of
identities and takes the union over the selected registers. Let B be
the sum of the charges of that union.

One padded string forces collection, overwriting the input slot. Then a
tail call replaces the ten-register frame with a 48-register frame.
This adds 304 bytes, more than the collector could have reclaimed, so
the final sample is maximal. The peak is exactly 400 + 8,388,608 + B.
The instruction count is 36 plus the number of zero bits, since each
zero causes one extra move.

Run `python3 -B vm/resource/graphs.py` from the repository root to check
all 256 subsets on both machines. The test compares the predicted steps,
peak and bytes returned by reading a symbol name after collection. On
2026-12-24 all predictions matched, with 20 distinct live byte counts
from 0 to 264.
