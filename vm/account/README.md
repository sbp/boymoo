# Resource accounting

Kestrel defines a step at each instruction and a byte charge at each
state. The fast machine charges a block at a time, copies surviving
objects when the heap reaches its threshold and samples the peak
only at selected points. The books below state the conditions under
which those choices give the specified observations. The tests
exercise the corresponding transitions in compiled implementations.

| Question | Checked model | Implementation test |
|---|---|---|
| When can a whole block be charged? | [Block boundaries](#where-a-block-must-start) and [prefixes](#reading-the-counter-at-an-interruption) | [Emitted counter updates](#checking-generated-counter-instructions) |
| What survives collection? | [Reachability](#why-the-marks-are-exactly-the-reachable-identities) and [copying](#following-references-in-a-queue) with [word scanning](#scanning-the-words-in-the-copy) | [Bytes in both heap areas](#checking-the-collectors-bytes) |
| When must the peak be sampled? | [Cursor history](#from-the-cursor-to-complete-resource-reports) and [sampling rule](#deriving-the-sampling-schedule-from-allocations) | [Running counters](#observing-the-running-counters) |
| How do these costs apply to a program? | [Compiled branches](#exact-paths-through-a-compiled-expression), [reversal](#the-block-counter-on-the-reversal-program) and [two collections](#an-example-with-two-collections) | [Two instruction logs](#comparing-instruction-traces-across-both-machines) |

Refinement of the generated x86-64 instructions and the physical
object representation to these models remains open. Each section
gives the commands for checking its claims.

## Counting instructions by block

A mark on an instruction says that a block starts there. The translator
charges a whole block at its mark. The [block book](blocks.statements)
models a program counter by the list of marks from the current instruction
through the end of its function. The empty list indicates the end.
For example, the list `(T NIL NIL T NIL)` represents entry to a block
of three instructions followed by a block of two. A trace lists program
counters in execution order. It may visit any block any number of times.

`KAB-VALID` allows a step to reach the next instruction in layout order.
It also allows a transfer from the end of one block to the start of
any block or to the end of the run. This applies to jumps, calls,
returns and refusals. `KAB-DEBT` counts consecutive unmarked instructions
beginning at its argument. At a block entry the charge is one plus
the debt at the next instruction in layout order.

The [proof](blocks.structured) works on every suffix of a valid trace.
The sum of charges on the suffix plus the debt at its beginning equals
its instruction count. For a transfer across blocks the next debt is
zero both in layout order and in execution order. For an ordinary step
the two orders have the same successor. This gives the induction step.
At the start of a run the debt is zero, so `KAB-BLOCKS-EXACT` gives
equality of the charged total and the number of instructions.

On 2026-12-15 the following commands at the repository root gave
`check: accepted`, 994 and 4,106 canonical bytes of source and 5,247
bytes of certificate for this book.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/blocks.statements \
  vm/account/blocks.structured build/vm/account/blocks.proofs
```

## Reading the counter at an interruption

A run may be interrupted in the middle of a block. Let P identify
the next instruction before its block charge, or be empty at the end.
Record the executed positions in a list R, latest first. The predicate
[`KAY-VALID`](prefix.statements) requires an initial block entry and an
allowed edge from each executed position to its successor, including
the final edge to P. No continuation of the trace is required.

The [prefix proof](prefix.structured) gives the equation

`KAB-TICKS(R) = KAB-STEPS(R) + KAB-DEBT(P)`

for every such R and P. The debt counts the instructions already
charged but still to execute. For a block of length three after just
one instruction, the charge is three and the debt is two. The debt is
zero on entry to a block and after returning to the host or refusing.

In the induction step the newest executed instruction either consumes
one unit of debt or starts a block. In both cases its debt on arrival
plus its charge equals one plus the debt on departure. The edge rule
allows the layout successor to be replaced by the actual successor.
Thus the unexecuted suffix can be subtracted even when the program
has no finite complete trace.

On 2026-12-15 the following commands at the repository root gave
`check: accepted`, 303 and 1,594 canonical source bytes and 8,282
certificate bytes including the block book.

```sh
sh vm/account/check.sh --prefix
python3 -B vm/tools/size.py vm/account/prefix.statements \
  vm/account/prefix.structured build/vm/account/prefix.proofs
```

## Where a block must start

The [control flow book](flow.statements) derives the entry and exit
conditions of the block theorem. Each instruction supplies a label, an
opcode and an optional branch target. A position pairs a reversed list
of preceding instructions with the remaining instructions of the
function. At a position, `KAM-MARK` checks for the function entry, the
successor of a possible exit and any label targeted by a jump in either
part of the function. Searching both parts covers forward, backward and
self jumps.

`KAM-LEGAL` checks positions in execution order. It allows moving to the
next position in layout order. A transfer to another position must be
a jump to the stated label in a function containing that jump, a call
or tail transfer to a function entry, a return to a call continuation
or to the host, or a possible refusal. This check is deliberately
independent of the register values and call stack. For example, it
permits a return to any call continuation, which suffices for counting.

The [proof](flow.structured) shows that the mark lists for any such
trace satisfy `KAB-VALID`. For a jump, the presence of the source
instruction suffices to mark its destination. For a call, return or
refusal the boundary follows from the adjacent opcode or function
entry. Theorem `KAM-COUNT` proves that charging the resulting spans
on a legal trace from a function entry gives its exact length. A
refinement proof must still connect the Gamma operations on row
addresses and the emitted counter updates to this model.

On 2026-12-15 the checker accepted the combined book. Its certificate
measured 18,286 canonical bytes including the block book. The two
control flow sources measured 2,482 and 12,175. Run from the repository
root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/flow.statements \
  vm/account/flow.structured build/vm/account/flow.proofs
```

## Block charges on a compiled expression

A resolved instruction stream uses a register or a pool entry for
each operand. The numeric executor uses the
reference jump operations and accepts a trace only when every program
counter agrees with execution and the trace ends exactly at completion.
An operation table supplies the result of an application. One such
application costs one row. Executing a called function's body would
require accounting for that body separately.

The [block model](branch.statements) and its [proof](branch.structured)
use the same stream as the numeric executor. It gives each row a numeric label
and takes the two kinds of jump target from `KDN-LINE`, which uses
absolute instruction indices. `TAGS` maps operation names to the
opcode numbers used for marking. The result holds for every such
table because extra boundaries only split blocks.

`KAZ-PLAN` traverses the stream in layout order. It retains all rows
for marking, including those in a skipped arm. For an executed row
it records the suffix of block marks beginning at that row. In
particular, the instructions between a taken jump and its target
do not appear in the execution trace.

* `KAZ-VALID` proves that every such trace satisfies the block edge
  rule. A fall-through has exactly the next suffix of marks. A jump
  with a nonempty displacement ends its block. Its landing label
  remains a target of a row in the prefix as each bypassed row
  passes into that prefix. Thus the landing row starts a block
  whenever the target is inside the stream.
* `KAZ-EXACT` applies the block theorem. The marked trace has as many
  positions as the numeric plan, with each bypass omitted from both.
  `KAZ-EXECUTED` uses uniqueness of the numeric trace to give the
  equality for **any** successful `KDN-RUN`. There is no separate
  trace legality hypothesis.
* `KAZ-COVER` shows that block charges plus the number of skipped
  positions equal the length of the numbered program. `KAZ-WHOLE`
  instantiates the result on a single compiled expression stream
  from `KDL-STATIC`, including nested lambda bodies and scope-exit
  moves. Under the protected-prefix condition, it gives the direct
  expression result, the original register prefix and a step count
  equal to the length of the executed numeric trace.

This proof begins with the resolved streams of the expression proof.
It does not cover serialization or decoding, physical code generation,
or execution of the operations represented by the result table.

Run from the repository root. On 2026-12-22 the checker accepted
the joint book. The two sources contributed 16,305 canonical bytes.
Including dependencies, the book measured 209,753 source bytes and
204,008 certificate bytes. With both machines built, the native
checker and both guest checkers accepted the same certificate.
The two guests each used 75,972,292 steps and 8,389,512 peak bytes.

```sh
sh vm/account/check-branch.sh
sh vm/test-checker.sh --fast --branch-proofs
```

### Exact paths through a compiled expression

A conditional that chooses between two register values takes either
two or three steps. If the test is false, a branch skips a move and
a jump. If it is true, the first move runs and the jump skips the
second move. In `KDX-CHOOSE`, three such choices feed two final moves
out of nested scopes.

The [path test](path/path.statements) uses the concrete instructions
from the Core compiler and the two predicate values at function entry.
[Its proof](path/path.structured) works for all such values.
`KZL-WITNESS` proves that the numeric executor visits exactly the
addresses in `KZL-TRACE`. The two cases of length ten visit different
addresses. `KZL-PRICE` gives the answer at return and the charge of
the fourteen-row prefix using the block model.

| Input | Address list in the prefix | Prefix charge | Total steps | Answer |
|---|---|---:|---:|---|
| 00 | 0 3 4 7 8 11 12 13 | 8 | 15 | y |
| 01 | 0 3 4 5 6 8 9 10 12 13 | 10 | 17 | x |
| 10 | 0 1 2 4 5 6 8 11 12 13 | 10 | 17 | y |
| 11 | 0 1 2 4 5 6 8 9 10 12 13 | 11 | 18 | x |

The total includes the five instructions in the entry function and
the final branch and return. The total and peak are execution checks.
Run from the root with both machines built.

```sh
sh vm/reference/check.sh --flat
sh vm/account/check-branch.sh
python3 -B vm/reference/absolute/ladder.py
sh vm/account/path/check.sh
```

On 2026-12-15 both machines gave the answers and totals above with
88 peak bytes in every case. The compiled checker accepted the joint
certificate and rejected an increase of one in the longest trace's
charge. The path test contributes 8,141 canonical source bytes.
Together with the concrete example it uses 24,918 source bytes and
184,946 certificate bytes, excluding the branch book and its dependencies.

The [observer](path/observe.lisp) runs the checked definitions as a
compiled Light program. It uses the proposed path in the numeric
executor and adds the wrapper, final branch and selected return.
It checks that each complete path is legal and computes the counter
at every row using the marks for the **whole** function. The
[comparison](path/observe.py) reads the logs of both diagnostic
machines, including the fast machine's counter immediately after
each block charge.

Run from the root after the commands above.

```sh
sh vm/account/paired.sh
python3 -B -m vm.account.path.observe
```

On 2026-12-15 the observer compiled 102 definitions from the checked
book. All 67 instruction entries matched, including the frame, heap,
threshold and effective peak checks. For input `00`, the counter
reaches 14 at address 12. It stays there at addresses 13 and 14.
After address 13 the guest has executed 13 instructions in total.
The difference is one prepaid step for the branch at address 14.

### Checking generated counter instructions

The [diagnostic](marks.sh) builds a separate program with the fast
machine's loader and translator. Its [entry point](marks.gamma)
translates each module without executing it. For each row it returns
the opcode, span, address and the first sixteen code bytes at that
address. The [test](marks.py) independently locates every block start
in the module text and subtracts successive positions to obtain
the block lengths. At each start it checks the x86-64 addition to R13,
including the immediate width and value, and the overflow branch to
the host exit. It also checks that no other row starts with a counter
addition.

Run from the repository root with the bootstrap and native tools built.
The compiler, checker and prover tests supply the modules.

```sh
python3 -B vm/test-compiler.py
sh vm/test-checker.sh --fast
sh vm/test-prover.sh --fast
sh vm/account/marks.sh build/vm/checker/checker.vm build/vm/prover/prover.vm
```

On 2026-12-22 the diagnostic passed on 4,914 instructions in 2,885 blocks across the 26
programs of the compiler test, and on 704,864 instructions in 506,861
blocks across the checker
and prover. Nine constructed cases exercised lengths from 1 through
1,024, including both sides of the break between one-byte and four-byte
immediates.

## Sampling peak occupancy

The fast VM can defer an update of its peak while the number of bytes
in use stays constant or increases. The event `KA-SAMPLE-EXACT` in
[sample.statements](sample.statements) proves the validity of this
rule for traces of arbitrary length.

A trace gives the initial occupancy X and a list of rows. Each row
pairs a flag for sampling the **current** state with the occupancy of
the **next** state. Both accounts include the final state. For example,
the initial value 40 and rows `((NIL . 56) (T . 32))` describe three
occupancies, 40, 56 and 32. The sparse account examines only 56 and 32.
A flag is mandatory if the next occupancy is smaller. Extra flags
are permitted.

`KA-PEAK` takes the maximum of all occupancies. `KA-SAMPLED` takes
the maximum of the selected occupancies. `KA-SCHEDULE` checks the
condition on the flags. The theorem says that if the schedule passes,
the maxima are equal. The [proof](sample.structured) derives transitivity
and irreflexivity of the strict order from the ground arithmetic axioms.
The peak of any suffix is at least its first occupancy. Thus a skipped
sample cannot exceed the suffix peak. Induction on the rows proves
that skipping all the specified samples preserves the peak.

### Application to Kestrel

Use the total charge of the stack and heap at each instruction boundary.
Include the occupancy before a collection and the occupancy after it as
separate states. The collector can only reduce or preserve this charge.
A run ends at the last running state, including the state at a refusal.

* Primitive allocations grow the heap. Collection is the only transition
  that can decrease its charge, so the collector samples before copying.
* Only a return or a tail transfer to a narrower frame can shrink the
  stack. Both sample before the frame change.
* The outermost return and every possible refusal sample the last state.
  A measurement of an interrupted prefix would also have to sample its
  final state.

These cases justify the schedule used by the fast VM.
The theorem checks the sampling rule over traces. Constructing the trace
from an execution of the generated machine code and establishing the
collector's retained set remain separate obligations.

### Checking

Run from the repository root. On 2026-12-15 the checker reported
`check: accepted`. The two sources measured 679 and 4,268 canonical
bytes and the certificate measured 4,981.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/sample.statements \
  vm/account/sample.structured build/vm/account/sample.proofs
```

## Computing live bytes in allocation order

The [heap book](heap.statements) gives a way to calculate one collection
without representing either interpreter's addresses. Write one row per
allocation, from newest to oldest. A row is a list of the allocation's
identity, its width in bytes and the identities in its fields. Omit
static references and immediates. R is the list of identities in all
registers. Repeated occurrences are allowed.

Immutable fields can point only to older allocations. `KH-ORDERED`
requires distinct identities, no self-reference and no mention of a
newer identity in older objects. To interpret a list as a Kestrel heap,
also require every dynamic reference to name an object in that heap.
For example, the following heap holds two 16-byte conses and one
24-byte string. Object 3 reaches object 1 twice, through distinct paths.

```text
H = ((3 16 2 1) (2 16 1) (1 24))
R = (3)
```

Starting at R, `KH-MARK` visits each row and adds the outgoing references
of a marked identity. This computes reachability. Each addition extends
a path from a root by one edge. Conversely, along any path, the rows
are visited in path order, so each node is marked before its row is
visited. Repeated references do not affect a membership test.

`KH-CHARGE` sums widths of marked rows using the final list of identities.
`KH-SCAN` decides each charge during the marking pass. In the
example both give 56 bytes. In general, older rows cannot add the
identity of the current row. The [proof](heap.structured) establishes
that fact for any initial marks and uses induction to show that both
sums agree. The event `KH-SCAN-EXACT` applies to every ordered heap.
Its conclusion is about the abstract heap. The correspondence between
the graph and the runtime's copying traversal is a separate argument.

On 2026-12-15 these commands, run from the repository root, gave
`check: accepted` for both books and 1,225 and 3,937 canonical source
bytes for the heap book. Its certificate measured 5,783 bytes.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/heap.statements \
  vm/account/heap.structured build/vm/account/heap.proofs
```

## Why the marks are exactly the reachable identities

A set of identities is closed under the heap if, whenever it contains
the identity of an object, it also contains all the identities in the
object's fields. The reachable set is the least closed set containing
the roots. Equivalently, it consists of endpoints of finite paths from
roots. This set contains the roots by zero-length paths, is closed by
extending a path by one edge, and lies in every closed superset of the
roots by induction on path length.

The [closure book](closure.statements) defines inclusion by membership
in lists, allowing duplicates. It proves three properties of the actual
output of `KH-MARK`.

* `KC-ROOTS` proves that every root is marked.
* `KC-CLOSURE` proves that on an ordered heap the marks are closed.
  No older object can refer back to the current object. Thus its identity
  is in the final marks exactly when already marked at its row. In that
  case the scan adds its fields and preserves them through the suffix.
* `KC-LEAST` proves that every closed superset of the roots contains
  all marks. A single scan step preserves this inclusion, since a
  marked row can add only identities already in the closed set.

Only the second property needs the ordering hypothesis. The [proof
source](closure.structured) uses the definitions and lemmas of the heap
book. On 2026-12-15 the checker accepted the combined book. Its certificate
measured 18,694 canonical bytes. The two closure sources alone measured
612 and 6,806. Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/closure.statements \
  vm/account/closure.structured build/vm/account/closure.proofs
```

## Following references in a queue

The [forwarding book](forward.statements) proves the same live-byte
calculation for a traversal in first-in, first-out order. A reference
is a pending request to visit an identity. The queue starts with the
roots. Each request for an identity already forwarded costs zero.
On the first visit, forward the identity, charge the width of that
object and append the references in its fields to the queue. Multiple
references may name the same object. Its first visit is the only one
that appends any references or incurs any charge.

A list F supplies a bound on the number of visits, one cell per visit.
An empty queue is the only successful stopping condition. If F runs
out with work pending, `KAF-DONE` is false. The [proof](forward.structured)
uses four results.

* Every closed superset of the roots contains the pending references
  and all identities forwarded so far. Theorem `KAF-INSIDE-MARK` applies
  this invariant to the marks computed in allocation order.
* On completion the forwarded set contains every root, by `KAF-ROOTS`.
  Each step preserves coverage of the original queue, since an identity
  removed from the queue is in the forwarded set.
* On completion the forwarded set is closed, by `KAF-CLOSED`. For
  each identity, consider the step that first forwarded it. The fields
  joined the queue at that step and must all have been visited.
* The sum charged on first visits is exactly the sum of widths of
  forwarded objects in the heap. This holds for every prefix, since a
  duplicate does not change either quantity.

On ordered heaps these facts and the least-set property of `KH-MARK`
give `KAF-EXACT`. Whenever `KAF-DONE` holds from the roots and an empty
forwarded set, the charged sum `KAF-BYTES` equals `KH-SCAN`.

An explicit bound removes the need to assume completion. `KAF-LIMIT`
provides one cell for each reference pending in the queue, plus a
reserve of one cell for each dynamic field in every object still
unforwarded. A first visit moves cells from the reserve to the queue.
Every visit consumes the cell for its own request. `KAF-DECREASE`
proves that the total falls by exactly one per visit. Thus the initial
number of root references plus the number of dynamic fields in the
entire heap suffices, even counting duplicate references separately.
`KAF-FINISH` proves completion within this bound. `KAF-BOUNDED-EXACT`
then proves equality of the two totals for every ordered heap.

The fast VM reads root slots in order and then the fields of copied
objects in order of copying. A forwarding header records the first
visit. The abstract queue represents the sequence of references so
encountered. A refinement proof must still relate the actual byte
layout, forwarding headers and scan cursor to the abstract operations.

On 2026-12-15 the checker accepted the combined book. Its certificate
measured 53,455 canonical bytes, including the heap and closure books.
The two forwarding sources measured 2,130 and 28,448. Run from the
repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/forward.statements \
  vm/account/forward.structured build/vm/account/forward.proofs
```

## Scanning the words in the copy

The collector reads the stack first. It then reads a sequence of
objects in the order they were copied. The [word model](words.statements)
starts after tag and range classification. There are two actions at a
word boundary. A reference contributes its allocation identity to
the queue of pending visits. A skip consumes the current word and
the indicated number of following words. An immediate or a static
reference has skip count zero. The model represents a count by a
list of units.

The logical input is a list of object bodies. A value field either
contains an identity, represented by a list beginning with that
identity, or contains no dynamic reference, represented by an atom.
A body begins with a tag.

| Tag | Body | Words in the copy | Loop iterations |
|---|---|---|---:|
| NIL | String or wide integer | One header and any number of raw words | 1 |
| T | Cons | Two value fields | 2 |
| Other | Fraction, complex number or symbol | One header and two value fields | 3 |

The encoder `KAW-PACK` puts the payload length in a raw header.
It puts zero in the skip field of a box header. The scanner
`KAW-SCAN` sees only words, with no object boundaries. It returns
the encountered identities in order and the suffix it has yet to
read. The [proof](words.structured) gives three results.

* `KAW-CURSOR` proves that after the indicated number of iterations
  on any sequence of encoded objects followed by any suffix, the
  scanner has extracted exactly the dynamic fields, preserving order
  and multiplicity, and the remaining words are exactly that suffix.
  Raw words can themselves look like references or headers.
* `KAW-STEP` applies this result to a first visit in the forwarding
  traversal. The pending queue after scanning the copied body is
  exactly `KAF-NEXT` on the logical heap. A repeated visit costs
  no scan. Appending fields on first discovery gives the order in
  which an in-order scan of the growing copy sees them.
* `KAW-EXACT` uses that transition at every visit. Even if a different
  suffix follows each body, the total forwarded width equals
  `KH-SCAN` on the ordered logical heap. The proof uses the forwarding
  book's visit bound and its first-visit charge.

The model assumes that a value word has been classified correctly
and a header supplies the right skip count. The [snapshot
test](#checking-the-collectors-bytes) exercises the actual bit tags,
heap offsets, raw bytes and forwarding addresses.

On 2026-12-15 these commands at the repository root gave
`check: accepted`. The two sources measured 2,538 and 9,745 canonical
bytes and the certificate measured 62,457 bytes including dependencies.

```sh
sh vm/account/check.sh --words
python3 -B vm/tools/size.py vm/account/words.statements \
  vm/account/words.structured build/vm/account/words.proofs
```

## Physical order after copying

The [order book](order.statements) separates logical allocation order
from the order in which the physical heap stores objects. An exchange
swaps two adjacent rows with distinct identities. Its position is the
length of a list, with the empty list denoting the first position.
An exchange past the final pair has no effect. Any rearrangement of a
finite heap of distinct objects can be described by a sequence of
these exchanges. Move the desired first object to the front by adjacent
exchanges, then repeat on the remaining suffix.

The [proof](order.structured) shows that the two exchanged rows commute
for three observations. Looking up the fields of an identity can match
at most one of them. Summing the widths of a set and reserving visits
for unforwarded objects both allow the order of addition to change.
Theorem `KAP-VIEW-INVARIANT` extends all three properties to a sequence
of exchanges anywhere in the heap.

Consequently, a traversal with the same roots in the same order sees
the same fields at each visit. For every prefix, `KAP-ORDER` gives
the same list of forwarded identities and `KAP-COST` gives the same
charge. As the bound on visits also stays fixed, `KAP-EXACT` equates
the charge of the complete traversal on the rearranged heap to the
scan in logical allocation order. Only the logical heap needs to
satisfy `KH-ORDERED`.

On 2026-12-15 the checker accepted the combined book. Its certificate
measured 63,388 canonical bytes including the heap, closure and
forwarding books. The two order sources measured 1,356 and 10,098.
Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/order.statements \
  vm/account/order.structured build/vm/account/order.proofs
```

## Space for the copy

The [space theorem](space.statements) bounds the amount copied at
every point in the queue traversal. If every object width is
nonnegative, the occupied part of the destination never exceeds the
occupied part of the source. Thus a source that fits in one area also
has room for all its survivors in an equally large empty area.

The [proof](space.structured) first bounds the charge of any set
of identities by the sum of all widths. An object contributes
either zero or its full width. For any prefix of visits, the
forwarding balance identifies the amount copied with the charge
of exactly the identities already forwarded. The order theorem
lets the source rows be permuted. The result requires neither a
completed traversal nor an assumption about the root list.

On 2026-12-15 these commands at the repository root gave
`check: accepted`. The two sources measured 274 and 2,398 canonical
bytes. The certificate measured 254,294 bytes including dependencies.

```sh
sh vm/account/check.sh --space
python3 -B vm/tools/size.py vm/account/space.statements \
  vm/account/space.structured build/vm/account/space.proofs
```

## From the cursor to complete resource reports

The [cursor book](cursor.statements) compares two accounts over a
history of instruction boundaries. Each row gives the stack charge,
fresh objects and roots. The logical heap before any collection on
that row must satisfy `KH-ORDERED`. The specification `KV-ACCOUNT`
adds up the occupied heap each time it needs the total. The traversal
account `KAC-ACCOUNT` keeps the charge in a cursor, increasing it by
the sum of new widths. It compares that cursor with the threshold and
copies on equality or excess. Copying sets the cursor to the total
bytes charged by the forwarding traversal. In both accounts the
sample includes the stack and heap immediately before collection.

The [proof](cursor.structured) establishes the following properties.

* `KAC-COPY-EXACT` proves that a copy has the same survivors and
  new threshold as the logical collection and resets the cursor to
  the correct total. The model records the surviving rows in logical
  allocation order. The physical traversal can take them in another
  order on the next collection.
* `KAC-STEP` and `KAC-OBSERVATION` show that the cursor stays correct
  across one row and that the two accounts produce the same sample.
  The sample includes the collection decision, new heap charge and
  threshold as well as occupancy before collection.
* `KAC-HISTORY` proves equality of the complete reports, including
  every sample, the instruction count and the maximum occupancy.
* `KAC-PHYSICAL` also permits a consistent renaming of identities,
  a new physical layout at each collection and replacement root lists.
  On collection rows, each set of roots must lie within the closure
  of the other. On other rows the roots are unused. The choices must
  preserve stack charge and fresh objects after renaming.

The result assumes that the histories have the stated allocations
and roots. It leaves open the correspondence between this abstract
cursor and machine addresses, including bounds checks, byte encoding
and forwarding headers.

### An example with two collections

The [example](twice.vm) takes a string of 8,388,584 bytes. The header
and payload occupy 8,388,592 bytes. Each of the two conses takes 16
bytes. The first cons points twice to the input string. Copying it
retains that string just once. The subsequence creates a new string
with identical contents. The second cons replaces the first cons in
register one, so only the second string and second cons survive the
second collection. The stack occupies 32 bytes throughout.

| Next instruction | Heap before collection | Collection | Heap after collection | Next threshold |
|---|---:|:---:|---:|---:|
| First cons | 8,388,592 | No | 8,388,592 | 8,388,608 |
| Subsequence | 8,388,608 | Yes | 8,388,608 | 16,777,216 |
| Second cons | 16,777,200 | No | 16,777,200 | 16,777,216 |
| Return | 16,777,216 | Yes | 8,388,608 | 16,777,216 |

The expected count is four instructions. The peak includes all
16,777,216 occupied bytes before the second collection and the
32-byte frame, giving 16,777,248 bytes.

On 2026-12-15 both machines returned the original input and reported
the expected count and peak in [this test](twice.sh). The checker
accepted the cursor book. Its sources measured 2,036 and 9,651
canonical bytes. Its certificate measured 240,300 bytes including
dependencies. Run from the repository root with both machines built.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/cursor.statements \
  vm/account/cursor.structured build/vm/account/cursor.proofs
sh vm/account/twice.sh
```

The [example book](twice.statements) specifies the allocation and
register history of the four instructions. The [proof](twice.structured)
checks its heap order and computes the report one row at a time.
`KAT-EXACT` applies `KAC-PHYSICAL` to show that every layout, naming
permutation and permitted root selection gives exactly that report.
The link from the four instructions to their four rows is the manual
calculation above.

On 2026-12-15 the checker accepted this example. Its sources measured
1,388 and 4,062 canonical bytes and its certificate measured 401,329
including dependencies. Run from the repository root.

```sh
sh vm/account/check.sh --twice
python3 -B vm/tools/size.py vm/account/twice.statements \
  vm/account/twice.structured build/vm/account/twice.proofs
```

## Checking the collector's bytes

The [snapshot test](trace.sh) builds a diagnostic executable with
the production translator, allocator and collector. In the execution
loop the script directs calls to collection and output through
[wrappers](trace.gamma). A wrapper records the stack, occupied heap
and counters on both sides of each call to the collector. It also
records the source space after collection. A zero stack size ends the
snapshots and the ordinary program result follows.

The [test oracle](trace.py) decodes all objects in allocation space,
starting at the base and advancing by the size of each object. It then
constructs the expected target in order of first discovery, starting
from all stack words. Subsequent visits to an object reuse its assigned
address. The oracle checks every byte of the resulting stack and
occupied target space. It checks every byte of the old occupied region,
including the forwarding marker and new address on each moved object.
It also checks the peak sample, the threshold, the heap sizes, the
space exchange and the absence of an instruction charge for collection.

The [mixed example](trace.vm) holds a suspended caller, a shared graph
and both live and unreachable objects. The graph includes strings,
conses, both signs of wide integer, a fraction, a complex number and
a symbol. The two limbs of the wide integer equal the two heap base
addresses. The input string includes the same addresses, tagged
references and a forwarding marker as data. The layout also places
a header byte at the low end of the callee's return address. The
diagnostic checks that the stack and the heap each use their own
rules for finding references. The other cases are the
[four-instruction example](twice.vm) and a single return with an
input string large enough to trigger a collection before execution.

The [projection example](parts.vm) builds a complex number with two
equal rational parts. Each fraction consists of a 24-byte box and
two 24-byte integers. The complex box brings the total to 168 bytes.
Before collection, the program discards the parent and both fraction
references. It keeps two equal denominators in registers, with one
also shared through a cons holding the first numerator. The diagnostic
checks the integer digits, distinct addresses for the two denominators
and agreement of the two references to the shared denominator before
and after each collection. Three integers, a cons and the input string
occupy 104 bytes. The next allocation adds a full 8 MiB.

On 2026-12-15 these checks passed for all seven collections. The values
below exclude the stack. The diagnostic and both ordinary machines
also returned the expected output and final resource counts.

| Program | Occupied bytes | Bytes copied | Objects copied | Objects present |
|---|---:|---:|---:|---:|
| Mixed graph, first collection | 8,439,040 | 8,422,672 | 2,062 | 3,085 |
| Mixed graph, second collection | 25,199,888 | 8,422,672 | 2,062 | 2,064 |
| Four instructions, first collection | 8,388,608 | 8,388,608 | 2 | 2 |
| Four instructions, second collection | 16,777,216 | 8,388,608 | 2 | 4 |
| Single return | 8,388,608 | 8,388,608 | 1 | 1 |
| Projections, first collection | 8,388,608 | 104 | 5 | 10 |
| Projections, second collection | 8,388,712 | 8,388,712 | 6 | 6 |

Run from the repository root with both machines built.

```sh
sh vm/account/trace.sh
```

## The block counter on the reversal program

The [reversal book](reversal.statements) uses the executed rows of
the register interpreter. It derives the marks from the complete
layout of each function, including branches that a particular
execution skips. Each instruction in the example is unique within
its function, so each executed row identifies a position unambiguously.

The two marked layouts follow from `KAR-MAIN-MARKS` and
`KAR-LOOP-MARKS`. The table shows the resulting charges at the
instruction positions in layout order. A zero is an instruction
whose cost is already included at its block entry.

| Function | Charges in layout order |
|---|---|
| Caller | 2, 0, 1 |
| Loop | 2, 0, 4, 0, 0, 0, 2, 0 |

The [proof](reversal.structured) aligns the trace returned by each
register execution with the marks. `KAR-COUNT` shows how to charge
such a trace followed by any continuation. In the caller,
the conversion and call cost two. The caller resumes at its return,
which costs one regardless of the delivered value. The loop either
falls through the branch, paying two plus four, or takes it and
pays two plus two. Induction follows the argument vector read
from the actual transfer. The event `KAR-EXACT` proves that counting
by block on the concatenated trace gives seven plus six times the
input length.

On 2026-12-15 this command at the repository root reported
`check: accepted`, 8,266 canonical bytes of source and 281,720
bytes of certificate including dependencies.

```sh
sh vm/account/check-reversal.sh
```

## Deriving the sampling schedule from allocations

The [sparse book](sparse.statements) takes an allocation history,
an initial cursor state and a layout for each instruction. A row is
sampled before collection if collection is due, if the next frame
charge is smaller, or if there is no next instruction. An optional
list of flags permits extra samples at any instructions, such as a
slow primitive. For the proof, append a terminal occupancy of zero
after the last row. This is the initial value for the peak of an
empty history in the full account.

The only assumption on the widths is that the sum of the fresh
object charges in each row is nonnegative. In particular, a row
allocating nothing is permitted. `KAS-SCHEDULE` derives the schedule
required by `KA-SAMPLE-EXACT`. At an unsampled row the next stack
charge is at least as large and the current cursor passes unchanged
to the next instruction. The fresh allocations of that instruction
keep the cursor fixed or increase it. Consequently the unsampled
occupancy cannot exceed the following occupancy.

The [proof](sparse.structured) shows that the full sequence of
occupancies gives the exact peak of `KAC-ACCOUNT`. Theorem
`KAS-REDUCED` proves that retaining just the specified samples
gives that same peak. `KAS-EXACT` relates it to `KV-ACCOUNT` on
histories with ordered logical heaps. `KAS-ADAPTED` proves the
width assumption is preserved by renaming and root selection.

On 2026-12-15 the checker accepted the sparse book. Its sources
measured 1,658 and 10,856 canonical bytes and its certificate measured
252,407 including dependencies. Run from the repository root.

```sh
sh vm/account/check.sh --sparse
python3 -B vm/tools/size.py vm/account/sparse.statements \
  vm/account/sparse.structured build/vm/account/sparse.proofs
```

## Observing the running counters

The [instruction trace test](steps.sh) adds a recording operation
to the translator in a separate diagnostic build. Each instruction
writes one record after any block charge and before reading operands.
The [recording code](steps.gamma) uses three scratch registers and
condition flags. Each record gives the function and local instruction
number, the actual counters in R13 and R14, the frame position, the
heap charge and the collection threshold. The recorder bounds the
input and the log separately. Neither region overlaps arithmetic,
equality, translation, stack or heap storage.

The [test](steps.py) derives the expected entries from the reversal
calculation. For example, at the beginning of a loop pass the counter
already includes the type test and branch. On falling through that
branch it increases by four and stays constant through the tail
transfer. The heap charge increases by 16 between the cons and the
transfer. While no sample is required the recorded peak can be
smaller than the current occupancy. The test checks its precise
updates on primitive evaluation, collection and return.

On 2026-12-15 the diagnostic matched 1,578,544 instruction entries
for 22 input lengths. The largest input, 262,144 bytes, triggers
collection inside the loop. Both the diagnostic and the fixed
machine returned the reversed bytes and the expected final report.
This is a test of the generated code. The checked theorems use
the abstract block and cursor operations.

Run from the repository root with the fixed machine built.

```sh
sh vm/account/steps.sh
```

## Comparing instruction traces across both machines

The [paired test](paired.sh) builds two diagnostic executables in
the build directory. The reference loader attaches a function and
instruction number to each decoded row. On entering the instruction
after any collection, the [Light recorder](paired.lisp) saves that
location, the stack charge, heap charge, collection threshold and peak.
The fast recorder uses the [same probe](steps.gamma) as the reversal
test and also delivers its records on a refusal.

The [comparison](paired.py) decodes both logs in execution order.
At each position it checks the location and computes the occupied
stack height from the fast frame address and the register count in
the module. It checks this height, the heap cursor relative to its
base and the current threshold against the reference record. The
fast peak may omit the current occupancy while a sample is pending.
Taking the maximum of the saved peak and the current occupancy
must reproduce the reference peak at every position.

The row number in the reference log gives the number of completed
instructions. Before adding the new charge, the count must equal
this number plus the [prefix debt](#reading-the-counter-at-an-interruption)
at the current instruction. At every other instruction the location must
follow the preceding row in that block. The test checks the actual
R13 charge at each instruction against the block lengths derived
from module text. At exit, both machines must also give the predicted
status, instructions, peak and bytes.

The paired test covers the constructed modules of at most 30,000
instructions in the fast test suite, as well as
the resource examples. It compiles the reversal and copy loop from
Core and checks their module bytes before tracing them. The long
recursion and deep equality tests run separately on the ordinary
machines. The [reversal trace](#observing-the-running-counters)
covers longer traces with a direct calculation.

On 2026-12-22 both logs agreed for all 67,574 instructions in 52
runs. These included five refusals, both sides of the collection
threshold and seven input lengths for the compiled reversal program.
Run from the repository root with the compiler and both machines built.

```sh
sh vm/account/paired.sh
```

## Host exhaustion

The [input test](input.py) checks the fixed executable on a stream
of module and data just below the 126 MiB input buffer capacity,
at capacity and one byte above it. The module computes the last
byte of the input. All earlier bytes of the input are zero, so
the test also detects truncation. The input string survives an
initial collection. The final state before return charges both
strings and the two-register frame.

On 2026-12-15 a stream of 132,120,575 bytes returned the final byte in
four steps with 132,120,552 peak bytes. Both larger streams gave host
status 3 without output or guest counts. The reader requires room for a
read that confirms the end of the stream. Run from the repository root
with the machine built.

```sh
python3 -B vm/account/input.py
```

The [limit diagnostic](limits.sh) builds a separate machine with
128 bytes of stack, 128 bytes for pending comparisons, two copying
areas of 8 MiB each and an initial count 128 short of the largest
signed 64-bit integer. The guest threshold and all bounds checks
remain unchanged. The [test](limits.py) runs each module on the
ordinary fast machine first and checks its guest charges and result.

The diagnostic then runs pairs of programs. One member reaches the
bound exactly. The other exceeds it by one counter unit, register,
heap word or pending comparison. The counters exercise both forms
of the generated addition. The stack cases use calls and tail
transfers. The two allocation cases make a string unreachable just
below the collection threshold. A premature collection could make
room for a subsequent pair or string, so the diagnostic must fail
even though enough storage could be reclaimed. Equality descends
through nested car fields with one pending cdr pair at each level.

On 2026-12-15 the ordinary machine delivered the expected result
on all fourteen cases. The diagnostic delivered the same result at
all seven exact bounds. Each excess gave status 3 with no output
or guest counts. Run from the repository root with the fast machine
built.

```sh
sh vm/account/limits.sh
```
