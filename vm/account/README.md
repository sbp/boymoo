# Resource accounting

Kestrel defines a step at each instruction and a byte charge at each
state. The generated code charges a block at a time and samples the peak
only at selected points. The runtime keeps no count of the bytes charged,
can store a pair in half of what it is charged by using short references,
and closes the gaps between the surviving objects when the charge
reaches the threshold.
The books below state the conditions under which those choices give the
specified observations. The tests exercise the corresponding transitions
in compiled implementations.

| Question | Checked model | Implementation test |
|---|---|---|
| When can a whole block be charged? | [Block boundaries](#where-a-block-must-start) and [prefixes](#reading-the-counter-at-an-interruption) | [Emitted counter updates](#checking-generated-counter-instructions) |
| What survives collection? | [Reachability](#why-the-marks-are-exactly-the-reachable-identities) and [the pass downwards](#one-pass-from-the-newest-object-to-the-oldest) | [Bytes in the heap](#checking-the-collectors-bytes) |
| Where do the survivors go? | [Sliding](#sliding-within-one-space), [tables](#tables-and-pairs) and [places](#the-place-of-every-object) | [Bytes in the heap](#checking-the-collectors-bytes) |
| Is the charge right without a counter? | [Registers](#the-charge-from-three-registers) | [Two instruction logs](#comparing-instruction-traces-across-both-machines) |
| What are the bytes of a pair, and how many does a run need? | [Words](#the-words-of-a-pair) and [real memory](#from-the-charge-to-the-memory-in-use) | [Bytes in the heap](#checking-the-collectors-bytes) |
| When must the peak be sampled? | [Complete reports](#complete-reports-over-a-history) and [sampling rule](#deriving-the-sampling-schedule-from-allocations) | [Running counters](#observing-the-running-counters) |
| How do these costs apply to a program? | [Compiled branches](#exact-paths-through-a-compiled-expression), [reversal](#the-block-counter-on-the-reversal-program) and [two collections](#an-example-with-two-collections) | [Two instruction logs](#comparing-instruction-traces-across-both-machines) |

Every book here is about definitions in ACL2 that are written after the
Gamma text of the [runtime](../runtime/base.gamma) or after the emitters.
That the machine code does what these definitions say remains open. Each
section gives the commands for checking its claims.

Most of the tests run the *fixed machine* in `vm/fast`, which translates a
module to x86-64 code as it runs it and has the runtime of the executables.
It is the fast machine of the reports and of the sections below. The other
machine is the [reference](../reference/README.md), written in ACL2 Light.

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

On 2026-12-24 the following commands at the repository root gave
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

On 2026-12-24 the following commands at the repository root gave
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

On 2026-12-24 the checker accepted the combined book. Its certificate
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

Run from the repository root. On 2026-12-24 the checker accepted
the joint book. The two sources contributed 16,313 canonical bytes.
Including dependencies, the book measured 209,761 source bytes and
204,016 certificate bytes. With both machines built, the native
checker and both guest checkers accepted the same certificate.
The two guests each used 75,972,860 steps and 8,389,368 peak bytes.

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

On 2026-12-24 both machines gave the answers and totals above with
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

On 2026-12-24 the observer compiled 102 definitions from the checked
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

On 2026-12-24 the diagnostic passed on 4,953 instructions in 2,901 blocks
across the 27 programs of the compiler test, and on 704,882 instructions in
506,325 blocks across the checker and prover. Nine constructed cases
exercised lengths from 1 through 1,024, including both sides of the break
between one-byte and four-byte immediates.

## Sampling peak occupancy

The machine can defer an update of its peak while the number of bytes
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
  that can decrease its charge, so the collector samples before it moves
  anything.
* Only a return or a tail transfer to a narrower frame can shrink the
  stack. Both sample before the frame change.
* The outermost return and every possible refusal sample the last state.
  A measurement of an interrupted prefix would also have to sample its
  final state.

These cases justify the schedule used by the machine.
The theorem checks the sampling rule over traces. Constructing the trace
from an execution of the generated machine code and establishing the
collector's retained set remain separate obligations.

### Checking

Run from the repository root. On 2026-12-24 the checker reported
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
`KH-SCAN` decides each charge during the marking pass. In the example both
give 56 bytes. In general, older rows cannot add the identity of the current
row. The [proof](heap.structured) establishes that fact for any initial
marks and uses induction to show that both sums agree. The event
`KH-SCAN-EXACT` applies to every ordered heap. Its conclusion is about the
abstract heap. The collector makes the same scan, [from the newest object to
the oldest](#one-pass-from-the-newest-object-to-the-oldest).

On 2026-12-24 these commands, run from the repository root, gave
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
book. On 2026-12-24 the checker accepted the combined book. Its certificate
measured 18,694 canonical bytes. The two closure sources alone measured
612 and 6,806. Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/closure.statements \
  vm/account/closure.structured build/vm/account/closure.proofs
```

## One pass from the newest object to the oldest

An object refers only to objects made before it, and the heap holds its
objects in the order of making. The collector therefore needs no stack
and no queue. It marks what the frames refer to and then goes through the
heap once from the top down. When it meets an object, it has met everything
that can refer to it, so the mark decides whether the object lives. If it
does, the collector marks what the object refers to.

The [cursor book](cursor.statements) models this pass by `KAC-SLIDE`, which
decides at each row by the set of identities as it is then, and extends
the set only by the fields of a row that stays. `KAC-SURVIVE` proves for
every ordered heap that the rows it keeps are those that `KX-RETAIN`
selects by the final marks, in the same order.

A *layout* `PS` names the pairs that are stored in 8 bytes, its car, and
those stored in 24, its cdr. `KAC-WIDTH` is the space that an object takes.
It is the charge for every object but a pair, which is charged 16 bytes
in both cases. `KAC-SPAN` adds up the widths of a heap and `KAC-EXTRA`
what the charges are more than the widths, which is 8 for a pair of 8 bytes
and −8 for one of 24. `KAC-BALANCE` says that the span and the extra
make the charge of the heap. While the collector goes down, it adds
16 for each surviving pair and the width for each other survivor.
`KAC-LIVE-EXACT` says that this sum is the charge of the survivors.

`KAC-COMPACT` puts the three together: the survivors, their charge and the
new quota, the larger of 8 MiB and twice that charge. `KAC-COMPACT-EXACT`
proves that for every ordered heap, every list of roots and every layout
these are the heap, the charge and the threshold that the
[rule of collection](../SPEC.md#peak-and-collection) gives.

## Complete reports over a history

The cursor book then compares two accounts over a history of instruction
boundaries. Each row gives the stack charge, the fresh objects and the
roots. The logical heap before any collection on that row must satisfy
`KH-ORDERED`. The specification `KV-ACCOUNT` adds up the occupied heap each
time it needs the total. `KAC-ACCOUNT` keeps the charge in a cursor,
increases it by the sum of the new charges, compares it with the threshold
and collects on equality or excess. In both accounts the sample
includes the stack and heap immediately before collection.

* `KAC-STEP` and `KAC-OBSERVATION` show that the cursor stays correct
  across one row and that the two accounts produce the same sample.
  The sample includes the collection decision, new heap charge and
  threshold as well as occupancy before collection.
* `KAC-HISTORY` proves equality of the complete reports, including
  every sample, the instruction count and the maximum occupancy.
* `KAC-PHYSICAL` also permits a consistent renaming of identities, such
  as by addresses, a layout for each collection and replacement root lists.
  On collection rows, each set of roots must lie within the closure
  of the other. On other rows the roots are unused. The choices must
  preserve stack charge and fresh objects after renaming.

The result assumes that the histories have the stated allocations
and roots.

On 2026-12-24 the checker accepted the cursor book. Its sources measured
3,036 and 13,815 canonical bytes and its certificate 200,631 including
dependencies. Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/cursor.statements \
  vm/account/cursor.structured build/vm/account/cursor.proofs
```

## The charge from three registers

The runtime does not count the bytes charged. It keeps three numbers.
`free` is the address at which the next object goes. `quota` is the charge
at which the next collection is due, the threshold of `SPEC.md`. `threshold`
is an address that moves. An object that takes n bytes and is charged c
raises `free` by n and `threshold` by n − c, which is −8 for a pair in 8 bytes,
8 for one in 24 and 0 for all else. So the distance from `free` up to
`threshold` shrinks by exactly c, and

```text
charge of the heap = quota - threshold + free
collection due     when free >= threshold
```

The [quota book](quota.statements) states this for the procedures `pair`,
`alloc`, `sample` and `collect` of the runtime and the start in `main`.
A state holds the three registers and the logical heap. `KAQ-MAKE` moves
the registers for the objects of one instruction, one after another.
`KAQ-COLLECT` sets them after a collection, as `collect` does, from the
end of the survivors and their charge.

* `KAQ-CHARGE` and `KAQ-TEST` are the two lines above, for every heap,
  every quota, every address at which the heap begins and every layout.
* `KAQ-MADE` and `KAQ-STEP` show that the registers stay right through any
  number of new objects and through a collection. `KAQ-HISTORY` follows by
  induction. Over every history whose heaps are ordered, the samples,
  collections, quotas, step count and peak that are read off the registers
  are those of `KV-ACCOUNT`.
  `KAQ-EXACT` starts at the state in which a program begins.
* `KAQ-BATCH` allows an instruction that makes many objects to move each
  register once, by the sum, as `coerce` does for the list of a string.

A program's peak and its collections are therefore the same numbers
whether its pairs take 8 bytes or 24, and a proof about a program never
mentions a layout.

An instruction such as `coerce` can make any number of objects, and the
test follows only after the last. `free` can then have passed `threshold` by
any amount. Nothing depends on how far: the difference `free - threshold` is
always the charge less the quota, which `KAQ-TEST` compares with 0. The
registers are signed words of 64 bits, and the comparison after such an
instruction has to be signed, because `threshold` can fall below the start
of the heap and below 0. `KAQ-RANGE` bounds it: `threshold` is at least
2 `heap` + `quota` − `free`. The book uses integer arithmetic. The bounds on the
registers in machine words also depend on the size of the arena.

On 2026-12-24 the checker accepted the quota book. Its sources measured
4,618 and 38,714 canonical bytes and its certificate 249,513 including
dependencies. Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/quota.statements \
  vm/account/quota.structured build/vm/account/quota.proofs
```

## Compacting before the charge asks for it

An object that dies keeps its place until the next collection, and the next
collection comes when the charge reaches the threshold of `SPEC.md`. In a heap
that is nearly full the space can end before. The runtime then compacts the
heap early. That must not show in the counts: the dead stay charged until
their collection is due, though their space is in use again. So the charge
of the heap and the bytes in it part, and the [early book](early.statements)
says why the counts are still right.

* `KAU-EARLY` is an early compaction, as `squeeze` does it: `free` and
  `threshold` fall by the same number of bytes. `KAU-CHARGE` and `KAU-TEST`
  say that the charge and the test for the next collection stay as they were.
* The space then holds only some objects of the logical heap. `KAU-SAME` says
  that a later compaction or collection keeps the same objects as it would in
  the logical heap, if the objects in the space refer only to one another.
  A program can reach nothing else: `KAU-VALID` states this of the
  registers and of the fields of new objects.
* `KAU-HISTORY` puts an early compaction before any instructions one likes, any
  number of times. The samples, collections, quotas, step count and peak are
  those of the specification. `KAU-EXACT` starts at the beginning of a program.
* To look at the space in time, `collect` sets `quota` lower than the threshold
  of `SPEC.md`, and `threshold` with it. The theorems `KAU-ARM-USED` to
  `KAU-ARM-DUE` say that the charge stays, that no collection of `SPEC.md` is
  due while `free` is below `threshold`, and that otherwise the charge and the
  true threshold decide.

The book does not say that there is always room. If the live objects and the new
ones do not fit, the program stops with status 3. Nor does it cover the
repetition of an instruction that found no room for its result: `slow` repeats it
only if it has made nothing, and this is read off the text of the primitives.

On 2026-12-25 the checker accepted the early book. Its sources measured
3,601 and 29,841 canonical bytes. Run from the repository root.

```sh
sh vm/account/check.sh --early
python3 -B vm/tools/size.py vm/account/early.statements \
  vm/account/early.structured build/vm/account/early.proofs
```

## The words of a pair

A value is a word of 64 bits. An immediate integer i is 2i + 1, a character
with code c is 8c + 4, a reference to a box is a multiple of 8, as are NIL
and T. A pair has tag 2 except for a *near pair*, which has tag 6.
To get the reference, add the tag to the address.

A pair at an address below 2^32 fits one word if both fields fit 32 bits.
At or above that line, a pair that fits one word is a near pair. Each
half holds either the field itself or the distance to the object it
refers to, as [described below](#tables-and-pairs). No stored
half ends in the three bits of 6. A *wide* pair has `0x3600000036` in
front of two whole fields. This mark is 54 in both halves, and 54
leaves 6 when divided by 8. A whole field may itself refer to a near pair.

The [pairs book](pairs.statements) uses unsigned words, with `KAH-REST`
and `KAH-TIMES` for a mask and a shift by a power of two. `KAH-DIVIDE`
says that they are remainder and quotient.

* `KAH-VALUES` gives the low bits of immediate integers, characters,
  references to boxes and references to pairs with tag 2.
* `KAH-READ` and `KAH-READ-HALF` recover both arguments of `KAH-PAIR`
  when neither ends in 6. They cover both ways to test the mark, by
  the first word and by the half being read. `KAH-WHOLE` proves both
  readings and the width of a wide pair for arbitrary fields.
  `KAH-BYTE` rules out 54 even in the low byte of a legal half.
* `KAH-PACKED` and `KAH-APART` prove that the first word of a packed pair
  is neither a header nor the mark, and that the mark is no header of a
  box. A collector that comes to the first word of an object knows its kind.
* `KAH-WIDTH-PAIR` and `KAH-WIDTH-BOX` prove that `width` finds the bytes that
  the object takes from this word alone: 8 or 24 for a pair, and for a box
  what its kind and length say.

On 2026-12-25 the checker accepted the pairs book. Its sources measured
4,520 and 40,526 canonical bytes and its certificate 90,505 including the
sampling book. Run from the repository root.

```sh
sh vm/account/check.sh
python3 -B vm/tools/size.py vm/account/pairs.statements \
  vm/account/pairs.structured build/vm/account/pairs.proofs
```

## From the charge to the memory in use

The peak of `SPEC.md` is a number of charged bytes. The quota book also says
what it implies for the bytes that the heap takes. A pair takes 8 or 24
bytes for the 16 charged and any other object takes its charge. So
`KAQ-SPACE` bounds the objects of every heap by 3/2 of their charge, and by
1/2 from below. `KAQ-MEMORY` carries the first bound through every history
whose heaps are ordered and whose charges are not negative. If the peak is P
bytes, then at every instruction, before any collection on it, the frames
and the objects in the heap together take at most 3P/2 bytes. By
`KAQ-NARROW` a heap without wide pairs takes at most its charge, so the bound
is P for a program that makes none.

The collector's marks add one bit for each 8 bytes of the occupied heap, which
is 1/64 of it, rounded up to a whole word. The collector also
uses two bytes per block of 512 bytes and eight per group of 1,024 blocks.
The bytes of the program, the
scratch space of arithmetic and equality and what the system rounds up to
whole pages are in neither number. The [runtime guide](../runtime/README.md)
lists them.

## Sliding within one space

The second pass of the collector goes up from the bottom of the heap and
moves each survivor down to the end of the survivors below it. There is
no other space, so a write must not destroy a word that is still to
be read. The [space book](space.statements) proves this for every set
of marks. Take any object and the part of the heap below it. `KAG-SPACE`
says that the survivors of that part take at most the space that the part took.
So the object moves down or stays, and `KAG-WRITE` says that each of its
words, at the same offset in the old and in the new place, is written at or
below the address from which it was read. Everything above that address is
as it was. This theorem uses nonnegative widths and the same width for a
survivor in both places. [The tables book](#tables-and-pairs)
also treats the space below an object when some wide pairs shrink.

On 2026-12-24 the checker accepted the space book. Its sources measured
447 and 1,842 canonical bytes and its certificate 214,431 including
dependencies. Run from the repository root.

```sh
sh vm/account/check.sh --space
python3 -B vm/tools/size.py vm/account/space.statements \
  vm/account/space.structured build/vm/account/space.proofs
```

## The place of every object

The [address book](address.statements) relates the order of the
survivors to their places.

* `KAD-PACKED` says that the places counted down from the top leave no
  gaps. `KAD-ADDRESS` shows that moving such a layout to the base gives
  the same low references as counting places up from the base.
* `KAD-TARGET` proves that whatever a frame or a survivor refers to
  is a survivor, so every such reference gets a place.
* `KAD-ORDER` and `KAD-BELOW` prove that after the collection, as
  before, every object lies above what it refers to. The next
  collection relies on this.
* `KAD-WITHIN` places the tagged reference inside its own row for
  every width greater than six bytes. The tag is 6 for a high packed
  pair, 2 for every other pair and 0 for other objects.

On 2026-12-25 the checker accepted the address book. Its sources
measured 3,349 and 24,515 canonical bytes and its certificate 247,771
including dependencies. Run from the repository root.

```sh
sh vm/account/check.sh --address
python3 -B vm/tools/size.py vm/account/address.statements \
  vm/account/address.structured build/vm/account/address.proofs
```

## Tables and pairs

The [tables book](tables.statements) measures places in words from the
start of the heap. It assumes positive widths in words and a choice of
forms in which no survivor grows. `KAK-MARKS` proves that a downward
pass starting with just the roots marks exactly the live rows of an
ordered heap. Each has a mark for every word of its resulting form up
to the end of the block of 64 words where it started.

The upward pass records a goal the first time a survivor starts in a
block. This is the new place of that survivor. `KAK-GOALS` proves that
adding the number of earlier marks in the block gives each survivor
its place in the compacted heap. `KAK-TOTAL` gives the size of that
heap. The goals here are whole offsets. The runtime splits each
offset between the base of a group and a count within it. `KAK-FITS`
shows that the count fits 16 bits when both starts are in the same
group of 65,536 words. `KAK-GAPS` justifies subtracting the number of
unmarked words from the total to count the marked ones.

For layouts in whole words, `KAK-REFERENCE` takes a reference in a frame
or a live object of an ordered heap. It starts the downward pass on the
roots, uses the resulting marks in the upward pass and converts the
place back to a byte address with its tag. This is the reference obtained
by laying out the survivors from the bottom in their original order.

For any list of 64 bits `KAK-ROUTINE` proves that the four steps of
`ones` give the same count as `KAK-ONES`. Three steps sum the digits
in fields of two, four and eight bits. A multiplication puts the total
in the highest byte of the low 64 bits of the product. The model
uses division for a shift and a remainder in each field for a mask.
It leaves the operations of the processor to the machine theories.

The x64 collector counts gaps with a word of 64 bits. It complements
the marks and shifts the bit for the survivor to the top, bringing
in zeros below. `KAK-INVERT` builds those bits from the set of marks.
`KAK-PREFIX` proves that subtracting the result of the four steps on
that word from the position in the block gives the count needed by
`KAK-NEW`. The highest bit contributes nothing because the survivor
has a mark. This proof assumes the stated effect of the shift.

The [distance book](distance.statements) uses a parent reference P
and a reference X to an older object. Both include their tags. When X
is high the half stores 2052 + 4(P − X). The difference is even, so
the low three bits are 4, as for a character. A character is below
2048. `KAN-TAG` and `KAN-DECODE` prove that this test recognizes a
distance and that the reader recovers X. A literal half must pass the
word test of the pairs book and must fail the distance test. Given
either kind of legal encoding independently for each field, `KAN-BOTH`
proves that one word suffices and both readers recover the fields.

`KAN-POSITIONS` gives P − X from the sizes and tags. For unchanged
widths `KAN-CROSSING` proves that a half still fits after collection,
including when the target moves below 2^32 and its tag changes from
6 to 2. A low address must have room for its tag. `KAY-RETAIN` also
allows each survivor to shrink. The survivors in a stretch of the heap
then occupy at most its length. If the target stays high, a wide pair
may become a near pair. `KAY-PRESERVE` proves the half still fits in
that case too, with the parent tested as a near pair at both positions.

`KAN-MIXED` proves one step of equality for any two of the three forms.
After dropping comparisons of identical fields, the comparisons left
to do are exactly those for the original fields, head first. Matching
first words suffice only for two ordinary packed pairs. The model
does not verify the comparison stack, the immediate tests or the
traversal to completion. The books assume legal layouts and fields.
The model visits every object to test its first mark. The machine
skips to the next mark, a search the model does not verify.
Relating those assumptions and the passes to the machine code remains
open.

On 2026-12-25 the checker accepted the two books. Their sources
together measured 247,630 canonical bytes. The certificate measured
584,323 including dependencies. With the same certificate the checker
rejected each change to a theorem in the [negative test](negative.py).
Run from the repository root.

```sh
sh vm/account/check.sh --distance
python3 -B vm/account/negative.py
python3 -B vm/tools/size.py vm/account/tables.statements \
  vm/account/tables.structured vm/account/distance.statements \
  vm/account/distance.structured
python3 -B vm/tools/size.py build/vm/account/distance.proofs
```

## An example with two collections

The [example](twice.vm) takes a string of 8,388,584 bytes. The header
and payload occupy 8,388,592 bytes. Each of the two conses is charged 16
bytes. The first cons points twice to the input string. The first
collection retains that string just once. The subsequence creates a new string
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

On 2026-12-24 both machines returned the original input and reported
the expected count and peak in [this test](twice.sh). Run from the
repository root with both machines built.

```sh
sh vm/account/twice.sh
```

The [example book](twice.statements) specifies the allocation and
register history of the four instructions. The [proof](twice.structured)
checks its heap order and computes the report one row at a time.
`KAT-EXACT` applies `KAC-PHYSICAL` to show that every layout, naming
permutation and permitted root selection gives exactly that report.
The link from the four instructions to their four rows is the manual
calculation above.

On 2026-12-24 the checker accepted this example. Its sources measured
1,388 and 4,062 canonical bytes and its certificate measured 361,660
including dependencies. Run from the repository root.

```sh
sh vm/account/check.sh --twice
python3 -B vm/tools/size.py vm/account/twice.statements \
  vm/account/twice.structured build/vm/account/twice.proofs
```

## Checking the collector's bytes

The [snapshot test](trace.sh) builds a diagnostic executable of the fixed
machine, which shares the values, the allocator and the collector of the
[runtime](../runtime/README.md). The script directs its calls to collection
and output through [wrappers](trace.gamma). A wrapper records the stack,
the occupied heap, the registers and the counters on both sides of each
collection. A zero stack size ends the snapshots and the ordinary program
result follows.

The [test oracle](trace.py) decodes all objects from the bottom of the heap
upwards, by the size of each. It finds what the frames reach by its own search,
in another order than the collector's, and requires every reference to point
to an older object. It then writes the survivors one after another, with
their references changed, and compares every byte of the resulting stack
and heap with what the collector left. It also checks the charge of the heap
before and after, by the kinds of the objects and by the registers,
the peak sample, the quota and the absence of an instruction charge for
collection.

The [mixed example](trace.vm) holds a suspended caller, a shared graph
and both live and unreachable objects. The graph includes strings,
packed and wide pairs, both signs of large integer, a fraction, a complex
number and a symbol. The two limbs of the large integer equal the address
of the first object and one inside the integer behind it. The input string
includes these addresses, tagged references and the mark of a wide pair as
data. The layout also places the low byte of a symbol's header at the low
end of the callee's return address. The diagnostic checks that the
stack and the heap each use their own rules for finding references. The
other cases are the [four-instruction example](twice.vm) and a single return
with an input string large enough to trigger a collection before execution.

The [projection example](parts.vm) builds a complex number with two
equal rational parts. Each fraction consists of a 24-byte box and
two 24-byte integers. The complex box brings the total to 168 bytes.
Before collection, the program discards the parent and both fraction
references. It keeps two equal denominators in registers, with one
also shared through a cons holding the first numerator. The diagnostic
checks the integer digits, distinct addresses for the two denominators
and agreement of the two references to the shared denominator before
and after each collection. Three integers, a cons and the input string
are charged 104 bytes and take 96. The next allocation adds a full 8 MiB.

On 2026-12-24 these checks passed for all seven collections. The values
below exclude the stack. The diagnostic and both ordinary machines
also returned the expected output and final resource counts.

| Program | Charge before | Charge after | Bytes before | Bytes after | Objects kept | Objects before |
|---|---:|---:|---:|---:|---:|---:|
| Mixed graph, first collection | 8,439,040 | 8,422,672 | 8,430,832 | 8,422,648 | 2,062 | 3,085 |
| Mixed graph, second collection | 25,199,888 | 8,422,672 | 25,199,864 | 8,422,648 | 2,062 | 2,064 |
| Four instructions, first collection | 8,388,608 | 8,388,608 | 8,388,600 | 8,388,600 | 2 | 2 |
| Four instructions, second collection | 16,777,216 | 8,388,608 | 16,777,200 | 8,388,600 | 2 | 4 |
| Single return | 8,388,608 | 8,388,608 | 8,388,608 | 8,388,608 | 1 | 1 |
| Projections, first collection | 8,388,608 | 104 | 8,388,600 | 96 | 5 | 10 |
| Projections, second collection | 8,388,712 | 8,388,712 | 8,388,704 | 8,388,704 | 6 | 6 |

Run from the repository root with both machines built.

```sh
sh vm/account/trace.sh
```

## Running the definitions beside the collector

The books prove theorems about definitions. The [test of places](places.sh)
runs these definitions beside the real collector. It takes the definitions
from the statements, compiles them with a [driver](places.lisp) and gives them
what the diagnostic of the snapshot test found before a collection:
the registers, the frames and the objects, with their addresses as identities
and with the references in the order in which the collector visits them. For
this test a collection is due when 48 bytes more are charged than survived
the last one, so that a program collects at nearly every allocation.

These heaps lie below 2^32. Every wide pair has an immediate integer
that does not fit in a half, so each survivor keeps its width. The
[comparison](places.py) requires the following of every collection.

* Before it, `free`, `threshold` and `quota` are the registers that `KAQ-START`
  gives for the heap.
* After it, the end of the heap and the charge are those of `KAQ-COLLECT`.
* The slots are distinct. Every slot of the frames and survivors holds
  the value given by the tables of `KAK-SETTLE`.
* All other bytes of the survivors are as they were, and nothing else is left.

The driver checks distinctness and uses `KAK-MARK` and `KAK-PASS`
to compute the marks. It evaluates the recursion of `KAK-RISE` once
for the older objects at each step and uses the same goals for every
call of `KAK-NEW`. `KAD-NATIVE` supplies the tag. The driver itself
has no proof.

Forty modules of random operations on pairs, strings, lists, integers,
fractions, complex numbers and symbols, with a suspended caller, give the
heaps. The bytes of their strings look like references. On 2026-12-25 the
collector and the model agreed on all 1,815
collections, with 34,089 objects, of which 2,052 were wide pairs, and 34,243
references. Run from the repository
root with the fixed machine built. An argument gives another number of modules.

```sh
sh vm/account/places.sh
```

This ties the books to the text of the runtime on the heaps that occur in the
test. It is no proof for all heaps.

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

On 2026-12-24 this command at the repository root reported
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

On 2026-12-24 the checker accepted the sparse book. Its sources
measured 1,658 and 10,856 canonical bytes and its certificate measured
212,738 including dependencies. Run from the repository root.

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
heap charge and the quota at which a collection is due. The recorder
bounds the input and the log separately. Neither region overlaps arithmetic,
equality, translation, stack or heap storage.

The [test](steps.py) derives the expected entries from the reversal
calculation. For example, at the beginning of a loop pass the counter
already includes the type test and branch. On falling through that
branch it increases by four and stays constant through the tail
transfer. The heap charge increases by 16 between the cons and the
transfer. While no sample is required the recorded peak can be
smaller than the current occupancy. The test checks its precise
updates on primitive evaluation, collection and return.

On 2026-12-24 the diagnostic matched 1,578,544 instruction entries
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
the module. It checks this height, the heap charge that the three registers
give and the quota against the reference record. The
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

On 2026-12-24 both logs agreed for all 71,598 instructions in 55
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

On 2026-12-24 a stream of 132,120,575 bytes returned the final byte in
four steps with 132,120,552 peak bytes. Both larger streams gave host
status 3 without output or guest counts. The reader requires room for a
read that confirms the end of the stream. Run from the repository root
with the machine built.

```sh
python3 -B vm/account/input.py
```

The [limit diagnostic](limits.sh) builds a separate machine with
128 bytes of stack, 128 bytes for pending comparisons, a heap of 4 MiB
and an initial count 128 short of the largest signed 64-bit integer. The
quota of 8 MiB and all bounds checks remain unchanged. The [test](limits.py)
runs each module on the ordinary fixed machine first and checks its guest
charges and result.

The diagnostic then runs pairs of programs. One member reaches the
bound exactly. The other exceeds it by one counter unit, register,
heap word or pending comparison. The counters exercise both forms
of the generated addition. The stack cases use calls and tail
transfers. The three allocation cases hold a string that nearly
fills the heap, and then ask for a packed pair, a wide pair or a string in its
last bytes. In one more case the first string dies before the second is asked
for. Then the runtime makes room, and the charge still contains the first.
Equality descends through nested car fields with one pending cdr pair at each
level.

On 2026-12-25 the ordinary machine delivered the expected result
on all seventeen cases. The diagnostic delivered the same result at
all eight exact bounds and in the case that makes room. Each excess gave
status 3 with no output or guest counts. Run from the repository root with
the fast machine built.

```sh
sh vm/account/limits.sh
```
