# The executable specification

The reference VM is an ACL2 Light program with entry `ACL2::KD-MAIN`.
It runs as a single native executable produced by Boymoo. The input
is a Kestrel module ending in a line feed, followed immediately by
the bytes supplied to the guest. The output begins with one line
`status instructions peak` of unsigned decimal fields. The remaining
bytes are the guest result.

From the repository root on 2026-12-24 these commands gave `cba` on
standard output and `reference instructions 25 peak-bytes 216` on
standard error.

```sh
sh vm/reference/build.sh
printf 'abc' | sh vm/reference/run.sh vm/resource/reverse.vm
```

The driver combines the two inputs and removes the header. Its status
is zero for delivery, one for refusal and two for an error running the
interpreter. A refusal has an empty byte stream and still reports the
two counts. The interpreter assumes a well-formed module.

## Reading the checks

| Question | Where to start |
|---|---|
| Which objects count toward the peak? | [Allocation identities](#accounting-without-an-address-table), [shared objects](#collecting-shared-objects) and [frame roots](#register-roots) |
| What executes at a numeric address? | [Operand and target decoding](#numeric-registers-and-absolute-jumps) and [the exact trace](#a-single-instruction-stream) |
| Can a checked example use the compiler's own rows? | [A compiled function with two nested applications](#a-compiled-function-with-two-nested-applications) |
| What works for arbitrary nesting? | [Expression trees](#arbitrary-expression-trees) and [the numeric argument frontier](#the-numeric-argument-frontier) |
| How does the proof account for equal but separately allocated values? | [Structural equality](#structural-equality) |
| Which definitions match the executable, and what remains assumed? | [Definition comparison](#definition-comparison) and [checks and trust](#checks-and-trust) |

## How to audit a step

* `machine/read.lisp` decodes the line records and leaves the input
  suffix intact. `load.lisp` resolves the constant pool in order.
  A register operand remains an integer. A constant operand becomes
  a singleton list holding its value. A function's code is a list of
  instructions. A forward jump can store its target directly as a
  suffix of that list. Other jumps index the whole function.
* In `execute.lisp`, `KD-RUN` samples the initial state and each
  subsequent running state before fetching the next instruction.
  Every step increments the count, including a refusal. A register
  vector can omit trailing NILs. The frame charge uses the full
  declared width. `KD-ARGS` reads all sources in the incoming vector
  before the call replaces or saves it. A suspended frame retains
  its entire register vector until the return. A tail transfer keeps
  the same stack of suspended frames.
* `values.lisp` describes values and their allocation identities.
  Arithmetic on ACL2 numbers gives exact integers, rationals and
  complex rationals. A primitive materializes only its canonical
  result. A projection uses the identity of the selected component.
  Package and symbol names are strings, so a guest package need
  not exist in the interpreter's own world.

## Accounting without an address table

Let NEXT be the total number of guest bytes allocated so far, excluding
frames. Assign a newly allocated object the value of NEXT immediately
after its own allocation. This identity is unique because every such
object has positive size. Immediate and module values have identity
zero. A constructor allocates each component before its parent. Thus
all references from a heap node have smaller identities. For example,
if a fraction ends at identity I, its denominator ends at I − 24,
and the numerator ends a further denominator charge earlier. An
immediate component has no allocation.

`heap.lisp` maintains a priority queue of pending references during
collection. Seed it with the dynamic values in every register of every
frame. Remove the greatest identity and insert the dynamic children
of that object. By descending induction all reachable parents of
this object have already been visited. Thus every copy of the
identity in the traversal is removed in one uninterrupted group.
`KD-LIVE` charges only the first and follows its children only once.
Equal strings with distinct identities make separate contributions.
The interpreter's own collector may reclaim host data at any time.

If B bytes survive, set DEAD to NEXT − B. Until the next collection
the heap charge is NEXT − DEAD, including unreachable allocations.
The next collection threshold is the greater of 8,388,608 and 2B.
The peak includes the full charge before reclamation. Neither
collection work nor host memory management increments guest time.
These invariants explain the correspondence to `SPEC.md`. A checked
refinement proof of the executable is open.

## Implementation proofs

The following commands from the repository root on 2026-12-24 checked
nine books with their dependencies. The queue, priority, drain,
direct and roots books measure 96,464 canonical bytes together.
The components book measures 6,026 and the registers, jumps and
entry books measure 16,156. The total is 118,646 excluding dependencies.
The checked certificates include dependencies and measure 215,156
canonical bytes.
Run the source comparison after building the executable.

```sh
sh vm/reference/check.sh
python3 -B vm/reference/compare.py
python3 -B vm/tools/size.py vm/reference/*.statements vm/reference/*.structured
python3 -B vm/tools/size.py build/vm/reference-proofs/*.proofs
```

After the checks above, `sh vm/test-checker.sh --fast --reference-proofs`
from the repository root on 2026-12-24 ran the native checker, and the
checker that Kestrel compiles as a guest of the reference machine, of the
fixed machine and as an executable for this computer. All four accepted
both groups. The three guests reported the following exact counts for
checking the certificates.

| Group | Instructions | Peak bytes |
|---|---:|---:|
| Queue, roots and numeric components | 48,593,990 | 8,389,488 |
| Registers, jumps and call entry | 47,278,406 | 8,389,856 |

### Registers and calls

The compiler proofs represent a register index by a list H. The
corresponding numeric register number is the length of H.
`KD-READ-EXACT` and `KD-WRITE-EXACT` show that the optimized reads
and writes at this number agree with `KS-GET` and `KS-SET` for all
register lists. The statement includes the special cases for reads
of registers zero through three and writes to zero through two.

`KD-OPERAND` maps a tagged source from the transfer book to a register
number or a singleton containing the constant value. `KD-ARGS-EXACT`
proves that reading a vector of these sources from the original
registers gives the transfer model's actual argument list.
`KD-OBSERVE-CALL` shows that any subsequent operand read from the
new frame gives the same value as in the model with explicit NIL
padding. The caller's values and the pool may be arbitrary.

For a formal V, take the prefix P of formals before its first
occurrence. Let X be the source operand with as many operands before
it as P has formals. `KF-ENTRY` proves that looking up V in the
compiler's `KC-FORMALS` environment and reading the resulting
register in the new frame yields precisely the value of X in the
caller. This connects the compiler's name lookup to the numeric
read on the frame made by `KD-ARGS`. It assumes the formal and
operand positions agree and does not check the module's arities.

### Jumps

`KD-SUFFIX-EXACT` relates the numeric list walk to the compiler
model's `KB-ADVANCE` whenever the destination contains an instruction.
`KD-BACKWARD` covers a target at or before the current instruction,
including a jump to itself. For a forward target, `KD-DISPLACEMENT`
shows that subtracting the fall-through address gives exactly the
number of skipped instructions. `KD-ABSOLUTE` proves that loading
the target with `KD-TARGET` and jumping with `KD-JUMP` selects the
suffix at the compiler's address. `KD-BRANCH-RUN` substitutes that
suffix into the branch book's execution theorem. This covers the
target calculation given the branch decision and the register update
of the instruction model.

### Numeric registers and absolute jumps

The [numeric execution book](absolute/stream.statements) relates the
resolved instruction stream in the nested lambda book
to the reference operations for register access and control flow.
Each invocation of OP uses the given operation table and counts as
one instruction in this model. Costs within a callee remain separate.

`KDN-CODE` numbers the rows of a resolved fragment from its starting
program counter. Source registers become their numeric indices.
A constant operand becomes the singleton list containing its pool value.
The destination of each write is a number. The target of a branch
skipping N rows at PC is PC plus one plus N. `KDN-FORWARD` proves
that applying `KD-TARGET` and `KD-JUMP` to this absolute target yields
the numbered code at the corresponding suffix. It holds for every
starting counter, including a nonzero offset within a function.

`KDN-PLAN` scans the rows in order. It emits the program counter of
each executed row and omits the rows skipped by a transfer.
`KDN-RUN` takes a candidate list of counters. It checks each position,
executes the instruction, and goes directly to its next position.
It returns NIL on a mismatch, a short list or a surplus entry. On
success it returns T paired with the complete final register file.

`KDN-EXECUTE` proves that this numeric execution succeeds on the
planned trace and gives exactly the register file of `KN-SCAN`.
`KDN-UNIQUE` proves that any two successful traces at a given initial
state are equal. `KDN-TRACE` combines these results, giving the
outcome on every candidate list without a separate fuel hypothesis.
The key invariant holds even in the middle of a skip. The numeric
machine has already reached the suffix that the scanner will next
execute and the remaining trace starts at that suffix.

`KDN-ACCEPT` specializes the result to the resolved fragments built
by `KB-GEN` and `KN-LOWER`. In `KDN-EXEC` each argument fragment
starts after the preceding one. The final body starts after all
arguments. `KDN-RESOLVED` gives the same operand and full register
file as `KN-EXEC`. `KDN-CORRECT` therefore gives the direct result
and the entire initial protected prefix for arbitrary chains of
nested lambda bodies. It admits calls and conditionals within the
arguments and the last body.

These are fragment results. The traces do not include moves on
leaving a scope, although those moves use the numeric reads and
writes and their results are proved. The numeric model retains
an OP row for abstract calls. It does not check the bytes of a
serialized module or the execution of the complete dispatch loop.

These commands from the repository root checked this book and
measured its size on 2026-12-24.

```sh
sh vm/reference/check.sh --absolute
python3 -B vm/reference/compare.py
sh vm/test-checker.sh --fast --absolute-proofs
```

The book adds 21,418 canonical source bytes. Its dependencies bring the
total to 149,898 source bytes and 148,138 certificate bytes. The native
checker and all three guests accepted the certificate. On 2026-12-24
each guest reported 61,862,592 instructions and 8,389,752 peak bytes.

### A single instruction stream

The [flat execution book](absolute/flat.statements) composes those
fragments, including every move on leaving a scope. `KDL-STATIC`
computes the result operand and a single list of resolved instructions
without inspecting register values, pool contents or operation results.
The arguments of each application precede the inner body. A scope
adds one MOV after its body if the result occupies a register above
the outer frontier. Constants and lower register operands stay in place.

A fragment is closed when no jump passes its end. A jump to the
first instruction after the fragment is allowed. `KDL-CONTINUE`
proves that running a closed fragment with any following code gives
exactly its register file as the input of that continuation.
`KDL-GENERATED` establishes closure for generated fragments,
`KDL-RESOLUTION` preserves it when resolving all the operands and
`KDL-COMPLETE` gives it for the complete expression.

`KDL-CHECK` specifies the result of running the entire list after
numbering it from any starting position. A candidate trace succeeds
exactly if it is `KDL-TRACE`. The final registers are then precisely
those of `KN-EXEC`. `KDL-WHOLE` proves that reading the statically
chosen operand from those registers gives the direct value of the
expression and that the protected prefix remains unchanged.

`KDL-COST` proves that the number of executed instructions plus the
number of positions skipped by transfers equals the length of the
numbered code. It counts every executed move, branch and jump. OP
still counts just the application instruction in this expression.

From the repository root on 2026-12-24 these commands checked the
single-stream proof and measured its size.

```sh
sh vm/reference/check.sh --flat
sh vm/test-checker.sh --fast --flat-proofs
```

This book adds 23,785 canonical source bytes. The combined files
including dependencies have 173,685 source bytes and 172,215 certificate
bytes. The native checker and all three guests accepted the
certificate. On 2026-12-24 each guest reported 68,030,551 instructions
and 8,390,184 peak bytes.

### A compiled function with two nested applications

The [example](absolute/ladder.core) binds P and Q twice. One actual
argument of each application reuses a register. The others evaluate
conditional expressions. The inner body has a third conditional.
A move on leaving each scope delivers the result to the enclosing
expression. A final branch selects the register to return.

From the repository root on 2026-12-24, after checking the flat book
and building the VMs, these commands checked the example.

```sh
python3 -B vm/reference/absolute/ladder.py
```

The test puts the Core definition and all 17 instructions of the
compiled function into the statements. Python checks the module
header, pool, entry wrapper and row syntax. It suggests intermediate
operand maps and relative instruction lists. The proof checks these
suggestions. `KDX-MATCH` identifies all 14 expression rows with the
numeric translation of `KDL-STATIC`, including every branch target.
`KDX-RESULT` identifies register 4 as the result. `KDX-CORRECT`
applies `KDL-WHOLE` and checks the final branch and two returns.
It proves equality with the source function for arbitrary P, Q, X
and Y. It concerns this specific function, excluding its wrapper.

The generated test added 16,775 canonical source bytes and 152,995
certificate bytes to the flat book. The native checker accepted the
combined certificate and rejected it with one source register changed.
Native execution and both VMs agreed on the outputs for input strings
`00`, `01`, `10` and `11`. Both VMs reported 15, 17, 17 and 18
instructions respectively including the wrapper, with 88 peak bytes
each. These resource counts are execution checks.

From the repository root on 2026-12-24,
`sh vm/test-checker.sh --fast --ladder-proofs` checked the combined
certificate on the native checker and all three guests. All
four accepted. Each guest reported 122,631,685 instructions and
8,389,840 peak bytes.

### Arbitrary expression trees

The [tree book](absolute/tree.statements) covers non-tail expressions
in which calls, conditionals and lambda applications can occur at any
depth, including in arguments, tests and branches. A leaf denotes a
name already mapped to a register or a pool entry. An ordinary call
denotes one operation, with its result given by a table indexed by
operator and actual values. A lambda binds its formals to its actuals
in the enclosing environment. It evaluates the actuals before adding
any of the bindings. These are the semantics of `KDF-DIRECT`.

`KDF-GEN` compiles an expression into an operand and a list of rows.
In argument mode it returns a vector of operands with the rows.
The compiler reads only the syntax, the operand map and the first
free register H. A result already available below H or in the pool
reserves no new register. A temporary extends the protected prefix
by one during the evaluation of the remaining arguments. Both arms
of a conditional start at H. An arm whose result is elsewhere moves
it to H. A lambda can leave its result in an enclosing register.

`KDF-CORRECT` assumes that every register named by the initial map
is below H. The induction measures the expression by `ACL2-COUNT`.
It has no depth or step bound. It checks the following facts together.

* All forward jumps land within the code or at its end.
* A result operand can be read from the protected prefix extended
  by one register. All actuals are available at the final frontier.
* Execution leaves all registers below H unchanged.
* Reading the result or the argument vector after execution gives
  the value or values of direct evaluation.

The induction uses the register file left by the preceding child.
In the lambda case, the operand vector and the extended frontier
from the actuals justify the body's starting environment. In the
conditional case, preservation by the test justifies using the same
source bindings when checking either arm. `KDL-CONTINUE` justifies
concatenation, including the jumps into a continuation.

`KDF-NUMERIC` and `KDF-ARGUMENTS` apply the result to `KDL-RESULT`
at any initial program counter. This executes the numbered rows
with the planned trace. The observations use `KD-READ` and `KD-ARGS`
on register numbers or decoded constant operands. The
connection from the full Core reader, literal insertion, primitive
expansion and tail position handling in `KC-TERM` to this normalized
model remains a proof obligation.

On 2026-12-24 these commands from the repository root checked both
the combined certificate and a subset selected by the two numeric
theorem names.

```sh
sh vm/reference/check.sh --tree
python3 -B vm/lowering/image/audit.py build/vm/reference-tree/tree KDF-NUMERIC KDF-ARGUMENTS
```

The tree book adds 43,934 canonical source bytes. The combined
book has 217,621 source bytes and a 207,730-byte certificate.
The subset contains 102 of the 287 statement events and 183 of
the 413 structured proof events. It has 95,485 source bytes and
an 88,867-byte certificate. Both passed the compiled checker.

The following commands from the repository root on 2026-12-24,
after the tree check and the VM build, exercised the correspondence
on compiled programs.

```sh
python3 -B vm/reference/absolute/test.py
```

The [test](absolute/test.py) builds a Core program containing
32 expressions with Boolean parameters. They include shadowing,
shared operands and lambda applications in each child position of
a conditional. The [driver](absolute/test.lisp) runs 56 definitions
from the checked statements compiled by Boymoo. It compares all
517 emitted expression rows, including absolute targets, and all
32 result operands with the model. For every one of the 16 inputs
it compares direct evaluation with numeric execution and returns
the result and trace length for each expression. The wrapper runs
straight through, and each expression ends with one branch and
one executed return. Those fixed costs plus the predicted trace
lengths agreed with the two VM counts, from 420 to 514 instructions.
Both VMs reported 872 peak bytes. Both and the native executable
agreed on all 512 Boolean results. These tests use `EQUAL` as
the ordinary operation.

From the repository root on 2026-12-24,
`sh vm/test-checker.sh --fast --tree-proofs` checked the combined
certificate on the native checker and all three guests. All
four accepted. Each guest reported 77,266,718 instructions and
8,389,824 peak bytes.

### The numeric argument frontier

The [slot book](absolute/slots.statements) relates the operand
test in `KDF-NEXT` to the numeric equality in `KC-ARGS` in
`vm/compiler/lower.lisp`. An operand is encoded by
`KDG-NUMBER` as its register number, or as the negative of one
plus its pool position. The implicit NIL operand uses position zero.
`KDG-ALLOWED` gives the equivalence between permission to read an
operand below the frontier H and a numeric operand strictly less
than the length of H.

If an operand can be read after extending the frontier by one,
it either was available already or denotes the register just added.
`KDG-STEP` proves that comparing the numeric operand for equality
with the first free register therefore gives exactly the same change
in width as `KDF-NEXT`. `KDG-ARGUMENT` obtains the operand bound
from `KDF-CORRECT`. `KDG-ARGUMENTS` iterates the equality test over
the entire compiled argument vector and obtains the same final
frontier as `KDF-TOP`. The initial map has to name only constants
and registers below H. This is a result about the allocation rule.
The relation between the model and the complete compiler output
remains open.

From the repository root on 2026-12-24 these checks measured the
combined book and an independent subset with both numeric execution
theorems and the argument allocation theorem.

```sh
sh vm/reference/check.sh --slots
python3 -B vm/reference/compare.py
python3 -B vm/lowering/image/audit.py build/vm/reference-slots/slots KDF-NUMERIC KDF-ARGUMENTS KDG-ARGUMENTS
```

The slot book adds 11,289 canonical source bytes. The combined
book has 228,912 source bytes and a 218,858-byte certificate.
The subset has 107,280 source bytes and a 101,155-byte certificate.
The compiled checker accepted both. The definition comparison
translated the compiler to Core and found the body of `KDG-NEXT`
as the third argument of the recursive call to `KC-ARGS`.

From the repository root on 2026-12-24,
`sh vm/test-checker.sh --fast --slots-proofs` checked the combined
certificate on the native checker and all three guests. All
four accepted. Each guest reported 79,953,575 instructions and
8,389,560 peak bytes.

The [negative test](absolute/negative.py) holds that combined
certificate fixed. From the repository root on 2026-12-24,
`python3 -B vm/reference/absolute/negative.py` confirmed
acceptance, then changed one conclusion at a time. The checker
rejected all seven changes at proof checking. They changed the
frontier in `KDG-STEP` and `KDG-ARGUMENTS`, took the protected
prefix from the pool in `KDF-NUMERIC`, `KDF-ARGUMENTS` and
`KDL-WHOLE`, made the trace length zero in `KDL-COST`, or
changed the success tag in `KDN-TRACE`.

### Numeric components

An allocated rational or complex object has two components with
widths L and R, followed by its own 24 bytes. If N bytes were already
allocated, the components end at N + L and N + L + R. The parent ends
at N + L + R + 24. `KD-END-LEFT` and `KD-END-RIGHT` show that the
subtractions in the projection recover these identities.

`KD-COMPONENT-EXACT` proves that selecting either component of a
dynamic object gives exactly the value that storing the component
at its own offset would produce. An immediate integer is returned
directly. `KD-FIELD-EXACT` specializes this to the numerator and
denominator of a noninteger rational, and `KD-PART-EXACT` to the real
and imaginary parts of a complex rational. `KD-COMPONENT-STATIC`
covers unwrapped components of constants. These statements treat
the widths as parameters and require a positive dynamic parent
identity for the dynamic case. They do not prove the number of limbs
used by an integer.

### Structural equality

A separate [value book](equality/values.statements) checks the
comparison procedure. A shape is a tree with one cons for each pair
in a value. Its leaves represent atoms. `KE-VALUE` uses that shape
to remove allocation identities. The result distinguishes pairs,
symbols with their package and name, and other atoms with their raw
ACL2 value. Thus two equal strings with distinct allocation identities
have the same interpretation.

The hypothesis `KE-VALID` requires the shape to agree with the pair
test. At a leaf the raw representation of a symbol must be NIL, T or
a cons and that of any other atom must be different from all three.
One common table records the interpreted value at each positive
identity. Both trees must agree with the table wherever an identity
occurs. Repetition and sharing need no special case in this hypothesis.

`KE-BOUND` requires each identity reached through pair fields to be at
most the cumulative allocation counter. It excludes the bare symbol
marker `:symbol` from guest values. `KE-FITS` combines this bound with
validity. `KE-INCREASE` shows that any strictly larger counter is
fresh throughout a bounded tree and gives a new bound on the tree.
`KE-KEEP` preserves validity when an entry for a fresh identity is
added to the table. `KE-EXTEND` combines these facts for any older
root and any value stored at the new identity.

`KE-BUILD` takes any two fitting children and a nonnegative counter.
It proves that allocating a pair, advancing the counter by sixteen
and entering the pair's interpretation in the table gives a fitting
pair. `KE-PAIR-VALUE` gives its interpretation. `KE-FIRST-FITS` and
`KE-REST-FITS` preserve both invariants for the selectors.
`KE-SELECT` gives the selected value, including NIL for a selector
applied to an atom.

`KE-BARE` covers an unwrapped atom other than the bare marker.
`KE-BOX-FITS` and `KE-BOX-VALUE` cover an allocated string or number
of any width. `KE-SYMBOL-FITS` and `KE-SYMBOL-VALUE` handle symbols,
including normalization of the two special names in COMMON-LISP.
Each allocation theorem uses one entry for the interpreted atom.
For an immediate result that needs no new identity, `KE-BARE`
applies directly in the unchanged table.

The results concern the representations seen by comparison. They
do not establish the bound for every loaded constant, show that
every width calculation advances the counter correctly or prove the
table entries for numeric components and dynamic symbol names when
those fields are projected.

`KE-RUN` has the executable comparator's body with one extra argument,
a list of fuel cells. Each invocation consumes one cell or returns
EXHAUSTED if no cells remain. `KE-PLAN` gives one cell for the current
comparison and adds cells for the children when it sees a pair without
a shared positive identity. The plan follows the finite shape of the
left operand. It can supply extra cells when a mismatch ends comparison
early.

`KE-FLOW` proves that comparing the current operands with this plan
and an arbitrary fuel suffix has exactly two outcomes. Different
interpretations give NIL. Equal interpretations resume the pending
work with that suffix. The induction accounts for storing the right
children while comparing the left ones. `KE-EQUAL` specializes the
result to no pending work. The result is exactly equality of the two
interpretations and cannot be EXHAUSTED. `KE-PRIMITIVE` covers the
whole equality arm, including direct comparison of two unwrapped atoms.

From the repository root on 2026-12-24 these commands checked the
book and compared seven observers, three constructors, the guarded
body and four primitive arms against the translated Light source.
The book has 49,217 canonical bytes of source. Including the
arithmetic in the sampling book gives 54,166 bytes of source and
58,697 of certificate.

```sh
sh vm/reference/check.sh --equality
python3 -B vm/reference/compare.py
python3 -B vm/tools/size.py vm/reference/equality/*.statements vm/reference/equality/*.structured
python3 -B vm/tools/size.py build/vm/reference-equality/equality.statements build/vm/reference-equality/equality.structured
python3 -B vm/tools/size.py build/vm/reference-equality/equality.proofs
sh vm/test-checker.sh --fast --equality-proofs
```

The native checker and all three guests accepted the book. On
2026-12-24 each guest reported 35,620,211 instructions and 8,389,992
peak bytes.

### Definition comparison

The comparison script reads the compiled Light translator's output.
It matches the formals and bodies of `KD-READ`, `KD-WRITE`,
`KD-ARGS`, `KD-SUFFIX`, `KD-TARGET`, `KD-JUMP`, `KD-ADD-ROOT`,
`KD-ROOTS` and `KD-STACK-ROOTS` against their logical definitions,
ignoring declarations of program mode. It matches the executable
`KD-MELD` with `KD-MELD-BODY` in the roots book. It identifies the logical selector `KP-SELECT`
with `NTH` and checks that selector's body and formals against the
startup library. The script also compares `KD-IMMEDIATE`, `KD-ID`
and `KD-RAW`. It substitutes the arguments of the outer lambda
in the translated projections. For `KD-NUMBER` and `KD-COMPONENT`
it turns the call of `KD-NUMBER-SIZE` on the allocated number or
the second component into a width parameter. For `KD-PART` and
`KD-FIELD` it passes this parameter through to `KD-COMPONENT`.
For equality it matches `KD-PAIRP`, `KD-RAW`, `KD-SYMBOLP`, `KD-NAME`,
`KD-HOME`, `KD-FIRST`, `KD-REST` and `KD-SYMBOL` directly. It checks
that `KD-STRING` and the allocated branch of `KD-NUMBER` wrap
the original atom in a cons with the counter plus its size as the
identity. It prepends the argument F to `KD-EQUAL`, changes its
recursive calls to `KE-RUN` on the tail of F with the
same three arguments, and adds a guard returning EXHAUSTED for an
empty fuel list. It compares this result with the definition of `KE-RUN`.
The script reads the first matching constant test in `KD-PRIMITIVE`
for each of CAR, CDR, CONS and EQUAL. It checks the selector calls,
renames the constructor counter N to NEXT, and inserts the planned
fuel in the comparison call when checking `KE-COMPARE`.
The Python reader and this source comparison are outside the logical
proof. The result assumes correctly resolved
operands and does not cover the module loader.

### Queue operations

`KD-MEMBER` states that a key is in the merged queue exactly when
it is in at least one of the inputs. The proof permits repeated
identities and arbitrary sharing. The measure for meld is the ACL2
count of the pair of input queues. It decreases even in the branch
that exchanges their order. The logical version checks for a complete
node before descending. The executable tests for a nonempty queue and
assumes each nonempty queue is a complete node.

`KD-INSERT-MEMBER` gives the membership rule for inserting an entire
list of identities. `KD-DISCARD-OTHER` shows that removing any number
of copies of a given identity from the head leaves every other
identity present exactly when it was present before.

`KD-SWEEP-EXACT` relates these operations to the specification's
reachable byte count. Consider an allocation list H in which each
identity is fresh with respect to older objects and all its edges
lead to older objects. Visit the records from newest to oldest with
the pending queue initially built from the root identities R.
For each pending object, charge it once, discard up to a given
number of matching heads and insert its edges. For any such bound,
the result equals `KH-CHARGE` on the identities marked by
`KH-MARK`. The invariant `KD-MATCH` requires agreement of pending
membership only on the remaining allocation list. It tolerates stale
copies of an already charged identity.

`KD-PRIORITY` requires each nonempty queue to have a complete node
with a numeric identity at least as large as the roots of its
subqueues. The subqueues must satisfy the same condition. The
priority book proves that meld, insertion and discarding matching
heads preserve this invariant. `KD-GREATEST` proves that every
identity in such a queue is at most the identity at its head.

`KD-HEAD-CHARGE` proves the same byte count using only the head to
decide whether to charge each allocation. The initial roots and
inserted edges must have numeric identities. The additional condition
`KD-READY` checks that before each allocation is considered, its
identity bounds the current head from above. This condition can
fail if the bound on discards leaves copies of a processed identity pending.

### Collecting shared objects

`KD-GRAPH-EXACT` gives the live-byte total and proves the final
queue empty for the order of operations in `KD-LIVE`. There is no
discard limit. Its hypotheses concern the input heap and roots.
In addition to `KH-ORDERED`, every root and field must be a numeric
identity referring to an object in the heap. Each field must refer
to an older object. `KD-FITS` checks that all identities preceding
the target in the relevant suffix are greater than the target. For
roots that suffix is the entire heap. For fields it starts with the
object containing the field. Thus a heap listed in strictly decreasing
identity order meets these conditions when all references are valid.

`KD-SETTLE-HIT` pops the first occurrence, inserts its children
and drains all consecutive duplicates. `KD-MASS` shows that melding
two queues preserves their combined ACL2 count. Hence removing the
head strictly reduces this measure, which proves that the drain
terminates. `KD-SETTLE-MISS` leaves the queue unchanged.
`KD-PLACED` requires each pending identity to satisfy `KD-FITS`
in the remaining heap. It gives the upper bound needed to decide
membership by the head alone. `KD-PLACED-TAIL` shows that after
draining the current identity, the invariant holds for the remaining
allocations. The induction in `KD-GRAPH-SCAN` also maintains
agreement with the specification's reachability set.

`KD-TRAVEL` goes directly to the object at the head of the queue.
It looks up the allocation record by identity and adds its charge to
a running total. `KD-TRAVEL-GRAPH` relates this computation to
`KD-GRAPH` for any initial numeric total and any table that returns
the correct record for each allocation. `KD-HEAP-TABLE` shows that
the allocation list itself supplies such a table. Under the same
conditions as `KD-GRAPH-EXACT`, `KD-TRAVEL-EXACT` proves that one
unit of fuel per allocation suffices to obtain the exact byte total
and an empty queue. Each unit allows one object visit and an entire
drain of duplicates. It does not bound the number of queue operations.

### Register roots

`KD-MELD-BODY-EXACT` proves that one unfolding of the executable
meld with recursive calls to the logical meld gives the same answer
as the logical meld for queues satisfying `KD-PRIORITY`. The two
recursive arguments in either branch also satisfy that invariant.
`KD-ROOTS-PAIRED` and `KD-STACK-PAIRED` relate queues containing the
full values extracted from registers to lists of their dynamic
identities. An immediate value or a reference with identity zero
does not enter either collection. The proofs allow repeated roots.

`KD-FRAMES-EXACT` starts with arbitrary active and suspended register
vectors in which each dynamic identity is a valid reference. It
constructs the queue with `KD-ROOTS` and `KD-STACK-ROOTS`, then
applies `KD-TRAVEL` to that queue. The resulting total is the
specification's reachable charge on the extracted identities and
the queue is empty.

The proof takes fields and byte widths from allocation records. The
executable extracts them from the objects themselves. A proof that
this extraction agrees with the records remains open.

## Checks and trust

On 2026-12-24 the following command, from the repository root and both
implementations built, checked the native program and VMs against the
153 values and four refusals in `checks/expected/facts.txt` and 352
additional calls. The program covers all 32 Core primitives. Extra cases
include SUBSEQ with complex endpoints whose difference is an integer, and
STRING-APPEND, STRING-APPEND-LST and STRING< on strings and other values.
The test reads the data with `checks/reader.py` and compiles the program
with both the Core compiler and Kestrel's compiler.

```sh
python3 -B vm/reference/test.py
```

Both VMs reported the same instruction counts and peaks. Add
`--reference-only` to compare just the native code and Light interpreter.

From the repository root, the following command on 2026-12-24 tested the
field and width extraction used by the executable collector.

```sh
python3 -B vm/reference/collector.py
```

The test builds a program containing both the executable collector
and the functions from the proof books under distinct names. It
constructs a graph with 26 dynamic objects. Its allocation identities
cross the immediate-integer boundary. Two equal rational parts of a
complex number each have two separately allocated integer components.
The graph also contains strings of the same length and contents at
different identities, symbols with dynamic names, shared conses and
static roots.

The program checks each object's identity against the independently
specified record, then recomputes the reachable charge in each case.
The executable queue and the model queue must be equal. The executable
collector, `KD-TRAVEL`, `KH-CHARGE` after marking, and an independent
set union in Python must all give the same total. The checks cover
1,534 selections across one active and three suspended frames, including
all subsets of ten roots and every frame combination for each individual
register. They produced 28 distinct totals. Native execution and both
VMs passed. Both VMs reported 28,468,226 instructions and 7,321,600
peak bytes for the comparison program.

The executable specification trusts ACL2 Light translation, the
Boymoo compiler, its arithmetic and runtime, and the host system.
It uses program mode to run until delivery or refusal. Available
address space and host stacks bound the size of executable examples.
The shell and stream tools implement the driver only. See
`vm/DETAILS.md` for dependencies.

`vm.cpp` is a second interpreter, in C++. [`fast.sh`](../fast.sh) and
[`large.sh`](../large.sh) specialize a third implementation,
[`fast.c`](../fast.c), to a module. Both take their integers and
rationals from GMP. They serve only as independent test oracles, which
`python3 -B vm/test-compiler.py --run --c` compares with the other
machines, and no build or execution path uses them.
