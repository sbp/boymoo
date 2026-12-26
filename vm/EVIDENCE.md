# Checks for Kestrel

The [guide](README.md) gives the main commands, the limits and the proof
sizes. The sections below describe the individual theorems, tests and
diagnostics in more detail. The checks reported here ran on 2026-12-24,
from the repository root.

## Executable targets

The [worked examples](resource/README.md) provide an independent
calculation of the counts. See the [proof costs](BACKEND-PROOFS.md) for
machine-level checks. The instructions below for individual proof books
use the compiled checker. For the
[compiler tests](COMPILER.md#evidence-and-limits),
`python3 -B vm/test-compiler.py --run` on 2026-12-24 compiled 27 programs
and ran them for x64, a64, rv64 and wasm. All 39 input cases matched native
code in status and output, with identical counts across targets. On the
same date, `sh vm/test-self.sh` and then `sh vm/test-hosted.sh` reproduced
the compiler module and those 27 modules on each of them. The macOS
executables run where macOS is the host.
`python3 -B vm/test-fast.py --target a64` and the same command with
`--arithmetic --registers` passed 41 additional AArch64 module checks.

On 2026-12-25 `python3 -B vm/test-large.py --target TARGET` passed for x64,
a64 and rv64. In a heap that starts 512 bytes below 4 GiB, 16 directed programs
and 20 random ones gave the output and the counts of the ordinary heap. Seven
programs that need more than such a heap holds stopped with status 3. A pair
kept its [near form](runtime/README.md#near-pairs) at the last distance that
fits half a word and was wide 8 bytes farther on, for each field and each kind
of reference. The start-up code chose the [right
heap](runtime/README.md#the-size-of-the-heap) for each of its five thresholds
and one unit less. On the same date
`python3 -B vm/test-heap.py --target TARGET --heap fffffe00` agreed with the
model of the heap on 90 random programs for each of the three. No heap with
more than 5 GiB of data has been tested.

The paired diagnostics below use the reference interpreter and the
fixed translator in separate tests of the IR and its accounting.

## Compiler proofs and limits

The [theorem about the compiler](proofs/used/README.md)
covers compilation from Core text, followed by functional
execution of the serialized instructions with the decoded constants
and packages. On 2026-12-24 `sh vm/proofs/reader/used.sh` from the
repository root checked `KC-CORRECT`. For a text in which the compiler's
check finds no fault and any finite result of the modeled source semantics
the compiled observation agrees, including refusal. The source evaluator uses the compiler's order of
name discovery and shared expansions of the binding forms.

From the repository root, these component checks also passed on
2026-12-24.

* `sh vm/proofs/reader/check.sh` relates bytes to nested token
  lists, package resolution and world construction. The
  [document theorem](proofs/reader/README.md) applies to any queried
  name and to a witness giving lexical spans, values and nesting.
  On 2026-12-24 `python3 -B vm/proofs/reader/witness.py` then checked
  `KRG-DOCUMENT` on the 27 programs of `vm/test-compiler.py` and six
  other texts. It also rejected two mutated witnesses.
* `sh vm/proofs/constants/check.sh` checks `KCX-CORRECT` for
  nested constants and the typed decoder with input lexical conditions.
* `sh vm/proofs/serialization/check.sh` recovers the header,
  keys, package rows and code from the emitted string under
  `KSI-READY`, including decoding signed integers.
* `sh vm/proofs/compose/check.sh` derives a sequence of call keys
  and stack execution for finite evaluations, including refusal.
* `sh vm/proofs/ir/check.sh` checks operand selection and
  instruction sequences for normalized expressions.
* `sh vm/proofs/lower/check.sh --constants` checks `KLV-RETURN`
  for rows extracted from the bounded term and argument compiler
  with concrete constant processing.
* `sh vm/proofs/reader/context.sh` combines the reader, pool, IR
  and lowering proofs with the actual binding expansion. It also
  checks the arguments passed to the scheduler and the source-level
  effect of the expansion on an arbitrary name.
* `sh vm/proofs/functions/check.sh` checks `KFI-DELIVER` for
  a successful scheduler trace, including retrieval from the bytes
  of the module under local typing and data hypotheses.

On 2026-12-24 `sh vm/check.sh` gave `check: accepted` for both
books using the compiled Boymoo checker. The script concatenates each
book in dependency order, counts its statements and proof source with
`tools/size.py` and also measures its generated certificate. Each
dependency occurs only once. The certificates are build outputs.
On 2026-12-24 `sh vm/test-checker.sh --fast` checked both
certificates with the Boymoo checker compiled to Kestrel. The two
machines agreed on 54,797,300 instructions and 8,389,888 peak bytes
for the compiler book, and 65,899,094 and 8,389,976 for resources.

The [proof plan](proofs/README.md) states the full target theorem. The
checked parts include the constant pool encoder on arbitrary cons trees,
stable function indices under insertion, lookup after insertion in the
compiler's tree model including collisions, equations for named
predicates and indexed list access, the lowering of nested expressions
to explicit registers, simultaneous lambda bindings and
[calls and returns](transfers/README.md). The proofs of `KD-BIND` and
`KD-MV` use the Core bodies of the compiler's own binding and
multiple-value expansion functions. `KD-BIND-ENV` proves that binding
resolved operands and reading their values gives the same environment as
fetching all argument values before binding. `KC-JOIN` and `KC-RESULT`
check the compiler's move and return functions on modeled operands.
`KF-PLACE` proves that the compiler's table of formal arguments pairs
each name with the starting register number plus its position.
`KF-ARGUMENT` uses that table to retrieve the matching value from the
list of arguments, provided no earlier formal has the same name.
`KQ-DIRECTORY` relates the position returned by the tree index to that
in the list model of the constant pool. It preserves agreement at an
arbitrary queried key, including entries at position zero. `KQ-BATCH`
permits grouping function requests in arbitrary batches without changing
the final table. The
[predicate instruction book](transfers/predicate.statements) uses the
compiler's primitive instruction builder. From the repository root,
`python3 -B vm/proofs/test.py` matched all seven definitions against
translated Core on 2026-12-24, including the startup function ACONS. On
that date `sh vm/transfers/check.sh` also checked the generated
instructions for equality, negation and the two-row atom test, including
preservation of the live register prefix. On the same date,
`python3 -B vm/proofs/index-test.py` from the repository root tested the
index on all 2,048 paths. The two VMs agreed on 9,637,901 instructions
and 5,291,288 peak bytes.

On 2026-12-24 `sh vm/lowering/index/check.sh` checked a separate
[directory refinement](lowering/index). It compares six compiler
definitions and four startup definitions with translated Core,
treating the shift as an arbitrary function. `KX-UPDATE` allows
any depth and hash collisions. `KX-ID-CORRECT` relates actual insertion
and numbering to the model. The book also covers the initial tables
and the change of batch. `sh vm/test-checker.sh --fast --directory-proofs`
checked this certificate on both VMs on the same date, in 31,841,923
instructions and 8,389,128 peak bytes.

On 2026-12-24 `sh vm/lowering/shape/check.sh` compared
[frame sizing and call selection](lowering/shape/README.md)
with the translated compiler and checked both proofs. For `KC-SHAPE`,
`KY-WIDTH` and `KY-COVERS` show minimality of the width that covers
the parameters and destinations. Reads fit if they fit the width
reached at each row. `KZ-EQUATION` checks `KC-TARGET` for terminating
attachment chains. For `KC-CALL`, the proofs cover primitive selection,
missing targets and the exact operand lists of calls and tail calls,
including their effect on the directory. On the same date
`sh vm/test-checker.sh --fast --shape-proofs` checked both
certificates on each VM.

On 2026-12-24 `sh vm/lowering/schedule/check.sh` checked
[function scheduling](lowering/schedule/README.md) against the batch
operations of `KC-FUNCTIONS`. The current function's table index equals
the number of bodies already emitted. `KXS-PLAN` holds on entry and
survives directory requests and batch changes. The final count, lookup
and order of emitted blocks follow from `KXS-DONE` and `KXS-EMIT`.
The same day `sh vm/test-checker.sh --fast --schedule-proofs`
checked this certificate on both VMs.

On 2026-12-24 `sh vm/lowering/context/check.sh` compared both
bodies of `KC-TERM` and `KC-ARGS` with the compiler, allowing a depth
bound and a flag to combine the mutually recursive functions.
[`KSC-PRESERVE` and `KSC-SLOT`](lowering/context/README.md) extend
the directory invariant and the slot theorem through both bodies
at any finite depth. At the cutoff the context is unchanged.
The check permits arbitrary results for four helpers and makes no
termination claim about the unbounded recursion.
`sh vm/test-checker.sh --fast --context-proofs` checked the
certificate on both VMs that day.

On 2026-12-24 `sh vm/lowering/image/check.sh` checked
[`KSG-COUNT`](lowering/image/README.md). Starting at the resolved entry,
any bounded execution of the scheduler that reaches the image writer
supplies the exact number of emitted functions and the right index
for every lookup. The bounds cover scheduler steps and term depth.
The serialization and function books above cover encoding and loading
of the image. On the same date `sh vm/test-checker.sh --fast --image-proofs` checked
this certificate on both VMs.
For a separate size measurement, run
`python3 -B vm/lowering/image/audit.py build/vm/lowering/image/image KSG-COUNT`
after the image check. On 2026-12-24 the checker accepted the selected
definitions and proofs with an empty library at 58,217 canonical source
bytes and 59,214 certificate bytes.

On 2026-12-24 `sh vm/lowering/writes/check.sh` checked
[`KWR-WRITE-BOUND`](lowering/writes/README.md) for all finite
depths of the term and argument functions. In value and tail
position every row with a writing opcode has a destination above
any register index below the initial temporary boundary. This
protects the earlier registers. `KC-FRAMES` in the theorem's book
covers the read bounds of emitted code. On the same date
`python3 -B vm/lowering/image/audit.py build/vm/lowering/writes/writes KWR-WRITE-BOUND`
checked a subset containing this result at 38,882 canonical source
bytes and 42,201 certificate bytes.

On 2026-12-24 `sh vm/lowering/image/joint.sh` checked these
two results in one model with the frame, package, attachment and
dispatch results. The joint book uses the bodies of `KC-SHAPE`,
`KC-FORMALS`, `KC-BIND` and `KC-VALUES`. It allows arbitrary results
for `KX-SHIFT`, `KC-LET` and `KC-CONSTANT`. The selection uses
106,104 source bytes including dependencies and a 119,537-byte
certificate. The source is already counted in the proof tables.

On 2026-12-24 `sh vm/lowering/progress/check.sh` checked
[`KSP-PROGRESS`](lowering/progress/progress.statements).
If work remains after N scheduler steps and P function bodies
have been processed then N is at most 2P + 1. For a text without a
fault, `KCF-FINISHES` in the theorem's book gives a number of steps and a
depth that suffice: three for each character and seven more.
On 2026-12-24 `python3 -B vm/test-refusals.py` compiled programs with
2,047 and 2,048 nested conditionals to one function, and chains of 512
and 513 functions to that many.

On 2026-12-24 `sh vm/test-checker.sh --fast --writes-proofs`
checked the register write proof on both VMs, using 84,437,944
instructions and 8,390,584 peak bytes each. The same command with
`--progress-proofs` checked progress at 25,557,835 instructions
and 8,000,624 peak bytes. With the three books built,
`python3 -B vm/lowering/image/negative.py` verified that the
checker accepted the image, write and progress certificates and
rejected each after changing just the conclusion of the final
theorem in the statements.

`KB-COMPILE-CORRECT` allows
arbitrary nesting of strict calls and conditionals. `KB-APPLY` also
allows conditional expressions in both the arguments and the body of
a lambda. Its environment uses names and its body excludes nested
lambdas. `KL-LAMBDA-CORRECT` also handles these conditionals in
the placement model, including resolving operands for formals and
moving the result back to its destination. `KL-OUTER-ENV` preserves
the enclosing bindings.

On 2026-12-24 `sh vm/proofs/nested/check.sh` checked `KN-NESTED`,
`KN-ALLOWED`, `KN-OUTER` and `KN-CORRECT`. A lambda body may itself be a lambda
application, to any finite depth. Each argument list and the final
body may use calls and conditionals. `KN-GENERATED` puts every
destination above the registers holding named operands.
`KN-CORRECT` resolves every read inside the generated calls,
moves and branches to a register or a pool entry. It uses unary
addresses and a table of operation results. This model excludes
lambdas inside an argument or a branch. On 2026-12-24
`sh vm/test-checker.sh --fast --nested-proofs` checked the
certificate on both VMs at 46,802,449 instructions and 8,389,368
peak bytes.

On 2026-12-24 `sh vm/reference/check.sh --absolute` checked the
[reference interpreter for numeric operands](reference/absolute/stream.statements).
`KDN-TRACE` proves that every resolved stream has a unique successful
sequence of instruction addresses. `KDN-CORRECT` gives the same
nested expression result and protected prefix as direct evaluation.
These traces cover the fragments individually. They use a single
operation table lookup per application and exclude the moves joining
successive fragments. On the same date
`sh vm/test-checker.sh --fast --absolute-proofs` checked the
certificate on both VMs.

On 2026-12-24 `sh vm/reference/check.sh --flat` checked
[`KDL-WHOLE`](reference/absolute/flat.statements) for a single
instruction stream including the scope-exit moves. `KDL-CHECK`
identifies its unique successful trace. `KDL-COST` proves that
the executed and skipped instruction counts add to the code length.
`sh vm/test-checker.sh --fast --flat-proofs` also checked the
certificate on both VMs on that date.

On 2026-12-24 `sh vm/reference/check.sh --tree` checked
[`KDF-CORRECT`](reference/absolute/tree.statements) for arbitrary
nesting of calls, conditional expressions and lambdas. The compiler
model takes an expression or a list of arguments, a register boundary
and an operand map. Given a protected map, `KDF-NUMERIC` and
`KDF-ARGUMENTS` show that execution from any starting instruction
address produces the direct value or argument vector and preserves the
registers below the boundary. The syntax assumes resolved names and uses
a table for operation results. On the same date, after the tree check,
`python3 -B vm/lowering/image/audit.py build/vm/reference-tree/tree KDF-NUMERIC KDF-ARGUMENTS`
checked the selected dependencies against an empty library at 95,485
canonical source bytes and 88,867 certificate bytes. From the repository
root, `python3 -B vm/reference/absolute/test.py` compiled 56 definitions
from the statements on 2026-12-24. It compared the result registers and
all 517 emitted rows for 32 nested expressions with the production
compiler. Both VMs agreed on 512 results across 16 Boolean inputs,
matched the predicted counts of 420 to 514 instructions and used 872
peak bytes each.

On 2026-12-24 `sh vm/reference/check.sh --slots` checked
[`KDG-ALLOWED` and `KDG-ARGUMENTS`](reference/absolute/slots.statements).
Encode pool operands as negative numbers. The numeric equality
test and increment used by `KC-ARGS` give the register boundary
of `KDF-TOP` for every generated argument vector with a protected
operand map. On 2026-12-24 `python3 -B vm/reference/compare.py`
found the body of `KDG-NEXT` as the third argument of the recursive
call to `KC-ARGS` in the translated compiler. On that date
`python3 -B vm/lowering/image/audit.py build/vm/reference-slots/slots KDF-NUMERIC KDF-ARGUMENTS KDG-ARGUMENTS`
checked the selected book with its dependencies in an empty library
at 107,280 source bytes and 101,155 certificate bytes.
Both guests also checked the complete expression and argument books
on 2026-12-24. From the repository root,
`sh vm/test-checker.sh --fast --tree-proofs` took 77,266,718
instructions and 8,389,824 peak bytes per guest. The same command
with `--slots-proofs` took 79,953,575 instructions and 8,389,560
peak bytes.
On that date `python3 -B vm/reference/absolute/negative.py`
checked the unchanged certificate and verified rejection of each
of seven separate changes to the statements, including the numeric
result, argument frontier, successful trace and cost.

On the same date `sh vm/transfers/check.sh --numeric` checked
[`KTS-APPLY` and `KTS-TAIL`](transfers/README.md#whole-expressions-on-the-stack).
Enter the body by an ordinary call or a tail transfer. Execute its
whole stream with the trace above and return the result to the
caller. The proof gives the exact resumed stack and the protected
register prefix. Internal applications build argument frames and use
the result table on the function and actual arguments in the frame.
The proof permits any sequence of inner tail transfers consistent
with those results. The trace counts the application positions.
It excludes the bodies of the callees and the final return.
On 2026-12-24 after the numeric check,
`python3 -B vm/lowering/image/audit.py build/vm/transfers/numeric KTS-APPLY KTS-TAIL`
checked the subset with its dependencies in an empty library at
116,181 source bytes and 108,129 certificate bytes.

A [finite graph](transfers/README.md#deriving-a-finite-table-of-calls)
can supply those inner results. On 2026-12-24
`sh vm/transfers/check.sh --graph` checked `KTO-AGREE` and
`KTO-GRAPH`. Given only the requested keys, definitions, pool and
primitive facts, the direct evaluator and stack execution construct
the same answers. A shared coverage test checks every executed
application against previously available entries. All the defining
equations hold in the completed table and remain true under arbitrary
extensions. This requires a valid dependency order and assumes the
primitive facts and operand maps.

On 2026-12-24 `sh vm/transfers/check.sh --unique` checked
[`KTF-UNIQUE`](transfers/README.md#independence-of-the-list-of-calls).
The source and stack can use different lists of calls, including
different orders and different sets of keys. When both constructions
succeed they give the same answer for every key in common.
A smaller standalone check on the same date selected the dependencies
of the graph theorems by name and checked them with an empty library.
It used 127,205 source bytes and a 118,827-byte certificate.
After the graph check run
`python3 -B vm/lowering/image/audit.py build/vm/transfers/graph KTO-AGREE KTO-GRAPH`.

On 2026-12-24 the [guest checker tests](transfers/README.md#checking-the-certificates-on-both-machines)
also accepted the numeric, graph and uniqueness certificates.
The native checker and the two guest checkers returned the same
verdict for each book.

From the repository root, `python3 -B vm/transfers/test.py` compiled
[89 definitions of the call model](transfers/README.md#executing-the-graph-construction)
on 2026-12-24. It checked the Fibonacci, even and odd functions at nine
input lengths and rejected five invalid constructions. At length 34 the
full graph had 105 keys. The driver returned `5702887 1 0` natively and
on both VMs. This test took 12,588,945 instructions and 5,426,712 peak
bytes on each VM.

For strict expressions,
`KT-COMPILE-CORRECT` resolves named operands to locations and relates
the stack execution of compiled strict applications to direct evaluation.
It uses an operation table to supply the value returned by each callee.
For strict expressions `KW-WIDTH` proves that every register read fits
the frame if all destinations and resolved names fit.
`KJ-TRACE-CORRECT` and `KJ-REFUSAL` establish
the order of operations and the first refusal under this interpretation.
For a finite table of strict calls, `KU-CERTIFICATE` and
`KU-RETURNS-CORRECT` give equivalent source and compiled checks of
claimed values. Each row must be justified by a primitive result or a
body whose own trace refers to already justified calls. These theorems
concern a strict subset of expressions. The combined proof constructs
call schedules from the direct source evaluator, including the prefix
up to a refusal. The [scope of the result](README.md#what-remains)
distinguishes the functional theorem from implementation correctness.

There is also a test of the translation of a complete function. On
2026-12-24 `python3 -B vm/proofs/choice.py` from the repository root
took the [Core function](proofs/choice/choice.core) and its 15 emitted
instructions as data. `KZ-CORRECT` proved the result and the exact path
length of 8 to 11 instructions for all four arguments of this function,
including shadowing and conditional lambda arguments. With the wrapper,
all four test paths took 13 to 16 instructions and 88 peak bytes on both
VMs and gave the native output. The generated test statements and proof
occupy 3,547 canonical bytes, and the test certificate with dependencies
occupies 157,476. From the repository root, run
`python3 -B vm/tools/size.py build/vm/proof-tests/choice/choice.statements build/vm/proof-tests/choice/choice.structured build/vm/proof-tests/choice/proofs`.

A second check uses two nested scopes and both scope-exit moves. The
check on 2026-12-24 used `sh vm/reference/check.sh --flat` from the root
followed by `python3 -B vm/reference/absolute/ladder.py` from the
repository root. The checker accepted `KDX-CORRECT` for the 17 emitted
rows and rejected a changed operand. The generated test adds 16,775
canonical source bytes and its certificate occupies 152,995 bytes. On
2026-12-24 `sh vm/test-checker.sh --fast --ladder-proofs` checked the
example in 122,631,685 instructions and 8,389,840 peak bytes per guest.
With `sh vm/account/check-branch.sh` and the ladder test complete,
`sh vm/account/path/check.sh` also checked
[`KZL-WITNESS` and `KZL-PRICE`](account/README.md#exact-paths-through-a-compiled-expression)
on 2026-12-24. For arbitrary predicates the first fourteen rows incur 8,
10, 10 or 11 steps. The proof distinguishes the two paths of length ten
by the actual addresses visited. The compiled checker rejected a charge
of 12 for the longest path. This check added 8,141 canonical source
bytes. The example with the ladder test measured 24,918 source bytes and
a 184,946-byte certificate, excluding the branch book used as its
library. After the path test and `sh vm/account/paired.sh`, run
`python3 -B -m vm.account.path.observe` from the repository root. On
2026-12-24 the 102 compiled definitions predicted the addresses and
block charges at all 67 instructions. The driver calculated the expected
stack and heap charges and peak at every position from the frame widths
and input length. All the recorded values agreed.

## Worked resource proofs

For [reversal](resource/README.md), run **`sh vm/check.sh --translation`**.
On 2026-12-24 the compiled checker accepted
[`KRM-TRANSLATION`](resource/actual.statements). The book includes
the two original Core functions and the compiler's 18 output lines.
It proves that serializing the modeled module gives exactly that
listing and that the register execution returns `(KR-REVERSE S)`.
For every input of n bytes it proves **7 + 6n instructions** and
**104 + 32n + 16 ceil(n/8) peak bytes**, using the block counter,
the model of the collector and sparse peak sampling. `KRM-RUNTIME` gives
the same two formulas for the account from the registers of the runtime,
for every place of the heap and every choice of packed and wide pairs.
On 2026-12-24 `sh vm/test-checker.sh --fast --translation-proofs`
checked this certificate with the Boymoo checker on both VMs as well.
Each run took 204,681,459 instructions and 8,389,896 peak bytes.
After the translation check, on 2026-12-24
`python3 -B vm/lowering/image/audit.py build/vm/check/translation KRM-TRANSLATION`
selected this theorem's dependencies and checked them with an empty
library at 211,100 source bytes and 491,868 certificate bytes.

### Reversal and collection

On 2026-12-24, `sh vm/resource/check.sh` also confirmed
that the Light compiler emitted the exact bytes of the example module.
[`KF-PROGRAM-EXACT`](resource/cross.statements)
states the returned string and both costs. The proof executes the
decoded rows on registers, derives the branch paths, reads the arguments
of every transfer and obtains the output charge from the accumulator.
`KF-COLLECTION` and `KF-AGREEMENT` relate the resulting register roots
and costs to a block interpreter with an explicit heap and threshold
tests. All objects stay reachable through the output conversion.
`KY-AGREEMENT` reduces the costs to a sum.

On 2026-12-24 `sh vm/check.sh --history` checked
[`KG-PROGRAM-EXACT`](resource/history.statements). It gives the same
two formulas with a sample and a collection test for every instruction
in the general resource account. `KG-AGREEMENT` proves that the block
calculation covers every sample. [`KK-SITES`](resource/sites.statements)
derives the allocation sites from the opcodes and register values and
proves equality of the resulting histories. The [length book](resource/length.statements)
proves that the payload is a whole number of words with at most seven
bytes unused. `KN-EXACT` combines the two counts with the value given
by reversal defined using list concatenation. The frame widths, object
identities and interpretation of register slots as input or accumulator
references are specific to this module.

On the same date, `sh vm/account/check-reversal.sh` derived the
block charges from instruction positions and opcodes. Then
`sh vm/check.sh --physical` checked [`KRO-EXACT`](resource/valid.statements).
It proves the same result and both costs using whole-block counting
and an incremental collector, for any choice of the pairs that are
packed and wide.
`KRO-VALID` establishes the required heap order at every instruction
for every input. `KRO-PHYSICAL` also proves that the complete sample
sequence agrees, including each collection decision and threshold.

For a second program,
`KX-STRING-EXACT` proves that copying the input twice into the same register
takes three instructions including return. For B bytes per string,
the peak is 24 + 3B when 2B is below 8 MiB, and 24 + 2B otherwise.
The proof executes the module's rows on an explicit heap with collection.
After `sh vm/check.sh`, the standalone check on 2026-12-24 used
`python3 -B vm/lowering/image/audit.py build/vm/check/resources KX-STRING-EXACT`.
The selected book measured 16,158 canonical source bytes including
dependencies and a certificate of 23,996 bytes.

The [repeated copy loop](resource/cycle.core) makes one 8 MiB allocation
per input byte. For n at least five and input charge below 8 MiB,
`KCC-EXACT` proves 5 + 5n instructions and a fixed peak of 33,554,480
bytes. `KCC-SCHEDULE` proves that every odd-numbered copy triggers
collection and no even-numbered copy does. Two 8 MiB strings survive
every collection from the third copy onward. This size model takes the
control paths and root locations from the module. On 2026-12-24
`sh vm/resource/check-cycle.sh` verified the compiler output and checked
the proof, and `python3 -B vm/resource/cycle.py` from the repository
root matched the paths, counts and bytes in nine cases with both VMs and
native output.

On the same date, `python3 -B vm/resource/model.py` from the repository
root compiled the executable definitions from the proof statements and
ran them as a native program and as a guest on both VMs. All three
executions matched the predicted costs, reversed bytes and collection
decisions for 19 inputs covering all byte values.

The [accounting theorems](account/README.md) justify sparse sampling
of the peak and the sum of live bytes on a heap ordered by allocation
time. The marked set is proved to be the least set that contains
the roots and is closed under following references.
The [allocation identity theorem](resource/identity.md) covers any
finite history of stack sizes, fresh records and register roots.
Permuting allocation names preserves the entire sequence of occupancy
samples, collection decisions, retained bytes and thresholds as well
as both counts. `KV-ROOT-HISTORY` also permits reordering, duplicating
or omitting roots whenever both lists reach the same objects at each
collection. `KV-RESERVE` and `KV-QUIET` justify omitting the collection
test on instructions that allocate nothing. The stack can still grow.
On 2026-12-24 `sh vm/resource/check-rename.sh` checked
these results.

### Fast machine and diagnostic checks

On 2026-12-24 `sh vm/account/check.sh` checked
`KAB-BLOCKS-EXACT` for the fast VM's instruction accounting. Charging
an entire block on entry gives one step per instruction on valid
traces, including backward branches and refusals. `KAM-COUNT` derives
the charges for a legal trace from positions and opcodes. Connecting the
block boundaries in that model to the translator is a manual step.
On 2026-12-24 `sh vm/account/check-branch.sh` also checked
[`KAZ-WHOLE`](account/README.md#block-charges-on-a-compiled-expression).
For a compiled nested expression the prepaid block count equals
the length of its executed numeric trace. Each application is one
position, with its value supplied by the operation table.
`sh vm/test-checker.sh --fast --branch-proofs` checked the
certificate on both VMs that day.

`sh vm/account/check.sh` checked `KAC-COMPACT-EXACT` for a collector that
goes through the heap once from the newest object to the oldest. On an
ordered heap it keeps exactly the marked objects, in their order, and its
sum is their charge. `KAC-PHYSICAL` relates the entire report of an
incremental account to the general resource account on histories with
ordered logical heaps, for any names of the objects and any choice of the
pairs that are packed and wide. `KAQ-HISTORY` proves that the charge, the
collections and the peak are those that the runtime reads off its registers
`free`, `threshold` and `quota`, and `KAQ-MEMORY` that frames and heap never
take more than 3/2 of the peak. `KAQ-NARROW` proves that a heap whose pairs
are all packed takes no more than its charge.

On 2026-12-25 `sh vm/account/check.sh` checked `KAH-READ` for pair
fields whose low three bits differ from 6 and `KAH-WHOLE` for all
wide pairs. On the same date `sh vm/account/check.sh --address`
checked the places of the survivors. `KAD-ORDER` and `KAD-BELOW`
give the order of the objects and their references. `KAG-WRITE`
shows that moving an object of unchanged width writes over nothing
yet to be read. Relating the Gamma text to the definitions remains
open. On 2026-12-25 `sh vm/account/places.sh` compared the compiled
definitions and their [driver](account/places.lisp) with the fixed
machine on heaps below 2^32. They agreed on the registers, survivors
and all 34,243 references of 1,815 collections of random heaps.

On 2026-12-25 `sh vm/account/check.sh --distance` checked the
[collector models](account/README.md#tables-and-pairs).
`KAK-MARKS` derives the marks from the roots. `KAK-GOALS` locates
each live object from those marks and the goals of the upward pass.
`KAK-REFERENCE` gives the tagged byte address reached by a reference
from a frame or a live object. `KAN-BOTH` recovers legal near fields and
`KAN-MIXED` gives the field comparisons left by one step of equality.
`python3 -B vm/account/negative.py` required rejection of changes to
hypotheses and conclusions with the certificate held fixed.

On 2026-12-24 `sh vm/account/check.sh --sparse` checked `KAS-REDUCED`. With
nonnegative allocation charges, sampling just at collections, before
each stack decrease and at the final instruction suffices for the exact
peak. From the repository root, `sh vm/account/steps.sh` checked the
program counter, block counters, frame, heap charge and threshold in a
diagnostic build. All 1,578,544 instruction entries across 22 reversal
inputs matched the calculation. On 2026-12-24 `sh vm/account/paired.sh`
also compared diagnostic builds of both machines at each of 71,598
instructions in 55 runs including five refusals. The locations, stack
and heap charges, thresholds, effective peaks, block counts and final
reports agreed. `sh vm/account/check.sh --prefix` checked `KAY-PREFIX`
on the same date. On any valid prefix the instruction counter includes
exactly the unexecuted suffix of the current block in addition to the
steps already taken. On 2026-12-24 `sh vm/transfers/check.sh --price`
checked
[`KTR-PREFIX` and `KTR-PRICE`](transfers/README.md#block-charges-throughout-an-invocation).
For any cut in a compiled expression the generated marks imply the
prefix theorem's hypotheses. The final block charge equals the length of
the successful stack trace for the body, excluding the called bodies and
the last return. On 2026-12-24
`sh vm/test-checker.sh --fast --price-proofs` checked the certificate on
both VMs, using 92,777,066 instructions and 8,390,480 peak bytes each.

On the same date `sh vm/account/check.sh --twice` proved `KAT-EXACT` for
two collections in four instructions. A cons with two references to the
input survives the first collection. Both the input and the cons die at
the second. From the repository root, `sh vm/account/twice.sh` confirmed
four steps, 16,777,248 peak bytes and identical output on both machines.

### Reference machine and agreement

On 2026-12-24 `sh vm/reference/check.sh` also checked `KD-SWEEP-EXACT`.
This [queue model](reference/queue.statements) establishes that a
newest-first scan using the reference machine's queue operations gives
the same charge as marking an ordered heap. `KD-GREATEST` proves that
the head of the priority queue contains a maximal identity.
`KD-GRAPH-EXACT` proves that on an ordered heap with valid roots and
descending references, consulting the head, inserting children and
skipping duplicates gives exactly the marked set's charge and leaves the
queue empty. `KD-TRAVEL-EXACT` includes the direct lookup of a record by
identity and the running accumulator of live bytes. `KD-FRAMES-EXACT`
starts with references in the active and suspended register vectors. The
extraction of fields and sizes from wrapped values remains open. On
2026-12-24 `python3 -B vm/reference/collector.py` from the repository
root checked 1,534 selections from four frames and 26 objects. The
executable collector, the model, marking and a separate set union gave
the same 28 distinct live totals.

The reference proof script also checked `KD-OBSERVE-CALL`, which relates
register reads in the executable's unpadded callee to the model's
explicit NIL slots. `KF-ENTRY` uses the formal table to identify the
value read in that frame with a particular caller operand in a register
or the pool. On 2026-12-24, from the repository root,
`python3 -B vm/lowering/entry-test.py` checked 42 instances from three
call and four tail rows, for arbitrary caller registers and pools. It
also proved `KF-EXACT` for all inputs X of the eight-function identity
example. The exact costs are nine instructions and 136 + `K-STORAGE(X)`
bytes. `KF-RUN` interprets the signed dispatcher instructions and
`KF-LEAF-CALL` and `KF-LEAF-TAIL` derive the two-step leaf effects. This
assumes the extraction of the rows from text, the step charges and
preservation of the input charge at collection. Twelve lengths including
the initial collection boundary and four wrappers selecting different
branches gave the native output and the predicted costs on both
machines. The generated test book with dependencies measured 134,696
bytes and its certificate 541,087. Run
`python3 -B vm/tools/size.py build/vm/lowering/entry/rows.statements build/vm/lowering/entry/rows.structured build/vm/lowering/entry/rows.proofs`
from the repository root. On 2026-12-24
`sh vm/test-checker.sh --fast --entry-proofs` checked this certificate
natively and on both VMs, with 184,457,429 guest instructions and
8,389,744 peak bytes. On the same date
`python3 -B vm/reference/compare.py` matched the Core definitions of
`KD-READ`, `KD-WRITE` and `KD-ARGS` against the proof book.
`KD-ABSOLUTE` and `KD-BRANCH-RUN` cover the jump targets, including
backward branches and jumps to the same instruction. On 2026-12-24
`sh vm/test-checker.sh --fast --reference-proofs` also checked the queue
and register books natively and on both VMs. On 2026-12-24
`sh vm/reference/check.sh --equality` and
`sh vm/test-checker.sh --fast --equality-proofs` checked `KE-EQUAL`. For
well-formed values with consistent positive allocation identities the
reference comparison with a derived step budget computes structural
equality. `KE-BUILD` derives a fresh pair identity from a bound on the
allocation counter. `KE-EXTEND` preserves validity of older roots. The
comparison script also matched seven value observers, three
constructors, four primitive cases and the body of the comparator with
its budget check. Checking its certificate took 35,620,211 instructions
and 8,389,992 peak bytes on each guest.

On the same date, `sh vm/resource/check-counters.sh` checked
the [joint accounting theorem](resource/counters.md).
`KRV-PHYSICAL` compares the reference counter, which subtracts
cumulative reclamation from cumulative allocation, with the running byte
total of the runtime's collector. For every valid history and matching
frame snapshots the accounts give identical counts and full sample
sequences. With nonnegative allocations, `KRV-EXACT` allows sparse
peak sampling on the side of that collector. Producing the input records from
arbitrary concrete executions remains an obligation.
On 2026-12-24 `sh vm/resource/check-counters.sh --twice`
discharged the history and snapshot hypotheses for the two-collection
example, using cumulative byte offsets as reference identities.
Both accounts give the same four samples and the same peak of
16,777,248 bytes with or without sparse sampling.

Run `python3 -B vm/resource/test.py --native` from the repository root.
Its 16 independent predictions include an input where eight additional
bytes lower the peak by triggering collection one instruction sooner. On
2026-12-24 the executables for x64, a64, rv64 and wasm matched all
predictions. The ten reversal outputs matched native execution.
