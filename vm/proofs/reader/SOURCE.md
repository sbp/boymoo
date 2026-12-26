# Compilation of Core text

These books relate `KC-MAIN`, the translator in [the compiler](../../compiler),
to the meaning of its source. The [guide to the theorem](../used/README.md)
about the compiler says how it uses them.
[Direct IR execution](#direct-ir-execution) defines the interpreter of modules
that the theorem speaks of.

## Compilation

S is Core text. N and D are two lists used as counters. Their lengths
bound invocations of the scheduler and nesting in the term compiler,
respectively. The scheduler processes one definition, changes batches,
refuses or finishes a module at each invocation.

The [generator](bounded.py) reads the Core translation of the Light
source. It takes the bodies of KC-MAIN and KC-FUNCTIONS, replacing
KC-TERM by the joint term recursion KSC-RUN with depth D and single-term
mode. It adds two fresh parameters to the functions and their lambdas.
KC-FUNCTIONS checks for an available cell and passes the tail of N
to its two recursive call sites. On exhaustion it returns NIL. The
resulting definitions are KRD-MAIN and KRD-FUNCTIONS. They call the
concrete reader and writer, including the executable forms of /=, HIDE,
REVERSE and REVAPPEND. Neither function uses the scheduler model.

The [delivery proof](delivery.statements) relates this recursion to
a sequence of explicit scheduler states. The model remembers an
additional history P of processed names. A pending state contains the
arguments for the next invocation. An image state contains the arguments
for the module writer, with the directory and history. NIL is refusal.

* KRD-TICK exposes exactly one step. With a nonempty batch this includes
  checking the arity, compiling a body, computing frame width and adding
  the function header and reversed rows to the accumulator. An empty
  batch either starts pending work or serializes the final module.
* KRD-RUN is induction on the remaining scheduler calls. Running out of
  calls in a pending state gives NIL. A completed image stays fixed and
  gives the same bytes regardless of surplus calls.
* KRD-MAIN-EQUAL applies the induction at the scheduler arguments
  calculated from S. The result holds at **every** pair of bounds,
  with no source grammar or successful scheduling hypothesis.
* KRD-IMAGE uses the [document witness](README.md) W and a path PATH
  through the entry attachments. Together these make KRD-SOURCE.
  The entry name, package state and world determine the initial call.
  KRD-COUNT and KRD-DELIVER give the length of the decoded functions
  and lookup by name under the local row and data conditions in
  `vm/proofs/functions`.

## A constructive bound on attachments

[The path book](path.statements) proves KRA-PATH. For every starting
name and every list of attachments, if a walk succeeds with any budget,
then it succeeds with the list of attachments as budget. The resolver
in the concrete book uses this list directly. KZ-STABLE identifies the
same result for every successful walk. KZ-EQUATION gives the recursion
of KC-TARGET on every such chain. The argument also covers repeated
keys and sharing among chains.

To see the bound, keep a list of available keys. It begins as the whole
attachment list. Induct on the successful walk's budget. Drop a unit of
surplus budget whenever the walk can still finish. Otherwise its first
key cannot finish with one less unit. Every key visited by the remaining
walk can finish with that smaller budget, since a shorter suffix also
succeeds with a larger budget. Thus the remaining walk does not require
the first key. KRA-FREE removes one copy of this key from the available
list. KRA-BACK shows that removing any one present key leaves the same
fuel as taking the tail. KRA-BOUND applies the induction to the tail
walk and adds the first step back. There is no assumption that all
possible attachment graphs terminate.

## Successful compilation and execution

The [state invariant](success.statements) says each reached state is
pending, refused or the canonical image of its fields. KRD-SUCCESS
uses KRD-MAIN-EQUAL to eliminate the first two cases whenever the
translator within limits returns a non-NIL result. KRD-TRACE determines the
same state from the document and its resolved entry. Thus the user of
the theorem need not guess the final directory, count, reverse code,
processed names, packages or constant pool.

[KRD-EXECUTE](execute.statements) uses this result with KHM-EXECUTE
from `vm/proofs/module`. Fix an entry call F on arguments B and a
finite evaluation with bound H. The source computation uses
KUE-EVAL on the scheduled definition bodies after binding expansion
and name and literal resolution. Use the resulting order of call keys
to execute the serialized rows. Each key supplies a function number and
arguments. KHM-RUN reads its code and constants from the bytes given by
KRD-MAIN on S. The result is the same tagged answer, including a tagged
NIL. The bounds N, D and H have distinct roles and can differ.

The hypotheses are KRD-SOURCE, successful compilation, KRD-READY
and a successful source evaluation. KRD-READY uses KFI-STEPS for the
row types and KHM-READY for the final pool, packages, lexical maps
and primitive facts. V interprets symbols. Q supplies the answers
for primitive calls. No hypothesis equates the results of the two runs.

## Generating the entry maps and checking refusal

Run `sh vm/proofs/reader/verified.sh` from the repository root.
On 2026-12-24 the combined proof gave `check: accepted` for 1,396,434
canonical source bytes and 1,568,315 certificate bytes including startup.

The [map construction](ready.statements) uses N as a bound and builds
a list of operand maps of the same length. Each map gives the formals
their incoming register numbers and gives constants their negative
slots in the final pool. Replacing N by this list preserves both
the scheduler state and the compiler result. A second construction
gives the identical list. KCP-COMPLETE applies at this fixed point.
KRH-READY derives the directory, pool and row conditions of KRD-READY
using the map construction, KCP-FINAL, KCP-ALL and KFX-STEPS.

The [conclusions](verified.statements) share three hypotheses, along
with the evaluation or refusal derivation.

1. KRH-VALID requires the document witness and an entry that resolves
   within the attachment list.
2. KRD-MAIN produces a non-NIL result at the supplied bounds.
3. KRH-CHECKS asks for lexical package records, KCP-CHECKS on the
   scheduled definitions and KHM-PRIMS on the primitive table. The
   local checks cover lexical forms, depth and lowering with the
   current and final pools. The primitive table must exclude user
   answers and reserved instruction names.

KRH-EXECUTE gives the successful result above with these hypotheses.
KRH-REFUSE uses the same module bytes and source inputs. It replays
the completed dependencies, checks the failing rows at each call and
recovers the labels of the source failure path down to the trap
or failing primitive. The paths and call keys come from the finite
resolved source derivation.

## From source checks to the entry call

On 2026-12-24, from the repository root,
`sh vm/proofs/reader/scope.sh` gave `check: accepted` on 1,549,667
canonical source bytes and 1,744,388 certificate bytes including startup.

The [program theorems](program.statements) take a single predicate
KRI-GIVEN on the compiler bounds N and D, the source S, a document
witness W and primitive answers Q. It consists of KRH-VALID, a non-NIL
result from KRD-MAIN and KCU-INPUT. This last predicate checks the
source packages, the definitions of the names reached by the scheduler
and the primitive table. It tests lexical forms, depth, bound variables
and arities required by the primitive interface. The keys in the table
identify primitive operations and are disjoint from numeric function
indices. V, the interpretation of symbols, is arbitrary throughout.

* KRI-MATCH pairs scheduled definitions with their source names and
  bodies. KCU-READER and KRI-SCOPE give the scope tests at each step.
  KRI-PREPARE then supplies KRH-CHECKS. No operand maps, instruction
  lists or valid pools need to be supplied by the caller.
* KRH-LINKED checks the final indices used by resolved calls.
  KRI-ENTRY gives index zero for the resolved source entry.
  KRI-EXECUTE and KRI-REFUSE specialize the evaluation theorems to
  function zero with one input argument.
* KRI-IMPORTS decodes the package table from the emitted bytes.
  When the compiler retains the package records the result is the
  source package list with names and imports decoded in order.
  Otherwise the decoded list is empty.

The evaluation here uses resolved expressions. The theorem leaves
open the adequacy of the source predicates for arbitrary valid inputs,
their derivation from the unbounded Light compiler's execution and
the implementation of the primitive answers. Physical resource
accounting and machine instructions are separate.

## Independence of compiler bounds

On 2026-12-24 `sh vm/proofs/reader/used.sh` from the repository root
checked this part and all those below.

[KRU-COVERS](depth.statements) compares the lengths of any two budgets.
KRU-TERM uses the lexical check KCS-VARS to prove that compilation
of an expression or argument list agrees at every greater depth.
Its induction follows the smaller compilation. At a conditional
the test result fixes the initial context and instruction address of
the first arm. The result of that arm fixes both for the second arm.

[KRU-RUN](extra.statements) lifts that result to the scheduler.
KRU-EXTRA shows that increasing the scheduler budget leaves a
completed state unchanged. Under KRI-GIVEN, KRU-STATE and KRU-STABLE
give equality of both the final state and the serialized module at
every greater pair of bounds. For two independently sufficient
compilations KRU-UNIQUE compares both with a common larger pair.
No second lexical check at that larger pair is required.

## Equations of the Light compiler

The [extractor](equations.py) reads the Core translation of the four
Light definitions. It takes the entire body of KC-MAIN, and installs
the other three bodies as KRU-RHS-TERM, KRU-RHS-ARGS and
KRU-RHS-FUNCTIONS. The latter names allow the checker to see one
unfolding at a time. Calls inside those bodies retain the original
names, arities and arguments. Only the program mode declaration is
removed from each definition.

The [logical meanings](choice.statements) use choice of a sufficient
budget when there is one. The choice predicates concern syntax depth
and scheduler completion. They contain no constraint on the value
returned by the compiler.

* KRU-TIGHT proves that every depth passing KCS-VARS gives the same
  value as the choice. [KRU-TERM-EQUATION and KRU-ARGS-EQUATION](equations.statements)
  prove that the two logical functions equal their translated
  recursive bodies on that domain. Their child calls have the
  original arities and no depth parameter.
* KRU-FINITE requires KCS-CHECKS and an exit from the pending
  scheduler states. It permits refusal. [KRU-INVOCATION](recursion.statements)
  proves that any such execution agrees with KC-FUNCTIONS. The proof
  increases the bounds of two executions to a common pair and uses
  KRD-RUN to erase the history of names, which can differ between them.
* KRU-REST applies this fact to a pending invocation and reads the
  result of an exit directly. KRU-FUNCTIONS-EQUATION proves the
  original recursive equation on the finite domain. In particular
  both the body compiler and the recursive scheduler calls in the
  equation are free of depth and tick arguments.
* KRU-MAIN proves equality of KC-MAIN and KRD-MAIN for every input
  and pair of bounds satisfying KRI-GIVEN. The proof obtains
  KRU-FINITE from the successful compilation and the lexical checks.

The statements do not fix a value outside the respective domains.
These are equational semantics of the translated functions. The
translation of Light to Core, the bodies extracted by the proof
tools and execution of Core by the bootstrap compiler form part of
the trust boundary. The proof of the terminating attachment equation
for KC-TARGET still requires a successful walk. Establishing these
conditions for every valid input is separate from checking the
equations.

## From source forms to the returned bytes

On 2026-12-24 `sh vm/proofs/reader/text.sh` from the repository
root gave `check: accepted` on 1,846,126 source bytes and 2,005,458
certificate bytes including startup.

[KUT-PROGRAM](indexed.statements) takes the source witness W, an ordered
list P of function names and the interpretation V of symbols. It gets
the bodies, attachment links and entry by querying the source forms.
The names occur in reverse discovery order. Each call to a user
definition refers to its position in that order, counting from the end.
The program construction uses neither the compiler's name lookup
tree nor its registers, pool or constant indices.

[KUT-LOOKUP](names.statements) proves that each name has this same
position in the final tree. [KUT-EXPRESSION](forms.statements)
identifies the resulting source expression with the one produced
from the reader's world and that tree. Its two depths can be different,
provided both pass KCS-VARS. KUT-PROGRAM-EQUAL and KUT-ENTRY extend
this result to the complete set of reached definitions and the
resolved source entry.

The [entry theorems](entrypoint.statements) assume KUT-GIVEN, which
adds agreement on P to KRI-GIVEN. KUT-EXECUTE proves execution of
the module given by KC-MAIN, with the key list computed by source
evaluation. KUT-REFUSE checks the failing path against the same
module. KUT-IMPORTS proves package decoding. KUT-FRAMES applies the
frame proof in `vm/proofs/functions/source.statements` to every
decoded function, including forward branch targets, terminal
instructions, read and write bounds and the minimum frame width.

## The document of a text

[KUK-DOCUMENT](construct.statements) takes just Core text S and gives a
document witness for it. KUK-ITEMS and KUK-EVENTS record the forms, ending
offsets and children while maintaining the current package and import
list. KRC-VALID checks a document independently of its construction,
including the advance of positions and the consistency of each node with
its children or token.

[KUK-CHAINS](chains.statements) requires each attachment key to resolve.
KUK-ANY proves this suffices for arbitrary lookup keys, since a key
outside the table needs no budget.

## Checking the execution theorem alone

From the repository root on 2026-12-24 the following commands checked
the book up to the execution of a module.

```sh
KHM_CONTEXT=build/vm/reader/module sh vm/proofs/module/check.sh
python3 -B vm/proofs/reader/links.py build/vm/reader/module/full build/vm/reader/module/concrete
sh vm/proofs/reader/join.sh build/vm/reader/module concrete vm/proofs/reader/execute
```

Run `sh vm/proofs/reader/source.sh --concrete` for the combined
proof commands. Further arguments name proof stems. The measured
source includes dependencies and totals 1,239,973 canonical bytes.
The certificates total 1,208,801 bytes including 23,505 for the audited
library. Omitting `--concrete` uses the general choice version of
KZ-PATH. The [installer](links.py) adds the path proof and installs
the concrete definition before any use of KC-TARGET.

## Observations

An observation is a pair, or NIL if there is none. A pair with car T
carries the returned string in its cdr. The pair (NIL . NIL) records a
refusal, including a non-string return from the entry.

* **Source.** KQN-SOURCE evaluates the definitions of a document, with a
  list of names for their numbers. The source evaluator uses neither
  emitted code nor register assignments. KQN-DEPTH selects a finite
  source derivation when one exists. KQN-SAME proves that every such
  derivation yields the same observation, independently of successful
  compilation.
* **Symbols and packages.** V equal to T interprets symbol names with
  INTERN-IN-PACKAGE-OF-SYMBOL and PKG-WITNESS. The reading as Core
  assumes an ACL2 world with the intended accessible home packages.
  Source package records come from the document. KUM-RUN recovers package
  records from the emitted bytes. If these differ, KQB-OMITTED proves
  that none of the scheduled bodies can consult the package records.
  KQB-RESULT proves that the difference preserves the observation.
* **Execution.** KJD-COMPILER constructs a single order of completed
  calls, refusal bound and finite graph of computed primitive facts.
  The same order and bound suffice under every correct extension of
  the graph. KJD-DETERMINATE proves that choosing any such witness
  gives the same answer. KJD-DECODED applies this interpretation to
  the actual module. Thus KUM-RUN takes just module bytes and input.
* **Signatures.** KFA-MAIN equates the function arities and call sites
  read from the emitted bytes with those of the source program.
  KUM-ARITIES reads them from a module. It tests that every call has its
  number of arguments, in branches that never run too, and that the
  entry takes one.

The conclusion concerns the functional interpretation of the IR.
The finite derivation is a mathematical witness. Refining this
interpretation to explicit frames, allocation and exact accounting
requires a separate implementation proof. The source semantics uses
the specified binding expansions, source witness conventions and the
compiler's numbering. Equivalence with an independent semantics for
all Core text and correctness of the tools that execute the compiler
are outside this theorem.

## Direct IR execution

[KUM-IR](direct.statements) takes only serialized bytes and an input. It
computes each primitive when it reads the corresponding instruction.
KJE-TRIAL executes the decoded instructions with a list of completed call
keys and a bound on the number of frames followed in a refusal. A key
gives the callee number and argument values. Each completed call's value
is obtained by executing its code with earlier results available.
KJE-IR selects any such list and bound yielding an observation. All
such executions have the same result by KJE-DETERMINATE. KUM-REFERENCE
proves that KUM-IR and KUM-RUN agree on every module and input. It
follows from KJE-EQUIVALENT. The interpreter consults no primitive table
supplied by a caller. The book also checks KQP-DOMAIN, which
characterizes the permitted primitive calls at their declared arities.

### A finite replay

KUM-TRIAL follows a run without a choice. It derives a schedule from the
source program and the decoded package records, and executes the IR with
only this schedule, the module and the input. Under KUT-GIVEN, if the
source has an observation at a depth, KUM-PLAN proves that the result on
the text returned by KC-MAIN is the same. The proof uses KJD-COMPILER to justify the
fixed schedule, KJE-WITNESS to execute it with direct primitive
computation and KQB-RESULT to relate the package environments.

The [theorem's guide](../used/README.md#running-both-sides) applies this
to the compiler, and tests it.
