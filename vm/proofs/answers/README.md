# Direct primitive answers and finite source behavior

Run these commands from the repository root with the compiled tools
listed in `vm/DETAILS.md`. Each command includes the dependencies
of the preceding one and uses the Boymoo checker's startup audit.

```sh
sh vm/proofs/answers/check.sh
sh vm/proofs/answers/decoded.sh
sh vm/proofs/answers/limit.sh
```

On 2026-12-24 the combined check `sh vm/proofs/answers/limit.sh`
returned `check: accepted`. It reported 2,037,205 canonical bytes of
statements and structured proofs and 2,265,340 certificate bytes
including startup. The first command stops after the value and refusal
theorems. The second includes decoded packages. The third includes
source determinacy.

## Primitive results

[The evaluator](operations.statements) defines all 41 primitives in
`vm/SPEC.md`. A key pairs a mnemonic with its argument list.
`KQA-ANSWER` returns the pair `(T . value)` on success. Thus NIL as a
value is distinguishable from a missing result. A bad arity, an
unknown operation or a package refusal has no result. Numeric user
identifiers have no primitive answer either. User calls use the source
definition directory.

The equations use the logical ACL2 operations, including their
completions outside guards. They compute `badatom` as NIL on data,
apply `IFIX` to both inputs of `ash` and `xor`, and use the startup
definitions for `char`, `nth`, `length`, `subseq`, `append`, `join` and
`stringlt`. Package rows give names, visibility and ordered import
lists. `imports` reads the list from the row itself. For strings,
`witness` and `imports` require an open row. For symbols,
`symbolpackage` requires an open row for the home package. Each has
a separate equation for arguments of the other types. Interning uses
ACL2's `INTERN-IN-PACKAGE-OF-SYMBOL`, which can use hidden imports.

The interpreter parameter `V` may be a list associating pairs of
strings with symbols. With `V = T`, `KCX-SYMBOL` in
`vm/proofs/constants/decode.statements`
interprets the two strings by interning the name at the package
witness. Reading this as Core semantics presupposes the ACL2 world
of the document, including its initial packages, visibility and
imports. A Core literal must have an accessible home package, as in
`spec/formats.md`, section 2. The logical equations refer to that world
when using a witness, a symbol's package name or interning. The proof
does not construct an ACL2 world from arbitrary text.

The theorems `KQA-APPEND-STRINGS`, `KQA-JOIN-STRINGS` and `KQA-STRINGLT`
give the answers for every argument of the indicated arity. The book
checked by `sh vm/proofs/reader/used.sh` includes the equations in
`vm/proofs/used/strings.statements`. They start with the Core names
and use the compiler's `KC-OP` to select the instructions.

* `KQX-APPEND` and `KQX-JOIN` give the result as one string made from
  the characters in order. A nonstring contributes no characters. For
  `join`, only the cars of successive conses contribute.
* `KQX-START` begins a comparison at index zero. `KQX-STEP` gives the
  result from any natural index. Equal characters advance the index.
  The result is the index when the left string ends first or the left
  character has the smaller code. All other stopping cases give NIL.

[KQA-PRIMITIVE](evaluation.statements) connects these answers to
`KQA-EVAL`. Once the arguments are values and there is no user body
for the instruction name, one cell of depth suffices for the call,
independent of the number of characters. Evaluating the argument
expressions takes its own depth. In `vm/proofs/used/conclusion.statements`,
`KCF-EVAL` uses `KQA-EVAL` at the supplied depth. For a source with
no compiler fault, `KCF-EVALUATES` identifies any finite outcome
it gives with the source outcome in `KC-CORRECT`.

## Connecting evaluation to instruction execution

[The recursive evaluator](evaluation.statements) takes a depth list,
a task, resolved source definitions and the package list. A task
evaluates a term, a list of arguments or an application. `KQA-EVAL`
returns a tagged value or NIL. `KQA-PATH` follows the first subtask
without a value and returns the chain of calls to the failed
application. Exhausting the depth list gives neither a value nor a
failure path.

`KQA-ANSWERS` collects each successful primitive call visited by
evaluation. It includes the second child only when the first child
has a value. Entries may repeat. [KQA-GRAPH](table.statements)
checks every entry against direct computation. For any such graph
covering the collected keys, [KQA-SAME](values.statements) gives
the same value with table lookup as with direct evaluation.
[KQA-FAILURES](paths.statements) gives the same refusal path.

[KQA-EXECUTE and KQA-REFUSE](entry.statements) use the collected graph
to run the decoded compiler output or reconstruct the failure labels.
Their common premise is `KUT-GIVEN N D S W P NIL`. It checks the source
document `W` for text `S`, the bounded compilation and lexical conditions
at bounds `N` and `D`, and the reachable names `P`. No table of answers
is supplied. The entry task uses the index of the resolved entry and
the input `X` as its sole argument.

## Omitting package records

The decoder `KFP-PACKAGES` reads the emitted package names, flags and
indices into the decoded constants. The source evaluator uses
`KQA-PACKAGES` from the document. The compiler can omit the records.
If the two lists differ, `KQB-OMITTED` in
`vm/proofs/functions/omitted.statements` proves that every reachable
body satisfies [KQB-FREE](free.statements). Its call sites exclude the
four operations `intern`, `imports`, `witness` and `symbolpackage`.

* [KQB-READ and KQB-FAIL](absence.statements) establish independence
  of the package list for a single task satisfying the condition.
* [KQB-ENTER](parts.statements) handles user calls.
  [KQB-FIRST and KQB-SECOND](children.statements) propagate the
  condition to subexpressions, including either arm of a conditional.
* [KQB-EVAL and KQB-PATH](neutral.statements) lift independence to
  the value and refusal path for every depth.
* [KQB-IR](decoded.statements) combines this result with `KJO-GENERAL`.
  It identifies the finite source observation with the IR observation
  that obtains its packages entirely from the emitted text.

## Removing the source depth argument

[KQN-COMPARE](budget.statements) compares two arbitrary depths on the
same task. When the first evaluation returns a value, the second either
returns that value or has neither a value nor a refusal path. In the
induction step, if both first children return, their equal results select
the same second child with the same arguments.

[KQN-DETERMINATE](unbounded.statements) uses this result in both
directions. Any two finite observations agree, without a compiler
success hypothesis. `KQN-DEPTH` chooses a depth with a finite observation
if one exists. `KQN-SAME` identifies `KQN-SOURCE X W P V` with the
observation at every depth that yields one. This includes a returned
string, a nonstring final return treated as refusal, and a refusal
during evaluation. NIL denotes absence of a finite observation.
The choice is a logical definition. Neither preservation of divergence
nor correspondence of instruction and storage counts to a native
implementation follows from these theorems.

## Which calls can refuse

[KQP-DOMAIN](domain.statements) uses the arity function `KFA-OPCOUNT`
from `vm/proofs/functions/requirements.statements`. For every name
with a declared arity, `KQP-ARGS` constructs the required list from
one, two or three arbitrary ACL2 values. The theorem identifies
success of `KQA-ANSWER` on this key with `KQP-ACCESS`. Thus the only
possible refusals on those keys are the package checks for `imports`,
`witness` and `symbolpackage`. A successful NIL result counts as
success. The [proof](domain.structured) separates dispatch from the
values computed and checks the names against the arity lists.

The theorem is part of the book that this command checks from the
repository root. The second command runs the primitives.

```sh
sh vm/proofs/reader/used.sh
python3 -B vm/proofs/answers/test-primitives.py
```

The [test](test-primitives.py) compiles definitions of the accepted book
with Boymoo's compiler. It has 70 calls, covering all 41 names, many of
them outside guards, with explicit answers. It compares four things with
these answers.

* `KQA-ANSWER`, the meaning of a primitive in the proofs.
* `KCF-EVAL`, the meaning of a source, on small Core programs that make
  the calls.
* `KCF-REPLAY`, which follows a run of the module that the compiler gives
  for such a program.
* The executables of these modules, for every target that runs here.

A depth of 80 bounds the source evaluation. The test requires a finite
answer and compares the entire tagged results, including the refusal tag.
The executables and `KCF-EVAL` get the complete startup text. For
`KCF-REPLAY`, and for `KCF-EVAL` a second time, a small text declares the
initial packages with the six Common Lisp imports needed in ACL2, the two
imports of the open test package and a hidden package. This keeps the
repeated recursive decoding of list constants small. The cases inspect the
test package imports, never the ACL2 import list.

On 2026-12-24 the checker accepted the book and all cases passed on
x64, a64, rv64 and wasm.
The 66 successful checks in one module took 199 instructions
with a peak of 504 bytes on each target. Each of four separate programs
refusing an unavailable or hidden package took one instruction with
a peak of 48 bytes. The expected costs follow from the two-register
frame, the two-byte input and the per-operation charges computed in the
test, which compares the counters with these calculations. The domain
theorem concerns logical results.
