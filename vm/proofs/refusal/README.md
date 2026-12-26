# Following refusals through the serialized program

From the repository root, run

```sh
sh vm/proofs/refusal/check.sh
```

On 2026-12-24 the compiled checker accepted 1,284,790 canonical
source bytes and 1,244,834 certificate bytes including startup.
The script checks the source reader, compiler, image and execution
books before checking these ten books. Optional arguments name
additional book stems.

## The observation

[KHF-SOURCE](j-source.statements) uses the same successful bounded
compilation and entry hypotheses as `KRD-EXECUTE`. Its source
premise is a nonempty `KHF-FAIL` path. Such a path ends at an
application without a definition or primitive answer. Running out
of evaluation depth does not qualify as a refusal.

The theorem identifies the result of `KHF-EXPLAIN` on the module
text with the labels of the source path. Each numeric label is
a function number paired with its actual arguments. A NIL label
stands for a terminal trap or primitive failure. The operandless
trap has no fields from which to reconstruct the missing source
name or argument values. A singleton list containing NIL differs
from an empty trace.

The computation uses two witnesses from the finite derivation.

* `KHF-DONE` gives the order of successful dependencies. Their
  answers are computed by scanning physical rows with the
  decoded constant store.
* `KHF-FAIL` supplies a depth bound. The physical computation
  tests for a cons and takes its cdr. It never uses the car
  of the supplied path.

## Why the trace agrees

[KHE-FIRST](f-tree.statements) follows the physical program counter.
At a call or tail call, [KHE-STEP](a-cause.statements) reads the
argument operands in the current register file. It reports a
numeric request only when its answer is missing. The proof handles
a failing argument before its enclosing operation, branch selection
by the actual condition register, lexical aliasing, copies and
tail returns. A skipped row cannot supply a request.

[KHF-FAILURE](g-body.statements) requires the issued code to
stop with the refusal state whenever the source body demands
an unavailable answer. [KHF-REPLAY](h-replay.statements) proves
that following those requests gives the entire chain of user
calls. Every defined frame in that chain must actually halt with
a refusal. [KHF-REFUSAL](i-program.statements) obtains the
application table from successful earlier computations. The
final theorem uses `KRD-MAIN` and the decoders for both sections
of the image.

This is a theorem for the resolved source semantics and a given
primitive interpretation. It does not characterize the exact
domain of every primitive or certify an executable's I/O.
