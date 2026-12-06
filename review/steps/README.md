# The book of deductions

Run from the repository root with ACL2 8.7, Python 3.8 or later and Node on `PATH`.
The review uses the compiled checker and reference runner described in
`review/self/README.md`.

```sh
sh review/steps/run.sh
```

The command reviews `spec/example`, the two checker case directories and
the checker's own certificate. Cases with a nonempty proof input and an
expected verdict of `accepted` or `provisional` are eligible for replay.
The compiled, reference and JavaScript verdicts must agree with the
expected verdict before replay.
Use `--cases` for the example and checker cases or `--self` for the
checker certificate. The self certificate is read from `build/self/` or
from the directory named by `REVIEW_SELF`. The command generates a missing
default certificate with `sh review/self/run.sh`.

To replay a single input, supply the library, statements and proofs. A
fourth file supplies the library proofs. The default for that field is
empty. Use `--startup-audit` with these arguments for a startup library.

```sh
sh review/steps/run.sh build/steps/empty spec/example/statements.txt spec/example/proofs.txt
```

The output goes to `build/steps/` or to `BOYMOO_SCRATCH`. For a replayed
input the directory holds a trace, an ACL2 book, package commands and a
certification log. The command reports the number of deductions and
proofs certified. If ACL2 refuses a given or skipped event, the report
identifies the event and the affected proofs. Such an event also counts
as refused when ACL2 is still admitting it at the time limit for the
book, which is 120 seconds for a case. The remaining deductions still
have to certify. Every input with an `accepted` verdict requires
certification of all its deductions and obligations.

## From certificate to ACL2 book

The trace loads the checker source in ACL2. It records the conclusions of
the atomic and tagged deductions, the resolved operands and the premise
references. The order puts each nested premise before its enclosing rule.
Only outer conclusions can supply relative references. A count selector
produces the ground citation and its instance for each termination goal.
The trace also records every fixed statement and local admission in order.

The generated book gives each recorded deduction its own `defthm` with
`:rule-classes nil`. A clause is a disjunction of its literals. When a
deduction's conclusion prints as the same formula as an earlier theorem of
the book, that theorem certifies the deduction and serves as its premise
for later deductions, and the book has no second `defthm` for it. A
certified theorem holds whatever its premises, so the replay still
establishes every conclusion in ACL2. Each `by`
obligation or `lemma` has a theorem for its written goal, established by
weakening the final deduction where needed. Names include the proof field,
the form number, a proof number and the deduction number. The following
table gives the ACL2 hints.

| Deduction | ACL2 proof |
| --- | --- |
| Named or indexed citation | Use its axiom, theorem, equation, package formula or choice formula. ACL2 proves an anonymous ground clause from its initialized theory. |
| Relative reference | Use the theorem for the earlier outer deduction. |
| 0 | Use an instance of the premise with the bindings from matching its literals to the goal. |
| 1, 6 and 7 | Prove reflexivity, the lambda equality or the primitive computation with induction disabled. |
| 2 and 12 | Use `:instance` with the resolved terms and the written or inferred variable positions. |
| 3 | Use the premise formula in the minimal theory. |
| 4 and 10 | Use both premises, with the first instantiated at the selected pivot. |
| 5 and 9 | Use the instantiated equation and the subject theorem, splitting on the selected equality. |
| 8 | Admit an induction scheme for the substitutions and use the two prerequisite clauses. |

For rule 8, a separate rank variable tracks the ordinal. Each recursive
branch uses a substitution whose rank is smaller. The induction proves
the formula when the rank equals its measure. The first premise proves
ordinality at each substitution. The second combines the induction
hypotheses. The theorem for the deduction uses the induction result at
the written measure.

Termination proofs that refer to the functions under admission first use
unconstrained abstract functions of the same arities. The definition
cites those proofs by functional instantiation. The book certifies the
original deductions with the actual function names after admission.
Witness entries use the named witness functions in an `encapsulate`.

Certification requires an empty annotation for skipped proofs and trust
tags. An explicit input `defaxiom` supplies the corresponding assumption
to ACL2. Hidden package data use a witness exported through a local book.

## Results

On 2026-12-06 the commands below generated the certificate from 15:38:28
to 15:39:26 at UTC+02:00 and replayed it from 15:42:16 to 15:42:37.
ACL2 8.7 certified all 612 proofs and 43,855 deductions for the checker
and its startup dependencies, in a book of 9,954 `defthm` events
(`grep -o '(defthm' build/steps/self/book.lisp | wc -l`).

```sh
sh review/self/run.sh
sh review/steps/run.sh --self
```

On 2026-12-06 from 13:27:20 to 13:34:25 at UTC+02:00,
`sh review/steps/run.sh --cases`
checked the specification example and 160 cases on all three execution
paths. ACL2 certified 283 of 293 proofs and 784 of 801 deductions. Ten
proofs depended on library events that ACL2 refused in six provisional
cases. Every replayable deduction certified.
