# Checker cases

Run the cases from the repository root after building the checker and the
reference runner. The default executable paths are `build/compiler/checker`
and `build/runner/boymoo-run`. Set `CHECKER` or `RUNNER` to use another build
of the corresponding executable. A command can take a list of case
directories. Give no directories to run the example and both case directories.

```sh
sh checker/test-cases.sh
```

Each directory supplies `library.txt`, `statements.txt`, `proofs.txt` and
`library-proofs.txt`. A missing file is an empty field. All three executions
receive `spec/ground.txt` as the ground theory. The command compares the
first line of the output with the verdict and its final line feed. The
results go to `build/checker/test-cases/verdicts.tsv`. Set `BOYMOO_SCRATCH` to select a
work directory and `BOYMOO_ENGINE` to select the JavaScript engine.

Each row links a case to the specification passages it exercises.

| Case | Specification |
| --- | --- |
| [accept-alias-quote-is-opaque](accept-alias-quote-is-opaque/) | [An aliased quote preserves negative integers in its datum.](../../spec/formats.md#local-symbol-tables) |
| [accept-alias-substitution-variable](accept-alias-substitution-variable/) | [A proof-local alias can name an explicit substitution variable.](../../spec/formats.md#local-symbol-tables) |
| [accept-alias-with-ground-reference](accept-alias-with-ground-reference/) | [A negative integer in a premise position still cites a ground clause.](../../spec/formats.md#local-symbol-tables) |
| [accept-bars-escapes](accept-bars-escapes/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-beta](accept-beta/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [accept-beta-nested](accept-beta-nested/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [accept-by-formal-position](accept-by-formal-position/) | [A positive integer measure uses ACL2-COUNT of the selected formal.](../../spec/formats.md#entries) |
| [accept-certificate-atomic-citation](accept-certificate-atomic-citation/) | [A theorem proof can be one named citation.](../../spec/formats.md#proofs-and-deductions) |
| [accept-character-all](accept-character-all/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-choose-entry-witness](accept-choose-entry-witness/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [accept-choose-one](accept-choose-one/) | [Choice](../../spec/logic.md#choice) |
| [accept-choose-strengthened](accept-choose-strengthened/) | [Choice](../../spec/logic.md#choice) |
| [accept-comment-after-form](accept-comment-after-form/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-at-end-no-feed](accept-comment-at-end-no-feed/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-char-in-bars](accept-comment-char-in-bars/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-char-in-string](accept-comment-char-in-string/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-inside-form](accept-comment-inside-form/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-lines](accept-comment-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-compute](accept-compute/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [accept-compute-intern-nil](accept-compute-intern-nil/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [accept-compute-packages](accept-compute-packages/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [accept-conclusion-ignores-quoted-nil](accept-conclusion-ignores-quoted-nil/) | [A quoted NIL conclusion literal does not require a goal literal.](../../spec/formats.md#proofs-and-deductions) |
| [accept-conclusion-reordered-literals](accept-conclusion-reordered-literals/) | [Final clause inclusion is independent of literal order.](../../spec/formats.md#proofs-and-deductions) |
| [accept-constrain-no-formulas](accept-constrain-no-formulas/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [accept-count-group-transition](accept-count-group-transition/) | [Each group selects its own run of ground citations.](../../spec/formats.md#count-sequences) |
| [accept-count-in-library-proofs](accept-count-in-library-proofs/) | [A count entry can prove a library definition.](../../spec/formats.md#count-sequences) |
| [accept-count-last-citation-reuse](accept-count-last-citation-reuse/) | [The last citation also discharges further matching decrease obligations.](../../spec/formats.md#count-sequences) |
| [accept-count-local-continuation](accept-count-local-continuation/) | [The next count selector serves the main definition after proving a local definition.](../../spec/formats.md#count-sequences) |
| [accept-count-repeat](accept-count-repeat/) | [A selector repetition supplies exactly the stated number of entries.](../../spec/formats.md#count-sequences) |
| [accept-count-selected-second-formal](accept-count-selected-second-formal/) | [A selector names a formal by its one-based position.](../../spec/formats.md#count-sequences) |
| [accept-count-single](accept-count-single/) | [A count selector proves a recursive definition with the ground ordinal and decrease clauses.](../../spec/formats.md#count-sequences) |
| [accept-data](accept-data/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-data-deep](accept-data-deep/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-define-mbe-call](accept-define-mbe-call/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [accept-define-plain](accept-define-plain/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [accept-empty](accept-empty/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [accept-entries](accept-entries/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [accept-example](accept-example/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [accept-fact-package](accept-fact-package/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [accept-fieldless-stobj-creator](accept-fieldless-stobj-creator/) | [A fieldless stobj creates the empty list.](../../spec/logic.md#definitions) |
| [accept-in-package](accept-in-package/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-in-package-switch](accept-in-package-switch/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-in-package-trailing](accept-in-package-trailing/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-induct](accept-induct/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [accept-instantiate](accept-instantiate/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [accept-layout-blank-lines](accept-layout-blank-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-lines](accept-layout-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-no-final-feed](accept-layout-no-final-feed/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-runs](accept-layout-runs/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-layout-trailing-space](accept-layout-trailing-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-two-on-a-line](accept-layout-two-on-a-line/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [accept-library-proofs-repeat](accept-library-proofs-repeat/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [accept-library-proofs-witness](accept-library-proofs-witness/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [accept-measure](accept-measure/) | [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [accept-name-common-lisp-package-rule](accept-name-common-lisp-package-rule/) | [Declaration names](../../spec/language.md#names) |
| [accept-name-common-lisp-theorem](accept-name-common-lisp-theorem/) | [Declaration names](../../spec/language.md#names) |
| [accept-name-quote-theorem](accept-name-quote-theorem/) | [Declaration names](../../spec/language.md#names), [Theorems and axioms](../../spec/logic.md#theorems-and-axioms) |
| [accept-nested-deduction-outer-reference](accept-nested-deduction-outer-reference/) | [A nested premise can refer to an earlier outer deduction.](../../spec/formats.md#proofs-and-deductions) |
| [accept-package-order](accept-package-order/) | [Package declarations](../../spec/logic.md#package-declarations) |
| [accept-repeat-bare-and-qualified](accept-repeat-bare-and-qualified/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-repeat-other-layout](accept-repeat-other-layout/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-repeat-packages](accept-repeat-packages/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-repeat-statement](accept-repeat-statement/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-rule-0-map-false-application](accept-rule-0-map-false-application/) | [Rule 0 matches an application even when it evaluates to NIL.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-0-omit-quoted-nil](accept-rule-0-omit-quoted-nil/) | [Rule 0 omits the syntactically quoted NIL literal.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-1-goal-reference](accept-rule-1-goal-reference/) | [A term reference with source zero selects a subterm of the current goal.](../../spec/formats.md#term-references) |
| [accept-rule-10-negative-first](accept-rule-10-negative-first/) | [Rule 10 matches the content of a negation in its first premise.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-12-positional-zero](accept-rule-12-positional-zero/) | [A written zero leaves its variable position unchanged.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-4-explicit-indices](accept-rule-4-explicit-indices/) | [Both explicit cut indices select the complementary occurrences.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-5-flat-path](accept-rule-5-flat-path/) | [A flat rewrite path selects the first equality premise and the specified argument.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-5-second-equality](accept-rule-5-second-equality/) | [A list path can be followed by an equality-literal index.](../../spec/formats.md#proofs-and-deductions) |
| [accept-rule-9-reverse-rewrite](accept-rule-9-reverse-rewrite/) | [Rule 9 matches the right side of the selected equality.](../../spec/formats.md#proofs-and-deductions) |
| [accept-string-escapes](accept-string-escapes/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-string-raw-bytes](accept-string-raw-bytes/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-substitute-lambda-actual](accept-substitute-lambda-actual/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [accept-subsume-nil](accept-subsume-nil/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [accept-symbol-package-names](accept-symbol-package-names/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-symbol-package-own-nil](accept-symbol-package-own-nil/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [accept-term-quote-variable](accept-term-quote-variable/) | [Terms](../../spec/language.md#5-terms) |
| [accept-term-variables](accept-term-variables/) | [Terms](../../spec/language.md#5-terms) |
| [accept-theorem-cites-earlier](accept-theorem-cites-earlier/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [accept-witness](accept-witness/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [accept-witness-lambda-and-constant](accept-witness-lambda-and-constant/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [provisional-all](provisional-all/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-axiom](provisional-axiom/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-axiom-cited](provisional-axiom-cited/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Statement syntax](../../spec/formats.md#4-statements) |
| [provisional-budget-termination-repeats](provisional-budget-termination-repeats/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [provisional-budget-termination-skip](provisional-budget-termination-skip/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [provisional-constrain-skip](provisional-constrain-skip/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [provisional-cut](provisional-cut/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [provisional-define-mutual](provisional-define-mutual/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [provisional-define-skip](provisional-define-skip/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [provisional-entry-define-skip](provisional-entry-define-skip/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [provisional-library](provisional-library/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-end-between-statements](provisional-library-proofs-end-between-statements/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-interleaved](provisional-library-proofs-interleaved/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-partial](provisional-library-proofs-partial/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-skip-define](provisional-library-proofs-skip-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-skip-no-final-feed](provisional-library-proofs-skip-no-final-feed/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-library-proofs-skip-theorem](provisional-library-proofs-skip-theorem/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-repeat-library](provisional-repeat-library/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [provisional-skip](provisional-skip/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [provisional-verify-termination-skip](provisional-verify-termination-skip/) | [A recursive initial-world reclassification has a proof entry.](../../spec/logic.md#definitions) |
| [provisional-walk-all](provisional-walk-all/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-default](provisional-walk-default/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-lambda](provisional-walk-lambda/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-lambda-repeats](provisional-walk-lambda-repeats/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-mbe](provisional-walk-mbe/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-mutual](provisional-walk-mutual/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-mutual-repeats](provisional-walk-mutual-repeats/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [provisional-walk-nested](provisional-walk-nested/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-alias-next-proof](reject-alias-next-proof/) | [Each by entry starts without the preceding proof's symbol table.](../../spec/formats.md#local-symbol-tables) |
| [reject-alias-range](reject-alias-range/) | [An alias index must name an element of the proof's table.](../../spec/formats.md#local-symbol-tables) |
| [reject-alias-table-nonsymbol](reject-alias-table-nonsymbol/) | [Every alias table element is a symbol.](../../spec/formats.md#local-symbol-tables) |
| [reject-axiom-entry](reject-axiom-entry/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-axiom-not-term](reject-axiom-not-term/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Terms](../../spec/language.md#5-terms) |
| [reject-bars-needless-escape](reject-bars-needless-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-beta-not-lambda](reject-beta-not-lambda/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [reject-beta-not-term](reject-beta-not-term/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [reject-book-proofs-entry-for-library](reject-book-proofs-entry-for-library/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict), [Input fields](../../spec/formats.md#5-the-four-inputs), [Proof entries](../../spec/formats.md#entries) |
| [reject-budget-proof](reject-budget-proof/) | [Size budgets](../../spec/formats.md#8-budgets) |
| [reject-budget-resolved-operands](reject-budget-resolved-operands/) | [An unused explicit replacement still consumes the resolved-operand budget.](../../spec/formats.md#8-budgets) |
| [reject-budget-temporary-instantiation](reject-budget-temporary-instantiation/) | [The instantiated clause must fit before contracting its repeated literals.](../../spec/formats.md#8-budgets) |
| [reject-budget-termination](reject-budget-termination/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-by-empty-deduction-sequence](reject-by-empty-deduction-sequence/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-by-negative-measure-position](reject-by-negative-measure-position/) | [The integer measure must name a positive in-range formal position.](../../spec/formats.md#entries) |
| [reject-by-out-of-range-measure-position](reject-by-out-of-range-measure-position/) | [The integer measure must name a positive in-range formal position.](../../spec/formats.md#entries) |
| [reject-by-surplus-theorem-proof](reject-by-surplus-theorem-proof/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-by-zero-measure-position](reject-by-zero-measure-position/) | [The integer measure must name a positive in-range formal position.](../../spec/formats.md#entries) |
| [reject-byte-200](reject-byte-200/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-byte-carriage-return](reject-byte-carriage-return/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-byte-tab](reject-byte-tab/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-character-hex](reject-character-hex/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-character-name](reject-character-name/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-choose-axiom-differs](reject-choose-axiom-differs/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-body-itself](reject-choose-body-itself/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-body-variable](reject-choose-body-variable/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-bound-not-variable](reject-choose-bound-not-variable/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-bound-twice](reject-choose-bound-twice/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-entry-after-statements](reject-choose-entry-after-statements/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-before-local-measure](reject-choose-entry-before-local-measure/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-body-itself](reject-choose-entry-body-itself/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-body-not-term](reject-choose-entry-body-not-term/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-body-variable](reject-choose-entry-body-variable/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-bound-not-list](reject-choose-entry-bound-not-list/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-bound-not-variable](reject-choose-entry-bound-not-variable/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-bound-twice](reject-choose-entry-bound-twice/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-end-before-statement-entry](reject-choose-entry-end-before-statement-entry/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-extra](reject-choose-entry-extra/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free-not-list](reject-choose-entry-free-not-list/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free-not-variable](reject-choose-entry-free-not-variable/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free-twice](reject-choose-entry-free-twice/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-bound](reject-choose-entry-free2-bound/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-free](reject-choose-entry-free2-free/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-length](reject-choose-entry-free2-length/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-not-list](reject-choose-entry-free2-not-list/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-not-variable](reject-choose-entry-free2-not-variable/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-free2-twice](reject-choose-entry-free2-twice/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-inside-proof](reject-choose-entry-inside-proof/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-name-common-lisp](reject-choose-entry-name-common-lisp/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-name-keyword](reject-choose-entry-name-keyword/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-name-not-symbol](reject-choose-entry-name-not-symbol/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-name-pending](reject-choose-entry-name-pending/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-name-used](reject-choose-entry-name-used/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-no-bound](reject-choose-entry-no-bound/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-overlap](reject-choose-entry-overlap/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-repeat](reject-choose-entry-repeat/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-short](reject-choose-entry-short/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-entry-symbol](reject-choose-entry-symbol/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-choose-free-twice](reject-choose-free-twice/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-free2-length](reject-choose-free2-length/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-free2-overlap](reject-choose-free2-overlap/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-free2-twice](reject-choose-free2-twice/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-name-used](reject-choose-name-used/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-no-bound](reject-choose-no-bound/) | [Choice](../../spec/logic.md#choice) |
| [reject-choose-overlap](reject-choose-overlap/) | [Choice](../../spec/logic.md#choice) |
| [reject-complex-space](reject-complex-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-complex-zero](reject-complex-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-compute-not-constant](reject-compute-not-constant/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-not-primitive](reject-compute-not-primitive/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-pkg-imports-hidden](reject-compute-pkg-imports-hidden/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-pkg-imports-unknown](reject-compute-pkg-imports-unknown/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-pkg-witness-empty](reject-compute-pkg-witness-empty/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-pkg-witness-hidden](reject-compute-pkg-witness-hidden/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-return-last](reject-compute-return-last/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-compute-wrong-value](reject-compute-wrong-value/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [reject-constrain-arity](reject-constrain-arity/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [reject-constrain-formula-name-keyword](reject-constrain-formula-name-keyword/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [reject-constrain-formula-name-used](reject-constrain-formula-name-used/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [reject-constrain-name-used](reject-constrain-name-used/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [reject-constrain-no-entry](reject-constrain-no-entry/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [reject-constrain-not-in-use](reject-constrain-not-in-use/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-count-does-not-prove-decrease](reject-count-does-not-prove-decrease/) | [The cited decrease must be included in the generated obligation.](../../spec/formats.md#count-sequences) |
| [reject-count-later-group-same-form-number](reject-count-later-group-same-form-number/) | [A failing continuation retains the number of its physical count form.](../../spec/formats.md#count-sequences) |
| [reject-count-missing-group-selector](reject-count-missing-group-selector/) | [Every count group has at least one selector.](../../spec/formats.md#count-sequences) |
| [reject-count-remaining-selector](reject-count-remaining-selector/) | [An unconsumed selector fails at the original count form.](../../spec/formats.md#count-sequences) |
| [reject-count-selector-crosses-fields](reject-count-selector-crosses-fields/) | [A selector in the library cannot discharge a book obligation.](../../spec/formats.md#7-the-order-of-checking) |
| [reject-count-termination-budget](reject-count-termination-budget/) | [A count entry bounds generated obligations even when its ground clauses fit by inclusion.](../../spec/formats.md#8-budgets) |
| [reject-count-unavailable-ground-citation](reject-count-unavailable-ground-citation/) | [A group cannot cite an unavailable ground clause.](../../spec/formats.md#count-sequences) |
| [reject-count-unused-ground-citation](reject-count-unused-ground-citation/) | [Every written ground index has to serve an obligation.](../../spec/formats.md#count-sequences) |
| [reject-cut-not-not](reject-cut-not-not/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [reject-cut-other-literal](reject-cut-other-literal/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [reject-data-deep-unclosed](reject-data-deep-unclosed/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-define-body-arity](reject-define-body-arity/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-call-before-entry](reject-define-call-before-entry/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-define-call-in-measure](reject-define-call-in-measure/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-define-equation-before-proof](reject-define-equation-before-proof/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-define-formal-keyword](reject-define-formal-keyword/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-formals-dotted](reject-define-formals-dotted/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-formals-duplicate](reject-define-formals-duplicate/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-mbe-call-entry](reject-define-mbe-call-entry/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-mutual-arity](reject-define-mutual-arity/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-name-used](reject-define-name-used/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-no-entry](reject-define-no-entry/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-define-quoted-call](reject-define-quoted-call/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-end-after-last-statement](reject-end-after-last-statement/) | [An end entry beyond the last statement fails at its proofs form.](../../spec/formats.md#7-the-order-of-checking) |
| [reject-end-at-local-definition](reject-end-at-local-definition/) | [An end entry read for a local definition identifies the pending main statement.](../../spec/formats.md#7-the-order-of-checking) |
| [reject-end-with-operand](reject-end-with-operand/) | [The end entry takes no operands.](../../spec/formats.md#entries) |
| [reject-entry-define-lemma-first](reject-entry-define-lemma-first/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-entry-define-no-measure](reject-entry-define-no-measure/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-entry-lemma-no-literal](reject-entry-lemma-no-literal/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-entry-lemma-not-term](reject-entry-lemma-not-term/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-entry-lemma-skip](reject-entry-lemma-skip/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-entry-lemma-wrong](reject-entry-lemma-wrong/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [reject-explicit-end](reject-explicit-end/) | [The end entry identifies the pending main statement.](../../spec/formats.md#7-the-order-of-checking) |
| [reject-explicit-failure](reject-explicit-failure/) | [The explicit failure entry identifies its proofs form.](../../spec/formats.md#entries) |
| [reject-fact-common-lisp-package](reject-fact-common-lisp-package/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-fact-number](reject-fact-number/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-fact-primitive](reject-fact-primitive/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-fact-unknown](reject-fact-unknown/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-fact-unknown-string](reject-fact-unknown-string/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-form-dot-at-top](reject-form-dot-at-top/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-form-open-string](reject-form-open-string/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-form-unclosed](reject-form-unclosed/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-form-word-missing](reject-form-word-missing/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-form-word-upper](reject-form-word-upper/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-fraction-common-factor](reject-fraction-common-factor/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-fraction-denominator-one](reject-fraction-denominator-one/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-fraction-negative-denominator](reject-fraction-negative-denominator/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-fraction-zero](reject-fraction-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-goal-reference-inside-quote](reject-goal-reference-inside-quote/) | [A term reference cannot enter quoted data.](../../spec/formats.md#term-references) |
| [reject-hidden-declared](reject-hidden-declared/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-hidden-empty](reject-hidden-empty/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-hidden-ground](reject-hidden-ground/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-hidden-lower-case](reject-hidden-lower-case/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-hidden-no-fact](reject-hidden-no-fact/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-hidden-order](reject-hidden-order/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-in-package-bad-at-end](reject-in-package-bad-at-end/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-hidden](reject-in-package-hidden/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-counted](reject-in-package-not-counted/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-inherited](reject-in-package-not-inherited/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-string](reject-in-package-not-string/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-unknown](reject-in-package-unknown/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-induct-clause](reject-induct-clause/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [reject-induct-measure](reject-induct-measure/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [reject-induct-premises-swapped](reject-induct-premises-swapped/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [reject-induct-substitution](reject-induct-substitution/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [reject-instantiate-not-term](reject-instantiate-not-term/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [reject-instantiate-not-variable](reject-instantiate-not-variable/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [reject-instantiate-shape](reject-instantiate-shape/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [reject-instantiate-twice](reject-instantiate-twice/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [reject-integer-leading-zero](reject-integer-leading-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-integer-minus-zero](reject-integer-minus-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-integer-plus](reject-integer-plus/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-layout-atom-at-top](reject-layout-atom-at-top/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-layout-no-separator](reject-layout-no-separator/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-layout-space-after-open](reject-layout-space-after-open/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-space-before-close](reject-layout-space-before-close/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-tab-in-comment](reject-layout-tab-in-comment/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-layout-tab-in-trailing-comment](reject-layout-tab-in-trailing-comment/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-layout-unfinished-at-end](reject-layout-unfinished-at-end/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-library-before-its-proofs](reject-library-before-its-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-library-proofs-before-book](reject-library-proofs-before-book/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-choose-without-obligations](reject-library-proofs-choose-without-obligations/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-common-lisp-choose](reject-library-proofs-common-lisp-choose/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-common-lisp-define](reject-library-proofs-common-lisp-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-end-after-auxiliary](reject-library-proofs-end-after-auxiliary/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-end-after-recursive-define](reject-library-proofs-end-after-recursive-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-end-between-proofs](reject-library-proofs-end-between-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-entry-for-plain](reject-library-proofs-entry-for-plain/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-matching-head-data](reject-library-proofs-matching-head-data/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-name-taken-in-book](reject-library-proofs-name-taken-in-book/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-no-statement](reject-library-proofs-no-statement/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-pending-fact](reject-library-proofs-pending-fact/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-pending-function](reject-library-proofs-pending-function/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-pending-name](reject-library-proofs-pending-name/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-skip-plain-define](reject-library-proofs-skip-plain-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-library-proofs-wrong-word](reject-library-proofs-wrong-word/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [reject-list-dotted-list](reject-list-dotted-list/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-list-dotted-nil](reject-list-dotted-nil/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-list-empty](reject-list-empty/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-list-leading-space](reject-list-leading-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-measure-count](reject-measure-count/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-for-theorem](reject-measure-for-theorem/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-free-variable](reject-measure-free-variable/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-missing](reject-measure-missing/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-not-term](reject-measure-not-term/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-too-few-proofs](reject-measure-too-few-proofs/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-measure-wrong-clause](reject-measure-wrong-clause/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-name-common-lisp-choose](reject-name-common-lisp-choose/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-common-lisp-constrain](reject-name-common-lisp-constrain/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-common-lisp-define](reject-name-common-lisp-define/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-common-lisp-library](reject-name-common-lisp-library/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-common-lisp-proofs](reject-name-common-lisp-proofs/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-define-entry-pending](reject-name-define-entry-pending/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-entry-then-statement](reject-name-entry-then-statement/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-formula-is-function](reject-name-formula-is-function/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-formulas-twice](reject-name-formulas-twice/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-ground-fact](reject-name-ground-fact/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-ground-function](reject-name-ground-function/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-ground-package-rule](reject-name-ground-package-rule/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-keyword](reject-name-keyword/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-keyword-theorem](reject-name-keyword-theorem/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-lemma-pending](reject-name-lemma-pending/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-lemma-used](reject-name-lemma-used/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-nil](reject-name-nil/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-package-rule-in-use](reject-name-package-rule-in-use/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-package-rule-taken](reject-name-package-rule-taken/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-primitive](reject-name-primitive/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-quote-constrain](reject-name-quote-constrain/) | [Terms](../../spec/language.md#5-terms) |
| [reject-name-quote-library](reject-name-quote-library/) | [Terms](../../spec/language.md#5-terms) |
| [reject-name-t](reject-name-t/) | [Declaration names](../../spec/language.md#names) |
| [reject-name-twice-in-define](reject-name-twice-in-define/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-name-used](reject-name-used/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-package-acl2-star](reject-package-acl2-star/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-declared](reject-package-declared/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-dotted](reject-package-dotted/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-empty-name](reject-package-empty-name/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-hidden-other](reject-package-hidden-other/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-lisp](reject-package-lisp/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-lower-case](reject-package-lower-case/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-not-symbol](reject-package-not-symbol/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-order](reject-package-order/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-order-prefix](reject-package-order-prefix/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-repeat-import](reject-package-repeat-import/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-same-name](reject-package-same-name/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-twice](reject-package-twice/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-package-witness](reject-package-witness/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-premise-not-integer](reject-premise-not-integer/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-premise-other-proof](reject-premise-other-proof/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-premise-self](reject-premise-self/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-premise-zero](reject-premise-zero/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-proof-hidden-symbol-package-name](reject-proof-hidden-symbol-package-name/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-proofs-end-after-define](reject-proofs-end-after-define/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-proofs-end-after-lemma](reject-proofs-end-after-lemma/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-proofs-end-early](reject-proofs-end-early/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-proofs-entry-for-plain](reject-proofs-entry-for-plain/) | [Proof entries](../../spec/formats.md#entries) |
| [reject-proofs-left-over](reject-proofs-left-over/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-proofs-only](reject-proofs-only/) | [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-proofs-two-entries](reject-proofs-two-entries/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-reference-to-nested-premise](reject-reference-to-nested-premise/) | [Nested premises add no relative references.](../../spec/formats.md#proofs-and-deductions) |
| [reject-repeat-ground-package](reject-repeat-ground-package/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [reject-repeat-other-content](reject-repeat-other-content/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [reject-repeat-proof-name](reject-repeat-proof-name/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [reject-reserve-call](reject-reserve-call/) | [Reserved names](../../spec/logic.md#reserved-names) |
| [reject-reserve-fact](reject-reserve-fact/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-rule-0-inconsistent-match](reject-rule-0-inconsistent-match/) | [A repeated variable in a match must select the same term.](../../spec/formats.md#proofs-and-deductions) |
| [reject-rule-0-missing-application-index](reject-rule-0-missing-application-index/) | [Rule 0 requires a mapping for a literal that is an application.](../../spec/formats.md#proofs-and-deductions) |
| [reject-rule-10-negative-second](reject-rule-10-negative-second/) | [Rule 10 requires the selected first premise literal to be a negation.](../../spec/formats.md#proofs-and-deductions) |
| [reject-rule-12-surplus-position](reject-rule-12-surplus-position/) | [A surplus positional operand fails even when it is zero.](../../spec/formats.md#proofs-and-deductions) |
| [reject-rule-12-unavailable-reference](reject-rule-12-unavailable-reference/) | [An unavailable positional reference fails rather than denoting a zero operand.](../../spec/formats.md#term-references) |
| [reject-rule-4-missing-second-index](reject-rule-4-missing-second-index/) | [An explicit cut supplies both indices.](../../spec/formats.md#proofs-and-deductions) |
| [reject-run-no-package](reject-run-no-package/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-shape-choose](reject-shape-choose/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-constrain-formula](reject-shape-constrain-formula/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-constrain-negative](reject-shape-constrain-negative/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-constrain-no-functions](reject-shape-constrain-no-functions/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-define-empty](reject-shape-define-empty/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-define-rulers](reject-shape-define-rulers/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-define-rulers-string](reject-shape-define-rulers-string/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-define-short](reject-shape-define-short/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-package](reject-shape-package/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-package-symbol](reject-shape-package-symbol/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-reserve](reject-shape-reserve/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-reserve-string](reject-shape-reserve-string/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-theorem](reject-shape-theorem/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-shape-theorem-extra](reject-shape-theorem-extra/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-string-hex-escape](reject-string-hex-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-string-needless-escape](reject-string-needless-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-substitute-argument-range](reject-substitute-argument-range/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-function-position](reject-substitute-function-position/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-into-constant](reject-substitute-into-constant/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-into-variable](reject-substitute-into-variable/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-lambda-zero](reject-substitute-lambda-zero/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-literal-range](reject-substitute-literal-range/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-literal-zero](reject-substitute-literal-zero/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-not-equal](reject-substitute-not-equal/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-substitute-not-left](reject-substitute-not-left/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [reject-subsume-missing](reject-subsume-missing/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [reject-symbol-acl2-nil-constant](reject-symbol-acl2-nil-constant/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-acl2-nil-function](reject-symbol-acl2-nil-function/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-acl2-nil-library](reject-symbol-acl2-nil-library/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-acl2-nil-proofs](reject-symbol-acl2-nil-proofs/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-acl2-nil-theorem](reject-symbol-acl2-nil-theorem/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-acl2-nil-variable](reject-symbol-acl2-nil-variable/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-bare-dots](reject-symbol-bare-dots/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-needless-bars](reject-symbol-bare-needless-bars/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-no-package](reject-symbol-bare-no-package/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-number-like](reject-symbol-bare-number-like/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-hidden-imports-nil](reject-symbol-hidden-imports-nil/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-hidden-package](reject-symbol-hidden-package/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-imported](reject-symbol-imported/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-imported-by-package](reject-symbol-imported-by-package/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-in-library](reject-symbol-in-library/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-in-proofs](reject-symbol-in-proofs/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-lower-bare](reject-symbol-lower-bare/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-lower-plain](reject-symbol-lower-plain/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-needless-bars](reject-symbol-needless-bars/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-no-package](reject-symbol-no-package/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-one-colon](reject-symbol-one-colon/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-own-import](reject-symbol-own-import/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-package-imports-nil](reject-symbol-package-imports-nil/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-symbol-package-later](reject-symbol-package-later/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [reject-term-ampersand](reject-term-ampersand/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-arity](reject-term-arity/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-common-lisp-not-imported](reject-term-common-lisp-not-imported/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-define-free](reject-term-define-free/) | [Admission](../../spec/logic.md#6-admitting-statements) |
| [reject-term-dotted-call](reject-term-dotted-call/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-keyword](reject-term-keyword/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-lambda-arity](reject-term-lambda-arity/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-lambda-duplicate](reject-term-lambda-duplicate/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-lambda-formal-t](reject-term-lambda-formal-t/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-lambda-free](reject-term-lambda-free/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-lambda-short](reject-term-lambda-short/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-number](reject-term-number/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-quote-arity](reject-term-quote-arity/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-quote-empty](reject-term-quote-empty/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-special](reject-term-special/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-star](reject-term-star/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-stars](reject-term-stars/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-string](reject-term-string/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-t](reject-term-t/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-theorem-as-function](reject-term-theorem-as-function/) | [Terms](../../spec/language.md#5-terms) |
| [reject-term-unknown-function](reject-term-unknown-function/) | [Terms](../../spec/language.md#5-terms) |
| [reject-theorem-cites-itself](reject-theorem-cites-itself/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [reject-theorem-not-term](reject-theorem-not-term/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Terms](../../spec/language.md#5-terms) |
| [reject-theorem-order](reject-theorem-order/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [reject-verify-termination-unknown](reject-verify-termination-unknown/) | [A reclassification names a definition recorded in the ground theory.](../../spec/formats.md#4-statements) |
| [reject-walk-default-ruler](reject-walk-default-ruler/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-walk-nested-obligation-order](reject-walk-nested-obligation-order/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-walk-nested-repeat](reject-walk-nested-repeat/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-arity](reject-witness-arity/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-count](reject-witness-count/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-itself](reject-witness-itself/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-not-function](reject-witness-not-function/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-proof-names-function](reject-witness-proof-names-function/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-witness-wrong-proof](reject-witness-wrong-proof/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [reject-word-attach](reject-word-attach/) | [Form heads](../../spec/formats.md#3-heads) |
| [reject-word-clause](reject-word-clause/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-word-head-in-proof](reject-word-head-in-proof/) | [Form heads](../../spec/formats.md#3-heads) |
| [reject-word-lemma-in-statements](reject-word-lemma-in-statements/) | [Form heads](../../spec/formats.md#3-heads) |
| [reject-word-primitive](reject-word-primitive/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-word-skip-in-library](reject-word-skip-in-library/) | [Form heads](../../spec/formats.md#3-heads) |
| [reject-word-specials](reject-word-specials/) | [Statement syntax](../../spec/formats.md#4-statements) |
| [reject-word-step-as-head](reject-word-step-as-head/) | [Form heads](../../spec/formats.md#3-heads) |
