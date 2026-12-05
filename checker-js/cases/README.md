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

For the JavaScript execution of this directory and the specification example,
run `sh checker-js/test.sh [ENGINE]`. It writes the comparison to
`build/checker-js/test/verdicts.tsv` unless `BOYMOO_SCRATCH` is set.

Each row links a case to the specification passages it exercises.

| Case | Specification |
| --- | --- |
| [accept-bars-escapes](accept-bars-escapes/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-character-all](accept-character-all/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-comment-after-form](accept-comment-after-form/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-at-end-no-feed](accept-comment-at-end-no-feed/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-char-in-bars](accept-comment-char-in-bars/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-char-in-string](accept-comment-char-in-string/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-inside-form](accept-comment-inside-form/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-comment-lines](accept-comment-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-in-package](accept-in-package/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-in-package-switch](accept-in-package-switch/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-in-package-trailing](accept-in-package-trailing/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-layout-blank-lines](accept-layout-blank-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-lines](accept-layout-lines/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-no-final-feed](accept-layout-no-final-feed/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-runs](accept-layout-runs/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-layout-two-on-a-line](accept-layout-two-on-a-line/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [accept-repeat-bare-and-qualified](accept-repeat-bare-and-qualified/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-repeat-other-layout](accept-repeat-other-layout/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [accept-string-escapes](accept-string-escapes/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [accept-string-raw-bytes](accept-string-raw-bytes/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [aids-word](aids-word/) | [Form heads](../../spec/formats.md#3-heads), [Input fields](../../spec/formats.md#5-the-four-inputs), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [all-counts](all-counts/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict), [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [arbitrary-names](arbitrary-names/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [ACL2 data](../../spec/language.md#1-data), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Declaration names](../../spec/language.md#names) |
| [axiom-bad-term](axiom-bad-term/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Terms](../../spec/language.md#5-terms) |
| [axiom-data](axiom-data/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Statement syntax](../../spec/formats.md#4-statements) |
| [bare-symbol-in-library](bare-symbol-in-library/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [bare-symbol-in-proofs](bare-symbol-in-proofs/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [beta-free-variable](beta-free-variable/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [beta-head-data](beta-head-data/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [beta-non-capture](beta-non-capture/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [beta-non-lambda](beta-non-lambda/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [beta-simultaneous](beta-simultaneous/) | [Rule 6](../../spec/formats.md#proofs-and-deductions), [Terms](../../spec/language.md#5-terms) |
| [body-recursive-arity](body-recursive-arity/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [body-unbound](body-unbound/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [book-lisp-choice](book-lisp-choice/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library), [Choice](../../spec/logic.md#choice) |
| [book-lisp-constrained](book-lisp-constrained/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library) |
| [book-lisp-function](book-lisp-function/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library) |
| [budget-proof-exact](budget-proof-exact/) | [Size budgets](../../spec/formats.md#8-budgets) |
| [budget-proof-one-over](budget-proof-one-over/) | [Size budgets](../../spec/formats.md#8-budgets) |
| [budget-proof-overflow](budget-proof-overflow/) | [Size budgets](../../spec/formats.md#8-budgets) |
| [budget-termination-cumulative](budget-termination-cumulative/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [budget-termination-dedup](budget-termination-dedup/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [budget-termination-overflow](budget-termination-overflow/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [budget-termination-skip](budget-termination-skip/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [budget-termination-unused-actual](budget-termination-unused-actual/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [by-empty-deduction-sequence](by-empty-deduction-sequence/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [by-missing-proof](by-missing-proof/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [by-surplus-theorem-proof](by-surplus-theorem-proof/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [by-wrong-clause](by-wrong-clause/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [byte-cr](byte-cr/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [byte-high](byte-high/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [byte-tab](byte-tab/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [byte-zero](byte-zero/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [call-arity](call-arity/) | [Terms](../../spec/language.md#5-terms) |
| [call-no-function](call-no-function/) | [Terms](../../spec/language.md#5-terms) |
| [call-nonsymbol](call-nonsymbol/) | [Terms](../../spec/language.md#5-terms) |
| [call-reserved-name](call-reserved-name/) | [Terms](../../spec/language.md#5-terms) |
| [character-long](character-long/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [choice-body-function](choice-body-function/) | [Choice](../../spec/logic.md#choice) |
| [choice-body-variable](choice-body-variable/) | [Choice](../../spec/logic.md#choice) |
| [choice-bound-duplicate](choice-bound-duplicate/) | [Choice](../../spec/logic.md#choice) |
| [choice-bound-free-overlap](choice-bound-free-overlap/) | [Choice](../../spec/logic.md#choice) |
| [choice-bound-illegal](choice-bound-illegal/) | [Choice](../../spec/logic.md#choice) |
| [choice-empty-bound](choice-empty-bound/) | [Choice](../../spec/logic.md#choice) |
| [choice-free-duplicate](choice-free-duplicate/) | [Choice](../../spec/logic.md#choice) |
| [choice-free2-arity](choice-free2-arity/) | [Choice](../../spec/logic.md#choice) |
| [choice-free2-duplicate](choice-free2-duplicate/) | [Choice](../../spec/logic.md#choice) |
| [choice-free2-overlap-bound](choice-free2-overlap-bound/) | [Choice](../../spec/logic.md#choice) |
| [choice-free2-overlap-free](choice-free2-overlap-free/) | [Choice](../../spec/logic.md#choice) |
| [choice-name-collision](choice-name-collision/) | [Choice](../../spec/logic.md#choice) |
| [choose-data](choose-data/) | [Statement syntax](../../spec/formats.md#4-statements), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [choose-entry-as-deduction](choose-entry-as-deduction/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-body-itself](choose-entry-body-itself/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-body-variable](choose-entry-body-variable/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-bound-duplicate](choose-entry-bound-duplicate/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-bound-free-overlap](choose-entry-bound-free-overlap/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-bound-illegal](choose-entry-bound-illegal/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-data](choose-entry-data/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-defun-sk](choose-entry-defun-sk/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-empty-bound](choose-entry-empty-bound/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-fact](choose-entry-fact/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-for-measure](choose-entry-for-measure/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-free-duplicate](choose-entry-free-duplicate/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-free2-arity](choose-entry-free2-arity/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-free2-duplicate](choose-entry-free2-duplicate/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-free2-overlap-bound](choose-entry-free2-overlap-bound/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-free2-overlap-free](choose-entry-free2-overlap-free/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-keyword-name](choose-entry-keyword-name/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-lisp-name](choose-entry-lisp-name/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-name-pending](choose-entry-name-pending/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-name-then-statement](choose-entry-name-then-statement/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-name-used](choose-entry-name-used/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-not-counted](choose-entry-not-counted/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-pending-function](choose-entry-pending-function/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-quote-name](choose-entry-quote-name/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-entry-trailing](choose-entry-trailing/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [choose-fact-wrong-axiom](choose-fact-wrong-axiom/) | [Choice](../../spec/logic.md#choice) |
| [choose-multiple](choose-multiple/) | [Choice](../../spec/logic.md#choice) |
| [choose-one](choose-one/) | [Choice](../../spec/logic.md#choice) |
| [choose-one-strengthened](choose-one-strengthened/) | [Choice](../../spec/logic.md#choice) |
| [choose-strengthened](choose-strengthened/) | [Choice](../../spec/logic.md#choice) |
| [comment-line](comment-line/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [complex-line-feed](complex-line-feed/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [complex-nonrational](complex-nonrational/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [complex-prefix](complex-prefix/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [complex-spacing](complex-spacing/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [complex-zero-imaginary](complex-zero-imaginary/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [compute-complex-big](compute-complex-big/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-defined-function](compute-defined-function/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-dotted-coerce](compute-dotted-coerce/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-head-data](compute-head-data/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-hidden-imports](compute-hidden-imports/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-hidden-witness](compute-hidden-witness/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-just-constant](compute-just-constant/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-lambda](compute-lambda/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-nonconstant](compute-nonconstant/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-unknown-imports](compute-unknown-imports/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-unknown-witness](compute-unknown-witness/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [compute-wrong-arity](compute-wrong-arity/) | [Rule 7](../../spec/formats.md#proofs-and-deductions), [Computing](../../spec/language.md#4-computing) |
| [constrain-arity-fraction](constrain-arity-fraction/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [constrain-arity-negative](constrain-arity-negative/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [constrain-call-arity](constrain-call-arity/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [constrain-data](constrain-data/) | [Statement syntax](../../spec/formats.md#4-statements), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [constrain-empty-functions](constrain-empty-functions/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [constrain-function-duplicate](constrain-function-duplicate/) | [Constraints and witness obligations](../../spec/logic.md#constraints) |
| [constraint-bad-formula](constraint-bad-formula/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [constraint-missing-entry](constraint-missing-entry/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [constraint-name-collision](constraint-name-collision/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [constraint-name-duplicate](constraint-name-duplicate/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [cut-empty-premise](cut-empty-premise/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [cut-head-data](cut-head-data/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [cut-mismatch](cut-mismatch/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [cut-order](cut-order/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [cut-rest-order](cut-rest-order/) | [Rule 4](../../spec/formats.md#proofs-and-deductions) |
| [define-duplicate-formals](define-duplicate-formals/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-duplicate-name](define-duplicate-name/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-formals-atom](define-formals-atom/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-malformed-clique](define-malformed-clique/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-no-definitions](define-no-definitions/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-rulers-atom](define-rulers-atom/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [define-rulers-item](define-rulers-item/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [dot-alone-in-list](dot-alone-in-list/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [dotted-cons](dotted-cons/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [dotted-extra](dotted-extra/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [dotted-nil](dotted-nil/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [double-space](double-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [empty](empty/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [empty-list-syntax](empty-list-syntax/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [empty-word](empty-word/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [eof-after-local](eof-after-local/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [eof-local-define](eof-local-define/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [escape-invalid](escape-invalid/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [extra-parenthesis](extra-parenthesis/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [fact-missing](fact-missing/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [fact-name-data](fact-name-data/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [fact-pending-theorem](fact-pending-theorem/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [fact-reserve](fact-reserve/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [fact-unknown-string](fact-unknown-string/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [fraction-leading-zero](fraction-leading-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [fraction-negative-denominator](fraction-negative-denominator/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [fraction-reducible](fraction-reducible/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [fraction-unit-denominator](fraction-unit-denominator/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [fraction-zero-denominator](fraction-zero-denominator/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [fraction-zero-numerator](fraction-zero-numerator/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [function-name-keyword](function-name-keyword/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [ground-common-lisp-imports](ground-common-lisp-imports/) | [Ground theory](../../spec/logic.md#3-the-ground-theory), [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite) |
| [ground-common-lisp-name](ground-common-lisp-name/) | [Ground theory](../../spec/logic.md#3-the-ground-theory), [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite) |
| [ground-import-order](ground-import-order/) | [Ground theory](../../spec/logic.md#3-the-ground-theory), [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite) |
| [ground-package-fact](ground-package-fact/) | [Ground theory](../../spec/logic.md#3-the-ground-theory), [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite) |
| [ground-word](ground-word/) | [Form heads](../../spec/formats.md#3-heads), [Input fields](../../spec/formats.md#5-the-four-inputs), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [hidden-empty-name](hidden-empty-name/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [hidden-no-fact](hidden-no-fact/) | [Available facts](../../spec/logic.md#4-the-facts-a-proof-may-cite), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [hidden-redeclare](hidden-redeclare/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [hidden-then-rule-name](hidden-then-rule-name/) | [Hidden package declarations](../../spec/logic.md#hidden-package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [hidden-to-open](hidden-to-open/) | [Package declarations](../../spec/logic.md#package-declarations), [Primitive functions](../../spec/language.md#3-the-primitive-functions), [Computing](../../spec/language.md#4-computing), [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [import-before-package](import-before-package/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Package declarations](../../spec/logic.md#package-declarations) |
| [induct-bad-measure](induct-bad-measure/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-bad-phi](induct-bad-phi/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-bad-substitutions](induct-bad-substitutions/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-first-premise](induct-first-premise/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-head-data](induct-head-data/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-measure-mismatch](induct-measure-mismatch/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-second-instance](induct-second-instance/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-substitution-duplicate](induct-substitution-duplicate/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-with-substitution](induct-with-substitution/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [induct-without-substitution](induct-without-substitution/) | [Rule 8](../../spec/formats.md#proofs-and-deductions), [Induction prerequisites](../../spec/logic.md#conclusions) |
| [input-all-accepted](input-all-accepted/) | [Verdicts](../../spec/formats.md#9-the-verdict) |
| [input-word-library](input-word-library/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [input-word-library-proofs](input-word-library-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [input-word-proofs](input-word-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [input-word-statements](input-word-statements/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [instantiate-bad-term](instantiate-bad-term/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [instantiate-key-repeat](instantiate-key-repeat/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [instantiate-key-variable](instantiate-key-variable/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [instantiate-pair-length](instantiate-pair-length/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [instantiate-simultaneous](instantiate-simultaneous/) | [Rule 2](../../spec/formats.md#proofs-and-deductions) |
| [integer-dot](integer-dot/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [integer-leading-zero](integer-leading-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [integer-negative-zero](integer-negative-zero/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [integer-plus](integer-plus/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [lambda-arity](lambda-arity/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-bad-actual](lambda-bad-actual/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-formal-illegal](lambda-formal-illegal/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-formals-duplicate](lambda-formals-duplicate/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-formals-improper](lambda-formals-improper/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-ignores-outer-scope](lambda-ignores-outer-scope/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-operator](lambda-operator/) | [Terms](../../spec/language.md#5-terms) |
| [lambda-unclosed](lambda-unclosed/) | [Terms](../../spec/language.md#5-terms) |
| [layout-form-number](layout-form-number/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [leading-space](leading-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [lemma-bad-term](lemma-bad-term/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [lemma-empty](lemma-empty/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [lemma-name-string](lemma-name-string/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [lemma-name-used](lemma-name-used/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [lemma-no-skip](lemma-no-skip/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [lemma-not-yet-fact](lemma-not-yet-fact/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [library-first](library-first/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-lisp-function](library-lisp-function/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library) |
| [library-lisp-recursive-given](library-lisp-recursive-given/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-before-statements](library-proofs-before-statements/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-define-skip](library-proofs-define-skip/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-defun-sk](library-proofs-defun-sk/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-end-after-define](library-proofs-end-after-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-end-after-head](library-proofs-end-after-head/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-end-after-lemma](library-proofs-end-after-lemma/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-end-between-proofs](library-proofs-end-between-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-end-between-statements](library-proofs-end-between-statements/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-entries-only](library-proofs-entries-only/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-for-plain](library-proofs-for-plain/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-in-proofs](library-proofs-in-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-lemma-after-given](library-proofs-lemma-after-given/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-lisp-choose-entry](library-proofs-lisp-choose-entry/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-lisp-define-entry](library-proofs-lisp-define-entry/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-lisp-recursive](library-proofs-lisp-recursive/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-measure-in-proofs](library-proofs-measure-in-proofs/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-name-then-statement](library-proofs-name-then-statement/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-no-statement](library-proofs-no-statement/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-only-comments](library-proofs-only-comments/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-partial](library-proofs-partial/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-skip-counts](library-proofs-skip-counts/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-skip-entry](library-proofs-skip-entry/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-skip-entry-define](library-proofs-skip-entry-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-skip-entry-later](library-proofs-skip-entry-later/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-skip-entry-then-library](library-proofs-skip-entry-then-library/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-skip-plain-define](library-proofs-skip-plain-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-symbol-later](library-proofs-symbol-later/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [library-proofs-theorem-for-define](library-proofs-theorem-for-define/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-trailing-tab](library-proofs-trailing-tab/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-without-library](library-proofs-without-library/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [library-proofs-wrong-kind](library-proofs-wrong-kind/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Library admission](../../spec/logic.md#7-the-library) |
| [local-measure-must-follow](local-measure-must-follow/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking), [Admission](../../spec/logic.md#6-admitting-statements), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [mbe-checks-executable-term](mbe-checks-executable-term/) | [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [mbe-executable-only](mbe-executable-only/) | [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [mbe-logical-recursion](mbe-logical-recursion/) | [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [measure-bad-term](measure-bad-term/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-call-extends](measure-call-extends/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-call-records](measure-call-records/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-count](measure-count/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-dedup](measure-dedup/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [measure-functions-in-use](measure-functions-in-use/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-if-extends-test](measure-if-extends-test/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-if-records-test](measure-if-records-test/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-lambda-extends](measure-lambda-extends/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-lambda-records](measure-lambda-records/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-lambda-whole-recorded](measure-lambda-whole-recorded/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-local-definition](measure-local-definition/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-mbe-record](measure-mbe-record/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-mbe-walk](measure-mbe-walk/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-mutual-order](measure-mutual-order/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-no-equation](measure-no-equation/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-nonextender-ruler](measure-nonextender-ruler/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-ordinal-dedup](measure-ordinal-dedup/) | [Size budgets](../../spec/formats.md#8-budgets), [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [measure-out-of-scope](measure-out-of-scope/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-recursive-function](measure-recursive-function/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-ruler-order](measure-ruler-order/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-then-else](measure-then-else/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-wrong-decrease](measure-wrong-decrease/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-wrong-ordinal](measure-wrong-ordinal/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [measure-wrong-ruler](measure-wrong-ruler/) | [Definitions and termination obligations](../../spec/logic.md#definitions), [Proof entries](../../spec/formats.md#entries) |
| [missing-car](missing-car/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [missing-entry](missing-entry/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [name-ground-fact](name-ground-fact/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [name-ground-function](name-ground-function/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [name-keyword](name-keyword/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [name-nil](name-nil/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [name-nonsymbol](name-nonsymbol/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements), [Reserved names](../../spec/logic.md#reserved-names) |
| [name-reserved](name-reserved/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements), [Reserved names](../../spec/logic.md#reserved-names) |
| [name-shared](name-shared/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements), [Reserved names](../../spec/logic.md#reserved-names) |
| [name-t](name-t/) | [Declaration names](../../spec/language.md#names), [Admission](../../spec/logic.md#6-admitting-statements) |
| [no-entry-for-nonrecursive](no-entry-for-nonrecursive/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Admission](../../spec/logic.md#6-admitting-statements) |
| [no-entry-for-unconstrained](no-entry-for-unconstrained/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Admission](../../spec/logic.md#6-admitting-statements) |
| [package-barred-plain](package-barred-plain/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [package-code-order](package-code-order/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Package declarations](../../spec/logic.md#package-declarations), [ACL2 data](../../spec/language.md#1-data), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Declaration names](../../spec/language.md#names) |
| [package-data](package-data/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-empty-name](package-empty-name/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-import-duplicate](package-import-duplicate/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-import-improper](package-import-improper/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-import-nonsymbol](package-import-nonsymbol/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-import-order](package-import-order/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-import-witness](package-import-witness/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-lisp](package-lisp/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-lowercase](package-lowercase/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-nonstring](package-nonstring/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-prefix](package-prefix/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-redeclare](package-redeclare/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-rule-name](package-rule-name/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [package-unhide-different](package-unhide-different/) | [Package declarations](../../spec/logic.md#package-declarations), [Statement syntax](../../spec/formats.md#4-statements) |
| [prelude-clashes-with-pending](prelude-clashes-with-pending/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [prelude-forward-reference](prelude-forward-reference/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [prelude-pending-function](prelude-pending-function/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [premise-crosses-proof](premise-crosses-proof/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [premise-current](premise-current/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [premise-fraction](premise-fraction/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [premise-future](premise-future/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [premise-huge](premise-huge/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [premise-zero](premise-zero/) | [Deductions](../../spec/formats.md#proofs-and-deductions) |
| [program-word](program-word/) | [Form heads](../../spec/formats.md#3-heads), [Input fields](../../spec/formats.md#5-the-four-inputs), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [proof-before-next-statement](proof-before-next-statement/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [proof-choose](proof-choose/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [proof-hidden-symbol-package-name](proof-hidden-symbol-package-name/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [proof-lisp-function](proof-lisp-function/) | [Declaration names](../../spec/language.md#names), [Library admission](../../spec/logic.md#7-the-library) |
| [proof-local-entries](proof-local-entries/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [proof-local-skip](proof-local-skip/) | [Proof entries](../../spec/formats.md#entries), [Local entries](../../spec/logic.md#entries-of-the-proofs) |
| [proof-unwritten-symbol](proof-unwritten-symbol/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [proofs-trailing-comment](proofs-trailing-comment/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [quote-function](quote-function/) | [Terms](../../spec/language.md#5-terms), [Declaration names](../../spec/language.md#names) |
| [quote-variable](quote-variable/) | [Terms](../../spec/language.md#5-terms) |
| [quoted-call](quoted-call/) | [Proof entries](../../spec/formats.md#entries), [Admission](../../spec/logic.md#6-admitting-statements) |
| [reader-abbreviation](reader-abbreviation/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [recursive-missing-entry](recursive-missing-entry/) | [Definitions and termination obligations](../../spec/logic.md#definitions) |
| [reject-bars-needless-escape](reject-bars-needless-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-character-hex](reject-character-hex/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-character-name](reject-character-name/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-bad-at-end](reject-in-package-bad-at-end/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-hidden](reject-in-package-hidden/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-counted](reject-in-package-not-counted/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-inherited](reject-in-package-not-inherited/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-not-string](reject-in-package-not-string/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-in-package-unknown](reject-in-package-unknown/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-layout-atom-at-top](reject-layout-atom-at-top/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-layout-no-separator](reject-layout-no-separator/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-layout-space-after-open](reject-layout-space-after-open/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-space-before-close](reject-layout-space-before-close/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-tab-in-comment](reject-layout-tab-in-comment/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-tab-in-trailing-comment](reject-layout-tab-in-trailing-comment/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [reject-layout-unfinished-at-end](reject-layout-unfinished-at-end/) | [Text and forms](../../spec/formats.md#1-texts-and-forms), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [reject-string-hex-escape](reject-string-hex-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-string-needless-escape](reject-string-needless-escape/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-dots](reject-symbol-bare-dots/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-needless-bars](reject-symbol-bare-needless-bars/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-no-package](reject-symbol-bare-no-package/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-bare-number-like](reject-symbol-bare-number-like/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [reject-symbol-lower-bare](reject-symbol-lower-bare/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [repeat-library-statement-layout](repeat-library-statement-layout/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [repeat-no-extra-entry](repeat-no-extra-entry/) | [Repeated events](../../spec/logic.md#a-statement-that-repeats-an-earlier-one) |
| [reserve-data](reserve-data/) | [Statement syntax](../../spec/formats.md#4-statements), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [skip-head-data](skip-head-data/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [space-before-close](space-before-close/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [statement-before-proof](statement-before-proof/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Verdicts](../../spec/formats.md#9-the-verdict) |
| [statement-hidden-intern-literal](statement-hidden-intern-literal/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages) |
| [step-head-word](step-head-word/) | [Form heads](../../spec/formats.md#3-heads), [Input fields](../../spec/formats.md#5-the-four-inputs), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [string-unclosed](string-unclosed/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [substitute-argument-range](substitute-argument-range/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-argument-zero](substitute-argument-zero/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-first-equality](substitute-first-equality/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-head-data](substitute-head-data/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-into-constant](substitute-into-constant/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-into-lambda-body](substitute-into-lambda-body/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-into-variable](substitute-into-variable/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-lambda-actual](substitute-lambda-actual/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-literal-range](substitute-literal-range/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-literal-zero](substitute-literal-zero/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [substitute-target-mismatch](substitute-target-mismatch/) | [Rule 5](../../spec/formats.md#proofs-and-deductions) |
| [subsume-empty-invalid](subsume-empty-invalid/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [subsume-head-data](subsume-head-data/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [subsume-invalid-term](subsume-invalid-term/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [subsume-literal-missing](subsume-literal-missing/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [subsume-reorder-repeat](subsume-reorder-repeat/) | [Rule 3](../../spec/formats.md#proofs-and-deductions) |
| [symbol-barred-plain](symbol-barred-plain/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [symbol-import-alias](symbol-import-alias/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [symbol-in-quoted-tail](symbol-in-quoted-tail/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [symbol-lowercase-plain](symbol-lowercase-plain/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [symbol-no-part](symbol-no-part/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [symbol-prototype-package](symbol-prototype-package/) | [ACL2 data](../../spec/language.md#1-data), [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Declaration names](../../spec/language.md#names) |
| [symbol-undeclared-package](symbol-undeclared-package/) | [Symbol identity and visibility](../../spec/language.md#2-symbols-and-packages), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
| [symbol-unqualified](symbol-unqualified/) | [Datum syntax](../../spec/formats.md#2-the-text-of-a-datum) |
| [term-bare-nil](term-bare-nil/) | [Terms](../../spec/language.md#5-terms) |
| [term-bare-number](term-bare-number/) | [Terms](../../spec/language.md#5-terms) |
| [term-bare-t](term-bare-t/) | [Terms](../../spec/language.md#5-terms) |
| [term-dotted](term-dotted/) | [Terms](../../spec/language.md#5-terms) |
| [term-keyword](term-keyword/) | [Terms](../../spec/language.md#5-terms) |
| [term-quote-arity](term-quote-arity/) | [Terms](../../spec/language.md#5-terms) |
| [term-quote-dotted](term-quote-dotted/) | [Terms](../../spec/language.md#5-terms) |
| [theorem-bad-term](theorem-bad-term/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Terms](../../spec/language.md#5-terms) |
| [theorem-data](theorem-data/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Statement syntax](../../spec/formats.md#4-statements) |
| [theorem-name-used](theorem-name-used/) | [Theorems and axioms](../../spec/logic.md#theorems-and-axioms), [Statement syntax](../../spec/formats.md#4-statements) |
| [trailing-after-by](trailing-after-by/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Admission](../../spec/logic.md#6-admitting-statements) |
| [trailing-head](trailing-head/) | [Checking order](../../spec/formats.md#7-the-order-of-checking), [Admission](../../spec/logic.md#6-admitting-statements) |
| [trailing-space](trailing-space/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [uppercase-word](uppercase-word/) | [Text and forms](../../spec/formats.md#1-texts-and-forms) |
| [variable-ampersand](variable-ampersand/) | [Terms](../../spec/language.md#5-terms) |
| [variable-lisp-not-imported](variable-lisp-not-imported/) | [Terms](../../spec/language.md#5-terms) |
| [variable-lisp-special](variable-lisp-special/) | [Terms](../../spec/language.md#5-terms) |
| [variable-one-star](variable-one-star/) | [Terms](../../spec/language.md#5-terms) |
| [variable-surrounded-stars](variable-surrounded-stars/) | [Terms](../../spec/language.md#5-terms) |
| [witness-arity](witness-arity/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-count](witness-count/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-formula-order](witness-formula-order/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-formula-order-valid](witness-formula-order-valid/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-in-lambda](witness-in-lambda/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-large-arity](witness-large-arity/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-large-arity-mismatch](witness-large-arity-mismatch/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-local](witness-local/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-non-symbol](witness-non-symbol/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-pending-clause](witness-pending-clause/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-self](witness-self/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-unknown](witness-unknown/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [witness-wrong-clause](witness-wrong-clause/) | [Constraints and witness obligations](../../spec/logic.md#constraints), [Proof entries](../../spec/formats.md#entries) |
| [wrong-entry-kind](wrong-entry-kind/) | [Proof entries](../../spec/formats.md#entries), [Checking order](../../spec/formats.md#7-the-order-of-checking) |
