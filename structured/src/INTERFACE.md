# The compiler's interfaces

This document fixes the data that pass between the parts of the
structured proof compiler and the functions of its back end: the kernel
interface (`kernel.lisp`), the builders (`builders.lisp`), the bridges
(`bridges.lisp`), induction (`induct.lisp`) and the emitter
(`emit.lisp`). It also fixes the input frame of the compiled program and
the form of its output, which `structured/compile.sh` relies on. The
language itself is specified in `structured/SPEC.md`.

All sources are ACL2 Light in package `BOYMOO-STRUCTURED`, in `(program)`
mode, built by `sh structured/build.sh` in the order of
`structured/src/ORDER`. The checker's functions are called qualified, as
`boymoo-checker::apply-rule`; nothing is imported from `BOYMOO-CHECKER`.
Symbols whose home package is `ACL2` are written with `ACL2::` in the
sources. Function names carry the prefix of their file: `k-` for
`kernel.lisp`, `b-` for `builders.lisp`, `bridge-`, `induct-` and
`emit-`.

## 1. Data

### 1.1 Symbols

A symbol of the inputs is the checker's *input symbol* (`checker/src/reader.core`,
"Input symbols"): a host symbol in its home package for the packages
compiled into the checker (`ACL2`, `COMMON-LISP`, `KEYWORD` and the two
channel packages), otherwise a symbol of `BOYMOO-CHECKER` whose name
encodes the package and the name. Make and inspect symbols only with
`k-intern`, `k-symbol-name` and `k-symbol-package`. Two input symbols are
the same symbol exactly when they are `equal`.

### 1.2 Terms, literals and clauses

A **term** is a term of `spec/language.md`, section 5, as the checker
holds it: a variable (an input symbol), a quoted constant
`(QUOTE DATUM)` with `COMMON-LISP::QUOTE`, a call `(F A1 ... An)` with `F`
an input symbol, or a lambda application `((LAMBDA FORMALS BODY) A1 ...
An)`. Terms are translated: no macro remains, numbers and strings are
quoted. A **literal** is a term. A **clause** is a true list of literals,
read as their disjunction. A **path** is a list `(L J1 ... Jn)`: literal
`L` of a clause, then argument positions, as in `spec/formats.md`,
section 6. An **argument path** is the list `(J1 ... Jn)` within one term.

A **binding list** is an association list `((VARIABLE . TERM) ...)`, the
checker's form; matching failure is the keyword `:NO-MATCH`.

### 1.3 Conclusions

A **conclusion** is the pair `(CLAUSE . DISTINCT)` that
`boymoo-checker::apply-rule` returns and takes for its premises:
`DISTINCT` is true when the checker knows the clause has no repeated
literal. A fact looked up by name is the conclusion `(CLAUSE)`.

### 1.4 Proofs

A **proof** is the record `(CONCLUSION . DEDUCTION)`: a kernel deduction
together with the conclusion the checker computes for it. The builders
make every proof; no other code makes or takes one apart, except through
these accessors:

| Function | Result |
|---|---|
| `(pf-clause PF)` | the clause of `PF` |
| `(pf-conclusion PF)` | the conclusion `(CLAUSE . DISTINCT)` of `PF` |
| `(pf-p X)` | whether `X` is a proof (not a failure) |
| `(pf-fail-p X)` | whether `X` is a failure |

`DEDUCTION` is one of

- `(:cite NAME)`: the fact named by the symbol or string `NAME`;
- `(:ground K)`: the `K`-th ground clause, written `-K`;
- `(:shared ID PF)`: `PF`, marked as a candidate outer deduction with the
  identifier `ID`, any datum compared by `equal`, which must name the same
  proof wherever it occurs within one proof: for example `(:step 3)` for
  a step and `(:open F)` for a definition opened once and reused (section
  4.3); identifiers headed by `:spine` are the emitter's own;
- `(:rule TAG PREMISES OPERANDS)`: rule `TAG` of `spec/formats.md`,
  section 6, with `PREMISES` a list of proofs and `OPERANDS` the
  resolved operands as `boymoo-checker::apply-rule` takes them: no term
  references and no symbol aliases.

A **failure** is `(:fail MESSAGE . DATA)`, with `MESSAGE` a string and
`DATA` a list of terms or clauses that explain it. Every builder returns
a proof or a failure, and returns the first failure among its proof
arguments unchanged, so that builders compose without tests in between.

### 1.5 The world

The **world** is the checker's world (`checker/src/reader.core`, "World
and name table"): packages, names, facts, definitions, counts and ground
data. It is opaque outside `kernel.lisp`. It changes only through the
`k-` admission functions (section 2.2), in the order in which the
compiler's output admits statements and local entries, so that a name
is available to a proof exactly when it will be available to the
checker.

## 2. `kernel.lisp`: the interface to the checker

### 2.1 Symbols and terms

| Function | Result and meaning |
|---|---|
| `(k-intern NAME PACKAGE WORLD)` | the input symbol of the strings `NAME` in `PACKAGE`, imports resolved as the checker's reader resolves them |
| `(k-symbol-name S)`, `(k-symbol-package S)` | the name and the home package of an input symbol, as strings |
| `(k-quote X)`, `(k-not X)`, `(k-equal A B)`, `(k-if A B C)`, `(k-implies A B)` | the terms `(QUOTE X)`, `(NOT X)`, `(EQUAL A B)`, `(IF A B C)`, `(IMPLIES A B)` with the checker's symbols |
| `(k-negate L)` | `X` when `L` is `(NOT X)`, otherwise `(NOT L)` |
| `(k-conjuncts F)` | the conjuncts of `F`: those of `A` and of `B` for `(IF A B 'NIL)`, otherwise `(F)` |
| `(k-clause-form F)` | the clause form of a formula (`structured/SPEC.md`): for `(IMPLIES A C)` the clause form of `C` followed by the negations of the conjuncts of `A`; the clause form of `X` for `(NOT (NOT X))`; otherwise `(F)` |
| `(k-match PATTERN TARGET BINDINGS)` | the checker's one-way `MATCH-TERM`: the extended binding list or `:NO-MATCH` |
| `(k-subst TERM BINDINGS)`, `(k-subst-clause CLAUSE BINDINGS)` | simultaneous substitution, as the checker does it |
| `(k-subterm TERM APATH)` | the subterm of `TERM` at the argument path, or `NIL` if there is none |
| `(k-replace TERM APATH NEW)` | `TERM` with the subterm at the argument path replaced by `NEW` |
| `(k-at CLAUSE PATH)` | the term at a path of a clause, or `NIL` |
| `(k-differences T U)` | the argument paths of the maximal places where `T` and `U` differ, left to right: `NIL` when equal, `(NIL)` when they differ at the top (different function or arity, or not both calls) |
| `(k-common-path T U)` | the deepest argument path that contains every difference of `T` and `U`: the place of a rewrite between two stated terms |
| `(k-position L CLAUSE)` | the one-based position of the literal `L` in `CLAUSE` by `equal`, or `NIL` |
| `(k-included-p C D)` | the checker's inclusion test: every literal of `C` other than `'NIL` is in `D` |
| `(k-variables TERM)`, `(k-clause-variables CLAUSE)` | the variables in first-occurrence order, as rule 12 numbers them |
| `(k-occurs-p S TERM)` | whether `S` is a subterm of `TERM` outside quotations |

### 2.2 The world and the inputs

A **field** is the checker's `(TEXT START . END)`. A **cursor** over a
statements text is `(FIELD POSITION . CURRENT)`, `CURRENT` the current
package as the checker keeps it.

| Function | Result and meaning |
|---|---|
| `(k-field TEXT)` | the field of the whole string `TEXT` |
| `(k-field-text FIELD)` | the bytes of `FIELD` as a string |
| `(k-frame-fields TEXT COUNT)` | the `COUNT` fields of the frame `TEXT` (`compiler/frame.sh`), or `NIL` |
| `(k-options FIELD)` | the words of the options field, as strings |
| `(k-ground-world GROUND)` | the world after the ground theory field, or `NIL` |
| `(k-check-pair WORLD STATEMENTS PROOFS ORIGIN)` | the world after the checker has checked the statements field with the kernel proofs field from `ORIGIN` (`:LIBRARY`, `:INITIAL-LIBRARY` or `:STATEMENTS`), or the checker's verdict string when it rejects them |
| `(k-input-world AUDIT GROUND LIBRARY LIBRARY-PROOFS PRELUDE PRELUDE-PROOFS)` | the world in which the book's proofs are compiled (section 5.1), all fields, or a string naming the rejected input and the checker's verdict |
| `(k-cursor FIELD)` | a cursor at the start of a statements field |
| `(k-next CURSOR WORLD)` | `(:event EVENT NUMBER CURSOR2)` for the next statement, `NUMBER` its form number from 1; `(:end)` at the end; `(:error NUMBER)` for an unreadable form |
| `(k-prepare EVENT WORLD)` | `(WORLD2 . PENDING)` as the checker's `PREPARE-STATEMENT` gives it: `PENDING` is `NIL` when the statement has no obligation (it is then already admitted in `WORLD2`); `NIL` when the checker rejects the statement |
| `(k-pending-kind PENDING)` | `:theorem`, `:define` or `:constrain` |
| `(k-pending-name PENDING)` | the statement's primary name |
| `(k-theorem-formula PENDING)` | the formula of a pending theorem; its goal is the clause `(FORMULA)` |
| `(k-pending-definitions PENDING)` | the definitions `((F FORMALS BODY) ...)` of a pending `define` |
| `(k-obligations PENDING INPUTS WORLD)` | `(PROOF-WORLD . GOALS)` as the checker's `PREPARE-OBLIGATIONS` gives it, for the measures or witnesses `INPUTS`; `NIL` when they are invalid |
| `(k-finish PENDING WORLD)` | the world after the pending statement is proved |
| `(k-skip PENDING WORLD)` | the world after the pending statement is skipped |
| `(k-admit-lemma NAME CLAUSE WORLD)` | the world with the lemma `NAME` of `CLAUSE` admitted, or `NIL` when the name is not new or the clause is not a list of terms |
| `(k-admit-local EVENT WORLD)` | `(WORLD2 . PENDING)` for a local `(define ...)` or `(choose ...)` entry, as for `k-prepare` |

### 2.3 Facts and functions

| Function | Result and meaning |
|---|---|
| `(k-fact NAME WORLD)` | the conclusion `(CLAUSE)` of the fact named by the symbol or string `NAME`, or `NIL` |
| `(k-ground-index NAME WORLD)` | `K` when the fact `NAME` is the `K`-th ground clause, else `NIL` |
| `(k-ground-clause K WORLD)` | the conclusion of the `K`-th ground clause, or `NIL` |
| `(k-definition F WORLD)` | `(FORMALS BODY)` of the defined function `F`, from its equation, or `NIL` |
| `(k-arity F WORLD)` | the arity of the function `F`, or `NIL` |
| `(k-primitive-p F WORLD)` | whether `F` is a primitive that rule 7 computes |
| `(k-term-p TERM WORLD)` | whether `TERM` is a term in `WORLD` |
| `(k-variable-p X WORLD)` | whether `X` is a legal variable |
| `(k-require-prelude WORLD)` | `NIL` when the prelude facts of section 3.3 are all available, otherwise the list of the missing names |
| `(k-package-p NAME WORLD)` | whether `WORLD` declares the package named by the string `NAME` |

## 3. `builders.lisp`: one builder per kernel construction

Every other part of the compiler makes deductions only through these
functions. Each computes its conclusion with
`boymoo-checker::apply-rule` on the conclusions of its premises, so the
compiler never models a rule itself. Each returns a proof or a failure
(section 1.4). `WORLD` is the current world.

### 3.1 The rules

| Builder | Kernel | Meaning |
|---|---|---|
| `(b-cite NAME WORLD)` | `NAME` or `-K` | the fact `NAME` (symbol or string); a ground fact is written by its index |
| `(b-ground K WORLD)` | `-K` | the `K`-th ground clause |
| `(b-share ID PF)` | none | `PF`, marked as the candidate outer deduction `ID` (section 4.3) |
| `(b-refl TERM WORLD)` | `(1 TERM)` | `((EQUAL TERM TERM))` |
| `(b-instance PF BINDINGS WORLD)` | `(2 ...)` or `(12 ...)` | `PF` instantiated by the binding list; the emitter writes rule 12 when shorter and drops an instantiation that the next rule's own match makes; `PF` itself for an empty list |
| `(b-weaken PF LITERALS WORLD)` | `(3 PF L...)` | the written clause, which must include `PF`'s |
| `(b-close PF POSITIONS GOAL WORLD)` | `(0 PF I...)` | the goal clause, by matching `PF`'s literals to the goal literals at `POSITIONS` |
| `(b-cut P I Q J WORLD)` | `(4 P Q I J)` or `(10 P Q I J)` | the cut of literal `I` of `P` against literal `J` of `Q`; rule 4 when literal `J` of `Q` is `(NOT B)` and literal `I` of `P` matches `B`, otherwise rule 10 |
| `(b-resolve P LP Q LQ WORLD)` | as `b-cut` | the cut of the literal `LP` of `P` against the literal `LQ` of `Q`, positions found by `equal` |
| `(b-rewrite EQ I SUBJECT PATH REVERSE WORLD)` | `(5 EQ SUBJECT PATH I)` or `(9 ...)` | rewrite the term at `PATH` of `SUBJECT` with equality literal `I` of `EQ`, left to right, or right to left when `REVERSE` |
| `(b-beta TERM WORLD)` | `(6 TERM)` | `((EQUAL TERM BETA-REDUCT))` |
| `(b-compute TERM WORLD)` | `(7 TERM)` | `((EQUAL TERM 'VALUE))` for a primitive call on constants |
| `(b-induct P Q PHI MEASURE SUBSTITUTIONS WORLD)` | `(8 P Q PHI M SS)` | `((PHI))`; `SUBSTITUTIONS` is a list of binding lists |

### 3.2 Derived constructions

| Builder | Kernel | Meaning |
|---|---|---|
| `(b-rewrite-to EQ SUBJECT PATH NEW WORLD)` | `rewrite`, after `instance` if needed | `SUBJECT` with the term at `PATH` replaced by `NEW`: the equality literal and the direction are those whose source side matches the old term and whose other side then matches `NEW`; variables bound only by the second match are bound by a rule-2 instance first; a failure says which side did not match |
| `(b-rewrite-with EQ SUBJECT PATH WORLD)` | `rewrite` | the first equality literal of `EQ`, left to right before right to left, whose source side matches the term at `PATH` |
| `(b-beta-at SUBJECT PATH WORLD)` | `(5 (6 TERM) SUBJECT PATH)` | the lambda application at `PATH` reduced |
| `(b-compute-at SUBJECT PATH WORLD)` | `(5 (7 TERM) SUBJECT PATH)` | the primitive call on constants at `PATH` replaced by its value |
| `(b-open SUBJECT PATH WORLD)` | `rewrite` with the definition, then `beta-at` while a lambda application is at `PATH` | the call at `PATH` opened |
| `(b-decide-if SUBJECT PATH VALUE EVIDENCE WORLD)` | `rewrite` with an instance of `SP-IFT` (`VALUE` true) or `SP-IFF` (false), then `cut` of the side literal against `EVIDENCE` | the `(IF C A B)` at `PATH` replaced by `A` or `B`; with `EVIDENCE` `NIL` the side literal (`(NOT C)` or `C`) stays in the clause, where a hypothesis in scope absorbs it; a constant test is decided by the ground clauses `if-nil` and `if-non-nil` and leaves no side literal |
| `(b-discharge PF L EVIDENCE WORLD)` | `(4 PF E I J)` or `(10 PF E I J)`, `E` an instance of `EVIDENCE` | `PF` without its literal `L`, cut against an instance of `EVIDENCE` whose literal is the complement of `L` (so a general fact such as `((CONSP (CONS X Y)))` discharges `(NOT (CONSP (CONS A B)))`); `PF` is the first premise, so its other literals keep their order and come first, the evidence's other literals after them |
| `(b-true-from-equation PF L WORLD)` | `(9 PF SP-TRUE 1)`, or a rewrite in an instance of `non-nil-true` and `(7 ...)` | `PF` with its literal `L`, `(EQUAL F 'C)` for a constant `C` other than `NIL`, replaced by `F`: for `'T`, `(F . rest)`; for another `C`, `('NIL F . rest)` |
| `(b-hyp-equation E WORLD)` | `(12 SP-XM E)` | `((NOT E) E)`: the hypothesis `E` usable as an equation with equality index 2 |
| `(b-assumption H WORLD)` | `(12 SP-XM X)` | the hypothesis `H` as a fact under itself: a clause holding `H` and `(k-negate H)`, its hypothesis literal (`((NOT H) H)`, or `((NOT Y) Y)` for `H` = `(NOT Y)`) |
| `(b-not-not PF L WORLD)` | `(10 (12 SP-XM (NOT L)) PF 2 J)` | `PF` with its literal `L` replaced by `(NOT (NOT L))` |
| `(b-case-merge PT PF TEST WORLD)` | `cut` | from `PT`, proved under `TEST` (its clause holds the negation of `TEST`), and `PF`, proved under `(NOT TEST)` (its clause holds `TEST`), the clause of both without the two literals |
| `(b-evaluate SUBJECT PATH WORLD)` | `compute-at` per primitive call, innermost first | the ground term at `PATH` evaluated as far as rule 7 goes |

### 3.3 The prelude facts the builders cite

`SP-TRUE`, `SP-NOT-NIL`, `SP-IF-SAME`, `SP-XM`, `SP-IFT`, `SP-IFF`,
`SP-AND-L`, `SP-AND-R`, `SP-AND-I`, `SP-IMPL-1`, `SP-IMPL-2`, `SP-MP`,
all in package `ACL2`, with the clauses of `structured/prelude/`. A
builder that needs one that is absent returns a failure naming it.

## 4. The bridges, induction and the emitter

### 4.1 `bridges.lisp`

| Function | Meaning |
|---|---|
| `(bridge-in PF FORMULA WORLD)` | from `PF`, whose clause is included in the clause form of `FORMULA`, a proof of `((FORMULA))` (`structured/SPEC.md`, section 11.3, "In"); `PF` itself when its clause is already `(FORMULA)` |
| `(bridge-literal PF FORMULA WORLD)` | `PF` with the literal `FORMULA` made from the literals of its clause form that `PF` holds, every other literal kept: for an induction case, whose clause also holds `(NOT IC)` and ruler literals, or a step whose result is an implication |
| `(bridge-unfold PF F WORLD)` | `PF` with its literal `F`, an implication or `(NOT (NOT X))`, replaced by the clause form of `F`, every other literal kept: for an induction hypothesis `((NOT IC) IH ¬RULERS)` whose `IH` is an implication |
| `(bridge-out PF WORLD)` | from `PF` of `((IMPLIES H C))`, a proof of the clause form of the formula (`structured/SPEC.md`, section 11.3, "Out") |

### 4.2 `induct.lisp`

| Function | Meaning |
|---|---|
| `(induct-scheme F ACTUALS MEASURE WORLD)` | the induction scheme of the call `(F . ACTUALS)`, whose actuals at the changed positions are distinct variables: `(MEASURE2 TREE)`, or a failure. `MEASURE` is the author's measure term in the call's variables, or `NIL` for the default `(ACL2-COUNT V)` of the first changed variable. `TREE` is `(:leaf SUBSTITUTIONS)` or `(:if TEST TRUE-TREE FALSE-TREE)`, the `IF` tests of `F`'s body that rule its recursive calls, each `SUBSTITUTIONS` a list of binding lists, one per recursive call under that leaf's rulers |
| `(induct-cases TREE)` | the leaves of `TREE` in order, each `(RULERS . SUBSTITUTIONS)`, `RULERS` the literals that hold in the case (`TEST` or `(NOT TEST)`) |
| `(induct-decrease MEASURE SUBSTITUTION RULERS REFS WORLD)` | a proof of `((O< m/s m) ¬RULERS...)` from the facts `REFS`, or from a ground clause when `MEASURE` is `(ACL2-COUNT V)` |
| `(induct-hypothesis PHI MEASURE SUBSTITUTION DECREASE WORLD)` | from the proof `DECREASE`, a proof of `((NOT IC) IH ¬RULERS...)`, `IH` = `PHI`/s and `IC` = `(IF (O< m/s m) IH 'T)` (`structured/SPEC.md`, section 11.4): the induction hypothesis as an equation usable with equality index 2 |
| `(induct-finish PHI MEASURE TREE CASE-PFS REFS WORLD)` | from one proof per leaf, in the order of `induct-cases`, each included in `(PHI ¬IC... ¬RULERS...)` or, before its bridge, in the clause form of `PHI` with those literals: each case is bridged to `PHI` (`induct-case-bridge`), the cases are merged along `TREE`, and rule 8 gives a proof of `((PHI))`; the ordinal premise `((O-P MEASURE))` is an instance of a fact of `REFS` or of a ground clause. A case proof that lacks its ruler literal is used for the merged case as it stands |
| `(induct-case-bridge PF PHI WORLD)` | `PF` with the literal `PHI` made from the literals of its clause form (`bridge-literal`), its `(NOT IC)` and ruler literals kept (`structured/SPEC.md`, sections 9.1 and 11.4) |
| `(induct-hypothesis-form PHI MEASURE SUBSTITUTION DECREASE WORLD)` | the proof an induction hypothesis's label stands for: for `PHI` = `(IMPLIES A C)`, the clause form of `PHI`/s with `(NOT IC)` in place of the hypothesis's negation, `(C/s (NOT IC) ¬RULERS... ¬A1/s ...)`, for modus ponens; otherwise `induct-hypothesis` |

### 4.3 `emit.lisp`

The emitter turns a proof into kernel text with the prover writer's
encoding choices (`structured/SPEC.md`, section 11.5).

- **Layout.** A `(:shared ID PF)` used once is nested in its user; one
  used more than once is an outer deduction, placed before its first
  user, and cited by relative index. The second premise of a cut or a
  rewrite (the clause the step changes), when it is itself a rule, is an
  outer deduction too, so that the deductions after it can refer to its
  terms, as in a hand-written chain. The proof's own deduction is the
  last outer deduction. Uses are counted by `ID` alone.
- **Choices.** Rule 10 where the negative literal is in the first
  premise and rule 9 for a reversed equation (made by `b-cut` and
  `b-rewrite`); rule 12 where shorter than rule 2; an instantiation that
  the enclosing rule's own match makes is dropped when the conclusion
  is unchanged (checked with `apply-rule`); a term operand that occurs in
  the goal or an earlier outer conclusion is written as a term reference
  when that is shorter; default positions are omitted (`I`, `J` = 1;
  equality index 1).

| Function | Result |
|---|---|
| `(emit-proof PF GOAL WORLD)` | the kernel `PROOF` datum of `PF` for the goal clause `GOAL` |
| `(emit-print X PACKAGE WORLD)` | the text of the datum `X` with `PACKAGE` current: a symbol is bare when reading its name in `PACKAGE` gives it back, otherwise `HOME::NAME` |
| `(emit-in-package PACKAGE)` | `(in-package "PACKAGE")` and a line feed |
| `(emit-by PROOFS PACKAGE WORLD)` | the text of `(by P...)`, the proof data `PROOFS` (with measures or witnesses first, as data) |
| `(emit-lemma NAME PROOF CLAUSE PACKAGE WORLD)` | the text of `(lemma NAME PROOF L...)` |
| `(emit-define RULERS DEFINITIONS PACKAGE WORLD)` | the text of `(define RULERS (F FORMALS BODY)...)` |
| `(emit-count-entry CITATIONS SELECTORS)` | the text of `(c G... F...)`, `CITATIONS` negative integers |
| `(emit-skip)` | `(skip)` |
| `(emit-check PROOF GOAL WORLD)` | whether the checker's own `CHECK-OBLIGATION-PROOF` accepts the datum `PROOF` for `GOAL` in `WORLD`, budgets included: the compiler's check of its own output, so that a fault or an exceeded budget (class `budget`) is reported at its statement; not a verdict |
| `(emit-steps PF GOAL PACKAGE WORLD)` | the step mode (`structured/SPEC.md`, section 12.2): `(TEXT WORLD2 PROOF)`, `TEXT` a `lemma` entry for every step of `PF` marked `(b-share (list :step NAME) STEP-PF)`, named `NAME`, each after the steps it uses and citing their lemmas, `WORLD2` the world with them admitted, and `PROOF` the datum that proves `GOAL` from them (for `emit-by`); or a failure when a name is not new |

**Holes** (`structured/SPEC.md`, section 12.3). The proof of a hole
whose stated formula is `C` is `(b-hyp-equation C)`, clause
`((NOT C) C)`: every later step that uses it then carries `(NOT C)` as
a side literal by the rules themselves. The statement is compiled with
`emit-steps`, whose lemmas the checker checks, and its entry is
`(skip)`, since the last clause holds `(NOT C)`.

## 5. The compiled program

### 5.1 Input frame

The executable `build/structured/bin/compiler.native` reads one frame on
standard input, fields as in `compiler/frame.sh`, in this order:

1. options: words separated by spaces, among `steps`, `trace` and
   `audit` (the library is ACL2's initialization, checked as a startup
   audit), and `source=NAME`, the source file's name as given to
   `compile.sh`, which the reports print (a name without spaces);
2. the ground theory (`spec/ground.txt`);
3. the library statements;
4. the library proofs;
5. the prelude statements (`structured/prelude/prelude.statements`);
6. the prelude proofs (`structured/prelude/prelude.proofs`);
7. the book's statements;
8. the structured source;
9. the books' macro definitions (`structured/SPEC.md`, section 4.1),
   empty when none are given.

The world for the book is the ground theory, then the library with its
proofs, then the prelude with its proofs, each checked by the checker's
own functions.

### 5.2 Output

The entry returns one string: a status line, `ok` or `errors N`; a line
holding the byte length `P` of the proofs text in decimal; the proofs
text (`P` bytes), the kernel proofs of the book's statements alone; and
the rest, the report (error reports, holes and, with `trace`, the clause
after each step). `structured/compile.sh` writes the proofs text to
standard output and the report to standard error.
