# The logic

This document defines what a checker checks: the facts it starts from, the rules by which a proof derives new facts, the conditions under which each statement is admitted, and what a verdict means. `spec/language.md` defines data, terms and statements, and [`formats.md`](formats.md) the text of the inputs and of the verdict.

The axioms, proof rules and principles for admitting statements are those of ACL2. A Boymoo certificate records each proof step so the checker can verify it directly.

Run `sh checks/run.sh` from the root of the repository to check the ground theory and ACL2 behavior against ACL2 8.7. On 2026-12-03 the `ground`, `facts` and `edge` steps passed. Run `sh checks/run.sh admission` for event admission. The files `language.md`, `logic.md`, `formats.md` and `ground.txt` are in `spec/`. Other paths start at the root of the repository.

## 1. What a verdict means

**If a checker says `accepted`, then every theorem of the library and of the statements follows, by the rules of ACL2's logic, from ACL2's axioms about its primitive functions, the imports of the packages that the library and the statements declare, and the definitions, constraints and choice axioms among them; and the packages can all be as declared, and each of the other additions is met by functions that exist, so that none of them makes a false statement about what stood before it provable.**

The names and facts installed from the startup sources are already available when checking the library and book. The verdict counts the ordinary library and book inputs and their proof entries.

Four things stand beside ACL2's axioms in this, because ACL2 itself reasons with them although it states none as an axiom: that the package `COMMON-LISP` imports nothing, that `bad-atom<=` gives `NIL` on data, that a hidden package imports what its statement declares, and the built-in clauses of its prover about `acl2-count`, which say that the conses are well founded (sections 3 and 10).

If it says `provisional`, the same holds with these added as assumptions, each of which the verdict counts: the formula of every `defaxiom`, the facts of every statement or `define` entry whose entry is `skip`, and the facts of every statement of the library that is given.

Section 9 lays out the argument in seven steps. It holds whoever wrote the four inputs. That the statements say what a book says is not a claim of the checker: ACL2 writes them, and `PLAN.md` says how that is cross-checked.

## 2. Formulas and clauses

A term used as a **formula** claims that its value is not `NIL`, whatever the values of its variables. This is ACL2's convention.

A **clause** is a list of terms, its **literals**. A clause claims that, whatever the values of its variables, at least one of its literals has a value other than `NIL`. The clause with no literals claims something false. The clause with the one literal `F` claims what the formula `F` claims, and it is called the clause of `F`.

A **fact** is a clause that the checker holds as established, under a name. The name of a fact is a symbol or a string. Strings name only facts of the ground theory, so no statement and no lemma can take such a name.

## 3. The ground theory

The checker reads the ground theory in the first document field of its executable input frame and installs it in the initial world before reading the library and book. Standard commands supply `spec/ground.txt`, including when auditing the startup library. Its package declarations, function definitions and axioms use ACL2's names and formulas. Its primitive arities and special Common Lisp names are data. On 2026-12-03, `sh checks/run.sh ground` matched the 192 source forms against ACL2 8.7, enumerated 84 axioms and proved 41 facts and 23 built-in clauses.

| Startup contents | Count | What they are |
|---|---|---|
| Packages | 8 | `KEYWORD`, `COMMON-LISP`, `ACL2`, `ACL2-OUTPUT-CHANNEL`, `ACL2-INPUT-CHANNEL`, `ACL2-PC`, `BIB` and `ACL2-USER` in ACL2's startup order. |
| Occupied names | 9,392 | The names that `new-namep` reports as occupied in ACL2's initial world. |
| Special names | 122 | The symbols in ACL2's `*common-lisp-specials-and-constants*` that are invalid as variables. See section 5 of `language.md`. |
| Primitives | 32 | The primitive functions with their arities. See section 3 of `language.md`. |
| Definitions | 37 | ACL2's definitions of the functions that the facts below and the principles of this document mention. |
| Facts of ACL2's prover | 41 | Formulas that ACL2 proves in the ground check. |
| Built-in clauses | 23 | ACL2's clauses about `acl2-count`, identified by `"built-in-clause-1"` through `"built-in-clause-23"` in the proof format. |
| Other axioms | 80 | The axioms apart from the four package axioms, each with its name in ACL2. |

### The packages

ACL2's `axioms.lisp` supplies 84 axioms. Four say that `pkg-imports` of a named package is equal to its list of imports. The ground declarations for `ACL2`, `KEYWORD`, `ACL2-INPUT-CHANNEL` and `ACL2-OUTPUT-CHANNEL` supply those formulas as facts under ACL2's names. `ACL2-PC`, `BIB` and `ACL2-USER` also have package facts from their startup `defpkg` events. Each package has ACL2's actual import list and order. The `ACL2` package imports 978 symbols from `COMMON-LISP`. The evaluator uses the empty import list of `COMMON-LISP`, whose declaration introduces no fact. See [package declarations](#package-declarations).

### The definitions

The ground theory defines 37 functions. In the order of the file they are: `eq`, `booleanp`, `implies`, `not`, `true-listp`, `integer-abs`, `len`, `length`, `acl2-count`, `eql`, `atom`, `endp`, `null`, `symbol-listp`, `return-last`, `=`, `zp`, `fix`, `natp`, `posp`, `o-finp`, `o-first-expt`, `o-first-coeff`, `o-rst`, `o<`, `character-listp`, `member-symbol-name`, `member-eq-exec$guard-check`, `member-eq-exec`, `member-equal`, `no-duplicatesp-eq-exec$guard-check`, `no-duplicatesp-eq-exec`, `no-duplicatesp-equal`, `make-character-list`, `bad-atom`, `o-p`, `mv-nth`.

They are the functions that ACL2's axioms, its built-in clauses and the facts below mention; `not`, which the rule `cut` reads; `o-p` and `o<`, the ordinals and their order, which induction and termination are stated with; `acl2-count`, ACL2's measure of the size of an object; `true-listp` and `mv-nth`, which the axiom of a `defchoose` may mention; and every function that the definitions of those call. Each definition record gives ACL2's own formals and the body ACL2 stores for the definition, and the ruler-extenders ACL2 stores for it, or `NIL` where the function does not call itself.

The equation of each is a fact, under the function's name. These equations are taken as axioms, as ACL2 takes them. ACL2 admits `o<`, `len`, `length` and `acl2-count` with their proofs of termination skipped (`verify-termination-boot-strap :skip-proofs` in `axioms.lisp`). Termination is stated with `o<`, and the measure ACL2 stores for `acl2-count` is `(acl2-count x)` itself. A checker asks nothing more of the ground definitions, and they are not counted in a verdict.

**Why `acl2-count` is given, and why its equation is not enough.** To show that a recursion on the `car` or the `cdr` of a cons ends, a proof needs a measure that is smaller on the parts of a cons than on the cons. A term that looks only to a fixed depth into its argument is no such measure, because two long lists, one the `cdr` of the other, look the same to it. So the first such measure is a function defined by that very recursion, and its own termination cannot be shown before it exists. `acl2-count` is that function for ACL2.

The equation of `acl2-count` does not make it a measure. Nothing in ACL2's axioms or in the equations of the ground theory says that the conses are well founded. They are all true of a universe that holds, besides the data, an endless chain of conses, each the `cdr` of the one before and each with the `car` 0, on which `acl2-count` falls by one at each step for ever and so is negative from some point on. There `(o-p (acl2-count x))` is false, and so nothing shows that `(o< (acl2-count (cdr x)) (acl2-count x))` holds of a cons. That `acl2-count` gives an ordinal, and that it is smaller on the parts of a cons, are further facts. ACL2 does not prove them: its prover has them built in, and the ground theory takes them as ACL2 has them (below, "ACL2's built-in clauses"). With the equation and those clauses, the termination of every other definition can be proved and need not be assumed.

### The meaning of `if` and `equal`

ACL2 states the meaning of `if` and `equal` in a comment of `axioms.lisp`, under the heading "IF and EQUAL", as four axioms that are "not expressed in the ACL2 language", together with the convention of section 2. These are those four, and the convention, as clauses.

| Name | Clause | What it says |
|---|---|---|
| `"if-nil"` | `((equal (if 'nil y z) z))` | `if` on `NIL` gives its third argument. |
| `"if-non-nil"` | `((equal x 'nil) (equal (if x y z) y))` | `if` on anything else gives its second. |
| `"equal-same"` | `((equal (equal x x) 't))` | `equal` gives `T` on one object. |
| `"equal-different"` | `((equal x y) (equal (equal x y) 'nil))` | `equal` gives `NIL` on two objects. |
| `"non-nil-true"` | `((equal x 'nil) x)` | The convention: a term whose value is not `NIL` holds as a literal. |

### Facts that ACL2 builds into its prover

ACL2 states the following 36 in no axiom. They are in the code with which it computes the type of a term: the constants and tables of its source files `type-set-a.lisp` and `type-set-b.lisp`, whose function `type-set-primitive` treats each primitive. ACL2 proves each of the 36 in the check. The comment of `axioms.lisp` before the theorem `basic-tau-rules` says of the disjointness of the kinds that "these facts are all built into type-set". Here each is written as ACL2 would print it; the exact term is in `ground.txt`.

| Names | What they say |
|---|---|
| `"booleanp-consp"`, `"booleanp-integerp"`, `"booleanp-rationalp"`, `"booleanp-complex-rationalp"`, `"booleanp-acl2-numberp"`, `"booleanp-stringp"`, `"booleanp-symbolp"`, `"booleanp-<"` | Each recognizer, and `<`, gives `T` or `NIL`: `(booleanp (consp x))` and so on. |
| `"consp-not-acl2-numberp"`, `"consp-not-characterp"`, `"consp-not-stringp"`, `"consp-not-symbolp"`, `"acl2-numberp-not-characterp"`, `"acl2-numberp-not-stringp"`, `"acl2-numberp-not-symbolp"`, `"characterp-not-stringp"`, `"characterp-not-symbolp"`, `"stringp-not-symbolp"` | No object is of two of the five kinds: `(implies (consp x) (not (acl2-numberp x)))` and so on. |
| `"rationalp-acl2-numberp"`, `"complex-rationalp-acl2-numberp"`, `"acl2-numberp-cases"`, `"complex-rationalp-not-rationalp"`, `"imagpart-rationalp"` | The numbers are the rationals and the complex rationals, which are disjoint, and the imaginary part of a rational is 0. |
| `"integerp-binary-+"`, `"integerp-binary-*"`, `"integerp-unary--"`, `"rationalp-binary-+"`, `"rationalp-binary-*"`, `"rationalp-unary--"`, `"rationalp-unary-/"` | Sums, products and negatives of integers are integers; sums, products, negatives and reciprocals of rationals are rational. |
| `"integer-discrete"` | No integer lies between 0 and 1: `(implies (and (integerp x) (< 0 x)) (not (< x 1)))`. |
| `"consp-cons"`, `"stringp-symbol-name"`, `"integerp-char-code"`, `"char-code-non-negative"`, `"stringp-coerce"` | `cons` gives a cons; `symbol-name` gives a string; `char-code` gives an integer that is not negative; `coerce` gives a string unless its second argument is `LIST`. |

This list is not claimed to be complete. If ACL2 proves something about the primitives that does not follow from the ground theory, the remedy is to add the missing fact here and to `checks/ground.lsp`, where ACL2 must prove it. Such an addition cannot make the logic unsound, because each fact added is a theorem of ACL2.

### ACL2's built-in clauses

ACL2's prover holds a list of clauses that it takes as true, its **built-in clauses**. The standard ACL2 8.7 starts with 23 of them, all about `acl2-count`: the value of the constant `*initial-built-in-clauses*` of its source file `simplify.lisp`, from which ACL2 sets the list in its world when it builds itself. ACL2 uses them through its function `built-in-clausep`: a clause that an instance of a built-in clause subsumes counts as proved. It makes that test on the measure conjectures and the guard conjectures of a definition before it tries to prove them, and as the first step of its prover on any clause. This is how ACL2 admits a recursion on the `car` or the `cdr` of a cons, or one that counts a positive integer down, measured by `acl2-count`, with nothing left to prove.

**ACL2 assumes these clauses and does not prove them.** Where a proved rule has its name, each of the 23 has a mark that names no rule, the same for all, which ACL2's source calls a fake rune: the clauses are a constant of the source, set into ACL2's world as they stand, and no proof stands behind one. ACL2 admits `acl2-count` itself with its proof of termination skipped, by the event `(verify-termination-boot-strap :skip-proofs acl2-count ...)`. In the check ACL2 proves each of the 23, as it proves the 41 other facts for which it has no axiom. That shows that ACL2 holds each as true and no more than that: its prover starts from these clauses, and from a type for `acl2-count`, a natural number, that it worked out from the definition it admitted without proof.

**What they amount to.** Together with the equation of `acl2-count`, the first clause says that `acl2-count` gives a natural number on every object. A function to the natural numbers that is one more than the sum of its values on the `car` and the `cdr` of a cons exists only if no chain of conses goes on for ever, each the `car` or the `cdr` of the one before. So these clauses say that **the conses are well founded**: every object is built from atoms in finitely many steps. That is true of the data, and it is an assumption of ACL2's logic that none of its axioms states. The ground theory holds all 23 as ACL2 states them: ACL2 Core uses what ACL2 uses, and a proof of termination can then cite the clause that ACL2's prover would have found.

**Their names and their form.** ACL2 gives the clauses no names. Here the clause at place N of ACL2's constant, counting from 1, is named `"built-in-clause-N"`. The check takes them from the constant as it runs, so each form is written by ACL2, with the literals in ACL2's order: the conclusion first, then the tests, each as the literal that is false when the test holds. A version of ACL2 with other clauses would show in the check. Here each is written as ACL2 would print it; the exact terms are in `ground.txt`.

| Name | Clause | What it says |
|---|---|---|
| `"built-in-clause-1"` | `((o-p (acl2-count x)))` | `acl2-count` gives an ordinal. |
| `"built-in-clause-2"`, `"built-in-clause-3"` | `((o< (acl2-count (car x)) (acl2-count x)) (not (consp x)))`, and the same with `cdr` | The `car` and the `cdr` of a cons are smaller. |
| `"built-in-clause-4"`, `"built-in-clause-5"` | `((o< (acl2-count (car x)) (acl2-count x)) (atom x))`, and the same with `cdr` | The same, for an object that is not an `atom`. |
| `"built-in-clause-6"`, `"built-in-clause-7"` | `((o< (acl2-count (car x)) (acl2-count x)) (endp x))`, and the same with `cdr` | The same, for an object that is not `endp`. |
| `"built-in-clause-8"`, `"built-in-clause-9"` | `((o< (acl2-count (binary-+ x '-1)) (acl2-count x)) (zp x))`, and the same with `(binary-+ '-1 x)` | One less than `x` is smaller, when `x` is not `zp`. |
| `"built-in-clause-10"`, `"built-in-clause-11"`, `"built-in-clause-12"`, `"built-in-clause-13"` | `((o< (acl2-count (binary-+ x '-1)) (acl2-count x)) (not (integerp x)) L ...)`, where the last literals are `(not (< '0 x))`; or `(< x '0)` with `(= x '0)`; or `(< x '0)` with `(= '0 x)`; or `(< x '0)` with `(equal x '0)` | The same, when `x` is an integer above 0, or an integer that is not below 0 and is not 0, the last written in three ways. |
| `"built-in-clause-14"`, `"built-in-clause-15"`, `"built-in-clause-16"`, `"built-in-clause-17"` | The same four with `(binary-+ '-1 x)` | The same. |
| `"built-in-clause-18"`, `"built-in-clause-19"` | `((o< (acl2-count (realpart x)) (acl2-count x)) (not (complex-rationalp x)))`, and the same with `imagpart` | The real and the imaginary part of a complex rational are smaller. |
| `"built-in-clause-20"`, `"built-in-clause-21"`, `"built-in-clause-22"`, `"built-in-clause-23"` | `((o< (acl2-count (cdr x)) (acl2-count x)) (not (true-listp x)) L)`, where `L` is `(eq x 'nil)`, `(null x)`, `(eq 'nil x)` or `(equal x 'nil)` | The `cdr` of a true list that is not `NIL` is smaller. |

A book can give ACL2 more built-in clauses, as theorems of the rule class `:built-in-clause`. Those are proved, and the export states each formula in `defthm`.

### ACL2's axioms

The other 80 of ACL2's 84 axioms are facts under ACL2's names. The clause of each has one literal, the formula ACL2 stores for the axiom.

| Group | Names |
|---|---|
| Conses (4) | `car-cdr-elim`, `car-cons`, `cdr-cons`, `cons-equal` |
| Numbers (28) | `nonnegative-product`, `closure`, `associativity-of-+`, `commutativity-of-+`, `unicity-of-0`, `inverse-of-+`, `associativity-of-*`, `commutativity-of-*`, `unicity-of-1`, `inverse-of-*`, `distributivity`, `<-on-others`, `zero`, `trichotomy`, `positive`, `rational-implies1`, `rational-implies2`, `integer-implies-rational`, `complex-implies1`, `complex-definition`, `nonzero-imagpart`, `realpart-imagpart-elim`, `realpart-complex`, `imagpart-complex`, `integer-0`, `integer-1`, `integer-step`, `lowest-terms` |
| Characters (9) | `booleanp-characterp`, `characterp-page`, `characterp-tab`, `characterp-rubout`, `characterp-return`, `char-code-linear`, `code-char-type`, `code-char-char-code-is-identity`, `char-code-code-char-is-identity` |
| Strings (3) | `coerce-inverse-1`, `coerce-inverse-2`, `character-listp-coerce` |
| Symbols and packages (14) | `stringp-symbol-package-name`, `symbolp-intern-in-package-of-symbol`, `symbolp-pkg-witness`, `intern-in-package-of-symbol-symbol-name`, `symbol-name-pkg-witness`, `symbol-package-name-pkg-witness-name`, `symbol-name-intern-in-package-of-symbol`, `symbol-package-name-intern-in-package-of-symbol`, `intern-in-package-of-symbol-is-identity`, `symbol-listp-pkg-imports`, `no-duplicatesp-eq-pkg-imports`, `completion-of-pkg-imports`, `string-is-not-circular`, `nil-is-not-circular` |
| Values outside the guards (18) | `completion-of-symbol-name`, `completion-of-symbol-package-name`, `completion-of-+`, `completion-of-*`, `completion-of-unary-minus`, `completion-of-unary-/`, `completion-of-<`, `completion-of-car`, `completion-of-cdr`, `completion-of-char-code`, `completion-of-code-char`, `completion-of-complex`, `completion-of-coerce`, `completion-of-denominator`, `completion-of-imagpart`, `completion-of-intern-in-package-of-symbol`, `completion-of-numerator`, `completion-of-realpart` |
| Objects that are not data (4) | `booleanp-bad-atom<=`, `bad-atom<=-antisymmetric`, `bad-atom<=-transitive`, `bad-atom<=-total` |

In a proof these names are symbols of the package `ACL2`, with their names in upper case: `ACL2::CAR-CONS`.

## 4. The facts a proof may cite

At any form, the facts are these, and no others.

| Fact | Name | Clause |
|---|---|---|
| A clause of the ground theory | Its ACL2 axiom name or the string name of a checked clause | Its literals in order. |
| A definition: of the ground theory, of an admitted definition statement, or of a `define` entry of the proofs | The function's name | The one literal `(equal (f x1 ... xn) body)`, with the formals and the body of the definition. |
| A formula of an admitted constraint | The formula's name | The one literal that is the formula. |
| An admitted `defchoose` or a `choose` proof entry | The function's name | The one literal that is its axiom (section 6). |
| An admitted `defthm` or `defaxiom` | Its name | The one literal that is its formula. |
| An admitted ordinary `defpkg` or one of ACL2's startup packages with an import axiom | The name of ACL2's rule for the package, `NAME-PACKAGE` (`language.md`, section 6) | The one literal `(equal (pkg-imports '"NAME") 'imports)`. |
| A `lemma` entry of the proofs whose proof was checked | Its name | The literals the entry states. |

A statement's facts are added when the statement and its entry have been checked, not before; those of a given statement of the library, when its `skip` has been read or, where the library's proofs have ended, when it has been admitted. So the proof of a theorem cannot cite the theorem, and the proofs of termination of a definition cannot cite its equation. Here and below, "the proofs" are the third input for a statement of the second, and the fourth for a statement of the library.

## 5. The rules

A proof deduction cites a clause, refers to a previously checked outer conclusion, or applies a numeric rule to its premises and operands. Each premise is itself a deduction. The checker resolves term references and symbol aliases before checking operands. `formats.md`, section 6, gives the shapes, order and scope of deductions. Section 8 of that document gives the budgets.

### Clause operations

A **substitution** assigns terms to distinct variables. Applying it to a term replaces each occurrence of a listed variable with its assigned term. This is simultaneous, so a term inserted for one variable is used as supplied. Substitution visits call arguments and lambda actuals and leaves quotes and function positions intact, including lambda bodies. A lambda's body is closed over its own formals. For an assignment of values to the variables, evaluating a substituted term is the same as evaluating the original term with the variables given the values of their replacement terms. This follows by induction on the term, and extends to each literal of a clause. Consequently an instance of a true clause is true.

To **match** a pattern term against a target term, visit the pattern in argument order and record a substitution. The first occurrence of a pattern variable pairs it with the target at that position. Every later occurrence requires the same target by structural equality. A quoted pattern requires an identical quote term. For any other application, require an identical function position and the same number of arguments, then match corresponding arguments. A successful match makes the substituted pattern structurally equal to the target. This follows by induction on the pattern and holds for every pair matched with the same bindings. The check uses the specified pair at each position.

A clause is **included** in another if each of its literals other than quoted `NIL` appears in the other clause by structural equality. If the first clause holds under arbitrary values, one of its literals is true and is therefore a literal of the second clause. Thus inclusion gives a sound weakening, even when the lists differ in order or multiplicity. **Contraction** keeps the first occurrence of each literal. A literal has the same value at each occurrence, so contraction preserves truth under every assignment.

### Conclusions

**Citations.** A named or ground-indexed fact supplies its available clause as specified in section 4 and `formats.md`, section 6. The clause holds by its startup status, admission or proof. A relative reference reuses the clause of an earlier outer deduction of the same proof, which has already been checked.

**Rule 0, match and close.** Omit precisely the literals with the syntax `(COMMON-LISP::QUOTE COMMON-LISP::NIL)`. Match all other premise literals, including applications that evaluate to `NIL`, to the specified goal literals and share the pattern substitution across these matches. Matching uses the written terms without evaluation. The substituted premise is true by instantiation, and each of its literals other than quoted `NIL` occurs in the goal. Inclusion therefore establishes the goal. The rule concludes the goal in its own order.

**Rule 1, reflexivity.** For the checked term `TERM`, the clause `((equal TERM TERM))` is true because the two operands denote the same value.

**Rules 2 and 12, instantiation.** Rule 2 gives the distinct variables and their replacement terms. Rule 12 numbers the distinct variables in the premise by first occurrence and assigns replacements to the positions supplied, omitting written zeroes. Extend either substitution by leaving all other variables alone. Conclude the instantiated premise after contraction. Both operations preserve truth as above.

**Rule 3, weakening.** Check inclusion of the premise in the written clause and conclude that clause. A written literal can occur several times or in a different position.

**Rules 4 and 10, cut.** In each rule, match the specified pattern from the first premise to the target from the second. After instantiation of the first premise, the selected literals are a term `a` and `(not a)`. Here `not` is `COMMON-LISP::NOT` of the ground theory. For each assignment of values, exactly one of those two literals is false. Its premise must therefore have a true literal among its remaining occurrences. Remove the two selected occurrences and take the instantiated first remainder followed by the second remainder, then contract. Rule 4 has the negative literal in the second premise and rule 10 has it in the first.

**Rules 5 and 9, rewriting.** Take the selected equality of the first premise as `(equal a b)`, with `a` the source in rule 5 and `b` the source in rule 9. Match that source to the selected subterm of the second premise. Instantiate the other side of the equality and the remaining literals of the first premise with the match substitution. Under any assignment, either one of the instantiated remaining literals is true, or the instantiated sides of the equality have equal values. In the latter case, replacing the selected subterm preserves the value of its enclosing literal. The replacement is in a term position and functions take equal values on equal arguments, including lambda applications on their actuals. Thus the changed second premise followed by the instantiated remainder of the first is true. Contraction preserves it.

**Rule 6, beta reduction.** For a checked lambda application, put its actuals for its formals simultaneously in its body. Conclude the equality of the application and that body instance. This is the interpretation of a lambda application in ACL2.

**Rule 7, computation.** Check that the operand is a call of a primitive on constants and that the call can be computed under the conditions of `spec/language.md`, section 4. If the table of section 3 gives the value `v`, conclude that the call equals the quoted datum `v`. Section 9, step 5, explains why the evaluations give equalities in ACL2.

**Rule 8, induction.** Let `phi` be the formula, `m` the measure and `s1` through `sk` the ordered substitutions, with `k` possibly zero. Write `t/s` for a term with substitution `s` applied. The first and second premise clauses must respectively be included in the following prerequisites.

1. `((o-p m))`.
2. `((not (if (o< m/s1 m) phi/s1 't)) ... (not (if (o< m/sk m) phi/sk 't)) phi)`.

The function symbols here are `ACL2::O-P`, `ACL2::O<`, `COMMON-LISP::NOT` and `COMMON-LISP::IF`. The first prerequisite says that the measure is always an ordinal. The second says that `phi` holds if it holds at each of the substitutions for which the measure decreases. Inclusion establishes both prerequisites. The conclusion is the unit clause `(phi)`.

To see why it holds, suppose `phi` were false under some assignment. Choose such an assignment whose value of `m` is least. ACL2's induction principle uses the well-foundedness of `o<` on the ordinals below ε<sub>0</sub> that `o-p` recognizes, so this choice exists. The second prerequisite forces a case literal to be true. For that substitution `si`, `m/si` is smaller than `m` and `phi/si` is false. Assign each variable the value of its replacement under the chosen assignment. This makes `phi` false at a smaller measure and contradicts the choice. With zero substitutions the second prerequisite already asserts `phi`.

ACL2 can state an induction with several cases, each with a test and its own substitutions. A certificate can derive the second prerequisite by a case split that uses those tests.

## 6. Admitting statements

This section gives the checker's admission conditions and proof obligations. The ACL2 events in the document must also pass admission by ACL2 as specified in `language.md`.

Each statement of the library and of the statements, and each `define`, `lemma` and `choose` entry of the proofs, is **admitted** only if it meets the conditions of its kind. A statement of the second input that has obligations is admitted only with its entry; a statement of the library that has obligations is admitted with its entry, or, where the library's proofs have ended, without one, as given (section 7). In the conditions, "new" means not in use, and the names a statement or an entry introduces must also differ from one another. What may be a name, and a function name, is said in `language.md`, section 6.

A statement with obligations is taken in this order. When it is read, its names stop being new, but its functions are not yet in use. The `define`, `lemma` and `choose` entries that stand before its own entry are admitted next, so none of them can take one of its names or call one of its functions. Then its own entry is read and its proofs are checked. Only then do its facts become facts. A statement of the library is taken in the same order; where the library's proofs have ended, it has no entry, and its facts become facts as soon as it is admitted.

### Package declarations

The checker admits an ordinary `defpkg` event with package name `NAME` and quoted imports `IMPORTS` when the following conditions hold.

1. `NAME` is a string that is not empty, and no package of that name is declared, unless a hidden `defpkg` declared it with exactly these imports;
2. `IMPORTS` is a list of symbols, each of which exists, by the declarations before this statement;
3. no two of the imports have the same name;
4. no import has the name `ACL2-PKG-WITNESS`;
5. the imports stand in the order of their names, each name before the next by `string<`, which compares the codes of the characters in turn and puts a name before every longer name that begins with it; this is the order in which ACL2 holds the imports of every package that `defpkg` declares;
6. `NAME` is unchanged by uppercasing, differs from `"LISP"` and has no `ACL2_*1*_` prefix. The checker's byte rule excludes codes 97–122, 224–246 and 248–255 from package names.

It declares the package, brings its rule name into use and adds the import fact under that name (section 4). The rule name must be new. A package declaration has no proof obligation or verdict count. Ordinary documents use the initial packages from startup. The checker refuses an ordinary `defpkg` for a startup package. See `EDGE-CASES.md`, entry 7.1, for ACL2's handling of redundant startup declarations.

**Why it may be assumed.** Until a package is declared, the axioms leave open what it imports. Take all the declarations of an input together, and let every package that none of them declares import nothing. Let the symbols be the pairs of a package name and a name that the rule of existence then allows, with `intern-in-package-of-symbol`, `pkg-imports` and `pkg-witness` as `language.md` defines them. Conditions 2 to 4 are what ACL2's axioms about symbols ask of a list of imports: its members are symbols (`symbol-listp-pkg-imports`), no two are the same (`no-duplicatesp-eq-pkg-imports`), an imported name leads to one symbol (`intern-in-package-of-symbol-is-identity`), and the symbol that `pkg-witness` gives for the package is the package's own (`symbol-package-name-pkg-witness-name`). With condition 4 dropped, those last two axioms would contradict each other. So the axioms are true of these symbols, with every package as declared. And a declaration never changes, because condition 1 lets no later statement declare the package again: whatever a checker concluded from a declaration, or from the existence of a symbol, still holds at the end of the input.

Conditions 5 and 6 describe the checker's canonical package declarations. ACL2 sorts the imports, drops repeats and tests the name with `string-upcase`. It also consults the existing packages of the host Lisp. The byte rule is checked on the 256 ACL2 character codes in `EDGE-CASES.md`, entry 7.2. See entry 7.3 for the import order.

### Hidden package declarations

The checker admits a hidden `defpkg` under conditions 2 to 6 of an ordinary package declaration when `NAME` is a nonempty string and the package is new. It retains the imports for evaluation of `intern-in-package-of-symbol` on existing symbols of the package. The declaration adds no package axiom. A later ordinary `defpkg` with the same name and imports opens the package. The reader rejects a literal reference to the package while it is hidden. See `spec/language.md`, section 2.

ACL2 can retain a hidden package from a locally included book. It can intern relative to an existing symbol in that package and still refuses ordinary references to the hidden package. The package checks in `sh checks/run.sh` exercise the local include, the presence of the hidden package, and its import and witness behavior (`EDGE-CASES.md`, entries 1.3 and 7.6).

### Definitions

A `defun` or `mutual-recursion` gives the ruler-extenders `RULERS` and one or more definitions with name `Fi`, formals `FORMALSi` and body `BODYi`. The checker admits the event when the following conditions hold.

1. `RULERS` is the symbol `KEYWORD::ALL` or a list of symbols;
2. each `Fi` is a new function name;
3. each `FORMALSi` is a list of distinct variables;
4. each `BODYi` is a term whose variables are all among `FORMALSi`, where, for this test, each `Fi` counts as a function in use with as many arguments as it has formals;
5. if some body calls one of the `Fi`: the obligations of termination below are proved, or the entry is `skip`, or the statement is in the library and is given.

A body **calls** one of the `Fi` when a call of it stands in the body outside a constant, in which a list is data, and outside the executable half of an `mbe`, `a` in `(return-last 'mbe1-raw a b)`, which the walk below does not enter either. This is how ACL2 decides whether a definition is recursive: a definition whose only calls of its own functions are in executable halves has no obligations, and ACL2 holds its own `string-append`, which calls itself in the executable half of its `mbe`, as not recursive (`EDGE-CASES.md`, entry 6.2).

It brings the `Fi` into use and adds the equation of each as a fact.

A group of two or more definitions must have a call from each member to at least one member while `set-bogus-mutual-recursion-ok` is `NIL`. This test counts calls in both halves of an `mbe`. The termination check uses the logical half.

A `verify-termination` event uses the initial-world program functions named by the matching record in the ground theory. It keeps their translated definitions and uses their ruler extenders. The same obligations apply to a recursive group. Its equations enter the logical world when the definition is admitted.

A fieldless `defstobj` reserves the object name and the name of the live variable. It installs the equations of ACL2's recognizer and creator. The recognizer returns true on the empty list, and the creator returns the empty list.

**The obligations of termination.** They are ACL2's measure conjectures. A `by` entry supplies a **measure** for each function before the proofs. A count certificate supplies the measure for a single function. An integer operand must be a positive index of one of that function's formals and denotes its `ACL2::ACL2-COUNT` (`formats.md`, section 6). A bare `0`, a negative integer or an index outside the formal list rejects the entry. The quoted term `(COMMON-LISP::QUOTE 0)` supplies a constant measure with the usual termination obligations. After decoding any selector, `Mi` is a term whose variables are among `FORMALSi` and whose functions are in use when the entry is read. The `Fi` are not yet in use then, so no measure calls one of them. The obligations begin with `((o-p Mi))` for each `i` in order. Then, for each `i` in order, give one clause per call that the following walk of `BODYi` records, in the order of that walk. The termination budget of `formats.md`, section 8, counts the first occurrence of each distinct clause for either proving entry.

**The walk** is ACL2's termination machine. It goes through a term with a list of **rulers**, at first empty, and a substitution, at first the identity. A ruler is a term with a sign. `RULERS`, the ruler-extenders of the statement, says where the walk looks for tests: a function `g` **extends the rulers** if `RULERS` is `KEYWORD::ALL` or `g` is a member of it, and lambdas extend them if `RULERS` is `KEYWORD::ALL` or `KEYWORD::LAMBDAS` is a member of it.

- A variable or a constant: nothing.
- A lambda application: if lambdas extend the rulers, walk each actual in order; otherwise record the calls in the actuals. Then walk the body with the same rulers and with the substitution that puts, for each formal, the actual with the present substitution applied.
- `(if a b c)`: if `if` extends the rulers, walk `a`; otherwise record the calls in `a`. Then walk `b` with the ruler `a'`, positive, added at the end of the list; then walk `c` with the ruler `a'`, negative, added at the end. Here `a'` is `a` with the substitution applied.
- `(return-last 'mbe1-raw a b)`, a call of `return-last` whose first argument is the constant `ACL2::MBE1-RAW`: walk `b` only. This is an `mbe`, and `a` is its executable half.
- Any other call `(g a1 ... an)`: if `g` extends the rulers, record the call itself if `g` is an `Fj`, and then walk each argument in order. Otherwise record the calls in the whole term.

To **record the calls** in a term is to record, with the present rulers and no others, every call of an `Fj` in the term, at any depth outside a constant: a call before the calls in its arguments, and the arguments in order; for a lambda application, the calls in its actuals and then those in its body, under the substitution that puts, for each formal, the actual with the present substitution applied; for `(return-last 'mbe1-raw a b)`, only those in `b`. A variable records nothing: a call in an actual is recorded once, from the actual, and not again at each occurrence of its formal in the body, which would give the same clause again and could take time exponential in the nesting of lambdas. ACL2's termination machine records the calls so (its function `all-calls`). A test of an `if` inside the term rules none of these calls.

A call `(Fj a1 ... an)` recorded in `BODYi` under the rulers `r1`, ..., `rp` gives the clause

```
(L1 ... Lp (o< Mj' Mi))
```

where `Mj'` is `Mj` with, for each formal of `Fj`, the argument `a` of the call with the substitution of that moment applied; and where `L` is `(not r)` for a positive ruler `r`, and `r` itself for a negative one. The clause says: if every ruler holds with its sign, the measure of the called function at the arguments of the call is below the measure of the calling function.

Once the measures are read, the `Fi` are in use, because the obligations may mention them and so their proofs must; but their equations are not facts until the last proof is checked.

**Ruler-extenders and the conjectures.** ACL2 uses the ruler-extenders that the definition declares or its default list `(if mv-list return-last)`. The exported definition gives the stored ruler-extenders. The walk uses these to record the same calls and tests as ACL2's termination machine. ACL2 can simplify its conjectures by removing guard holders, redundant tests and primitive calls on constants. Each such simplification preserves the clause's meaning. The checker's proof entry supplies the measure used to form its obligations.

**Checked against ACL2.** The check holds the walk as a program, and at the places where ACL2 tidies a test or a call it applies ACL2's own functions for that. For every one of the 523 definitions of the world ACL2 8.7 starts with that call themselves, under the four different ruler-extenders ACL2 stores for them, the walk then records exactly the calls and tests of ACL2's termination machine (the form `agrees`). The forms `rulers` and `obligation` show the obligations of four definitions; ACL2 refuses `bm-r0`, whose recursion is ruled only by a test inside an argument of `cons`, under its default, and admits the same body as `bm-r1` with the ruler-extenders `:all`; it refuses `bm-g0`, a recursion in the first argument of `prog2$` that does not end; and it admits `bm-g1`, whose `mbe` has a recursive call in its executable half that no clause measures.

**Why the equations may be assumed.** This is ACL2's definitional principle. The measure conjectures hold whatever the `Fi` are, since their proofs use no fact about the `Fi`. Define each `Fi` by recursion on the ordinal value of its measure: its value at given arguments is the value of its body, where a call of an `Fj` at arguments whose measure is not smaller counts as `NIL`. That recursion is well founded, so it defines functions. They satisfy the equations: go through a body in the order of the walk. A call recorded under rulers that all hold has, by its clause, a smaller measure, so it has its true value. A call under a ruler that does not hold stands in the branch of an `if` that is not taken, so its value does not matter. The executable half of an `mbe` does not matter, because `return-last` gives its last argument. When no body calls one of the `Fi`, in the sense above, no measure is needed: each body, whose only calls of the `Fi` stand in executable halves that do not matter, defines its function outright. So adding the equations cannot make false anything about the functions that were there before.

**Why every run ends.** A runner evaluates a call only when it has evaluated the tests of every `if` above it and found the branch taken (`language.md`, section 4), and it never evaluates the executable half of an `mbe`. So the rulers of a call that it evaluates all hold, the clause of that call says that the measure falls, and no computation goes on for ever.

**A definition that ACL2 admits with another relation.** ACL2 lets a definition name a relation other than `o<`, with `:well-founded-relation` among its declarations. The relation `rel` must first be shown well founded on the objects that a recognizer `mp` accepts, by a theorem that ACL2 is given as a rule of the class `:well-founded-relation`. The theorem names a function `fn` that embeds those objects in the ordinals:

```
(and (implies (mp x) (o-p (fn x)))
     (implies (and (mp x) (mp y) (rel x y))
              (o< (fn x) (fn y))))
```

ACL2 also takes the form with no recognizer, `(and (o-p (fn x)) (implies (rel x y) (o< (fn x) (fn y))))`, and it lets a relation have one such rule only. For a measure `m`, ACL2's conjectures are then `(mp m)` and, for each recursive call, that under its tests `(rel m' m)` holds, where `m'` is the measure at the arguments of the call.

**Measures in the checker.** The proof entry uses `o<` for its obligations. For a definition that ACL2 admits with relation `rel` and measure `m`, the checker can use the embedded measure `(fn m)`:

- `(o-p (fn m))` follows from `(mp m)` and the first half of the theorem;
- for a call, `(mp m')` is an instance of `(mp m)`, and under the rulers `(rel m' m)` holds, so the second half of the theorem gives `(o< (fn m') (fn m))`.

The relation's theorem is available as a `defthm` statement. The checker's proof can cite its formula and give the embedded measure in its `by` entry.

ACL2 8.7 starts with two relations: `o<` on the objects `o-p` recognizes, and `l<` on those `lexp` recognizes. For `l<` its world holds no theorem of the name `well-founded-l<`. ACL2's source file `boot-strap-pass-2-b.lisp` quotes the theorem, `well-founded-l<`, with the embedding `ltoo`, from the book `ordinals/lexicographic-book.lisp` that is distributed with ACL2. A proof about a definition that ACL2 measured with `l<` takes the embedding from the statements of that book, or defines one of its own.

**Checked against ACL2.** The check defines a relation, proves the theorem above for it, and has ACL2 admit a definition with it. It records the recognizer, the relation and the measure that ACL2 stores for the definition, and ACL2's termination theorem, which has the form given. It computes the obligations of this section for the embedded measure, by the walk above, and ACL2 proves each of them from its own termination theorem and the theorem of the relation, with the definitions of the relation, the recognizer and the embedding disabled. ACL2 refuses a rule of the class without the first conjunct, a second rule for one relation, and a definition that names a relation with no rule. These are the forms `well-founded`, `stored-theorem`, `justification`, `termination` and `obligation` of `checks/expected/facts.txt`, and six of its forms `accepted` and `refused`.

### Constraints

An `encapsulate` declares functions `F1` to `Fk` with native ACL2 signatures and local witnesses. The number of inputs in each signature is its logical arity `Ni`. It gives theorem formulas `TERM1` to `TERMm` under names `NAME1` to `NAMEm`. See `formats.md`, section 4, for signatures and result positions. The checker admits the event when the following conditions hold.

1. each `Fi` is a new function name, and each `Ni` is an integer that is not negative;
2. each `NAMEj` is a new symbol;
3. each `TERMj` is a term, where, for this test, each `Fi` counts as a function in use with `Ni` arguments;
4. if `m` is not 0: the obligations below are proved, or the entry is `skip`, or the statement is in the library and is given.

It brings the `Fi` into use and adds each formula as a fact under its name. ACL2 establishes the formulas from the local witnesses in the event. The checker has its own witnesses from the proof entry.

**The obligations.** The `by` entry names a witness `Gi` for each `Fi`, in order and before the proofs. Each `Gi` is in use when the entry is read and has `Ni` arguments. The `Fi` are not in use then, so no witness is, or is defined with, one of them; nor are they while the proofs of the entry are checked, since its obligations name the witnesses and not the `Fi`. They come into use, with the formulas as facts, when the last of those proofs is checked or at the `skip`. The obligations are the clauses `(TERMj')` for each `j` in order, where `TERMj'` is `TERMj` with the name of every call of an `Fi` replaced by `Gi`, at any depth: in the arguments of calls, in the actuals of lambda applications and in the bodies of lambdas. Nothing inside a constant is replaced: a constant is data. A witness that is not yet a function is first defined by a `define` entry of the proofs, or introduced by a `choose` entry.

**Why the formulas may be assumed of functions with no definition.** The functions `Gi` exist and satisfy the formulas. So whatever functions are in use before the statement, there are functions for the `Fi` that make every formula true: the `Gi`. Any proof that uses the formulas is therefore a proof about some functions that exist, and a conclusion of it that does not mention the `Fi` does not depend on the choice. This is ACL2's principle for `encapsulate`: the local definitions of the book are the witnesses, and they are needed only to show that the constraint can be met.

### Choice

A `defchoose` gives `F`, `BOUND`, `FREE` and `BODY`. Its optional `:strengthen t` selects the strengthened axiom and determines a second list of free variables, `FREE2`. The checker admits the event when the following conditions hold.

1. `F` is a new function name;
2. `BOUND` is a list of one or more distinct variables, `FREE` is a list of distinct variables, and no variable is in both;
3. `BODY` is a term whose functions are in use and whose variables are all in `BOUND` or `FREE`;
4. `FREE2` is `NIL`, or a list of distinct variables, as many as `FREE` has, none of which is in `BOUND` or `FREE`.

To generate `FREE2`, visit the variables of `FREE` in order. Split each name into a prefix and its maximal trailing run of decimal digits. Interpret those digits as a number, using zero for an empty run. Use `V` for an empty prefix and prepend `V` if the prefix starts with `*` or `&`. Append consecutive decimal integers starting one above the number just read. Resolve candidates through the variable's package and its imports. If the variable comes from `COMMON-LISP`, use the package `ACL2` for that resolution. Take the first legal variable absent from `BOUND`, `FREE` and the part of `FREE2` already generated. This is `generate-variable-lst-simple` in ACL2's `other-events.lisp`, which uses `strip-final-digits` and `genvar`.

The checker brings `F` into use with as many arguments as `FREE` has variables and adds one fact under the name `F`. The event has no obligation. Let `call` be `(F x1 ... xn)` with the variables of `FREE`. For one bound variable the substitution `s` supplies `call`. For several it supplies `(mv-nth '0 call)`, `(mv-nth '1 call)` and so on in order.

- With one bound variable, `basic` is `(implies BODY BODY/s)`.
- With several, `basic` is `(if (true-listp call) (implies BODY BODY/s) 'nil)`.
- The literal for an ordinary `defchoose` is `basic`.
- For `:strengthen t`, let `call2` be `(F y1 ... yn)` with the variables of `FREE2`. Build `s2` from `call2` as `s` is built from `call`. In `BODY`, replace each variable of `FREE` with the variable of `FREE2` at the same position to obtain `BODY2`. Let `d1` be `(equal call call2)`, `d2` be `(if BODY/s (not BODY2/s) 'nil)` and `d3` be `(if BODY2/s2 (not BODY/s2) 'nil)`. The literal is `(if basic (if d1 d1 (if d2 d2 d3)) 'nil)`.

With `:strengthen t` and empty `FREE`, both calls are `(F)` and the strengthened literal remains as written above. A proof entry with `FREE2` equal to `NIL` supplies `basic`. In the zero-argument case it is equivalent to the strengthened formula because `(equal (F) (F))` is true.

The basic axiom says: if any values of the bound variables make the body true, the values that `F` gives do. The longer one, which ACL2 adds for `defchoose` with `:strengthen t`, says besides that `F` gives the same values wherever the same values make the body true. **Why it may be assumed:** fix an order of all objects in which every set that is not empty has a least member. Let `F` give the least value, or the least list of values, that makes the body true, and `NIL` where none does. That function satisfies both forms of the axiom. This is ACL2's principle for `defchoose`, and the argument uses the axiom of choice outside the logic, as ACL2's does. **Checked against ACL2:** for four `defchoose` events, with one and with two bound variables, each with and without `:strengthen t`, the axiom ACL2 stores is the literal above, once every lambda application in ACL2's axiom is replaced by its body with the actuals put for the formals. These are the forms `(choose NAME COMMON-LISP::T)` of `checks/expected/facts.txt`.

### Theorems and axioms

The checker admits `(defthm NAME TERM KEYWORD::RULE-CLASSES RULES)` when `NAME` is a new symbol and `TERM` is a term whose functions are in use. A `by` entry must prove the clause `(TERM)`. A theorem can also be admitted with `(skip)` or given at library exhaustion. The same formula becomes a fact for either allowed rule class. When a theorem has `KEYWORD::WELL-FOUNDED-RELATION`, ACL2 uses that theorem to recognize the relation in later recursive definitions. See [statement events](formats.md#4-statements).

The checker admits `(defaxiom NAME TERM KEYWORD::RULE-CLASSES COMMON-LISP::NIL)` when `NAME` is a new symbol and `TERM` is a term whose functions are in use. It adds the formula as a fact, with no obligation, and the verdict counts it: among the assumed if it is a statement of the book, and among the given facts if it is in the library.

### Reserved names

The checker admits `(defmacro NAME COMMON-LISP::NIL COMMON-LISP::NIL)` when `NAME` is new and is outside `COMMON-LISP`. It brings the name into use without adding a fact or function definition. A macro, constant, label, theory or single-threaded object occupies its name in ACL2. The exported event reserves that name. `sh checks/run.sh facts` checks the refusal of later declarations using a macro or constant name.

### A statement that repeats an earlier one

The checker admits a statement without further tests when the complete event has the same canonical text as an earlier statement of the library or book. It adds no fact, obligation or count. See [the canonical text rules in section 2](formats.md#2-the-text-of-a-datum).

### Entries of the proofs

A `define` entry uses the definition conditions above on its own ruler-extenders, formals and bodies. If some body calls a function of the entry, the next entry must prove its obligations by `by` or a count certificate, or discharge them with `(skip)`, which the verdict counts among the skipped.

`(lemma NAME PROOF L1 ... Ln)` is admitted when `NAME` is a new symbol, there is at least one literal, each literal is a term whose functions are in use, and `PROOF` proves the clause. It adds the clause as a fact. A lemma is never skipped: it is the proof's own claim.

A `choose` entry uses the choice conditions above, with the explicit `FREE2` supplied by the entry, and adds the resulting fact under the function name. It has no obligation and the verdict does not count it: its axiom may be assumed for the reason given for the statement.

A `choose` entry is how a proof meets a constraint that only a choice function meets, as that of a `defun-sk` is. ACL2 introduces the function of a `defun-sk` and its witness with an `encapsulate`, and proves the constraint, inside it, from a `defchoose` that is local to it; the exported constraint carries the formulas ACL2 retains. Its proof does what ACL2 did: a `choose` entry introduces a function by the `defchoose`, a `define` entry defines the other function from it where one is needed, the `by` entry names the two witnesses and proves the formulas from the axiom of choice (`EDGE-CASES.md`, entry 6.9).

The certificate can use local events from a book by stating its own definitions, lemmas and choices. A lemma requires a proof. A definition or a choice extends the theory by the same principle as the corresponding statement. Native `local` events in the program text supply proof support for admission by ACL2.

## 7. The library

The first input holds additional ACL2 statements that are taken as given unless the fourth input proves them. The initial-world library is supplied by the native initialization forms exported from ACL2. It provides existing Common Lisp functions such as `nth` and `expt`, along with their applicable facts. The ordinary library and book statements extend the initial world under the same name rules. See `spec/language.md`, section 6.

**What ACL2 starts with.** The world of ACL2 8.7, before it reads a book, holds 1,489 functions defined in logic mode, the 37 of the ground theory among them. Among the 1,489 are 40 cliques of more than one function, each of which has one definition record. The world also holds 162 functions in logic mode that have no definition and are not primitive. An `encapsulate` event introduced every one of them, and for 40 of them ACL2 stores no constraint. The library records them as constraints, with the formulas ACL2 stores as their constraints, which are the facts about them. 68 of the 162 have an attachment, a function that ACL2 runs in their place. An attachment is no part of the logic and becomes no statement (`language.md`, section 4). One of the 1,489 defined functions, `apply$-equivalence`, which `defun-sk` defines, has its equation in the constraint of the `encapsulate` that introduced its witness: it is a function in that constraint record and has no separate definition record (`EDGE-CASES.md`, entry 6.6).

**The order of the library.** A body may call only functions that are in use, so the definitions of the library stand in an order in which each comes after every function that its body calls. Such an order exists for the 1,489: the check places them all. No order could also put each definition after the functions that ACL2's own measure for it calls. ACL2 measures `len` by `acl2-count`, the body of `acl2-count` calls `length`, and the body of `length` calls `len`. For five definitions, `apply$` and `ev$` among them, ACL2 stores no measure at all, only the formals that a measure would depend on. The order of the definition records follows their bodies; a measure is given later, by the proof, from the functions then in use. These are the forms `count`, `measure` and `calls` of `checks/expected/facts.txt`.

A statement of the library is admitted when it meets every condition of its kind except the obligations. So a given statement is well formed: its names are new, its terms are terms, its symbols exist. What is not shown is that its recursion ends, that its constraint can be met, or that its theorem follows.

**The library's proofs.** The fourth input proves statements of the ordinary library in the same certificate format used for a book. Each statement with obligations is proved by a `by` or count entry, or is given by `skip` or by the end of the library's proofs. The checker uses the facts available at that statement. A name declared in the library or its proofs is in use for subsequent book statements and proofs. See [the order of checking](formats.md#7-the-order-of-checking).

The verdict counts what was given (`formats.md`, section 9). A statement is given because it came on the first input and the fourth does not prove it, and nothing in a book can change that (`formats.md`, section 5). When the fourth input proves every statement of the library that has obligations, and the library contains no axioms, the counts of the given are 0.

**Auditing the initial library.** The startup audit takes the native initialization forms whose contents `sh export/book.sh :library` verifies against ACL2's initial world. It checks the forms in order. Each proof has the preceding declarations and their established or given facts available. The target's facts enter the audit context after that target is admitted. The audit introduces occupied names from the startup source as it reaches their declarations. It uses the same proof entries and deduction rules as ordinary proof checking.

## 8. An example

`spec/example/statements.txt` contains the following theorem.

```lisp
(defthm ACL2::EQUAL-REFLEXIVE (COMMON-LISP::EQUAL ACL2::X ACL2::X)
  KEYWORD::RULE-CLASSES COMMON-LISP::NIL)
```

Its certificate in `spec/example/proofs.txt` has one form.

```lisp
(by (1 (0 1 1)))
```

The one operand of rule 1 is a term reference. It selects the current goal (`0`), its first literal (`1`) and the first argument of that literal (`1`). The selected term is `ACL2::X`. Reflexivity concludes the clause whose sole literal is the equality of `ACL2::X` with itself. That conclusion is included in the goal.

The same theorem can use a symbol table. In `(by (11 (ACL2::X) (1 -1)))`, `11` introduces the table and `-1` denotes its first symbol in the term position of rule 1.

To check the first proof with both library fields empty, run from the repository root.

```sh
. compiler/frame.sh
{
    frame_field spec/ground.txt
    frame_size 0
    frame_field spec/example/statements.txt
    frame_field spec/example/proofs.txt
    frame_size 0
} | build/compiler/checker
```

Run `sh checker/test-cases.sh spec/example` to check the example on all
three execution paths. On 2026-12-05 at 10:49 +0200, the compiled checker,
the checker on the reference runner and the JavaScript checker each gave
`accepted`.

To check the symbol-table variant, put `(by (11 (ACL2::X) (1 -1)))` in a
file and pass its path to the third `frame_field` in the command above.
On 2026-12-05 at 10:57 +0200, each of the three checkers also accepted that
certificate.

## 9. The argument for the verdict

### Step 1. Reading and resolution

Each legal datum has one reading in its current package. A proof form has a fixed head and a finite list of data. The pending statement determines how `by` partitions its operands. A `c` form partitions at the next negative integer after a selector. Within a proof, the first element distinguishes a symbol-table proof, a single tagged deduction and a list of deductions. The position of an operand determines whether its integer is a tag, a citation, an index or an alias. These decisions are specified in `formats.md`, sections 1, 2 and 6.

Proof-local expansion uses a checked table of symbols and paths into clauses that already have ordinary term syntax. The goal clause is formed from the checked statement, lemma or obligation. The checker can use the goal's terms as operands while its truth remains to be established. Each positive reference points to an earlier outer deduction of the same proof. Every expanded operand is checked in its required position, preserving the language's restrictions on variables, functions and arities.

### Step 2. Symbol existence and identity

For a symbol of home package `P` and name `N`, the checker establishes that `P` is accessible and that it imports no other symbol of name `N`. This includes every symbol in a proof-local symbol table, even if the proof never uses it. By `symbol-package-name-intern-in-package-of-symbol` and `symbol-name-intern-in-package-of-symbol`, interning `N` in `P` gives a symbol with that home and name. By `intern-in-package-of-symbol-symbol-name`, that symbol is unique. In a bare occurrence, the current package's import selects the existing symbol when it imports that name. The startup declarations satisfy the same properties.

Proof aliases select symbols already read, and references and substitutions only reuse terms. Computation can intern a symbol in a declared package, including a hidden one, or obtain the witness of a declared open package. An import exists by its package declaration. A symbol that takes its name in its own package exists by the symbol rules, and the witness name is excluded from imports by section 6. The argument for admitting packages in that section makes these properties hold for all the declarations together. See `spec/language.md`, sections 2 to 4.

### Step 3. Ground facts

The claim uses the startup theory of `spec/ground.txt`. The axioms and package facts have ACL2's formulas, the ground equations come from ACL2's definitions, and the built-in clauses of ACL2's prover supply the assumptions about `acl2-count`. On 2026-12-03, `sh checks/run.sh ground` compared the startup source with ACL2 8.7 and checked its facts, as described in section 3. The verdict's logical interpretation is relative to that startup theory.

A named citation retrieves an available fact of that name. An indexed citation retrieves the clause of the indicated ground theorem or axiom. Flattening a top-level `COMMON-LISP::OR` represents the same disjunction. This index is fixed by the ground input and is independent of the ordinary declarations made afterward. The assumptions of ACL2's initial world and the facts admitted before a proof are the starting clauses for that proof.

### Step 4. Deductions and the goal

Take the outer deductions in order. For each one, argue by induction on its finite tree of nested premises. A citation brings in an available true clause. A relative reference uses the induction hypothesis on an earlier outer deduction. The nested premises use that same context and supply true clauses to their enclosing rule. Thus the soundness arguments of section 5 apply at every node.

Rule 0 establishes the goal by simultaneous instantiation and inclusion. Rule 1 gives an equality of a term with itself. Rules 2 and 12 instantiate universally true premises, and rule 3 uses inclusion. Rules 4 and 10 eliminate one pair of complementary occurrences. Rules 5 and 9 replace equal terms in the chosen direction, retaining the side conditions. Any contraction preserves the disjunction of the resulting literals. Rule 6 uses the meaning of lambda application, rule 7 uses the equality justified in step 5, and rule 8 uses the two established prerequisites and the well-foundedness of `o<` on ACL2 ordinals.

After the last outer deduction the checker applies inclusion once more. This proves the obligation or lemma even when the last clause has a different order or fewer or repeated literals. Both inclusion and contraction inspect exact literals.

### Step 5. Primitive computation

A constant denotes the object represented by its datum. Integers are given by 0, 1, addition and negation, fractions by their numerators and reciprocals of their denominators, and complex rationals by `complex` of their parts. Characters come from their codes, strings from their lists of characters, symbols from the interning in step 2, and conses from their parts.

The values in the table of `spec/language.md`, section 3, follow the axioms about these objects, including the `completion-of-` axioms for arguments outside the guards. The rule checks the evaluator restrictions of section 4 of that document. Two computations follow facts that ACL2's evaluator uses directly. `bad-atom<=` gives `NIL` on data, and `intern-in-package-of-symbol` at a hidden symbol uses the declared imports. Section 10 gives the ACL2 checks for these facts. The conclusion of rule 7 equates the call with its computed object.

### Step 6. Admission and count certificates

Each published clause is a startup fact, a clause obtained by proof, or a fact installed by the admission rules of section 6. A pending statement's formula or defining equation becomes available as a fact only when its admission finishes. A constraint can use only previously admitted witness functions. A choice function exists by the choice principle. A definition with proved termination obligations exists by the definitional principle. Its equation therefore extends the theory conservatively over the previously interpreted functions. The same reasoning applies to local entries.

For a count entry, selecting a formal supplies the very measure that a `by` entry with the same selector would supply. Each cited ground clause is true, and substituting the selected formal for `ACL2::X` preserves truth. Inclusion gives each ordinary termination obligation, in order and with the same clause-generation checks as `by`. Reusing the last citation proves each remaining obligation by the same argument. A sequence of selectors gives a sequence of such admissions. None gains access to a later definition's equations.

A skip of a book statement or local definition and each ordinary book axiom contribute to the verdict counts. An ordinary library axiom, a skip of a library statement and each obligation-bearing statement reached at fresh library exhaustion are counted as given. An `end` or `fail` form cannot give a positive verdict. A repeated statement introduces no additional facts.

### Step 7. Size checks and progress

Within each `by` or `lemma` proof, the conclusion budget charges citations and computed conclusions at their specified sizes, including nested deductions. A relative reference reuses a checked clause and spends no additional room. After contraction the charge is the size of the retained literals. These rules only restrict which sound deductions can finish checking.

The resolved operand budget counts each occurrence selected by a reference at its full tree size. The checks for temporary instances bound clause or term construction before contraction, substitution into cut and rewrite side conditions, and construction of the induction cases. The beta and computation rules check the output equality against the remaining conclusion budget. A deduction that passes these checks still has to satisfy the exact term, matching and inclusion conditions of its rule.

The termination budget bounds the sum of sizes of the distinct clauses for a definition, for both kinds of proving entry. A `c` entry checks direct inclusion of the ground clauses and spends no proof room. Omitting an identical obligation leaves the same obligations to be established. Exceeding a bound rejects the entire entry, so no fact from that entry can rely on a partial construction or an unchecked obligation.

The reader and the nested-premise checks traverse finite input. Term references lead to already resolved terms. A count selector is consumed only for a pending definition, so even a large repetition count can be checked against a finite sequence of definitions. The termination walk traverses body syntax and builds obligations for calls without running those calls. These progress properties use the input and deduction structure. The size bounds restrict expansion, and atom sizes leave the cost of arithmetic and byte processing dependent on the data.

### Conclusion

Induct on the admission order of `formats.md`, section 7. Before each entry, the available facts follow from the startup theory, the admitted extensions and the assumptions already counted. In an `accepted` verdict all four counts are zero. Every proved obligation holds by steps 1 to 7, and the admissible extensions preserve each earlier interpretation as described in section 6. Every theorem of the library and book therefore holds in the stated theory. A `provisional` verdict establishes the same implication with the counted assumptions added.

## 10. ACL2 Core and ACL2

ACL2 is the definition of ACL2. ACL2 Core follows what ACL2 does: its axioms, its evaluator, and the tests it makes before it admits an event. `EDGE-CASES.md`, at the root of the repository, lists every place found where what ACL2 does goes beyond, falls short of or differs from what its axioms say: for each, what ACL2 Core does, and where ACL2 Core does not follow ACL2, why. `sh checks/run.sh` confirms every entry. The places that wait on a decision are under "Undecided" in `PLAN.md`.

Four of those places bear on the claim of section 1, because there ACL2 computes and proves theorems with a fact that none of its axioms states, and ACL2 Core does the same:

1. **`bad-atom<=` on data is `NIL`** (`EDGE-CASES.md`, entry 1.1). The axioms order only the objects that are not data.
2. **`COMMON-LISP` imports nothing** (entry 1.2). ACL2's source says that it "pretends that no symbols are imported" into that package; the ground theory states it as its record for the `COMMON-LISP` package.
3. **A hidden package imports what its statement declares** (entry 1.3). ACL2 states no axiom about a hidden package, but its evaluator interns at a symbol of one from the imports it keeps. By section 6, every package of an input, the hidden ones among them, can import what it declares.
4. **The conses are well founded** (entry 9.6). ACL2's prover takes 23 clauses about `acl2-count` as true with no proof, and admits `acl2-count` with its proof of termination skipped; the ground theory holds the 23 as facts (section 3).

## 11. What each mechanism buys

| Mechanism | What it costs | What it gives the certificate |
|---|---|---|
| Proof entry words and numeric rule tags | A form reader and a dispatch by entry and deduction kind. | Package-independent proof vocabulary and compact deductions. |
| Restricted datum spelling and canonical layout | Validation of atom spellings, separators and package-qualified names. | A common interpretation of the bytes and one representation for comparing canonical events. |
| Whitespace and line comments | A reader that tracks strings, bars and character bytes. | Layout across lines and room for annotations. |
| Bare symbols | The current package, imports and the symbol existence check. | A short spelling in contexts with a declared current package. |
| The ground theory as startup source | A shared set of ACL2 declarations and facts. | A common initial context, including the indexed clauses cited by proofs and count certificates. |
| ACL2's prover facts and built-in clauses | Additional clauses checked as described in section 3. | Facts about the primitives and the ordinality and decrease of `acl2-count`. |
| Clauses | Lists of literals with an interpretation as a disjunction. | Explicit side conditions and case analysis. |
| Relative citations and nested premises | A context of earlier outer conclusions and an ordered traversal of premises. | Reuse within a proof and small deductions composed directly as operands. |
| Indexed ground citations | An ordinal position for each ground theorem and axiom. | Short citations of frequently used ground facts. |
| Term references and symbol tables | An expansion pass at term and substitution positions. | Reuse of terms already present in goals and deductions and short names within one proof. |
| Explicit literal and argument positions | Checks for each pivot, correspondence and path. | A single selected match, cut or replacement for each written position. |
| Matching and reflexivity | One-way matching with consistent variable bindings and a dedicated equality rule. | Direct applications of an instance of a fact or the equality of a term with itself. |
| Contraction and weakening | Structural membership checks and a fixed first-occurrence order for contraction. | Shorter clauses, with explicit reordering and repetition available when positions matter. |
| `defun`, `mutual-recursion` and ruler extenders | Ordered definitions and ACL2's termination walk. | Native equations justified by a measure that decreases on recursive calls. |
| Measures in `by` and count certificates | One measure per function, or an indexed `ACL2::ACL2-COUNT` measure with ground clauses. | Explicit termination evidence, including repeated uses of the same ground derivations. |
| `define`, `lemma` and `choose` entries | Local admissions in the same space of names as statements. | Proofs can introduce helper functions and facts as they are needed. |
| Function names as witnesses | A local `define` or `choose` when a witness function needs to be introduced. | Witness obligations that replace function names, including names inside lambda bodies. |
| Strengthened choice and `FREE2` | ACL2's choice option, or an explicit second variable list in a proof entry. | The strengthened choice axiom as stated in section 6. |
| `true-listp`, `mv-nth` and `zp` in the ground theory | Three definitions in the startup source. | The choice axiom for several bound variables. |
| `defmacro` reservations and ACL2's special names | A table of occupied names and the variable checks. | ACL2's name and variable restrictions. |
| Hidden `defpkg` | An ACL2 package declaration with a visibility setting. | The import information for existing symbols of a hidden package. |
| Repeated statement recognition | Comparison of complete canonical events. | One admission and set of obligations for repeated copies of an event. |
| `skip` and separate library proofs | An entry form and verdict counts for obligations supplied as assumptions. | A provisional verdict when an obligation is skipped or a library statement is given. |
| `end`, `fail` and rejection locations | An explicit failure form for each of the two location kinds. | A certificate can request rejection at a pending statement or at the form itself. |
| Tree-size budgets | Size calculations on resolved operands, prospective instances, conclusions and termination clauses. | Checkable bounds on expansion and deterministic failures at a proof form. |
