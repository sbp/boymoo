# The logic

This document defines what a checker checks: the facts it starts from, the eight rules by which a proof derives new facts, the conditions under which each statement is admitted, and what a verdict means. [`language.md`](language.md) defines data, terms and statements, and [`formats.md`](formats.md) the text of the inputs and of the verdict.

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

The ground theory is built into the initial world that each checker holds before reading its four inputs. Its package declarations, function definitions and axioms use ACL2's names and formulas. Its primitive arities and special Common Lisp names are data. On 2026-12-03, `sh checks/run.sh ground` matched the 192 source forms against ACL2 8.7, enumerated 84 axioms and proved 41 facts and 23 built-in clauses. See [the startup source](ground.txt).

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

A proof is a sequence of steps. Each step applies one rule to the conclusions of earlier steps, its **premises**, and to the data that the step writes, and has a clause as its **conclusion**. If a condition of the rule does not hold, the step fails. Every term that a step writes must be a term (`language.md`, section 5).

There are eight rules. `C` and `D` stand for clauses, and `++` joins two lists of literals.

| | Rule | Premises | Data | Conclusion |
|---|---|---|---|---|
| 1 | `fact` | none | a name | the clause of the fact with that name |
| 2 | `instantiate` | `C` | a substitution `s` | `C` with `s` applied to every literal |
| 3 | `subsume` | `C` | the literals of a clause `D` | `D` |
| 4 | `cut` | `(a . R1)` and `((not a) . R2)` | none | `R1 ++ R2` |
| 5 | `substitute` | `((equal a b) . R1)` and `C` | a place in `C` | `C` with the term at that place, which is `a`, replaced by `b`; then `++ R1` |
| 6 | `beta` | none | a lambda application `t` | `((equal t body'))`, where `body'` is the body with the actuals put for the formals |
| 7 | `compute` | none | a call `t` of a primitive on constants | `((equal t 'v))`, where `v` is the value of the call |
| 8 | `induct` | two clauses, given below | a formula, a measure, substitutions | the clause of the formula |

For each rule: its conditions, and why its conclusion is true whenever its premises are. "True" means true as section 2 defines it, for the functions in use, whatever functions satisfy the facts.

**1. `fact`.** The name must be the name of a fact at this step (section 4). *Sound* because every fact is an axiom, or follows from the facts before it (section 9).

**2. `instantiate`.** The data is a list of pairs `(v t)`: the `v` are distinct variables and the `t` are terms. *Sound* because a clause claims something for every value of its variables, and so for the values of the terms `t`. Nothing is captured, since the body of every lambda is closed.

**3. `subsume`.** Every literal of `C`, other than the constant `'nil`, must be among the literals of `D`. This one rule weakens a clause, reorders it, removes a repeated literal, and removes a literal `'nil`. *Sound* because under any values some literal of `C` is not `NIL`; it is not the constant `'nil`; so it is a literal of `D`.

**4. `cut`.** The first literal of the second premise must be `(not a)`, where `a` is the first literal of the first premise, and `not` is the function of the ground theory. *Sound*: take any values. If `a` is `NIL`, the first premise gives a literal of `R1` that is not `NIL`. If `a` is not `NIL`, then `(not a)` is `NIL` by the definition of `not`, and the second premise gives a literal of `R2`.

**5. `substitute`.** The first literal of the first premise must be a call of `equal`, on `a` and `b`. The place is a number `I`, which picks the `I`-th literal of `C`, and then zero or more numbers, each of which picks an argument of a call or an actual of a lambda application. A place never enters a constant, the body of a lambda, or the position of a function, and a number that picks nothing fails. The term at the place must be exactly `a`. *Sound*: take any values. If a literal of `R1` is not `NIL`, the conclusion holds. Otherwise `a` and `b` have the same value, and a function gives the same value on the same arguments, so the literal has the same value after the replacement as before; and `C` holds.

**6. `beta`.** The data must be a lambda application. *Sound* because that is what a lambda application means in ACL2's logic: it is how ACL2 gives meaning to `let`.

**7. `compute`.** The data must be a call `(f 'c1 ... 'cn)` of a primitive function of `n` arguments on constants, and not one of the calls that are not computed (`language.md`, section 4). `v` is the value that the table of `language.md`, section 3, gives. *Sound* because that value is the one the axioms fix (section 9, step 5). This rule is also how a proof obtains the axiom of a declared package: `(compute (pkg-imports '"NAME"))`.

**8. `induct`.** The data is a term `phi`, a term `m`, and a list of substitutions `s1`, ..., `sk`, where `k` may be 0. Write `t/s` for a term `t` with a substitution `s` applied. The two premises must be exactly these clauses:

1. `((o-p m))`: the measure is an ordinal.
2. `((not (if (o< m/s1 m) phi/s1 't)) ... (not (if (o< m/sk m) phi/sk 't)) phi)`: `phi` holds if it holds at every one of the `k` substitutions at which the measure is smaller.

The conclusion is `(phi)`. *Sound*: this is ACL2's principle of induction with a single case. It rests on one fact outside the logic, which ACL2 rests on too: among the objects that `o-p` recognizes, which are the ordinals below ε<sub>0</sub>, there is no infinite sequence that descends by `o<`. Suppose `phi` were `NIL` under some values. Among all such values, take some for which the value of `m` is least; one exists, because every value of `m` is an ordinal by the first premise. By the second premise, some literal `(not (if (o< m/si m) phi/si 't))` is not `NIL` under those values, so `(o< m/si m)` is not `NIL` and `phi/si` is `NIL`. Then `phi` is `NIL` under the values that give each variable the value of what `si` puts for it, and under those the value of `m` is smaller. That contradicts the choice.

ACL2 states its principle with several cases, each with a test and its own substitutions and with the measure shown to decrease under the test. A proof in that form is turned into this one by a case split inside the proof of the second premise.

**Why these eight.** `fact` brings in what is known, `instantiate` and `substitute` are the two rules of equality and variables, `subsume` and `cut` are the propositional rules, `beta` gives the meaning of the one binding form, `compute` gives the values of the primitives on constants, and `induct` is the only rule that is not a rule of first-order logic. Every other step of reasoning, such as modus ponens, case analysis, the symmetry of `equal` and the opening of a definition, is a short sequence of these. Larger steps are the work of the last step of `PLAN.md`, where each is to be justified by a proof in these eight.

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

The checker admits a hidden `defpkg` under conditions 2 to 6 of an ordinary package declaration when `NAME` is a nonempty string and the package is new. It retains the imports for evaluation of `intern-in-package-of-symbol` on existing symbols of the package. The declaration adds no package axiom. A later ordinary `defpkg` with the same name and imports opens the package. The reader rejects a literal reference to the package while it is hidden. See [the symbol rules](language.md#2-symbols-and-packages).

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

**The obligations of termination.** They are ACL2's measure conjectures. The entry `(measure F1 M1 ... Mk)` gives a **measure** for each function: `Mi` is a term whose variables are among `FORMALSi` and whose functions are in use when the entry is read. The `Fi` are not yet in use then, so no measure calls one of them. The obligations are clauses, in this order: first `((o-p Mi))` for each `i` in order; then, for each `i` in order, one clause for each call that the following walk of `BODYi` records, in the order in which it records them. A clause that is the same as an earlier one is left out, and does not count toward the budget of `formats.md`, section 8.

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

The relation's theorem is available as a `defthm` statement. The checker's proof can cite its formula and give the embedded measure in its `measure` entry.

ACL2 8.7 starts with two relations: `o<` on the objects `o-p` recognizes, and `l<` on those `lexp` recognizes. For `l<` its world holds no theorem of the name `well-founded-l<`. ACL2's source file `boot-strap-pass-2-b.lisp` quotes the theorem, `well-founded-l<`, with the embedding `ltoo`, from the book `ordinals/lexicographic-book.lisp` that is distributed with ACL2. A proof about a definition that ACL2 measured with `l<` takes the embedding from the statements of that book, or defines one of its own.

**Checked against ACL2.** The check defines a relation, proves the theorem above for it, and has ACL2 admit a definition with it. It records the recognizer, the relation and the measure that ACL2 stores for the definition, and ACL2's termination theorem, which has the form given. It computes the obligations of this section for the embedded measure, by the walk above, and ACL2 proves each of them from its own termination theorem and the theorem of the relation, with the definitions of the relation, the recognizer and the embedding disabled. ACL2 refuses a rule of the class without the first conjunct, a second rule for one relation, and a definition that names a relation with no rule. These are the forms `well-founded`, `stored-theorem`, `justification`, `termination` and `obligation` of `checks/expected/facts.txt`, and six of its forms `accepted` and `refused`.

### Constraints

An `encapsulate` declares functions `F1` to `Fk` with native ACL2 signatures and local witnesses. The number of inputs in each signature is its logical arity `Ni`. It gives theorem formulas `TERM1` to `TERMm` under names `NAME1` to `NAMEm`. See `formats.md`, section 4, for signatures and result positions. The checker admits the event when the following conditions hold.

1. each `Fi` is a new function name, and each `Ni` is an integer that is not negative;
2. each `NAMEj` is a new symbol;
3. each `TERMj` is a term, where, for this test, each `Fi` counts as a function in use with `Ni` arguments;
4. if `m` is not 0: the obligations below are proved, or the entry is `skip`, or the statement is in the library and is given.

It brings the `Fi` into use and adds each formula as a fact under its name. ACL2 establishes the formulas from the local witnesses in the event. The checker has its own witnesses from the proof entry.

**The obligations.** The entry `(witness F1 G1 ... Gk)` names, for each `Fi`, a function `Gi` that is in use when the entry is read and has `Ni` arguments. The `Fi` are not in use then, so no witness is, or is defined with, one of them; nor are they while the proofs of the entry are checked, since its obligations name the witnesses and not the `Fi`. They come into use, with the formulas as facts, when the last of those proofs is checked or at the `skip`. The obligations are the clauses `(TERMj')` for each `j` in order, where `TERMj'` is `TERMj` with the name of every call of an `Fi` replaced by `Gi`, at any depth: in the arguments of calls, in the actuals of lambda applications and in the bodies of lambdas. Nothing inside a constant is replaced: a constant is data. A witness that is not yet a function is first defined by a `define` entry of the proofs, or introduced by a `choose` entry.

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

The checker admits `(defthm NAME TERM KEYWORD::RULE-CLASSES RULES)` when `NAME` is a new symbol, `TERM` is a term whose functions are in use, and either the entry `(theorem NAME)` is followed by a proof of the clause `(TERM)`, or the entry is `(skip NAME)`, or the statement is in the library and is given. The same formula becomes a fact for either allowed rule class. When a theorem has `KEYWORD::WELL-FOUNDED-RELATION`, ACL2 uses that theorem to recognize the relation in later recursive definitions. See [statement events](formats.md#4-statements).

The checker admits `(defaxiom NAME TERM KEYWORD::RULE-CLASSES COMMON-LISP::NIL)` when `NAME` is a new symbol and `TERM` is a term whose functions are in use. It adds the formula as a fact, with no obligation, and the verdict counts it: among the assumed if it is a statement of the book, and among the given facts if it is in the library.

### Reserved names

The checker admits `(defmacro NAME COMMON-LISP::NIL COMMON-LISP::NIL)` when `NAME` is new and is outside `COMMON-LISP`. It brings the name into use without adding a fact or function definition. A macro, constant, label, theory or single-threaded object occupies its name in ACL2. The exported event reserves that name. `sh checks/run.sh facts` checks the refusal of later declarations using a macro or constant name.

### A statement that repeats an earlier one

The checker admits a statement without further tests when the complete event has the same canonical text as an earlier statement of the library or book. It adds no fact, obligation or count. See [the canonical text rules in section 2](formats.md#2-the-text-of-a-datum).

### Entries of the proofs

A `define` entry uses the definition conditions above on its own ruler-extenders, formals and bodies. If some body calls a function of the entry, the next entry must be its `measure`, with proofs of its obligations, or its `skip`, which the verdict counts among the skipped.

`(lemma NAME L1 ... Ln)` is admitted when `NAME` is a new symbol, there is at least one literal, each literal is a term whose functions are in use, and the proof that follows proves the clause. It adds the clause as a fact. A lemma is never skipped: it is the proof's own claim.

A `choose` entry uses the choice conditions above, with the explicit `FREE2` supplied by the entry, and adds the resulting fact under the function name. It has no obligation and the verdict does not count it: its axiom may be assumed for the reason given for the statement.

A `choose` entry is how a proof meets a constraint that only a choice function meets, as that of a `defun-sk` is. ACL2 introduces the function of a `defun-sk` and its witness with an `encapsulate`, and proves the constraint, inside it, from a `defchoose` that is local to it; the exported constraint carries the formulas ACL2 retains. Its proof does what ACL2 did: a `choose` entry introduces a function by the `defchoose`, a `define` entry defines the other function from it where one is needed, the `witness` entry names the two, and the proofs derive the formulas from the axiom of choice (`EDGE-CASES.md`, entry 6.9).

The certificate can use local events from a book by stating its own definitions, lemmas and choices. A lemma requires a proof. A definition or a choice extends the theory by the same principle as the corresponding statement. Native `local` events in the program text supply proof support for admission by ACL2.

## 7. The library

The first input holds additional ACL2 statements that are taken as given unless the fourth input proves them. The initial-world library is supplied by the native initialization forms exported from ACL2. It provides existing Common Lisp functions such as `nth` and `expt`, along with their applicable facts. The ordinary library and book statements extend the initial world under the same name rules. See [names and statements](language.md#6-statements).

**What ACL2 starts with.** The world of ACL2 8.7, before it reads a book, holds 1,489 functions defined in logic mode, the 37 of the ground theory among them. Among the 1,489 are 40 cliques of more than one function, each of which has one definition record. The world also holds 162 functions in logic mode that have no definition and are not primitive. An `encapsulate` event introduced every one of them, and for 40 of them ACL2 stores no constraint. The library records them as constraints, with the formulas ACL2 stores as their constraints, which are the facts about them. 68 of the 162 have an attachment, a function that ACL2 runs in their place. An attachment is no part of the logic and becomes no statement (`language.md`, section 4). One of the 1,489 defined functions, `apply$-equivalence`, which `defun-sk` defines, has its equation in the constraint of the `encapsulate` that introduced its witness: it is a function in that constraint record and has no separate definition record (`EDGE-CASES.md`, entry 6.6).

**The order of the library.** A body may call only functions that are in use, so the definitions of the library stand in an order in which each comes after every function that its body calls. Such an order exists for the 1,489: the check places them all. No order could also put each definition after the functions that ACL2's own measure for it calls. ACL2 measures `len` by `acl2-count`, the body of `acl2-count` calls `length`, and the body of `length` calls `len`. For five definitions, `apply$` and `ev$` among them, ACL2 stores no measure at all, only the formals that a measure would depend on. The order of the definition records follows their bodies; a measure is given later, by the proof, from the functions then in use. These are the forms `count`, `measure` and `calls` of `checks/expected/facts.txt`.

A statement of the library is admitted when it meets every condition of its kind except the obligations. So a given statement is well formed: its names are new, its terms are terms, its symbols exist. What is not shown is that its recursion ends, that its constraint can be met, or that its theorem follows.

**The library's proofs.** The fourth input proves statements of the ordinary library in the same certificate format used for a book. Each statement with obligations has a `theorem`, `measure` or `witness` entry with its proofs, or is given by `skip` or by the end of the library's proofs. The checker uses the facts available at that statement. A name declared in the library or its proofs is in use for subsequent book statements and proofs. See [the order of checking](formats.md#7-the-order-of-checking).

The verdict counts what was given (`formats.md`, section 9). A statement is given because it came on the first input and the fourth does not prove it, and nothing in a book can change that (`formats.md`, section 5). When the fourth input proves every statement of the library that has obligations, and the library contains no axioms, the counts of the given are 0.

**Auditing the initial library.** The startup audit takes the native initialization forms whose contents `sh export/book.sh :library` verifies against ACL2's initial world. It checks the forms in order. Each proof has the preceding declarations and their established or given facts available. The target's facts enter the audit context after that target is admitted. The audit introduces occupied names from the startup source as it reaches their declarations. It uses the same proof entries and step rules as ordinary proof checking.

## 8. An example

[`example/statements.txt`](example/statements.txt) holds one statement, the theorem `(equal x x)`, and [`example/proofs.txt`](example/proofs.txt) proves it from the ground theory. Here are its steps, with the conclusion a checker computes for each, in ACL2's usual print.

| Step | Text | Conclusion |
|---|---|---|
| 1 | `(fact "non-nil-true")` | `((equal x 'nil) x)` |
| 2 | `(instantiate 1 ((x (equal x x))))` | `((equal (equal x x) 'nil) (equal x x))` |
| 3 | `(fact "equal-same")` | `((equal (equal x x) 't))` |
| 4 | `(substitute 3 2 1 1)` | `((equal 't 'nil) (equal x x))` |
| 5 | `(compute (equal 't 'nil))` | `((equal (equal 't 'nil) 'nil))` |
| 6 | `(substitute 5 4 1)` | `('nil (equal x x))` |
| 7 | `(subsume 6 (equal x x))` | `((equal x x))` |

Step 4 replaces the first argument of the first literal of step 2 using the equality of step 3. Step 6 replaces the entire first literal of step 4. Step 7 drops the literal `'nil`. The last conclusion is the theorem's clause, so the checker gives `accepted` with an empty library. The facts check has ACL2 prove each of the seven conclusions and records `(accepted "example step N")` in `checks/expected/facts.txt`.

## 9. The argument for the verdict

The claim of section 1 follows from seven steps. Each can be attacked on its own.

**Step 1. An input has one reading.** A form is a word and data, and ends where its outermost parenthesis closes (`formats.md`, section 1); each text of a datum is the text of one datum, given the packages declared and the current package (`formats.md`, section 2). So two checkers that are given the same bytes hold the same statements and the same steps. A reader who looks at a statement sees what the checker sees, given the current package and what it imports; the canonical text of the statement, which the canonicaliser writes, shows every symbol with its package.

**Step 2. Every symbol a checker holds is an object, and the checker knows its name and its package.** A symbol reaches a checker in three ways.

- *It is written in a form.* The reader resolves a bare name using the current package and its imports. For a symbol whose package and name are `P` and `N`, `P` must be accessible to the ACL2 reader and its imports contain no other symbol named `N`. By `symbol-package-name-intern-in-package-of-symbol` and the imports of `P`, interning `N` in `P` gives a symbol whose package name is `P`. By `symbol-name-intern-in-package-of-symbol` its name is `N`. By `intern-in-package-of-symbol-symbol-name` there is one such symbol. The text `P::N` denotes that object. See [the symbol rules](language.md#2-symbols-and-packages).
- *It is in the ground theory.* The initial package declarations establish the same symbol properties.
- *`compute` made it.* Only `intern-in-package-of-symbol` and `pkg-witness` give a symbol that is not `T`, `NIL` or part of an argument. The first is computed only for a symbol of a package that is declared, openly or as a hidden package, and gives an import of that package, which exists because an admitted package declaration lists existing imports, or a symbol of the package with a name it does not import, which exists by the rule of existence. The second is computed only for a package that is declared openly, whose imports have no symbol named `ACL2-PKG-WITNESS`, or, for an argument that is not a string, gives `ACL2::ACL2-PKG-WITNESS`.

Without the rule, a checker could be given `P::N` where `P` imports a symbol `Q::N`. ACL2's axioms say that interning `N` in `P` gives `Q::N`, so no object has the package name `P` and the name `N`. A checker that held `P::N` as an object apart from `Q::N` would compute `(equal 'P::N 'Q::N)` to `NIL` and `(symbol-package-name 'P::N)` to `"P"`, and from those and the axioms it would derive `NIL`. The rule does not rest on who wrote the declarations: it is applied to every symbol against the declarations that the same input makes, and section 6 shows that any declarations that are admitted can be assumed.

**Step 3. Every fact of the ground theory is one that ACL2 holds.** The axioms and package facts have ACL2's names and formulas. The 37 functions have ACL2's definitions. The 23 built-in clauses come from ACL2's `*initial-built-in-clauses*`. The ground check has ACL2 prove each of those clauses and each of the 41 other facts as a formula. It also checks the occupied names and special symbols and compares the startup source in `ground.txt` with the initial world. The import list of `COMMON-LISP` is discussed in section 10.

**Step 4. Each rule gives a true conclusion from true premises.** Section 5 argues this for each of the eight. Two things are used from outside: that a lambda application means its body with the actuals put for the formals, and that `o<` is well founded on the ordinals that `o-p` recognizes. ACL2's logic rests on both. The built-in clauses of step 3 add a third thing that ACL2's logic rests on and no axiom states: that the conses are well founded.

**Step 5. `compute` gives the value the axioms fix.** A constant stands for the object it writes: an integer for itself, built from 0 and 1 by `binary-+` and `unary--`; a fraction for its numerator times the reciprocal of its denominator; a complex rational for `complex` of its parts; a character for `code-char` of its code; a string for `coerce` of the list of its characters; a symbol for the interning of step 2; a cons for `cons` of its parts. For each primitive, the value in the table of `language.md` is the one that ACL2's axioms give to such objects: the axioms named `completion-of-` give the values outside the guards, and the rest are the arithmetic of the rationals and of the complex rationals, the pairing of characters with codes, the pairing of strings with lists of characters, and the axioms about symbols. The calls that ACL2's evaluator refuses are not computed. In two places the value rests on what ACL2 does and not on an axiom: `bad-atom<=` on data, for which ACL2's evaluator gives `NIL`, and `intern-in-package-of-symbol` at a symbol of a hidden package, which ACL2's evaluator computes from the imports it keeps; ACL2 proves theorems by both (section 10). For the second, step 6 shows that every package of an input, a hidden one among them, can import what it declares while the axioms hold. The check records ACL2's own value for 157 calls, and they are the table's. That a checker's own arithmetic is right is a matter of its code, which is why two checkers are to be written apart and compared.

**Step 6. Each admission adds only what can be assumed.** Section 6 argues it for each kind. The packages of an input, the hidden ones among them, can all be as declared, together, with ACL2's axioms about symbols true of them. A name reservation and a repeated statement add no fact. A definition whose obligations are proved has a function that satisfies it; a constraint whose witnesses are shown is met by them; a choice axiom, of a statement or of an entry of the proofs, is met by a least-value function. In each of those three the functions that were there before keep their meaning, so nothing about them becomes provable that was not already true of them. Whatever is admitted without its obligation, by `skip`, by `defaxiom` or as a given statement of the library, is counted.

**Step 7. The checker's bookkeeping lets nothing else in.** A fact enters the table in the seven ways of section 4 and no other. Names are never reused, so the name on a `fact` step means one fact. A term is checked before it is used, so no step reasons about a function that is not in use or a call with the wrong number of arguments. `QUOTE` names no function, so a list that begins with it is always a constant, although `QUOTE` alone may be a variable; `T`, `NIL` and the keywords name no function and no variable (`language.md`, sections 5 and 6). So no term is read in two ways. A proof with no step proves nothing, and a proof proves only the clause its last step concludes. A statement of the second input with obligations needs its own entry, in order; a statement of the library with obligations needs its own entry too, in order, unless the library's proofs have ended; it is counted when that entry is a `skip` and when they have ended.

**Conclusion.** Go through the forms in the order a checker takes them. By steps 3 and 6, the facts present at any form are ACL2's axioms, the axioms that admitted statements add, and the counted assumptions, together with clauses that follow from those. By steps 2, 4, 5 and 7, each step of each proof concludes a clause that follows from the facts present. So every theorem follows from them. If the verdict is `accepted`, nothing was counted, and by step 6 the theory is the ground theory, with the packages as declared, extended only by functions that exist.

**What the argument does not cover.** That ACL2's axioms are consistent. That a checker's code does what this document says: the remedy is that it is small, that two are written apart, and that their verdicts are compared. And that the statements are what the book says: the remedy is that ACL2 writes them and that they are plain enough to read.

## 10. ACL2 Core and ACL2

ACL2 is the definition of ACL2. ACL2 Core follows what ACL2 does: its axioms, its evaluator, and the tests it makes before it admits an event. `EDGE-CASES.md`, at the root of the repository, lists every place found where what ACL2 does goes beyond, falls short of or differs from what its axioms say: for each, what ACL2 Core does, and where ACL2 Core does not follow ACL2, why. `sh checks/run.sh` confirms every entry. The places that wait on a decision are under "Undecided" in `PLAN.md`.

Four of those places bear on the claim of section 1, because there ACL2 computes and proves theorems with a fact that none of its axioms states, and ACL2 Core does the same:

1. **`bad-atom<=` on data is `NIL`** (`EDGE-CASES.md`, entry 1.1). The axioms order only the objects that are not data.
2. **`COMMON-LISP` imports nothing** (entry 1.2). ACL2's source says that it "pretends that no symbols are imported" into that package; the ground theory states it as its record for the `COMMON-LISP` package.
3. **A hidden package imports what its statement declares** (entry 1.3). ACL2 states no axiom about a hidden package, but its evaluator interns at a symbol of one from the imports it keeps. By section 6, every package of an input, the hidden ones among them, can import what it declares.
4. **The conses are well founded** (entry 9.6). ACL2's prover takes 23 clauses about `acl2-count` as true with no proof, and admits `acl2-count` with its proof of termination skipped; the ground theory holds the 23 as facts (section 3).

## 11. What each mechanism buys

Every rule, kind of form and special case is something to implement twice and to trust. This table lists the ones a reader might think could be left out, with what each costs and what it buys. Section 5 does the same for the eight rules.

| Mechanism | What it costs | What it buys |
|---|---|---|
| Words that are not data | One more kind of token in the reader. | The format's own vocabulary is in no package, so a file can be read before any package exists, and no statement can collide with it. |
| One text for each atom | A reader that must reject every other spelling of a number, a character, a string or a part of a symbol. | No choice in how an atom is written, so that two readers cannot differ on what one denotes. |
| Whitespace of any layout, and comments that run to the end of a line | A reader that finds the end of a form by its parentheses, past strings, bars and comments. | Texts that people can lay out and explain as they write them. |
| Bare symbols, read in the current package | The current package and the imports of each package, in every reader, and the statement `in-package`, which sets the current package. | Shorter texts, in which a symbol of the current package or one that it imports is written as its name alone. The symbol that a bare symbol denotes is held to the rule of existence like any other, and a run that ACL2 would read as a number is never a bare symbol, so that a bare symbol means to ACL2 what it means here. |
| Canonical text, which the canonicaliser writes | One more program, written in ACL2 Core. | One text for each sequence of forms, with every symbol written with its package, which every comparison of texts compares; so no writer need write it, and no layout that a writer chose can make two texts of the same forms differ. |
| The ground theory as startup source | The shared ACL2 declarations and data used for initialization. | Every checker starts with the same facts. The ground check compares them with ACL2's own world. |
| 36 facts beyond ACL2's axioms | 36 more clauses to believe, each proved by ACL2 in the check. | What ACL2's prover knows about its primitives without an axiom. Without them the kinds of object could not be told apart in a proof. |
| Clauses, not single formulas | Two notions, formula and clause. | Case analysis and hypotheses without wrapping every step in `if`; the propositional rules are two. |
| `defun` and `mutual-recursion` | One definition or a group in dependency order. | ACL2's native admission of the declared equations. |
| `define` and `lemma` entries in the proofs | Two kinds of entry, in the one space of names. | No statement for `local`, no scopes, and no `include-book` statement: what a book wrote for ACL2's prover is the proof's business. |
| A `choose` entry in the proofs | One more kind of entry, admitted by the choice conditions. | A proof of the constraint of a `defun-sk`, which ACL2 too proves from a local `defchoose`. Without it every such constraint could only be skipped or given. |
| A witness that is a function name, not a term | A `define` entry when the witness is not yet a function. | Putting the witness for the constrained function is a renaming, with no substitution into lambdas. |
| Strengthened `defchoose` and `FREE2` in a `choose` entry | A choice option or a second list of variables. | The strengthened choice axiom. |
| `true-listp`, `mv-nth` and `zp` in the ground theory | Three definitions. | ACL2's axiom of choice for several bound variables, exactly. |
| `acl2-count`, `integer-abs`, `length` and `len` in the ground theory | Four definitions taken as axioms. | The function by which ACL2 measures a recursion on conses. |
| ACL2's 23 built-in clauses about `acl2-count`, with the definition of `null`, which one of them mentions | 23 clauses that ACL2 assumes and does not prove, and one definition. | That `acl2-count` is a measure: without them no recursion on the `car` or the `cdr` of a cons could be shown to end. They are ACL2's own clauses, so a proof can cite what ACL2's prover would have found. |
| A measure in a proof entry | The prover can read the ACL2 measure and relation in its aids. | The proof can supply any measure that establishes the checker's termination obligations. |
| Ruler-extenders in a definition | A declaration and the cases of the walk. | The recursion tests that govern the checker's termination obligations. |
| Name reservation by `defmacro` | A declaration of the name, or a record of the name in the initial world. | ACL2's rule that a name is used once, for the names that have no logical content. |
| Hidden `defpkg` | The hidden argument of the native declaration. | The import information for an existing symbol of a hidden package. |
| ACL2's special names | 122 symbols that every checker holds. | ACL2's rule for a variable. |
| A repeated statement adds nothing | A comparison of complete canonical events. | Statements with the same canonical text share one set of obligations. |
| `skip` | One kind of entry and one count. | A provisional verdict for every book before any proof exists, and a measure of what remains. |
| Four inputs | Separate reads for library statements and library proofs. | The caller supplies the library as context for the book. Its proofs can establish the library's obligations. |
| Two budgets, stated in sizes | The arithmetic of sizes in each checker. | Every check ends, and two checkers reject the same form. |
| A rejection that names a place | No symbol in the verdict. | No printer in a checker, and exact agreement on a rejection even when the form that fails has no readable name. |

**Left out on purpose.** There is no statement for the value of a constant, for `local`, for `include-book` or for a guard; no rule that evaluates a defined function; no rule that uses a theorem about constrained functions at other functions. Each can be had from what is there: a constant is its value, a local event is a lemma or a definition of the proof, an included book is its statements, an evaluation is a proof by the rules, and the last two rules are among the larger steps of `PLAN.md`, step 8.
