# The language

Boymoo is an independent implementation of ACL2. **ACL2 Core** is the subset of ACL2 it checks and runs. Definitions and formulas use translated ACL2 terms. The checker is written in ACL2 Core. The prover and compiler are written in **ACL2 Light**, whose source forms are defined in the header of `bootstrap/light-to-core.core`. On 2026-12-05, `sh checker/build.sh --sources` listed the checker's nine Core files in dependency order.

**Admission by ACL2.** A fresh ACL2 8.7 session must admit every form of every ACL2 Core or ACL2 Light document, exactly as written and in document order. Load the document with ACL2's `ld` or admit it as a book with `certify-book` or `include-book`. ACL2 may obtain a book's dependencies from its **portcullis**, the events ACL2 records at certification and executes before admitting the book. These dependencies use native events, including ACL2's `defpkg` for packages. The session starts with ACL2 alone. ACL2 processes the file directly, with no project loader, translation or renaming.

ACL2 Core statement documents give their formulas without proof hints. If ACL2 cannot prove a statement unaided, admission may use ACL2's `ld` with `:ld-skip-proofsp t`. The acceptance check records each use. Program text carries the proof support required for ACL2 to admit logic-mode definitions in logic mode. Run `sh checks/run.sh admission` from the root of the repository. `DETAILS.md` describes the checks and their results files.

The initial world is present at startup. `spec/ground.txt` supplies startup sources for Boymoo's ground theory. `sh checks/run.sh ground` checks its contents against what ACL2 holds. Boymoo checks its proof certificates in the separate proof format defined in [the interchange formats](formats.md#6-the-proofs).

[`logic.md`](logic.md) gives the axioms and rules of proof. [`formats.md`](formats.md) specifies documents and the checker's proof format. `EDGE-CASES.md` describes the behavior of ACL2's evaluator and admission tests and the results of comparing them with Boymoo. The files `language.md`, `logic.md`, `formats.md` and `ground.txt` are in `spec/`. Other paths are from the root of the repository.

## 1. Data

A **datum** is one of the following objects. They are the objects that ACL2 can read and print.

| Kind | What it is | Written (see `formats.md`, section 2) |
|---|---|---|
| Integer | A whole number of any size. | `0`, `17`, `-3` |
| Fraction | A rational number that is not an integer. | `3/4`, `-1/3` |
| Complex rational | A complex number whose real and imaginary parts are rational and whose imaginary part is not 0. | `#C(1 2)`, `#C(1/2 -1)` |
| Character | One of 256 characters, each with a code from 0 to 255. | `#\A` |
| String | A finite sequence of characters. | `"abc"` |
| Symbol | An object with a name and the name of a package, both strings (section 2). | `ACL2::X`, `COMMON-LISP::CAR` |
| Cons | A pair of two data, its `car` and its `cdr`. | `(1 . 2)`, `(1 2 3)` |

The integers and the fractions together are the **rationals**. The rationals and the complex rationals together are the **numbers**. A datum that is not a cons is an **atom**. Two data are the same object exactly when they are of the same kind and have the same parts, so every datum has exactly one canonical text (`formats.md`, section 2).

**The universe is not closed.** The axioms never say that every object is a datum. ACL2's logic allows objects that are none of the kinds above, which ACL2 calls bad atoms, and the axioms of `logic.md` hold of them too. No statement and no proof can write one.

## 2. Symbols and packages

A symbol has a **name** and a **package name**, which the primitives `symbol-name` and `symbol-package-name` give. Two symbols with the same name and the same package name are the same symbol. In ACL2 Core, the qualified spelling `PKG::NAME` requires `PKG` to be the symbol's home package. For example, `COMMON-LISP::CAR` is the qualified spelling of the symbol that `ACL2` imports as `CAR`. A symbol may also be written **bare**, as `NAME` alone. The event `in-package` sets the **current package**. A bare name denotes that package's import of the name if one exists, or the package's own symbol of that name. See [the text of a datum](formats.md#2-the-text-of-a-datum).

A **package** has a name, which is a string that is not empty, and a list of symbols that it **imports**. A name that a package imports is, in that package, the imported symbol, which belongs to another package. So a package has no symbol of its own with the name of one of its imports. ACL2's package `ACL2` imports `COMMON-LISP::CAR`, and therefore no object is `ACL2::CAR`; in a text whose current package is `ACL2`, the bare symbol `CAR` denotes `COMMON-LISP::CAR`.

**The rule of existence.** The symbol `PKG::NAME` exists exactly when both of these hold:

1. a package named `PKG` is present in the initial world or declared by an earlier `defpkg` (`logic.md`, sections 3 and 6);
2. no symbol that `PKG` imports has the name `NAME`.

**Reading a symbol requires an accessible package.** An ACL2 event document can write `PKG::NAME` when that symbol exists and ACL2's reader can access `PKG`. A hidden declaration keeps its import information for evaluation on existing symbols. A literal with a hidden package prefix fails reading in an event document or proof certificate, including inside a quoted constant. See [the argument for the verdict](logic.md#9-the-argument-for-the-verdict).

## 3. The primitive functions

ACL2 has 32 primitive functions whose meanings are given by axioms. The table gives their arities and logical values. A **guard** is a condition on the arguments that ACL2 tests under guard checking. The values here include ACL2's logical completions outside the guards. In the table, "fixed" means that an argument that is not a number is taken as 0.

| Function | Arguments | Value |
|---|---|---|
| `acl2-numberp x` | 1 | `T` if `x` is a number, otherwise `NIL`. |
| `bad-atom<= x y` | 2 | `NIL` on any two data (section 4). |
| `binary-* x y` | 2 | The product of `x` and `y`, both fixed. |
| `binary-+ x y` | 2 | The sum of `x` and `y`, both fixed. |
| `unary-- x` | 1 | The negative of `x`, fixed. |
| `unary-/ x` | 1 | The reciprocal of `x` if `x` is a number other than 0, otherwise 0. |
| `< x y` | 2 | With both fixed: `T` if the real part of `x` is less than that of `y`, or the real parts are equal and the imaginary part of `x` is less than that of `y`; otherwise `NIL`. |
| `car x` | 1 | The `car` of `x` if `x` is a cons, otherwise `NIL`. |
| `cdr x` | 1 | The `cdr` of `x` if `x` is a cons, otherwise `NIL`. |
| `char-code x` | 1 | The code of `x` if `x` is a character, otherwise 0. |
| `characterp x` | 1 | `T` if `x` is a character, otherwise `NIL`. |
| `code-char x` | 1 | The character with code `x` if `x` is an integer from 0 to 255, otherwise the character with code 0. |
| `complex x y` | 2 | The number `x + iy`, where an argument that is not rational is taken as 0. It is a rational when the second is 0. |
| `complex-rationalp x` | 1 | `T` if `x` is a complex rational, otherwise `NIL`. |
| `coerce x y` | 2 | If `y` is the symbol `COMMON-LISP::LIST`: the list of the characters of `x` if `x` is a string, otherwise `NIL`. If `y` is anything else: the string made from `x` read as a list, which has one character for the `car` of `x` and of each `cdr` of `x` that is a cons, that `car` itself if it is a character and otherwise the character with code 0. |
| `cons x y` | 2 | The cons whose `car` is `x` and whose `cdr` is `y`. |
| `consp x` | 1 | `T` if `x` is a cons, otherwise `NIL`. |
| `denominator x` | 1 | The denominator of `x` in lowest terms, which is positive, if `x` is rational; otherwise 1. |
| `equal x y` | 2 | `T` if `x` and `y` are the same object, otherwise `NIL`. |
| `if x y z` | 3 | `z` if `x` is `NIL`, otherwise `y`. |
| `imagpart x` | 1 | The imaginary part of `x` if `x` is a number, which is 0 for a rational; otherwise 0. |
| `integerp x` | 1 | `T` if `x` is an integer, otherwise `NIL`. |
| `intern-in-package-of-symbol x y` | 2 | If `x` is a string and `y` is a symbol, whose package is `P`: the symbol named `x` that `P` imports, if it imports one, and otherwise the symbol of `P` named `x`; this holds also when `P` is a hidden package, whose imports are those its declaration gives. If `x` is not a string or `y` is not a symbol: `NIL`. |
| `numerator x` | 1 | The numerator of `x` in lowest terms if `x` is rational, otherwise 0. |
| `pkg-imports x` | 1 | An open package name gives the list of its imports in the order declared or recorded. A non-string gives `NIL`. An unavailable name stops computation (section 4). |
| `pkg-witness x` | 1 | An open package name gives that package's symbol named `ACL2-PKG-WITNESS`. A non-string gives `ACL2::ACL2-PKG-WITNESS`. An unavailable name, including the empty string, stops computation (section 4). |
| `rationalp x` | 1 | `T` if `x` is rational, otherwise `NIL`. |
| `realpart x` | 1 | The real part of `x` if `x` is a number, otherwise 0. |
| `stringp x` | 1 | `T` if `x` is a string, otherwise `NIL`. |
| `symbol-name x` | 1 | The name of `x` if `x` is a symbol, otherwise the empty string. |
| `symbol-package-name x` | 1 | The package name of `x` if `x` is a symbol, otherwise the empty string. If `x` is a symbol of a hidden package: not computed (section 4). |
| `symbolp x` | 1 | `T` if `x` is a symbol, otherwise `NIL`. |

Here `T` and `NIL` are the symbols `COMMON-LISP::T` and `COMMON-LISP::NIL`. The initial package declarations include `COMMON-LISP`, `ACL2` and `KEYWORD`, which supply the symbols of this table.

The ground theory's primitive declarations give the 32 names and arities from ACL2's `*primitive-formals-and-guards*`. The forms `(value TERM V)` and `(no-value TERM)` in `checks/expected/facts.txt` record the values and refusals with guard checking off. The check covers 157 calls, including at least two for each primitive and at least one outside each guard. See [the startup sources](ground.txt).

**The table is ACL2's evaluator.** On every one of the 157 calls the table gives the value that ACL2 gives, and gives none where ACL2 gives none.

## 4. Computing

To **compute** a call of a primitive on data is to find its value by the table of section 3. A checker computes what ACL2's evaluator computes, and refuses what it refuses. Three kinds of call are refused, and a proof that asks for one is rejected:

| Call | What ACL2 does |
|---|---|
| `pkg-imports` on a string that names no package, or names a hidden one | ACL2 refuses to evaluate it: the argument "is not the name of a package currently known to ACL2". |
| `pkg-witness` on a string that names no package, or names a hidden one | The same. The empty string names no package. |
| `symbol-package-name` on a symbol of a hidden package | ACL2 refuses to evaluate it: the symbol "is not in any of the packages known to ACL2" (`EDGE-CASES.md`, entry 2.9). |

A **hidden** package is one ACL2 retains with its hidden flag set (section 6). `intern-in-package-of-symbol` computes with its imports when given an existing symbol of that package (`EDGE-CASES.md`, entry 1.3). Facts about the refused calls come from the axioms. For `(pkg-witness "")` the axiom `symbol-package-name-pkg-witness-name` gives the package name `"ACL2"`. The check proves this fact in ACL2 from the axiom.

**Where ACL2 computes and no axiom speaks.** ACL2's evaluator gives `NIL` for `bad-atom<=` on any two data, and ACL2 proves theorems by that evaluation: the check has it prove `(equal (bad-atom<= 1 2) nil)`. None of its axioms says so; they order only the objects that are not data. ACL2 Core computes `NIL` too.

Every call of a primitive on data that is computed has a value that is a datum whose symbols exist (`logic.md`, section 9).

A checker never computes a call of a function that is not primitive. The value of a defined function on data is reached in a proof by its definition and the rules, step by step. Running a program fast is the work of the runner and the compiler of `PLAN.md`, which prove nothing.

### Running

A **runner** computes the value of a term with no variables. Its **program text** contains definitions and attachments in ACL2 event syntax. The runner starts with the package declarations and definitions of the initial world and reads the events of the program in that context. The values below use the primitive functions in section 3 and the definitions in force. See [program text](formats.md#5-the-four-inputs).

- the value of `(quote c)` is `c`;
- the value of a call of a primitive is the table's value on the values of its arguments, and where the table gives none the runner stops, as ACL2 does;
- the value of a call of a defined function is the value of its body with the formals bound to the values of the arguments;
- the value of a lambda application is the value of its body with its formals bound to the values of its actuals;
- the value of `(if a b c)` is the value of `c` if the value of `a` is `NIL`, and otherwise the value of `b`; the branch not taken is not evaluated;
- the second argument of `(return-last 'mbe1-raw x y)` is not evaluated. It is the executable half of an `mbe`, whose recursive calls ACL2 does not measure (`logic.md`, section 6).

**Attachments.** A `defattach` event of the program text directs the runner to use `G` for calls of `F`, with the same arguments. `F` is a constrained function and `G` has the same arity. ACL2 uses the attachment when it evaluates a term at its top level. The attachment affects execution and contributes no facts to a proof. `sh checks/run.sh` tests attachment behavior at ACL2's top level, in a proof and when defining a constant.

**A function without a definition or an attachment has no value,** and the runner stops. This covers functions introduced by constraint or choice and functions whose definitions are absent from the program (section 7).

**Where a runner stops as ACL2 does.** The value these rules give is ACL2's value with guard checking `:none` (`EDGE-CASES.md`, entries 2.4 and 10.2). ACL2 gives no value for a call of `hard-error` or of `throw-nonexec-error`, although each is defined to be `NIL`, and through them `illegal`, `er hard` and every function that is not executable stop too. So the program text holds no definition for these two functions, and a runner stops at a call of either (entries 2.2 and 2.3). In a function whose guards are verified ACL2 runs the executable half of an `mbe`, and a runner the other half; verifying the guards proves the two equal wherever ACL2 runs the executable one, so they differ only where it gives no value (entry 2.5).

**Every run ends.** When the obligations of termination of every definition have been proved, the computation of a value by these rules ends: each recursive call that the rules evaluate is one that ACL2's termination machine measures, under tests that hold when the call is reached (`logic.md`, section 6).

## 5. Terms

A **term** is a datum of one of four shapes. These are ACL2's translated terms, the form in which ACL2 holds a formula after it has expanded every macro.

| Shape | Form | Conditions |
|---|---|---|
| Variable | a symbol | It is not `COMMON-LISP::T`, not `COMMON-LISP::NIL`, and not a symbol of the package `KEYWORD`. |
| Constant | `(COMMON-LISP::QUOTE c)` | A list of exactly two elements; `c` is any datum. |
| Call | `(f a1 ... an)` | `f` is a symbol that names a function in use, `n` is its number of arguments, and each `ai` is a term. |
| Lambda application | `((COMMON-LISP::LAMBDA (v1 ... vn) body) a1 ... an)` | The `vi` are distinct variables, `body` is a term whose variables are all among the `vi`, there are exactly as many actuals `ai` as formals `vi`, and each `ai` is a term. |

Every list is a true list ending in `NIL`. Primitives and functions installed at startup are **in use** from the start. An ordinary function is in use from its statement or from the definition in the proof that introduces it. The checker tests proof terms and the logical terms decoded from statements against these four shapes. Native spellings that supply ACL2's result and binding context are specified in [the interchange formats](formats.md#5-the-four-inputs).

**Variables.** A symbol is a variable exactly when ACL2 accepts it as one. Let `P` be its package name and `N` its name. It is a variable when all of these hold:

1. it is not `COMMON-LISP::T` and not `COMMON-LISP::NIL`;
2. `P` is not `KEYWORD`;
3. `N` does not both begin and end with the character `*`. A name that is the one character `*` does both;
4. `N` does not begin with the character `&`;
5. if `P` is `COMMON-LISP`, the package `ACL2` imports the symbol and the ground theory's `ACL2::*COMMON-LISP-SPECIALS-AND-CONSTANTS*` list excludes it. That list holds 122 Common Lisp special variable and constant names.

So `ACL2::X`, `COMMON-LISP::LIST` and the symbol with the empty name `ACL2::||` are variables; `ACL2::*X*`, `ACL2::&X`, `COMMON-LISP::PI` and every keyword are not. Formals, the variables of a lambda, and the variables of a substitution are variables in this sense, and where several stand together they are distinct.

**`COMMON-LISP::QUOTE` is never the name of a function.** A list that begins with it is a constant. If a function used that name, its apparent call would be read as a constant. `COMMON-LISP::QUOTE` can be a variable on its own. The package `ACL2` imports it and its name is outside `ACL2::*COMMON-LISP-SPECIALS-AND-CONSTANTS*`. ACL2's `legal-variablep` agrees, as recorded by the form `agrees` below. Section 6 gives ACL2's rules for declared names.

**Checked against ACL2.** The variable rule agrees with ACL2's `legal-variablep` on 3,613 objects. The check uses the imports of `ACL2`, the special Common Lisp symbols, the formals of ACL2's initial functions and symbols chosen to test each condition. These results appear as `agrees`, `refused` and `accepted` forms in `checks/expected/facts.txt`.

**Substitution.** A substitution is a list of pairs of a variable and a term, with distinct variables. To apply it to a term is to replace every occurrence of each variable by its term, all at once. It replaces nothing inside a constant, and nothing inside the body of a lambda, whose variables are all bound; it does replace inside the actuals of a lambda application. Because the body of every lambda is closed, no variable is ever captured.

## 6. Statements

A book is given to a checker as a sequence of **statements** in the book's order. `formats.md`, section 4, gives the ACL2 event forms. `logic.md`, section 6, gives the conditions for admission by the checker and the proof obligations.

| Statement | What it says | What it adds to the logic |
|---|---|---|
| `defpkg` | A package has this name and imports exactly these symbols, in this order. | The axiom `(equal (pkg-imports "NAME") '(imports))`. |
| `defpkg` with the hidden flag | ACL2 keeps the package hidden and retains its imports for existing symbols of the package. | No fact. |
| `defun`, `mutual-recursion` | One function, or several that may call one another, each with formals, a body and ruler-extenders. | For each function, the equation `(equal (f x1 ... xn) body)`. |
| `encapsulate` with a signature | One or more constrained functions and named formulas about them. | The constraint formulas, each under its name. |
| `defchoose` | A function that gives values for some variables that make a formula true, if any values do. | One axiom, which the checker builds from the event. |
| `defthm` | A named formula that follows from what stands before it. | A fact that later proofs may cite. |
| `defaxiom` | A named formula taken without proof. | The formula. The verdict counts the assumption. |
| `defmacro` with no formals and body `NIL` | A name reserved for an event with no logical content. | No fact. |

### Names

A **name** is in use from the form that introduces it, and no form may introduce a name that is in use. The names are those of functions, of theorems, of axioms, of an `encapsulate`'s constraint formulas, of the lemmas of a proof, and those reserved by a `defmacro`. They share one space, as in ACL2, where one symbol cannot name both a function and a theorem. ACL2 applies its native name checks when it admits the document. The checker applies the conditions below when it reads the statements and proofs. See entry 6.1 of `EDGE-CASES.md` for the host's reserved names and untouchable functions.

- **Every name is a symbol that is not a keyword.**
- **A function name is not `COMMON-LISP::QUOTE`,** as section 5 says.
- **A new function name must satisfy ACL2's package rule.** The initial world supplies ACL2's own functions in `COMMON-LISP`, such as `not` and `length`. A book or proof definition must use a function name outside `COMMON-LISP`. A theorem can have a name in `COMMON-LISP`.
- **The names of the ground theory are in use at startup.** This includes its functions and facts and the constants `COMMON-LISP::T` and `COMMON-LISP::NIL`. The initial package axioms supply facts under their ACL2 names. See [the ground theory](logic.md#3-the-ground-theory).
- **A name occupied in ACL2's initial world is in use at startup.** `ACL2::*BOYMOO-INITIAL-NAMES*` records the occupied names for admission checks. A startup definition or constraint makes its function available. A startup formula makes its fact available. See [the initial-world source forms](formats.md#4-statements).
- **An ordinary `defpkg` takes the name of its rule.** ACL2 keeps the axiom of the package `NAME` as a rule called `NAME-PACKAGE`. The statement brings into use the symbol that this string names in the package `ACL2`, which is the value of `(intern-in-package-of-symbol "NAME-PACKAGE" 'ACL2::X)`, and its fact has that name (`logic.md`, section 4).
- **The reservation form of `defmacro` holds a name** under which ACL2 has something with no logical content: a macro, a constant, a label, a theory, a single-threaded object. No later form may take it.

**A statement that repeats an earlier one adds nothing.** The checker compares the canonical text of the entire event, including its declarations. If that text matches an earlier statement of the library or book, the checker admits it without a proof entry or an additional count. See [the canonical text rules in section 2](formats.md#2-the-text-of-a-datum).

**Checked against ACL2.** The forms `refused` and `accepted` of `checks/expected/facts.txt` record that ACL2 refuses a function named by a keyword or by a symbol of `COMMON-LISP`, and a theorem named by a keyword, by `T`, by `NIL`, by the name of a function, or by the name of the rule of a package; that it refuses a function with the name of a macro or of a constant; that it accepts a function named `*BM*` or `&BM` and a theorem named by a symbol of `COMMON-LISP`; and that it accepts a repeated theorem or definition and refuses the same name with other content. ACL2 8.7 starts with 94 functions in logic mode whose names are symbols of `COMMON-LISP` (a form `count`).

## 7. The events of ACL2

ACL2 builds its logical world from **events**. Every event of a book, once its macros are expanded, is a call of one of the event forms that ACL2 lists in its function `primitive-event-macros`, or is `defpkg`, which ACL2 allows only in the commands that stand before a book. The list has 41 members in ACL2 8.7: the forms `(event NAME)` of `checks/expected/facts.txt` are that list as ACL2 gives it.

An event has **logical content** when it adds a function or a formula to the theory. The export reads the names, translated bodies, formulas and declarations from ACL2's world. It writes the following ACL2 Core events. Rules for the exact forms are in `formats.md`, sections 4 and 5.

| ACL2 event | Effect in ACL2 | Events in the Core export |
|---|---|---|
| `defun` in logic mode | The function's equation. | A `defun` with the stored body and ruler-extenders. The translated body uses `return-last` where ACL2 expanded `mbe`, `prog2$` and related macros. |
| `defuns`, `mutual-recursion` in logic mode | One equation for each function. | One `mutual-recursion` of `defun` forms. |
| `defun` in program mode | An executable definition. | A program definition, when ACL2 supplies an executable body that the runner can use. |
| `verify-termination-boot-strap` | The function's equation when ACL2 admits it in logic mode. | A definition. |
| `verify-termination` of an initial-world program function | Its existing definition or recursive group acquires logic-mode equations. | The native reclassification with its source declarations. The program supplies the ACL2 proof context. |
| `defthm` | A formula that must follow from the theory. | A `defthm` with the translated formula and `:rule-classes nil`. ACL2's proof instructions are available in the prover's aids. |
| `defaxiom` | A formula assumed without proof. | A `defaxiom` with the translated formula and `:rule-classes nil`. ACL2 permits this event at the top level of a book. |
| `defchoose` | The choice axiom for one formula. | A `defchoose` giving the bound and free variables and the body, with `:strengthen t` for the strengthened axiom. |
| `encapsulate` with signatures | The signatures and their constraints. | An `encapsulate` with signatures for the constrained functions and named constraint formulas. A function defined inside can join the constraint, in which case its equation is one of the formulas. For example, ACL2 does this when a signature's function governs its recursion or occurs with it in an exported theorem. Other exported events stand after the constraint. See `EDGE-CASES.md`, entries 6.6, 6.7 and 6.9. |
| `encapsulate` with no signature, `progn`, `progn!` | The logical content of the events inside. | The export includes the logical events inside, in order. |
| `defstobj` | The equations of the recognizers, creator, readers and writers. | A fieldless object uses the native `defstobj` form. Other projected objects supply a definition for each equation and a `defmacro` reserving the object's name. ACL2 applies its single-threaded object restrictions when admitting a native declaration and its uses. |
| `defabsstobj` | A logical function defines each exported function. | A definition for each exported function. |
| `defpkg` | The imports of an ordinary package. | A `defpkg`, with the hidden flag where ACL2 keeps the package hidden. |
| `include-book` | The included book's exported events. | The book's statements, included once before the current book's statements. |
| `defconst`, `defmacro`, `deftheory`, `deflabel` | The name stays in use. | A `defmacro` that reserves the name. ACL2's translated terms already contain expanded macros and the values of named constants. |
| `defattach` | An attachment for evaluation. | A `defattach` in program text. |
| `set-bogus-mutual-recursion-ok` | Permits groups with members that call none of the group's functions. | A native setting around a group that needs it. |
| `in-theory`, `table` | Set the rule theory or store table data. | Program proof context can include `in-theory`. Build commands write entry, target and heap settings as `table` events. |
| `verify-guards`, `set-body`, `in-arithmetic-theory`, `theory-invariant`, `regenerate-tau-database`, `add-custom-keyword-hint`, `add-match-free-override`, `set-override-hints-macro`, `set-prover-step-limit`, `set-ruler-extenders`, `logic`, `program` | Control the session or guide processing of events. | None. |
| `add-include-book-dir`, `add-include-book-dir!`, `delete-include-book-dir`, `delete-include-book-dir!`, `comp`, `push-untouchable`, `remove-untouchable`, `reset-prehistory`, `value-triple` | Manage the session. | None. |

The definitions, axioms and other declarations of ACL2's initial world are available at startup. The source declarations used to initialize that world are checked against ACL2 8.7. See [the ground theory](logic.md#3-the-ground-theory).

Around an event a book may write `local`, `skip-proofs`, `make-event`, and the forms `with-output`, `with-prover-step-limit`, `with-prover-time-limit`, `with-guard-checking-event`, `with-cbd` and `with-current-package`.

- **`local`.** The local event supplies certification context inside the book. The statements contain the events visible from the book. A certificate can use the local event as an aid for its own definitions or lemmas (section 6 of `formats.md`). The program text carries native local events needed to admit its logic-mode definitions.
- **`skip-proofs`.** The event inside becomes its statement, like any other. The checker still requires a theorem proof or a `skip` entry for the `defthm`. Its verdict counts the skip.
- **`make-event`.** The event it expands to becomes the statement.
- **The others** change how ACL2 prints or how long it tries, and the event inside becomes its statement.

**Functions in program mode.** The world that ACL2 8.7 starts with holds 4,812 functions in program mode, and stores a body for none of them: what it keeps is the event that defined each, as its source wrote it. ACL2 lists 106 of them as functions with raw code: what such a function does is given by code in the Common Lisp under ACL2, which differs from its definition in ACL2's language, and ACL2's source says that they "should be executed only in raw Lisp". So program text cannot be had for every function in program mode, and a runner is not required to run every one. It runs the functions whose program text it is given, and refuses a call of any other. ACL2 runs a function in program mode as its Common Lisp code, where an `mbe` is its executable half, and the two halves need not agree; so the program text of a function in program mode is the body with each `mbe` replaced by its executable half (`EDGE-CASES.md`, entry 10.1). These counts are forms `count` of `checks/expected/facts.txt`.

**What a checker is told.** The statements of a book are written by ACL2 itself, which says what the book states once expanded. ACL2 has no part in finding or checking a proof. The step of `PLAN.md` that builds the exporter says how its output is compared with ACL2's world.
