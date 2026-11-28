# The interchange formats

This document defines the text that a checker reads and the line that it writes. A checker reads four inputs: the **library**, the **statements** of a book, the **proofs**, and the **library's proofs**. All four, and the ground theory that every checker holds, are written in one small format, in which every text is also text that ACL2's own reader reads as the same data (section 2). Besides the checkers, two programs read it: the canonicaliser of section 2, written in ACL2 Core, and `checks/reader.py`, a reader written apart from it in Python, from this document, for tests. `sh checks/run.sh` confirms, by `checks/texts.sh`, that the two give the same canonical text of every file of this repository in the format, of the canonicaliser's test texts and of the inputs of every case of the checkers, or reject it at the same form (run on 2026-11-28; `all checks passed`, the two agreeing on all 958 texts). The files `language.md`, `logic.md`, `formats.md` and `ground.txt` are in the directory `spec/`; every other path is given from the root of the repository.

The terms used here are defined in [`language.md`](language.md) (data, symbols, terms, statements) and [`logic.md`](logic.md) (clauses, facts, rules, obligations).

## 1. Texts and forms

A **text** is a sequence of bytes. Inside a string, inside a part between bars, and as the one byte of a character (section 2), any byte from 0 to 255 may stand. Everywhere else, comments included, each byte is 10, the line feed, or has a value from 32 to 126: there the text is printable ASCII, with no tab and no carriage return, and neither is ever whitespace. The four inputs are texts, and so are the ground theory, program text and the prover's aids (sections 4 and 5).

**Whitespace** is a run of one or more spaces (the byte 32), line feeds and comments. A **comment** begins with a `;` that stands outside a string, outside a part between bars and outside the text of a character (section 2), and runs up to the next line feed, which is whitespace too, or to the end of the text. There is no other kind of comment: `#|` begins none. Inside a string or between bars, `;` is an ordinary character, written as itself, and `#\;` is the character `;`.

A text is a sequence of **forms**, with whitespace between them. A form is

```
(word datum datum ...)
```

an opening parenthesis; a **word**, which is one or more of the lower case letters `a` to `z` and the hyphen; then zero or more data, each after whitespace; then a closing parenthesis. A word is not a datum: it belongs to the format and says what kind of form this is. No word is in any package, so the format needs no package to exist. Where it stands, a form is a statement (section 4), a head or a step of the proofs (section 6), or a form of the ground theory, of program text or of the prover's aids (sections 4 and 5); and in any text it may be an `in-package` statement, which sets how bare symbols are read (section 2).

**Where whitespace stands.** Inside a form, whitespace stands between the word and the first datum, between two data, between two elements of a list, and on either side of the `.` of a dotted list (section 2). In each of these places it is one or more bytes of whitespace, of any kind. Between two forms there is whitespace too, at least one byte of it, so that the second form of `(reserve ACL2::X)(reserve ACL2::Y)` fails. Before the first form and after the last there may be whitespace or none. Whitespace stands nowhere else: not after an opening parenthesis, not before a closing one, and not inside an atom. The space in the text of a complex rational, as in `#C(1 2)`, is part of the atom and not whitespace: it is exactly one space.

**Where a form ends.** A form begins at the first byte after the whitespace before it, which must be an opening parenthesis, and ends at the closing parenthesis that matches it, never at a line feed. A parenthesis in a string, between bars, in a comment, or as the byte of a character, as in `#\(`, opens and closes nothing; and a space or a line feed inside a string, between bars or as the byte of a character is a character of the atom, not whitespace. So a form may be written over several lines, and several forms may stand on one line. The next form begins at the next byte that is not whitespace. A text that is empty, or is all whitespace, has no forms.

**Which form fails.** Each form owns the whitespace before it, so a byte that may not stand in a text, met in a comment between two forms, makes the second of them fail (section 7). Whatever follows the whitespace after a form is counted as the next form, and fails if it is not one: a `)` that closes nothing, an atom outside any form, or a form that the end of the text leaves unfinished. A text that ends in whitespace holding a byte that may not stand in a text has one more form after its last, which fails. The forms of a text are numbered from 1 in order, leaving out each `in-package` statement (section 2), which belongs, as whitespace does, to the form after it. The numbers in a verdict count forms in this way (section 9).

**Layout.** One text may lay out its forms in many ways, since whitespace of any length and kind may stand wherever a form has some. Of all the texts of the same forms, one is the **canonical text** (section 2). There is no macro, no backquote, no reader conditional, no abbreviation but the bare symbol of section 2, and no change of case.

## 2. The text of a datum

| Datum | Text |
|---|---|
| Integer | `0`; or a digit from `1` to `9` followed by digits; or `-` followed by such a positive number. Never `-0`, never a leading zero. |
| Fraction | An integer other than 0, then `/`, then a positive number greater than 1 with no leading zero. The two have no common factor. |
| Complex rational | `#C(`, a rational (an integer or a fraction), one space, a rational other than 0, `)`. |
| Character | `#\` followed by the character itself: its one byte, whatever its code from 0 to 255. So the space is `#\` and a space, the line feed is `#\` and a line feed, and the opening parenthesis is `#\(`. The byte after it ends the atom: it is a space, a line feed, `;` or `)`, unless the text ends there. |
| String | `"`, then its characters, each written as below, then `"`. |
| Symbol | The text of its package name, then `::`, then the text of its name; or, as a bare symbol, the text of its name alone (below). |
| Cons | `(`, then the text of its elements separated by whitespace, then `)`. If the last `cdr` is not `COMMON-LISP::NIL`, it is written before the closing parenthesis, after whitespace, `.` and whitespace. |

**Characters inside a string.** The character `"` is written `\"`, and the character `\` is written `\\`. Every other character, whatever its code from 0 to 255, the line feed, the tab and the carriage return among them, is written as itself: its one byte. A `\` followed by any byte other than `"` and `\` is not the text of any datum, so each string has exactly one text.

**No names of characters.** A character has no text but `#\` and its byte. `#\Space` is not the text of any datum, since the byte after the character `S` does not end the atom; nor is `#\41`.

**The two parts of a symbol.** A **plain** character is an upper case letter `A` to `Z`, a digit, or one of `-+*/<=>!?$%&_^~.@`. A part that is not empty and has only plain characters is written as itself. Any other part is written between two bars, `|`: the character `|` is written `\|`, the character `\` is written `\\`, and every other character, whatever its code, is written as itself, its one byte; a `\` followed by any other byte is not the text of any datum. A part that can be written as itself is never written between bars. So `ACL2::X`, `ACL2::|abc|`, `ACL2::||`, `ACL2::|a\|b|` and `|My Pkg|::X` are symbols. A lower case letter is not a plain character, so a part that holds one is always written between bars, as in `ACL2::|abc|`; no reader changes the case of a letter.

**Bare symbols.** A symbol may also be written as the text of its name alone, with no package name and no `::`: a **bare symbol**. Its name is written as the name of any symbol is, so `CAR`, `BINARY-+`, `|car|`, `|a b|` and `||` are bare symbols. `|CAR|` is not the text of any datum, because `CAR` can be written as itself; nor is `car`, so the symbol named `CAR` is written `CAR`, and a reader rejects `car`.

**What a bare symbol means.** A bare symbol is read in the **current package**, a package name that the reader holds as it reads. With the current package `P`, the bare symbol whose name is `N` is the symbol named `N` that `P` imports, if `P` imports one, and otherwise the symbol `P::N`. The imports of `P` are those given by the `package` or `hidden-package` statement that declares `P`, in the ground theory or wherever else `language.md`, section 2, finds the declaration of a package. The symbol so read is then held to every rule that holds of a symbol written with its package: above all, it must exist (`language.md`, section 2).

**The statement `in-package`.** The form `(in-package NAME)`, whose one datum `NAME` is a string, sets the current package to the package named `NAME` for the forms after it in the same text, until the next `in-package`. It may stand wherever a form may stand, in every text: the ground theory, the library, the statements, the proofs and the library's proofs (between two entries and between two steps alike), program text, the prover's aids, and a runner's standard input. `NAME` must be the name of a package that is declared where the statement stands, by the rules for the package of a symbol (`language.md`, section 2), and that package must not be hidden: a package that only a `hidden-package` statement declares cannot be the current package. Each text starts with no current package, and nothing carries from one text to the next: where no `in-package` has set it, there is no current package, and a bare symbol read there makes its form fail. This is ACL2's own `in-package`, which ACL2 accepts anywhere in a file that it loads with `ld`, and which refuses a hidden package too: ACL2's function `in-package-fn`, in its source file `defuns.lisp`, looks the name up with `find-non-hidden-package-entry`.

An `in-package` statement is no statement of the logic, and it is not counted among the forms of its text (section 1): it adds no name, takes no entry in the proofs, is never the same as an earlier statement (section 7), and has no place in canonical text, so that a text and its canonical text are given the same verdict. As whitespace does, it belongs to the form after it. When it is wrong, because its package is not declared or is hidden, because its datum is not a string, or because it has other than one datum, the form after it fails, or, if no form follows it, one more form after the last. An `in-package` with nothing wrong in it and no form after it adds nothing.

**Telling the kinds apart.** The first byte decides: `(` begins a cons, `"` a string, and `#` a character or a complex rational; `|` or a plain character begins a part, which is a part between bars or a run of plain characters; and any other byte begins no datum. A part with `::` after it is the package name of a symbol, and the name follows the `::`. A part between bars with no `::` after it is the name of a bare symbol. A run of plain characters with no `::` after it is read by the first of these rules that applies:

1. if it is the text of an integer or a fraction, by the table above, it is that number;
2. if it holds a digit and begins with a digit, `+`, `-`, `.`, `^` or `_`, or if it is made only of dots, it is the text of no datum, with one exception: inside a list, a run that is the one character `.`, standing after at least one element and before the last, is the dot of a dotted list;
3. otherwise it is the name of a bare symbol.

So `CAR`, `+`, `-`, `X1` and `A.B` are bare symbols, while `007`, `-0`, `+5`, `2/4`, `1.`, `1+`, `1.5`, `_1`, `..`, and a `.` that is not the dot of a dotted list, are the text of no datum. The reason is that a bare symbol means to ACL2 what it means here: ACL2 reads each bare symbol that rule 3 accepts as the symbol of that name, while it reads `-0` as 0, `+5` as 5, `1.` as 1 and `2/4` as 1/2, and refuses `1.5` (`EDGE-CASES.md`, entries 5.2 and 5.5, with the reading tests of `checks/edge.lsp`, which `sh checks/run.sh` runs). Rule 2 covers every potential number of the Common Lisp standard (its section 2.3.1.1), and so it also refuses a few runs that ACL2 reads as symbols, such as `1+`. A symbol whose name rule 1 or rule 2 catches, such as the one named `12` or the one named `1+`, is written with its package, as `ACL2::12`, which ACL2 reads as that symbol.

**Lists.** The cons whose `car` is `a` and whose `cdr` is the list `(b c)` is written `(a b c)`, never `(a . (b c))`. The empty list is the symbol `COMMON-LISP::NIL`, written as a symbol is, never `()`. What follows the `.` of a dotted list is always an atom other than `COMMON-LISP::NIL`, however that symbol is written: in a text whose current package is `ACL2`, which imports `COMMON-LISP::NIL`, `(ACL2::A . NIL)` is not the text of any datum.

**One datum for each text.** Read with the same packages declared and the same current package, each text of a datum is the text of exactly one datum. A datum may have more than one text: the whitespace inside a cons may differ, and a symbol may be written with its package or bare. A reader rejects every text that these rules do not give.

**Canonical text.** The canonical text of a text is the text of the same forms written in one way: each form followed by one line feed; exactly one space in each place where section 1 lets whitespace stand inside a form; every symbol written with its package; no `in-package` statement; and nothing else, so no comment, nothing before the first form, and no line feed but the one after each form and those that stand as themselves inside a string, a part between bars or a character. The canonical text of a text with no forms is empty. In canonical text each datum has exactly one text, so texts that hold the same forms have the same canonical text, byte for byte. A form that holds a line feed inside an atom spans more than one line, even in canonical text, so no text, canonical or not, is ever split at its line feeds: a tool reads forms.

**The canonicaliser.** The canonicaliser is a program written in ACL2 Core, in `canonicaliser/`: `package.core` declares its package, `canonicaliser.core` reads texts in this format and writes their canonical text, and `entry.core` is the entry by which it runs compiled, by the compiler of `compiler/`, as every component does. From the root of the repository,

```
sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
```

runs the compiled canonicaliser, which it builds when it is missing or stale, and writes the canonical text of each `FILE`, one after another; only the compiler's own build, which needs it before any compiler exists, runs it on the reference runner instead, with the same output; with `-w`, only the forms whose word is one of the words named, so that a tool that wants, say, the `define` forms of a text reads them without splitting the text at its line feeds. The `package` and `hidden-package` statements of `spec/ground.txt`, of each file named by `-p`, in order, and of each `FILE` are in force in the files after them, so that the symbols of a book's statements, say, are read with the packages of the library; a file named by `-p` is read and checked, and its canonical text is not written. On a text that breaks the rules of section 1 or of this section, or that writes a symbol that does not exist (`language.md`, section 2: a symbol written with its package whose package is not declared before it, or imports a symbol of its name), it names the file and the number of the form that fails, the number at which a checker rejects that form, and stops with status 1. It does not check that a word may stand in the input where it stands, or what else a statement must be. `canonicaliser/README.md` says the rest.

**Comparing texts.** Every comparison of texts, whether by `cmp`, by `diff`, by a checksum, or by sorting or counting their forms, compares their canonical texts, as the canonicaliser writes them. No writer of a text is required to write canonical text, and no reader and no tool may assume that one did. A reader does not ask for canonical text, and rejects every text that breaks the rules of section 1 or of this section.

**Every text is a text of ACL2.** Every text of this format is text that ACL2's own reader reads as the same data: each datum as that datum, each bare symbol as the symbol that this section gives, in the package that the text's `in-package` statement sets, and each comment as a comment. That is the rule that the choices of sections 1 and 2 follow, and where ACL2's reader allows more than one text for a datum, this format keeps one. `sh checks/run.sh` confirms the rule with `checks/acl2-reads.lsp`, in which ACL2's own reader reads each text of the repository in the format, and each file that the exporter has written, and must find in it the data that the canonicaliser finds. Among those texts, `canonicaliser/test/accept/characters-256.txt` holds every one of the 256 characters, written as this section writes it and followed in turn by `)`, by a space and by a line feed, and strings and parts between bars that hold the raw bytes 0, 1, 9, 10, 13, 31, 127, 128, 200 and 255, with `\"`, `\\` and `\|`. Run with ACL2 8.7 on 2026-11-28, ACL2 read 3,432 texts as the canonicaliser does, that one among them, and read none otherwise (`(agree 3432)`, no `disagree`, in `build/acl2-reads.txt`).

## 3. Words

| Where | Words |
|---|---|
| Every text | `in-package` |
| The ground theory | `package`, `specials`, `primitive`, `define`, `clause` |
| The library and the statements | `package`, `hidden-package`, `define`, `constrain`, `choose`, `theorem`, `axiom`, `reserve` |
| Program text, for a runner | `define`, `attach` |
| The prover's aids, beside a book | `local`, `hints`, `instructions`, `measure` |
| The proofs and the library's proofs: entries | `define`, `lemma`, `choose`, `theorem`, `measure`, `witness`, `skip` |
| The proofs and the library's proofs: steps | `fact`, `instantiate`, `subsume`, `cut`, `substitute`, `beta`, `compute`, `induct`, `qed` |

A form whose word is not one that may stand where the form stands fails. In every text, an `in-package` statement may also stand wherever a form may (section 2); it is none of the forms of sections 4 to 6.

## 4. Statements

A statement is one form. `language.md`, section 6, says what each kind means, and `logic.md`, section 6, when each is admitted. Here is the exact form of each: the data after the word, in order, with nothing more and nothing less.

| Statement | Data |
|---|---|
| `(package NAME IMPORTS)` | `NAME` is a string. `IMPORTS` is a list of symbols. |
| `(hidden-package NAME IMPORTS)` | The same. |
| `(define RULERS D1 ... Dk)` | `RULERS` is the ruler-extenders: the symbol `KEYWORD::ALL`, or a list of symbols. Then one or more definitions. Each `Di` is a list of three elements, `(F FORMALS BODY)`: a symbol, a list of variables, and a term. |
| `(constrain FUNCTIONS FORMULAS)` | `FUNCTIONS` is a list of one or more lists `(F N)`, a symbol and the number of its arguments, an integer that is not negative. `FORMULAS` is a list of zero or more lists `(NAME TERM)`, a symbol and a term. |
| `(choose F BOUND FREE BODY FREE2)` | `F` is a symbol. `BOUND` is a list of one or more variables. `FREE` is a list of variables. `BODY` is a term. `FREE2` is `COMMON-LISP::NIL` or a list of as many variables as `FREE` has. |
| `(theorem NAME TERM)` | `NAME` is a symbol. `TERM` is a term. |
| `(axiom NAME TERM)` | `NAME` is a symbol. `TERM` is a term. |
| `(reserve NAME)` | `NAME` is a symbol. |

For example, ACL2's definition of `not`, as the ground theory holds it, is the statement

```
(define COMMON-LISP::NIL (COMMON-LISP::NOT (ACL2::P) (COMMON-LISP::IF ACL2::P (COMMON-LISP::QUOTE COMMON-LISP::NIL) (COMMON-LISP::QUOTE COMMON-LISP::T))))
```

Its ruler-extenders are `NIL`, the empty list: ACL2 stores none for a function that does not call itself, and they are not used.

**The ground theory** is the file [`ground.txt`](ground.txt). It has three words of its own. `(primitive F N)` says that `F` is a primitive function of `N` arguments. `(clause NAME L1 ... Ln)` gives a fact: `NAME` is a symbol or a string, and the `Li` are the literals of its clause, which are terms. `(specials LIST)` gives the symbols of the package `COMMON-LISP` that are never variables (`language.md`, section 5). Its `package` and `define` statements are written as above. No input may contain a `primitive`, a `clause` or a `specials` form.

**What canonical text costs.** Canonical text writes every symbol with its package, so the statement above is 155 bytes with its line feed (`sh canonicaliser/canonicalise.sh spec/ground.txt | grep -a '^(define COMMON-LISP::NIL (COMMON-LISP::NOT ' | wc -c`, 2026-11-28), where ACL2 prints the same body as `(IF P 'NIL 'T)`. In a text whose current package is `ACL2`, which imports `COMMON-LISP::NIL`, `NOT`, `IF`, `QUOTE` and `T`, the same statement may be written `(define NIL (NOT (P) (IF P (QUOTE NIL) (QUOTE T))))`. What canonical text gives in return is one text for each sequence of forms, which depends on no current package and on no writer's choice of layout: two texts read with the same packages hold the same forms exactly when their canonical texts are the same bytes, and that is how every comparison of texts is made (section 2). `PLAN.md` measures, in its second step, what writing every symbol with its package costs in the statements of real books.

## 5. The four inputs

A checker is a function of four sequences of bytes, given to it apart:

1. **the library**: statements that are taken as given, except those that the fourth input proves;
2. **the statements**: the statements of the book, and of the books it includes, each once and in order;
3. **the proofs**: the proofs of the obligations of the statements;
4. **the library's proofs**: proofs of obligations of statements of the library.

Any of the four may be empty.

**What is given is decided by the first and the fourth input, and by nothing else.** A statement is given exactly when it is a statement of the first input that has obligations and the fourth input does not prove it: its entry there is a `skip`, or the fourth input ends before the checker reaches it (section 7). With the fourth input empty, that is every such statement of the first. No word, no name, no flag and no position inside the second or third input marks a statement as given or as proved, so a book cannot place its own statements in the library, and a proof of the book's cannot stand for a proof of the library's: whoever runs the checker chooses the first and the fourth input, and the book is the second. The verdict counts what was given, so that a library with more in it than ACL2's own, or with less of it proved, shows in the count.

A statement of the library must be well formed and admissible in every way that needs no proof (`logic.md`, section 6), whether it is given or proved. What is not asked of a given statement is a proof.

**Program text** is no input of a checker. It is what a runner reads (`language.md`, section 4): a text of `define` forms, written as the statement is, of which a runner uses the definitions and not the ruler-extenders; and of forms `(attach F G)`, two symbols, which say that the runner runs the function `G` in place of the function `F`. `G` is not `COMMON-LISP::IF`, which ACL2 refuses to attach to a function (the form `refused "attach a function to IF"` of `checks/expected/facts.txt`). The program text of a book is read after that of the library, and where two `attach` forms name the same `F`, the later one is in force; so is the later of two `define` forms that define the same function, as where a book moves a function of the library from program mode into logic mode with `verify-termination` and its program text defines the function again. A runner also needs the packages, for `intern-in-package-of-symbol`, `pkg-imports`, `pkg-witness` and `symbol-package-name` (`language.md`, section 3): it takes them from the `package` and `hidden-package` statements of the ground theory, of the library and of the book's statements, and uses no other form of those texts.

**The prover's aids** are no input of a checker either. They are what a book gave ACL2's prover and has no logical content (`PLAN.md`, step 2), written beside the book's statements for a prover to use as it sees fit:

| Form | Data |
|---|---|
| `(local BOOK EVENT)` | `BOOK` is a string, the name of a book. `EVENT` is a local event of that book, as its source writes it. |
| `(hints NAME HINTS)` | `NAME` is the name that an event introduced, and `HINTS` the hints that the event gives. |
| `(instructions NAME INSTRUCTIONS)` | The same, for the instructions that an event gives to ACL2's proof builder. |
| `(measure F M REL HOW)` | `F` is a function that calls itself, `M` the measure and `REL` the well-founded relation that ACL2 stores for it, and `HOW` the string `"declared"` if the event that defined `F` declares a measure, and `"default"` if ACL2 chose it. |

## 6. The proofs

The third input is a sequence of **entries**, and so is the fourth. An entry is a **head**, which is one form, and then the proofs that the head calls for. A **proof** is one or more **steps**, each one form, and then the form `(qed)`.

| Head | What it is for | Proofs that follow |
|---|---|---|
| `(theorem NAME)` | The `theorem` statement named `NAME`. | One, of the clause whose one literal is the theorem's formula. |
| `(measure F M1 ... Mk)` | The `define` statement, or the `define` entry just before it, whose first function is `F` and which has `k` functions. `Mi` is the measure of the `i`-th function, a term. | One for each obligation of termination, in order (`logic.md`, section 6). |
| `(witness F G1 ... Gk)` | The `constrain` statement whose first function is `F`. `Gi` is the function that stands in for its `i`-th function. | One for each formula of the statement, in order. |
| `(skip NAME)` | A `theorem`, `define` or `constrain` statement, or the `define` entry just before it: `NAME` is the theorem's name or the first function's. | None. It is admitted without proof, and the verdict counts it. |
| `(define RULERS D1 ... Dk)` | A definition of the proof's own, in the form of a `define` statement. | None. If some body calls a function of the entry, the next entry is its `measure` or its `skip`. |
| `(lemma NAME L1 ... Ln)` | A fact of the proof's own: the clause of the literals `L1` to `Ln`, one or more terms. `NAME` is a symbol. | One, of that clause. |
| `(choose F BOUND FREE BODY FREE2)` | A function of the proof's own that is introduced by choice, in the form of a `choose` statement. | None. |

A statement **has obligations** if it is a `theorem`, a `define` in which some body calls a function of the same statement, or a `constrain` with at least one formula. A call in the executable half of an `mbe`, `a` in `(return-last 'mbe1-raw a b)`, and a list inside a constant are not calls for this test (`logic.md`, section 6). Every statement of the second input that has obligations has exactly one entry in the third, and the entries stand in the order of the statements. A statement with no obligations has no entry. Before the entry of a statement, the proofs may hold any number of `define`, `lemma` and `choose` entries, which are admitted and checked exactly as they stand, in order. They are how a proof states what a book wrote as local events, and anything else it needs.

**The library's proofs** are read against the library exactly as the proofs are read against the statements, with two differences. A statement of the library whose entry is a `skip` is given: the verdict counts it among the given, not among the skipped. And the library's proofs may end early: a statement of the library that the checker reaches when no form of them remains needs no entry and is given, so an empty fourth input gives every statement of the library that has obligations, and one that stops after the entry of some statement gives all such statements that follow it.

**Steps.** A step names a rule and gives what the rule takes. The steps of a proof are numbered from 1 in the order they stand, and a premise is the number of an earlier step of the same proof. `logic.md`, section 5, defines the rules.

| Step | Premises | Other data |
|---|---|---|
| `(fact NAME)` | None. | The name of a fact: a symbol or a string. |
| `(instantiate P S)` | `P` | `S` is a substitution: a list of lists `(V TERM)`, a variable and a term. |
| `(subsume P L1 ... Ln)` | `P` | Zero or more terms, the literals of the conclusion. |
| `(cut P Q)` | `P`, `Q` | None. |
| `(substitute P Q I J1 ... Jk)` | `P`, `Q` | `I` is the number of a literal, from 1. Each `J` is the number of an argument, from 1. |
| `(beta TERM)` | None. | A lambda application. |
| `(compute TERM)` | None. | A call of a primitive function on constants. |
| `(induct P Q PHI M SS)` | `P`, `Q` | `PHI` and `M` are terms. `SS` is a list of substitutions. |

The conclusion of a step is not written: the checker computes it. A proof proves a clause when the conclusion of its last step is exactly that clause: the same literals in the same order. **A proof with no step proves nothing**: a `(qed)` with no step before it fails.

**An example.** [`example/statements.txt`](example/statements.txt) holds one theorem, that every object equals itself, and [`example/proofs.txt`](example/proofs.txt) its proof in seven steps from the facts of the ground theory. `logic.md`, section 8, goes through it.

## 7. The order of checking

A checker does exactly this, and stops at the first form that fails.

1. It starts with the ground theory: its packages, functions and facts.
2. It takes the forms of the library in order. Each must be a form of the format, every symbol in it must exist (`language.md`, section 2), and it must be a statement that meets every condition of its kind except the obligations (`logic.md`, sections 6 and 7). If the statement has obligations and no form of the library's proofs remains, the statement is **given**. If it has obligations and a form remains, the checker reads the library's proofs from where it stopped (a form remains whenever what is left of them is more than whitespace and `in-package` statements with nothing wrong in them, and one that is not a whole form fails when it is read: sections 1 and 2):
   - while the next head is a `define`, a `lemma` or a `choose`, it admits or checks that entry;
   - the next head must then be the entry of this statement: `theorem`, `measure`, `witness` or `skip`, with this statement's name. With a `skip` the statement is **given**. With one of the others the checker checks the proofs of that entry, and the statement is **proved**.
3. When the library is done, its proofs must be done too. Nothing is read from the proofs until then.
4. It takes the forms of the statements in order. Each must pass the same tests as a form of the library, with the one more that a book may not define a function whose name is a symbol of `COMMON-LISP` (`language.md`, section 6). If the statement has obligations, the checker then reads the proofs from where it stopped:
   - while the next head is a `define`, a `lemma` or a `choose`, it admits or checks that entry;
   - the next head must then be the entry of this statement: `theorem`, `measure`, `witness` or `skip`, with this statement's name. It checks the proofs of that entry.
5. When the statements are done, the proofs must be done too.

An `in-package` statement is taken in its place, and sets the current package for the forms after it (section 2). It is not counted, and when it is wrong, the form after it fails.

A statement of the library or of the statements that is the same as an earlier statement of either, with the same word and equal data, is not tested again: it is admitted, adds nothing and takes no entry (`language.md`, section 6). The two may be laid out differently, and a symbol may be written bare in one and with its package in the other: they are the same exactly when their canonical texts are (section 2).

A form **fails** when it is not a form of the format (sections 1 and 2), when a symbol in it does not exist, when its word may not stand there, when it does not have the data of its kind, when a condition of `logic.md` on it does not hold, or when a budget of section 8 is passed. A `(qed)` fails when the proof it ends has no step or does not prove its clause. When the proofs end before a statement of the second input with obligations has everything it calls for, the statement fails. That is so wherever they end: before the head of the statement's entry; after `define`, `lemma` or `choose` entries that stand before it; inside a proof, after its head or after some of its steps; between the proofs of one entry; or after a `define` entry that still waits for its `measure` or `skip`. No form of the proofs fails because the proofs end. When the statements are done and a form of the proofs remains, that form fails.

All of this holds of the library's proofs and the statements of the library, with one difference: a statement of the library that the checker reaches when no form of the library's proofs remains is given, and no form fails. If a form remains then, and the library's proofs end before the statement has everything it calls for, the statement fails, wherever they end: after `define`, `lemma` or `choose` entries that stand before its entry, inside a proof, between the proofs of one entry, or after a `define` entry that still waits for its `measure` or `skip`. When the library is done and a form of its proofs remains, that form fails.

Each test of a form uses only the forms that the order above puts before it, so the first form that fails is the same for every checker, whether it reads each input whole before it starts or one form at a time.

## 8. Budgets

Every check is bounded, so that no input makes a checker run without end. The bounds are stated in sizes, not in time, so that two checkers reject the same forms.

The **size** of a datum is 1 for an atom, and for a cons 1 more than the sizes of its `car` and its `cdr` together. The size of a clause is the sum of the sizes of its literals.

| Budget | Bound | The form that fails |
|---|---|---|
| The conclusions of the steps of one proof | Their sizes sum to at most 2<sup>26</sup> (67,108,864). | The step whose conclusion passes the bound. |
| The obligations of termination of one `define` | Their sizes sum to at most 2<sup>26</sup>. A clause that is left out because it is the same as an earlier one (`logic.md`, section 6) does not count. | Its `measure` head. A `skip` is not affected: it asks for no obligation. |

**Why these two are enough.** Reading a form takes time bounded by a polynomial in its length, with the whitespace before it: in proportion to that length, except for its numbers, whose values a reader computes from their digits and, for a fraction, confirms to be in lowest terms, and its bare symbols, for each of which a reader looks up the imports of the current package. The conclusion of a `fact` step is a clause that an earlier form stated or an earlier proof concluded. The conclusions of `subsume`, `cut`, `substitute` and `induct` are no larger than their premises and the data of their own steps together. `compute` takes its arguments from its own step, and the value of a primitive is found in time bounded by a polynomial in the length of that step, or is the list of imports that an earlier statement gave. The conclusions of `instantiate` and `beta` are no larger than the product of two such sizes. Without a bound, a chain of `instantiate` steps could square a size at every step; the first budget stops that, and bounds the work of every comparison, since each compares conclusions or data of a form. The obligations of a definition are built by substitution through nested lambdas, which can double a size at every level; the second budget stops that. A checker must find the size of what it is about to build without building it, which the sizes of the parts allow. To leave out a clause of termination that is the same as an earlier one, a checker compares it with the clauses it keeps; only a clause whose size is that of a clause kept can be the same, and that size is within the budget.

Within the budgets a check can still be slow: a `subsume` step compares each literal of its premise with each literal that the step writes. The bounds make every check end; they do not make it fast.

## 9. The verdict

A checker writes one line, ended by a line feed. It is one of three.

```
accepted
provisional skipped S assumed A given-definitions D given-facts F
rejected INPUT N
```

- **`accepted`**: every form was admitted, every obligation was proved, and all four counts below are 0.
- **`provisional ...`**: every form was admitted and every proof given was checked, and at least one count is not 0. Each count is written in decimal with no leading zero.
  - `S`, **skipped**: the entries `(skip NAME)` in the proofs, and those in the library's proofs that follow a `define` entry and are for it.
  - `A`, **assumed**: the `axiom` statements among the statements.
  - `D`, **given definitions**: the statements of the library that are given and are a `define` or a `constrain`. Their termination, or their witness, was not shown.
  - `F`, **given facts**: the `theorem` statements of the library that are given, and the `axiom` statements of the library.
- **`rejected INPUT N`**: `INPUT` is `library`, `statements`, `proofs` or `library-proofs`, and `N` is the number, counted from 1 and written in decimal, of the first form of that input that fails, in the order of section 7, with the forms counted as section 1 counts them. The place is the name of what failed: a form is one statement, one head or one step.

Nothing is accepted by default. A statement of the second input with obligations and no entry is a rejection; a proof with no step is a rejection; a skipped proof, an assumed axiom and a given statement each add to a count, and any count that is not 0 makes the verdict provisional.

A checker may write more lines after the first, to say what it found. They are not specified, and nothing may be concluded from them.
