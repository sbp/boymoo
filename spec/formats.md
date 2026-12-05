# The interchange formats

This document specifies ACL2 Core events and Boymoo's proof format. The checker reads the **library**, the **statements** of a book, the **proofs**, and the **library's proofs**. A statements document together with its proofs constitutes the book as checked by Boymoo. The inputs share the data syntax of sections 1 and 2. Sections 4 to 6 specify statements, program text and proof entries. The files `language.md`, `logic.md`, `formats.md` and `ground.txt` are in `spec/`. Other paths are from the root of the repository.

ACL2 Core and ACL2 Light documents must pass the ACL2 event admission test of `spec/language.md`. The command is `sh checks/run.sh admission`. The data syntax is tested by `sh checks/texts.sh`, which compares the canonicaliser of section 2 with `checks/reader.py`. The two readers must produce the same canonical text or reject the same form.

The terms used here are defined in `spec/language.md` (data, symbols, terms, statements) and [`logic.md`](logic.md) (clauses, facts, rules, obligations).

## 1. Texts and forms

A **text** is a sequence of bytes. Inside a string, inside a part between bars, and as the one byte of a character (section 2), any byte from 0 to 255 may stand. Everywhere else, comments included, each byte is 10, the line feed, or has a value from 32 to 126: there the text is printable ASCII, with no tab and no carriage return, and neither is ever whitespace. The four inputs are texts, and so are the ground theory, program text and the prover's aids (sections 4 and 5).

**Whitespace** is a run of one or more spaces (the byte 32), line feeds and comments. A **comment** begins with a `;` that stands outside a string, outside a part between bars and outside the text of a character (section 2), and runs up to the next line feed, which is whitespace too, or to the end of the text. There is no other kind of comment: `#|` begins none. Inside a string or between bars, `;` is an ordinary character, written as itself, and `#\;` is the character `;`.

A text is a sequence of **forms**, with whitespace between them. Each form is a parenthesized list with a **head** and zero or more data after it.

```
(head datum datum ...)
```

In an ACL2 event form the head names the ACL2 event. It is written with lower-case letters and hyphens. Use the `ACL2::` prefix when qualification is needed. Before an `in-package` switch, the default for an event head is the package `ACL2`. After a switch, a bare event head must denote ACL2's event in the current package. An embedded event head is a datum and uses its home package, as in `COMMON-LISP::DEFUN` inside `mutual-recursion`. The heads of proof and aid forms are lower-case words independent of the current package. Sections 3 to 6 specify the forms allowed in each kind of input.

**Where whitespace stands.** Inside a form, whitespace separates the head and the first datum, consecutive data, and the dot of a dotted list from its neighbors (section 2). These separators and the separator between forms contain at least one byte of whitespace. For example, the second form of `(defmacro ACL2::X COMMON-LISP::NIL COMMON-LISP::NIL)(defmacro ACL2::Y COMMON-LISP::NIL COMMON-LISP::NIL)` fails. A head or first list element follows its opening parenthesis immediately. The closing parenthesis immediately follows the last datum, or the head if the form has no arguments. Leading and trailing whitespace around the sequence of forms is optional. The one space inside a complex rational such as `#C(1 2)` is part of the atom.

**Where a form ends.** A form begins at the first byte after the whitespace before it, which must be an opening parenthesis, and ends at the closing parenthesis that matches it, never at a line feed. A parenthesis in a string, between bars, in a comment, or as the byte of a character, as in `#\(`, opens and closes nothing; and a space or a line feed inside a string, between bars or as the byte of a character is a character of the atom, not whitespace. So a form may be written over several lines, and several forms may stand on one line. The next form begins at the next byte that is not whitespace. A text that is empty, or is all whitespace, has no forms.

**Which form fails.** Each form owns the whitespace before it, so a byte that may not stand in a text, met in a comment between two forms, makes the second of them fail (section 7). Whatever follows the whitespace after a form is counted as the next form, and fails if it is not one: a `)` that closes nothing, an atom outside any form, or a form that the end of the text leaves unfinished. A text that ends in whitespace holding a byte that may not stand in a text has one more form after its last, which fails. The checker numbers forms from 1 in order. It handles `in-package` and the native declaration settings before numbering the next form (sections 2 and 4). The numbers in a verdict refer to this order (section 9).

**Layout.** A text can vary its whitespace wherever separators are allowed. The **canonical text** chooses one layout and symbol spelling (section 2). The datum syntax uses explicit `COMMON-LISP::QUOTE` lists and the spellings in section 2. ACL2 Light has its own source syntax, specified in `bootstrap/light-to-core.core`.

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

**The two parts of a symbol.** A **plain** character is an upper case letter `A` to `Z`, a digit, or one of `-+*/<=>!?$%&_^~.@`. A part that is not empty and has only plain characters is written as itself. Any other part is written between two bars, `|`: the character `|` is written `\|`, the character `\` is written `\\`, and every other character, whatever its code, is written as itself, its one byte; a `\` followed by any other byte is not the text of any datum. A part that can be written as itself is never written between bars. So `ACL2::X`, `ACL2::|abc|`, `ACL2::||`, `ACL2::|a\|b|` and `|MY PKG|::X` are symbols. A lower case letter is not a plain character, so a part that holds one is always written between bars, as in `ACL2::|abc|`; no reader changes the case of a letter.

**Bare symbols.** A symbol may also be written as the text of its name alone, with no package name and no `::`: a **bare symbol**. Its name is written as the name of any symbol is, so `CAR`, `BINARY-+`, `|car|`, `|a b|` and `||` are bare symbols. `|CAR|` is not the text of any datum, because `CAR` can be written as itself; nor is `car`, so the symbol named `CAR` is written `CAR`, and a reader rejects `car`.

**What a bare symbol means.** A bare symbol is read in the **current package**. With current package `P`, a bare name `N` resolves to the symbol named `N` that `P` imports if it imports one, or to `P::N`. The initial world and the earlier package declarations supply the imports. The resolved package must be accessible. The checker rejects a literal in a hidden package in an event document or proof certificate, including in a local symbol table even if the proof never uses that symbol. See `spec/language.md`, section 2.

**The event `in-package`.** The form `(in-package NAME)` sets the current package for the following forms in the same text. `NAME` is the string name of an existing open package. In an event document, qualify the head as `ACL2::in-package` where its bare spelling resolves to a different symbol. A proof certificate and a runner's term input use the unqualified `in-package` control form. The data reader begins each input with no current package for bare data symbols. Event heads use the default of section 1.

The checker processes a package switch before counting the next form. A malformed switch makes that form fail, or makes a form after the last fail if the text ends there. Canonical text qualifies the symbols and omits the switches.

**Telling the kinds apart.** The first byte decides: `(` begins a cons, `"` a string, and `#` a character or a complex rational; `|` or a plain character begins a part, which is a part between bars or a run of plain characters; and any other byte begins no datum. A part with `::` after it is the package name of a symbol, and the name follows the `::`. A part between bars with no `::` after it is the name of a bare symbol. A run of plain characters with no `::` after it is read by the first of these rules that applies:

1. if it is the text of an integer or a fraction, by the table above, it is that number;
2. if it holds a digit and begins with a digit, `+`, `-`, `.`, `^` or `_`, or if it is made only of dots, it is the text of no datum, with one exception: inside a list, a run that is the one character `.`, standing after at least one element and before the last, is the dot of a dotted list;
3. otherwise it is the name of a bare symbol.

So `CAR`, `+`, `-`, `X1` and `A.B` are bare symbols, while `007`, `-0`, `+5`, `2/4`, `1.`, `1+`, `1.5`, `_1`, `..`, and a `.` that is not the dot of a dotted list, are the text of no datum. The reason is that a bare symbol means to ACL2 what it means here: ACL2 reads each bare symbol that rule 3 accepts as the symbol of that name, while it reads `-0` as 0, `+5` as 5, `1.` as 1 and `2/4` as 1/2, and refuses `1.5` (`EDGE-CASES.md`, entries 5.2 and 5.5, with the reading tests of `checks/edge.lsp`, which `sh checks/run.sh` runs). Rule 2 covers every potential number of the Common Lisp standard (its section 2.3.1.1), and so it also refuses a few runs that ACL2 reads as symbols, such as `1+`. A symbol whose name rule 1 or rule 2 catches, such as the one named `12` or the one named `1+`, is written with its package, as `ACL2::12`, which ACL2 reads as that symbol.

**Lists.** The cons whose `car` is `a` and whose `cdr` is the list `(b c)` is written `(a b c)`, never `(a . (b c))`. The empty list is the symbol `COMMON-LISP::NIL`, written as a symbol is, never `()`. What follows the `.` of a dotted list is always an atom other than `COMMON-LISP::NIL`, however that symbol is written: in a text whose current package is `ACL2`, which imports `COMMON-LISP::NIL`, `(ACL2::A . NIL)` is not the text of any datum.

**One datum for each text.** Read with the same packages declared and the same current package, each text of a datum is the text of exactly one datum. A datum may have more than one text: the whitespace inside a cons may differ, and a symbol may be written with its package or bare. A reader rejects every text that these rules do not give.

**Canonical text.** Canonical text writes one line feed after each form and one space for each separator inside it. Event heads are unqualified and lower case. Symbols in the arguments are written with their home package. Whitespace outside forms, comments and `in-package` events are omitted. Native settings such as `set-ignore-ok` are preserved. A text with no forms has empty canonical text. Line feeds inside atoms remain part of their data, so a canonical form can span more than one line. A tool reads forms by their syntax.

**The canonicaliser.** The canonicaliser is a program written in ACL2 Core, in `canonicaliser/`: `package.core` declares its package, `canonicaliser.core` reads texts in this format and writes their canonical text, and `entry.core` is the entry by which it runs compiled, by the compiler of `compiler/`, as every component does. From the root of the repository,

```
sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
```

runs the compiled canonicaliser and writes the canonical text of each `FILE` in order. The compiler's build uses the reference runner for the same command before a compiled executable exists. The `-w` option selects form kinds. `-w define` selects definitions. `-w package` and `-w hidden-package` select the respective package declarations. The output preserves each selected event. The package declarations of the initial world and those from the files in order provide context. Each `-p FILE` supplies additional context and is checked. Only the subject files contribute output. The canonicaliser reports a data error with the file and form and exits with status 1. The canonicaliser is a layout tool and preserves hidden-package literals in proof and aid data. The checker enforces the accessibility rule above. See `canonicaliser/README.md` for command details.

**Comparing texts.** Every comparison of texts, whether by `cmp`, by `diff`, by a checksum, or by sorting or counting their forms, compares their canonical texts, as the canonicaliser writes them. No writer of a text is required to write canonical text, and no reader and no tool may assume that one did. A reader does not ask for canonical text, and rejects every text that breaks the rules of section 1 or of this section.

## 3. Heads

| Where | Heads |
|---|---|
| Every text | `in-package` |
| The library and the statements | `defpkg`, `defun`, `mutual-recursion`, `verify-termination`, `defstobj`, `encapsulate`, `defchoose`, `defthm`, `defaxiom`, `defmacro`, `set-ignore-ok`, `set-irrelevant-formals-ok` and `set-bogus-mutual-recursion-ok` |
| Program text | `defpkg`, `defun`, `defund`, `mutual-recursion`, `verify-termination`, `defstobj`, `encapsulate`, `defchoose`, `defattach`, `defthm`, `defaxiom`, `defmacro`, `set-ignore-ok`, `set-irrelevant-formals-ok`, `set-bogus-mutual-recursion-ok`, `local`, `in-theory` and the settings of section 5 |
| The prover's aids, beside a book | `local`, `hints`, `instructions`, `measure` |
| The proofs and the library's proofs | `by`, `c`, `define`, `lemma`, `choose`, `skip`, `end`, `fail` |

Each form must have a head allowed at its position. An `in-package` event sets the reading context as specified in section 2.

## 4. Statements

A statement is one ACL2 event. `language.md`, section 6, gives its meaning, and `logic.md`, section 6, gives the conditions for the checker's admission. The names denoted by `F` and the names of formulas are symbols. A term has the translated term syntax of `language.md`, section 5.

| Event | Arguments |
|---|---|
| `(defpkg NAME (COMMON-LISP::QUOTE IMPORTS))` | `NAME` is a package name and `IMPORTS` is the list of symbols it imports. |
| `(defpkg NAME (COMMON-LISP::QUOTE IMPORTS) COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)` | A hidden declaration of the package. |
| `(defun F FORMALS DECLARATIONS... BODY)` | `FORMALS` is a list of variables. The declarations can give ruler extenders and other ACL2 settings. `BODY` is a term. |
| `(mutual-recursion D1 ... Dk)` | The definitions `Di` are `COMMON-LISP::DEFUN` forms in their order in the group. |
| `(verify-termination F DECLARATIONS...)` | Reclassify an initial-world program function and its group into logic mode. The arguments match an entry of the initial-world declaration described below. |
| `(defstobj NAME)` | Declare a single-threaded object with no fields, using ACL2's default names for the recognizer, creator and live variable. |
| `(encapsulate SIGNATURES LOCAL-DEFINITIONS... THEOREMS...)` | The signatures introduce the constrained functions. The named `defthm` events give their constraint formulas. |
| `(defchoose F BOUND FREE BODY)` | `BOUND` is a list of one or more variables, `FREE` is a list of variables and `BODY` is a term. A strengthened choice adds `KEYWORD::STRENGTHEN COMMON-LISP::T` after the body. |
| `(defthm NAME TERM KEYWORD::RULE-CLASSES RULES)` | A theorem statement. `RULES` is `COMMON-LISP::NIL` or the well-founded relation class described below. |
| `(defaxiom NAME TERM KEYWORD::RULE-CLASSES COMMON-LISP::NIL)` | An axiom statement. |
| `(defmacro NAME COMMON-LISP::NIL COMMON-LISP::NIL)` | Reserve `NAME`. |

An ordinary or hidden `defpkg` in a document lists its imports in ACL2's stored order, sorted by symbol name. The initial world has ACL2's startup imports in their startup order. See [package declarations](logic.md#package-declarations).

The ruler extenders of a recursive statement are given by `(COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::RULER-EXTENDERS RULERS))`. `RULERS` is `KEYWORD::ALL` or a list of symbols. The members of a `mutual-recursion` use the same ruler extenders. A nonrecursive definition can omit the declaration. Statement definitions can include `:guard`, `:measure`, `:well-founded-relation`, `:non-executable` and `:stobjs` for ACL2 admission. A supplied `:mode` is `:logic`, a supplied `:verify-guards` value is a symbol, and a supplied `:non-executable` value is `COMMON-LISP::T` or `COMMON-LISP::NIL`. The checker uses the measure supplied by the proof entry.

The native settings `(set-ignore-ok FLAG)` and `(set-irrelevant-formals-ok FLAG)` can precede definitions when ACL2 needs them to admit their bodies. `FLAG` is `COMMON-LISP::T`, `COMMON-LISP::NIL` or `KEYWORD::WARN`. The settings affect ACL2 admission and have no proof obligations of their own.

`(set-bogus-mutual-recursion-ok FLAG)` sets whether ACL2 admits a group of two or more functions in which a member calls none of the group's functions. The initial flag is `COMMON-LISP::NIL`. `COMMON-LISP::T` permits such a group and `KEYWORD::WARN` permits it with a warning. This event takes effect in order, has a form number and has no proof obligation.

`ACL2::*BOYMOO-INITIAL-UPGRADES*` in the ground theory records the supported reclassifications. Each record gives the event arguments, its ruler extenders and the group of translated definitions in ACL2 order. The ground check obtains these records from the logic-mode definitions that `system/kestrel` and `system/extend-pathname` install. The checker introduces the equations through the same proof rules as for a definition. Program text supplies the ACL2 proof context and continues to use the executable definitions in the initial world.

A theorem that establishes a well-founded relation for later native definitions uses `KEYWORD::WELL-FOUNDED-RELATION` as its rule class. ACL2 registers the relation for later `:well-founded-relation` declarations. The theorem gives its original formula without hints. Its proof certificate proves that formula by the same rules as any other theorem statement.

A translated recursive body can use ACL2's `mbe` form of `return-last` to supply a single-value context for admission. In the following form, `BODY` is the same term in each branch. The identity lambda supplies the executable branch's single result. The logical branch carries the original body and its termination obligations.

```lisp
(ACL2::RETURN-LAST (COMMON-LISP::QUOTE ACL2::MBE1-RAW)
  ((COMMON-LISP::LAMBDA (ACL2::BM-RESULT) ACL2::BM-RESULT) BODY)
  BODY)
```

A source non-executable function remains in logic mode. Its native `:non-executable t` declaration accompanies the stored logical body, including ACL2's `return-last` with `throw-nonexec-error`. The proof uses the retained equation. A call at run time reaches the non-executable error.

A constraint signature is `((F INPUT ...) ACL2::=> OUTPUT)`. Each input position has the marker `COMMON-LISP::*` for an ordinary argument or `ACL2::STATE` for the single-threaded object. The output has one such marker or an `ACL2::MV` form with the markers for two or more results in order. For example, `((F COMMON-LISP::* COMMON-LISP::* ACL2::STATE) ACL2::=> (ACL2::MV COMMON-LISP::* COMMON-LISP::* ACL2::STATE))` declares two ordinary arguments and `STATE`, and returns two ordinary values and `STATE`.

Each signature has one native witness `(ACL2::LOCAL (COMMON-LISP::DEFUN ...))` before the formulas. The witness takes the number of arguments in its signature. Its `:stobjs` declaration and returns follow the signature. The body uses names available at the event, including the witness itself and the preceding witnesses. Calls with known arities have the declared numbers of arguments. The witness can verify its guards when a later witness's guard calls it. The constraint formulas are `(ACL2::DEFTHM NAME TERM KEYWORD::RULE-CLASSES COMMON-LISP::NIL)` forms in order. The checker takes its logical witnesses from the proof format of section 6 and counts the signature's input positions as the function's arity.

A signature can add `KEYWORD::FORMALS (X ...) KEYWORD::GUARD GUARD` after its output. The formals name the input positions for the guard. When the program attaches a target function to the constrained function, ACL2 uses the signature's guard to establish the target's guard. The argument markers still determine the logical arity.

The `:strengthen t` option selects ACL2's strengthened axiom. ACL2's `generate-variable-lst-simple` chooses its second list of free variables. The checker uses the same generated names, and a proof cites the resulting formula. See [choice in the logic specification](logic.md#choice).

An exported formula can contain `ACL2::SYNP` data for a syntactic hypothesis. If the third argument is a quotation that names a proof helper outside the statements and the initial world, the export can give that argument the following spelling.

```lisp
((COMMON-LISP::LAMBDA (ACL2::BOYMOO-SYNP-DATA) ACL2::BOYMOO-SYNP-DATA)
 ORIGINAL-QUOTE)
```

The identity application gives ACL2 the same original quoted data. The checker and readback use `ORIGINAL-QUOTE` as the third argument for logical comparison. Program proof support retains the native syntactic hypotheses and rule classes that ACL2 uses in proofs.

**The initial world.** `spec/ground.txt` is startup source. It declares packages and definitions with `defpkg` and `defun` and states ACL2's axioms with `defaxiom` under their own names. `defconst` gives `ACL2::*BOYMOO-PRIMITIVE-ARITIES*` as a quoted list of `(F N)` pairs, `ACL2::*COMMON-LISP-SPECIALS-AND-CONSTANTS*` as a quoted list of special symbols and `ACL2::*BOYMOO-INITIAL-NAMES*` as a quoted list of names occupied at startup. Ground theorems use `defthm` with names in the `ACL2::BM-CLAUSE-` family. A single literal is written as itself. A clause with several literals is written as a `COMMON-LISP::OR` of its literals in order. The proof format names each checked clause by the lower-case string after `BM-CLAUSE-`. `sh checks/run.sh ground` compares the startup source with ACL2's own world. See [the ground theory](logic.md#3-the-ground-theory).

The generator uses ACL2's `new-namep` to obtain the occupied names from the stock ACL2 world. The checker reserves those names when admitting ordinary events. The startup definitions and formulas supply the functions and facts that a proof can use.

## 5. The four inputs

With the ground theory supplied as specified in section 6, the checker reads four separate sequences of bytes.

1. **the library**: statements that are taken as given, except those that the fourth input proves;
2. **the statements**: the statements of the book, and of the books it includes, each once and in order;
3. **the proofs**: the proofs of the obligations of the statements;
4. **the library's proofs**: proofs of obligations of statements of the library.

Any of the four may be empty.

**What is given is decided by the first and the fourth input, and by nothing else.** A statement is given exactly when it is a statement of the first input that has obligations and the fourth input does not prove it: its entry there is a `skip`, or the fourth input ends before the checker reaches it (section 7). With the fourth input empty, that is every such statement of the first. No word, no name, no flag and no position inside the second or third input marks a statement as given or as proved, so a book cannot place its own statements in the library, and a proof of the book's cannot stand for a proof of the library's: whoever runs the checker chooses the first and the fourth input, and the book is the second. The verdict counts what was given, so that a library with more in it than ACL2's own, or with less of it proved, shows in the count.

A statement of the library must be well formed and admissible in every way that needs no proof (`logic.md`, section 6), whether it is given or proved. What is not asked of a given statement is a proof.

In a startup audit the first input supplies the verified native initialization declarations and the fourth gives their proofs in declaration order. Each proof sees the preceding startup declarations and their proved or given facts. The book's statements and proofs use the ordinary rules. See [the library rules](logic.md#7-the-library) and the audit command in `prover/README.md`.

**Program text** is the input to a runner or compiler (`language.md`, section 4). It contains ACL2 definitions in the forms of section 4. A definition can give `:measure`, `:well-founded-relation`, `:guard`, `:verify-guards`, `:normalize`, `:mode`, `:non-executable` or `:stobjs` in `xargs` and `ignore` or `ignorable` declarations on formals. Program text supplies the native proof support for its logic-mode definitions, including source termination hints and supporting lemmas. Native `local` and `in-theory` events establish that proof context in ACL2. A function in program mode carries an explicit `:mode :program` declaration. The admission report identifies any source logic-mode definition that needs program-mode admission and gives the obstruction.

Theorems, axioms and macros in program text can supply facts and expansions for ACL2's admission of subsequent events. Program proof support can use ACL2's rule classes, theorem hints and a native `local` inclusion of an ACL2 system book.

Program text can preserve a source `defund`, including `ACL2::DEFUND` inside `mutual-recursion`, when ACL2's proof needs its definition rule disabled.

A definition with an explicit multiple-result signature can use ACL2's native `mv` with the original return expressions in order. This preserves the result positions required by single-threaded objects or by an attachment. A definition that takes `STATE` or a fieldless single-threaded object carries its `:stobjs` declaration. The decoded logical term is the proper list of the result values in order. The same spelling can stand in a statement when ACL2 needs it to admit the definition.

When the native result signature has several values, `mv-let` binds the ordered result variables from one evaluation of `VALUE`. This can include a final `STATE` result. A native `let` with one `STATE` binding can replace a translated lambda that passes its other formals unchanged. Both forms can occur in statements and programs. They preserve the logical binding and the variable order of ACL2's translation.

```lisp
(ACL2::MV-LET (RESULT ... ACL2::STATE) VALUE
  (COMMON-LISP::DECLARE (COMMON-LISP::IGNORABLE RESULT ... ACL2::STATE))
  BODY)
(COMMON-LISP::LET ((ACL2::STATE VALUE)) BODY)
```

An `IGNORE` declaration in `MV-LET` preserves ACL2's `HIDE` around the `MV-NTH` projection of that ignored value in the translated term. `IGNORABLE` allows a binding that the body may leave unused. ACL2's translation uses `ACL2::MV` for the value list, or the first available `ACL2::MV0`, `ACL2::MV1` and so on. These names avoid the variables of `VALUE` and the free variables that the binding passes through from `BODY`.

When a producer with several ordinary results supplies one list argument or result, a statement or program can use the following native single-result context. `N` is the number of results and is at least two.

```lisp
((COMMON-LISP::LAMBDA (ACL2::BOYMOO-MV-LIST-DATA) ACL2::BOYMOO-MV-LIST-DATA)
 (ACL2::MV-LIST (COMMON-LISP::QUOTE N) PRODUCER))
```

ACL2 evaluates the application to the list of results. The checker and readback recover `PRODUCER` from this exact identity application. A source call of `MV-LIST` outside that application remains part of the logical term.

A `(defattach F G)` sets the attachment of `F` to `G`. Its signature, constraints and guard verification must meet ACL2's requirements. Native `encapsulate` and `defchoose` events can introduce functions that the program calls. An `encapsulate` can supply signatures and local witnesses alone for functions whose constraint formulas are unnecessary for attachment. It retains the formulas that ACL2 needs for attachment admission. At run time, a call of `F` uses its attachment's target when supplied. The runner reads the library before the program and uses the last definition or attachment of each function. The document must also satisfy ACL2's rules for name redefinition and attachment. The runner uses the package declarations for `intern-in-package-of-symbol`, `pkg-imports`, `pkg-witness` and `symbol-package-name` (`language.md`, section 3).

An attachment to a predefined ACL2 function uses `(defattach (F G) KEYWORD::SYSTEM-OK COMMON-LISP::T)`. An attachment to an `apply$` warrant carries the warrant's native `encapsulate` with its local choice witness, definition witness and proof hints. The source `BADGE-TABLE` update precedes the attachment and supplies ACL2 with the warrant's badge.

The build commands supply entry, target and heap-size settings as ACL2 `table` events. Each setting stores a value in `ACL2::BOYMOO-PROGRAM`. The compiler's input and the runner in the bootstrap take the entry from the same table form.

| Form | Value |
|---|---|
| `(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE F))` | The entry function `F`. |
| `(table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::LINUX)` | AArch64 Linux. |
| `(table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)` | x86-64 Linux. |
| `(table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT N)` | Each copy space of the compiler's generated collector has `N` mebibytes. |

`compiler/README.md` gives the defaults and the bounds on these settings.

**The prover's aids** are no input of a checker either. They are what a book gave ACL2's prover and has no logical content (`PLAN.md`, step 2), written beside the book's statements for a prover to use as it sees fit:

| Form | Data |
|---|---|
| `(local BOOK EVENT)` | `BOOK` is a string, the name of a book. `EVENT` is a local event of that book, as its source writes it. |
| `(hints NAME HINTS)` | `NAME` is the name that an event introduced, and `HINTS` the hints that the event gives. |
| `(instructions NAME INSTRUCTIONS)` | The same, for the instructions that an event gives to ACL2's proof builder. |
| `(measure F M REL HOW)` | `F` is a function that calls itself, `M` the measure and `REL` the well-founded relation that ACL2 stores for it, and `HOW` the string `"declared"` if the event that defined `F` declares a measure, and `"default"` if ACL2 chose it. |

## 6. The proofs

The proofs and the library's proofs are sequences of forms. Each form other than a package switch supplies one or more **entries**. An entry can satisfy a pending statement's obligations or introduce a definition, lemma or choice function that is available to subsequent entries. The checker pairs entries with statements in statement order. Each proofs field starts with its current package unset.

In the checker's executable input frame the first document field is the ground theory, followed by the four documents in the order of section 5. The default ground field is `spec/ground.txt`, including for the startup audit. A field consists of its length as four unsigned big-endian bytes, followed by that many bytes. A field with length zero supplies an empty document. A startup audit frame prefixes the five document fields with a header field containing the bytes `initial-library-audit`. `compiler/frame.sh` writes these fields.

A statement **has obligations** if it is a theorem, a definition in which some body calls a function of the same statement, or a constraint with at least one formula. The recursion test omits the contents of a quoted constant and the executable half of an `mbe` (`logic.md`, section 6). Statements without obligations consume no entry. A recursive `define` takes its own entry before checking resumes on the pending statement of the fixed input.

### Entries

| Form | Pending statement or local admission |
|---|---|
| `(by PROOF)` | A theorem. `PROOF` proves the clause whose sole literal is its formula. |
| `(by M1 ... Mk PROOF1 ... PROOFn)` | A recursive definition of `k` functions. Give one measure per function, then one proof of each termination obligation, in order. |
| `(by W1 ... Wk PROOF1 ... PROOFn)` | A constraint on `k` functions. Give one witness function name per constrained function, then one proof of each witness obligation, in order. |
| `(c G1 ... Gs F1 ... Fk ...)` | One or more groups of count certificates, described below. |
| `(skip)` | Admit the pending statement or recursive local definition with its obligations unproved. Section 9 specifies the count. |
| `(define RULERS D1 ... Dk)` | Introduce `k` functions, with `k` at least one. Each `Di` is `(F FORMALS BODY)`. `RULERS` is `KEYWORD::ALL` or a list of symbols. A recursive group requires a `by`, `c` or `skip` entry next. |
| `(lemma NAME PROOF L1 ... Ln)` | Admit a fact named by the symbol `NAME`. Its clause and the goal of `PROOF` are the `n` written literals, with `n` at least one. |
| `(choose F BOUND FREE BODY FREE2)` | Introduce a choice function. Supply `FREE2` explicitly for a strengthened choice. `COMMON-LISP::NIL` selects the basic axiom. |
| `(end)` | Reject at the pending statement of the library or book. With no pending statement at the end of the fixed input, reject as an extra form in the proofs field. |
| `(fail)` | Reject at this form in the proofs field. |

Each integer measure in a `by` entry must be a positive one-based index `j` in the formal parameter list of its function. It denotes `(ACL2::ACL2-COUNT V)` for formal `V` at position `j`. A bare `0`, a negative integer or an index with no corresponding formal rejects that `by` form. The term `(COMMON-LISP::QUOTE 0)` supplies a constant measure of zero with the usual termination obligations. Other noninteger measure operands must be terms in the syntax of `spec/language.md`, section 5. Measure and witness operands, and the literal and declaration data of local entries, use ordinary data syntax with no proof-local references or aliases.

The pending statement determines the shape and number of operands in `by`. A missing or surplus operand makes the form fail. `logic.md`, section 6, specifies the admission checks, obligations and their order. Section 7 specifies exhaustion and the location of a rejection.

### Count sequences

After its head, a `c` form has one or more groups. Each group starts with a nonempty run of negative integers and continues with one or more selectors. Each selector is a positive integer `F` or a proper list `(F N)` of two positive integers. The list uses selector `F` for exactly `N` consecutive entries. After the selectors of a group, the next negative integer starts a new group and replaces the preceding group's list of certificates. The checker checks the shape of the entire form when it reads it.

Each selector supplies the entry of one pending recursive definition of a single function. This includes a recursive local definition and a single-function reclassification by `verify-termination`. It selects formal `F`, counting from 1, and uses its `ACL2::ACL2-COUNT` as the measure. Compute the same termination obligations and use the same order as for `by`. For each obligation take the next negative integer from the current group and cite its ground clause as described below. Reuse the last citation for each remaining obligation. Each written citation position must be used at least once for each selected definition. Look up a group's citations at the time the group serves an entry. In each cited clause substitute the selected formal for the variable `ACL2::X` simultaneously. The resulting clause must be included in the obligation by the literal inclusion test below. Unavailable citations, selectors with no corresponding formal and failed inclusion reject the `c` form.

After a selector is consumed, the remaining selectors supply entries in order before the checker reads another proof form. In particular, a selector immediately after one that discharges a local definition goes to the pending main statement. Any selectors left at the end of the fixed input reject the form. All checks of a `c` form's entries use the form number assigned when the form was read.

### Proofs and deductions

A `PROOF` has one of the following shapes. A **deduction** is an atom that cites a clause or a proper list with a numeric rule tag.

- An atom is one deduction with an empty reference context.
- A proper list whose first element is `11` is a symbol-table proof, described below.
- A proper list whose first element is another nonnegative integer is one tagged deduction with an empty reference context.
- Any other nonempty proper list is a sequence of deductions in written order. Its first deduction starts with an empty reference context.

The deductions in the proof's own sequence, or its single deduction, are its **outer deductions**. A tagged deduction can give nested deductions in its premise positions, denoted `P` and `Q` in the rule table. Check the premises from left to right and give each conclusion directly to the enclosing rule. Only the outer deductions enter the reference context. All nested premises of an outer deduction share that deduction's context and goal.

In a deduction or premise position, a symbol or string cites an available fact by name (`logic.md`, section 4). A negative integer `-k` cites the clause of the `k`-th `defthm` or `defaxiom` in `spec/ground.txt`, counting the two event kinds together from 1. A formula headed by `COMMON-LISP::OR` with a proper list of operands supplies those operands as the literals. Other formulas supply one literal. The names of ground facts and definitions can also be cited. A positive integer refers to an earlier outer deduction of the current proof, counting back from 1 for the immediately preceding outer deduction. Zero alone, other atoms, unavailable fact names and out-of-range indices fail.

A proof succeeds when the conclusion of its last outer deduction is **included** in its goal. For clauses `C` and `D`, `C` is included in `D` when every literal of `C` other than `(COMMON-LISP::QUOTE COMMON-LISP::NIL)` is structurally equal to some literal of `D`. The same occurrence in `D` can serve multiple literals of `C`. The test is independent of order. Rule 3 and the premise checks of rule 8 use this test too.

| Deduction | Operands and conclusion |
|---|---|
| `(0 P I1 ... In)` | Match and close. Give exactly one goal literal index for each literal of `P` other than `(COMMON-LISP::QUOTE COMMON-LISP::NIL)`, in premise order. This is a syntactic test. An application that evaluates to `NIL` still requires an index. Match each such literal of `P` to the indicated literal of the goal using one shared substitution. Conclude the goal. |
| `(1 TERM)` | Reflexivity. Conclude the one literal `(COMMON-LISP::EQUAL TERM TERM)`. |
| `(2 P V1 T1 ... Vn Tn)` | Instantiate `P` simultaneously. The `Vi` are distinct variables and the `Ti` are terms. Zero pairs are permitted. |
| `(3 P L1 ... Ln)` | Weaken to the written clause. The `Li` are terms and the clause of `P` must be included in the written clause. Zero literals are permitted. |
| `(4 P Q)` or `(4 P Q I J)` | Cut. The selected literal of `Q` is `(COMMON-LISP::NOT B)`. Match the selected literal of `P` to `B`. Remove the selected occurrences and append the remainder of `Q` to the instantiated remainder of `P`. |
| `(5 P Q PATH)`, `(5 P Q PATH I)` or `(5 P Q L J1 ... Jn)` | Rewrite left to right. Select an equality of `P` and match its left side to the subterm of `Q` at the path. Replace the selected subterm by the instantiated right side. Append the instantiated remainder of `P` to the changed `Q`. |
| `(6 TERM)` | Reduce a lambda application by substituting its actuals for its formals in the body. Conclude the equality of the application and the resulting term. |
| `(7 TERM)` | Compute a primitive application to constants. Conclude the equality of the application and the quoted value. |
| `(8 P Q PHI M SS)` | Induction. `PHI` is the formula, `M` the measure and `SS` the proper list of substitutions. The clauses of `P` and `Q` must be included in the corresponding prerequisites of `logic.md`, section 5. Conclude the one literal `PHI`. |
| `(9 P Q PATH)`, `(9 P Q PATH I)` or `(9 P Q L J1 ... Jn)` | Rewrite right to left as in rule 5, with the equality's two sides exchanged. |
| `(10 P Q)` or `(10 P Q I J)` | Cut. The selected literal of `P` is `(COMMON-LISP::NOT A)`. Match `A` to the selected literal of `Q`. Remove the selected occurrences and append the remainder of `Q` to the instantiated remainder of `P`. |
| `(12 P T1 ... Tn)` | Instantiate `P` by variable position. Visit literals in order and arguments within each term from left to right. Give each variable a position at its first occurrence. Skip quoted data and whole function positions, including lambda bodies. Use `Ti` for variable `i` unless it is the written datum `0`. A written `0` or omitted trailing replacement leaves the variable unchanged. Require `n` no greater than the number of variables. |

Each tagged deduction must have one of the listed shapes. Literal, argument and variable positions are positive integers counted from 1. The positions `I` and `J` in rules 4 and 10 both default to 1 when omitted. In rules 5 and 9 the optional `I` selects the equality literal of `P` and defaults to 1. If the first operand after `Q` is an integer, the entire sequence of operands after `Q` is the path and the equality position is 1. With `PATH` written as a list, an equality position can follow it.

A **path** is a nonempty proper list `(L J1 ... Jn)` with positive integer positions. Pick literal `L`, then the indicated arguments of successive calls or actuals of lambda applications. A quoted term can be selected in its entirety. A position that does not exist or that would enter quoted data, a function position or a lambda body fails. In a rewrite, the path is applied to `Q` and selects exactly one occurrence.

Matching binds the variables in the pattern in one simultaneous substitution. A repeated pattern variable must match the identical term each time. A quoted pattern matches only a structurally equal quoted term. Applications match when their function positions and argument counts agree and their corresponding arguments match. In rules 4, 5, 9 and 10, the pattern comes from `P` and the substitution changes only terms from `P`. Rule 2 can bind a variable absent from the selected pattern before a cut or rewrite.

Rules 2, 4, 5, 9, 10 and 12 contract their conclusions by keeping only the first occurrence of each literal, in first-occurrence order. The other rules preserve the stated conclusion as written or constructed. Rule 3 can place a literal at a different position or repeat it for a later deduction.

Each substitution in rule 8 is a proper list of pairs `(VARIABLE TERM)`. The variables must be distinct within each substitution. The list of substitutions and any individual substitution can be empty, written as `COMMON-LISP::NIL`. The order of the list determines the order of the case literals in the second prerequisite. `logic.md`, section 5, defines the rule and all of its checks.

### Term references

In a deduction's term operand a proper list `(P L J1 ... Jn)` with a nonnegative integer head is a **term reference**. `P = 0` selects the current goal. A positive `P` selects an earlier outer deduction with the same relative numbering as a premise. The rest of the list is a path. A successful reference supplies the selected subterm in its already resolved syntax. A bad reference fails the deduction, including in a replacement operand of rule 12.

Resolve references before checking the resulting terms and substitutions. References can occur in arguments, lambda actuals and the right sides of substitutions in rules 2 and 8. The contents of a quotation and a lambda expression in function position are opaque to resolution. A substitution key must be a variable or an alias for a variable as described below. Check terms against `spec/language.md`, section 5, after expansion.

### Local symbol tables

The form `(11 (S1 ... Sk) D1 ... Dm)` supplies a nonempty proper list of symbols and a nonempty sequence of deductions. In this proof, the negative integer `-i` at a term position or at a substitution variable position denotes symbol `Si`, counted from 1. A negative integer at the head of a term denotes a function symbol or `COMMON-LISP::QUOTE`. When the head denotes `COMMON-LISP::QUOTE`, its datum has the usual quoted meaning.

Aliases are expanded once and checked in their resulting positions. An index outside the table fails. Quoted data, lambda expressions in function position and entry data are opaque to aliasing. Negative integers in deduction or premise positions still cite ground clauses. The table applies only within its proof, including its nested premises, and contributes no deductions. `logic.md`, section 8, gives examples.

## 7. The order of checking

A checker does exactly this, and stops at the first form that fails.

1. It starts with the ground theory: its packages, functions and facts.
2. It takes the forms of the library in order. Each must be a form of the format, every symbol in it must exist (`language.md`, section 2), and it must be a statement that meets every condition of its kind except the obligations (`logic.md`, sections 6 and 7). For a statement with obligations, the checker resumes at the next entry of the library's proofs. If the field is exhausted before any entry for that statement or its local admissions, the statement is **given**. Otherwise it follows the procedure below. A `(skip)` for the statement makes it **given**. A successful `by` or count certificate makes it **proved**.
3. At the end of the library, check that its proofs are exhausted. A remaining selector or form is a failure in the library's proofs.
4. It takes the forms of the statements in order. Each passes the same admission tests as in the library. In either ordinary document, new function names must satisfy ACL2's restriction on defining functions in `COMMON-LISP` (`language.md`, section 6). For each statement with obligations, it resumes at the next entry of the proofs and follows the procedure below, requiring an entry for the statement itself.
5. At the end of the statements, check that the proofs are exhausted. A remaining selector or form is a failure in the proofs.

An `in-package` statement is taken in its place, and sets the current package for the forms after it (section 2). It is not counted, and when it is wrong, the form after it fails.

The checker validates the name and flag of each native `set-ignore-ok` or `set-irrelevant-formals-ok` event in the library or the statements. These events have no statement number and take no proof entry.

A statement repeats an earlier statement of the library or book when the complete events have the same canonical text. Layout and equivalent symbol spellings can differ. A change to the text of a declaration, such as a different guard term, can give a different canonical event even if the defined function's body is the same. The checker admits a repeated statement without adding a fact or taking a proof entry. See sections 2 and 4.

**Taking entries.** While a main statement is pending, the checker can admit `define`, `lemma` and `choose` entries in order. A recursive `define` makes that definition pending until a `by`, `c` or `skip` entry satisfies it. A `by`, `c` or `skip` addresses the pending local definition if there is one, otherwise the pending main statement. Each remaining count selector supplies an entry before the next form is read. A package switch in the proofs affects the forms read after it and has no form number of its own.

**Failure locations.** A malformed form, an unavailable symbol, an entry at the wrong position, a failed proof or an exceeded budget rejects the form involved. Missing proofs or operands within a read entry reject that entry's form. Unreadable trailing bytes also reject the next form of that field. The exact `(end)` form rejects at the pending main statement, even while a local definition is pending. An actually exhausted proofs field also rejects at the pending main statement, except at a fresh library statement as in step 2. Exhaustion is reached after consuming only valid remaining whitespace and package switches and once no selector remains. At the end of a fixed input any remaining selectors fail at their `c` form, or the first remaining form of the proofs field fails at its own number.

Each test of a form uses only the forms that the order above puts before it, so the first form that fails is the same for every checker, whether it reads each input whole before it starts or one form at a time.

## 8. Budgets

The **tree size** of a datum is 1 for an atom and 1 plus the sizes of its `car` and `cdr` for a cons. The size of a clause is the sum of its literal sizes. Count each occurrence of a term by its tree size, including each occurrence supplied by a reference and each repeated occurrence before contraction. Each of the following bounds is 2<sup>26</sup> (67,108,864). A size equal to its bound fits.

| Budget | What counts | Form that fails |
|---|---|---|
| Conclusions of one proof | The sum for named and indexed fact citations and for computed conclusions, including nested premises. | The enclosing `by` or `lemma` form if a charge exceeds the room remaining. |
| Resolved operands of one deduction | The sum of the sizes of that rule's resolved term and substitution operands, as specified below. | The enclosing `by` or `lemma` form on overflow. |
| Temporary instances of one deduction | Each of the clause or term sizes specified below, before construction. | The enclosing `by` or `lemma` form on overflow. |
| Termination obligations of one definition statement or local `define` | The sum of the sizes of distinct generated clauses for the entire group of functions (`logic.md`, section 6). | The `by` or `c` form that supplies the measure. `(skip)` and giving a statement at library exhaustion generate no obligations. |

**Conclusions.** Start with the full allowance for the deductions of each `lemma` proof and of each individual `by` proof. The two kinds of fact citation are charged at every use. A relative premise or deduction reference to an earlier outer conclusion uses no additional room. Deduct the size of the final clause of each computed deduction when it succeeds, after contraction for a contracting rule. Rule 0 charges the goal as its conclusion. Rules 6 and 7 check the full output equality against the remaining room before constructing it. For beta, determine the size of the substituted body before building it. For computation, allow for the input application and the equality and quote structure, and require the computed datum to fit the rest.

**Termination.** The termination-obligation budget applies to obligations generated for both `by` and `c`. A `c` entry establishes them by direct inclusion of the selected ground clauses after substituting the selected formal for `ACL2::X`. This inclusion check spends no proof room.

**Resolved operands.** Count the resolved term of rules 1, 6 and 7, each resolved literal of rule 3, and each resolved variable and replacement term of rule 2. For rule 8 sum the sizes of `PHI`, `M` and the entire resolved `SS` datum, including all its list and pair structure. For rule 12 count each resolved replacement term and one unit for every written `0`. The sum covers those operand data alone, excluding premise references, literal indices, paths and the surrounding deduction list.

**Temporary instances.** For rules 2 and 12 require the entire instantiated clause to fit before contraction. For rules 4 and 10 require the instantiated remainder of the first premise to fit. For rules 5 and 9 check the instantiated replacement term and the instantiated remainder of the first premise separately. For rule 8 require the sum of the sizes of all constructed case literals to fit before building them. The proof-room charge for rule 8 is the single literal `PHI`.

These bounds govern the size of expanded proof data. Checking a match or the inclusion of one clause in another may require multiple structural comparisons, and arithmetic on an atom depends on its value and representation. A count selector with a repetition serves only as many entries as the pending definitions consume. See [the argument for the verdict](logic.md#9-the-argument-for-the-verdict).

## 9. The verdict

A checker writes one line, ended by a line feed. It is one of three.

```
accepted
provisional skipped S assumed A given-definitions D given-facts F
rejected INPUT N
```

- **`accepted`**: every form was admitted, every obligation was proved, and all four counts below are 0.
- **`provisional ...`**: every form was admitted and every proof given was checked, and at least one count is not 0. Each count is written in decimal with no leading zero.
  - `S`, **skipped**: the entries `(skip)` in the proofs, and those in the library's proofs that discharge a pending recursive local definition.
  - `A`, **assumed** counts the `defaxiom` statements among the statements.
  - `D`, **given definitions** counts the library's given definition and constraint statements.
  - `F`, **given facts** counts the library's given theorem statements and its axioms.
- **`rejected INPUT N`**: `INPUT` is `library`, `statements`, `proofs` or `library-proofs`, and `N` is the number, counted from 1 and written in decimal, of the first form of that input that fails, in the order of section 7. Each proof form has a single number, including a `by` with several obligation proofs or a `c` that supplies several entries.

Acceptance requires a proof for each obligation of the book and library. A skip, an assumed axiom or a given statement adds to a count, making the verdict provisional.

A checker may write more lines after the first, to say what it found. They are not specified, and nothing may be concluded from them.
