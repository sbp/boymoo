# The interchange formats

This document specifies ACL2 Core events and Boymoo's proof format. The checker reads the **library**, the **statements** of a book, the **proofs**, and the **library's proofs**. A statements document together with its proofs constitutes the book as checked by Boymoo. The inputs share the data syntax of sections 1 and 2. Sections 4 to 6 specify statements, program text and proof entries. The files `language.md`, `logic.md`, `formats.md` and `ground.txt` are in `spec/`. Other paths are from the root of the repository.

ACL2 Core and ACL2 Light documents must pass the ACL2 event admission test of [`language.md`](language.md). The command is `sh checks/run.sh admission`. The data syntax is tested by `sh checks/texts.sh`, which compares the canonicaliser of section 2 with `checks/reader.py`. The two readers must produce the same canonical text or reject the same form.

The terms used here are defined in [`language.md`](language.md) (data, symbols, terms, statements) and [`logic.md`](logic.md) (clauses, facts, rules, obligations).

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

**What a bare symbol means.** A bare symbol is read in the **current package**. With current package `P`, a bare name `N` resolves to the symbol named `N` that `P` imports if it imports one, or to `P::N`. The initial world and the earlier package declarations supply the imports. The resolved package must be accessible. A qualified literal in a hidden package fails reading in an event document or proof certificate. See [symbols and packages](language.md#2-symbols-and-packages).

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

runs the compiled canonicaliser and writes the canonical text of each `FILE` in order. The compiler's build uses the reference runner for the same command before a compiled executable exists. The `-w` option selects form kinds. `-w define` selects definitions. `-w package` and `-w hidden-package` select the respective package declarations. The output preserves each selected event. The package declarations of the initial world and those from the files in order provide context. Each `-p FILE` supplies additional context and is checked. Only the subject files contribute output. If a file violates the data syntax or the symbol rules, the canonicaliser names the file and form and exits with status 1. See `canonicaliser/README.md` for command details.

**Comparing texts.** Every comparison of texts, whether by `cmp`, by `diff`, by a checksum, or by sorting or counting their forms, compares their canonical texts, as the canonicaliser writes them. No writer of a text is required to write canonical text, and no reader and no tool may assume that one did. A reader does not ask for canonical text, and rejects every text that breaks the rules of section 1 or of this section.

## 3. Heads

| Where | Heads |
|---|---|
| Every text | `in-package` |
| The library and the statements | `defpkg`, `defun`, `mutual-recursion`, `verify-termination`, `defstobj`, `encapsulate`, `defchoose`, `defthm`, `defaxiom`, `defmacro`, `set-ignore-ok`, `set-irrelevant-formals-ok` and `set-bogus-mutual-recursion-ok` |
| Program text | `defpkg`, `defun`, `defund`, `mutual-recursion`, `verify-termination`, `defstobj`, `encapsulate`, `defchoose`, `defattach`, `defthm`, `defaxiom`, `defmacro`, `set-ignore-ok`, `set-irrelevant-formals-ok`, `set-bogus-mutual-recursion-ok`, `local`, `in-theory` and the settings of section 5 |
| The prover's aids, beside a book | `local`, `hints`, `instructions`, `measure` |
| The proofs and the library's proofs: entries | `define`, `lemma`, `choose`, `theorem`, `measure`, `witness`, `skip` |
| The proofs and the library's proofs: steps | `fact`, `instantiate`, `subsume`, `cut`, `substitute`, `beta`, `compute`, `induct`, `qed` |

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

**The initial world.** [`ground.txt`](ground.txt) is startup source. It declares packages and definitions with `defpkg` and `defun` and states ACL2's axioms with `defaxiom` under their own names. `defconst` gives `ACL2::*BOYMOO-PRIMITIVE-ARITIES*` as a quoted list of `(F N)` pairs, `ACL2::*COMMON-LISP-SPECIALS-AND-CONSTANTS*` as a quoted list of special symbols and `ACL2::*BOYMOO-INITIAL-NAMES*` as a quoted list of names occupied at startup. Ground theorems use `defthm` with names in the `ACL2::BM-CLAUSE-` family. A single literal is written as itself. A clause with several literals is written as a `COMMON-LISP::OR` of its literals in order. The proof format names each checked clause by the lower-case string after `BM-CLAUSE-`. `sh checks/run.sh ground` compares the startup source with ACL2's own world. See [the ground theory](logic.md#3-the-ground-theory).

The generator uses ACL2's `new-namep` to obtain the occupied names from the stock ACL2 world. The checker reserves those names when admitting ordinary events. The startup definitions and formulas supply the functions and facts that a proof can use.

## 5. The four inputs

A checker is a function of four sequences of bytes, given to it apart:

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

The third input is a sequence of **entries**, and so is the fourth. An entry is a **head**, which is one form, and then the proofs that the head calls for. A **proof** is one or more **steps**, each one form, and then the form `(qed)`.

Boymoo checks these proof certificates against the obligations of the native statements. The proof files use the entry and step syntax below. Use `sh checker/check.sh` to check a book with its proofs.

| Head | What it is for | Proofs that follow |
|---|---|---|
| `(theorem NAME)` | The `defthm` statement named `NAME`. | One, of the clause whose one literal is the theorem's formula. |
| `(measure F M1 ... Mk)` | The definition statement, or the `define` entry just before it, whose first function is `F` and which has `k` functions. `Mi` is the measure of the `i`-th function, a term. | One for each obligation of termination, in order (`logic.md`, section 6). |
| `(witness F G1 ... Gk)` | The constraint statement whose first function is `F`. `Gi` is the witness for its `i`-th function. | One for each formula of the statement, in order. |
| `(skip NAME)` | A theorem, definition or constraint statement, or the `define` entry just before it. `NAME` is the theorem's name or the first function's name. | None. It is admitted without proof, and the verdict counts it. |
| `(define RULERS D1 ... Dk)` | A definition of the proof's own. Each `Di` is `(F FORMALS BODY)`, and `RULERS` is `KEYWORD::ALL` or a list of symbols. | None. If some body calls a function of the entry, the next entry is its `measure` or its `skip`. |
| `(lemma NAME L1 ... Ln)` | A fact of the proof's own: the clause of the literals `L1` to `Ln`, one or more terms. `NAME` is a symbol. | One, of that clause. |
| `(choose F BOUND FREE BODY FREE2)` | A function of the proof's own that is introduced by choice. The entry supplies the variables in `FREE2` explicitly for a strengthened choice. `COMMON-LISP::NIL` selects the basic axiom. | None. |

A statement **has obligations** if it is a theorem, a definition in which some body calls a function of the same statement, or a constraint with at least one formula. A call in the executable half of an `mbe`, `a` in `(return-last 'mbe1-raw a b)`, and a list inside a constant are excluded from the recursion test (`logic.md`, section 6). Every statement of the second input that has obligations has exactly one entry in the third, and the entries stand in the order of the statements. A statement with no obligations has no entry. Before each required proof entry, the proofs may hold `define`, `lemma` and `choose` entries. The checker admits them in order, allowing them to supply local definitions and facts.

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

**An example.** [`example/statements.txt`](example/statements.txt) gives one `defthm` asserting that every object equals itself. [`example/proofs.txt`](example/proofs.txt) proves it in seven steps from the ground theory. `logic.md`, section 8, goes through the proof. On 2026-12-03, `python3 -B checks/admission.py spec/example/statements.txt` admitted the theorem in ACL2 8.7 with proofs enabled.

## 7. The order of checking

A checker does exactly this, and stops at the first form that fails.

1. It starts with the ground theory: its packages, functions and facts.
2. It takes the forms of the library in order. Each must be a form of the format, every symbol in it must exist (`language.md`, section 2), and it must be a statement that meets every condition of its kind except the obligations (`logic.md`, sections 6 and 7). If the statement has obligations and no form of the library's proofs remains, the statement is **given**. If it has obligations and a form remains, the checker reads the library's proofs from where it stopped (a form remains whenever what is left of them is more than whitespace and `in-package` statements with nothing wrong in them, and one that is not a whole form fails when it is read: sections 1 and 2):
   - while the next head is a `define`, a `lemma` or a `choose`, it admits or checks that entry;
   - the next head must then be the entry of this statement: `theorem`, `measure`, `witness` or `skip`, with this statement's name. With a `skip` the statement is **given**. With one of the others the checker checks the proofs of that entry, and the statement is **proved**.
3. When the library is done, its proofs must be done too. Nothing is read from the proofs until then.
4. It takes the forms of the statements in order. Each must pass the same tests as a form of the library. In either ordinary document, new function names must satisfy ACL2's restriction on defining functions in `COMMON-LISP` (`language.md`, section 6). If a statement has obligations, the checker then reads its proofs from where it stopped.
   - while the next head is a `define`, a `lemma` or a `choose`, it admits or checks that entry;
   - the next head must then be the entry of this statement: `theorem`, `measure`, `witness` or `skip`, with this statement's name. It checks the proofs of that entry.
5. When the statements are done, the proofs must be done too.

An `in-package` statement is taken in its place, and sets the current package for the forms after it (section 2). It is not counted, and when it is wrong, the form after it fails.

The checker validates the name and flag of each native `set-ignore-ok` or `set-irrelevant-formals-ok` event in the library or the statements. These events have no statement number and take no proof entry.

A statement repeats an earlier statement of the library or book when the complete events have the same canonical text. Layout and equivalent symbol spellings can differ. A change to the text of a declaration, such as a different guard term, can give a different canonical event even if the defined function's body is the same. The checker admits a repeated statement without adding a fact or taking a proof entry. See sections 2 and 4.

A form **fails** when it is not a form of the format (sections 1 and 2), when a symbol in it does not exist, when its word may not stand there, when it does not have the data of its kind, when a condition of `logic.md` on it does not hold, or when a budget of section 8 is passed. A `(qed)` fails when the proof it ends has no step or does not prove its clause. When the proofs end before a statement of the second input with obligations has everything it calls for, the statement fails. That is so wherever they end: before the head of the statement's entry; after `define`, `lemma` or `choose` entries that stand before it; inside a proof, after its head or after some of its steps; between the proofs of one entry; or after a `define` entry that still waits for its `measure` or `skip`. No form of the proofs fails because the proofs end. When the statements are done and a form of the proofs remains, that form fails.

All of this holds of the library's proofs and the statements of the library, with one difference: a statement of the library that the checker reaches when no form of the library's proofs remains is given, and no form fails. If a form remains then, and the library's proofs end before the statement has everything it calls for, the statement fails, wherever they end: after `define`, `lemma` or `choose` entries that stand before its entry, inside a proof, between the proofs of one entry, or after a `define` entry that still waits for its `measure` or `skip`. When the library is done and a form of its proofs remains, that form fails.

Each test of a form uses only the forms that the order above puts before it, so the first form that fails is the same for every checker, whether it reads each input whole before it starts or one form at a time.

## 8. Budgets

Every check is bounded, so that no input makes a checker run without end. The bounds are stated in sizes, not in time, so that two checkers reject the same forms.

The **size** of a datum is 1 for an atom, and for a cons 1 more than the sizes of its `car` and its `cdr` together. The size of a clause is the sum of the sizes of its literals.

| Budget | Bound | The form that fails |
|---|---|---|
| The conclusions of the steps of one proof | Their sizes sum to at most 2<sup>26</sup> (67,108,864). | The step whose conclusion passes the bound. |
| The obligations of termination of one definition statement or entry | The sizes of distinct clauses sum to at most 2<sup>26</sup> (`logic.md`, section 6). | Its `measure` head. A `skip` asks for no obligation. |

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
  - `A`, **assumed** counts the `defaxiom` statements among the statements.
  - `D`, **given definitions** counts the library's given definition and constraint statements.
  - `F`, **given facts** counts the library's given theorem statements and its axioms.
- **`rejected INPUT N`**: `INPUT` is `library`, `statements`, `proofs` or `library-proofs`, and `N` is the number, counted from 1 and written in decimal, of the first form of that input that fails, in the order of section 7, with the forms counted as section 1 counts them. The place is the name of what failed: a form is one statement, one head or one step.

Nothing is accepted by default. A statement of the second input with obligations and no entry is a rejection; a proof with no step is a rejection; a skipped proof, an assumed axiom and a given statement each add to a count, and any count that is not 0 makes the verdict provisional.

A checker may write more lines after the first, to say what it found. They are not specified, and nothing may be concluded from them.
