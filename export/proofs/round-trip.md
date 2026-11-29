# The printer and reader

Run `sh export/proofs/round-trip.sh` from the repository root with ACL2 8.7 to certify and test both round trips of the printer, through its canonical text and through its text with bare symbols. It certifies the round-trip books beside the printer, `checks/canon.lisp`, and the exporter core, with copies of the checker's books `base`, `read`, `terms`, `rules`, `admit` and `check`, the last of which finds the forms of a text. It checks the certificate annotations, the printer's guards, and the theorem hypotheses on actual ACL2 package declarations.

Two tests, `bare-library` and `bare-book`, read files that `sh export/run.sh` writes: `build/export/library.statements` and `build/export/books/std/strings/pretty.statements`. Run by hand, the script prints a line beginning `skip` for a test whose file is absent, and runs the others. With `--without-exports` it runs every test but those two; with `--exports` it certifies nothing and runs those two on the books it has already certified, failing if a file is absent. In the commit suite (`suite/jobs/proofs.py`) the job `proofs.export.round-trip` certifies the books in its own scratch directory instead of `build/export/acl2/` and runs the script with `--without-exports`, and the job `proofs.export.round-trip.exports` runs it with `--exports` on those books, after the jobs that export the library and the books.

The reader's unit is a **form**: the characters of one form, from its opening parenthesis to its closing one, which `boymoo::parse-form` reads with a word table, a package table and a current package (`checker/read.lisp`). The printer's unit is the text of one form, which `bm-form` writes in canonical text, and `bm-form-in` with bare symbols, without the line feed that the file writer puts after it.

## The round trip

- **`rt-parse-printed-form`** proves that `boymoo::parse-form` applied to the characters of `(bm-form word args)` returns the word's tag followed by the reader's form of `args`, whatever the current package: `bm-form` writes every symbol with its package, so no symbol of its text is bare. The word must be admitted and the arguments must be a proper list of format data. Each written symbol must have a package declaration that imports no symbol of that name, with the corresponding import index. [Statement](round-trip-packages.lisp)
- **`rt-parse-printed-form-with-package-index`** gives the same result under the weaker package condition that each written symbol's package lookup finds a record and its import lookup finds no entry. [Statement](round-trip.lisp)
- **`rt-package-index-agrees-with-declarations`** proves that, for a record with the index built from its declarations, the reader's package check is equivalent to the declaration rule of [language section 2](../../spec/language.md). Each index entry is the singleton list of the imported symbol. The `acl2-package-imports` test checks the startup record for `ACL2` and confirms that the reader refuses `ACL2::CAR` and `ACL2::NIL`. [Statement](round-trip-packages.lisp)
- **`rt-datum-form-injective`** proves that two format data have equal reader forms exactly when they are equal ACL2 objects. It requires no word or package table. [Statement](round-trip-symbols.lisp)

The datum map `rt-datum-form` leaves numbers, characters, and strings as themselves and maps both sides of a cons. For each symbol it constructs the qualified spelling from [format section 2](../../spec/formats.md). The spellings `COMMON-LISP::NIL` and `COMMON-LISP::T` map to ACL2's `NIL` and `T`. Every other qualified spelling is interned as a symbol name using the `BOYMOO` package. The definition calls neither program. The injectivity proof recovers the two parts of each spelling and uses ACL2's interning axiom to identify native symbols with the same names.

## A form with bare symbols

`bm-form-in` takes a nonempty name `pkg` of a visible package in the ACL2 session, a word and its argument list. It writes a symbol bare if the name can stand bare under format section 2 and interning the name with `(pkg-witness pkg)` gives the symbol. The printer uses `bm-part` to write that name. Conses, spacing and the spelling of the other atoms follow the canonical printer. `rt-current-package` pairs the characters of `pkg` with their spelling as a symbol part, which is how the checker holds a current package.

- **`rt-parse-printed-form-in`** proves that `boymoo::parse-form` applied to the characters of `(bm-form-in pkg word args)` with current package `(rt-current-package pkg)` gives the word's tag followed by `(rt-datum-form args)`. The word must be an admitted format word and its arguments a proper list of format data. Each written symbol must satisfy the same declaration condition as in `rt-parse-printed-form`. The reader must hold a visible record for `pkg` and its import index must agree with ACL2's imports. [Statement](round-trip-bare-form.lisp)
- **`rt-parse-printed-form-in-with-lookups`** gives the same result for a nonempty string `pkg` when just the lookups used by the printed symbols succeed. For a bare symbol, the current package record must exist and the import entry must give the symbol's reader representation. With an absent import entry, the symbol's home package must be `pkg`. A qualified symbol needs its home record and a miss in that record's import index. The empty argument list and each implicit list terminator require no symbol lookup. [Statement](round-trip-bare-form.lisp)
- **`rt-bm-form-in-characters`** gives the characters of `bm-form-in` in reading order, with the word and data between the two parentheses. It assumes that the word is a string and the arguments are format data. [Statement](round-trip-bare-form.lisp)
- **`rt-current-import-index-agrees-for-name`** gives the import lookup for any string name under `rt-current-package-imports-agree-p`. It is the singleton list of the native import's reader representation if ACL2 imports that name, including `(NIL)` for an imported `NIL`, or `NIL` when the name is absent. The predicate tests each native import's lookup and checks that all the keys with a value in the index are native import names. **`rt-declarations-supply-printed-symbol-lookups`** derives the per-symbol conditions from visibility, import agreement and declaration coverage. [Statements](round-trip-bare-packages.lisp)
- **`rt-current-package-satisfies-reader-guard`** proves that `rt-current-package` makes a guarded reader current package from any string. **`rt-lex-atom-of-bare-symbol`** proves that the spelling of an eligible symbol name scans as the represented symbol followed by the untouched suffix. It assumes a string package name, an ACL2 symbol, its successful bare lookup and a suffix beginning with a space or closing parenthesis. [Statements](round-trip-bare-packages.lisp)
- **`rt-bare-name-selects-readable-text`** equates the printer's name test on a character list with admitting quoted parts and plain runs that are neither all dots nor number-like. **`rt-number-value-needs-number-like-run`** shows that a proper list accepted by the reader's number scanner is also caught by its number-like test, so the printer's exclusion covers valid numbers. **`rt-lex-atom-of-bare-part`** shows that the lexer passes an eligible name's spelling and suffix to the bare-symbol lookup, given a character-list name and a suffix whose first character is neither plain nor a colon. [Statements](round-trip-bare-lexical.lisp)

| Test | Conditions and comparisons |
|---|---|
| `bare-startup-world` | Builds package records with the checker's package constructor from ACL2's startup declarations. Checks the current package and its guard, native import agreement, word admission, datum and argument-list conditions, declaration coverage and the lookups actually used. Compares the canonical and bare readings. Checks the spelling of owned and imported symbols, including `NIL`, names between bars, valid numbers, number-like names and runs of dots. |
| `bare-world-with-books` | Checks the same conditions with current packages `ACL2` and `SET` after including `arithmetic/rationals`, `std/osets/top` and `std/strings/pretty`. Exercises imported names, qualified names from other packages and a bare name owned by `SET`. |
| `bare-package-lookups` | Refuses missing and spurious import entries in the agreement test. A missing `NIL` import changes the reading of a bare name while its qualified name still reads as `NIL`. An extra entry at an unused name preserves the per-form lookups. A hidden record fails the visibility test and the checker's `in-package` test. |
| `bare-library` and `bare-book` | When the library and `std/strings/pretty` statement exports exist, read every form with the checker and reconstruct its native data. Check the word, argument domain and per-form lookups. Print both the canonical text and the text for `ACL2`, then compare both readings with the source reading. Package compatibility and successful canonical reading give the declaration hypothesis by `rt-accepted-form-with-compatible-packages-reads-back`. |
| `bare-export-spellings` | Checks the export tests' reader on the same pair of forms in canonical text and in text with an `in-package` header and bare symbols. |

These forward theorems concern one form's characters and the checker representation of its data. The hypotheses use ACL2's package operations in the logic. Execution of the printer requires a package visible in the ACL2 session, as in the tests.

## A text that starts in ACL2

`rt-printed-acl2-text` writes `(in-package "ACL2")` followed by the `bm-form-in` text of each input form for `ACL2`. The header and each form are followed by a line feed. The inputs are pairs of a word and an argument list. This is the text of each file that the exporter writes (`export/export.lsp`): the header printed by `bm-form`, then each form printed by `bm-form-in` with the package `ACL2`.

- **`rt-read-printed-acl2-text`** proves that `boymoo::text-forms` followed by repeated `boymoo::next-form` calls, starting with no current package, reads the printed forms in order. The result holds each word's tag and reader arguments and omits the header. The package and datum hypotheses of `rt-parse-printed-form-in` hold for `ACL2` and each input form. No input word is `in-package`. A text with only the header gives an empty result. [Statement](round-trip-bare-text.lisp)
- **`rt-text-forms-of-printed-acl2-text`** identifies the exact spans that `boymoo::text-forms` returns for the header and forms. It assumes the text's form condition `rt-acl2-text-inputs-p`, which checks the word, argument-list and declaration conditions for each input pair. [Statement](round-trip-bare-text.lisp)
- **`rt-forms-at-printed-form`** shows that the scanner records one exact span when the suffix at its scan position starts with a printed form. The scanner begins between forms. The prefix is a proper list, the word is a format word and the arguments are format data. [Statement](round-trip-bare-text-print.lisp)

The scanner part of the proof uses `rt-forms-at` to express each scan index as a prefix length. A **span** records the start and end positions of a form in the source string. The following lemmas describe the scanner and its spans. [Statements](round-trip-bare-text-scan.lisp)

- **`rt-char-in-text-suffix`** and **`rt-char-after-text-prefix`** identify the logical character lookup at a nonnegative offset in a suffix and at its start, given the decomposition of the string's characters into the prefix and suffix.
- **`rt-scan-interior-of-append`** composes two character runs by scanning the second in the mode and at the depth left by the first. **`rt-forms-at-scan-interior`** advances the checker's scanner by a run that completes this interior scan. It requires proper lists for the prefix and run and that they occur at the stated position in the string's characters.
- **`rt-forms-at-open`**, **`rt-forms-at-close`** and **`rt-forms-at-consume-newline`** give the transitions for an opening parenthesis between forms, a closing parenthesis at depth one, and a line feed after a form. They assume the stated next character at the scan position and the corresponding scanner mode. **`rt-forms-at-end`** gives the saved spans in reading order at the end of the text at depth zero.
- **`rt-forms-at-closed-form`** combines the transitions to record one span. It assumes the suffix begins with a parenthesized body, the prefix and body are proper lists, and scanning the body preserves depth one and form mode. **`rt-form-chars-of-span`** recovers a proper list of the form's characters from its span when those characters occupy the stated position in the string.

The `bare-in-package-text` test checks the text theorem's input predicate and result with the checker's text functions. It includes a header alone, a dotted list whose barred name holds a closing parenthesis and a line feed, and an admitted word beginning with `in-package` followed by more word characters. The world and export tests also exercise the scanner on the corresponding statement texts. The theorem concerns splitting and reading the printed text under a fixed package table. Admission of its statements and physical file output are outside its domain.

## Accepted forms

A form that the reader accepts may lay out its data with runs of spaces, line feeds and comments where the printer writes one space, and may write a symbol bare. So an accepted form is in general not the printer's text, and no theorem here says that it is. The theorems below say instead what an accepted form holds, and that the printer's text of what it holds reads back as the same form. All of them are about forms read with no current package.

- **`rt-read-atom-is-canonical`** proves that every atom that `boymoo::lex-atom` accepts with no current package is recovered character for character from the value it returns: the reader accepts the canonical text of an atom and no other text of it. [Statement](round-trip-lexical.lisp)
- **`rt-accepted-arguments-are-in-table`** proves that the arguments of an accepted form are a proper list of format data in the reader's representation and that every written symbol passed the package lookup. **`rt-accepted-form-has-format-word`** proves that the spelling of its word is a format word if the word table has no empty key. [Statements](round-trip-converse.lisp)
- **`rt-accepted-form-with-native-names-reads-back`** proves that if each read symbol's name is available in its native ACL2 package, the native arguments that `rt-native-datum` constructs are a proper list of format data whose reader form is exactly the returned arguments, and that the printer's text of the form, `(bm-form word args)` with the form's own word, reads back as that word's tag and the same arguments, with any current package. [Statement](round-trip-native.lisp)
- **`rt-accepted-form-with-compatible-packages-reads-back`** proves the same for every accepted form if the word table has no empty key and the package table is compatible with ACL2. It also proves that the reconstructed native data satisfy the forward theorem's declaration condition. [Statement](round-trip-native.lisp)

Together these say that writing an accepted form's data again with the printer, as canonical text does, keeps the form: the same word and the same data.

For an ordinary represented symbol, `rt-native-datum` decodes the package name and symbol name and interns the name using ACL2's `pkg-witness`. The condition `rt-native-names-p` requires a nonempty package name and checks that this interning gives a symbol of that home package. The special symbols `NIL` and `T` are already native. **`rt-native-datum-inverts-datum-form`** proves that any native datum in the format has available names in its reader form and that recovering them gives the original datum. Thus the name condition is necessary for a native preimage as well as sufficient on the arguments of an accepted form. [Statement](round-trip-native.lisp)

A compatible table, as defined by `rt-compatible-package-table-p`, has nonempty package keys and import indexes built from each record's declarations. For each of its packages, the declarations include every name that ACL2 imports into the package of that name. Reader declarations may also exclude additional names. Each accepted owned name is therefore available to the native constructor. [Definition](round-trip-native.lisp)

### What the theorems do not cover

- **Layout.** No theorem says which layouts the reader accepts: that whitespace stands only where the format allows it, or that comments are skipped. The `layout` test reads one laid-out form; the cases of `checker/cases/` test the rest.
- **Bare symbols and the current package.** The theorems about accepted forms assume no current package. The bare-symbol theorems concern the forward direction from printer output to the reader's result.
- **General text layout.** The text theorem covers the stated printer layout and the initial `in-package` statement. The cases of `checker/test.sh` exercise whitespace and comments between forms and later changes of current package.

### An import conflict

An index can agree with its declaration while that declaration permits a name which ACL2 imports from another package. Declare `BOYMOO` with no imports in the reader's table. The reader accepts the form `(reserve BOYMOO::CAR)`. In the ACL2 session running the checker, `BOYMOO` imports `COMMON-LISP::CAR`, so there is no native `BOYMOO::CAR`. **`rt-conflicting-native-import-is-read`** certifies acceptance with the declared index, and **`rt-conflicting-native-import-has-no-preimage`** proves that no native format datum has the returned argument list as its reader form. The `native-import-conflict` test exercises the same conditions. [Counterexample](round-trip-native.lisp)

```lisp
(let* ((pkgs (boymoo::trie-put (coerce "BOYMOO" 'list)
                               (list nil nil nil nil) nil))
       (words (list (cons (coerce "reserve" 'list) :reserve)))
       (form (coerce "(reserve BOYMOO::CAR)" 'list))
       (read (boymoo::parse-form form words pkgs nil)))
  (list (rt-package-index-of-its-imports-p "BOYMOO" pkgs)
        read (rt-native-names-p (cdr read))))
```

This form gives `(T (:RESERVE BOYMOO::|BOYMOO::CAR|) NIL)` in ACL2 8.7. To evaluate it, run `sh export/proofs/round-trip.sh`, then load `checker/package.lsp` and include `build/export/acl2/round-trip-native` from the repository root.

## Domain and tests

| Hypothesis | Meaning and test |
|---|---|
| Format word and admission | `rt-word-p` requires a nonempty string of lowercase ASCII letters and hyphens. `rt-word-admitted-p` requires an entry for the spelling, with the tag in the cdr. `startup-world` and `world-with-books` check these conditions and compare the parsed tag and recovered spelling. |
| Format data and proper argument list | `true-listp` and `rt-format-datum-p` require a proper list of integers, fractions, complex rationals, characters, strings, ACL2 symbols with nonempty home-package names, and conses of those data. The world tests cover all the kinds, including nested proper and dotted conses, empty and escaped symbol names, a string holding a double quote, a backslash, a line feed and the character of code 128, and the character of code 255. They also compare the reader forms of equal and unequal pairs of data. |
| Reader package lookup and declaration coverage | The world tests make package records from ACL2's `known-package-alist`, index the native import names as singletons, and check both `rt-written-symbols-pass-index-p` and `rt-declarations-cover-written-symbols-p`. Hidden reader records are included. `hidden-reader-package` tests an owned name, a missing declaration, and an imported name. |
| A word table with no empty key and a compatible package table | `startup-world` checks the word table's empty lookup. Both world tests check every record of the tables they construct for package compatibility. |
| Availability of native names and reconstruction | The world tests check availability on the returned arguments and compare `rt-native-datum` of those arguments with the native input list. `noncanonical-text` checks the refusal of texts that are no text of a datum, or that put whitespace where none may stand: a leading zero, `-0`, an unreduced fraction, a complex rational with imaginary part 0 or two spaces, the escapes `\41` and `\q` in a string, the character `#\41`, needless bars, `()`, a dotted `NIL`, a dotted list, a space after `(` and before `)`, a bare symbol with no current package, and a lone `.`. |

The `startup-world` test uses the package declarations ACL2 starts with. `world-with-books` checks the world after including `arithmetic/rationals`, `std/osets/top`, and `std/strings/pretty` from `export/books.txt`. It exercises symbols from `SET` and `STR`. The theorems take package and word tables and require no predicate on the shape of ACL2's world.

ACL2's bad atoms and Lisp objects outside ACL2's logical data are outside the datum domain. Every character code from 0 through 255 is included in the proofs, including within strings and symbol names: the printer writes each character as itself, but for the closing quote and the backslash, which it writes after a backslash. An implicit `NIL` ending a proper list needs no declaration. An explicit `NIL` datum needs one. The `empty-table-keys` test supplies artificial empty keys and shows acceptance of `()` and `(theorem ||::X)`. The format word and native package conditions exclude those cases.

The `whole-form` test checks that `(bm-form "theorem" nil)` gives `"(theorem)"`, which `parse-form` reads as `(:theorem)`, and that `parse-form` refuses that text with the file writer's line feed after it: the line feed is whitespace between forms, which a form does not hold. The `layout` test reads a form laid out over four lines, with runs of spaces, a comment, a semicolon in a string and spaces around the dot of a dotted list, and checks that it reads as the printer's text of the same data. The hypotheses and conclusions concern ACL2 characters. Disk I/O and admission of the statements or proof steps described by a form are outside their scope.

The proofs use the logical ACL2 functions `symbol-package-name`, `pkg-witness`, and `pkg-imports`. Executing the latter two depends on package visibility in the ACL2 session. The top-level evaluator can also refuse the home-package lookup of a hidden symbol with guard checking completely off. After `sh export/proofs/round-trip.sh` and `sh checks/run.sh`, these ACL2 forms exercise the two guard settings from the repository root.

```lisp
(include-book "build/edge-hidden")
(include-book "build/export/acl2/canon")
(set-guard-checking t)
(assert-event (equal (bm-form "theorem" (list (bm-hidden-symbol)))
                     "(theorem BM-HIDDEN::FOO)"))
(set-guard-checking :none)
(bm-form "theorem" (list (bm-hidden-symbol)))
```

The assertion passes and the final call signals ACL2's unknown-package error. This was checked on 2026-11-20.

## Printer guards

ACL2 verifies the printer guards in [canon.lisp](../../checks/canon.lisp). The guard proof shows that each printing step preserves an accumulator of characters. For the canonical printer, `bm-bad-datum-error-equals-illegal` proves equality of the logical and executable hard errors for every argument. The bare printer uses the canonical atom printer for the atoms that it writes without shortening. **`bm-args-in-preserves-characters`** proves that `bm-args-in` returns a character list given a character-list accumulator. The `printer-guards` and `bare-printer-guards` tests check all twenty-one functions' guard status in the certified book.

On 2026-11-29, `sh export/proofs/round-trip.sh` printed `all round-trip checks passed` in 29 seconds, with the 20 tests above. It certified the 21 books of the set in `build/export/acl2/`, the 15 proof books and the six books of the checker, after `export/certify.sh` had found `canon` and `core` certified from their present sources. The `certificates` and `bare-certificates` tests found that none of these 23 certificates records a skipped proof, an added axiom or a trust tag. The 15 proof books have 3,965 lines and 177,449 bytes by `wc -l -c export/proofs/round-trip*.lisp`, run the same day. The times that the script printed for the 21 books add up to 19.85 seconds of certification by ACL2. The same day, after `sh export/run.sh`, `sh export/proofs/round-trip.sh --exports` printed `all round-trip checks passed` in 4 seconds: the `bare-library` test read 4,150 forms of `build/export/library.statements` and the `bare-book` test 3,918 forms of `build/export/books/std/strings/pretty.statements`, both written by the exporter with `(in-package "ACL2")` and bare symbols.
