# The printer and reader

Run `sh export/proofs/round-trip.sh` from the repository root with ACL2 8.7. It certifies the round-trip books beside the printer, `checks/canon.lisp`, and the exporter core, with copies of the checker's `base` and `read` books. It checks the certificate annotations, the printer's guards, and the theorem hypotheses on actual ACL2 package declarations. In the commit suite (`suite/jobs/proofs.py`) it certifies all of them in the job's own scratch directory instead of `build/export/acl2/`.

The reader's unit is a **form**: the characters of one form, from its opening parenthesis to its closing one, which `boymoo::parse-form` reads with a word table, a package table and a current package (`checker/read.lisp`). The printer's unit is the text of one form, which `bm-form` writes without the line feed that the file writer puts after it.

## The round trip

- **`rt-parse-printed-form`** proves that `boymoo::parse-form` applied to the characters of `(bm-form word args)` returns the word's tag followed by the reader's form of `args`, whatever the current package: the printer writes every symbol with its package, so no symbol of its text is bare. The word must be admitted and the arguments must be a proper list of format data. Each written symbol must have a package declaration that imports no symbol of that name, with the corresponding import index. [Statement](round-trip-packages.lisp)
- **`rt-parse-printed-form-with-package-index`** gives the same result under the weaker package condition that each written symbol's package lookup finds a record and its import lookup finds no entry. [Statement](round-trip.lisp)
- **`rt-package-index-agrees-with-declarations`** proves that, for a record with the index built from its declarations, the reader's package check is equivalent to the declaration rule of [language section 2](../../spec/language.md). Each index entry is the singleton list of the imported symbol. The `acl2-package-imports` test checks the startup record for `ACL2` and confirms that the reader refuses `ACL2::CAR` and `ACL2::NIL`. [Statement](round-trip-packages.lisp)
- **`rt-datum-form-injective`** proves that two format data have equal reader forms exactly when they are equal ACL2 objects. It requires no word or package table. [Statement](round-trip-symbols.lisp)

The datum map `rt-datum-form` leaves numbers, characters, and strings as themselves and maps both sides of a cons. For each symbol it constructs the qualified spelling from [format section 2](../../spec/formats.md). The spellings `COMMON-LISP::NIL` and `COMMON-LISP::T` map to ACL2's `NIL` and `T`. Every other qualified spelling is interned as a symbol name using the `BOYMOO` package. The definition calls neither program. The injectivity proof recovers the two parts of each spelling and uses ACL2's interning axiom to identify native symbols with the same names.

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
- **Bare symbols and the current package.** The theorems about accepted forms assume no current package, so they say nothing of a form that writes a symbol bare. The forward theorem holds with any current package, but its text holds no bare symbol.
- **Texts.** Every theorem is about one form. Finding the forms of a text (`boymoo::text-forms` in `checker/check.lisp`), the whitespace and comments between forms, and the `in-package` statement (`boymoo::next-form`) are covered by none; `checker/test.sh` tests them on the cases.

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

ACL2 verifies all eleven guards in [canon.lisp](../../checks/canon.lisp). The guard proof shows that each printing step preserves an accumulator of characters. The logical arm of the bad-atom branch calls `illegal`, and `bm-bad-datum-error-equals-illegal` proves equality with the executable hard error for every argument. The `printer-guards` test checks all eleven functions' guard status in the certified book.

On 2026-11-28, `sh export/proofs/round-trip.sh` reported `all round-trip checks passed`, with the eleven tests above. The certificate checks found zero skipped proofs, added axioms, or trust tags. The nine proof books have 2,379 lines and 102,625 bytes by `wc -l -c export/proofs/round-trip*.lisp`. The script reported 4.60 seconds of ACL2 certification time across those books, and the run, by `sh export/prove.sh`, took 10 seconds.
