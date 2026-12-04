# The exporter

ACL2 runs the exporter of `PLAN.md`, step 2. The exporter writes native ACL2 events for the statements and program text of the books in `books.txt`. Its initial-world export supplies native initialization forms for Boymoo's startup. The prover's aids and the export notes accompany the book documents. `spec/formats.md` specifies the data and event forms.

The **core** takes ACL2's world and returns records for the export. The **shell** uses the ACL2 session to translate terms, read source material and write event text. The program includes native proof support needed for logic-mode admission. The exporter checks package accessibility and refuses to emit an event containing a literal ACL2 cannot read. `export/proofs/` establishes the shapes, contents and order of the core's records and the data printer's round trip. Readback compares the exported events with ACL2's world. `sh checks/run.sh admission` checks startup agreement and loads the ordinary event documents in fresh ACL2 sessions.

For example, from the repository root run

```sh
sh export/book.sh std/lists/append
BOYMOO_SCRATCH=build/append-statements-check python3 -B checks/admission.py \
  --allow-skipped-proofs build/export/books/std/lists/append.statements
BOYMOO_SCRATCH=build/append-program-check python3 -B checks/admission.py \
  build/export/books/std/lists/append.program
```

On 2026-12-03 the readback matched 183 statements and 72 program records. Fresh ACL2 8.7 admitted the program with proofs enabled. The first statements load failed to prove `ELEMENT-FIX-UNDER-ELEMENT-EQUIV`. The retry admitted the statements and the result table records the use of proof skipping.

The same check on 2026-12-03 admitted both state-bearing program projections with proofs enabled. Use `std/stobjs/1d-arr` or `std/system/defchoose-queries` as the book argument and in the generated file paths. The readback matched 342 statements and 302 program records for `std/stobjs/1d-arr`, and 438 statements and 408 program records for `std/system/defchoose-queries`. Both statements files admitted on the recorded retry after the unaided proof of `CHARACTER-LISTP-OF-PACK-LIST` failed. The latter program uses native `MV-LET` and single bindings of `STATE`. See `spec/formats.md`, section 5, for their logical bodies.

For `tools/oracle-eval`, the same export and admission commands on 2026-12-03 confirmed 54 statements and 53 program records. Both event documents admitted with proofs enabled. The constraint preserves `STATE` in the signature and witness declaration and records the original ordered `MV` results.

Both `misc/expander` event documents also admitted with proofs enabled using the same commands on 2026-12-03. Readback confirmed its 60 statements and 93 program records.

For `xdoc/names`, the same commands on 2026-12-03 confirmed 247 statements and 173 program records. The program admitted with proofs enabled using the source constraint signature's `:formals` and `:guard` for the attachment of `XDOC::RENDERED-NAME`. The statements admitted on the recorded retry.

For `std/strings/strsplit`, the same commands on 2026-12-03 confirmed 40 statements and 21 program records. The program admitted with proofs enabled and uses the source's local `SPLIT-LIST-1-COUNT` theorem. The statements admitted on the recorded retry.

Use `sh export/book.sh :library` for the built-in library. On 2026-12-03 its `library.readback` confirmed 4,147 statements and 5,879 program records against ACL2's initial world. These files supply the startup declarations and the library certificate's audit input.

On 2026-12-03, `sh export/run.sh -b -j 1 -o OUTPUT` exported all 460 ordinary books in 467 seconds. Every book's `.readback` file records agreement for both its statements and its program. Fresh ACL2 8.7 admitted 388 of the 460 matching program files with proofs enabled. It admitted 117 statements files with proofs enabled and 331 on recorded statements retries. The admission ledgers record the remaining 72 program and 12 statements refusals. `sh checks/run.sh admission-exports` runs the admission scope on the exports in `build/export/`.

On the same date, `sh export/run.sh -b -j 1 -o OUTPUT BOOK...` and `python3 -B checks/admission.py --timeout 12 PROGRAM...` verified the 30 ordinary programs that carry the scoped arithmetic lemmas for `POWER-OF-2-HELPER`. ACL2 admitted that definition in all 30 and admitted 21 complete programs with proofs enabled. The other nine reached the `PRIME-FACTORS-2` measure. Fresh exports of the nine books using the guarded Cowles witnesses or the well-founded relation theorem admitted their statements on recorded retries with `python3 -B checks/admission.py --timeout 12 --allow-skipped-proofs STATEMENTS...`. These results, applied to the corresponding rows of the complete scan, give 409 admitted programs and 453 admitted statements. The remaining refusals number 51 programs and seven statements.

On 2026-12-03, `sh export/proofs/round-trip.sh` certified 21 books and passed its 20 tests. It compared the 4,147 startup statements and the actual `std/strings/pretty` statements with their native package context.

## The files

| File | What it is |
|---|---|
| `export/core.lisp` | The core: an ACL2 book, 189 functions, all in logic mode and each with a declared guard, with no state. |
| `checks/canon.lisp` | The printer of the formats: an ACL2 book, 21 functions in logic mode, with no state. `(bm-form WORD ARGS)` is the canonical text of a form, without its line feed, and `(bm-form-in PKG WORD ARGS)` the text of the same form in a text whose current package is `PKG`, with every symbol written bare that can be written bare there and is read there as itself. It is the one printer of the repository: the scripts of `checks/` and of the runner's tests load it through `checks/canon.lsp`, which adds two functions that write texts to a file, each followed by a line feed. |
| `export/export.lsp` | The shell, in program mode: it takes the world from the session, does the translations the core asks for, reads the books' sources for their local events, and writes the files: the statement `(in-package "ACL2")`, printed with `bm-form`, and then each form printed with `bm-form-in` for the package `ACL2`, each followed by a line feed. It calls the core through `ec-call`. |
| `export/certify.sh` | Has ACL2 certify the two books into `build/export/acl2/`, or into the directory that `-d` names, when they change; with `--guards`, also the seven books of `export/proofs/guards*.lisp` that verify the guards of the core, and with `--fresh-guards`, those seven again from the start. In the commit suite (`suite/jobs/proofs.py`) only the job `export.certify` certifies into `build/export/acl2/`. |
| `export/proofs/` | The proofs about the core and the printer, in five sets, `round-trip`, `guards`, `structure`, `well-formed` and `faithful`: for each, its ACL2 books, its tests, a script `NAME.sh` that certifies the books and runs the tests, and a report `NAME.md` that gives every theorem, its hypotheses and their tests. |
| `export/prove.sh` | Runs `certify.sh` and the five scripts of `export/proofs/`, one after another, and ends with `all proofs passed` or `some proofs failed`. The commit suite runs the five sets as separate jobs; it runs the tests of `faithful` in two parts, and the two tests of `round-trip` that read exported files in a job of their own, after the exports (`suite/jobs/proofs.py`). |
| `export/book.sh` | Exports one book, or the library, in one run of ACL2: it has `certify.sh --guards` certify the books of the exporter, writes `build/export/ground-fns.lsp`, the functions that `spec/ground.txt` defines, with `ground-fns.sh` when it is missing or older than that file, includes the book, records the range of events it added, includes the printer and the book `guards`, which includes the core with its guards verified, loads the shell, sets guard checking on, calls the shell, and loads and runs the read-back check. It writes into `build/export/`, or where `EXPORT_LIBRARY` and `EXPORT_BOOKS_DIR` say. In the commit suite it leaves `certify.sh` to the job `export.certify`, and ACL2 refuses an exporter's book that has no certificate. |
| `export/run.sh` | Runs `book.sh` on the library and on every book of `books.txt`, N at a time, two unless `-j` gives N, then `measure.py`, in N processes, and writes `build/export/summary.txt`. `-l` exports the library alone and `-b` the books alone, each failing if something was not exported; `-m` only reads and measures, and fails unless every file was read and every book exported and confirmed. The commit suite runs these three as its jobs `export.library`, `export.books` and `export.measure` (`suite/jobs/exports.py`). |
| `export/ground.lsp` | Writes `build/export/ground-fns.lsp`: every function in a definition record of `spec/ground.txt`, in the order of the file, read with ACL2's own reader (`checks/acl2-read.lsp`). |
| `export/ground-fns.sh` | The shell function by which `book.sh` and the scripts of `export/proofs/` have ACL2 write `build/export/ground-fns.lsp` with `ground.lsp` when it is missing or older than `spec/ground.txt`, or, given a file and a certified printer, that file from that printer, by reading the full forms. `export/proofs/structure-ground-spec.lsp` reads the fields of `spec/ground.txt` that the order check of `structure` uses in the same way. |
| `export/readback.lsp` | Reads the output through `checks/acl2-read.lsp` and compares its data with the ACL2 world used for export. `NAME.readback` records agreement counts. Fresh ACL2 event admission uses `checks/admission.py`. |
| `export/measure.py` | Reads every file of the library and of the books once with `checks/reader.py`, each book's after the library's statements, and from the forms read gives the counts and sizes of the summary and the line for each file that `checks/reader.py -c` would write. |
| `export/books.txt`, `export/choice.lisp` | The books exported, and a book of two cases of the exporter's own. |

## The core

Every function of `core.lisp` is in logic mode, with a declared guard. ACL2 admits each with at most a declared measure: no hint, no lemma, and no book of lemmas but `system/remove-guard-holders-weak` of ACL2's distribution, which puts one function of ACL2 in logic mode (below). 49 of the functions are predicates for the guards, which say what shape the world, its records of events, the translations and the data passed from one function to another must have. The book declares the guards and does not verify them (`set-verify-guards-eagerness 0`); the books of `export/proofs/guards*.lisp`, which include it, verify the guard of every function, and the shell runs the core with guard checking on (below).

Four functions recur in a way whose end is not plain from their arguments, and count their steps with an argument `fuel`, with a bound that is never reached:

| Function | What `fuel` counts, and its bound |
|---|---|
| `bx-fresh-name` | The numbers tried for a made name; 1,000. A name in use, a keyword, or a symbol of a package other than the function's (one the package imports) is passed over, so that no two formulas get one made name; if every name tried is passed over, the result is `NIL`, and the constraint that needed it gets a note in place of its statement, naming its functions and the names of its other formulas. |
| `bx-bound-many` | The bound variables read from an axiom of choice; the number of the lambda's formals. |
| `bx-local-order` | The rounds of ordering the functions of a `defstobj`; their number. |
| `bx-walk` | The steps of the walk that orders the library's definitions; `bx-steps`, three for each statement and one for each function it calls. |

`bx-mv-nths` has the declared measure `(nfix (- k i))`. Two definitions of the printer, `bm-obj` and `bm-tail`, have declared measures `(* 2 (acl2-count x))` and `(+ 1 (* 2 (acl2-count x)))`.

### The entries

The world `wrld` is ACL2's world, a list of triples `(SYMBOL PROPERTY . VALUE)`, newest first. Events are numbered; a range of events is given by `lo` and `hi`, the events numbered above `lo` and at most `hi`. A form, as the core gives it, is a list `(WORD ARGS)`: `WORD` a string, `ARGS` the list of data after it, which the shell uses to print the ACL2 event and whose text in the files written is `(bm-form-in "ACL2" WORD ARGS)`.

| Function | Takes | Returns |
|---|---|---|
| `bx-translation-requests` | `lo hi wrld` | The bodies the shell must translate: a pair `(FN . BODY)` for each function in program mode in the range whose body the world does not store (the functions ACL2 starts with), `BODY` as the defining event wrote it. |
| `bx-library-forms` | `ground-fns hi translations wrld` | `(mv statements program notes)`, the forms of `library.statements`, `library.program` and `library.notes`. `ground-fns` are the functions that `spec/ground.txt` defines; `hi` is the last event of the world ACL2 starts with; `translations` pairs each requested function with `(:ok . TERM)` or `(:error . MESSAGE)`. |
| `bx-book-export-forms` | `ground-fns boot-hi lo hi translations books-dir cbd wrld` | `(mv statements program notes aids)` for a book whose inclusion added the events above `lo` and at most `hi` to the world ACL2 starts with, whose last event is `boot-hi`. `books-dir` is the directory of ACL2's books and `cbd` the directory in which ACL2 runs, by which books are named in the notes. `aids` are the aids that the events give; the shell puts the local events before them and adds a note for each book whose source it could not read. The statements of the library are computed again, and checked before the book's; if a statement of them cannot be admitted in order, the book's notes say so. |

The shell also calls `bx-events`, `bx-book-files`, `bx-book-name`, `bx-note`, `bx-select` and `bx-note-forms`.

The guard of each entry is a condition on the world and on what the shell hands the core. That of `bx-translation-requests` is that `lo` and `hi` are integers and that the world is a list of property triples whose records of events have the shapes the core reads (`bx-event-world-p`). That of `bx-library-forms` is that `hi` is an integer, `ground-fns` a list of symbols, each with stored formals, as each of ACL2's primitives has, `translations` a list of pairs whose successful translations are terms (`bx-translations-p`), and that the world meets `bx-export-world-p`: the records of events as above, every stored value of each property the core reads of the type it is read as, the table of known packages of ACL2's shape, and stored formals and constraints for the functions that events introduce. That of `bx-book-export-forms` adds integers for `boot-hi` and `lo`, strings for `books-dir` and `cbd`, declarations of the shape from which the aids are read (`bx-world-aids-p`), and ACL2's records of trust tags, included books and redefinition (`bx-book-globals-p`). `PLAN.md`, step 4b, property 2, says what each holds, and `export/proofs/guards.md` gives the tests.

### The sections of `core.lisp`

0. Event tuples and guard holders: the parts of ACL2's record of an event, read as ACL2's own accessors read them, and the removal of guard holders.
1. Small tools: kinds of name, made names for formulas, what a statement introduces and uses.
2. The events of a range, each paired with the innermost `encapsulate` with a signature that contains it.
3. Terms: beta reduction, and the executable half of an `mbe`.
4. Functions introduced by choice: the axiom of `spec/logic.md`, and reading its parts from the axiom ACL2 stores.
5. The items of one event: statements, program text and notes, by the kind of event. The items of an event inside an encapsulate with a signature that call a function of its constraint, or a function of items so placed, stand right after the constraint.
6. Selecting items.
7. The library: what the ground theory holds, which it leaves out (the definitions of the ground theory's functions, ACL2's 84 axioms, its packages, `T` and `NIL`; an axiom of the world not among the 84 has its own statement), and its order.
8. A check of the order: every function a form calls is in use, every name it introduces is new, every symbol exists (its package is declared, and imports no symbol of its name; `spec/language.md`, section 2).
9. The ground theory, as the check starts from it: its functions, its names, among them ACL2's 84 axioms (`*bx-ground-axioms*`), and its packages with their imports.
10. Attachments.
11. Notes, counts, and the library's forms.
12. The prover's aids of the events.
13. A book's forms.

## ACL2's functions in program mode

The core calls no function of ACL2 that is in program mode in ACL2 8.7, the version that `checks/version.lsp` names. For each that the exporter needs:

| ACL2's function | What the core does |
|---|---|
| `access-event-tuple-number`, `-depth`, `-type`, `-namex`, `-form`, `-symbol-class`, `-skipped-proofs-p` | Definitions of its own, `bx-ev-number` and the rest, which read the event tuple as ACL2's do (section 0). |
| `signature-fns` | A definition of its own, `bx-signature-fns`. |
| `lookup-world-index` | A definition of its own, `bx-world-at`, which walks the world to the landmark of an event. |
| `remove-guard-holders` | `remove-guard-holders-weak`, which the book `system/remove-guard-holders-weak` of ACL2's distribution puts in logic mode, called as ACL2 calls it, with `t` for the value of `remove-guard-holders-lamp`, whose attachment always gives `t`. ACL2's function then also simplifies quoted lambda objects that it finds dirty; the core does not. On the library and the 460 books of `books.txt` the output is the same either way (the comparison of step 4b). |
| `translate-cmp`, with `default-state-vars` and `fms-to-string` | Called by the shell, for the bodies the core requests; the core takes the results as `translations`. |
| `read-object`, `open-input-channel`, `set-current-package`, `current-package`, `system-books-dir`, `cbd` | Called by the shell only, to read the local events of the books and to name the books. |

The functions of ACL2 that the core calls are in logic mode: among them `getprop` (through `getpropc`), `global-val`, `formals`, `constraint-info`, `unknown-constraints-p`, `flatten-ands-in-lit`, `subcor-var`, `all-fnnames1`, `merge-sort-lexorder`, `explode-nonnegative-integer`, `intern-in-package-of-symbol`, and `hons-acons`, `hons-get` and `fast-alist-free`, whose logical meaning is that of ordinary association lists.

## What the shell does

For the library, `bx-export-library` takes the world from the session, asks the core for the bodies to translate, translates each with `translate-cmp`, calls `bx-library-forms`, and writes the startup files. For a book, `bx-export-book` also reads source books in the package each book names and collects source proof support. It places the native local events, theory settings and termination hints where ACL2 can use them to admit logic-mode program definitions. Each event file begins with `(in-package "ACL2")`. The shell prints its subsequent forms with `bm-form-in` for that package and ends each form with a line feed. `book.sh` enables guard checking before the export. The shell calls the core through `ec-call`, so ACL2 checks each entry's guard and then executes the core's compiled code. A guard failure ends the export before it writes the files.

## What lies outside the proofs

- That ACL2's world means what the core takes it to mean: that a property such as `unnormalized-body` or `constraint-lst-etc` is what ACL2's documentation and source say it is.
- What the shell computes: the translations of the bodies of the functions in program mode that ACL2 starts with, and the local events read from the books' sources.
- The bytes that reach the disk, which ACL2's `princ$` writes.
- The raw Lisp of `checks/acl2-read.lsp`, by which the read-back check and `ground.lsp` read texts, and the shell scripts and the Python of `run.sh`, `book.sh`, `certify.sh` and `measure.py`.
- The prover's aids, of which no theorem speaks.
- Whether the worlds that ACL2 makes meet the guards of the core's entries. `export/proofs/guards.sh` tests them on six worlds, and ACL2 checks them on each world exported, but no theorem says so.
- Each of two cases has an export note. A mutually recursive group with different ruler extenders uses the first function's ruler extenders in the core record (`PLAN.md`, "Undecided"). For nested encapsulates whose constraint ACL2 records under the outer function, the core can assign the same formula name to both groups, so the checker refuses the duplicate formula name (`export/proofs/structure.md`).

## What the proofs rest on

- **The round trip.** `checker/read.lisp` does not give back an ACL2 symbol as it is: it holds the symbol whose text is `P::N` as the symbol of the package `BOYMOO` whose name is that text, and `COMMON-LISP::NIL` and `COMMON-LISP::T` as `NIL` and `T`; and it reads a form against the packages declared before it, refusing a symbol whose package is not declared or that its package imports. So the theorems relate the printer's text of a datum to the reader's form of that datum, given packages that declare every symbol in it, rather than to the datum itself; that form determines the datum (`rt-datum-form-injective`). The text with bare symbols is read with a current package, so its theorem also needs the reader's record of that package to agree with the names that ACL2 imports into it (`rt-parse-printed-form-in`); and the theorem about a whole text, `(in-package "ACL2")` and then each form by `bm-form-in`, as the exporter writes it, is about the checker's functions that find the forms of a text and carry its current package (`rt-read-printed-acl2-text`).
- **What the world is.** Faithfulness is stated against ACL2's properties as the core reads them: `getprop` on the world, a list of triples, and the event tuples, whose shape (section 0) is ACL2's convention and no theorem of ACL2's. Completeness rests on the same: the names an event introduces are its `namex`. The theorems take the shapes they need as hypotheses, which their scripts test on ACL2's worlds.
- **The bounds.** The bound of the walk of the library is proved to be large enough (`structure-walk-library-fuel-suffices`). The theorems have no hypothesis about the other three bounds: what those functions give is compared with the world, or checked for order, or, for `bx-fresh-name`, gives a note when the bound is reached.
- **The guards.** The core takes the world and data read from it; verifying its guards needs that these have the shapes ACL2 gives them (true lists, symbols, terms), which ACL2 keeps as invariants of its world and does not state. The guards of the entries state them, with the predicates named above, and ACL2 proves that every call the core makes from there meets the guard of the function called; whether a world meets the guards of the entries is tested, not proved.
- **A choice of no formals.** For a function with no formals introduced with `:strengthen t`, ACL2 stores the longer axiom of `spec/logic.md`, section 6, and the core writes the statement with `FREE2` `NIL`, whose axiom is the basic one (`bx-choose-items`). Faithfulness for a choice record says that the stored axiom is, up to beta reduction, either the statement's axiom or, for such a function, the longer axiom built with the second call the same as the first, which adds only that the call equals itself.
- **What is held back.** The items of an event inside an encapsulate that call a function of its constraint stand after the constraint (`bx-items`), so the order of a book's statements is that of ACL2's events except for these. Where the formulas of a constraint call a function introduced by an item held back after it, the check of section 8 writes a note, and the theorem of order allows for it.
- **The names of constraint formulas.** A formula of a constraint is named by matching it with the formulas of the encapsulate's events, after `flatten-ands-in-lit` and `remove-guard-holders-weak`; faithfulness for a constraint record says that the formulas cover ACL2's constraint, conjunct by conjunct, not that they are equal to it.
