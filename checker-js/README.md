# Boymoo JavaScript checker

From the repository root, give the checker the library, statements and proofs as three files, and the library's proofs as a fourth when there are any.

```sh
sh checker-js/check.sh LIBRARY STATEMENTS PROOFS
sh checker-js/check.sh LIBRARY STATEMENTS PROOFS ENGINE
sh checker-js/check.sh LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS ENGINE
```

Each file may be empty, and the forms with three or four arguments give an empty fourth input. The adapter reads the ground theory from `spec/ground.txt`. Choose an engine as the last argument or with `BOYMOO_ENGINE`; in the form with five arguments, an empty engine argument means the same as none. The default is the first of `node`, `duk`, `qjs` and `jsc` found on `PATH`. An explicit engine can be a command name or a path supplied on the command line.

Every adapter gives the checker each byte of a file, from 0 to 255, as one character of the same code, with no decoding of UTF-8. Node reads the files as Latin-1. The JavaScriptCore shell adapter uses its binary file reader. Duktape, QuickJS and other shells with `print` receive the input bytes as JavaScript string literals, with each byte outside 32 to 126 written as a hexadecimal escape. The shell adapter puts its temporary files in `build/`.

Open `checker-js/index.html` from disk for the browser adapter. Select `spec/ground.txt` as the ground theory and select the other files as needed. A blank library, statements, proofs or library proofs field supplies an empty input. The page reads the selected files locally.

## Checker API

`check.js` defines `checkBoymoo(ground, library, statements, proofs, libraryProofs)` in strict ECMAScript 5.1 (ECMA-262 edition 5.1, ISO/IEC 16262:2011). Each argument is a string with one character code per file byte. The fifth argument, the library's proofs, may be left out, which gives an empty fourth input. Supply the trusted bytes of `spec/ground.txt` as the first argument. An error detected in the ground theory raises an API error. The other inputs produce a verdict whose first line follows `spec/formats.md`, section 9. A rejection includes a diagnostic on its second line.

The checker reads each input as a sequence of forms, as `spec/formats.md`, section 1, defines them. Whitespace is a run of spaces, line feeds and comments, and a comment runs from a semicolon outside a string and outside bars to the next line feed or the end of the input. A form ends where its outermost parenthesis closes, not at a line feed; whatever follows the whitespace after a form is the next form, and fails if it is not one. Each atom is read by `spec/formats.md`, section 2. Inside a string, a part between bars or a character, every byte from 0 to 255 stands for itself, and a backslash stands only before the delimiter or a backslash; everywhere else, a comment included, every byte must be a line feed or from 32 to 126. A character is `#\` and its one byte, which a space, a line feed, a semicolon or a closing parenthesis must follow.

Each input has a current package, which it starts without. A statement `(in-package "NAME")` sets it to a package that exists and is not hidden, for the forms after it in the same input; a symbol written without its package, a bare symbol, is read in it, and is rejected where there is none. An `in-package` statement is not numbered: like whitespace, it belongs to the form after it, so an error in it is an error of that form, or of one more form after the last. The number in a rejection counts the other forms from 1, and the diagnostic on the second line names the line on which the text that fails begins. A statement of the library or of the statements that is the same as an earlier one, with the same word and equal data, is found by its canonical text, never by its bytes: the reader collects that text as it reads, with each run of whitespace as one space and each bare symbol written with its package.

The checker admits statements, checks the eight proof rules and applies both size budgets of `spec/formats.md`. One function reads the entry of a statement and the entries that stand before it, for the proofs and for the library's proofs alike; a statement of the library is given when its entry is a `skip` or when no form of the library's proofs remains as the checker reaches it. Each call constructs its own tables. The tables have null prototypes so that decoded names can serve as keys. Integer arithmetic uses decimal limbs. Fractions and complex rationals are exact. Parsing, comparisons, term transformations and termination walks use explicit stacks or loops. A shared subterm counts at each occurrence in its logical size.

## Tests

```sh
sh checker-js/test.sh [ENGINE]
node checker-js/stress.js [ENGINE]
python3 checker-js/oracle.py [ENGINE]
```

The first command checks the example and the cases listed in [the case index](cases/README.md) against their first verdict lines, giving each case its `library-proofs.txt` as the fourth input. The stress test constructs deep terms and long lists, checks them once as canonical text and once with a line feed, a comment and indentation in place of every space, tests independent API calls and exercises the browser adapter with simulated file reads, among them bytes from 128 to 255. The oracle compares primitive results with `checks/expected/facts.txt` and uses Python's exact fractions for additional arithmetic checks; it reads `spec/ground.txt` and `checks/expected/facts.txt` as forms, whatever their layout, with their `in-package` statements and bare symbols. The stress test and the oracle put their temporary files in `build/`, or in the directory that `BOYMOO_SCRATCH` names, which the commit suite (`suite/README.md`) sets. The suite runs both, and gives the cases to `sh checker/test-cases.sh`, which runs them on this checker and on the other two; it gives all 460 exported books to `sh checker/test-books.sh`, which runs them on this checker and the compiled checker, and the books of `checker/runner-books.txt` to `sh checker/test-books.sh -r`, which runs them on all three.

To check the exported books with skips, run the following commands with the engine names on `PATH`. The last two commands also take a path to the engine as an optional argument.

```sh
node checker-js/books.js node
node checker-js/books.js jsc
node checker-js/books.js duk
```

The test tool writes each book's generated proof file under `build/checker-js/skips/`. To generate skips for one export, run `node checker-js/skips.js LIBRARY STATEMENTS`. It reads both texts as forms, whatever their layout, with their `in-package` statements and bare symbols and the packages of `spec/ground.txt`, and passes over a statement whose canonical text is that of an earlier one, as a checker does. The Node run writes `build/checker-js/books.txt` in the order of `export/books.txt`. The JavaScriptCore run writes `build/checker-js/books-jsc.txt`. The Duktape run writes `build/checker-js/books-duk.txt` for 20 books sampled across the range of statement file sizes.

Each run records one library-only check and each full book check in `build/checker-js/times-ENGINE.tsv`. The per-check clock starts at entry to the checker. Wall time for the run is in `build/checker-js/summary-ENGINE.txt`. The Duktape run also records peak resident set size for each engine process.

## Recorded checks

On 2026-11-28, `sh checker-js/test.sh ENGINE` printed `all checker tests passed` with three engines: Node 22.14.0 (`node`); the JavaScriptCore shell of macOS, given by its path; and Node under another name, which makes `check.sh` use the shell adapter. Each accepted the example and gave the verdict of each of the 435 cases. On the same engines, `node checker-js/stress.js ENGINE` passed at 14,000 levels and 80,000 list elements, and `python3 checker-js/oracle.py ENGINE` passed with 153 ACL2 values, four ACL2 refusals and 3,584 additional numeric values. Duktape and QuickJS were not on the `PATH` and were not run on that date. `node checker-js/books.js node` and `node checker-js/books.js jsc PATH`, with the path of the JavaScriptCore shell, checked all 460 exported books in `build/export/` with no failure, and gave the same provisional verdict for each. The checker had 1,644 lines that are neither blank nor comment, counted with the command below.

The lines that are neither blank nor comment are counted with the following command.

```sh
awk 'NF && $1 !~ /^[\/][\/]/ {n++} END {print n}' checker-js/check.js
```

## Tools

| Tool | Used for |
|---|---|
| `node`, `duk`, `qjs`, `jsc` | The command-line hosts. Node also runs the book and stress tools. |
| A browser with local file selection and `FileReader` | The browser adapter. |
| `sh`, `cat`, `mkdir`, `mktemp`, `rm`, `od`, `awk` | The command-line adapters and case runner. |
| `python3` | The arithmetic oracle. |
| `cc` | The Duktape memory measurement on macOS or Linux. Set `BOYMOO_CC` to name another C compiler. |
