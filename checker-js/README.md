# Boymoo JavaScript checker

From the repository root, give the checker the library, statements and proofs as three files, and the library's proofs as a fourth when there are any.

```sh
sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [ENGINE]
sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS ENGINE
```

Each file may be empty. With three or four arguments the library proofs are empty. `BOYMOO_GROUND` names the native startup source file and defaults to `spec/ground.txt`. The library and statements use ACL2 Core events. Proof inputs use Boymoo's certificate format from section 6 of `spec/formats.md`. Choose an engine as the last argument or with `BOYMOO_ENGINE`. An empty engine argument selects the default, the first available of `node`, `duk`, `qjs` and `jsc` on `PATH`. You can give a command name or path explicitly.

`--startup-audit` checks `LIBRARY` as an initial-world projection. It checks its proof obligations in order against the ground theory and the preceding declarations in that projection. Give the audit certificate as `LIBRARY-PROOFS`. A definition or formula becomes available after its declaration is admitted. The statements input follows ordinary book admission rules.

Every adapter gives the checker each byte of a file, from 0 to 255, as one character of the same code, with no decoding of UTF-8. Node reads the files as Latin-1. The JavaScriptCore shell adapter uses its binary file reader. Duktape, QuickJS and other shells with `print` receive the input bytes as JavaScript string literals, with each byte outside 32 to 126 written as a hexadecimal escape. The shell adapter puts its temporary files in `build/`.

Open `checker-js/index.html` from disk for the browser adapter. Select `spec/ground.txt` as the ground theory and select the other files as needed. A blank library, statements, proofs or library proofs field supplies an empty input. The page reads the selected files locally.

## Checker API

`check.js` defines `checkBoymoo(ground, library, statements, proofs, libraryProofs, startupAudit)` in strict ECMAScript 5.1 (ECMA-262 edition 5.1, ISO/IEC 16262:2011). Each of the first five arguments is a string with one character code per file byte. Pass `true` as the sixth argument for the startup audit. The library proofs default to an empty input. Use the trusted bytes of `spec/ground.txt` as the first argument. An error in the startup source raises an API error. The other inputs produce a verdict in the format of `spec/formats.md`, section 9. A rejection includes a diagnostic on its second line.

The checker reads each input as a sequence of forms, as `spec/formats.md`, section 1, defines them. Whitespace is a run of spaces, line feeds and comments, and a comment runs from a semicolon outside a string and outside bars to the next line feed or the end of the input. A form ends where its outermost parenthesis closes, not at a line feed; whatever follows the whitespace after a form is the next form, and fails if it is not one. Each atom is read by `spec/formats.md`, section 2. Inside a string, a part between bars or a character, every byte from 0 to 255 stands for itself, and a backslash stands only before the delimiter or a backslash; everywhere else, a comment included, every byte must be a line feed or from 32 to 126. A character is `#\` and its one byte, which a space, a line feed, a semicolon or a closing parenthesis must follow.

`in-package` sets the package for bare argument symbols in the following forms of its input. Event heads use the rules of `spec/formats.md`, section 1. The checker processes package switches and native declaration settings before numbering the next statement. Its second line names the line where a rejected form begins. For repeat detection, the checker compares the canonical event text, with the unqualified head, one space for each separator and qualified argument symbols.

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

The test tool installs the native initial library before checking each book. It writes each generated proof file under `build/checker-js/skips/`. To generate skips for one export, run `node checker-js/skips.js LIBRARY STATEMENTS`. It reads the forms with their package declarations and switches and passes over a statement whose canonical text repeats an earlier one. The Node run writes `build/checker-js/books.txt` in manifest order. The JavaScriptCore run writes `build/checker-js/books-jsc.txt`. The Duktape run writes `build/checker-js/books-duk.txt` for 20 books sampled across the range of statement file sizes.

Each run records one library-only check and each full book check in `build/checker-js/times-ENGINE.tsv`. The per-check clock starts at entry to the checker. Wall time for the run is in `build/checker-js/summary-ENGINE.txt`. The Duktape run also records peak resident set size for each engine process.

## Recorded checks

On 2026-12-03, `sh checker-js/test.sh node` accepted the example and matched the recorded verdict of each of the 435 JavaScript cases. `node checker-js/stress.js node` passed at 14,000 levels and 80,000 list elements. `python3 -B checker-js/oracle.py node` passed with 153 ACL2 values, four ACL2 refusals and 3,584 additional numeric values.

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
