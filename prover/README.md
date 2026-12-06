# The prover

The prover is written in ACL2 Light, specified in `spec/language.md`.
It reads native ACL2 Core events and writes
certificates in the format of `spec/formats.md`. The shared books and T1
tactics are in this directory. The other tactic sets are T2, T3, T4, B1,
B2, H1, H2, H3, H4 and L1. The driver gives each proof obligation to its
selected sets in order.

[Book conventions](CONVENTIONS.md) · [Failures](FAILURES.md) · [Tactic entry points](OPEN.md)

## Building

Run from the repository root with ACL2 on the `PATH` and the startup
library exported. See `DETAILS.md` for the required tools.

```sh
PROVER_BUILD_JOBS=1 sh prover/build-all.sh
sh compiler/build-prover.sh
```

The build certifies the books in each `ORDER` file and exports them as
ACL2 Core. The driver certifies the ordered checker sources listed by
`sh checker/build.sh --sources` as an ACL2 book for checked generation.
The compiler compiles the
driver's entry in `compiler/prover-entry.lisp` to
`build/compiler/prover`. `COMPILER` can specify the executable that
compiles the prover. `PROVER_HEAP_LIMIT` sets the size of each copying
space at build time in MiB, with a default of 1024.

On 2026-12-06 between 15:17:23 and 15:28:27 at UTC+02:00, the two
commands above certified and exported the books and built the
executable with the default heap limit.

## Executable driver

```sh
sh prover/driver/prove.sh [--sets A,B] [--ranks N] [--checked] LIBRARY STATEMENTS [AIDS]
```

The script frames the ground theory in `spec/ground.txt`, the library,
the statements, the aids, the tactic set names and the rank limit. The
input format uses a four-byte big-endian byte count for each field.
The last field can contain `unchecked` to request certificate generation.
When `--checked` is supplied, the driver checks its result in the context
of an ordinary library and can replace unverified obligations with
`(skip)`. The script exits with status 1 on a malformed frame, a driver
failure or a rejected checked certificate.

The writer visits each step's premises, the subject of a rewrite before
its equation, and emits relative references. It records the conclusion
that the checker computes for each deduction, and cuts and rewrites name
their literals by position in it, so a weakening that only reorders or
repeats literals, or drops `'NIL`, is not written. A rewrite with a
symmetric equality is written right to left with rule 9 and the equality
itself. A cut or rewrite whose premise is an instantiation, directly or
through a cut, cites the uninstantiated premise when the rules' own
matches give the same conclusion; a cut that matches its negative
premise is written with rule 10. A model of the checker's match, cut and
rewrite decides, so an instantiation stays when it binds a variable that
no match can. A term operand, or an argument of it at any depth, that
stands in one of the last eight conclusions or in the goal (the written
literals of a lemma, or the formula of a theorem) is written as a term
reference when that has fewer tokens. When a cut or rewrite removes or
replaces one of several copies of its pivot, a weakening restores the
copies the deduction needs. The driver encloses these deductions in `by`
and `lemma` entries after the tactic sets have resolved the names of
local facts. A termination entry gives the measure and the proofs of its
obligations in order. The certificate begins with `(in-package "ACL2")`,
and a symbol whose name, read alone in package `ACL2`, gives that symbol
is written by its name alone (`spec/formats.md`, section 2).

[Driver interface](driver/OUTSIDE.md)

## Testing

Build the compiled checker with `sh checker/build.sh` and the reference
runner with `make -f runner/Makefile`. The tests use the exported startup
library, its measure aids in `build/termination/library.measures`, and the
exported statements and aids for the books named in the tables.

```sh
sh prover/test-all.sh
sh prover/driver/test.sh --row 5
sh prover/driver/test.sh --sets T1 prover/expected.tsv
python3 -B prover/test/deductions/run.py
```

The table tests check certificates on the compiled checker, the reference
runner and the JavaScript checker. They require the verdict and the
number of proved and total obligations in the table. Each test in
`test-all.sh` writes a log in `build/prover/`, or in `BOYMOO_SCRATCH`
when set. `PROVER_TEST_JOBS` gives the number of tactic tables to run at
a time, with a default of three. `--row` numbers the input rows from one,
and `--record` prints the observed table from its input column.

An input beginning with `library form` selects a startup event and
uses its preceding declarations as the context for both generation and
the startup audit. For an exported book, the checker audits the native
initial library and then checks the book. The example uses the driver's
checked generation. The deduction fixtures exercise contraction,
repeated pivots, equivalent datum spellings, local entries, constraints,
induction, rule-9 rewrites, cuts that cite an uninstantiated fact
under rules 4 and 10, a rewrite through such a cut, and instantiations
that a rewrite's match cannot make.

For a tactic set, use `sh prover/driver/test.sh --record --sets SET TABLE`.
T1 uses `prover/expected.tsv` and the other sets use their own
`expected.tsv`.

On 2026-12-06 at 15:37 +0200, `sh prover/driver/test.sh --row 1`
matched the example's one proved obligation and its `accepted` verdict
on all three execution paths.

On 2026-12-06 from 15:28:37 to 15:37:08 at UTC+02:00,
`PROVER_TEST_JOBS=1 sh prover/test-all.sh` passed all 52 rows of the
driver and eleven tactic tables.

## Library and books

```sh
sh prover/library.sh -j 1 build/prover/library-compiled.proofs
sh prover/library.sh --check build/prover/library-compiled.proofs
sh prover/books.sh -j 1 -t 120 -l build/prover/library-compiled.proofs --all
```

The library command attempts consecutive pieces, retries unproved
obligations individually, and then tries them with each tactic set
alone. It assembles the certificate in library order. The audit checks
each entry in the context of the preceding declarations and the
established or given facts. The library working files are in
`build/prover/library-certificates/`.

The book command reads `export/books.txt` with `--all`. Omit `-l` to
generate the startup certificate first. The compiled and JavaScript
checkers audit the startup certificate before checking the book's
statements and proofs. An `accepted` result from each checker confirms
all obligations. The report lists other verdicts, the statements whose
main obligations were skipped, and any execution failures.
`sh prover/books.sh --summary` prints the available results, which are
stored under `build/prover/book-certificates/`.

## T1

T1 finds termination proofs, constraint witnesses and theorem proofs.
Its books run from `terms` through `open` in `prover/ORDER`. With the
startup library exported, certify and export T1 using
`sh prover/build.sh`. Run `sh prover/test.sh` to check its table after
building the executable and checkers.

To evaluate terms in the syntax of `spec/formats.md` with T1's certified
books, write them on the standard input of `sh prover/acl2-run.sh -v [BOOK]`.
The default book is the last one certified. `-v` prints CPU seconds on
standard error. A term that has no value prints `no value` and exits 1.

`api-open` prepares a session from the library. `api-prove-open` returns
an answer and the session for the next call. `api-prove-all` threads the
session through a list of cases.

[Book responsibilities](OWNERS.md) · [Proof signatures](sig/proof.md) · [Session signature](sig/open.md)
