# The prover

The prover of `PLAN.md`, step 6, is written in ACL2 Light, the source language specified in the header of `bootstrap/light-to-core.core`. It reads the native initial library or ordinary ACL2 Core events and writes a proof certificate that the checkers judge. `spec/formats.md` specifies the event inputs and proof format. The twelve parts are the shared books and T1 tactics in this directory, ten further tactic sets in `t2/`, `t3/`, `t4/`, `b1/`, `b2/`, `h1/`, `h2/`, `h3/`, `h4/` and `l1/`, and the driver in `driver/`, which gives each statement to the sets in turn. ACL2 certifies each part in the order of its `ORDER` file. `DETAILS.md`, "The prover", gives the commands. [The rules of the books](CONVENTIONS.md) · [Failures](FAILURES.md) · [The entry functions of a set](OPEN.md)

## Executable driver

The prover runs as one executable, `build/compiler/prover`: the driver and
the eleven sets of tactics, compiled from their definitions by the compiler
of `compiler/README.md`. From the repository root, after building and
exporting the prover with `sh prover/build-all.sh`, run
`sh compiler/build-prover.sh`. It certifies and exports the entry,
`compiler/prover-entry.lisp`, then compiles it and the definitions reached
by its calls to `build/compiler/prover`. Set `PROVER_HEAP_LIMIT` at build
time to choose the copying space size in MiB. The default is 1024. Each
run has the heap limit built into its executable. By default the compiler,
`build/compiler/compiler-2`, compiles the prover; set `COMPILER` to
another compiled compiler to compile it with that one. The executable is
`build/compiler/prover` either way. See `compiler/README.md` for the exit
statuses and the memory of the executables that the compiler writes.

`sh prover/build-all.sh` certifies and exports T1 with `sh prover/build.sh`,
then the ten other sets with their own `build.sh`, `PROVER_BUILD_JOBS` at a
time (4 by default), and then the driver with `sh prover/driver/build.sh`.
The sets start in the order of the time each takes to certify from
nothing, longest first, so that H2, the longest, never waits for a free
slot. Each build certifies a book again only when the book, the package or
a book before it has changed.

```sh
sh prover/driver/prove.sh [--sets A,B] [--ranks N] [--checked] LIBRARY STATEMENTS [AIDS]
```

The script writes the ground theory, the library, the statements, the
aids, the comma-separated tactic names and the decimal rank limit using
`compiler/frame.sh`. An absent option is empty. Each field begins with
its byte length as four bytes, the most significant first. A seventh
field containing `unchecked` selects proof generation without a
certificate check. The driver uses the ground theory's reclassification
records to read `verify-termination` events.
The executable writes the proof file directly, including a skip entry for
each obligation it leaves unproved. A malformed frame, a driver failure or
a rejected proof with `--checked` exits with status 1.

`--checked` uses ordinary library and book admission with `spec/ground.txt`.
For checks with the native initial library and its certificate, use the
library and book commands below.

`sh prover/test-all.sh` runs the driver's test and then the tests of the
eleven sets. Each has the compiled driver write a proof file for every
input of its table, and has the compiled checker in ACL2 Core
(`compiler/check.sh`) and the JavaScript checker judge it
(`prover/CONVENTIONS.md`, "Building and testing"). It needs
`build/compiler/prover` and the compiled checker, `build/compiler/checker`,
which `sh compiler/build-checker.sh` writes. Each test writes its output to
`build/prover/test-SET.log`. `PROVER_TEST_JOBS` sets the number of
concurrent table tests, 3 by default; the longest, H2's, starts first.

A table input `library form NAME` selects the actual startup event for
`NAME`. The driver uses the preceding declarations as proof context.
The checkers audit the certificate with that prefix given, and the test
counts the obligations of the named event. For an exported book, the
checkers install the native initial library before reading its events.

The commit suite (`sh test.sh`, `suite/README.md`) runs the same work as
jobs: `prover.build` runs `sh prover/build-all.sh`, `prover.compiled` runs
`sh compiler/build-prover.sh`, and each of the twelve tables is a job of its
own, `prover.test.driver`, `prover.test.t1` and `prover.test.SET` for the
ten other sets. The suite gives each job a directory of its own in
`BOYMOO_SCRATCH`; with that variable set, the builds hold their lock
directories there, and `prover/driver/test.sh` and `prover/driver/prove.sh`
write their working files there, in place of `build/prover/`. The suite
also sets `BOYMOO_SUITE`, and with it `sh compiler/build-prover.sh` neither
builds the driver nor bootstraps the compiler, which the jobs
`prover.build` and `compiler.bootstrap` have done. H2's table, whose rows
take longest, runs as one job for each row, `prover.test.h2.N`, with
`sh prover/driver/test.sh --sets H2 --row N prover/h2/expected.tsv`.

On 2026-12-03, `PROVER_BUILD_JOBS=1 sh prover/build-all.sh` printed
`All prover books are built.` The driver export produced native
statements and program text with agreeing readback. On that date,
`python3 -B checks/admission.py --timeout 900 build/prover/driver/export/driver.program`
admitted the exported program in fresh ACL2 8.7 with proofs enabled. The command
`sh prover/driver/test.sh --row 1` proved the example's one obligation
with `accepted` from both checkers on that date. `sh prover/driver/test.sh --row 5`
proved the `BINARY-APPEND` obligation with the 17 preceding startup
definitions given in both verdicts. The `sh prover/driver/test.sh --row 9`
case used the exported `std/strings/strsplit` statements and aids. On
2026-12-03 it proved all ten obligations and both checkers returned
`accepted`. On 2026-11-28, after
`sh prover/build-all.sh` and `sh compiler/build-prover.sh`,
`sh prover/test-all.sh` printed `All prover tests passed.` in 160 seconds.

`compiler/README.md`, "Results", gives the time and memory of the compiled
prover on five books.

## Library and books

```sh
sh prover/library.sh -j 2 -f build/prover/library-compiled.proofs
sh compiler/build-checker.sh
sh prover/library.sh --check build/prover/library-compiled.proofs
NODE_OPTIONS=--max-old-space-size=1024 \
    sh prover/books.sh -j 3 -t 120 -l build/prover/library-compiled.proofs --all
```

The library command stores attempts under `build/prover/library-compiled/`.
The book command with `--all` reads the names in `export/books.txt`.
Omit `-l` to run the library command first. The book command has the
compiled ACL2 Core checker and the JavaScript checker judge each book. A
book can appear in the accepted list only with an `accepted` verdict from
each. For other books the report gives the verdicts and names the
obligations left as skips, or gives the reason a run stopped.

`-j JOBS` controls the number of books processed at once. `-t SECONDS`
sets the time limit for each driver or checker invocation, 600 seconds
by default with `--all`. `sh prover/books.sh --summary` prints the
available results of the all-book run, with pending books identified.
Proofs and individual results from that run are under
`build/prover/books-compiled/all/`.

### Auditing the library

`sh export/book.sh :library` exports the native initial library as startup
source and records its agreement with ACL2. `sh prover/library.sh -f OUT`
asks the driver to prove the startup declarations in order. It takes
consecutive pieces, retries unresolved obligations individually, and tries
each tactic set alone on obligations that remain. The command assembles
the certificate in startup order, retaining a `skip` for each unresolved
obligation.

`sh prover/library.sh --check OUT` requires the startup export and its
agreement report. It gives the compiled and JavaScript checkers the
native startup declarations and the certificate in `--startup-audit`
mode. Each proof sees the preceding declarations and their proved or
given facts. The command prints their common verdict. `accepted` means
that all the obligations are proved. A `provisional` verdict gives the
remaining counts. `sh prover/books.sh` uses this audit mode for the
initial-library prefix before checking the book's own events and proofs.

On 2026-12-03, `sh prover/library.sh --check build/empty` with an empty
file at `build/empty` audited all startup declarations in both checkers.
It gave `provisional skipped 0 assumed 0 given-definitions 502 given-facts 371`.
On that date, `sh prover/library.sh --check PROOFS` with a certificate
for all 873 startup obligations gave `accepted` from both checkers.
The same certificate gave `accepted` on the reference runner with
`sh checker/check.sh --startup-audit build/export/library.statements build/empty build/empty PROOFS`.

## T1

T1 finds termination proofs, constraint witnesses and theorem proofs
for ACL2 Core statements. Its books run from `terms` through `open`
in `prover/ORDER`. [Book responsibilities](OWNERS.md) · [Signatures](sig/)

From the repository root, certify and export T1 with ACL2 on the
`PATH`. The build uses the exported ACL2 library under `build/export/`.

```sh
sh prover/build.sh
sh compiler/build-prover.sh
sh compiler/build-checker.sh
sh prover/test.sh
```

`sh compiler/build-prover.sh` builds the driver, once every set is built
(`prover/CONVENTIONS.md`, "Building and testing"), and compiles it. The
test runs `sh prover/driver/test.sh --sets T1 prover/expected.tsv`: for
each input of `prover/expected.tsv` the compiled driver, with T1's tactics
alone, writes a proof file, and the compiled checker in ACL2 Core and the
JavaScript checker judge it. The two must give the same verdict, and the
verdict and the number of obligations proved must be the table's. The
table was recorded on 2026-11-24 with
`sh prover/driver/test.sh --sets T1 --record`.

To evaluate terms, written on standard input in the format of
`spec/formats.md`, use ACL2 with T1's certified books. `BOOK` names the
last book to include, the last one certified by default. The `-v` option
prints the evaluation CPU seconds to standard error. A term with no value
prints `no value`, and the status is then 1.

```sh
sh prover/acl2-run.sh -v [BOOK]
```

`api-open` prepares a session from the library. `api-prove-open`
returns an answer and a session for the next call. `api-prove-all`
threads one session through a list of cases.
[API signature](sig/api.md) · [Session signature](sig/open.md)
