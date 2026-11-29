# The prover

The prover of `PLAN.md`, step 6, written in ACL2 Light (the subset of ACL2 that the header of `bootstrap/light-to-core.core` defines, whose definitions are ACL2 Core once ACL2 has expanded their macros). It reads a library and the statements of a book, as text, and writes a proof file in the formats of `spec/formats.md`, which the two checkers judge. It is in twelve parts, each certified by ACL2 in the order of its `ORDER`: the shared books and the first set of tactics, T1, in this directory; ten more sets of tactics, in `t2/`, `t3/`, `t4/`, `b1/`, `b2/`, `h1/`, `h2/`, `h3/`, `h4/` and `l1/`; and the driver, in `driver/`, which gives each statement to the sets in turn. `DETAILS.md`, "The prover", gives the commands. [The rules of the books](CONVENTIONS.md) · [Failures](FAILURES.md) · [The entry functions of a set](OPEN.md)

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

The script writes six fields to the executable using `compiler/frame.sh`.
The fields are the ground theory when `--checked` is given, the library,
the statements, the aids, the comma-separated tactic names and the
decimal rank limit, in that order. An absent field is empty. Each field
begins with its byte length as four bytes, the most significant first.
The executable writes the proof file directly, including a skip entry for
each obligation it leaves unproved. A malformed frame, a driver failure or
a rejected proof with `--checked` exits with status 1.

`sh prover/test-all.sh` runs the driver's test and then the tests of the
eleven sets. Each has the compiled driver write a proof file for every
input of its table, and has the compiled checker in ACL2 Core
(`compiler/check.sh`) and the JavaScript checker judge it
(`prover/CONVENTIONS.md`, "Building and testing"). It needs
`build/compiler/prover` and the compiled checker, `build/compiler/checker`,
which `sh compiler/build-checker.sh` writes. Each test writes its output to
`build/prover/test-SET.log`. `PROVER_TEST_JOBS` sets the number of
concurrent table tests, 3 by default; the longest, H2's, starts first.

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

On 2026-11-29, after `touch build/prover/acl2/package.lsp`, which puts
every book out of date, `sh test.sh --jobs 4 --only prover.` ran
`sh prover/build-all.sh` as the job `prover.build`: it certified and
exported all 458 books and printed `All prover books are built.` in 267
seconds, while other work kept the machine's eight cores busy. Its four
ACL2 processes held at most 2,775 MB together, sampled once a second. On
2026-11-28, after `sh prover/build-all.sh` and `sh compiler/build-prover.sh`,
`sh prover/test-all.sh` printed `All prover tests passed.` in 160 seconds.

`compiler/README.md`, "Results", gives the time and memory of the compiled
prover on five books.

## Library and books

```sh
sh prover/library.sh -j 2 -f build/prover/library-compiled.proofs
sh compiler/build-checker.sh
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

### Library result

On 2026-11-26, the library command above took 5572.72 seconds, with a
maximum resident memory of 2277408 KiB measured with the `time` of
`zsh`. It printed
`873 of 873 obligations of the library proved; 0 left as skips; 161628902 bytes in build/prover/library-compiled.proofs`.
The pieces spanning statements 1790–1809, 1810–1829, 1830–1849 and 1850–1862
of the library's statements reached the heap limit. Of 73 individual
retries, 38 proved their obligation and 35 reached the heap limit.
L1 alone proved those 35 warrant theorems. Every attempt finished
within its time limit. The attempt record for this run is
`build/prover/compiled-check/library-attempts.tsv`.

```sh
: > build/empty
sh compiler/check.sh build/export/library.statements build/empty build/empty build/prover/library-compiled.proofs
NODE_OPTIONS=--max-old-space-size=1024 sh checker-js/check.sh build/export/library.statements build/empty build/empty build/prover/library-compiled.proofs node
```

On 2026-11-26 both checkers printed `accepted` for that proof file. The
compiled checker took 25.08 seconds and 344032 KiB maximum resident
memory. The JavaScript checker took 12.85 seconds and 505760 KiB.

### Book result

On 2026-11-26, `sh prover/books.sh --summary` printed the summary below
for the all-book command above.
The sweep took 17647.36 seconds with a maximum resident memory of
2107248 KiB, measured with the `time` of `zsh`.

Both checkers gave the same verdict on each of the 265 books they judged.
They accepted 254 in full and reported 26 skipped obligations across 11
books. The driver reached the time limit on 194 books and the heap
limit on `system/apply/apply-prim`.

The books with skipped obligations, which both checkers judged
provisional, are these:

| Book | Skipped obligations |
|---|---:|
| `misc/hidden-defpkg-checks/top` | 1 |
| `build/choice` | 1 |
| `arithmetic/equalities` | 2 |
| `system/pseudo-good-worldp` | 3 |
| `arithmetic-3/bind-free/integerp-meta` | 2 |
| `arithmetic-3/bind-free/normalize` | 3 |
| `arithmetic-5/lib/basic-ops/common` | 2 |
| `arithmetic-5/lib/basic-ops/integerp-meta` | 5 |
| `arithmetic-5/lib/basic-ops/natp-posp` | 4 |
| `arithmetic-5/lib/floor-mod/logand-helper` | 2 |
| `misc/hidden-defpkg-checks/sub2` | 1 |

`sh prover/books.sh --summary` prints the full report from the records
under `build/prover/books-compiled/all/`: the books accepted in full, and
for each other book what is left.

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
