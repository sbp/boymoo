# T2 tactics for ACL2 Core

T2 writes proofs for definitions, theorems, and constraints. Its tactics
construct Steps, which are justified clauses. A successful attempt returns
the proof entries for any needed lemmas followed by the entry for the
statement. The entry order is the order in which a checker can use them.

## Interface

The functions are in the `BOYMOO-PROVER` package. The arguments `library`,
`earlier`, and `aids` supply given statements, preceding statements, and
proof hints or measures. Each is a list of forms (`prover/OPEN.md`), or
`nil`.

| Function | Result |
|---|---|
| `(t2-api-prove statement earlier library aids)` | `(lemmas entry)` containing proof text, or `nil`. |
| `(t2-api-open library)` | A session with the given statements admitted. |
| `(t2-api-prove-open session statement earlier aids)` | `(cons answer session2)` with the proof answer and the resulting session. |
| `(t2-api-prove-all library cases)` | The answers to the `(statement earlier aids)` cases in order, using one session. |

Each proof answer has the same form, each of its forms followed by a line feed. Private
helper names use SipHash-2-4 of the normalized helper text. The books'
data, calls, and recovery paths are described in the
[signatures](sig/), [session notes](notes/open.md), and
[failure kinds](notes/failures.md).

## Build and test

Run the commands from the repository root.

~~~
sh prover/t2/build.sh
sh compiler/build-prover.sh
sh compiler/build-checker.sh
sh prover/t2/test.sh
~~~

The build reads the shared `descent` certificate in `build/prover/acl2/`
and the exporter prerequisites in `build/export/`. It certifies the books
in `prover/t2/ORDER` under `build/prover/t2/acl2/` and exports the last book to
`build/prover/t2/export/`. ACL2 admits the functions into logic mode and
exports their executable terms.

`sh compiler/build-prover.sh` builds the driver, once every set is built,
and compiles it. The test runs
`sh prover/driver/test.sh --sets T2 prover/t2/expected.tsv`: for each input
of `prover/t2/expected.tsv` the compiled driver, with T2's tactics alone,
writes a proof file, and the compiled checker in ACL2 Core and the
JavaScript checker judge it. The two must give the same verdict, and the
verdict and the number of obligations proved must be the table's. The
table was recorded on 2026-11-24 with
`sh prover/driver/test.sh --sets T2 --record`.

To evaluate terms in ACL2, pass them, in the format of `spec/formats.md`,
to `sh prover/t2/acl2-run.sh -v`. It writes each value to standard output,
`no value` for a term that has none, and the evaluation CPU time to
standard error. An optional book name selects a prefix certified with
`sh prover/t2/build.sh BOOK`.
