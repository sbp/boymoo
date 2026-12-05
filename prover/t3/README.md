# T3 tactics

T3 is a set of ACL2 Light books for proving recursive definition measures,
constraints, and theorems. `prover/t3/ORDER` gives the book order after the
shared `descent` book. T3 uses the `BOYMOO-PROVER` package and the `t3-`
prefix. Argument and result forms are in `sig/`. The failure convention
and the kinds used in T3 are described in `notes/failures.md`.

`(t3-api-prove statement earlier library aids)` accepts a statement,
the earlier statements of its book, the given library, and the aids, each
a form in canonical text, as the driver gives them (`prover/OPEN.md`). A proof
is `(lemmas entry)`, with the auxiliary entry strings in dependency order
and the statement's proof string last. A statement without a proof gives
`nil`.

`(t3-api-open library)` prepares a session from the given library.
`(t3-api-prove-open session statement earlier aids)` returns the answer
and the updated session as a pair. `(t3-api-prove-all library cases)` takes
a list of `(statement earlier aids)` triples, threads one session through
the cases, and returns the answers in order.

Run the commands from the repository root.

```sh
sh prover/t3/build.sh
sh compiler/build-prover.sh
sh prover/t3/test.sh
```

The build uses the shared ACL2 launcher, the certified shared books in
`build/prover/acl2/`, and the certified exporter components in
`build/export/`. It certifies the books in `ORDER` and exports the last one
under `build/prover/t3/`. Use `sh prover/t3/build.sh BOOK` to build through a
particular book in `ORDER`.

`sh prover/t3/acl2-run.sh` takes terms from standard input, in the format
of `spec/formats.md`, evaluates them in ACL2 with the certified books, and
writes one canonical value per term, `no value` for a term that has none.
`-v` reports the evaluation CPU time on standard error.

`sh prover/t3/test.sh` runs the T3 table after the driver and
checkers are built. It checks the verdict and obligation counts for
each input on the compiled checker, reference runner and JavaScript
checker.
The table was verified on 2026-12-04 with
`sh prover/driver/test.sh --record --sets T3 prover/t3/expected.tsv`.
See `prover/README.md`, “Testing”.
