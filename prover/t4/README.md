# T4 proof tactics

T4 constructs measure proofs for recursive definitions, proofs of theorems,
and witnesses for constraints. Its books use the `BOYMOO-PROVER` package
and the `t4-` name prefix. The books in `prover/t4/ORDER` follow the shared
books through `descent`. The signatures in `prover/t4/sig/` describe
the argument and result forms. The book responsibilities are in
`prover/t4/OWNERS.md`.

## Proof entry points

```lisp
(t4-api-prove statement earlier library aids)
(t4-api-open library)
(t4-api-prove-open session statement earlier aids)
(t4-api-prove-all library cases)
```

A statement is a form in canonical text followed by a line feed, as the
driver gives it (`prover/OPEN.md`). The library, earlier statements, and
aids are lists of such forms. The aids supply
measures and enabled function names. Each case in `prove-all` is
`(statement earlier aids)`.

A successful answer is `(lemmas entry)`. The lemmas are auxiliary proof
strings in dependency order, and `entry` is the proof for the requested
statement. The strings include their final newlines. An
unsuccessful call gives `nil`. Internal proof operations use the
failure convention in `prover/FAILURES.md`.

`t4-api-open` prepares one library. `t4-api-prove-open` pairs its answer
with a session for the next call. `t4-api-prove-all` uses one session and
returns the answers in case order. See `prover/t4/notes/open.md` for the work
the session retains.

## Build and run

Run the commands from the repository root.

```sh
sh prover/t4/build.sh
sh compiler/build-prover.sh
sh prover/t4/test.sh
```

The build uses the certified shared books and the exporter certificates
and ground definitions in `build/export/`. It certifies the books in
`ORDER`, exports `open`, and reads back the export. Certificates and
exports are in `build/prover/t4/`. Pass a book name to `build.sh` to select
a prefix.

`sh prover/t4/acl2-run.sh` evaluates terms in ACL2 with the certified
books. Give it terms from standard input, in the format of
`spec/formats.md`. It writes one canonical value for each, `no value` for
a term that has none, and, with `-v`, reports the evaluation CPU time on
standard error.

`sh prover/t4/test.sh` runs the T4 table after the driver and
checkers are built. It checks the verdict and obligation counts for
each input on the compiled checker, reference runner and JavaScript
checker.
The table was verified on 2026-12-04 with
`sh prover/driver/test.sh --record --sets T4 prover/t4/expected.tsv`.
See `prover/README.md`, “Testing”.
