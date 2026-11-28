# H1 tactics

H1 constructs proof entries for theorems, recursive definitions, and
constraints. The books in `prover/h1/ORDER` use the shared definitions
through `descent`. H1 names its functions with the `h1-` prefix.

Run these commands from the repository root.

- `sh prover/h1/build.sh` certifies the books in order and exports the last
  book. The build uses the certified shared books and exporter and
  writes certificates and exports under `build/prover/h1/`.
- `sh prover/h1/acl2-run.sh -v` reads terms from standard input, in the
  format of `spec/formats.md`, and prints one value per term, evaluated in
  ACL2 with the certified books, or `no value` for a term that has none.
  It reports the evaluation CPU seconds on standard error.
- `sh prover/h1/test.sh`, once `sh compiler/build-prover.sh` has built the
  driver, after every set, and compiled it, and
  `sh compiler/build-checker.sh` has compiled the checker, runs
  `sh prover/driver/test.sh --sets H1 prover/h1/expected.tsv`: for each
  input of the table the compiled driver, with H1's tactics alone, writes
  a proof file, and the compiled checker in ACL2 Core and the JavaScript
  checker judge it. The two must give the same verdict, and the verdict
  and the number of obligations proved must be the table's. The table was
  recorded on 2026-11-24 with
  `sh prover/driver/test.sh --sets H1 --record`.

The proof entry points and session forms are specified in
`prover/h1/sig/api.md` and `prover/h1/sig/open.md`. The signatures of the
other books are under `prover/h1/sig/`. The failure kinds that guide
search are described in `prover/h1/notes/failures.md`.
