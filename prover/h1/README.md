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
- `sh prover/h1/test.sh` runs the H1 table after the driver and
  checkers are built. It checks the verdict and obligation counts for
  each input on the compiled checker, reference runner and JavaScript
  checker.
  The table was verified on 2026-12-04 with
  `sh prover/driver/test.sh --record --sets H1 prover/h1/expected.tsv`.
  See `prover/README.md`, “Testing”.

The proof entry points and session forms are specified in
`prover/h1/sig/api.md` and `prover/h1/sig/open.md`. The signatures of the
other books are under `prover/h1/sig/`. The failure kinds that guide
search are described in `prover/h1/notes/failures.md`.
