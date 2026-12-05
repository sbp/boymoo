# L1 tactics

L1 constructs certificates for theorem, termination, and constraint obligations. The books contain tactics for equation rewriting and structural induction, ordinal decrease, choice witnesses, and guarded or recursive application.

Every book uses the `BOYMOO-PROVER` package. `prover/l1/ORDER` gives the certification order after the shared books through `descent`. The signatures in `prover/l1/sig/` describe the argument and result forms. The failure kinds used in proof search are listed in `prover/l1/notes/failures.md`.

## Proving interface

`l1-api-prove` takes a statement, the earlier statements, the library and the aids, each a form in canonical text followed by a line feed, as the driver gives them (`prover/OPEN.md`). It returns `(lemmas entry)` for a certificate or `nil` when it has no certificate. The returned strings include their line terminators.

`l1-api-open` prepares a library for repeated calls. `l1-api-prove-open` returns an answer paired with the session for the next call. `l1-api-prove-all` passes one session through a list of cases and returns their answers in order.

## Build and test

Run the commands from the repository root.

```sh
sh prover/l1/build.sh
sh compiler/build-prover.sh
sh prover/l1/test.sh
```

The build uses the certified shared books under `build/prover/acl2/` and the exporter prerequisites under `build/export/`. It puts the L1 certificates in `build/prover/l1/acl2/` and the exported program in `build/prover/l1/export/`. An optional book name limits certification to that book and its predecessors.

`sh prover/l1/test.sh` runs the L1 table after the driver and
checkers are built. It checks the verdict and obligation counts for
each input on the compiled checker, reference runner and JavaScript
checker.
The table was verified on 2026-12-04 with
`sh prover/driver/test.sh --record --sets L1 prover/l1/expected.tsv`.
See `prover/README.md`, “Testing”.

To evaluate terms in ACL2 with the certified books, give them on standard input, in the format of `spec/formats.md`. The values go to standard output, `no value` for a term that has none. With `-v`, the evaluation CPU time is reported on standard error.

```sh
sh prover/l1/acl2-run.sh -v
```
