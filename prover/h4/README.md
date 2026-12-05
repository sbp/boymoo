# H4 tactics for ACL2 Core

H4 constructs proof entries for statements in an ACL2 Core library or
book. The books in `ORDER` use the shared term, proof and library
representations. `OWNERS.md` describes each book's role. The files in
`sig/` define the argument and result forms, and `notes/failures.md`
describes the failure kinds used by the search.

## Proof interface

| Call | Result |
|---|---|
| `(h4-api-prove statement earlier library aids)` | The list `(lemmas entry)` of auxiliary entry strings and the target entry string, or `nil` if H4 gives no proof. |
| `(h4-api-open library)` | A session for the supplied library. |
| `(h4-api-prove-open session statement earlier aids)` | `(cons answer session2)` with the proof answer and the resulting session. |
| `(h4-api-prove-all library cases)` | Answers for the ordered `(statement earlier aids)` triples, using one session. |

A statement is a form. The other inputs are ordered lists of forms. See `sig/api.md` for the interface and `notes/open.md` for
session preparation and reuse.

## Build and test

Run these commands from the repository root with the shared certificates,
export support and library available.

```sh
sh prover/h4/build.sh
sh compiler/build-prover.sh
sh prover/h4/test.sh
```

The build certifies the books in `ORDER` and exports the last one. Give
the build a book name to certify its prefix and export that book. H4
certificates and exports are under `build/prover/h4/acl2/` and
`build/prover/h4/export/`.

`sh prover/h4/acl2-run.sh` reads terms from standard input, in the format
of `spec/formats.md`, and writes the value of each in canonical text,
evaluated in ACL2 with the certified books, or `no value` for a term that
has none. With `-v` it reports the evaluation CPU time on standard error.

`sh prover/h4/test.sh` runs the H4 table after the driver and
checkers are built. It checks the verdict and obligation counts for
each input on the compiled checker, reference runner and JavaScript
checker.
The table was verified on 2026-12-04 with
`sh prover/driver/test.sh --record --sets H4 prover/h4/expected.tsv`.
See `prover/README.md`, “Testing”.
