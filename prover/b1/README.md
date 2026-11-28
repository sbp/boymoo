# B1 tactic books

B1 constructs termination, theorem, and witness certificates for ACL2
statements. Its recipes cover arithmetic, recursive data structures,
list and set operations, and constrained functions. A formula can also
be proved by search over the facts in its context.

The books use the `BOYMOO-PROVER` package. B1 functions and constants
use the `b1-` prefix. `ORDER` lists the books in dependency order.
The shared books supply the reader, proof steps, library, termination
obligations, and descent reasoning. `sig/` describes the B1 data and
calls, and `notes/failures.md` lists the failure kinds used in search.

## Proving interface

| Call | Result |
|---|---|
| `(b1-api-prove statement earlier library aids)` | The certificate for one obligation, or `nil`. |
| `(b1-api-open library)` | A session with the library prepared for proving. |
| `(b1-api-prove-open session statement earlier aids)` | A pair of the answer and the session to use for the next call. |
| `(b1-api-prove-all library cases)` | The answers in case order, using one session. |

A statement is a form in canonical text followed by a line feed, as the
driver gives it (`prover/OPEN.md`). The other inputs to `b1-api-prove` are
ordered lists of such forms. Each case for `b1-api-prove-all` is
`(statement earlier aids)`. A certificate has the form `(lemmas entry)`.
Its lemma strings are in dependency order and its entry string discharges
the obligation. Private auxiliary names include a SipHash-2-4 digest of
the canonical auxiliary text.

## Building and running

Run these commands from the repository root.

```sh
sh prover/b1/build.sh
sh compiler/build-prover.sh
sh compiler/build-checker.sh
sh prover/b1/test.sh
```

The build uses the certified shared books and exporter and writes B1
certificates and exports under `build/prover/b1/`.
`sh prover/b1/acl2-run.sh` reads terms from standard input, in the format
of `spec/formats.md`, and writes the value of each, evaluated in ACL2 with
the certified books, or `no value` for a term that has none. The `-v`
option reports the evaluation CPU time on standard error.

The test needs the compiled driver and checker:
`sh compiler/build-prover.sh` builds the driver, once every set is built,
and compiles it, and `sh compiler/build-checker.sh` compiles the checker.
It runs `sh prover/driver/test.sh --sets B1 prover/b1/expected.tsv`: for
each input of `prover/b1/expected.tsv` the compiled driver, with B1's
tactics alone, writes a proof file, and the compiled checker in ACL2 Core
and the JavaScript checker judge it. The two must give the same verdict,
and the verdict and the number of obligations proved must be the table's.
The table was recorded on 2026-11-24 with
`sh prover/driver/test.sh --sets B1 --record`.
