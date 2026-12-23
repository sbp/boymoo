# A fixed finite execution of the serialized module

From the repository root, check direct evaluation and the IR observation
with a common package interpretation. The second command also takes the
packages on the IR side from the module itself.

```sh
sh vm/proofs/derivations/check.sh
sh vm/proofs/derivations/decoded.sh
```

Both commands returned `check: accepted` on 2026-12-15. The second
reported 2,049,413 bytes of combined proof source and 2,250,762 bytes
of certificates including the startup proofs.

The generated books are in `build/vm/derivations/verified` and
`build/vm/derivations/decoded`. Each command accepts additional
proof stems. Set `KJD_CONTEXT` to an alternative directory for a
separate check.

## The finite witness

The target observation `KJD-IR` takes four arguments. They are the
module byte string, input, symbol interpretation and package table.
It quantifies over finite derivations of the instruction semantics.
The following data certify an observation A.

* L is a finite order of keys of completed calls. Each key supplies
  a function number and arguments. Only the execution of the decoded
  rows supplies the value.
* N bounds the number of failed frames to follow. The replay uses
  only the length of N and reads each failed key from the physical
  execution.
* Q is a finite list of correct primitive facts. `KQA-GRAPH` checks
  every fact by applying the direct operation.

`KJD-TRIAL` runs the completed calls and checks the refusal path using
the same L and N. The observations are those of
`KJO-STATUS`. In particular, delivery of an
empty string differs from refusal, and a nonstring return is a refusal.

A missing primitive fact alone cannot justify refusal. For
`KJD-PROOF`, A must indicate termination and the same L and N must
produce A for **every** correct primitive table containing the keys of
Q. The order and failure bound are fixed before this quantification.
This rules out merely finding a longer and longer failing prefix as
more primitive answers become available.

## Determinacy

`KJD-TRIAL-RESULT` connects a successful trial to the observation with
its particular primitive table. It uses uniqueness of return values
and disjointness of returns from refusal traces.
`KJD-STABLE` then identifies A with the observation of
`KJO-IR`, which permits the choice of order
to depend on the table. Consequently all finite witnesses give the
same A. `KJD-DETERMINATE` proves that selecting any witness by logical
choice gives A. In the absence of a witness, `KJD-IR` returns NIL.

## Constructing the execution

The [schedule induction](a-schedule.statements) uses direct primitive
evaluation. `KJD-ORDER` proves that the list of completed calls for a
successful evaluation remains the same under every correct extension
of the source primitive facts. `KJD-PREFIX` proves this for the calls
completed before failure. The induction keeps the accumulator of
completed calls. The second child of a split receives the keys of the
first child only if that child returned.

[`KJD-COMPILER`](d-direct.statements) supplies L from `KJD-PLAN`,
N from `KQA-PATH`, and Q from `KQA-ANSWERS`. It applies the execution
and refusal theorems to the same schedule for every admissible
extension. `KJD-GENERAL` eliminates this witness. It assumes
`KUT-GIVEN` with the empty primitive table and a terminating direct
source observation at depth H. Its conclusion uses the same package
records on both sides. `KJD-DIRECT` specializes to the source records.

[`KJD-DECODED`](e-decoded.statements) uses `KQB-RESULT` for the
package records recovered from `KC-MAIN`'s bytes. It compares with
direct evaluation using the original source records. No order, depth
or primitive table is an argument to the target observation.

The result gives a functional semantics of the emitted instructions
using finite derivations. In particular, logical choice does not
specify a runtime algorithm. An implementation with an explicit stack
and allocation identities still needs refinement proofs for the stack
transitions, garbage collection and the exact resource counters.
