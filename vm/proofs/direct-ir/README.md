# Direct execution of primitive instructions

Run this command from the repository root.

```sh
sh vm/proofs/direct-ir/check.sh
```

On 2026-12-24 the compiled checker accepted 2,082,701 canonical
source bytes and 2,301,918 certificate bytes including startup.
The generated book is in `build/vm/direct-ir/verified`. The script
takes extra proof stems after `KJE-EQUIVALENT`. Set `KJE_CONTEXT` to
choose a different build directory.

## The observation

[`KJE-IR`](g-observe.statements) takes the module byte string TEXT,
input value X, symbol interpretation V and package records P.
`KFP-PACKAGES` reads P from TEXT with the same V as the constant
decoder. For the concrete symbol interpretation V is T.

A derivation consists of a pair of finite lists.

* L gives the keys of completed calls, with dependencies towards
  the end of the list. Each key consists of a function number and
  arguments. It supplies no return value.
* N bounds the length of a refusal path. Only its length matters.
  The instructions determine each key on the path.

[`KJE-TRIAL`](f-trial.statements) executes the decoded functions
under this schedule. Every primitive result comes from `KQA-ANSWER`.
No source program or table of primitive answers enters this operation.
The observation is T paired with an output string, NIL paired with
NIL for refusal, or NIL alone if this schedule establishes neither.
An empty string is a successful output. A nonstring return is a refusal.

`KJE-IR` chooses a schedule producing a pair if one exists. If none
exists it returns NIL. The choice is logical. `KJE-TRIAL` is the
operation with an explicit schedule and no choice.

## Equivalence proof

The comparison semantics `KJD-IR` requires a single schedule that
works for every correct extension of a given finite table of
primitive answers. The proof constructs a sufficient table from
each execution of `KJE-TRIAL`. This construction is auxiliary.
`KJE-TRIAL` never calls it.

1. [Lookup](a-lookup.structured) and [instruction](b-step.structured)
   lemmas isolate the key of one row. The key uses actual operand
   values read before any destination write. The row can consult a
   singleton primitive fact if its key succeeds. The remaining lookup
   table contains completed user calls. A correct table covering
   that fact gives exactly the same lookup and missing-key behavior.
   Numeric user keys have no primitive answer.
2. [Scan induction](c-scan.structured) concatenates these facts.
   `KJE-SCAN-SAME` equates the physical states after a whole body.
   `KJE-FIND-SAME` equates the first missing call, including a tail
   transfer. The log may include unused facts from rows that the
   program counter skipped. These do not change the state.
3. [Completed calls](d-body.structured) start from an empty table.
   `KJE-REPLAY` proves that replay in the comparison semantics
   yields the same answers with the primitive table prepended, or
   that both constructions fail. [Refusal](e-trace.structured)
   uses those answers to reexecute the path from the entry key.
   The induction follows the first missing user key from a failed
   scan into its callee. Failure at a primitive or trap
   contributes the final NIL marker.
4. [The combined trial](f-trial.structured) uses one table covering
   the facts for both computations. `KJE-TRIAL-SAME` equates their
   combined observation with the direct result. The table suffices
   for every correct extension, even on a failed schedule.
5. [Both directions](g-observe.structured) use this identity.
   `KJE-WITNESS` appends the computed facts to the table of a
   `KJD-PROOF` witness and obtains the witnessed result directly
   with the same L and N. Conversely `KJE-SOUND` turns any direct
   trial producing a pair into such a witness using its own facts.
   By `KJE-DETERMINATE`, every such trial gives the observation of
   `KJD-IR`. Hence `KJE-EQUIVALENT` identifies the two observations,
   including absence of a derivation. It has no hypotheses.

## Separation of primitive and user calls

The [key theorems](h-keys.statements) can be checked separately.

```sh
KJE_CONTEXT=build/vm/direct-ir/keys sh vm/proofs/direct-ir/check.sh vm/proofs/direct-ir/h-keys
```

`KJE-NUMERIC` proves that every entry in the completed table has
a numeric function index. In the induction, insertion of a new key
requires executing a nonempty body. The decoder only gives nonempty
bodies to numeric keys. Consequently no choice of schedule can supply
a result for a primitive. `KJE-PRIMITIVE` equates the actual lookup
for every nonnumeric head with `KQA-ANSWER`, including a refusal.
Conversely `KJE-USER` shows that building the local primitive fact for
a numeric target leaves the completed table unchanged.

## Boundary

This result concerns the functional meaning of instructions. Replaying
completed calls can share equal applications. It does not model their
execution counts. A proof for an implementation also needs to relate
the explicit call stack, allocation, collection and I/O to its machine
semantics.
