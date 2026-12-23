# From Core bodies to decoded execution

Run the following command at the repository root.

```sh
sh vm/proofs/source-eval/check.sh
```

On 2026-12-15 the compiled checker accepted the combined book,
including the reader and compiler. The command
reported 1,665,295 canonical bytes for statements and structured proofs
and 1,831,860 for the certificate including startup. The generated
files are in `build/vm/source-eval/verified`. The script accepts
additional book stems and an alternative directory in `KRX_CONTEXT`.

## The claim

In [p-result.statements](p-result.statements) take a source byte
string S with document witness W, compiler budgets N and D, symbol
interpretation V and a table Q of primitive answers. The premise
`KRI-GIVEN` combines the reader conditions, a successful bounded
compilation and `KCU-INPUT`. The latter checks package spelling, the
reachable source definitions and Q. In particular Q is a proper list
whose keys exclude numeric functions and reserved instructions.

Start the task `(KUE-CALL 0 (CONS X NIL))` on a single input X.
`KRI-ENTRY` identifies function zero with the resolved entry of the
document. Each of the following implications holds at every finite
evaluation depth H. The depth is represented by a list.

* If `KRX-EVAL` produces a pair, `KRX-EXECUTE` proves that `KHM-RUN`
  on the compiler output returns that pair. The cdr is the value,
  which can itself be NIL. The key order comes from `KRX-KEYS`.
* If `KRX-PATH` produces a nonempty failure path, `KRX-REFUSE` proves
  that `KHF-EXPLAIN` on those bytes produces its labels. The completed
  calls come from `KRX-DONE`. The physical replay uses the length of
  the failure path as a bound. It recovers the failed call arguments
  from the registers. A terminal trap or a primitive refusal has the
  marker NIL. See `KHF-SOURCE` in `vm/proofs/refusal`.

Exhausting H need not prove a refusal. Both operations on the module
derive user answers by scanning decoded instructions with signed
operands and absolute addresses. A list of keys sets the order of
this computation. No key carries a result.

## Why the source evaluation suffices

`KRX-PROGRAM` reads each reachable definition from the Core world
with `KFI-DEF`, including the unary wrapper for a primitive or missing
entry. It uses the final list of names and name map established by the
scheduler. `KRX-PLAN` follows attachments and distinguishes primitives,
defined functions and unresolved targets. It keeps quoted values in
the expressions, formal names in the lexical environments and an
explicit tag on each call. It reads no pool offsets, intermediate
compilation contexts, frame layouts or rows.

`KRX-RESOLUTION` proves that replacing constant indices by their final
values in the linked term produces the resolved source term. This is
an induction over source terms, argument lists and binding expansions.
The completed name map gives the same target as each local lookup.
`KRX-DIRECTORY-WORLD` lifts the result to all lookups, including misses,
and uses `KCS-ENTRY` to match bindings of actuals to formal names.
`KRX-COMPILER` derives the world relation from `KRI-GIVEN`.

The [source evaluator](a-source.statements) shares the task constructors
and conditional evaluation order of `KUE-EVAL` in `vm/proofs/compose`.
The two projections of a task keep separate environments. The source
projection binds names directly. The linked projection adds constant
indices. Freshness excludes numeric bound names, so the two lookups
agree. `KRX-CORRECT` and `KRX-FAILURE` follow calls recursively through
the world relation. `KRX-ORDER` and `KRX-PREFIX` prove agreement of the
orders of completed calls, counting a repeated key only once. The
result then follows from `KRI-EXECUTE` and `KRI-REFUSE`.

## Semantic boundary

This evaluator uses the compiler's Core expansion functions for
bindings, multiple values and the last argument of an MBE return-last.
The Core running rule in `spec/language.md`, section 4, skips the
executable half. The source evaluator
expands atom and not using the strict primitive operations. The
reader proofs in `vm/proofs/reader` include local results about
multiple values and fresh names. A derivation from an independent
semantics of every Core surface form remains open. This theorem uses a primitive table and symbol interpretation.
The composition in `vm/proofs/README.md` gives the statement
with direct primitive evaluation and ACL2 symbols. Neither statement
addresses divergent evaluations, runtime limits, collection or
instruction counts.
