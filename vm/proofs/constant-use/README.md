# Loading constants at a call

From the repository root, run the two commands below. On 2026-12-15
both checks returned `check: accepted`. The first checks the expression results through `KCP-FIT`. The second also loads
the function scheduler, the reader and the body simulation. Both use
the compiled Boymoo checker with the startup audit. The scripts report
canonical sizes with dependencies. Their tools are listed in
`vm/DETAILS.md`.

```sh
sh vm/proofs/constant-use/check.sh
sh vm/proofs/constant-use/bodies.sh
```

## From a quote to its operand

A compiler context `C` pairs a constant pool with a function directory.
`V` interprets decoded package and name strings as symbols. A list
provides the mapping explicitly. T selects direct interning in the
ACL2 world of the document. For a final
compiler pool `P`, write `S` for `(KCV-POOL P V)`, the list of decoded
records, newest first. The constant compiler in `vm/proofs/constants`
proves that each visit to a quoted datum produces a negative operand
pointing to the datum's value.

* [KCP-PLAN](plan.statements) proves growth of the pool across the
  entire expression. The output of `KLN-PLAN` has a valid pool whose
  history ends in the original history. `KCP-INPUT` requires enough
  depth for the expression and lexical admissibility for each quote.
  Its recursion visits the actual arguments before the body of a lambda
  and visits both branches of a conditional, as the compiler does.
  `KCP-RUN` transfers this property to the compiler result using
  `KLV-CONTEXT`.
* [KCP-KEYS](keys.statements) pairs each negative operand in the pool
  with itself. `KCP-NAMES` appends this map to the lexical bindings.
  [KCP-ENV](bindings.statements) allows any prefix with nonnumeric
  keys, including NIL keys for variables introduced by the compiler.
  `KCP-BIND` preserves it when formals have nonnumeric names.
* [KCP-STORED](lookup.statements) lifts the value of the quote at
  context `C` to any later pool extending the output of this quote.
  `KCP-LITERAL` proves that its normalized operand maps to itself.
  `KCP-VALUE` allows any initial register values at nonnegative
  addresses ahead of the physical store `(KCV-STORE P V)`.
  `KCP-LOOKUP` obtains the same value by lookup in the source
  environment `KLR-ENV` for a safe operand map.
* [KCP-FIT](fit.statements) derives `KLV-FIT` without testing the
  computed literal operands. It threads the pool and uses the order
  of the visits to show that each literal is available in the final
  store. The remaining `KCP-LEGAL` checks concern lexical references,
  nonnumeric formal names, compiler depth and legal calls, including
  the two predicate macros.

## From the history to the function body

The function simulation represents a position by a list whose length
is the position. [KCP-VALUES](vector.statements) builds the vector
of constant values in ascending index order. `KCP-GET` proves that
reading a unary position gives `KP-GET` at its length, for all lists
including positions past the end. `KCP-VECTOR` establishes
`(KHA-POOL (KCP-VALUES S) (KCV-STORE P V))` from `KCV-GOOD P V`.
Every register reads NIL before arguments are loaded.

[KCP-ENTRY](entry.statements) constructs a unary operand map from
the source formals and `S`. It enumerates registers in argument order,
then adds the constant keys. `KCP-ENTRY-MAP` proves an exact equality
of maps. Applying `KHA-MAP` gives `KCP-NAMES` on the compiler's
`KC-FORMALS` starting at zero. `KCP-PROTECTED` proves the operand
bounds without any hypothesis on the formals or the pool.

[KCP-ALL](body.statements) derives `KHB-ALL` for a directory with
numeric function indices and records meeting `KCP-BODY`. Each
record must use these entry maps with its source formals. Its incoming
pool must be valid, the compiled expression must meet `KCP-INPUT`
and `KCP-LEGAL`, and its final history must be a suffix of `S`.

## From all functions to the image

[KCP-LOWER](steps.statements) uses the local history at the end of one
expression to prove that the pool returned by the expression compiler
matches the plan. At each step, `KCP-DEF` checks nonnumeric formals,
depth, quote syntax and `KCP-LEGAL` using the local and final histories.
`KCP-MOVE` proves that every successful scheduler step preserves validity
and extends the preceding history. Steps with an empty list of functions
preserve the pool even when they start a new batch.

[KCP-FINAL](schedule.statements) derives `KCV-GOOD` of the pool in a
successful scheduler result from those checks, starting at the compiler's
literal pool of NIL and T. `KCP-SCAN` proves the directory invariant by
induction over the scheduler. At each step the remaining iterations
extend the local history into the history at exit. `KCP-COMPLETE`
uses this and the extension for packages proved in
`vm/proofs/functions/packages.statements`. Under lexical validity
of the packages, it establishes `KCP-DIRECTORY` with the final image pool.

The theorem requires that the schedule list `N` carry the generated
maps. Given any bound, `KCP-MAPS` constructs such a list.
`KCP-SCHEDULE`, `KCP-SCHEDULE-CHECKS` and `KCP-SCHEDULE-MAPS` prove
that this preserves the compiler result and the checks, and that
the construction is idempotent. These results concern values and
control flow. They do not count allocations or time.

## Deriving the operand checks from source bindings

[KCS-ENTRY](arguments.statements) identifies the source environment
at a call as the formal bindings in front of the constant store.
`KCS-BIND` consumes one value per formal. Missing values read NIL,
and extra values introduce no further bindings. The equality holds
for arbitrary lists of arguments and arbitrary pools.

For each body, [KCS-SCOPE](scope.statements) checks
[KCS-VARS](variables.statements), including depth, nonnumeric
variable occurrences and lexical quote syntax, and `KCS-NAMES`.
The latter checks scope, formal names and dispatch during resolution.
The environment is represented by a list of names, innermost first.

* [KCS-REF](aligned.statements) proves that a visible name in the
  list has the same operand in both compiler environments. It uses
  their common prefix, including any shadowing bindings.
* [KCS-EXTEND](arity.statements) proves that planning and register
  assignment consume exactly the same number of formals when entering
  a lambda. Every actual yields one operand.
* [KCS-NIL](dispatch.statements) proves that the two predicate
  macros can always reference operand −1. [KCS-LEGAL](legal.statements)
  then derives `KCP-LEGAL` by induction over the expression.
* [KCS-CHECKED](checks.statements) derives `KCP-CHECKS` from
  `KCS-CHECKS`, with no input register assignment, program counter
  or final pool in the premise. `KCS-COMPLETE` yields the source
  scope conditions for every record in the directory.


## Conditions on the source

Run `sh vm/proofs/reader/scope.sh` from the repository root
to include these results and the reader theorems that use them.

[KCU-CHECKS](definitions.statements) derives `KCS-CHECKS` from a
successful schedule and [KCU-DEFS](source.statements). Its list of
names comes from the scheduler result. For those names the predicate
examines the source definitions and attachment links. It requires
well-scoped references, nonnumeric names, lexical conditions on
quoted data, the depth bound and [arity checks](operators.statements).
It needs no assignment of numbers to functions or variables.

[KCU-PRIMS](oracle.statements) derives the primitive table condition
for every generated directory. `KCU-ORACLE` checks for a proper list
of answers with nonnumeric primitive keys admitted by `KLG-OP`.
This establishes separation from user functions. It leaves the
meaning of the primitive answers as a parameter.

[KCU-READER](reader.statements) derives `KRI-CHECKS` for any symbol
map from `KRH-VALID`, `KRD-MAIN` and `KCU-INPUT`. The latter combines
`KCU-DEFS`, lexical validity of the package records and `KCU-ORACLE`.

The [reader result](reader.statements) feeds into the direct primitive
proofs in `vm/proofs/answers`. There the graph of primitive answers
is computed by the source evaluator. Its admissibility follows from
`KQA-FACTS` and `KQA-ORACLE`.
