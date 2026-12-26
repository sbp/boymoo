# Compiling expressions preserves function numbers

When the compiler takes a name from its current batch, the
directory invariant KXS-PLAN in `vm/lowering/schedule` identifies that function's index
as the number of bodies already emitted. During compilation of a
body, calls may introduce new names. Does the same index still
identify this function when its body is ready to emit?

The [statements](context.statements) and [proofs](context.structured)
give a positive answer for a bounded form of the compiler, at every
finite recursion depth.

## Relation to the compiler

KC-TERM and KC-ARGS call each other. Their bounded form KSC-RUN
has two extra arguments. MANY selects the body of KC-ARGS when true
and KC-TERM otherwise. FUEL is a list that bounds the depth of the
recursion. Each recursive call uses its tail. Sibling calls have
the same depth allowance. The input X holds an expression or a
list of argument expressions, as selected by MANY. The unused
tail-position argument of the list branch is NIL.

The [comparison](compare.py) reads the Light translator's Core for
both functions. It adds FUEL to lambda parameters and actuals, and
replaces each recursive call by one to KSC-RUN with the shorter
bound and the corresponding flag. It renames XS to X in the list
branch. KX-ASSOC stands for ASSOC-EQUAL and KZ-APPEND for
BINARY-APPEND. Apart from these changes it requires the parameters
and both bodies to match, including operand and offset expressions.
It checks the cutoff separately. The comparison uses a Python reader.

At the cutoff KSC-RUN returns no code and leaves the context
unchanged. This is a total function in the logic. The executable
has no such cutoff. The comparison does not prove that the recursion
in the executable terminates, or that a given bound suffices to
avoid the cutoff on an input.

## What the proof uses

C is the compiler context. Its car is the pool, and its cdr is
the function directory. D lists the names remaining in this batch,
and P lists the names already emitted, newest first. KSC-GOOD is
true when KXS-PLAN D (CDR C) P holds. It is independent of the
pool and of all instruction fields.

The proof uses the checked KC-CALL and KC-ID definitions from the
dispatch and directory books. KC-BIND, KC-VALUES, KC-LET and
KC-CONSTANT stand for arbitrary functions of their respective
arguments. Their results can affect which terms are compiled or
which instructions are emitted, but the proof works for every such
result.

* **KSC-CALL** proves that dispatch preserves KSC-GOOD. Primitive
  and missing targets leave C unchanged. The other targets invoke
  KC-ID and use its new directory, covered by KXS-REQUEST.
* **KSC-LIST** handles an empty argument list or compiles its head
  and then its tail. The context is the third result of compiling
  an expression and the fourth result of compiling an argument list.
* **KSC-EXPRESSION** covers every branch. In particular both arms
  of an IF are compiled, regardless of which arm will run. The test
  passes its context to the true arm, the true arm to the false arm,
  and the false arm supplies the resulting context.
* **KSC-PRESERVE** proves the two properties simultaneously by
  induction on FUEL. KSC-BAD-TERM and KSC-BAD-ARGS choose a failing
  input when one exists. Proving that neither chosen input fails at
  the new depth supplies induction hypotheses for *all* inputs at
  that depth, including new environments and new tables.
* **KSC-CONTEXT** gives KXS-PLAN for the resulting directory of the
  expression branch whenever it held on entry. **KSC-SLOT** concludes
  that looking up the current name in that directory gives LEN P.

The result concerns the function directory. Connecting the generated
rows to the source evaluation, preserving their order through the
loader and establishing sufficient depth for the executable are
separate obligations.

## Reproduction

Run these commands from the repository root with the Light translator
and both VMs built.

```sh
sh vm/lowering/context/check.sh
sh vm/test-checker.sh --fast --context-proofs
```

On 2026-12-24 both body comparisons passed. The native checker and the
three guest checkers accepted the certificate. The additional statements
and proof occupy 18,396 canonical bytes. With dependencies the source
occupies 121,772 bytes and the certificate occupies 125,334 bytes.
Each guest reported 64,618,408 instructions and a peak of
8,389,744 bytes.
