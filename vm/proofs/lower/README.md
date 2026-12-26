# From the Light compiler to physical IR

Run these commands at the repository root.

```sh
sh vm/proofs/lower/check.sh
sh vm/proofs/lower/check.sh --constants
```

On 2026-12-24 both commands returned `check: accepted`. The first
checked the complete book against an empty library. It measured
70,247 canonical bytes in this directory's nine statement and proof
pairs and 235,169 with dependencies. Its certificate occupied
188,730 canonical bytes. The second checked the same conclusions
with the concrete pool implementation in `vm/proofs/constants`
and startup audit. It measured 474,169 source bytes including
dependencies and 468,006 certificate bytes including startup.

## What is compared

The two commands first run `python3 -B vm/lowering/context/compare.py`.
This translates the Light compiler to Core with Boymoo and compares
the two branches of `KSC-RUN` to `KC-TERM` and `KC-ARGS`. The
comparison accounts for an additional depth argument D, the mode
flag M for the two branches, the corresponding changes to lambda
parameters, and the names of the append and association functions.
Depth is a list. Each recursive descent removes one cell. The
correspondence theorem requires a cell for every descent, so the
cutoff never supplies an operand or instruction. A finite compilation
can use any bound at least as large as its maximum nesting depth,
including the recursive calls on expanded syntax.

The comparison is a syntactic check. The checked logical theorem
uses the resulting bounded equations. In the empty-library version
`KC-CONSTANT` and `KC-LET` may be any functions of their arguments.
The second command uses the Light definition of `KC-CONSTANT`, its
dependencies and startup `ASSOC-EQUAL`. It also loads the constant
correctness results. `KC-LET` still appears as a shared parameter.

## Resolving an expression

[KLN-PLAN](f-source.statements) takes source syntax, the definitions
and attachment links, and the incoming pool and function directory.
It has no register, address or tail arguments. It returns a
normalized expression together with its new context.

1. Variables retain their names. A quote inserts its datum in the
   pool and names it by the signed operand −1 minus the index.
2. Tests visit the condition, then the true arm, then the false arm
   when resolving literals and functions. The runtime still selects
   only one arm. A lambda visits its actuals before its body.
3. An MBE return-last selects its last argument, skipping the
   executable half as required by `spec/language.md`, section 4. MV uses
   `KC-VALUES`. LET and MV-LET use `KC-LET`.
4. [Dispatch](e-resolve.statements) uses the attached target.
   A primitive receives its mnemonic, a user definition its
   `KC-ID` number, and an unresolved target NIL. [ATOM and NOT](d-macro.statements)
   expand to CONSP and EQUAL applications with a NIL operand.

[KLV-FIT](h-input.statements) checks the depth, lexical references,
literal keys and dispatch conditions. At a variable the signed
operand map N must yield the operand in the compiler's lexical
environment E. The map can include extra bindings for literals.
Each literal key must read itself as an operand. The two predicate
macros require one argument and operand −1 for NIL. An ordinary
primitive has a legal mnemonic. A function index is numeric and
disjoint from the syntax tags. In a lambda both environments bind
the same actual operands. The checks use allocation to track
aliases. They never compare the compiler's output against any
proposed instruction list.

## Checked results

* [KLV-EQUATION](g-step.structured) unfolds one step of the actual
  bounded recursion. It factors the multiple values and the
  computation of both arm addresses into named operations.
* [KLV-CORRESPOND](h-input.structured) proves by depth induction
  that running the compiler gives exactly the normalized expression
  compiled by `KLG-GEN`, paired with its final context.
  This includes the result operand or argument vector, the entire
  ordered list of instruction rows, and the next free register in
  argument mode. The [address](b-address.structured) and
  [scope](a-pack.structured) lemmas compare the actual append and
  arithmetic expressions of the compiler.
* [KLV-EXECUTE](i-execute.statements) uses the
  physical instruction theorem in `vm/proofs/ir` to prove the
  execution contract on those multiple values. The name map must
  be safe at the initial frontier, and the operation table must
  exclude answers for traps and control mnemonics. The result
  includes preservation below the frontier for a successful
  non-tail evaluation.
* `KLV-RETURN` executes the actual second multiple value of
  `KSC-RUN` from the starting address in tail position. The stopped
  answer is exactly `KUE-CHECK` of the resolved source expression.
  `KLV-CONTEXT` identifies the updated pool and directory with the
  second component of `KLN-PLAN`.

These are expression results. The table still supplies answers for
functions and primitives. Whole-program use also needs source
decoding, the invariants on entry bindings and literal values,
stability and coverage of the directory, and a connection between
the row lists and the serialized module.
