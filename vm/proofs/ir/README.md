# Physical operands and instruction rows

Run the following checks from the repository root. Both produced
`check: accepted` on 2026-12-15. The first checks the complete
collection against an empty library. The second extracts and checks
only the dependencies of the expression theorem.

```sh
sh vm/proofs/ir/check.sh
python3 -B vm/lowering/image/audit.py build/vm/ir/ir KLG-CORRECT
```

## Expression theorem

`KLG-CORRECT` in [i-tree](i-tree.statements) relates two functions.
`KUE-CHECK` follows a normalized source tree in environment
`KLR-ENV N B`. It returns NIL for the first missing application
answer and T paired with the direct result otherwise. `KLC-RUN`
executes the rows of `KLG-GEN` starting at any numeric address
in the function, with initial store B. The theorem covers individual
expressions, argument lists and returns.

The normalization uses name keys at leaves, a distinguished IF
form, a lambda applied to actuals and applications headed by numeric
function indices or primitive mnemonics. Missing functions have
head NIL. Table O pairs an application key with its answer. A key
contains the head and the simultaneous argument values. This
interface includes answers equal to NIL. `KLG-TABLE` excludes
facts for missing functions and reserved control instructions.
The theorem summarizes calls using O. Establishing O from source
evaluation is a separate obligation.

## How the proof works

* [The store](a-slots.statements) uses signed operands. Nonnegative
  keys denote registers and negative keys denote pool entries.
  Operand −1 always reads NIL. A safe name map N places all its
  operands below the nonnegative frontier H. A fragment preserves
  the prefix when every numeric index below H reads the same value
  on exit. This includes the whole constant pool.
* [The row semantics](b-rows.statements) visits physical addresses
  in ascending order and executes a row only when the program
  counter selects it. `KLI-JOIN` relates scanning concatenated
  fragments to scanning them separately. `KLI-SKIP` covers a
  forward transfer over an entire fragment. A halted state is
  unchanged by every subsequent visit.
* [Sequential composition](c-compose.statements) permits the
  second fragment to start at a wider frontier. Successful value
  fragments finish at their end addresses with the specified
  result operands. Successful tail fragments return the value.
  Both stop on refusal.
* [Allocation](d-code.statements) computes operands, rows and
  the first free register after an argument vector. `KLG-SLOTS`
  proves every value result lies at or below H and every argument
  lies strictly below the final frontier. An argument in register
  H advances that frontier by one. Lower operands cost no temporary.
* [Individual operations](e-effect.statements) cover references,
  moves, ordinary calls, tail calls, primitive instructions, returns
  and traps. [Scope exit](f-scope.statements) restores H and moves
  a result down only when needed. [Argument composition](g-pair.statements)
  protects a head operand across all remaining arguments.
* [Branches](h-branch.statements) use absolute addresses.
  The selected arm either stops or leaves its value at H.
  A non-tail true arm jumps to the end of the false arm.
  A tail arm needs neither a move nor a jump. The proof covers
  arms of length zero.
* [The induction](i-tree.structured) passes the actual output
  store to the next child and the same test output to both arms.
  It uses preservation to identify values of free variables and
  the binding lemma to identify values of formal parameters.
  If a child refuses, execution of its continuation is immaterial.

The semantics here covers values and refusal. It assigns no
instruction count or allocation charge. Malformed machine programs
and implementation limits lie outside the theorem.
