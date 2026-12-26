# Computing user answers from the emitted rows

Run the following command at the repository root.

```sh
sh vm/proofs/bodies/check.sh
```

On 2026-12-24 the compiled checker accepted the four books
against an empty library. The source occupied 38,543 canonical
bytes, or 456,905 with dependencies. The certificate occupied
403,381 canonical bytes. The [merger](merge.py) checks for exact
agreement on every shared event before joining the dependencies.

To include the reader, literal tables, binding expansion and
scheduler in the same logical context, run

```sh
sh vm/proofs/bodies/context.sh
```

On 2026-12-24 the compiled checker accepted 1,121,402 canonical
source bytes and 1,108,486 certificate bytes including startup.
Additional arguments name book stems to check in this context.

## The entry contract

A source definition uses an operand map in which the position of
an argument or constant is represented by a list of the corresponding
length. [KHA-ADDRESS](a-entry.statements) converts a register
position to its length and a constant position to minus one
minus its length. `KHA-POOL P S` relates the ascending constant
vector P and the signed physical store S. It requires the same
values at constant positions and initially empty registers.

`KHA-LOAD` places arguments in consecutive registers from zero.
`KHA-READ` proves that every converted operand reads the source
value, including an argument beyond the end of the actual list.
`KHA-ENV` lifts this to the whole lexical environment.
`KHA-SAFE` converts the source protection bound to the numeric
frontier needed by the instruction proof.

## Two views of a directory

A [compilation record](b-world.statements) contains a depth bound,
a raw term, the compiler's lexical environment, the definitions
and links, the incoming compiler context, the list representing
the entry frontier and the operand map. A directory A associates
function numbers with records. `KHB-ALL` checks numeric keys,
protected entry operands and the resolution conditions in
`KLV-FIT` for every record.

* `KHB-SOURCE A` associates each number with the resolved expression
  from `KLN-PLAN` and its source entry information.
* `KHB-EMIT A` associates each number with the second multiple
  value of the bounded Light compiler equations `KSC-RUN`.
  Each body starts at address zero in tail position.

`KHB-BODY` applies `KLV-RETURN` to the compiled rows of any
defined function, on any actual arguments. It identifies the
answer with `KUE-CHECK` of the resolved body. The argument and
literal values in this equation follow from `KHA-ENV`.

## Closing the call table

A key is a function number paired with its actual arguments.
[KHC-BUILD](c-evaluate.statements) takes a list of keys, an
association of numbers to rows, the physical constant store and
the primitive table Q. It runs the dependencies first. For each
key it loads the arguments into a fresh frame, scans the rows and
adds an answer only on an explicit successful return. A call
instruction consults the table built so far. The procedure does
not receive source expressions or a list of user answers.

`KHC-DOMAIN` proves the intermediate tables have no entries for
traps or control instructions. `KHC-AGREE` proves that whenever
the source table construction succeeds on a list, physical
execution on the same list produces exactly that table.
Coverage of every executed request follows from `KUD-FIRST`
and `KUD-COVER`. Duplicate evaluations reuse a completed key.

[KHD-EXECUTE](d-program.statements) begins with a successful
recursive `KUE-EVAL` of the entry call. The depth parameter D
bounds that source evaluation independently of the compilation
bounds in the records. The theorem obtains the list from
`KUE-KEYS`, then proves that `KHD-OBTAIN` on the emitted
rows returns the same answer, including a successful NIL.
Q is a proper list of primitive facts with no user definitions
or reserved opcodes. The statement assumes no termination order
for the functions. The key order comes from the successful
evaluation, so recursion and mutual recursion are covered.

This is a proof by finite evaluation. The list supplies a
dependency order for the execution proof. An implementation
need not store such a list. The theorem on its own does not
relate the directory to the serialized module, derive the
primitive facts from machine code, or certify resource counters.
