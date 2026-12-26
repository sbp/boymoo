# Calls, returns and protected registers

Run the following commands from the repository root. On 2026-12-24
the compiled checker gave `check: accepted`. The stack model and proofs
measured 23,019 canonical bytes. The predicate instruction model and
proofs added 1,917 bytes. The check first includes the predicate book
from `vm/lowering` and the expression, register and placement books
from `vm/proofs`.

```sh
sh vm/transfers/check.sh
python3 -B vm/tools/size.py vm/transfers/stack.statements vm/transfers/stack.structured
python3 -B vm/tools/size.py vm/transfers/predicate.statements vm/transfers/predicate.structured
```

[Statements](stack.statements) give the model and theorems.
[Structured proofs](stack.structured) supply the proofs and termination
arguments. The compiler proof plan in `vm/proofs/README.md` describes
the source language and full simulation goal.

## A call site

Take a module in which register 2 holds an argument and the call is
`call 2 5 2 0 2 -1`. The first and third arguments must read the same
old value of register 2. The destination must keep that value in the
suspended caller until return. A call to function 5 with six registers
puts those four argument values in registers 0 through 3 and NIL in 4
and 5. On return it writes just register 2 of the resumed caller and
continues at the instruction after the call.

The model represents an index by a list of that length, as in
`KS-GET` and `KS-SET`. A decoded operand pairs a tag with an index.
A NIL tag selects a register and T selects a constant. For example,
the operand for `-1` has the T tag and an empty index. A frame's
components are the return destination, the register list, the function
and the program counter. The active frame comes first. The call record
contains the function, a list with one cell per spare slot, and the
source operands. The mathematical stack has no limit.

`KT-ACTUALS` and `KT-SPARES` split the new register vector at the
argument count. Both hold for arbitrary source lists, including
permutations, repeated operands and any overlap with the destination.
`KT-CALL-RETURN` identifies the resumed frame and its unmodified suffix
of older frames. `KT-RETURN-DESTINATION` and `KT-RETURN-PREFIX` give the
returned value and preservation of the live prefix, respectively.

## Tail calls

`KT-SAME-ENTRY` equates the function, PC and registers installed by a
call and a tail transfer. The latter inherits the old return destination.
A link specifies arbitrary local state after computation in a frame
and a tail transfer from that state. It may change every local slot.
The destination and older frames are protected. By induction on a list
of such links, `KT-ROUTE-RETURN` proves that returning a value after
those transfers has the same effect on the continuation as returning it
immediately. A terminal pair denotes the value pending the output check.

`KT-TAIL-CORRECT` therefore justifies replacing a call followed by a
return of its destination with a tail transfer, for a callee returning
the same value. This is a result about values and resumed computation.
Each module has its own resource trace. In particular a tail transfer
avoids one retained frame and a subsequent return instruction.

## From compiler operands to the stack

The placement model uses temporary addresses and names for protected
operands. `KT-RESOLVE` turns these into register or constant operands
using a location table. `KT-ENV` reads that table in the current
registers and pool to give the value environment for expression
evaluation. Both lookups give NIL for missing names, which should be
absent from well-scoped compiled expressions.

For first available register H, `KT-PROTECTED` requires each named
local index to be strictly below H. `KT-SLOTS-ALLOWED` puts all resolved
actuals below the frontier after argument evaluation or in the constant
pool. `KT-SAFE-ASSEMBLY` proves that every emitted destination leaves
the named locations protected, by induction following expression
lowering. Hence the value environment is invariant throughout execution
(`KT-ENGINE-ENV` and `KT-AFTER-ENV`). These are also the properties
required when a lambda binds operands to names.

`KT-EXEC-CORRECT` relates one instruction to the following sequence.

1. Resolve its operands and push the callee frame.
2. Read the length of the argument prefix from the decoded call's
   operand list. Use the function and that prefix in the callee frame
   to look up a value in the operation table O.
3. Allow the intervening links and final callee state, then return that
   value through the installed continuation.

`KT-EACH-CORRECT` iterates this relation over safe instruction lists.
`KT-COMPILE-CORRECT` composes it with `KS-ASSEMBLE-CORRECT`. For
every strict expression or argument list, with protected bindings, the
live registers after the sequence of calls agree with direct evaluation.
The padding, links and final local states of the calls are arbitrary.

The operation table isolates the obligation for a function body. The
call certificate in `vm/lowering/calls.statements` checks claimed results
against earlier justified calls for strict bodies. A complete proof
must supply the required certificates and a separate argument for
refusals. It must also connect the decoded
instruction records to the text emitted by the compiler. These lemmas
concern value semantics. Their hypotheses do not assert that a particular
host can allocate every required frame or heap object.

## Primitive instruction sequences

The [predicate book](predicate.statements) uses the Core body of
`KC-PRIMITIVE` from the Light compiler. Let H be a register index
represented by the length of a list. A register operand pairs NIL
with its index. A pool operand pairs T with its index. The compiler's
literal −1 for NIL can be used directly, since `KT-READ` reads an
atomic operand as NIL.

Three theorems use this operand convention. Each describes the live
prefix after executing the generated rows. Register H has the indicated
result and every register below H keeps its incoming value.

* `KE-EQUAL` covers the binary equality instruction.
* `KE-NOT` covers the unary test against NIL.
* `KE-ATOM` covers a test for a cons followed by a test of the
  first result against NIL. The two instructions use the same
  destination. `KS-GET-SET` ensures the second reads the newly
  computed truth value. `KE-KEEP` shows that writing the destination
  twice preserves the live prefix.

These are the two operations implemented by `KE-OP`, namely `consp`
and `equal`. Theorems in the predicate book relate them to other
source names such as ENDP and NULL. These results start with the
selected operation name and tagged operands. Correct routing of
qualified source names and conversion to signed wire indices remain
separate obligations.

## Whole expressions on the stack

The [numeric book](numeric.statements) relates the frame operations
to the absolute address interpreter and the compilation of expression
trees in `vm/reference/absolute`.
It uses one resolved instruction list for the entire expression.
The context W holds the destination inherited from the active frame,
its function and all older frames. The live registers and current
instruction counter complete this stack. The operand map N
associates source names with locations. The hypothesis
`KT-PROTECTED H N` permits references to the constant pool and to
registers below the first temporary H.

Each application in this list has a destination, a target and
resolved operands. `KTS-STEP` enters a frame through `KT-CALL`, reads
the function and actual arguments from this frame, gets their
result from the operation table and uses `KT-RETURN`. The caller's
destination stays intact until that return. The extra argument A
of the execution relation can specify a different number of spare
registers, sequence of tail transfers and final local state at every
such step. Given the result, these choices have no effect on the
resumed stack.

* `KTS-ACTUALS` equates the parameter block with the reference
  reader's evaluation of the numeric operands. `KTS-ONE` equates
  the resulting stack with the numeric update and next counter,
  retaining the older frames and return destination.
* `KTS-NUMERIC` relates the entire stack execution to the numeric
  interpreter. The stack side advances along the resolved stream.
  The numeric side builds the numbered rows and uses the reference
  machine's jump rule. A candidate sequence F of executed addresses
  must end exactly with the code. `KTS-TRACE` says which F succeeds.
  The sequence covers the outer expression only. Each application
  occupies one position and the final return is outside F.
* `KTS-WHOLE` uses that relation for an expression compiled by
  `KDF-GEN`. It includes the moves needed to leave nested scopes.
  Calls, conditionals and lambdas can occur at arbitrary depth,
  including inside tests, arguments and branches. The returned
  value equals `KDF-DIRECT` in the initial environment. The registers
  below H are unchanged at the return.
* `KTS-APPLY` starts with the caller's stack. Both forms of entry
  load the arguments and clear the spares. For an ordinary call the
  proof gives the entire resumed caller with a single write to the
  destination and one counter increment. For a tail transfer the
  value goes straight to the inherited continuation.
* `KTS-TAIL` equates execution of the compiled body through a normal
  call followed by a forwarding return with execution through a tail
  transfer. The two sides can use independent sequences of spare
  slots and tail links for the inner applications.

The proof fixes the result table and name map. It does not derive
the table from recursive function bodies, prove translation of an
arbitrary Core term to this list or justify the serialized loader.
The application positions describe functional behavior only. The
time and space of a guest call also include its body and any
suspended caller.

On 2026-12-24 the following command checked the
[structured proof](numeric.structured) from the repository root.
It reported 13,966 additional source bytes, 231,589 including all
dependencies and a certificate of 222,207 canonical bytes.

```sh
sh vm/transfers/check.sh --numeric
```

To measure the application and tail-transfer proofs alone with all
their dependencies, run the following command after the numeric
check. On 2026-12-24 the checker accepted the selected book with
an empty library, at 116,181 source bytes and 108,129 certificate
bytes.

```sh
python3 -B vm/lowering/image/audit.py build/vm/transfers/numeric KTS-APPLY KTS-TAIL
```

## Block charges throughout an invocation

The [price book](price.statements) computes the block marks of the
same expression with `KAZ-PLAN`. It starts in the registers loaded
from the caller. A prefix can end at any point in the executed
stream, including inside the block whose charge has been paid.

* `KTR-CUT` transfers one executed position per cell of a list Z
  into a reverse prefix and records the next position. A cut past
  the last position selects the entire stream.
* `KTR-PREFIX` proves that at every such cut the sum of the charges
  already paid equals the number of executed positions plus the
  unexecuted suffix of the current block. The [induction](price.structured)
  moves the boundary one position at a time, keeping both a legal
  prefix and a legal remainder. It derives the hypotheses of
  `KAY-PREFIX` from the generated marks.
* `KTR-PRICE` joins the total block charge to `KTS-APPLY`.
  Given protected operands, the only successful trace gives the
  original register prefix, the resumed stack with the source
  result and exactly the length of that trace in steps. Each
  application contributes one position. The cost excludes execution
  inside the callees and the final return.

On 2026-12-24 `sh vm/transfers/check.sh --price` from the
repository root checked both theorems. The book measured 6,381
additional source bytes, 275,947 including dependencies and 265,659
certificate bytes.

## Deriving a finite table of calls

The [graph book](graph.statements) asks for a list of keys,
where each key pairs a function name with argument values. A key
gives no result. Callers precede callees and a shared callee needs
only one key. The same function can appear with different arguments,
including calls to itself on smaller data. For example, the list
for a decreasing unary recursion from three can be

```lisp
((f 3) (f 2) (f 1) (f 0))
```

Other inputs are a map M of function definitions, a constant pool P
and a table Q of primitive results. Each definition gives an operand
map, an initial register boundary and the syntax for `KDF-GEN`.
The argument values are the initial register file with implicit NIL
spares. A definition's map must satisfy `KT-PROTECTED`. A primitive
entry for a function with a body in M rejects the construction.

`KTO-BUILD` visits keys from the end of the list. At a key K it
checks for a definition, checks the operand map and rejects duplicate
keys. `KTO-COVER` scans the resolved instructions, following the
branches on the current registers. Every application reached must
find its target and evaluated arguments in the existing table.
`KTO-HIT` distinguishes a missing answer from a present NIL.
If those checks pass, the new answer is computed and appended to the
table. In source mode the computation uses `KDF-DIRECT`. In VM mode
it uses `KTS-EXEC` with the numeric trace of the compiled body,
reading the value from the terminal return. Both modes use the same
coverage check over compiled code.

The [proof](graph.structured) establishes these results.

* `KTO-AGREE` gives equality of the two constructions, including
  failure. Thus there are no assumed values for any of the user
  functions in the resulting table.
* `KTO-SCAN` proves that appending arbitrary facts after a covered
  table cannot change the final registers. The induction follows
  executing and skipping rows. `KTO-OPEN` transfers this independence
  to both evaluations of an admitted body.
* `KTO-GRAPH` checks all the defining equations together. After a
  successful construction, look up each requested key in the final
  table and reevaluate its body using that same table. The values
  agree, in either mode, even after appending any further entries.
  Earlier entries have priority. The induction moves a new fact
  into this suffix for the proof about the remaining keys.

This gives a finite derivation for returned values. It assumes
the supplied primitive results and the initial operand maps.
The coverage test is on the compiled side. On 2026-12-24
`sh vm/proofs/compose/check.sh` from the repository root
checked `KUD-FIRST`, which identifies the first unanswered
key on both sides, and `KUE-EXECUTE`, which constructs the
keys for any successful recursive evaluation of a normalized
body with protected entry maps. The construction assumes a
proper list of primitive facts. It does not account for the
cost of the calls or the translation from Core text.

From the repository root run `sh vm/transfers/check.sh --graph`.
On 2026-12-24 the checker accepted the graph book with the complete
numeric proof as a dependency. The graph book measured 14,197
additional source bytes, 245,788 including dependencies and 236,370
certificate bytes.

For a separate size check use the following command after the graph
book. It selects the definitions, lemmas and proofs reachable by name
from the two theorems. The checker accepted the selected book against
an empty library on 2026-12-24. It contained 127,205 canonical source
bytes and produced a certificate of 118,827 bytes. This is a subset
of the graph book with its dependencies.

```sh
python3 -B vm/lowering/image/audit.py build/vm/transfers/graph KTO-AGREE KTO-GRAPH
```

## Independence of the list of calls

A value determined only for one prescribed list of keys would
leave a question about changing the order, adding other calls or
supplying a different derivation. The [uniqueness book](unique.statements)
allows two lists X and Y, each of any length. They use the same
definitions M, pool P and primitive results Q. The comparison is
between the direct evaluator on X and stack execution on Y.

`KTF-UNIQUE` says that if both constructions succeed, every key
present in both tables has the same value. No relation between X
and Y is required. In particular, two valid derivations of the same
root call can have different sets of intermediate calls.
`KTF-INDEX` shows that each completed table contains exactly its
supplied primitive keys and requested calls, with the primitive
answers unchanged.

The [proof](unique.structured) builds the first table with the
second table already complete. The invariant `KTF-MATCH` tests
agreement wherever both tables contain an entry, using a choice
of a counterexample if one exists. Suppose the invariant holds
and a new key is being added to the first table.

1. If the second table lacks that key there is no new comparison.
2. Otherwise consult the second table first, with the current
   first table as its fallback. `KTF-SCAN` proves that prepending
   this compatible table leaves the covered scan unchanged. Every
   earlier lookup keeps the same answer and hence so do all the
   branch decisions.
3. By `KTO-GRAPH`, the equation for the key in the second table
   still holds with the current first table appended to it. This
   is the same lookup order as in step 2. Thus the new result is
   the value already found in the second table.

On 2026-12-24 `sh vm/transfers/check.sh --unique` from the
repository root checked the proof. It measured 21,355 additional
source bytes, 267,145 source bytes including dependencies and
261,210 certificate bytes.

## Checking the certificates on both machines

After the four book checks, run the following commands at the
repository root with both machines built. On 2026-12-24 the native
checker accepted each certificate. The guest checker also accepted
each on the Light reference machine, the host target and the fixed
machine. All three runs gave the same costs for each book including
its dependencies.

| Command | Instructions | Peak bytes |
|---|---:|---:|
| `sh vm/test-checker.sh --fast --transfer-proofs` | 81,789,707 | 8,389,648 |
| `sh vm/test-checker.sh --fast --graph-proofs` | 85,947,762 | 8,389,536 |
| `sh vm/test-checker.sh --fast --unique-proofs` | 92,632,515 | 8,390,016 |
| `sh vm/test-checker.sh --fast --price-proofs` | 92,777,066 | 8,390,480 |

## Executing the graph construction

The [test](test.py) reads the statements of the checked graph book.
It extracts the executable definitions used by the [driver](graph.lisp),
including `KDF-GEN`, `KTS-EXEC`, `KTO-COVER` and `KTO-BUILD`.
Both the driver and the definitions run compiled. The user functions
are the recursive Fibonacci function and the mutually recursive
even and odd predicates, which return 1 for true and 0 for false.
The even predicate has a lambda in its test, the odd predicate
has one in a branch and Fibonacci uses one in a recursive argument.
The initial facts contain only the primitive operations ZP, EQUAL and
addition. The driver enumerates the required addition operands using
successive summands. It calculates each primitive answer by applying
the corresponding operation.

At input length n the test requests the three functions at each
integer from n down to zero. It checks equality of the full tables
for the same order, agreement with a different order within each
level and agreement with the single chain of dependencies for the
even predicate. It also checks the equations against the final
tables. Five negative tests cover a missing dependency, a duplicate
key, an unknown function, a primitive fact for a user function and
a missing primitive fact.

From the repository root with both machines built, run

```sh
sh vm/transfers/check.sh --graph
python3 -B vm/transfers/test.py
```

On 2026-12-24 the driver used 89 definitions from the proof.
Native execution and both VMs agreed at all nine tested lengths
from 0 through 34. At length 34 the full list had 105 keys.
The test returned `5702887 1 0`. Each VM used 12,588,945 instructions
and 5,426,712 peak bytes. These counts measure the entire graph test,
including both evaluators and the negative tests.
