# Constant pools, function indices, bindings and call results

A constant pool is the sequence of records at the start of a Kestrel
module. The compiler constructs each record after its dependencies
and reuses an existing index whenever the record already occurs. For
example, a quotation of two equal subtrees can refer to one stored tree.
Decoding either occurrence must give the full value.

The book models this part of the compiler with ACL2 Core events. From
the repository root on 2026-12-24 the first command reported
`check: accepted` and the second measured 13,056 canonical bytes for
the statements and structured proof text together.

```sh
sh vm/lowering/check.sh
python3 -B vm/tools/size.py vm/lowering/pool.statements vm/lowering/pool.structured
```

[Statements](pool.statements) give the functions and theorems.
[Structured proofs](pool.structured) supply the recursion measures,
local lemmas and inductions. The check script creates
`build/vm/lowering/pool.proofs` and requires an accepted verdict
from the compiled checker.

## Representation

The pool P is a list of records in reverse emission order. The newest
record has index `(len (cdr p))`. The next unused index is `(len p)`.
KP-OLD tests whether an index is the length of the tail at **some**
record in P. KP-GET finds that position and decodes that record using
only its predecessors. The KP-OK invariant requires each reference to
satisfy KP-OLD at the earlier prefix. This rules out cycles and forward
references even if several records share a child.

A record with tag NIL has its literal value in the cdr. A record with
a non-NIL tag has a pair of earlier indices in the cdr. KP-BUILD
combines their decoded values. The FRAC tag multiplies the numerator
by the reciprocal of the denominator, the COMPLEX tag constructs a
complex number, and T constructs a cons. KP-SAFE checks the references.
The format separately requires canonical numeric fields.

KP-SEARCH models dictionary lookup by searching from the newest record.
KP-PUT returns the selected index paired with the resulting pool.
KP-RESULT requires that the pool remains valid, the index is present,
and the value at that index equals the stated result.

## Theorems

* **KP-KEEP** and **KP-FRESH** establish the two decoder equations for
  appending one record. The local KP-OLD-BOUND induction proves that
  no existing index can equal the next unused index.
* **KP-HIT** proves that finding a matching record returns an index
  whose decoded value in the current pool is the value of the record
  interpreted in that pool. Its references keep their meanings as
  subsequent records arrive.
* **KP-PUT-PRESERVES** and **KP-PUT-CORRECT** establish preservation
  of every old lookup and the KP-RESULT contract for insertion or reuse.
  **KP-BINARY-CORRECT** specializes the contract to a record with two
  earlier references, including numeric constructors.
* **KP-ENCODE-PRESERVES** and **KP-ENCODE-CORRECT** prove the two
  properties for a cons tree with arbitrary literal leaves. The
  induction compiles the cdr, then the car with the extended pool,
  then the parent. The preservation theorem lets the car compilation
  keep the index returned by the cdr compilation usable.

## Boundary of the proof

In the compiler, KC-ID stores the index of a formatted record in a
binary tree and prepends the record to the list P. Both structures
change only on a miss. The two initial literal records encode NIL
and T. KC-CONSTANT handles these directly. At a quotation the
compiler uses the resulting index i as the signed source operand
`-1-i`. The proofs apply to i.

The [directory proof](#the-compiler-directory) relates KC-ID to KP-PUT
on the formatted keys. Connecting these models still requires proofs
about the input reader, the encoding of individual literal fields and
signed operands, and the loaders' decoding of those fields.
KP-ENCODE treats numeric leaves as given values. KP-BINARY-CORRECT
covers their component
references separately. Proving that Core numeric spelling supplies
canonical component values is outside the book.

## Checking compiled quotations

The [quotation test](constant-test.py) compiles three Core programs.
Each builds a list of quoted values ending in the input. The test
reads the actual constant records and negative operands of the CONS
instructions, converts them to pool rows and indices, and generates
theorems about those rows. The compiled checker accepted the three
pools and all 13 operand equations on 2026-12-24. From the repository
root, run

```sh
python3 -B vm/lowering/constant-test.py
```

In the first module, index 4 denotes `("ab" . 7)` and index 6 denotes
a list containing the pair twice. KQ-TREE equates the entire pool and
the first operand's index to the result of KP-ENCODE with the two
reserved records. KQ-CYCLE proves that KP-OK rejects a variant whose
last row refers to itself. The other modules exercise an escaped string,
a barred symbol, characters that delimit forms, a large integer and a
complex number whose two parts use one fraction record.

The generated statements and certificates are in
`build/vm/lowering/constants`. They concern particular examples.
The test relies on Python to read the records and compute the indices.
The checker verifies their interpretation in the pool model.

## Using a directory for pool lookups

A pool contains a single row per distinct record. In the
[directory statements](directory.statements), KQ-SLOT returns an index
by counting the rows *after* a match in the reverse list, or NIL for a
missing key. KI-GET reads the same kind of index from the
binary directory in `vm/proofs/index.statements` of the compiler model.
KQ-CACHE leaves that tree alone on a hit and inserts the next free
index on a miss. The [proof](directory.structured) uses KM-DEC to
establish that a length is always true, even when the index is zero.

KQ-DIRECTORY takes two keys J and K. Assume the tree agrees with
KQ-SLOT at both keys. When the request is for J, its returned index
agrees with KP-PUT, and a subsequent tree lookup for K agrees with
KQ-SLOT in the resulting pool. K can be J, a different key in the
same bucket, or any other key. The argument does not require the
tree to agree with the list at unrelated keys. In particular,
the compiler handles NIL and T directly, without directory entries.

### The compiler directory

The [directory implementation](index/actual.statements) uses the
translated bodies of KC-HASH, KC-PATH, KC-INDEX, KC-GET and KC-PUT.
The [allocation book](index/id.statements) supplies KC-ID. The
[comparison](index/compare.py) reads the formals and body of each
function from the proof book and from the Core translation of
`compiler/reader.lisp` and `compiler/data.lisp` under `vm`.
It also compares KX-CHAR, KP-SELECT, KX-ASSOC and KX-ACONS with CHAR,
NTH, ASSOC-EQUAL and ACONS in the startup library.

The comparison renames KX-SHIFT to ASH. The proof uses a choice
function whose formula allows any value for each argument pair.
Lookup and insertion must follow the same route for the same key.
They need no other property of the shift. The
[index proof](index/actual.structured) checks the decrease of the
hash loop's character index and the directory's remaining depth.

* **KX-UPDATE** covers an arbitrary depth. A non-NIL value V requests
  an update. NIL requests a lookup, so zero is a valid stored index.
  If the two keys are the same, their starting hashes must be equal.
  Reading after writing then returns V. For different keys the lookup
  stays unchanged, even if both hashes select the same bucket.
* **KX-LOOKUP** applies that equation to the compiler's two wrappers.
  Both start from KC-PATH of the key and a depth of eleven.
  **KX-ABSENT** proves that every lookup in the empty tree gives NIL.
* **KX-ID-CORRECT** relates the [actual update](index/id.structured)
  to KP-PUT on a list of keys. The list consists of pending keys in
  reverse order of insertion followed by all preceding keys, also
  newest first. Assume the next free number equals its length and
  the tree agrees with KQ-SLOT at the requested key J and another
  key K. The proof checks four observations together. The returned
  index and resulting list equal the pair from KP-PUT. The new count
  equals the length of that list. A lookup of K gives its new slot.
  K may equal J.
* **KX-BOUNDARY** moves the pending keys to the front of the preceding
  list and clears the pending field, preserving all four observations.
  **KX-FIRST** checks the initial function table with the entry at
  index zero. **KX-RESERVED** checks the initial constant pool for
  every key except the two direct cases, `"nil"` and `"t"`.

The statements concern keys as given to KC-ID. Applying them to
constant values requires proving that record formatting preserves
equality in both directions. Applying them to all function requests
requires tracking the preceding list through KC-FUNCTIONS and proving
that each completed batch has code in the order of its indices.

Run the following from the repository root with the Light translator
and both VMs built. On 2026-12-24 all ten definitions matched. The
native checker accepted the combined book. With `--fast`, the guest
checker runs on the Light reference machine, as a Kestrel executable
for the host, and on the fixed machine. Each accepted the book in
31,841,923 instructions and 8,389,128 peak bytes. These separate
implementation proofs measure 13,924 canonical source bytes, or
38,917 with dependencies. The certificate with dependencies measures
41,589 bytes.

```sh
sh vm/lowering/index/check.sh
sh vm/test-checker.sh --fast --directory-proofs
```

## Function indices

A call instruction contains the number assigned to its target when the
compiler encountered the call. The [link statements](link.statements)
and [proofs](link.structured) model the table as another pool, initially
empty. Each row is a literal holding a function name. KQ-ID looks up
that name or adds it at the next index. KQ-SCAN threads the table
through a sequence of requests, beginning with the entry. Requests may
repeat, as when a recursive function calls itself.

KQ-SCAN-PRESERVES proves that the final table still maps each index
of the initial table to its original name. KQ-SCAN-CORRECT proves
that each index assigned during the scan resolves to the requested
name in the final table. KQ-FOUND shows that an insertion preserves
the suffix returned by an earlier successful lookup, so the index
computed from that suffix stays the same. KQ-BATCH proves that
scanning two batches in succession gives the same table as scanning
their concatenation. Names can occur repeatedly within and across
batches. These results apply to any
sequence. Showing that the sequence of requests covers exactly the
reachable functions after resolving attachments, and that each row
contains the corresponding compiled body, remains open.

The [function index test](link-test.py) compiles an entry and a
mutually recursive group. Each function has a distinct string
literal at its base case, so the test can identify the body at each
index. A separate definition has no references. The entry and its
two calls request MAIN, K-B and K-A. Processing K-B and K-A requests
K-D, K-C, K-B and K-C, in that order. The last two new definitions
request K-B and K-A again.

KQ-ROUNDS uses KQ-BATCH to show that processing these requests yields
the table found in the module. KQ-ALL-REQUESTS applies KQ-SCAN-CORRECT
to that table. Nine further theorems look up the entry index and all
eight actual call and tail operands and prove each denotes the
requested name. The test relies on Python to read the indices and
base case literals and to supply the request sequence for this
program. On 2026-12-24 the compiled checker accepted these theorems.
Run the following from the repository root.

```sh
python3 -B vm/lowering/link-test.py
```

On 2026-12-24 the first command below gave nine accepted verdicts.
The second measured 42,280 canonical bytes for all nine pairs of source
files. The function index book contributes 4,288 of those bytes, the
directory book 1,857, the formal parameter book 3,892, the delivery
book 1,568 and the call certificate book 2,233.

```sh
sh vm/lowering/check.sh
python3 -B vm/tools/size.py vm/lowering/*.statements vm/lowering/*.structured
```

## From an entry name to an image

The compiler works through a queue of function names. The
[scheduling proof](schedule/README.md) connects positions in this
queue to directory lookups and to the order of emitted blocks.
The [context proof](context/README.md) carries this invariant
through expression compilation, including every recursive request
for another function. The [image proof](image/README.md) follows
the process from one resolved entry to the call of the image writer.
It uses separate bounds for scheduler steps and for recursion within
each body.

The [progress proof](progress/README.md) bounds scheduler steps.
With p bodies processed, a run that still has work to do has taken
at most 2p + 1 steps. This allows for the cost of changing batches.
On 2026-12-24 `sh vm/lowering/progress/check.sh` from the
repository root checked the result.

The [write bound](writes/README.md) applies to the same expression
compiler. A destination cannot overwrite a register below the
starting temporary register. The [frame and dispatch proofs](shape/README.md)
describe how the compiler selects instructions and uses their
destinations to compute a frame width. There is a separate condition
on the sources of each instruction.

For one check using the compiler's definitions of KC-BIND, KC-VALUES,
KC-FORMALS and KC-SHAPE throughout, see the
[joint book](image/README.md#checking-the-structural-results-together).
On 2026-12-24 the compiled checker accepted the selected results with
an empty library under `sh vm/lowering/image/joint.sh` from the
repository root.

## Predicates and bindings

The [predicate statements](predicates.statements) and
[proofs](predicates.structured) establish the seven equality and list
predicate equations in the compiler guide `vm/COMPILER.md`. KP-ZP
also identifies the test for an index that is not a positive integer.
KP-NTH proves by induction that KP-SELECT and MV-NTH agree on every
index and list. KP-SELECT uses the recursive body of COMMON-LISP::NTH.
The compiler test checks that relationship by comparing the parsed
formals and body after renaming KP-SELECT. From the repository root
on 2026-12-24 this command printed `selector definition ok`.

```sh
python3 -B vm/test-compiler.py
```

The [multiple result statements](values.statements) and
[proofs](values.structured) address the indices used by MV-LET. If P
is a prefix of results, V is the next result and TAIL contains the
remaining results, the whole sequence is `(KS-JOIN P (CONS V TAIL))`.
KM-PROJECTION proves that MV-NTH at index `(LEN P)` returns V.
KM-SELECT gives the same conclusion for the recursive body of NTH.
The induction removes one prefix cell and reduces the index by one.
At the end the index is zero and the result is the car.

The [formal parameter statements](formals.statements) give the Core
body of KC-FORMALS. The name KF-ACONS stands for the definition of
COMMON-LISP::ACONS in the startup library. KC-FORMALS builds a list
of names paired with successive register numbers. Its [proof](formals.structured)
uses the same two MV-NTH equations as KM-PROJECTION. KF-PLACE states
that for any numeric starting position I, if the formal list begins
with a prefix P followed by V, the binding at position `(LEN P)` is
the pair of V with `(+ I (LEN P))`. The compiler starts at 0.

KF-ARGUMENT relates lookup by name to the actual arguments. Suppose
V does not occur in P and the argument list has a prefix Q of the
same length as P, followed by X. Applying KS-FIND to V in the table
from KC-FORMALS gives an index at which MV-NTH returns X. The proof
first shows by induction on P that KS-FIND reaches the binding at
position `(LEN P)`. KF-INDEX uses KF-PLACE to conclude that the number
returned by KS-FIND is `(LEN P)`. KM-PROJECTION then gives the value.
No restriction on later names is needed.

KF-ENTRY in `vm/reference/entry.statements`
uses the same prefixes, with Q a list of caller operands and X the
next operand. KD-SOURCES translates all the operands and KD-ARGS
reads them into the callee registers. In those registers KD-READ
at the number found by KS-FIND gives the value of X in the caller.
Its proof uses KF-INDEX and the reference register equations.
The general link from emitted numbers to
the tagged operands of this theorem still requires proof.

### A dispatcher with four exits

The [entry test](entry-test.py) reads the three ordinary calls and
four tail calls in a compiled function. Each supplies six operands
in a different order, with some duplicates and constants. For every
slot the test instantiates KF-ENTRY and checks the value against the
source argument for arbitrary caller registers and pool. Each callee
returns a formal, so for that slot the equation uses the actual
register number from its return instruction.

The test puts the source definitions and the eight function rows in
a book. KF-TABLE contains each function's arity, register count and
instructions, with signed operands as emitted. KF-RUN interprets the
dispatcher with a bound of five dispatcher instructions. Each branch
chooses the next address or the encoded absolute target. For a call
or tail transfer, the interpreter looks up the callee and checks that
its body is a single register return. It includes this return in
the same iteration. KF-SIGNED converts a negative source to a pool
reference and a nonnegative source to a register reference.

KF-LEAF-CALL and KF-LEAF-TAIL prove the effect of this pair of
instructions for arbitrary stacks, argument operands, register indices
and callee padding. KT-CALL followed by the return restores the caller
with its program counter advanced and the result stored. KT-TAIL
followed by the return delivers the result to the original caller's
continuation. KD-SHORT-FRAME permits reading the return register in
the unpadded frame built by KD-ARGS. KF-STEP adds instruction counts
and takes the larger stack charge.

The checker verifies a separate equation for each of the ten
dispatcher addresses by unfolding KF-RUN and evaluating the instruction
lookups, operand conversions and frame charges. KF-PREPARE checks
the entry transfer against the same table.

* **KF-DISPATCH-CORRECT** identifies the result with the source
  function for arbitrary registers and pool. Each path takes eight
  instructions. Each of two tests takes a call, a return and a branch.
  The last two instructions are a tail transfer and a return.
  An ordinary call holds both the seven-register dispatcher frame
  and the six-register callee frame. Together these use 136 bytes.
  A tail transfer keeps just the callee frame.
* **KF-MAIN-CORRECT** adds one instruction for the entry function.
  Its single register receives the input. The tail transfer copies
  that register into all six arguments of the dispatcher.
* **KF-EXACT** gives the input X as the result, nine instructions
  and peak storage of `136 + K-STORAGE(X)` bytes. K-STORAGE charges
  the eight-byte string header and the payload rounded up to a
  multiple of eight bytes.

The argument assumes a fixed input charge throughout the trace.
No instruction in this module allocates. If collection is due at
initialization, the input is still in the entry register and survives.
The raised threshold then exceeds the heap charge. The test relies on
Python to read the module text into KF-TABLE. The interpreter covers
the instructions and control paths of this example. Its correspondence
with the complete VM including collection remains to be proved.

Run the following from the repository root with both VMs built.
On 2026-12-24 the checker accepted the 42 argument equations and
the value and cost theorems. The generated example measured 56,166
canonical bytes, or 134,696 with dependencies, and the certificate
with dependencies measured 541,087. These files are specific to the
test program and separate from the nine general books.

```sh
python3 -B vm/lowering/entry-test.py
python3 -B vm/tools/size.py build/vm/lowering/entry/example.statements build/vm/lowering/entry/example.structured
python3 -B vm/tools/size.py build/vm/lowering/entry/rows.statements build/vm/lowering/entry/rows.structured
python3 -B vm/tools/size.py build/vm/lowering/entry/rows.proofs
```

The same test compared twelve input lengths with native execution
and the formula on both VMs. The largest three lengths put the
initial heap charge eight bytes below the collection threshold,
at the threshold and eight bytes above it. Four more entry functions
force the four exits. Each passes the string only in the slot that
the selected exit should return, with truth values everywhere else.
All comparisons passed on 2026-12-24.

The checker itself can run on the generated statements and proofs
as a Kestrel guest. From the repository root, run
`sh vm/test-checker.sh --fast --entry-proofs` after the test above.
On 2026-12-24 the native checker and all three guests accepted the book.
Each guest took 184,457,429 instructions and 8,389,744 peak bytes.

### Lambda bindings

The lambda book uses the expression, register, placement, stack
transfer and branch books, in the order given in [check.sh](check.sh).

[Lambda statements](lambda.statements) and [proofs](lambda.structured)
treat a lambda application in value position. Calls and conditionals
can nest inside every argument and the body. The operation table
supplies the value of each call on the argument values. A table N maps
variables and literal keys to address operands. The initial hypothesis
KT-PROTECTED says that every local operand in this table addresses a
slot below the first free register H. A constant is always permitted.

KL-EVAL evaluates the arguments in their original environment, pairs
the values with the formals and evaluates the body under those bindings.
The branch model uses a list D to bound the descent through the syntax.
When the list runs out, the remaining expression is treated as a strict
tree of calls. Choose D long enough to reach every conditional in both
the argument list and the body. Each IF then evaluates its test and
just the chosen arm. D does not occur in the emitted instructions.

KL-APPLY uses KL-RUN to compile each of these two fragments with
KB-GEN and execute its flat code with KB-RUN. It uses the original N
for all the arguments.
KL-NAMES then binds the resulting operand addresses to the formals.
Resolving the entire argument list first allows shared or permuted
sources, even when a formal shadows a name used by another argument.

KL-PROTECTED proves that the new bindings are available when the
body starts. KL-AT-INDEX identifies register I below H with the
element at offset H − I − 1 in the reversed prefix. KL-ENV uses
this fact to show that two register vectors that agree below H give
the same values for any table protected at H. KL-BIND-ENV and
KL-NAMES-ENV show that extending the table and then reading its
values gives the same environment as first reading all the argument
values and then binding them to the formals.

KL-FINISH models the final move when a result would otherwise be
above H. KL-FINISH-CORRECT proves that finishing preserves both
the value and all registers below H. KL-LAMBDA-CORRECT
proves that reading the resulting operand gives KL-EVAL, and that
the registers below H are unchanged. KL-APPLY-ALLOWED places the
result at or below H. KL-OUTER-ENV proves that the original name table
still reads the original values.

Turning a body in tail position into a transfer, composing
arbitrarily nested lambda applications, handling refusals and relating
KC-TERM to the logic remain separate obligations.

## Delivering a result

The [delivery statements](delivery.statements) contain the Core
definitions of KC-MOVE and KC-RETURN from the translated compiler.
The [proofs](delivery.structured) use the register and transfer models.
Each operand here is a tag paired with an index. A NIL tag selects
the register vector B, and a true tag selects the constant pool P.
Indices use one cons cell per unit. To apply these lemmas to signed
integer operands, one must show that conversion preserves the meaning
of each operand and equality with the destination.

At a branch join, H is the address of the result register.
KC-MOVE emits an empty fragment for a source equal to the register
operand at H, and otherwise emits one row with the mnemonic `mov`.
KC-WRITE reads that row and performs its write. KC-JOIN states that
the live register prefix through H after execution consists of the
source value followed by the unchanged prefix below H, in reverse
register order. In the equal case, KS-VIEW-NEXT exposes the value
already at H. In the other case, KS-VIEW-STORE gives the result of the
write. Both arguments allow any initial register and constant vectors.

KC-RETURN emits the row `ret` with its operand in tail position and
the empty fragment otherwise. KC-RESUME decodes the fragment. KC-RESULT
equates its action on an arbitrary stack with KT-RETURN of the value
read from the source in the first case, and the unchanged stack in the
second. KT-RETURN covers both resumption of a caller and final delivery.

## Justifying the operation table

The expression and binding proofs use an operation table OPS. The
[call statements](calls.statements) and [proofs](calls.structured) give
a way to justify every value used from this table during a finite
computation with strict function bodies. A key consists of a function
name followed by the evaluated arguments. A certificate lists the keys
in reverse order of justification. The first key is the entry call.
For example, if F calls G twice on the same arguments, a single key
for G after the key for F can justify both uses.

KU-VALID checks each key in the list. A primitive key must have a
record in PRIM, the primitive interpretation, whose entries are
singleton lists of successful results. The list distinguishes a NIL
value from absence of a record. For a defined function, DEFS supplies
the formals, a strict expression and a table of literal bindings.
KL-BIND binds the formals to the argument values over that table.
The result must equal the OPS value at this key. KU-PRIOR requires
every key observed in the body's call trace to occur in the remaining
suffix of the certificate. Following a dependency therefore shortens
the list, ruling out cycles of unsupported claims.

In source mode KU-BODY computes the expression's direct value and
its call trace. In compiled mode it assembles the expression above
the argument registers, reads the result from the designated operand
and records the call key at each instruction. KS-VALUE equates the
values. KJ-TRACE-CORRECT equates the traces. Induction on the key
list then gives KU-CERTIFICATE. KU-RETURNS-CORRECT states that the
two modes accept the same certificate for any entry call and claimed
result. The theorem includes invalid certificates.

This is a conditional, finite evaluation theorem. Constructing a
certificate for each terminating Core evaluation still requires
induction on its derivation, with the primitive interpretation fixed
to the language's operations. That work also needs a combined model of
branching, bindings and calls, and a connection from compiled expression
execution to the complete stack machine.

Run `sh vm/lowering/examples.sh` from the repository root to check
five concrete entry results separately. The compiled checker accepted
them on 2026-12-24. In the first example G adds one and F adds two
calls of G on its argument. The result of F on 3 is 8. The certificate
uses the key for G on 3 once. The other four theorems show rejection
of a wrong claimed result, a body inconsistent with its table entry,
a missing dependency and a call that tries to justify itself.
