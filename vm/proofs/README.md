# Correctness of compilation

## The target theorem

Let P be well-formed ACL2 Core program text, W its startup world and f
its unary entry. Use the executable integer, rational, complex, character,
string, symbol and cons data of the Core language. Resolve the names of P
in W, with the declarations and attachments of P. Suppose the compiler
accepts P and emits a module M. For every byte string s, if evaluating
f on s terminates, executing M on s must terminate with the same
observation. A string result gives that exact sequence of bytes. A
nonstring result, a call without a meaning or a refused primitive gives
a refusal with no bytes. The theorem uses unbounded mathematical
resources, and runners must report implementation limits separately.

This is a forward simulation. It imposes no claim about the costs of
evaluating P on another machine. The module fixes the costs. An
implementation proof must also relate every reachable guest allocation
to the object charged for it, as specified in SPEC.md.

## Checked results

The theorem about the compiler that `vm/compile.sh` runs has a
[guide of its own](used/README.md). The
[books that it rests on](reader/SOURCE.md) are described below, with the
[composition](#how-to-compose-the-proof). For a concrete example
including instruction counts, see the
[complete emitted function](#a-complete-emitted-function).

On 2026-12-24 the following command at the repository root checked all of
them, from the reader to the theorem.

```sh
sh vm/proofs/reader/used.sh
```

The [string theorems](used/strings.statements) connect the source names
`STRING-APPEND`, `STRING-APPEND-LST` and `STRING<` to the answers for
`append`, `join` and `stringlt`. They give the characters of a concatenation
and the comparison at each index, including on arguments outside the guards.

The component results below include smaller models used to study
individual compiler operations. The general proof uses the physical
row semantics and finite call derivations described in the composition.

From the repository root on 2026-12-24, the following commands checked
the books at this directory level with the transfer, predicate,
delivery and lambda books. The size command measured the files in
the two patterns at 51,979 canonical bytes. The last command checked
the main compiler book, including the transfer, constant and binding
results described here.

```sh
sh vm/proofs/check.sh
python3 vm/tools/size.py vm/proofs/*.statements vm/proofs/*.structured
sh vm/check.sh
```

The check requires the verdict `accepted` from the compiled Boymoo
checker. The statement files contain ACL2 Core events. The structured
proof compiler produces their certificates in `build/vm/proofs`.

### Strict expressions

A strict expression evaluates every argument of a call before applying
its operator. The input of `KS-ASSEMBLE` is a tree of such applications
with resolved leaves. An atom names an operand whose value is in ENV,
such as a protected register or a decoded literal. The association list
OPS maps a pair of an operator and a list of argument values to a
result. It can describe all the applications in any finite successful
evaluation of deterministic operations. A missing key yields NIL in
this model. Relating OPS to the actual functions requires a value for
every application reached. The theorem is uniform in both tables.
In the formulas E denotes ENV, O denotes OPS and C denotes code.

`KS-EVAL` evaluates the tree directly. `KS-ASSEMBLE` emits a flat
list of instructions. A leaf emits nothing. Each application emits its
arguments in source order, then one instruction with a vector of
operands. A leaf operand reads its binding. A computed operand refers to
the next temporary in allocation order. At the application the number
of temporaries is known, so `KS-PACK` reads from the right, taking the
last temporary first. This order allows the result to overwrite the
first temporary once all arguments have been read.

`KS-RESULT` specifies the effect on any live prefix R. In expression
mode the prefix is unchanged for a leaf. For an application the direct
value is prepended to R, which is listed newest first. In list mode
one temporary per nonleaf remains above R, in precisely that order.
`KS-PACK-LIVE` proves that collecting the operands yields the source
argument list and restores the entire old prefix. `KS-ENGINE-JOIN` proves
composition of instruction sequences.

### Register representation

`KS-GET` and `KS-SET` use a register vector in ascending order.
Addresses are natural numbers represented in unary, with NIL for zero
and CONS of NIL for successor. `KS-VIEW` reads the prefix strictly
below an address in reverse order. `KS-GET-SET` proves that reading a
written slot returns its new contents. `KS-VIEW-STORE` proves that
extending the live prefix by writing its next slot preserves every
older value. The physical vector can contain arbitrary values above
the prefix. These cells remain roots for space accounting.

### Placement and emission

`KS-ASSEMBLE` emits a flat list of instructions with explicit register
destinations and tagged source operands. `KS-ENGINE` runs that list on
a physical register vector. `KS-PACK-SLOTS` proves that reading the
entire source vector before a write supplies exactly the arguments in
the live prefix model. This includes the case in which the first
argument and the result have the same location.

`KS-ASSEMBLE-CORRECT` proves the effect specified by `KS-RESULT`.
Its induction follows `KS-ROUTE`, passing each child the frontier and
registers produced by all preceding arguments. For any expression
X, initial address H, registers B, environment ENV and interpretation
OPS, `KS-VALUE` gives the directly evaluated value at the returned
operand after executing the generated code. `KS-PRESERVE` gives equality
of the register prefix below H before and after the fragment.
`KS-ACTUALS` and `KS-ARGUMENT-PREFIX` prove the corresponding results
for whole argument lists. This representation still takes leaf values
from ENV. Linking those bindings to frame and pool operands is a
separate obligation of the transfer model.

### Frame size

Take a frame of W registers and a map N from resolved leaf keys to
registers and pool entries. `KT-PROTECTED` requires each named
register to lie strictly below W. `KW-CHECK` scans every instruction
in the emitted code, checking either its destination or its entire
vector of sources. `KW-OUT` checks the operand or operands that a
consumer of the fragment receives.

`KW-WIDTH` proves that if the named registers and every destination
fit, then all sources and returned operands fit as well. This works
for an arbitrary initial frontier, including one equal to W when the
fragment only reads leaves. Thus for strict trees a compiler can
calculate W by starting at the arity and taking the maximum of that
number and each destination plus one. The bound concerns register
indices. Pool references still require a valid constant pool.

### Evaluation order and refusal

A call key is a pair of the operation and the argument values in
source order. `KJ-SOURCE` visits a strict tree from left to right,
recording each application after all its arguments. `KJ-LOG` instead
reads each called operation and its actual operands from the emitted
instruction and the register vector at the moment of execution.
`KJ-TRACE-CORRECT` proves equality of these lists, including repeated
calls and calls in arguments whose values are later discarded.

Let BAD mark the call keys for which the source has no value.
`KJ-STOP` stops before executing the first such instruction.
`KJ-REFUSAL` proves that its result is exactly the first marked key
in the source trace, or NIL if there is none. No call key is NIL.
The proof permits arbitrary table values for failed calls because
only the prefix up to the first refusal is observable. Instantiation
still requires OPS and BAD to describe the actual primitives and
defined calls on all reachable arguments.

For successful strict calls, `KU-VALID` checks a proposed finite
justification of OPS. A primitive uses a supplied result. A defined
function binds its formals to the argument values and evaluates its
body. Its result must agree with OPS, and every call key in the
body's trace must be justified earlier. The certificate stores the
last conclusion first. `KU-CERTIFICATE` and `KU-RETURNS-CORRECT`
prove that source and compiled checking accept the same certificates
and entry results. This includes recursive functions when calls can
be ordered by their finite derivations. The [application proof](compose/README.md)
constructs the order used in the general theorem from recursive
source evaluation.

### Conditional expressions

The syntax for `KB-GEN` and `KB-DIRECT` allows arbitrary nesting of
calls and IF forms. Each child of either can be a resolved leaf,
a call or a conditional. `KB-DIRECT` evaluates all the arguments of a
call but only the selected arm of an IF. `KB-GEN` emits a flat list
of instructions for that syntax.

The parameter D is a list that bounds the structural decomposition.
An empty D switches to the strict interpretation. Choose D long
enough to reach every conditional before making that switch. A
descent from an IF to its test or an arm costs one element. Reaching
argument i of a call costs i + 2 elements with i starting at zero.
One enters the argument list, i pass earlier arguments and one
enters the argument. Both functions are total for every D. This
parameter is absent from the emitted code.

A conditional emits
the test, a branch on NIL, the true arm, a jump and the false arm.
The test can read an existing leaf location. An arm must deliver at
the frontier, so a direct leaf in that position requires a move.
The mode M selects a single operand (NIL), an arm (T), or an
argument vector (ARGS). The compiler counts the records
to skip in unary. For example, the branch on NIL must skip both the
entire true arm and the unconditional jump.

`KB-CONTINUATION` proves that execution of this code with *any*
continuation K runs K on exactly the register vector computed by
`KB-POST`. The proof follows control from the test through one arm.
The induction hypothesis of the true arm includes the jump over the
false arm in its continuation. The skip rule bypasses records without
executing them. `KB-ABSOLUTE-TARGET` relates the scanner's next state
to indexing the whole function at the absolute PC computed from the
preceding prefix, the current instruction and the selected displacement.
It includes ordinary fall-through.

`KB-POST-VALUE` relates the intermediate state to direct evaluation.
In argument mode the induction uses `KS-PACK` to collect the computed
values. Each nested conditional can reuse its own test slot without
touching earlier arguments. `KB-COMPILE-CORRECT` combines this
invariant with the continuation result. The returned operand or
argument vector and the protected register prefix are precisely the
direct result and initial prefix. The trace and frame size theorems
still apply only to strict trees.

### A binding with conditional arguments and body

`KB-APPLY` covers one lambda application with arbitrary nesting of
calls and conditionals within its arguments and its body. In the
theorem X is the list of arguments, V the formals and Y the body.
Run the argument code at the frontier H in the outer environment E
to obtain register vector A. The compiler's `KC-BIND` pairs V with
the operands fetched from A. The proof uses `KS-PACK-SLOTS` and
`KB-COMPILE-CORRECT` to show that this environment agrees with binding
the formals to the directly evaluated argument values.

`KB-BODY` executes the generated body above all the argument slots
in that environment. Its result pairs the direct value with the
entire unchanged prefix of A through the last argument. The theorem
treats the two fragments separately. It allows arbitrary outer
environments without imposing a representation for the bindings.

`KL-LAMBDA-CORRECT` treats the same class of arguments and bodies
with physical operand bindings. The initial map N associates each
name with a register below H or a constant in the pool P.
`KL-NAMES` resolves every source against N before it adds the
formals. In particular a formal can shadow a name occurring in any
argument. `KL-RUN` executes the flat code for the arguments and
then for the body, each time deriving the environment from the
corresponding operand map, register file and pool.

The key to the proof is `KL-ENV`. For any map whose registers are
below a frontier, two register files with the same prefix up to that
frontier yield the same environment. `KL-AT-INDEX` locates register
i in a reversed prefix of length h at offset h − i − 1. Its statement
uses unary indices and permits arbitrary data after the prefix.
`KL-BIND-ENV` and `KL-NAMES-ENV` relate extension of the operand map
to extension of the environment with the corresponding values.
`KD-BIND-ENV` proves that relation for the compiler's `KC-BIND` on
any list of sources resolved by `KT-RESOLVE-ALL`.

The argument code
preserves the prefix below H, so it leaves the outer bindings intact.
The body code preserves the larger prefix below the first free
register after the arguments. Consequently the result operand still
has the value it had in the environment used for the body, even if
it denotes an argument directly.

`KL-FINISH` copies a high result back to H. `KL-FINISH-CORRECT`
proves that this preserves the value and the protected registers.
The resulting theorem `KL-LAMBDA-CORRECT` gives the
value of the source application together with the original prefix
below H. `KL-APPLY-ALLOWED` bounds the final operand, and
`KL-OUTER-ENV` shows that the original bindings remain available.
These results include conditional branches and the final move.
In this book the instruction lists contain symbolic leaves read
through the indicated environments. The separate operand resolution
result below covers the locations of those reads.

### Nested lambda bodies

The [nested lambda book](nested/chain.statements) permits a chain
of any finite number of lambda applications. Each body except
the last is the next application. Each argument and the final body
admit the same calls and conditionals as `KB-GEN`. This includes the
two successive bindings needed for a multiple-value producer and
its projections. The theorem concerns those bindings. The [projection theorem](reader/projections.statements)
covers the generated expressions and binding environment.

`KN-DIRECT` evaluates all the arguments of the current application
in the enclosing environment before extending it with the formals.
In `KN-RUN`, each application instead extends the physical operand
map. Its body starts above the registers retained for its arguments.
On return `KN-LEAVE` can move a result from above the outer frontier.
A direct reference to a constant or an enclosing register stays in
place. The proof uses the equality of the protected register prefixes
both before entering a nested application and on returning from it.

`KN-NESTED` proves that the result has exactly the direct value and
that every register below the initial frontier retains its contents.
`KN-ALLOWED` bounds the final operand. `KN-OUTER` gives the original
environment when reading the final register file. A lambda inside
an argument or conditional arm is outside this chain model.
The expression tree book in `vm/reference/absolute/tree.statements` covers these positions.
From the repository root on 2026-12-24,
`sh vm/reference/check.sh --tree` checked `KDF-CORRECT`,
`KDF-NUMERIC` and `KDF-ARGUMENTS` for arbitrary non-tail expression
trees with a protected operand map and an operation table.

### Resolution inside expressions

The [operand resolution book](nested/physical.statements) takes an
instruction list with symbolic leaves and a map from those leaves to
locations. `KN-LOWER` replaces each read in a call, move or branch
by a register or pool operand. It leaves every destination, jump
displacement and operator unchanged. The resulting instruction stream
runs through `KN-SCAN`, which reads the current registers and pool
without any table of leaf values.

`KN-STATIC` proves that this execution gives the same register file
as `KB-SCAN` in the initial environment whenever each destination is
above all registers used by names. The proof covers arbitrary initial
skip distances and arbitrary code satisfying the condition. At a
writing instruction it shows that reading the map from the new register
file gives the same environment. This is what allows one resolution
pass before the run.

`KN-GENERATED` establishes this condition for every fragment of
`KB-GEN`, including both arms of conditionals and the code for every
argument. `KN-FRAGMENT-CORRECT` therefore relates each resolved fragment
to `KL-RUN`. In `KN-EXEC` all the argument fragments and the last body
use this resolved execution. `KN-RESOLVED` equates its result operand
and full register file to those of `KN-RUN`. `KN-CORRECT` proves
direct evaluation and preservation of the live prefix for the resolved
code. These statements still use the table of operation results and
the model's unary addresses.

The reference implementation proofs extend this result to a single
instruction list with numeric operands and absolute control flow.
From the repository root on 2026-12-24,
`sh vm/reference/check.sh --flat` checked `KDL-WHOLE` and
`KDL-CHECK`. They give the direct value, the preserved prefix and the
unique sequence of positions executed. The general theorem uses [physical instruction
rows](ir/README.md) decoded directly from the module. It needs no
conversion to the list used by `KDL-WHOLE`.

From the repository root on 2026-12-24 these commands checked the
two nested lambda books and measured their sizes.

```sh
sh vm/proofs/nested/check.sh
sh vm/test-checker.sh --fast --nested-proofs
```

The chain book adds 4,701 canonical source bytes and the resolution book
adds 14,551. The combined files including dependencies have 90,888
source bytes and 90,184 certificate bytes. The native checker and all three
guest checkers accepted the certificate. On 2026-12-24 each guest
reported 46,802,449 instructions and 8,389,368 peak bytes.

### Shared interfaces

The joint book uses the same register definitions throughout.

* `KP-ENCODE-CORRECT` and `KP-ENCODE-PRESERVES` give a valid reference
  for a tree of conses with resolved atomic leaves, preserving all old
  references even when records are reused. `KP-BINARY-CORRECT` treats
  individual binary records including numeric pairs. The predicate
  book proves the seven equations for EQ, EQL, =, NULL, NOT, ATOM and
  ENDP on arbitrary arguments. `KP-ZP` and `KP-NTH` give the
  completion of ZP and equality of the modeled NTH recursion with
  MV-NTH even for noninteger indices or improper lists.
* `KM-PROJECTION` and `KM-SELECT` address the indexing step in MV-LET.
  Given an arbitrary prefix P of earlier results followed by V, the
  index LEN(P) retrieves V with both MV-NTH and the NTH recursion.
  No assumption about later results is needed.
* `KQ-SCAN-CORRECT` proves that the indices assigned to a sequence of
  requests resolve to the requested function names in the final table.
  `KQ-SCAN-PRESERVES` and `KQ-FOUND` give the stability of old indices
  and lookup of an existing name after insertion. Completeness of the
  request sequence for the reachable definitions is a separate step.
* `KT-ENV` reads resolved leaf locations from the constant pool and the
  actual register file. `KT-PROTECTED` requires every local reference
  in this map to lie below the frontier. Under this condition
  `KT-COMPILE-CORRECT` instantiates the strict theorem with a stack
  model. It includes a list of transfers for each application and
  assumes its final result from OPS. `KT-TAIL-CORRECT` proves that
  forwarding a returned value resumes the same continuation as a
  direct tail transfer, including subsequent tail transfers.
* The lambda book uses `KT-RESOLVE-ALL` to prepare bindings,
  `KB-GEN` and `KB-RUN` for the two fragments, and `KT-READ` for
  the final physical operand.

### Indexed tables

`KI-CORRECT` addresses the binary tree used to look up compiler
entries. A path from root to bucket consists of a sequence of
left or right choices. The model represents the routing policy D
by one table per level. Each table maps a key to a truth value
selecting a branch. A missing entry selects the right branch.
Any finite set of hash paths can be represented in this way.

`KI-PUT` adds a key and value to the front of the selected bucket.
`KI-GET` compares full keys in that bucket. Reading K after inserting
J returns the inserted value if K equals J. Every other lookup is
unchanged, even for keys with identical paths at all levels. The
theorem has no assumptions on the initial tree, the depth or the
distribution of keys. The executable combines insertion and lookup
in `KC-INDEX`, selecting lookup for a NIL value. Relating its hash
bits and its value convention to this model is a separate step.

The following test compares the actual compiler functions with
`KI-GET`, `KI-PUT` and `KS-FIND` extracted from the proof statements.
From the repository root with both machines built, on 2026-12-24
the native executable and both VMs agreed on 8,192 updates and
8,192 lookups per directory. The VMs each counted 9,637,901
instructions and 5,291,288 peak bytes.

```sh
python3 -B vm/proofs/index-test.py
```

For each of the 2,048 paths of length eleven, the input supplies
the branch choices for the model and four distinct keys. Three
have the same full hash. The other differs by 2,048 in the hash
and so agrees on all eleven routing bits. The compiler computes its
own hashes and branches. The test inserts three keys and overwrites
the first, compares the complete trees after filling every bucket,
then checks all four lookups per path, including the absent entry.
This tests the translation to the model on the chosen inputs.

### Five compiler functions

The source book admits `KC-BIND` and `KC-VALUES` as logical functions
with explicit termination proofs. `KD-BIND` shows that for all parameter
lists, actuals and environments, the compiler's binding function agrees
with `KL-BIND`. Thus the binding part of `KL-NAMES` can use `KC-BIND`
without a hypothesis about either list's length.

`KC-VALUES` takes the argument expressions of MV and nests applications
of CONS around a final quoted NIL. `KD-MVS` interprets one generated
constructor per argument, verifying the constructor name at each step
and the final literal. It evaluates the embedded expressions by
`KS-EVAL`. `KD-MV` proves that this interpretation of the generated
tree gives exactly the list of separately evaluated results. The
theorem is independent of the number of results, including zero.
It still needs a connection between that interpretation and the
compiler's general term reader and evaluator.

The delivery book admits `KC-MOVE` and `KC-RETURN`. `KC-JOIN` shows
that a conditional arm delivers its result at the requested register,
preserving all earlier registers, including the case in which the source
already equals the destination. `KC-RESULT` connects the compiler's
optional return instruction to the return rule of the stack model.
Both use the model's representation of operands.

The predicate transfer book admits `KC-PRIMITIVE`. `KE-ATOM`,
`KE-NOT` and `KE-EQUAL` prove the result and the preservation of the
register prefix for the three predicate expansions. In the ATOM
case the second instruction reads the value the first wrote into the
destination. The operand for NIL denotes the first constant.

The formals book admits `KC-FORMALS`, which assigns a register to
each parameter in order. `KF-PLACE` identifies the entry after any
prefix of parameters. The register number at that entry is the starting
number plus the length of the prefix. This theorem concerns positions
in the list and allows repeated parameters.

### Checking emitted fragments

From the repository root on 2026-12-24 these commands produced twelve
accepted test theorems.

```sh
python3 -B vm/proofs/test.py
```

The test also compares the formals and bodies of the six compiler
functions above with the output of the compiled Light to Core
translator. It ignores declarations of program mode. It identifies
`KF-ACONS` in the formals book with `COMMON-LISP::ACONS` and checks
that seventh definition against the startup library.
The comparison uses the Python reader in `vm/tools/core.py` and sits
outside the logical proof.

The test puts each expression into the first argument of CONS so the
compiler uses its value convention. It checks the consuming instructions
and frame width, reads the preceding fragment from the emitted module
and decodes the operand tags, pool references and jump targets into the
model's notation. The test retains both texts in
`build/vm/proof-tests` as numbered `.core` and `.vm` files.

Each theorem names the concrete decoded instruction list. The proof
reduces the model compiler on the source tree to that exact list and
then instantiates `KB-COMPILE-CORRECT`. The conclusion quantifies over
all initial register vectors, environments and operation tables for
that example. This checks examples of the correspondence with the
compiled ACL2 Light compiler, including a nested conditional test and a
ternary call with conditionals in its first and last arguments. The
Python decoder in the test is outside the proof. The generated tests
are independent of the joint compiler book.

### A complete emitted function

The Core function in [choice.core](choice/choice.core) takes four
arguments P, Q, X and Y. Its lambda binds fresh P, Q and X. Each
actual argument contains a conditional that must still see the
outer values. The conditional in the body must use the new values.

From the repository root on 2026-12-24 these commands checked the
translation and measured 3,547 canonical bytes for this generated
test and 157,476 for the certificate including its dependencies.

```sh
python3 -B vm/proofs/choice.py
d=build/vm/proof-tests/choice
python3 -B vm/tools/size.py "$d/choice.statements" "$d/choice.structured"
python3 -B vm/tools/size.py "$d/proofs"
```

The test puts the original Core definition and all fifteen emitted
rows of its function into one book. `KZ-RUN` selects each instruction
by its numeric address using `KD-SUFFIX` and uses `KD-READ` and
`KD-WRITE` on registers. It interprets only MOV, BRNIL, JMP and RET.
The decoder checks register bounds, forward targets and the final
return. Fifteen steps suffice since each step either increases the
address or returns.

`KZ-CORRECT` states that for **all four argument values** the result
is the source function's answer paired with the exact instruction
count. The proof splits on the truth of P and Q, reduces the source
lambda and executes the rows in each case. The Python test supplies
the text of each instruction and its address. Every fetch is checked
by evaluation.

The entry wrapper is outside this theorem. It tests two bytes for the
character 1 and tail calls the function with those flags and two
constant strings. On the same run the native program and both VMs
agreed on these outputs, and the VMs agreed on both resource figures.

| Input | Output | Function instructions | With wrapper | Peak bytes |
|---|---|---:|---:|---:|
| `00` | `x` | 8 | 13 | 88 |
| `01` | `x` | 9 | 14 | 88 |
| `10` | `y` | 10 | 15 | 88 |
| `11` | `x` | 11 | 16 | 88 |

The peak is the 16-byte input allocation and the 72-byte frame of
seven registers. The tail transfer replaces the smaller entry frame.
The test gives a checked result for this translation. The decoder,
the wrapper and the general correspondence of the four instruction
rules to the interpreters remain outside the checked result.

## How to compose the proof

On 2026-12-24 `sh vm/proofs/source-eval/check.sh` checked the
[combined source-to-IR book](source-eval/README.md) from the root.
`KRX-EXECUTE` and `KRX-REFUSE` use the Core definitions under the
final assignment of names. They derive call orders from recursive
source evaluation and execute the decoded compiler output. They
require `KRI-GIVEN`, primitive answers and a symbol interpretation.
On 2026-12-24 `sh vm/proofs/outcomes/check.sh` checked
[determinacy and observation](outcomes/README.md). `KJO-DIRECT`
takes the text returned by `KC-MAIN` and an evaluation in terms of
the source document. The IR observation takes neither a list of
calls nor a primitive table. It returns the exact string or a
refusal, including refusal on a nonstring return. It uses the
source package records and a common symbol interpretation.
On 2026-12-24 `sh vm/proofs/derivations/decoded.sh` checked
[fixed finite derivations](derivations/README.md). `KJD-COMPILER`
constructs one sufficient order and one refusal bound, valid for
every correct extension of the primitive facts. `KJD-DECODED`
uses package records decoded from the image. `KJD-IR` is the
observation in `KUM-RUN`.

On 2026-12-24 `sh vm/proofs/direct-ir/check.sh` checked
[direct primitive execution](direct-ir/README.md).
`KJE-TRIAL` starts with an empty set of completed calls, reads
the code and constants from the module and computes primitive
answers from each instruction's operands. `KJE-WITNESS` proves
that execution with the derived schedule gives the source result.
`KJE-SOUND` turns any terminating trial into a witness for
`KJD-IR`. `KJE-EQUIVALENT` proves unconditional equality of the
two observation functions. The only choices in `KJE-IR` are a
list of completed keys and a refusal depth bound.

The following steps describe the composition and its boundaries.

1. **Resolve input.** Relate the reader's bytes to the Core grammar,
   including escaped bytes, imports and hidden packages. The
   [document theorem](reader/README.md) uses witnesses for spans,
   resolved atoms, definitions and attachments. `KUK-DOCUMENT` builds
   the witness. The compiler's check of the text establishes the rest:
   by `KCF-GIVEN` a text without a fault has a valid document, resolved
   attachment chains and scopes, and limits that suffice. These are
   the hypotheses of `KUT-GIVEN`. The claim that every well-formed text
   passes the check is separate.
   `KRJ-PROJECTIONS` and `KRJ-MULTIPLE` establish the local projection
   and fresh binding laws for MV-LET. `KRJ-SINGLE` gives the expansion
   of a single LET. MV expands into ordered conses. An MBE
   return-last selects the last argument, skipping the executable
   half as specified in `spec/language.md`, section 4.
2. **Link once.** The [compiler on source forms](reader/SOURCE.md)
   uses `KUT-LOOKUP` and `KUT-DIRECTORY` to relate the order of
   discovery to the final name assignment and the resolved bodies.
   `KUT-ENTRY` gives index zero to the entry after attachments.
   A missing definition maps to a trap. `KRX-RESOLUTION` and
   `KRX-DIRECTORY-WORLD` establish agreement between source bodies
   resolved under the final map and linked terms using the final
   constant values, including quoted trees.
3. **Compile expressions.** On 2026-12-24 the compiled checker
   accepted `KLG-SLOTS` and `KLG-CORRECT` with
   `sh vm/proofs/ir/check.sh`. These [physical instruction
   results](ir/README.md) cover protected lower registers, signed
   constants, argument aliasing, absolute addresses and tail
   contexts. The [Light correspondence](lower/README.md) was
   checked with `sh vm/proofs/lower/check.sh` and
   `sh vm/proofs/lower/check.sh --constants` on 2026-12-24.
   `KLV-CORRESPOND` proves that every result of the bounded
   compiler equations satisfying the input checks is exactly the
   result of name and literal resolution followed by physical row
   generation. `KLV-EXECUTE` and `KLV-RETURN` apply the execution
   contract to those rows under an application table. `KRI-PREPARE`
   derives the required checks for the scheduled bodies from
   source conditions. LET and MV-LET share the expansion used by
   the compiler. Their independent semantics remains a boundary.
4. **Compile calls and returns.** The compiled checker verified
   `KTS-APPLY`, `KTS-TAIL`, `KTO-AGREE`, `KTO-GRAPH` and
   `KTF-UNIQUE` on 2026-12-24 from the root with
   `sh vm/transfers/check.sh --unique`. These results cover
   normal and tail entry to the modeled body and consistency of
   successful finite lists. On 2026-12-24
   `sh vm/proofs/compose/check.sh` checked the
   [construction of the list](compose/README.md) from any successful
   finite recursive evaluation of a normalized expression.
   `KUE-COMPLETE` derives a valid list of keys. `KUE-EXECUTE`
   proves the entry call present with its direct value in the
   compiled table. The construction assumes protected entry maps
   and primitive facts. `KUD-FIRST` matches the first unanswered
   call in a body, including conditional and lambda expressions.
   `KUF-REFUSAL` derives the same path of unanswered calls across
   functions, using a table built from earlier successful fragments.
   On 2026-12-24 `sh vm/proofs/bodies/check.sh` and
   `sh vm/proofs/bodies/context.sh` verified the
   [physical call theorem](bodies/README.md). `KHD-EXECUTE`
   constructs the table by running the physical rows that
   `KSC-RUN` produces at every call. This covers successful
   source calls under `KHD-READY`, including recursive bodies.
   On 2026-12-24 `sh vm/proofs/refusal/check.sh` checked
   [KHF-SOURCE](refusal/README.md), which reconstructs the path
   on decoded rows, starting at the compiled entry. It recovers
   the numeric labels and a terminal marker for a trap or
   primitive failure. The direct evaluator computes primitive answers.
   `KJO-ACTUAL` proves that every graph of correct primitive facts
   covering the successful applications gives its observation.
5. **Connect the artifacts.** On 2026-12-24
   `sh vm/proofs/module/check.sh` checked the
   [module execution theorem](module/README.md).
   `KHM-EXECUTE` uses the resolved source evaluation to derive
   a call order and runs all user bodies using only the code
   and constants decoded from the serialized image. It assumes
   a completed schedule with `KFI-STEPS` and `KHM-READY`.
   The combined book derives the schedule and those hypotheses
   from the reader and source conditions. The check of `KJO-DIRECT`
   includes `KUT-FRAMES` on the decoded functions. It covers the
   minimum frame width, protected parameters, read and write bounds,
   forward targets and terminal instructions.
6. **Eliminate auxiliary arguments.** `KQN-SAME` in the
   [primitive and evaluation book](answers/README.md) identifies
   finite source observations at different sufficient depths.
   `KCF-SOURCE` uses that source semantics with the document and
   resolved names computed from S. `KJD-DECODED` applies at each
   sufficient depth. `KUM-REFERENCE` uses `KJE-EQUIVALENT` to replace
   the finite-table interpretation with direct primitive execution.
   `KC-CORRECT` puts these together for the output of `KC-COMPILE`.

The proof concerns terminating evaluations of the specified resolved
forms. Remaining issues include the correspondence of every valid Core
text and every allowed surface form with these models, the compiler's
own translation and execution, and refinement from the functional IR
model to an explicit stack with allocation, collection, counts and I/O.
