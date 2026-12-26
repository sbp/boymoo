# Compiling ACL2 Core to Kestrel

The [compiler](compiler/module.lisp) is a program in ACL2 Light.
[The bootstrap](README.md#building-from-the-seeds) builds it. The
[driver](compile.sh) reads a Core program on standard input and writes a
[Kestrel module](SPEC.md) on standard output. It runs the bootstrap if
needed. From the repository root, this command compiled an identity
function to a single return instruction on 2026-12-24.

```sh
printf '%s\n' '(in-package "ACL2")' '(defun MAIN (X) X)' |
    sh vm/compile.sh --core ACL2::MAIN
```

The optional argument is a qualified symbol in Core syntax. It takes
precedence over the entry in the BOYMOO-PROGRAM table. The default is
ACL2::MAIN. The entry takes the input string as its only argument.
A successful execution returns one string.

For Light source, supply the package declaration first, if there is one,
then the included books in dependency order, then the program. The shell
adapter [compile.sh](compile.sh) runs the Light translator to produce the
Core text. The translator is the Core program
`bootstrap/light-to-core.core`, which the driver compiles with Kestrel
when it is first needed.

```sh
mkdir -p build/vm
printf '%s\n' '(in-package "ACL2")' '(defun main (input)' \
    "  (coerce (reverse (coerce input 'list)) 'string))" > build/vm/example.lisp
sh vm/compile.sh ACL2::MAIN build/vm/example.lisp > build/vm/example.vm
```

## Input contract

Supply executable Core events as specified in `spec/formats.md`, section 5.
The entry of the compiler, `KC-COMPILE`,
[checks the text](compiler/check.lisp) first. For a text with a fault it
returns a message that begins with `!` and says what is wrong, of which
`vm/compile.sh` prints the first line. Otherwise it returns what `KC-MAIN`
gives. The check finds a breach of any of these
rules, which could change what the program means:

* Every datum has the spelling of `spec/formats.md`. Only the layout is
  free, and `()` can stand for `NIL`, though not for a term or a list of
  variables.
* The word that begins an event means ACL2's event in the current package.
* `encapsulate` holds only local events and theorems besides signatures, and
  a local event outside it is a theorem, a theory or a book, since any other
  could count in ACL2. A local book stands before every attachment and serves
  proofs alone: nothing that it defines is part of the program.
* No `table` event sets ACL2's defaults, and a program has no axiom of its
  own, by which ACL2 could take the halves of an `mbe` for equal. ACL2 takes
  a program with an axiom. The check refuses it.
* A package is declared before its use, a second time only with the same
  imports, and `COMMON-LISP` and `KEYWORD` before every event of another kind.
  The imports of a package have distinct names in ascending order, but for
  those of ACL2's own package, which the initial world gives.
* In a body, every variable is bound, and every call of a function that has
  a definition has its number of arguments.
* A function has one definition. No definition gives another meaning to a
  name that ACL2 begins with, whether that names a function, a macro or
  anything else, or to a name of Common Lisp or a word such as `LET`.
* Only a function without a definition takes an attachment, none that ACL2
  begins with, though ACL2 allows it for some. No attachments lead in a
  circle. A signature begins with a list of the function and its arguments,
  as in `spec/formats.md`, section 4, and not with the name alone, as in an
  older form that ACL2 also takes. If attachments lead from a function with a
  signature or a `defchoose` to one that has a definition, a signature or a
  `defchoose`, both have the same number of arguments.
* The two functions of a single-threaded object belong to the object's own
  package. ACL2 also takes an object in a package that imports a symbol of
  such a name, and uses that symbol. The check refuses it.
* A setting of the program is a keyword and one value. The entry is a quoted
  name, and its function takes one argument, if it has a definition.
* The definitions of an event that declares them non-executable have the
  bodies that ACL2 stores, which stop when they are called. Those of an event
  in program mode have no `mbe`, of which ACL2 would run the executable half.

The check knows the names that ACL2 begins with from
`*BOYMOO-INITIAL-NAMES*`, a constant of `spec/ground.txt`, which
`vm/compile.sh` puts before every program with the rest of ACL2's library.
A text without the library lacks that constant. Then the check protects the
primitives, the names of Common Lisp and the functions that the library would
define. Such a text also gives its packages itself, which need not be those
of ACL2, and can have axioms. If it gives that constant itself, the check
takes it for ACL2's. The constant does not hold every name that ACL2 keeps
for itself. `LOOP$`, `LAMBDA$` and `WITH-LOCAL-STOBJ` are missing, and a
program that defines one of them is left to ACL2.

**Texts that ACL2 takes and Kestrel does not.** Core is a part of ACL2, and
ACL2 takes more than Core. The check refuses a `LET` with several variables
or with a declaration, a documentation string and an event `defthmd`, besides
what the rules above name. It does not refuse a call of a macro, or of a
function of ACL2 that neither the library nor the program defines, such as
`STRING-UPCASE`. ACL2 can give such a call a value. In Core macros are
expanded, and a function without a definition has no value
(`spec/language.md`, section 4), so here the program refuses at the call,
with status 1 and no result. `vm/compile.sh` warns of it only if every run
ends so. A program in ACL2 Light has no such calls: the translator expands
macros, and refuses a call of a function that it does not know.

**What is proved.** If the check finds no fault in a text and its program has
a result, then the module that `KC-COMPILE` returns gives that result. The
[theorem `KC-CORRECT`](proofs/used/README.md) says so for the compiler as
`vm/compile.sh` runs it, and further theorems say how what it returns begins,
that each function of a module keeps to its frame and that every call has its
number of arguments. The theorem takes the packages from ACL2's world, with
those that the text declares, as it is when ACL2 has loaded the text after its
own library. It gives a source text the meaning that some functions of the
compiler itself read from it, which its guide names. It is not proved that
the check finds every breach of the rules above.

The meaning of a program is the one that ACL2 gives it with guard checking
`:none` (`spec/language.md`, section 4). It is also assumed that the theorems
of the local books hold. A book with skipped proofs can state a falsehood, by
which ACL2 could take the halves of an `mbe` for equal and run the other one.

Whether ACL2 would admit the text is another question, and the check does not
answer it. It takes a text with a fault that does not change the meaning of
the definitions as they stand. Faults of this kind are, among others:

* calls of a function that neither ACL2 nor the program defines, with
  whatever arguments, at which the program refuses, and calls of one that is
  defined only later;
* a function with the name of a theorem, a macro, a constant or a
  single-threaded object of the program;
* an attachment to a function that no event introduces or that a `defchoose`
  introduces, one that does not meet the constraints, and one that leads to a
  function without a definition, at whose call the program refuses;
* what follows the function and its arguments in a signature;
* guards and other declarations, an option given twice, unused variables, and
  variables with the names of Common Lisp's constants;
* a `mutual-recursion` that is empty or whose definitions are independent;
* names of packages that ACL2 does not allow, and the values of settings of
  the program other than its entry;
* the contents of events that give no code, such as `defthm`, `defmacro` and
  the local events of `encapsulate`;
* definitions that do not end, and theorems that are not proved.

On 2026-12-24 `python3 -B vm/test-refusals.py` found 133 texts refused, each
with its message, and 49 accepted, 17 of them with a fault that is left to
ACL2. Without the library it found 111 refused and 23 accepted. It also
compiled the theories of x86-64 and WebAssembly in `isa/`, and four deep
programs.

The executable definitions and package declarations from `spec/ground.txt`
and `bootstrap/startup-library.lisp` precede the program. Proof events,
declarations, host targets and native heap limits contribute no
instructions.

The reader maps bytes one to one to Latin-1 characters, retaining string,
character and barred symbol contents. KC-THROUGH stops at a separator
when reading a plain symbol part. Inside quotes or bars it stops after
the matching unescaped delimiter. The reader resolves bare names with
the current package and its imports. Definitions from mutual recursion enter
the same index as single definitions. The last definition and last
attachment for a name prevail. Resolving a call follows the attachment
chain to its target. A missing target produces a trap after evaluation
of the arguments, including when that target is the entry.

The recursive byte scans, list reader and event loop have a depth
limit of one more than the input length. A nested call and the call on
the following elements each receive the remaining depth. Neither one
consumes the other's allowance. Each descends after a byte of progress
on well-formed text. The [reader proof](proofs/reader/README.md)
checks termination, the interpretation of a sequence of nested forms
with a witness for advancing spans, and the final world observed
at any function name. From the repository root,
`sh vm/proofs/reader/check.sh` checked these results on 2026-12-24.

KC-OP looks up a fully qualified Core name in the constant table
`*KC-OPS*`. The table is written out, one pair of a Core name and an
instruction name for each primitive. A lowercase name in Core retains its
enclosing bars.
Besides the strict primitives, Kestrel handles ASH, BINARY-LOGXOR,
CHAR, LENGTH, STRING-APPEND, STRING-APPEND-LST, STRING< and SUBSEQ
directly and uses the startup meanings of ZP, NTH and MV-NTH.

By the [specification](SPEC.md#primitives) an instruction gives what
ACL2's definition of its function gives, for all arguments. It makes only
the result, where the definitions on strings go through lists that take 16
bytes for each character. So the compiler does not compile the definition
that a text has of such a function. The check holds ACL2's in
`*KC-INSTRUCTIONS*` and refuses a text with another one. The functions that
these definitions call, such as STRING<-L in that of STRING<, are defined
in the library that precedes the program, and no program after it can
define them otherwise.

The following equations hold for all data, even outside the guards.
The [predicate book](lowering/predicates.statements) states them and
the [structured proofs](lowering/predicates.structured) use the
definitions in the startup theory. The compiled checker accepted them
with `sh vm/lowering/check.sh` on 2026-12-24.

| Core call | Kestrel value |
|---|---|
| `(eq x y)`, `(eql x y)`, `(= x y)` | `equal x y`, including for nonnumbers. |
| `(not x)`, `(null x)` | `equal x NIL`, where the constant NIL has operand −1. |
| `(atom x)`, `(endp x)` | `equal (consp x) NIL`, true for every atom. |

The same book proves the test for ZP and a common definition for
NTH and MV-NTH. Both return NIL on reaching an atom. At a cons,
both take the car unless the index is a positive integer, in which
case they subtract one and continue on the cdr. The [lowering
guide](lowering/README.md) explains how the test compares the proof
definition with the startup body.

IF selects one branch. RETURN-LAST with a quoted
MBE1-RAW marker compiles only the logical argument. Multiple results
are a proper list. MV-LET binds the producer once, then projects its
results through MV-NTH. A single STATE binding is a lambda application.
The compiler treats the two operations of a fieldless single-threaded
object as its equality test against NIL and a constructor returning NIL.

## Code generation

The [reader](compiler/reader.lisp) uses immutable binary trees to index
package imports, definitions, constants and functions. Eleven low bits
of a hash of the final ten characters select a bucket. Lookup then
compares full strings. A collision can increase lookup time and has no
effect on which record is selected.

The queue of referenced functions starts at the entry. Each first
reference gets the next index and appends the definition to the queue.
This handles cycles without expanding calls recursively. The constant
pool maps [complete records](compiler/data.lisp) to indices. A quoted list is built
from its tail toward its first element. For a cons, both child indices
are available before looking up or inserting the parent. Strings use
hexadecimal bytes and integers keep their decimal spelling. Package
records and import lists are included when some emitted instruction
needs package information.

For signed instruction operands, KC-PLACES visits powers of ten
from the largest applicable power down to ten. At each step the
unprinted remainder is less than ten times that power, so division
by the power needs at most nine subtractions. KC-DECIMAL adds the
remaining units digit, even if the entire number is zero.

The VM keeps the registers of one activation in a contiguous vector.
When [compiling an expression](compiler/lower.lisp), let **h** be the first register
available for temporary use. Every variable in scope denotes a source
operand below h. A negative source denotes a constant. Two properties
give the inductive contract for an expression whose evaluation succeeds.

* In value position, execution leaves registers below h unchanged and
  reaches the following instruction. The returned operand is at most h
  and denotes the value of the expression.
* In tail position, execution delivers that value to the original
  continuation. A tail transfer can use the entire current frame for
  its arguments, because the VM reads every source before replacing it.

A variable or quotation already has an operand. Arguments are compiled
left to right. When a result occupies the first free register, the next
argument starts one register higher. A call or primitive can therefore
reuse the initial h as its destination. Lambda applications bind those
same operand numbers to their formals. Their bodies run above the
argument registers and move any result above h back to h as needed.

For a value conditional, both branches start at the same h and leave
their result in h. The true branch jumps over the false branch.
In tail position both branches transfer control, so the join and the
jump disappear. The compiler computes forward targets from the starting
address and lengths of the fragments. The frame width is the maximum of the arity and
one more than any destination. There is no separate register allocation
or liveness pass.

## Relating the compiler to the models

The [frame and dispatch proofs](lowering/shape/README.md) check the
Core bodies of KC-SHAPE, KC-OP and KC-CALL. KY-WIDTH and KY-COVERS
establish the least width sufficient for the parameters and every
destination. KY-SOURCES shows that if the sources of each row fit
the width reached before that row, all sources fit the final width.
KY-PACKAGES identifies the flag used to decide whether to emit package
records. KZ-EQUATION gives the recursive equation of KC-TARGET
whenever the attachment chain reaches a final name in finitely many
hops. KZ-RESULT identifies this name for every sufficient bound on
the number of hops. The dispatch proof checks all three outcomes,
including the updated function table and exact operands of an
ordinary or tail call.

The [source statements](proofs/source.statements) give the Core bodies
of KC-BIND and KC-VALUES. KD-BIND equates the first with the binding
operation of the lambda model. KD-MV interprets the list built by the
second and equates it with evaluation of the argument list.
KD-BIND-ENV shows that resolving and binding the source operands
with KC-BIND and reading their values gives the same environment
as fetching all argument values before binding the formals.
In the [lambda model](lowering/lambda.statements), KL-LAMBDA-CORRECT
handles a lambda in value position with nested calls and conditionals
in the arguments and the body. It relates the value read from the
result operand to direct evaluation and proves that all registers
below the starting frontier retain their values. The model uses
a structural bound to reach each conditional in the syntax.

The [delivery statements](lowering/delivery.statements) give the Core
bodies of KC-MOVE and KC-RETURN. KC-JOIN and KC-RESULT describe their
effects on registers and continuations for tagged operands. The
[predicate statements](transfers/predicate.statements) give the Core
body of KC-PRIMITIVE. KE-ATOM, KE-NOT and KE-EQUAL prove that executing
its predicate expansions writes the required truth value and preserves
all lower registers.

The [formal parameter book](lowering/formals.statements) gives
KC-FORMALS with the startup helper ACONS renamed to KF-ACONS. The
compiler starts the index at zero. KF-PLACE gives the binding at
every position in the resulting table. In particular, if P is the
prefix of earlier formals, the next formal receives register `(LEN P)`.
KF-ARGUMENT shows that looking up the first occurrence of a name with
KS-FIND and applying MV-NTH at the resulting index selects the actual
argument at that position. The [reference entry theorem](reference/entry.statements)
KF-ENTRY proves that the reference VM reads that value in the callee
frame when given the corresponding tagged operands.

On 2026-12-24 the [entry test](lowering/entry-test.py) instantiated
that theorem for seven transfers. The checker accepted 42 equations
relating the emitted operand numbers and return instructions to the
arguments in the source, for arbitrary caller registers and pool.
It also accepted the [dispatcher example](lowering/README.md#a-dispatcher-with-four-exits)
relating all four paths to the source. A bounded interpreter reads the
signed instructions from the function table. KF-LEAF-CALL and
KF-LEAF-TAIL prove the effect of a transfer followed by a register
return. KF-EXACT gives the output and both costs of the complete
example with its entry function.
Run the test from the repository root with both VMs built.

```sh
python3 -B vm/lowering/entry-test.py
```

To compare the translated bodies and check the joint certificate, run
the following commands from the repository root. On 2026-12-24 both
joint books passed, the comparison matched the six translated compiler
definitions and the startup definition, and the checker accepted
twelve generated compiler fragments.

```sh
sh vm/check.sh
python3 -B vm/proofs/test.py
```

The [directory model](proofs/index.statements) routes each key through a
sequence of branch tables. KI-CORRECT proves that updating a key leaves
every other lookup unchanged, even for keys routed to the same bucket.
From the repository root, `python3 -B vm/proofs/index-test.py` compared
the compiler and model on all 2,048 paths on 2026-12-24. The native
program and both VMs agreed on 8,192 updates and 8,192 lookups per
directory. The test supplies matching branch tables.

The [implementation proof](lowering/README.md#the-compiler-directory)
states KX-LOOKUP directly for KC-GET and KC-PUT. It uses the Core
definitions of KC-PATH, KC-HASH and KC-INDEX with an arbitrary shift
function. KX-ID-CORRECT relates the updated list of keys, next free
index and subsequent lookup to the result of KP-PUT. KX-BOUNDARY
handles the transition between batches. From the repository root,
`sh vm/lowering/index/check.sh` checked these results and compared
the six compiler bodies and four startup definitions on 2026-12-24.

The [batch proof](lowering/schedule/README.md) connects the directory
to the order of emitted functions. KXS-PLAN asserts uniqueness of
names and agreement between every lookup and the corresponding
position. It holds for the entry and is preserved by each request,
each advance within a batch and each change of batch. KXS-SLOT
identifies the current function's assigned slot with the number
already emitted. KXS-EMIT verifies the order of each new block of
rows in the accumulator. From the repository root,
`sh vm/lowering/schedule/check.sh` checked these results and
compared the scheduling expressions with Core on 2026-12-24.

The [context proof](lowering/context/README.md) applies that
invariant inside compilation of expressions and argument lists.
KSC-RUN combines KC-TERM and KC-ARGS into one function with
a recursion depth bound. KSC-PRESERVE proves preservation of
KXS-PLAN at every finite depth. KSC-SLOT shows that the current
name still has the index of the next body to be emitted after
the expression has been compiled. From the repository root,
`sh vm/lowering/context/check.sh` checked these results and
compared the two bounded branches with the translated Core on
2026-12-24. The Light compiler has no cutoff here. The theorem about it
proves that a depth of three steps for each character of the text and
seven more suffices for every text without a fault
([guide](proofs/used/README.md#where-limits-stand-in-the-definitions)).

The [register proof](lowering/writes/README.md) checks both branches
of KSC-RUN for writes to live registers. KWR-WRITE-BOUND proves that
every writing instruction in an expression fragment has a destination
above every register below the starting frontier. This holds for
arbitrary environments and in both tail and value positions. From
the repository root, `sh vm/lowering/writes/check.sh` checked
this theorem on 2026-12-24.

The [image proof](lowering/image/README.md) applies KSC-CONTEXT
at each compiler step. KSG-STEP exposes each recursive invocation
of KC-FUNCTIONS as the next state, recording the names processed
so far. For any bounded traversal from the entry that reaches
KC-IMAGE, KSG-COUNT identifies the count argument with the length
of this list and relates the final directory lookup for any key
to its position. From the repository root,
`sh vm/lowering/image/check.sh` checked this theorem and
compared the step and starting arguments with Core on 2026-12-24.

The [progress theorem](lowering/progress/README.md) bounds the
number of scheduler steps whenever the number of completed bodies
is bounded. A pending run with p completed bodies has taken at most
2p + 1 steps. From the repository root,
`sh vm/lowering/progress/check.sh` checked this theorem on
2026-12-24. An upper bound on p derived from the source program
would give a sufficient number of scheduler steps.

The [joint check](lowering/image/README.md#checking-the-structural-results-together)
combines these structural results with concrete definitions of
KC-BIND, KC-VALUES, KC-FORMALS and KC-SHAPE. On 2026-12-24 the
compiled checker accepted this book with `sh vm/lowering/image/joint.sh`
from the repository root.

The following invariants explain how the
[lowering books](lowering/README.md) fit the compiler. See the
[theorem about the compiler](proofs/used/README.md)
for the hypotheses on their use.

* **Reading and binding.** Each source name is a string with a package
  prefix. Even the symbol NIL has a string spelling. This leaves Lisp
  NIL free as the auxiliary formal for the producer in KC-LET.
  At a primitive or missing entry, a wrapper with one input variable
  makes an ordinary tail call to the target. That call must lower to
  a primitive operation or a trap without queuing a call to the wrapper.
* **Constant indices.** The count in KC-ID must equal the length of
  the corresponding list in the pool model. For the abstract tree,
  [KQ-DIRECTORY](lowering/directory.statements) proves that each
  request returns the pool index and preserves agreement between
  the tree and the list at any key where they agree. The two
  structures must agree at the requested key too. NIL and T
  have reserved indices 0 and 1 and need no tree entries. After
  compiling the true arm of an IF, the false arm receives the enlarged
  tables. Stability of old indices is needed even though execution
  takes only one arm.
* **Function indices.** List the completed functions in emission order,
  followed by the remaining names in the current batch, followed by
  newly requested names in insertion order. This list must equal the
  sequence of first requests in the linking model. [KQ-BATCH](lowering/link.statements)
  proves that splitting a request sequence into batches preserves
  the model's final table. To relate KSG-COUNT to the final executable
  image, show that each body corresponds to its name and that both
  serialization and loading preserve the position of every body.
* **Offsets and widths.** An instruction's address counts rows from
  the start of its function body. The conditional proof uses skips
  measured from the instruction after the jump. The skip corresponding
  to a target at address T from a jump at J is therefore T − J − 1.
  To apply the width theorem to generated code, show that each
  register source is a formal or has been written along every path
  reaching that instruction.

## Evidence and limits

From the repository root, the following commands checked the compiler
on 2026-12-24. The test inspected the structure of the modules for
27 Core programs. On their 39 inputs, all four local targets and the
reference machine matched the output bytes and exit status of native code
and agreed on both cost measures.
These cases include refusals, hidden packages, attachments and
multiple results. One program reads all 256 byte values as character
literals, a single string and one symbol name between bars. It also
reads the entire plain symbol alphabet and calls a function whose
barred name spells a VM mnemonic. Another joins and compares every pair
of 17 values, of which eight are strings, and joins lists that hold other
values or end in an atom.

The projection case uses 81 function names with
the same hash. Each of three arguments can be a variable, literal or
computed expression, and a lambda can select any one of the three
while permuting the variable names. The test also checks the uniqueness
of pool records, first-use order of function indices, frame widths,
argument counts, branch targets and definite assignment. It checks
each source against the width reached before its row and compares
all 49 primitive table entries in the translated compiler with a table
of its own.

```sh
python3 -B vm/test-compiler.py --run --reference
python3 -B vm/tools/size.py vm/compiler/*.lisp
python3 -B vm/tools/count.py vm/compile.sh
```

On 2026-12-24 the commands measured 45,813 canonical bytes of ACL2 Light
and 1,562 bytes of shell. Without `--run` the test compares just the
reference machine and native code.

The [mixed binding example](lowering/bindings.md) exercises all
216 triples of six argument forms with eight input strings. It
combines conditional expressions, lambda applications, multiple
results and calls in both tail and value positions. The test checks
the expected output bytes, instruction count and peak space against
formulas derived from the instruction paths.

The test gives `compiler/test-symbols.txt` four inputs. On 2026-12-24
the case that interns 4,000 names and checks their identities took
120,015 instructions with a peak of 480,096 bytes on all four targets.
The other inputs check package imports and witnesses and require
both operations to refuse a hidden package.

To apply just the structural checks to existing compiler output, run the
following from the repository root after the compiler test above and the
self-compilation example below. On 2026-12-24 all 28 modules passed.

```sh
python3 -B vm/test-compiler.py --modules-only \
    build/vm/compiler-tests/*.vm build/vm/self/compiler.vm
```

The [lowering proofs](lowering/README.md) address the construction
of quoted data, the stability of function indices, predicate equations,
lambda bindings and certificates for strict calls. The
[expression proofs](proofs/README.md) address the register discipline.
The [theorem about the compiler](proofs/used/README.md) goes from the
text through the equations of KC-MAIN to the execution of the
serialized module.
The Light adapter relies on the translator. Compilation also assumes
the correctness of the Boymoo toolchain used to build the compiler
and is subject to host stack and heap limits.

### Compiling the compiler

Run `sh vm/test-self.sh` from the repository root. The test
translates the compiler books to one Core program and compiles that with
the compiler of the bootstrap. The result must be the module that the
bootstrap began with, which the [first compiler](bootstrap/compile.gamma)
made. The test then compiles that module to a standalone executable for
each target that runs here. Each one must recompile its own startup world
and program to the same module, and their reports must agree. Last,
Boymoo's own compiler makes a native compiler from the same books, which
must write the same module. On 2026-12-24 the Core program occupied
167,087 bytes and the module 65,358 bytes. Each executable produced
that identical module in 95,065,255 instructions with a peak of
8,390,312 bytes.

### Compiling other programs as a guest

The [hosted compiler test](test-hosted.sh) runs standalone builds of
the compiler for each target that runs here. It gives each the programs of `vm/test-compiler.py`, with the
startup world that the build script supplies. The test compares each
module byte for byte with that of the compiler of the bootstrap. It
also compares the cost reports for each compilation.

Run the following from the repository root after the compiler test and
the self-test. On 2026-12-24 the executables for the four targets that run
on Linux reproduced the 27 modules. Each counted 1,859,951,546 instructions
over the compilations, with a maximum peak of 8,497,152 bytes. These costs
count compilation only.

```sh
sh vm/test-hosted.sh
```

### Compiling the checker

The following commands exercise a Core program that reads and checks
proofs. Run them from the repository root with both VMs and
build tools available.

```sh
sh vm/check.sh
sh vm/test-checker.sh --fast
awk '/^fn / {f += 1; n += $4} END {print f, n}' build/vm/checker/checker.vm
```

On 2026-12-24 the module contained 508 functions and 6,617 instructions.
Both VMs returned the same verdict as `build/compiler/checker` on
each input and agreed on the counts. The test frames the statements
and proof certificates together with the structured prelude. Each joint
book includes its dependencies once. The test requires acceptance
of the constant pool, compiler and resource certificates and rejection
of the pool proof with its last certificate omitted.

### Running the two bootstrap compilers

The [bootstrap test](test-bootstrap.sh) translates a small Light
function to Core and compiles that Core to a native executable. Both
translators are themselves Core programs compiled to Kestrel. The test
compares the output of each translation byte for byte with that of the
corresponding native compiler. It then runs the matching executable on
the empty string and on a string containing a zero byte and byte 255.

Run `sh vm/test-bootstrap.sh --fast` from the repository root with
the bootstrap products and both VMs available. On x86-64 Linux on
2026-12-24 both VMs produced the native output bytes and agreed on
the counts. The generated executable passed both input tests. Omit
`--fast` to run this test or the checker test with just the reference VM.

| Translator | Functions | Module instructions | Output bytes | Executed instructions | Peak bytes |
|---|---:|---:|---:|---:|---:|
| Light to Core | 527 | 7,355 | 295 | 5,184,518 | 5,476,656 |
| Core to native | 1,153 | 25,707 | 506,840 | 82,331,999 | 9,163,608 |

### Proving and checking a theorem

The [prover test](test-prover.sh) requires the exported prover program
in `build/compiler/prover-build/prover.input` and the executable
`build/compiler/prover`. Run the following from the repository root.

```sh
sh vm/check.sh
sh vm/test-checker.sh --fast
sh vm/test-prover.sh --fast
python3 -B vm/test-compiler.py --modules-only build/vm/prover/prover.vm
```

The example defines a function that takes the car of a pair of its
arguments, then asks the prover to show that this returns its first
argument. On 2026-12-24 the compiler translated 62,351,645 bytes of
Core to a 9,951,080-byte module with 17,555 functions and 698,265
instructions. The structural checks passed. Both VMs produced the
same 215 certificate bytes as the native prover. The native checker
and the checker running on each VM accepted them. Both VMs reported
the following counts.

| Program | Executed instructions | Peak bytes |
|---|---:|---:|
| Prover | 20,534,346 | 7,865,144 |
| Checker | 19,663,780 | 6,802,552 |

This test, the checker test and the bootstrap test also build each
program as an executable for the present machine, which must give the same
output, instruction count and peak. On 2026-12-24 all three passed on
x86-64 Linux.
