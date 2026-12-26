# Loading the emitted function table

Run the following command at the repository root with the compiled
Boymoo tools.

```
sh vm/proofs/functions/check.sh
```

On 2026-12-24 the checker accepted the combined book with its startup
audit. The command measured 422,360 canonical source bytes including
dependencies, 439,261 certificate bytes and 22,655 startup certificate
bytes. The joint selection supplies the compiler's scheduling,
expression and frame equations. The serialization book supplies the
directory, constant compiler and image writer. The combined check
substitutes these actual definitions for the abstract directory and
pool operations in the joint selection.

## Result

Suppose the scheduler reaches an image.

```lisp
(equal (ksg-run n (ksg-start j w ps) depth)
       (ksg-image pool packages count acc u p))
```

Here `n` is a list of scheduler steps, `j` is the entry name, `w` is
the world, `ps` is its package table and `depth` bounds expression
compilation. The result gives the pool, retained packages, number of
functions, reverse row accumulator, final directory and list of
processed names. Put `text = (kc-image pool packages count acc)`.

Under the two premises below, `KFI-COUNT` proves that loading `text`
produces exactly `count` functions. For every name `k`, `KFI-DELIVER`
proves the following equation.

```lisp
(equal (kfi-by-index (kx-find k u) (kfi-functions text))
       (kfi-by-name k (kfi-log n j w ps depth)))
```

The left side uses the final directory index and the emitted bytes.
The right side records the functions in the order in which the
scheduler processes names. Each record contains the arity, the
width computed by `KC-SHAPE` and the complete row list from
`KSC-RUN` in instruction order. An absent key gives NIL.

* `KFI-STEPS` requires the generated body at each scheduling step
  to be a proper list of instructions. Every row must have a string
  opcode other than `"fn"`, with integer operands. The opcode is
  nonempty and contains no space or line feed. A writing row has a
  destination operand.
* `KFI-DATA` requires the pool after processing packages to have a
  correct count and one line per key. It requires the package
  declarations to have two string fields followed by integers.
  `KFP-DATA` discharges this premise from `KCV-GOOD` on the incoming
  pool and `KFP-LEXICAL` on the package list. The latter requires
  string names, integer flags and lexically valid import tokens.

The theorem concerns a finite scheduler run. It does not derive a
sufficient expression depth or prove that scheduling reaches an image.
The joint selection leaves `KC-LET` abstract. Source evaluation,
the validity of branch targets and source operands, and execution
of the loaded functions are separate obligations.

## How the proof fits together

1. `blocks` proves that scanning the reverse accumulator gathers a
   function body in its original instruction order. A header consumes
   the body if its declared length agrees. The writer preserves typed
   rows and the frame width is an integer.
2. `lookup` relates numeric lookup in the table to name lookup in a
   history of name and function pairs. Existing indices are distinct
   from the next index.
3. `schedule` matches one `KSG-STEP` with extending the history for a
   function, changing batches, refusing, or finishing the image.
   `history` iterates the invariant over the scheduler.
4. `delivery` applies `KSG-COUNT` to obtain the function count and
   directory correspondence. `KSI-IMAGE` then supplies the actual
   rows decoded from the image string, so the index theorem applies
   directly to that string.
5. `packages` and `imports` prove that `KC-PACKAGE-ROWS` preserves
   the pool invariant and all previously allocated operands.
   `KFP-PACKAGES-CORRECT` reads the keys and package rows from the
   emitted string and recovers the decoded names, visibility flags
   and import lists in the order of the supplied records. It uses
   the same symbol table as the constant proof.

## Integrated context

```
sh vm/proofs/functions/context.sh
```

On 2026-12-24 this command checked the same conclusions together
with the reader, concrete binding expansion, expression, physical
lowering and constant-use proofs. The combined files measured 768,286
canonical source bytes, 735,571 certificate bytes and 23,505 startup
certificate bytes. These sizes include overlapping dependencies with
the first command and should be counted separately.

The command accepts extra proof stems as arguments. Set `KFI_CONTEXT`
to a directory under the build tree to isolate the result. The files
in that directory are `context.statements`, `context.structured`,
`context.proofs`, `reader/kernel.statements` and `reader/kernel.proofs`.

## Directory and instruction validity

```
sh vm/proofs/functions/validity.sh
```

On 2026-12-24 this command checked 1,265,791 canonical source bytes
and 1,459,399 certificate bytes including startup. It includes the
module execution proof, the directory and all the
instruction validity lemmas in one context. Set `KFX_CONTEXT` to
choose a separate build directory.

`KFD-DIRECTORY` records each selected body with its entry environment,
compilation context and numeric index. Each cons in the step bound
`n` supplies the operand map for a possible definition.
`KFD-MODULE-EQUAL` proves that projecting the decoded records to
indices and bodies gives exactly `KHB-EMIT` of this directory under
the hypotheses of `KFI-DELIVER`. `KFD-LOOKUP` specializes the result
to a lookup at any index.

`KFX-STEPS` discharges the instruction premise of that theorem.

```lisp
(implies (khb-all (kfd-directory n j w ps depth))
         (kfi-steps n (ksg-start j w ps) depth))
```

The proof has two parts.

* `KFT-GENERATE` tracks integer operands in the environment,
  next register and program counter. It proves row formation for
  every expression whose resolved operators obey `KFT-OP`.
  `KFT-LOWER` uses `KLV-CORRESPOND` to transfer the result to
  `KSC-RUN`. `KFT-STEPS` applies this result to all the selected
  definitions.
* `KFX-PRIMITIVE` checks the compiler's opcode table by equality
  with the table in `KC-OP`. `KFX-ID` identifies function identifiers
  with integer positions in the queue. `KFX-PLAN` propagates these
  facts through resolution, including the expansions of `atom` and
  `not`. `KFX-PROGRAM` establishes the required operator condition for
  every record, without a premise on the input syntax.

This result concerns the types and boundaries of serialized fields.
The frame theorem below bounds the registers used by each body.

## Calls and source names

```
sh vm/proofs/functions/linking.sh
```

On 2026-12-24 the checker accepted 1,352,196 canonical source bytes
and 1,529,664 certificate bytes including startup. This command uses
the concrete attachment traversal in the reader proof.
The extra books describe the link between source calls, the local
function numbers during compilation and the final function directory.
Set `KFR_CONTEXT` to choose a separate build directory.

* `KFN-COMPLETE` takes the successful scheduler equation above and
  proves `KFN-MATCH` between the generated directory and the reverse
  list of processed names. It determines the number, formals, body,
  world and compilation depth of every record.
* `KFR-COMPLETE` also assumes `KHB-ALL` for the generated directory.
  For each user call in each expression it proves that the number
  returned by `KC-ID` equals the lookup of that call's target in
  the final directory. The name used for lookup is the result of
  following attachments. The rule applies to calls under both
  branches, within argument lists and within binding expansions.
* `KFR-ENTRY` gives index zero to the entry name under the same
  hypotheses.

The invariant `KFR-BEFORE` says that each key already present
retains its value as the directory grows. `KFR-FLOW` proves that
this holds during expression resolution and that any further
extension supplies the same answers at all the call sites just
resolved. `KLV-CONTEXT` connects the resulting table to the
compiler's actual output. `KFR-SCAN` then propagates the final
directory through the finite schedule, including changes of batch.

## Frame widths

```
sh vm/proofs/functions/frames.sh
```

On 2026-12-24 the checker accepted 1,644,417 canonical source bytes
and 1,835,118 certificate bytes including startup. This command
extends the source entry proof in `reader/scope.sh`.
Set `KFW_CONTEXT` to choose a separate build directory.
The final theorem is

```lisp
(implies (kri-given n d s w q)
         (kfw-table (kfi-functions (krd-main n d s))))
```

`KFW-SOURCE` applies to every function decoded from the image,
including functions on paths never taken. Each `KFW-RECORD` contains
the width computed by `KC-SHAPE` on its arity and body.
`KFW-MINIMUM` proves that this is the least width covering both the
arguments and all destinations. The arity is a nonnegative integer.
The width and all operands are integers. `KWR-CODE` gives a lower
bound of the arity on every destination, protecting all parameter
slots. `KY-CHECK` holds at that fixed width
for every source operand. It permits a negative operand to refer
to the constant pool. Validity of those references belongs to the
constant proof.

`KFW-GENERATE` proves the read bound by induction on the expression.
Its hypotheses require the initial operand map and the writes in
the fragment to fit the chosen width. A non-tail result or argument
list also fits, so subsequent reads are safe. When a move is elided,
the proof uses the bound on the source of the move. For a conditional
it checks both arms. `KFW-BOUND` transfers this result to `KSC-RUN`.
`KFW-WIDTH` removes the incoming package-use flag from the calculation
of the width. `KFW-LOG` and `KFW-MODULE` then transfer the record
invariant from individual bodies to the scheduled functions and
finally to the decoded table.

## Control flow

The same record invariant includes `KFC-LEGAL`. From address zero,
every `brnil` and `jmp` target occurs in the suffix strictly after
the branch. The body is nonempty and ends in `ret`, `tail` or
`trap`. This also keeps every possible fall-through and ordinary
call continuation inside the function.

`KFC-GENERATE` proves a stronger property for fragments starting at
any numeric address. A non-tail fragment may target the address
immediately after its code, allowing even an empty conditional arm.
`KFC-JOIN` shows how such targets are preserved when more code
follows. When the result must be a complete tail fragment, the
continuation is nonempty and its final instruction terminates or
transfers control. `KFC-CHOICE` accounts for the extra jump in the
non-tail layout. `KFC-FUNCTION` applies the result to the rows of
the actual translator within limits.

## Calls, arity and package use

```
sh vm/proofs/functions/packages.sh
```

On 2026-12-24 the checker accepted 1,947,970 canonical source bytes
and 2,170,321 certificate bytes including startup. This command extends
the entry theorem and the direct primitive proof with the call site
and omission results. Set `KFO_CONTEXT` to choose a separate build
directory.

```lisp
(implies (kut-given n d s w p q)
         (equal (kfa-out (kfi-functions (kc-main s)))
                (kfa-input (kut-program w p v))))
```

In `KFA-MAIN` both sides are lists in reverse function index order.
Each element contains the declared arity and all call sites of the
function. A site gives the user flag, the target number or opcode
and the number of actuals. It records both ordinary and tail calls.
The order is the order of the rows, including both arms of every
conditional, whether visited or skipped. Traps have no target.
`KFA-TERMS` uses resolved source expressions with literal values.
It traverses actual arguments before the call. `KFA-CODE` reads
only the decoded instruction fields. `KFA-GENERATE` proves that
these traversals agree. `KFA-DIRECTORY` and `KFA-LOG` connect each
function with its position in the two lists.

`KFA-VALID` requires one argument at index zero. For user calls it
looks up the target in that same list and checks the length of the
argument vector against the declared arity. For primitives it uses
the table of arities in `KFA-OPCOUNT`. The table gives `join` one
argument and `append` and `stringlt` two. Missing targets and unknown
opcodes have arity NIL, distinct from every argument count.
`KFA-ARITIES` proves that this check has exactly the same result
on the source and on the emitted image. The premise `KUT-GIVEN`
does not require that every source call have the correct arity.

`KFO-SIMPLE` relates the package-use flag of `KC-SHAPE` to the
four opcodes `intern`, `imports`, `witness` and `symbolpackage`.
`KFO-LOG` proves that when a nonempty source package table was
omitted, no call site in the scheduled definitions can inspect it.
`KQB-OMITTED` concludes that if the decoded package environment
differs from the source environment, the complete resolved
program contains no such call. This covers calls in never-taken
branches and in all transitively scheduled functions.

`KFE-NAME` specializes the result to a single definition. For any
name F discovered in P, numeric lookup at its slot in the decoded
image has arity equal to the number of formals of `KUT-DEF F W`.
`KFE-FIRST` uses the refusal test on the first scheduler step to
derive arity one at entry. `KFE-ENTRY` transfers this to function
zero of the image. This conclusion requires only `KUT-GIVEN`.

`KC-ARITIES` in the [theorem's guide](../used/README.md) gives the
result for every module that the compiler returns for a text without a
fault. Its proof uses these books.

### Executing the static checks

Run the following command after the proof check and a complete
module build.

```
python3 -B vm/proofs/functions/test-layout.py
```

The test extracts the definitions needed by `KFI-FUNCTIONS`,
`KFW-TABLE`, `KFA-OUT` and `KFA-VALID` from the checked book
and compiles them with `build/compiler/compiler-2`. It reads each
module as data. It does not interpret any module's instructions.
The checker is for these invariants on compiler output. It does
not test all format rules for arbitrary untrusted modules.

On 2026-12-24 this command compiled 62 definitions and accepted the 27
modules that `python3 -B vm/test-compiler.py` leaves on disk. Six small
examples passed, including mutually recursive calls, a zero-argument
callee, a conditional return and a sequence of `join`, `append` and
`stringlt`. For each of these three instructions the check rejected
one operand too few and one too many. The other thirteen examples
also failed the expected check. They cover incorrect arities even
in skipped branches, a missing target, an out-of-range read, a
nonminimal frame, a write to a parameter, invalid targets for
compiler branches and a call without a continuation.
