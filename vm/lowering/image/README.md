# Counting functions at the image boundary

The compiler's KC-FUNCTIONS consumes a batch of names, compiles
each body and gathers another batch. KC-IMAGE receives the resulting
function count and the accumulated rows. The [statements](image.statements)
and [proofs](image.structured) relate this count and all lookups in the
directory to the list of names processed by a bounded execution.

## Exposing calls

KSG-STEP takes the arguments of KC-FUNCTIONS and two extra arguments.
DEPTH is the bound for KSC-RUN, the recursion over expressions in
`vm/lowering/context`. P lists the names processed so far,
newest first. KSG-STEP returns one of three states.

* KSG-CALL carries the next arguments of KC-FUNCTIONS. When the
  step compiles a body it also puts the name on P. A change of batch
  leaves P alone.
* KSG-IMAGE carries the arguments to KC-IMAGE together with the
  directory and P.
* NIL is the result of refusing an entry with the wrong arity.

KSG-ADVANCE runs KSG-STEP on a pending call and leaves either exit
alone. KSG-RUN takes one advance per element of its first argument N.
N limits the number of scheduler steps. DEPTH limits recursion inside
a step. Neither bound occurs in the executable.

The [comparison](compare.py) reads the Core translation of
KC-FUNCTIONS. It passes both additional arguments through each lambda,
calls KSC-RUN for KC-TERM, and exposes the recursive calls and the
call of KC-IMAGE as above. It compares all parameters and the resulting
body with KSG-STEP. It checks the initial arguments supplied by KC-MAIN
for a given resolved entry, and checks startup helpers with different
names. KSG-NE and KSG-HIDE stand for /= and HIDE. KXS-REV and
KXS-REVERSE stand for REVAPPEND and REVERSE.

The proof allows arbitrary results for KC-FORMALS and KC-SHAPE.
It uses KSC-CONTEXT for the directory produced by compiling an
expression. This allows the same freedom for the helpers listed
in `vm/lowering/context/README.md`.

## Invariant and result

KSG-OK tests a state for a given key K. For a pending call it
requires KXS-PLAN, the directory invariant in
`vm/lowering/schedule`. For KSG-IMAGE it requires the count
and lookup equalities below. An arity refusal imposes no requirement.

* **KSG-NEXT** proves that a step on pending arguments satisfying
  KXS-PLAN produces a state satisfying KSG-OK. This covers compiling
  a body with any pattern of nested requests, changing batches,
  passing the function count to KC-IMAGE and refusing an entry.
* **KSG-ITERATE** preserves KSG-OK at every step bound.
  **KSG-ENTRY** establishes it from a single entry at index zero,
  the initial constant pool and an empty accumulator.
* **KSG-COUNT** applies when KSG-RUN reaches KSG-IMAGE. The count
  passed to the image writer is LEN P. For any key K, lookup in the
  final directory gives KQ-SLOT K P. This is its index counted from
  the right starting at zero, or NIL when absent.

The theorem is conditional on reaching the image state. A separate
scheduler theorem in `vm/lowering/progress` supplies a step
bound given a bound on the number of processed names. For a text without
a fault, `KCF-FINISHES` in the
[theorem's book](../../proofs/used/README.md#where-limits-stand-in-the-definitions)
gives a number of steps and a depth that suffice. The encoding of the
instructions and serialization are justified in `vm/proofs/serialization`,
and the module loader remains to be proved.

## Reproduction

From the repository root with the Light translator and both VMs
built, run the following commands. On 2026-12-24 the Core comparisons
passed and the native checker and all three guest checkers accepted the
certificate.

```sh
sh vm/lowering/image/check.sh
sh vm/test-checker.sh --fast --image-proofs
```

The additional statements and proof occupy 11,944 canonical bytes. With
dependencies the source occupies 133,718 bytes and the certificate
occupies 138,515 bytes. On 2026-12-24 each guest reported 68,999,117
instructions and a peak of 8,389,960 bytes.

## Checking the dependencies of one result

The [dependency audit](audit.py) starts with one or more event
names. For every selected name it retains the declaration, proof and
termination argument when present, then adds any event names these
mention. It copies whole events in their original order and asks the
checker to verify the result with an empty library. A name match can
retain unnecessary events, so the size is an upper bound on the
material needed for this result.

Run this command from the repository root after the check above.
On 2026-12-24 the checker accepted the selected book. It contained
91 of the 239 statement events and 100 of the 265 proof events,
occupying 58,217 canonical source bytes. Its certificate occupied
59,214 canonical bytes. The selected events are already included
in the full sizes above.

```sh
python3 -B vm/lowering/image/audit.py build/vm/lowering/image/image KSG-COUNT
```

## Checking the structural results together

The [joint check](joint.sh) selects events from the expression,
directory, scheduling, frame, dispatch and register proofs. In this
book KC-BIND, KC-VALUES, KC-FORMALS and KC-SHAPE have the compiler's
definitions. The same definitions govern both KSG-RUN and KSC-RUN.
The shift KX-SHIFT, the transformation KC-LET and the constant pool
operation KC-CONSTANT still allow arbitrary results. KC-TARGET uses
a choice of path with a proof of the recursive equation for terminating
attachment chains.

The selected conclusions cover the following parts of compilation.

| Theorems | Conclusion |
|---|---|
| KSG-COUNT | A reached image has the expected count and directory indices. |
| KWR-WRITE-BOUND | Every register destination in a compiled expression is above any register below the temporary boundary. |
| KY-WIDTH, KY-COVERS | The frame width is the least one that covers parameters and destinations. |
| KY-SOURCES | A check of the source operands against each successive width suffices for the final width. |
| KY-PACKAGES | The package flag retains the first evidence that a package operation occurs. |
| KZ-EQUATION, KZ-PRIMITIVE, KZ-TRANSFER | For resolved primitive and defined targets, the call compiler chooses the specified expansion or transfer and updates the directory accordingly. |

On 2026-12-24, run from the repository root,
`sh vm/lowering/image/joint.sh` checked 139 statement events
and 193 structured proof events with an empty library. The checker
accepted the certificate. The 28,580 statement bytes and 77,524
proof source bytes give 106,104 canonical source bytes including
dependencies. The certificate occupies 119,537 canonical bytes.
These are selected events already counted in the individual books.
The check produces `build/vm/lowering/joint/joint-audit.statements`
and files with the same stem ending in `.structured` and `.proofs`.

## Checking changes to the conclusions

After the image, write and progress checks, run the following
[negative test](negative.py) from the repository root.

```sh
sh vm/lowering/image/check.sh
sh vm/lowering/writes/check.sh
sh vm/lowering/progress/check.sh
python3 -B vm/lowering/image/negative.py
```

On 2026-12-24 the compiled checker accepted the three certificates
and rejected each one after the test changed its statement in memory.
For KWR-WRITE-BOUND the change requires every destination to be
strictly greater than the temporary boundary. For KSP-PROGRESS it
adds two units to the elapsed count. For KSG-COUNT it increases
the claimed number of functions by one. The certificates stay fixed.
