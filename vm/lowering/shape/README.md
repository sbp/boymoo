# Frame widths and dispatching calls

These two books check parts of the compiler reached after compiling
the arguments of a call. The [comparison](compare.py) reads the Core
translation of the four compiler books and the startup library. It
compares the formal parameters and bodies with those used for the
proofs, allowing three changes of function name. KA-HIGH stands for
MAX, KX-ASSOC for ASSOC-EQUAL and KZ-APPEND for BINARY-APPEND.

## Register and package requirements

The [frame book](frame.statements) uses the compiler's KC-SHAPE.
Its inputs are the instruction list C, a starting width W and a
package flag U. A function starts with one register per parameter.
The result holds the width and the updated flag. The
[proof](frame.structured) uses KA-HIGH from `account/sample` and
the order lemmas for KD-LE from `reference/priority` under `vm`.
On numbers, KD-LE means less than or equal.

A writing instruction with destination D requires at least D + 1
slots because registers start at zero. The other instructions are
`ret`, `trap`, `brnil`, `jmp` and `tail`. KY-FITS C B checks that
B meets every writing instruction's requirement.

* **KY-WIDTH** proves that the computed width is at most B exactly
  when W is at most B and KY-FITS C B holds.
* **KY-COVERS** proves that the computed width meets those bounds
  itself. Hence it is the least width sufficient for the parameters
  and every destination. Both results require W to be a number.
* **KY-PACKAGES** identifies the result's second field. If U is
  non-NIL the field remains U. Otherwise the first `intern`,
  `imports`, `witness` or `symbolpackage` supplies the nonempty suffix
  returned by MEMBER-EQUAL on the opcode list. If none occurs the
  field stays NIL.
* **KY-SOURCES** proves that each nonnegative source fits the final
  width if it fits the width attained just before its row. KY-CHECK
  makes one pass, either updating the width at each writing row or
  testing every source against a fixed width. KY-INPUTS distinguishes
  an ordinary call's destination and target from its argument list.
  A tail transfer has only the target before its arguments. The
  condition concerns the number of registers, independent of which
  paths execute a particular write. Proving that every generated
  module meets the condition and that all its reads are initialized
  requires further work.

## Dispatch

The [dispatch book](dispatch.statements) contains the translated
KC-OP table and KC-CALL. The comparison also checks the definitions
of KC-PRIMITIVE and KC-RETURN from the predicate and delivery books.
KC-TARGET follows the list of attachments, consulting the first
association for each name until a name has no attachment.

KZ-WALK takes a list P as a bound. Each link consumes one element,
regardless of its value. When a name is unattached, KZ-WALK returns
a singleton containing that name. If it encounters another link after
using the last element, it returns NIL. The executable has no such
bound. The [proof](dispatch.structured) supplies a total logical
definition and checks the executable's recursive equation on the
part of its domain reached by successful walks.

* **KZ-STABLE** shows that two successful walks agree for any two
  bounds. The choice function KZ-PATH selects a successful bound
  whenever one exists.
* **KZ-RESULT** identifies the result of the logical KC-TARGET with
  the final name reached under *any* successful bound.
* **KZ-EQUATION** derives the defining equation, provided some P
  works. The comparison checks the parameters and right hand side
  against the translated executable. On a hit, the proof uses the
  tail of P for the recursive call. An input that enters a cycle
  admits no such P. There is no termination claim on cycles.

The following results apply once a name resolves to F. Different
source names may resolve to the same target.

* **KZ-PRIMITIVE** proves that a recognized target emits the
  primitive fragment followed by the return fragment, empty in value
  position. The result uses register H and leaves both tables unchanged.
* **KZ-TRAP** covers a target absent from both the primitive table and
  the definitions. It emits just `trap` and leaves the tables alone.
  The arguments have already been compiled when KC-CALL starts.
* **KZ-TRANSFER** covers a nonprimitive target with a definition.
  The function table must satisfy the hypotheses of
  KX-ID-CORRECT in `vm/lowering/index/id.statements`. The
  returned register is H.
  The single row is `call H I` or `tail I`, followed by the unchanged
  source operands. The pool remains unchanged. KZ-VIEW reads I back
  from that row and records it with the list of function keys, the next
  free index and a fresh lookup of an arbitrary key K. These four
  observations equal those predicted by KP-PUT on the list of keys.
  The calculation covers repeated requests and first requests.

KZ-TRANSFER allows K to equal F. The reader in `vm/proofs/reader`
checks how attachments are built. The proofs in `vm/proofs/functions`
relate names to indices, and the theorems in `vm/proofs/used/strings.statements`
connect the compiler's three string operations to their ACL2 definitions.

## Reproduction

Run these commands from the repository root with the Light translator
and both VMs built. On 2026-12-24 the comparison matched seven
definitions and one conditional equation. The native checker and the
guests on the Light reference machine, the host target and the fixed
machine accepted both certificates. All three guests reported the same
costs. Sizes are canonical bytes.

```sh
sh vm/lowering/shape/check.sh
sh vm/test-checker.sh --fast --shape-proofs
```

| Book | Source | Source with dependencies | Certificate with dependencies | Guest instructions | Guest peak bytes |
|---|---:|---:|---:|---:|---:|
| Frame | 10,813 | 63,652 | 62,344 | 35,286,118 | 8,389,248 |
| Dispatch | 10,602 | 88,632 | 89,896 | 46,171,543 | 8,389,216 |
