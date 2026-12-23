# Which registers can a fragment write?

The compiler uses H as the first register available for temporary
values. The [statements](writes.statements) and [proofs](writes.structured)
concern the instruction rows emitted by KSC-RUN, the bounded version of
KC-TERM and KC-ARGS in `vm/lowering/context`. They apply to value
and tail positions and to both arms of a conditional, including rows
that will never execute.

## A protected register

Fix a register number I below H. KWR-ROW allows an instruction when
its second field is greater than I or when it does not write a register.
The instructions without a destination are `ret`, `trap`, `brnil`,
`jmp` and `tail`. The check concerns the destination in the current
frame. A transfer can change the active frame. It does not by itself
give a theorem about the callee or about execution.

KWR-CODE checks every row of a list. KWR-BOTH checks this property
of the code returned for an argument list and requires the next
available register to remain greater than I.

* **KWR-CALL** covers the result of dispatch, including primitive
  expansion. A primitive writes H, including both instructions used
  for the atom test. An ordinary call can write H on return. A tail
  transfer and a trap have no destination.
* **KWR-LIST** handles the list of arguments. Each argument can
  increase the first available register by one or leave it unchanged.
  The proof carries the bound through the rest of the list.
* **KWR-EXPRESSION** handles the body of KC-TERM. For a lambda
  application the compiled arguments supply the starting register
  for the body. The additional move on leaving the scope, when
  present, writes the original H. A conditional uses the same
  starting register on both arms.
* **KWR-PRESERVE** proves both properties by induction on the
  recursion bound. At each depth two choice functions select failing
  inputs if any exist. The proofs exclude failure at both selected
  inputs, so the two properties apply to every recursive call at the
  next depth.
* **KWR-WRITE-BOUND** takes any member of the resulting instruction
  list for an expression. If its opcode has a destination and I is
  less than H, the destination is greater than I.

No assumption about the environment or the result returned by an
opaque helper is needed. This is a restriction on writes. To prove
that all reads are initialized one must justify the source operands
of variables and quotations, and show that a returned register
holding a computed result was written on every path reaching a use.

## Reproduction

Run these commands from the repository root with the Light translator
built. They compare the translated compiler with the bounded bodies and
check the complete book, then select and check the events reached by
name from KWR-WRITE-BOUND.

```sh
sh vm/lowering/writes/check.sh
python3 -B vm/lowering/image/audit.py build/vm/lowering/writes/writes KWR-WRITE-BOUND
```

On 2026-12-15 both checks passed. The statements and proof occupy
25,515 canonical bytes. The table counts all dependencies of the
listed checks. The selected events are a subset of the full book.

| Book | Canonical source bytes | Canonical certificate bytes |
|---|---:|---:|
| Complete | 152,128 | 170,180 |
| Selected events | 38,772 | 42,201 |

After building both VMs and checking the complete book, run
`sh vm/test-checker.sh --fast --writes-proofs` from the
repository root. On 2026-12-22 the native checker and the checker
running on each VM accepted the complete certificate. Each guest
reported 84,433,528 instructions and 8,390,416 peak bytes.
