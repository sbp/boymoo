# AArch64 proof obligations

## Goal

Let M be a well-formed Kestrel module from `vm/SPEC.md` and I a byte string.
Assume successful file validation with the checks below, a valid load
address, the modeled read and write service, and enough space for each
allocation and the host stack. For each terminating run of M on I with
result R, instruction count N and peak P, there should exist a finite
machine budget K such that for every budget at least K the behaviour
function of the executable on I returns `EXIT`. Its status is 0 for
a string and 1 for refusal. Standard output is the string or empty on
refusal. Standard error is the exact decimal line for N and P including
the target name and final line feed.

Use `a64-linux-behaviour` for the ELF image and
`a64-macos-behaviour` for the Mach-O image at **every** permitted aligned
base. Require no intervening fault. A separate prefix result relates
each completed IR instruction to a machine state or to a point inside
a precharged block. It includes the count of instructions remaining in
that block. It can cover nonterminating prefixes within the same bounds.
The machine budget counts A64 steps, a different quantity from N.

## Simulation

1. Prove that the tables that [the reader](../runtime/loader.gamma) packs
   represent the same constants, sharing, package lists, arities and
   rows as M. The shared reader and block lemmas belong to the
   runtime estimate in `vm/runtime/PROOFS.md`. Here add the induction that
   the branch at offset `8 + 4i` targets global row i. Entries at zero
   and four branch to the first function and the terminal continuation.
   All saved offsets must lie below the first dynamic semispace. This
   follows from an explicit image size bound, conveniently 128 MiB
   for text with direct branches. Require every branch displacement
   to pass its assembly check. A zero offset is a valid entry.
2. [The emitter](emit.gamma) writes instruction words directly. Relate
   each of them to the instruction that the A64 decoder reads back, and
   the displacement of each forward branch, which is filled in later, to
   the position of its label. The two traversals of the module must
   assign the same positions. The A64 books have theorems about the words
   and labels of Boymoo's assembler in Light, such as
   `a64-assembler-layout-of-label` and
   `a64-run-of-assembled-adr-far-at-base`. They apply once the emitter's
   words are shown to be those that the assembler writes. The
   4096-byte code offset and the page alignment preserve the page
   differences in both address calculations. For the embedded Gamma
   text retain relative displacements and prove the single patched
   branch skips the reserved procedure. Check lengths, no overlapping
   ranges, no wraparound and the exact instruction boundary at entry.
3. At each row, X28 is the arena base and X27 is the vector address.
   X26 points at register zero of the active frame. X25 is the free
   offset. X24 is the block count already charged. X23 is the largest
   sample so far. X22 is the collection threshold as an offset. X21 is
   the arena address plus the stack offset plus the active semispace
   offset. X20 is its ceiling and X19 the absolute stack ceiling.
   Keep X18 untouched. X15, X29 and SP allow return to Gamma. X15 holds
   the return address, because generated code that calls the runtime
   changes X30. Preserve
   executable text, constants, suspended callers and unrelated slots.
4. Compose the assembler execution rules with `a64-run-of-sum`.
   Its `arguments` procedure needs a simultaneous substitution proof,
   including the arithmetic workspace case for more than eleven
   arguments. For a call, store the offset of a local continuation in
   the first header word. Returning through it subtracts the caller
   size known at that site and writes the result. Prove that tail
   replacement preserves this continuation across a chain of different
   frame sizes. Clear every spare register before the first row.
5. The templates for primitives require two postconditions.
   The fast exit writes the encoded result and preserves the heap
   except for a fresh pair. A guard exit leaves all input slots intact,
   so the runtime can reread aliased operands. In particular SMULH
   and MUL operate on twice the first integer and the decoded second
   integer. Equality of the high half with the sign extension of the
   low half tests representability of the doubled product. A pair
   commits the destination before a possible collection. Its odd
   request code suppresses reevaluation. Relate the subsequent branch
   through X27 to the successor of this exact row.
   After a guard exit of arithmetic, [added code](routines/entry.s)
   completes the row without the main loop of the runtime. Show that it
   has the effect of `slow` on the row: it takes the sample, stores the
   value that `arithmetic` gives and requests a due collection with the
   odd code. It calls `arithmetic` or, for
   [small operands](../FAST.md#integers-of-one-and-two-limbs), computes
   the value itself. The call must keep X14, X15 and X19 to X28. The same
   code decides the equality of two large integers. Any other guard exit
   goes back to the runtime.
6. For frame width w the current abstract usage is
   `X26 - X21 + X25 + 8w` as a mathematical integer. Bit-vector
   subtraction can wrap before the sum. Prove equality of the final
   bounded unsigned result using modular arithmetic. A shrinking tail
   and a return sample before the decrease. A collection samples
   before discarding anything. A refusal samples before reporting and
   a growing transfer checks capacity first. Between such points
   usage cannot decrease. Subtract the unexecuted suffix of the
   current block from X24 to recover the step count at each prefix.
   Every possible refusal ends its block. Distinguish signed overflow
   on a charge from guest refusal.
7. For the runtime prove an A64 simulation of the Gamma subset used
   here. It must include its prologue, addressing conventions, literals,
   indirect calls, arithmetic and error exits. One option is checked
   translation validation of the fixed images. A certificate would
   describe each procedure boundary, frame slot, branch, literal and
   the mapping to Gamma operations. It must be checked against the
   bytes that [the bootstrap](../bootstrap.sh) actually compiles. A high-level
   collector proof alone leaves this connection open.
8. Show that [the file writers](files.gamma) produce images that the
   loaders accept, as `a64-elf-writer-entry-image` and
   `a64-macho-writer-entry-image` do for Boymoo's writers in Light. The
   two system interfaces differ in
   service numbers, service registers and errors. The Mach-O read and
   write sequences use X16 and carry. The ELF sequences use X8 and a
   signed return value. Prove partial transfer loops, decimal printing,
   allocation by mapping, final exit and absence of unexpected writes.
   The Mach-O loader model does not replace an independent code
   signature check or testing under the physical operating system.

## Effort estimate

The units are thousands of maintained lines of statements and proofs
and person-weeks at 250 lines per week, excluding generated certificates.
These are planning estimates, conditional on reusing the machine
theorems in the supplied A64 books. A Boymoo-only replay of
every imported theorem requires a separate port estimate. The ranges
allow for additional lemmas about bit arithmetic and frame and memory
preservation. They exclude the language-level proof of the shared
Gamma runtime and the front end.

| Part | Thousand lines | Person-weeks |
|---|---:|---:|
| Packed data, layout, vector, displacement and image invariants | 3–6 | 12–24 |
| Instruction words and file images against the decoder and loaders | 3–6 | 12–24 |
| State relation, memory separation, operand and store helpers | 3–5 | 12–20 |
| Control flow, calls, parallel moves, returns and clearing | 4–7 | 16–28 |
| Fast primitive cases, slow exits and allocation | 5–10 | 20–40 |
| Counter, threshold and sampling correspondence | 2–4 | 8–16 |
| Shared Gamma to A64 validation and gate conventions | 8–16 | 32–64 |
| Composition of runs through entry and final return | 2–4 | 8–16 |
| **Shared A64 work** | **30–58** | **120–232** |
| ELF loading and Linux services | 2–4 | 8–16 |
| Mach-O loading, relocation and Darwin services | 3–6 | 12–24 |
| **Both AArch64 targets** | **35–68** | **140–272** |

Thus Linux alone costs 32–62 thousand lines and macOS alone 33–64.
Count the shared work once. The estimate assumes roughly 200–400
lines per direct primitive family or guarded variant across two dozen
cases and a larger allowance for the transfer induction and memory
frame lemmas. The Gamma allowance assumes about 40 operation and
control families with 200–400 lines each. Validating fixed code avoids
a theorem for all Gamma programs.

On 2026-12-23, from the repository root, the following commands gave 1,153
lines and 20,006 canonical bytes of Gamma for the emitter and the file
writers.

```sh
wc -l vm/a64/*.gamma vm/native/sha256.gamma
python3 -B vm/tools/count.py vm/a64/*.gamma vm/native/sha256.gamma
```

## Executable evidence

On 2026-12-23 the following commands ran the compiled behaviour model
on the small reversal and refusal examples. Both used the ELF entry
and the preferred and relocated Mach-O entries. The two Mach-O bases
gave identical observations and machine step counts. The reversal took
12,990 Linux and 13,106 Darwin steps, reporting 61 IR instructions and
424 bytes on both. The refusal took 6,967 and 7,079 machine steps and
reported 2 instructions and 32 bytes. These are bounded tests.

```sh
python3 -B vm/test-compiler.py
sh vm/a64/model.sh
python3 -B vm/a64/check.py --model
```

## Checked control transfers

From the repository root on 2026-12-23 these commands gave
`check: accepted`, 263,190 canonical source bytes including the
ISA definitions and generated proof, and 406,926 certificate bytes
including the library.

```sh
sh vm/a64/pilot/check.sh
d=build/vm/a64-pilot
python3 -B vm/tools/size.py "$d/pilot.statements" "$d/pilot.structured"
python3 -B vm/tools/size.py "$d/pilot.proofs" "$d/kernel.proofs"
```

The [driver](pilot/check.sh) builds the same [module](pilot/control.vm)
for Linux and macOS. A [proof generator](pilot/control.py) locates the
six branches of its resumption vector and compares the 34 words from
its start through the final indirect branch. It extracts five words for
proof against the ISA. Its arithmetic witnesses use the same checked
quotient lemma as the RV64 pilot. The proofs use the translated
`A64-CPU-STEP`, including `A64-FETCH`, `A64-DECODE` and `A64-EXECUTE`.
The [supporting lemmas](pilot/branch.structured) give the effects of
the branch operations on symbolic machine states. They also show that a
readable 64-bit frame word placed in X0 survives the PC update.

The [compositions](pilot/compose.statements) start at the LDR following
the charge for `brnil 0 2`. Let p be its address and v the tagged word
at the address in X26. With valid memory accesses and no wrap, the
two cases are as follows.

| Theorem | Condition | CPU steps | Destination |
|---|---|---|---|
| `KAP-BRNIL-NONZERO` | v differs from zero | LDR, CBNZ | p + 12, row 1 charge |
| `KAP-BRNIL-ZERO` | v is zero | LDR, CBNZ, B | p + 28, row 2 charge |

Both results include a nil stop reason, the PC updates and the X0
write. The theorems use the ISA's own modular PC operations.
`KAP-NEXT` takes the next CPU step only after success, so no intermediate
fault disappears. The independent single-step theorem `KAP-TO-RET`
moves from the jump at p + 24 to the charge at p + 52 for row 3.
`KAP-RESUME` uses X16 for the final indirect branch.

The [memory interface](pilot/branch.statements) uses unrestricted
permission, read and write functions. `KAP-AT` requires alignment,
a user address, execute permission and the actual word at each fetch,
including intermediate states. `KAP-FRAME` requires the data span,
read permission and a value fixed by unsigned 64-bit truncation.
The pilot leaves the loader, derivation of these hypotheses, row
placement, charging, the return sequence before BR, and generalization
to all register numbers and offsets open.
