# Proving the Kestrel back ends

The proposed end point is a theorem about **executable bytes**. The estimates below
cover a file validator and a proof that successful validation implies
the theorem. The validator takes the packaged bytes, the module and the
target, and checks their correspondence. It must check everything it uses
from a certificate, including the location and contents of the runtime.
The emitter, host bootstrap and shell need no soundness assumption for an
accepted file. A separate completeness proof would be needed to guarantee
that every successful build passes validation. Neither the validator nor
the full file theorem is implemented.

## Statement

Let `M` be a well-formed module for [the IR](SPEC.md), `I` a finite byte
string and `F` the bytes accepted by the validator for target `T` and
module `M`. Suppose the Kestrel evaluation on `I` terminates with result
`R`, instruction count `N` and peak `P`. Assume sufficient host resources
for this evaluation, including scratch and machine stack, representable
counters and addresses, permitted placement and successful stream
services. The validator must establish the static bounds on all fields
and regions. The dynamic space premises must refer to the requirements of
the represented computation, without assuming that machine execution
succeeds.

There exists a finite machine budget `K` such that for every budget
`k >= K` the applicable behaviour function on `F`, `I` and `k` reaches
process exit. For a string result it reports status zero and exactly
those bytes on standard output. For refusal it reports status one and
empty output. Standard error is exactly the target label, a space,
`instructions N peak-bytes P` and a line feed, with canonical decimal
counters. This rules out access faults, illegal instructions, extra
output and host exhaustion under the premises. Machine budget and
Kestrel instructions use different units.

| Target | Function in the BOYMOO-ISA package | Additional quantification |
|---|---|---|
| x64 | `x64-behaviour-with-choices` | All streams of architecturally undefined results |
| rv64 | `rv64-behaviour-with-startup` | Every supported startup satisfying the space and layout bounds |
| a64 | `a64-linux-behaviour` | Valid ELF load |
| macos | `a64-macos-behaviour` | Every permitted aligned image base |
| wasm | `wasm-behaviour` | Validated module, defined WASI descriptors and rights |

Prove a stronger prefix invariant to enable composition. At a row boundary
the current native address or block slot names the current function and PC.
The full register file, every suspended caller and the package table agree
under a map from abstract allocations to concrete intervals. The map
preserves sharing and allocation order. On native targets a surviving
pair can change its tag or shrink from three words to one. The map
must specify both its current encoding and its unchanging charge.
A separately represented continuation specifies the caller's
destination and next row. No template may change an unrelated interval.
Show a finite, nonempty machine trace to each next boundary or terminal
observation. This also covers arbitrary finite prefixes of infinite IR
runs while the bounds hold.

For resources, the charged count minus the unexecuted suffix of the
current block equals the number of completed IR steps. A refusal includes
its own step and has no suffix. The logical peak at a boundary is the
larger of the saved peak and the current occupancy. Save before every
possible decrease, including collection, return and shrinking tail
replacement, and before reporting a refusal. Account for all slots of
every active frame and all objects allocated in the heap, including
garbage. Charge each pair 16 bytes whether its two fields fit in one
word or need two words and a header. Show that compaction preserves
allocation order and updates every reference to a surviving object.
Collection must take place at the specified instruction, even when it
makes no difference to the result. Prove the tests of the threshold,
the precollection maximum and the new threshold separately.

## Cost and scope

One kLOC is a thousand maintained lines of definitions, statements and
proof scripts. Generated certificates are excluded. The effort model uses
**250 reviewed lines per person-week** as a planning assumption. It allows
for setup of reusable rules and proof review. These are engineering
estimates with uncertain ranges, conditional on using the supplied ISA
books and their established lemmas. They exclude the Core front end, a
reproof of the ISA books in a different checker and a general verified
Gamma compiler. They make no separate allowance for the [machine code in
place of Gamma](FAST.md#machine-code-in-place-of-gamma) of each target.
Halving throughput doubles the week figures.

| Increment | kLOC | Person-weeks | Scope |
|---|---:|---:|---|
| [Common runtime](runtime/PROOFS.md) | 44–84 | 176–336 | Once across all five |
| x64 and RV64 common image work | 4–8 | 16–32 | Once across this pair |
| x64 | 35–68 | 140–272 | Linux, excluding the two common rows |
| rv64 | 29–56 | 116–224 | Linux, excluding the two common rows |
| [AArch64](a64/PROOFS.md) | 30–58 | 120–232 | Once for Linux and macOS |
| AArch64 Linux | 2–4 | 8–16 | ELF and services |
| AArch64 macOS | 3–6 | 12–24 | Mach-O, relocation and services |
| [WebAssembly](wasm/PROOFS.md) | 27–53 | 108–212 | Including WASI |
| **All five** | **174–337** | **696–1,348** | Shared parts counted once |

If developing one target alone, add its common rows. The estimated totals
in kLOC are 83–160 for x64, 77–148 for rv64, 76–146 for a64, 77–148 for
macos and 71–137 for wasm. These ranges are correlated. A missing memory
frame rule or an unexpectedly difficult Gamma operation could affect
several targets together.

The [common breakdown](runtime/PROOFS.md) assigns 5–9 kLOC to Gamma
semantics, 3–6 to module decoding and block partitioning, 5–9 to values
and allocation, 7–13 to the collector, 12–24 to arithmetic, 6–12 to the
remaining primitives, 3–6 to exact accounting and 3–5 to the runtime
protocol. Each target must still connect its actual runtime bytes to those
Gamma procedures. Certify procedure boundaries, literal pools, call
frames, branches and each operation of the fixed program. Check the
patched entry procedure separately, and the [machine
code](FAST.md#machine-code-in-place-of-gamma) with a source in
`vm/TARGET/routines`. Validation can reuse the runtime certificate across
modules after checking the exact immutable bytes and all permitted patch
locations.

## Linux ELF templates for x64 and RV64

The extra common work divides into 2–4 kLOC for the two traversals,
row addresses, continuations and packed arena, and 2–4 for the image
extension, gate contract and relocation bounds. Prove the row-length
computation independent of all placeholder values, then prove that
every native address stored by [the linker](native/link.gamma) denotes
the corresponding entry, including jumps over unused continuations.
The original runtime prefix starts at virtual address 65536. The
extension and its aligned data must lie within the single load segment.
Check the header lengths, the preserved prefix outside the allowed patch,
nonoverlap of code and data, the copy into the mapped arena and the zero
initialization of unused globals. The first global carries the extension
of the heap into `main`. Prove that the header copy preserves it, that
the frame base follows the chosen heap, and that the tables used in a
collection fit without overlapping any live data. A proof for the compiler's own ELF
writer does not by itself cover this extension.

| Part | x64 kLOC | x64 weeks | rv64 kLOC | rv64 weeks |
|---|---:|---:|---:|---:|
| Template bytes, fixups, decode and entry gate | 4–8 | 16–32 | 2–4 | 8–16 |
| Register relation, frame separation and slot access | 4–8 | 16–32 | 3–5 | 12–20 |
| Branches, calls, parallel moves, returns and clearing | 5–9 | 20–36 | 4–8 | 16–32 |
| Tagged primitives, allocation and slow exits | 6–12 | 24–48 | 5–10 | 20–40 |
| Block charge, overflow and peak sampling | 2–4 | 8–16 | 2–4 | 8–16 |
| Fixed Gamma runtime to machine instructions | 9–18 | 36–72 | 8–16 | 32–64 |
| Loader, mappings, streams and exit | 3–5 | 12–20 | 3–5 | 12–20 |
| Run composition and observations | 2–4 | 8–16 | 2–4 | 8–16 |
| **Target increment** | **35–68** | **140–272** | **29–56** | **116–224** |

The scale allows around 200–500 maintained lines per guarded variant for
roughly two dozen primitive cases and similar allowances for around forty
Gamma operation and control families. It assumes reusable rules for frame
preservation, branch conditions, low-bit identities and run composition.
The broadest uncertainty lies in proving those rules for actual memory,
and then proving all the loops and arithmetic in the runtime. In particular,
a correct result alone leaves open the number, order and width of
allocations.

On 2026-12-25 the two emitters occupied 654 and 705 lines, 30 and 34
procedures, and 18,326 and 17,676 canonical bytes respectively. Their
shared Gamma files added 256 lines, 12 procedures and 3,327 canonical
bytes. The assembly sources of their routines occupied 1,056 and 817 lines.
The x64 decoder and execution books occupied 1,594 lines, the RV64 pair
1,115. These are scale checks, separate from the proof estimates.

```sh
n=vm/native
set -- vm/x64/emit.gamma vm/rv64/emit.gamma "$n/code.gamma" "$n/link.gamma" "$n/routines.gamma"
wc -l "$@" vm/x64/routines/* vm/rv64/routines/*
grep -c '^proc ' "$@"
python3 -B vm/tools/count.py "$@"
wc -l isa/x64/decode.lisp isa/x64/execute.lisp isa/rv64/decode.lisp isa/rv64/execute.lisp
```

### Template obligations

* For [x64](x64/emit.gamma), prove the emitted byte strings decode at
  the intended boundaries, including REX, ModRM and short displacements.
  Prove the sign extension of compact immediates and all relative
  displacements measured from the next instruction. Where the compiler
  assembler has an equivalent encoding, reduce the bytes to its proven
  forms. Else use the decoder and execution definitions directly.
  Track partial-register writes and the most recent flag writer for
  every conditional branch. No test may depend on an undefined flag.
  In particular the overflow flag of signed multiplication guards the
  doubled product before the low tag is restored.
* For [RV64](rv64/emit.gamma), use `rv64-decode-of-encode-word` after
  matching each field computation to the format and proving its range.
  Prove the correction by 2048 before splitting a signed immediate,
  the signed low part and the clearing of the low target bit by JALR.
  The destination of JALR is x0 for a jump, x5 for the pair builders,
  x6 for the projections of a near pair and x1 for a call to `earlier`.
  Prove the link adjustments of the builders and of the loop in NTH.
  Establish that request two sets x3 to 6 and that this value survives
  every call and system service. Prove that the entry address in x27 is
  greater than every character and less than every box or pair, and that
  only an immediate integer can be negative in a signed comparison of
  values. Establish natural alignment at every fetch and data access.
  MUL and MULH must agree on the sign extension of the doubled product
  to justify the immediate result. Include the rejected case that
  defers to general arithmetic.
* For both, prove that all arguments are taken from the incoming state.
  A non-tail call pushes a fresh frame with a concrete continuation that
  restores the correct width, destination and caller on return. A tail
  call leaves that continuation intact and initializes every unused
  register. On x64 the temporary pushes and pops are balanced and
  disjoint from the arena. On RV64 a direct sequence is permitted only
  if no earlier change destroys a later source. Prove the scratch copy
  otherwise. Show that neither temporary area contributes to IR space.
* A failed tag or range test must leave the original operands available
  through the instruction record, even on a destination alias. For a
  pair below 4 GiB, show that a packed word is used exactly when both
  fields fit in 32 bits. At and above that address, verify the [distance
  encoding](runtime/README.md#near-pairs) for each field. The first
  distance that does not fit must select a wide pair without losing
  either original operand. Check the space test before the first store
  and the exit on exhaustion, including the removal of the return address
  on x64. Every path must install the fields and destination before
  requesting collection. Show that projection recognizes the header of
  a wide pair in either half and decodes a distance only for a near pair.
  Equality must compare the denoted values even when distinct near pairs
  have identical words. Reentry must resume at the successor without a
  duplicate allocation or step charge.
* For `stringlt`, prove that the direct call to `earlier` passes the fields
  in order, preserves the live registers and restores the host stack.
  The result is NIL or an immediate integer. No allocation, collection
  or change in the frame size is needed.
* For a width of `w`, the stack charge is the frame pointer plus `8w`
  less the stack base address. Add the heap charge, the free offset
  plus the quota less the threshold. A packed or near pair advances
  the free offset by eight and lowers the threshold by eight. A wide pair
  advances the offset by 24 and raises the threshold by eight.
  Intermediate subtractions may wrap. Reduce the entire expression
  modulo 2^64 and use the space bounds to recover its natural value.
  Prove that the signed count check distinguishes implementation
  exhaustion from IR refusal.
* Combine the Linux interface theorems with target-specific syscall
  registers and preservation rules. For every permitted memory query
  and mapping result, prove the [choice of heap](runtime/README.md#the-size-of-the-heap),
  the size and rights of the arena or the exit on failure. Include
  partial reads and writes, decimal formatting, exit status and stream
  separation. Then use `x64-run-add` or `rv64-run-append` to concatenate
  the finite trace fragments.

## Other targets and design tradeoffs

The [AArch64 plan](a64/PROOFS.md) uses one emitter, a single vector of
relative offsets and a shared register convention for both systems.
This avoids separate Linux and Darwin proofs of the instruction
templates. The signature, the admissible base addresses, the query of
physical memory and Darwin errors still require their own checks. The
[WebAssembly plan](wasm/PROOFS.md) exploits fixed block signatures and a
single gate loop. It has distinct obligations for the table, validation
of length encodings, the operand stack, indexed control and WASI iovecs.
Its [collector](wasm/README.md#the-collector) must implement the same
compaction and charge with fixed widths and a count of the earlier
marks in each block.

A single representation, a pure block scan, explicit operand records
and one shared slow path reduce duplication. Fixed-width branch forms
simplify linking. The cost of the x64 byte strings is the need for
additional decode lemmas. Generating both executable templates and
validator patterns from a typed instruction description could reduce
that cost. A checked comparison to the final executable would still be
necessary. Unchecked assumptions about Gamma translation, loader setup
or the collector would leave an observable gap.

## Checked RV64 pilot

Run the following command at the repository root. On 2026-12-25 it
reported `accepted` and rejected a mutation that changed the concluded
store width from eight bytes to four.

```sh
sh vm/backend-pilot/check.sh
```

[The module](backend-pilot/select.vm) tests whether the input string
is empty. It saves the argument in register 2, takes a branch on
register 1 and either replaces register 2 with a constant or copies
the argument. The proof covers three **particular templates** inside
this executable. The machine state, values read from the frame, memory
and process environment remain symbolic.

| Event | Row | Machine steps | Proven result under the fetch and slot premises |
|---|---:|---:|---|
| `KRV-MOV` | 2 | 2 | Copy the word from slot 0 to slot 2 and advance to row 3. |
| `KRV-BRNIL-NONNIL` | 3 | 2 | For a nonzero slot 1, skip the jump and reach row 4. |
| `KRV-BRNIL-NIL` | 3 | 4 | For zero, execute LUI and JALR and reach row 6. |
| `KRV-JMP` | 5 | 2 | Reach row 7 using the split absolute address. |

Each event gives an equality for `RV64-RUN` to a complete pair of
`:STEPS` and the expected state. This stop code means all requested
instructions succeeded. The equalities specify scratch updates to x10
or x31 and preserve every other register, including the IR counters,
through an explicit register-list expression. MOV specifies the exact
`MEM-WRITE` and the branches leave memory unchanged. Zero in a slot
represents NIL. These rows have already been charged at block entry.
The proof of these rows alone does not establish that the charge
was correct.

[The extraction](backend-pilot/slice.sh) uses the compiled Light reader
on the ISA books. It selects the definitions for run, step, decode,
execution, registers and bits without changing their package or bodies.
Disabled definitions are written as ordinary definitions in Core
statements. The proof supplies no axioms about memory or ECALL.
[Four choice functions](backend-pilot/memory.statements) stand for the
permission predicate, memory reads and writes and the unused system call.
Hypotheses give fetch rights and words, slot alignment, permissions
and the value of the low 64 bits of a slot read. No hypothesis asserts
the result of any instruction, decoder call or machine run. In
particular, disabled instructions, register width, sign extension and
branch alignment are resolved in the proof. The startup library slice
has its own proofs and is checked with the startup audit.

[The proof generator](backend-pilot/words.py) reads the actual
executable's last eight instruction records, checks their key fields,
gets the addresses and extracts the little-endian words from the text.
It emits statements and proofs for all 12 distinct words of rows 2
through 6, including charge instructions. The checker verifies the
claimed decodings and the four run theorems using
[the symbolic step rules](backend-pilot/steps.structured). The
[quotient lemma](backend-pilot/divide.structured) uses a quotient and
strictly positive remainder as witnesses for nonintegral shifts,
avoiding linear expansion of repeated subtraction. The checker also
verifies the shift witnesses. The generated theorems can be inspected
in `build/vm/backend-pilot/words.statements`.

On 2026-12-25 the same command counted 889 maintained lines across
the statements, structured sources and generator, 249,064 canonical
bytes of expanded statements and structured proofs including the ISA
slice, and 582,545 canonical bytes of kernel proofs excluding startup
and prelude. The arithmetic and state lemmas are reusable. Generalizing
the pilot needs the relationship between the extracted bytes and
arbitrary modules, a loader proof that those words are fetched, the
frame and disjointness rules that make the slot premises hold, and a
proof that a store updates precisely the intended slot. Those are parts
of the image and simulation estimates above. This pilot does not
certify Python extraction, the emitter or a whole file. See also the
[AArch64 plan](a64/PROOFS.md) and [WebAssembly plan](wasm/PROOFS.md)
for those targets.

## Checked x64 pilot

Run `sh vm/x64/pilot/check.sh` from the repository root.
On 2026-12-25 the checker accepted the six `X64-RUN` theorems below.
Changing the REX byte in the premise of the store from 0x48 to 0x40
clears its 64-bit operand selection. The checker rejected the same
certificate with that change.

The [driver](x64/pilot/check.sh) compiles [the selection module](backend-pilot/select.vm)
for x64. The [generator](x64/pilot/bytes.py) extracts the six instructions
at rows 2, 3 and 5 from the ELF text, using the row records to locate them.
The resulting events are in `build/vm/x64-pilot/words.statements`.
Each theorem specifies an equality on the whole machine state, including
the position of the next row. Each starts with the row charge already paid.

| Events | Row | Machine instructions | Effect |
|---|---:|---|---|
| `K64-MOV` | 2 | MOV, MOV | Load slot 0 into RAX, store the word to slot 2 and reach row 3. |
| `K64-BRNIL-NIL-AF0`, `K64-BRNIL-NIL-AF1` | 3 | MOV, TEST, JE | Load 0 into RAX, set ZF and reach row 6. |
| `K64-BRNIL-T-AF0`, `K64-BRNIL-T-AF1` | 3 | MOV, TEST, JE | Load 8 into RAX, clear ZF and reach row 4. |
| `K64-JMP` | 5 | JMP | Reach row 7 at the end of a relative jump. |

The [machine definitions](x64/pilot/check.sh) come from the compiled
Light translation of the ISA. [Termination](x64/pilot/machine.structured)
for the REX prefix loop uses the fact that a byte in 0x40–0x4f can
only have come from a valid cursor whose remaining length decreased.
For every instruction, the checker proves the [fetch](x64/pilot/fetch.structured)
for every proper byte prefix, including the empty prefix. It verifies
that decoding asks for one more byte, the address is canonical and
there is room in the 15-byte instruction limit. After the last byte
it proves the exact instruction, operands and length. No decoding
or execution result is assumed.

The hypotheses give the bytes and execute permission at each fetched
address, the addresses of accessed slots relative to RBX, canonicality
at each end of the slots, alignment, data permissions and values at the
reads. [MOV](x64/pilot/move.structured) allows any unsigned 64-bit
value. Its conclusion specifies the full eight-byte `MEM-WRITE`.
The frame base, untouched registers, environment and memory are symbolic.
Unrestricted choice functions stand for memory operations and the unused
system call, as in the RV64 proof. No facts about the effect of reading
back a write are used.

MOV and JMP preserve arbitrary flags and choice streams. The
[branch proofs](x64/pilot/branch.structured) use two Boolean examples.
The incoming flags words are 582 for NIL and 530 for T. TEST consumes
one choice and writes the status flags. The two streams for each value
start with 0 or 2^68, selecting the two values of the undefined
auxiliary carry flag AF. Their tails are arbitrary. Both cases give
the same branch direction for the zero flag ZF. A proof for every
nonzero word, arbitrary incoming flags and all choices would require
further bit identities. These are local results with the same loader,
frame, accounting and generalization obligations as for RV64.

The same command counted 847 maintained lines in the x64 generator,
statements and structured proofs on 2026-12-25. It reuses the RV64
indexing, arithmetic and witness code. Including imported dependencies
the expanded proof inputs were 489,340 canonical bytes. The kernel
proofs excluding startup and prelude were 2,857,961 bytes. Repeated
decoding at every byte makes proof generation much larger than the
maintained source. Reusing verified prefix rules and grouping operand
forms would amortize that work across the 4–8 kLOC estimated for the
x64 decoder connection and entry gate.

## Other checked pilots

From the repository root on 2026-12-25 all three commands returned
`check: accepted`.

```sh
sh vm/a64/pilot/check.sh
sh vm/wasm/pilot/check.sh
sh vm/wasm/pilot/fetch.sh
```

* The [AArch64 proof](a64/PROOFS.md#checked-control-transfers)
  compares Linux and macOS text, checks five instruction words with
  `A64-CPU-STEP`, and composes LDR, CBNZ and B for both outcomes of a
  symbolic frame read. It also checks a direct and an indirect jump.
* The [WebAssembly proof](wasm/PROOFS.md#checked-branch-pilot)
  composes decoded `i64.eqz` and `select` with a symbolic frame word
  and a preserved stack suffix. It checks `drop` separately.
  [The fetch proof](wasm/PROOFS.md#decoding-and-fetching-the-branch)
  decodes the three bytes 0x50, 0x1b and 0x0b, checks the opcode
  registry and derives both continuations. `KW-BYTES-BRNIL` uses
  specialized dispatch. The general `WASM-STEP` connection, closing
  the label, loading operands, linking and accounting remain open.
