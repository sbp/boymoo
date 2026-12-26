# WebAssembly proof plan

## File theorem

For a well-formed Kestrel module M, let F be the exact octets returned
by the WebAssembly emitter with its Gamma runtime template. Assume that
the module, input and computation fit the stated host limits, the table,
indices and lengths fit WebAssembly limits, and WASI streams provide the
needed rights. If Kestrel on M and input I returns or refuses after N
steps with peak P, there should exist a natural fuel bound B such that
for every fuel at least B, `wasm-behaviour(F,I,fuel)` yields the specified
exit code, output bytes and diagnostic bytes. The diagnostic encodes N
and P in decimal. Fuel measures WebAssembly steps. It can greatly exceed
N even on a short program.

This goal includes successful parsing, validation, host instantiation,
the effect of `_start` and every call to the three WASI imports. For
prefix simulation, split execution at the top of the gate loop and at
calls to the shared runtime. Relate the current slot, register memory,
packed continuations and counters to the common invariant in
`vm/runtime/PROOFS.md`. A bounded proof for one set of files supplies
evidence for the corresponding instances alone.

## Estimate

The units and 250-line person-week planning assumption are those of
the shared estimate. Charge each row below once for WebAssembly, in
addition to the common proof.

| Component | kLOC | Person-weeks | Obligations |
|---|---:|---:|---|
| Encoding and linking | 2–4 | 8–16 | Relate the emitter to its bytes, including placeholder lengths, signed constants, unchanged sections and gate replacement. |
| Instantiation | 2–4 | 8–16 | Prove indices, imports, exports, table and active segment layouts, exact arena initialization and entry selection. |
| Symbolic execution rules | 4–7 | 16–28 | Build compositional rules for operand stacks, locals, indexed memory, arithmetic and nested labels with a remaining continuation. |
| Frame and transfer templates | 4–8 | 16–32 | Check block calls, branch selection, operand staging, clearing, return packing, stack bounds and table reentry. |
| Primitive templates | 4–8 | 16–32 | Show the tagged cases and fallback paths implement the same primitive contract with no extra allocations or traps. |
| Resource counters | 1–2 | 4–8 | Discharge charge, overflow and deferred sampling obligations on the emitted paths. |
| Gamma runtime to Wasm | 6–12 | 24–48 | Certify fixed Gamma bodies and calls against the shared semantics, including nested loops and local assignments. |
| WASI interface | 2–4 | 8–16 | Specialize read, write, exit and character diagnostics to both iovecs, with bounds, rights, counts and noninterference. |
| Composition | 2–4 | 8–16 | Establish gate invariant, combine step budgets and observations, derive the file theorem. |
| **WebAssembly total** | **27–53** | **108–212** | |

## Reuse and remaining risks

The following names refer to `isa/wasm/`.

* `module-decode.lisp` and `module-validate.lisp` provide the executable
  front end to the ISA. Five-byte u32 lengths can encode small sizes
  too. The writer theorem about shortest encodings does not establish
  decoding of these lengths. The linking proof needs a lemma about the
  actual bytes from `reserve` and `seal`.
* `writer.lisp` treats the bootstrap layout. The gate here adds a table,
  an element segment and a data segment. Specialize
  `wasm-host-place-elements` and `wasm-host-place-data` to show that slot
  i in the range 1 through the block count contains function
  `firstblock + i - 1` of type 5 and that the module data leaves the
  descriptor and literals intact.
* `wasm-execute-validated-indirect-call` supplies the typing step for the
  gate. Show that every possible nonzero successor names an initialized
  slot and that the generated program never mutates the table. The
  invocation theorem for direct calls leaves indirect calls and WASI
  composition open. The single loop and uniform block signature make a
  specialized gate invariant feasible.
* For `wasm-execute-memory-access` prove effective addresses fit after
  adding the arena displacement. The dynamic i32 additions used for
  large register clears must separately avoid wraparound.
  `wasm-execute-bulk-memory` handles those clears. For a packed pair
  prove that the two fields fit, the store places each in the right
  half and the threshold adjustment makes the charge 16 bytes. The
  call to `pair` for a wide pair must check for 24 bytes of space,
  store the header and both fields and raise the threshold by eight.
  Either path must leave the reference above the frame offset and
  write the destination before the collecting helper runs. For
  `stringlt` the call to `earlier` must produce NIL or an immediate
  integer without changing the heap or the counters.
  Show that projections extend either half with zeros or recognize
  the header of a wide pair and load the full word.
* Relate the bodies of `compact` and `nrow` to their Gamma definitions.
  For the [collector](README.md#the-collector) show that every reference
  fits in a half, the only wide fields are immediate integers and
  widths cannot change. Show that the full 64-bit test excludes
  control words and that counting zeros visits exactly the marked
  objects in each pass. Relate the shifts of masks to the marks of
  the first block, the two table indices to the arena offsets and
  `i64.popcnt` to the count of earlier marks. Prove that a store of
  the low half preserves the other half of a packed pair or the
  high zeros of a whole word. The 64-bit charge counts either kind of
  pair as 16 bytes.
  Apply `wasm-execute-bulk-memory` to the clearing of the marks and the
  move of each object. Even when the ranges overlap, adjusting references
  after the move must give the same heap as adjusting them during it.
* For `wasm-execute-integer` include signed overflow, masked shift counts
  and signed division traps. In particular, the product check branches
  away from division by zero and from division of the signed minimum by
  minus one. When a check fails, the original register values still
  supply the arguments to `enter`, or to `slow` for the test for zero.
* `wasm-wasi-call-fd-read-effect`, `wasm-wasi-call-fd-write-effect` and
  `wasm-wasi-call-proc-exit` describe the stream boundary. Establish
  that descriptors at 0 and 16 and count words at 8 and 24 remain
  separate from every guest buffer. Demonstrate that the model's exit
  observations have the required bytes even on guest refusal.

## Scale and evidence

On 2026-12-25 the emitter contained 740 lines and 43 procedures, and
`enter.gamma`, which belongs to the runtime, 154 lines and two procedures. Six
books on call, control, instruction and runtime typing and writer layout
totaled 6,196 lines. This gives a scale for the execution and layout
work. The estimate also allows several hundred lines per nontrivial
template family and additional proofs for the Gamma bodies. The
largest uncertainty is how well symbolic execution handles loops and
nested calls through the runtime. These are engineering estimates,
not bounds on proof size.

```sh
wc -l vm/wasm/*.gamma
grep -c '^proc ' vm/wasm/*.gamma
w=isa/wasm
wc -l "$w/module-call-soundness.lisp" "$w/module-control-soundness.lisp" \
      "$w/module-soundness.lisp" "$w/module-runtime-typing.lisp" \
      "$w/module-activation-typing.lisp" "$w/writer.lisp"
```

See `vm/wasm/README.md` for source sizes, file validation and execution
checks with the compiled theory.

## Checked branch pilot

Run `sh vm/wasm/pilot/check.sh` from the repository root. On
2026-12-25 the compiled checker returned `check: accepted`. The two
maintained proof files occupied 11,779 canonical bytes. The generated
branch and startup certificates occupied 32,163 and 81,990 bytes.
The script projects 36 definitions from the compiled Light reader's
translation of the WebAssembly books. It also asks the compiled prover
to supply the startup termination certificates. The checker audits
these in the same run. No skipped definitions or supplied axioms are
needed beyond the checker's ground theory.

The `brnil` template pushes the taken and ordinary successor slots, then
the operand. Its last two opcodes are 0x50 and 0x1b. `KW-BRNIL` proves
the effect of these two instructions at the decoded operation interface.
`WASM-EXECUTE-INTEGER` with `i64.eqz` consumes the tested word, and
`WASM-EXECUTE-PARAMETRIC` with `select` consumes its result and the two
candidates. Their composition leaves the taken successor exactly when
the tested bits are zero. The machine is otherwise the same as a
single stack update of the supplied post-fetch continuation, including
an arbitrary earlier operand suffix. `KW-DROP` also proves that the
decoded operation used after helper calls removes just one result.

The proof takes the integer opcode, signature and select instruction
as decoded. The fetch context after the second instruction is a
parameter. Decoding the bytes, deriving that context, loading the
initial operands, linking the actual table and accounting for whole
blocks remain outside this theorem. The 313 maintained lines for this
example include general stack lemmas and the proof that a Boolean
result fits in i32. They give a first scale for other simple templates,
with the shared lemmas available for reuse.

## Decoding and fetching the branch

Run the following commands at the repository root.

```sh
sh vm/wasm/pilot/fetch.sh
wc -l vm/wasm/pilot/fetch.statements vm/wasm/pilot/fetch.structured
sh vm/build.sh wasm vm/resource/reverse.vm build/vm/wasm/pilot/reverse.wasm
wasm-objdump -d build/vm/wasm/pilot/reverse.wasm | grep -B2 -A1 'select'
```

On 2026-12-25 both proof checks printed `check: accepted`.
The fetch book adds 253 lines or 8,794 canonical bytes. The combined
certificate has 215,346 canonical bytes and its startup audit has
82,199. The disassembly shows the branch suffix at offsets 0x5854
through 0x5856. Inspection is independent of the proof check.

`KW-DECODE-BRNIL` applies the actual `WASM-READ-EXPRESSION` to the
three bytes 0x50, 0x1b and 0x0b. It proves success, the instruction
list `((:i64.eqz) (:select))` and an empty unconsumed suffix.
`KW-OPCODE` and `KW-SIGNATURE` check the integer registry. The script
extracts the registry from the translated decoder and compares it
with the one in the translated executor.

`KW-FETCH-BRNIL` starts with these two decoded instructions followed
by an arbitrary remaining instruction list. It constructs both
continuations using the active frame's code, operand stack and labels.
`KW-BYTES-BRNIL` uses the decoder result for the three bytes as that
frame's pending code. On an input stack with a typed i64 test word
above two compatible successor values, the two operations leave just
the selected successor above the original suffix. Zero picks the
taken edge. The frame now has no pending code.

The steps specialize fetch and dispatch to the integer and parametric
cases, calling the ISA's executors directly. They stop before closing
the function label. Equivalence with `WASM-STEP`, decoding the containing
module, the code that prepares these operands, the slot table and the
resource charges remain open.
