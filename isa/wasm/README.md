# WebAssembly and WASI preview 1

`(wasm-behaviour file input steps)` observes a WebAssembly command given
the module file, its standard input, and a budget of instructions. The
file and input are lists of octets. The result is `(stop stdout stderr)`,
with the two output streams as octet lists in stream order. A normal
return from `_start` gives `(:exit 0)`. `proc_exit` preserves the entire
unsigned 32-bit exit code in `(:exit code)`.

| Stop | Meaning |
| --- | --- |
| `:exit` | The command exited with the accompanying code. |
| `:malformed` | The file violates the binary format. |
| `:invalid` | The decoded module violates a validation rule. |
| `:unsupported` | The module or host operation uses a form outside the model. |
| `:link` | A host binding or the command entry has a missing or incorrect type or export. |
| `:trap` | Instantiation or execution trapped for the accompanying reason. |
| `:fuel` | The command used its instruction budget before returning. |

## Coverage

The core model follows the *WebAssembly Core Specification 2.0*, sections
Structure, Binary Format, Validation and Execution. It decodes module
sections, then validates the admitted forms. Execution covers integer
control, parametric, variable, numeric and memory instructions for
`i32` and `i64`, including bulk memory operations and indirect calls
through function tables. The multiple-memory extension supplies indexed
32-bit memories and the indexed memory arguments used by `bootstrap/alpha.wasm`.
Floating-point, vector, executable reference and table instructions,
extended constant expressions, shared memory and memory64 are refused
explicitly.

`(wasm-parse-module file)` returns `(mv status module)`. `:ok` carries
the syntax. The individual stages are `wasm-decode-module` and
`wasm-validate-module`. Function index spaces include imported functions
before definitions. Instructions use their text mnemonics as keywords
and structured instructions carry their nested bodies. A WebAssembly
page has 65,536 bytes. A sparse byte tree holds each linear memory and
its page count determines the accessible range.

`(wasm-instantiate module input steps growth)` links a validated module,
allocates its functions, tables, memories and globals, applies active
element and data segments in section order, and invokes its optional
Core start function. It returns `(mv stop machine steps-left)`, with a
nil stop on successful instantiation. Passive data remains available to
`memory.init` until `data.drop`. Passive and declarative element segments
have no runtime consumer in the admitted instruction set. The core start
must return before the separately exported `_start` can run. It shares
the input, outputs and step budget with `_start`, whose type is `() -> ()`.
Each instruction costs one step. Frame and label completion costs zero.

`(wasm-invoke index args steps machine)` invokes a function from an
instantiated machine with typed arguments in signature order. It
returns `(mv stop machine steps-left)`. `(wasm-run steps machine)` can
continue a machine after a fuel stop. `wasm-behaviour` permits all
eligible `memory.grow` requests. `wasm-behaviour-with-growth` also takes
a sequence of Boolean allocation decisions, with a Boolean tail giving
the decision for every remaining request. This exposes allocation
failure to the caller.

## WASI binding

The embedding links the `wasi_snapshot_preview1` imports `fd_read`,
`fd_write` and `proc_exit` with the signatures of *WASI Snapshot Preview
1*. It refuses other imports. The linear memory exported as `memory`
supplies the addresses for the two I/O calls. `proc_exit` has no memory
argument. The stream descriptor set is zero for reading standard input
and one and two for writing standard output and standard error.
An I/O call with no memory exported as `memory` stops with
`(:link :wasi-memory)`.

`fd_read` and `fd_write` use the preview 1 `iovec` and `ciovec` layouts.
Each pair contains a little-endian 32-bit address and length. The host
checks the vector table, each buffer and the result word, then records
the vectors before transferring bytes. `fd_read` takes the available
input prefix up to the requested capacity. `fd_write` collects the
requested bytes in vector order. Each successful call stores its byte
count and returns errno zero. Error returns carry the original memory
and stream environment. `wasm-wasi-env-deny-io` configures the removal
of a descriptor's I/O rights for direct host or machine calls. Command
instantiation grants the default stream rights.

### Errno and the embedding boundary

*WASI Snapshot Preview 1* describes `fd_read` and `fd_write` as
operations similar to `readv` and `writev`. The `fd` handle and `size`
result occupy unsigned 32-bit words. The `rights` type separately
identifies the right to invoke each operation. The `errno` type gives
`badf` (8) for a bad descriptor, `notcapable` (76) for insufficient
capabilities, `inval` (28) for an invalid argument, `fault` (21) for a
bad address and `overflow` (61) for a value too large for its data type.
The I/O declarations take typed arrays and return a count or errno.
Handling raw Core pointers that fail lowering to those arguments is
an embedding decision. The interface leaves native vectored I/O limits
and partial transfer conditions to the host.

| Condition | Preview 1 contract | Model | Node 22.14.0 with uvwasi 0.0.21 on AArch64 macOS |
| --- | --- | --- | --- |
| Absent descriptor with the high bit clear | `badf` is the bad descriptor errno. | `badf` | `badf` |
| Absent descriptor with the high bit set | The descriptor word is unsigned. | `badf` | `inval` for the tested all-ones handle |
| Descriptor open in the opposite direction | The `readv` and `writev` analogues use `badf` for the wrong open mode. | `badf` | `badf` for the tested one-vector call. A zero-vector call succeeds with count zero. |
| Revoked I/O right | `notcapable` describes insufficient capabilities. | `notcapable` | `notcapable`, including zero vectors |
| Vector table, buffer or result word extends outside memory | Failed pointer lowering is an embedding decision. | `(:unsupported :wasi-buffer-bounds)` | `overflow` for the tested addresses with the high bit clear |
| Table, count or result argument with the high bit set describes a span outside memory | Failed pointer or array lowering is an embedding decision. | `(:unsupported :wasi-buffer-bounds)` | `inval` |
| Table or result word lies inside memory at address 2^31 | The address is an unsigned word. | Transfers the byte and stores the count. | `inval` |
| Buffer field in a valid vector holds the in-bounds address 2^31 | The address is an unsigned word. | Transfers the byte and stores the count. | Transfers the byte and stores the count. |
| Empty table or buffer starts exactly at the exclusive memory limit | Handling raw pointers to empty spans is an embedding decision. | `(:unsupported :wasi-buffer-bounds)` | `overflow` |
| Requested capacity is 2^31 bytes in valid buffers | The size can represent the count. Native limits are host-dependent. | Finite input can give a short count. A collecting write can represent the full count. | `inval` |
| Valid buffers total 4.5 GiB | A successful count must fit in `size`. `overflow` describes a value outside its type's range. | The measured one-byte input returns count one. A full collecting write returns `overflow`. | `inval` |

The model computes each address, table extent and aggregate capacity
without wrapping. It checks spans before descriptor existence, rights
and open mode. The corresponding Node
probe with descriptor three and an invalid result word returns
`overflow`. Both hosts accept the measured unaligned in-bounds fields.
In the model a read with enough input to make its actual count exceed
the `size` range returns `overflow`. The finite input and collecting
output streams give a deterministic transfer policy. Device and
scheduling errors are outside that policy.

`proc_exit` is declared `noreturn` for any `exitcode`, an unsigned
32-bit value. The model reports that value even if a Core start
invokes the import. Node's `returnOnExit` mode reports the signed
JavaScript representation, which the differential driver converts to
the unsigned bit pattern. With native process exit enabled, the test
value `0x12345678` gave macOS process status 120. For `0x80000000` and
`0xffffffff`, the native binding returned control and the next
`unreachable` instruction trapped. With `returnOnExit`, a Core start
calling `proc_exit` throws the exit token during instantiation. The
Node command API also requires a memory export for the memory-free
`proc_exit` fixture. The model uses memory only for the I/O imports.

```sh
node --no-warnings isa/wasm/wasi-boundary.mjs
```

On 2026-11-30, this checked the Node results above using a read-only
input file, write-only output files and both Node exit modes. The
aggregate tests use overlapping valid ranges in a sparse guest
memory. The Errors sections of `man 2 read` and `man 2 write` on
Darwin describe the native 32-bit aggregate limit. The simulator
comparisons below exercise the differing unsigned-descriptor,
zero-vector and count results with the same import signatures.

## Validation and execution boundaries

The validator uses single-instruction Core 2.0 constant expressions.
It requires the same argument types for every `br_table` target,
including when validation reaches the instruction with a polymorphic
stack in unreachable code. The fixed comparison records cases that
Node accepts in each category.

`wasm-encode-module` takes normalized module syntax and returns a status
and the encoded octets. The writer chooses shortest LEB128 encodings
and retains local declaration runs, multiple-memory indices and the
order of custom sections. The encoder checks the decoded syntax before
returning success. `wasm-decode-encoded-module` proves that decoding
the octets from a successful call recovers the supplied module.

`wasm-execute-checked-straight-line-instruction` relates validation to
execution at a frame whose code already holds the continuation. With
the validated operand types and matching accessed declarations, an
integer, parametric, local, global or memory instruction continues with
the computed operand types or takes an architectural trap. Separate
lemmas relate the typed control instructions to runtime labels. A
branch to a loop uses its parameter types, and a branch to a block or
function label uses its result types. `wasm-validation-body-by-regions`
decomposes the validation of nested instructions into regions and
their saved continuations.

`wasm-checked-straight-context-from-runtime-context` derives the
indexed runtime premises for straight-line execution from validation
and matching declarations. `wasm-runtime-ordinary-instruction-retains-declarations`
preserves these declarations when an ordinary instruction continues.
They include local types with compressed declaration groups, global
types and mutability, the type vector, and memory and data indices.

`wasm-invoke-validated-stack-control-function` gives bounded safety for
a selected definition with matching runtime function, type entries and
arguments. It covers integer and parametric instructions that act only
on the operand stack, as well as structured control, branches, return
and `unreachable`. Indexed multi-value block types are included.
Loop reentry and label closure preserve the checked continuation. A
normal return has the declared result types. Traps, fuel limits and
the configured call-stack limit are allowed outcomes.

`wasm-execute-validated-direct-call` and
`wasm-execute-validated-indirect-call` connect call typing to the
post-fetch step under runtime function, type and table agreement.
The transition for a defined call preserves the caller's operand
suffix and transfers the typed arguments to the callee. A returning
WASI call supplies the declared result type, and a completed callee
places its results above the caller's saved operands. Indirect calls
can trap on an out-of-bounds selector, null element or signature
mismatch. An invocation theorem across calls also needs invariants for
saved frames and mutable stores.

Signed division traps on a zero divisor or the signed minimum divided
by minus one. Signed remainder traps on zero and gives zero for the
minimum with divisor minus one. Shift counts are reduced modulo their
operand width. Memory access adds the unsigned address and offset
without wrapping, then checks the range. A zero-length bulk operation
can use the exclusive limit of its source or destination.

`(wasm-state-with-frame-limit limit machine)` sets the embedding's
bound on simultaneous guest activations, including the initial one.
A defined call beyond a natural bound stops with
`(:exhaustion :call-stack)`. Nil gives Core execution without a numeric
call-frame bound. The edge comparison below measures a bound for its
Node configuration and uses it in a separate model invocation.

## Theorems

The memory and state books supply read-over-write lemmas for sparse
trees, vectors, memory and runtime state. `wasm-step-with-code` exposes
the instruction effect. `wasm-run-compose` splits the budget across
runs. `wasm-step-when-stopped` and `wasm-run-when-stopped` describe
terminal execution.

`wasm-step-ordinary-frame-effect` states what an ordinary instruction
retains when its frame has more code and the step continues. The
caller frames, unconsumed operands, and active local vector are
preserved, with the local vector updated for `local.set` and
`local.tee`. The execution effects book gives the exact store update
for global assignments and memory and data instructions. Its
nontrapping lemmas give the premises for each instruction family. A
direct call step has no Core trap, and an indirect call step has none
with a matching in-range table entry. A call that needs a new
activation is subject to the embedding's call-frame limit.

`wasm-step-surviving-frame-effects` describes the locals and caller
operands of activations that survive the step. The same book proves
preservation of untouched globals and of the store on an architectural
trap. `wasm-wasi-call-preserves-untouched-byte` identifies which memory
bytes can change during I/O. It accounts for the result word and the
prefixes delivered by a read.

`wasm-wasi-io-layout-p` records a checked vector table, its buffers and
their capacity. Given this layout, an open descriptor with the required
right and a representable count, `wasm-wasi-call-fd-read-effect` gives
the buffer writes in vector order, the remaining input and the final
result word. `wasm-wasi-call-fd-write-effect` gives the bytes collected
from the incoming memory and the final result word. The descriptor
and overflow lemmas give their errno and preserve memory and streams.
`wasm-wasi-call-io-out-of-bounds` gives the embedding stop and preserves
memory and streams when a span fails.
`wasm-wasi-call-proc-exit` gives the exact terminal stop. The return-shape,
memory-limit and rights lemmas apply across the host boundary.

`writer.lisp` describes the normalized module layout of the WebAssembly
back end in `bootstrap/gamma-to-native.beta`. Its three imports are
`fd_write`, `proc_exit` and `fd_read` at function indices zero through
two. The layout exports memory zero and function three as `_start`.
`wasm-instantiate-of-writer-module` gives the exact store and preserves
the instruction budget. There is one 63,521-page memory with an absent
maximum and no WebAssembly global instances. The initial memory contains
the I/O descriptor at address zero and optional literal octets from
address 131,072. Each active segment leaves an empty data instance.
Reads contained in the Gamma global area `[65,536, 131,072)` give zero.
`wasm-behaviour-of-writer-layout` reduces a file
that successfully parses to this layout with the writer's entry type
and function bound to invocation of function three. It maps a normal
return to exit zero.

`wasm-writer-fd-read` and `wasm-writer-fd-write` specialize the effects to
the writer's descriptor when the stream has the required right. The
buffer at address twelve holds one byte, and the call stores a count at
address eight. A read at end of input stores zero. The descriptor stays
available for repeated calls by `wasm-writer-preserves-iovec`.

`wasm-invoke-validated-direct-module`, in
`module-activation-typing.lisp`, states that validation is sound for
the integer subset with direct calls, for every budget of steps. Take a
module that `wasm-validate-module` accepts, a machine whose store holds
the module's functions as its definitions and agrees with the types of
its validation context, no frames, and arguments of the types of the
function invoked. Then `wasm-invoke` never stops with `:invalid-state`,
and what it gives is safe for the function's result types: a value of
each declared type, a trap, or the end of the budget. The theorem covers
memory instructions, structured control and recursive direct calls. It
does not yet cover indirect calls or calls of WASI across a whole
invocation, and it assumes, rather than derives from instantiation, that
the store agrees with the validation context.

## Build and validation

Run the build from the repository root. `ACL2` can name the ACL2
command. The build places its certificates in `build/isa/wasm/acl2`.
`--files` gives the package and books in the order used by the ACL2
Light compiler.

```sh
sh isa/wasm/build.sh
```

The certification build completed on 2026-11-30. The separate checks
below use Boymoo's compiled ACL2 Light translator and compiler, and
Node 22.14.0.

```sh
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-MODULE-CHECK-MAIN -o build/isa/wasm/module-check \
  $(sh isa/wasm/build.sh --files)
node isa/wasm/check-module.mjs build/isa/wasm/module-check bootstrap/alpha.wasm
```

On 2026-11-30, this checked 428 module binaries against both
`WebAssembly.validate` and `WebAssembly.Module`. It also compared import
and export names and kinds for modules accepted by both implementations.
The checks record expected differences for extended constant expressions
and a branch table with different integer target types in unreachable code.

```sh
node isa/wasm/check-module-generated.mjs build/isa/wasm/module-check
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-MODULE-ENCODE-CHECK-MAIN -o build/isa/wasm/module-encode-check \
  $(sh isa/wasm/build.sh --files)
node isa/wasm/check-module-encoder.mjs build/isa/wasm/module-encode-check bootstrap/alpha.wasm
```

On 2026-11-30, the generated comparison matched Node on 256 valid
bodies and ten invalid variants of each, for 2,816 verdicts with seed
`0x6f4a1c2d`. The variants include underflow, extra results, type and
index errors, invalid load alignment, a write to an immutable global
and a mistyped `else` result. The encoder comparison checked 169
modules on the same date. It compares Node's import, export and custom
section observations and the stability of re-encoding.

```sh
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-MODULE-EXEC-CHECK-MAIN -o build/isa/wasm/module-exec-check \
  $(sh isa/wasm/build.sh --files)
node isa/wasm/check-module-execution.mjs build/isa/wasm/module-exec-check
```

On 2026-11-30, this compared 268 fixtures with Node, checking typed
integer results and traps after decoding, validation and invocation.
It covers both encodings of the memory index in integer loads and stores.

```sh
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-EXEC-LIMIT-CHECK-MAIN -o build/isa/wasm/exec-limit-check \
  $(sh isa/wasm/build.sh --files) isa/wasm/exec-limit-check.lisp
node --liftoff-only --stack-size=512 isa/wasm/check-execution-edges.mjs \
  build/isa/wasm/module-exec-check build/isa/wasm/exec-limit-check
```

On 2026-11-30, the edge comparison matched 5,122 observations across 253
modules with seed `0x71bd920d`. It covers the signed division and
remainder cases, large shifts, final and overflowing memory addresses,
memory growth results, bulk memory endpoints, and typed multi-value
control. Node exhausted
its call stack at 10,070 simultaneous guest frames at the measured
recursion site. The configured model agreed on completion at 10,069
and 10,070 and exhaustion at requested depths 10,071 and 1,000,000.
The checker also verified exhaustion with an explicit zero limit.

```sh
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-MAIN -o build/isa/wasm/simulator \
  $(sh isa/wasm/build.sh --files)
node isa/wasm/differential.mjs --simulator build/isa/wasm/simulator \
  --seeds bootstrap/alpha.wasm bootstrap/alpha.macos \
  --writer bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta
```

On 2026-11-30, this passed 61 module checks against Node and its
`node:wasi` preview 1 host. The checks cover integer arithmetic and
traps in both widths, memory and control instructions, instantiation,
and both host streams. Node uses a read-only input file and write-only
output files. The invalid-address test expects errno 61 from Node and
an explicit refusal from the theory. The signature tests expect a link
failure from the theory for a wrong WASI signature or command entry
type. The test with a three-instruction budget checks that a Core start
and command entry draw from the same budget.

The same command passed three Alpha seed comparisons with
`bootstrap/alpha.macos` on AArch64 macOS. The cases check literal binary
output, an Alpha program reading binary input and an invalid Alpha
command with a nonzero exit. The bootstrap writer check ran a Gamma
program that reads byte 255, writes it to standard output, writes byte
90 to standard error, and exits 17. Use `--reference-only` in place of
`--simulator` and its file to run the reference observations alone.

### Bootstrap Core interpreter

```sh
sh bootstrap/light-to-native.sh \
  -e BOYMOO-ISA::WASM-MAIN-WITH-STEP-COUNT -o build/isa/wasm/counting-simulator \
  $(sh isa/wasm/build.sh --files)
node isa/wasm/differential.mjs --core bootstrap build/isa/wasm/counting-simulator \
  identity reader-error sha256
node isa/wasm/differential.mjs --core bootstrap build/isa/wasm/counting-simulator natives
```

The driver runs `bootstrap/alpha.macos` with the bytes of
`beta-to-alpha.alpha`, a zero byte and the bytes of
`gamma-to-native.beta`. Its output is `gamma-to-native.alpha`. It runs
the seed again with those output bytes, a zero byte, `wasm` followed by
a newline, and the bytes of `core.gamma`. Both outputs are saved under
`build/isa/wasm/`. For each case the driver compares Node, the simulator
and the expected standard output, standard error and exit status.
The command has a 295-second wall budget. `WASM_CORE_STEPS` can set the
simulator's instruction budget as a decimal unsigned 32-bit integer.

On 2026-11-30, the run with `identity reader-error sha256` produced a
73,291-byte `gamma-to-native.alpha` in 0.246 s and a 24,601-byte
`core.wasm` in 0.164 s. The measurements use 512 MiB per simulator
collector space. The `natives` row is from its standalone run.

| Core input | Simulator instructions | Node time | Simulator time | Exit and output |
| --- | ---: | ---: | ---: | --- |
| Binary identity | 169,134 | 0.126 s | 0.173 s | 0, four stdout bytes |
| Invalid reader input | 151,916 | 0.088 s | 0.129 s | 2, 52 stderr bytes |
| `sha256.input` | 116,371,648 | 0.978 s | 112.569 s | 0, the 32 bytes of `sha256.out` |
| `natives.input` | 214,557,278 | 1.005 s | 141.831 s | 0, the 4,269 bytes of `natives.out` |

The standalone `natives` command processed 948,900 input bytes on
2026-11-30. Its Beta translation took 0.226 s and its Gamma compilation
took 0.125 s.

On the same date, `node isa/wasm/differential.mjs --core bootstrap
build/isa/wasm/counting-simulator small` matched the 66,176 expected
output bytes in Node in 1.300 s. The simulator reached the remaining
293.491 s wall budget before emitting a response frame.

### Simulator framing

The simulator consumes one binary request on standard input. Pass three
little-endian 32-bit words for the module length, input length and
instruction budget, followed by the module bytes and input bytes. The
response begins with a stop class byte and three little-endian 32-bit
words for the exit code, standard output length and standard error
length. Its remaining bytes are the streams in that order. Stop class
bytes zero through six have the order of the table above. Class seven
reports a bad frame or a stream too long for the response header. The
exit code word is zero for the other stop classes. The ACL2 entry point
retains detailed stop reasons. `wasm-main-with-step-count` prefixes the
same response with a little-endian 32-bit count of instructions spent.
