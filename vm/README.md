# Kestrel

Kestrel compiles ACL2 Core ahead of time to standalone executables for
x86-64 Linux, AArch64 Linux and macOS, RV64I with Zmmul on Linux, and
WebAssembly with WASI preview 1. The same [version 1 register IR](SPEC.md)
feeds all five targets. It fixes the instruction count, stack frame
sizes, allocation charges and collection points. The back ends resolve
the module, emit instructions and link a runtime before execution.
The only input at run time is the program's byte string.

On 2026-12-23 the [compiler test](#tests) ran 26 programs on 36 inputs.
Native code, the reference machine and the executables for all five
targets gave the same output and exit status, and the machines agreed on
both counts. The [theorem about the compiler](#the-theorem-from-core-text-to-ir)
covers accepted text and finite source evaluations. The [machine proofs](#back-end-proof-costs)
cover selected instruction sequences. Full executable validation
remains open.

The default [Core compiler](COMPILER.md) is written in ACL2 Light.
Shared Gamma code implements tagged values, arbitrary precision
numbers, packages, sequence operations, a copying collector and I/O.
Target code handles transfers, charges instruction blocks, samples
the peak before a possible decrease in usage and implements common
primitives directly. The runtime does the rest: a primitive that needs it
hands over its instruction record and resumes at a compiled continuation.
The records contain operands and addresses. There is no runtime
translation. For a few procedures of the runtime the emitters have
[machine code of their own](FAST.md#machine-code-in-place-of-gamma).

## Building from the seeds

Any of the five targets can be the machine that Kestrel is built on, and
each builds executables for all five. From the repository root, this makes
Kestrel for the present machine, then an executable for macOS.

```sh
sh vm/bootstrap.sh
sh vm/compile.sh --core < vm/resource/reverse.core > build/vm/reverse.vm
sh vm/build.sh macos build/vm/reverse.vm build/vm/reverse
```

The last two commands run the first themselves when its result is
missing or out of date. The [bootstrap](bootstrap.sh) starts from the
seed of the machine, an interpreter of Alpha in `bootstrap/`. It uses no
compiler outside Kestrel and no generated file.

1. The seed runs the compiler from Beta to Alpha on the Gamma compiler,
   which is written in Beta. The result compiles Gamma for any target.
2. It compiles the programs of the build host: the
   [first compiler](bootstrap/compile.gamma), the back ends for all five
   targets and a [tool](bootstrap/shim.gamma) that gives each of them fast
   input and output. It also compiles the runtime for each target.
3. The first compiler compiles the [Core compiler](COMPILER.md), which is
   in ACL2 Light, to a module. It accepts only the part of Light in which
   that compiler is written.
4. The back end for the host turns the module into the compiler.

Two files of `bootstrap/` and `spec/` are part of every program and so
part of the input here: ACL2's initial world, `spec/ground.txt`, and the
functions that are built into ACL2, `bootstrap/startup-library.lisp`. To
compile Light rather than Core, `vm/compile.sh` uses the translator
`bootstrap/light-to-core.core`. That is a program in Core, which Kestrel
compiles when it is first needed.

`sh vm/bootstrap.sh TARGET` makes the same tools for another target. They
can be copied to the same place, `build/vm/tools/TARGET`, in a checkout of
the same version there. `KESTREL_HOST` names
another build host, whose programs then run under an emulator.

`sh vm/test-seeds.sh HOST` does all this in a folder that holds only the
files above. Its search path has only ten commands, the one that runs
programs for HOST if this machine needs one, and in the last step `awk`.
The test compares the tools that HOST makes for each target with those
that this machine makes. On 2026-12-23 it passed for every host, and all
five made the same tools, byte for byte, for all five targets:

| Host | Machine |
|---|---|
| macos | macOS on Apple silicon |
| x64 | x86-64 Linux |
| a64 | `qemu-aarch64` on x86-64 Linux |
| rv64 | `qemu-riscv64` on x86-64 Linux |
| wasm | Node.js 22 on macOS |

## Tests

[DETAILS.md](DETAILS.md) lists the tools. The tests run the executables of
this machine's own target and of those that an emulator runs here: all but
macOS on x86-64 Linux with QEMU and Node.js, and macOS and WebAssembly on
a Mac with Apple silicon. Some tests need x86-64 Linux: those of Kestrel's
fixed machine (`vm/fast`), which translates a module to x86-64 code as it
runs it, and the comparison with C++. Run each command from the repository
root. `sh test.sh --only vm` runs these tests and the proof checks. It
also has ACL2 admit Kestrel's programs and the statements of the proofs
([acl2.py](acl2.py)).

| Command | What it checks | Host |
|---|---|---|
| `sh vm/test-seeds.sh HOST` | The bootstrap from the seed of HOST. | any |
| `sh vm/reference/build.sh` | Builds the [reference machine](reference/README.md), which the tests below use. | any |
| `python3 -B vm/test-compiler.py --reference` | 26 programs on 36 inputs, compiled to modules, on the reference machine and as native code. It writes the programs and modules to `build/vm/compiler-tests`, where other tests read them. | any |
| `python3 -B vm/test-compiler.py --run --reference` | The same programs built for every target that runs here. With `--c`, also two [machines in C and C++](reference/README.md) that take their arithmetic from GMP. | any, and x86-64 Linux for `--c` |
| `python3 -B vm/test-refusals.py` | 131 texts that the compiler must refuse, each with its message, 49 that it must take, 115 more without ACL2's library, and four deep programs and two theories of `isa/`, which it must compile. | any |
| `python3 -B vm/test-fast.py --target TARGET` | Constructed modules against [independent predictions](FAST.md#independent-tests) of output, status and both counts. | any that runs TARGET |
| `sh vm/test-self.sh`, then `sh vm/test-hosted.sh` | The compiler, compiled by itself for each target that runs here, and by Boymoo's own compiler. | any |
| `sh vm/a64/model.sh`, then `python3 -B vm/a64/check.py --model` | Small programs in the [AArch64 theory](a64/PROOFS.md#executable-evidence). | any |
| `sh vm/wasm/model.sh build/vm/compiler-tests` | Small programs in the [WebAssembly theory](wasm/README.md#model-checks), and the validity of the 26 programs' files. | any |
| `python3 -B vm/a64/check.py` | The signed macOS images of the 26 programs, without running them. | any with `llvm-objdump` |
| `python3 -B vm/test-arithmetic.py --target TARGET` | [Arithmetic](FAST.md#tests-of-arithmetic) on integers of any size, fractions and complex numbers, against Python's. | any that runs TARGET |
| `sh vm/native/routines.sh TARGET` | For x64, a64, rv64 or wasm, the [assembly sources](FAST.md#machine-code-in-place-of-gamma) of runtime routines against the bytes that the emitter writes, and that the emitter refuses a runtime of which one byte differs. | any. A Mac without the [assemblers](DETAILS.md) for rv64 and wasm does not compare the bytes of those two, and says so. |

## Limits of an executable

An executable needs 3,970 MiB of address space, of which it uses only what
the program touches. Its input must be shorter than 126 MiB. The data that
is live at one time must fit 1,152 MiB and the frames of its calls 640
MiB. When either runs out, or a number grows past the [space for
arithmetic](runtime/README.md#values-and-storage), the executable stops
with status 3 and prints nothing. A refusal has status 1, with the counts
on standard error, and a failure to read or to write the answer has status
2. The counts come last. If they cannot be written, the status is 1
although the answer is complete, unless the system stops the program with
a signal first.

A WebAssembly engine can have limits of its own. Kestrel makes one
function of each straight run of instructions. Node.js 22 refuses a
function of more than 7,654,321 bytes, which takes some 550,000
instructions without a branch or a call.

The functions of ACL2's library that are not [primitives](SPEC.md) run by
their definitions. `FLOOR`, `MOD`, `CEILING`, `BINARY-LOGAND` and
`BINARY-LOGIOR` are among them. Unless the division in them is exact, their
time and stack grow with the quotient. On 2026-12-22
dividing 10,000,000,003 by 10 ran out of stack.

ACL2 Light is a part of ACL2, which the header of
[`bootstrap/light-to-core.core`](../bootstrap/light-to-core.core) describes.
`defstobj`, `encapsulate` and `defattach`, for example, are not in it, and
neither are library functions that the translator does not define, such as
`char-upcase`. Core has `defstobj` for an object without fields only.

The compiler refuses a text that breaks a
[rule of Core](COMPILER.md#input-contract) where that could change what the
program means, with a message that says why, as the translator does for ACL2
Light. A call of a function that has no definition is no such fault. The
program refuses when it reaches one.

## Self-compilation

On 2026-12-23 `sh vm/test-self.sh` reproduced the 65,011-byte compiler
module byte for byte on all five targets, those of a Mac with Apple
silicon and those of x86-64 Linux. Each executable reported 94,966,820
instructions and a peak of 8,398,328 bytes. Boymoo's own compiler, which
has no part in the bootstrap, compiled the same source to a native
compiler that wrote the same module. After
`python3 -B vm/test-compiler.py`, `sh vm/test-hosted.sh` then reproduced
the modules of that test's 26 programs on each target, with matching
counts for compilation. The [compiler guide](COMPILER.md#evidence-and-limits) also
gives the tests of Core syntax, bindings and refusals.

## Source sizes and trust

Run `python3 -B vm/tools/components.py --check` from the repository
root. On 2026-12-23 the two counters in [tools](tools) gave these
canonical byte counts. They strip comments and normalize whitespace
outside literals. For Markdown only whitespace is normalized.

| Component | Canonical bytes |
|---|---:|
| Core compiler in Light | 44,796 |
| First compiler in Gamma | 24,162 |
| Scripts | 7,828 |
| Shared Gamma data and arithmetic | 13,856 |
| Module reader | 3,744 |
| Input and output of the build host | 2,667 |
| SHA-256 | 2,426 |
| Runtime primitives and execution loop | 5,921 |
| Specification | 14,599 |

| Target | Emitter | Back end | Runtime | Whole path |
|---|---:|---:|---:|---:|
| x64 | 14,133 | 31,733 | 19,777 | 119,533 |
| a64 | 20,968 | 38,568 | 19,777 | 123,942 |
| macos | 20,968 | 38,568 | 19,777 | 123,942 |
| rv64 | 16,162 | 33,762 | 19,777 | 121,562 |
| wasm | 10,976 | 28,576 | 21,709 | 118,308 |
| all five | | | | 162,840 |

Each back end includes the emitter, the module reader and the shared Gamma
code. The x64 and RV64 emitters share native layout routines. These two
and the AArch64 emitter share the text that writes machine code over
procedures of the runtime. The machine code itself counts as hexadecimal
digits in the emitters, and its assembly sources do not count. Both
AArch64 targets use the same emitter, with its ELF and Mach-O writers.
SHA-256 signs the macOS image. The runtime column counts the common Gamma
code, primitives and execution loop, and for WebAssembly the [entry to
arithmetic and equality](wasm/enter.gamma) that it alone has. Target
interface instructions are counted in their emitters and the generated
banner in the bootstrap script. The whole path is what one target depends
on under `vm/`: the two compilers, the scripts, the input and output of
the build host, one back end and one runtime, counting shared files once.
The bootstrap always builds the tools for all five targets. The last row
counts everything that it reads there.

The rows exclude the seed and the compilers in Alpha and Beta, ACL2's
initial world, the Light front end that supplies Core, system interfaces
and execution engines, and the measurement and proof tools. The generated images depend on the correctness of these
compilation stages, the target architecture and the operating system
or WASI implementation. The specification has a separate row.

## Compiler proofs and limits

### The theorem from Core text to IR

For Core text S and input X, assume that the [check](COMPILER.md#input-contract)
of the compiler finds no fault in S and that the modeled source evaluation
has a finite result. The direct IR interpreter on the module that the
compiler returns gives exactly the same string or the same refusal.

```lisp
(defthm KC-CORRECT
  (implies
    (if (kc-fault s) (quote nil) (consp (kcf-source s x)))
    (equal (kum-ir (kc-compile s) x) (kcf-source s x)))
  keyword::rule-classes nil)
```

`KC-COMPILE` is the compiler that `vm/compile.sh` runs, with the definitions
of [its books](compiler). The [guide to the proof](proofs/used/README.md)
says what the theorem assumes, which functions the meaning of the source
shares with the compiler, and what else is proved of the module. On
2026-12-23 the compiled Boymoo checker accepted the book with
`sh vm/proofs/reader/used.sh` from the repository root.

The statement takes only S and X. S includes the startup world and entry
declaration. X is the input to the entry. A result pair with car T
carries the returned string in its cdr. A pair with both fields NIL
denotes refusal, including a non-string return. NIL by itself means
no finite observation. The source obtains packages from the document
and the IR interpreter reads them from the module. Each primitive is
computed at the instruction that uses it.

The proof derives a finite list of completed call keys and a bound
on the refusal path. A key gives the function number and arguments.
Execution of the serialized rows supplies its value. Every schedule
giving a result agrees. The caller supplies no execution order,
primitive table, document witness or depth bound.

Both sides of the theorem can also be run, within a depth that is given.
The [tests](proofs/used/README.md#running-both-sides) compare them with
the executables that Kestrel builds, on 13 small programs and on 54 calls
that cover all 38 primitives.

### How the proofs fit together

The [proof guide](proofs/README.md#how-to-compose-the-proof) maps
the obligations to the books checked by the combined command above.
The [measurements](PROOF-SIZES.md) and [evidence](EVIDENCE.md) give
individual check commands and further examples.

1. **Read and resolve.** `KRG-EVENTS` relates the [reader](proofs/reader/README.md)
   to a traversal of source forms. `KRA-PATH` bounds all terminating
   attachment walks by the number of attachments. `KCF-GIVEN` obtains
   the document, scope and scheduling hypotheses for every text in which
   the compiler's check finds no fault.
2. **Compile and serialize.** The [Light equations](proofs/reader/SOURCE.md#equations-of-the-light-compiler)
   identify the translated recursion on its finite domains.
   `KRU-STABLE` and `KRU-UNIQUE` show that sufficient bounds give the
   same bytes. `KLV-CORRESPOND` relates expression lowering to name
   resolution and register allocation. `KFI-DELIVER` recovers the
   recorded functions from the image. `KUT-FRAMES` covers the least
   frame width, protected parameters, operand bounds, branches and
   terminal instructions.
3. **Construct the execution.** `KQN-SAME` establishes determinacy of
   finite source observations. `KJD-COMPILER` gives one schedule
   working under every valid extension of the primitive facts.
   `KQB-RESULT` justifies the package data read from the module,
   including omission when no scheduled body can observe it.
   `KJE-WITNESS` turns the schedule into a direct execution with
   primitive computation at each row. `KJE-EQUIVALENT` identifies
   the same observation when only the schedule is chosen.

Two supplementary checks from the repository root passed on
2026-12-22. The [layout test](proofs/functions/test-layout.py)
compiled 62 definitions. The frame and arity checks matched 18 small
probes and accepted the compiler test's 26 modules. The [key theorems](proofs/direct-ir/h-keys.statements)
established that completed user calls cannot override a primitive
result or refusal, and numeric calls cannot obtain a primitive answer.

```sh
sh vm/proofs/functions/packages.sh
python3 -B vm/proofs/functions/test-layout.py
KJE_CONTEXT=build/vm/direct-ir/keys sh vm/proofs/direct-ir/check.sh vm/proofs/direct-ir/h-keys
```

### What remains

The source evaluator uses the checked document, the shared expansion
of binding forms and the order of name discovery for numbering.
Interpreting quoted symbols requires the intended home packages
in the ACL2 world. The proof does not establish that every valid
Core program passes the checks or that every terminating evaluation
under an independent full Core semantics induces such a derivation.
It assumes correct Light translation and execution of the compiler.
The functional IR result leaves explicit stack transitions, memory
management, exact counters and concrete primitive implementations
to the implementation proofs.

## Back-end proof costs

[The estimate](BACKEND-PROOFS.md) for all five targets is 174–337
thousand lines of maintained proof source or 696–1,348 person-weeks
at 250 reviewed lines per week. It covers validating a delivered
executable against its module. It assumes reusable ISA theorems.
The four pilots below establish local steps under stated hypotheses.
They leave full linking, runtime, I/O and accounting proofs open.

On 2026-12-23 these checks passed from the repository root.
Source sizes include the selected ISA definitions and generated
statements. Certificate sizes include the startup audit.

| Pilot | Check | Source bytes | Certificate bytes |
|---|---|---:|---:|
| x86-64 Linux | `sh vm/x64/pilot/check.sh` | 489,813 | 2,950,588 |
| AArch64 Linux and macOS | `sh vm/a64/pilot/check.sh` | 263,190 | 406,926 |
| RV64I with Zmmul | `sh vm/backend-pilot/check.sh` | 247,990 | 660,493 |
| WebAssembly with WASI | `sh vm/wasm/pilot/fetch.sh` | 174,968 | 297,545 |

The x64 pilot checked six machine-state theorems for a move, a
conditional branch and a jump. The checker rejected an altered store.
The [AArch64 pilot](a64/PROOFS.md#checked-control-transfers) uses
`A64-CPU-STEP` on five emitted words common to both targets. Under
memory hypotheses it covers the frame load, both conditional paths,
a direct jump and an indirect return branch. The RV64 pilot includes
decoding, a move, both conditional paths and a jump. The
[WebAssembly pilot](wasm/PROOFS.md#decoding-and-fetching-the-branch)
decodes and fetches the three-byte branch suffix and selects the
successor using the integer and parametric executors on symbolic stacks.

Measure the pilot inputs and certificates after the checks.

```sh
for d in build/vm/x64-pilot build/vm/a64-pilot build/vm/backend-pilot
do
  python3 -B vm/tools/size.py "$d/pilot.statements" "$d/pilot.structured"
  python3 -B vm/tools/size.py "$d/pilot.proofs" "$d/kernel.proofs"
done
d=build/vm/wasm/pilot/fetch
python3 -B vm/tools/size.py "$d/all.statements" "$d/all.structured"
python3 -B vm/tools/size.py "$d/all.proofs" "$d/startup.proofs"
```

## Exact resources

An instruction costs one step. A register and each of the two words
of a frame header cost eight bytes. The peak includes all frames and
the allocated dynamic heap immediately before collection. Collection
takes place at an IR-defined threshold. It retains distinct objects
reachable from every register of every frame, preserving sharing.
The next threshold is the greater of 8 MiB and twice the retained size.
The [worked proofs](resource/README.md) include reversal of an arbitrary
byte string, and threshold boundaries.
The [proof measurements](PROOF-SIZES.md) give the checking commands.

A finite target can run out of memory or exceed a counter or branch
range. Such failures are outside the guest outcomes. The run contract
requires an exact answer and counts whenever a guest outcome is reported.

On 2026-12-15, from the repository root,
`python3 -B vm/resource/test.py --native` confirmed 16 predictions on
each of the four locally executable targets and compared all ten
reversal outputs with the native compiler's results.