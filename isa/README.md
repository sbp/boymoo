# Theories of machines

This directory holds theories of the four machines for which Boymoo writes code: definitions, in ACL2 Light, of what a machine and its operating system do with the bytes of an executable file and of its standard input, down to the bytes the process writes and the status it exits with. They are the basis of proofs about the executables that the compiler of `compiler/` and the bootstrap of `bootstrap/` write, such as a proof that the compiler preserves the meaning of the programs it compiles, or that a seed interprets Alpha.

| Machine | Directory | Behaviour function | README |
|---|---|---|---|
| x86-64 in 64-bit mode, a user process of Linux | `x64/` | `(x64-behaviour FILE INPUT STEPS)` | [x64/README.md](x64/README.md) |
| AArch64, the A64 instruction set at EL0, a user process of Linux or of macOS | `a64/` | `(a64-behaviour FILE INPUT STEPS)`, `a64-macos-behaviour` | [a64/README.md](a64/README.md) |
| RV64I with the Zmmul extension, a user process of Linux | `rv64/` | `(rv64-behaviour FILE INPUT STEPS)` | [rv64/README.md](rv64/README.md) |
| WebAssembly, its integer instructions, with WASI preview 1 | `wasm/` | `(wasm-behaviour FILE INPUT STEPS)` | [wasm/README.md](wasm/README.md) |

A behaviour function takes the bytes of an executable file, the bytes of standard input and a number of steps, and gives the exit status and the bytes written to standard output and standard error, or the reason the run stopped: a fault, an instruction or system call that is not modelled, or the end of the steps.

## What a theory holds

Each theory defines the state of the machine and of its process; a decoder from bytes to instructions, which is total and gives an explicit refusal for every encoding it does not model, never a wrong instruction; the semantics of each instruction, citing the section of the reference it follows; a step and a run of many steps; the system calls of a single-threaded process; a loader from the bytes of an executable file to the state in which its first instruction runs; and the behaviour function. Where a reference leaves a result undefined or unpredictable, the theory does not choose one silently: the run stops, or the value comes from an argument over which a theorem may quantify.

Each also proves the theorems that later proofs need: read-over-write for the parts of the state; the effect of one step at a state that holds a known instruction, with the conditions under which it cannot fault and the parts of the state it leaves unchanged; the composition of runs; the effect of each system call; and the state the loader gives. For the two machines that the compiler targets, the theories also prove the bridge from the compiler's own books to the machine. Each item of the compiler's assemblers (`compiler/a64.lisp`, `compiler/x64.lisp`) decodes as the instruction it means, and running its bytes has the effect it means (`a64/assembler-exec.lisp`, `x64/assembly-step.lisp`). Loading the executable files that `compiler/macos.lisp` and `compiler/linux.lisp` write places the image with its permissions and starts at its entry (`a64/writer.lisp`, `x64/loader-compiler.lisp`). For WebAssembly, `wasm/module-activation-typing.lisp` proves that validation is sound for the integer subset with direct calls.

## The shared books

| Path | What it is |
|---|---|
| `package.lsp` | The package `BOYMOO-ISA`, which every book of this directory is in. The names of each theory begin with its directory's name, and those of the shared books with `bits-`, `mem-`, `elf-` and `linux-`. |
| [`bits/`](bits/README.md) | Arithmetic on strings of bits as naturals, built from `ash`, `logxor` and the arithmetic primitives so that it runs fast when compiled, with theorems that equate it with ACL2's functions. |
| [`memory/`](memory/README.md) | The memory of a process: bytes at natural addresses with permissions to read, write and execute, in a canonical representation with logarithmic access. |
| [`elf/`](elf/README.md) | Reading an ELF64 executable and loading its segments. |
| [`linux/`](linux/README.md) | The shared Linux book handles `read`, `write`, `exit`, `exit_group`, `sysinfo`, `mmap`, `munmap` and `madvise`. |
| `light.sh` | `sh isa/light.sh [-o CORE] FILE...` checks that books, joined in the order in which ACL2 includes them after `isa/package.lsp`, are ACL2 Light (the header of `bootstrap/light-to-core.core` defines it), with the compiled light-to-core. |
| `simulators.sh` | `sh isa/simulators.sh [DIRECTORY]` compiles the four theories as simulators and compares each with real executions. |
| `native.sh` | `sh isa/native.sh -e ENTRY -o EXECUTABLE [-h MIB] FILE...` compiles books with an entry function into an executable for this machine, with light-to-core and the compiled compiler. Each theory has such an entry, which makes its definitions a simulator. |

## References

The theories follow the manufacturers' and the standards' documents: the *Intel 64 and IA-32 Architectures Software Developer's Manual*; the *Arm Architecture Reference Manual for A-profile architecture* (DDI 0487); *The RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture*; the *WebAssembly Core Specification* and WASI preview 1 (`wasi_snapshot_preview1`); and, for the systems, the Linux system calls' manual pages, the *System V Application Binary Interface* and its processor supplements, and the Mach-O format and Darwin's system calls. Other theories of these machines were read and compared, never copied: ACL2's `projects/x86isa/` and `kestrel/risc-v/`, and Metamath Zero's `examples/x86.mm0` and `examples/x86.mm1`. The comparisons found two departures from the references in those theories: the RISC-V model distributed with ACL2 8.7 omits the sign extension of LW and SUBW and shifts the products of MULH, MULHSU and MULHU the wrong way ([rv64/README.md](rv64/README.md#comparison-with-acl2s-risc-v-model)), and the overflow flag of NEG in Metamath Zero's x86-64 theory is wrong for negative operands ([x64/README.md](x64/README.md#instruction-edge-cases)).

## Certification and checks

To certify each theory and its shared books, run the following commands
from the root of the repository. The variable `ACL2` names the ACL2
command and defaults to `acl2`.

| Theory | Certification command |
|---|---|
| RV64 | `sh isa/rv64/build.sh` |
| x86-64 | `sh isa/x64/build.sh -d build/isa/x64/certification -c build/compiler/acl2` |
| A64 | `sh isa/a64/build.sh certify compiler` |
| WebAssembly | `sh isa/wasm/build.sh` |

On 2026-12-25 ACL2 certified the four theories with these commands,
including the theorems about the system calls for memory size.

On the same date the compiled Light translator accepted the four theories
with the commands below. The RV64 command is in the
[RV64 guide](rv64/README.md#certification-and-validation).
This checks the executable definitions.

```sh
sh isa/light.sh $(sh isa/x64/build.sh --files)
sh isa/light.sh $(sh isa/wasm/build.sh --files)
sh isa/a64/build.sh light
```

The x86-64 command needs the certified books of the compiler in `build/compiler/acl2`, which `sh compiler/build.sh` writes. Each theory was also run, compiled as a simulator, against real executions. `sh isa/simulators.sh` compiles the four simulators and makes the comparisons below. On 2026-12-22 they all passed on an Apple M1, in 26 seconds:

- **RV64**: `sh isa/rv64/validate.sh SIMULATOR bootstrap/alpha.rv64 bootstrap/alpha.macos bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta` passed all its cases: the seed `alpha.rv64` in the simulator and `alpha.macos` natively on the same programs in Alpha, including the bootstrap's compiler from Beta, gave the same bytes and statuses.
- **x86-64**: `sh isa/x64/validation/seed.sh SIMULATOR bootstrap/alpha.x64 bootstrap/alpha.macos DIRECTORY` printed `Five Alpha seed observations matched.`
- **A64**: `sh isa/a64/test-behaviour.sh bootstrap/alpha.macos bootstrap/alpha.a64` printed `12 macOS simulations agreed with 6 native runs` and `3 Linux seed simulations agreed with native macOS seed runs`, on an Apple M1.
- **WebAssembly**: `node isa/wasm/differential.mjs --simulator SIMULATOR --seeds bootstrap/alpha.wasm bootstrap/alpha.macos --writer bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta` printed `61 module checks passed`, `3 Alpha seed checks passed` and `Bootstrap writer check passed`, with Node 22.14.0.

The README of each theory gives its other checks, each with its command and date: decoders against the system's assemblers and disassemblers, instructions against an Apple M1, against Rosetta 2 and against Node, the shared Linux book against Linux 6.8 on aarch64, and programs that Boymoo compiled, run in the simulators and natively with the same results.

## What is not established

- No RISC-V machine or emulator was available: the RV64 semantics rests on the references, on the comparison with ACL2's RISC-V model, and on programs run in the simulator and compared with the same programs on another machine.
- No x86-64 processor was available. Instructions were compared with Rosetta 2, and Linux executables run only under QEMU's user mode. Both depart from a kernel on x86-64 at `syscall` (neither writes RCX and R11) and QEMU ignores `madvise`, so those effects rest on the Intel manual and on the Linux kernel's documentation, not on an observation.
- The soundness of WebAssembly validation is proved for direct calls; whole invocations with indirect calls or calls of WASI remain to be proved.
- Floating point, vector instructions, privileged state, signals other than the fault that ends a process, threads and every system call not named above are outside the theories, and each is refused explicitly.
