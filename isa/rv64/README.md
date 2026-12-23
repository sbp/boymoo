# RV64 Linux process theory

This theory runs a static Linux user process from its executable file and
standard input. It models RV64I and the multiplication instructions of
Zmmul. The instruction definitions follow the RISC-V Instruction Set
Manual, Volume I, “RV32I Base Integer Instruction Set”, “RV64I Base
Integer Instruction Set” and “Zmmul Extension for Integer
Multiplication”. The system binding follows the RISC-V ELF psABI and
the Linux system-call interface.

## Machine and process

The state contains a 64-bit program counter, the integer registers, byte
memory and the Linux process environment. Register x0 reads as zero.
Addresses and register writes reduce to 64 bits. The decoder has a
32-bit instruction-word entry and a little-endian byte-list entry.
Instruction fetches require four-byte alignment and execute permission.
This execution environment uses naturally aligned data accesses.
A misaligned access or a denied memory access stops with a fault.
`EBREAK` stops with a breakpoint. `FENCE` advances in a single-thread
execution.

Compressed instructions, division, floating-point and vector instructions,
privileged execution, control and status register accesses, interrupts
and signals are outside the represented instruction and process model.
The decoder reports unsupported or undefined encodings explicitly.

The ELF loader accepts static little-endian RISC-V `ET_EXEC` files with
zero RISC-V header flags, using 4096-byte pages and the lower 256 GiB of
the Sv39 address space. The process starts at the ELF entry with x2
pointing to a 16-byte-aligned stack. Its stack contains the argument
count, argument and environment vectors, and the auxiliary vector.
The remaining registers start at zero. The model uses a fixed initial
stack extent and supplies kernel-provided auxiliary values through a
startup argument. A virtual dynamic shared object and automatic stack
growth are outside this process model.
[Shared ELF loader](../elf/README.md)

`ECALL` reads the number from a7 and up to six arguments from a0 through
a5. The supported calls are `read` (63), `write` (64), `exit` (93),
`exit_group` (94), `munmap` (215), `mmap` (222) and `madvise`
(233). A returning call writes its result to a0 and advances the program
counter by four. The run stops on exit or an unsupported call.
[Shared Linux process interface](../linux/README.md)

## Entry points and proofs

- `(rv64-load file input)` gives `(mv stop state)`. FILE is a byte string
  or a list of octets. INPUT is a list of octets. The default uses one
  argument, `"program"`, an empty environment vector, a fixed stack top
  and explicit auxiliary values. `rv64-startup` supplies the stack top,
  argument strings, environment strings, executable name, sixteen
  octets for `AT_RANDOM` and extra auxiliary entries.
  `rv64-load-with-startup` takes these choices explicitly.
- `(rv64-step state)` and `(rv64-run steps state)` return `(mv stop
  state)`. A successful step gives `nil`. A run reports `:steps`
  when its budget is exhausted. An instruction that stops reports its
  reason even on the last allotted step.
- `(rv64-behaviour file input steps)` returns `(mv stop status stdout
  stderr)`. The status is the exit byte or `nil`. Both streams are
  lists in write order. `rv64-behaviour-with-startup` adds an explicit
  startup argument.

The state book proves how each accessor reads after a field update.
The step book gives single-instruction rules for the represented
families, the fetch faults and `ECALL`. `rv64-run-append` relates a
combined run to a run of its prefix followed by a run of its suffix.
The syscall book proves which registers are preserved and how the
return value reaches a0. The load book proves that startup keeps the
entry address and input stream and aligns x2 to 16 bytes.
`rv64-load-of-single-segment-header` connects an executable's byte fields
to its loaded file memory, initial stack, entry PC and process environment.
The shared books give the ELF mapping and syscall effects.

## Certification and validation

Run these commands from the repository root. The certifier uses ACL2 8.7
through the command in `ACL2` and writes its certificates and logs to
`build/isa/rv64/books/` by default. A directory argument selects a
different destination.

```sh
sh isa/rv64/build.sh

sh isa/light.sh isa/package.lsp \
  isa/bits/bits.lisp isa/memory/memory.lisp isa/elf/elf.lisp isa/linux/linux.lisp \
  isa/rv64/state.lisp isa/rv64/decode.lisp isa/rv64/execute.lisp \
  isa/rv64/syscall.lisp isa/rv64/step.lisp isa/rv64/load.lisp isa/rv64/behaviour.lisp
```

On 2026-11-30 the build certified all eleven books and the ACL2 Light
command printed `accepted`. The same program compiled into a native
simulator with the following command.

```sh
mkdir -p build/isa/rv64/system-check
sh isa/native.sh -e BOYMOO-ISA::RV64-MAIN \
  -o build/isa/rv64/system-check/rv64.native isa/package.lsp \
  isa/bits/bits.lisp isa/memory/memory.lisp isa/elf/elf.lisp isa/linux/linux.lisp \
  isa/rv64/state.lisp isa/rv64/decode.lisp isa/rv64/execute.lisp \
  isa/rv64/syscall.lisp isa/rv64/step.lisp isa/rv64/load.lisp isa/rv64/behaviour.lisp
```

On 2026-11-30 the decoder check below passed 73 instruction samples and
the raw encoding cases. It assembles with GNU Binutils for
`rv64i_zmmul`, compares the disassembly with the source, and checks the
decoder results in ACL2.

```sh
sh isa/rv64/validate-decode.sh
```

The simulator input frame holds the executable length, the step budget,
the executable and all remaining bytes as standard input. The two
numbers are eight-byte little-endian unsigned integers. The output
starts with the uppercase stop name and a line feed, then one exit-status
byte, the eight-byte little-endian stdout length, stdout and stderr.
The status byte is zero when there is no exit status.

On 2026-11-30 the command below matched `alpha.rv64` in the simulator
against the native `alpha.macos` on literal output, arithmetic, array
access, binary program input and a syntax failure. The check compared
the exit status and both byte streams. The same command compared a
Gamma program compiled for both targets. It used anonymous `mmap`,
read a byte and observed end of input, wrote `0xff` to stdout and
`!` to stderr, and exited with status 37. The simulator ran
`beta-to-alpha.alpha` on a sample with an RV64 assembly row, packed
bytes, an octet and a hexadecimal literal. Its 174 output bytes agreed
with the macOS seed, and both seeds ran the translated Alpha to produce
`ABC` and a line feed. The zero-step case reported exhaustion. The
suite completed in 3.14 seconds measured with `time -p`. The execution
cases used the macOS seed or executable as their native reference.
[Shared Linux kernel validation](../linux/README.md#native-linux-validation)

```sh
sh isa/rv64/validate.sh build/isa/rv64/system-check/rv64.native \
  bootstrap/alpha.rv64 bootstrap/alpha.macos \
  bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta
```

## Comparison with ACL2's RISC-V model

No RISC-V machine or emulator was available to run the instructions, so
the execution book was compared with the executable semantics of the
RISC-V model among ACL2's books (`kestrel/risc-v/`, as distributed with
ACL2 8.7), loaded without certification and read, never copied. The
script takes the directory of that model and a directory of the RV64
books as `isa/rv64/build.sh` certifies them, and names its ACL2 command
in `ACL2`:

```sh
sh isa/rv64/validate-execution-reference.sh KESTREL-RISC-V CERTIFIED-BOOKS
```

Run on 2026-11-30, it printed `(:RV64-REFERENCE-OK 1296 34 59 0 0)`:
1,296 cases from the seed `0x5245463634` over 54 instructions and 34
fixtures for FENCE, ECALL, EBREAK and alignment, with 59 differences,
each confirmed by an independent computation of the manual's value,
and none unexplained. In all 59 the model of ACL2 8.7 departs from *The
RISC-V Instruction Set Manual, Volume I* and this theory follows it:
that model's LW and SUBW write their 32-bit results without the sign
extension that RV64I requires, and its MULH, MULHSU and MULHU shift the
product left by XLEN where the high half of the product is required.
