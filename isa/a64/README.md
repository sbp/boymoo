# A64 user processes

These books describe the little-endian integer A64 instructions used by the
Boymoo compiler and the A64 bootstrap targets. They run at exception level
zero, the processor's user level, with one Linux or macOS thread. The
instruction definitions follow the *Arm Architecture Reference Manual for
A-profile architecture*, DDI 0487. The shared memory book provides mappings
with read, write and execute permissions.

## Entry points

The definitions are in the ACL2 package `BOYMOO-ISA`.

- `(a64-decode word)` decodes a 32-bit instruction word. Permanently undefined
  and unsupported encodings give `(:undefined word)` and
  `(:not-modelled word)` respectively.
- `(a64-state registers sp pc nzcv memory environment)` constructs a state.
  The register list contains X0 through X30, with zero for missing values.
  The four bits of NZCV hold the negative, zero, carry and overflow flags
  from high to low. Register encoding 31 selects the stack pointer or
  the zero register according to the instruction operand.
- `(a64-step platform machine)` gives a stop reason and the next state as
  two values. `platform` is `:linux` or `:macos`. A nil reason records a
  completed instruction. `(a64-run steps platform machine)` runs for up to
  the given number of instructions and returns `:limit` when it uses that
  budget.
- `(a64-linux-load file input)` gives a reason and the initial Linux state.
  `(a64-linux-load-with-page-size file input page-size)` selects a Linux
  process page size of 4, 16 or 64 KiB. `(a64-macos-load file input base)`
  loads the Mach-O text segment at the supplied address.
- `(a64-behaviour file input steps)` gives the stop reason, the exit byte
  or nil, standard output, and standard error as four values. `file` is
  a byte string or list of octets. The streams are lists of octets.
  A loader refusal gives empty output. A stop during execution preserves
  the output already produced. `(a64-macos-behaviour file input steps base)`
  gives the same result at an explicit Mach-O base. The usual entry point
  uses the preferred Mach-O base, `0x100000000`.

The processor profile uses untagged user addresses and Normal memory with
little-endian data accesses. Instruction fetch checks execute permission
and four-byte alignment. Ordinary data transfers may be unaligned, and
stack-pointer transfers require a 16-byte-aligned stack pointer. Faults,
unsupported instructions and instruction variants with constrained
unpredictable effects stop explicitly. Privileged, floating-point and
vector instructions are outside this profile.

## Linux

The ELF loader uses the *System V Application Binary Interface* and its
AArch64 processor supplement. It loads a static little-endian ELF64
executable for machine 183 and creates an aligned stack with one
argument, `program`, an empty environment vector and an auxiliary vector.
The stack, credentials, auxiliary data and automatic mapping addresses
are choices of the modeled environment. The virtual dynamic shared object
provided by the kernel and startup by an ELF interpreter are outside this
model.

The binding follows the arm64 entry in Linux `syscall(2)` and the generic
Linux syscall numbers. SVC takes the number in W8 and arguments in X0
through X5, regardless of the SVC immediate. The compiler uses `svc #0`.
A returning call writes X0, with a negative error number when applicable.
The shared Linux book handles `read`, `write`,
`exit`, `exit_group`, `sysinfo` (179), anonymous private `mmap` with optional `MAP_FIXED`
and `MAP_NORESERVE`, `munmap`, and `madvise` with `MADV_DONTNEED`.

## macOS

The loader uses the `mach_header_64`, `segment_command_64` and
`entry_point_command` formats from the macOS SDK's `mach-o/loader.h`.
It installs `__TEXT` with read and execute permissions, optional
zero-filled `__DATA` with read and write permissions, and `__LINKEDIT`
with read permission. `__PAGEZERO` reserves the low address interval
with no permissions. The process map uses 16 KiB pages.

### Authorization and entry state

Dyld authorization is the external premise that the kernel admits the
arm64 executable under its execution and signing policy, the system dyld
named by `LC_LOAD_DYLINKER` starts it, and dyld reaches `LC_MAIN` with the
specified image installed. The model begins at that transfer. It treats
signature bytes as opaque and requires the nonempty `LC_CODE_SIGNATURE`
file range to lie within `__LINKEDIT`. Signature verification and dyld's
execution and policy checks belong to the premise. Loader success is the
result of the structural checks in `a64-macho-parse-string` and the base
and stack bounds in `a64-macos-load`.

The structural checks require zero relocations in the section headers and
zero undefined symbols when `LC_DYSYMTAB` is present. The compiler layout
has zero offset and size fields throughout `LC_DYLD_INFO_ONLY`. The seed
layout uses `LC_DYLD_CHAINED_FIXUPS` with zero imports and a zero chain
offset for each segment. The accepted command set contains no dylib load
commands. In this profile all loadable segments move by the same slide,
and the low guard stays in place. Since `__TEXT.fileoff` is zero, the
entry PC is the actual text base plus `LC_MAIN.entryoff`. The loader checks
that the offset is aligned and covers an instruction in `__TEXT`, and
requires a zero `LC_MAIN.stacksize`.

The caller supplies a 16 KiB-aligned text base at or above the preferred
base. The modeled handoff places `argc`, `argv`, `envp` and the Apple
vector in X0 through X3. It supplies one argument, `program`, an empty
environment, and a null-terminated Apple vector containing
`executable_path=program`. It supplies a 16-byte-aligned SP in a fixed
8 MiB read-write stack, with the vectors immediately above SP. The stack
address, register values X4 through X30, NZCV and the automatic mapping
addresses are explicit choices of the modeled environment. Registers X4
through X30 and NZCV start at zero. In the compiler's `macos.lisp`,
`os:main` starts with `BL` to `rt:start`, which replaces the initial
return address. The supported program exit path is a system call.

On 2026-11-30, `sh isa/a64/test-dyld-start.sh compiler` assembled an
entry-state probe, wrapped it with the compiler's `macho-executable`,
and started it four times with `env -i` on an Apple M1. The command saves
the raw captures, `otool -l` and `codesign --display --verbose=4` output.

| Property | Evidence from the probe |
| --- | --- |
| Admission and segment layout | Native execution reached the probe. The metadata shows initial permissions 0, 5 and 1 for `__PAGEZERO`, `__TEXT` and `__LINKEDIT`, an empty `LC_DYLD_INFO_ONLY`, and an embedded ad hoc SHA-256 signature. The signature occupies 256 bytes starting at file offset 16,384 and uses 4 KiB hash slots. |
| Entry and slide | The probe read the Mach-O magic 4,096 bytes before its own entry address, matching `LC_MAIN.entryoff`. All four native slides were distinct and aligned to 16 KiB, the page size reported by `getconf PAGESIZE`. |
| Stack and vectors | The probe wrote a 352-byte capture below a 16-byte-aligned initial SP. All four runs observed X0 equal to one, a terminated argument vector naming the probe, an empty environment vector, and an Apple vector whose first string began `executable_path=`. `LC_MAIN.stacksize` was zero and the launcher reported an 8,176 KiB stack limit. |
| Other entry values | All four runs observed NZCV equal to 8, 22 nonzero registers in X4 through X30 including X30, additional Apple strings, and `argv` 576 bytes above SP. These observations identify the modeled register initialization, fixed stack layout and vector contents as environment choices. |

On the same date, `otool -l bootstrap/alpha.macos` showed the seed's
zero-filled `__DATA` and its 64-byte `LC_DYLD_CHAINED_FIXUPS` payload at
file offset 16,384. On the little-endian host,
`od -An -v -t u4 -j 16384 -N 64 bootstrap/alpha.macos` showed zero
imports and a starts table with four zero segment offsets.

Darwin uses `svc #0x80`, the syscall number in the low 32 bits of X16,
and arguments in X0 through X5. For the supported returning calls,
carry is clear on success and set on error. X0 holds the result or a
positive error number, X1 is cleared, and the other three condition
flags retain their values. The syscall numbers, mapping flags, and
address constants follow the XNU syscall, memory-mapping and arm64
virtual-memory headers.

Darwin `mmap` covers the private anonymous read-write mappings made by
the executables, including the fixed mappings used to replace existing
read-write pages with zero-filled pages. `munmap` removes the rounded
page interval.
The automatically chosen addresses follow a deterministic placement
policy. The standard streams model finite input and two buffered
outputs. The model stops explicitly on unsupported system calls,
partially accessible transfers and other variants of syscall arguments.

Darwin call 202 supports the read of `hw.memsize` by `sysctl`. The
name is the two 32-bit integers 6 and 24. The caller supplies an
eight-byte result buffer, a pointer to the length 8 and no new value.
The call writes the physical memory size in bytes and the length 8.
Field 5 of the environment, counting from zero, supplies the size
(8 GiB by default) or NIL to refuse the call with error 1.

## Theorems

- `a64-read-reg-of-write-reg`, `a64-fields-of-set-pc` and
  `a64-other-flags-of-set-c` give state read-over-write rules.
- `a64-fetch-when-executable` and the `a64-cpu-step-of-*` rules connect
  the instruction bytes, the decoded operation and the state transition.
  `a64-run-of-sum` composes consecutive step budgets.
- `assembler.lisp` relates the compiler's assembly items to decoded
  instructions. `assembler-exec.lisp` gives CPU and run effects for all
  67 instruction item types, including multiword expansions, and byte
  and layout equations for the four data and label item types.
- `writer.lisp` includes the compiler's Linux and macOS writers.
  `a64-elf-writer-load` and `a64-macho-writer-load` give the exact initial
  state of those files for an image with a consistent byte count and a
  complete aligned entry instruction. The ELF image is written into the
  read-execute segment at `0x401000`. Mach-O writes the image at
  `base + 0x1000` in the read-execute text segment and installs the
  read-only link-edit segment. The Mach-O theorem applies to every aligned
  base that the loader admits below the stack. The corresponding
  `a64-pc-after-elf-writer-load` and `a64-pc-after-macho-writer-load` rules
  give the initial PC at the image address plus the entry offset.
  `a64-elf-writer-entry-image` and `a64-macho-writer-entry-image` combine
  loader success, the PC, exact image readback and the permission check
  on the full image interval after stack setup. The ELF
  `a64-elf-writer-load-with-page-size` and
  `a64-elf-writer-entry-image-with-page-size` rules cover the explicit
  Linux loader with 4, 16 or 64 KiB pages.
- `a64-linux-load-after-elf-load` composes the shared ELF loading
  theorem with `a64-linux-entry-registers`. The shared Linux book
  provides the syscall effects. `a64-linux-svc-preserves-flags-and-sp`
  gives the architecture's preserved flags and stack pointer.
- `a64-macos-load-after-parse`, `a64-pc-after-macos-load` and
  `a64-darwin-entry-registers` describe the relocated image and the
  dyld entry state. The `a64-darwin-*-effect` rules give the updates
  for I/O, mappings and the query of physical memory.
  `a64-darwin-return-registers` gives X0, X1 and carry.
  `a64-darwin-return-preserves-other-flags` gives N, Z and V, and
  `a64-darwin-exit-status-after-call` gives the exit byte.

## Build and validation

Run the commands from the repository root. The build writes runtime
certificates and logs under `build/isa/a64/books/`. `ACL2` names the ACL2
command and can include arguments. `A64_BUILD` changes the runtime
output directory.

```sh
sh isa/a64/build.sh certify compiler
sh isa/a64/build.sh light compiler
sh isa/a64/build.sh native
sh isa/a64/build.sh measure
```

The commands request certification of the runtime, assembler
correspondence, assembler execution and file-writer books, check the
joined sources with ACL2 Light, and build the two simulator entries. The
compiler directory argument enables the compiler-linked books and the
check of 182 instruction cases with Apple Clang and LLVM objdump. On
other systems than macOS the script leaves that check out and says so.

The simulator reads three unsigned little-endian 64-bit integers,
then the image and its input. The integers give the step budget, the
Mach-O base and the image size in bytes. A zero base selects the default
loader. The simulator writes the stop keyword name terminated by a zero
byte, one status byte, the stdout length as a little-endian 64-bit value,
and the two output streams. The status byte is meaningful at `EXIT`.
The measured simulator prefixes this result with the number of steps
consumed and the final PC, each a little-endian 64-bit integer. An exit
or fault consumes one step. The theorem `a64-run-measured-agrees-with-run`
equates the measured run's reason and final state with those of `a64-run`.

The checks below were run on 2026-11-30.

- `sh isa/a64/native-test.sh check`
  compared 50 native instruction snapshots on an Apple M1 with certified
  execution. The snapshots include X0 through X7, SP, X30, NZCV and
  64 bytes of memory. The instruction words are read from the executable.
- `sh isa/a64/test-behaviour.sh bootstrap/alpha.macos bootstrap/alpha.a64 build/isa/a64/compiler-probe.a64`
  compared six native macOS runs with twelve simulations, at the preferred
  base and after a 16 KiB slide. The six runs cover three Alpha programs,
  two inputs to a Boymoo-compiled program, and a standalone Darwin syscall
  program. Five Linux simulations matched the associated macOS exits and
  byte streams.

The Darwin syscall program tests carry and preservation of the zero flag,
descriptor and buffer errors, page rounding, fixed replacement, unmapping,
both output streams and exit-status truncation. Its output descriptors
are pipes.

### Native instruction validation

On 2026-11-30, `sh isa/a64/exec-validation/check.sh` compared 44,440
captures from 843 instruction snippets on an Apple M1 with the production
decoder and execution book compiled by Boymoo. It compares general
registers, SP, X30, NZCV, memory and arrival at the native return address.
The inputs include boundary values, deterministic xorshift values, and all
combinations of condition code and initial NZCV for integer selects and
conditional branches.

The independent scalar checks use the `AddWithCarry` equations for the
width-limited result, unsigned carry and signed overflow of ADDS, SUBS,
ADCS and SBCS. Subtraction complements its second operand. Register shifts
reduce their counts modulo the operand width. BFM, SBFM and UBFM use
the rotated write mask and the transfer mask from `DecodeBitMasks`,
including their shift, extraction, insertion and extension aliases.
CSEL, CSINC, CSINV and CSNEG use the first operand on a true condition
and select or transform the second operand on a false condition. They
preserve NZCV.
MADD and MSUB use a width-limited sum or difference, and UMULH and SMULH
select the unsigned or signed high half. UDIV and SDIV give zero for a
zero divisor. SDIV truncates toward zero and reduces the signed minimum
divided by minus one to the operand width.

The transfer checks compare the entire 64-byte scratch span, the transfer
registers and base writeback for immediate and extended register offsets,
single transfers and pairs. An SP-based transfer checks the alignment of
the original SP before applying the offset. An aligned original SP can
be updated by writeback to an address aligned to eight bytes. The macOS
profile reports a stack alignment fault for a misaligned original SP.
ADR uses the instruction address and ADRP uses its 4 KiB instruction page,
independent of the process mapping page size. Register 31 selects SP,
WSP or the zero register according to the encoding. The native capture
also reads the reserved macOS platform register X18 and checks its
preservation without changing it.

On 2026-11-30, `sh isa/a64/test-decode-sweep.sh` compared 1,217,576
words with the disassembler and found zero unaccounted disagreements.
Its report lists 1,412 intentional profile refusals for noncanonical
multiply-high encodings and constrained-unpredictable register overlaps.

### Compiled executable comparisons

`compare-executable.sh` runs a macOS executable natively with an empty
environment and in the measured simulator. It compares the exit byte,
standard output and standard error byte for byte. It reports the native
and simulated wall times and records the stop, step count and final PC.
The simulated time includes loading the executable, and both times
exclude compilation and input preparation.

On 2026-12-22 the commands below ran the compiled byte-transform probe on
the bytes `4e 00 ff`, on an Apple M1. Both runs exited with status zero,
wrote the same eight bytes and left standard error empty. The simulator
took 369,997 steps and 1.10 s, and the native program 0.18 s.

```sh
work=build/isa/a64/executable-comparisons
mkdir -p "$work"
sh isa/a64/build.sh measure
sh isa/native.sh -e ACL2::A64-EXECUTABLE-PROBE -h 2 \
  -o "$work/probe" isa/a64/executable-probe.lisp
printf 'N\000\377' > "$work/probe.input"
sh isa/a64/compare-executable.sh "$work/probe" "$work/probe.input" 1000000 "$work/probe-result"
```

### Native Linux comparisons

Build the Linux probe and copy the Linux seed before checking under Linux.

```sh
mkdir -p build/isa/a64
sh isa/light.sh -o build/isa/a64/executable-probe.core \
  isa/a64/executable-probe.lisp
. compiler/target.sh
{
  cat build/isa/a64/executable-probe.core
  entry_statement ACL2::A64-EXECUTABLE-PROBE
  target_statement a64
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT 2)\n'
} | build/compiler/compiler-2 > build/isa/a64/compiler-probe.a64
cp bootstrap/alpha.a64 build/isa/a64/alpha.a64
chmod +x build/isa/a64/alpha.a64 build/isa/a64/compiler-probe.a64
getconf PAGESIZE
sh isa/a64/test-behaviour.sh --linux-native \
  build/isa/a64/alpha.a64 build/isa/a64/compiler-probe.a64
```

On 2026-11-30, the native Linux harness passed all five cases on AArch64
Linux 6.8 with 4 KiB pages. The SVC immediate diagnostic in
`isa/linux/validation/probe.sh` also exited 66 with empty output and error
streams in both the model and the kernel. The diagnostic uses
`svc #0x55`, W8 equal to 94 and X0 equal to `0x142`. Build it with
`sh isa/linux/validation/probe.sh build build/isa/a64/linux-probe`, and
compare `sh isa/linux/validation/probe.sh model build/isa/a64/linux-probe build/isa/a64/simulator`
with `sh isa/linux/validation/probe.sh kernel build/isa/a64/linux-probe`
on a native Linux host.
