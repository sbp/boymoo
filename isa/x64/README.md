# x86-64 Linux

The theory defines the behaviour of one static x86-64 Linux process given
its executable bytes, its standard input and an instruction budget. Its
books are in the `BOYMOO-ISA` package and use the shared bit arithmetic,
memory, ELF64 loader and Linux calls.

## Instructions and state

The decoder covers the integer instruction forms used by the Boymoo
x86-64 assembler, compiler runtime, Gamma back end and Alpha seed. These
include register and memory moves, address computation, integer arithmetic
and logic, multiply and divide, shifts, bit scans and tests, condition
codes, control transfer, stack operations, byte string operations and
SYSCALL. The decoder handles the relevant 8-, 16-, 32- and 64-bit
operands, legacy high bytes, REX, ModRM, scaled index addressing and
RIP-relative addressing. The prefix 66 selects the supported 16-bit
integer data forms. Stack and address sizes are 64 bits. The decoder
validation examples are listed in
[decode-cases.txt](decode-cases.txt).

The state holds the sixteen general registers, the instruction pointer
RIP, the flags word RFLAGS, memory, the process environment, a terminal
reason and a stream of choices. The execution book follows the instruction
entries in Volume 2 of the *Intel 64 and IA-32 Architectures Software
Developer's Manual*, with the addressing and exception rules in Volumes
1 and 3A. The model uses four-level paging and checks instruction fetch,
data permissions and alignment. REP MOVSB counts as one instruction and
retains completed byte transfers if a later transfer faults.

Instructions outside the integer subset give an explicit refusal.
The unsupported domain includes floating point, vector instructions,
privileged execution and legacy prefix forms outside the decoder's subset.
Signals, interrupts, threads and time are outside the process model.

When the architecture leaves a flag or a register result undefined, the
executing instruction takes it from the next choice. A choice is a natural
number whose low 64 bits supply a register result. The higher bits supply
undefined flags at their architectural bit positions. A finite list of
choices can end in a natural number that supplies every subsequent choice.
Theorems intended to apply to every allowed result quantify over the
choice stream. The three-argument behaviour uses the constant zero stream.

## Linux process

The loader accepts static, little-endian ELF64 executables with machine
number 62. The shared loader installs the load segments and their
permissions, with zero-filled bytes for the part of a segment beyond its
file contents. RIP is the ELF entry. RSP points to a sixteen-byte-aligned
initial stack with an argument count, the argument and environment pointer
lists and the auxiliary vector. RDX starts at zero. The stack is readable
and writable, and a GNU stack header can request execute permission.
The stack layout follows the *System V
Application Binary Interface, AMD64 Architecture Processor Supplement*,
Sections 3.4.1 and 3.4.3.

The default layout uses 4096-byte pages, an eight-MiB stack ending at
`#x7fffffffe000`, one argument named `program`, an empty environment and
fixed auxiliary data. The exclusive user address limit is
`#x7ffffffff000`. The auxiliary vector gives the mapped program-header
address, its entry size and count, the ELF entry, the page size and the
other identifiers selected by the profile. The default page placement for
anonymous allocation begins at `#x100000000`. The stack contents and
mapping addresses are explicit parameters of the model. Supply an entry
stack image and mapping base with `x64-load-with-stack` to choose a
different layout. The model covers fixed stack mappings, static linking
and the supported anonymous mapping operations. Dynamic linking, the
kernel-provided virtual shared object and demand growth of the stack are
outside the profile.

The supplied mapping base must be page-aligned and between `#x10000`
and the user address limit, inclusive. The custom loader gives
`:bad-startup-mmap-base` for a base outside that range or alignment.

The SYSCALL instruction saves the continuation address in RCX and RFLAGS
with the resume flag cleared in R11 before control reaches the kernel.
See the *Intel 64 and IA-32 Architectures Software Developer's Manual*,
Volume 2, SYSCALL. The Linux binding takes the signed low 32 bits of RAX
as the call number and takes arguments from RDI, RSI, RDX, R10, R8 and R9.
A returning call keeps the saved registers, resumes with the saved user
flags and places the result in RAX. Negative errors use their 64-bit
representation. The ABI supplement's Appendix A gives the calling
convention. The Linux kernel's `entry_SYSCALL_64` and return paths in
`arch/x86/entry/entry_64.S` give the save and restore of the user state.

| Number | Call |
|---:|---|
| 0 | `read` from standard input |
| 1 | `write` to standard output or standard error |
| 9 | `mmap` of private anonymous pages, including `MAP_NORESERVE` and `MAP_FIXED` |
| 11 | `munmap` |
| 28 | `madvise` with `MADV_DONTNEED` for private anonymous pages |
| 60 | `exit` |
| 99 | `sysinfo` with the address of the result in RDI |
| 231 | `exit_group` |

The Linux manual pages `read(2)`, `write(2)`, `mmap(2)`, `munmap(2)`,
`madvise(2)`, `sysinfo(2)`, `_exit(2)` and `exit_group(2)` specify the shared operation
semantics. `madvise(2)` specifies zero-fill upon later access to a private
anonymous mapping after `MADV_DONTNEED`. An unknown number gives
`:unsupported-syscall`. An unsupported variant of a known call gives
`:unsupported-syscall-arguments`. The exit calls report the low eight
bits of their status argument. Standard input is a finite stream followed
by end of file. Each output stream records its writes in order. Partly
accessible transfers are outside the stream model.

## Entry points

| Function | Result |
|---|---|
| `(x64-decode bytes)` | Three values comprising the decoder status, the instruction and its byte count. |
| `(x64-step state)` | The state after one instruction, with a terminal reason when applicable. |
| `(x64-run steps state)` | The state after up to the supplied number of instructions. A terminal state is unchanged by further steps. |
| `(x64-load file input)` | A load reason and the initial state. A successful load gives a nil reason. |
| `(x64-load-with-stack file input base top sp stack-bytes mmap-base)` | The same result with a page-aligned stack range, the stack bytes starting at the aligned stack pointer and an explicit automatic mapping base. |
| `(x64-behaviour file input steps)` | `(reason exit-status stdout stderr)`, with byte lists in stream order. |
| `(x64-behaviour-with-choices file input steps choices)` | The same observation with supplied choices for undefined results. |

`file`, `input` and `stack-bytes` are lists of octets. The loader also
accepts an executable as a byte string. The reason is `:exit` for process
exit and `:fuel` for exhaustion of the instruction count. The status is
nil except on exit. A terminal observation preserves both streams.

Instruction stops include `:undefined-instruction`,
`:unsupported-instruction` and `:instruction-length`. Address checks
give `:noncanonical-address`, `:fetch-fault`, `:read-fault`,
`:write-fault` or `:alignment-check`. Invalid division gives
`:divide-error`. Load refusals and system-call stops carry their own
reason in the same field.

The compiled entry `BOYMOO-ISA::X64-MAIN` takes a byte string. Its first
eight bytes give the instruction budget and its next eight bytes give
the executable length, both little-endian. The executable bytes come
next, followed by the standard input bytes. The reply begins with the
one-byte length of the uppercase reason name and that name in ASCII.
It then gives the status byte, an eight-byte little-endian stdout length,
the stdout bytes and the stderr bytes. The status byte is zero for
reasons other than `EXIT`. A malformed frame gives `BAD-FRAME`.

## Theorems

- `x64-reg-of-set-reg` and `x64-fields-of-set-*` provide read-over-write
  rules for the state, with memory rules in the shared memory book.
- `x64-decode-result` describes all decoder result shapes and bounds a
  successful instruction length.
- `x64-decode-of-assembler-encode` covers the fixed instruction items of
  `compiler/x64.lisp`. `x64-decode-of-assembler-set` covers its two-instruction
  SET item. The label theorems cover jumps, calls and RIP-relative LEA,
  and `x64-assembler-emits-fixed-encoding` relates the fixed encoding to
  the bytes in the assembled image.
- `x64-step-of-assembled-*` and `x64-run-of-assembled-set` connect the
  assembler's executable bytes to the item effects. The relative-item
  theorems use the resolved label offsets. `x64-executable-bytes-at-p-of-append`
  splits an executable byte sequence at an instruction boundary.
- `x64-step-of-instruction-at-p` connects executable bytes at RIP to the
  corresponding instruction effect. The `x64-step-of-*` theorems
  specialize it to instruction families. `x64-step-when-safe` gives a
  sufficient condition for an ordinary instruction to complete without
  an instruction fault. `x64-step-preserves-register`,
  `x64-step-preserves-flag` and `x64-step-preserves-byte` describe the
  registers, flags and memory bytes outside an ordinary instruction's
  write set. `x64-step-preserves-memory-reads` covers whole reads outside
  that set. `x64-step-of-precise-stop` and
  `x64-step-keeps-rip-on-ordinary-stop` give the fault equations.
  `x64-run-add` composes runs.
- `x64-syscall-continuation` exposes the saved user registers. Each
  `x64-syscall-*` call theorem gives the binding to the shared operation.
  `x64-syscall-preserves-other-registers` identifies the preserved
  general registers.
- `x64-load-entry-registers` gives the initial registers.
  `x64-load-single-segment-writer-layout` gives the initial state for
  the two writers' common single-segment layout, under its stated ELF
  parsing and range hypotheses. `x64-load-of-single-segment-header`
  starts from the on-disk header fields.
- `x64-load-of-compiler-image` in `loader-compiler.lisp` starts from the
  file returned by `boymoo-compiler::x64-elf-image-executable` in
  `compiler/linux.lisp`. Its hypotheses give the total byte length of
  the image's string fragments, an entry offset within the image and a
  page-rounded image end at or below the default stack. The load succeeds,
  RIP is `#x401000` plus the entry offset, and each byte at `#x401000` plus
  an image offset equals the image byte there. Permissions at each image
  address are exactly those of the writer's readable, executable segment.

## Certification

From the repository root, `sh isa/x64/build.sh` copies and certifies the
shared and x86-64 books in `build/isa/x64/acl2`. The `-d` option selects a
different build directory. The `ACL2` environment variable selects the
command, with `acl2` as the default. Supply `-c build/compiler/acl2` to
certify the assembler encoding and execution books and the ELF writer
book with certified compiler books.
For logical evaluation at the ACL2 prompt use `(set-guard-checking :none)`.

Use the following command to certify the core, validation and compiler
correspondence books.

```sh
sh isa/x64/build.sh -d build/isa/x64/certification -c build/compiler/acl2
```

The following ACL2 Light check printed `accepted` on 2026-11-30.

```sh
sh isa/light.sh $(sh isa/x64/build.sh --files) \
  isa/x64/validation/rosetta.lisp isa/x64/validation/system.lisp
```

To check the compiler correspondence books with ACL2 Light, prefix the
compiler package, assembler and Linux books. The joined text printed
`accepted` on 2026-11-30.

```sh
sh isa/light.sh compiler/package.lsp compiler/a64.lisp compiler/x64.lisp \
  compiler/linux.lisp $(sh isa/x64/build.sh --files) isa/x64/decode-assembly.lisp \
  isa/x64/assembly-step.lisp isa/x64/loader-compiler.lisp
```

## Validation

With the compiled Boymoo tools available, the following commands build
and check the simulator on macOS on Apple silicon. They ran on
2026-11-30. The Rosetta comparison matched 134 observations, including
the operand-size override and byte multiply and divide. For ordinary
instructions it compares the next RIP, all sixteen general registers,
the defined arithmetic and direction flags and the scratch bytes.
The exception probes compare divide errors, an undefined instruction
and unmapped reads and writes.

```sh
work=build/isa/x64/check
mkdir -p "$work"
sh bootstrap/light-to-native.sh -e BOYMOO-ISA::X64-MAIN \
  -o "$work/x64" $(sh isa/x64/build.sh --files)
sh isa/x64/validation/check-rosetta.sh bootstrap/light-to-native.sh "$work/rosetta"
sh isa/x64/validation/seed.sh "$work/x64" bootstrap/alpha.x64 bootstrap/alpha.macos "$work/seed"
sh isa/x64/validation/compiled.sh build/light-to-native/light-to-core.native \
  build/compiler/compiler-2 "$work/x64" "$work/compiled"
```

The seed check matched the native macOS seed on five Alpha programs. The
cases cover an empty program, literal bytes, arithmetic, binary input and
an invalid program that exits with status 1 after writing a byte. The
Boymoo-compiled sample matched the specified output for a binary input.
Both checks compare the full observation, including standard error and
exit status.

### One Core program on two targets

The comparison compiles an ACL2 Core program for this machine and, with the
target setting for x86-64, for Linux. It compares the native exit status
and both streams with `X64-MAIN`'s reply for the Linux ELF. On 2026-12-22
the sample copied a NUL and the byte `e9` in its input, on an Apple M1.
The x86-64 program exits within 400,000 instructions, and at a budget of
300,000 the reply is `FUEL`. The simulator took 1.55 s and the native
program 0.18 s.

```sh
sh isa/simulators.sh
work=build/isa/x64/check
mkdir -p "$work"
. compiler/target.sh
{
  build/light-to-native/light-to-core.native < isa/x64/validation/sample.lisp
  entry_statement ACL2::X64-VALIDATION-ENTRY
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT 8)\n'
} > "$work/sample.core"
printf 'sample\000\351\n' > "$work/sample.in"
sh isa/x64/validation/cross-target.sh build/compiler/compiler-2 \
  build/isa/simulators/x64 "$work/sample.core" "$work/sample.in" 1000000 "$work/sample"
```

### Decoder and system checks

The decoder check uses `clang -arch x86_64 -c` and `objdump -d`. It
compares decoded instruction syntax and lengths and checks the instruction
stream of the Alpha seed. On 2026-11-30 the following command reported
539 checks, comprising 373 instruction-syntax comparisons, 14 refusal
cases and 152 Alpha instruction boundaries.

```sh
sh isa/x64/test-decode.sh build/isa/x64/acl2 build/isa/x64/decode-replay bootstrap/alpha.x64
```

The system validation book checks the initial stack and zero-filled
segment tail, stop reporting, call register widths, both streams,
signed errors, exit status, page rounding, advice, mapping replacement
and unmapping. `sh isa/x64/build.sh` certifies these concrete examples.

### Raw SYSCALL under Rosetta 2

On 2026-11-30 the following probe assembled the two raw SYSCALL
instructions as `0f 05` and called Darwin `getpid` with the number
`#x2000014`. The result agreed with the process ID from the C library on
both calls. The register comparison returned status 1. After both calls
RCX still held `#x1122334455667788` and R11 still held
`#x8877665544332211`. The flags before the instruction were `#x202`
and `#xad7`, respectively. RFLAGS after the call was `#x216` both times.
The probe reads the registers at the first instruction after return, so
the result describes the combined Rosetta and Darwin path. An x86-64
Linux kernel was unavailable for observing the register values after
return or the `MADV_DONTNEED` effect.

```sh
work=build/isa/x64/check
mkdir -p "$work"
clang -arch x86_64 -mno-red-zone -std=c11 -O2 -Wall -Wextra -Werror \
  isa/x64/validation/syscall-rosetta.c -o "$work/syscall-rosetta"
objdump -d "$work/syscall-rosetta"
arch -x86_64 "$work/syscall-rosetta"
```

### Instruction edge cases

On 2026-11-30 the following source coverage and Rosetta comparisons
took 15.53 and 12.21 seconds, respectively.

```sh
sh isa/x64/validation/exec/coverage.sh bootstrap/light-to-native.sh . build/isa/x64/coverage
sh isa/x64/validation/exec/depth.sh bootstrap/light-to-native.sh build/isa/x64/depth
```

The Rosetta check matched 91,268 modeled instruction and fault cases.
It compares RIP, defined registers and flags, and 128 scratch bytes on
completion or fault. The independent bit-at-a-time rotation reference
matched Rosetta on 16,064 cases. The theory gives an unsupported-instruction
stop on those cases. The coverage check exercised 66,824 compiler
instruction cases across 41
operations and 156 accepted operand signatures, 27 directive layouts,
152 Alpha seed instructions and 236 Gamma back-end instructions, the
last counted on 2026-12-25. Sweeps
checked 816,366 successful opcodes and 557,981 with the operand-size
override. The suite also checked 13,056 scaled-index forms, 351
truncated seed cases and 5,484 refusals.

The instruction rules are in Volume 2 of the *Intel 64 and IA-32
Architectures Software Developer's Manual*. Volume 1 specifies the
register and address rules. The reference checks used the Intel excerpts
in ACL2 x86isa and the rules in Metamath Zero's `examples/x86.mm1`.

- SAL, SAR, SHL and SHR mask the count to five bits for byte, word and
  doubleword operands and six for quadwords. A zero effective count
  preserved the defined flags and a zero-count EAX shift cleared RAX's
  high half.
  All 360 shifts to write-protected memory faulted, including the zero
  and masked-zero counts. ACL2 x86isa models the count and flags.
  Metamath Zero gives the shift's data result and abstracts its flags.
- MUL set carry and overflow when the high half of the product was
  nonzero. In each IMUL form those flags indicated that the product
  exceeded the signed destination range. ADC and SBB were checked with
  both incoming carry values. NEG of zero cleared carry and overflow.
  NEG of -1 cleared overflow and NEG of -2^63 set it, as in x86isa's
  subtraction from zero. Metamath Zero's `writeUnopNeg` gives opposite
  overflow results for those last two values.
- DIV and IDIV faulted on zero divisors and out-of-range quotients,
  including -2^63 divided by -1. ACL2 x86isa checks the same quotient
  bounds and signed truncation. Zero-source BSF and BSR set ZF and
  retained the destination in all 36 probes. The Intel rule supplies an
  undefined destination, represented here by a choice. ACL2 x86isa uses
  the AMD retention rule.
- An unmapped CMOV memory operand faulted in all 512 untaken probes.
  ACL2 x86isa reads the source before testing the condition and clears
  the upper half of a 32-bit destination on either path. Metamath Zero's
  `execXASTCMov` selects the address to read using the condition.
- The probes checked the upper-half clearing of 32-bit writes and the
  partial writes of the byte forms. The same byte register field selected
  AH without a REX prefix and SPL with one. RIP-relative addresses used
  the next instruction address, including the length of trailing
  immediates. LEA cases included scaled indices and noncanonical address
  values.
- PUSH RSP stored the incoming RSP at its decremented address. POP RSP
  read at the original address and used the popped word as the final
  pointer. All 22 interrupted REP MOVSB probes kept RIP at the string
  instruction and retained the completed writes and the corresponding
  changes to RSI, RDI and RCX.
