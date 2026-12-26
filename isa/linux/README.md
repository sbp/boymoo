# Linux process interface

`linux.lisp` models the calls described by Linux `read(2)`, `write(2)`,
`_exit(2)`, `exit_group(2)`, `sysinfo(2)`, `mmap(2)`, `munmap(2)` and
`madvise(2)` for a single user process. A machine binding selects the
call number and argument registers. The shared book uses the same byte
memory and call names for every binding.

## Interface

`(linux-env-init input)` makes an environment with the remaining standard
input as a proper list of octets. `(linux-env-configure input page-size
mmap-base user-limit)` selects a page size of 4096, 16384 or 65536 bytes,
a page-aligned automatic mapping cursor, and an exclusive page-aligned
user address limit. The default values are 4096, `0x100000000` and
`0x4000000000`. `(linux-env-add-anonymous addr len env)` records an
already mapped private anonymous span, such as an initial stack. The
caller supplies the matching span in process memory.

`(linux-env-with-sysinfo info env)` selects the answer to a memory
query. The low 112 bytes of an integer `info` supply the little-endian
structure. NIL requests a refusal. The answer stays fixed in the
environment. The default describes 8 GiB of RAM and no swap.
`(linux-sysinfo-value ram swap unit)` puts the two 64-bit counts at
byte offsets 32 and 64 and their 32-bit unit in bytes at offset 104.
It fills the other fields and padding with zeros.

`(linux-call name args mem env)` returns `(mv stop result new-mem
new-env)`. A returning call gives a `nil` stop and a signed integer
result. A negative result represents a Linux error number. A terminating
call gives the stop `:exit` and sets the status to the low eight bits of
its argument. The exported observations are `linux-env-stdin`,
`linux-env-stdout`, `linux-env-stderr` and `linux-env-exit-status`.
The output streams are observed in write order. Calls and argument
variants outside the supported domain give `:unsupported-syscall`
or `:unsupported-syscall-arguments`.

| Call | Supported behaviour |
| --- | --- |
| `:read` | Descriptor zero reads the available prefix into writable memory, subject to the Linux transfer bound. It returns zero at end of input. |
| `:write` | Descriptors one and two take bytes from readable memory, subject to the same transfer bound. |
| `:exit`, `:exit-group` | Both terminate the single process. |
| `:sysinfo` | A successful call writes the 112 bytes to the supplied address and returns zero. A refusal returns −1 and leaves memory unchanged. |
| `:mmap` | Anonymous private page mappings, optionally `MAP_FIXED` and `MAP_NORESERVE`. A fixed mapping replaces the rounded span. A nonfixed mapping prefers a usable hint and otherwise searches from the configured cursor, then from the unprivileged mapping minimum. Newly mapped bytes are zero. |
| `:munmap` | Removes the indicated pages. Gaps in the range are allowed. |
| `:madvise` | `MADV_DONTNEED` zeroes a fully mapped, tracked private anonymous range while preserving permissions. |

The streams model available input and unconstrained output sinks. A call
returns `EFAULT` when the user address range is invalid or the first
byte it would access lacks the requested permission. A transfer with
an accessible initial byte and an inaccessible remainder gives an
explicit stop. A descriptor unavailable for the requested direction
returns `EBADF`. Anonymous mappings support no access, read only,
read-write, read-execute and read-write-execute. File mappings, advice
on file-backed memory or ranges of mixed coverage, and system resource
exhaustion are outside the model. The address search uses the configured
virtual address space and an unprivileged mapping minimum of `0x10000`.

## Proofs and checks

`linux-call-read-effect` describes the transferred prefix with `take` and
the remaining input with `nthcdr`. `linux-call-read-at-eof` gives an empty
transfer. `linux-call-write-effect` exposes appending to either output
stream in stream order. `linux-call-write-of-closed-descriptor` gives the
descriptor error. `linux-call-exit-effect` covers both exit names and the
recorded status byte.

`linux-call-sysinfo-effect` gives the result and memory for a writable
buffer, including the case in which the environment refuses the query.

`linux-call-mmap-fixed-effect` and `linux-call-mmap-automatic-effect`
describe memory, the anonymous mapping tracker and the allocation cursor.
`linux-choose-mapping-fits` gives the bound and disjointness of the
automatic choice. `linux-call-munmap-effect` removes the rounded interval
from memory and the tracker. `linux-call-madvise-effect` gives the
zeroed memory for a supported `MADV_DONTNEED` range. These rules are
enabled explicitly in a proof.

On 2026-12-25 the following command returned `accepted`. The RV64 build
certifies the call definitions and their theorems. Its Gamma validation
uses anonymous `mmap`, `read`, `write` to both streams and `exit`.
[RV64 certification and validation](../rv64/README.md#certification-and-validation)

```sh
sh isa/light.sh isa/package.lsp isa/memory/memory.lisp isa/linux/linux.lisp
```

## Native Linux validation

The static AArch64 probe uses Clang's integrated assembler and Python 3
to make the ELF executable and byte fixtures. Build the probe and use the
A64 simulator to predict its behaviour from the repository root.

```sh
probe_dir=build/isa/rv64/linux-probe
sh isa/linux/validation/probe.sh build "$probe_dir"
A64_BUILD="$probe_dir/a64" sh isa/a64/build.sh native
sh isa/linux/validation/probe.sh model "$probe_dir" "$probe_dir/a64/simulator"
```

On AArch64 Linux with 4096-byte pages, use the same executable and
fixtures. The runner provides regular files for the streams and closes
descriptor 9.

```sh
sh isa/linux/validation/probe.sh kernel "$probe_dir"
```

On 2026-11-30 the model and native AArch64 Linux 6.8 agreed on the four
shared-call cases. They compared both output streams byte for byte.

| Case | Observation |
| --- | --- |
| Streams | Exit 37. The 2- and 8192-byte writes reached stdout and three bytes reached stderr. The checks included a short read, EOF, EBADF, and EFAULT. |
| Mappings | Exit 0. Ordinary and no-reserve mappings avoided collisions, a usable hint was reused, and MAP_FIXED and MADV_DONTNEED cleared the addressed pages. The checks included zero-filled mappings and unmapping across a hole. |
| Unmapped load | The model reported a read fault and Linux delivered SIGSEGV after the probe wrote one byte. |
| Exit | The raw exit argument -257 produced status 255. The stream case used exit_group with argument 549. |
