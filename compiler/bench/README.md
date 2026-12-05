# Compiled program benchmarks

Run the benchmarks from the repository root with the compiler built by
`sh compiler/bootstrap.sh`. The checker workload compiles the program
printed by `sh checker/build.sh --program`. It reads the initial library
in `build/export/library.statements` and a complete startup certificate.
The default certificate is `build/prover/library-compiled.proofs`. See
`prover/README.md`, "Library and books", for how to obtain those inputs.

```sh
sh compiler/bench/run.sh [--quick] [REFERENCE [CANDIDATE]]
BOYMOO_LIBRARY_PROOFS=PROOFS sh compiler/bench/run.sh REFERENCE CANDIDATE
```

`REFERENCE` is the compiled compiler whose executables are measured, by
default `build/compiler/compiler-2`. A second compiler named by
`CANDIDATE` runs each workload as well. The checker workload compares
verdicts. The other workloads compare standard output and error output
byte for byte. `--quick` skips the library check. To check the harness
with one compiler, give the same path twice.

`BOYMOO_LIBRARY_PROOFS` selects the certificate for the checker workload. The harness uses `frame_startup_audit` from `compiler/frame.sh` and streams the frame for the native initial-library audit. The checker must return `accepted` followed by a line feed.

The compiler benchmark compiles the compiler's own input, `build/compiler/compiler.input`, and runs the resulting executable on that input. The smaller benchmarks exercise a recursive call of eleven arguments, arithmetic on large fractions, allocation of temporary conses while keeping a list live under a 4 MiB heap limit, and a string slice with zero padding. Each checks its result and returns a string.

On 2026-12-03, `python3 -B checks/admission.py compiler/bench/arithmetic.program compiler/bench/calls.program compiler/bench/conses.program` admitted all three countdown programs with proofs enabled. The native local inclusion of ACL2's `arithmetic-5/top` book supplies the arithmetic lemmas used in their termination proofs.

Each invocation writes a new `build/compiler/bench/run.XXXXXX/` directory. `results.tsv` gives elapsed seconds and peak resident bytes, taking the median of three samples for each short benchmark and one sample for the checker. `samples.tsv` keeps each measurement and `run.tsv` records the compiler paths, timer and start time. After successful output comparisons the script removes the generated executables and the binary compiler output. It keeps the timing records and the first checker and small-program outputs. The script uses the system `time -l`, or Python's `wait4` and a monotonic clock when the system timer cannot report resource usage.

## Prover workloads

```sh
sh compiler/bench/prover.sh PROVER-INPUT [EXPORT [BOOK ...]]
```

`sh compiler/build-prover.sh` produces `build/compiler/prover-build/prover.input` after the prover build described in `prover/README.md`. `EXPORT` defaults to `build/export`. It must contain the library statements and the statements and aids for each requested book, as produced by `sh export/run.sh BOOK ...`. The default books are `build/choice` and `misc/hidden-defpkg-checks/top`. The compiled compiler is `build/compiler/compiler-2`, or the one that `COMPILER` names.

The `compile-prover` workload measures compilation. For each book, the
compiled prover reads the ground theory, library, statements and aids in
the driver frame described in `prover/README.md`. It runs in certificate
generation mode. The script uses Python's `wait4` and a monotonic clock,
writes timings to `build/compiler/bench/prover.XXXXXX/results.tsv`, and
removes the generated prover and certificates when it finishes.

## Verification

On 2026-12-05 from 12:02:34 to 12:03:09 at UTC+02:00, the command
below matched all six workloads. Both startup audits gave `accepted`.
Each took about 4.75 seconds and reached 199,000,064 resident bytes.
`PROOFS` is a complete startup certificate.

```sh
BOYMOO_LIBRARY_PROOFS=PROOFS sh compiler/bench/run.sh \
  build/compiler/compiler-2 build/compiler/compiler-2
```

From 12:03:09 to 12:04:23 at UTC+02:00 on the same date, the prover
benchmark compiled the prover in 59.33 seconds and generated the book
certificate for `build/choice` in 14.10 seconds.

```sh
sh compiler/bench/prover.sh build/compiler/prover-build/prover.input \
  build/export build/choice
```

## Profiles

```sh
sh compiler/bench/profile.sh [-r RUNS] [-s SECONDS] DIR INPUT STDIN
```

profiles the executable that the many-pass compiler writes from `INPUT`, run on `STDIN`, with `sample`, the sampling profiler of macOS. `DIR` is a build directory of `compiler/build.sh` with the certified books up to `compile` in `DIR/acl2/` and the compiler built from them as `DIR/compiler-2`, as `build/compiler` is after `sh compiler/bootstrap.sh`. The executables have no symbols, so ACL2 lays out the items of `INPUT` as the compiler does and writes the offset of every named label (`profile-labels.lsp`); `profile.py` then gives each sample to the label at or before its program counter. It prints the shares of the compiled functions together, of each routine of the runtime, of the collector and of the system calls, and the forty labels with the most samples. Samples in `sys:read` are left out, as the executable waits there for its input while `sample` attaches.

To profile the startup audit, write the same mode and inputs as the checker benchmark.

```sh
. compiler/frame.sh
: > build/empty
certificate=${BOYMOO_LIBRARY_PROOFS:-build/prover/library-compiled.proofs}
{
  frame_startup_audit &&
  frame_field spec/ground.txt &&
  frame_field build/export/library.statements &&
  frame_field build/empty &&
  frame_field build/empty &&
  frame_field "$certificate"
} > build/checker-audit.frame
sh checker/build.sh --program > build/checker-profile.input
sh compiler/bench/profile.sh -r 1 -s 120 build/compiler \
  build/checker-profile.input build/checker-audit.frame
```
