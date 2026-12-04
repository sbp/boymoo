# Compiled program benchmarks

Run the benchmarks from the repository root on macOS with the compiler built by `sh compiler/bootstrap.sh`. For the checker workload, build its input with `sh compiler/build-checker.sh`. It takes the native startup export in `build/export/library.statements` and a complete startup certificate. The default certificate is `build/prover/library.proofs`. See `prover/README.md`, "Auditing the library", for those inputs.

```sh
sh compiler/bench/run.sh [--quick] [REFERENCE [CANDIDATE]]
BOYMOO_LIBRARY_PROOFS=PROOFS sh compiler/bench/run.sh REFERENCE CANDIDATE
```

`REFERENCE` is the compiled compiler whose executables are measured, by default `build/compiler/compiler-2`. With `CANDIDATE`, a second compiled compiler, each benchmark is also compiled and run with it, and the two compilers' executables must give the same output and error output, byte for byte. `--quick` skips the library check. To check the benchmark harness, give the same compiler twice.

`BOYMOO_LIBRARY_PROOFS` selects the certificate for the checker workload. The harness uses `frame_startup_audit` from `compiler/frame.sh` and streams the frame for the native initial-library audit. The checker must return `accepted` followed by a line feed.

The compiler benchmark compiles the compiler's own input, `build/compiler/compiler.input`, and runs the resulting executable on that input. The smaller benchmarks exercise a recursive call of eleven arguments, arithmetic on large fractions, allocation of temporary conses while keeping a list live under a 4 MiB heap limit, and a string slice with zero padding. Each checks its result and returns a string.

On 2026-12-03, `python3 -B checks/admission.py compiler/bench/arithmetic.program compiler/bench/calls.program compiler/bench/conses.program` admitted all three countdown programs with proofs enabled. The native local inclusion of ACL2's `arithmetic-5/top` book supplies the arithmetic lemmas used in their termination proofs.

Each invocation writes a new `build/compiler/bench/run.XXXXXX/` directory. `results.tsv` gives elapsed seconds and peak resident bytes, taking the median of three samples for each short benchmark and one sample for the checker. `samples.tsv` keeps each measurement and `run.tsv` records the compiler paths, timer and start time. After successful output comparisons the script removes the generated executables and the binary compiler output. It keeps the timing records and the first checker and small-program outputs. The script uses the system `time -l`, or Python's `wait4` and a monotonic clock when the system timer cannot report resource usage.

## Prover workloads

```sh
sh compiler/bench/prover.sh PROVER-INPUT [EXPORT [BOOK ...]]
```

`sh compiler/build-prover.sh` produces `build/compiler/prover-build/prover.input` after the prover build described in `prover/README.md`. `EXPORT` defaults to `build/export`. It must contain the library statements and the statements and aids for each requested book, as produced by `sh export/run.sh BOOK ...`. The default books are `build/choice` and `misc/hidden-defpkg-checks/top`. The compiled compiler is `build/compiler/compiler-2`, or the one that `COMPILER` names.

The `compile-prover` workload has the compiler compile the prover input. For each book, the prover so made reads the library, the book's statements and its aids, framed as `prover/README.md` describes, and must exit successfully and write a proof file. The script uses Python's `wait4` and a monotonic clock, writes timings to `build/compiler/bench/prover.XXXXXX/results.tsv`, and removes the proof files and the prover when it is done.

## Measurements

On 2026-12-03 the complete paired benchmark matched all six outputs on
macOS. Both compiled checkers gave `accepted` on the initial-library
certificate containing the 873 obligations. The command uses `PROOFS`
for that certificate.

```sh
BOYMOO_LIBRARY_PROOFS=PROOFS sh compiler/bench/run.sh \
  build/compiler/compiler-2 build/bootstrap/core-to-native.macos
```

The table gives the checker's single sample and the median of three runs
for each other workload.

| Workload | Reference seconds | Candidate seconds | Peak bytes on both |
| --- | ---: | ---: | ---: |
| Compiler | 3.063324 | 3.271485 | 91,684,864 |
| Checker | 21.865280 | 20.246498 | 330,547,200 |
| Calls | 0.006990 | 0.006258 | 1,982,464 |
| Arithmetic | 0.039334 | 0.040545 | 3,047,424 |
| Conses | 0.018515 | 0.016905 | 4,702,208 |
| Strings | 0.004040 | 0.002868 | 2,015,232 |

The following command on 2026-11-27 measured the compiled prover on macOS.

```sh
sh compiler/bench/prover.sh build/compiler/prover-build/prover.input build/export \
    misc/dft-ex build/choice misc/hidden-defpkg-checks/top \
    arithmetic/equalities std/basic/arith-equivs
```

| Workload | Seconds | Peak bytes |
| --- | ---: | ---: |
| Prover on `misc/dft-ex` | 137.074442 | 1,129,086,976 |
| Prover on `build/choice` | 13.015923 | 641,007,616 |
| Prover on `misc/hidden-defpkg-checks/top` | 14.857133 | 581,615,616 |
| Prover on `arithmetic/equalities` | 43.919263 | 628,129,792 |
| Prover on `std/basic/arith-equivs` | 206.004227 | 794,116,096 |

## Profiles

```sh
sh compiler/bench/profile.sh [-r RUNS] [-s SECONDS] DIR INPUT STDIN
```

profiles the executable that the many-pass compiler writes from `INPUT`, run on `STDIN`, with `sample`, the sampling profiler of macOS. `DIR` is a build directory of `compiler/build.sh` with the certified books up to `compile` in `DIR/acl2/` and the compiler built from them as `DIR/compiler-2`, as `build/compiler` is after `sh compiler/bootstrap.sh`. The executables have no symbols, so ACL2 lays out the items of `INPUT` as the compiler does and writes the offset of every named label (`profile-labels.lsp`); `profile.py` then gives each sample to the label at or before its program counter. It prints the shares of the compiled functions together, of each routine of the runtime, of the collector and of the system calls, and the forty labels with the most samples. Samples in `sys:read` are left out, as the executable waits there for its input while `sample` attaches.

To profile the startup audit, write the same mode and inputs as the checker benchmark.

```sh
. compiler/frame.sh
: > build/empty
certificate=${BOYMOO_LIBRARY_PROOFS:-build/prover/library.proofs}
{
  frame_startup_audit &&
  frame_field spec/ground.txt &&
  frame_field build/export/library.statements &&
  frame_field build/empty &&
  frame_field build/empty &&
  frame_field "$certificate"
} > build/checker-audit.frame
sh compiler/bench/profile.sh -r 1 -s 120 build/compiler \
  build/compiler/checker-test/checker.input build/checker-audit.frame
```
