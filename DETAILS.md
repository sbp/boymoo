# Boymoo

Boymoo is an independent implementation of ACL2 with a proof format for checking theorems in primitive steps. It has two goals. [ACL2](https://www.cs.utexas.edu/~moore/acl2/)

1. **A checker small enough to audit.** It accepts a theorem only with a proof written out in primitive steps, and it does not rest on ACL2's own word that the theorem is proved.
2. **Durability.** A proof can be checked with a small stack of software that contains neither ACL2 nor Common Lisp.

Its watchwords are that it be auditable, minimal and efficient, and that it reuse as much existing ACL2 work as it can: every book that ACL2 can load is to become input for it.

## How it works

ACL2 reads a book and expands its macros. The exporter uses ACL2's world to write definitions, theorems, axioms, constraints, choices and package declarations as native events in **ACL2 Core**. Core uses translated ACL2 terms and is the checker's source language. The prover and compiler are written in **ACL2 Light**, the subset of ACL2 whose source forms are specified in the header of `bootstrap/light-to-core.core`.

A fresh ACL2 8.7 session must admit every Core and Light document as written, in event order. For a book ACL2 can take the native package declarations in its portcullis. The initial-world check compares Boymoo's startup sources with the world ACL2 creates at startup. See [the language specification](spec/language.md).

A checker reads the ground theory and then the library, the statements of the book, the book's proofs and the library's proofs. A certificate proves obligations in statement order. Its deductions use the rules of ACL2's logic, and its references can reuse a preceding conclusion or a term from the current goal. The checker gives one of three verdicts.

- `accepted` means that every statement was admitted and every obligation was proved, with all four counts zero.
- `provisional` gives the counts for skipped obligations, assumed axioms, given definitions and given facts.
- `rejected` identifies the input and the number of the first form that failed.

The exporter obtains the statements of a book from ACL2. The certificate and the startup theory supply the checker's proofs and assumptions. The verdict and its counts are defined in [the interchange formats](spec/formats.md#9-the-verdict), and their soundness argument is in [the logic](spec/logic.md#9-the-argument-for-the-verdict).

## What is in the repository

The components below are listed by their paths from the repository root. `sh checker/build.sh --sources` lists the compiled checker's source files in order. `sh test.sh --list` shows the working tree's registered test jobs. [Project plan](PLAN.md)

| Path | What it is |
|---|---|
| [`spec/language.md`](spec/language.md) | The ACL2 admission requirement, the data and terms, the 32 primitive functions, running, names and the events of ACL2 Core. |
| [`spec/logic.md`](spec/logic.md) | The axioms and deduction rules, the proof obligations for each statement, and the argument for the verdict. |
| [`EDGE-CASES.md`](EDGE-CASES.md) | Every place found where what ACL2 does goes beyond, falls short of or differs from what its axioms say, with an example of each that the checks run, what ACL2 Core does there, and why where it does not follow ACL2. |
| [`spec/formats.md`](spec/formats.md) | The interchange formats: the text of data, statements and proofs, the order of checking, the budgets, and the three verdict lines. |
| [`spec/ground.txt`](spec/ground.txt) | Startup source for the ground theory. ACL2 supplies the package declarations, definitions, axioms, primitive arities and built-in clauses. The ground check compares the source with ACL2's initial world. |
| [`spec/example/`](spec/example) | The reflexivity theorem and its one-deduction certificate using a term reference into the goal. |
| [`canonicaliser/`](canonicaliser) | The canonicaliser of `spec/formats.md`, section 2, in ACL2 Core: `package.core`, which declares its package, `canonicaliser.core`, which reads texts in the formats and writes their canonical text, and `entry.core`, the entry of the compiled canonicaliser; `README.md`, which says what it checks, how it runs and how fast; `build.sh`, which compiles it, and the forms tool, with the compiler of `compiler/`; `canonicalise.sh`, which runs the compiled canonicaliser; and `test.sh`, its tests, with the texts of `canonicaliser/test/` that it must accept, each with its canonical text, and those it must reject, each with the number of the form that fails. Every comparison of texts in the formats compares what it writes. |
| [`forms/`](forms) | The forms tool, in ACL2 Core: `forms.core`, program text beside the canonicaliser, whose reader it uses, which selects forms of texts in the formats by their number, by their canonical text, by what they define and call, and by the entries of proofs they belong to, and `entry.core`, the entry of the compiled tool; `forms.sh`, which runs the compiled tool; `test.sh`, its tests, with the texts and expected results of `forms/test/`; and `README.md`. The build scripts and tests that pick forms out of a text use it, since a form may span lines. |
| [`checks/`](checks) | The ACL2 event admission and behavior checks, the printer `canon.lisp`, the Python reader `reader.py`, the comparison of canonical readers in `texts.sh`, and `run.sh` to run the checks. |
| [`export/`](export) | The exporter: a program run by ACL2 that writes its built-in library and its books as statements, program text and the prover's aids, split into a core with no state, an ACL2 book in logic mode with its guards declared (`core.lisp`), and a shell that reads the session and writes the files (`export.lsp`); a check by which ACL2 reads each file back with its own reader (`readback.lsp`, with `checks/acl2-read.lsp`); `ground.lsp`, which writes the functions that the ground theory defines; the books chosen (`books.txt`) with a small book of two cases of its own (`choice.lisp`); `certify.sh`, which has ACL2 certify the printer and the core, and, with `--guards`, the books that verify the core's guards; `run.sh`, which runs it all; and `prove.sh`, which runs every proof about it; and `lock.sh`, the lock that every script which certifies books in a shared directory of `build/` or writes its files takes on that directory, so that no two runs write one directory at once. `README.md` there describes the core: its entry functions, what each takes and returns, and what lies outside it. |
| [`export/proofs/`](export/proofs) | The proofs of `PLAN.md`, step 4b, about the core and the printer: ACL2 books in five sets, `round-trip` (the printer, in canonical text and with bare symbols, and the checker's reader of forms and of texts), `guards` (the guards of the core), `structure` (completeness without repeats, and order), `well-formed` and `faithful`. Each set has a script, `NAME.sh`, which certifies its books and tests the hypotheses of its theorems on ACL2's worlds, with the tests it loads, and a report, `NAME.md`, which gives every theorem with its hypotheses, their tests, and what the theorem does not say. Two tests of `round-trip` read files that `sh export/run.sh` writes; run by hand when a file is absent, the script prints a line beginning `skip` for its test and runs the rest. |
| [`runner/`](runner) | The reference runner: a program in ISO C99 that reads program text and computes the value of a term (`runner/README.md`), with the functions of its prelude on strings and lists in `prelude.c`, which the fast runner compiles too, its `Makefile`, its tests against ACL2 (`test.sh`, with the files of `runner/test/`), its benchmarks against ACL2 (`bench.sh`, with the books of `runner/bench/`), and the timing of its prelude (`prelude.sh`). |
| [`runner-fast/`](runner-fast) | The fast runner, which no script of the repository runs, since every program runs compiled or on the reference runner: the reference runner with the definitions a run needs translated into C, compiled and loaded, which must give the reference runner's output and status (`runner-fast/README.md`); its `Makefile`, its test against the reference runner (`test.sh`, with, in `runner-fast/test/`, the generator of its calls, ACL2's values for one set of them, `large`, which `runner/test.sh` compares with the reference runner, and the script that records those values), and its benchmarks against it (`bench.sh`). |
| [`checker/`](checker) | The ACL2 Core checker. The ordered sources in `src/` read native statements, generate obligations, check deductions and return a verdict. `build.sh` compiles them, `reference.sh` runs the same source on the reference runner, and the case, book and self tests compare their verdicts with the JavaScript checker's. |
| [`checker-js/`](checker-js) | An independent implementation of the checker in ECMAScript 5.1, with command-line and browser interfaces and its own cases. |
| [`review/`](review) | The self review checks a certificate of the checker's own termination. The deduction review replays certificates as ACL2 theorems. The termination review compares generated obligations with ACL2's measure conjectures. |
| [`prover/`](prover) | The prover in ACL2 Light, with shared proof construction, tactic books and a driver that writes Boymoo certificates. Its build certifies and exports the books. The compiler builds the driver as `build/compiler/prover`. See the [prover guide](prover/README.md). |
| [`compiler/`](compiler) | The compiler in ACL2 Light, which writes native executables from ACL2 Core program text for AArch64 macOS, AArch64 Linux and x86-64 Linux. It includes proofs of parts of the compiler and ACL2 models of Core and A64. See the [compiler guide](compiler/README.md). |
| [`structured/`](structured) | The structured proof language, in which a proof is written as steps that each state what they prove and name the facts that justify them, and its compiler, which turns such a proof into the proofs of `spec/formats.md`, section 6, for the checker to check unchanged. `SPEC.md` specifies the language and the compiler; `README.md` is the user's guide; `prelude/` holds the book of propositional facts that compiled proofs cite; `src/` holds the compiler in ACL2 Light, which computes every conclusion with the checker's own functions; `examples/` holds worked examples and `tests/` the conformance tests. `build.sh` builds the compiler with the compiled tools of `compiler/` and `bootstrap/`, and `compile.sh` compiles a proof and can check it. |
| [`bootstrap/`](bootstrap) | Seeds and translators that build a native compiler without ACL2, Common Lisp or a C compiler. The Light-to-Core translator supplies the compiler's Core program. The checker is compiled directly from its Core sources. See the [bootstrap guide](bootstrap/README.md). |
| [`vm/`](vm) | Kestrel, a register machine for compiled ACL2 programs. Its compiler, in ACL2 Light, translates ACL2 Core to modules of a small instruction set, whose results, instruction counts and peak memory `SPEC.md` fixes, and its back ends turn a module into an executable for x86-64 Linux, AArch64 Linux, AArch64 macOS, RV64 Linux or WebAssembly. It includes a reference machine, tests, and structured proofs about the compiler, the machine and its accounting. See the [Kestrel guide](vm/README.md). |
| [`isa/`](isa) | Theories, in ACL2 Light, of the machines for which Boymoo writes code: x86-64, A64, RV64 and WebAssembly, with the parts of Linux, macOS and WASI that a single-threaded process uses. See the [guide to the theories](isa/README.md). |
| [`suite/`](suite) | The suite scheduler, job definitions and tests of the scheduler. See the [suite guide](suite/README.md). |
| [`LICENSE`](LICENSE) | The licence. |
| [`PLAN.md`](PLAN.md) | The steps of the work, what each gains, and how each is judged finished. |
| [`AGENTS.md`](AGENTS.md) | The rules that bind every change to this repository. |

A reader new to the project should read `spec/language.md`, then sections 1, 5, 6, 9 and 10 of `spec/logic.md`, then `spec/formats.md`, and then `EDGE-CASES.md` for where ACL2 and its axioms part.

## Tools

Every tool is found by its name on the `PATH`.

| Tool | Used for |
|---|---|
| `acl2` | ACL2 version 8.7, with the books that are distributed with it, of which `projects/apply/top` must be certified. The checks ask ACL2 what it holds, have it prove the facts that the specification adds to its axioms, and have it certify three small books of their own in `build/`. The checks and the exporter run under this version only: they read properties of ACL2's world, which can change from one version to the next without notice, so that another version could give a wrong answer and report no error. ACL2 loads [`checks/version.lsp`](checks/version.lsp), the one place that names the version, at the start of the first run of `checks/run.sh` and of every run of `export/book.sh` and `export/certify.sh`; under any other version it ends at once, and the script prints the version it found and stops with status 3. |
| `python3` | Python 3.5 or later, for `checks/reader.py`, a reader of the formats that `checks/texts.sh` compares with the canonicaliser, `export/measure.py`, which counts and measures what the exporter writes, the files of `runner/test/` that write the reference runner's test cases, the test tools `checker/closed.py` and `checker/skips.py`, the tests of the bootstrap's `core.native` (`bootstrap/test/programs.py`, `features.py` and `text.py`), and, for the benchmarks of `compiler/bench/`, `measure.py`, which times a run with `wait4`, and `profile.py`, which gives the samples of a profile to the labels of an executable. Python 3.7 or later for `checks/admission.py`, which uses the standard library. Python 3.8 or later for the scripts of `review/` and for the commit suite, `suite/suite.py` and `suite/selftest.py`, which use its standard library alone. |
| `git`, `ps`, `pgrep`, `pkill` | The admission check uses `git ls-files` to inventory source documents. For the commit suite: `suite/suite.py` lists the files that git tracks or would add with `git ls-files`, which a job's inputs name, and with `ps` finds the jobs that a run of the suite which was killed left running; `suite/selftest.py` makes repositories of its own with `git init` and finds and stops the processes of its tests with `pgrep` and `pkill`. On macOS, the suite also asks `xcrun --show-sdk-path` where the system's headers are, as part of the identity of `cc`. `export/lock.sh`, the locks that the scripts which write the shared directories of `build/` take, reads with `ps` the start time and the parent of a process. |
| `make`, `c99` | The `make` and the C compiler of POSIX, to build the runner (`runner/Makefile`), which `canonicaliser/canonicalise.sh` does on the compiler's own build when `RUNNER` names no runner; the compiler may be named otherwise with `CC`. Nothing else is needed to build or run the runner. |
| `cc` | For the fast runner (`runner-fast/README.md`), a C compiler, found as `cc` both to build it (`runner-fast/Makefile`, where it may be named otherwise with `CC`) and when it runs, to compile the C it writes. It must accept the options `-O2`, `-w`, `-fPIC`, `-I` and `-c`, and `-dynamiclib -undefined dynamic_lookup` to link a shared library, and support `__int128`, `__builtin_frame_address` and `__attribute__((musttail))`; the system must provide POSIX threads, `posix_spawn` and `dlopen`. Apple clang on macOS does both. Of the rest of the repository only Kestrel's tests use it, as below. |
| `sh`, `cmp`, `cp`, `grep`, `sed`, `tr`, `paste`, `rm`, `mkdir`, `date`, `cat` | The usual POSIX tools, for `checks/run.sh`, `export/run.sh` and `export/prove.sh`; with `head`, `tail` and `printf`, for `canonicaliser/canonicalise.sh`; with `head`, `tail`, `printf`, `chmod`, `mv` and `uname`, for `bootstrap/run.sh`; with those and `mktemp`, for `bootstrap/light-to-native.sh`; and with those, `awk`, `basename`, `sleep` and `rmdir`, for the scripts of `structured/`. |
| `timeout`, `xargs` | `timeout` also bounds the runs of ACL2 and of the runner in the scripts of `prover/`, the compiler runs of `structured/build.sh`, and each run of the structured proof compiler in `structured/compile.sh`, which it stops after 60 seconds. For `export/run.sh`: `timeout` (of GNU coreutils) stops a run of ACL2 on one book after 30 minutes, and `xargs`, with its option `-P`, runs two at a time, or as many as its option `-j` says. `export/prove.sh` uses `timeout` too, with `awk`, and `review/termination/run.sh` uses both as `export/run.sh` does, with `sort` and `comm`. |
| `awk`, `env`, `time`, `sort`, `paste`, `head`, `cut`, `mv`, `cksum` | The POSIX tools that `runner/test.sh`, `runner/bench.sh` and `runner/prelude.sh` use besides those above; `runner-fast/test.sh` and `runner-fast/bench.sh` use the same, and `cksum` is for `runner-fast/test/record.sh` alone. |
| `node`, or `duk`, `qjs`, `jsc` | A JavaScript engine, for the second checker (`checker-js/README.md`); `checks/agree.sh` uses `node` unless another is named, and `node` for the tool that writes the second checker's skips; `review/steps/run.sh`, `review/self/run.sh`, `checker/test-cases.sh` and `checker/test-books.sh` use `node`. |
| `sbcl` | Runs the package-name case probe in `EDGE-CASES.md`, entry 7.2. |
| `clang`, `otool`, `codesign` | On macOS, for the compiler's tests alone, which check what the compiler writes and take no part in making it: `compiler/test-a64.sh` assembles A64 instructions with `clang -arch arm64 -c` and reads the object's text section with `otool -s __TEXT __text`, to compare the assembler's encodings with the system assembler's, `compiler/test-x64.sh` does the same for x86-64 instructions with `clang -arch x86_64 -c` and `otool -t`, and `compiler/test-targets.sh` checks the signature that a compiler writes with `codesign -v --strict`. |
| `docker`, `colima`, `tar` | Optional, for `compiler/test-targets.sh`: when `docker` reaches a running Colima, the script archives each Linux executable that it compiled, for aarch64 and for x86-64, with `tar`, makes a local image that holds only that executable with `docker import`, runs it with no network (the x86-64 one under the emulation of `linux/amd64` that Colima provides), and removes the image; with no such Colima it says so and skips that run. With `--macos`, as the suite runs it, it runs no `docker` command. |
| `node`, `qemu-aarch64`, `qemu-riscv64`, `llvm-objdump`, `as`, `x86_64-linux-gnu-as`, `aarch64-linux-gnu-as`, `riscv64-linux-gnu-as`, `wat2wasm`, `cc`, `c++`, `libgmp.so.10` | For Kestrel's tests alone. Node.js runs its WebAssembly programs, and on Linux QEMU runs those for the other processors. `llvm-objdump` reads its signed macOS images. The assemblers and `wat2wasm` compare its assembly sources with the bytes it writes: `as` those for the processor of the machine and the others those for another. On a Mac `cc` can stand for those of x86-64 and AArch64, and the sources for RV64 and WebAssembly are compared only if `riscv64-linux-gnu-as` and `wat2wasm` are there. On x86-64 Linux `cc`, `c++` and GMP build two test oracles in C and C++. Building Kestrel needs none of these, but for Node.js or another WASI engine on a WebAssembly build host. [`vm/DETAILS.md`](vm/DETAILS.md) lists every tool that Kestrel uses, with the optional ones. |
| `clang`, `otool`, `codesign`, `arch`, `objdump`, `node` | For validating the theories of `isa/` against real machines, as the guide to each theory describes. In the commit suite `isa.a64` does so on macOS, with `clang` and `objdump`, and `isa.simulators` with `node` and, on macOS, `clang`. |
| `chmod`, `mktemp` | `chmod` makes the generated native files executable. `mktemp` creates the compiler scripts' working directories. |
| `time`, `sample`, `sleep`, `pwd` | For the scripts of the compiler, on macOS: `compiler/bench/run.sh` times each run, and measures its peak of resident memory, with the `time` of macOS and its option `-l`, which it finds on the system's default `PATH`, through `command -p`; where that `time` gives no peak, `compiler/bench/run.sh` uses `python3` with `compiler/bench/measure.py`, as `compiler/bench/prover.sh` always does; `compiler/bench/profile.sh` records where an executable spends its time with `sample`, the sampling profiler of macOS, which it gives 2 seconds, counted by `sleep`, to attach before the executable's input arrives, and names the input to ACL2 by its full name, found with `pwd`. |
| `od`, `tail`, `wc`, `basename`, `dirname`, `diff` | Shell tools for framing checker input, encoding bytes for JavaScript engines, quoting data for the reference runner and comparing test results. `compiler/decode.sh` uses `od` and `awk` to recover the bytes of a printed string. The frame and quoting helpers are in `compiler/frame.sh` and `compiler/target.sh`. |
| `uname` | The POSIX tool by which `compiler/target.sh` names the target of this machine, for `bootstrap/run.sh` and for the scripts that compile a program and run what they compile. |

## The commit suite

One command, from the root of the repository, runs every test, check and proof of the repository, and is the test to pass before a commit:

```
sh test.sh
```

It runs the jobs that the files of `suite/jobs/` define, in parallel within budgets of cores and memory, and skips each job whose key, the SHA-256 of its definition, its input files, the outputs of the builds and the keys of the checks it depends on, and the identities of its tools, is recorded as having passed; a build is skipped only while its outputs also keep the SHA-256 recorded at that run. It ends with `suite: all passed`, or with the failed jobs, the end of the log of each, and `suite: failed`. `sh test.sh --all` runs every job, and `sh test.sh --list` prints whether each would run. [`suite/README.md`](suite/README.md) says what it runs and what it leaves out, how it decides what to skip, its options, and how long it takes.

## The checks

The checks compare the specification with ACL2 8.7. From the root of the repository, run

```
sh checks/run.sh
```

The command writes its working files into `build/` and ends with `all checks passed` or `some checks failed`. Given a step as `sh checks/run.sh STEP [K N]`, it runs that step or the K-th of N shares where supported. The canonical reader check uses the canonicaliser and the reference runner. The commit suite gives each check its own scratch directory (`suite/jobs/exports.py`).

`sh checks/run.sh admission` checks startup-source agreement and ordinary event admission. `admission-texts [K N]` checks repository texts and fixtures, and `admission-exports [K N]` checks exported statements and programs. An optional `K N` selects share `K` of `N`. `admission-books` checks that certified Light books match the source and that a fresh ACL2 session includes them with their native prerequisites. `admission-products` checks generated native texts.

For the ACL2 Core checker, run `python3 -B checks/admission.py --scope checker`. The `checker.admission` suite job uses this source check. The list of sources comes from `sh checker/build.sh --sources`, and `sh checker/build.sh --program` prints the compiler input. The checker execution paths compare certificate verdicts. ACL2 admission concerns the event documents.

`checks/admission.py` also takes individual event documents. `--timeout SECONDS` sets the bound for each load of an explicit file. `--allow-skipped-proofs` permits the recorded retry for an explicit statements file. The check records each path, context, admission outcome and use of proof skipping in `build/admission/results.tsv`, or under `BOYMOO_SCRATCH` when set. Large transcripts retain their opening, ACL2 error and closing excerpts. For a Core body with dependencies, the source check certifies a byte-identical copy and records its native prerequisites in the certificate. Fresh ACL2 then includes the copied book, with proofs enabled. The assembled program has its own load result. The table also records native admission outcomes for fixtures. A case can supply admissible statements and a proof certificate the checker rejects. `sh checks/run.sh ground` checks startup-source agreement with ACL2 8.7.

| Check | What it confirms |
|---|---|
| `checks/version.lsp` | The `acl2` on the `PATH` is ACL2 8.7; otherwise `checks/run.sh` stops before any check, with status 3. |
| `checks/ground.lsp` | `sh checks/run.sh ground` compares `spec/ground.txt` with ACL2's actual initial world. On 2026-12-03 the check matched eight initial packages with their imports, 9,392 names occupied according to ACL2's `new-namep`, 32 primitive arities, 122 symbols excluded as variables, 37 function definitions with ruler extenders and 84 axioms. ACL2 proved 41 additional facts and all 23 clauses from `*initial-built-in-clauses*`. |
| `checks/facts.lsp` | `checks/expected/facts.txt` has the canonical text of what ACL2 says. It holds: ACL2's list of 41 kinds of event; its value for 157 calls of the primitive functions, inside and outside their guards; which names, variables, axioms and packages it refuses; that the rule of the specification for a variable agrees with ACL2's on 3,613 objects; that the walk of the specification records the calls and tests of ACL2's termination machine for all 523 definitions that call themselves in the world ACL2 starts with; ACL2's conjectures for a definition admitted with another well-founded relation, and that the obligations of the specification follow from them; how ACL2 runs an attachment and that it uses none in a proof; how it treats a hidden package; the form of the axiom it stores for a function introduced by choice; the constraint it stores for an `encapsulate`; that it proves the reflexivity theorem of the example; and counts over the world it starts with. |
| `checks/hidden.lsp`, `checks/outer.lsp` | ACL2 certifies the two small books `checks/hidden.lisp` and `checks/outer.lisp`, copied into `build/`, which give `checks/facts.lsp` a package that ACL2 keeps hidden. |
| `checks/edge.lsp` | `checks/expected/edge.txt` has the canonical text of what ACL2 says on each entry of `EDGE-CASES.md`: its value for each example, under the setting of guard checking named, or that it gives none; whether it accepts or refuses each event and proof; what it stores for definitions, constraints, packages and the marks of skipped proofs, trust tags and redefinition; what its reader makes of 68 texts; and counts over the world it starts with. Each form other than a value or a reading is labelled with the number of its entry. |
| `checks/edge-hidden.lsp`, `checks/edge-false.lisp` | ACL2 certifies `checks/edge-hidden.lisp`, copied into `build/`, which gives `checks/edge.lsp` a symbol of the hidden package; `checks/edge-false.lisp`, copied into `build/`, is never certified. |
| `checks/texts.sh` | The canonicaliser and `checks/reader.py`, a reader written apart from it in Python from `spec/formats.md`, give the same canonical text of every file of the repository in the format, and of the canonicaliser's test texts, or reject it at the same form. |
| `checks/admission.py` | Fresh ACL2 8.7 processes test native admission on the actual source documents, compiler inputs and outputs of the exporter and Light-to-Core compiler. The initial library uses its startup agreement report and the ground theory has its own check. |
| The counts in `checks/run.sh` | The numbers that the documents give for the ground theory and for the kinds of event are those of the files, every fact of the ground theory is named in `spec/logic.md`, and that document lists the definitions of the ground theory in the order of the file. |

## The canonicaliser

The canonicaliser of `spec/formats.md`, section 2, is in `canonicaliser/`, written in ACL2 Core, and runs compiled by the compiler of `compiler/`, which `canonicaliser/build.sh` runs on it when the executable is missing or stale. The compiler's own build, `compiler/build.sh` and `compiler/bootstrap.sh`, needs it before any compiler exists, and runs it, and the forms tool, on the reference runner (`TOOLS_ON_RUNNER`); the tests compare the two. From the root of the repository,

```
sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
```

writes the canonical text of each `FILE`, or with `-w` only of its forms with the words named, with the packages of `spec/ground.txt` and of each file named by `-p` in force; every comparison of texts in the formats compares what it writes. The canonicaliser reports reader errors by input and form. The checker applies the additional grammar and deduction rules for proof certificates. See [the formats](spec/formats.md). Its tests are run by

```
sh canonicaliser/test.sh
```

which checks, in three slices under the suite (its option `-s I/N`), that each text of `canonicaliser/test/accept/` gives its canonical text, that each text of `canonicaliser/test/reject/` fails at the form it names, that the canonicaliser's own source canonicalises to a fixed point, that the files of the repository that their writers write in canonical text canonicalise to themselves, and that the compiled canonicaliser and the canonicaliser on the reference runner write the same bytes on every test text and on `spec/ground.txt`. It ends with `all canonicaliser tests passed` or `some canonicaliser tests failed`. `sh checks/texts.sh`, one of the checks, compares the canonicaliser with `checks/reader.py`. [`canonicaliser/README.md`](canonicaliser/README.md) says the rest.

## The forms tool

A form of a text in the formats may span lines, so no script picks forms out of a text by its lines. The forms tool, in `forms/`, written in ACL2 Core, does it with the canonicaliser's reader, compiled as the canonicaliser is. From the root of the repository,

```
sh forms/forms.sh [-p FILE]... OPERATION ARGUMENTS
```

counts the forms of a text, writes a range of them, finds the forms equal to those of another text, writes the definitions and attachments that given functions reach, leaves out of proofs the helper entries already stated, and lists the statements that have obligations and their `skip` entries. Its tests are run by

```
sh forms/test.sh
```

The command compares the compiled tool with the tool on the reference runner. On 2026-12-06 at 17:15 +0200 it printed `all forms tests passed`. The guide lists each operation. [Forms tool guide](forms/README.md)

## The exporter

The exporter writes native startup sources for ACL2's initial world and ACL2 Core statements and program text for the books named by `export/books.txt`. It writes the prover's aids beside each book. The readback compares the exported definitions, formulas, packages and other records with ACL2's world. `sh checks/run.sh admission` checks startup agreement and submits the ordinary event documents to fresh ACL2 sessions.

```
sh export/run.sh
```

It writes its files into `build/export/`, and ends by writing `build/export/summary.txt`: the number of statements of each kind, the size in bytes of each file, and which books were exported and confirmed. A book is exported only if it has a valid certificate. It runs two processes of ACL2 at a time, and two of Python for the reading, or as many as `-j` says; `-l`, `-b` and `-m` export the library alone, export the books alone, or only read and measure, as the jobs of the commit suite do (`export/README.md`). `PLAN.md`, step 2, records the result of its last run.

Four commands read what it writes, and need `sh export/run.sh` to have been run first: `sh checks/agree.sh`, `sh checker/test-books.sh BOOK ...`, `sh runner/bench.sh` and `sh review/termination/run.sh`.

## The proofs of the exporter

The exporter proof sets concern the core's records and the printer. The round-trip set relates the printed text to the checker's Core reader. The other sets state properties of the exported forms, including faithfulness to ACL2's world, completeness, order and well-formedness. The guard proofs concern the exporter's core and printer. `export/run.sh` uses ACL2 guard checking during export. To certify the proof sets and check their hypotheses on the selected worlds, run the following from the repository root.

```
sh export/prove.sh
```

It runs the five scripts of `export/proofs/` one after the other, prints one line for each and ends with `all proofs passed` or `some proofs failed`. What each script printed is in `build/export/prove-NAME.out`, and the logs of ACL2 are in `build/export/acl2/`. It refuses a certificate that records a skipped proof, an added axiom or a trust tag. `PLAN.md`, step 4b, lists the theorems and records the result of its last run. The commit suite runs the five sets as separate jobs, each in a directory of its own, runs the two tests of `round-trip` that read exported files in a job of their own after the exports, and splits the tests of `faithful` into two parts that run at once (`suite/jobs/proofs.py`).

## The runner

The reference runner of `PLAN.md`, step 3, is in `runner/`; [`runner/README.md`](runner/README.md) says how to build and run it, what it conforms to and what it does at each stop. One command builds it and compares it with ACL2, from the root of the repository:

```
sh runner/test.sh
```

It prints one line for each set of cases and ends with `all runner tests passed` or `some runner tests failed`. With `-o` it runs one part of the tests, and with `-s I/N` one slice of the exported books, as the suite runs it (`runner/README.md`). `sh runner/bench.sh` times it against ACL2; `PLAN.md`, step 3, records both.

Run with `-j`, the runner starts with a prelude: `ash`, `binary-logxor`, `length`, `char` and `subseq`, which it computes itself, as ACL2 computes them by the code of the Lisp under it, and which ACL2's definitions compute only slowly: `ash` and `binary-logxor` not at all on integers of ordinary size, and the other three in time and memory in proportion to the length of a string. Its prelude supplies the implementation for these five functions. `runner/README.md` says what the prelude is, how it selects those implementations, and what it asks a reader to trust; `sh runner/prelude.sh` times each of the five with and without it. The checker calls `length` and `char`, and its commands give `-j`.

## The fast runner

The fast runner, in `runner-fast/`, is kept in the repository, but no script runs it: the prover runs as the executable that the compiler writes (`sh compiler/build-prover.sh`), and every other program runs compiled or on the reference runner. It is the reference runner made faster for development: it translates the definitions that a run reaches into C, compiles them with `cc`, keeps the objects in a cache under `build/runner-fast/`, and loads them. It takes the reference runner's arguments and must give its output and status; nothing trusts it, and the reference runner is the judge. [`runner-fast/README.md`](runner-fast/README.md) says how it works and what it was tested on. From the root of the repository,

```
make -f runner-fast/Makefile
```

writes `build/runner-fast/boymoo-run-fast`, and

```
sh runner-fast/test.sh
```

compares it with the reference runner, and compares their results on ordinary programs and the checker's input frame. It prints one line for each set of cases and ends with `all fast runner tests passed` or `some fast runner tests failed`. The test itself needs neither ACL2 nor Python: `runner-fast/test/gen.awk` writes its calls, and the reference runner is the judge of every one. The fast runner computes itself only what the reference runner does, the 32 primitives and, under `-j`, the five functions of the prelude, chosen by their names; every other function runs by its definition, compiled. For the set `large` of `gen.awk`, on most of whose calls the definitions do not finish, so that neither runner is given them, ACL2's values are kept in `runner-fast/test/expected/large.txt`, and `sh runner/test.sh` compares them with the reference runner's values of the calls of `ash` and `binary-logxor`, which the prelude computes; `sh runner-fast/test/record.sh`, which needs ACL2, records them again. `sh runner-fast/bench.sh`, which needs ACL2, times the two runners on the books of `runner/bench/`.

## The checker

The checker reads ACL2 Core event documents and Boymoo proof certificates. Its ACL2 Core sources declare the package, read and check statements, maintain the admitted world, check deductions and implement the framed entry `BOYMOO-CHECKER::MAIN`. From the repository root, with a compiler available, run

```sh
sh checker/build.sh
sh compiler/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
```

`sh checker/build.sh` writes `build/compiler/checker`. Pass a path to select the output or set `COMPILER` to select the compiler. `compiler/check.sh` supplies an empty library certificate when the optional fourth file is absent. `BOYMOO_GROUND` selects the startup source, which defaults to `spec/ground.txt`. For `--startup-audit`, the library supplies the native startup declarations in their startup order and the fourth file supplies their certificate. See [the executable frame](spec/formats.md#6-the-proofs) and [the compiled checker](compiler/README.md#the-compiled-checker).

`sh checker/reference.sh FRAME` runs the same Core source on the reference runner and accepts the same executable input frame. The independently written JavaScript checker supplies the same verdict format. See [the JavaScript checker](checker-js/README.md).

```sh
sh checker/test-cases.sh spec/example
sh checker/test-books.sh [-r] BOOK ...
sh checker/test-self.sh
sh checks/agree.sh [ENGINE]
```

Each case has a `verdict.txt` and up to four inputs named `library.txt`, `statements.txt`, `proofs.txt` and `library-proofs.txt`. An absent input supplies the empty document. The case test compares the first verdict lines from the compiled checker, reference runner and JavaScript checker. It expects `accepted` for `spec/example`, as all three executions gave on 2026-12-05 at 10:49 +0200. See the [case index](checker/cases/README.md).

The book test uses the startup audit and compares the skip certificates written by `checker/skips.py`, `checker-js/skips.js` and the forms tool. It compares the compiled and JavaScript verdicts and adds reference runner checks with `-r`. The self test checks that the checker's definitions have the functions they need, then checks their statements with a skip for each unproved obligation. The agreement command covers both case directories and the exported books. See [the suite guide](suite/README.md).

## The review

The self review projects the checker's program to a statements document, selects its startup dependencies, and writes a certificate of termination. The compiled checker, the reference runner and the JavaScript checker check that certificate with the startup library and its proofs. Run `sh review/self/run.sh` from the repository root. See [the self review](review/self/README.md).

The deduction review obtains the conclusion of each deduction and emits ACL2 theorems for replay, with hints for the proof rules and native events for the declarations. Run `sh review/steps/run.sh --cases` for the cases or `sh review/steps/run.sh --self` for the self certificate. See [the deduction review](review/steps/README.md).

The termination comparison concerns the obligations generated for ACL2's own choice of measure. The method and its scope are described in [the termination review](review/termination/README.md).

## The prover

The prover searches for proofs and emits Boymoo certificates. ACL2 certifies its Light books, the exporter writes their program text, and `sh compiler/build-prover.sh` compiles the executable driver. Run the commands below from the repository root after exporting the startup library.

```sh
sh prover/build-all.sh
sh compiler/build-prover.sh
sh prover/driver/prove.sh [--sets A,B] LIBRARY STATEMENTS [AIDS]
sh prover/test-all.sh
```

The driver tries the selected tactic sets and writes the certificate to standard output, in package `ACL2` (`spec/formats.md`, section 2). The tests compare certificate verdicts with the driver and tactic test tables. The prover can write and check a certificate for the native startup library and then check books with that certificate.

```sh
sh prover/library.sh -j 1 build/prover/library-compiled.proofs
sh prover/library.sh --check build/prover/library-compiled.proofs
sh prover/books.sh -j 1 -l build/prover/library-compiled.proofs BOOK ...
```

Each proved startup declaration is available to subsequent obligations. The book command checks the book's proofs in the same audit as the startup certificate. It uses `forms/forms.sh repeats`, which also writes in package `ACL2`, when assembling certificates with shared helpers. See the [prover guide](prover/README.md).

## The structured proof language

A proof in the structured proof language is a block of steps, each of which states the fact it establishes and names the facts or the bounded procedure that justify it; equalities and implications are proved by chains in the line format of Dijkstra's EWD999. The compiler checks every step and writes the kernel deductions that prove it, finding every path, literal position and premise index by comparing the terms that the proof states. It never searches over facts and never uses a timer, and the compiled checker checks its output as it checks any other proof. Run the commands below from the repository root.

```sh
sh structured/build.sh
sh structured/compile.sh --check [--macros MACROS] LIBRARY STATEMENTS SOURCE [LIBRARY-PROOFS] > PROOFS
sh structured/tests/run.sh
```

`build.sh` joins the compiler's ACL2 Light sources with the checker's ACL2 Core sources, translates them with `bootstrap/light-to-core.core` compiled by `build/compiler/compiler-2`, and writes `build/structured/bin/compiler.native`. `compile.sh` writes the kernel proofs of `STATEMENTS` to standard output and its reports to standard error, and with `--check` ends them with the compiled checker's verdict; the prelude book, `structured/prelude/`, always stands between the library and the book, and with `--macros` the compiler is given the books' macro definitions, whose template macros the source may call. `tests/run.sh` checks the prelude and the kernel proofs of the examples written by hand, compiles every example and every source of `structured/tests/accept/` and has the compiled checker check the output, compiles each of them again with `--trace` and requires the same kernel proofs, and compiles every source of `structured/tests/fail/`, each of which must fail with the error class it names at the step it names. On 2026-12-09 at 14:02 +0200, from an empty `build/structured/`, `sh structured/build.sh` took 3.0 seconds and `sh structured/tests/run.sh` printed `passed 150, failed 0` in 17.4 seconds. The commit suite runs them as `structured.build` and `structured.test` (`suite/jobs/structured.py`). The ACL2 admission check of repository texts (`sh checks/run.sh admission-texts`) loads in fresh ACL2 sessions the compiler's assembled program, which `sh bootstrap/test/light-text.sh . structured` writes, its package file, and the statements of the prelude, the examples and the tests, each after its library when it has one, except a library that is ACL2's own initialization (an example compiled with `--startup-audit`), which every ACL2 session already holds. See the [user's guide](structured/README.md) and the [specification](structured/SPEC.md).

## Kestrel

Kestrel compiles an ACL2 program ahead of time to a module, and a module to an executable for x86-64 Linux, AArch64 Linux, macOS on Apple silicon, RV64 Linux or WebAssembly. It is built on any of these from the seeds in `bootstrap/`, without Boymoo's own compiler. ENTRY is the Core name of the program's function, such as `ACL2::MAIN`, and TARGET is `x64`, `a64`, `macos`, `rv64` or `wasm`. Run

```
sh vm/bootstrap.sh
sh vm/compile.sh ENTRY FILE.lisp... > MODULE
sh vm/build.sh TARGET MODULE EXECUTABLE
```

[`vm/README.md`](vm/README.md) describes the tests and the theorem about the compiler, [`vm/SPEC.md`](vm/SPEC.md) specifies the machine, and [`vm/COMPILER.md`](vm/COMPILER.md) describes the compiler and gives an example.

## The theories of machines

Each theory of `isa/` gives, for the bytes of an executable file and of its input and a number of steps, what the process writes and how it ends. ACL2 certifies each theory with its own script, such as `sh isa/rv64/build.sh`, and `sh isa/light.sh` checks that its books are ACL2 Light. [`isa/README.md`](isa/README.md) gives the commands and describes how each theory was compared with real execution.

## Licence

Boymoo is published under the MIT No Attribution licence, MIT-0: see [`LICENSE`](LICENSE).
