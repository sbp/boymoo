# The bootstrap

The bootstrap builds the compiler of `compiler/` from a seed for each target. The runs use the startup source in `spec/ground.txt`, the bootstrap's files, the compiler's books and the outputs of the preceding runs. Paths are given from the root of the repository.

## The runs

In the notation `RUNNER PROGRAM INPUT... > OUTPUT`, where `x-to-y.z` is a compiler from x to y written in z, `x.y` is program x written in language y, and `native` stands for a target:

```
alpha.native beta-to-alpha.alpha gamma-to-native.beta > gamma-to-native.alpha
alpha.native gamma-to-native.alpha native core.gamma > core.native
core.native light-to-core.core core-to-native.light > core-to-native.core
core.native core-to-native.core core-to-native.core > core-to-native.native
```

The seed interprets Alpha. Beta adds notation for assembly rows, hexadecimal words, bytes, calls and returns. Gamma is a procedural language. The `light-to-core.core` header defines ACL2 Light, the source language of Boymoo's components. `core-to-native.light` contains `compiler/package.lsp` and the compiler books in dependency order. The assembly omits inclusions of books it already contains. In the last run, `core.native` interprets the many-pass compiler as it compiles its own program text. [ACL2 Core](../spec/language.md)

`sh bootstrap/test/light-text.sh --files . COMPONENT` lists the source files of the assembled Light program in order, for `checker`, `compiler` or `prover`. Fresh ACL2 loads the assembled documents as part of `sh checks/run.sh admission-texts`. The library test entry is included as a byte-identical certified copy with `light-to-core.core` as its native dependency. The Light source books have a separate check using their certificates.

| File | What it is |
|---|---|
| `alpha.rv64`, `alpha.a64`, `alpha.x64`, `alpha.macos`, `alpha.wasm` | The seed for each target: an interpreter of Alpha, which reads a program, a zero byte, and the program's input. |
| `beta-to-alpha.alpha` | A compiler from Beta to Alpha, in Alpha. |
| `gamma-to-native.beta` | A compiler from Gamma to an executable for one of the five targets, in Beta. |
| `core.gamma` | An interpreter of ACL2 Core, written in Gamma. Its program text ends with `(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE F))`. The rest of the input is the string argument of `F`. |
| `startup-library.lisp` | Native initialization forms for the ACL2 library definitions used by the bootstrap. |
| `startup-gamma.sh` | Writes the executable definitions and packages from the startup sources as the Gamma string used to initialize `core.native`. |
| `light-to-core.core` | A compiler from ACL2 Light to ACL2 Core, written in ACL2 Core. Its header defines ACL2 Light, its input and its output. |
| `run.sh` | The script that makes the runs. |
| `light-to-native.sh` | Compiles a program of ACL2 Light into an executable for this machine, with `light-to-core.core` and the compiler ("Compiling a program of ACL2 Light", below). |
| `test/` | The tests below. |

## Running it

From the root of the repository:

```
sh bootstrap/run.sh [native]
```

`native` is `rv64`, `a64`, `x64`, `macos` or `wasm`; unless it is given, it is the target of this machine: `macos` on macOS for arm64, `x64` on Linux for x86-64, `a64` on Linux for aarch64. Every output goes into `build/bootstrap/`. The first two runs use the seed for this machine (`alpha.macos`, `alpha.x64` or `alpha.a64`), which `run.sh` copies into `build/bootstrap/` and makes executable there, unless `ALPHA` names another command. The last two are made only where `core.native` runs here, that is, where `native` is the target of this machine, and not for `rv64` or `wasm`, for which the many-pass compiler has no target. For `x64` the last run supplies the target value `KEYWORD::X64`, and for `a64` it supplies `KEYWORD::LINUX` in a `BOYMOO-PROGRAM` table event, so that `core-to-native.native` is an executable for the same machine. On an x86-64 Linux machine, `sh bootstrap/run.sh` thus makes `build/bootstrap/core-to-native.x64` from the seed `alpha.x64` alone. `LIGHT_TO_CORE` may name another text of `light-to-core.core`, and `COMPILER_SOURCES` another directory of the compiler's books. The header of `run.sh` says the rest.

`core.native` holds integers of any size, characters, strings, symbols and conses. It reads the syntax of fractions and complex rationals in proof events and declarations and discards those data. An executable fraction or complex rational, including one inside a quotation, stops it with status 4. Its heap is 3 GiB and its stack is 512 MiB. Exhausting either stops it with status 3. Its arena takes 3,970 MiB of addresses. The Linux targets use `MAP_NORESERVE` so that only the pages in use take memory.

`sh bootstrap/startup-gamma.sh spec/ground.txt bootstrap/startup-library.lisp` writes the declarations used to build `core.native`'s initial world. It selects executable declarations from the ground source and includes the bootstrap library definitions. `core.native` installs them before reading program text from standard input. On 2026-12-03, `python3 -B checks/reader.py -c bootstrap/startup-library.lisp` read all 137 library forms.

## Compiling a program of ACL2 Light

```
sh bootstrap/light-to-native.sh [-e ENTRY] [-o EXECUTABLE] FILE...
```

compiles a program of ACL2 Light into an executable for this machine, from the root of the repository. Supply `package.lsp` if needed, followed by the books in dependency order. The script assembles one Light input and the Light-to-Core compiler writes native Core events. `ENTRY` is the entry function, written as ACL2 Core writes a symbol, with its package and in capitals, `ACL2::MAIN` unless it is given; the executable gives it its standard input as one string and writes its value, a string. The executable goes to `EXECUTABLE`, made executable, or else to standard output. Two programs compile the text:

```
light-to-core.native FILE... > program.core
compiler program.core ENTRY-EVENT TARGET-EVENT > EXECUTABLE
```

`light-to-core.native` is `light-to-core.core` compiled for this machine, which the script keeps in `build/light-to-native/` and makes again when it is older than `light-to-core.core` or the compiler. The compiler is the one that `COMPILER` names, or `build/compiler/compiler-2`, or else the bootstrap's `build/bootstrap/core-to-native.native`, so that the script needs no ACL2 (`need_compiler` in `compiler/target.sh`). A text that is not ACL2 Light gets `light-to-core`'s report on standard error, which counts the forms from 1 through the whole text, and status 1. For example, with this text in `hello.lisp`:

```lisp
(in-package "ACL2")

(defun main (input)
  (declare (xargs :guard (stringp input)))
  (concatenate 'string "Hello, " input "!" (string #\Newline)))
```

`sh bootstrap/light-to-native.sh -o hello hello.lisp` wrote `hello` in 1 s on 2026-11-30, and `printf world | ./hello` printed `Hello, world!`. The same day, `sh bootstrap/light-to-native.sh -e BOYMOO-COMPILER::COMPILE-TEXT -o compiler build/bootstrap/core-to-native.light` compiled the many-pass compiler from its own ACL2 Light text in 2 s, byte for byte `build/compiler/compiler-2`. A function of ACL2's library that `light-to-core.core` does not hold is refused with a report that names it: the same day, with `main` defined as `(string-upcase input)` in a file `shout.lisp`, `sh bootstrap/light-to-native.sh -o shout shout.lisp` wrote `light-to-native.sh: form 2 (COMMON-LISP::DEFUN ACL2::MAIN): the car of the form is neither a function nor a macro in (COMMON-LISP::STRING-UPCASE ACL2::INPUT)` and stopped with status 1.

## The tests

| Command | What it checks |
|---|---|
| `python3 -B bootstrap/test/programs.py build/bootstrap/core.macos build/runner/boymoo-run` | `core.native` on three programs with expected outputs, on 247 numeric programs and on 21 reader cases, against the reference runner. |
| `python3 -B bootstrap/test/features.py build/bootstrap/core.macos build/runner/boymoo-run` | Lambdas, `mbe`, attachments, repeated definitions and package operations against the reference runner. |
| `python3 -B bootstrap/test/text.py build/bootstrap/core.macos build/runner/boymoo-run` | Program text and the reader's package rules, including rejection of hidden symbol literals. The test compares the reference runner where the case allows. |
| `sh bootstrap/test/light-test.sh .` | `light-to-core.core` compiled by the bootstrap's compiler, with a check of the names it defines; its cases in `test/light-cases/`; its copies of ACL2's definitions and constants against ACL2's own; and its output for the checker and the many-pass compiler against what the exporter wrote for them. |
| `sh bootstrap/test/light-run.sh . prover` | Its output for the prover against `build/compiler/prover-build/prover.input`, comparing the definitions that `BOYMOO-PROVER::PROVER-ENTRY` reaches in each. |
| `sh bootstrap/test/light-bootstrap.sh build/compiler/compiler-2` | The bootstrap's compiler for this machine, `core-to-native.macos` on macOS, given its own program text, writes `compiler-1`, which writes `compiler-2`, byte for byte the compiler that `compiler/bootstrap.sh` makes from ACL2's export. |
| `sh bootstrap/test/light-test-all.sh .` | All of `light-test.sh`, the prover's comparison, `run.sh` and `light-bootstrap.sh`, in order. |

On 2026-12-03, `python3 -B bootstrap/test/features.py GAMMA-IMAGE build/runner/boymoo-run` agreed on all 24 feature cases, using a `GAMMA-IMAGE` built from `core.gamma`. The cases cover ordered native results, nested `STATE` bindings, guarded signatures and the marked `MV-LIST` context. `python3 -B bootstrap/test/text.py GAMMA-IMAGE build/runner/boymoo-run` passed all 145 reader cases and 115 reference-runner comparisons with that image. The reader cases include fractions and complex rationals in proof data and executable quotations. `sh bootstrap/test/light-cases.sh .` passed all 40 cases after `sh bootstrap/test/light-build.sh .`.

On the same date, `python3 -B bootstrap/test/light-definitions.py build/bootstrap/core-to-native.core build/compiler/compiler.program` matched every program record from Light conversion and ACL2 export of the compiler. The same comparison for the checker matched the translated definitions and their ruler extenders.

On 2026-12-03, `python3 -B checks/admission.py bootstrap/light-to-core.core build/bootstrap/core-to-native.core` admitted both the Light compiler's own source and the Core compiler program it emits, with proofs enabled. `python3 -B checks/admission.py --timeout 455 PROVER-CORE` also admitted the 73,856,125-byte prover program emitted by Light-to-Core with proofs enabled.

On the same date, `python3 -B bootstrap/test/light-definitions.py LIGHT-REACH COMPILED-REACH` matched every reachable program record of the Light prover output and the 62,782,181-byte compiled prover input. The inputs were the corresponding outputs of `sh forms/forms.sh reach -r BOYMOO-PROVER::PROVER-ENTRY`. Both complete programs admitted separately with proofs enabled in fresh ACL2.

On 2026-12-03, two self-compilation stages from the Light compiler output produced a 2,972,288-byte macOS executable. `cmp LIGHT-COMPILER build/compiler/compiler-2` matched it with the second stage built from the separate ACL2 export by `sh compiler/bootstrap.sh`. The `light-bootstrap.sh` command in the table performs this comparison on the programs in `build/bootstrap/`.

The tests of `core.native` take a command that runs it, so that a `core.native` for another target can be given under an emulator. The tests of `light-to-core.core` compile with the bootstrap's compiler for this machine, and add to each program they compile the native target setting for this machine that `compiler/target.sh` writes, so that what they compile runs here; the executables they write are named `.native`, as `light-to-core.native`. The tests of `light-to-core.core` need the builds of the exporter, the checker, the many-pass compiler and the prover (`build/export/`, `build/checker/`, `build/compiler/`, `build/prover/`) and the compiled canonicaliser and forms tool, which the commit suite makes before it runs them (`suite/jobs/bootstrap.py`), and `acl2` for the constants. Their working files go into `build/light-to-core/`. `light-expect.sh` writes the expected output of a case from ACL2's own export of it, and `light-interpret.sh` runs `light-to-core.core` interpreted by `core.native` beside the compiled one.
