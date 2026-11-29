# The bootstrap

The bootstrap builds the compiler of `compiler/`, which turns ACL2 Core program text into an executable, from a seed for each target. It needs neither ACL2, nor Common Lisp, nor a C compiler: each run reads only files of this directory, the sources of `compiler/` and the outputs of the runs before it. Paths are given from the root of the repository.

## The runs

In the notation `RUNNER PROGRAM INPUT... > OUTPUT`, where `x-to-y.z` is a compiler from x to y written in z, `x.y` is program x written in language y, and `native` stands for a target:

```
alpha.native beta-to-alpha.alpha gamma-to-native.beta > gamma-to-native.alpha
alpha.native gamma-to-native.alpha native core.gamma > core.native
core.native light-to-core.core core-to-native.light > core-to-native.core
core.native core-to-native.core core-to-native.core > core-to-native.native
```

The languages are Alpha, which the seed interprets; Beta, which is Alpha with a notation for assembly rows, hexadecimal words, bytes, calls and returns; Gamma, a procedural language; ACL2 Core (`spec/language.md`); and ACL2 Light, the dialect of ACL2 in which Boymoo's components are written, which the header of `light-to-core.core` defines. `core-to-native` is the many-pass compiler of `compiler/`: `core-to-native.light` is its source, `compiler/package.lsp` and its books joined in the order in which ACL2 includes them, and the last run is `core.native` interpreting it as it compiles its own program text.

| File | What it is |
|---|---|
| `alpha.rv64`, `alpha.a64`, `alpha.x64`, `alpha.macos`, `alpha.wasm` | The seed for each target: an interpreter of Alpha, which reads a program, a zero byte, and the program's input. |
| `beta-to-alpha.alpha` | A compiler from Beta to Alpha, in Alpha. |
| `gamma-to-native.beta` | A compiler from Gamma to an executable for one of the five targets, in Beta. |
| `core.gamma` | An interpreter of ACL2 Core, in Gamma: it reads program text ending with an entry statement `(entry F)`, gives the rest of its input to `F` as a string, and writes the value. |
| `light-to-core.core` | A compiler from ACL2 Light to ACL2 Core, written in ACL2 Core. Its header defines ACL2 Light, its input and its output. |
| `run.sh` | The script that makes the runs. |
| `light-to-native.sh` | Compiles a program of ACL2 Light into an executable for this machine, with `light-to-core.core` and the compiler ("Compiling a program of ACL2 Light", below). |
| `test/` | The tests below. |

## Running it

From the root of the repository:

```
sh bootstrap/run.sh [native]
```

`native` is `rv64`, `a64`, `x64`, `macos` or `wasm`; unless it is given, it is the target of this machine: `macos` on macOS for arm64, `x64` on Linux for x86-64, `a64` on Linux for aarch64. Every output goes into `build/bootstrap/`. The first two runs use the seed for this machine (`alpha.macos`, `alpha.x64` or `alpha.a64`), which `run.sh` copies into `build/bootstrap/` and makes executable there, unless `ALPHA` names another command. The last two are made only where `core.native` runs here, that is, where `native` is the target of this machine, and not for `rv64` or `wasm`, for which the many-pass compiler has no target. For `x64` the last run appends the statement `(target x64)` to the compiler's input, and for `a64` the statement `(target linux)`, so that `core-to-native.native` is an executable for the same machine. On an x86-64 Linux machine, `sh bootstrap/run.sh` thus makes `build/bootstrap/core-to-native.x64` from the seed `alpha.x64` alone. `LIGHT_TO_CORE` may name another text of `light-to-core.core`, and `COMPILER_SOURCES` another directory of the compiler's books. The header of `run.sh` says the rest.

`core.native` holds integers of any size, characters, strings, symbols and conses; a fraction or a complex rational stops it with status 4. Its heap is 3 GiB and is never reclaimed, and its stack 512 MiB; when either is exhausted it stops with status 3. With its other stacks and its input, its arena takes 3,970 MiB of addresses, which the Linux targets map with `MAP_NORESERVE`, so that only the pages it uses take memory. The last run, the largest, fits: `run.sh` completes. Run from the root on 2026-11-29, `time sh bootstrap/run.sh macos` took 464 s, nearly all of it the last two runs, which `core.native` interprets, and wrote a `core-to-native.macos` that compiles for all three of the many-pass compiler's targets.

## Compiling a program of ACL2 Light

```
sh bootstrap/light-to-native.sh [-e ENTRY] [-o EXECUTABLE] FILE...
```

compiles a program of ACL2 Light into an executable for this machine, from the root of the repository. The `FILE`s, joined in the order given, are the program as one text, as `light-to-core.core` reads it: its `package.lsp`, if it has one, and then its books, each after the books it includes. `ENTRY` is the entry function, written as ACL2 Core writes a symbol, with its package and in capitals, `ACL2::MAIN` unless it is given; the executable gives it its standard input as one string and writes its value, a string. The executable goes to `EXECUTABLE`, made executable, or else to standard output. Two programs compile the text:

```
light-to-core.native FILE... > program.core
compiler program.core ENTRY-STATEMENT TARGET-STATEMENT > EXECUTABLE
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
| `python3 bootstrap/test/programs.py build/bootstrap/core.macos build/runner/boymoo-run spec/ground.txt` | `core.native` on three programs with expected outputs, on 247 numeric programs and on 21 reader cases, against the reference runner. |
| `python3 bootstrap/test/features.py build/bootstrap/core.macos build/runner/boymoo-run spec/ground.txt` | Lambdas, `mbe`, `attach` forms and repeated `define` forms, and package operations, against the reference runner. |
| `python3 bootstrap/test/text.py build/bootstrap/core.macos build/runner/boymoo-run spec/ground.txt` | How `core.native` reads program text (`spec/formats.md`, sections 1 and 2), against the reference runner where the case allows. |
| `sh bootstrap/test/light-test.sh .` | `light-to-core.core` compiled by the bootstrap's compiler, with a check of the names it defines; its cases in `test/light-cases/`; its copies of ACL2's definitions and constants against ACL2's own; and its output for the checker and the many-pass compiler against what the exporter wrote for them. |
| `sh bootstrap/test/light-run.sh . prover` | Its output for the prover against the exporter's, compared by what the prover's entry reaches. |
| `sh bootstrap/test/light-bootstrap.sh build/compiler/compiler-2` | The bootstrap's compiler for this machine, `core-to-native.macos` on macOS, given its own program text, writes `compiler-1`, which writes `compiler-2`, byte for byte the compiler that `compiler/bootstrap.sh` makes from ACL2's export. |
| `sh bootstrap/test/light-test-all.sh .` | All of `light-test.sh`, the prover's comparison, `run.sh` and `light-bootstrap.sh`, in order. |

The tests of `core.native` take a command that runs it, so that a `core.native` for another target can be given under an emulator. The tests of `light-to-core.core` compile with the bootstrap's compiler for this machine, and add to each program they compile the target statement for this machine that `compiler/target.sh` writes, so that what they compile runs here; the executables they write are named `.native`, as `light-to-core.native`. The tests of `light-to-core.core` need the builds of the exporter, the checker, the many-pass compiler and the prover (`build/export/`, `build/checker/`, `build/compiler/`, `build/prover/`) and the compiled canonicaliser and forms tool, which the commit suite makes before it runs them (`suite/jobs/bootstrap.py`), and `acl2` for the constants. Their working files go into `build/light-to-core/`. `light-expect.sh` writes the expected output of a case from ACL2's own export of it, and `light-interpret.sh` runs `light-to-core.core` interpreted by `core.native` beside the compiled one.
