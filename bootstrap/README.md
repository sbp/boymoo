# The bootstrap

The bootstrap builds the compiler of `compiler/` and the checker of `checker/` from a seed. The runs use the startup source in `spec/ground.txt`, the bootstrap's files, the compiler's books and the outputs of the preceding runs. Paths are given from the root of the repository.

## The runs

In the notation `RUNNER PROGRAM INPUT... > OUTPUT`, where `x-to-y.z` is a compiler from x to y written in z, `x.y` is program x written in language y, and `native` stands for a target:

```
alpha.native beta-to-alpha.alpha gamma-to-native.beta > gamma-to-native.alpha
alpha.native gamma-to-native.alpha native core.gamma > core.native
core.native light-to-core.core core-to-native.light > core-to-native.core
core.native core-to-native.core core-to-native.core > core-to-native.native
core-to-native.native checker.core > checker.native
```

The seed interprets Alpha. Beta adds notation for assembly rows, hexadecimal words, bytes, calls and returns. Gamma is a procedural language. The `light-to-core.core` header defines ACL2 Light, the source language of the compiler and prover books. `core-to-native.light` contains `compiler/package.lsp` and the compiler books in dependency order. The assembly omits inclusions of books it already contains. In the fourth run, `core.native` interprets the many-pass compiler as it compiles its own program text. The resulting compiler compiles the checker from the ACL2 Core files listed by `sh checker/build.sh --sources`. [ACL2 Core](../spec/language.md)

`sh compiler/build.sh --books` lists the compiler books in their inclusion
order. `sh bootstrap/test/light-text.sh --files . COMPONENT` lists the
assembly inputs for `compiler`, `prover` or `structured`. The prover assembly
contains the checker Core sources before the driver that uses them, and the
structured proof compiler's assembly contains them between its package and
its books. The admission
commands in `checks/run.sh` load the assembled sources and independently
check the certified Light books. For the standalone checker program,
`sh checker/build.sh --program` writes the source together with its entry
and target settings.

| File | What it is |
|---|---|
| `alpha.rv64`, `alpha.a64`, `alpha.x64`, `alpha.macos`, `alpha.wasm` | The seed for each target: an interpreter of Alpha, which reads a program, a zero byte, and the program's input. |
| `beta-to-alpha.alpha` | A compiler from Beta to Alpha, in Alpha. |
| `gamma-to-native.beta` | A compiler from Gamma to an executable for one of the five targets, in Beta. |
| `core.gamma` | An interpreter of ACL2 Core, written in Gamma. Its program text ends with `(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE F))`. The rest of the input is the string argument of `F`. |
| `startup-library.lisp` | Native initialization forms for the ACL2 library definitions used by the bootstrap. |
| `startup-gamma.sh` | Writes the executable definitions and packages from the startup sources as the Gamma string used to initialize `core.native`. |
| `light-to-core.core` | A compiler from ACL2 Light to ACL2 Core, written in ACL2 Core. Its header defines ACL2 Light, its input and its output. |
| `run.sh` | The script that builds the bootstrap stages and the checker. |
| `join-books.sh` | Joins books of ACL2 Light into the one text that `light-to-core.core` reads, and checks that each `include-book` names a book before it. |
| `light-to-native.sh` | Compiles a program of ACL2 Light into an executable for this machine, with `light-to-core.core` and the compiler ("Compiling a program of ACL2 Light", below). |
| `test/` | The tests below. |

## Running it

From the root of the repository:

```
sh bootstrap/run.sh [native]
```

`native` is `rv64`, `a64`, `x64`, `macos` or `wasm`. The default is the target of this machine, which is `macos` on macOS for arm64, `x64` on Linux for x86-64 or `a64` on Linux for aarch64. Every output goes into `build/bootstrap/`. The first two runs use the seed for this machine (`alpha.macos`, `alpha.x64` or `alpha.a64`), which `run.sh` copies into `build/bootstrap/` and makes executable there. Set `ALPHA` to use another command. When `native` is the host target, `run.sh` also builds the compiler and checker executables. The native builds supply `KEYWORD::X64` for `x64` and `KEYWORD::LINUX` for `a64` in a `BOYMOO-PROGRAM` table event. On an x86-64 Linux machine, `sh bootstrap/run.sh` makes `build/bootstrap/core-to-native.x64` and `build/bootstrap/checker.x64`. `LIGHT_TO_CORE` may name another text of `light-to-core.core`, and `COMPILER_SOURCES` may name another directory of the compiler's books.

`core.native` holds integers of any size, characters, strings, symbols and conses. It reads the syntax of fractions and complex rationals in proof events and declarations and discards those data. An executable fraction or complex rational, including one inside a quotation, stops it with status 4. Its heap is 3 GiB and its stack is 512 MiB. Exhausting either stops it with status 3. Its arena takes 3,970 MiB of addresses. The Linux targets use `MAP_NORESERVE` so that only the pages in use take memory.

`sh bootstrap/startup-gamma.sh spec/ground.txt bootstrap/startup-library.lisp` writes the declarations used to build `core.native`'s initial world. It selects executable declarations from the ground source and includes the bootstrap library definitions. `core.native` installs them before reading program text from standard input. On 2026-12-03, `python3 -B checks/reader.py -c bootstrap/startup-library.lisp` read all 137 library forms.

## Compiling a program of ACL2 Light

```
sh bootstrap/light-to-native.sh [-e ENTRY] [-o EXECUTABLE] FILE...
```

compiles a program of ACL2 Light into an executable for this machine, from the root of the repository. Supply `package.lsp` if needed, followed by the books in dependency order. The script [joins the files](join-books.sh) into one Light input, without their `include-book` events, and the Light-to-Core compiler writes native Core events. A book that includes another which is not among the files before it is refused. `ENTRY` is the entry function, written as ACL2 Core writes a symbol, with its package and in capitals, `ACL2::MAIN` unless it is given; the executable gives it its standard input as one string and writes its value, a string. The executable goes to `EXECUTABLE`, made executable, or else to standard output. Two programs compile the text:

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

`sh bootstrap/light-to-native.sh -o hello hello.lisp` wrote `hello` in 1 s on 2026-11-30, and `printf world | ./hello` printed `Hello, world!`. The script does not make the many-pass compiler itself: the compiler's entry, `BOYMOO-COMPILER::COMPILE-INPUT`, is a definition that `compiler_entry_statement` of `compiler/target.sh` writes, which gives the startup source to `BOYMOO-COMPILER::COMPILE-TEXT-IN-WORLD`, and the script writes only an entry event. The two runs can be made by hand instead. On 2026-12-15, on x86-64 Linux, after `sh bootstrap/run.sh` and `. compiler/target.sh`, `{ cat build/bootstrap/core-to-native.light; printf '\n'; } | build/light-to-native/light-to-core.native` wrote `build/bootstrap/core-to-native.core` byte for byte in 1 s, and `{ cat build/bootstrap/core-to-native.core; compiler_entry_statement build/bootstrap/startup.lisp; target_statement x64; } | build/bootstrap/core-to-native.x64` wrote `build/bootstrap/core-to-native.x64` byte for byte in 5 s. A function of ACL2's library that `light-to-core.core` does not hold is refused with a report that names it: on 2026-11-30, with `main` defined as `(string-upcase input)` in a file `shout.lisp`, `sh bootstrap/light-to-native.sh -o shout shout.lisp` wrote `light-to-native.sh: form 2 (COMMON-LISP::DEFUN ACL2::MAIN): the car of the form is neither a function nor a macro in (COMMON-LISP::STRING-UPCASE ACL2::INPUT)` and stopped with status 1.

## The tests

| Command | What it checks |
|---|---|
| `python3 -B bootstrap/test/programs.py build/bootstrap/core.macos build/runner/boymoo-run` | `core.native` on three programs with expected outputs, on 247 numeric programs and on 21 reader cases, against the reference runner. |
| `python3 -B bootstrap/test/features.py build/bootstrap/core.macos build/runner/boymoo-run` | Lambdas, `mbe`, attachments, repeated definitions and package operations against the reference runner. |
| `python3 -B bootstrap/test/text.py build/bootstrap/core.macos build/runner/boymoo-run` | Program text and the reader's package rules, including rejection of hidden symbol literals. The test compares the reference runner where the case allows. |
| `sh bootstrap/test/light-test.sh .` | `light-to-core.core` compiled by the bootstrap's compiler, with a check of the names it defines; its cases in `test/light-cases/`; its copies of ACL2's definitions and constants against ACL2's own; and its output for the many-pass compiler against the ACL2 export. |
| `sh bootstrap/test/light-run.sh . prover` | Its output for the prover against `build/compiler/prover-build/prover.input`, comparing the definitions that `BOYMOO-PROVER::PROVER-ENTRY` reaches in each. |
| `sh bootstrap/test/light-bootstrap.sh build/compiler/compiler-2` | The bootstrap's compiler for this machine, `core-to-native.macos` on macOS, given its own program text, writes `compiler-1`, which writes `compiler-2`, byte for byte the compiler that `compiler/bootstrap.sh` makes from ACL2's export. The bootstrap's checker also runs the specification example. |
| `sh bootstrap/test/light-test-all.sh .` | All of `light-test.sh`, the prover's comparison, `run.sh` and `light-bootstrap.sh`, in order. |

On 2026-12-05, `sh test.sh --jobs 1 --only bootstrap` built all five interpreters and the two macOS executables. The feature test matched all 28 cases, including ordered native results, nested `STATE` bindings, guarded signatures and the marked `MV-LIST` context. The text test passed 145 cases and 115 reference-runner comparisons. Its reader cases include fractions and complex rationals in proof data and executable quotations. The program test matched three fixed outputs, 247 numeric programs and 21 reader cases.

The same run passed all 40 Light cases and matched the 137 startup library definitions. Its Light-to-Core comparison matched 1,243 compiler and 16,736 prover program records with the ACL2 exports. Fresh ACL2 admitted both translated programs with proofs enabled. The end-to-end test's second stage matched `build/compiler/compiler-2` byte for byte, and the bootstrapped checker accepted `spec/example`.

The tests of `core.native` take a command that runs it, so that a `core.native` for another target can be given under an emulator. The tests of `light-to-core.core` compile with the bootstrap's compiler for this machine, and add to each program they compile the native target setting for this machine that `compiler/target.sh` writes, so that what they compile runs here; the executables they write are named `.native`, as `light-to-core.native`. The tests of `light-to-core.core` need the builds of the exporter, the many-pass compiler and the prover (`build/export/`, `build/compiler/`, `build/prover/`) and the compiled canonicaliser and forms tool, which the commit suite makes before it runs them (`suite/jobs/bootstrap.py`), and `acl2` for the constants. Their working files go into `build/light-to-core/`. `light-expect.sh` writes the expected output of a case from ACL2's own export of it, and `light-interpret.sh` runs `light-to-core.core` interpreted by `core.native` beside the compiled one.
