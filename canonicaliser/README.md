# The canonicaliser

A text of ACL2 Core may be laid out freely, carry comments, write symbols without their package after an `in-package` statement, and so on, as `spec/formats.md` allows. Its **canonical text** is the one text that `spec/formats.md` defines for the same forms: each form followed by one line feed, single spaces where the format has its one space, every symbol written with its package, no comment and no `in-package` statement. The canonicaliser reads any text in the format and writes its canonical text, or rejects the text and names the form that fails. Two texts mean the same forms exactly when their canonical texts are the same bytes, so every comparison of texts in this repository compares canonical texts, and no tool relies on a writer to write canonical text.

The canonicaliser is written in ACL2 Core, as files of ACL2 Core text that are its source; it needs neither ACL2 nor Common Lisp to run. It runs compiled, by the many-pass compiler of `compiler/README.md`, as every component does; the reference runner runs it only where the compiler's own build needs it before any compiler exists, and as the reference that its tests compare the compiled canonicaliser with. Paths below are given from the root of the repository, from which every command is run.

## Files

| File | What it is |
|---|---|
| `canonicaliser.core` | The canonicaliser: program text of `define` forms, with the `in-package` statement that makes its symbols bare. Its first comment describes its entries and its data. |
| `entry.core` | The entry of the compiled canonicaliser, which reads its inputs from one framed string. |
| `package.core` | The statement of its package, `BOYMOO-CANONICALISER`, which imports the symbols of `COMMON-LISP` and `ACL2` that its files and those of the forms tool use. |
| `build.sh` | Compiles the canonicaliser, or the forms tool (`forms/README.md`), into an executable. |
| `canonicalise.sh` | Runs the compiled canonicaliser, building it when it is missing or stale. |
| `test.sh` | Its tests. |
| `test/accept/`, `test/reject/` | Texts for the tests, below. |

## Running

```
sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
```

writes to standard output the canonical text of each `FILE`, one after another. The package and hidden-package statements of `spec/ground.txt`, of each file named by `-p`, in order, and of each `FILE` are in force in the files after them, so that a bare symbol can be resolved. A file named by `-p` is read and checked, and its canonical text is not written: to canonicalise a book's proofs, name the library and the book's statements with `-p`. Each file begins with no current package, as `spec/formats.md` says.

With `-w`, it writes only the forms whose word is one of the `WORD`s, though it reads and checks every form and takes in every package statement. This is how a tool selects forms by their kind, for example the definitions of the ground theory, `sh canonicaliser/canonicalise.sh -w define spec/ground.txt`, where a search of lines would be wrong: a form may span lines, and a line of canonical text may begin inside a string.

A text that breaks a rule of the format is rejected: the script writes the file, the number of the form that fails, counted from 1 without the `in-package` statements, and the reason, as in

```
canonicaliser/canonicalise.sh: statements.txt: form 2: whitespace before a closing parenthesis
```

to standard error, writes nothing to standard output, and exits with status 1. It exits with status 2 on a wrong command line, and with the executable's status if the executable stops.

**The exception.** `compiler/build.sh` and `compiler/bootstrap.sh`, which build the compiler and need the canonicaliser and the forms tool before any compiler exists, set `TOOLS_ON_RUNNER`. With it set, `canonicalise.sh` runs `canonicaliser.core` on the reference runner instead, and writes the same output. `RUNNER` then names the reference runner to use; without it the script builds `build/runner/boymoo-run` with `runner/Makefile`. `RUNNER_MEGABYTES`, if set, is the limit of memory in megabytes given to the runner (its `-m`), in place of the runner's default of 4,096: the canonicaliser holds a text as a list of characters while it reads it, about eight bytes of the runner's memory for each byte of text, so more than about 100 MB of text at once needs more. `CANONICALISER` may name a directory whose `package.core` and `canonicaliser.core` the runner runs in place of those of `canonicaliser/`, as `test.sh` does with the canonicaliser's own canonical text.

**Under the suite.** The suite of `suite/README.md` sets `BOYMOO_SUITE` and gives each job a directory of its own, `BOYMOO_SCRATCH`. With `BOYMOO_SUITE` set, `canonicalise.sh` builds neither the executable nor the runner, which the suite's jobs `tools.compiled` and `runner.build` build, and fails if the one it needs is missing; and `build.sh`, which the job `tools.compiled` runs only when one of its inputs has changed, builds the executable every time and fails, rather than bootstrap the compiler, if `build/compiler/compiler-2` is missing. With `BOYMOO_SCRATCH` set, `canonicalise.sh` keeps its temporary files there.

## What it checks

Everything that makes a text one of the format and gives its forms their data: the bytes, whitespace and comments, where whitespace may stand and where it must, the text of every atom, the dot of a dotted list, bare symbols and the `in-package` statement; and that each symbol written with its package exists, by the rule of existence of `spec/language.md`, section 2. Its package must be declared, by the ground theory, by a file before it, or by an earlier `package` or `hidden-package` statement of its own text, and must import no symbol of its name: `ACL2::CAR` is rejected, since ACL2's reader reads it as `COMMON-LISP::CAR`, and so is a symbol of a package that nothing declares, which ACL2's reader cannot read. As a checker does, it holds the package `COMMON-LISP`, with no imports, before the ground theory, whose first statement declares that package with a symbol of it. So a form that it rejects for these reasons is rejected at the same number by a checker, and each file must be given after the files that declare the packages of its symbols, with `-p` if they are not to be written. It does not check what is a question for a checker or a runner: whether a word may stand in the file where it stands, or whether a statement has the data of its kind or is admissible. It takes in a `package` or `hidden-package` statement whose data are a string and a list of symbols; the first such statement for a name gives the package's imports, and a `package` statement for a name that only `hidden-package` statements have declared makes the package one that is not hidden.

## How it runs

`sh canonicaliser/build.sh canonicalise` writes the executable `build/canonicaliser/canonicalise` when it is missing or older than one of its sources or than the compiler. The compiler is the executable that `COMPILER` names, if that is set; otherwise `build/compiler/compiler-2`, which `sh compiler/bootstrap.sh` makes with ACL2, if it exists; otherwise `build/bootstrap/core-to-native.MACHINE`, which `sh bootstrap/run.sh` makes with no ACL2, `MACHINE` being the name of this machine's target, if that exists (`need_compiler` in `compiler/target.sh`). The two are the same compiler and write the same executable, as `sh bootstrap/test/light-bootstrap.sh build/compiler/compiler-2` checks. With none of them the script says so and stops with status 1; under the suite it uses `compiler-2` alone, unless `COMPILER` is set. The compiler's input is the package statements of `spec/ground.txt`, which the canonicaliser on the reference runner picks out, since the compiled one is what is being built; then `package.core`, `canonicaliser.core` and `entry.core`; then the form `(entry BOYMOO-CANONICALISER::CANONICALISE-FRAMED)` and the target statement for this machine, which `compiler/target.sh` writes, so that the executable runs here. Building it takes less than a second.

The executable reads its standard input as one string, a frame of fields, each its length in bytes as four bytes, the most significant first, and then its bytes (`compiler/frame.sh` writes them): the words named by `-w`, separated by single spaces; the number of the texts read for their package statements, in decimal; those texts, `spec/ground.txt` and the files named by `-p`; and the other files. It writes the canonical text, which never begins with `!`, or the line `!I N MESSAGE` when form `N` of text `I` fails, the texts numbered from 1 in that order, and `canonicalise.sh` writes the error report from it.

On the reference runner, `canonicalise.sh` writes the term

```
(BOYMOO-CANONICALISER::CANONICALISE (COMMON-LISP::QUOTE (G P1 ... Pk)) (COMMON-LISP::QUOTE (F1 ... Fn)))
```

in which `G`, the `Pi` and the `Fi` are the bytes of `spec/ground.txt`, of the files named by `-p` and of the other files, each as a string; with `-w` it calls `CANONICALISE-WORDS` instead, whose first argument is the list of the words, as strings. It runs the runner with `-p spec/ground.txt -p canonicaliser/package.core canonicaliser/canonicaliser.core`. The value is the canonical text as one string, which the script writes out byte for byte; or a list `(I N MESSAGE)`, as above.

`CANONICALISE-INPUT`, of one argument, is the entry for a runner that gives the rest of its input to its entry as one string: it canonicalises that one text, with no other texts, and its value is the canonical text or the list above, which is not a string.

The canonicaliser reads a text as the list of its characters, which the primitive `coerce` makes, and builds the canonical text as a list of characters, which `coerce` turns into a string at the end. It uses only primitives and its own definitions; its compiled entry also uses `char`, `length` and `subseq`, which the compiler computes itself by name.

## Speed

Measured on 2026-11-28 with `time -l sh canonicaliser/canonicalise.sh FILE > /dev/null`, the executables already built, compiled and with `TOOLS_ON_RUNNER` set, on the files that `export/run.sh` writes for ACL2's library; each canonicalises to itself:

| File | Bytes | Compiled: real time, peak memory | On the runner: real time, peak memory |
|---|---:|---:|---:|
| `build/export/library.statements` | 3,075,010 | 0.27 s, 133 MB | 1.68 s, 150 MB |
| `build/export/library.program`, with `-p build/export/library.statements` | 45,875,415 | 3.3 s, 1,906 MB | 17.0 s, 1,828 MB |

## Testing

```
sh canonicaliser/test.sh [-s I/N]
```

runs the compiled canonicaliser and checks that each text of `test/accept/` gives the canonical text beside it, with the words of the `.w` file beside it, if there is one, given by `-w`, and that this canonical text canonicalises to itself; that each text of `test/reject/` is rejected at the form whose number is beside it; that the canonical text of the canonicaliser's own source, run as the canonicaliser, gives the same canonical text of that source; that the files of the repository that their writers write as canonical text (`spec/ground.txt`, `spec/example/`, `checks/expected/`, `compiler/bench/*.program` and `compiler/test-symbols.txt`) canonicalise to themselves; that the inputs of every case of `checker/cases` and `checker-js/cases` that is admitted in full canonicalise to a text that canonicalises to itself; and that the compiled canonicaliser and the canonicaliser on the reference runner write the same bytes, the same error reports and the same status on every text of `test/` and on `spec/ground.txt`. Each rule of the format that makes an error has a text in `test/reject/`. It writes into `build/canonicaliser/test/`, or into `BOYMOO_SCRATCH/test/` if `BOYMOO_SCRATCH` is set. With `-s I/N` it runs only the tests numbered I, I + N, I + 2N and so on of each group, so that N runs, with I from 1 to N, run each test once; the suite runs it in three such slices. Run on 2026-11-28, it printed `all canonicaliser tests passed`: 29 texts gave their canonical text, 83 were rejected at the form expected, the inputs of 180 cases canonicalised, 143 of them to themselves, and the two agreed on 113 texts.

`checks/reader.py` is a second reader of the format, written apart from the canonicaliser in Python, for tests. `sh checks/texts.sh`, which `sh checks/run.sh` runs, gives every file of the repository in the format and every text of `test/` to both and checks that they write the same canonical text or reject the text at the same form.
