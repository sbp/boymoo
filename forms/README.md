# The forms tool

A text of ACL2 Core is a sequence of forms, and a form may span lines: it may be laid out over several, and a string, a part between bars or a character may hold a line feed (`spec/formats.md`). So no tool may pick forms out of a text by its lines. The forms tool does the selections that the build scripts and tests of this repository need, by reading forms: it selects forms by their number, by their canonical text, by what they define and call, and by the entries of proofs they belong to. It is written in ACL2 Core, as program text beside the canonicaliser, whose reader it uses, so it reads every text that the format allows, and it writes canonical text (`canonicaliser/README.md`). It runs compiled, by the many-pass compiler of `compiler/README.md`; the reference runner runs it only where the compiler's own build needs it before any compiler exists, and as the reference that its tests compare the compiled tool with. Paths below are given from the root of the repository, from which every command is run.

## Files

| File | What it is |
|---|---|
| `forms.core` | The tool: program text of `define` forms in the package `BOYMOO-CANONICALISER`, loaded after `canonicaliser/package.core` and `canonicaliser/canonicaliser.core`. Its first comment gives its entry and its data. |
| `entry.core` | The entry of the compiled tool, which reads its inputs from one framed string. |
| `forms.sh` | Runs the compiled tool, `build/forms/forms`, which `sh canonicaliser/build.sh forms` builds when it is missing or stale. |
| `test.sh` | Its tests, with the texts of `test/`, the cases of `test/cases.txt` and what each must write, in `test/expected/`. |

## Running

```
sh forms/forms.sh [-p FILE]... OPERATION ARGUMENTS
```

Every file named on the command line is read after `spec/ground.txt`, in the order of the command line, and the package and hidden-package statements of each are in force in the files after it, so that a bare symbol can be resolved and each symbol written with its package is checked to exist, as the canonicaliser checks it; a file named by `-p` is read for them only. So a file comes after the files that declare the packages of its symbols. Each file begins with no current package. Forms are numbered from 1 in each file, without its `in-package` statements, as a checker numbers them. Texts are written as canonical text; numbers are written in decimal, one to a line.

| Operation | What it writes |
|---|---|
| `count FILE...` | The number of forms of each `FILE`. |
| `range FIRST LAST FILE` | The forms of `FILE` numbered from `FIRST` to `LAST`. `LAST` may pass the last form; if `FIRST` is greater than `LAST`, nothing. |
| `find PATTERN FILE` | The numbers of the forms of `FILE` whose canonical text is that of some form of `PATTERN`: for example, whether and where an entry `(skip NAME)` stands in a file of proofs. |
| `reach [-r SYMBOL]... [-c FILE]... [-k FILE]... FILE...` | The `define` and `attach` forms of the `FILE`s, in their order, that the roots reach. The roots are each `SYMBOL`, written with its package, and each function that a `define` form of a `-c` file calls. A function that a `define` or `primitive` form of a `-k` file defines is never reached. A function reached is served by the last `attach` form for it among the `FILE`s, or else by the last `define` form that defines it, as a runner reads program text (`spec/formats.md`, section 5); then the function attached, or every function that a body of the `define` form calls, is reached in turn. A call is the function at the head of a term, at any depth outside a quoted constant; the formals of a lambda are not terms. |
| `repeats [-k FILE]... FILE...` | The proofs of the `FILE`s without each helper entry, a `define`, `lemma` or `choose` entry, whose head form is one that a `-k` file holds or that stands earlier, with the steps of its proofs and, for a `define`, the `measure` or `skip` entry that follows it for its first function, with that entry's steps. A checker reads the library's proofs before the proofs, so a helper entry that they hold need not be stated again. |
| `obligations [-k FILE]... FILE...` | The numbers of the statements of the `FILE`s that have obligations (`spec/formats.md`, section 6: a `theorem`; a `define` some body of which calls a function of the statement, outside a constant and outside the executable half of an `mbe`; a `constrain` with at least one formula) and that repeat no form of a `-k` file nor an earlier form, as a checker counts them: a statement that repeats an earlier one takes no entry. |
| `skips [-k FILE]... FILE...` | The entry `(skip NAME)` of each of those statements, in the same order: `NAME` is the theorem's name or the first function of the statement. |

A text that breaks a rule of the format is rejected: the script writes the file, the number of the form that fails and the reason to standard error, writes nothing to standard output, and exits with status 1. It exits with status 2 on a wrong command line, and with the executable's status if the executable stops.

**The exception.** `compiler/build.sh`, which builds the compiler, and `checker/library.sh` as it calls it, need the tool before any compiler exists; `compiler/build.sh` and `compiler/bootstrap.sh` set `TOOLS_ON_RUNNER`, and with it set `forms.sh` runs `forms.core` on the reference runner instead, and writes the same output. `RUNNER` then names the reference runner to use; without it the script builds `build/runner/boymoo-run` with `runner/Makefile`. `RUNNER_MEGABYTES`, if set, is the limit of memory in megabytes given to the runner (its `-m`), in place of the runner's default of 4,096 (Speed, below).

**Under the suite.** With `BOYMOO_SUITE` set, as the suite of `suite/README.md` sets it, `forms.sh` builds neither the executable nor the runner, which the suite's jobs `tools.compiled` and `runner.build` build, and fails if the one it needs is missing. With `BOYMOO_SCRATCH` set, it keeps its temporary files there.

Some uses, each from the root of the repository:

```
sh forms/forms.sh reach LIBRARY -k spec/ground.txt -k STATEMENTS -c STATEMENTS
sh forms/forms.sh -p LIBRARY.statements -p BOOK.statements reach -r ACL2::MAIN LIBRARY.program BOOK.program
sh forms/forms.sh range 1 99 build/export/library.statements
sh forms/forms.sh repeats -k LIBRARY-PROOFS PROOFS
sh forms/forms.sh skips -k build/export/library.statements BOOK.statements
```

The first is `checker/library.sh`, which writes the statements of ACL2's library that the checker calls; the library comes first, since the statements may use its packages. The second writes the program text that a program whose entry is `ACL2::MAIN` needs. The last writes the proofs that skip every obligation of a book, as `checker/skips.py` does for the tests.

## How it runs

The compiled tool is built from `canonicaliser/package.core`, `canonicaliser/canonicaliser.core`, `canonicaliser/entry.core`, `forms.core` and `entry.core`, with the entry `BOYMOO-CANONICALISER::FORMS-FRAMED` (`canonicaliser/build.sh`). It reads its standard input as one frame, as the compiled canonicaliser does (`canonicaliser/README.md`): the operation; `FIRST` and `LAST` in decimal; and for each input its role and its bytes, two fields. It writes the text or the numbers that the operation gives, or the line `!I N MESSAGE` when form `N` of input `I` fails.

On the reference runner, `forms.sh` writes one term, `(BOYMOO-CANONICALISER::FORMS OPERATION FIRST LAST INPUTS)`, in which `INPUTS` is the list of the files, each a pair of its role, a symbol (`PACKAGES`, `ROOTS`, `CALLERS`, `KNOWN` or `SUBJECT`), and its bytes as a string; the roots given by `-r` are one more text, `(roots SYMBOL ...)`. The runner runs it with `-p spec/ground.txt -p canonicaliser/package.core canonicaliser/canonicaliser.core forms/forms.core`. The value is a string, a list of numbers, or `(I N MESSAGE)` when form `N` of input `I` fails.

The tool reads each text with the canonicaliser's `NEXT-FORM`, one form at a time, and keeps of each form its canonical text, as a string, and what the operations need: what it defines, what it calls, and the name of its entry. It looks texts and functions up in search trees, so that no operation compares every form with every other.

## Speed

Measured on 2026-11-28 with `time -l sh forms/forms.sh ...`, the executables already built, compiled and with `TOOLS_ON_RUNNER` set, on the files that `export/run.sh` writes for ACL2's library and on the input of `compiler/build-prover.sh`, which reaches through the program text of ACL2's library and of the prover's driver, 118 MB:

| Command | Compiled: real time, peak memory | On the runner: real time, peak memory |
|---|---:|---:|
| `-p build/export/library.statements reach -r ACL2::BINARY-APPEND build/export/library.program` (45,875,415 bytes) | 3.4 s, 1,884 MB | 17.7 s, 1,665 MB |
| the `reach` of `compiler/build-prover.sh` | 13.6 s, 3,228 MB | 101.3 s, 3,511 MB, with `RUNNER_MEGABYTES` 8,000 |

Both outputs are the same bytes. The tool holds each text as a list of characters while it reads it. On the runner, that costs about eight bytes of its memory for each byte of text, and twice that while it collects, so that more than about 100 MB of text at once passes the runner's default limit of 4,096 megabytes and needs `RUNNER_MEGABYTES`; the compiled tool's heap holds 4,096 MiB in each of its two spaces (`compiler/README.md`), which the input of `compiler/build-prover.sh` stays within.

## Testing

```
sh forms/test.sh
```

runs the compiled tool and checks that each case of `test/cases.txt` writes what `test/expected/` holds, which covers each operation; that a text which breaks a rule is rejected at the form that fails; that, for files of the repository, the forms from 1 to their count, by `range`, are the canonical text that the canonicaliser writes; and that the compiled tool and the tool on the reference runner write the same bytes, the same error reports and the same status on each case, on that text and on `spec/ground.txt`. It writes into `build/forms/test/`, or into `BOYMOO_SCRATCH/test/` if `BOYMOO_SCRATCH` is set. Run on 2026-11-28, it printed `all forms tests passed`.
