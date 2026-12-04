# The forms tool

A form in `spec/formats.md` can span multiple lines. The forms tool reads each form by its syntax and selects forms by number, by canonical text, by their definitions and calls, or by the proof entry they belong to. It shares the canonicaliser's reader and writes canonical forms. Its own program text uses ACL2 Core events. The compiler builds the executable and the reference runner runs the same program text before the compiler has been built.

## Files

| File | What it is |
|---|---|
| `forms.core` | The tool: program text of ACL2 definitions in the package `BOYMOO-CANONICALISER`, loaded after `canonicaliser/package.core` and `canonicaliser/canonicaliser.core`. Its first comment gives its entry and its data. |
| `entry.core` | The entry of the compiled tool, which reads its inputs from one framed string. |
| `forms.sh` | Runs the compiled tool, `build/forms/forms`, which `sh canonicaliser/build.sh forms` builds when it is missing or stale. |
| `test.sh` | Its tests, with the texts of `test/`, the cases of `test/cases.txt` and what each must write, in `test/expected/`. |

`sh checks/run.sh admission-texts` certifies byte-identical copies of `forms.core` and `entry.core`. Their certificates record the native package and definition dependencies. Fresh ACL2 includes those copies with proofs enabled and separately loads the assembled tool source.

## Running

```
sh forms/forms.sh [-p FILE]... OPERATION ARGUMENTS
```

Every file named on the command line is read after `spec/ground.txt`, in the order of the command line, and the package declarations of each are in force in the files after it, so that a bare symbol can be resolved and each symbol written with its package is checked to exist, as the canonicaliser checks it; a file named by `-p` is read for them only. So a file comes after the files that declare the packages of its symbols. Each file begins with no current package. Forms are numbered from 1 in each file, without its `in-package` statements, as a checker numbers them. Texts are written as canonical text; numbers are written in decimal, one to a line.

| Operation | What it writes |
|---|---|
| `count FILE...` | The number of forms of each `FILE`. |
| `range FIRST LAST FILE` | The forms of `FILE` numbered from `FIRST` to `LAST`. `LAST` may pass the last form; if `FIRST` is greater than `LAST`, nothing. |
| `find PATTERN FILE` | The numbers of the forms of `FILE` whose canonical text is that of some form of `PATTERN`: for example, whether and where an entry `(skip NAME)` stands in a file of proofs. |
| `reach [-r SYMBOL]... [-c FILE]... [-k FILE]... FILE...` | The definition and attachment events that the roots reach, in input order. Roots are each `SYMBOL` and each function called from a definition in a `-c` file. Definitions and primitive arities in a `-k` file are already available. The walk follows an attachment where one is in force and otherwise follows the calls of the definition. It includes `defund` definitions at top level and within `mutual-recursion`. It visits calls outside quoted constants and uses the actual arguments and body of a lambda application. The output preserves the native spelling of each event. |
| `repeats [-k FILE]... FILE...` | The proofs of the `FILE`s without each helper entry, a `define`, `lemma` or `choose` entry, whose head form is one that a `-k` file holds or that stands earlier, with the steps of its proofs and, for a `define`, the `measure` or `skip` entry that follows it for its first function, with that entry's steps. A checker reads the library's proofs before the proofs, so a helper entry that they hold need not be stated again. |
| `obligations [-k FILE]... FILE...` | The numbers of distinct theorem statements, recursive definitions and constraints with formulas (`spec/formats.md`, section 6). A form appearing in a `-k` file or at an earlier position has already been counted. |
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

On the reference runner, `forms.sh` writes `(BOYMOO-CANONICALISER::FORMS OPERATION FIRST LAST INPUTS)`. `INPUTS` gives each file's role (`PACKAGES`, `ROOTS`, `CALLERS`, `KNOWN` or `SUBJECT`) and its byte string. The `-r` arguments give the text `(roots SYMBOL ...)`. After installing its ground source, the runner reads `-p canonicaliser/package.core canonicaliser/canonicaliser.core forms/forms.core`. It returns a string, a list of numbers, or `(I N MESSAGE)` when form `N` of input `I` fails.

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

runs the compiled tool and checks that each case of `test/cases.txt` writes what `test/expected/` holds, which covers each operation; that a text which breaks a rule is rejected at the form that fails; that, for files of the repository, the forms from 1 to their count, by `range`, are the canonical text that the canonicaliser writes; and that the compiled tool and the tool on the reference runner write the same bytes, the same error reports and the same status on each case, on that text and on `spec/ground.txt`. It writes into `build/forms/test/`, or into `BOYMOO_SCRATCH/test/` if `BOYMOO_SCRATCH` is set. On 2026-12-03, `sh forms/test.sh` printed `all forms tests passed` for 14 cases and 16 compiled and reference comparisons.
