# The canonicaliser

The canonicaliser reads the formats of `spec/formats.md` and writes their **canonical text**. Each form ends with a line feed and uses one space per separator. Native event heads are unqualified and lower case. Symbols in arguments use their home package. Canonical text omits comments and `in-package` events and preserves native declaration settings. Texts that hold the same forms in the same order have the same canonical text.

The canonicaliser is written in ACL2 Core, as files of ACL2 Core text that are its source; it needs neither ACL2 nor Common Lisp to run. It runs compiled, by the many-pass compiler of `compiler/README.md`, as every component does; the reference runner runs it only where the compiler's own build needs it before any compiler exists, and as the reference that its tests compare the compiled canonicaliser with. Paths below are given from the root of the repository, from which every command is run.

## Files

| File | What it is |
|---|---|
| `canonicaliser.core` | The canonicaliser: program text of `defun` and `mutual-recursion` events in its declared package. Its first comment describes its entries and its data. |
| `entry.core` | The entry of the compiled canonicaliser, which reads its inputs from one framed string. |
| `package.core` | The `defpkg` declaration for its package, `BOYMOO-CANONICALISER`, which imports the symbols of `COMMON-LISP` and `ACL2` that its files and those of the forms tool use. |
| `build.sh` | Compiles the canonicaliser, or the forms tool (`forms/README.md`), into an executable. |
| `canonicalise.sh` | Runs the compiled canonicaliser, building it when it is missing or stale. |
| `test.sh` | Its tests. |
| `test/accept/`, `test/reject/` | Texts for the tests, below. |

`sh checks/run.sh admission-texts` certifies byte-identical copies of `canonicaliser.core` and `entry.core`. ACL2 records the package and definition dependencies in their certificates. Fresh ACL2 includes each book with proofs enabled and also loads the complete source in order.

## Running

```
sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
```

writes the canonical text of each `FILE` in order. The initial package world and the package declarations in the supplied files provide context for files that follow. The canonicaliser reads and checks each `-p` file to establish its packages and writes the subject files' canonical forms.

With `-w`, it selects the named kinds of forms. The `define` selector matches `defun`, `defund` and `mutual-recursion`. The `package` and `hidden-package` selectors match the two forms of `defpkg`. The canonical output preserves each selected event's head. A form can span lines, including in canonical text.

A text that breaks a rule of the format is rejected: the script writes the file, the number of the form that fails, counted from 1 without the `in-package` statements, and the reason, as in

```
canonicaliser/canonicalise.sh: statements.txt: form 2: whitespace before a closing parenthesis
```

to standard error, writes nothing to standard output, and exits with status 1. It exits with status 2 on a wrong command line, and with the executable's status if the executable stops.

**The exception.** `compiler/build.sh` and `compiler/bootstrap.sh`, which build the compiler and need the canonicaliser and the forms tool before any compiler exists, set `TOOLS_ON_RUNNER`. With it set, `canonicalise.sh` runs `canonicaliser.core` on the reference runner instead, and writes the same output. `RUNNER` then names the reference runner to use; without it the script builds `build/runner/boymoo-run` with `runner/Makefile`. `RUNNER_MEGABYTES`, if set, is the limit of memory in megabytes given to the runner (its `-m`), in place of the runner's default of 4,096: the canonicaliser holds a text as a list of characters while it reads it, about eight bytes of the runner's memory for each byte of text, so more than about 100 MB of text at once needs more. `CANONICALISER` may name a directory whose `package.core` and `canonicaliser.core` the runner runs in place of those of `canonicaliser/`, as `test.sh` does with the canonicaliser's own canonical text.

**Under the suite.** The suite of `suite/README.md` sets `BOYMOO_SUITE` and gives each job a directory of its own, `BOYMOO_SCRATCH`. With `BOYMOO_SUITE` set, `canonicalise.sh` builds neither the executable nor the runner, which the suite's jobs `tools.compiled` and `runner.build` build, and fails if the one it needs is missing; and `build.sh`, which the job `tools.compiled` runs only when one of its inputs has changed, builds the executable every time and fails, rather than bootstrap the compiler, if `build/compiler/compiler-2` is missing. With `BOYMOO_SCRATCH` set, `canonicalise.sh` keeps its temporary files there.

## What it checks

The canonicaliser checks the data syntax, layout and symbol rules of `spec/formats.md`, sections 1 and 2. It uses the initial world's packages and reads new declarations with `defpkg`. In an event document it rejects qualified literals of a hidden package. An ordinary declaration can open the package with the same imports. The reader also handles proof certificates and aids using their package context. `sh checks/run.sh admission` checks native ACL2 admission. `sh checks/texts.sh` compares the canonicalisation results.

## How it runs

`sh canonicaliser/build.sh canonicalise` writes `build/canonicaliser/canonicalise` when it is missing or older than a source or the compiler. The command uses `COMPILER`, if set, or `build/compiler/compiler-2` from `sh compiler/bootstrap.sh`. Its fallback is `build/bootstrap/core-to-native.MACHINE` from `sh bootstrap/run.sh`, where `MACHINE` is this machine's target. The suite uses `build/compiler/compiler-2` by default. The compiler installs the startup environment. Its input joins `package.core`, `canonicaliser.core` and `entry.core` in order, followed by the native entry and target settings from `compiler/target.sh`.

The executable reads its standard input as one string, a frame of fields, each its length in bytes as four bytes, the most significant first, and then its bytes (`compiler/frame.sh` writes them): the words named by `-w`, separated by single spaces; the number of the texts read for their package statements, in decimal; those texts, `spec/ground.txt` and the files named by `-p`; and the other files. It writes the canonical text, which never begins with `!`, or the line `!I N MESSAGE` when form `N` of text `I` fails, the texts numbered from 1 in that order, and `canonicalise.sh` writes the error report from it.

On the reference runner, `canonicalise.sh` writes the term

```
(BOYMOO-CANONICALISER::CANONICALISE (COMMON-LISP::QUOTE (G P1 ... Pk)) (COMMON-LISP::QUOTE (F1 ... Fn)))
```

`G`, the `Pi` and the `Fi` are the byte strings of `spec/ground.txt`, the files named by `-p` and the subject files. The `-w` option calls `CANONICALISE-WORDS` with the word strings as its first argument. The reference runner installs its ground source and reads `-p canonicaliser/package.core canonicaliser/canonicaliser.core`. The result is the canonical text as one string or a list `(I N MESSAGE)` identifying a failure.

`CANONICALISE-INPUT`, of one argument, is the entry for a runner that gives the rest of its input to its entry as one string: it canonicalises that one text, with no other texts, and its value is the canonical text or the list above, which is not a string.

The canonicaliser reads a text as the list of its characters, which the primitive `coerce` makes, and builds the canonical text as a list of characters, which `coerce` turns into a string at the end. It uses only primitives and its own definitions; its compiled entry also uses `char`, `length` and `subseq`, which the compiler computes itself by name.

## Speed

Measured on 2026-11-28 with `time -l sh canonicaliser/canonicalise.sh FILE` with output discarded, the executables already built, compiled and with `TOOLS_ON_RUNNER` set, on the files that `export/run.sh` writes for ACL2's library; each canonicalises to itself:

| File | Bytes | Compiled: real time, peak memory | On the runner: real time, peak memory |
|---|---:|---:|---:|
| `build/export/library.statements` | 3,075,010 | 0.27 s, 133 MB | 1.68 s, 150 MB |
| `build/export/library.program`, with `-p build/export/library.statements` | 45,875,415 | 3.3 s, 1,906 MB | 17.0 s, 1,828 MB |

## Testing

```
sh canonicaliser/test.sh [-s I/N]
```

checks each accepted fixture against its canonical text and each rejected
fixture against the expected form number. The fixtures exercise data syntax,
layout, package resolution and native event heads. The command checks fixed points for the
canonicaliser's source, the repository's canonical files and the inputs of
accepted and provisional checker cases. It compares compiled and reference
results on the reader fixtures and the startup source, including errors and
exit statuses. The output goes to `build/canonicaliser/test/` or to
`BOYMOO_SCRATCH/test/` if set. `-s I/N` limits each group to positions
`I`, `I + N`, `I + 2N` and so on. On 2026-12-03, `sh canonicaliser/test.sh`
passed 28 accepted files, 85 rejected files, 10 fixed-point files and
170 checker case inputs. The compiled and reference versions agreed on
all 114 comparison inputs.

On 2026-12-03, `python3 -B checks/admission.py FILE...` admitted all 24
native layout, macro, package-prelude and reach fixtures selected for the
focused check, with proofs enabled.

`checks/reader.py` is a second reader of the format, written apart from the canonicaliser in Python, for tests. `sh checks/texts.sh`, which `sh checks/run.sh` runs, gives every file of the repository in the format and every text of `test/` to both and checks that they write the same canonical text or reject the text at the same form.
