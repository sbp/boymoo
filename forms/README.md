# The forms tool

The forms tool reads ACL2 Core event documents and proof certificates,
whose forms can span multiple lines. It uses the canonicaliser's reader
and writes canonical forms, except that `repeats` writes a certificate
in package `ACL2`. Its own source is ACL2 Core. The compiler and the
reference runner execute the same source.

## Commands

Run from the repository root.

```sh
sh forms/forms.sh [-p FILE]... OPERATION ARGUMENTS
```

The tool reads `spec/ground.txt` before the other files. Package
declarations in each file are available to the files after it. Each
`-p FILE` supplies package context. A file begins with no current package.
Form numbers start at 1 in each file and omit `in-package` events. The
tool writes form numbers in decimal, one per line.

| Operation | Output |
| --- | --- |
| `count FILE...` | The number of forms of each file. |
| `range FIRST LAST FILE` | The forms of the file numbered from `FIRST` through `LAST`. |
| `find PATTERN FILE` | The numbers of the forms of the file whose canonical texts occur in the pattern file. A pattern containing `(skip)` finds every skip entry. |
| `reach [-r SYMBOL]... [-c FILE]... [-k FILE]... FILE...` | The definition and attachment events that the roots reach, in input order. Roots are the `-r` symbols and the functions called by the definitions of `-c` files. Definitions and primitive arities in `-k` files are already available. The walk follows an attachment where one is in force and otherwise follows calls in the definition. It visits the actual arguments and body of a lambda application and omits quoted constants. |
| `repeats [-k FILE]... FILE...` | A certificate with repeated local `define`, `lemma` and `choose` entries omitted. The tool compares the canonical declarations with those in the `-k` files and earlier in the certificate. A lemma's declaration consists of its name and literals. For each omitted recursive definition it removes the following `by` or `skip`, or removes the first selector from the following `c` while preserving any remaining selectors. The certificate begins with `(in-package "ACL2")`, and each symbol whose name, read alone in `ACL2`, gives that symbol is written by its name alone (`spec/formats.md`, section 2). |
| `obligations [-k FILE]... FILE...` | The numbers of distinct theorem statements, recursive definitions and constraints with formulas. A `verify-termination` event uses the definition group specified in the ground theory. A statement with canonical text present in a `-k` file or at an earlier position consumes no entry. |
| `skips [-k FILE]... FILE...` | One `(skip)` per statement selected by `obligations`, in the same order. |

A reader error gives the file, form number and reason on standard error
and exits with status 1. Invalid arguments give status 2. An executable
failure gives the status of the executable.

## Implementation

`forms.core` uses the reader of `canonicaliser/canonicaliser.core`. It
keeps the canonical text, definitions, calls and obligation status of
each form. Search trees index the texts and functions.

`sh canonicaliser/build.sh forms` assembles and compiles the tool as
`build/forms/forms`. The executable entry `FORMS-FRAMED` in `entry.core`
reads the operation, range bounds and each input's role and text as
length-prefixed fields. The roles are `GROUND`, `PACKAGES`, `ROOTS`,
`CALLERS`, `KNOWN` and `SUBJECT`. A reader error has the format
`!I N MESSAGE`, where `I` identifies the input and `N` the form.

`forms.sh` uses the compiled tool after building it if needed. With
`TOOLS_ON_RUNNER` it evaluates `BOYMOO-CANONICALISER::FORMS` on the
reference runner. `RUNNER` selects the runner, with
`build/runner/boymoo-run` as the default. `RUNNER_MEGABYTES` passes the
runner a memory limit in megabytes. The test suite sets `BOYMOO_SUITE`
and supplies the executables. `BOYMOO_SCRATCH` selects the directory for
intermediate files.

## Verification

```sh
sh forms/test.sh
```

On 2026-12-06 at 13:21 +0200, `sh forms/test.sh` passed all 16 output
cases and reported the expected rejection location on invalid text.
The ranges of six files matched their canonical text, and all 18
compiled and reference comparisons agreed.
The tests include removing repeated lemmas, keeping entries after repeated
nonrecursive helpers and preserving the unconsumed selectors of count
forms.

To check admission in a fresh ACL2 8.7 session with proofs enabled, run
from the repository root.

```sh
mkdir -p build/forms
cat canonicaliser/package.core canonicaliser/canonicaliser.core canonicaliser/entry.core \
    forms/forms.core forms/entry.core > build/forms/source.core
BOYMOO_SCRATCH=build/forms/admission python3 -B checks/admission.py --timeout 120 build/forms/source.core
```

On 2026-12-06 at 13:22 +0200, the admission check accepted the assembled
source with proofs enabled. With the paths in the command above, the
check records its result in `build/forms/admission/admission/results.tsv`.

`sh checks/run.sh admission-texts` includes the event fixtures under
`forms/test/`. The caller and known-definition fixtures use
`forms/test/library.txt` as native context. On 2026-12-05 at 11:08 +0200,
the focused admission check accepted six event fixtures with proofs
enabled and accepted `forms/test/upgrades.txt` on a recorded
proof-skipping retry.
