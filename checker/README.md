# Checker

The checker admits ACL2 Core statements and verifies their proof certificates.
The input documents and certificates follow the interchange formats in
[spec/formats.md](../spec/formats.md). The soundness argument for each verdict
is in [spec/logic.md](../spec/logic.md).

## Sources

The files in `checker/src` form one program. The command
`sh checker/build.sh --sources` prints them in dependency order.

| Source | Purpose |
| --- | --- |
| `package.core` | Declares the checker's ACL2 package. |
| `text.core` | Reads bytes and recognizes the lexical grammar. |
| `reader.core` | Reads forms, data, symbols and proof control words. |
| `terms.core` | Represents terms, clauses and substitutions. |
| `admission.core` | Checks statements and computes their proof obligations. |
| `rules.core` | Computes the conclusion of each deduction rule. |
| `proofs.core` | Resolves proof operands, checks deductions and tests the final clause against the goal. |
| `check.core` | Checks the library and statements in order and tracks verdict counts. |
| `entry.core` | Reads the input frame and returns the verdict line. |

A positive integer in a deduction or premise position, or at the head of
a term reference, names an earlier outer deduction of the current proof,
counting back from 1
([spec/formats.md](../spec/formats.md#6-the-proofs)). `proofs.core`
keeps the conclusions of the earlier outer deductions in a skew-binary
random-access list (Okasaki, *Purely Functional Data Structures*, 1998,
section 9.3.1). Adding a conclusion takes constant time, and finding the
conclusion at a position takes time logarithmic in the number of
conclusions. The JavaScript checker keeps them in an array.

## Build and run

Run these commands from the repository root.

```sh
sh compiler/build-checker.sh
sh compiler/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
```

The build writes `build/compiler/checker`. Set `COMPILER` to select a
compiled compiler, or use the compiler built by `sh compiler/bootstrap.sh`
or `sh bootstrap/run.sh`. To choose the output path, give it to
`sh checker/build.sh EXECUTABLE`. The command `sh checker/build.sh --program`
prints the ACL2 Core input for the compiler, including its entry and target
settings.

Each input is a file. The optional library proofs default to an empty field.
`BOYMOO_GROUND` selects the ground theory and defaults to `spec/ground.txt`.
The executable receives the ground theory and four input fields in the frame
described in [spec/formats.md](../spec/formats.md#6-the-proofs). The
option `--startup-audit` adds the mode field for checking ACL2's exported
initial library. The executable writes one verdict line.

The reference runner can execute the same Core program. Build it with
`make -s -j 1 -f runner/Makefile` and pass a framed input file to
`sh checker/reference.sh FRAME`. Set `RUNNER` to select the executable
and `RUNNER_MEGABYTES` to choose its memory limit.

## Checks

```sh
sh checker/test-cases.sh
sh checker/test-self.sh
sh checker/test-books.sh [-r] BOOK...
python3 -B checks/admission.py --scope checker
```

The case test checks the [example](../spec/example/) and both sets of
[cases](cases/) against their expected verdicts on the compiled checker,
the checker on the reference runner and the independent
[JavaScript checker](../checker-js/). Give directory names to select cases.

The self and book tests need the startup export and the forms tool. Run
`sh export/run.sh -l` and `sh canonicaliser/build.sh forms` to build them.
The self test checks that every function called by the checker is available
and compares the expected provisional verdict on the checker's own
statements. The book test reads the named statement exports in
`build/export/books`, compares the skip certificates from Python, JavaScript
and the forms tool, and checks the resulting verdicts. Add `-r` to include
the reference runner in the book test.

The admission command uses fresh ACL2 8.7 sessions to check each source
with its native prerequisites and the complete compiler input. The
[commit suite](../suite/README.md) runs these checks in jobs.

On 2026-12-06, `sh checker/test-cases.sh` gave the expected verdicts for
all 875 cases on all three paths. From 16:17 to 17:07 at UTC+02:00 that
day, the commit suite (`sh test.sh`) passed its runs of
`sh checker/test-books.sh` on the 460 books of `export/books.txt`, and
with `-r` on the 30 books of `checker/runner-books.txt`. In the same run,
`python3 -B checks/admission.py --scope checker` admitted all nine source
files and the complete compiler input with proofs enabled.
