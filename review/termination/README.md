# Termination obligations and ACL2 conjectures

The comparison supplies the measures stored in ACL2's world to the
checker and compares the resulting clauses with ACL2's termination
theorem clauses. It covers recursive definitions in the ground theory,
the initial library and the books listed in `export/books.txt`. The
input syntax and obligations are specified in sections 6 and 7 of
`spec/logic.md`.

Run the commands from the repository root after exporting the library and
books with `sh export/run.sh`.

```sh
sh review/termination/run.sh --library
sh review/termination/run.sh --books build/choice std/strings/pretty
sh review/termination/run.sh
```

The first command checks the ground theory, library and comparison
fixtures. The second checks two exported books. The third checks those
first three inputs and every book in the manifest. The output includes
each definition's classification, a summary and the ACL2 measures.
`TERMINATION_JOBS` selects the number of book sessions to run at once
and defaults to one.

The library files are `build/termination/library.txt`,
`build/termination/library.measures` and `build/termination/library.log`.
The measures file is also the prover's aid for startup obligations.
The book reports and `summary.txt` go in `build/termination/`, or in
the repository directory named by `BOYMOO_SCRATCH`. The fixture book
is certified in the build tree so the exporter reads it as a
repository book. The suite runs the library comparison and separate
book slices.

## Preparing and comparing goals

`one.sh` loads the checker sources in the order printed by
`sh checker/build.sh --sources`. ACL2 admits those sources before
including a target book. The comparison captures the ACL2 world
immediately after the book's certified events. The checker reads the
exported statements in its world after the initial library.
`obligations.lisp` uses the
checker's reader and fixed-statement admission for each event. When a
recursive definition is pending, it calls `prepare-measure-goals` with
the measures in clique order, just as a `by` entry does. The comparison
skips the pending certificate before advancing to the next statement.
The ground theory installs its definitions directly, so the comparison
uses the completed ground world for their measures.

`compare.lsp` obtains the independent conjectures from ACL2's
`termination-theorem-clauses`. The comparison preserves the home
package and name of symbols across the two representations.
It reports exact agreement first. The normal form folds primitive
constants, removes guard holders, simplifies signed tests and
identifies repeated clauses. It places ordinality clauses first and
preserves the relative order of the other clauses. The comparison also
checks ACL2's termination machine before its duplicate-clause removal
when that removal changes the order.

The report distinguishes unknown measures and quoted `loop$`
recursion. For a different well-founded relation it compares the call
clauses after translating the relation in their conclusion. It lists
uncovered functions, identifying subversive recursions whose equations
form part of a constraint. The comparison fails on unexplained missing
definitions, measure preparation failures and clause disagreements.
`cases.txt` records the expected outcomes of the comparison fixtures,
including a measure whose function is unavailable at admission.

`forms.py` compares the exported prover aids with ACL2's stored
measures and hashes the canonical definition forms. The summary gives
counts both per book and across distinct definitions.

## Verification

On 2026-12-05 from 12:08:17 to 12:30:17 at UTC+02:00,
`TERMINATION_JOBS=1 sh review/termination/run.sh` matched all eight
fixture classifications. All 14 ground definitions and 448 library
definitions agreed. Two library definitions had unknown measures and
one had a different relation with agreeing call clauses.

The 460 books contained 1,164 distinct recursive definitions. Of those,
1,158 agreed with ACL2. Three had an unknown measure, and three had a
different well-founded relation with agreeing call clauses. The prover
aids matched ACL2's stored measures for every book.
