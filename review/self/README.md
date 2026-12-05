# Termination proofs for the checker

Run from the repository root with Python 3.8 or later and Node on `PATH`. The command
uses `build/compiler/prover`, `build/compiler/checker`,
`build/runner/boymoo-run` and `build/export/library.statements`. The export
command is `sh export/run.sh -l`. An argument can supply a different
startup statement export.

```sh
sh review/self/run.sh
```

The statements come from `checker/src/` in checker build order. The
projection preserves the definitions and their ruler declarations.
ACL2's proof hints serve source admission in ACL2. The Boymoo statements
omit those hints and ACL2-local events. Declared measures go to the
prover as aids. The review selects the startup definitions needed to
close the bodies and measures over the functions of `spec/ground.txt`.

The compiled prover sees the startup dependencies and the checker in one
document. Its local proof entries remain available across the boundary
between those documents. The review splits the certificate at the same
boundary and discharges the remaining obligations with the derivations in
this directory. They use the same deduction rules as the compiled
prover. The source-specific derivations establish the following facts.

- A scan advances within a byte span, or the comment it reads returns a
  position at or beyond the first byte of that comment.
- The integer counters, decimal places and index sizes decrease under
  the ruling conditions of their recursive calls.
- A walk of term syntax decreases a multiple of `acl2-count` when it
  descends to a subterm. Its phase decreases when the syntax stays fixed.
- The certificate and selector readers return suffixes of their inputs.
  A certificate scan with an empty accumulator consumes an element
  whenever it succeeds.
- The proof-entry loop decreases the ordinal whose leading coefficient
  depends on the bytes remaining. The finite part tracks admission of a
  local definition and processing of the entry.

A derivation under a ruler test keeps the complement of that test as a
side literal. A cut discharges a side literal when another deduction
establishes its complement. The final clause for a recursive call
contains only literals from its termination obligation.

The files go to `build/self/`, or to the directory named by
`BOYMOO_SCRATCH`. Check `library.proofs` against `library.statements` and
`checker.proofs` against `checker.statements`. The startup audit supplies
`spec/ground.txt` as the ground document and admits the selected ACL2
startup definitions in the library. The compiled checker, the checker
source on the reference runner and the JavaScript checker must each
give `accepted`. Their verdict files are in the output directory.

On 2026-12-05 from 11:27:26 to 11:28:29 at UTC+02:00,
`sh review/self/run.sh` produced the certificate for 479 checker
statements and 24 startup definitions. The
compiled prover supplied the proofs of eight recursive startup entries
and 106 recursive checker entries. The source-specific derivations
proved the remaining 24 recursive checker entries. All three execution
paths gave `accepted`.
