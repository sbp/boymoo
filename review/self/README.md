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

The derivations are written in the format of `spec/formats.md`,
section 6. A cut or a rewrite names the literal it acts on by its
position (rules 4, 5, 9 and 10), so a weakening (rule 3) appears only
where it adds a literal. A rewrite with the reverse of an equality is a
right-to-left rewrite (rule 9) with the equality itself. When cuts or a
rewrite match an instance of a fact, directly or through a cut, the
instance binds only the variables that their own matches cannot bind,
and the fact is cited uninstantiated when the matches bind them all. An
operand subterm that occurs in the goal or in an earlier outer
conclusion is written as a term reference when that is shorter, and a
deduction equal to an earlier one is written once. Both proofs
documents, `library.proofs` and `checker.proofs`, begin with
`(in-package "ACL2")` and write a symbol by its name alone when reading
that name in package `ACL2` gives the symbol.

The files go to `build/self/`, or to the directory named by
`BOYMOO_SCRATCH`. Check `library.proofs` against `library.statements` and
`checker.proofs` against `checker.statements`. The startup audit supplies
`spec/ground.txt` as the ground document and admits the selected ACL2
startup definitions in the library. The compiled checker, the checker
source on the reference runner and the JavaScript checker must each
give `accepted`. Their verdict files are in the output directory.

On 2026-12-06 from 15:38:28 to 15:39:26 at UTC+02:00,
`sh review/self/run.sh` produced the certificate for 482 checker
statements and 24 startup definitions. The
compiled prover supplied the proofs of eight recursive startup entries
and 108 recursive checker entries. The source-specific derivations
proved the remaining 24 recursive checker entries. All three execution
paths gave `accepted`. `wc -c build/self/library.proofs
build/self/checker.proofs` gave 82,082 and 329,099 bytes. Five runs of
`time -p sh compiler/check.sh --startup-audit build/self/library.statements
build/self/checker.statements build/self/checker.proofs
build/self/library.proofs` at 15:43 each printed `accepted` with 0.05
seconds of user time and 0.01 of system time.
