# Proofs and proof steps

The signatures are in `prover/sig/proof.md`.

## A Step is a value

A Step holds its premises and conclusion. Two Steps with the same rule,
operands and clause are the same value. The deduction serializer visits
each distinct Step once and refers to it by its distance from a later
deduction. It tracks the contractions performed by the checker so a
later rewrite can select the right literal. The sharing pass in
`prover/lemmas.lisp` can put a proof needed by several obligations in
one lemma.

Nothing in a Step says which Proof it was made in. A rule reads the facts and the primitives of the Proof it is given, and the caller keeps Steps and Proof together.

## The ground theory

`proof-proof-init` returns `*proof-ground*` from `prover/proof.lisp`.
The constant records the primitives, definitions and clauses of
`spec/ground.txt` in the prover's representation. The order of its
clauses supplies the ground citations used by the deduction serializer.

The driver supplies the ground packages when reading statement and aid inputs.

## The rules and the checker

The word and data of a Step name an inference and the operands needed
to build its deduction. The driver assembles the deductions into
certificate entries in the format of `spec/formats.md`, section 6. The
checker judges that certificate.
