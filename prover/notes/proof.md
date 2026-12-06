# Proofs and proof steps

The signatures are in `prover/sig/proof.md`.

## A Step is a value

A Step holds its premises and conclusion. Two Steps with the same rule,
operands and clause are the same value. The deduction serializer visits
each distinct Step once, the subject of a rewrite before its equation,
and refers to it by its distance from a later deduction. It records the
conclusion that the checker computes for each deduction it writes, and
cuts and rewrites name their literals by position in that conclusion, so
a weakening that only reorders, repeats or drops `'NIL` literals is not
written. A rewrite with the symmetric equality of
`proof-proof-symmetric` is written with rule 9 and the equality itself,
and a rewrite with an instantiation that the rewrite's own match makes
cites the uninstantiated equation. A cut whose premise is an
instantiation cites the instantiated Step instead, with rule 4 or rule
10, when the cut's own match gives a conclusion with the same literals,
and so does a cut that is a rewrite's equation when the rewrite's match
binds the variables that the cut's match leaves. The serializer decides
both with a model of the checker's match, cut and rewrite; otherwise,
as when the instantiation binds a variable that no match can, the
instantiation stays. A term operand, or any argument of it at any
depth, that stands in the rewritten subject, in a premise, in one of the
last eight conclusions or in the goal is written as a term reference
when that has fewer tokens. The goal of a lemma is its written literals,
and the goal of a theorem is the clause of its formula, the one literal
that its proof concludes when the checker accepts it; the serializer does
not know the goals of other obligations. The sharing pass in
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
