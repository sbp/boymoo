# Obligation dependencies

The formula tactic first uses simplification according to the Proof kind. If simplification has no proof, the tactic looks for a matching fact, handles an implication, or tries rewriting when enabled.

`l1-books-fact-names` splits the certificate into its forms with `text-split-forms` of `prover/basics.lisp`, reads the `fact` steps among them, and orders the names by the ACL2 text of their data. Arithmetic helpers are emitted in library order. The helper calculation includes dependencies cited by those helpers.
