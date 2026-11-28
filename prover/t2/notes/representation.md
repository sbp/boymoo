# Proof text and substitutions

Where T2 renames the private names of a proof, `t2-api-names-rename` splits
its text into forms with `text-split-forms` of `prover/basics.lisp`, so a
line feed or a return inside a string, a part between bars or a character
stays inside its form.

Negative indices in structural proof rules count arguments from the
right. The substitution map keeps pairs in first-insertion order and
uses the last binding supplied for each variable.
