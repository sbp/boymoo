# Proof text for books

`h3-books-proof-dependencies-visit` splits proof text into its steps with
`text-split-forms` of `prover/basics.lisp`, which splits only at a line
feed outside every string, part between bars, character and list. Each
step keeps the line feed that ends it. Dependency scanning retains the order of
first citation. When assembling a book's proof text, an auxiliary entry
appears before its first use.
