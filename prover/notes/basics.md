# Text, sequences and tables

The signatures are in `prover/sig/basics.md`.

A table keeps the order in which its keys were first put. `table-put` on a key that is there changes the value in its place, and `table-update` is `table-put` of each entry in turn, so the keys that the second table brings come after those of the first.

`seq-sorted` is a sort by insertion, and members that `value-less` does not order keep the order they came in. `proof-proof-init` sorts the primitives of the ground theory with it.

`text-split-forms` splits a text of forms, such as a proof that a set wrote, into its forms. A form's text may hold a line feed, a return or any other byte in a string, a part between bars or a character (`spec/formats.md`, section 2), so a form ends only at a line feed that stands outside them and outside every list. The pass follows `forms-count` of `prover/driver/forms.lisp`: `text-form-step` gives the mode after each character and `text-form-depth` the number of lists open. `text-first-form` and `text-form-end-index` give the first form of a text and where it ends. A set that splits the text of a proof does so with these functions; the lists of forms that the driver gives (`prover/OPEN.md`) need no splitting.

`text-quoted` is there for the messages of failures: `prover/proof.lisp` and `prover/library.lisp` write the texts in their messages with it. The failures of `seq-index` and `table-delete` have an empty message. `prover/FAILURES.md` says which kinds of failure a caller may still tell apart.

The failures of this book are of the kinds `"value"`, from `text-split`, `text-split-max`, `seq-range` and `seq-index`, and `"key"`, from `table-delete`. No recursion in it can run out of its counter: `text-split-max` counts down from the length of the text, and `decimal-text` from 9 for each digit.
