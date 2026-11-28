# Proof text and forms

The entry functions take lists of forms, each a string in canonical text
followed by a line feed, as the driver gives them (`prover/OPEN.md`).
`h4-api-as-bytes` adds the final line feed to a form that lacks it.

`h4-api-encoding-ascii-text` checks the character range of proof text.
`h4-api-encoding-rename` scans the source for substitutable written names.
The encoding book uses proof steps and their dependencies to write a
canonical entry.
