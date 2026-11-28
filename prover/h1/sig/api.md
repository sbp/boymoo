# Single-statement proof interface

`(h1-api-prove statement earlier library aids)` takes one statement
and three lists of forms, each of which can be `nil` for an empty list.
`earlier` provides the statement prefix, `library` supplies the library
declarations, and `aids` supplies measure hints.

The proof result is `(lemmas entry)`. `lemmas` lists auxiliary entry
texts in dependency order. `entry` is the text of the statement's proof
entry. Each text includes its trailing newline. An unsuccessful attempt
returns `nil`.

`*h1-api-prefix*` is the string `"H1"`.
