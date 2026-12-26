# Reading a Kestrel module back

Run from the repository root with the compiled Boymoo tools.

```
sh vm/proofs/serialization/check.sh
```

On 2026-12-24 this command printed `check: accepted`. The two
source files assembled by the script measured 173,109 canonical bytes
including dependencies. The certificate measured 159,270 bytes and
the startup audit certificate 22,655 bytes. The command prints both
size reports. It projects the actual compiler equations with the Light
reader and removes the program-mode annotation. The proof includes
termination of the projected recursive definitions.

## What the decoder returns

`KSI-READ-IMAGE` takes just the emitted string. It splits the image at
line feeds, decodes the header and uses the constant and package counts
to separate the three sections. Each section is returned in the order
of the compiler's accumulator, with the last printed row first.
For a pool `pool`, package list `packages`, function count `count` and
function rows `code`, let `imports` and `p` be the two results of
`(kc-package-rows packages pool nil)`. The first is the package rows.
The second is the pool after insertion of the import lists.

The theorem `KSI-IMAGE` in `image.statements` proves the equation

```lisp
(equal (ksi-read-image (kc-image pool packages count code))
       (list (list "kestrel" 1 (car p) (len imports) count)
             (caddr p) imports code))
```

under `(ksi-ready p imports count code)`. Its hypotheses are as follows.

* The pool count equals the length of the key list.
* The function count is an integer.
* The keys form a proper list of strings with no line feeds.
* The package and code sections are proper lists of typed rows. Each
  package row starts with two strings. Each instruction or function
  header starts with one string. All remaining fields are integers.
  String fields are nonempty and contain neither spaces nor line feeds.

`KSI-NO-IMPORTS` specializes the result to an empty package list and
the original pool. The result preserves all field values. It leaves
semantic checks such as the number of functions, the validity of jump
targets and the meaning of the import lists to separate arguments.
No behavior is required of the reader on malformed text.

## Proof structure

* `rows` proves that `KC-FIELDS` and `KC-ROWS` preserve token and
  line boundaries, including for nested fields and arbitrary suffixes.
  `strings` proves that `KC-COPY` reconstructs each original string.
* `measures`, `division`, `digits`, `places-results` and `decimal`
  justify decimal printing. For a natural number `n` and positive
  place value `p`, `KC-PLACES` returns a remainder `r` below `p` and
  digits `ds` in increasing place order. `KSD-PLACES` proves
  `n = r + p * value(ds)`. At each step the old remainder is below
  ten times the current place, so the next quotient is a single
  digit. `KSD-INTEGER` proves that `KSD-PARSE` recovers every integer
  from `(kc-decimal n nil)`, including negative numbers and zero.
  The `spelling` book proves `KSP-CANONICAL`. A minus sign occurs
  exactly for negative numbers. The only possible leading zero is
  the sole digit of the integer zero.
* `tokens` recovers typed rows. The format is a list with one element
  per initial string field. For example, `'(t)` decodes a tag and
  integer operands. `KSI-KEY` decodes a nonempty typed list printed
  as a key by `KC-FIELDS` and `COERCE`. `KSI-TAG` reads the first
  field independently. `KSI-USER` shows that two or more fields
  cannot produce either reserved key `"nil"` or `"t"`.
* `lines` keeps a preprinted key intact, including its spaces.
  `KSI-CUT` recovers the first section from its length and leaves
  the remaining lines untouched. `module` proves the header and
  section round trip. `image` applies it to `KC-IMAGE`.

## Combining the proofs

The constant directory's `setup.sh` produces the base statements and
proofs, the compiler equations and the startup audit files. Run
`sh vm/proofs/serialization/tokens.sh DIR` with that same build
directory. Append its `tokens.statements` and `tokens.structured` to
the corresponding base files for the key decoder through `KSI-USER`.
The module proof continues in `check.sh`. Its statement order puts
`KC-PACKAGE-ROWS` and `KC-IMAGE` after the module lemmas.
