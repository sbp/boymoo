# Quoted constants and IR operands

Run `sh vm/proofs/constants/check.sh` from the repository root.
On 2026-12-15 the Boymoo checker accepted this book with its startup
audit. The script prints canonical source and certificate sizes including
dependencies, with startup certificates counted separately. It uses
the compiled tools in `vm/DETAILS.md`. The [setup](setup.sh)
translates the compiler's Light source, removes the program-mode
annotation from the selected equations and supplies the definitions of
the startup functions they use. The proofs include termination of the
compiler functions. No target machine runs during this check.

## Result

[KCX-CORRECT](lexical.statements) concerns the two values returned by
`KC-CONSTANT X P`. If they are index `I` and pool `Q`, reading
`-1-I` with `KLR-READ` in `KCV-STORE Q D` yields
`KCV-VALUE X NIL D`. This interpretation of a quoted datum depends
only on the token tree `X` and a symbol interpretation `D`. It has no
indices and never consults a compiler table.
`KCX-QUOTED` specializes the result to the initial pool, leaving only
an input spelling hypothesis. `KCV-OPERAND` proves that the operand is negative.
`KCV-STABLE` proves an unchanged read at every earlier index.

* [The hexadecimal proof](hex.statements) checks the string and symbol
  fields. `KXH-HEX` recovers the source string after `KC-DECODE` and
  `KXH-CLEAN` proves that every field is nonempty and contains no space
  or line feed. [The digit proof](digits.statements) covers the alphabet
  in the compiler and reconstructs a byte from the quotient and remainder
  of division by 16. A lone dash decodes to the empty string.
* [The field decoder](decode.statements) recovers the tag from the
  serialized key, selects the format and reads the remaining fields.
  `KCX-RESTORE` uses the serialization book to recover a row with at
  least two fields satisfying the selected format. `KCX-OPEN` computes
  its leaf or link. It uses `KSD-PARSE` on decimal integers,
  `CODE-CHAR` on character codes, and `KXH-DECODE` on byte strings.
  For a symbol, `KCX-SYMBOL` interprets a decoded package and name.
  A list `D` maps the pair to its value. With `D = T` the name is
  interned at the package witness. This denotes the Core symbol in
  the document's ACL2 world for an accessible home package.
* [The directory](tree.statements) maps serialized strings to indices.
  It is built with `KC-PUT` from the row history in the compiler's
  actual three-field pool. The literal keys `nil` and `t` stay out of
  the tree. `KCV-TREE-SOUND` proves that a `KC-GET` hit yields the
  value of that row in the decoded pool. It uses full string comparison
  in hash buckets, allowing collisions.
* [The pool invariant](record.statements) `KCV-GOOD P D` requires the
  count and directory to agree with the history, every key to be a
  string without a line feed, links to point strictly
  backward, and slots zero and one to hold NIL and T. `KCV-START`
  proves it for the initial pool. `KCV-RECORD` covers insertion and
  reuse. [The extension relation](effect.statements) expresses shared
  prefixes as suffixes of reverse histories. It preserves all earlier
  values even when a subexpression reuses an existing index.
* [Two consecutive results](join.statements) may be combined with a
  link. [Rationals](number.statements) and [complex numbers](literal.statements)
  visit the components in field order. [Pairs](datum.statements) visit
  the cdr first, then the car, and reverse those indices in the link.
  An explicit dot consumes the single remaining tail datum.
  `KCV-CONSTANT` proves the invariant, index range, stored value and
  extension relation together.
* [The operand map](store.statements) pairs each negative operand with
  the value obtained from the prefix preceding its row. The proof uses
  the actual `KLR-READ` equation of the instruction book, including its
  special case for operand `-1`.

## Interface conditions

The hypotheses of `KCX-CORRECT` are `KCV-GOOD P D` and
`KCX-LEXICAL X NIL`. The latter traverses the quoted datum without
reading a pool. An integer span must be a nonempty string without a
space or line feed. A character literal must have a character at
position two. String and symbol tokens must be strings. NIL and T
use their fixed indices.

[KCX-READS](rows.statements) derives the three properties of each
typed row sent to `KC-RECORD`. Its serialized string is nonreserved,
it fits on one line and it decodes as the intended leaf or link.
[The leaf theorems](leaves.statements) cover all four kinds of
single records. `KCX-LINKS` uses earlier valid results to prove the
two indices are integers and to recover their exact field order.
`KCX-VALID` puts these results together by induction, proving the
internal interface `KCV-VALID X P NIL D D` that also gives access to
the operand and stability theorems. `KCX-CONSTANT` proves
`KCV-EFFECT` from the same input hypotheses as `KCX-CORRECT`.

The token conditions are sufficient to preserve values and fields.
They allow, for instance, noncanonical integer spellings. The
automatic source checks in `vm/proofs/reader` include lexical checks
on reachable quoted data. These leave separate obligations about Core
spelling and module well-formedness. These theorems do not claim that a native runtime loads
the pool or represents its values correctly.

## Loading with the lowering proof

The following combined book was accepted on 2026-12-15. Run it from
the repository root. Additional arguments name statement and proof
pairs without their extensions.

```sh
p=vm/proofs
sh "$p/constants/context.sh" "$p/lower/a-pack" "$p/lower/b-address" \
   "$p/lower/c-syntax" "$p/lower/d-macro"
```

[The script](context.sh) first loads the selected startup definitions
and the compiled prover's startup certificates. The [constant book](assemble.sh)
supplies the compiler directory and pool equations, the serializer,
`KS-FIND` and `KLR-READ`. The IR dependencies then supply `KSC-RUN`.
They use the checked `KC-CONSTANT` instead of its choice declaration,
the startup `ASSOC-EQUAL` for `KX-ASSOC` and one copy of each common
definition and proof. Next come the IR books through `KLG-CORRECT`
and any extra proof pairs. The resulting book and its certificate are
`context.statements`, `context.structured` and `context.proofs` under
`build/vm/constants/context`. The startup files there use the
stem `kernel`. A successful joint check establishes that the events
can be used together. It does not derive a theorem about a whole
program from them.
