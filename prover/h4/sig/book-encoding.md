# Book proof serialization

The Step and datum forms are those of the shared proof books.

| Call | Result |
|---|---|
| `(h4-book-encoding-book-entry kind name arguments proofs)` | The total deduction count and the text of the tactic block from `proof-proof-entry`. The header contains the kind, name and arguments. A kind outside ASCII or a failure to write a datum gives a failure. |
