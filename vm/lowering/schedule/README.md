# Which function occupies a slot?

Kestrel numbers functions in order of first request. The compiler
processes a batch of names in that order while gathering another batch.
The [statements](schedule.statements) and [proofs](schedule.structured)
connect the numbers assigned by the compiler's directory to the
order in which the compiler takes names from the batches.

## One invariant

Write X for the remaining names in the current batch, first to last,
and P for the names already processed, last to first. U is the
directory. Its three fields are the number of names, the lookup tree
and a list of newly requested names, last to first. Call this list Y.
The chronology, newest first, is

```
Y followed by reverse(X) followed by P
```

KXS-REV is the startup definition of REVAPPEND. KXS-REV X P gives
the last two parts of the chronology. KX-ROWS places Y before them.
KXS-PLAN X U P asserts that the names in this chronology are distinct,
that its length is the number recorded in U, and that looking up any
name in the tree gives its index in the chronology counted from the
right, starting at zero. A missing name gives NIL.

KXS-ALL expresses the last two conditions together. The choice
function KXS-BAD selects a key where one of them fails, if any
such key exists. KXS-ALL checks that key. KXS-EVERY proves that
this suffices to check any key. In particular the key used in the
next request need not have appeared before.

## Steps of the compiler

* **KXS-ENTRY** establishes the invariant for the singleton batch
  containing the entry, whose index in the tree is zero.
* **KXS-REQUEST** keeps X and P fixed and replaces U by the second
  result of KC-ID. The proof uses KX-ID-CORRECT from the directory
  book. A repeated request leaves the chronology alone. A first
  request places the name at the front of Y, preserving uniqueness.
* **KXS-SLOT** says that for a batch beginning with J the lookup of
  J in U is exactly the length of P. The proof finds the suffix
  beginning with J and uses uniqueness to exclude any other match.
* **KXS-NEXT** moves the first name of X onto P. The chronology
  stays unchanged. **KXS-EMIT** verifies the corresponding order of
  rows. Reading the updated accumulator backwards gives the previous
  rows in order and then the function header and its instructions.
* **KXS-BATCH** handles the end of X. The compiler takes REVERSE of
  Y as the next X and clears Y in the directory. KXS-REVERSE uses
  the startup definition. The theorem requires Y to be a nonstring,
  as it is when Y is a list. Reversing twice in the chronology
  restores the order of Y. The directory lookup tree is unchanged.
* **KXS-DONE** specializes the invariant to empty X and Y. The
  recorded count equals the length of P, and the lookup of any key
  in the directory agrees with its slot in P.

## Contact with the executable

The [comparison](compare.py) checks the Core bodies of REVAPPEND
and REVERSE, with those names changed to KXS-REV and KXS-REVERSE
in the proof. It also checks the initial directory and batch of
KC-MAIN, the queue binding, the current batch test and choice of
name, the recursive call with its updated accumulator, the batch
transition and the final invocation of KC-IMAGE in KC-FUNCTIONS.
The comparison uses a Python reader. The compiler uses its own
reader written in ACL2 Light.

The checked results apply to the individual steps. The context
proof in `vm/lowering/context` uses them to show preservation
of KXS-PLAN during bounded compilation of expressions. A proof for
the whole compiler still needs to show that each traversal emits
the corresponding body, that it terminates and that writing the
accumulated rows and loading the module preserve this order.

## Reproduction

Run these commands from the repository root with the translator
and both VMs built. On 2026-12-24 the Core comparisons passed and
the native checker and all three guest checkers accepted the certificate.

```sh
sh vm/lowering/schedule/check.sh
sh vm/test-checker.sh --fast --schedule-proofs
```

The statements and structured proof occupy 14,740 canonical bytes.
Including the directory book and its dependencies gives 53,659
source bytes and a 55,053-byte certificate. Each guest reported
35,065,363 instructions and a peak of 8,389,408 bytes.
