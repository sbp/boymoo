# Determinacy and observation of an IR module

Run the following command at the repository root.

```sh
sh vm/proofs/outcomes/check.sh
```

On 2026-12-15 the compiled checker accepted the combined book. It
measured 1,953,296 canonical bytes for statements and structured proofs
and 2,147,157 for the certificate including startup. The generated
files are in `build/vm/outcomes/verified`. The script takes
additional book stems and an alternative directory in `KJO_CONTEXT`.

## Reading the theorem

In [p-direct.statements](p-direct.statements), `KJO-DIRECT` says

```lisp
(implies
 (and (kut-given n d s w p nil)
      (consp (kjo-source h x w p v)))
 (equal (kjo-ir (kc-main s) x v (kqa-packages w v))
        (kjo-source h x w p v)))
```

S is the Core text and W is its document witness. P is a list of
reachable names in reverse discovery order. N and D bound compilation.
The input predicate `KUT-GIVEN` checks P against the schedule,
requires successful compilation and includes source checks. Its last
argument is the empty primitive table. V interprets symbols. With V
equal to T, `KCX-SYMBOL` uses `PKG-WITNESS` and
`INTERN-IN-PACKAGE-OF-SYMBOL` in the ACL2 world, assuming accessible
home packages. A list V supplies an explicit symbol mapping. X is
the input, normally a string, and H bounds the depth of direct
evaluation.

The [source observation](n-actual.statements) uses direct primitive
operations, the package records of W and source definitions resolved
under P. `KJO-GENERAL` allows any common package records on both sides.
`KJO-IR` takes only module bytes, input, symbol interpretation and
package records. Its definition does not inspect the compiler, source
text, list of names, evaluation order or depth of source evaluation.

The [status](l-behavior.statements) distinguishes three cases.

| Result | Meaning |
| --- | --- |
| `(cons t bytes)` | Deliver the returned string, including the empty string. |
| `(cons nil nil)` | Refuse, with no output. This includes a nonstring return. |
| `nil` | No observation established. |

The implication concerns the first two source cases only. Each finite
evaluation can use its own H. The result holds for arbitrary argument
values under the stated checks, so it specializes to every byte string.

## Why the order disappears

A key pairs a numeric function index with an argument vector.
A finite derivation gives the order in which to compute the required
user answers. The body machine `KHC-EXEC` runs each body
in a fresh register bank, reading arguments and constants and executing
the decoded rows. Earlier returns supply the answers needed by calls
and tail transfers. The refusal machine `KHF-TRACE` follows
the first unanswered call recursively. No user answer is part of the
order. Repeated keys are allowed.

* `KJO-LOADED` proves that every decoded opcode is nonnumeric and
  functions are indexed by numbers. It uses the row decoder directly.
* `KJO-SCAN` compares a successful scan with a scan under a different
  table. The tables agree on common keys. When the second table
  extends the first, the result stays the same. If it can lack user
  answers, any departure from the first result must be a refusal
  at an identified call answered in the first table.
* `KJO-BUILT` proves that every stored user answer still agrees with
  executing its body in the completed table. `KJO-COMPARE` uses that
  fact to compare any such table with successive prefixes of another
  successful construction. Consequently `KJO-DETERMINATE` equates the
  results of any two successful orders, even if they contain different
  sets of calls.
* `KJO-TRACE` uses the identified call at every step of the failure
  path. A completed answer elsewhere would force each missing child
  also to have a completed answer, excluding a terminal failure.
  `KJO-EXCLUDE` rules out any refusal trace for a successful numeric
  entry under the same primitive answers.

`KJO-BEHAVIOR` uses logical choice over finite orders and refusal
bounds. The two results above justify the choice. This gives
`KJO-OBSERVE` for an arbitrary admissible table of primitive facts.

## Why the primitive table disappears

`KQA-GRAPH` checks each primitive entry by computation. A missing
entry alone need not mean a refused operation. A finite graph is
sufficient for `KJO-IR` only if every extension by correct facts
leaves the observation unchanged. This condition is quantified by
`KJO-CLOSED`. Given two sufficient graphs, append them. The union
still has correct entries and covers both sets of keys. Hence both
observations agree with the union's observation. This proves
`KJO-AGREEMENT` and makes the choice in `KJO-IR` immaterial.

For a terminating source task, `KQA-ANSWERS` collects primitive
successes by direct evaluation. `KJO-ACTUAL` proves that every correct
graph covering those calls produces the source observation. The proof
uses the value and path lemmas of the direct evaluator, followed by
`KJO-OBSERVE`. This supplies the sufficient graph for `KJO-GENERAL`.

## Boundary

These are mathematical definitions of observation by finite
derivations. The choice functions are logical. They do not implement
a search for a suitable order. The interpretation abstracts from
frame storage, object identity, time and space. A refinement proof
for an explicit stack, resource accounting, a native runtime and
system calls is outside this book. The implications impose no
condition on divergence. In particular, stability of an observation
alone does not assert a uniform bound on the sizes of all derivations.
The fixed-schedule proof in `vm/proofs/derivations` constructs
a single sufficient order and bound from a source evaluation.
The theorem uses the resolved Core forms and primitive meanings
specified by the source books. It does not derive those assumptions
from every possible spelling of a well-formed input.
