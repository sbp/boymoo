# The executable Core reader

From the repository root run `sh vm/proofs/reader/check.sh`. On
2026-12-15 the compiled Boymoo checker accepted this book with the
startup audit. The script prints the canonical byte counts for the book
and its generated certificate. It requires the compiled Light translator,
structured proof tools, prover and checker listed in `vm/DETAILS.md`.

## What is checked

The [script](check.sh) translates `vm/compiler/reader.lisp` with
the compiled Light translator. It copies the Core definitions to the
book with the program-mode annotation removed. The executable bodies
are unchanged. The structured proofs discharge the recursive measures.
The library comes from `bootstrap/startup-library.lisp` and is proved by
the compiled prover. The script instantiates the directory proofs from
`vm/lowering/index` using the startup definitions of `ASH`,
`ASSOC-EQUAL` and `ACONS`. No hash or bucket is assumed collision-free.

The [document theorem](grammar.statements) `KRG-EVENTS` concerns the
call to `KC-EVENTS` in `KC-MAIN`. Start at byte zero with empty
tables and default entry `ACL2::MAIN`. Give the theorem any key and
a tree describing the events in the input. If `KRG-DOCUMENT` holds,
looking up the key in the resulting directory and retaining the
attachment list, package table and entry gives `KRE-RESULT` on those
events. The latter is a linear fold carrying a single answer for the key.
It makes no directory queries and takes no compiled definition as input.

The proof has three parts.

* [The depth bound](bounds.statements) follows from byte positions.
  Write i for a position before skipping whitespace, n for the input
  length and f for the remaining depth. The invariant is i + f > n.
  It holds initially with i = 0 and f = n + 1. Whenever i is at most n
  there is a step left. A call at j ≥ i + 1 with f − 1 preserves the
  inequality. `KRG-ENOUGH` proves by structural induction on the list
  tree that the invariant suffices both for the children and for the
  remaining siblings. `KRG-VALID` proves it for the outer event loop.
  This constructs the [bounded parse](document.statements) used in
  `KRT-EVENTS`. The grammar predicate has no fuel parameter.

* [Reading](lists.statements) uses a sequence of nodes. Each node
  supplies its value, ending byte offset and, for a list, its children.
  `KRT-TRACE` requires a closing parenthesis at the end of the sequence.
  A list begins with an opening parenthesis and its value is the list
  of its children's values. For an atom the value and offset must be
  the result of the lexical rule `KRL-TOKEN`. The next byte position
  must advance. The outer event head has no current package. Every
  ordinary argument and nested list uses the event's current package.
  `KRT-PARSE` proves by induction on the descent that reading with
  an accumulated list prepends its reversal to the values. `KRT-LIST`
  gives the result and final position with an empty accumulator.
  `KRT-FORMS` lifts this to all events, switching packages between
  events and requiring no further forms at the end.
* [World construction](events.statements) works even without a witness.
  `KRE-EVENTS` uses the forms obtained by walking the bytes with
  `KC-LIST` and updating the package state. [Definition lookup](directory.statements)
  selects the last matching definition in a group, extracting the
  formal parameters and final body across declarations. `KRE-BODIES`
  covers single definitions, mutual recursion and the
  [constructor and predicate](world.statements) of the empty stobj.
  `KRE-SCAN` also covers a nonempty initial directory and metadata.
  It includes both spellings of attachment pairs and the entry table.

[Package lookup](packages.statements) has its own refinement.
`KRP-DECLARATION` describes lookup at any key after installation.
The new record preserves visibility once a package is open. Other
records retain their values. If the imported spellings are nonempty
in the ACL2 sense of being different from NIL, `KRP-RESOLVE` gives
the last matching import by a linear search. `KRL-PACKAGE` gives
import or home-package fallback. [Atom selection](atoms.statements)
proves `KRL-ATOM` for all positions. Qualified tokens retain both
parts. The literal cases include numbers, characters, strings and
complex rationals. A single dot is preserved as the dotted-tail marker.

## Lexical spans

The same check on 2026-12-15 includes these refinements of the
lexical operations used in the tree witness.

* [Quoted fields](quoted.statements) give the sequence of decoded
  characters, the opening delimiter and the position after the
  terminator. An escape must quote either its delimiter or a backslash.
  `KRQ-PART` proves that `KC-PART` gives the specified ending position
  for both a string and a barred symbol part. For an entire quoted
  spelling `KRQ-DECODE` proves that `KC-DECODE` returns the string
  obtained by coercing exactly that character list.
* [Plain fields](plain.statements) give the sequence of source
  characters before a separator. `KRN-PART` stops at that separator.
  `KRN-THROUGH` covers an explicit delimiter without escape processing.
  Examples include the slash in a fraction, the closing parenthesis in a
  complex number and the line feed at the end of a comment.
* [Whitespace](space.statements) gives a list of positions, each with a
  comment body when applicable. `KRW-SKIP` covers spaces, line feeds
  and comments, including a final comment with no line feed. In that
  case the scan returns one more than the length, a position that fails
  the test for another form.

## Dispatch and entry

Run `sh vm/proofs/reader/context.sh` from the repository root.
This check on 2026-12-15 combines the reader, constant-pool, numeric IR
and lowering books. Each shared compiler equation in the reader and
constant-pool projections must match byte for byte. The check installs
the actual `KC-PROJECT`, `KC-APPLY` and `KC-LET` from the translated
compiler before checking the lowering theorems.

The [dispatch book](dispatch.statements) starts at `KRC-VALID`,
the structural witness above. `KRC-GET` and `KRC-ATTACHMENTS` identify
the data read by the emitter. Give `KRC-ALIAS` any finite path long
enough for the source attachment chain to reach a name with no outgoing
attachment. The name reached is the compiler target. The
`KC-TARGET` equation here uses the terminating case of the walk model
in `vm/lowering/shape`. With a path for the entry, `KRC-LAUNCH`
identifies precisely the initial scheduler state `KSG-START`. The
script copies `KC-MAIN` from translated Core as `KRC-MAIN`, replacing
the scheduler call with [a record of its arguments](launch.statements).
It imports `KSG-CALL` and `KSG-START` from the image proof.

For any call site and terminating attachment path, `KRC-CALL` gives
the entire result of `KC-CALL`. The source model tests the primitive
table first. Otherwise it uses the definition selected from the forms,
emitting a trap if absent and requesting a numeric function index if
present. `KRC-TRANSFER` relates the emitted index and the updated
directory at an arbitrary query to a linear list. Its extra hypotheses
are the input table count and agreement of the two lookups for the
target and query. The statement covers both a call that returns to the
current frame and a tail transfer.

## Binding forms

The same context check on 2026-12-15 includes the
[projection book](projections.statements). `KRJ-SINGLE` proves that
the ordinary single binding expands to a lambda with one parameter
and one actual, using the final body after declarations.

For multiple values, let V be the value of the producer and E the
environment before the binding. `KRJ-MULTIPLE` observes the expansion
of `ACL2::MV-LET` by `KLN-EXPAND`. Its outer lambda has the producer
as its only argument. The inner lambda has the original parameters
and body. For every string key, its environment gives the same lookup
as binding those parameters to successive `MV-NTH` values of V
starting at zero, in E.

* `KRJ-PROJECTIONS` reads each generated call, parses the decimal
  from its quoted string with `KSD-PARSE`, looks up its argument
  and applies the startup `MV-NTH`. It works at any integer starting
  index and for arbitrary producer values.
* `KRJ-FRESH` shows that adding the internal NIL key underneath
  the new bindings cannot affect any string lookup. The argument
  does not require distinct result variable names.

This is a local expansion theorem. It assumes the producer has
returned V. It does not by itself prove a whole expression evaluator.

The script accepts extra proof stems as arguments. Set
`READER_CONTEXT` to a separate relative build directory when running
several instances. The generated `context.statements`,
`context.structured` and `context.proofs` use the audited library
`kernel.statements` and `kernel.proofs`.

## Checking the hypotheses on compiler inputs

From the repository root run `sh vm/proofs/reader/check.sh` then
`python3 -B vm/proofs/reader/witness.py`. The latter command
constructs candidate trees with a separate [tokenizer](witness.py).
Each leaf carries its value after package resolution and its ending
position. Each closing parenthesis has an end position too. The script
adds a [test entry](witness.core) to the checked definitions and
compiles them with `build/compiler/compiler-2`. This executable tests
`KRG-DOCUMENT` and compares the observations in `KRG-EVENTS` at the
chosen entry, including attachments and package state. It takes source
bytes as data and never executes the input program.

On 2026-12-22 the check passed on the 26 programs that
`python3 -B vm/test-compiler.py` leaves on disk, the compiler,
the startup library, an imported name, empty input, an unterminated
line comment and all 256 octets in string, name and character literals.
Changing a final position or a resolved imported name invalidated the
witness in the two negative tests. These runs exercise the premises on
particular texts. The proof does not depend on the tokenizer.

## Boundary of the result

The witness specifies positions, values and nesting independently of
`KC-ITEMS`, `KC-LIST` and `KC-SCAN`. Positions must be integers within
the text or at its end, advancing by at least one byte on either
recursive path. The lexical theorems establish separate sufficient
conditions on the fields. The structural theorem uses the compiler's
span and whitespace operations and package updates. A full derivation
of the witness, canonical spelling and lexical side conditions for all
valid inputs of `spec/formats.md` remains open. The book does not check
rejection of every malformed input. The [compiler book](SOURCE.md)
constructs the witness, and the [theorem about the compiler](../used/README.md)
proves it valid for every text in which the compiler's check finds no
fault.
