# Termination proofs for the checker

Run from the repository root.

```sh
sh review/self/run.sh
```

On 2026-11-28 the steps of this command after its two builds, run on
the statements that `checker/build.sh` had exported, gave `accepted`
on the JavaScript checker and on the reference runner, with the
checker's library as the library and its proofs as the library's
proofs. The 256 statements include 223 definitions and 108 entries
with termination obligations. The generated source proofs cover all
108 entries, with zero skips. The
checker's library, which `checker/build.sh` writes to
`build/checker/library.statements`, holds ACL2's definitions of `nth`
and `char`; the generator writes the termination proof of `nth`, its
one recursive definition, to `build/self/library/checker.proofs`, the
library's proofs.

The script builds the checker with `checker/build.sh` and the runner
with `runner/Makefile`. The generator
uses the exported statements and the clauses and definitions of
`spec/ground.txt`. It writes the source and logical-body checks to
`build/self/` and passes each input to both checkers. A checker reads
the library's proofs first, so the source proofs leave out each helper
entry that those already hold (`forms/forms.sh repeats`).
With `BOYMOO_SCRATCH` set, it writes to that directory in place of
`build/self/`. The commit suite (`sh test.sh`, `suite/README.md`) runs it
as the job `review.self`; the suite sets `BOYMOO_SUITE` and has built the
checker, the runner and the forms tool first, and the script then builds
neither the checker nor the runner.
[run.sh](run.sh)

## Writing proofs

Each recipe builds a conclusion from other steps. The derived
operations open definitions, select branches of `if`, extract
conjuncts, apply implications and join cases. A recipe can reason
under a test `P` by using the proved clause containing `P` and
`(not P)`. The latter stays as a side literal until discharged by
a cut or included in the final clause. The writer numbers the steps
used by the last conclusion, shares identical steps within one proof
and emits only the eight rules of `spec/logic.md`, section 5.
[proof.py](proof.py)

The termination walk carries substitutions through lambda bodies
and records the signed tests specified by the ruler-extenders.
The generator visits definitions in statement order. It uses the
same ordered clauses for proof generation and for the logical-body
comparison. It makes a prior definition's equation available after
generating the proofs that admit the definition.
[termination.py](termination.py), [pilot.py](pilot.py)

Most measures are `acl2-count` of one formal per function. The
generator matches the first literal of a built-in clause to the
obligation and checks that the clause's side literals are available.
For example, a call on `(cdr x)` under `(consp x)` takes a `fact`
step for `"built-in-clause-3"`, an `instantiate` step for `x`,
and a `subsume` step to put the ruler literals in order.
`"built-in-clause-1"` gives ordinality. The same matching applies to
the countdowns, using the clauses for subtracting one under the
appropriate test. [descent.py](descent.py)

## Lemmas and other measures

- The equality and propositional lemmas implement conditional rewriting
  and case analysis. The arithmetic lemmas derive integer closure,
  sign and order rules, and natural number ordinality. They use
  reassociation, commutation and cancellation of additive inverses to
  identify equal integer sums. `o<` agrees with `<` on integers.
- `acl2-count` is numeric by its definition and natural because it
  is an ordinal and a number. The prelude proves `len` natural by
  induction on `acl2-count`, using the ground `cdr` clause. The
  weak selector bounds allow a chain of selectors to pass through an
  atom. A strict first edge and weak later edges still give a
  strict decrease.
- `TENS-UP-TO` and `DIGIT-COUNT` measure a gap between
  an upper and lower endpoint. The proof defines `ACL2::SELF-NFIX`
  to return its argument when natural and zero otherwise.
  `ACL2::SELF-GAP` clips a difference this way. With a positive
  initial gap, increasing the lower endpoint decreases the measure.
  The lower endpoint grows by tenfold multiplication for
  `TENS-UP-TO` and by one for `DIGIT-COUNT`.
- The four functions of `WALK` use `acl2-count` plus one for
  walking and `acl2-count` for recording. A walk can hand the same
  term to the recorder, which drops the added one. Every other
  call descends through selectors and the phase stays the same or
  decreases.
- `PARSE-LOOP` measures the length of the characters left to
  read. Its lexer lemmas bound the length of the rest of the text
  that a result carries by the length of the text given. The plain
  scan `LEX-PLAIN` and the whitespace scan `SKIP-SPACE` never
  lengthen the text. The plain scan shortens it when it consumes a
  first character, and the whitespace scan when, outside a comment,
  the text begins with a space, a line feed or a semicolon. A bare
  symbol, `LEX-BARE`, carries the rest of its part unchanged. The
  other lexer functions shorten the text whenever they succeed.
  Induction on the input count proves the bounds of the plain,
  quoted and whitespace scans. The other lexer proofs split the
  translated return expressions into branches and compose the
  bounds for the calls in each successful branch. The atom lemma
  then handles both recursive calls in `PARSE-LOOP` that use lexer
  results, and the strict whitespace bound handles the call after
  whitespace. The dotted-tail branch skips whitespace twice and
  takes cdrs of the text and of the lexer result. Where no test
  shows that a list is a cons, the bound that its cdr is at most as
  long as the list serves.
- `LOAD-GROUND` measures the length of the forms left to load, and
  `RUN` the sum of the lengths of its two lists of forms. Each call
  reads the next form of one list with `NEXT-FORM`, which returns
  the forms after it. Induction proves that these are at most as
  long as the cdr of the list. The test `FORMS-REMAIN-P` that guards
  each call holds only of a cons, whose cdr is shorter than it.

[library.py](library.py), [lexer.py](lexer.py)

## Logical-body comparison

The 14 functions containing `mbe`, in 13 statements, are listed in
`build/self/mbe.tsv`.
The run constructs a statement file in which each `mbe` is replaced
by its logical half and checks the proofs for that file with both
checkers. On 2026-11-28 both gave `accepted`. For each affected
statement the two walks gave the same ordered obligations after
erasing nested `mbe` wrappers in clause terms.

Twelve clauses differ in their exact text before that erasure.
The entries of `CALLS-P`, `RENAME-CALLS` and `WALK` account for
three, one and eight of these clauses, respectively. In eleven of
the clauses the wrapper is in an argument of the measure comparison.
In the remaining clause it is in a ruler test of `CALLS-P`.
Section 6 of `spec/logic.md` skips the executable half during
the walk. The terms copied from recorded arguments and tests retain
their wrappers. Proofs of the exported statements cite the equation
of `return-last` wherever a comparison needs the logical argument.

Passing the logical-body proofs with the exported statements shows
that the two differ. On 2026-11-28 both commands below gave
`rejected proofs 1778`, a `substitute` step of the lemma
`ACL2::SELF-LEX-BARE-UPPER`. `LEX-BARE` contains `mbe`, and the
lemma's proof opens its logical body.

```sh
sh checker-js/check.sh build/checker/library.statements build/checker/checker.statements build/self/logical.proofs build/self/library/checker.proofs node
sh checker/check.sh build/checker/library.statements build/checker/checker.statements build/self/logical.proofs build/self/library/checker.proofs
```

## Measurements

These are from the steps of `sh review/self/run.sh` after its two
builds, run on 2026-11-28. `build/self/sizes.tsv` gives the number of
steps in each obligation and the step total and byte size of each
source entry, lemma and definition in the proofs. Entry bytes include
the head and `qed` forms. Step counts count only rule applications.

| Entries in the generated source proofs | Entries | Steps | Bytes |
|---|---:|---:|---:|
| Source measures and their 294 obligations | 108 | 3,237 | 881,011 |
| Lemmas | 67 | 5,334 | 2,061,391 |
| Definitions in the proofs | 2 | 0 | 252 |
| All | 177 | 8,571 | 2,942,654 |

53 of the lemmas and both definitions are entries of the library's
proofs too, and are left out of the source proof file. `wc -lc` gives
it 6,564 lines and 2,624,459 bytes, and the library's proofs 2,667
lines and 318,530 bytes: those 55 entries and the measure of `nth`,
two proofs of five steps in all. Of the 294 source obligations, 254
take two or three steps, and 86 source entries take five steps in
total. The ten lexer lemmas, those of `LEX-PLAIN`, `LEX-QUOTED`,
`LEX-PART`, `LEX-SYMBOL-REST`, `LEX-BARE`, `LEX-SHARP`, `LEX-ATOM`
and `SKIP-SPACE`, account for 2,470 steps and 1,666,153 bytes. Their
proofs carry the translated branch terms through case splits and
substitutions.

| Source entry | Proofs | Steps | Bytes |
|---|---:|---:|---:|
| `TENS-UP-TO` | 2 | 106 | 30,758 |
| `DIGIT-COUNT` | 2 | 70 | 23,261 |
| `PARSE-LOOP` | 6 | 252 | 111,525 |
| `WALK` | 22 | 1,322 | 398,744 |
| `LOAD-GROUND` | 2 | 49 | 15,450 |
| `RUN` | 3 | 150 | 82,610 |

Each time is the elapsed wall time of one checker command of the run,
measured with `/usr/bin/time -p` on 2026-11-28 with the checker
exported and the runner compiled, the middle of three runs. It
includes the checker wrappers and the whole input.

| Input | JavaScript | Reference runner |
|---|---:|---:|
| Source | 0.26 s | 2.76 s |
| Logical bodies | 0.24 s | 2.52 s |
