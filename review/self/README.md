# Termination proofs for the checker

Run from the repository root.

```sh
sh review/self/run.sh
```

The script builds the checker and reference runner. It joins
`spec/ground.txt` and `build/checker/library.statements` as the
initialization source in `build/self/startup`. The selected ACL2 library
functions are available before proof checking. The generator writes
certificates for the termination obligations of the checker and its
logical-body projection. It passes the initialization source, the
exported statements and the appropriate proofs to both checkers.

Both checkers must give `accepted` for each projection. The script reports
the recursive entries proved and the number of skips. The output goes to
`build/self/` or to `BOYMOO_SCRATCH` if set. The suite's `review.self` job
uses the checker and runner built by its dependencies. [run.sh](run.sh)

On 2026-12-03, `sh review/self/run.sh` with the built checker and runner
proved 134 recursive entries with zero skips. Both the reference-runner
and JavaScript checkers accepted the source and logical-body projections.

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

On 2026-12-03, `sh review/self/run.sh` listed 26 functions containing
`mbe` in 25 statements in `build/self/mbe.tsv`.
The run constructs a statement file in which each `mbe` is replaced
by its logical half and checks the proofs for that file with both
checkers. Both gave `accepted`. For each affected statement the two
walks gave the same ordered obligations after
erasing nested `mbe` wrappers in clause terms.

Fifteen clauses differ in their exact text before that erasure.
`CALLS-P` accounts for three and the `WALK` and `RECORD` group for
eight. `RENAME-CALLS`, `CORE-REMOVE-SIGNATURE`, `CORE-WITNESS-BODY-P`
and `CORE-WITNESSES` each account for one.
Section 6 of `spec/logic.md` skips the executable half during
the walk. The terms copied from recorded arguments and tests retain
their wrappers. Proofs of the exported statements cite the equation
of `return-last` wherever a comparison needs the logical argument.

The two proof files correspond to their respective statement files.
Pair `checker.proofs` with the exported checker statements and
`logical.proofs` with `logical.statements`. Each proof step must match the
term in the statements it checks, including any wrapper retained in that
body.

## Measurements

`build/self/sizes.tsv` records the number of steps for each obligation
and step totals and byte sizes for each source entry, lemma and
definition. Entry sizes include the head and the `qed` form. Step totals
count rule applications. The checker commands also write the two verdicts
and their timing files in the output directory.
