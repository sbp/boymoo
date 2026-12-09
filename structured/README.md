# Structured proofs for Boymoo: a user's guide

The structured proof language lets you write a Boymoo proof as a short
sequence of steps, each of which states what it proves and names the
facts it uses. A compiler turns the text into a kernel proof
(`spec/formats.md`, section 6), and the compiled checker checks that
proof as it checks any other. You never write a path, a literal position
or a relative index: the compiler finds them by comparing the terms you
state.

This guide is enough to write proofs; `SPEC.md` is the specification,
and settles every detail the guide leaves out. The examples named here
are in `examples/`, with their inputs.

## 1. A first proof

A book states, in ACL2 Core syntax,

```lisp
(defthm DIFFERENT-CARS
  (IMPLIES (NOT (EQUAL (CAR X) (CAR Y))) (NOT (EQUAL X Y)))
  KEYWORD::RULE-CLASSES NIL)
```

and its structured proof is

```lisp
(in-package "ACL2")

(proof different-cars
  (assume same (equal x y))
  (calc (car x)
        = same
        (car y)))
```

The proof assumes `(equal x y)`, the negation of the conclusion, under
the label `same`, and shows `(equal (car x) (car y))`, the negation of
the hypothesis, by a chain: `(car x)` equals `(car y)` by the equation
`same`. That is enough because a theorem means its **clause form**, the
disjunction of its conclusion and the negations of its hypotheses: any
one of those may be shown with the negations of the others assumed.
The compiler finds where `same` applies by comparing the two lines.

## 2. The text

A structured text holds, in any order:

- `(proof NAME ...)` for each theorem of the book, paired with it by
  name;
- `(termination NAME :measure M :by (...))` for each recursive
  definition of the book;
- `(lemma NAME FORMULA ...)` and `(define NAME (FORMALS) BODY)` for local
  facts and definitions; they may be used before they are written.

Terms are written as in ACL2: `(+ x y)`, `(first p)`, `(and a b)`,
`(let ((v e)) body)`, `'(1 2)`, numbers, `t` and `nil` unquoted.
Comments start with `;`. A macro of the books, such as one written
`` (defmacro both-consp (x y) `(and (consp ,x) (consp ,y))) ``, may be
called when its definition is given to the compiler (section 7).

## 3. Steps

| Step | What it says |
|---|---|
| `(assume h F)` | From here on, `F` is a hypothesis, named `h` |
| `(have L F :by J)` | `F` holds, by `J`; the optional label `L` names it |
| `(hence L F :by J)` | As `have`, also using the previous step |
| `(show F :by J)` | `F` holds, and it is what the block proves |
| `(thus F :by J)` | As `show`, also using the previous step |
| `(calc T0 = J1 T1 = J2 T2 ...)` | `T0` equals the last term, link by link |
| `(cases (case F ...) (case (not F) ...))` | Prove the goal under `F`, then under its negation |
| `(induct (fn x ...) (case ...) ...)` | Induction following the recursion of `fn` (section 6) |
| `(abbrev ?s TERM)` | `?s` stands for `TERM` in the steps that follow |

These are Isar's words with Isar's meanings. A block ends with `show`,
`thus` or a chain, and what it shows, with what it assumed, must be the
theorem's clause form. A whole proof may also be one justification:
`(proof NAME :by J)`.

## 4. Justifications

### 4.1 Name the facts; the compiler finds the way

Most steps are justified by naming the facts they use:

```lisp
(hence (rationalp x) :by integer-implies-rational)
(calc (app (app x y) z) = app (app y z))
(thus (equal (fix x) x) :by fix)
```

With a reference or a list of references, or with no `:by` at all, the
compiler applies the **default justification**: it tries, in order,

1. the step as an **instance** of a listed fact;
2. **normal forms**: for an equation, rewriting with the listed facts
   where the two sides differ, then opening the listed definitions
   (reducing their `let`s, deciding their `if`s by the hypotheses and
   facts, evaluating primitives on constants) until the two sides meet;
   for another formula, a listed fact or the previous step rewritten in
   the same way into the stated formula;
3. **modus ponens** with a listed implication, whose other hypotheses
   must be hypotheses in scope, the previous step or listed facts;
4. a **conjunct** of a hypothesis, the previous step or a listed fact,
   opened with the listed definitions;
5. **propositional reasoning** over at most 8 atoms.

It never searches the library: only the facts you name, the hypotheses
in scope and the previous step are used. A step whose fact is missing
fails rather than finding another.

### 4.2 Naming facts

- An axiom, theorem, definition or local lemma by its name: `car-cons`,
  `commutativity-of-+`, `inverse-of-*`, `app`. A definition's name
  stands for its equation, which the default opens where it helps.
- A clause of the ground theory by its string name, the lower-case part
  of its name after `BM-CLAUSE-` in `spec/ground.txt`: `"consp-cons"`,
  `"built-in-clause-3"`, `"if-nil"`.
- A hypothesis or a step by its label: `same`, `ih`.
- An instance, in ACL2's form: `(:instance car-cons (x 5))`;
  `(:instance car-cons)` is `car-cons` itself.

A label may have the name of a fact: within its scope the name means
the label. An `assume` of a hypothesis already in scope, such as a
case's formula, only labels it.

A conditional fact applies when its conditions are hypotheses in scope
(or conjuncts of one), the previous step, or other listed facts; the
condition `(natp a)` of a lemma is met by `(assume ha (natp a))`.

### 4.3 Named procedures

Where the default needs help, name a procedure:

| Procedure | Use it to |
|---|---|
| `(:open f ... :then facts)` | open the definitions `f ...` and normalize with `facts`; add `:repeat` to open again the calls that opening brings in |
| `(:rewrite facts ... [:all])` | rewrite only once at each difference |
| `(:rewrite* facts)` | rewrite to a normal form with `facts` alone |
| `(:eval)` | evaluate the subterms without variables |
| `(:prop facts)` | close the step by propositional reasoning alone, over at most 8 atoms of the part of the step its conclusion reaches |
| `(:congruence)` | apply a function to both sides of an equation, in a chain of `==>` |

### 4.4 Chains

A chain is written in the line format of Dijkstra's EWD999: a term, a
relation with its hint, the next term, and so on. Write each
intermediate term once; the compiler finds each rewrite's place by
comparing a line with the next. Relations are `=`, `==>`, `<==`, `<` and
`<=`. A chain from a formula to `t`, given as the justification of a
step that states that formula (`:by (calc F = ... t)`), proves it. When
a middle term is large, state only the ends, or name its parts with
`abbrev`:

```lisp
(abbrev ?s1 (mod s 31536000) ?s2 (mod ?s1 86400) ?s3 (mod ?s2 3600))
(calc (periods-to-seconds (seconds-to-periods s))
      = (seconds-to-periods periods-to-seconds car-cons cdr-cons)
      (+ (* (floor s 31536000) 31536000)
         (+ (* (floor ?s1 86400) 86400)
            (+ (* (floor ?s2 3600) 3600)
               (+ (* (floor ?s3 60) 60) (fix (mod ?s3 60))))))
      = division-identity
      (fix s)
      = natp-fix
      s)
```

## 5. Case splits

```lisp
(cases
  (case (acl2-numberp x) ...)
  (case (not (acl2-numberp x)) ...))
```

Each case block proves the same goal, with its formula as a hypothesis.
Cases nest.

## 6. Induction

`induct` is the only step of its proof. It follows the recursion of a
function: the base case first, then a case for the tests under which
the function recurs, which assumes the theorem at each recursive call's
arguments. For an equation:

```lisp
(termination app
  :measure (acl2-count x)
  :by ("built-in-clause-1" "built-in-clause-3"))

(proof app-assoc
  (induct (app x y)
    (case (not (consp x))
      (calc (app (app x y) z) = app (app y z) = app (app x (app y z))))
    (case (consp x)
      (assume ih (equal (app (app (cdr x) y) z) (app (cdr x) (app y z))))
      (calc (app (app x y) z)
            = app
            (app (cons (car x) (app (cdr x) y)) z)
            = (app car-cons cdr-cons "consp-cons")
            (cons (car x) (app (app (cdr x) y) z))
            = ih
            (cons (car x) (app (cdr x) (app y z)))
            = app
            (app x (app y z))))))
```

For an implication `(implies H C)`, each case assumes `H`, and the
induction hypothesis is the implication at the call's arguments, used by
modus ponens (`tests/accept/induct-implies.structured`):

```lisp
(case (consp x)
  (assume h (all-true x)
          ih (implies (all-true (cdr x)) (all-true (clone (cdr x)))))
  (have tail (all-true (cdr x)) :by (h all-true))
  (have rest (all-true (clone (cdr x))) :by (ih tail))
  ...)
```

The measure decrease for a recursion on `(car x)` or `(cdr x)` under
`(consp x)` comes from the ground theory; for others, name the facts
after the `induct`'s `:by`. A theorem stated as an implication serves
as it stands, and for a recursion ruled by a conjunction a fact about
one of its conjuncts is enough.

The cases and hypotheses follow the recursion as the checker's
termination walk records it: a recursive call in the test of an `if`
is ruled by the tests around it inside that test (when the definition
declares `if` among its ruler-extenders), and each call is one
induction hypothesis, however often it occurs, as when a `let` binds
it to a variable used twice. A case need not assume a hypothesis of
the theorem that it does not use.

## 7. Compiling and checking

From the root of the repository:

```sh
sh structured/build.sh
sh structured/compile.sh --check LIBRARY STATEMENTS SOURCE [LIBRARY-PROOFS] > PROOFS
```

`STATEMENTS` are the book's own statements, in ACL2 Core syntax as the
checker reads them; `SOURCE` is the structured text. The prelude book
(`prelude/`), the propositional facts that compiled proofs cite, is
always included before the book. Standard output receives the book's
kernel proofs; standard error receives the compiler's reports and, with
`--check`, a last line `check: VERDICT` with the compiled checker's
verdict. For a library that is ACL2's own initialization, add
`--startup-audit`. The books' macro definitions, in ACL2 syntax, go in
a file given with `--macros MACROS`; the text may then call their
template macros. For example:

```sh
sh structured/compile.sh --check structured/examples/empty.statements \
  structured/examples/app.statements structured/examples/app.structured > app.proofs
```

## 8. When a step fails

The compiler reports every failing step in one run, for example

```
app.structured:28: justification: app-assoc 1.2.2/3: no procedure of the default justification proves the step
```

and below it the step's goal as a sequent, the facts in scope, and the
terms each side reached. The report names the proof and the step's
**path**: here link 3 of the chain that is step 2 of case 2 of step 1.
The classes are `syntax`, `name`, `pairing`, `fit`, `justification`,
`ambiguous`, `condition`, `induction`, `bound`, `budget` and `fault`
(`SPEC.md`, section 13); `fault` is a fault of the compiler, to be
reported. Usually the fix is to name a missing fact, to add an
intermediate line to a chain, or to split a step.

A step that fails is tried once more in an extended way before it is
reported (`SPEC.md`, section 7.9): a hypothesis `(equal a b)` then
rewrites the variable `a`, tests of `eq`, `eql` and `=` are opened, and
terms are compared up to the reduction of their `let`s.

`--trace` prints the clause after every step. `--steps` makes every step
its own `lemma` entry, so that the checker's verdict `rejected proofs N`
names the step. Even with errors the output is complete: a theorem whose
proof failed is skipped, and the others are checked.

## 9. Drafts

While a proof is being written, justify a step by `:gap`, also in a
case of an `induct`: the compiler checks every other step, skips the theorem (the verdict is
`provisional skipped 1 ...`) and prints the clause still to prove. In a
chain, write `?` in place of a term to have the compiler print the term
its hint reaches. Committed texts contain no gaps.

## 10. The examples

| Example | What it shows |
|---|---|
| `examples/periods.structured` | A theorem about a `let*` definition: a local definition, four lemmas, conditional rewrites, a chain with abbreviations, a proof by contraposition |
| `examples/app.structured` | Induction on a list, with its termination |
| `examples/witness.structured` | The theorem that ACL2's `defun-sk` introduces, in one line |
| `examples/reciprocal.structured` | Arithmetic with ACL2's completions: nested case splits, uniqueness of inverses, steps with no `:by` |

`tests/accept/` holds small sources, one feature each, and `tests/fail/`
sources that must fail, each with the error it must give. Run them all
with `sh structured/tests/run.sh`.
