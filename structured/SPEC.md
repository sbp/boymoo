# The structured proof language: specification

This document specifies a structured proof language for Boymoo and the
compiler that turns its proofs into kernel proofs. A proof in the
language is a block of steps, each of which states the fact it
establishes and names its justification. The compiler, a program of
ACL2 Light in `structured/src/`, checks each step, writes the kernel
deductions that prove it (`spec/formats.md`, section 6), and reports
every step it cannot justify. The compiled checker, unchanged, checks
the result; nothing the compiler computes is a verdict.

`structured/README.md` is the user's guide. `structured/prelude/` holds
the book of propositional facts that compiled proofs cite.
`structured/examples/` holds worked examples with their inputs and, for
three of them, kernel proofs written by hand in the form the compiler
writes. `structured/tests/` holds the conformance tests.

The words **must**, **must not** and **may** are normative. Sections 14
and 15 give the reasons for the design and the works cited; the rest is
the specification.

## 1. Conformance

A conforming compiler, given a library, a book's statements and a
structured proofs text (section 12), does one of two things.

- It writes a kernel proofs text for the book's statements, with no
  error reported. The compiled checker, given the same library, the
  prelude's statements followed by the book's, and the prelude's proofs
  followed by the compiled text, must then give the verdict `accepted`,
  or `provisional ...` exactly when the text contains holes or `skip`
  forms (section 12.3).
- It reports one or more errors (section 13) and exits with status 1.

A conforming compiler never searches over facts, never uses a timer,
and gives the same output for the same input. Its output need not be
byte for byte the output of another conforming compiler.

## 2. Notation

A **clause** is a list of terms, its **literals**; it claims that one of
them is not `NIL` (`spec/logic.md`, section 2). A clause `A` is
**included** in a clause `B` when every literal of `A` other than
`(QUOTE NIL)` occurs in `B`; the order does not matter. This is the
checker's inclusion test.

The **negation** of a formula `H` is `X` when `H` is `(NOT X)`, and
`(NOT H)` otherwise. A hypothesis `H` appears in clauses only as its
negation; the form `(EQUAL H 'NIL)` is never used for a hypothesis.

The **conjuncts** of a formula are those of `A` and of `B` when it is
`(IF A B 'NIL)`, and the formula itself otherwise.

The **clause form** of a formula `F`:

- of `(IMPLIES A C)` is the clause form of `C` followed by the
  negations of the conjuncts of `A`, in order;
- of `(NOT (NOT X))` is the clause form of `X`;
- of any other formula is the clause `(F)`.

So the conclusion comes first. The clause form of
`(implies (and (natp a) (natp b) (not (equal a b))) (not (equal (f a) (f b))))`
is `((NOT (EQUAL (F A) (F B))) (NOT (NATP A)) (NOT (NATP B)) (EQUAL A B))`.

A **sequent** is a list of hypotheses `H1 ... Hn` and a conclusion `C`.
Its **clause** is `(C ¬H1 ... ¬Hn)`, where `¬H` is the negation of `H`.

A literal is **covered** at a step when it is the negation of a
hypothesis in scope or of a conjunct of one. A covered literal may stay
in a step's clause: the compiler turns the negation of a conjunct into
the negation of its hypothesis by cuts with `SP-AND-L` and `SP-AND-R`.

In this document `'NIL` and `'T` abbreviate `(QUOTE NIL)` and
`(QUOTE T)`; kernel text must spell them out.

## 3. Reading

A structured proofs text is a sequence of forms read as ACL2 reads ACL2
Light (`bootstrap/light-to-core.core`, its header), limited to what the
language uses:

- whitespace, and line comments from `;` to the end of the line;
- lists in parentheses; no dotted lists;
- integers in decimal, with an optional sign;
- strings between double quotes, with `\"` and `\\`;
- symbols: a run of characters other than whitespace, parentheses,
  `'`, `"` and `;`, read in upper case; `PKG::NAME` names a symbol of
  package `PKG`; a bare symbol is read in the current package, set by
  `(in-package "PKG")`, initially `"ACL2"`; a keyword is `:NAME`;
  `|...|` is not part of the language;
- `'x`, read as `(QUOTE x)`.

Anything else is an error of class `syntax`.

**Reserved words** are the heads of forms and steps (`in-package`,
`define`, `lemma`, `proof`, `termination`, `transitivity`, `assume`,
`abbrev`, `obtain`, `have`, `hence`, `show`, `thus`, `calc`, `cases`,
`case`, `induct`), the relations of a chain (`=`, `==>`, `<==`, `<`,
`<=`) where a relation stands, and keywords. A **label** is a symbol
that is not a reserved word and not the label of another step in
scope; otherwise the error class is `name`. A label may also be the
name of a fact of the world (section 7.1): in its scope the name
denotes the label, so that a fact added to the world later cannot
change the meaning of a proof. An **abbreviation** is a symbol whose name begins
with `?` and has more characters; the symbol `?` alone is the
placeholder of a draft (section 12.3).

## 4. Terms

Terms are written in ACL2's untranslated syntax and translated as ACL2
translates them, before any comparison:

- integers, strings, keywords, `t` and `nil` become quoted constants; `'x` is the constant `x`;
- `(+ a b ...)` becomes nested `BINARY-+`, right-associated; `(* ...)`
  likewise `BINARY-*`; `(- a)` is `(UNARY-- a)` and `(- a b)` is
  `(BINARY-+ a (UNARY-- b))`; `(/ a)` is `(UNARY-/ a)` and `(/ a b)` is
  `(BINARY-* a (UNARY-/ b))`;
- `(first x)` to `(fifth x)` and `cadr`-style names up to four letters
  between `C` and `R` become nested `CAR` and `CDR`;
- `(and a b ...)` becomes `(IF a (and b ...) 'NIL)`, with `(and)` = `'T`
  and `(and a)` = `a`; `(or a b ...)` becomes `(IF a a (or b ...))`,
  with `(or)` = `'NIL`;
- `(list a ...)` becomes nested `CONS` ending in `'NIL`;
- `(let ((v e) ...) body)` and `(let* ...)` become `LAMBDA`
  applications, each passing on the free variables of its body as ACL2
  does;
- `(cond (c1 e1) ... )` becomes nested `IF`;
- an abbreviation `?A` becomes the term it stands for;
- any other list `(f a ...)` is a call of the function `f`, which must
  exist in the world with that number of arguments (class `name`).

`not`, `implies`, `equal`, `if`, `natp` and the other functions of the
ground theory are calls, not macros.

### 4.1 Macros of the books

The books whose statements a text proves may define macros of their
own, which their translated statements do not show. The
compiler may be given the books' macro definitions in ACL2 syntax
(`--macros`, section 12.1), and a term of the text may call each
**template macro** among them. A definition
`(defmacro NAME (V1 ... Vk) BODY)` or
`(defmacro NAME (V1 ... Vk) DOC BODY)`, with `DOC` a string, is a
template macro when the `Vi` are distinct symbols that are not
lambda-list keywords such as `&optional`, and `BODY` is a backquoted
template `` `T `` in which every comma stands before one of the `Vi`
and no `,@` occurs. The call `(NAME A1 ... Ak)` is `T` with each `,Vi`
replaced by `Ai`, untranslated; the result is then translated. Other
definitions are not used, and a call of their macros is an unknown
function (class `name`); a definition that the language cannot read is
passed over, to the next line that begins with an open parenthesis.
Backquote and comma are read only in the macro definitions, never in
the text. A template macro whose templates call it again, directly or
through other template macros, would expand without end: a call of it
is an error of class `name`. An expansion of more than 100,000 conses
is an error of class `bound`.

## 5. Top-level forms

```lisp
(in-package "PKG")
(define NAME (FORMAL ...) BODY)
(lemma NAME FORMULA BODY...)
(proof NAME BODY...)
(termination NAME :measure TERM BODY...)
(transitivity R1 R2 R FACT)
```

- **`define`** introduces a nonrecursive local definition: a kernel
  `define` entry. Its equation is then a fact named `NAME`.
- **`lemma`** proves a local fact: a kernel `lemma` entry whose literals
  are the clause form of `FORMULA`. The lemma is a fact named `NAME`
  from then on.
- **`proof`** proves the theorem `NAME` of the book's statements.
- **`termination`** proves the measure conjectures of the recursive
  definition `NAME` of the book's statements (section 9.3).
- **`transitivity`** declares that a chain link of relation `R1`
  followed by one of `R2` gives relation `R`, justified by the fact
  `FACT` (section 8).

**Pairing.** Each `proof` and `termination` names a statement; the
compiler pairs them by name. A name that is no statement of the book, a
statement named twice, and a statement with obligations and no proof
are errors of class `pairing`. The compiler emits the entries in the
order of the statements, as the checker requires.

**Order.** A `lemma` or `define` may be used before the form that
introduces it, but not by itself, directly or through other lemmas. The
compiler emits each local entry before the first entry that uses it, in
the order of first use, and otherwise in source order.

## 6. Blocks and steps

A **body** is either `:by J` alone (a one-step proof of the whole
statement) or a block of steps.

```lisp
(assume LABEL FORMULA ...)            ; one or more pairs
(abbrev ?NAME TERM ...)               ; one or more pairs
(obtain ?NAME TERM)
(have [LABEL] FORMULA :by J)
(hence [LABEL] FORMULA :by J)
(show FORMULA :by J)
(thus FORMULA :by J)
(calc TERM REL J TERM [REL J TERM] ...)
(cases [LABEL] (case FORMULA STEP...) (case FORMULA STEP...))
(induct (FN VAR ...) [:measure TERM] [:by J] (case FORMULA STEP...) ...)
```

### 6.1 Scope and meaning

The **hypotheses in scope** at a step are those of earlier `assume`
steps of its block and of the blocks around it, the formula of each
`case` around it, and the induction hypotheses its `induct` case
assumes.

A step that states the formula `F` means the clause of the sequent
whose conclusion is `F` and whose hypotheses are those in scope. The compiler computes the step's kernel
clause from its justification, and that clause must be **included** in
the step's meaning (class `fit` otherwise). A step may use fewer
hypotheses than are in scope, never other literals.

| Step | Meaning |
|---|---|
| `(assume L F ...)` | Adds each `F`, labelled `L`, to the hypotheses in scope of the following steps of the block; an `F` that is already a hypothesis in scope, such as a case's formula, or a conjunction of hypotheses in scope, is only labelled, after the induction hypothesis that an `induct` case assumes next. States nothing. |
| `(abbrev ?A T ...)` | `?A` stands for the translated `T` in the following steps of the block. States nothing. |
| `(obtain ?W T)` | As `abbrev`; by convention `T` is a witness term `(NAME-WITNESS ...)`. |
| `(have L F :by J)` | States `F`; `L` names its clause for later steps. |
| `(hence L F :by J)` | As `have`, with the previous step's clause added to `J` as the **previous fact**. |
| `(show F :by J)` | As `have`; the block's conclusion. |
| `(thus F :by J)` | As `hence`; the block's conclusion. |
| `(calc T0 R1 J1 T1 ... Rn Jn Tn)` | States `(R T0 Tn)`, where `R` composes `R1 ... Rn` (section 8); link `k` is justified by `Jk`. |
| `(cases L (case F1 ...) (case F2 ...))` | Each case block proves the enclosing block's goal with its case formula as one more hypothesis, labelled `L` if a label is given. The two cases must be `T` and `(not T)` for one formula `T`, in either order; nothing else is a case split. |
| `(induct (FN V ...) ...)` | Section 9. |

The previous step of a `calc` link is the link before it; a link is
justified as an equation step or chain step of its relation, with
`Ti` and `Ti+1` as the terms before and after.

### 6.2 The conclusion of a block

The **goal** of a `proof` block is the clause form of the theorem's
formula; that of a `lemma` block, the clause form of its formula; that
of a case block, the goal of the enclosing block. A block **concludes**
with its last step, which must be `show`, `thus` or a `calc`. A
one-step body `:by J` is a `show` of the statement's whole formula with
no hypotheses; its justification may also prove a clause included in
the formula's clause form, which the compiler then bridges to the
formula (section 11.3).

The last step's sequent, with the hypotheses that the block's own
`assume` steps introduced, must have a clause included in the block's
goal, once each literal `(NOT (IF A B 'NIL))` is replaced by the
negations of the conjuncts of `(IF A B 'NIL)`: a hypothesis of the goal
that the block does not use need not be assumed. Or the last step must
state the statement's formula itself, with no hypotheses. When the last
`show` or `thus` states a formula `F` that does not conclude the block
so, but a literal `G` of the goal, or the statement's formula, has the
same **beta normal form** as `F`, with every lambda application
reduced, and concludes it, the step's proof is carried from `F` to `G`
by those reductions, or kept as it stands when its clause does not
hold `F`: a conclusion may write a `LET`'s bindings in place. Otherwise
the error class is `fit`. Any literal of the goal may be the stated
conclusion, the negations of the others being assumed: the proof of
`distinct-seconds-give-distinct-periods` in
`examples/periods.structured` assumes that the periods are equal and
shows `(equal a b)`.

A case block's goal is the enclosing goal; its case formula is a
hypothesis in scope that it may leave in its clause.

## 7. Justifications

```lisp
J ::= REF | (REF ...) | (:PROCEDURE ARG ...) | (calc ...) | :gap
REF ::= NAME | STRING | LABEL | (:instance NAME-OR-STRING (VAR TERM) ...)
```

`()` in a `calc` stands for an empty reference list. A `calc` as a
justification proves the step when the formula it states (section 8) is
the step's formula, or when it states `(EQUAL F C)` for the step's
formula `F` and a quoted constant `C` other than `'NIL` (the compiler
rewrites `C` in `SP-TRUE`, or computes its truth). It lets a chain carry
a label, and a chain that reduces a formula to `t` prove it.

A step justified by a reference or a list of references, or with no
`:by` at all, is justified by the **default justification** (section
7.7): the compiler tries a fixed sequence of procedures with the listed
facts. A named procedure (section 7.5) is needed only where the default
cannot find the way.

### 7.1 References

The **world** is what the checker knows at the statement being proved:
the ground theory, the library, the prelude, the book's statements
before it, and the local `define` and `lemma` forms. A reference
denotes a clause:

- the name of a definition: its equation `(EQUAL (F X ...) BODY)`;
- the name of a theorem, axiom or lemma: the clause form of its
  formula (a lemma's literals as written);
- a string: the checked clause of the ground theory with that name,
  its literals in order. These clauses are the theorems
  `ACL2::BM-CLAUSE-X` of `spec/ground.txt`, and the kernel format names
  each only by the lower-case string `"x"` (`spec/formats.md`,
  section 5), so a proof cites it as `"consp-cons"` or
  `"built-in-clause-3"`, never by the symbol;
- the label of a step: the step's kernel clause;
- the label of a hypothesis `H`: the clause form of `H` followed by
  `¬H`; that is `(H ¬H)` unless `H` is an implication, and
  `(C ¬A1 ... ¬Ak ¬H)` for `H = (implies (and A1 ... Ak) C)`, which
  modus ponens can use (`¬H` is covered);
- `(:instance NAME (V T) ...)`: the clause of `NAME` with each `V`
  replaced by the translated `T`, simultaneously; `(:instance NAME)`,
  with no binding, is `NAME` itself, as in ACL2.

The variables of a label's clause are the statement's own variables:
a label's clause is used as it is, never instantiated, and in matching
its variables stand for themselves. A fact of the world is instantiated
by matching, or by `:instance`.

A name that is neither in the world nor a label in scope is an error of
class `name`. The prelude's facts must be in the world; a missing one is
an error of class `name` that names the prelude.

An **equation** of a reference is its first literal of the form
`(EQUAL L R)`; its **conditions** are the negations of its other
literals. A condition `C` is **discharged**, in this order:

1. when its negation `¬C` is covered: the literal stays in the step's
   clause;
2. by the previous fact, when its clause is `C` and covered literals;
3. by the first listed reference, after the equation's own, whose
   clause is `C` and covered literals, or whose formula, a clause of one
   literal, has an instance of `C` among its conjuncts.

An undischarged condition is an error of class `condition`. Variables
of a condition that the match did not bind are bound by matching the
condition against the discharging literal.

### 7.2 Joining two terms

Equation steps, chain links and several procedures compare a term `a`
before a step with a term `b` after it. To **join** `a` and `b` with a
set of one-step rewrites:

1. if `a` and `b` are equal, they are joined;
2. otherwise, if one of the rewrites turns `a` into `b`, use the first
   that does, in the order of the references;
3. otherwise, if `a` and `b` are calls of the same function, or
   applications of the same `LAMBDA`, with the same number of
   arguments, join each pair of arguments, left to right;
4. otherwise they cannot be joined (class `justification`, reporting
   `a` and `b`).

A **one-step rewrite** with an equation `(EQUAL L R)` turns `a` into
`b` **forward** when `a` matches `L` with a substitution `s` and `R`
under `s`, extended by matching `R` against `b` for variables of `R`
not in `L`, equals `b`; and **backward** when `a` matches `R` and `L`
under the substitution, extended in the same way, equals `b`. Forward
is tried before backward. The rewrite's conditions, instantiated, must
be discharged (section 7.1).

The places of a join are thus found from the two stated terms; the
author never writes a path.

### 7.3 Equation steps

An **equation step** is a `calc` link with relation `=`, or a `have`,
`hence`, `show` or `thus` whose formula is `(equal a b)`. The default
justification proves an equation step by normal forms first (section
7.7, procedure 2), but any of its procedures may prove it.

### 7.4 Ways of using a fact

The default justification uses the listed facts, the previous fact and
the hypotheses in scope in these ways.

1. **Instance.** Match the literals of a fact's clause, in order,
   against the step's clause; each takes the first literal it matches
   under the bindings so far. If the instantiated clause is included in
   the step's meaning, the step is that instance. If a literal of the
   fact matches two literals of the step's clause under different
   bindings, the step is ambiguous (class `ambiguous`) unless the fact
   is an `:instance`.
2. **Modus ponens.** The first literal of a fact's clause that matches
   the stated formula gives a substitution; every other literal of the
   fact, instantiated, must then be covered, or be cut away by the other
   listed facts or the previous fact, tried in that order: a clause cuts
   away a literal `L` when it contains the negation of `L` and otherwise
   only covered literals, or when its formula, a clause of one literal,
   has an instance of the negation of `L` among its conjuncts.
   Variables of the fact not yet bound are bound by matching `L` against
   the negation found.
3. **Conjunct.** The stated formula is a conjunct of a fact's formula
   after **opening** the listed definitions at its top: while that
   formula is a call of one of them, it is replaced by the definition's
   body, unconditionally, and the body is put in opening normal form
   (section 7.5), so that its `LAMBDA` applications are reduced and its
   decided `IF` tests are decided; the conjuncts are then those of the
   result (section 2).
4. **Rewritten fact.** A fact's literal, or a conjunct of it, and the
   stated formula have equal opening normal forms with the listed
   definitions and the other listed facts' equations (section 7.5).

### 7.5 Procedures

| Procedure | Meaning |
|---|---|
| `(:rewrite R ... [:all])` | Join the two sides with one-step rewrites by the equations of the references. |
| `(:rewrite* R ...)` | The two sides have equal **rewrite normal forms** with the equations of `R ...`. |
| `(:open D ... [:then R ...] [:repeat])` | The two sides have equal **opening normal forms** with the definitions `D ...` and the references `R ...`; with `:repeat`, a call of one of `D ...` is opened wherever it arises. |
| `(:eval)` | The two sides have equal **evaluation normal forms**: every subterm with no variables is replaced by its value. |
| `(:prop R ...)` | The step's clause follows propositionally from the clauses of `R ...` and the hypotheses in scope. |
| `(:congruence)` | In a `==>` link, `Ti` is an equation `(EQUAL a b)` and `Ti+1` is an equation whose two sides are joined by the rewrite of `a` into `b` at some places. |

**The rewrite normal form** of a term rewrites innermost first: the
arguments of a call first, then the call. At each subterm it uses the
first listed equation whose left side matches it and whose conditions
are discharged, then takes the normal form of the result.

**The opening normal form** of a term, with definitions `D ...` and
references `R ...`, rewrites innermost first. At each subterm, after its
arguments, in this order:

1. a `LAMBDA` application is reduced, and a call of a primitive whose
   arguments are all quoted constants is replaced by its value (rule 7);
2. `(IF c x y)`: its test `c` is normalized first; if `c` is then
   **decided true** the result is the normal form of `x`, if it is
   **decided false** that of `y`, and otherwise the `IF` of the normal
   forms of `c`, `x` and `y`, which is the branch itself when the two
   branches' normal forms are equal (by `SP-IF-SAME`);
3. a call of a listed definition is replaced by the definition's body
   and normalized, when the call occurs in the original term or arose
   from opening a nonrecursive definition, or wherever it arose with
   `:repeat`; the opening is kept only if every `IF` it brought in is
   decided; each call is opened at most once;
4. the first of `R ...` whose equation's left side matches is applied,
   with its conditions discharged, and the result normalized; within the
   part of the result that came from the equation's right side, the same
   equation is not applied again (so that an equation whose right side
   contains its left side, such as a completion axiom or commutativity,
   does not loop; `:rewrite*` keeps rewriting to a fixed point).

When the opening normal forms of two sides are compared and differ, they
are computed again with every opening kept, whether or not the `IF`s it
brought in are decided, and compared once more.

A test `c` is **decided true** when it is a quoted constant other than
`'NIL`, a hypothesis in scope or a conjunct of one, the previous fact's
literal (its other literals being covered), or an instance of a literal
of one of `R ...`, or of a conjunct of such a literal, whose other
literals are covered. It is **decided false** when it is `'NIL`, is
itself covered (`(not c)` is a hypothesis in scope or a conjunct of
one), or its negation is the previous fact's literal or an instance of a
literal of one of `R ...`, or of a conjunct of such a literal, whose
other literals are covered.

**Where normal forms are compared.** Two sides `a` and `b` are
compared at their **common place**, the deepest position that holds
every difference between them: the normal forms of the subterms of `a`
and `b` there must be equal. If they are not, the next enclosing
position is tried, and so on up to the whole terms. The compiler writes
the rewrites that take the subterm of `a` to the common form, then those
that take the subterm of `b` there, reversed (rule 9 for rule 5 and the
reverse).

**Evaluation** applies to a term with no variables: primitives are
computed (rule 7 of the kernel); a call of a defined function is
opened and its `IF` tests are evaluated.

**Propositional closure** takes as atoms the maximal subterms that are
not calls of `IF`, `NOT` or `IMPLIES`, nor quoted constants; with at
most 8 distinct atoms, it decides by case splits on the atoms, in order
of first occurrence, whether the step's clause follows from the clauses
of `R ...` and the hypotheses. With more than 8, in the second attempt
at a step (section 7.9), it decides the same for the part of the
problem that the stated formula **reaches**: the
literals of the clause and the references whose atoms are joined to
the formula's by a chain of shared atoms, the formula being replaced by
its clause form when it is an implication, and its conclusion being
where the chain starts. That part's clause is included in the step's
clause. More than 8 atoms in that part is an error of class `bound`.

**Ambiguity.** When the term after a step is written `?` (section 12.3),
the places of a `:rewrite` are the subterms of the term before that
match an equation; more than one is an error of class `ambiguous`
unless the step ends with `:all`, which rewrites every one.

**The bound.** The work of a step is counted in **units**: one for
each attempt to match a pattern against a term, and, for each rewrite,
the size of the term it builds plus the length of its path. A step whose
procedures exceed 100,000 units is an error of class `bound`. No timer
is ever used. Counting the terms built as well as the matches keeps a
looping procedure within memory, since a loop that builds ever larger
terms may make few matches (section 7.8).

### 7.6 Holes

`:gap` justifies nothing: the step is a hole. A text with a hole
compiles as described in section 12.3.

### 7.7 The default justification

A step justified by references `(R1 ... Rn)`, by one reference, or with
no `:by` (no references), is proved by the first of these procedures
that succeeds, tried in this order. The **listed facts** are the
references; the listed **definitions** among them (references whose
clause is a definition's equation) are opened by the normal forms, and
the others serve as equations and as evidence for tests and conditions.
The previous fact is used for `hence`, `thus` and a chain link.

1. **Instance** (section 7.4, way 1), with each listed fact in order.
2. **Normal forms.** For an equation `(equal u v)`: join `u` to `v` by
   one-step rewrites with the listed facts' equations (section 7.2);
   failing that, compare their opening normal forms with the listed
   definitions and equations (section 7.5); failing that, their forms by
   the evaluation of primitives on constants. For another formula: a
   rewritten fact (section 7.4, way 4), with the previous fact first and
   then the listed facts that are not definitions.
3. **Modus ponens** (section 7.4, way 2), with each listed fact in
   order.
4. **Conjunct** (section 7.4, way 3) of a hypothesis in scope, of the
   previous fact or of a listed fact, each opened at its top with the
   listed definitions.
5. **Propositional closure** (section 7.5) with the listed facts and the
   previous fact.

A chain link `Ti = Ti+1` first tries procedure 2 on the chain itself, at
the place of `Ti`; otherwise its equation `(equal Ti Ti+1)` is proved as
a step by procedures 1 to 5 and rewrites the chain.

If none of these succeeds and the step lists references, the references
are then used directly: for an equation step, the one-step rewrites of
section 7.2, then the ways of section 7.4 with the first reference as
the fact, in the order instance, modus ponens, conjunct, rewritten
fact; for another step, those four ways in that order; for a chain link,
the rewrites of section 7.2. The default thus never proves less than its
references would by themselves. If these fail too, the report is the
default's. If no procedure
succeeds, the error class is `justification` (the report names the
stated formula and, for an equation, the terms the normal forms
reached, and should name any condition of a listed equation that was
not discharged); a step that exceeds the bound is an error of class
`bound`. The class `condition` is reported by the named procedures,
which try nothing else.

None of these procedures introduces a term that is absent from the
step, its hypotheses and its listed facts, and each instantiates a fact
only by matching it against terms already present. The default is
bounded by the count of section 7.5, never by time.

### 7.8 The bound in the tests

Two groups of the conformance tests (`structured/tests/run.sh`) show
the bound at work from both sides.

- Every step of the four examples of `structured/examples/` names only
  facts, or nothing, so the default justification proves each of them,
  within the bound; the group `example` compiles each example and checks
  the output with the compiled checker.
- `structured/tests/fail/bound-rewrite-star.structured` asks `:rewrite*`
  for a normal form with commutativity alone, which never ends; the
  compiler stops at the bound and reports the class `bound` at that
  step.

### 7.9 The second attempt

A step, a chain step or a chain link whose justification fails, with
errors of class `justification`, `condition`, `bound` or `fit` only, is
justified once more in the **extended** way (a chain step as a whole,
with each of its links), and the second attempt's proof stands if it
succeeds; otherwise the first attempt's reports do. A step that the first attempt
proves is never attempted again, so the extended way never changes the
proof of such a step. In the extended way:

1. the opening and rewrite normal forms also rewrite a variable, with
   the equations of the hypotheses and labels listed, and of the
   previous fact, whose left side is that variable, so that a
   hypothesis `(EQUAL A B)` carries `(P A)` to `(P B)`;
2. the opening normal form opens every **equality test**, a function
   of two formals whose body is the `EQUAL` of them, such as `EQ`, `EQL`
   and `=`, so that a test `(EQ X 'K)` is decided by evidence for
   `(EQUAL X 'K)`, and takes `(EQUAL X X)` to `'T` by the ground clause
   `equal-same`;
3. a one-step rewrite whose result differs from the stated term only by
   lambda applications, and two terms that cannot otherwise be joined,
   such as two applications of one `LAMBDA` whose arguments do not
   join, are compared by their beta normal forms (section 6.2), with the
   equations' sides reduced too, so that a `LET` may bind other names
   than a definition's, in either direction;
4. a condition that is a negation `(NOT X)`, whose literal stands as
   `(NOT (NOT X))`, is cut away by the evidence `(NOT X)`;
5. propositional closure decides the part of a problem of more than 8
   atoms that its formula reaches (section 7.5).

## 8. Chains

A chain `(calc T0 R1 J1 T1 ... Rn Jn Tn)` states `(R T0 Tn)`:

| Relations of the links | Stated formula `(R T0 Tn)` |
|---|---|
| all `=` | `(EQUAL T0 Tn)` |
| `=` and `==>` | the clause `(Tn (NOT T0))`, that is `(IMPLIES T0 Tn)` |
| `=` and `<==` | the clause `(T0 (NOT Tn))`, that is `(IMPLIES Tn T0)` |
| `=` with `<` or `<=` | `(Ri T0 Tn)` composed by `transitivity` declarations |

`==>` and `<==` may not occur in the same chain. In a chain of formulas,
an `=` link joins two formulas as an equation step does.

A `==>` link from `Ti` to `Ti+1` with references `(R ...)` is justified
when `Ti+1` follows from `Ti` by modus ponens with `R` (section 7.4,
way 2, with `Ti` as an extra hypothesis), or by `(:congruence)`.

For order relations, a declaration `(transitivity R1 R2 R FACT)`, where
`FACT`'s clause form is `((R x z) (NOT (R1 x y)) (NOT (R2 y z)))`,
composes adjacent links; an `=` link in an order chain needs none. A
chain whose relations no declaration composes is an error of class
`justification`.

## 9. Induction and termination

### 9.1 The scheme

`(induct (FN V1 ... Vk) [:measure M] [:by J] CASES...)` proves a
statement by rule 8 of the kernel, following the recursion of the
definition of `FN`. It must be the only step of a `proof` or `lemma`
block. The formula `PHI` of the induction is the statement's formula
itself, whether or not it is an implication: for a theorem
`(implies H C)` it is `(IMPLIES H C)`, a goal of one literal, even
though the block's goal, its clause form, has several. The `Vi` are distinct variables,
the actuals of the formals of `FN`. The compiler takes from `FN`'s
definition its recursive calls and the rulers of each (the tests that
govern it, as the checker's termination walk records them, under the
ruler-extenders that the definition declares, none when it declares
none: `spec/logic.md`, section 6), and replaces the formals by the
`Vi`. So a call in the test of an `IF` is ruled by the tests of the
`IF`s around it inside that test when `IF` extends the rulers, and a
call in a `LAMBDA`'s actual is recorded once, from the actual, however
often its formal occurs in the body.

- The **measure** is `M` if given, otherwise the measure of the
  `termination` form of `FN` in this text, otherwise
  `(acl2-count V1)`.
- Each recursive call gives a **substitution** of its actuals for the
  `Vi`; the calls are taken in the order of the walk, a call before the
  calls in its arguments, and a call that a case governs is taken once
  however often it occurs.
- A case never repeats a test or holds a test and its negation: where
  the walk meets a test already decided on the way to a call, the call
  stands in the branch that the test takes there.
- The **cases** are the distinct conjunctions of rulers, in order of
  first occurrence, each with the calls it governs, and a **base case**
  whose formula is the negation of the disjunction of all of them.

The `case` forms must state these cases in this order, the base case
first, with the case formula written as the scheme gives it after
translation (for a single ruler `R`, the base case is `(not R)`).
Otherwise the error class is `induction`.

**Each case block proves the statement's goal**, the clause form of
`PHI`, as a block of its own: it may begin by assuming the statement's
hypotheses (`(assume h H)` for a theorem `(implies H C)`), and must end
in a step whose sequent, with those assumptions, is that goal
(section 6.2). The case formula and the induction hypotheses are
hypotheses in scope too, but they are not part of that comparison. The
compiler bridges each case's clause to `PHI` inside the case (section
11.3), leaving the case formula's negation and the induction
hypotheses' literals, and merges the cases (section 11.4). For a
`lemma`, whose goal is a clause, it then turns the conclusion `(PHI)`
into the clause by the elimination bridge.

### 9.2 Induction hypotheses

A step case must `assume` one induction hypothesis for each call it
governs, in order: `PHI` with that call's substitution applied, for an
implication `(implies H/s C/s)` (class `induction` otherwise). Such a
hypothesis is used like any other: as an equation when `PHI` is one,
and by modus ponens when it is an implication, since its label denotes
its clause form (section 7.1). The statement's hypotheses at the call,
`H/s`, are then proved as steps of the case. Each formula a case
assumes must be either the next induction hypothesis, in order, or a
hypothesis of the statement; any other, and a missing induction
hypothesis, is an error of class `induction` at that `assume` step. For each, the compiler needs the
measure's decrease under the case's rulers. When the measure is
`(acl2-count V)` and the call replaces `V` by `(car V)` or `(cdr V)`
under the ruler `(consp V)`, the ground clauses `"built-in-clause-2"`
and `"built-in-clause-3"` give it. Otherwise the `:by J`
of the `induct` must give, for each call, a fact whose clause is the
decrease `(O< M/s M)` with negated rulers; else the error class is
`induction`. The facts are tried as cited, then the ground clauses,
then, for a theorem stated as an implication, its clause form (section
7.1). Failing all of these, a ruler that is a conjunction may be
negated in the fact's clause by the negations of some of its
conjuncts, each ruler whole or so, from which the compiler makes the
ruler's negation.

### 9.3 Termination

`(termination FN :measure M BODY)` proves the measure conjectures of
the recursive definition `FN`, in the checker's order (`spec/logic.md`,
section 6). With `:by (REF ...)`, when `M` is `(acl2-count V)` for a
formal `V` and every reference is a ground fact, the compiler writes a
count certificate `(c ...)` citing them. Otherwise it writes a `by`
entry whose measure is the term `M`, and proves the obligations in
order: with `:by J`, each of them by `J`; with a block of steps, the
block is divided at its `show`, `thus` and `calc` steps, and the `I`-th
of these, with every step before it in scope, proves the `I`-th
obligation.

## 10. The prelude

`structured/prelude/prelude.statements` holds twelve theorems in ACL2
syntax and `structured/prelude/prelude.proofs` their kernel proofs. The
proofs also introduce the clause lemmas that compiled proofs cite. A
clause of several literals cannot be a theorem's formula, since `OR`
is a macro of ACL2 and not a function, so no term of ACL2 Core is
headed by it (`spec/language.md`, section 5); each such clause is a
`lemma` entry, placed before the theorem it supports.

| Fact | Kind | Clause |
|---|---|---|
| `SP-TRUE` | theorem | `('T)` |
| `SP-NOT-NIL` | theorem | `((NOT 'NIL))` |
| `SP-IF-SAME` | theorem | `((EQUAL (IF X Y Y) Y))` |
| `SP-XM` | lemma | `((NOT X) X)` |
| `SP-IFT` | lemma | `((EQUAL (IF X Y Z) Y) (NOT X))` |
| `SP-IFF` | lemma | `((EQUAL (IF X Y Z) Z) X)` |
| `SP-AND-L` | lemma | `((NOT (IF X Y 'NIL)) X)` |
| `SP-AND-R` | lemma | `((NOT (IF X Y 'NIL)) Y)` |
| `SP-AND-I` | lemma | `((IF X Y 'NIL) (NOT X) (NOT Y))` |
| `SP-IMPL-1` | lemma | `((IMPLIES X Q) X)` |
| `SP-IMPL-2` | lemma | `((IMPLIES P Q) (NOT Q))` |
| `SP-MP` | lemma | `((NOT (IMPLIES P Q)) (NOT P) Q)` |

The theorems `SP-EXCLUDED-MIDDLE`, `SP-IF-TRUE`, `SP-IF-FALSE`,
`SP-AND-ELIM-LEFT`, `SP-AND-ELIM-RIGHT`, `SP-AND-INTRO`,
`SP-IMPLIES-WHEN-NOT`, `SP-IMPLIES-WHEN-TRUE` and `SP-MODUS-PONENS`
state the lemmas as ACL2 formulas. The prelude is the first book of
every development that uses the language: its statements come first in
the statements input and its proofs first in the proofs input. (The
library input cannot hold it when the checker runs with a startup
audit, where that input is ACL2's own initialization.)

## 11. Compilation

### 11.1 The output

For each statement of the book with obligations, in order, the output
holds the local entries it uses that were not emitted before (section
5), then the statement's entry: a `by` entry, a `c` entry for a
termination proved by ground facts, or `(skip)` for a statement whose
proof has a hole. A statement without obligations takes no entry.

### 11.2 Constructions

Every kernel deduction the compiler writes comes from one of these
constructions, each built by one function of the compiler
(`structured/src/builders.lisp`), so that a later kernel rule changes
one construction only.

| Construction | Kernel deductions |
|---|---|
| Cite | A fact by name or ground index; rule 12 or 2 for an instance |
| Reflexivity | `(1 T)` |
| Rewrite | Rule 5 (forward) or 9 (backward) at the path of the joined place, with the equation's literal index |
| Beta | `(5 (6 REF) Q PATH)` |
| Open | Cite the definition, rewrite, and one beta per `LAMBDA` level |
| Decide an `IF` | Rewrite with an instance of `SP-IFT` or `SP-IFF`, then cut the side literal against its evidence, or keep it when it is covered; for a test `'NIL`, the ground clause `if-nil`; for another constant test `c`, `if-non-nil`, whose side literal `(EQUAL c 'NIL)` rule 7 computes to `'NIL` |
| Hypothesis as an equation | `(12 SP-XM E)`, whose literal 2 is the equation and literal 1 its negated hypothesis |
| Cut | Rule 4 or 10 |
| Double negation | `(10 (12 SP-XM (NOT X)) Q 2 J)`: the literal `X` becomes `(NOT (NOT X))` |
| Case merge | A cut of the clause with `T` against the clause with `(NOT T)` |
| Induction hypothesis | Section 11.4 |
| Induction | `(8 P Q PHI M SS)` |
| Bridges | Section 11.3 |
| Evaluation | `(7 T)` per primitive call, with Open and Decide for defined functions |

The compiler computes every conclusion with the checker's own
functions (`APPLY-RULE` and those it calls), so its clauses are the
checker's by construction.

### 11.3 The bridges

**In.** A `proof` block ends in a clause included in the clause form of
its theorem's formula `(IMPLIES (AND H1 ... Hn) C)`. The compiler turns
it into the formula: for each `Hi` of the form `(NOT X)`, a double
negation of the literal `X`; for each conjunction `(IF L R 'NIL)` of
the hypothesis, innermost first, a cut of an instance of `SP-AND-L`
against `(NOT L)` and of `SP-AND-R` against `(NOT R)`, leaving
`(NOT (IF L R 'NIL))`; then a cut of an instance of `SP-IMPL-2` against
`C` and of `SP-IMPL-1` against `(NOT H)`, where `H` is the whole
hypothesis. A theorem whose formula is not an implication needs no
bridge. A `lemma`'s literals are its clause form, so it needs none.

**Out.** A reference to a fact whose formula is `(IMPLIES A C)` uses
its clause form: `(10 SP-MP FACT)` gives `(C (NOT A))`, and a cut with
an instance of `SP-AND-I` splits each conjunction of `A`.

### 11.4 Induction

For a substitution `s` with measure `M`, let `D` be `(O< M/s M)`, `IH`
the formula `PHI/s` and `IC` the term `(IF D IH 'T)`; rule 8's case
literal is `(NOT IC)`. The compiler cuts the decrease clause
`(D ¬RULERS)` against `((EQUAL IC IH) (NOT D))`, an instance of
`SP-IFT`, and rewrites `IC` to `IH` in `(12 SP-XM IC)`. The result
`((NOT IC) IH ¬RULERS)` is the induction hypothesis as an equation whose
literal `(NOT IC)` is rule 8's case literal. When `IH` is an
implication, its use by modus ponens goes through the elimination
bridge, with `(NOT IC)` in place of the hypothesis's negation. Each case
block's clause is bridged to `PHI` (section 11.3), its other literals
staying; the clauses are merged on their rulers by case merges, and
give rule 8's second premise; its first is `(O-P M)`, the ground clause
`"built-in-clause-1"` for `ACL2-COUNT`.

### 11.5 Emission

The output must be text that the checker reads (`spec/formats.md`,
sections 1 and 2): every symbol written in upper case with its package
or bare in the current package, `(QUOTE X)` for every constant, and no
whitespace or comment directly after an opening parenthesis or before a
closing one. In addition the compiler:

- nests a deduction used once inside the deduction that uses it, and
  keeps outer a deduction used more than once;
- counts relative indices over outer deductions only;
- writes a term operand as a term reference `(P L J ...)` when that is
  shorter and the term occurs in the goal or an earlier outer
  conclusion;
- writes rule 10 when the negative literal is in the first premise and
  rule 9 for a backward rewrite;
- omits an instantiation that the following rule's own match makes.

## 12. Commands, modes and holes

### 12.1 Commands

From the root of the repository:

```sh
sh structured/build.sh
sh structured/compile.sh [--startup-audit] [--steps] [--trace] [--check] [--macros MACROS] LIBRARY STATEMENTS SOURCE [LIBRARY-PROOFS]
```

`build.sh` builds the compiler under `build/structured/`. In
`compile.sh`, `LIBRARY` and `LIBRARY-PROOFS` are the checker's library
inputs, `STATEMENTS` the book's own statements (the prelude is always
included before them, and they must not repeat it), `SOURCE` the
structured proofs text, and `MACROS` the books' macro definitions
(section 4.1).

- **Standard output** is the kernel proofs text of `STATEMENTS`, not of
  the prelude.
- **Standard error** holds the error reports (section 13); with
  `--trace`, the clause after each step, as a sequent in the language's
  syntax; with `--check`, a last line `check: VERDICT`, the compiled
  checker's verdict on `LIBRARY`, the prelude's statements followed by
  `STATEMENTS`, the prelude's proofs followed by the output, and
  `LIBRARY-PROOFS`, with `--startup-audit` passed on.
- **Exit status** 0 when no error was reported and, with `--check`, the
  verdict is `accepted` or `provisional ...`; 1 otherwise; 2 for a
  misuse of the command, or when the compiler cannot run at all, as
  when it cannot be started. The
  working files are made in `build/structured/`, or in `BOYMOO_SCRATCH`
  when it is set, or, when that folder cannot be written, in the
  system's temporary space.

When errors are reported, the output is still a complete proofs text,
so that the checker can check the rest: a statement whose proof has an
error, or uses a local `lemma` or `define` that has one, takes `(skip)`,
and a local form with an error is left out.

### 12.2 The step mode

With `--steps`, each step's clause is its own `lemma` entry, named
`PROOF/PATH` with the step's path (section 13.2), and the statement's
entry is built from these lemmas. The checker's verdict
`rejected proofs N` then names the failing step's form. The output is
larger; normal output is one compact entry per statement.

### 12.3 Holes and drafts

A step justified by `:gap` is a **hole**. A proof with a hole is
compiled in the step mode, with these changes: the hole's step is a
`lemma` of its clause and one more literal `(NOT C)`, where `C` is its
stated formula, proved from `SP-XM`; every later step of the proof
carries `(NOT C)` as one more literal; and the statement's entry is
`(skip)`. The checker then checks every finished step, the verdict is
`provisional skipped 1 ...` for each such statement, and a hole cannot
pass as a fact. In an `induct`, whose rule cannot carry the holes'
literals, the cases are bridged and merged on their rulers as section
11.4 says, each first given its ruler literal so that none is dropped,
and rule 8 is not applied: the statement is skipped, and the finished
steps of every case are checked. The compiler reports each hole, with
class `hole` and the clause still to prove written as a step of the
language.

In a draft, the term after a `calc` relation may be written `?`; the
compiler reports, with class `hole`, the term its justification
reaches, to be pasted into the text, and treats the link as a hole;
the statement is skipped. Every finished step of a proof with holes is
written as a lemma and checked, whether or not a later step uses it,
as in the step mode.

Committed texts contain no holes; a theorem not yet proved is skipped
whole, as the kernel format allows.

## 13. Errors

### 13.1 Classes

| Class | When |
|---|---|
| `syntax` | A form or token the language does not have; a malformed construct |
| `name` | An unknown function, fact or label; a label that is reserved or repeats one in scope; a missing prelude fact |
| `pairing` | A `proof` or `termination` for no statement, twice for one, or missing for a statement with obligations |
| `fit` | A step's computed clause is not included in its meaning; a block's last sequent is not its goal |
| `justification` | Neither the default justification nor the named procedure proves the step; two terms cannot be joined |
| `ambiguous` | An instance or a rewrite place is not unique |
| `condition` | A condition of a conditional equation is not discharged |
| `induction` | The cases or hypotheses are not those of the scheme; a measure decrease is missing |
| `bound` | A step exceeded 100,000 units of work (section 7.5), or propositional closure has more than 8 atoms |
| `budget` | A compiled entry would exceed the checker's room of 2^26 (`spec/formats.md`, section 8) and cannot be split |
| `fault` | The compiler's own proof does not reach the goal of its entry: a fault of the compiler, not of the text |

`hole` is reported like an error but is not one: a text whose only
reports are holes compiles, with exit status 0.

### 13.2 Reports

Each report is a line

```
SOURCE:LINE: CLASS: PROOF PATH[ (LABEL)]: MESSAGE
```

followed by indented lines. `SOURCE` is the source file's name as given
to `compile.sh`, and `LINE` the line of the part at fault: the link of a
chain that fails, the term or token that is wrong, and otherwise the
step's first line.
The indented lines give the step's goal as a sequent in the
language's syntax, the facts in scope by name, and for a failed join the
two terms that could not be joined. `PROOF` is the name of the `proof`,
`lemma` or `termination` form. `PATH` locates the step: steps are
numbered from 1 within their block; a step inside a `case` of a
`cases` or `induct` step is written `S.C.T` (step `S`, case `C`, step
`T` in that case), and so on for deeper blocks; link `K` of a `calc` is
written with `/K` after the step's path. So `app-assoc 1.2.2/3` is the
third link of the chain that is step 2 of case 2 of step 1. Errors
outside a proof are reported with `-` for `PROOF` and `0` for `PATH`;
those about a whole `proof`, `lemma` or `termination` form (pairing,
for instance) use its name and the path `0`.

After a failed step the compiler assumes its stated result and goes on,
so one run reports every failing step, in source order.

## 14. Rationale

| Decision | Alternative not taken | Reason |
|---|---|---|
| A frame of steps that state their results; procedures only as the justification of one step | A tactic script as the frame | A writer without an interactive state, human or machine, sees every intermediate result; failures stay local to the step; one language rather than two modes |
| Isar's meanings: `hence` and `thus` are `have` and `show` using the previous fact | Mizar's meanings | One system's meanings, which follow one rule |
| Chains in the line format of Dijkstra's EWD999 | Lean's nested `calc` | Each intermediate term is written once; the place of a rewrite is where two lines differ |
| The author writes no paths, positions or indices | Paths as in the kernel | The compiler finds every place by joining stated terms (section 7.2) |
| One form `(NOT H)` of a false hypothesis | Also `(EQUAL H 'NIL)` | Inclusion is syntactic, so two forms of one hypothesis fail to close |
| Clause form with the conclusion first | Hypotheses first | A rewrite with a conditional fact then uses the default literal index 1 |
| One prelude book, included first | Helper lemmas in each proofs text | A lemma's name must be new in the whole input, so copies in two books clash when the books are joined |
| Conclusions computed by the checker's functions; a small emitter of the compiler's own | The prover's step representation and writer | One model of the rules, the checker's; one representation of terms |
| One builder per kernel construction | Rules written where needed | A larger kernel rule, once admitted, changes one builder |
| Proofs paired with statements by name | By order | Order is fragile when statements are added |
| No timer, a count of match attempts | A time limit | Acceptance must not depend on the machine |
| A default justification of five fixed procedures, bounded by 100,000 units of work | A stronger search, or none | It proves every step of the examples from the facts they name, and stops a loop at the bound (section 7.8); anything stronger would be a second prover |
| No proof schemas | Parameterised templates or macros | The compiler runs no code of the author's; the most repeated hand proof in practice, the theorem a `defun-sk` needs, is one line (`structured/examples/witness.structured`) |
| Holes only in drafts | Holes in committed text | The verdict already counts skipped theorems |

Declarative proof suits abstract arguments and procedural proof large
concrete computations (Harrison 1996). The language answers the second
case in three ways, all in `structured/examples/periods.structured`: a
chain may cross a large computation in one link justified by a
procedure, stating only its ends; `abbrev` names the repeated parts of
a large term; and in a draft `?` lets the compiler supply a term.

## 15. Works cited

- E. W. Dijkstra, "Our proof format", EWD999, 1987.
  https://www.cs.utexas.edu/~EWD/ewd09xx/EWD999.PDF
- M. Wenzel, "Isar: a generic interpretative approach to readable
  formal proof documents", TPHOLs 1999, LNCS 1690.
- F. Wiedijk, "A synthesis of the procedural and declarative styles of
  interactive theorem proving", Logical Methods in Computer Science
  8(1), 2012. https://arxiv.org/abs/1201.3601
- J. Harrison, "Proof style", TYPES 1996, LNCS 1512, 1998.
  https://www.cl.cam.ac.uk/~jrh13/papers/style.html
- J. Davis, "A self-verifying theorem prover" (Milawa), PhD thesis,
  University of Texas at Austin, 2009.
- A. T. Walter, A. Kumar and P. Manolios, "Calculational proofs in
  ACL2s", 2023. https://arxiv.org/abs/2307.12224
