# What the compiler's check guarantees

Kestrel compiles ACL2 Core, the plain form of ACL2's Lisp, to modules. A
module is a text of instructions for a register machine.
[`KC-COMPILE`](../../compiler/check.lisp) is the compiler. It first checks the
program text with `KC-FAULT`. If that finds a fault, it returns a message that
says what is wrong. Otherwise it returns a module.

What a program does and what a module does are both defined in ACL2's logic.
This folder proves that the two definitions agree: **if a text passes the
check, and the program in it returns a string or refuses on some input, then
the module does the same on that input.** The statements are ACL2 theorems,
and Boymoo's checker verifies their proofs.

## The theorem

```lisp
(defthm KC-CORRECT
  (IMPLIES (IF (KC-FAULT S) (QUOTE NIL) (CONSP (KCF-SOURCE S X)))
           (EQUAL (KUM-IR (KC-COMPILE S) X) (KCF-SOURCE S X)))
  KEYWORD::RULE-CLASSES NIL)
```

S is the program text and X the input. The theorem holds for all S and X.

- `(KC-FAULT S)` is `NIL` when the text passes the check.
- `(KCF-SOURCE S X)` is the outcome of the program. It is the pair
  `(T . string)` when the program returns that string, and the pair
  `(NIL . NIL)` when it refuses: an operation fails, or the value at the end
  is no string. It is the atom `NIL` when no evaluation, however deep, comes
  to either.
- `(KUM-IR M X)` is the outcome of the module M in the same form, found from
  its instructions.

## How to read it

**Symbols are made by ACL2's packages.** Both sides make symbols with ACL2's
own functions, so they find them in the packages of the ACL2 in which the
theorem is read. They use the packages that the text declares, or the module
lists, only for questions such as what a package imports. `vm/compile.sh` puts
ACL2's library in front of every program, and with it the declarations of
ACL2's own packages. For a package that the program adds, a reader has to
assume that ACL2 has it too, with the same imports. The theorem does not state
this assumption, and nothing here checks it. Say that a program declares a
package `FOO` that imports `CAR`, and makes a symbol from the string `"CAR"`
in it. The module gives `COMMON-LISP::CAR`, as ACL2 does after that
declaration. In an ACL2 whose `FOO` imports nothing, both sides of the theorem
give `FOO::CAR`. A text without the library can also declare the package
`ACL2` otherwise than ACL2 does, and pass. By `vm/SPEC.md` a module that makes
a symbol from a string looks it up in its own package records. For such a text
it can find another symbol than the theorem speaks of.

**Both sides share some rules, and a mistake in those can stay unseen.**
Reading and evaluating the source uses 29 functions of the compiler
itself:

- to read the text: `KC-SKIP`, `KC-SPACE`, `KC-THROUGH`, `KC-SPAN`, `KC-PART`,
  `KC-ATOM`, `KC-KEYWORD`, `KC-ELEMENTS`, `KC-BUDGET`;
- to read and write names and strings: `KC-NAME`, `KC-DECODE`, `KC-UNESCAPE`,
  `KC-UNQUOTE`, `KC-SPELL`, `KC-BARS`;
- to store packages and look names up in a table: `KC-PACKAGE`, `KC-IMPORTS`,
  `KC-GET`, `KC-PUT`, `KC-INDEX`, `KC-PATH`, `KC-HASH`;
- to expand `LET`, `MV` and `MV-LET` into simpler forms: `KC-LET`, `KC-APPLY`,
  `KC-VALUES`, `KC-PROJECT`, `KC-DECIMAL`, `KC-PLACES`;
- to choose the operation for a built-in function: `KC-OP`.

To number the functions of a program, it also runs the compiler's own search
for them, which uses 27 more. And both sides use the same definitions of the
operations, such as `CONS` and `BINARY-+`, of the outcomes, and of how a
symbol or a number is made from its parts. If one of these rules were wrong,
both sides could be wrong alike, and `KC-CORRECT` could still hold. This
folder rests on a first book, a collection of definitions and theorems about
the compiler ([its README](../reader/README.md)). For some of the shared rules
it has a second description that does not use the compiler: how comments and
strings are read, what a table gives for a name, which digits stand for a
number. For others, such as the expansion of `MV` into calls of `CONS`, there
is none.

**A built-in function means what its instructions do.** `LENGTH` is one. No
text that passes can define it otherwise: primitives cannot be defined, and a
definition of one of the 19 library functions in `*KC-INSTRUCTIONS*` must have
the variables and the body that stand there, which are ACL2's. A text without
the library cannot define any function of the library, so not `LEN` either,
which that body of `LENGTH` calls. But the check believes the constant
`ACL2::*BOYMOO-INITIAL-NAMES*`, which the library gives: where a text has it,
the library is taken to be there. So a text that gives this constant itself
can define `LEN` in its own way, and `LENGTH` takes no notice of that.
The same applies to the helpers `STRING<-L` and `CHAR<` of `STRING<`.
In the input that `vm/compile.sh` gives the compiler, the library defines
these helpers before the program, and the check refuses a second definition.

[The string theorems](strings.statements) follow the names through
`KC-OP` to the answers of the evaluator. They apply to all arguments.
By `KQA-PRIMITIVE`, once those arguments are values, one level of
evaluation suffices for a call without a body in the user directory.
`KQX-APPEND` and `KQX-JOIN` give the characters of the two strings or
of the strings along a list, in order. A nonstring contributes no
characters and a final atom ends the list. `KQX-START` and `KQX-STEP`
give the rule for `STRING<` from index zero. Equal characters advance
the index. If the first string has the smaller byte or ends before
the second does, the result is the current index, which can be zero.
If the second string has the smaller byte or ends first, or if both
end together, the result is `NIL`.

## The other theorems

```lisp
(defthm KC-ACCEPTS
  (IMPLIES (NOT (KC-FAULT S))
           (EQUAL (CHAR (KC-COMPILE S) (QUOTE 0)) (QUOTE #\k)))
  KEYWORD::RULE-CLASSES NIL)

(defthm KC-REPORTS
  (IMPLIES (KC-FAULT S) (EQUAL (CHAR (KC-COMPILE S) (QUOTE 0)) (QUOTE #\!)))
  KEYWORD::RULE-CLASSES NIL)

(defthm KC-FRAMES
  (IMPLIES (NOT (KC-FAULT S)) (KFW-TABLE (KFI-FUNCTIONS (KC-COMPILE S))))
  KEYWORD::RULE-CLASSES NIL)

(defthm KC-ARITIES
  (IMPLIES (NOT (KC-FAULT S)) (KUM-ARITIES (KC-COMPILE S)))
  KEYWORD::RULE-CLASSES NIL)
```

- `KC-ACCEPTS` and `KC-REPORTS`: the first character tells a module, which
  begins with `k`, from a message, which begins with `!`.
- `KC-FRAMES`: in every function of the module, jumps go forward and stay in
  the function, registers stay within the number that it declares, and the
  last instruction returns, passes control to a function or refuses.
- `KC-ARITIES`: every call and every operation on values has the right number
  of arguments, and the module starts with a function of one argument.

## Where limits stand in the definitions

ACL2's logic admits a recursive function only if it ends for all arguments. So
some definitions count down from a limit, and these theorems say when the
limit is long enough. Each is about texts that pass the check, unless it is
said otherwise.

- **The functions of a program.** `KCF-SOURCE` numbers them with the list
  `KCF-NAMES`, found within `KBT-LIMIT`: three steps for each character of the
  text and seven more. `KCF-COMPLETE` says that the list has the function at
  which the program starts, defined or not. It also has every function that a
  listed one calls, on whatever branch, if the text defines it and it is not
  built in. `KCF-NAMES-ANY` says that longer limits give the same list.
- **Evaluation** has no fixed limit. `KCF-SOURCE` takes the outcome of any
  depth that gives one, and `KQN-DETERMINATE` in the first book says that all
  such depths agree.
- **Four functions of the check**, `KC-PLAIN-END`, `KC-DIGITS-END`,
  `KC-DOTS-END` and `KC-TEXT-FAULT`, can run forever when they start at a
  position such as 1/2. Here each stops at the latest after one step more than
  the text has characters. The theorems `KC-PLAIN-END-EQUATION` and so on say
  that at every natural number each satisfies its own definition in
  `check.lisp`. The check starts at 0 and uses natural numbers only. All other
  functions of the check are the ones in `check.lisp`, as the translator
  writes them, without the setting that keeps them out of ACL2's logic.
- **Four functions of the compiler**, `KC-TARGET`, `KC-TERM`, `KC-ARGS` and
  `KC-FUNCTIONS`, can run forever on arguments that never come from a text
  that passes. The first book defines them with limits. `KZ-EQUATION`,
  `KRU-TERM-EQUATION`, `KRU-ARGS-EQUATION` and `KRU-FUNCTIONS-EQUATION` say
  under which conditions they satisfy their own definitions. `KCF-GIVEN` says
  that a text that passes meets the conditions of the first book's theorem
  `KRU-MAIN`, with `KBT-LIMIT` as the limit. By that theorem, compiling within
  the limit gives what `KC-MAIN` gives.

ACL2's `DEFCHOOSE` names an object with a property, if there is one. Each such
event brings one axiom, which says just that. The first book has 25 of them
and this folder has two. The terms of `KC-CORRECT` rest on four:

- `KRU-BOUND`: limits that suffice for compiling a text. By it the first book
  defines `KC-FUNCTIONS`, and so `KC-COMPILE`. For a text that passes,
  `KRU-MAIN` and `KCF-GIVEN` say that `KBT-LIMIT` gives the same module, and
  no choice is left.
- `KRU-DEPTH`: a depth that suffices to go through the body of a function.
- `KQN-DEPTH`: a depth at which the evaluation of the source ends.
  `KQN-DETERMINATE` says that all such depths give the same outcome.
- `KJE-CHOOSE`: a list of calls, and a depth, with which the run of the module
  can be followed to its end. Only this list is chosen, and every operation is
  computed. `KJE-DETERMINATE` says that all such lists give the same outcome.

The others serve proofs only. The two here, `KBT-BAD-TERM` and `KBT-BAD-ARGS`,
serve one induction.

## Running both sides

`KCF-SOURCE` and `KUM-IR` choose a depth and a list of calls, so they cannot
be run. Two functions without a choice can.

- `(KCF-EVAL H S X)` evaluates the source S on the input X within the depth H,
  or gives `NIL` if that is too little. By `KCF-EVALUATES` any other result is
  that of `KCF-SOURCE`.
- `(KCF-REPLAY H S X M)` follows a run of the module M on X. The source gives
  only the order of the calls and where a refusal ends the run. Every result
  is computed from the rows, constants and packages of M. If `KCF-EVAL` has a
  result within H, then by `KCF-REPLAYS` the run of the module that
  `KC-COMPILE` returns has the same.

Both theorems are about texts that pass the check. These tests compile the two
functions from the accepted book and compare them with executables:

```sh
python3 -B vm/proofs/reader/test-evaluation.py
python3 -B vm/proofs/answers/test-primitives.py
```

On 2026-12-24 both passed. The first takes 16 small Core programs, with nested
calls, recursion, package access, lambdas, several values, string operations,
traps, a nonstring result and a refused primitive. `KCF-EVAL` and
`KCF-REPLAY`, each within a depth of 80, and all targets that ran gave the
expected bytes or refusal. The [second](../answers/README.md#which-calls-can-refuse)
covers all 41 primitives.

## What is not covered

- **A program without an outcome.** If `KCF-SOURCE` is `NIL`, `KC-CORRECT`
  says nothing about what the module does.
- **The machine.** The theorems end at the text of the module. They say
  nothing of machine code, of the runtime, or of time and memory.
  `vm/BACKEND-PROOFS.md` tells what is proved of the back ends and what is
  only proposed.
- **ACL2's judgement of the text.** The check does not prove that a function
  ends, that a theorem holds, or that a function attached to another meets its
  specification. Of a form that gives no code it tests only selected points:
  when `(defthm)`, which states nothing, follows the library, the text passes.
  [COMPILER.md](../../COMPILER.md), "Input contract", tells what the check
  leaves to ACL2. A text can pass that ACL2 refuses, and the theorems hold for
  it as well.

## The command

```sh
sh vm/proofs/reader/used.sh
```

On 2026-12-24 it ended in `accepted`. After the first book come 313 entries
that need a proof. These comprise 197 theorems and 116 recursive definitions,
where functions that call each other count as one. All have a proof.
The only axioms that the two books add besides their definitions are
those of the 27 `DEFCHOOSE` events. To check the theorem count and the
counts of `defchoose` and `defaxiom` in the same run, use these commands.

```sh
awk '$1 == "(defthm" { n++ } END { print n+0 }' build/vm/reader/used/new.statements
awk '$1 == "(defchoose" { c++ }
     $1 == "(defaxiom" { a++ }
     END { print c+0, a+0 }' build/vm/reader/used/integrated.statements
```

The script keeps the first book and uses it again if the records beside
it fit. To make both books from the repository alone, name two new folders.

```sh
KUM_CONTEXT=build/new/first USED_DIR=build/new/used sh vm/proofs/reader/used.sh
```

`vm/DETAILS.md` lists the tools, which must be there already.

## The parts

The script joins these in order. For the four parts marked + the compiled
prover writes the proofs, and the checker checks them like all others. The
language of structured proofs has no form for a group of functions that call
each other, nor for a character. So `definitions.proofs` and
`conclusion.proofs` have five entries in the format of the checker.

| Parts | What they establish |
|---|---|
| +measures, positions, groups, definitions | the functions of the check end, the four with a limit among them |
| walks, ends, text, equations | the four functions with a limit satisfy their own definitions at natural numbers |
| +characters, +numbers | facts about characters, positions and sizes |
| limits | `KBT-LIMIT`, and the depth that going through an object needs |
| source | `KCF-NAMES` and `KCF-SOURCE` |
| chains | the check finds every circle of attachments |
| reading | the document that the reader builds follows the first book's rules for reading, and each event passes `KC-EVENT-FAULT` with what the events before it have left |
| terms, letters, tables, +arith, lists, forms, scope | variables are bound, and arguments are counted |
| data, constants | constants meet the conditions of the compiler |
| literals | the constants and the package records of a text meet conditions under which the first book reads them back from a module |
| strings | the characters returned by `append` and `join`, and the comparison by index for `stringlt` |
| own | a definition of a function in `*KC-INSTRUCTIONS*` is the one that stands there, and nothing with a definition has an attachment |
| worlds | what the check of the events says of the definitions and attachments |
| leads | what a name leads to, the entry above all |
| sizes, texts, bodies, progress, names, queue, finish, primitives, closing, entry | compiling finishes within `KBT-LIMIT`, and finds only the function at which the program starts and functions that the text defines |
| functions | each of these functions meets the conditions of the compiler |
| conclusion | `KC-CORRECT`, `KC-REPORTS`, `KC-ACCEPTS`, `KC-FRAMES`, `KCF-EVALUATES`, `KCF-REPLAYS` |
| complete | `KCF-COMPLETE`, `KCF-NAMES-ANY` |
| signatures, arities | `KC-ARITIES` |

`check-definitions.py` writes the definitions of the check as statements.
`borrow.py` copies the lemmas of the first book that a part cites, under new
names. `join.py` puts the proofs in the order of the statements.
