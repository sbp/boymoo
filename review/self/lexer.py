"""Length proofs for the suffixes returned by the checker's lexer and by
its reader of the next form."""

from descent import Hypotheses, direct_builtin, selector_decrease
from library import CAR, CDR, COUNT, IMPLIES, LEN, X, Y, Z, diff, guards, integer, le, lt
from proof import (
    CONS, CONSP, FALSE, LESS, NOT, ORDINAL_LESS, RESULT, TRUE, compound, is_call,
    ite, neg, subst, sym, write,
)

SKIP, PLAIN, QUOTED, PART, SYMBOL_REST, BARE, SHARP, ATOM, NEXT, REMAIN, CORE_NEXT, CORE_REMAIN = (
    sym(name, "BOYMOO")
    for name in ("SKIP-SPACE", "LEX-PLAIN", "LEX-QUOTED", "LEX-PART", "LEX-SYMBOL-REST",
                 "LEX-BARE", "LEX-SHARP", "LEX-ATOM", "NEXT-FORM", "FORMS-REMAIN-P",
                 "NEXT-CORE-FORM", "CORE-FORMS-REMAIN-P")
)
SPACE = sym("SPACE-CHAR-P", "BOYMOO")
# The rest of the input that a result carries is reached from the result
# by the selectors of the first field, innermost first. Its length is
# bounded by that of the suffix reached by the second number of cdrs of
# the first argument. SKIP-SPACE returns the rest itself. For a symbol
# continuation and a bare symbol, the first argument is a part and the
# input suffix is its last field. NEXT-FORM returns the forms after the
# one it reads, which are at most the cdr of its forms.
FIELDS = {SKIP: ((), 0), PLAIN: ((CDR,), 0), QUOTED: ((CDR, CDR), 0),
          PART: ((CDR, CDR), 0), SYMBOL_REST: ((CDR,), 2), BARE: ((CDR,), 2),
          SHARP: ((CDR,), 0), ATOM: ((CDR,), 0), NEXT: ((CDR, CAR), 1),
          CORE_NEXT: ((CDR, CAR), 1)}
# These never lengthen the rest, and the others shorten it.
WEAK = {SKIP, PLAIN, BARE, NEXT, CORE_NEXT}
# These can return nil, and the bound holds when they do not.
GUARDED = set(FIELDS) - {SKIP, PLAIN, NEXT, CORE_NEXT}


def tail(term, n=1):
    for _ in range(n):
        term = CDR, term
    return term


def select(term, path):
    for head in path:
        term = head, term
    return term


def lexed_call(term):
    """The call of FIELDS whose rest TERM is, or None."""
    peeled = ()
    while True:
        if compound(term) and term[0] in FIELDS and FIELDS[term[0]][0] == peeled:
            return term
        if not (is_call(term, CDR) or is_call(term, CAR)):
            return None
        peeled = (term[0],) + peeled
        term = term[1]


def length(term):
    return LEN, term


class LexerProofs:
    def __init__(self, lib):
        self.lib = lib
        self.induction = None

    def cite(self, call, suffix=""):
        name, *args = call
        formals, _ = self.lib.definitions[name]
        lemma = sym("SELF-" + name[2].decode("ascii") + suffix)
        return self.lib.fact(lemma, zip(formals, args))

    def selectors(self, term):
        """Reduce selectors of explicit cons constructions."""
        lib = self.lib
        if term[0] not in (CAR, CDR):
            return None
        head, original = term
        inside = self.selectors(original)
        arg = inside.first[2] if inside else original
        if not is_call(arg, CONS):
            return lib.rewrite(lib.reflexive(term), inside, (1, 2, 1)) if inside else None
        kind = "CAR" if head == CAR else "CDR"
        selected = lib.axiom(kind + "-CONS", *arg[1:])
        if inside:
            selected = lib.chain(lib.rewrite(lib.reflexive(term), inside, (1, 2, 1)), selected)
        return lib.chain(selected, self.selectors(selected.first[2]))

    def replace_endpoint(self, proof, equality, lower):
        """Rewrite one endpoint of an integer length comparison."""
        if proof.first[0] == LESS:
            place = (1, 1 if lower else 2, 1)
        else:
            assert proof.first[0] == NOT and proof.first[1][0] == LESS
            place = (1, 1, 2 if lower else 1, 1)
        return self.lib.tidy(self.lib.rewrite(proof, equality, place))

    def relation(self, rest, source, hypotheses):
        lib = self.lib
        proof = None
        seen = set()
        current = rest
        while current != source:
            if current in seen:
                raise ValueError("Cycle in suffix of " + write(source).decode("latin-1"))
            seen.add(current)
            if current == FALSE:
                smaller, parent = self.nil_shorter(source), source
            else:
                smaller, parent = self.suffix_edge(current, hypotheses)
            if proof is not None:
                proof = lib.compare_chain(proof, smaller)
            else:
                proof = smaller
            current = parent
        if proof is None:
            return lib.cite("WEAK-REFLEXIVE", (length(source),), lib.type_of(length(source)))
        return proof

    def nil_shorter(self, source):
        """Nil is at most as long as anything."""
        lib = self.lib
        zero = lib.cite("NATURAL-NONNEGATIVE", (length(source),), lib.natural(length(source)))
        empty = lib.simplify(length(FALSE), (), (LEN,))
        return lib.tidy(lib.rewrite(zero, lib.symmetric(empty), (1, 1, 2)))

    def consp(self, term, hypotheses):
        """Evidence that TERM is a cons, directly or from a form reader."""
        found = hypotheses.find((CONSP, term))
        if found:
            return found
        for test, holds in hypotheses.tests:
            for reader in (REMAIN, CORE_REMAIN):
                lemma = sym("SELF-" + reader[2].decode("ascii") + "-CONS")
                if holds and is_call(test, reader) and test[1] == term and lemma in self.lib.facts:
                    formals, _ = self.lib.definitions[reader]
                    return self.lib.use(lemma, zip(formals, test[1:]), (hypotheses.require(test),))
        return None

    def suffix_edge(self, rest, hypotheses):
        lib = self.lib
        selected = lexed_call(rest)
        if selected:
            parent = tail(selected[1], FIELDS[selected[0]][1])
            comparison = self.lexed_suffix(selected, hypotheses)
            equation = self.selectors(parent)
            if equation:
                parent = equation.first[2]
                comparison = self.replace_endpoint(comparison, equation, lower=False)
            return comparison, parent
        if is_call(rest, CDR):
            parent = rest[1]
            cons = self.consp(parent, hypotheses)
            if cons:
                return lib.cite("LEN-CDR-LESS", (parent,), cons), parent
            return lib.cite("LEN-CDR-WEAK", (parent,)), parent
        raise ValueError("No suffix bound for " + write(rest).decode("latin-1"))

    def lexed_suffix(self, call, hypotheses):
        lib = self.lib
        function = call[0]
        if self.induction and function == self.induction[0]:
            _, formals, formula, measure, substitutions = self.induction
            bindings = tuple((v, t) for v, t in zip(formals, call[1:]) if v != t)
            sub = dict(bindings)
            if bindings not in substitutions:
                substitutions.append(bindings)
            goal = ORDINAL_LESS, subst(measure, sub), measure
            smaller = direct_builtin(lib, (goal,), hypotheses)
            if smaller is None:
                smaller = selector_decrease(lib, goal, hypotheses)
            ih = ite(goal, subst(formula, sub), TRUE)
            formula_proof = lib.prove_if(lib.assume(ih), smaller)
        elif function == PLAIN:
            started = self.plain_test(call, hypotheses)
            if started:
                return lib.discharge(self.cite(call, "-STRICT"), started)
            return self.cite(call, "-UPPER")
        elif function == SKIP:
            started = self.space_test(call, hypotheses)
            if started:
                source = lib.definitions[SKIP][0][0]
                return lib.use(sym("SELF-SKIP-SPACE-STRICT"), ((source, call[1]),), started)
            return self.cite(call, "-UPPER")
        else:
            formula_proof = self.cite(call, "-UPPER" if function in WEAK else "-STRICT")
        if function not in GUARDED:
            return formula_proof
        return lib.modus_ponens(formula_proof, hypotheses.require(call))

    def plain_test(self, call, hypotheses):
        """Find evidence that the plain scan consumes its first character."""
        lib = self.lib
        opened = lib.unfold(call)
        body = opened.first[2]
        test = body[1]
        evidence = hypotheses.find(test)
        if evidence:
            return evidence
        cons, plain = (hypotheses.find(term) for term in test[1:3])
        if cons and plain:
            return lib.prove(test, (cons, plain))
        if call[2] != FALSE:
            return None
        run = hypotheses.find((CONSP, (CAR, call)))
        if run is None:
            return None
        # With an empty accumulator, the branch that consumes nothing has
        # a nil run. The nonempty run therefore implies the starting test.
        empty = lib.chain(opened, lib.if_false(body))
        run = lib.rewrite(run, empty, (1, 1, 1))
        projection = self.selectors(run.first[1])
        run = lib.rewrite(run, projection, (1, 1))
        run = lib.rewrite(run, lib.compute(run.first, FALSE[1]))
        return lib.front(lib.tidy(run), test)

    def space_test(self, call, hypotheses):
        """Find evidence that whitespace outside a comment starts the text."""
        if call[2] != FALSE:
            return None
        evidence = (hypotheses.find((CONSP, call[1])), hypotheses.find((SPACE, (CAR, call[1]))))
        return evidence if all(evidence) else None

    def implication(self, antecedent, result):
        lib = self.lib
        formula = IMPLIES, antecedent, result.first
        unfolded = lib.unfold(formula)
        yes = lib.chain(unfolded, lib.if_true(unfolded.first[2]))
        yes = lib.chain(yes, lib.select(yes.first[2], result))
        no = lib.chain(unfolded, lib.if_false(unfolded.first[2]))
        return lib.cases(antecedent, lib.true_from_eq(yes), lib.true_from_eq(no))

    def result_branch(self, function, source, value, tests, template):
        lib = self.lib
        if value == FALSE:
            return lib.prove(subst(template, {RESULT: value}), (), (IMPLIES,))
        guarded = function in GUARDED
        nonempty = (lib.assume(value),) if guarded else ()
        hypotheses = Hypotheses(lib, tests, nonempty)
        rest = select(value, FIELDS[function][0])
        equation = self.selectors(rest)
        actual = equation.first[2] if equation else rest
        bound = self.relation(actual, source, hypotheses)
        if function in WEAK and bound.first[0] == LESS:
            bound = lib.as_weak(bound)
        if equation:
            bound = self.replace_endpoint(bound, lib.symmetric(equation), lower=True)
        return self.implication(value, bound) if guarded else bound

    def prove_result(self, function, induct=False):
        lib = self.lib
        formals, _ = lib.definitions[function]
        call = (function,) + formals
        path, offset = FIELDS[function]
        right = tail(formals[0], offset)
        left = select(RESULT, path)
        if function in WEAK:
            template, suffix = le(length(left), length(right)), "-UPPER"
        else:
            template, suffix = lt(length(left), length(right)), "-STRICT"
        if function in GUARDED:
            template = IMPLIES, RESULT, template
        formula = subst(template, {RESULT: call})
        if induct:
            measure = COUNT, formals[0]
            substitutions = []
            self.induction = function, formals, formula, measure, substitutions
        unfolded = lib.unfold(call)

        def leaf(value, tests):
            return self.result_branch(function, right, value, tests, template)

        result = lib.by_value(unfolded.first[2], template, leaf)
        result = lib.rewrite_result(result, lib.symmetric(unfolded), template)
        if induct:
            result = lib.induct(lib.builtin(1, formals[0]), result, formula, measure,
                                tuple(substitutions))
            self.induction = None
        lib.lemma(function[2].decode("ascii") + suffix, formula, result)

    def prove_plain_strict(self):
        lib = self.lib
        formals, _ = lib.definitions[PLAIN]
        call = (PLAIN,) + formals
        equation = lib.unfold(call)
        test, again, _ = equation.first[2][1:]
        hypotheses = Hypotheses(lib, ((test, True),))
        step = self.relation(tail(again), formals[0], hypotheses)
        unfolded = lib.chain(equation, lib.if_true(equation.first[2]))
        step = lib.rewrite(step, lib.symmetric(unfolded), (1, 1, 1, 1))
        goal = lt(length(tail(call)), length(formals[0]))
        lib.lemma("LEX-PLAIN-STRICT", goal, step, neg(test))

    def prove_skip_strict(self):
        """Whitespace outside a comment shortens the text when it starts it.

        The character is a space, a line feed or a semicolon. In each case
        the scan continues on the cdr, and in no other case does a space
        character start the text."""
        lib = self.lib
        source = lib.definitions[SKIP][0][0]
        call = SKIP, source, FALSE
        goal = lt(length(call), length(source))
        first = CAR, source
        (char,), test = lib.definitions[SPACE]
        space, newline, semicolon = (subst(t, {char: first})
                                     for t in (test[1], test[3][1], test[3][3]))
        cons = lib.assume((CONSP, source))
        opened = lib.unfold(call)

        def scan(*signed):
            evidence = (cons,) + tuple(lib.assume(t, holds) for t, holds in signed)
            equation = lib.chain(opened, lib.simplify(opened.first[2], evidence))
            bound = self.relation(equation.first[2], source, Hypotheses(lib, (), (cons,)))
            return lib.tidy(lib.rewrite(bound, lib.symmetric(equation), (1, 1, 1)))

        starts = SPACE, first
        reduced = lib.simplify(starts, (lib.assume(space, False), lib.assume(newline, False)),
                               (SPACE,))
        refuted = lib.cut(lib.rewrite(lib.assume(starts), reduced), lib.assume(semicolon, False))
        refuted = lib.subsume(refuted, (goal,) + refuted.clause)
        result = lib.cases(semicolon, scan((space, False), (newline, False), (semicolon, True)),
                           refuted)
        result = lib.cases(newline, scan((space, False), (newline, True)), result)
        result = lib.cases(space, scan((space, True),), result)
        lib.lemma("SKIP-SPACE-STRICT", goal, result, neg((CONSP, source)), neg(starts))

    def prove_cdr_weak(self):
        """The cdr of any value is at most as long as the value."""
        lib = self.lib
        parent, child = length(X), length(tail(X))
        cons = CONSP, X
        yes = lib.as_weak(lib.cite("LEN-CDR-LESS", (X,), lib.assume(cons)))
        zero = lib.cite("NATURAL-NONNEGATIVE", (parent,), lib.natural(parent))
        completion = lib.axiom("COMPLETION-OF-CDR", X)
        completion = lib.chain(completion, lib.if_false(completion.first[2]))
        child_zero = lib.rewrite(lib.reflexive(child), completion, (1, 2, 1))
        child_zero = lib.chain(child_zero, lib.simplify(length(FALSE), (), (LEN,)))
        no = lib.tidy(lib.rewrite(zero, lib.symmetric(child_zero), (1, 1, 2)))
        lib.lemma("LEN-CDR-WEAK", le(child, parent), lib.cases(cons, yes, no))

    def build(self):
        self.prove_cdr_weak()
        self.prove_result(PLAIN, induct=True)
        self.prove_plain_strict()
        self.prove_result(QUOTED, induct=True)
        for function in (PART, SYMBOL_REST, BARE, SHARP, ATOM):
            self.prove_result(function)
        self.prove_result(SKIP, induct=True)
        self.prove_skip_strict()

    def prove_weak_transitive(self):
        lib = self.lib
        integers = lib.ints(X, Y, Z)

        def delta_bound(a, b):
            proof = lib.assume(lt(b, a), holds=False)
            return lib.rewrite(proof, lib.axiom("<-ON-OTHERS", b, a), (1, 1)), lt(b, a)

        left, left_guard = delta_bound(X, Y)
        right, right_guard = delta_bound(Y, Z)
        a, b = diff(Y, X), diff(Z, Y)
        delta = lib.cite("NONNEGATIVE-SUM", (a, b), lib.type_of(a, integers),
                         lib.type_of(b, integers), left, right)
        lib.lemma("WEAK-TRANSITIVE", le(X, Z), lib.weak_from_difference(X, Z, delta, integers),
                  *guards(integer(X), integer(Y), integer(Z)), left_guard, right_guard)

    def prove_remain_cons(self, reader):
        """Some form remains only in a cons."""
        lib = self.lib
        formals, _ = lib.definitions[reader]
        call = (reader,) + formals
        opened = lib.unfold(call)
        empty = lib.chain(opened, lib.if_false(opened.first[2]))
        step = lib.tidy(lib.rewrite(lib.assume(call), empty))
        lib.lemma(reader[2].decode("ascii") + "-CONS", (CONSP, formals[0]), step, neg(call))

    def build_forms(self):
        self.prove_weak_transitive()
        for remains, next_form in ((REMAIN, NEXT), (CORE_REMAIN, CORE_NEXT)):
            self.prove_remain_cons(remains)
            self.prove_result(next_form, induct=True)

    def decrease(self, goal, hypotheses):
        _, child, parent = goal
        return self.lib.transport(self.relation(child[1], parent[1], hypotheses),
                                  self.lib.ordinal_comparison(child, parent))
