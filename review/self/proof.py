"""Derive clauses and render their deductions."""

import sys
from functools import lru_cache

sys.path.insert(0, "checks")
import reader


def freeze(datum):
    if isinstance(datum, (list, tuple)):
        return tuple(map(freeze, datum))
    return datum


def compound(datum):
    return isinstance(datum, tuple) and (not datum or not isinstance(datum[0], str))


def thaw(datum):
    if compound(datum):
        return list(map(thaw, datum)) if datum else NIL
    if isinstance(datum, tuple) and datum[0] == "dot":
        return ("dot", thaw(datum[1]))
    return datum


# Proofs documents are written in package ACL2: reader.IN_ACL2 heads each,
# and each symbol whose name, read in ACL2, gives that symbol is written by
# its name alone (spec/formats.md, section 2).
with open("spec/ground.txt", "rb") as _ground:
    SPELLING = reader.bare_test(reader.packages_of(_ground.read()))


def write(datum):
    """The canonical text of a datum, for messages and sort keys."""
    return reader.write(thaw(datum))


def spell(datum):
    """The text of a datum in a proofs document."""
    return reader.write(thaw(datum), SPELLING)


def line(word, *data):
    return b"(" + b" ".join([word.encode("ascii")] + [spell(x) for x in data]) + b")\n"


def read_forms(path, *earlier):
    texts = []
    for name in (() if path == "spec/ground.txt" else ("spec/ground.txt",)) + earlier:
        with open(name, "rb") as source:
            texts.append(source.read())
    packages = reader.packages_of(*texts)
    with open(path, "rb") as source:
        return reader.forms(source.read(), packages), packages


def sym(name, package="ACL2"):
    return ("sym", package.encode("ascii"), name.encode("ascii"))


def cl(name):
    return sym(name, "COMMON-LISP")


NIL, T, QUOTE = map(cl, ("NIL", "T", "QUOTE"))
IF, EQUAL, NOT, CONS, CONSP, INTEGERP, LESS = map(
    cl, ("IF", "EQUAL", "NOT", "CONS", "CONSP", "INTEGERP", "<")
)
PLUS, TIMES, MINUS, ORDINALP, ORDINAL_LESS = map(
    sym, ("BINARY-+", "BINARY-*", "UNARY--", "O-P", "O<")
)
RESULT = sym("SELF-RESULT")


def quote(datum):
    return QUOTE, datum


FALSE, TRUE, ZERO, ONE = map(quote, (NIL, T, 0, 1))


def eq(a, b):
    return EQUAL, a, b


def neg(a):
    return NOT, a


def ite(test, yes, no):
    return IF, test, yes, no


def is_call(term, head):
    return compound(term) and term and term[0] == head


def subst(term, bindings):
    if not compound(term):
        return bindings.get(term, term)
    if term[0] == QUOTE:
        return term
    # A lambda binds every variable in its body. Only its actuals change.
    return (term[0],) + tuple(subst(arg, bindings) for arg in term[1:])


def change(term, place, old, new):
    if not place:
        assert term == old, (term, old)
        return new
    index = place[0]
    assert compound(term) and term[0] != QUOTE and 0 < index < len(term)
    return term[:index] + (change(term[index], place[1:], old, new),) + term[index + 1:]


def term_at(term, place):
    for index in place:
        assert compound(term) and term[0] != QUOTE and 0 < index < len(term)
        term = term[index]
    return term


def variables(term, found=None):
    """The variables of a term; a lambda's actuals hold its free ones."""
    found = set() if found is None else found
    if not compound(term):
        if isinstance(term, tuple) and term[0] == "sym":
            found.add(term)
    elif term[0] != QUOTE:
        for part in term[1:]:
            variables(part, found)
    return found


def unbound(pairs, matched):
    """The pairs of an instantiation that a match of the variables MATCHED
    does not make. A variable that a kept value contains stays in the pairs,
    or the match would replace it there too."""
    matched = set(matched)
    while True:
        kept = tuple(pair for pair in pairs if pair[0] not in matched)
        captured = matched & set().union(*(variables(t) for _, t in kept))
        if not captured:
            return kept
        matched -= captured


def match(pattern, term, bindings):
    """Extend BINDINGS so that PATTERN becomes TERM, as rules 4, 5, 9 and 10
    match, or return None."""
    if not compound(pattern):
        if bindings.setdefault(pattern, term) != term:
            return None
        return bindings
    if pattern[0] == QUOTE or not compound(term) or term[0] == QUOTE:
        return bindings if pattern == term else None
    if pattern[0] != term[0] or len(pattern) != len(term):
        return None
    for part, value in zip(pattern[1:], term[1:]):
        if match(part, value, bindings) is None:
            return None
    return bindings


def position(clause, literal):
    """The position of LITERAL in a clause as the checker orders it."""
    return clause.index(literal) + 1


def without(clause, place):
    return clause[:place - 1] + clause[place:]


class Step:
    """One inference and the clause it will produce.

    The builders read `clause`, whose first literal is the one the next
    inference acts on. `actual` holds the same literals, apart from
    `'NIL`, in the order in which the checker concludes them; the literal
    positions of rules 4, 5, 9 and 10 and the term references count in it. A
    view, which `front`, `tidy` and a reordering `subsume` return, gives the
    builders another order of the same deduction, its `node`, and adds no
    deduction to the proof. `origin` marks a symmetric equality with the
    equality it reverses.
    """

    __slots__ = ("rule", "data", "clause", "actual", "node", "origin")

    def __init__(self, rule, data, clause, actual=None):
        self.rule = rule
        self.data = data
        self.clause = clause
        self.actual = clause if actual is None else actual
        self.node = self
        self.origin = None

    def view(self, clause):
        step = Step(self.rule, self.data, clause, self.actual)
        step.node = self.node
        return step

    @property
    def first(self):
        return self.clause[0]


class References:
    """The subterms of the goal and of the earlier outer conclusions, and
    where a term reference finds each of them."""

    def __init__(self, goal):
        self.goal = {}
        self.outer = {}
        self.lengths = {}
        self.record(goal, self.goal)

    def length(self, term):
        size = self.lengths.get(term)
        if size is None:
            if compound(term) and term and term[0] != QUOTE:
                size = 1 + sum(self.length(part) + 1 for part in term)
            else:
                size = len(spell(term))
            self.lengths[term] = size
        return size

    def record(self, clause, table, number=None):
        def walk(term, place):
            if not compound(term) or not term:
                return
            known = table.get(term)
            if known is None or known[0] != number or len(known[1]) > len(place):
                table[term] = (number, place)
            if term[0] != QUOTE:
                for index, part in enumerate(term[1:], 1):
                    walk(part, place + (index,))

        for index, literal in enumerate(clause, 1):
            walk(literal, (index,))

    def add(self, clause, number):
        self.record(clause, self.outer, number)

    def reference(self, term, number):
        """The shortest reference to TERM, when it is shorter than TERM's text."""
        size = self.length(term)
        candidates = []
        if term in self.goal:
            candidates.append((0,) + self.goal[term][1])
        if term in self.outer:
            source, place = self.outer[term]
            candidates.append((number - source,) + place)
        best = min(candidates, key=lambda ref: len(spell(ref)), default=None)
        return best if best is not None and len(spell(best)) < size else None

    def shorten(self, term, number):
        """Write TERM, as an operand of outer deduction NUMBER, with references."""
        found = self.reference(term, number) if compound(term) and term else None
        if found is not None:
            return found
        if compound(term) and term and term[0] != QUOTE:
            return (term[0],) + tuple(self.shorten(part, number) for part in term[1:])
        return term

    def operands(self, rule, args, number):
        """Shorten the term operands of a deduction of RULE (spec/formats.md, section 6)."""
        if rule in (1, 6, 7):
            return (self.shorten(args[0], number),)
        if rule == 2:
            return args[:1] + tuple(item if index % 2 else self.shorten(item, number)
                                    for index, item in enumerate(args[1:], 1))
        if rule == 3:
            return args[:1] + tuple(self.shorten(item, number) for item in args[1:])
        if rule == 8:
            first, second, formula, measure, substitutions = args
            substitutions = tuple(tuple((variable, self.shorten(term, number))
                                        for variable, term in pairs)
                                  for pairs in substitutions)
            return (first, second, self.shorten(formula, number),
                    self.shorten(measure, number), substitutions)
        return args


def serialize(last, goal=()):
    """Write the proof in dependency order, using backward references to
    earlier deductions and term references to the goal and to earlier
    conclusions."""
    numbers, written, output = {}, {}, []
    references = References(goal)

    def visit(step):
        node = step.node
        if node not in numbers:
            # A rewrite's subject goes before its equation, whose terms can
            # then refer to the subject's conclusion.
            premises = [operand for operand in node.data if isinstance(operand, Step)]
            for premise in reversed(premises) if node.rule in (5, 9) else premises:
                visit(premise)
            # A deduction equal to an earlier one is written once.
            key = (node.rule,) + tuple(("premise", numbers[arg.node]) if isinstance(arg, Step)
                                       else arg for arg in node.data)
            if key in written:
                numbers[node] = written[key]
                return
            n = len(output) + 1
            args = tuple(n - numbers[arg.node] if isinstance(arg, Step) else arg
                         for arg in node.data)
            args = references.operands(node.rule, args, n)
            output.append(args[0] if node.rule is None else (node.rule, *args))
            numbers[node] = written[key] = n
            references.add(node.actual, n)

    visit(last)
    assert numbers[last.node] == len(output)
    return output[0] if len(output) == 1 else tuple(output)


def unique(items):
    seen = set()
    result = []
    for item in items:
        if item not in seen:
            seen.add(item)
            result.append(item)
    return tuple(result)


class Proof:
    def __init__(self):
        self.facts = {}
        self.definitions = {}
        self.primitives = set()
        ground, _ = read_forms("spec/ground.txt")
        for word, fields in reader.ground_records(ground):
            data = freeze(fields)
            if word == b"clause":
                self.facts[data[0]] = data[1:]
            elif word == b"define":
                for definition in data[1:]:
                    self.add_definition(*definition)
            elif word == b"primitive":
                self.primitives.add(data[0])

    def add_definition(self, name, formals, body):
        if formals == NIL:
            formals = ()
        self.definitions[name] = formals, body
        self.facts[name] = (eq((name,) + formals, body),)

    def fact(self, name, bindings=()):
        if isinstance(name, str):
            name = ("str", name.encode("ascii"))
        step = Step(None, (name,), self.facts[name])
        return self.instantiate(step, bindings)

    def instantiate(self, step, bindings):
        pairs = tuple((v, t) for v, t in bindings if v != t)
        if not pairs:
            return step
        mapping = dict(pairs)
        assert len(mapping) == len(pairs)
        return Step(2, (step, *(item for pair in pairs for item in pair)),
                    unique(subst(lit, mapping) for lit in step.clause),
                    unique(subst(lit, mapping) for lit in step.actual))

    def use(self, name, bindings=(), evidence=()):
        general, bindings = self.fact(name), tuple(bindings)
        step = self.instantiate(general, bindings)
        used, cuts = set(), []
        for premise in evidence:
            if premise.first not in used:
                before, step = step, self.discharge(step, premise)
                used.add(premise.first)
                if step is not before:
                    cuts.append(premise)
        return self.bound(general, bindings, cuts, step) or step

    def bound(self, general, bindings, evidence, result):
        """Rules 4 and 10 bind the variables of the literal that they remove,
        so a fact whose literals EVIDENCE removes in turn needs an
        instantiation of only its other variables. RESULT's deduction written
        that way, or None when the model of the cuts does not give RESULT's
        literals."""
        pairs = tuple((v, t) for v, t in bindings if v != t)
        mapping = dict(pairs)
        removed = {neg(premise.first) for premise in evidence}
        removed |= {premise.first[1] for premise in evidence if is_call(premise.first, NOT)}
        kept = unbound(pairs, set().union(*(variables(x) for x in general.actual
                                            if subst(x, mapping) in removed)))
        if len(kept) == len(pairs):
            return None
        chain = self.instantiate(general, kept)
        for premise in evidence:
            literal = premise.first
            j = position(premise.actual, literal)
            for i, candidate in enumerate(chain.actual, 1):
                instance = subst(candidate, mapping)
                rule = 10 if instance == neg(literal) else 4 if neg(instance) == literal else None
                if rule is not None:
                    actual = self.resolved(rule, chain.actual, i, premise.actual, j)
                    if actual is None:
                        return None
                    places = (i, j) if (i, j) != (1, 1) else ()
                    chain = Step(rule, (chain, premise) + places, actual)
                    break
            else:
                return None
        if set(chain.actual) - {FALSE} != set(result.clause) - {FALSE}:
            return None
        return Step(chain.rule, chain.data, result.clause, chain.actual)

    def subsume(self, step, clause):
        """Weaken with rule 3 only to add a literal. A clause with the same
        literals in another order is a view, since rules 4, 5, 9 and 10 take
        literal positions and inclusion ignores order."""
        clause = tuple(clause)
        if step.clause == clause:
            return step
        assert set(step.clause) - {FALSE} <= set(clause), (step.clause, clause)
        if set(clause) - {FALSE} <= set(step.actual):
            return step.view(clause)
        assert len(set(clause)) == len(clause)
        return Step(3, (step,) + clause, clause)

    def tidy(self, step):
        return self.subsume(step, unique(x for x in step.clause if x != FALSE))

    def front(self, step, literal):
        assert literal in step.clause
        return self.subsume(step, (literal,) + tuple(x for x in step.clause if x != literal))

    @staticmethod
    def resolved(rule, first, i, second, j):
        """The checker's conclusion of a cut of the clause FIRST at position I
        with the clause SECOND at position J, or None. The negated literal is
        in SECOND for rule 4 and in FIRST for rule 10; either way the pattern
        comes from FIRST (spec/formats.md, section 6)."""
        bindings = Proof.cut_bindings(rule, first, i, second, j)
        if bindings is None:
            return None
        return unique(tuple(subst(x, bindings) for x in without(first, i)) + without(second, j))

    @staticmethod
    def cut_bindings(rule, first, i, second, j):
        """The substitution that a cut's match makes, or None."""
        pivot, other = first[i - 1], second[j - 1]
        negative = other if rule == 4 else pivot
        if not is_call(negative, NOT) or len(negative) != 2:
            return None
        pattern, target = (pivot, other[1]) if rule == 4 else (pivot[1], other)
        return match(pattern, target, {})

    def lighter(self, premise, place, side=None):
        """What a cut or rewrite can match in place of PREMISE, whose literal at
        PLACE of its conclusion is selected, when PREMISE is an instantiation:
        its uninstantiated premise when the pattern contains every variable
        that it binds, and otherwise an instantiation of only the variables
        that the pattern does not contain. The pattern is the selected
        literal, or its argument SIDE for a rewrite. The rule's own match
        binds the rest (spec/formats.md, section 6). Each comes with the
        selected literal's position and the bytes of the pairs it saves. A
        rewrite's equation can also be a cut of an instantiation."""
        if premise.rule in (4, 10) and side is not None:
            return self.lighter_cut(premise, place, side)
        if premise.rule != 2:
            return []
        general, *flat = premise.data
        pairs = tuple(zip(flat[0::2], flat[1::2]))
        selected = premise.actual[place - 1]
        mapping = dict(pairs)
        originals = [x for x in general.actual if subst(x, mapping) == selected]
        if not originals:
            return []
        kept = unbound(pairs, variables(originals[0] if side is None else originals[0][side]))
        saved = sum(len(spell(v)) + len(spell(t)) + 2 for v, t in pairs if (v, t) not in kept)
        if not saved:
            return []
        lighter = self.instantiate(general, kept)
        return [(lighter, position(lighter.actual, subst(originals[0], dict(kept))), saved)]

    def lighter_cut(self, premise, place, side):
        """What a rewrite can match in place of the cut PREMISE, whose equality
        at PLACE is selected, when the cut's first premise is an
        instantiation: the same cut of an instantiation of only the variables
        that neither the cut's pattern nor the rewrite's pattern contains."""
        first, second = premise.data[:2]
        if first.rule != 2:
            return []
        i, j = premise.data[2:] or (1, 1)
        general, *flat = first.data
        pairs = tuple(zip(flat[0::2], flat[1::2]))
        mapping = dict(pairs)
        bindings = self.cut_bindings(premise.rule, first.actual, i, second.actual, j)
        if bindings is None:
            return []
        selected = premise.actual[place - 1]
        pivots = [x for x in general.actual if subst(x, mapping) == first.actual[i - 1]]
        originals = [x for x in general.actual
                     if is_call(x, EQUAL) and subst(subst(x, mapping), bindings) == selected]
        if not pivots or not originals:
            return []
        kept = unbound(pairs, variables(pivots[0]) | variables(originals[0][side]))
        dropped = dict(pair for pair in pairs if pair not in kept)
        if not dropped:
            return []
        lighter = self.instantiate(general, kept)
        i = position(lighter.actual, subst(pivots[0], dict(kept)))
        actual = self.resolved(premise.rule, lighter.actual, i, second.actual, j)
        equations = [k for k, x in enumerate(actual or (), 1) if subst(x, dropped) == selected]
        if not equations:
            return []
        places = (i, j) if (i, j) != (1, 1) else ()
        saved = sum(len(spell(v)) + len(spell(t)) + 2 for v, t in dropped.items())
        return [(Step(premise.rule, (lighter, second) + places, actual), equations[0], saved)]

    def cut(self, positive, negative):
        assert negative.first == neg(positive.first)
        clause = unique(positive.clause[1:] + negative.clause[1:])
        p, n = position(positive.actual, positive.first), position(negative.actual, negative.first)
        # Rules 4 and 10 match their first premise by themselves, so an
        # instantiation there is lightened when the match gives the same
        # literals: the one that saves most, of either premise.
        choices = [(saved, rule, first, i, second, j)
                   for rule, premise, place, second, j in ((4, positive, p, negative, n),
                                                           (10, negative, n, positive, p))
                   for first, i, saved in self.lighter(premise, place)]
        choices.sort(key=lambda choice: -choice[0])
        choices.append((0, 4, positive, p, negative, n))
        for _, rule, first, i, second, j in choices:
            actual = self.resolved(rule, first.actual, i, second.actual, j)
            if actual is not None and set(actual) - {FALSE} == set(clause) - {FALSE}:
                break
        else:
            raise AssertionError("The cut does not give its clause", clause)
        places = (i, j) if (i, j) != (1, 1) else ()
        return self.tidy(Step(rule, (first, second) + places, clause, actual))

    def rewritten(self, rule, equation, place, subject, path):
        """The checker's conclusion of rewriting SUBJECT at PATH with the
        equality at PLACE in the clause EQUATION, left to right for rule 5
        and right to left for rule 9 (spec/formats.md, section 6), or None."""
        selected = equation[place - 1]
        if not is_call(selected, EQUAL) or len(selected) != 3:
            return None
        _, left, right = selected
        pattern, replacement = (left, right) if rule == 5 else (right, left)
        literal = subject.actual[path[0] - 1]
        target = term_at(literal, path[1:])
        bindings = match(pattern, target, {})
        if bindings is None:
            return None
        changed = change(literal, path[1:], target, subst(replacement, bindings))
        remainder = tuple(subst(x, bindings) for x in without(equation, place))
        return unique(subject.actual[:path[0] - 1] + (changed,) + subject.actual[path[0]:]
                      + remainder)

    def rewrite(self, step, equality, place=(1,)):
        head, a, b = equality.first
        assert head == EQUAL
        index = place[0] - 1
        clause = (step.clause[:index]
                  + (change(step.clause[index], place[1:], a, b),)
                  + step.clause[index + 1:] + equality.clause[1:])
        path = (position(step.actual, step.clause[index]),) + place[1:]
        rule, premise = 5, equality
        origin = equality.node.origin
        if origin is not None and equality.first == (EQUAL, origin.first[2], origin.first[1]):
            # Rule 9 rewrites with the equality that the symmetric one reverses.
            rule, premise = 9, origin
        equation = position(premise.actual, premise.first)
        # Rules 5 and 9 match by themselves, so an instantiation is lightened
        # when the match gives the same literals.
        side = 1 if rule == 5 else 2
        choices = [(lighter, at) for lighter, at, _ in self.lighter(premise, equation, side)]
        choices.append((premise, equation))
        clause = unique(clause)
        for premise, equation in choices:
            actual = self.rewritten(rule, premise.actual, equation, step, path)
            if actual is not None and set(actual) - {FALSE} == set(clause) - {FALSE}:
                break
        else:
            raise AssertionError("The rewrite does not give its clause", clause)
        operands = path if equation == 1 else (path, equation)
        return Step(rule, (premise, step) + operands, clause, actual)

    def rewrite_first(self, step, equality):
        """Replace every occurrence of the left side in the first literal."""
        return self.rewrite_result(step, equality, step.first, equality.first[1])

    def rewrite_result(self, step, equality, template, slot=RESULT):
        """Rewrite just the positions marked by a slot in a literal template."""
        def places(term, place):
            if term == slot:
                yield place
            elif compound(term) and term[0] != QUOTE:
                for i, arg in enumerate(term[1:], 1):
                    yield from places(arg, place + (i,))

        for place in places(template, (1,)):
            step = self.rewrite(step, equality, place)
        return self.tidy(step)

    def beta(self, term):
        (_, formals, body), *args = term
        return Step(6, (term,), (eq(term, subst(body, dict(zip(formals, args)))),))

    def compute(self, term, value):
        assert term[0] in self.primitives and all(is_call(a, QUOTE) for a in term[1:])
        return Step(7, (term,), (eq(term, quote(value)),))

    def induct(self, ordinal, case, formula, measure, substitutions):
        def hypothesis(pairs):
            bindings = dict(pairs)
            smaller = ORDINAL_LESS, subst(measure, bindings), measure
            return neg(ite(smaller, subst(formula, bindings), TRUE))

        # Rule 8 asks only that each premise be included in its prerequisite.
        assert set(ordinal.actual) - {FALSE} <= {(ORDINALP, measure)}
        cases = set(map(hypothesis, substitutions)) | {formula}
        assert set(case.actual) - {FALSE} <= cases, (case.actual, cases)
        return Step(8, (ordinal, case, formula, measure, substitutions), (formula,))

    # Derived rules.

    def unfold(self, term):
        formals, _ = self.definitions[term[0]]
        assert len(formals) == len(term) - 1
        return self.fact(term[0], zip(formals, term[1:]))

    def reflexive(self, term):
        return Step(1, (term,), (eq(term, term),))

    def symmetric(self, equality):
        """Reverse an equality. A rewrite with the result uses rule 9 with
        EQUALITY instead, so the reversed equality is written only where a
        deduction other than a rewrite uses it."""
        step = self.rewrite(self.reflexive(equality.first[1]), equality, (1, 1))
        step.origin = equality
        return step

    def chain(self, first, *rest):
        for equality in rest:
            if equality is not None:
                first = self.rewrite(first, equality, (1, 2))
        return self.tidy(first)

    def true_from_eq(self, equality):
        _, formula, value = equality.first
        assert value == TRUE
        step = self.fact("non-nil-true", ((sym("X"), formula),))
        step = self.rewrite(step, equality, (1, 1))
        return self.tidy(self.rewrite(step, self.compute(eq(TRUE, FALSE), NIL)))

    def nil_or_true(self, term):
        return self.fact("non-nil-true", ((sym("X"), term),))

    @lru_cache(maxsize=None)
    def not_nil(self):
        term = neg(FALSE)
        return self.true_from_eq(
            self.chain(self.unfold(term), self.compute(ite(FALSE, FALSE, TRUE), T)))

    @lru_cache(maxsize=512)
    def excluded_middle(self, term):
        # The equality in (x = nil, x) lets a proof of (not nil) give
        # (not x, x), by substituting x for nil.
        return self.tidy(self.rewrite(self.not_nil(), self.symmetric(self.nil_or_true(term)),
                                      (1, 1)))

    def assume(self, term, holds=True):
        lemma = sym("SELF-EXCLUDED-MIDDLE")
        if lemma in self.facts:
            excluded = self.fact(lemma, ((sym("X"), term),))
        else:
            excluded = self.excluded_middle(term)
        return self.front(excluded, term) if holds else excluded

    def discharge(self, step, evidence):
        """Resolve one side literal against an established literal."""
        main = step.first
        for side in step.clause[1:]:
            positive = side == neg(evidence.first)
            if not positive and evidence.first != neg(side):
                continue
            # An instance of excluded middle leaves this literal in place.
            if evidence.clause == (evidence.first, side):
                return step
            guard = self.front(step, side)
            result = self.cut(evidence, guard) if positive else self.cut(guard, evidence)
            return self.front(result, main)
        raise ValueError("The evidence does not discharge a side literal",
                         write(evidence.first), tuple(map(write, step.clause)))

    def if_false(self, term):
        _, test, yes, no = term
        lemma = sym("SELF-IF-FALSE")
        if lemma in self.facts:
            return self.fact(lemma, zip(map(sym, ("X", "Y", "Z")), (test, yes, no)))
        step = self.fact("if-nil", ((sym("Y"), yes), (sym("Z"), no)))
        return self.rewrite(step, self.symmetric(self.nil_or_true(test)), (1, 1, 1))

    def if_true(self, term):
        _, test, yes, no = term
        lemma = sym("SELF-IF-TRUE")
        if lemma in self.facts:
            return self.fact(lemma, zip(map(sym, ("X", "Y", "Z")), (test, yes, no)))
        step = self.fact("if-non-nil", zip(map(sym, ("X", "Y", "Z")), (test, yes, no)))
        nil_test = step.first
        test_is_nil = self.symmetric(self.assume(nil_test))
        # The conditional equality gives (not test) under (test = nil).
        not_nil = self.rewrite(self.not_nil(), test_is_nil, (1, 1))
        result = self.cut(step, self.front(not_nil, neg(nil_test)))
        return self.front(result, eq(term, yes))

    def select(self, term, evidence):
        test = term[1]
        if evidence.first == test:
            step = self.if_true(term)
        else:
            assert evidence.first == neg(test)
            step = self.if_false(term)
        return self.discharge(step, evidence)

    def prove_if(self, step, test_proof):
        return self.tidy(self.rewrite(step, self.select(step.first, test_proof)))

    def conjunct(self, step):
        """Extract both propositions from (if P Q 'nil)."""
        _, test, _, no = step.first
        assert no == FALSE
        test_proof = self.front(self.tidy(self.rewrite(step, self.if_false(step.first))), test)
        return test_proof, self.prove_if(step, test_proof)

    def modus_ponens(self, step, evidence):
        assert step.first[0] == sym("IMPLIES")
        reduced = self.prove_if(self.rewrite(step, self.unfold(step.first)), evidence)
        _, conclusion, yes, no = reduced.first
        assert (yes, no) == (TRUE, FALSE)
        return self.front(self.tidy(self.rewrite(reduced, self.if_false(reduced.first))), conclusion)

    def transport(self, step, equality):
        """Prove the left side of an equality from a proof of its right side."""
        return self.tidy(self.rewrite(step, self.symmetric(equality)))

    def cases(self, test, yes, no):
        """Join proofs of the same proposition under opposite hypotheses."""
        assert yes.first == no.first
        if neg(test) not in yes.clause:
            return yes
        if test not in no.clause:
            return no
        result = self.cut(self.front(no, test), self.front(yes, neg(test)))
        return self.front(result, yes.first)

    def by_value(self, value, template, leaf, tests=()):
        """Prove the instantiated template along each result path of a term."""
        if is_call(value, IF):
            test, yes, no = value[1:]
            yes_proof = self.by_value(yes, template, leaf, tests + ((test, True),))
            no_proof = self.by_value(no, template, leaf, tests + ((test, False),))
            yes_proof = self.rewrite_result(yes_proof, self.symmetric(self.if_true(value)), template)
            no_proof = self.rewrite_result(no_proof, self.symmetric(self.if_false(value)), template)
            return self.cases(test, yes_proof, no_proof)
        if compound(value) and compound(value[0]):
            equality = self.beta(value)
            opened = self.by_value(equality.first[2], template, leaf, tests)
            return self.rewrite_result(opened, self.symmetric(equality), template)
        step = leaf(value, tests)
        assert step.first == subst(template, {RESULT: value})
        return step

    def simplify(self, term, evidence=(), definitions=()):
        """Return a proof of a simplification, or None if it leaves the term alone."""
        if not compound(term) or term[0] == QUOTE:
            return None
        head = term[0]
        if compound(head):
            first = self.beta(term)
            return self.chain(first, self.simplify(first.first[2], evidence, definitions))
        if head in definitions:
            first = self.unfold(term)
            return self.chain(first, self.simplify(first.first[2], evidence, definitions))
        if head == IF:
            test = term[1]
            for premise in evidence:
                if premise.first in (test, neg(test)):
                    selected = self.select(term, premise)
                    return self.chain(selected, self.simplify(selected.first[2], evidence, definitions))
            first = self.simplify(test, evidence, definitions)
            redex = (IF, first.first[2], term[2], term[3]) if first else term
            selected = None
            if redex[1] == FALSE:
                selected = self.fact("if-nil", zip(map(sym, ("Y", "Z")), redex[2:]))
            elif redex[1] == TRUE:
                selected = self.fact("if-non-nil", zip(map(sym, ("X", "Y", "Z")), redex[1:]))
                selected = self.front(selected, eq(redex, redex[2]))
                selected = self.tidy(self.rewrite(selected, self.compute(eq(TRUE, FALSE), NIL), (2,)))
            else:
                for premise in evidence:
                    if premise.first in (redex[1], neg(redex[1])):
                        selected = self.select(redex, premise)
                        break
            if first:
                selected = self.chain(self.rewrite(self.reflexive(term), first, (1, 2, 1)),
                                      selected)
            if not selected or selected.first[2] == redex:
                return selected
            return self.chain(selected, self.simplify(selected.first[2], evidence, definitions))

        result = None
        for index, arg in enumerate(term[1:], 1):
            equality = self.simplify(arg, evidence, definitions)
            if equality:
                if result is None:
                    result = self.reflexive(term)
                result = self.rewrite(result, equality, (1, 2, index))
        current = result.first[2] if result else term
        if head in (cl("CAR"), cl("CDR")) and is_call(current[1], CONS):
            axiom = "CAR-CONS" if head == cl("CAR") else "CDR-CONS"
            simplified = self.fact(sym(axiom), tuple(zip(map(sym, ("X", "Y")), current[1][1:])))
            return self.chain(result, simplified) if result else simplified
        constant = self.constant(current)
        if constant is None:
            return result
        return self.chain(result, constant) if result else constant

    def constant(self, term):
        head, *args = term
        if head == EQUAL and args[0] == args[1]:
            return self.fact("equal-same", ((sym("X"), args[0]),))
        if not all(is_call(arg, QUOTE) for arg in args):
            return None
        values = [arg[1] for arg in args]
        if head == EQUAL:
            value = T if values[0] == values[1] else NIL
        elif head == CONSP:
            value = T if compound(values[0]) and values[0] else NIL
        elif head == INTEGERP:
            value = T if isinstance(values[0], int) else NIL
        elif head in (cl("RATIONALP"), cl("STRINGP"), sym("COMPLEX-RATIONALP")):
            tags = isinstance(values[0], tuple) and values[0] and values[0][0]
            recognized = {
                cl("RATIONALP"): tags == "ratio" or isinstance(values[0], int),
                cl("STRINGP"): tags == "str",
                sym("COMPLEX-RATIONALP"): tags == "complex",
            }
            value = T if recognized[head] else NIL
        elif head in (LESS, PLUS, MINUS, TIMES) and all(isinstance(x, int) for x in values):
            if head == LESS:
                value = T if values[0] < values[1] else NIL
            elif head == PLUS:
                value = values[0] + values[1]
            elif head == TIMES:
                value = values[0] * values[1]
            else:
                value = -values[0]
        else:
            return None
        return self.compute(term, value)

    def simplify_first(self, step, evidence=(), definitions=()):
        equality = self.simplify(step.first, evidence, definitions)
        return self.tidy(self.rewrite(step, equality)) if equality else step

    def prove(self, term, evidence=(), definitions=()):
        if term == TRUE:
            step = self.nil_or_true(TRUE)
            return self.tidy(self.rewrite(step, self.compute(eq(TRUE, FALSE), NIL)))
        for premise in evidence:
            if premise.first == term:
                return premise
        equality = self.simplify(term, evidence, definitions)
        if equality is None or equality.first[2] == term:
            raise ValueError("No proof of " + write(term).decode("ascii"))
        if equality.first[2] == TRUE:
            return self.true_from_eq(equality)
        return self.transport(self.prove(equality.first[2], evidence, definitions), equality)
