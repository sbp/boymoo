"""Termination deductions for the checker source."""
from pathlib import Path
import sys

from entries import groups, obligations
from prepare import measures, reader
from proof import (CONS, CONSP, EQUAL, FALSE, IF, LESS, NOT, ORDINALP, ORDINAL_LESS, PLUS, TRUE, ONE,
                   RESULT, SPELLING, TIMES, ZERO, compound, freeze, is_call, ite, line, neg, quote,
                   read_forms, serialize, sym, write)
from library import (CAR, CDR, COUNT, GAP, NATP, NFIX, RATIONALP, X, Y, Z, Library, diff,
                     integer, le, lt, minus, plus, positive)
from termination import obligations as goals, recursive_calls


def checker(name):
    return sym(name, 'BOYMOO-CHECKER')


NATIVE_NFIX = sym('NFIX')
SPAN = checker('TEXT-SPAN-LENGTH')
BEFORE = checker('TEXT-BEFORE-END-P')
ADVANCED = checker('ADVANCED-TEXT-POSITION-P')
POSITIVE = checker('POSITIVE-INTEGER-P')
CURSOR_ROOM = checker('CURSOR-ROOM')
CURSOR_ADVANCES = checker('CURSOR-RESULT-ADVANCES-P')
CURSOR_ADVANCE = checker('ADVANCE-CURSOR')
COMMENT = checker('END-OF-COMMENT')
IMPLIES = sym('IMPLIES')
PROOF_MEASURE = checker('PROOF-CHECK-MEASURE')
ORDINAL_DEFINITIONS = tuple(sym(name) for name in ('O-FINP', 'O-FIRST-EXPT', 'O-FIRST-COEFF', 'O-RST'))
ORDINAL_DEFINITIONS += tuple(sym(name, 'COMMON-LISP') for name in ('ATOM', 'NOT', 'EQL', '='))
POSP = sym('POSP')
O_FINP = sym('O-FINP')

CERTIFICATES = checker('READ-COUNT-CERTIFICATES')
SELECTORS = checker('READ-COUNT-SELECTORS')
BYTE_DEFINITIONS = tuple(checker(name) for name in (
    'TEXT-BYTE', 'END-OF-TEXT-BYTE', 'COMMENT-BYTE', 'SPACE-BYTE', 'LINE-FEED-BYTE',
    'BACKSLASH-BYTE', 'HYPHEN-BYTE', 'PRINTABLE-BYTE-P', 'PLAIN-SYMBOL-BYTE-P', 'FORM-WORD-BYTE-P',
    'DECIMAL-BYTE-P', 'UPPERCASE-BYTE-P', 'LOWERCASE-BYTE-P', 'PLAIN-PUNCTUATION-BYTE-P',
    'ZERO-DIGIT-BYTE',
))


class Derivation(Library):
    def install_nfix(self):
        self.build()
        left = self.unfold((NATIVE_NFIX, X))
        right = self.simplify((NFIX, X), (), (NFIX, NATP))
        proof = self.chain(left, self.symmetric(right))
        self.lemma("NATIVE-NFIX", proof.first, proof)

    def nfix_equal(self, term):
        return self.cite('NATIVE-NFIX', term[1:])

    def span_equal(self, term):
        opened = self.unfold(term)
        gap = (GAP, term[2], term[1])
        return self.chain(opened, self.nfix_equal(opened.first[2]), self.symmetric(self.unfold(gap)))

    def ordinal(self, term):
        if is_call(term, NATIVE_NFIX):
            return self.transport_argument(self.cite('NFIX-ORDINAL', term[1:]), self.nfix_equal(term), 1)
        if is_call(term, COUNT):
            return self.builtin(1, term[1])
        if is_call(term, SPAN):
            return self.transport_argument(self.cite('GAP-ORDINAL', (term[2], term[1])), self.span_equal(term), 1)
        if is_call(term, CURSOR_ROOM):
            equation = self.simplify(term, (), (CURSOR_ROOM, checker('FIELD-END')))
            step = self.ordinal(equation.first[2])
            return self.transport_argument(step, equation, 1)
        if is_call(term, PROOF_MEASURE):
            return self.proof_ordinal(term)
        if is_call(term, TIMES) or is_call(term, PLUS):
            _, count_term, eq_measure = self.phase_components(term)
            nat = self.natural_expression(eq_measure.first[2], count_term)
            ordinal = self.cite('NATURAL-ORDINAL', (nat.first[1],), nat)
            return self.transport_argument(ordinal, eq_measure, 1)
        raise ValueError('Measure ordinality', write(term))

    def conditions(self, clause):
        return [self.assume(test[1]) if is_call(test, NOT) else self.assume(test, False)
                for test in clause[:-1]]

    def extract(self, formula, evidence, definitions=()):
        todo = list(evidence)
        seen = set()
        while todo:
            step = todo.pop()
            value = step.first
            if value == formula:
                return step
            if value in seen:
                continue
            seen.add(value)
            if is_call(value, IF) and value[3] == FALSE:
                todo.extend(self.conjunct(step))
            elif is_call(value, IF) and value[2] == FALSE:
                test = value[1]
                contradiction = self.rewrite(step, self.if_true(value))
                negative = self.front(self.tidy(contradiction), neg(test))
                todo.extend((negative, self.prove_if(step, negative)))
            elif compound(value) and value[0] in definitions:
                todo.append(self.simplify_first(step, (), (value[0],)))
        raise ValueError('Missing condition', write(formula))

    def decrease_nfix(self, smaller, parent, integers, pos, bound):
        old, new = parent[1], smaller[1]
        step = self.cite('NFIX-DECREASE', (new, old),
                         self.type_of(new, integers), self.type_of(old, integers), pos, bound)
        step = self.transport_argument(step, self.nfix_equal(smaller), 1)
        return self.transport_argument(step, self.nfix_equal(parent), 2)

    def countdown(self, smaller, parent, evidence):
        old, new = parent[1], smaller[1]
        integer_old = self.extract(integer(old), evidence, (POSITIVE,))
        pos = self.extract(positive(old), evidence, (POSITIVE,))
        up = self.prove(positive(ONE))
        bound = self.less_from_difference(new, old, up, (integer_old,))
        return self.decrease_nfix(smaller, parent, (integer_old,), pos, bound)

    def finite_span(self, before, evidence):
        try:
            return self.extract(before, evidence)
        except ValueError:
            past = self.assume(before, False)
            for step in evidence:
                equation = self.simplify(step.first, (past,), BYTE_DEFINITIONS + (NOT,))
                if equation and equation.first[2] == FALSE:
                    return self.front(self.tidy(self.rewrite(step, equation)), before)
            raise ValueError('No evidence of a byte within the span', write(before))

    def gap_descent(self, smaller, parent, integer_pos, integer_end, integer_next,
                    pos_less_end, pos_less_next):
        position, end = parent[1:]
        new = smaller[1]
        step = self.cite('GAP-DECREASE', (end, position, new),
                         integer_end, integer_pos, integer_next, pos_less_end, pos_less_next)
        step = self.transport_argument(step, self.span_equal(smaller), 1)
        return self.transport_argument(step, self.span_equal(parent), 2)

    def successors(self, pos, end, ip, ie, before):
        """For integer positions inside a span, the successor stays within its end."""
        following = plus(pos, ONE)
        int_next = self.type_of(following, (ip,))
        grows = self.less_from_difference(pos, following, self.prove(positive(ONE)), (ip,))
        delta = diff(end, pos)
        pos_delta = self.tidy(self.rewrite(before, self.comparison(pos, end, (ip, ie))))
        dt = self.type_of(delta, (ip, ie))
        premises = ite(dt.first, pos_delta.first, FALSE)
        discrete = self.modus_ponens(self.fact('integer-discrete', ((X, delta),)),
                                     self.prove(premises, (dt, pos_delta)))
        shifted = self.rewrite(discrete, self.axiom('<-ON-OTHERS', delta, ONE), (1, 1))
        upper = self.weak_from_difference(following, end, shifted, (ip, ie, int_next))
        return int_next, grows, upper

    def comment_precondition(self, position, end, result):
        return ite(integer(position), ite(integer(end), ite(le(position, end), result, FALSE), FALSE), FALSE)

    def comment_conclusion(self, position, result):
        return ite(integer(result), le(position, result), FALSE)

    def implication(self, antecedent, consequence, yes):
        formula = IMPLIES, antecedent, consequence
        opened = self.unfold(formula)
        unfolded = opened.first[2]
        valid = self.chain(opened, self.select(unfolded, self.assume(antecedent)))
        valid = self.true_from_eq(self.chain(valid, self.select(valid.first[2], yes)))
        vacuous = self.true_from_eq(self.chain(opened, self.select(unfolded, self.assume(antecedent, False))))
        return self.cases(antecedent, valid, vacuous)

    def false_conditional(self, term):
        if term == FALSE:
            return self.reflexive(FALSE)
        _, test, yes, no = term
        good = self.chain(self.if_true(term), self.false_conditional(yes))
        bad = self.chain(self.if_false(term), self.false_conditional(no))
        return self.cases(test, good, bad)

    def build_comment_theorem(self):
        """Induct on the byte span to bound each nonfalse comment result."""
        comment = COMMENT, X, Y, Z
        smaller = COMMENT, X, plus(Y, ONE), Z
        current = SPAN, Y, Z
        smaller_span = SPAN, plus(Y, ONE), Z
        formula = IMPLIES, self.comment_precondition(Y, Z, comment), self.comment_conclusion(Y, comment)
        next_formula = (IMPLIES, self.comment_precondition(plus(Y, ONE), Z, smaller),
                        self.comment_conclusion(plus(Y, ONE), smaller))
        hypothesis = ite((ORDINAL_LESS, smaller_span, current), next_formula, TRUE)
        template = IMPLIES, self.comment_precondition(Y, Z, RESULT), self.comment_conclusion(Y, RESULT)

        def leaf(value, tests):
            antecedent = self.comment_precondition(Y, Z, value)
            goal = self.comment_conclusion(Y, value)
            given = [self.assume(antecedent)]
            ip = self.extract(integer(Y), given)
            ie = self.extract(integer(Z), given)
            if value == FALSE:
                false = self.false_conditional(antecedent)
                vacuous = self.prove((IMPLIES, FALSE, goal), (), (IMPLIES,))
                return self.transport_argument(vacuous, false, 1)
            if value == Y:
                bound = self.cite('WEAK-REFLEXIVE', (Y,), ip)
                iv = ip
            elif value == Z:
                bound = self.extract(le(Y, Z), given)
                iv = ie
            elif value == smaller:
                tests = [self.assume(test, holds) for test, holds in tests]
                before = self.finite_span((BEFORE, Y, Z), tests)
                strict = self.extract(lt(Y, Z), [before], (BEFORE,))
                iv, next_lt, next_le = self.successors(Y, Z, ip, ie, strict)
                decrease = self.gap_descent(smaller_span, current, ip, ie, iv, strict, next_lt)
                then = self.prove_if(self.assume(hypothesis), decrease)
                pre = self.prove(self.comment_precondition(plus(Y, ONE), Z, smaller),
                                 (iv, ie, next_le, self.extract(smaller, given)))
                iv, lower = self.conjunct(self.modus_ponens(then, pre))
                strict = self.cite('LESS-THEN-WEAK', (Y, plus(Y, ONE), smaller), ip,
                                   self.type_of(plus(Y, ONE), (ip,)), iv, next_lt, lower)
                bound = self.cite('LESS-TO-WEAK', (Y, smaller), ip, iv, strict)
            else:
                raise ValueError("Unexpected comment result", write(value))
            return self.implication(antecedent, goal, self.prove(goal, (iv, bound)))

        opened = self.unfold(comment)
        cases = self.by_value(opened.first[2], template, leaf)
        cases = self.rewrite_result(cases, self.symmetric(opened), template)
        proof = self.induct(self.ordinal(current), cases, formula, current, (((Y, plus(Y, ONE)),),))
        self.lemma('COMMENT-RESULT', formula, proof)

    def runtime_span(self, smaller, parent, evidence):
        position, end = parent[1:]
        new = smaller[1]
        if smaller[2] != end:
            raise ValueError('Span bounds changed')
        advance = (ADVANCED, position, new, end)
        try:
            advance_step = self.extract(advance, evidence, (CURSOR_ADVANCES,))
        except ValueError:
            advance_step = None
        if advance_step:
            evidence = [advance_step]
            ix, iy, iz = (self.extract(integer(value), evidence, (ADVANCED,))
                          for value in (position, end, new))
            next_position = plus(position, ONE)
            step = self.extract(le(next_position, new), evidence, (ADVANCED,))
            begins = self.less_from_difference(position, next_position, self.prove(positive(ONE)), (ix,))
            bound = self.cite('LESS-THEN-WEAK', (position, next_position, new), ix,
                              self.type_of(next_position, (ix,)), iz, begins, step)
            within = self.extract(le(new, end), evidence, (ADVANCED,))
            pos_end = self.cite('LESS-THEN-WEAK', (position, new, end), ix, iz, iy, bound, within)
        else:
            before = self.finite_span((BEFORE, position, end), evidence)
            ix, iy = (self.extract(integer(value), [before], (BEFORE,)) for value in (position, end))
            pos_end = self.extract(lt(position, end), [before], (BEFORE,))
            if is_call(new, COMMENT):
                if sym('SELF-COMMENT-RESULT') not in self.facts:
                    self.build_comment_theorem()
                following = plus(position, ONE)
                int_next, next_lt, next_le = self.successors(position, end, ix, iy, pos_end)
                statement = self.cite('COMMENT-RESULT', new[1:])
                entered = self.extract(new, evidence)
                pre = self.prove(self.comment_precondition(following, end, new),
                                 (int_next, iy, next_le, entered))
                iz, lower = self.conjunct(self.modus_ponens(statement, pre))
                bound = self.cite('LESS-THEN-WEAK', (position, following, new), ix,
                                  int_next, iz, next_lt, lower)
            elif is_call(new, PLUS) and new[1] == position:
                iz = self.type_of(new, (ix, iy))
                bound = self.less_from_difference(position, new, self.prove(positive(new[2])), (ix, iy))
            else:
                raise ValueError('Unknown byte-span advance', write(new))
        return self.gap_descent(smaller, parent, ix, iy, iz, pos_end, bound)

    def bounded_difference(self, smaller, parent, evidence):
        old, new = parent[1], smaller[1]
        int_old = self.extract(integer(old), evidence, (POSITIVE,))
        amount = new[2][1]
        int_amount = self.extract(integer(amount), evidence, (POSITIVE,))
        pos_amount = self.extract(positive(amount), evidence, (POSITIVE,))
        enough = self.extract(le(amount, old), evidence, (POSITIVE,))
        zero = self.type_of((sym('QUOTE', 'COMMON-LISP'), 0))
        pos = self.cite('LESS-THEN-WEAK', ((sym('QUOTE', 'COMMON-LISP'), 0), amount, old),
                        zero, int_amount, int_old, pos_amount, enough)
        bound = self.less_from_difference(new, old, pos_amount, (int_old, int_amount))
        return self.decrease_nfix(smaller, parent, (int_old, int_amount), pos, bound)

    def index_halves(self, smaller, parent, evidence):
        old, new = parent[1], smaller[1]
        left = new if not is_call(new, PLUS) else new[2][1]
        int_old = self.extract(integer(old), evidence, (POSITIVE,))
        pos_old = self.extract(positive(old), evidence, (POSITIVE,))
        int_left = self.extract(integer(left), evidence)
        if new == left:
            bound = self.extract(lt(left, old), evidence)
        else:
            nonnegative = self.extract(le((sym('QUOTE', 'COMMON-LISP'), 0), left), evidence)
            delta = self.cite('POSITIVE-ONE-PLUS', (left,), int_left, nonnegative)
            bound = self.less_from_difference(new, old, delta, (int_old, int_left))
        return self.decrease_nfix(smaller, parent, (int_old, int_left), pos_old, bound)

    def decimal_bound(self, smaller, parent, evidence):
        old, new = parent[1], smaller[1]
        tenfold = new[2][2][1]
        number, place = old[2][1], old[2][2][1]
        int_number = self.extract(integer(number), evidence, (POSITIVE,))
        int_place = self.extract(integer(place), evidence, (POSITIVE,))
        pos_place = self.extract(positive(place), evidence, (POSITIVE,))
        enough = self.extract(le(tenfold, number), evidence)
        ints = int_number, int_place
        larger = self.cite('TENFOLD-LARGER', (place,), int_place, pos_place)
        inside = self.cite('LESS-THEN-WEAK', (place, tenfold, number), int_place,
                           self.type_of(tenfold, ints), int_number, larger, enough)
        gap = self.tidy(self.rewrite(inside, self.comparison(place, number, ints)))
        pos = self.cite('POSITIVE-SUM', (ONE, diff(number, place)), self.prove(positive(ONE)), gap)
        advance = self.tidy(self.rewrite(larger, self.comparison(place, tenfold, ints)))
        bound = self.less_from_difference(new, old, advance, ints)
        return self.decrease_nfix(smaller, parent, ints, pos, bound)

    def fraction_of(self, smaller, parent, evidence):
        """The natural part of one tenth is smaller than a positive integer place."""
        old, new = parent[1], smaller[1]
        large, small = quote(("ratio", 9, 10)), new[2]
        part = TIMES, old, large
        ix = self.extract(integer(old), evidence)
        above_one = self.extract(lt(ONE, old), evidence)
        pos = self.cite('LESS-TRANSITIVE', (ZERO, ONE, old),
                        self.type_of(ZERO), self.type_of(ONE), ix,
                        self.prove(positive(ONE)), above_one)
        rat_x, rat_l = self.rational(old, (ix,)), self.prove((RATIONALP, large))
        ratio_positive = self.true_from_eq(self.compute(positive(large), TRUE[1]))
        pos_part = self.cite('POSITIVE-PRODUCT', (old, large), rat_x, rat_l, pos, ratio_positive)
        rational_times = self.modus_ponens(self.fact('rationalp-binary-*', ((X, old), (sym('Y'), large))),
                                             self.prove((IF, rat_x.first, rat_l.first, FALSE), (rat_x, rat_l)))
        number_part = self.modus_ponens(self.fact('rationalp-acl2-numberp', ((X, part),)), rational_times)
        factor = plus(large, small)
        distribution = self.axiom('DISTRIBUTIVITY', old, large, small)
        units = self.rewrite(distribution, self.compute(factor, 1), (1, 1, 2))
        units = self.chain(self.symmetric(units), self.axiom('COMMUTATIVITY-OF-*', old, ONE),
                           self.axiom('UNICITY-OF-1', old))
        units = self.chain(units, self.simplify((sym('FIX'), old), (self.number(old, (ix,)),), (sym('FIX'),)))
        delta = self.rewrite(self.reflexive(diff(old, new)), self.symmetric(units), (1, 2, 1))
        delta = self.chain(delta, self.axiom('ASSOCIATIVITY-OF-+', part, new, minus(new)))
        delta = self.rewrite(delta, self.axiom('INVERSE-OF-+', new), (1, 2, 2))
        right_zero = self.chain(self.axiom('COMMUTATIVITY-OF-+', part, ZERO),
                                self.axiom('UNICITY-OF-0', part))
        delta = self.chain(delta, right_zero,
                           self.simplify((sym('FIX'), part), (number_part,), (sym('FIX'),)))
        is_integer = integer(new)
        iy = self.assume(is_integer)
        compare = self.rewrite(self.comparison(new, old, (iy, ix)), delta, (1, 2, 2))
        bound = self.transport(pos_part, compare)
        good = self.decrease_nfix(smaller, parent, (ix, iy), pos, bound)
        no = self.assume(is_integer, False)
        lower_zero = self.simplify(smaller, (no,), (NATIVE_NFIX,))
        nonnegative_old = self.cite('POSITIVE-NONNEGATIVE', (old,), ix, pos)
        upper_equal = self.simplify(parent, (ix, nonnegative_old), (NATIVE_NFIX, NOT))
        finite = self.cite('FINITE-ORDER', (ZERO, old), self.type_of(ZERO), ix)
        bad = self.transport(pos, finite)
        bad = self.transport_argument(bad, lower_zero, 1)
        bad = self.transport_argument(bad, upper_equal, 2)
        return self.cases(is_integer, good, bad)

    def expand_product(self, coefficient, value):
        multiplication = TIMES, value, quote(coefficient)
        numeric = self.number(value, (self.type_of(value),))
        if coefficient == 1:
            return self.chain(self.axiom('COMMUTATIVITY-OF-*', value, ONE),
                              self.axiom('UNICITY-OF-1', value),
                              self.simplify((sym('FIX'), value), (numeric,), (sym('FIX'),)))
        factor = plus(ONE, quote(coefficient - 1))
        shows_factor = self.symmetric(self.compute(factor, coefficient))
        equation = self.rewrite(self.reflexive(multiplication), shows_factor, (1, 2, 2))
        equation = self.chain(equation, self.axiom('DISTRIBUTIVITY', value, ONE, quote(coefficient - 1)))
        equation = self.rewrite(equation, self.expand_product(1, value), (1, 2, 1))
        return self.rewrite(equation, self.expand_product(coefficient - 1, value), (1, 2, 2))

    def phase_components(self, term):
        phase, multiple = (term[1][1], term[2]) if is_call(term, PLUS) else (0, term)
        coefficient, count_term = multiple[1][1], multiple[2]
        assert coefficient == 3 and is_call(count_term, COUNT)
        swapped = self.axiom('COMMUTATIVITY-OF-*', multiple[1], count_term)
        equation = self.chain(swapped, self.expand_product(coefficient, count_term))
        if term != multiple:
            equation = self.rewrite(self.reflexive(term), equation, (1, 2, 2))
        return phase, count_term, equation

    def natural_expression(self, term, count):
        if term == count:
            return self.natural(term)
        if is_call(term, PLUS):
            left, right = (self.natural_expression(arg, count) for arg in term[1:])
            return self.cite('NATURAL-SUM', term[1:], left, right)
        return self.natural(term)

    def count_comparison(self, child, parent, evidence):
        if child == parent:
            value = COUNT, parent
            return self.cite('WEAK-REFLEXIVE', (value,), self.type_of(value))
        opened = self.simplify(child, (), (checker('LAMBDA-BODY'),))
        target = opened.first[2] if opened else child
        selectors = []
        base = target
        while base != parent and compound(base) and base[0] in (CAR, CDR):
            selectors.append(base)
            base = base[1]
        if base != parent or not selectors:
            raise ValueError('The smaller value is outside its parent', write(target))
        comparison = None
        for value in reversed(selectors):
            head, base = value
            try:
                cons = self.extract((CONSP, base), evidence)
            except ValueError:
                cons = None
            if cons:
                descent = self.discharge(self.builtin(2 if head == CAR else 3, base), cons)
                bound = self.tidy(self.rewrite(descent, self.ordinal_comparison((COUNT, value), (COUNT, base))))
            else:
                bound = self.cite('COUNT-CAR-WEAK' if head == CAR else 'COUNT-CDR-WEAK', (base,))
            comparison = self.compare_chain(bound, comparison) if comparison else bound
        if opened:
            path = (1, 1, 1) if comparison.first[0] == LESS else (1, 1, 2, 1)
            comparison = self.tidy(self.rewrite(comparison, self.symmetric(opened), path))
        return comparison

    def phase_descent(self, smaller, parent, evidence):
        """A strict count decrease offsets any increase of at most two phases."""
        after_phase, after_count, after_eq = self.phase_components(smaller)
        before_phase, before_count, before_eq = self.phase_components(parent)
        difference = before_phase - after_phase
        bound = self.count_comparison(after_count[1], before_count[1], evidence)
        delta = diff(before_count, after_count)
        if bound.first[0] == LESS:
            comparison = self.comparison(after_count, before_count, ())
            positive_delta = self.tidy(self.rewrite(bound, comparison))
            arithmetic = ite(integer(delta), positive(delta), FALSE)
            gap = self.modus_ponens(self.fact('integer-discrete', ((X, delta),)),
                                    self.prove(arithmetic, (self.type_of(delta), positive_delta)))
            gap = self.tidy(self.rewrite(gap, self.axiom('<-ON-OTHERS', delta, ONE), (1, 1)))
            delta = diff(delta, ONE)
            difference += 3
        else:
            gap = self.tidy(self.rewrite(bound, self.axiom('<-ON-OTHERS', before_count, after_count), (1, 1)))
        assert difference > 0
        d_type = self.type_of(delta)
        doubled = self.cite('NONNEGATIVE-SUM', (delta, delta), d_type, d_type, gap, gap)
        doubled_type = self.type_of(plus(delta, delta))
        tripled = self.cite('NONNEGATIVE-SUM', (plus(delta, delta), delta), doubled_type,
                            d_type, doubled, gap)
        tripled_type = self.type_of(plus(delta, plus(delta, delta)))
        constant = quote(difference)
        difference_positive = self.cite('POSITIVE-PLUS-NONNEGATIVE',
                                        (tripled.first[1][1], constant), tripled_type,
                                        self.type_of(constant), self.prove(positive(constant)), tripled)
        comparison = self.less_from_difference(after_eq.first[2], before_eq.first[2],
                                               difference_positive, ())
        comparison = self.transport_argument(comparison, after_eq, 1)
        comparison = self.transport_argument(comparison, before_eq, 2)
        return self.transport(comparison, self.ordinal_comparison(smaller, parent))

    def suffix_proposition(self, value, original, comparison):
        return IMPLIES, value, comparison((COUNT, (CDR, value)), (COUNT, original))

    def suffix_bound(self, function, label):
        """Induct on the input count to bound the suffix of a successful scan."""
        value = function, X, Y
        equation = self.unfold(value)
        (_, _, actuals, _), = recursive_calls(sym('ALL', 'KEYWORD'), ((function, (X, Y), equation.first[2]),))
        changed = tuple(zip((X, Y), actuals))
        child = function, *actuals
        measure = COUNT, X
        child_measure = COUNT, actuals[0]
        antecedent = ite((ORDINAL_LESS, child_measure, measure),
                         self.suffix_proposition(child, actuals[0], le), TRUE)
        template = self.suffix_proposition(RESULT, X, le)

        def leaf(result, tests):
            formula = self.suffix_proposition(result, X, le)
            if result == FALSE:
                return self.prove(formula, (), (IMPLIES,))
            if result == child:
                cons = self.extract((CONSP, X), [self.assume(test, holds) for test, holds in tests])
                decrease = self.discharge(self.builtin(3, X), cons)
                instance = self.prove_if(self.assume(antecedent), decrease)
                child_bound = self.modus_ponens(instance, self.assume(child))
                strict = self.tidy(self.rewrite(decrease, self.ordinal_comparison(child_measure, measure)))
                numeric = self.as_weak(self.compare_chain(child_bound, strict))
            else:
                if not is_call(result, CONS) or result[2] != X:
                    raise ValueError("Unexpected reader result", write(result))
                reflexive = self.cite('WEAK-REFLEXIVE', (measure,), self.type_of(measure))
                equality = self.simplify(formula[2])
                numeric = self.transport(reflexive, equality)
            return self.implication(result, formula[2], numeric)

        cases = self.by_value(equation.first[2], template, leaf)
        cases = self.rewrite_result(cases, self.symmetric(equation), template)
        formula = self.suffix_proposition(value, X, le)
        self.lemma(label, formula, self.induct(self.builtin(1, X), cases, formula, measure, (changed,)))

    def strict_certificate_suffix(self):
        value = CERTIFICATES, X, FALSE
        equation = self.unfold(value)
        template = self.suffix_proposition(RESULT, X, lt)

        def leaf(result, tests):
            formula = self.suffix_proposition(result, X, lt)
            if result == FALSE:
                return self.prove(formula, (), (IMPLIES,))
            if (FALSE, True) in tests:
                impossible = self.assume(FALSE)
                return self.front(self.subsume(impossible, (formula,) + impossible.clause), formula)
            if not is_call(result, CERTIFICATES):
                raise ValueError("Unexpected certificate reader result", write(result))
            cons = self.extract((CONSP, X), [self.assume(test, holds) for test, holds in tests])
            decrease = self.discharge(self.builtin(3, X), cons)
            strict = self.tidy(self.rewrite(decrease, self.ordinal_comparison((COUNT, result[1]), (COUNT, X))))
            child_bound = self.modus_ponens(self.cite('CERTIFICATE-SUFFIX', result[1:]), self.assume(result))
            return self.implication(result, formula[2], self.compare_chain(child_bound, strict))

        cases = self.by_value(equation.first[2], template, leaf)
        formula = self.suffix_proposition(value, X, lt)
        self.lemma('NONEMPTY-CERTIFICATE-SUFFIX', formula,
                   self.rewrite_result(cases, self.symmetric(equation), template))

    def count_group_descent(self, smaller, parent, evidence):
        if sym('SELF-SELECTOR-SUFFIX') not in self.facts:
            self.suffix_bound(CERTIFICATES, 'CERTIFICATE-SUFFIX')
            self.suffix_bound(SELECTORS, 'SELECTOR-SUFFIX')
            self.strict_certificate_suffix()
        selector = smaller[1][1]
        certificates = selector[1][1]
        cert = self.modus_ponens(self.cite('NONEMPTY-CERTIFICATE-SUFFIX', (parent[1],)),
                                self.extract(certificates, evidence))
        sel = self.modus_ponens(self.cite('SELECTOR-SUFFIX', selector[1:]),
                               self.extract(selector, evidence))
        return self.transport(self.compare_chain(sel, cert), self.ordinal_comparison(smaller, parent))

    def cursor_natural(self, cursor_room):
        room = self.unfold(cursor_room)
        span = room.first[2]
        equation = self.chain(room, self.span_equal(span), self.unfold((GAP, span[2], span[1])))
        natural = self.cite('NFIX-NATURAL', (equation.first[2][1],))
        return self.transport_argument(natural, equation, 1)

    def measure_tail(self, tail):
        if not is_call(tail, PLUS):
            return self.natural(tail)
        branch = tail[1]
        if not is_call(branch, IF):
            return self.natural(tail)
        test = branch[1]
        branches = []
        for truth in (True, False):
            equality = self.simplify(tail, (self.assume(test, truth),), ())
            branches.append(self.transport_argument(self.natural(equality.first[2]), equality, 1))
        return self.cases(test, *branches)

    def cons_evidence(self, term):
        return self.fact('consp-cons', ((X, term[1]), (Y, term[2])))

    def proof_ordinal(self, term):
        """Establish the ordinal with exponent one and a finite remainder."""
        equation = self.simplify(term, (), (PROOF_MEASURE,))
        value = equation.first[2]
        coefficient, tail = value[1][2], value[2]
        room = coefficient[2]
        nat_r = self.cursor_natural(room)
        int_r = self.cite('NATURAL-INTEGER', (room,), nat_r)
        nonneg_r = self.cite('NATURAL-NONNEGATIVE', (room,), nat_r)
        pos_c = self.cite('POSITIVE-ONE-PLUS', (room,), int_r, nonneg_r)
        int_c = self.type_of(coefficient, (int_r,))
        positive_coeff = self.prove((POSP, coefficient), (int_c, pos_c), (POSP,))
        nat_tail = self.measure_tail(tail)
        ord_tail = self.cite('NATURAL-ORDINAL', (tail,), nat_tail)
        tail_int = self.cite('NATURAL-INTEGER', (tail,), nat_tail)
        tail_finite = self.cite('INTEGER-FINITE', (tail,), tail_int)
        unit = self.cite('NATURAL-ORDINAL', (ONE,), self.natural(ONE))
        tail_atom = self.simplify_first(tail_finite, (), (O_FINP, sym('ATOM', 'COMMON-LISP')))
        first_exponent = (sym('O-FIRST-EXPT'), tail)
        exp_eq = self.simplify(first_exponent, (tail_finite,), (sym('O-FIRST-EXPT'),))
        less = self.transport(self.prove(positive(ONE)), self.ordinal_comparison(ZERO, ONE))
        less = self.transport_argument(less, exp_eq, 1)
        ordinal = self.unfold((ORDINALP, value))
        known = (self.cons_evidence(value), self.cons_evidence(value[1]), positive_coeff, ord_tail,
                 tail_finite, tail_atom, unit, less)
        reduction = self.simplify(ordinal.first[2], known, ORDINAL_DEFINITIONS)
        ordinal = self.chain(ordinal, reduction)
        if ordinal.first[2] == TRUE:
            proof = self.true_from_eq(ordinal)
        elif ordinal.first[2] == (ORDINAL_LESS, ZERO, ONE):
            unit_step = self.transport(self.prove(positive(ONE)), self.ordinal_comparison(ZERO, ONE))
            proof = self.transport(unit_step, ordinal)
        else:
            raise ValueError('Could not simplify ordinal constructor', write(ordinal.first[2]))
        return self.transport_argument(proof, equation, 1)

    def ordinal_first_less(self, after, before, evidence):
        """Compare the leading coefficients when the byte position advances."""
        smaller_coeff, larger_coeff = after[1][2], before[1][2]
        smaller_room, larger_room = smaller_coeff[2], larger_coeff[2]
        expressions = (CURSOR_ROOM, CURSOR_ADVANCE)
        smaller_span = self.simplify(smaller_room, (), expressions)
        larger_span = self.simplify(larger_room, (), expressions)
        descent = self.runtime_span(smaller_span.first[2], larger_span.first[2], evidence)
        descent = self.transport_argument(descent, smaller_span, 1)
        descent = self.transport_argument(descent, larger_span, 2)
        integer_after, integer_before = (
            self.cite('NATURAL-INTEGER', (room,), self.cursor_natural(room))
            for room in (smaller_room, larger_room))
        numeric = self.tidy(self.rewrite(descent, self.cite('FINITE-ORDER', (smaller_room, larger_room),
                                                            integer_after, integer_before)))
        diff_eq = self.comparison(smaller_room, larger_room, (integer_after, integer_before))
        positive_delta = self.tidy(self.rewrite(numeric, diff_eq))
        integers = (integer_after, integer_before)
        less = self.less_from_difference(smaller_coeff, larger_coeff, positive_delta, integers)
        coeff_equal = EQUAL, smaller_coeff, larger_coeff
        assume_equal = self.assume(coeff_equal)
        contradiction = self.rewrite(less, assume_equal, (1, 1))
        weak = self.cite('WEAK-REFLEXIVE', (larger_coeff,), self.type_of(larger_coeff, integers))
        unequal = self.front(self.cut(contradiction, weak), neg(coeff_equal))
        return self.ordinal_comparison_step(after, before, less, unequal)

    def ordinal_comparison_step(self, after, before, numeric, unequal=None):
        term = ORDINAL_LESS, after, before
        equation = self.unfold(term)
        known = [self.cons_evidence(value) for value in (after, before)]
        if unequal:
            known.append(unequal)
        reduced = self.simplify(equation.first[2], known, ORDINAL_DEFINITIONS)
        equation = self.chain(equation, reduced)
        if equation.first[2] != numeric.first:
            raise ValueError('Unexpected ordinal comparison', write(equation.first[2]), write(numeric.first))
        return self.transport(numeric, equation)

    def ordinal_tail_less(self, smaller, parent, evidence):
        equations = [self.simplify(term, evidence, (PROOF_MEASURE,)) for term in (smaller, parent)]
        after, before = [proof.first[2] for proof in equations]
        tails = [value[2] for value in (after, before)]
        unresolved = []
        for tail in tails:
            if not is_call(tail, PLUS) or not is_call(tail[1], IF):
                continue
            test = tail[1][1]
            if test not in unresolved:
                unresolved.append(test)
        if unresolved:
            test = unresolved[0]
            yes = self.ordinal_tail_less(smaller, parent, (*evidence, self.assume(test)))
            no = self.ordinal_tail_less(smaller, parent, (*evidence, self.assume(test, False)))
            return self.cases(test, yes, no)
        less = self.prove(lt(*tails))
        inner = self.transport(less, self.ordinal_comparison(*tails))
        step = self.ordinal_comparison_step(after, before, inner)
        for index, equation in enumerate(equations, 1):
            step = self.transport_argument(step, equation, index)
        return step

    def proof_entry_descent(self, smaller, parent, evidence):
        small = self.simplify(smaller, (), (PROOF_MEASURE,))
        large = self.simplify(parent, (), (PROOF_MEASURE,))
        after, before = small.first[2], large.first[2]
        if after[1] != before[1]:
            step = self.ordinal_first_less(after, before, evidence)
        else:
            return self.ordinal_tail_less(smaller, parent, evidence)
        for index, equation in enumerate((small, large), 1):
            step = self.transport_argument(step, equation, index)
        return step

    def prove_goal(self, clause, name):
        goal = clause[-1]
        if is_call(goal, ORDINALP):
            return self.ordinal(goal[1])
        _, smaller, parent = goal
        evidence = self.conditions(clause)
        if name == checker('WALK-TERMINATION-TERM'):
            return self.phase_descent(smaller, parent, evidence)
        if name == checker('READ-COUNT-GROUPS'):
            return self.count_group_descent(smaller, parent, evidence)
        if name == checker('CHECK-PROOF-ENTRIES'):
            return self.proof_entry_descent(smaller, parent, evidence)
        if is_call(parent, SPAN) and is_call(smaller, SPAN):
            return self.runtime_span(smaller, parent, evidence)
        if is_call(parent, NATIVE_NFIX) and is_call(smaller, NATIVE_NFIX):
            if name == checker('DECIMAL-DIGIT'):
                return self.bounded_difference(smaller, parent, evidence)
            if name == checker('BUILD-IMPORT-INDEX'):
                return self.index_halves(smaller, parent, evidence)
            if name == checker('HIGHEST-DECIMAL-PLACE'):
                return self.decimal_bound(smaller, parent, evidence)
            if name == checker('DECIMAL-CHARACTERS'):
                return self.fraction_of(smaller, parent, evidence)
            return self.countdown(smaller, parent, evidence)
        if is_call(parent, CURSOR_ROOM) and is_call(smaller, CURSOR_ROOM):
            functions = (CURSOR_ROOM, CURSOR_ADVANCE)
            first = self.simplify(smaller, (), functions)
            second = self.simplify(parent, (), functions)
            step = self.runtime_span(first.first[2], second.first[2], evidence)
            step = self.transport_argument(step, first, 1)
            return self.transport_argument(step, second, 2)
        raise ValueError('Unsupported measure', write(parent))


def complete(output):
    """Discharge the entries that require the source's termination lemmas."""
    lib = Derivation()
    library_path = str(output / 'library.statements')
    source_path = str(output / 'checker.statements')
    library, _ = read_forms(library_path)
    statements, packages = read_forms(source_path, library_path)
    proof_path = output / 'checker.proofs'
    proofs, _ = read_forms(str(proof_path), library_path, source_path)
    names = list(obligations(statements))
    entries = dict(zip(names, groups(proofs, len(names))))
    prepared = False
    output_forms = [reader.IN_ACL2]
    established = 0

    for word, data in map(lambda event: reader.semantic(event, packages), library):
        if word == b'define':
            for definition in data[1:]:
                lib.add_definition(*freeze(definition))

    for event in statements:
        word, data = reader.semantic(event, packages)
        if word != b'define':
            continue
        rulers, *definitions = freeze(data)
        name = definitions[0][0]
        if name in entries:
            forms = entries[name]
            if forms[-1][0] == b'skip':
                first_helper = len(lib.entries)
                if not prepared:
                    lib.install_nfix()
                    prepared = True
                measured = {row[0]: freeze(row[1]) for _, row in measures([event])}
                clauses = goals(definitions, measured, recursive_calls(rulers, definitions))
                proofs = []
                for clause in clauses:
                    step = lib.prove_goal(clause, name)
                    if not set(step.actual) - {FALSE} <= set(clause):
                        raise ValueError(f"The derivation for {write(name).decode('ascii')} "
                                         "requires a hypothesis outside its obligation.")
                    proofs.append(serialize(step, clause))
                output_forms.extend(lib.entries[first_helper:])
                output_forms.append(reader.canonical(forms[:-1], SPELLING))
                output_forms.append(line('by', *(measured[fn] for fn, _, _ in definitions), *proofs))
                established += 1
            else:
                output_forms.append(reader.canonical(forms, SPELLING))
        for definition in definitions:
            lib.add_definition(*definition)

    updated = proof_path.with_suffix('.complete')
    updated.write_bytes(b''.join(output_forms))
    updated.replace(proof_path)
    print(f"Compiled prover entries for the checker: {len(names) - established}")
    print(f"Entries with source-specific derivations: {established}")


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 -B review/self/derivations.py OUTPUT")
    try:
        complete(Path(sys.argv[1]))
    except (OSError, ValueError, reader.ReadError) as error:
        sys.exit(str(error))
