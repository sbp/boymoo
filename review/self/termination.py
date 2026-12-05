"""The walk and obligations of spec/logic.md, section 6."""

from collections import namedtuple

from proof import IF, ORDINALP, ORDINAL_LESS, QUOTE, compound, neg, quote, subst, sym, unique

ALL, LAMBDAS = (sym(name, "KEYWORD") for name in ("ALL", "LAMBDAS"))
RETURN_LAST = sym("RETURN-LAST")
MBE = quote(sym("MBE1-RAW"))

Call = namedtuple("Call", "caller callee actuals tests")


def recursive_calls(rulers, definitions):
    """Record calls in source order and carry signed tests through lambdas."""
    names = {definition[0] for definition in definitions}

    def extends(name):
        return rulers == ALL or (compound(rulers) and name in rulers)

    def walk(caller, term, tests, env, ruled=True):
        if not compound(term) or term[0] == QUOTE:
            return
        head, args = term[0], term[1:]
        if compound(head):
            _, formals, body = head
            for actual in args:
                yield from walk(caller, actual, tests, env, ruled and extends(LAMBDAS))
            bindings = dict(zip(formals, (subst(arg, env) for arg in args)))
            yield from walk(caller, body, tests, bindings, ruled)
        elif head == RETURN_LAST and args[0] == MBE:
            yield from walk(caller, args[2], tests, env, ruled)
        elif head == IF and ruled:
            test, yes, no = args
            yield from walk(caller, test, tests, env, extends(IF))
            literal = subst(test, env)
            yield from walk(caller, yes, tests + ((literal, True),), env)
            yield from walk(caller, no, tests + ((literal, False),), env)
        else:
            if head in names:
                yield Call(caller, head, tuple(subst(arg, env) for arg in args), tests)
            for arg in args:
                yield from walk(caller, arg, tests, env, ruled and extends(head))

    for name, _, body in definitions:
        yield from walk(name, body, (), {})


def obligation_cases(definitions, measures, calls):
    formals = {name: args for name, args, _ in definitions}
    for name, _, _ in definitions:
        yield ((ORDINALP, measures[name]),), None
    for call in calls:
        tests = tuple(neg(test) if holds else test for test, holds in call.tests)
        smaller = subst(measures[call.callee], dict(zip(formals[call.callee], call.actuals)))
        yield tests + ((ORDINAL_LESS, smaller, measures[call.caller]),), call


def obligations(definitions, measures, calls):
    return unique(clause for clause, _ in obligation_cases(definitions, measures, calls))
