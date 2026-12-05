"""Translate the checker's trace into ACL2 events."""

from functools import lru_cache
from itertools import islice
import os
import sys
from typing import NamedTuple

sys.path.insert(0, "checks")
import reader


def symbol(package, name):
    return ("sym", package.encode("latin-1"), name.encode("latin-1"))


NIL = symbol("COMMON-LISP", "NIL")
T = symbol("COMMON-LISP", "T")
QUOTE = symbol("COMMON-LISP", "QUOTE")
NOT = symbol("COMMON-LISP", "NOT")
MINIMAL = "(theory 'minimal-theory)"
SHARE_AT = 4096


class Pair:
    """Conses in the trace share their children, even across proof steps."""

    __slots__ = ("car", "cdr", "size")

    def __init__(self, car, cdr):
        self.car, self.cdr = car, cdr
        self.size = min(SHARE_AT, 1 + datum_size(car) + datum_size(cdr))


class Step(NamedTuple):
    name: str
    clause: object
    reason: str = ""


def datum_size(value):
    return value.size if isinstance(value, Pair) else 1


def elements(value):
    while isinstance(value, Pair):
        yield value.car
        value = value.cdr
    if value != NIL:
        raise ValueError("A list in the trace has a dotted tail.")


def read_trace(path):
    """Read the verdict and the directed acyclic graph of trace records."""
    nodes = []
    with path.open("rb") as trace:
        for kind, args in reader.forms(trace.read()):
            if kind == b"pair":
                car, cdr = args
                nodes.append(Pair(nodes[car], nodes[cdr]))
            elif kind == b"atom":
                nodes.append(args[0])
            elif kind == b"symbol":
                package, name = args
                nodes.append(("sym", package[1], name[1]))
            elif kind == b"root":
                root = nodes[args[0]]
                return root.car[1].decode("ascii"), list(elements(root.cdr)), nodes
    raise ValueError("The checker trace has no root.")


def lisp_string(value):
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def name_part(value):
    value = value.decode("latin-1")
    return "|" + value.replace("\\", "\\\\").replace("|", "\\|") + "|"


def native_symbol(value):
    if value == NIL:
        return "nil"
    if value == T:
        return "t"
    return name_part(value[1]) + "::" + name_part(value[2])


def lisp_list(items):
    return "(" + " ".join(items) + ")"


def write_lisp(path, forms):
    path.write_bytes(("\n".join(forms) + "\n").encode("latin-1"))


@lru_cache(maxsize=None)
def term_symbols(term, functions):
    found, seen, stack = set(), set(), [term]
    while stack:
        node = stack.pop()
        if not isinstance(node, Pair):
            if not functions:
                found.add(node)
            continue
        if node.car == QUOTE or node in seen:
            continue
        seen.add(node)
        stack.extend(elements(node.cdr))
        if functions:
            if isinstance(node.car, Pair):
                _, _, body = elements(node.car)
                stack.append(body)
            else:
                found.add(node.car)
    return frozenset(found)


def term_variables(term):
    return term_symbols(term, False)


def term_functions(term):
    return term_symbols(term, True)


def clear_caches():
    term_symbols.cache_clear()


def order_variables(clause):
    """Visit each variable by first occurrence in a term position."""
    variables = {}
    todo = list(reversed(list(elements(clause))))
    while todo:
        term = todo.pop()
        if not isinstance(term, Pair):
            variables[term] = None
        elif term.car != QUOTE:
            todo.extend(reversed(list(elements(term.cdr))))
    return variables


def at_position(values, index):
    return next(islice(elements(values), index - 1, index))


def at_path(clause, path):
    value = at_position(clause, path[0])
    for index in path[1:]:
        value = at_position(value.cdr, index)
    return value


def match_instances(pairs):
    """Find the bindings for the premise theorem's simultaneous instance."""
    bindings = {}
    todo = list(pairs)
    while todo:
        pattern, value = todo.pop()
        if not isinstance(pattern, Pair):
            if bindings.setdefault(pattern, value) != value:
                raise ValueError("A repeated variable has different values in a trace match.")
        elif pattern.car == QUOTE:
            if pattern is not value:
                raise ValueError("Different constants in a trace match.")
        else:
            if not isinstance(value, Pair) or pattern.car != value.car:
                raise ValueError("Different function positions in a trace match.")
            args, actuals = list(elements(pattern.cdr)), list(elements(value.cdr))
            if len(args) != len(actuals):
                raise ValueError("Different arities in a trace match.")
            todo.extend(zip(args, actuals))
    return bindings.items()


# The computed hint for a definition's measure conjecture, as events that
# define it with names that begin with PREFIX.  For a goal with a literal
# (o< ...) or (o-p ...), the hint uses each termination proof among NAMES
# whose formula has that literal, or all of NAMES when none has one.  A name
# that is not a symbol, such as a functional instance, is always used.  The
# formula of a proof is a clause, a disjunction that ACL2 stores as nested
# IF terms.
def measure_hint_events(prefix):
    literals, uses, hint = (prefix + "MEASURE-LITERALS", prefix + "MEASURE-USES",
                            prefix + "MEASURE-HINT")
    return f"""(local (defun {literals} (term)
  (declare (xargs :mode :program))
  (cond ((and (consp term) (eq (car term) 'if) (consp (cdr term))
              (consp (cddr term)) (consp (cdddr term))
              (or (equal (caddr term) ''t) (equal (caddr term) (cadr term))))
         (append ({literals} (cadr term)) ({literals} (cadddr term))))
        ((and (consp term) (member-eq (car term) '(o< o-p))) (list term))
        (t nil))))
(local (defun {uses} (clause names wrld)
  (declare (xargs :mode :program))
  (cond ((atom names) nil)
        ((or (not (symbolp (car names)))
             (intersectp-equal ({literals} (formula (car names) nil wrld)) clause))
         (cons (car names) ({uses} clause (cdr names) wrld)))
        (t ({uses} clause (cdr names) wrld)))))
(local (defun {hint} (clause names wrld)
  (declare (xargs :mode :program))
  (let ((use ({uses} clause names wrld)))
    (cond (use (list :use use))
          ((intersectp-equal ({literals} (disjoin clause)) clause) (list :use names))
          (t nil)))))"""


class Book:
    def __init__(self, directory, records, nodes, refused, ground_facts):
        self.directory = directory
        self.records = records
        self.packages = {}
        used = {node[2] for node in nodes
                if isinstance(node, tuple) and node[:2] == ("sym", b"ACL2")}
        self.prefix = "BOYMOO-STEP-"
        while any(name.startswith(self.prefix.encode("ascii")) for name in used):
            self.prefix += "X"
        self.items = []
        self.pending = None
        self.definition = None
        self.proofs = []
        self.function_names = {}
        self.choice_variables = {}
        self.native_constraint_hints = False
        self.expansion = False
        self.axioms = False
        self.source = ""
        self.refused = refused
        self.admissions = {}
        self.omitted = {}
        self.missing = {}
        self.ground_facts = ground_facts
        self.proven = {}
        self.hidden = {}
        for rec in records:
            _, _, line, _ = elements(rec)
            word, *args = elements(line)
            if word[2] in (b"PACKAGE", b"HIDDEN-PACKAGE"):
                name, imports = args
                self.packages[name[1]] = (word[2] == b"HIDDEN-PACKAGE", imports)
        for name, (hidden, _) in self.packages.items():
            if hidden:
                self.hidden[name] = self.prefix + "SEED-" + str(len(self.hidden) + 1)

    def name(self, suffix):
        return self.prefix + str(suffix)

    def proof_name(self, proof_input, suffix):
        return self.name("LIBRARY-" + suffix if proof_input == "library-proofs" else suffix)

    def atom(self, value):
        if isinstance(value, int):
            return str(value)
        kind, *args = value
        if kind == "sym":
            if value[1] in self.hidden:
                seed = self.hidden[value[1]]
                name = lisp_string(value[2].decode("latin-1"))
                self.expansion = True
                return f",(intern-in-package-of-symbol {name} *{seed}*)"
            return native_symbol(value)
        if kind == "str":
            return lisp_string(args[0].decode("latin-1"))
        if kind == "ratio":
            return f"{args[0]}/{args[1]}"
        if kind == "complex":
            return "#c" + lisp_list(self.atom(a) for a in args)
        if kind == "char":
            self.expansion = True
            return f",(code-char {args[0]})"
        raise ValueError("An unknown kind of ACL2 datum in the trace.")

    def datum(self, value):
        stack, output = [value], []
        while stack:
            item = stack.pop()
            if isinstance(item, str):
                output.append(item)
            elif not isinstance(item, Pair):
                output.append(self.atom(item))
            else:
                parts = ["(", item.car]
                rest = item.cdr
                while isinstance(rest, Pair):
                    parts.extend((" ", rest.car))
                    rest = rest.cdr
                if rest != NIL:
                    parts.extend((" . ", rest))
                parts.append(")")
                stack.extend(reversed(parts))
        return "".join(output)

    def symbol_expression(self, value):
        text = self.atom(value)
        return text[1:] if text.startswith(",") else "'" + text

    def call(self, term, render):
        head = term.car
        if isinstance(head, Pair):
            formals, body = elements(head.cdr)
            name = f"(lambda {self.datum(formals)} {self.term(body)})"
        else:
            name = self.atom(self.function_names.get(head, head))
        return lisp_list([name, *(render(arg) for arg in elements(term.cdr))])

    def term(self, value):
        if not isinstance(value, Pair) or value.car == QUOTE:
            return self.datum(value)
        if datum_size(value) < SHARE_AT:
            return self.call(value, self.term)
        # Assign shared subterms in dependency order in the enclosing scope.
        incoming = {}
        bindings = {}
        forms = []

        def visit(term):
            if not isinstance(term, Pair) or term.car == QUOTE:
                return
            incoming[term] = incoming.get(term, 0) + 1
            if incoming[term] == 1:
                for arg in elements(term.cdr):
                    visit(arg)

        def render(term):
            if term in bindings:
                return bindings[term]
            if not isinstance(term, Pair) or term.car == QUOTE:
                return self.datum(term)
            form = self.call(term, render)
            if incoming[term] > 1:
                var = self.name("LET-" + str(len(forms) + 1))
                forms.append(f"({var} {form})")
                bindings[term] = var
                return var
            return form

        visit(value)
        form = render(value)
        return f"(let* ({' '.join(forms)}) {form})" if forms else form

    def clause(self, clause):
        lits = [self.term(term) for term in elements(clause)]
        if len(lits) == 1:
            return lits[0]
        return lisp_list(["or"] + lits) if lits else "nil"

    def emit(self, event):
        if self.expansion:
            event = f"(make-event (value `{event}))"
        self.expansion = False
        self.items.append((self.source, event))

    def reuse_or_admit(self, event, present, matches, reused="(value-triple :invisible)"):
        self.expansion = False
        self.emit(f"""(make-event
  (let ((world (w state)))
    (cond ((not {present}) (value `{event}))
          ({matches} (value `{reused}))
          (t (er soft 'steps "An existing ACL2 event differs from the library.")))))""")

    def unavailable(self, terms):
        for term in terms:
            for fn in sorted(term_functions(term)):
                if fn in self.missing:
                    return self.missing[fn]
        return None

    def omit(self, names, reason):
        self.omitted[self.source] = reason
        for name in names:
            self.missing[name] = reason
        self.expansion = False

    def admit(self, names, reason=None, terms=()):
        label = ", ".join(native_symbol(name) for name in names)
        self.admissions[self.source] = (label, reason)
        failed = self.refused.get(self.source) or self.unavailable(terms)
        if failed:
            self.omit(names, failed)
        return not failed

    def theorem(self, name, formula, *, use=(), extra="", theory=None, library_term=None):
        hints = []
        if use:
            hints.append(":use " + lisp_list(use))
        if theory:
            hints.append(":in-theory " + theory)
        if extra:
            hints.append(extra)
        text = f"(defthm {name} {formula}\n  :rule-classes nil"
        if hints:
            text += '\n  :hints (("Goal" ' + " ".join(hints) + "))"
        text += ")"
        if library_term is not None:
            stored = f"(getpropc `{name} 'theorem nil world)"
            matches = f"(equal {stored} `{self.datum(library_term)})"
            self.reuse_or_admit(text, stored, matches)
        else:
            self.emit(text)

    def define(self, args, measures=(), obligations=(), assumption=None, library=False,
               reclassify=None):
        rulers, *definitions = args
        definitions = [list(elements(definition)) for definition in definitions]
        names = [fn for fn, _, _ in definitions]
        if not self.admit(names, assumption, [body for _, _, body in definitions] + list(measures)):
            return
        forms, declarations = [], []
        present, matches = [], []
        for i, (name, formals, body) in enumerate(definitions):
            decl = [":verify-guards nil", ":ruler-extenders " + self.datum(rulers)]
            if not reclassify:
                decl.append(":normalize nil")
            if measures:
                decl.append(":measure " + self.term(measures[i]))
                decl.append(":well-founded-relation o<")
            if i == 0 and obligations:
                if assumption is None and all(isinstance(name, str) and not name.startswith("(")
                                              for name in obligations):
                    # Each goal of ACL2's measure conjecture uses only the
                    # termination proofs that conclude one of its measure
                    # literals (measure_hint_events).  Citing all of them in
                    # the first goal makes ACL2 split on each one in turn.
                    decl.append(':hints (("Goal" :in-theory (theory \'minimal-theory))'
                                f" ({self.name('MEASURE-HINT')} clause '{lisp_list(obligations)} world))")
                else:
                    # Functional instances are cited in the first goal,
                    # before ACL2 simplifies it.
                    theory = " :in-theory (theory 'minimal-theory)" if assumption is None else ""
                    decl.append(':hints (("Goal" :use ' + lisp_list(obligations) + theory + "))")
            fn, formal_text, body = self.atom(name), self.datum(formals), self.datum(body)
            declarations.append(f"({fn} (declare (xargs {' '.join(decl)})))")
            if library:
                known = f"(function-symbolp `{fn} world)"
                present.append(known)
                matches.append(f"(and {known} (not (programp `{fn} world))"
                               f" (equal (formals `{fn} world) `{formal_text})"
                               f" (equal (getpropc `{fn} 'unnormalized-body nil world) `{body}))")
            if measures:
                # The other branch fixes the single result signature for
                # definitions whose recursive calls are in tail position.
                body = f"(if t {body} nil)"
            forms.append(f"(defun {fn} {formal_text}\n"
                         f"  (declare (xargs {' '.join(decl)}))\n"
                         f"  {body})")
        text = forms[0] if len(forms) == 1 else "(mutual-recursion\n " + "\n ".join(forms) + ")"
        if reclassify:
            self.emit("(verify-termination\n " + "\n ".join(declarations) + ")")
        elif library:
            self.reuse_or_admit(text, lisp_list(["or", *present]), lisp_list(["and", *matches]))
        else:
            self.emit(text)

    def constrain(self, args, witnesses=(), obligations=(), assumption=None, library=False):
        signatures, formulas = map(elements, args)
        signatures = [tuple(elements(sig)) for sig in signatures]
        formulas = [list(elements(formula)) for formula in formulas]
        intro = [fn for fn, _ in signatures] + [name for name, _ in formulas]
        if not self.admit(intro, assumption, [formula for _, formula in formulas]):
            return
        for fn, arity in signatures:
            if 2 * arity > self.addressable_memory():
                self.omit(intro, f"{self.source} requires an explicit signature for "
                          f"{native_symbol(fn)} with {arity} arguments")
                return
        for witness in witnesses:
            if witness in self.missing:
                self.omit(intro, self.missing[witness])
                return
        names = [self.atom(fn) for fn, _ in signatures]
        interface, local = [], []
        for i, (name, (_, arity)) in enumerate(zip(names, signatures)):
            interface.append(f"(({name}{' *' * arity}) => *)")
            formals = [self.name("ARG-" + str(j)) for j in range(arity)]
            formals_text = lisp_list(formals)
            if witnesses:
                call = lisp_list([self.atom(witnesses[i]), *formals])
                local.append(f"""(local (make-event
  (let* ((call '{call})
         (count (len (stobjs-out (car call) (w state))))
         (body (if (< 1 count) (list 'mv-list count call) call)))
    (value (list 'defun '{name} '{formals_text} body)))))""")
            else:
                local.append(f"(local (defun {name} {formals_text} nil))")
        exported = []
        for i, (name, formula) in enumerate(formulas):
            hint = ""
            if obligations and obligations[i]:
                enable = "(enable " + " ".join(names) + ")"
                hint = f' :hints (("Goal" :use ({obligations[i]}) :in-theory {enable}))'
            exported.append(f"(defthm {self.atom(name)} {self.term(formula)}"
                            f" :rule-classes nil{hint})")
        event = f"(encapsulate {lisp_list(interface)}\n " + "\n ".join(local + exported) + ")"
        if library:
            self.reuse_constraint(event, names, signatures, formulas)
        else:
            self.emit(event)

    def reuse_constraint(self, event, names, signatures, formulas):
        present = [f"(function-symbolp `{fn} world)" for fn in names]
        matches = [f"(and {known} (not (programp `{fn} world))"
                   f" (equal (len (formals `{fn} world)) {arity}))"
                   for fn, known, (_, arity) in zip(names, present, signatures)]
        facts = []
        if formulas:
            self.native_constraint_hints = True
        helper = self.name("CONSTRAINT-ORIGIN")
        for name, formula in formulas:
            native_name, native_term = self.atom(name), self.datum(formula)
            formula = self.term(formula)
            facts.append(f"""(make-event
  (let ((world (w state)))
    (if (equal (getpropc '{native_name} 'theorem nil world) '{native_term})
        (value '(value-triple :invisible))
      (mv-let (owner constraints origins)
        (constraint-info '{names[0]} world)
        (let* ((use (and owner ({helper} '{native_term} constraints origins)))
               (event '(defthm {native_name} {formula} :rule-classes nil)))
          (value (if use (append event (list :hints (list (list "Goal" :use use))))
                   event)))))))""")
        reused = lisp_list(["progn", *facts]) if facts else "(value-triple :invisible)"
        self.reuse_or_admit(event, lisp_list(["or", *present]), lisp_list(["and", *matches]), reused)

    @staticmethod
    def addressable_memory():
        try:
            pages, size = os.sysconf("SC_PHYS_PAGES"), os.sysconf("SC_PAGE_SIZE")
            if pages > 0 and size > 0:
                return min(sys.maxsize, pages * size)
        except (ValueError, OSError):
            pass
        return sys.maxsize

    def statement(self, word, args, pending, assumption=None, library=False):
        if word in ("package", "hidden-package", "reserve", "bogus-mutual-recursion"):
            return
        if pending:
            self.pending = (self.source, word, args)
        elif word == "define":
            self.define(args, assumption=assumption, library=library)
        elif word == "verify-termination":
            if self.admit(args[:1], assumption):
                self.emit(lisp_list(["verify-termination", *map(self.datum, args[:-1])]))
        elif word == "defstobj":
            if self.admit(args[:1], assumption):
                self.emit(f"(defstobj {self.atom(args[0])})")
        elif word == "constrain":
            self.constrain(args, assumption=assumption, library=library)
        elif word == "choose":
            fn, bound, free, body, free2, *options = args
            if not self.admit([fn], assumption, [body]):
                return
            strengthen = " :strengthen t" if free2 != NIL or options else ""
            if free2 != NIL:
                self.choice_variables[fn] = (list(elements(bound)), list(elements(free)),
                                             list(elements(free2)))
            name = self.atom(fn)
            self.emit(f"(defchoose {name} {self.datum(bound)} {self.datum(free)}"
                      f" {self.datum(body)}{strengthen})")
        elif word == "axiom":
            if not self.admit(args[:1], assumption, args[1:]):
                return
            self.axioms = True
            name = self.atom(args[0])
            self.emit(f"(defaxiom {name} {self.term(args[1])} :rule-classes nil)")
        elif word == "theorem":
            if self.admit(args[:1], assumption, args[1:]):
                name, formula = self.atom(args[0]), self.term(args[1])
                self.theorem(name, formula, library_term=args[1] if library else None)

    def instance(self, premise, substitution):
        name, clause, _ = premise
        variables = frozenset().union(*(term_variables(x) for x in elements(clause)))
        bindings = [(var, term) for var, term in substitution if var in variables]
        if not bindings:
            return name
        return lisp_list([":instance", name,
                          *(f"({self.atom(var)} {self.term(term)})" for var, term in bindings)])

    def citation(self, name):
        if name not in self.choice_variables:
            return self.atom(name)
        bound, free, second = self.choice_variables[name]
        quoted = {v: self.symbol_expression(v) for v in bound + free + second}
        formals = lisp_list(["list", *(quoted[v] for v in free)])
        avoid = lisp_list(["list", *(quoted[v] for v in bound + free)])
        targets = lisp_list(["list", *(f"(list {quoted[v]})" for v in second)])
        self.expansion = True
        return (f"(:instance {self.atom(name)}"
                f" ,@(pairlis$ (generate-variable-lst-simple {formals} {avoid}) {targets}))")

    def induction(self, name, first, second, args):
        conclusion, measure, subs = args
        formula = self.term(conclusion)
        if subs == NIL:
            self.theorem(name, formula, use=(second.name,), theory=MINIMAL)
            return

        measure_text = self.term(measure)
        changed = term_variables(conclusion) | term_variables(measure)
        substitutions = [dict(map(elements, elements(sub))) for sub in elements(subs)]
        substitutions = [{var: term for var, term in sub.items() if var in changed}
                         for sub in substitutions]
        variables = sorted(changed.union(*(term_variables(term)
                                           for sub in substitutions for term in sub.values())))
        variable_names = [self.atom(v) for v in variables]
        rank = name + "-RANK"
        scheme = name + "-SCHEME"
        lemma = name + "-INDUCTION"
        calls = []
        facts = [second.name]
        for substitution in substitutions:
            replacements = [self.term(substitution.get(v, v)) for v in variables]
            bind = [f"({var} {term})" for v, var, term in zip(variables, variable_names, replacements)
                    if v in substitution]
            new_measure = f"(let {lisp_list(bind)} {measure_text})" if bind else measure_text
            call = lisp_list([scheme, new_measure, *replacements])
            calls.append(f"(if (and (o-p {new_measure}) (o< {new_measure} {rank})) {call} nil)")
            facts.append(self.instance(first, substitution.items()))
        name_list = lisp_list([rank, *variable_names])
        self.emit(f"(defun {scheme} {name_list}\n"
                  f"  (declare (xargs :measure (if (o-p {rank}) {rank} 0)"
                  " :well-founded-relation o< :ruler-extenders :all :verify-guards nil))\n"
                  f"  (if (o-p {rank}) (list {' '.join(calls)}) nil))")
        induction = lisp_list([scheme, rank, *variable_names])
        self.emit(f"(defthm {lemma} (implies (equal {rank} {measure_text}) {formula})\n"
                  "  :rule-classes nil\n"
                  f'  :hints (("Goal" :induct {induction})\n'
                  f"          '(:use {lisp_list(facts)} :do-not-induct t)))")
        self.theorem(name, formula, use=(f"(:instance {lemma} ({rank} {measure_text}))",),
                     theory=MINIMAL)

    def rewrite_step(self, name, tag, operands, first, second, formula):
        if isinstance(operands[0], Pair):
            path = tuple(elements(operands[0]))
            index = operands[1] if len(operands) == 2 else 1
        else:
            path, index = operands, 1
        equality = at_position(first.clause, index)
        pattern = at_position(equality.cdr, 1 if tag == 5 else 2)
        bindings = match_instances(((pattern, at_path(second.clause, path)),))
        use = (self.instance(first, bindings), second.name)
        test = self.term(equality)
        bind = [f"({self.atom(var)} {self.term(term)})" for var, term in bindings if var != term]
        if bind:
            test = f"(let {lisp_list(bind)} {test})"
        self.theorem(name, formula, use=use, extra=f":cases ({test}) :do-not-induct t",
                     theory=MINIMAL)

    def step(self, name, tag, operands, premises, clause):
        formula = self.clause(clause)
        if tag == "cite":
            citation, = operands
            if isinstance(citation, int):
                citation = self.ground_facts[-citation - 1]
            if citation[0] == "str":
                self.theorem(name, formula)
            else:
                self.theorem(name, formula, use=(self.citation(citation),))
        elif tag in ("relative", 3):
            self.theorem(name, formula, use=(premises[0].name,), theory=MINIMAL)
        elif tag in (1, 6, 7):
            self.theorem(name, formula, extra=":do-not-induct t")
        elif tag in (0, 2, 12):
            premise, = premises
            if tag == 0:
                literals = [lit for lit in elements(premise.clause)
                            if not (isinstance(lit, Pair) and lit.car == QUOTE
                                    and lit.cdr.car == NIL)]
                substitution = match_instances(zip(literals, (at_position(clause, i) for i in operands)))
            elif tag == 2:
                substitution = zip(operands[::2], operands[1::2])
            else:
                substitution = [(var, term) for var, term in
                                zip(order_variables(premise.clause), operands) if term != 0]
            self.theorem(name, formula, use=(self.instance(premise, substitution),), theory=MINIMAL)
        elif tag in (4, 10):
            first, second = premises
            i, j = operands or (1, 1)
            pattern, target = at_position(first.clause, i), at_position(second.clause, j)
            if tag == 4:
                assert target.car == NOT
                target = target.cdr.car
            else:
                assert pattern.car == NOT
                pattern = pattern.cdr.car
            bindings = match_instances(((pattern, target),))
            self.theorem(name, formula, use=(self.instance(first, bindings), second.name),
                         extra=":do-not-induct t", theory=MINIMAL)
        elif tag in (5, 9):
            self.rewrite_step(name, tag, operands, *premises, formula)
        elif tag == 8:
            self.induction(name, *premises, operands)
        else:
            raise ValueError(f"Unknown deduction in the trace: {tag}.")

    def replay_proof(self, prefix, trace):
        goal, records = elements(trace)
        steps = {}
        for ident, tag, operands, ids, clause in map(elements, elements(records)):
            if not isinstance(tag, int):
                tag = tag[2].decode("ascii").lower()
            operands = tuple(elements(operands))
            premises = [steps[i] for i in elements(ids)]
            reason = self.unavailable(elements(clause)) or next((s.reason for s in premises if s.reason), None)
            if tag == "cite":
                reason = reason or self.missing.get(operands[0])
            name = f"{prefix}-{ident}"
            if not reason:
                formula = self.clause(clause)
                self.expansion = False
                if formula in self.proven:
                    name = self.proven[formula]
                else:
                    self.step(name, tag, operands, premises, clause)
                    self.proven[formula] = name
            steps[ident] = Step(name, clause, reason)
        last = steps[next(reversed(steps))]
        reason = last.reason or self.unavailable(elements(goal))
        name = prefix + "-GOAL"
        if not reason:
            self.theorem(name, self.clause(goal), use=(last.name,), theory=MINIMAL)
        return Step(name, goal, reason), tuple(step.reason for step in steps.values())

    def add_proof(self, proof_input, number, kind, owner, trace, prefix, location):
        self.source = location
        goal, reasons = self.replay_proof(prefix, trace)
        self.proofs.append((proof_input, number, kind, owner, reasons, goal.reason))
        return goal

    def admit_measured(self, proof_input, number, location, pending, traces, measures, library):
        source, kind, definition = pending
        reclassify = None
        if kind == "verify-termination":
            reclassify, *_, data = definition
            _, *definition = elements(data)
        functions = [(fn, len(list(elements(formals))))
                     for fn, formals, _ in map(elements, definition[1:])]
        function_set = {fn for fn, _ in functions}
        owner = functions[0][0]

        def needs_abstraction(trace):
            goal, records = elements(trace)
            clauses = [goal, *(at_position(record, 5) for record in elements(records))]
            return any(term_functions(term) & function_set for clause in clauses
                       for term in elements(clause))

        dependent = [needs_abstraction(trace) for trace in traces]
        base = self.proof_name(proof_input, f"{number}-{len(self.proofs) + 1}")
        prefixes = [f"{base}-{i}" for i in range(1, len(traces) + 1)]
        if any(dependent):
            mapping = {fn: symbol("ACL2", f"{base}-ABSTRACT-{i}")
                       for i, (fn, _) in enumerate(functions)}
            self.source = source
            self.emit("(local (encapsulate\n ("
                      + "\n  ".join(f"(({self.atom(mapping[fn])}{' *' * n}) => *)"
                                     for fn, n in functions) + ")\n "
                      + "\n ".join(f"(local (defun {self.atom(mapping[fn])}"
                                     f" {lisp_list(self.name(f'ARG-{j}') for j in range(n))} nil))"
                                     for fn, n in functions) + "))")
        obligations = []
        for trace, abstract, prefix in zip(traces, dependent, prefixes):
            if abstract:
                self.function_names = mapping
                self.source = location
                first = len(self.items)
                goal, _ = self.replay_proof(prefix + "-ABSTRACT", trace)
                self.function_names = {}
                for i in range(first, len(self.items)):
                    position, event = self.items[i]
                    self.items[i] = (position, f"(local {event})")
                bindings = " ".join(f"({self.atom(abstract_name)} {self.atom(fn)})"
                                    for fn, abstract_name in mapping.items())
                hint = f"(:functional-instance {goal.name} {bindings})"
            else:
                goal = self.add_proof(proof_input, number, "measure", owner, trace, prefix, location)
                hint = goal.name
            obligations.append(None if goal.reason else hint)
        self.source = source
        assumption = "some termination deductions were unavailable" if None in obligations else None
        self.define(definition, measures, [name for name in obligations if name], assumption,
                    library, reclassify)
        for trace, abstract, prefix in zip(traces, dependent, prefixes):
            if abstract:
                self.add_proof(proof_input, number, "measure", owner, trace, prefix, location)

    def admit_theorem(self, proof_input, number, kind, args, trace, location, library):
        name, formula = args
        prefix = self.proof_name(proof_input, f"{number}-{len(self.proofs) + 1}")
        goal = self.add_proof(proof_input, number, kind, name, trace, prefix, location)
        if goal.reason:
            self.omit([name], goal.reason)
        elif self.admit([name]):
            self.theorem(self.atom(name), self.clause(goal.clause), use=(goal.name,),
                         theory=MINIMAL, library_term=formula if library else None)

    def read_proofs(self, proof_input, number, word, args, detail):
        location = self.source
        entry = self.definition or self.pending
        library = proof_input == "library-proofs" and self.definition is None
        if word == "define":
            if detail != NIL:
                self.definition = (self.source, word, args)
            else:
                self.define(args)
        elif word == "choose":
            self.statement(word, args, False)
        elif word == "lemma":
            self.admit_theorem(proof_input, number, word, (args[0], None), detail, location, False)
        elif word == "skip":
            self.source, kind, pending_args = entry
            assumption = "Boymoo took it from the library" if library else "Boymoo skipped its obligation"
            self.statement(kind, pending_args, False, assumption, library)
        elif word in ("by", "c"):
            self.source, kind, pending_args = entry
            parameters, traces = map(lambda data: list(elements(data)), elements(detail))
            if kind == "theorem":
                self.admit_theorem(proof_input, number, kind, pending_args, traces[0], location, library)
            elif kind in ("define", "verify-termination"):
                self.admit_measured(proof_input, number, location, entry, traces, parameters, library)
            elif kind == "constrain":
                owner = pending_args[0].car.car
                names = [self.proof_name(proof_input, f"{number}-{len(self.proofs) + i + 1}")
                         for i in range(len(traces))]
                goals = [self.add_proof(proof_input, number, "witness", owner, trace, name, location)
                         for trace, name in zip(traces, names)]
                self.source = entry[0]
                proofs = [None if goal.reason else goal.name for goal in goals]
                assumption = "some witness deductions were unavailable" if None in proofs else None
                self.constrain(pending_args, parameters, proofs, assumption, library)
            else:
                raise ValueError(f"Unknown pending event {kind}.")
        else:
            raise ValueError(f"Unknown proof entry in the trace: {word}.")
        if word in ("by", "c", "skip"):
            if self.definition:
                self.definition = None
            else:
                self.pending = None

    def render(self):
        for record in self.records:
            source, number, line, detail = elements(record)
            source = source[2].decode("ascii").lower()
            word, *args = elements(line)
            word = word[2].decode("ascii").lower()
            self.source = f"{source}:{number} ({word})"
            if source in ("proofs", "library-proofs"):
                self.read_proofs(source, number, word, args, detail)
            else:
                library = source == "library"
                assumption = "Boymoo took it from the library" if library else None
                self.statement(word, args, detail != NIL, assumption, library)

    def package_events(self, hidden_open=False):
        events = []
        for name, (hidden, imports) in self.packages.items():
            if not hidden or hidden_open:
                if hidden_open:
                    expression = "'" + lisp_list(native_symbol(x) for x in elements(imports))
                else:
                    expression = lisp_list(["list", *(self.symbol_expression(x)
                                                      for x in elements(imports))])
                    self.expansion = False
                events.append(f"(defpkg {lisp_string(name.decode('latin-1'))} {expression})")
        return events

    def write(self):
        self.directory.mkdir(parents=True, exist_ok=True)
        header = '(in-package "ACL2")'
        helpers = []
        if self.native_constraint_hints:
            origin = self.name("CONSTRAINT-ORIGIN")
            helpers.append(f"""(local (defun {origin} (formula constraints origins)
  (declare (xargs :mode :program))
  (cond ((endp origins) nil)
        ((equal formula (car constraints))
         (if (eq (caar origins) :theorem) (car origins) (cadar origins)))
        (t ({origin} formula (cdr constraints) (cdr origins))))))""")
        events = [header, "(set-ignore-ok t)", "(set-irrelevant-formals-ok t)",
                  "(set-bogus-mutual-recursion-ok t)", measure_hint_events(self.prefix), *helpers]
        previous = None
        for source, event in self.items:
            if source != previous:
                events.append(f'\n; {source}\n(value-triple (cw "~%STEPS INPUT {source}~%"))')
                previous = source
            events.append(event)
        write_lisp(self.directory / "book.lisp", events)
        packages = self.package_events()
        if self.hidden:
            write_lisp(self.directory / "symbols.lisp",
                       [header] + [
                           f"(defconst *{seed}-OPEN* '{native_symbol(symbol(name.decode('latin-1'), 'ACL2-PKG-WITNESS'))})"
                           for name, seed in self.hidden.items()])
            write_lisp(self.directory / "hidden.lisp",
                       [header, '(local (include-book "symbols" :uncertified-okp nil'
                        ' :defaxioms-okp nil :skip-proofs-okp nil :ttags nil))'] + [
                            f"(make-event (list 'defconst '*{seed}* (list 'quote *{seed}-OPEN*)))"
                            for seed in self.hidden.values()])
        return packages
