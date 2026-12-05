"""Certify each deduction of a Boymoo certificate in ACL2."""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import perf_counter

sys.path.insert(0, "review")
from verify import GROUND, INPUTS, agree, checker_sources, verdicts

from book import Book, clear_caches, elements, lisp_string, native_symbol, read_trace, write_lisp
from book import reader

BUILD = Path(os.environ.get("BOYMOO_SCRATCH") or "build/steps")
SELF = Path(os.environ.get("REVIEW_SELF") or "build/self")
EMPTY = BUILD / "empty"
VERSION = '(ld "checks/version.lsp")'
QUIET = "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
STRICT = ":uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil"
TIMED_OUT = b"\nSTEPS TIMED OUT\n"


def acl2(forms, log, timeout=120):
    commands = list(forms) + ["(good-bye)"]
    source = ("\n".join(commands) + "\n").encode("latin-1")
    with log.open("wb") as stream:
        try:
            result = subprocess.run(["acl2"], input=source, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=timeout)
        except subprocess.TimeoutExpired:
            result = None
    if result is None:
        with log.open("ab") as stream:
            stream.write(TIMED_OUT)
        print(f"ACL2 timed out. See {log}.", file=sys.stderr)
        return False
    return result.returncode == 0


def certify(stem, portcullis, *, axioms=False, limit=120):
    stem.with_suffix(".cert").unlink(missing_ok=True)
    lsp = stem.with_suffix(".lsp")
    write_lisp(lsp, [*portcullis, '(value-triple (cw "~%STEPS PORTCULLIS OK~%"))'])
    flag = "t" if axioms else "nil"
    book = lisp_string(str(stem.with_suffix(".lisp")))
    commands = [VERSION, QUIET, f'(ld "{lsp}" :ld-error-action :error)',
                f'(certify-book "{stem}" ? nil'
                f" :defaxioms-okp {flag} :skip-proofs-okp nil :ttags nil :pcert nil)",
                f"""(mv-let (erp pair state)
                     (cert-annotations-and-checksum-from-cert-file {book} state)
                     (if (and (not erp)
                              (equal (assoc-eq :skipped-proofsp (car pair)) '(:skipped-proofsp))
                              (equal (assoc-eq :ttags (car pair)) '(:ttags))
                              (iff (cdr (assoc-eq :axiomsp (car pair))) {flag}))
                         (value (cw "~%STEPS CERTIFICATE OK~%"))
                       (er soft 'steps "The certificate annotations were unexpected.")))"""]
    log = stem.with_suffix(".log")
    ran = acl2(commands, log, timeout=limit)
    output = log.read_bytes()
    confirmed = (ran and stem.with_suffix(".cert").is_file()
                 and b"\nSTEPS PORTCULLIS OK\n" in output
                 and b"\nSTEPS CERTIFICATE OK\n" in output)
    if not confirmed:
        stem.with_suffix(".cert").unlink(missing_ok=True)
    return confirmed


class Case:
    def __init__(self, name, inputs, expected=None, audit=False):
        self.name = name
        self.inputs = inputs
        self.expected = expected
        self.audit = audit
        self.out = BUILD / name
        self.trace = self.out / "trace.txt"

    @classmethod
    def specimen(cls, directory, expected):
        paths = [directory / (name + ".txt") for name in INPUTS]
        return cls(str(directory), [p if p.is_file() else EMPTY for p in paths], expected)


def positive(verdict):
    return verdict == "accepted" or verdict.startswith("provisional ")


def specimens():
    yield Case.specimen(Path("spec/example"), "accepted")
    for root in (Path("checker/cases"), Path("checker-js/cases")):
        for path in sorted(root.glob("*/verdict.txt")):
            expected = path.read_text(encoding="ascii").splitlines()[0]
            if positive(expected):
                case = Case.specimen(path.parent, expected)
                if any(part.stat().st_size for part in case.inputs[2:]):
                    yield case


def self_input():
    inputs = [SELF / name for name in ("library.statements", "checker.statements",
                                       "checker.proofs", "library.proofs")]
    if not all(path.is_file() for path in inputs) and "REVIEW_SELF" not in os.environ:
        environment = {key: value for key, value in os.environ.items() if key != "BOYMOO_SCRATCH"}
        log = BUILD / "self-run.log"
        with log.open("wb") as stream:
            result = subprocess.run(["sh", "review/self/run.sh"], env=environment,
                                    stdout=stream, stderr=subprocess.STDOUT, timeout=1200)
        if result.returncode:
            raise RuntimeError(f"The checker certificate could not be generated. See {log}.")
    if not all(path.is_file() for path in inputs):
        raise RuntimeError(f"The self certificate is required in {SELF}. Run sh review/self/run.sh.")
    return Case("self", inputs, "accepted", audit=True)


def collect(cases):
    commands = [VERSION, "(set-ld-error-action '(:exit 1) state)", QUIET,
                "(set-guard-checking :none)",
                '(ld "checks/canon.lisp" :ld-error-action :error)']
    commands.extend(f'(ld {lisp_string(str(path))} :ld-error-action :error)'
                    for path in checker_sources())
    commands.append('(ld "review/steps/trace.lsp" :ld-error-action :error)')
    log = BUILD / ("trace-" + cases[0].name.replace("/", "-") + ".log")
    for case in cases:
        case.trace.unlink(missing_ok=True)
        args = [lisp_string(str(path)) for path in [GROUND, *case.inputs]]
        args.append("t" if case.audit else "nil")
        args.append(lisp_string(str(case.trace)))
        commands.append(f"(steps-trace {' '.join(args)} state)")
    if not acl2(commands, log, timeout=300):
        raise RuntimeError(f"ACL2 could not collect the traces. See {log}.")
    for case in cases:
        if not case.trace.is_file():
            raise RuntimeError(f"ACL2 produced no trace for {case.name}. See {log}.")


def ground_fact_names():
    facts = []
    for form in reader.forms(GROUND.read_bytes()):
        word, args = form
        if word in (b"defthm", b"defaxiom"):
            kind, data = next(reader.ground_records([form]))
            facts.append(data[0] if kind == b"clause" else args[0])
    return facts


def certify_case(case, book, packages):
    if book.hidden:
        if not certify(case.out / "symbols", book.package_events(hidden_open=True)):
            return "package declarations", case.out / "symbols.log"
        if not certify(case.out / "hidden", ()):
            return "hidden packages", case.out / "hidden.log"
        packages = [f'(include-book "hidden" {STRICT})'] + packages
    limit = 600 if case.name == "self" else 120
    if not certify(case.out / "book", packages, axioms=book.axioms, limit=limit):
        return "ACL2 refused the book", case.out / "book.log"
    return None


def package_refusal(message):
    if b"DEFPKG " in message and b"disallows lower case characters" in message:
        return "ACL2 rejected a package name with a lower-case character"
    if b"DEFPKG " in message and b"raw Lisp" in message:
        return "ACL2 rejected a package name reserved by the host Lisp"
    return None


def statement_refusal(book, message):
    markers = list(re.finditer(rb"(?m)^STEPS INPUT ([^\n]+)", message))
    if not markers:
        return None
    source = markers[-1][1].decode("ascii")
    message = message[markers[-1].end():]
    timed_out = message.endswith(TIMED_OUT)
    if not timed_out and not re.search(rb"ACL2 Error \[|\*{8} FAILED \*{8}", message):
        return None
    name, assumption = book.admissions.get(source, (None, None))
    if not name:
        return None
    if timed_out:
        if not assumption:
            return None
        reason = f"ACL2 did not admit the event within the time limit, and {assumption}"
    elif b"Symbols in the main\nLisp package" in message and b"may not be defined or constrained" in message:
        reason = "ACL2 cannot introduce a function in COMMON-LISP"
    elif b"has a function definition in raw Common Lisp" in message:
        reason = "the host Lisp already defines the name"
    elif assumption:
        reason = f"ACL2 could not admit the event, and {assumption}"
    else:
        return None
    return source, f"{source} {name}: {reason}"


def proof_lines(book, failure=None, unavailable=None):
    counts = Counter()
    for proof_input, number, kind, name, reasons, goal_reason in book.proofs:
        causes = list(dict.fromkeys(reason for reason in (*reasons, goal_reason) if reason))
        steps = len(reasons)
        count = steps - sum(bool(reason) for reason in reasons)
        counts["proofs"] += 1
        counts["steps"] += steps
        if failure:
            status, count = "FAIL", 0
            counts["failed"] += 1
        elif unavailable or causes:
            status = "unavailable"
            counts["unavailable"] += 1
            if unavailable:
                causes, count = [unavailable], 0
        else:
            status = "ok"
            counts["certified"] += 1
        counts["certified_steps"] += count
        explanation = " - " + ". ".join(causes) if causes else ""
        print(f"{status} {book.directory.relative_to(BUILD)} {kind} {native_symbol(name)} "
              f"{proof_input}:{number} ({count}/{steps} deductions certified){explanation}", flush=True)
    for reason in dict.fromkeys(book.omitted.values()):
        print(f"unadmitted {book.directory.relative_to(BUILD)} {reason}", flush=True)
    if failure:
        print(f"  {failure[0]}. See {failure[1]}.", flush=True)
        if not book.proofs:
            counts["failed"] += 1
    return counts


def trace_sizes(records):
    proofs = []
    for record in records:
        _, _, line, detail = elements(record)
        word = line.car[2]
        if word == b"LEMMA":
            proofs.append(detail)
        elif word in (b"BY", b"C"):
            proofs.extend(elements(detail.cdr.car))
    return len(proofs), sum(sum(1 for _ in elements(proof.cdr.car)) for proof in proofs)


def certify_input(case, records, nodes, ground_facts):
    expected = trace_sizes(records)
    if not expected[0]:
        return Counter()
    refused = {}
    while True:
        book = Book(case.out, records, nodes, refused, ground_facts)
        book.render()
        counted = len(book.proofs), sum(len(record[4]) for record in book.proofs)
        if counted != expected:
            raise RuntimeError("The generated book did not account for every deduction in the trace.")
        packages = book.write()
        failure = certify_case(case, book, packages)
        if not failure:
            return proof_lines(book)
        if case.expected == "accepted":
            return proof_lines(book, failure=failure)
        message = failure[1].read_bytes()
        package = package_refusal(message)
        if package:
            return proof_lines(book, unavailable=f"{package}. See {failure[1]}")
        event = statement_refusal(book, message)
        if event is None or event[0] in refused:
            return proof_lines(book, failure=failure)
        source, reason = event
        attempt = case.out / f"refused-{len(refused) + 1}"
        for suffix in (".lisp", ".lsp", ".log"):
            shutil.copyfile((case.out / "book").with_suffix(suffix), attempt.with_suffix(suffix))
        refused[source] = reason + f" (see {attempt.with_suffix('.log')})"


def replay(cases, ground_facts):
    totals, positive_cases = Counter(), []
    for case in cases:
        try:
            verdict = agree(verdicts(case.out, case.inputs, audit=case.audit), case.expected)
            if not positive(verdict):
                raise RuntimeError(f"The checkers gave {verdict}.")
            if case.expected is None:
                case.expected = verdict
            positive_cases.append(case)
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
            print(f"FAIL {case.name} {error}", flush=True)
            totals["failed"] += 1
    if not positive_cases:
        return totals
    collect(positive_cases)
    for case in positive_cases:
        try:
            verdict, records, nodes = read_trace(case.trace)
            if verdict != case.expected:
                raise RuntimeError(f"The trace recorded {verdict}, expected {case.expected}.")
            counts = certify_input(case, records, nodes, ground_facts)
            if verdict == "accepted" and counts["unavailable"]:
                counts["failed"] += counts["unavailable"]
            totals.update(counts)
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
            print(f"FAIL {case.name} {error}", flush=True)
            totals["failed"] += 1
        finally:
            clear_caches()
    return totals


def report(totals, elapsed):
    print(f"Certified {totals['certified']}/{totals['proofs']} proofs and "
          f"{totals['certified_steps']}/{totals['steps']} deductions. "
          f"{totals['unavailable']} proofs unavailable, {totals['failed']} failed, "
          f"{elapsed:.2f} seconds.", flush=True)


def main(arguments):
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--cases", action="store_true", help="Review the example and checker cases.")
    modes.add_argument("--self", action="store_true", help="Review the checker's own certificate.")
    modes.add_argument("--startup-audit", action="store_true", help="Allow an initial-world library.")
    parser.add_argument("inputs", nargs="*", metavar="DOCUMENT")
    options = parser.parse_args(arguments)
    if options.inputs and (options.cases or options.self or len(options.inputs) not in (3, 4)):
        parser.error("Give a library, statements, proofs and optional library proofs.")
    if options.startup_audit and not options.inputs:
        parser.error("An audit requires explicit input documents.")
    start = perf_counter()
    BUILD.mkdir(parents=True, exist_ok=True)
    EMPTY.write_bytes(b"")
    ground_facts = ground_fact_names()
    if options.inputs:
        paths = list(map(Path, options.inputs))
        if len(paths) == 3:
            paths.append(EMPTY)
        cases = [Case("input", paths, audit=options.startup_audit)]
    else:
        cases = [] if options.self else list(specimens())
        if not options.cases:
            cases.append(self_input())
    totals = Counter()
    for offset in range(0, len(cases), 24):
        totals.update(replay(cases[offset:offset + 24], ground_facts))
    report(totals, perf_counter() - start)
    return bool(totals["failed"])


if __name__ == "__main__":
    os.environ["LC_ALL"] = "C"
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
