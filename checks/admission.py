"""Check ACL2 event admission of Core and Light texts from the repository root.

Each check uses a fresh ACL2 session. LD takes the original file and
INCLUDE-BOOK takes a certified copy with identical source bytes. A
second load can allow skipped proofs for a statements document. The
result lists every file loaded with that option. Deliberate rejection
fixtures retain their native outcomes as observations.
"""

import argparse
from collections import Counter, deque
import csv
from dataclasses import dataclass, replace
from io import BytesIO
from itertools import islice
import os
from pathlib import Path
import re
import subprocess
import sys
from uuid import uuid4


VERSION_FILE = Path("checks/version.lsp")
COMPONENTS = ("compiler", "prover")
# The programs of ACL2 Light that bootstrap/test/light-text.sh assembles.
# The structured proof compiler has no certified books of its own.
LIGHT_PROGRAMS = COMPONENTS + ("structured",)
STRUCTURED_PRELUDE = Path("structured/prelude/prelude.statements")
CORE_PROGRAMS = (
    ("canonicaliser/package.core", "canonicaliser/canonicaliser.core",
     "canonicaliser/entry.core"),
    ("canonicaliser/package.core", "canonicaliser/canonicaliser.core",
     "canonicaliser/entry.core", "forms/forms.core", "forms/entry.core"),
    ("bootstrap/light-to-core.core", "bootstrap/test/library-entry.core"),
)
CORE_PORTCULLISES = {
    Path(name): tuple(map(Path, program[:i]))
    for program in CORE_PROGRAMS
    for i, name in enumerate(program)
    if i
}
FORM_TEST_LIBRARY = Path("forms/test/library.txt")
FORM_TEST_DOCUMENTS = {
    FORM_TEST_LIBRARY: (False, ()),
    Path("forms/test/callers.txt"): (False, (FORM_TEST_LIBRARY,)),
    Path("forms/test/known.txt"): (False, (FORM_TEST_LIBRARY,)),
    Path("forms/test/library-statements.txt"): (True, ()),
    Path("forms/test/lines.txt"): (True, ()),
    Path("forms/test/statements.txt"): (True, ()),
    Path("forms/test/upgrades.txt"): (True, ()),
}
ERROR = re.compile(rb"ACL2 Error[^\n]*(?:\n(?!\n)[^\n]+){0,3}")
SYSTEM_BOOKS = re.compile(rb'\(:SYSTEM \. "([^"]*)"\)')
TRANSCRIPT_LIMIT = 2 * 1024 * 1024


@dataclass(frozen=True)
class Document:
    path: Path
    packages: tuple = ()
    prior: tuple = ()
    statements: bool = False
    role: str = "document"
    label: str = ""
    timeout: int = 90
    book: Path = None
    certify: bool = False
    proof_timeout: int = None
    assembly: str = ""

    @property
    def files(self):
        if self.book is not None:
            return self.path, self.book, self.book.with_suffix(".cert")
        return self.packages + self.prior + (self.path,)

    @property
    def name(self):
        return self.label or str(self.path)


def repository_files():
    output = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
        "--", "bootstrap", "canonicaliser", "checker", "checker-js", "compiler",
        "forms", "prover", "spec", "structured",
    ])
    paths = (Path(os.fsdecode(name)) for name in output.split(b"\0") if name)
    return {path for path in paths if path.is_file()}


def checker_case_documents(files):
    for verdict in sorted(files):
        if (verdict.name != "verdict.txt" or len(verdict.parts) != 4
                or verdict.parts[:2] not in (("checker", "cases"), ("checker-js", "cases"))):
            continue
        case = verdict.parent
        words = verdict.read_bytes().split()
        failed_field = words[1] if len(words) == 3 and words[0] == b"rejected" else None
        library, statements = case / "library.txt", case / "statements.txt"
        prior = (library,) if library in files and library.stat().st_size else ()
        if library in files:
            yield case_document(library, (), failed_field == b"library")
        if statements in files:
            fixture = failed_field in (b"library", b"library-proofs", b"statements")
            yield case_document(statements, prior, fixture)


def case_document(path, prior, fixture):
    label = f"{path} with its library" if prior else ""
    if fixture:
        return Document(path, prior=prior, role="fixture", label=label)
    return Document(path, prior=prior, statements=True, label=label,
                    timeout=900, proof_timeout=90)


def startup_audit(source):
    """Whether the structured proofs text SOURCE is compiled with
    --startup-audit, by its header line "; options:" (structured/tests/run.sh)."""
    if not source.is_file():
        return False
    for line in source.read_text().splitlines():
        match = re.match(r";+ *options: *(.*)", line)
        if match:
            return "--startup-audit" in match.group(1).split()
    return False


def structured_documents(files):
    """The statements of the structured proof language: the prelude book,
    and the statements of each example and test, after its library when
    it has one (NAME.library.statements). The library of a text compiled
    with --startup-audit is ACL2's own initialization, which every ACL2
    session already holds, so it is not loaded and its statements are
    loaded alone."""
    if STRUCTURED_PRELUDE in files:
        yield Document(STRUCTURED_PRELUDE, statements=True, timeout=900, proof_timeout=90)
    for path in sorted(files):
        if (path.parts[0] != "structured" or path.suffix != ".statements"
                or path == STRUCTURED_PRELUDE or path.name.endswith(".library.statements")):
            continue
        stem = path.name[:-len(".statements")]
        library = path.with_name(stem + ".library.statements")
        prior = ()
        if library in files and not startup_audit(path.with_name(stem + ".structured")):
            yield Document(library, statements=True, timeout=900, proof_timeout=90)
            prior = (library,)
        yield Document(path, prior=prior, statements=True, timeout=900, proof_timeout=90,
                       label=f"{path} with its library" if prior else "")


def checker_sources():
    sources = subprocess.check_output(["sh", "checker/build.sh", "--sources"], text=True)
    return tuple(Path(name) for name in sources.splitlines())


def checked_checker(scratch, sources):
    for i, path in enumerate(sources):
        yield Document(path, prior=sources[:i], certify=bool(i), timeout=120)
    path = scratch / "checker.core"
    with path.open("wb") as out:
        subprocess.run(["sh", "checker/build.sh", "--program"], stdout=out, check=True)
    yield Document(path, label="checker compilation input", timeout=120)


def light_sources(component):
    sources = set()
    for area in (component,) if component else COMPONENTS:
        output = subprocess.check_output(
            ["sh", "bootstrap/test/light-text.sh", "--files", ".", area], text=True)
        sources.update(Path(name) for name in output.splitlines() if name.endswith(".lisp"))
    return sources


def certified_books(component):
    """The source and the copy certified by the component's normal build."""
    for path in sorted(light_sources(component)):
        area = path.parts[0]
        if path.name == "prover-entry.lisp":
            area, book = "prover", Path("build/prover/driver/acl2") / path.name
        elif area == "prover" and path.parts[1] in ("b2", "h3"):
            book = Path("build/prover/acl2") / path.relative_to("prover")
        elif area == "prover" and len(path.parts) > 2:
            book = Path("build/prover") / path.parts[1] / "acl2" / path.name
        else:
            book = Path("build") / area / "acl2" / path.relative_to(area)
        if component is None or area == component:
            yield Document(path, book=book)


def native_assemblies(scratch):
    for component in LIGHT_PROGRAMS:
        path = scratch / (component + ".light")
        yield Document(path, label=f"{component} assembled Light", timeout=900,
                       assembly=component)


def checked_texts(scratch):
    files = repository_files()
    checker = checker_sources()
    yield Document(Path("spec/example/statements.txt"), statements=True)
    yield Document(Path("compiler/test-symbols.txt"))
    yield from checker_case_documents(files)
    yield from structured_documents(files)
    yield from checked_checker(scratch, checker)

    for path in sorted(files):
        if path in FORM_TEST_DOCUMENTS:
            statements, prior = FORM_TEST_DOCUMENTS[path]
            yield Document(path, prior=prior, statements=statements)
            continue
        if path.parent == Path("forms/test") and path.name in (
                "cases.txt", "counts.txt", "library-proofs.txt", "proofs.txt", "skip.txt"):
            continue
        if path.suffix in (".core", ".program") and path not in checker:
            portcullis = CORE_PORTCULLISES.get(path, ())
            yield Document(path, prior=portcullis, certify=bool(portcullis))
        if path.parent == Path("bootstrap/test/light-cases"):
            if path.suffix == ".lisp":
                package = path.with_suffix(".lsp")
                yield Document(path, packages=(package,) if package in files else ())
            elif path.suffix in (".lsp", ".expected", ".bad"):
                yield Document(path, role="fixture" if path.suffix == ".bad" else "document")
        if path.suffix in (".txt", ".p") and path.parts[:2] in (
                ("canonicaliser", "test"), ("forms", "test")):
            yield Document(path, role="fixture")

    for program in CORE_PROGRAMS:
        *prior, path = map(Path, program)
        yield Document(path, prior=tuple(prior), label=f"{path} in its program")

    for component in COMPONENTS:
        yield Document(Path(component) / "package.lsp")
    yield Document(Path("structured/src/package.lsp"))
    for name in ("natives.input", "small.input", "numbers.txt"):
        yield Document(Path("bootstrap/test/cases") / name)
    yield from native_assemblies(scratch)


def checked_products():
    for path in (
        "build/compiler/compiler.statements",
        "build/compiler/compiler.program",
        "build/compiler/compiler.input",
        "build/bootstrap/core-to-native.light",
        "build/bootstrap/core-to-native.core",
        "build/prover/driver/export/driver.statements",
        "build/prover/driver/export/driver.program",
        "build/compiler/prover-build/prover.input",
    ):
        statements = path.endswith(".statements")
        yield Document(Path(path), statements=statements, timeout=900,
                       proof_timeout=90 if statements else None)


def initial_world_agrees(directory=Path("build/export")):
    """Verify agreement counts in the initial-world export's ACL2 readback."""
    import reader

    reports = {(b"readback", name) for name in (b"statements", b"program")}
    reports.update((b"complete", name) for name in (
        b"functions in logic mode", b"theorems and axioms", b"package declarations",
        b"reserved names", b"attachments in force",
    ))
    readback = directory / "library.readback"
    documents = [(kind, directory / ("library." + kind.decode("ascii")))
                 for kind in (b"statements", b"program")]
    sources = (readback,) + tuple(path for _, path in documents)
    before = tuple(map(file_identity, sources))
    try:
        reference = readback.stat().st_mtime_ns
        counts = {}
        for word, args in reader.forms(readback.read_bytes()):
            if len(args) != 3:
                return False
            name, total, confirmed = args
            if not isinstance(name, tuple) or name[0] != "str":
                return False
            key = word, name[1]
            if key not in reports or key in counts or not isinstance(total, int) or total < 0:
                return False
            if total != confirmed or (word == b"readback" and total == 0):
                return False
            counts[key] = total
        if counts.keys() != reports:
            return False

        ground = Path("spec/ground.txt").read_bytes()
        for kind, path in documents:
            if path.stat().st_mtime_ns > reference:
                return False
            forms = reader.forms(path.read_bytes(), reader.packages_of(ground))
            if len(forms) != counts[b"readback", kind]:
                return False
            if any(word == b"table" or word not in reader.EVENT_HOME for word, _ in forms):
                return False
        return before == tuple(map(file_identity, sources))
    except (OSError, reader.ReadError):
        return False


def checked_exports(directory=Path("build/export")):
    for book in (directory / "books.list").read_text().splitlines():
        prefix = directory / "books" / book
        yield Document(Path(f"{prefix}.statements"), statements=True, timeout=900, proof_timeout=90)
        yield Document(Path(f"{prefix}.program"), timeout=900)


def lisp_string(value):
    return '"' + str(value).replace("\\", "\\\\").replace('"', '\\"') + '"'


def transcript(document, skipped, started, expected_version, environment, certify=None):
    attempted = []
    if document.book is not None:
        name = lisp_string(document.book.with_suffix(""))
        loads = [f"(include-book {name} :uncertified-okp nil "
                 f":skip-proofs-okp nil :load-compiled-file nil)"]
    else:
        loads = []
        files = document.files[:-1] if certify is not None else document.files
        for path in files:
            skip = path in skipped
            load = (f"(ld {lisp_string(path)} :ld-error-action :error :ld-verbose nil "
                    f":ld-skip-proofsp {'t' if skip else 'nil'})")
            if skip:
                marker = f"{started}-SKIP-{len(attempted) + 1}"
                attempted.append((path, marker.encode()))
                load = f'(prog2$ (cw "~%{marker}~%") {load})'
            loads.append(load)
        if certify is not None:
            name = lisp_string(certify.with_suffix(""))
            loads.append(f"(certify-book {name} ? nil :skip-proofs-okp nil)")
    version = lisp_string(expected_version.decode("ascii"))
    acl2_input = "\n".join([
        f"(if (equal (@ acl2-version) {version})",
        "(er-progn",
        "(set-inhibit-output-lst '(prove proof-tree observation event summary history))",
        *loads, f'(prog2$ (cw "~%{started}~%") (value :invisible)))',
        "(good-bye 3))",
        "(good-bye)",
    ])
    try:
        run = subprocess.run(["acl2"], input=acl2_input.encode(), env=environment,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=document.timeout)
        output, status, timed_out = run.stdout, run.returncode, False
    except subprocess.TimeoutExpired as exc:
        output, status, timed_out = exc.stdout or b"", 1, True
    marker = started.encode()
    markers = {marker, *(notice for _, notice in attempted)}
    lines = set()
    for line in BytesIO(output):
        stripped = line.strip()
        if stripped in markers:
            lines.add(stripped)
    admitted = status == 0 and marker in lines
    used = tuple(path for path, notice in attempted if notice in lines)
    return admitted, output, timed_out, used


def local_paths(output):
    output = output.replace(os.fsencode(Path.cwd()) + b"/", b"")
    system = SYSTEM_BOOKS.search(output)
    if system and system[1]:
        output = output.replace(system[1], b"ACL2-system-books/")
    return output


def save_transcript(log, output):
    if len(output) > TRANSCRIPT_LIMIT:
        first = b"".join(line[:4096] for line in islice(BytesIO(output), 200))
        last = b"".join(line[:4096] for line in deque(BytesIO(output), maxlen=200))
        errors = b"\n".join(match[0][:4096] for match in islice(ERROR.finditer(output), 40))
        size = f"Excerpt from the {len(output):,}-byte ACL2 transcript.\n".encode()
        output = b"\n".join((size, b"First 200 lines", first, b"ACL2 errors",
                             errors, b"Last 200 lines", last))
    output = local_paths(output)
    log.write_bytes(output)
    return output


def file_identity(path):
    try:
        stat = path.stat()
    except FileNotFoundError:
        return None
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


def failure_reason(output, timed_out, seconds):
    if timed_out:
        return f"ACL2 did not finish within {seconds} seconds"
    error = ERROR.search(output)
    if error:
        return " ".join(error[0].decode("ascii", "replace").split())
    return "ACL2 did not reach the end of the document"


def has_version(output, expected_version):
    return any(line.strip(b" +\r\n") == expected_version for line in BytesIO(output))


def check(document, expected_version, log, environment):
    if document.assembly:
        with document.path.open("wb") as out:
            made = subprocess.run(
                ["sh", "bootstrap/test/light-text.sh", ".", document.assembly],
                stdout=out, stderr=subprocess.PIPE, env=environment)
        if made.returncode:
            document.path.unlink()
            log.write_bytes(local_paths(made.stderr))
            return "refused", (), f"could not assemble {document.assembly} Light input"
    files = document.files
    missing = [str(path) for path in files if not path.is_file()]
    if missing:
        return "missing", (), ", ".join(missing)
    source = tuple(map(file_identity, files))
    marker = "BOYMOO-ADMITTED-" + uuid4().hex
    version_error = "ACL2 startup did not report " + expected_version.decode("ascii")
    if document.certify:
        book = log.with_suffix(".lisp")
        certificate = book.with_suffix(".cert")
        if certificate.exists():
            certificate.unlink()
        book.write_bytes(document.path.read_bytes())
        certified, output, timed_out, _ = transcript(
            document, (), marker, expected_version, environment, certify=book)
        output = save_transcript(log.with_name(log.stem + "-certify.log"), output)
        if source != tuple(map(file_identity, files)):
            return "changed", (), "an input changed during ACL2 certification"
        if not has_version(output, expected_version):
            return "version", (), version_error
        if not certified:
            outcome = "timeout" if timed_out else "refused"
            return outcome, (), failure_reason(output, timed_out, document.timeout)
        if not certificate.is_file():
            return "refused", (), "ACL2 did not write the certificate"
        document = replace(document, book=book)
        files += (book, certificate)
        source += (file_identity(book), file_identity(certificate))
    if document.book is not None and document.path.read_bytes() != document.book.read_bytes():
        return "changed", (), f"the certified copy {document.book} differs from the source"
    proof_timeout = document.proof_timeout or document.timeout
    attempt = replace(document, timeout=proof_timeout)
    admitted, output, timed_out, _ = transcript(attempt, (), marker, expected_version, environment)
    if source != tuple(map(file_identity, files)):
        return "changed", (), "an input changed during the ACL2 load"
    if not has_version(output, expected_version):
        save_transcript(log, output)
        return "version", (), version_error
    if admitted:
        return "admitted", (), ""

    output = save_transcript(log, output)
    reason = failure_reason(output, timed_out, proof_timeout)
    skipped = ()
    if document.statements:
        retry = document.prior + (document.path,)
        admitted, output, timed_out, skipped = transcript(
            document, retry, marker, expected_version, environment)
        output = save_transcript(log.with_name(log.stem + "-skipped.log"), output)
        if source != tuple(map(file_identity, files)):
            return "changed", skipped, "an input changed during the ACL2 load"
        if not has_version(output, expected_version):
            return "version", skipped, version_error
        if admitted:
            return "admitted with skipped proofs", skipped, reason
        reason = failure_reason(output, timed_out, document.timeout) + " with skipped proofs"
    return "timeout" if timed_out else "refused", skipped, reason


def run_checks(documents, scratch):
    version = re.search(rb'"(ACL2 Version [0-9.]+)"', VERSION_FILE.read_bytes())[1]
    env = dict(os.environ, ACL2_CUSTOMIZATION="NONE")
    temp = scratch / "tmp"
    temp.mkdir(exist_ok=True)
    env["TMPDIR"] = str(temp.resolve())
    summary = Counter()
    version_failed = False
    failures = 0
    results = scratch / "results.tsv"
    with results.open("w", newline="") as file:
        table = csv.writer(file, delimiter="\t")
        table.writerow(("path", "role", "method", "files", "outcome", "proofs skipped",
                        "reason", "log", "skipped log", "certification log"))
        file.flush()
        for n, document in enumerate(documents, 1):
            log = scratch / f"load-{n}.log"
            retry_log = scratch / f"load-{n}-skipped.log"
            certify_log = scratch / f"load-{n}-certify.log"
            for previous in (log, retry_log, certify_log):
                if previous.exists():
                    previous.unlink()
            outcome, skipped, reason = check(document, version, log, env)
            summary[document.role, outcome] += 1
            method = "include-book" if document.book is not None or document.certify else "ld"
            table.writerow((document.name, document.role, method, " ".join(map(str, document.files)),
                            outcome, " ".join(map(str, skipped)), reason,
                            str(log) if log.exists() else "",
                            str(retry_log) if retry_log.exists() else "",
                            str(certify_log) if certify_log.exists() else ""))
            file.flush()
            if skipped:
                action = "SKIPPED PROOFS" if outcome == "admitted with skipped proofs" else "TRIED SKIPPING PROOFS"
                print(f"{action} {document.name} ({', '.join(map(str, skipped))})")
            if outcome == "version":
                print(f"FAIL {document.name} ({reason})")
                version_failed = True
                break
            if outcome in ("missing", "changed") or (
                    document.role == "document" and outcome in ("refused", "timeout")):
                print(f"FAIL {document.name} ({reason})")
                failures += 1
    for (role, outcome), count in sorted(summary.items()):
        print(f"admission {role} {outcome} {count}")
    print(f"admission results {results}")
    return 3 if version_failed else int(failures > 0 or not summary)


def relative_path(value):
    path = Path(value)
    if path.is_absolute() or ".." in path.parts:
        raise argparse.ArgumentTypeError("expected a path relative to the repository root")
    return path


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=("all", "texts", "products", "books", "exports", "checker"),
                        default="all")
    parser.add_argument("--component", choices=COMPONENTS)
    parser.add_argument("--shard", type=int, nargs=2, metavar=("K", "N"))
    parser.add_argument("--allow-skipped-proofs", action="store_true")
    parser.add_argument("--timeout", type=int, metavar="SECONDS",
                        help="limit each ACL2 load of an explicit file")
    parser.add_argument("files", type=relative_path, nargs="*")
    args = parser.parse_args(argv)
    if args.allow_skipped_proofs and not args.files:
        parser.error("--allow-skipped-proofs requires explicit files")
    if args.timeout is not None and (args.timeout <= 0 or not args.files):
        parser.error("--timeout requires a positive number of seconds and explicit files")
    k, n = args.shard or (1, 1)
    if not 1 <= k <= n:
        parser.error("--shard requires 1 <= K <= N")

    scratch = Path(os.environ.get("BOYMOO_SCRATCH", "build")) / "admission"
    scratch.mkdir(parents=True, exist_ok=True)
    try:
        documents = []
        world_ok = True
        if args.files:
            documents = [Document(path, statements=args.allow_skipped_proofs,
                                  timeout=args.timeout or 90) for path in args.files]
        elif args.scope == "checker":
            documents.extend(checked_checker(scratch, checker_sources()))
        else:
            if args.scope in ("all", "texts"):
                documents.extend(checked_texts(scratch))
            if args.scope in ("all", "products"):
                world_ok = initial_world_agrees()
                if world_ok:
                    print("ok initial-world export agrees with ACL2")
                else:
                    print("FAIL initial-world export agreement (sh export/run.sh -l)")
                documents.extend(checked_products())
            if args.scope in ("all", "books"):
                documents.extend(certified_books(args.component))
            if args.scope in ("all", "exports"):
                documents.extend(checked_exports())
        return run_checks(documents[k - 1::n], scratch) or int(not world_ok)
    except FileNotFoundError as exc:
        print(f"admission: {exc.strerror} ({exc.filename})", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
