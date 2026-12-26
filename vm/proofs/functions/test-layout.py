"""Compile the static IR checks from the accepted book and run them on modules."""

from pathlib import Path
import re
import subprocess as sp
import sys

sys.path[:0] = ["vm/tools", "vm/proofs/reader"]
from definitions import accepted  # noqa: E402
from host import MAGIC, for_host  # noqa: E402
from programs import programs  # noqa: E402


def extract(book):
    events = re.split(r"(?m)^(?=\()", book)
    definitions = {event.split()[1].removeprefix("ACL2::"): event.rstrip()
                   for event in events if event.startswith(("(defun ", "(defchoose "))}
    used = set()

    def include(name):
        if name in used or name not in definitions:
            return
        if definitions[name].startswith("(defchoose "):
            raise ValueError(f"{name} has no executable definition")
        used.add(name)
        for child in re.findall(r"[(](?:ACL2::)?([A-Z][A-Z0-9-]+)(?=[)\s])", definitions[name]):
            include(child)

    for name in ("KFW-TABLE", "KFA-VALID", "KFA-OUT", "KFI-FUNCTIONS"):
        include(name)
    print(len(used), "definitions from the combined book", flush=True)
    yield '(in-package "ACL2")'
    for name, body in definitions.items():
        if name in used:
            yield body
    yield """
(defun KFA-TEST (S)
  ((LAMBDA (TABLE)
     (IF (KFW-TABLE TABLE)
         (IF (KFA-VALID (KFA-OUT TABLE)) (QUOTE "ok") (QUOTE "arity"))
       (QUOTE "layout")))
   (KFI-FUNCTIONS S)))
(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE KFA-TEST))
(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)
"""


def main():
    root = Path("build/vm")
    work = root / "functions" / "packages"
    source = "\n".join(extract(accepted(work))).encode("latin1")
    (work / "layout.core").write_bytes(source)
    binary = sp.check_output(["build/compiler/compiler-2"], input=for_host(source), timeout=60)
    if not binary.startswith(MAGIC):
        raise ValueError(binary[:240])
    checker = work / "layout"
    checker.write_bytes(binary)
    checker.chmod(0o700)

    def verify(data, expected, name):
        got = sp.check_output([checker], input=data, timeout=30)
        if got != expected:
            raise ValueError(f"{name} produced {got[:120]!r}, expected {expected!r}")

    probes = (
        (b"fn 1 1 1\nret 0\n", b"ok"),
        (b"fn 1 1 1\ntail 0 0\n", b"ok"),
        (b"fn 1 2 2\ncall 1 1\nret 1\nfn 0 0 1\nret -1\n", b"ok"),
        (b"fn 1 1 1\ntail 1 0 0\nfn 2 2 1\ntail 0 1\n", b"ok"),
        (b"fn 1 2 4\nbrnil 0 3\nsubseq 1 0 -1 -1\nret 1\ntrap\n", b"ok"),
        (b"fn 1 4 4\njoin 1 0\nappend 2 0 1\nstringlt 3 1 2\nret 3\n", b"ok"),
        (b"fn 1 2 2\njoin 1\nret 1\n", b"arity"),
        (b"fn 1 2 2\njoin 1 0 0\nret 1\n", b"arity"),
        (b"fn 1 2 2\nappend 1 0\nret 1\n", b"arity"),
        (b"fn 1 2 2\nappend 1 0 0 0\nret 1\n", b"arity"),
        (b"fn 1 2 2\nstringlt 1 0\nret 1\n", b"arity"),
        (b"fn 1 2 2\nstringlt 1 0 0 0\nret 1\n", b"arity"),
        (b"fn 0 0 1\nret -1\n", b"arity"),
        (b"fn 1 1 1\ntail 0 0 0\n", b"arity"),
        (b"fn 1 1 1\ntail 1 0\n", b"arity"),
        (b"fn 1 2 2\ncall 1 1 0\nret 1\nfn 0 0 1\nret -1\n", b"arity"),
        (b"fn 1 1 3\nbrnil -1 2\ntail 0\nret 0\n", b"arity"),
        (b"fn 1 2 2\ncar 1 0 0\nret 1\n", b"arity"),
        (b"fn 1 1 1\nret 1\n", b"layout"),
        (b"fn 1 2 1\nret 0\n", b"layout"),
        (b"fn 1 1 2\nmov 0 0\nret 0\n", b"layout"),
        (b"fn 1 1 2\nbrnil 0 2\nret 0\n", b"layout"),
        (b"fn 1 1 2\njmp 0\nret 0\n", b"layout"),
        (b"fn 1 1 3\nbrnil 0 2\njmp 0\nret 0\n", b"layout"),
        (b"fn 1 2 1\ncall 1 0 0\n", b"layout"),
    )
    for data, result in probes:
        header = b"kestrel 1 2 0 %d\nnil\nt\n" % data.count(b"fn ")
        verify(header + data, result, data)
    print(len(probes), "small modules checked")
    modules = programs(".vm")
    for path in modules:
        verify(path.read_bytes(), b"ok", path.stem)
    print(len(modules), "compiled modules checked")


if __name__ == "__main__":
    main()
