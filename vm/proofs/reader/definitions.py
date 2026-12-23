"""Compile functions of an accepted book, with the definitions that they need."""

import re
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from host import MAGIC, for_host  # noqa: E402

# What the scripts record of an accepted book: the verdict's file and text,
# the record, and the files of which it is the checksum. The first of these
# has the statements.
RECORDS = [
    ("integrated.log", "check: accepted", "integrated.sum",
     ["integrated.statements", "integrated.structured", "integrated.proofs", "wide.statements", "wide.proofs"]),
    ("check.log", "accepted", "accepted.sum",
     ["all.statements", "all.proofs", "library.statements", "library.proofs"]),
]


def accepted(work):
    """The statements of the book in WORK. Stop if its files are not those that the checker accepted."""
    for log, verdict, record, files in RECORDS:
        if (all((work / name).is_file() for name in [log, record, *files]) and
                (work / log).read_text().strip() == verdict):
            data = [(work / name).read_bytes() for name in files]
            if subprocess.check_output(["cksum"], input=b"".join(data)) == (work / record).read_bytes():
                return data[0].decode("latin1")
    raise SystemExit(f"The checker has not accepted the present files of {work}. Check that book first.")


def select(work, *entries):
    """The definitions that the functions ENTRIES need, in the order of the book."""
    functions = {event.split()[1].removeprefix("ACL2::"): event.rstrip()
                 for event in re.split(r"(?m)^(?=\()", accepted(work))
                 if event.startswith(("(defun ", "(defchoose "))}
    used = set()

    def include(name):
        if name in used or name not in functions:
            return
        used.add(name)
        for child in re.findall(r"[(](?:ACL2::)?([A-Z][A-Z0-9-]+)(?=[)\s])", functions[name]):
            include(child)

    for name in entries:
        if name not in functions:
            raise ValueError(f"The book does not define {name}")
        include(name)
    abstract = {name for name in used if functions[name].startswith("(defchoose ")}
    if abstract:
        raise ValueError(f"Unexpected choices {abstract}")
    print(len(used), "checked definitions", flush=True)
    yield '(in-package "ACL2")'
    for name in functions:
        if name in used:
            yield functions[name]


# A program that reads a text and a module: the length of the text in four
# bytes, the lowest first, then the text and the module. DEPTH is a limit of
# 80 on the depth of the evaluation.
FRAME = f"""
(defun KCT-LENGTH (X)
  (BINARY-+ (CHAR-CODE (CHAR X (QUOTE 0)))
    (BINARY-* (QUOTE 256) (BINARY-+ (CHAR-CODE (CHAR X (QUOTE 1)))
      (BINARY-* (QUOTE 256) (BINARY-+ (CHAR-CODE (CHAR X (QUOTE 2)))
        (BINARY-* (QUOTE 256) (CHAR-CODE (CHAR X (QUOTE 3))))))))))
(defun KCT-TEXT (X) (SUBSEQ X (QUOTE 4) (BINARY-+ (QUOTE 4) (KCT-LENGTH X))))
(defun KCT-MODULE (X) (SUBSEQ X (BINARY-+ (QUOTE 4) (KCT-LENGTH X)) (LENGTH X)))
(defun KCT-DEPTH (X) (DECLARE (IGNORE X)) (QUOTE ({" ".join(["NIL"] * 80)})))
"""


def frame(text, module):
    return len(text).to_bytes(4, "little") + text + module


def build(book, program, entries, driver, packages=""):
    """Compile DRIVER, whose entry is KCT-MAIN, with the definitions of BOOK that ENTRIES need."""
    events = packages + "\n".join(select(book, *entries)) + FRAME + driver + """
(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE KCT-MAIN))
(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)
"""
    source = events.encode("latin1")
    program.with_suffix(".core").write_bytes(source)
    image = subprocess.check_output(["build/compiler/compiler-2"], input=for_host(source), timeout=60)
    if not image.startswith(MAGIC):
        raise ValueError(image[:240])
    program.write_bytes(image)
    program.chmod(0o700)
    return program


def compiled(text):
    """The module that Kestrel's compiler gives for TEXT, which must have no fault."""
    module = subprocess.run(["sh", "-c", '. vm/native/tools.sh; need_tools; run "$tools/compiler"'],
                            input=text, capture_output=True, timeout=60, check=True).stdout
    if not module.startswith(b"kestrel 1 "):
        raise ValueError(module[:240])
    return module
