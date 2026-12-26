"""Run what KC-CORRECT speaks of, and compare it with executables.

Run from the repository root after vm/proofs/reader/used.sh. KCF-EVAL gives
the meaning of a source, and KCF-REPLAY follows a run of a module by the
interpreter of the theorem. Both are compiled from the accepted book. Each
text is compiled by Kestrel's compiler, and its module is run by KCF-REPLAY
and as an executable for every target that runs here.
"""

from pathlib import Path
import subprocess as sp
import sys

from definitions import build, compiled, frame

sys.path.insert(0, "vm/tools")
from host import RUNNERS, executable  # noqa: E402

book = Path("build/vm/reader/used")
work = Path("build/vm/reader/evaluation")
work.mkdir(parents=True, exist_ok=True)

startup = Path("spec/ground.txt").read_bytes() + Path("bootstrap/startup-library.lisp").read_bytes()
# A small package world keeps the purely functional constant loader
# practical even when its input contains the full list of imports.
packages = b"""
(defpkg "KEYWORD" (COMMON-LISP::QUOTE COMMON-LISP::NIL))
(defpkg "COMMON-LISP" (COMMON-LISP::QUOTE COMMON-LISP::NIL))
(defpkg "ACL2" (COMMON-LISP::QUOTE (COMMON-LISP::QUOTE COMMON-LISP::CAR COMMON-LISP::DEFUN)))
"""
cases = [
    ("identity", "", "X", b"CAR"),
    ("literal", "", r'(QUOTE "a\"b")', b'a"b'),
    ("lambda", "", '((LAMBDA (A B) (CAR (CONS B A))) (QUOTE "a") X)', b"CAR"),
    ("branch", "", '(IF (STRINGP X) X (K-MISSING X))', b"CAR"),
    ("package", "", '(SYMBOL-PACKAGE-NAME (QUOTE COMMON-LISP::CAR))', b"COMMON-LISP"),
    ("exact", "", '(IF (EQUAL (BINARY-* (QUOTE 1/2) (QUOTE 6)) (QUOTE 3)) X (QUOTE ""))', b"CAR"),
    ("append", "", '(STRING-APPEND (QUOTE (1 2)) X)', b"CAR"),
    ("join", "", '(STRING-APPEND-LST (CONS X (QUOTE (3 "!" . "tail"))))', b"CAR!"),
    ("stringlt", "", '(IF (STRING< (QUOTE NIL) X) (STRING-APPEND X X) (QUOTE ""))', b"CARCAR"),
    ("tail", '(defun K-F (X) (IF X (K-F (CDR X)) (QUOTE "done")))',
     '(K-F (QUOTE (1 2 3)))', b"done"),
    ("nested", '(defun K-F (X) (CONS X (QUOTE NIL)))', '(CAR (K-F X))', b"CAR"),
    ("binding", "", '(MV-LET (Y Z) (MV X (QUOTE NIL)) (DECLARE (IGNORABLE Z)) Y)', b"CAR"),
    ("nonstring", "", '(QUOTE 1)', None),
    ("trap", "", '(K-MISSING X)', None),
    ("strict", "", '((LAMBDA (A B) A) X (K-MISSING X))', None),
    ("refusal", "", '(PKG-WITNESS (QUOTE "MISSING-NAME"))', None),
]


def answer(program, text, module):
    """What a program made from the book says: a string after "=", or that there is a refusal or no result."""
    return sp.run([program], input=frame(text, module), capture_output=True, timeout=12, check=True).stdout


def check(command, data, expected):
    result = sp.run(command, input=data, capture_output=True, timeout=12)
    if result.returncode != int(expected is None) or result.stdout != (expected or b""):
        raise ValueError((command, result.returncode, result.stdout[:100], result.stderr[:100]))
    return result.stderr


def main():
    interpreters = [build(book, work / name, [entry], f"""
(defun KCT-MAIN (X)
  ((LAMBDA (A)
     (IF (CONSP A)
         (IF (CAR A)
             (COERCE (CONS (QUOTE #\\=) (COERCE (CDR A) (QUOTE COMMON-LISP::LIST))) (QUOTE COMMON-LISP::STRING))
           (QUOTE "refusal"))
       (QUOTE "no result")))
   ({entry} (KCT-DEPTH X) (KCT-TEXT X) (QUOTE "CAR"){module})))""")
                    for name, entry, module in (("evaluate", "KCF-EVAL", ""),
                                                ("replay", "KCF-REPLAY", " (KCT-MODULE X)"))]
    texts = {}
    for label, extra, body, expected in cases:
        program = f'\n(in-package "ACL2")\n{extra}\n(defun MAIN (X) {body})\n'.encode("latin1")
        text = (packages if label in {"package", "refusal"} else startup) + program
        module = work / (label + ".vm")
        module.write_bytes(compiled(text))
        texts[label] = text
        for interpreter in interpreters:
            result = answer(interpreter, text, module.read_bytes())
            if result != (b"refusal" if expected is None else b"=" + expected):
                raise ValueError((label, interpreter, result[:100]))
        counts = set()
        for machine, runner in RUNNERS.items():
            binary = work / (label + "." + machine)
            executable(machine, module, binary)
            stats = check([*runner, binary], b"CAR", expected)
            target, steps, n, peak, m = stats.split()
            if (target, steps, peak) != (machine.encode(), b"instructions", b"peak-bytes"):
                raise ValueError(stats)
            counts.add((int(n), int(m)))
        if len(counts) != 1:
            raise ValueError((label, counts))
        print(label, "ok", *counts.pop(), flush=True)
    # The replay takes its results from the module, not from the source.
    result = answer(interpreters[1], texts["identity"], (work / "literal.vm").read_bytes())
    if result != b'=a"b':
        raise ValueError(f"the replay of another module gave {result[:100]!r}")
    print("another module gives its own result")


if __name__ == "__main__":
    main()
