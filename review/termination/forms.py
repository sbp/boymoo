"""Two readings of texts for review/termination/run.sh, whose summary only a
person reads. Each reads whole texts with checks/reader.py, so it is right for
any layout of the format of spec/formats.md. From the root of the repository:

    python3 -B review/termination/forms.py aids AIDS MEASURES STATEMENTS

prints "same" when the measures and relations that the prover's aids AIDS
give, the forms (measure F M REL HOW), are, as a set, those of the forms
(measure F M REL "default") of MEASURES, and "different" otherwise. The
packages of spec/ground.txt, of build/export/library.statements and of the
book's STATEMENTS are in force in both.

    python3 -B review/termination/forms.py defines REPORT STATEMENTS

prints, for each line "define book N F CLASS ..." of the report REPORT that
review/termination/one.sh writes, the fifth to ninth words of that line, a
tab, and a digest of the canonical text of form N of STATEMENTS: two define
statements have the same digest exactly when they are the same statement.
The packages of spec/ground.txt and of build/export/library.statements are in
force in STATEMENTS.
"""

import hashlib
import sys

sys.path.insert(0, "checks")
import reader


def read(path, *earlier):
    texts = []
    for name in earlier:
        with open(name, "rb") as source:
            texts.append(source.read())
    with open(path, "rb") as source:
        return reader.forms(source.read(), reader.packages_of(*texts))


def measures(forms, kept):
    return {reader.canonical([(word, args[:kept])])
            for word, args in forms if word == b"measure"}


def aids(aids_path, measures_path, statements_path):
    earlier = ("spec/ground.txt", "build/export/library.statements", statements_path)
    given = measures(read(aids_path, *earlier), 3)
    world = measures(read(measures_path, *earlier), 3)
    print("same" if given == world else "different")


def defines(report_path, statements_path):
    forms = read(statements_path, "spec/ground.txt", "build/export/library.statements")
    with open(report_path) as report:
        for line in report:
            words = line.split()
            if len(words) >= 3 and words[0] == "define" and words[1] == "book":
                text = reader.canonical([forms[int(words[2]) - 1]])
                print(" ".join(words[4:9]) + "\t" + hashlib.sha256(text).hexdigest())


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "aids":
        aids(sys.argv[2], sys.argv[3], sys.argv[4])
    elif len(sys.argv) == 4 and sys.argv[1] == "defines":
        defines(sys.argv[2], sys.argv[3])
    else:
        sys.exit("usage: python3 -B review/termination/forms.py aids AIDS MEASURES"
                 " STATEMENTS | defines REPORT STATEMENTS")
