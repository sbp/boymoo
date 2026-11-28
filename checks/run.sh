#!/bin/sh
# The checks of this repository.  Run from the root of the repository:
#
#     sh checks/run.sh
#
# It needs acl2 (ACL2 8.7, with its distributed books), python3, a C
# compiler for the reference runner, and the usual POSIX tools on the
# PATH, and stops at once under any other version of ACL2
# (checks/version.lsp).  It writes into build/ and prints one line for
# each check, "ok" or "FAIL", and then "all checks passed" or "some checks
# failed".  Two texts of ACL2 Core are compared by their canonical texts,
# which the canonicaliser writes (canonicaliser/README.md), never byte for
# byte; and what a check counts in a text, it counts in the forms that
# checks/reader.py reads.

status=0
mkdir -p build
rm -f build/ground.txt build/facts.txt

report() {
    if [ "$1" -eq 0 ]; then echo "ok $2"; else echo "FAIL $2"; status=1; fi
}

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  make -s -f runner/Makefile > /dev/null || exit 2
fi
export RUNNER

# Whether the texts $1 and $2 of ACL2 Core have the same canonical text.
same_text() {
  sh canonicaliser/canonicalise.sh "$1" > build/same.1 2> build/same.err \
    && sh canonicaliser/canonicalise.sh "$2" > build/same.2 2>> build/same.err \
    && cmp -s build/same.1 build/same.2
}

# Runs the Python program on standard input with checks/reader.py as the
# module reader.
forms() {
  python3 -c 'import sys
sys.path.insert(0, "checks")
import reader
exec(sys.stdin.read())'
}

# 1. The ground theory is what ACL2 holds, and ACL2 proves every fact
#    of it that is not one of ACL2's axioms.  ACL2 first loads
#    checks/version.lsp, which ends it with status 3 under any version
#    but the one it names; then nothing else is run.
acl2 < checks/ground.lsp > build/ground.log 2>&1
if [ $? -eq 3 ]; then
    echo "checks/run.sh stopped: $(sed -n 's/^version: //p' build/ground.log)" >&2
    exit 3
fi
same_text build/ground.txt spec/ground.txt
report $? "spec/ground.txt is the ground theory that ACL2 writes"
grep -a 'ground: ' build/ground.log | sed 's/^.*ground: /   ground: /'

# 2. What ACL2 says on the points where the specification speaks of it.
#    First ACL2 certifies two small books, which give it a package that
#    it keeps hidden.
rm -f build/hidden.* build/outer.*
cp checks/hidden.lisp build/hidden.lisp
cp checks/outer.lisp build/outer.lisp
acl2 < checks/hidden.lsp > build/hidden.log 2>&1
acl2 < checks/outer.lsp > build/outer.log 2>&1
[ -f build/hidden.cert ] && [ -f build/outer.cert ]
report $? "ACL2 certifies the two books of the hidden package"
acl2 < checks/facts.lsp > build/facts.log 2>&1
same_text build/facts.txt checks/expected/facts.txt
report $? "checks/expected/facts.txt is what ACL2 says"

# 2a. What ACL2 says on each entry of EDGE-CASES.md.  ACL2 certifies a
#     book that gives it a symbol of the hidden package; a second book is
#     copied and never certified.
rm -f build/edge.txt build/edge-hidden.* build/edge-false.*
cp checks/edge-hidden.lisp build/edge-hidden.lisp
cp checks/edge-false.lisp build/edge-false.lisp
acl2 < checks/edge-hidden.lsp > build/edge-hidden.log 2>&1
[ -f build/edge-hidden.cert ]
report $? "ACL2 certifies the book of a symbol of the hidden package"
acl2 < checks/edge.lsp > build/edge.log 2>&1
same_text build/edge.txt checks/expected/edge.txt
report $? "checks/expected/edge.txt is what ACL2 says on each entry of EDGE-CASES.md"

# 3. The two readers of the formats of spec/formats.md, the canonicaliser
#    and checks/reader.py, give the same canonical text of every file of
#    the repository in the formats and of the canonicaliser's test texts,
#    or reject it at the same form (checks/texts.sh).
sh checks/texts.sh > build/texts.txt
report $? "the canonicaliser and checks/reader.py agree on the texts of the repository"
sed 's/^/   /' build/texts.txt

# 3a. ACL2's own reader reads each text of the repository in the formats,
#     and each file that the exporter has written, as the same data as the
#     canonicaliser does (checks/acl2-reads.lsp).
acl2 < checks/acl2-reads.lsp > build/acl2-reads.log 2>&1
report $? "ACL2's own reader reads every text of ACL2 Core as the canonicaliser does"
sed 's/^/   /' build/acl2-reads.txt

# 4. The counts that the documents give, of the forms of each file by
#    their words.
forms > build/counts.txt <<'EOF'
ground = reader.forms(open("spec/ground.txt", "rb").read())
facts = reader.forms(open("checks/expected/facts.txt", "rb").read(),
                     reader.packages_of(open("spec/ground.txt", "rb").read()))
def count(fs, *words):
    return sum(1 for word, args in fs if word.decode() in words)
names = [args[0] for word, args in ground if word == b"clause"]
strings = [x[1] for x in names if isinstance(x, tuple) and x[0] == "str"]
print(count(ground, "package"), count(ground, "specials"),
      count(ground, "primitive"), count(ground, "define"),
      sum(1 for x in strings if not x.startswith(b"built-in-clause-")),
      sum(1 for x in strings if x.startswith(b"built-in-clause-")),
      sum(1 for x in names if isinstance(x, tuple) and x[0] == "sym"),
      count(facts, "event"), count(facts, "value", "no-value"))
EOF
set -- $(cat build/counts.txt)
[ "$1 $2 $3 $4 $5 $6 $7" = "5 1 32 37 41 23 80" ]
report $? "the ground theory has 5 packages, 1 list of specials, 32 primitives, 37 definitions, 41, 23 and 80 clauses"
[ "$8" = 41 ]
report $? "ACL2 lists 41 kinds of event"
[ "$9" = 157 ]
report $? "ACL2 gives its value for 157 calls of the primitives"

# 5. Every fact of the ground theory is named in spec/logic.md: a fact
#    named by a string as that string in quotation marks, and one named by
#    a symbol of the package ACL2 by the symbol's name, in lower case.
missing=0
forms > build/clauses.txt <<'EOF'
for word, args in reader.forms(open("spec/ground.txt", "rb").read()):
    if word != b"clause" or not isinstance(args[0], tuple):
        continue
    if args[0][0] == "str":
        print('"%s"' % args[0][1].decode().lower())
    elif args[0][0] == "sym" and args[0][1] == b"ACL2":
        print(args[0][2].decode().lower())
EOF
for name in $(cat build/clauses.txt)
do
  if ! grep -q -F -e "\`$name\`" spec/logic.md
  then
    echo "   not named: $name"
    missing=1
  fi
done
report $missing "every fact of the ground theory is named in spec/logic.md"

# 6. spec/logic.md lists the definitions of the ground theory in the
#    order of the file, each by the name of its first function, in lower
#    case.
forms > build/defs.txt <<'EOF'
print(", ".join("`%s`" % reader.part(args[1][0][2]).decode().lower()
                for word, args in reader.forms(open("spec/ground.txt", "rb").read())
                if word == b"define"))
EOF
defs=$(cat build/defs.txt)
grep -q -F -e "$defs" spec/logic.md
report $? "spec/logic.md lists the definitions of the ground theory in order"

if [ $status -eq 0 ]; then echo "all checks passed"; else echo "some checks failed"; fi
exit $status
