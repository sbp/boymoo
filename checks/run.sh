#!/bin/sh
# The checks of this repository.  Run from the root of the repository:
#
#     sh checks/run.sh
#     sh checks/run.sh STEP [K N]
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
#
# Given STEP, it runs the checks of one step of those below: ground (1),
# facts (2), edge (2a), texts (3), reads-texts, reads-library or
# reads-books (3a, on the texts of the repository, the library that the
# exporter writes or the books that it writes), or counts (4 to 6).  Given
# K and N as well, with 0 < K <= N, the step texts, reads-texts or
# reads-books checks only the K-th of N shares of its texts, so that N
# runs, with K from 1 to N, check each text once (checks/texts.sh,
# checks/acl2-reads.lsp).
#
# If BOYMOO_SCRATCH names a directory, as the commit suite of
# suite/README.md sets it for each of its jobs, it writes there and not
# into build/: ACL2 then runs in the directory's subdirectory acl2/, which
# holds a copy of the files of checks/ and a build/ of its own, so that
# the books it certifies there never meet those of export/run.sh or of
# another run.  Under BOYMOO_SUITE, which the suite sets, it builds neither
# the reference runner nor the canonicaliser, which the suite's own jobs
# build, and runs ACL2 for step 3a with a heap of 3,000 MB.

usage() {
  echo "usage: sh checks/run.sh [STEP [K N]]" >&2
  exit 2
}

step=${1-all}
k=
n=
case $step in
  all|ground|facts|edge|reads-library|counts)
    [ $# -le 1 ] || usage
    ;;
  texts|reads-texts|reads-books)
    if [ $# -eq 3 ]
    then
      [ "$2" -gt 0 ] 2> /dev/null && [ "$2" -le "$3" ] || usage
      k=$2
      n=$3
    elif [ $# -ne 1 ]
    then
      usage
    fi
    ;;
  *)
    usage
    ;;
esac

# Whether the step named $1 is to be run.
runs() {
  [ "$step" = all ] || [ "$step" = "$1" ]
}

# b is the directory of the files this script writes, and a the directory
# in which ACL2 runs for steps 1 to 2a, whose build/ receives what ACL2
# writes.
if [ -n "$BOYMOO_SCRATCH" ]
then
  b=${BOYMOO_SCRATCH%/}
  a=$b/acl2
  rm -rf "$a"
  mkdir -p "$a/checks" "$a/build" || exit 2
  case $step in
    all|ground|facts|edge)
      cp checks/*.lsp checks/*.lisp "$a/checks/" || exit 2
      ;;
  esac
else
  b=build
  a=.
fi

status=0
mkdir -p "$b"

report() {
    if [ "$1" -eq 0 ]; then echo "ok $2"; else echo "FAIL $2"; status=1; fi
}

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  if [ -z "$BOYMOO_SUITE" ]
  then
    make -s -f runner/Makefile > /dev/null || exit 2
  fi
fi
export RUNNER

# Runs ACL2 in the directory $a on the file $1, a file of checks/, and
# writes what it prints into the file $2 of $a/build/.
acl2_in() {
  (cd "$a" && acl2 < "$1" > "build/$2" 2>&1)
}

# Stops the script, with status 3, if the status $1 of a run of ACL2 whose
# output is in the file $2 says that it is not the version that
# checks/version.lsp names.
stop_if_version() {
  if [ "$1" -eq 3 ]
  then
    echo "checks/run.sh stopped: $(sed -n 's/^version: //p' "$2")" >&2
    exit 3
  fi
}

# A step run alone, other than 1 and 3a, whose runs of ACL2 do not load
# checks/version.lsp, first has ACL2 load it.
if [ "$step" = facts ] || [ "$step" = edge ]
then
  echo '(ld "checks/version.lsp")' > "$a/build/version.lsp"
  acl2_in build/version.lsp version.log
  stop_if_version $? "$a/build/version.log"
fi

# Whether the texts $1 and $2 of ACL2 Core have the same canonical text.
same_text() {
  sh canonicaliser/canonicalise.sh "$1" > "$b/same.1" 2> "$b/same.err" \
    && sh canonicaliser/canonicalise.sh "$2" > "$b/same.2" 2>> "$b/same.err" \
    && cmp -s "$b/same.1" "$b/same.2"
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
if runs ground
then
  rm -f "$a/build/ground.txt"
  acl2_in checks/ground.lsp ground.log
  stop_if_version $? "$a/build/ground.log"
  same_text "$a/build/ground.txt" spec/ground.txt
  report $? "spec/ground.txt is the ground theory that ACL2 writes"
  grep -a 'ground: ' "$a/build/ground.log" | sed 's/^.*ground: /   ground: /'
fi

# 2. What ACL2 says on the points where the specification speaks of it.
#    First ACL2 certifies two small books, which give it a package that
#    it keeps hidden.
if runs facts
then
  rm -f "$a/build/facts.txt" "$a"/build/hidden.* "$a"/build/outer.*
  cp checks/hidden.lisp "$a/build/hidden.lisp"
  cp checks/outer.lisp "$a/build/outer.lisp"
  acl2_in checks/hidden.lsp hidden.log
  acl2_in checks/outer.lsp outer.log
  [ -f "$a/build/hidden.cert" ] && [ -f "$a/build/outer.cert" ]
  report $? "ACL2 certifies the two books of the hidden package"
  acl2_in checks/facts.lsp facts.log
  same_text "$a/build/facts.txt" checks/expected/facts.txt
  report $? "checks/expected/facts.txt is what ACL2 says"
fi

# 2a. What ACL2 says on each entry of EDGE-CASES.md.  ACL2 certifies a
#     book that gives it a symbol of the hidden package; a second book is
#     copied and never certified.  The first includes the book hidden of
#     step 2, which this step, run alone, certifies first.
if runs edge
then
  if [ "$step" = edge ]
  then
    rm -f "$a"/build/hidden.*
    cp checks/hidden.lisp "$a/build/hidden.lisp"
    acl2_in checks/hidden.lsp hidden.log
  fi
  rm -f "$a/build/edge.txt" "$a"/build/edge-hidden.* "$a"/build/edge-false.*
  cp checks/edge-hidden.lisp "$a/build/edge-hidden.lisp"
  cp checks/edge-false.lisp "$a/build/edge-false.lisp"
  acl2_in checks/edge-hidden.lsp edge-hidden.log
  [ -f "$a/build/edge-hidden.cert" ]
  report $? "ACL2 certifies the book of a symbol of the hidden package"
  acl2_in checks/edge.lsp edge.log
  same_text "$a/build/edge.txt" checks/expected/edge.txt
  report $? "checks/expected/edge.txt is what ACL2 says on each entry of EDGE-CASES.md"
fi

# 3. The two readers of the formats of spec/formats.md, the canonicaliser
#    and checks/reader.py, give the same canonical text of every file of
#    the repository in the formats and of the canonicaliser's test texts,
#    or reject it at the same form (checks/texts.sh).
if runs texts
then
  sh checks/texts.sh $k $n > "$b/texts.txt"
  report $? "the canonicaliser and checks/reader.py agree on the texts of the repository${k:+, share $k of $n}"
  sed 's/^/   /' "$b/texts.txt"
fi

# 3a. ACL2's own reader reads each text of the repository in the formats,
#     and each file that the exporter has written, as the same data as the
#     canonicaliser does (checks/acl2-reads.lsp).  reads PART runs it on
#     the groups of texts of the part PART, all of them or the share that
#     k and n name, and fails unless ACL2 ends with status 0 having written
#     its result.
reads() {
  out=$b/acl2-reads
  rm -f "$out.txt"
  {
    printf '(assign bm-reads-out "%s")\n' "$out"
    printf '(assign bm-reads-part :%s)\n' "$1"
    if [ -n "$k" ]
    then
      printf "(assign bm-reads-shard '(%s %s))\n" "$k" "$n"
    fi
    cat checks/acl2-reads.lsp
  } > "$out.lsp"
  if [ -n "$BOYMOO_SUITE" ]
  then
    SBCL_USER_ARGS="--dynamic-space-size 3000" acl2 < "$out.lsp" > "$out.log" 2>&1
  else
    acl2 < "$out.lsp" > "$out.log" 2>&1
  fi
  reads_status=$?
  stop_if_version $reads_status "$out.log"
  [ $reads_status -eq 0 ] && [ -f "$out.txt" ]
}
if runs reads-texts || runs reads-library || runs reads-books
then
  case $step in
    all)
      reads all
      report $? "ACL2's own reader reads every text of ACL2 Core as the canonicaliser does"
      ;;
    reads-texts)
      reads texts
      report $? "ACL2's own reader reads the texts of the repository as the canonicaliser does${k:+, share $k of $n}"
      ;;
    reads-library)
      reads library
      report $? "ACL2's own reader reads the exporter's library as the canonicaliser does"
      ;;
    reads-books)
      reads books
      report $? "ACL2's own reader reads the exporter's books as the canonicaliser does${k:+, share $k of $n}"
      ;;
  esac
  sed 's/^/   /' "$b/acl2-reads.txt" 2> /dev/null
fi

if ! runs counts
then
  if [ $status -eq 0 ]; then echo "all checks passed"; else echo "some checks failed"; fi
  exit $status
fi

# 4. The counts that the documents give, of the forms of each file by
#    their words.
forms > "$b/counts.txt" <<'EOF'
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
set -- $(cat "$b/counts.txt")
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
forms > "$b/clauses.txt" <<'EOF'
for word, args in reader.forms(open("spec/ground.txt", "rb").read()):
    if word != b"clause" or not isinstance(args[0], tuple):
        continue
    if args[0][0] == "str":
        print('"%s"' % args[0][1].decode().lower())
    elif args[0][0] == "sym" and args[0][1] == b"ACL2":
        print(args[0][2].decode().lower())
EOF
for name in $(cat "$b/clauses.txt")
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
forms > "$b/defs.txt" <<'EOF'
print(", ".join("`%s`" % reader.part(args[1][0][2]).decode().lower()
                for word, args in reader.forms(open("spec/ground.txt", "rb").read())
                if word == b"define"))
EOF
defs=$(cat "$b/defs.txt")
grep -q -F -e "$defs" spec/logic.md
report $? "spec/logic.md lists the definitions of the ground theory in order"

if [ $status -eq 0 ]; then echo "all checks passed"; else echo "some checks failed"; fi
exit $status
