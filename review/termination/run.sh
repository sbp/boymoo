#!/bin/sh
# The comparison of the obligations of termination that the checker
# computes with ACL2's measure conjectures (review/termination/README.md).
# From the root of the repository:
#
#     sh review/termination/run.sh            the library and every book of export/books.txt
#     sh review/termination/run.sh BOOK ...   the library and the books named
#     sh review/termination/run.sh --library  the ground theory, the library and the book of cases
#     sh review/termination/run.sh --books [BOOK ...]
#                                             the books named, or every book, without the library
#
# It reads the checker sources in build order, the certified printer,
# and the statements and aids that export/run.sh writes. It uses one
# ACL2 process for the library and a fresh process for each book
# (review/termination/one.sh). TERMINATION_JOBS defaults to 1.
# It prints a summary and whether every comparable definition agrees
# with ACL2, and writes the same to
# build/termination/summary.txt, and, for each target, a line for each
# definition to build/termination/library.txt or
# build/termination/books/BOOK.txt.
#
# With BOYMOO_SCRATCH set, everything but the library's files goes to that
# directory in place of build/termination/, the export of the book of cases
# included; the library's files stay in build/termination/, where
# prover/driver/test.sh reads library.measures.
# Under the commit suite (suite/README.md), which sets BOYMOO_SUITE, the
# suite certifies the printer and runs
# sh review/termination/one.sh :library first, and this script does none
# of them.

set -eu

library=1
books=1
case ${1-} in
  --library)
    books=0
    shift
    if [ "$#" -ne 0 ]
    then
      echo 'usage: sh review/termination/run.sh [--library | [--books] [BOOK ...]]' >&2
      exit 2
    fi ;;
  --books)
    library=0
    shift ;;
esac

if [ ! -f build/export/library.statements ]; then
    echo "review/termination/run.sh: no build/export/library.statements; run sh export/run.sh first" >&2
    exit 2
fi
if [ -z "${BOYMOO_SUITE-}" ]
then
  sh export/certify.sh --guards || exit $?
fi

# The directory of results, as a path from the root of the repository,
# since ACL2 names a book of build/ by such a path; and the directory of
# the exports of the book of cases.
dir=build/termination
exports=build/export/books
if [ -n "${BOYMOO_SCRATCH-}" ]
then
  mkdir -p "$BOYMOO_SCRATCH" || exit 2
  root=$(pwd -P)
  dir=$(cd "$BOYMOO_SCRATCH" && pwd -P) || exit 2
  case $dir in
    "$root"/*)
      dir=${dir#"$root"/} ;;
    *)
      echo "review/termination/run.sh: BOYMOO_SCRATCH must lie inside the repository" >&2
      exit 2 ;;
  esac
  exports=$dir/export
fi
TERMINATION_DIR=$dir
export TERMINATION_DIR
mkdir -p "$dir/books"
if [ "$books" -eq 0 ]
then
  : > "$dir/books.list"
elif [ $# -gt 0 ]
then
  printf '%s\n' "$@" > "$dir/books.list"
else
  sed 's/#.*//; s/[[:space:]]*$//; /^$/d' export/books.txt > "$dir/books.list"
fi
results=build/termination/library.txt
cases=$dir/cases
case_log=$dir/cases.log

start=$(date +%s)
if [ "$library" -eq 1 ]
then
  if [ -z "${BOYMOO_SUITE-}" ]
  then
    TERMINATION_DIR=build/termination sh review/termination/one.sh :library || exit $?
  fi

  # The book of cases, review/termination/cases.lisp, certified into the
  # repository build tree and exported by the same command as build/choice.
  case $cases in
    build/*) ;;
    *)
      mkdir -p build/termination
      case_book_dir=$(mktemp -d build/termination/cases.XXXXXX)
      trap 'rm -r "$case_book_dir"' 0
      trap 'exit 1' HUP INT TERM
      cases=$case_book_dir/cases ;;
  esac
  rm -f "$cases".*
  cp review/termination/cases.lisp "$cases.lisp" || exit $?
  {
      printf '%s\n' '(ld "checks/version.lsp")'
      printf '%s\n' "(set-ld-error-action '(:exit 1) state)"
      printf '(certify-book "%s" 0 nil)\n' "$cases"
      printf '%s\n' '(good-bye)'
  } | timeout 600 sh prover/tools/acl2.sh > "$case_log" 2>&1 || exit $?
  if [ -f "$cases.cert" ]
  then
    EXPORT_BOOKS_DIR=$exports sh export/book.sh "$cases" || exit $?
    EXPORT_BOOKS_DIR=$exports sh review/termination/one.sh "$cases" || exit $?
  fi
fi

# The checker's world after the ground theory and the library is the same
# for every book: one run of ACL2 writes it to library-world, and each run
# on a book reads it there to start in that world.
if [ -s "$dir/books.list" ]
then
  sh review/termination/one.sh :world || exit $?
  if [ -s "$dir/library-world" ]
  then
    TERMINATION_WORLD=$dir/library-world
    export TERMINATION_WORLD
  fi
  if [ "${TERMINATION_JOBS:-1}" = 1 ]; then
    while IFS= read -r book; do
      sh review/termination/one.sh "$book" || exit $?
    done < "$dir/books.list"
  else
    xargs -n 1 -P "$TERMINATION_JOBS" sh review/termination/one.sh < "$dir/books.list" || exit $?
  fi
fi
end=$(date +%s)

# The counts of one file of results, for the definitions of the set SET:
# a line NAME: ..., and the word "bad" at its start if a definition differs,
# a function is not accounted for, or the run did not finish.
counts() {
    awk -v set="$2" -v name="$3" '
        $1 == "define" && $2 == set {
            n++; f += $6
            if ($5 == "agree") { a++; e++ }
            else if ($5 == "agree-tidy") a++
            else if ($5 == "agree-repeats") { a++; rp++ }
            else if ($5 == "agree-order") { o++; bad = 1 }
            else if ($5 == "differ") { d++; bad = 1 }
            else if ($5 == "no-justification") { nj++; bad = 1 }
            else if ($5 == "measure-unknown" || $5 == "loop$" ||
                     ($5 == "relation" && $8 == "calls-agree")) {
                nc++; why[$5 ($8 == "" ? "" : " " $8)]++
            }
            else {
                unexpected[$5 ($8 == "" ? "" : " " $8)]++
                bad = 1
            }
        }
        $1 == "uncovered" && set != "ground" {
            if ($3 == "loop$" || $3 == "subversive") { nc++; why[$3]++ } else { u++; bad = 1 }
        }
        $1 == "refused" && $2 == set { r++; bad = 1 }
        $1 == "functions" { done = 1; fns = $2 }
        $1 == "error" { err = 1 }
        END {
            if (!done || err) { print "bad " name ": the comparison did not finish"; exit }
            s = name ": " n + 0 " definitions (" f + 0 " functions), " \
                a + 0 " agree (" e + 0 " exactly), " d + 0 " differ"
            if (rp) s = s " (" rp " in another order, from the removal of repeats)"
            if (o) s = s ", " o " have the same clauses in another order"
            if (nj) s = s ", " nj " have obligations but no justification in ACL2"
            if (u) s = s ", " u " functions with a justification have no define with obligations"
            if (r) s = s ", " r " lines refused"
            for (k in unexpected) s = s ", " unexpected[k] " unexpected result " k
            if (nc) {
                s = s "; not comparable: " nc
                sep = " ("
                for (k in why) { s = s sep why[k] " " k; sep = ", " }
                s = s ")"
            }
            if (set != "library" && set != "ground") s = s "; " fns " functions with a justification"
            print (bad ? "bad " : "") s
        }' "$1"
}

# One Python process reads the texts of every book, with the packages of
# the ground theory and the library read once (review/termination/forms.py
# books): it writes to aids.tmp "BOOK same" for each book whose aids give
# each function the measure and relation of ACL2's world, BOOK.measures,
# both read as whole texts, whatever their layout; and to defines.tmp the
# words of each define line of the books' reports with the digest of its
# statement, which the counts of the books in all use below.
python3 -B review/termination/forms.py books "$dir" "$dir/books.list" \
  "$dir/aids.tmp" "$dir/defines.tmp" || exit $?

# Whether each definition of the book of cases has the class that
# review/termination/cases.txt gives.
cases() {
    f=$dir/books/$cases.txt
    if [ ! -f "$f" ]; then
        echo "bad cases: the book of cases was not certified, exported or compared; see $case_log"
        return
    fi
    sed 's/#.*//; /^$/d' review/termination/cases.txt | sort > "$dir/cases.want"
    awk '$1 == "define" { print $4, ($5 == "relation" ? $5 " " $8 : $5) }
         $1 == "uncovered" { print $2, "uncovered", $3 }' "$f" |
        sort > "$dir/cases.got"
    n=$(wc -l < "$dir/cases.want" | tr -d ' ')
    if cmp -s "$dir/cases.want" "$dir/cases.got"; then
        echo "cases: all $n definitions of review/termination/cases.lisp have the class that cases.txt gives"
    else
        echo "bad cases: the expected and observed classifications differ: $(comm -3 "$dir/cases.want" "$dir/cases.got" | tr '\n' ';')"
    fi
    rm -f "$dir/cases.want" "$dir/cases.got"
}

{
    echo "sh review/termination/run.sh, run on $(date +%Y-%m-%d) in $((end - start)) seconds"
    echo
    if [ "$library" -eq 1 ]
    then
      cases
      counts "$results" ground "ground theory"
      counts "$results" library library
    fi
    while read -r book; do
        f=$dir/books/$book.txt
        if [ ! -f "build/export/books/$book.statements" ]; then
            echo "bad $book: not exported"
        elif [ ! -f "$f" ]; then
            echo "bad $book: no result"
        else
            line=$(counts "$f" book "$book")
            if [ -f "$dir/books/$book.measures" ] &&
               [ "$(awk -v book="$book" '$1 == book { print $2 }' "$dir/aids.tmp")" != same ]; then
                line="bad $line; the aids give other measures than ACL2's world"
            fi
            echo "$line"
        fi
    done < "$dir/books.list"
} > "$dir/summary.tmp"

# The books in all: each definition once for each book whose statements
# hold it, and once for each distinct define statement.  A book's statements
# hold those of the books it includes, and two books may define one name
# differently, so a definition is told by its define statement: the digest
# of its canonical text, which review/termination/forms.py gave above with
# the words of its line of the report, in defines.tmp.
# The steps of the normal form that changed each side, from the notes
# "checker=..." and "acl2=..." of the definitions that agree in normal
# form, for the library and the ground theory and for the distinct define
# statements of the books.
if [ "$library" -eq 0 ]
then
  over='distinct define statements of the books'
elif [ "$books" -eq 0 ]
then
  over='ground theory and the library'
else
  over='ground theory, the library and the distinct define statements of the books'
fi
{
    if [ "$library" -eq 1 ]
    then
      awk '$1 == "define" && ($5 == "agree-tidy" || $5 == "agree-repeats") { print $8, $9 }' "$results"
    fi
    awk -F '\t' '!($2 in seen) { seen[$2] = 1; split($1, w, " ")
                                 if (w[1] == "agree-tidy" || w[1] == "agree-repeats") print w[4], w[5] }' "$dir/defines.tmp"
} | awk -v over="$over" '{ n++; for (i = 1; i <= 2; i++) { split($i, a, "="); m = split(a[2], b, ",")
                                           for (j = 1; j <= m; j++) if (b[j] != "-") c[a[1] " " b[j]]++ } }
         END { s = "steps of the normal form, over the " n + 0 " definitions of the " over " that agree in it:"
               sep = " "; for (x in c) { s = s sep c[x] " " x; sep = ", " }; print s }' > "$dir/steps.tmp"
if [ "$books" -eq 1 ]
then
  awk -F '\t' '
    { split($1, w, " "); n++; c[w[1]]++; f += w[2]; k += w[3]
      if (!($2 in seen)) { seen[$2] = 1; d++; dc[w[1]]++; df += w[2]; dk += w[3] } }
    function list(a,   s, sep, x) { s = ""; sep = ""; for (x in a) { s = s sep a[x] " " x; sep = ", " }; return s }
    END {
        print "books in all: " n + 0 " definitions (" f + 0 " functions, " k + 0 " clauses): " list(c)
        print "books in all, each distinct define statement once: " d + 0 " definitions (" df + 0 " functions, " dk + 0 " clauses): " list(dc)
    }' "$dir/defines.tmp" >> "$dir/summary.tmp"
fi
cat "$dir/steps.tmp" >> "$dir/summary.tmp"
rm -f "$dir/steps.tmp"
rm -f "$dir/defines.tmp" "$dir/aids.tmp"

if grep -q '^bad ' "$dir/summary.tmp"; then
    last="some definitions do not agree, or the comparison did not finish"
    status=1
else
    last="all compared definitions agree"
    status=0
fi
{
    sed 's/^bad //' "$dir/summary.tmp"
    echo
    echo "$last"
} > "$dir/summary.txt"
rm -f "$dir/summary.tmp"
cat "$dir/summary.txt"
exit $status
