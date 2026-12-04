#!/bin/sh
# The tests of the reference runner, PLAN.md step 3.  Run from the root
# of the repository:
#
#     sh runner/test.sh [-o PART] [-s I/N]            builds build/runner/boymoo-run and tests it
#     sh runner/test.sh [-o PART] [-s I/N] RUNNER     tests the runner RUNNER, built otherwise
#
# It needs make and c99 (or the compiler given to make), and, to compare
# with ACL2, acl2 (ACL2 8.7) and python3.  It compares the runner's
# values with ACL2's on: the calls of checks/expected/facts.txt and the
# calls of checks/expected/edge.txt (its value and no-value forms); the
# calls of runner/test/book.lisp, a book of stops; calls of functions of
# ACL2's library, run from its exported program text; and calls of the
# arithmetic primitives.  runner/test/gen.py writes the last three sets
# and ACL2 computes their values (runner/test/expect.lsp), as it does
# those of calls of the five functions of the prelude (the option -j),
# which are also given the calls on large integers whose values
# runner-fast/test/expected/large.txt records.  It then runs
# cases that concern the runner alone: deep recursion, deep nesting,
# large numbers, exhaustion of memory, text that is not in the
# format, and the prelude with and without definitions of its
# functions; and cases of the text of ACL2 Core: forms laid out over
# lines, comments, the bytes that may stand in a text, strings, names
# between bars and characters, bare symbols and in-package, runs of plain
# characters that look like numbers, and forms that end early, run
# together or are unfinished.  Last, it has the runner read
# and compile every definition of
# the library's program text and of each book that export/run.sh has
# exported.
#
# With -o it runs one part of the tests: values, sets 1 to 3 below (the
# values that ACL2 gives and the cases of the runner alone); text, set 4
# (the text of ACL2 Core) and the library's program text of set 5; or
# books, the exported books of set 5, which needs
# build/export/books.list.  With -s I/N, books takes only the books on
# lines I, I + N, I + 2N and so on of build/export/books.list, so that N
# runs, with I from 1 to N, take each book once between them.
#
# It writes into build/runner/test/, or into the directory BOYMOO_SCRATCH
# if that is set (and then the export of the test book too), prints one
# line for each set, and ends with "all runner tests passed" or "some
# runner tests failed".  It exports the library
# with export/book.sh if its files are missing, except under BOYMOO_SUITE,
# which the suite of suite/README.md sets and whose job export.library
# writes them: then it fails.

usage() {
  echo 'usage: sh runner/test.sh [-o values|text|books] [-s I/N] [RUNNER]' >&2
  exit 2
}

part=all
slice=1/1
while [ "${1-}" = -o ] || [ "${1-}" = -s ]
do
  [ $# -ge 2 ] || usage
  if [ "$1" = -o ]
  then
    part=$2
  else
    slice=$2
  fi
  shift 2
done
printf '%s\n' "$part" | grep -q -x -E 'all|values|text|books' || usage
printf '%s\n' "$slice" | grep -q -x -E '[1-9][0-9]*/[1-9][0-9]*' || usage
slice_i=${slice%/*}
slice_n=${slice#*/}
[ "$slice_i" -le "$slice_n" ] || usage
[ "$slice" = 1/1 ] || [ "$part" = books ] || usage

# Whether the part $1 runs.
want() {
  [ "$part" = all ] || [ "$part" = "$1" ]
}

# ACL2 and export/book.sh name the test book by its path from the root.
T=build/runner/test
if [ -n "$BOYMOO_SCRATCH" ]
then
  T=${BOYMOO_SCRATCH%/}
  T=${T#"$PWD"/}
  T=${T#"$(pwd -P)"/}
fi
if [ $# -gt 0 ]; then
    R=$1
else
    R=build/runner/boymoo-run
    make -f runner/Makefile > /dev/null || exit 1
fi
mkdir -p $T
status=0
report() {
    if [ "$1" -eq 0 ]; then echo "ok $2"; else echo "FAIL $2"; status=1; fi
}

# The startup program of ACL2's library, which the exporter writes.
initial_library=build/export/library.program
if [ ! -f "$initial_library" ]
then
  if [ -n "$BOYMOO_SUITE" ]
  then
    echo 'runner/test.sh: the job export.library writes the missing build/export/library.program' >&2
    exit 1
  fi
  sh export/book.sh :library || exit $?
fi
PROG="-w $initial_library"

# check NAME ARGS...: runs the runner on NAME.terms, whose values must be
# NAME.expected, and on each line of NAME.none, which must stop with
# status 1, as at a call that has no value.
check() {
    name=$1
    shift
    "$R" "$@" < $T/$name.terms > $T/$name.out 2> $T/$name.err
    ok=$?
    [ $ok -eq 0 ] && cmp -s $T/$name.out $T/$name.expected
    ok=$?
    stops=0
    while read -r term; do
        echo "$term" | "$R" "$@" > /dev/null 2>> $T/$name.err
        if [ $? -eq 1 ]; then stops=$((stops + 1)); else ok=1; echo "   did not stop: $term"; fi
    done < $T/$name.none
    report $ok "$name: $(grep -c . < $T/$name.terms) values and $stops stops agree with ACL2"
}

run() {   # run TERMFILE ARGS...: the status, then the output
    f=$1
    shift
    "$R" "$@" < $f > $T/case.out 2> $T/case.err
    echo $?
}
case_ok() {   # case_ok NAME STATUS WANTED-STATUS [EXPECTED-OUTPUT-FILE]
    if [ "$2" -ne "$3" ]; then
        report 1 "$1 (status $2, not $3: $(head -n 1 $T/case.err | cut -c 1-200))"
    elif [ $# -gt 3 ] && ! cmp -s $T/case.out "$4"; then
        report 1 "$1 (wrong output)"
    else
        report 0 "$1"
    fi
}
Q='COMMON-LISP::QUOTE'

if want values
then
  # 1. The calls of checks/expected/facts.txt and edge.txt.
  for t in facts edge; do
      python3 runner/test/split.py checks/expected/$t.txt $T/$t "$initial_library" || exit 1
  done
  check facts -p $T/facts.packages $PROG
  check edge $PROG

  # 2. ACL2 certifies and exports runner/test/book.lisp, and computes the
  #    values of the generated calls.
  rm -f $T/book.* $T/*.calls
  for s in lib arith prelude
  do
    rm -f $T/$s.terms $T/$s.expected $T/$s.none
  done
  cp runner/test/book.lisp $T/book.lisp
  {
      echo '(ld "checks/version.lsp")'
      echo "(certify-book \"$T/book\" 0 nil)"
  } | acl2 > $T/certify.log 2>&1
  if [ $? -eq 3 ]; then
      echo "runner/test.sh stopped: $(sed -n 's/^version: //p' $T/certify.log)" >&2
      exit 3
  fi
  # export/book.sh writes the files of the book under EXPORT_BOOKS_DIR,
  # build/export/books by default; with BOYMOO_SCRATCH set, under $T/export.
  books=${EXPORT_BOOKS_DIR:-build/export/books}
  if [ -n "$BOYMOO_SCRATCH" ]
  then
    books=$T/export
  fi
  EXPORT_BOOKS_DIR=$books sh export/book.sh $T/book
  B=$books/$T/book
  python3 runner/test/gen.py $T || exit 1
  # The calls of the five functions of the prelude (README.md, "The
  # prelude").  Of ash and binary-logxor: on integers at the edges of the
  # runner's representations (2^29, 10^9, 2^32, 10^18, 2^64 and 2^128), on
  # fractions and complex rationals, and on data that are not numbers; ash
  # by up to 200 bits and, for an integer, by more bits than it has.  Of
  # length, char and subseq: on strings, lists, an improper list and data
  # that are neither, with indices that are integers within and beyond the
  # data, negative, above 2^64, fractions, complex rationals and data that
  # are not numbers, and with ends that run past the data.  A start above
  # 2^64 is given only with a string or a list that ends in nil: on any
  # other datum ACL2 runs nthcdr by its definition, one step for each unit
  # of the start, and does not finish (README.md, "Where it and ACL2
  # part").
  awk 'BEGIN {
      ni = split("0 1 -1 7 -7 536870911 -536870912 536870912 -536870913 999999999 1000000000 -1000000000 " \
                 "4294967295 4294967296 -4294967296 999999999999999999 1000000000000000000 " \
                 "18446744073709551615 -18446744073709551616 340282366920938463463374607431768211455 " \
                 "-340282366920938463463374607431768211457", whole, " ")
      no = split("3/2|-3/2|7/3|#c(1 2)|#c(0 1)|#c(3/2 -1/2)|\"a\"|x|(1 . 2)|#\\a", odd, "|")
      ns = split("0 1 -1 2 -2 3 -3 29 30 31 32 33 -29 -30 -31 -32 -33 59 60 61 64 -64 89 90 91 -89 -90 -91 " \
                 "200 -200", shift, " ")
      for (i = 1; i <= ni; i++) {
          for (j = 1; j <= ns; j++) print "(ash " whole[i] " " shift[j] ")"
          print "(ash " whole[i] " -536870912)"
          print "(ash " whole[i] " -100000000000000000000)"
          for (j = 1; j <= ni; j++) print "(binary-logxor " whole[i] " " whole[j] ")"
          for (j = 1; j <= no; j++) {
              print "(ash " whole[i] " " odd[j] ")"
              print "(binary-logxor " whole[i] " " odd[j] ")"
              print "(binary-logxor " odd[j] " " whole[i] ")"
          }
      }
      for (i = 1; i <= no; i++) {
          for (j = 1; j <= ns; j++) print "(ash " odd[i] " " shift[j] ")"
          for (j = 1; j <= no; j++) {
              print "(ash " odd[i] " " odd[j] ")"
              print "(binary-logxor " odd[i] " " odd[j] ")"
          }
      }
      print "(ash 0 536870911)"
      nq = split("\"\"|\"a\"|\"abc\"|\"a b(c)\"|(1 2 3)|(1 . 2)|nil|7|x|#\\a|3/2", seq, "|")
      nx = split("0|1|2|3|4|-1|1/2|3/2|#c(1 2)|nil|x|18446744073709551614|18446744073709551616", at, "|")
      na = split("0|1|2|-1|1/2|3/2|#c(1 2)|nil|x|18446744073709551614", from, "|")
      ne = split("nil|0|1|3|5|5/2|-1|#c(3 2)|x", upto, "|")
      for (i = 1; i <= nq; i++) {
          proper = seq[i] ~ /^"/ || seq[i] == "(1 2 3)" || seq[i] == "nil"
          print "(length " seq[i] ")"
          for (j = 1; j <= nx; j++) print "(char " seq[i] " " at[j] ")"
          for (j = 1; j <= na; j++)
              for (k = 1; k <= ne; k++)
                  if (proper || from[j] != "18446744073709551614")
                      print "(subseq " seq[i] " " from[j] " " upto[k] ")"
          if (proper) print "(subseq " seq[i] " 18446744073709551614 18446744073709551616)"
      }
  }' > $T/prelude.calls
  {
      echo '(in-package "ACL2")'
      echo '(ld "checks/version.lsp")'
      echo "(include-book \"$T/book\")"
      echo '(ld "checks/canon.lsp")'
      echo '(ld "runner/test/expect.lsp")'
      # Guard checking is set again before each set of calls: after the
      # errors of the calls of the book that have no value, ACL2 refuses
      # some calls in program mode that its top level, with guard checking
      # :none, computes.
      for s in book lib arith prelude; do
          echo '(set-guard-checking :none)'
          echo "(rt-expect \"$T/$s.calls\" \"$T/$s\" state)"
      done
      echo '(good-bye)'
  } | acl2 > $T/expect.log 2>&1
  for s in book lib arith prelude
  do
    if [ ! -f $T/$s.expected ]
    then
      : > $T/$s.terms
      : > $T/$s.expected
      : > $T/$s.none
    fi
  done
  check book -p $B.statements $PROG $B.program
  check lib $PROG
  check arith $PROG

  # The prelude.  With -j the runner computes five initial functions
  # directly. The startup library supplies their definitions. These cases
  # use the calls above, then the calls of
  # runner-fast/test/gen.awk on integers of up to 200 bits that are of ash
  # and binary-logxor, with the values that ACL2 gave for them.
  # Without -j a function of the prelude has a value only by its
  # definition in the program text.
  {
    echo '(COMMON-LISP::ASH (COMMON-LISP::QUOTE 1) (COMMON-LISP::QUOTE 3))'
    echo '(ACL2::BINARY-LOGXOR (COMMON-LISP::QUOTE 1) (COMMON-LISP::QUOTE 3))'
    echo '(COMMON-LISP::LENGTH (COMMON-LISP::QUOTE "ab"))'
    echo '(COMMON-LISP::CHAR (COMMON-LISP::QUOTE "ab") (COMMON-LISP::QUOTE 1))'
    echo '(COMMON-LISP::SUBSEQ (COMMON-LISP::QUOTE "abc") (COMMON-LISP::QUOTE 1) (COMMON-LISP::QUOTE COMMON-LISP::NIL))'
  } > $T/defined.in
  printf '8\n2\n2\n#\\b\n"bc"\n' > $T/defined.want
  "$R" $PROG < $T/defined.in > $T/defined.out 2> $T/defined.err \
    && cmp -s $T/defined.out $T/defined.want
  report $? "the library's program text defines each function of the prelude"
  check prelude -j $PROG
  : > $T/large.none
  awk -v set=large -f runner-fast/test/gen.awk | paste - runner-fast/test/expected/large.txt |
      awk -F '	' -v t=$T/large '
          $1 ~ /^\((COMMON-LISP::ASH|ACL2::BINARY-LOGXOR) / {
              print $1 > (t ".terms"); print $2 > (t ".expected") }'
  check large -j $PROG

  # 3. Cases that concern the runner alone.  Each line names the case, the
  #    status the runner must end with, and what it must print.
  echo "(ACL2::RT-DEEP ($Q 1000000))" > $T/case.in
  echo 1000000 > $T/case.want
  case_ok "a recursion a million calls deep" "$(run $T/case.in -p $B.statements $PROG $B.program)" 0 $T/case.want
  awk -v q=$Q 'BEGIN { for (i = 0; i < 1000; i++) printf "(ACL2::BINARY-+ (%s 1) ", q
                       printf "(%s 0)", q; for (i = 0; i < 1000; i++) printf ")"; print "" }' > $T/case.in
  echo 1000 > $T/case.want
  case_ok "a term nested a thousand levels deep" "$(run $T/case.in $PROG)" 0 $T/case.want
  awk -v q=$Q 'BEGIN { for (i = 0; i < 20000; i++) printf "(COMMON-LISP::CAR "
                       printf "(%s 0)", q; for (i = 0; i < 20000; i++) printf ")"; print "" }' > $T/case.in
  case_ok "a term nested twenty thousand levels deep stops" "$(run $T/case.in $PROG)" 2
  awk 'BEGIN { for (i = 0; i < 1000000; i++) printf "("; printf "1"
               for (i = 0; i < 1000000; i++) printf ")"; print "" }' > $T/case.want
  { printf '(%s ' $Q; tr -d '\n' < $T/case.want; echo ')'; } > $T/case.in
  case_ok "a datum nested a million levels deep" "$(run $T/case.in $PROG)" 0 $T/case.want
  awk 'BEGIN { printf "1"; for (i = 1; i < 1000000; i++) printf "0"; print "" }' > $T/big
  N=$(cat $T/big)
  {
      echo "($Q $N)"
      echo "(ACL2::BINARY-+ ($Q $N) ($Q 1))"
      echo "(ACL2::BINARY-* ($Q $N) ($Q 7))"
      echo "(ACL2::UNARY-/ ($Q $N))"
      echo "(COMMON-LISP::EQUAL (ACL2::BINARY-* (ACL2::UNARY-/ ($Q $N)) ($Q $N)) ($Q 1))"
      echo "(ACL2::BINARY-+ ($Q $N) (ACL2::UNARY-- ($Q $N)))"
      echo "(COMMON-LISP::< ($Q $N) (ACL2::BINARY-+ ($Q $N) ($Q 1/2)))"
  } > $T/case.in
  {
      echo "$N"
      echo "$N" | sed 's/0$/1/'
      echo "$N" | sed 's/^1/7/'
      echo "1/$N"
      echo COMMON-LISP::T
      echo 0
      echo COMMON-LISP::T
  } > $T/case.want
  case_ok "numbers of a million digits" "$(run $T/case.in $PROG)" 0 $T/case.want
  echo "(ACL2::RT-DEEP ($Q 100000000))" > $T/case.in
  case_ok "a recursion that exhausts memory stops" "$(run $T/case.in -m 64 -p $B.statements $PROG $B.program)" 3
  echo "(ACL2::MAKE-LIST-AC ($Q 100000000) ($Q 1) ($Q COMMON-LISP::NIL))" > $T/case.in
  case_ok "a list that exhausts memory stops" "$(run $T/case.in -m 64 $PROG)" 3
  bad=0
  for text in '(' '(ACL2::LEN' '#\4' '-0' '01' '2/4' '1/1' '#C(1 0)' '#c(1 2)' 'ACL2::CAR' \
              '|ACL2|::X' '"\41"' 'ACL2::|X|' '()' '(1 . (2))' '(1 . COMMON-LISP::NIL)' \
              'acl2::x' 'NO-SUCH-PACKAGE::X' 'ACL2::X' "($Q)" "($Q 1 2)" \
              "(COMMON-LISP::CAR ($Q 1) ($Q 2))" "((COMMON-LISP::LAMBDA (ACL2::X) ACL2::Y) ($Q 1))" \
              "((COMMON-LISP::LAMBDA (ACL2::X ACL2::X) ACL2::X) ($Q 1) ($Q 2))" "(7 ($Q 1))"; do
      printf '%s\n' "$text" > $T/case.in
      s=$(run $T/case.in $PROG)
      if [ "$s" -ne 2 ]; then bad=1; echo "   not refused: $text (status $s)"; fi
  done
  printf '(defun ACL2::F (ACL2::X) ACL2::Y)\n' > $T/case.program
  echo "(ACL2::F ($Q 1))" > $T/case.in
  s2=$(run $T/case.in $T/case.program)
  printf '(defun COMMON-LISP::CAR (ACL2::X) ACL2::X)\n' > $T/case.program
  s3=$(run $T/case.in $T/case.program)
  [ $bad -eq 0 ] && [ "$s2" -eq 2 ] && [ "$s3" -eq 2 ]
  report $? "text that is not in the format, and terms that are not terms, stop with status 2"
  # With the prelude the functions are called from terms and definitions.
  # Ordinary redefinitions and calls with the wrong arity are errors.
  printf '(defun ACL2::F (ACL2::X) (ACL2::BINARY-+ (COMMON-LISP::ASH ACL2::X (%s 2)) (ACL2::BINARY-LOGXOR ACL2::X (%s 1))))\n' $Q $Q > $T/case.program
  printf '(defun ACL2::G (ACL2::S) (COMMON-LISP::CONS (COMMON-LISP::CHAR ACL2::S (%s 1)) (COMMON-LISP::CONS (COMMON-LISP::LENGTH ACL2::S) (COMMON-LISP::SUBSEQ ACL2::S (%s 1) (%s COMMON-LISP::NIL)))))\n' $Q $Q $Q >> $T/case.program
  {
      echo "(COMMON-LISP::ASH ($Q 1) ($Q 3))"
      echo "(ACL2::F ($Q 5))"
      echo "(ACL2::G ($Q \"abc\"))"
  } > $T/case.in
  case_ok "without -j or the startup library, ASH has no definition" "$(run $T/case.in $T/case.program)" 1
  printf '8\n24\n(#\\b 3 . "bc")\n' > $T/case.want
  case_ok "with -j they are called from a term and from a definition" "$(run $T/case.in -j $T/case.program)" 0 $T/case.want
  # By its definition (ash 0 c) is 0 for every c.  The Lisp under ACL2 does
  # not shift by a count this large, and ACL2 aborts on the call.
  echo "(COMMON-LISP::ASH ($Q 0) ($Q 100000000000000000000))" > $T/case0.in
  echo 0 > $T/case.want
  case_ok "with -j, ash of 0 by a count that ACL2 does not compute is 0" "$(run $T/case0.in -j $T/case.program)" 0 $T/case.want
  printf '(defun COMMON-LISP::ASH (ACL2::I ACL2::C) (%s 77))\n' $Q > $T/redefine.program
  case_ok "a prelude function cannot be redefined by ordinary program text" "$(run $T/case.in -j $T/redefine.program)" 2
  echo "(ACL2::BINARY-LOGXOR ($Q 1))" > $T/case.in
  case_ok "a call of a function of the prelude with one argument stops" "$(run $T/case.in -j $T/case.program)" 2
fi

if want text
then
  # 4. The text of ACL2 Core (spec/formats.md): layout, comments, the bytes
  #    that may stand in a text, bare symbols, and where each form ends.
  #    text_case NAME STATUS PROGRAM INPUT [OUTPUT]: the runner reads the
  #    ground theory, the library's statements and the program text
  #    PROGRAM, then the standard input INPUT, each written by printf '%b';
  #    it must end with STATUS and, if OUTPUT is given, print OUTPUT.  Each
  #    case is kept as $T/text-N.program, .in and .status, for
  #    runner-fast/test.sh.
  rm -f $T/text-*
  ntext=0
  text_case() {
    ntext=$((ntext + 1))
    printf '%b' "$3" > $T/text-$ntext.program
    printf '%b' "$4" > $T/text-$ntext.in
    echo "$2" > $T/text-$ntext.status
    s=$(run $T/text-$ntext.in $T/text-$ntext.program)
    if [ $# -gt 4 ]
    then
      printf '%b' "$5" > $T/case.want
      case_ok "$1" "$s" "$2" $T/case.want
    else
      case_ok "$1" "$s" "$2"
    fi
  }
  F1="(defun ACL2::F (ACL2::X) ACL2::X)"
  G='(encapsulate (((ACL2::G COMMON-LISP::*) ACL2::=> COMMON-LISP::*)) (ACL2::LOCAL (COMMON-LISP::DEFUN ACL2::G (ACL2::X) ACL2::X)))'
  verified='(COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::VERIFY-GUARDS COMMON-LISP::T))'
  text_case "program text and standard input laid out over lines, with comments and no final line feed" 0 \
    "; Program text.\n\n$G\n(defun\n  ; F conses X onto a pair.\n  ACL2::F (ACL2::X)\n  $verified\n  (COMMON-LISP::CONS ACL2::X\n    ($Q (1 .\n      2))))   (defattach ACL2::G ACL2::F) ; G runs F\n\n(defun ACL2::H COMMON-LISP::NIL\n  ($Q (\"a;b\"   ACL2::|c;d|)))" \
    "; Terms.\n\n(ACL2::F ($Q 5)) (ACL2::G\n  ; a comment between data\n  ($Q 6))\n\n\n(ACL2::H) ; the last term, with no line feed after it" \
    "(5 1 . 2)\n(6 1 . 2)\n(\"a;b\" ACL2::|c;d|)\n"
  text_case "empty program text, and standard input of whitespace and comments, have no forms" 0 \
    "" "\n   \n; no term\n\n" ""
  text_case "the word of a form followed by a comment" 0 \
    "$G\n(defun;c\n ACL2::F (ACL2::X) $verified ACL2::X)\n(defattach;c\n ACL2::G ACL2::F)\n" "(ACL2::G ($Q 7))\n" "7\n"
  text_case "two terms with no whitespace between them stop at the second" 2 "" "($Q 1)($Q 2)\n" "1\n"
  text_case "a term that the input ends before it is finished stops" 2 "" "($Q 1)\n($Q 2" "1\n"
  text_case "a ')' after a term stops" 2 "" "($Q 1))\n" "1\n"
  text_case "a tab between data stops" 2 "" "($Q\t1)\n"
  text_case "a tab in a comment between terms stops at the second" 2 "" "($Q 1) ; a\tb\n($Q 2)\n" "1\n"
  text_case "a tab in a comment after the last term stops" 2 "" "($Q 1)\n; a\tb\n" "1\n"
  text_case "a carriage return after a term stops" 2 "" "($Q 1)\r\n" "1\n"
  text_case "a byte above 126 in a comment stops" 2 "" "($Q 1)\n; \0310\n" "1\n"
  text_case "whitespace after '(' stops" 2 "" "( $Q 1)\n"
  text_case "whitespace before ')' stops" 2 "" "($Q 1 )\n"
  text_case "a comment before ')' stops" 2 "" "($Q (1 ; c\n))\n"
  text_case "whitespace other than one space in a complex rational stops" 2 "" "($Q #C(1\n2))\n"
  text_case "a symbol in lower case stops" 2 "" "($Q car)\n"
  text_case "a bare symbol, where no package is current, stops" 2 "" "($Q CAR)\n"
  text_case "a bare symbol between bars, where no package is current, stops" 2 "" "($Q |a b|)\n"
  text_case "a bare symbol as a function, where no package is current, stops" 2 "" "(CAR ($Q (1)))\n"
  text_case "a bare symbol between bars that need none stops" 2 "" "($Q |CAR|)\n"
  for x in 007 -0 2/4 +5 1. 1.5 1E2 1A _1 ^1 1+ . ..
  do
    text_case "the run $x, which looks like a number or is made only of dots, stops" 2 "" "($Q $x)\n"
  done
  text_case "a run of dots in a list stops" 2 "" "($Q (ACL2::A .. ACL2::B))\n"
  text_case "a '.' at the end of a list stops" 2 "" "($Q (ACL2::A .))\n"
  text_case "a '.' at the start of a list stops" 2 "" "($Q (. ACL2::A))\n"
  text_case "'#|' stops" 2 "" "($Q #|ACL2::A|#)\n"
  text_case "two forms of program text with no whitespace between them stop" 2 \
    "$F1(defattach ACL2::G ACL2::F)\n" "($Q 1)\n"
  text_case "a form of program text that the text ends before it is finished stops" 2 \
    "$F1\n(defattach ACL2::G ACL2::F" "($Q 1)\n"
  text_case "a tab in a comment of program text stops" 2 "; a\tb\n$F1\n" "($Q 1)\n"
  text_case "a tab in a comment at the end of program text stops" 2 "$F1\n; a\tb" "($Q 1)\n"
  text_case "a carriage return in program text stops" 2 "$F1\r\n" "($Q 1)\n"
  text_case "an atom between forms of program text stops" 2 "$F1\nACL2::X\n" "($Q 1)\n"
  text_case "whitespace before the ')' of a form of program text stops" 2 \
    "(defattach ACL2::G ACL2::F )\n" "($Q 1)\n"
  text_case "a bare function name stops when the text is read" 2 \
    "(defun F (ACL2::X) ACL2::X)\n" "($Q 1)\n"
  text_case "a bare symbol in a body stops when the function is first called" 2 \
    "(defun ACL2::F (ACL2::X) (CAR ACL2::X))\n" "($Q 1)\n(ACL2::F ($Q (1)))\n" "1\n"
  s=$(run $T/text-$ntext.in -l $T/text-$ntext.program)
  case_ok "with -l, a bare symbol in a body stops when the text is read" "$s" 2
  # Strings, names between bars and characters: every byte stands for
  # itself, but the escapes \" and \\ in a string and \| and \\ between
  # bars; a character is #\ and its byte.
  text_case "strings with escapes and with ';', '|' and '(' as themselves" 0 "" \
    '('"$Q"' "a\\"b\\\\c;d|e(")\n' '"a\\"b\\\\c;d|e("\n'
  text_case "a string holding a line feed, a tab, a return, a zero and the byte 200" 0 "" \
    '('"$Q"' "a\nb\tc\rd\0e\0310")\n' '"a\nb\tc\rd\0e\0310"\n'
  text_case "characters, each #\\ and its byte" 0 "" \
    '('"$Q"' (#\\  #\\( #\\) #\; #\\" #\\| #\\\\ #\\\n #\\\t #\\\0 #\\\0377))\n' \
    '(#\\  #\\( #\\) #\; #\\" #\\| #\\\\ #\\\n #\\\t #\\\0 #\\\0377)\n'
  text_case "a name between bars with escapes and a space" 0 "" \
    '('"$Q"' ACL2::|a\\|b\\\\c d|)\n' 'ACL2::|a\\|b\\\\c d|\n'
  text_case "a needless escape in a string stops" 2 "" '('"$Q"' "a\\qb")\n'
  text_case "a backslash before a digit in a string stops" 2 "" '('"$Q"' "\\22")\n'
  text_case "a needless escape between bars stops" 2 "" '('"$Q"' ACL2::|a\\qb|)\n'
  text_case "a character followed by another byte stops" 2 "" '('"$Q"' #\\41)\n'
  text_case "a character by its name stops" 2 "" '('"$Q"' #\\Space)\n'
  # The statement (in-package NAME) sets the current package for the
  # forms after it in its text; each text begins with none.
  text_case "in-package on standard input, and bare symbols after it" 0 "" \
    '(in-package "ACL2")\n(QUOTE (X CAR . 5)) (BINARY-+ (QUOTE 1) (QUOTE 2))\n(in-package "COMMON-LISP") (QUOTE (X CAR))\n(in-package "ACL2")' \
    '(ACL2::X COMMON-LISP::CAR . 5)\n3\n(COMMON-LISP::X COMMON-LISP::CAR)\n'
  text_case "a definition is read in the package in force at its event" 0 \
    '(defpkg "BOYMOO-RUNNER-CONTEXT" (COMMON-LISP::QUOTE (COMMON-LISP::CDR COMMON-LISP::CONS COMMON-LISP::CONSP COMMON-LISP::DEFUN COMMON-LISP::IF COMMON-LISP::QUOTE)))\n(in-package "ACL2")\n(defun F (X) (CONS X (QUOTE Y)))\n(in-package "BOYMOO-RUNNER-CONTEXT")\n(ACL2::mutual-recursion (COMMON-LISP::DEFUN G (X) (IF (CONSP X) (H (CDR X)) (ACL2::F X))) (COMMON-LISP::DEFUN H (X) (IF (CONSP X) (G (CDR X)) (CONS (QUOTE Y) X))))\n' \
    '(BOYMOO-RUNNER-CONTEXT::G ('"$Q"' 5))\n(BOYMOO-RUNNER-CONTEXT::H ('"$Q"' 6))\n(BOYMOO-RUNNER-CONTEXT::G ('"$Q"' (0 . 6)))\n' \
    '(5 . ACL2::Y)\n(BOYMOO-RUNNER-CONTEXT::Y . 6)\n(BOYMOO-RUNNER-CONTEXT::Y . 6)\n'
  s=$(run $T/text-$ntext.in -l $T/text-$ntext.program)
  case_ok "with -l, the same" "$s" 0 $T/case.want
  text_case "MV returns its values in order and preserves a quoted MV" 0 \
    '(defun ACL2::F (ACL2::X ACL2::STATE) (COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::STOBJS ACL2::STATE KEYWORD::VERIFY-GUARDS COMMON-LISP::NIL)) (ACL2::MV ACL2::X (COMMON-LISP::QUOTE (ACL2::MV ACL2::X)) ACL2::STATE))\n' \
    '(ACL2::F ('"$Q"' 1) ('"$Q"' 2))\n' \
    '(1 (ACL2::MV ACL2::X) 2)\n'
  text_case "native STATE bindings retain the surrounding variables" 0 \
    '(defun ACL2::F (ACL2::X ACL2::STATE)
  (COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::STOBJS ACL2::STATE KEYWORD::VERIFY-GUARDS COMMON-LISP::NIL))
  (ACL2::MV ACL2::X (COMMON-LISP::QUOTE "unused") ACL2::STATE))
(defun ACL2::G (ACL2::STATE)
  (COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::STOBJS ACL2::STATE KEYWORD::VERIFY-GUARDS COMMON-LISP::NIL))
  ACL2::STATE)
(defun ACL2::H (ACL2::X ACL2::STATE)
  (COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::STOBJS ACL2::STATE KEYWORD::VERIFY-GUARDS COMMON-LISP::NIL))
  (ACL2::MV-LET (ACL2::V ACL2::UNUSED ACL2::STATE)
    (COMMON-LISP::LET ((ACL2::STATE (ACL2::G ACL2::STATE))) (ACL2::F ACL2::X ACL2::STATE))
    (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::UNUSED) (COMMON-LISP::IGNORABLE ACL2::V ACL2::STATE))
    (ACL2::MV (COMMON-LISP::CONS ACL2::V ACL2::X) ACL2::STATE)))
' \
    '(ACL2::H ('"$Q"' 1) ('"$Q"' 2))\n' \
    '((1 . 1) 2)\n'
  text_case "standard input does not take the current package of program text" 2 \
    '(in-package "ACL2")\n' '('"$Q"' X)\n'
  text_case "in-package of a package that is not declared stops" 2 "" '(in-package "NO-SUCH-PACKAGE")\n('"$Q"' 1)\n'
  text_case "in-package of a datum that is not a string stops" 2 "" '(in-package ACL2::X)\n'
  text_case "in-package with two data stops" 2 "" '(in-package "ACL2" "ACL2")\n'
  text_case "in-package of a package that is not declared, after a term, stops" 2 "" \
    '('"$Q"' 1) (in-package "NO-SUCH-PACKAGE")\n' '1\n'
  text_case "in-package of a package that is not declared, in program text, stops" 2 \
    '(in-package "NO-SUCH-PACKAGE")\n' '('"$Q"' 1)\n'
  text_case "a literal symbol of a hidden package stops while loading the program" 2 \
    "(defpkg \"BOYMOO-HIDDEN\" ($Q COMMON-LISP::NIL) COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)\n(defun ACL2::F COMMON-LISP::NIL ($Q BOYMOO-HIDDEN::X))\n" \
    '('"$Q"' 1)\n' ""
  grep -q 'a symbol of a hidden package' $T/case.err
  report $? "the stop names the hidden package restriction"
  text_case "a lower-case Latin-1 byte in a package name stops" 2 \
    "(defpkg \"BOYMOO-\0351\" ($Q COMMON-LISP::NIL))\n" "($Q 1)\n"
  text_case "a Latin-1 division sign has no case" 0 \
    "(defpkg \"BOYMOO-\0367\" ($Q COMMON-LISP::NIL))\n" \
    "($Q |BOYMOO-\0367|::X)\n" '|BOYMOO-\0367|::X\n'
  text_case "the LISP package name is reserved" 2 \
    "(defpkg \"LISP\" ($Q COMMON-LISP::NIL))\n" "($Q 1)\n"
  text_case "the ACL2_*1*_ package name prefix is reserved" 2 \
    "(defpkg \"ACL2_*1*_PROBE\" ($Q COMMON-LISP::NIL))\n" "($Q 1)\n"
  # A stop names the line on which the form in error begins.
  text_case "an error in a form of program text" 2 \
    "$F1\n\n; G\n(defun\n  ACL2::G (ACL2::X)\n  (ACL2::BINARY-+ ACL2::X ACL2::y))\n" "(ACL2::G ($Q 1))\n"
  grep -q "text-$ntext.program, line 4: " $T/case.err
  report $? "the stop names line 4, where the form in error begins"
  text_case "an error in a term of standard input" 2 "" "($Q 1)\n\n(ACL2::BINARY-+\n  ($Q 1)\n  ($Q x))\n" "1\n"
  grep -q "standard input, line 3: " $T/case.err
  report $? "the stop names line 3, where the term in error begins"
  # The ground theory and statements (-p) are read with the same rules.
  printf '%b' '; Packages.\n(in-package "ACL2")\n(defpkg "P"\n  (COMMON-LISP::QUOTE (CAR ; imported\n   CDR)))\n(defpkg "H" (COMMON-LISP::QUOTE NIL) NIL NIL T)\n(defthm X\n  (QUOTE 1) KEYWORD::RULE-CLASSES NIL)' > $T/text.packages
  echo "(ACL2::PKG-IMPORTS ($Q \"P\"))" > $T/case.in
  echo '(COMMON-LISP::CAR COMMON-LISP::CDR)' > $T/case.want
  s=$(run $T/case.in -p $T/text.packages $T/text-1.program)
  case_ok "statements laid out over lines, with comments, in-package and no final line feed" "$s" 0 $T/case.want
  echo '(in-package "H")' > $T/case.program
  echo "($Q 1)" > $T/case.in
  s=$(run $T/case.in -p $T/text.packages $T/case.program)
  case_ok "in-package of a hidden package stops" "$s" 2

  # 5. Every definition of the library's program text, and of the program
  #    text of each book that export/run.sh has exported, is read and
  #    compiled (the option -l).
  echo "($Q 1)" > $T/case.in
  case_ok "every definition of the library compiles" "$(run $T/case.in -l $PROG)" 0
  case_ok "every definition of the library compiles after the prelude" "$(run $T/case.in -l -j $PROG)" 0
fi

if want books
then
  if [ -f build/export/books.list ]
  then
    echo "($Q 1)" > $T/case.in
    n=0
    line=0
    bad=0
    while read -r b
    do
      line=$((line + 1))
      [ $(((line - 1) % slice_n + 1)) -eq "$slice_i" ] || continue
      f=build/export/books/$b
      [ -f $f.program ] || continue
      n=$((n + 1))
      s=$(run $T/case.in -l -p $f.statements $PROG $f.program)
      if [ "$s" -ne 0 ]
      then
        bad=1
        echo "   $b: $(head -n 1 $T/case.err | cut -c 1-200)"
      fi
    done < build/export/books.list
    if [ "$slice" = 1/1 ]
    then
      report $bad "every definition of the program text of the $n exported books compiles"
    else
      report $bad "every definition of the program text of the $n exported books of slice $slice compiles"
    fi
  elif [ "$part" = books ]
  then
    report 1 "the exported books: build/export/books.list, which export/run.sh writes, is missing"
  fi
fi

if [ $status -eq 0 ]; then echo "all runner tests passed"; else echo "some runner tests failed"; fi
exit $status
