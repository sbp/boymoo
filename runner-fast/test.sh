#!/bin/sh
# The tests of the fast runner.  Run from the root of the repository:
#
#     sh runner-fast/test.sh
#
# The reference runner is the judge: on every input below, the fast
# runner must give the same standard output and the same exit status.
# It builds build/runner-fast/boymoo-run-fast and, if it is not up to
# date, build/runner/boymoo-run, and it reads, as they stand, files that
# other commands of the repository write, which must have been run
# first:
#
#   - sh export/run.sh (or sh runner/test.sh): build/export/library.*;
#   - sh runner/test.sh: the cases of build/runner/test/ and the exported
#     book of runner/test/book.lisp, under build/export/books/;
# The checker cases use the Core sources listed by checker/build.sh.
#
# It needs make, cc and the POSIX tools that runner/test.sh uses,
# and not ACL2.  It compares the two runners on: (a) the reference
# runner's own cases, those that runner/test.sh wrote, each line of a
# .none file run alone, among them the calls of the five functions of the
# prelude, under -j, and its cases of deep recursion, deep nesting, large
# numbers, exhaustion of memory, text that is not in the format, -l, the
# prelude, and the text of ACL2 Core, its layout, comments, bytes and bare
# symbols; (b) 20,000 calls of the arithmetic primitives; (c) 10,000
# calls of functions of the library on strings and integers, and 12 calls
# of functions that loop over the quotient and string-append while memory
# is collected; (d) the checker, on every case of checker/cases/ and
# checker-js/cases/, and its reader of the forms of its inputs on texts
# of several kinds; (e) a recursion ten million calls deep, which goes
# past the fast runner's C stack and is finished by its interpreter.
#
# runner-fast/test/gen.awk writes the calls of (b) and (c), the same on
# every run.
#
# It writes into build/runner-fast/test/, with a cache of compiled code of
# its own there, prints one line for each set, and ends with "all fast
# runner tests passed" or "some fast runner tests failed".

F=build/runner-fast/boymoo-run-fast
R=build/runner/boymoo-run
T=build/runner-fast/test
make -f runner-fast/Makefile > /dev/null || exit 1
make -f runner/Makefile > /dev/null || exit 1
BOYMOO_FAST_CACHE=$T/cache
export BOYMOO_FAST_CACHE
unset BOYMOO_FAST BOYMOO_FAST_NOINLINE BOYMOO_FAST_VERBOSE BOYMOO_FAST_KEEP \
      BOYMOO_FAST_NAMES BOYMOO_FAST_ROOT
mkdir -p $T

RT=build/runner/test
B=build/export/books/build/runner/test/book
for f in build/export/library.program \
         $RT/facts.terms $RT/facts.none $RT/facts.packages $RT/edge.terms $RT/edge.none \
         $RT/book.terms $RT/book.none $RT/lib.terms $RT/lib.none $RT/arith.terms $RT/arith.none \
         $RT/prelude.terms $RT/prelude.none $RT/large.terms $RT/large.none \
         $RT/text-1.program $RT/text-1.in $RT/text-1.status $B.statements $B.program; do
    if [ ! -f $f ]; then
        echo "runner-fast/test.sh: no $f. Run sh runner/test.sh first." >&2
        exit 1
    fi
done
PROG="-w build/export/library.program"

status=0
report() {
    if [ "$1" -eq 0 ]; then echo "ok $2"; else echo "FAIL $2"; status=1; fi
}

# same INPUT ARGS...: runs both runners on INPUT; 0 if they give the same
# output and status, which is left in $rs.
same() {
    in=$1
    shift
    "$R" "$@" < "$in" > $T/ref.out 2> $T/ref.err
    rs=$?
    "$F" "$@" < "$in" > $T/fast.out 2> $T/fast.err
    fs=$?
    if [ $rs -eq $fs ] && cmp -s $T/ref.out $T/fast.out; then
        return 0
    fi
    echo "   different on $in: status $rs and $fs; $(head -n 1 $T/fast.err | cut -c 1-200)"
    return 1
}

# (a) The reference runner's cases.  set_ NAME ARGS...: NAME.terms
# whole, then each line of NAME.none alone.
set_() {
    name=$1
    shift
    same $RT/$name.terms "$@"
    ok=$?
    n=0
    while read -r term; do
        printf '%s\n' "$term" > $T/one.in
        same $T/one.in "$@" || { ok=1; echo "   on: $term"; }
        n=$((n + 1))
    done < $RT/$name.none
    report $ok "$name: $name.terms ($(grep -c . < $RT/$name.terms) lines) whole and $name.none ($n lines) each line alone, the same on both runners"
}
set_ facts -p $RT/facts.packages $PROG
set_ edge $PROG
set_ book -p $B.statements $PROG $B.program
set_ lib $PROG
set_ arith $PROG
set_ prelude -j $PROG
set_ large -j $PROG

# case NAME ARGS...: both runners on $T/case.in.
case_() {
    name=$1
    shift
    same $T/case.in "$@"
    report $? "$name: the same on both runners (status $rs)"
}
Q='COMMON-LISP::QUOTE'
echo "(ACL2::RT-DEEP ($Q 1000000))" > $T/case.in
case_ "a recursion a million calls deep" -p $B.statements $PROG $B.program
awk -v q=$Q 'BEGIN { for (i = 0; i < 1000; i++) printf "(ACL2::BINARY-+ (%s 1) ", q
                     printf "(%s 0)", q; for (i = 0; i < 1000; i++) printf ")"; print "" }' > $T/case.in
case_ "a term nested a thousand levels deep" $PROG
awk -v q=$Q 'BEGIN { for (i = 0; i < 20000; i++) printf "(COMMON-LISP::CAR "
                     printf "(%s 0)", q; for (i = 0; i < 20000; i++) printf ")"; print "" }' > $T/case.in
case_ "a term nested twenty thousand levels deep" $PROG
awk -v q=$Q 'BEGIN { printf "(%s ", q; for (i = 0; i < 1000000; i++) printf "("; printf "1"
                     for (i = 0; i < 1000000; i++) printf ")"; print ")" }' > $T/case.in
case_ "a datum nested a million levels deep" $PROG
N=$(awk 'BEGIN { printf "1"; for (i = 1; i < 1000000; i++) printf "0"; print "" }')
{
    echo "($Q $N)"
    echo "(ACL2::BINARY-+ ($Q $N) ($Q 1))"
    echo "(ACL2::BINARY-* ($Q $N) ($Q 7))"
    echo "(ACL2::UNARY-/ ($Q $N))"
    echo "(COMMON-LISP::EQUAL (ACL2::BINARY-* (ACL2::UNARY-/ ($Q $N)) ($Q $N)) ($Q 1))"
    echo "(ACL2::BINARY-+ ($Q $N) (ACL2::UNARY-- ($Q $N)))"
    echo "(COMMON-LISP::< ($Q $N) (ACL2::BINARY-+ ($Q $N) ($Q 1/2)))"
} > $T/case.in
case_ "numbers of a million digits" $PROG
echo "(ACL2::RT-DEEP ($Q 100000000))" > $T/case.in
case_ "a recursion that exhausts memory under -m 64" -m 64 -p $B.statements $PROG $B.program
echo "(ACL2::MAKE-LIST-AC ($Q 100000000) ($Q 1) ($Q COMMON-LISP::NIL))" > $T/case.in
case_ "a list that exhausts memory under -m 64" -m 64 $PROG
ok=0
n=0
for text in '(' '(ACL2::LEN' '#\4' '-0' '01' '2/4' '1/1' '#C(1 0)' '#c(1 2)' 'ACL2::CAR' \
            '|ACL2|::X' '"\41"' 'ACL2::|X|' '()' '(1 . (2))' '(1 . COMMON-LISP::NIL)' \
            'acl2::x' 'NO-SUCH-PACKAGE::X' 'ACL2::X' "($Q)" "($Q 1 2)" \
            "(COMMON-LISP::CAR ($Q 1) ($Q 2))" "((COMMON-LISP::LAMBDA (ACL2::X) ACL2::Y) ($Q 1))" \
            "((COMMON-LISP::LAMBDA (ACL2::X ACL2::X) ACL2::X) ($Q 1) ($Q 2))" "(7 ($Q 1))"; do
    printf '%s\n' "$text" > $T/case.in
    same $T/case.in $PROG || { ok=1; echo "   on: $text"; }
    n=$((n + 1))
done
report $ok "$n texts that are not in the format or terms that are not terms: the same on both runners"
# The cases of the text of ACL2 Core that runner/test.sh wrote: each a
# program text, a standard input and the status the reference runner
# must end with.
ok=0
n=0
for p in $RT/text-*.program
do
  c=${p%.program}
  same $c.in $p && [ $rs -eq "$(cat $c.status)" ] \
    || {
      ok=1
      echo "   on: $c"
    }
  n=$((n + 1))
done
report $ok "$n cases of the layout, comments, bytes and bare symbols of the text: the same on both runners"
printf '(defun ACL2::F (ACL2::X) ACL2::X)' > $T/case.program
echo "($Q 1)" > $T/case.in
case_ "program text with no newline at its end" $T/case.program
printf '(defun ACL2::F (ACL2::X) ACL2::Y)\n' > $T/case.program
printf "($Q 5)\n(ACL2::F ($Q 1))\n($Q 6)\n" > $T/case.in
case_ "a variable not bound in a definition, called after a value" $T/case.program
printf '(defun COMMON-LISP::CAR (ACL2::X) ACL2::X)\n' > $T/case.program
case_ "a definition of a primitive" $T/case.program
echo "($Q 1)" > $T/case.in
case_ "-l: every definition of the library" -l $PROG
case_ "-l -j: every definition of the library, with the prelude" -l -j $PROG
# The prelude from a term and from a compiled definition. An ordinary
# redefinition of a prelude function is rejected.
printf '(defun ACL2::F (ACL2::X) (ACL2::BINARY-+ (COMMON-LISP::ASH ACL2::X (%s 2)) (ACL2::BINARY-LOGXOR ACL2::X (%s 1))))\n' $Q $Q > $T/case.program
printf '(defun ACL2::G (ACL2::S) (COMMON-LISP::CONS (COMMON-LISP::CHAR ACL2::S (%s 1)) (COMMON-LISP::CONS (COMMON-LISP::LENGTH ACL2::S) (COMMON-LISP::SUBSEQ ACL2::S (%s 1) (%s COMMON-LISP::NIL)))))\n' $Q $Q $Q >> $T/case.program
printf "(COMMON-LISP::ASH ($Q 1) ($Q 3))\n(ACL2::F ($Q 5))\n(ACL2::G ($Q \"abc\"))\n" > $T/case.in
case_ "the functions of the prelude without -j" $T/case.program
case_ "the functions of the prelude with -j" -j $T/case.program
printf '(defun COMMON-LISP::ASH (ACL2::I ACL2::C) (%s 77))\n' $Q >> $T/case.program
same $T/case.in -j $T/case.program && [ "$rs" -eq 2 ]
report $? "both runners reject the ordinary redefinition of ASH"

# (b) The arithmetic primitives near the edges of the paths in machine
#     words.  Every call has a value, so the status must be 0.
awk -v set=arith -f runner-fast/test/gen.awk > $T/arith.in || exit 1
same $T/arith.in $PROG && [ $rs -eq 0 ]
report $? "$(grep -c . < $T/arith.in) calls of the arithmetic primitives: the same on both runners (status $rs)"

# (c) Calls of functions of the library on strings and integers, on which
#     the definitions finish quickly: 10,000 calls, every one of which has
#     a value, so the status must be 0.  Then 12 calls of functions of the
#     library that call the quotient or string-append again and again
#     while they hold data of their own, so that memory is collected
#     inside compiled code many times.
awk -v set=library -f runner-fast/test/gen.awk > $T/library.in || exit 1
same $T/library.in $PROG && [ $rs -eq 0 ]
report $? "$(grep -c . < $T/library.in) calls of functions of the library on strings and integers: the same on both runners (status $rs)"
awk -v set=loop -f runner-fast/test/gen.awk > $T/loop.in || exit 1
same $T/loop.in $PROG && [ $rs -eq 0 ]
report $? "$(grep -c . < $T/loop.in) calls of functions of the library that loop over the quotient and string-append: the same on both runners (status $rs)"

# (d) The checker on both runners, using the same frames and source list.
. checker/verdict.sh
. compiler/frame.sh
. compiler/target.sh
checker_sources=$(sh checker/build.sh --sources) || exit 1
frame_field spec/ground.txt > "$T/ground.frame" || exit 1
n=0
ok=0
for d in checker/cases/*/ checker-js/cases/*/; do
    [ -f "${d}verdict.txt" ] || continue
    {
        cat "$T/ground.frame" &&
        frame_field "${d}library.txt" &&
        frame_field "${d}statements.txt" &&
        frame_field "${d}proofs.txt" &&
        frame_field "${d}library-proofs.txt"
    } > "$T/check.frame" || exit 1
    if ! IFS= read -r expected_verdict < "${d}verdict.txt" ||
       [ -z "$expected_verdict" ] ||
       ! RUNNER=$R sh checker/reference.sh "$T/check.frame" > "$T/ref.out" ||
       ! RUNNER=$F sh checker/reference.sh "$T/check.frame" > "$T/fast.out" ||
       ! verdict_matches "${d}verdict.txt" "$T/ref.out" ||
       ! verdict_matches "${d}verdict.txt" "$T/fast.out"; then
        printf '   different checker verdict on %s\n' "$d"
        ok=1
    fi
    n=$((n + 1))
done
report $ok "the checker on $n cases of checker/cases/ and checker-js/cases/: the same on both runners"

# The native event reader sees exhaustion, a complete form without a
# final line feed, mixed layout, and bytes outside the event grammar.
mkdir -p "$T/lines"
: > "$T/lines/empty"
printf '(defun ACL2::RT-ID (ACL2::X) ACL2::X)' > "$T/lines/one"
printf '\n\n; c\n (defun ACL2::RT-ID\n  (ACL2::X) ACL2::X)\n' > "$T/lines/mixed"
printf '\n\n' > "$T/lines/feeds"
i=0
while [ "$i" -lt 256 ]; do
    printf '%b' "\\0$(printf '%03o' "$i")"
    i=$((i + 1))
done > "$T/lines/bytes"
for f in empty one mixed feeds bytes
do
    printf '(BOYMOO-CHECKER::READ-NEXT-FORM (COMMON-LISP::CONS '
    quote "$T/lines/$f" || exit 1
    printf ' (COMMON-LISP::CONS (%s 0) (%s %s))) (%s 0) (%s COMMON-LISP::NIL) ' \
        "$Q" "$Q" "$(wc -c < "$T/lines/$f")" "$Q" "$Q"
    printf '(BOYMOO-CHECKER::WORLD-PACKAGES (BOYMOO-CHECKER::INITIAL-WORLD)) (%s KEYWORD::EVENT))\n' "$Q"
done > "$T/lines.in"
cat > "$T/lines.expected" <<'EOF'
COMMON-LISP::T
((KEYWORD::DEFUN ACL2::RT-ID (ACL2::X) ACL2::X) 37)
((KEYWORD::DEFUN ACL2::RT-ID (ACL2::X) ACL2::X) 46)
COMMON-LISP::T
COMMON-LISP::NIL
EOF
# The source list has one space-free path per line.
# shellcheck disable=SC2086
same "$T/lines.in" -j -m "${RUNNER_MEGABYTES:-3072}" -p $checker_sources &&
    [ "$rs" -eq 0 ] && cmp -s "$T/lines.expected" "$T/ref.out"
report $? "the checker's event reader on five texts: both runners give the expected results"

# (e) A recursion deeper than the fast runner's C stack holds.
echo "(ACL2::RT-DEEP ($Q 10000000))" > $T/case.in
echo 10000000 > $T/case.want
same $T/case.in -p $B.statements $PROG $B.program && cmp -s $T/fast.out $T/case.want
report $? "a recursion ten million calls deep: 10000000 on both runners"

if [ $status -eq 0 ]; then echo "all fast runner tests passed"; else echo "some fast runner tests failed"; fi
exit $status
