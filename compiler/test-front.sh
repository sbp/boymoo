#!/bin/sh
set -eu
export LC_ALL=C

# With no argument, the compiled compiler, build/compiler/compiler-2,
# compiles each case; with --reference, the compiler on the reference
# runner, compiler/compile.sh; and with an argument that names another
# compiled compiler, that executable. With RUNNER set in the environment,
# the reference runner is that runner in place of build/runner/boymoo-run.
# With -s I/N it runs only the cases numbered I, I + N, I + 2N and so on,
# counted from 1 in the order below, so that N runs, with I from 1 to N, run
# each case once between them. It keeps its files in a new directory under
# build/compiler, or under BOYMOO_SCRATCH if that is set.
usage() {
    printf 'Usage: sh compiler/test-front.sh [-s I/N] [--reference | COMPILER]\n' >&2
    exit 2
}
slice=1/1
if [ "${1-}" = -s ]
then
  [ "$#" -ge 2 ] || usage
  slice=$2
  shift 2
fi
printf '%s\n' "$slice" | grep -q -x -E '[1-9][0-9]*/[1-9][0-9]*' || usage
slice_i=${slice%/*}
slice_n=${slice#*/}
[ "$slice_i" -le "$slice_n" ] || usage
[ "$#" -le 1 ] || usage
case ${1-} in
    '') compiler=build/compiler/compiler-2 ;;
    --reference) compiler= ;;
    -*) usage ;;
    */*) compiler=$1 ;;
    *) compiler=./$1 ;;
esac

runner=${RUNNER:-build/runner/boymoo-run}
export RUNNER="$runner"
. compiler/decode.sh
. compiler/target.sh
need_machine_target compiler/test-front.sh

work=${BOYMOO_SCRATCH:-build/compiler}
mkdir -p "$work"
dir=$(mktemp -d "${work%/}/front.XXXXXX")
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM

# Counts the cases, and succeeds when the case just counted is one that
# this run takes.
cases=0
mine() {
  cases=$((cases + 1))
  [ $(((cases - 1) % slice_n + 1)) -eq "$slice_i" ]
}

# The target setting that begins each input the compiler compiles.
target_statement "$machine" > "$dir/target.input"

cat > "$dir/quote-formal.program" <<'EOF'
(defun ACL2::MAIN (COMMON-LISP::QUOTE) (COMMON-LISP::CAR (COMMON-LISP::CONS COMMON-LISP::QUOTE (COMMON-LISP::QUOTE "tail"))))
EOF

cat > "$dir/package-repeat.packages" <<'EOF'
(defpkg "EXAMPLE" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)) COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)
(defpkg "EXAMPLE" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)))
(defpkg "EXAMPLE" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)))
EOF
cat > "$dir/package-repeat.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::X)) (ACL2::SYMBOL-PACKAGE-NAME (COMMON-LISP::QUOTE EXAMPLE::X)))
EOF

cat > "$dir/undefined-entry.packages" <<'EOF'
(encapsulate (((ACL2::MAIN COMMON-LISP::*) ACL2::=> COMMON-LISP::*))
 (ACL2::LOCAL (COMMON-LISP::DEFUN ACL2::MAIN (ACL2::X)
              (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::X)) COMMON-LISP::NIL)))
EOF
: > "$dir/undefined-entry.program"

cat > "$dir/imported-spelling.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE ACL2::CAR))
EOF
cat > "$dir/printable-escape.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE "a\a"))
EOF
cat > "$dir/duplicate-lambda-formal.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) ((COMMON-LISP::LAMBDA (ACL2::Y ACL2::Y) ACL2::Y) ACL2::X (COMMON-LISP::QUOTE "second")))
EOF
cat > "$dir/ampersand-formal.program" <<'EOF'
(defun ACL2::MAIN (ACL2::&) ACL2::&)
EOF
cat > "$dir/attachment-to-if.program" <<'EOF'
(defattach ACL2::SELECT COMMON-LISP::IF)
(defun ACL2::MAIN (ACL2::X) (ACL2::SELECT ACL2::X ACL2::X ACL2::X))
EOF

check() {
    mine || return 0
    name=$1
    expected=$2
    packages=$dir/$name.packages
    program=$dir/$name.program
    [ -f "$packages" ] || : > "$packages"

    runner_status=0
    printf '(ACL2::MAIN (COMMON-LISP::QUOTE "correct"))\n' |
        "$runner" -l -j -w bootstrap/startup-library.lisp -p "$packages" "$program" \
            > "$dir/runner.out" 2> "$dir/runner.err" || runner_status=$?
    printf '%s runner status %s\n' "$name" "$runner_status"
    cat "$dir/runner.err"
    [ "$runner_status" -eq "$expected" ]
    if [ "$expected" -eq 2 ]; then
        grep -Fq "$3" "$dir/runner.err"
    fi

    cat "$dir/target.input" "$packages" "$program" > "$dir/input"
    entry_statement ACL2::MAIN >> "$dir/input"

    compiler_status=0
    if [ -n "$compiler" ]; then
        "$compiler" < "$dir/input" > "$dir/executable" 2> "$dir/compiler.err" ||
            compiler_status=$?
    else
        sh compiler/compile.sh "$dir/input" > "$dir/executable" 2> "$dir/compiler.err" ||
            compiler_status=$?
    fi
    printf '%s compiler status %s\n' "$name" "$compiler_status"
    cat "$dir/compiler.err"
    if [ "$expected" -eq 2 ]; then
        [ "$compiler_status" -eq 1 ]
        [ ! -s "$dir/executable" ]
        [ ! -s "$dir/runner.out" ]
        return
    fi

    [ "$compiler_status" -eq 0 ]
    chmod +x "$dir/executable"
    executable_status=0
    printf correct | "$dir/executable" > "$dir/executable.out" 2> "$dir/executable.err" ||
        executable_status=$?
    printf '%s executable status %s\n' "$name" "$executable_status"
    cat "$dir/executable.err"
    [ "$executable_status" -eq "$runner_status" ]
    if [ "$expected" -eq 0 ]; then
        decode_string "$dir/runner.out" > "$dir/runner.bytes"
        cmp "$dir/executable.out" "$dir/runner.bytes"
        cat "$dir/runner.out"
    else
        cmp "$dir/executable.out" "$dir/runner.out"
        sed 's/^boymoo-run: standard input, line 1: //' "$dir/runner.err" > "$dir/stop"
        cmp "$dir/executable.err" "$dir/stop"
    fi
}

check quote-formal 0
check package-repeat 0
check undefined-entry 1
check imported-spelling 2 'a symbol that does not exist, since its package imports one of that name'
check printable-escape 2 "a '\\' in a string or a name between bars that escapes neither its closing byte nor '\\'"
check duplicate-lambda-formal 2 'not a term: ((COMMON-LISP::LAMBDA (ACL2::Y ACL2::Y)'
check ampersand-formal 2 'not in the format: a definition'
check attachment-to-if 2 'not in the format: an attach form'

cat > "$dir/multiple-values.program" <<'EOF'
(defun ACL2::BM-VALUES (ACL2::X)
  (ACL2::MV ACL2::X (COMMON-LISP::QUOTE "second") (COMMON-LISP::QUOTE (ACL2::MV ACL2::X))))
(defun ACL2::MAIN (ACL2::MV)
  (ACL2::MV-LET (ACL2::A ACL2::B ACL2::C) (ACL2::BM-VALUES ACL2::MV)
    (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::A) (COMMON-LISP::IGNORABLE ACL2::B ACL2::C))
    (COMMON-LISP::IF (COMMON-LISP::EQUAL ACL2::C (COMMON-LISP::QUOTE (ACL2::MV ACL2::X)))
        (COMMON-LISP::CDR (COMMON-LISP::CONS ACL2::B ACL2::MV))
        (COMMON-LISP::QUOTE "changed quotation"))))
EOF
check multiple-values 0

printf '(defpkg "BOYMOO-lower" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n' > "$dir/lowercase-package.program"
check lowercase-package 2 "a package's name must be in upper case"
printf '(defpkg "BOYMOO-\351" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n' > "$dir/lowercase-package-byte.program"
check lowercase-package-byte 2 "a package's name must be in upper case"
printf '(defpkg "LISP" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n' > "$dir/reserved-package.program"
check reserved-package 2 "a package's name is reserved by ACL2"
printf '(defpkg "ACL2_*1*_PROBE" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n' > "$dir/reserved-package-prefix.program"
check reserved-package-prefix 2 "a package's name is reserved by ACL2"

cat > "$dir/canonical-numbers.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::IF (COMMON-LISP::CONSP (COMMON-LISP::QUOTE (0 5 -7 -4611686018427387904 4611686018427387904 1/2 -7/3 1/18446744073709551616 #C(0 -1/2) #C(-7/3 1/18446744073709551616)))) ACL2::X (COMMON-LISP::QUOTE "missing numbers")))
EOF
check canonical-numbers 0

check_number() {
    printf '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE %s))\n' \
        "$2" > "$dir/$1.program"
    check "$1" 2 "${3:-a run of plain characters that looks like a number}"
}

check_number unreduced-fraction 2/4
check_number whole-fraction 4/2
check_number unit-denominator 1/1
check_number zero-numerator 0/5
check_number negative-zero -0
check_number plus-sign +5
check_number leading-zero 007
check_number negative-leading-zero -007
check_number zero-denominator 1/0
check_number negative-denominator 1/-2
check_number denominator-leading-zero 1/02
check_number missing-numerator /2 'a symbol written without its package, where no package is current'
check_number missing-denominator 1/
check_number second-slash 1/2/3
check_number complex-zero-imaginary '#C(1 0)' 'not in the format: a complex rational'
check_number complex-unreduced-real '#C(2/4 1)' 'a number that is not in its one text'
check_number complex-unreduced-imaginary '#C(1 2/4)' 'a number that is not in its one text'
check_number complex-extra-space '#C(1  2)' 'a number that is not in its one text'
check_number unreduced-boxed-fraction 18446744073709551616/36893488147419103232

# Compiles the input $1 to the file $2, and requires that the compiler
# makes an executable.
compile_input() {
  if [ -n "$compiler" ]
  then
    "$compiler" < "$1" > "$2"
  else
    sh compiler/compile.sh "$1" > "$2"
  fi
}

# Layout. The forms of NAME.layout are laid out freely, with comments,
# and those of NAME.canonical are its canonical text; each holds its
# entry form. After the package statements of the ground theory, both
# must compile to the same executable, which must write the bytes of
# NAME.expected for the input "correct".
check_layout() {
  mine || return 0
  name=$1
  for text in canonical layout
  do
    cp "$dir/target.input" "$dir/$name.$text.input"
    cat "$dir/$name.$text" >> "$dir/$name.$text.input"
    compile_input "$dir/$name.$text.input" "$dir/$name.$text.executable"
  done
  cmp "$dir/$name.canonical.executable" "$dir/$name.layout.executable"
  chmod +x "$dir/$name.layout.executable"
  printf correct | "$dir/$name.layout.executable" > "$dir/$name.out"
  cmp "$dir/$name.expected" "$dir/$name.out"
  printf '%s compiles to the same executable as its canonical text\n' "$name"
}

cat > "$dir/layout-lines.canonical" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::IF (COMMON-LISP::CONSP (COMMON-LISP::QUOTE (1 -2/3 #C(1 -1) "a;b" ACL2::|a;b| #\; #\( #\) #\  #\" #\| #\\ (ACL2::Y . ACL2::Z) . 3))) ACL2::X (COMMON-LISP::QUOTE "missing")))
(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))
EOF
{
  printf '; A program laid out over many lines, with comments.\n\n\n'
  printf '(defun ; the entry function\n'
  printf '  ACL2::MAIN (ACL2::X)\n'
  printf '    (COMMON-LISP::IF\n'
  printf '      (COMMON-LISP::CONSP\n'
  printf '        (COMMON-LISP::QUOTE (1   -2/3\n'
  printf '                             #C(1 -1) ; a complex rational\n'
  printf '                             "a;b"\n'
  printf '                             ACL2::|a;b|  #\; #\\(\n'
  printf '                             #\\) #\\  #\\" #\\| #\\\\\n'
  printf '                             (ACL2::Y\n'
  printf '                              .\n'
  printf '                              ACL2::Z)\n'
  printf '                             .   ; the dot of a dotted list\n'
  printf '                             3)))\n'
  printf '      ACL2::X\n'
  printf '      (COMMON-LISP::QUOTE "missing")))\n\n'
  printf '(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN)) ; with no line feed after this comment'
} > "$dir/layout-lines.layout"
printf correct > "$dir/layout-lines.expected"
check_layout layout-lines

cat > "$dir/layout-two-forms.canonical" <<'EOF'
(defun ACL2::MAIN (ACL2::X) ACL2::X)
(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))
EOF
printf '(defun ACL2::MAIN (ACL2::X) ACL2::X) (table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))' \
  > "$dir/layout-two-forms.layout"
printf correct > "$dir/layout-two-forms.expected"
check_layout layout-two-forms

# Bare symbols, read in the package that the latest in-package statement
# names: the symbol of the name that the package imports, or else the
# symbol of the name in the package.
cat > "$dir/layout-in-package.canonical" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::IF (COMMON-LISP::EQUAL (COMMON-LISP::QUOTE (COMMON-LISP::CAR ACL2::Y)) (COMMON-LISP::QUOTE (COMMON-LISP::CAR ACL2::Y))) ACL2::X (COMMON-LISP::QUOTE "wrong")))
(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))
EOF
cat > "$dir/layout-in-package.layout" <<'EOF'
(in-package "ACL2")
(defun MAIN (X)
  (IF (EQUAL (QUOTE (CAR Y)) (QUOTE (COMMON-LISP::CAR ACL2::Y))) X (QUOTE "wrong")))
(in-package "COMMON-LISP")
(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))
EOF
printf correct > "$dir/layout-in-package.expected"
check_layout layout-in-package

# Strings and characters hold any byte; in a string only the double quote
# and the backslash are written after a backslash.
{
  printf '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::X)) (COMMON-LISP::QUOTE "q\\"\\\\\n\t\000\310 (;)"))\n'
  entry_statement ACL2::MAIN
} > "$dir/layout-string.canonical"
{
  printf '(defun ACL2::MAIN (ACL2::X)\n  (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::X))\n  (COMMON-LISP::QUOTE\n'
  printf '    "q\\"\\\\\n\t\000\310 (;)"))\n'
  entry_statement ACL2::MAIN
} > "$dir/layout-string.layout"
printf 'q"\\\n\t\000\310 (;)' > "$dir/layout-string.expected"
check_layout layout-string

cat > "$dir/string-bytes.program" <<'EOF'
(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::DECLARE (COMMON-LISP::IGNORE ACL2::X)) (COMMON-LISP::COERCE (COMMON-LISP::QUOTE (#\; #\( #\) #\  #\" #\| #\\ #\A)) (COMMON-LISP::QUOTE COMMON-LISP::STRING)))
EOF
check string-bytes 0
cat > "$dir/in-package.program" <<'EOF'
(in-package "ACL2")
(defun MAIN (X)
  (IF (EQUAL (QUOTE (CAR Y)) (QUOTE (COMMON-LISP::CAR ACL2::Y))) X (QUOTE "wrong")))
(in-package "COMMON-LISP")
EOF
check in-package 0

cat > "$dir/qualified-head.packages" <<'EOF'
(defpkg "BOYMOO-FRONT-PACKAGE" (COMMON-LISP::QUOTE COMMON-LISP::NIL))
EOF
cat > "$dir/qualified-head.program" <<'EOF'
(in-package "BOYMOO-FRONT-PACKAGE")
(ACL2::defun ACL2::MAIN (ACL2::X) ACL2::X)
EOF
check qualified-head 0
cp "$dir/qualified-head.packages" "$dir/unqualified-head.packages"
sed 's/(ACL2::defun /(defun /' "$dir/qualified-head.program" > "$dir/unqualified-head.program"
check unqualified-head 2 'an ACL2 event that may not stand in this file'

cat > "$dir/unsorted-imports.program" <<'EOF'
(defpkg "BOYMOO-FRONT-PACKAGE" (COMMON-LISP::QUOTE (COMMON-LISP::CDR COMMON-LISP::CAR)))
(defun ACL2::MAIN (ACL2::X) ACL2::X)
EOF
check unsorted-imports 2 "a package's imports are not in symbol-name order"

# Texts that both reject, by sections 1 to 5 of the text of ACL2 Core.
reject() {
  printf '%s' "$2" > "$dir/$1.program"
  check "$1" 2 "$3"
}

reject occupied-startup-name '(defun ACL2::W (ACL2::X) ACL2::X)' \
    'an event defines an initial-world function'
reject new-common-lisp-name '(defun COMMON-LISP::BOYMOO-FRONT-NEW (ACL2::X) ACL2::X)' \
    'introduces one in COMMON-LISP'
reject initial-package '(defpkg "COMMON-LISP" (COMMON-LISP::QUOTE COMMON-LISP::NIL))' \
    'an event redeclares an initial package'

bytes='a byte that is neither a line feed nor from 32 to 126'
reject no-separator \
  '(defun ACL2::F (ACL2::X) ACL2::X)(defun ACL2::MAIN (ACL2::X) ACL2::X)' \
  'two forms with no whitespace between them'
reject space-after-open '( defun ACL2::MAIN (ACL2::X) ACL2::X)' ''
reject space-before-close '(defun ACL2::MAIN (ACL2::X) ACL2::X )' ''
reject unfinished-form '(defun ACL2::MAIN (ACL2::X) ACL2::X' \
  'a form that the text ends before it is finished'
reject tab-in-comment "$(printf '(defun ACL2::MAIN (ACL2::X) ACL2::X)\n; a\tnote\n')" \
  "$bytes"
reject tab-between-data "$(printf '(defun ACL2::MAIN (ACL2::X)\tACL2::X)')" \
  "$bytes"
reject carriage-return "$(printf '(defun ACL2::MAIN (ACL2::X) ACL2::X)\r\n')" \
  "$bytes"
reject high-byte-in-comment "$(printf '(defun ACL2::MAIN (ACL2::X) ACL2::X) ; \310\n')" \
  "$bytes"
reject lower-case '(defun ACL2::MAIN (ACL2::X) (car ACL2::X))' \
  'a datum was expected'
reject bare-without-package '(defun ACL2::MAIN (X) X)' \
  'a symbol written without its package, where no package is current'
reject bare-needless-bars '(defun ACL2::MAIN (|X|) ACL2::X)' \
  'a part of a symbol between bars that needs none'
reject number-like '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE (_1 1A)))' \
  'a run of plain characters that looks like a number'
reject dots '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE (ACL2::A .. ACL2::B)))' \
  'a run of plain characters that looks like a number'
escape="a '\\' in a string or a name between bars that escapes neither its closing byte nor '\\'"
reject string-hex-escape '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE "a\22"))' \
  "$escape"
reject bars-needless-escape '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE ACL2::|a\qb|))' \
  "$escape"
reject character-hex '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE #\41))' \
  'a character followed by a byte that does not end it'
reject character-name '(defun ACL2::MAIN (ACL2::X) (COMMON-LISP::QUOTE #\Space))' \
  'a character followed by a byte that does not end it'
reject in-package-unknown \
  "$(printf '(in-package "NO-SUCH-PACKAGE")\n(defun ACL2::MAIN (ACL2::X) ACL2::X)')" \
  'an in-package statement that names a package that is not declared'
reject in-package-not-string \
  "$(printf '(in-package ACL2::X)\n(defun ACL2::MAIN (ACL2::X) ACL2::X)')" \
  'an in-package statement whose datum is not a string'
printf '%s\n' '(defpkg "BOYMOO-HIDDEN" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)) COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)' > "$dir/in-package-hidden.packages"
reject in-package-hidden \
  "$(printf '(in-package "BOYMOO-HIDDEN")\n(defun ACL2::MAIN (ACL2::X) ACL2::X)')" \
  'an in-package statement that names a hidden package'

# A form that the input ends before it is finished, after the entry form.
if mine
then
  cp "$dir/target.input" "$dir/unfinished-last.input"
  {
    entry_statement ACL2::MAIN
    printf '(defun ACL2::MAIN (ACL2::X) ACL2::X'
  } >> "$dir/unfinished-last.input"
  compiler_status=0
  if [ -n "$compiler" ]
  then
    "$compiler" < "$dir/unfinished-last.input" > "$dir/executable" 2> "$dir/compiler.err" \
      || compiler_status=$?
  else
    sh compiler/compile.sh "$dir/unfinished-last.input" > "$dir/executable" 2> "$dir/compiler.err" \
      || compiler_status=$?
  fi
  printf 'unfinished-last compiler status %s\n' "$compiler_status"
  [ "$compiler_status" -eq 1 ]
  [ ! -s "$dir/executable" ]
fi

if [ "$slice" = 1/1 ]
then
  printf 'All front-end cases agree.\n'
else
  printf 'All front-end cases of slice %s agree.\n' "$slice"
fi
