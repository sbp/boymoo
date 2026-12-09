#!/bin/sh
# Compile a structured proofs text to kernel proofs. Run it from the root
# of the repository:
#
#   sh structured/compile.sh [--startup-audit] [--steps] [--trace] [--check]
#     [--macros MACROS] LIBRARY STATEMENTS SOURCE [LIBRARY-PROOFS] > PROOFS
#
# LIBRARY and LIBRARY-PROOFS are the library's statements and kernel
# proofs, STATEMENTS the book's own statements and SOURCE their
# structured proofs (structured/SPEC.md). The prelude book,
# structured/prelude/prelude.statements with its proofs, stands between
# the library and the book. Standard output receives the kernel proofs of
# STATEMENTS alone; standard error receives the compiler's report.
#
# --startup-audit  LIBRARY is ACL2's initialization, checked as the
#                  checker's startup audit (compiler/check.sh)
# --steps          each step of a proof is its own lemma entry
# --trace          the report gives the clause after every step
# --check          the compiled checker checks the output: LIBRARY, then
#                  the prelude and STATEMENTS, with the prelude's proofs
#                  and the output; the report ends with `check: VERDICT`
# --macros MACROS  the books' macro definitions, in ACL2 syntax, whose
#                  template macros the source may call
#                  (structured/SPEC.md, section 4.1)
#
# The exit status is 0 when the compiler reports no error and, with
# --check, the verdict is `accepted` or `provisional ...`; 1 otherwise; 2
# for a wrong command. The compiler is stopped after 60 seconds, and its
# heap is bounded when it is built (structured/build.sh); either stop is
# reported, with status 1. The compiler is build/structured/bin/compiler.native
# (sh structured/build.sh), or the executable that STRUCTURED_COMPILER
# names, such as a test build. To run the script from another folder, set
# BOYMOO_ROOT to the root of the repository; the files given as arguments
# are then relative to the current folder, and the compiler, the prelude,
# spec/ground.txt and the scripts of compiler/ are found under the root.
# At run time the script needs only the compiler executable, the prelude,
# the ground theory and, with --check, compiler/check.sh, compiler/frame.sh
# and build/compiler/checker. Its working files are in build/structured/
# under the root, or in BOYMOO_SCRATCH if it is set; when that folder
# cannot be written, in the system's temporary space. The exit status is
# 2 when the compiler cannot run at all.

set -eu
export LC_ALL=C

usage() {
  echo 'usage: sh structured/compile.sh [--startup-audit] [--steps] [--trace] [--check] [--macros MACROS] LIBRARY STATEMENTS SOURCE [LIBRARY-PROOFS]' >&2
  exit 2
}

audit=
check=
macros=
options=
while [ "$#" -gt 0 ]
do
  case $1 in
    --startup-audit)
      audit=--startup-audit
      options="$options audit"
      shift
      ;;
    --steps)
      options="$options steps"
      shift
      ;;
    --trace)
      options="$options trace"
      shift
      ;;
    --check)
      check=1
      shift
      ;;
    --macros)
      [ "$#" -ge 2 ] || usage
      [ -f "$2" ] || {
        echo "compile.sh: no file $2" >&2
        exit 2
      }
      macros=$2
      shift 2
      ;;
    -*)
      usage
      ;;
    *)
      break
      ;;
  esac
done
[ "$#" -eq 3 ] || [ "$#" -eq 4 ] || usage
for f
do
  [ -f "$f" ] || {
    echo "compile.sh: no file $f" >&2
    exit 2
  }
done
library=$1
statements=$2
source=$3
library_proofs=${4-}
root=${BOYMOO_ROOT:-.}
prelude=$root/structured/prelude/prelude.statements
prelude_proofs=$root/structured/prelude/prelude.proofs
program=${STRUCTURED_COMPILER:-$root/build/structured/bin/compiler.native}
[ -f "$prelude" ] && [ -f "$root/compiler/frame.sh" ] || {
  echo 'compile.sh: run from the root of the repository, or set BOYMOO_ROOT to it' >&2
  exit 2
}
[ -x "$program" ] || {
  echo "compile.sh: no $program; run sh structured/build.sh first" >&2
  exit 2
}
. "$root/compiler/frame.sh"
# The working files go in a new folder under the scratch folder, or, when
# that cannot be written, in a new folder of the system's temporary
# space.
scratch=${BOYMOO_SCRATCH:-$root/build/structured}
work=$(mkdir -p "$scratch" 2>/dev/null && mktemp -d "$scratch/compile.XXXXXX" 2>/dev/null) \
  || work=$(mktemp -d) || {
    echo 'compile.sh: no folder for working files can be made; set BOYMOO_SCRATCH' >&2
    exit 2
  }
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM

# The source's name, as given, names the file in the reports
# (structured/SPEC.md, section 13.2); options are separated by spaces.
options="$options source=$source"
printf '%s' "${options# }" > "$work/options"
: > "$work/empty"
{
  frame_field "$work/options"
  frame_field "$root/spec/ground.txt"
  frame_field "$library"
  frame_field "${library_proofs:-$work/empty}"
  frame_field "$prelude"
  frame_field "$prelude_proofs"
  frame_field "$statements"
  frame_field "$source"
  frame_field "${macros:-$work/empty}"
} > "$work/frame"
code=0
timeout -k 5 60 "$program" < "$work/frame" > "$work/output" || code=$?
case $code in
  0)
    ;;
  124|137)
    echo 'compile.sh: the compiler ran for 60 seconds and was stopped' >&2
    exit 1
    ;;
  126|127)
    echo "compile.sh: the compiler could not be started (status $code)" >&2
    exit 2
    ;;
  3)
    echo 'compile.sh: the compiler reached its heap limit and stopped' >&2
    exit 1
    ;;
  *)
    echo "compile.sh: the compiler stopped with status $code" >&2
    exit 1
    ;;
esac

# The output is a status line, a line with the byte length of the proofs
# text, the proofs text and the report (structured/src/INTERFACE.md,
# section 5.2).
status=$(head -n 1 "$work/output")
size=$(sed -n 2p "$work/output")
case $size in
  ''|*[!0-9]*)
    echo 'compile.sh: the compiler wrote no proofs text' >&2
    cat "$work/output" >&2
    exit 1
    ;;
esac
start=$((${#status} + ${#size} + 3))
tail -c "+$start" "$work/output" | head -c "$size" > "$work/proofs"
tail -c "+$((start + size))" "$work/output" >&2
cat "$work/proofs"
result=0
[ "$status" = ok ] || result=1

if [ -n "$check" ]
then
  cat "$prelude" "$statements" > "$work/all.statements"
  cat "$prelude_proofs" "$work/proofs" > "$work/all.proofs"
  here=$(pwd)
  absolute() {
    case $1 in
      /*)
        echo "$1"
        ;;
      *)
        echo "$here/$1"
        ;;
    esac
  }
  set -- "$(absolute "$library")" "$(absolute "$work/all.statements")" "$(absolute "$work/all.proofs")"
  [ -z "$library_proofs" ] || set -- "$@" "$(absolute "$library_proofs")"
  verdict=$(cd "$root" && sh compiler/check.sh $audit "$@")
  echo "check: $verdict" >&2
  case $verdict in
    accepted|provisional*)
      ;;
    *)
      result=1
      ;;
  esac
fi
exit "$result"
