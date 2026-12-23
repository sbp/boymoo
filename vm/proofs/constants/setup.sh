# Project the definitions used by the pool proof. Keep startup proofs
# separate for the checker's startup audit.
set -eu
export LC_ALL=C
p=vm/proofs/constants
d=${1:-build/vm/constants}
mkdir -p "$d"
grep -aE '^\(defun (COMMON-LISP|ACL2)::(ZIP|MEMBER-EQL-EXEC[^ ]*|NTH|CHAR|ASSOC-EQUAL|NFIX|IFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|BINARY-APPEND|REVAPPEND|FIRST-N-AC|TAKE|ACONS|REVERSE|NTHCDR|EXPT|ASH|SUBSEQ-LIST|SUBSEQ|ABS|MINUSP) ' \
  bootstrap/startup-library.lisp > "$d/kernel.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
  "$d/kernel.statements" > "$d/kernel.proofs"

cat vm/compiler/reader.lisp vm/compiler/data.lisp |
  build/light-to-native/light-to-core.native > "$d/compiler.core"
grep -q '^(defun ACL2::KC-CONSTANT ' "$d/compiler.core"
project() {
  grep -aE "^\(defun ACL2::KC-($1) " "$d/compiler.core" |
    sed 's/ KEYWORD::MODE KEYWORD::PROGRAM//g'
}

# The directory proof uses the concrete ACL2 names in this startup.
{
  cat vm/backend-pilot/divide.statements
  project 'PLACES'
  project 'HASH|PATH|INDEX|GET|PUT'
  printf '(in-package "ACL2")\n'
  sed -n '/^(defun KX-NEXT /,$p' vm/lowering/index/actual.statements |
    sed 's/KX-SHIFT/ASH/g'
  project 'BUDGET|UNQUOTE|UNESCAPE|DECODE|SPAN|THROUGH|PART|NAME|HEX-LOOP|HEX'
  project 'DECIMAL|COPY|FIELDS|ID|RECORD|RATIONAL|LITERAL|DATUM|CONSTANT'
  sed -n '/^(defun KS-FIND /,/^$/p' vm/proofs/expressions.statements
  sed -n '/^(defun KLR-READ /,/^$/p' vm/proofs/ir/a-slots.statements
  cat vm/lowering/pool.statements
} > "$d/base.statements"
{
  cat vm/backend-pilot/divide.structured vm/proofs/serialization/measures.structured
  sed '/^(termination kx-assoc /,+1d
    s/kx-shift/ash/g
    s/kx-assoc/assoc-equal/g
    s/kx-acons/acons/g' vm/lowering/index/actual.structured
  cat "$p/base.structured" vm/lowering/pool.structured
} > "$d/base.structured"
