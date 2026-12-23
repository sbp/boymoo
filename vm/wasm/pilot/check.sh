# Run from the repository root.
set -eu
export LC_ALL=C
p=vm/wasm/pilot
d=build/vm/wasm/pilot
mkdir -p "$d"

# Compile the Light reader if necessary. Only the list of source
# paths is obtained from the ISA build script.
reader=build/light-to-native/light-to-core.native
if test ! -x "$reader" || test bootstrap/light-to-core.core -nt "$reader"
then
  sh bootstrap/light-to-native.sh -o "$d/host" vm/fast/gate.lisp
fi
sh bootstrap/join-books.sh $(sh isa/wasm/build.sh --files) > "$d/isa.lisp"
"$reader" < "$d/isa.lisp" > "$d/isa.core"

# Project the package declarations and selected equations. DEFUND
# disables a rewrite rule in the source book but gives the same
# equation as DEFUN for the statement checker.
awk '
  NR == FNR { need[$1] = 1; next }
  $1 == "(defpkg" || $1 == "(set-ignore-ok" || $1 == "(set-irrelevant-formals-ok" {
    print
    next
  }
  ($1 == "(defun" || $1 == "(defund") && ($2 in need) {
    sub(/^\(defund /, "(defun ")
    print
    delete need[$2]
  }
  END { for (name in need) exit 1 }
' "$p/names.txt" "$d/isa.core" > "$d/isa.statements"

# Prove the termination obligations of the startup functions as
# part of the same audit. A provisional verdict fails this check.
grep -aE '^\(defun (COMMON-LISP|ACL2)::(NTH|UPDATE-NTH|ZIP|IFIX|NFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|EXPT|ASH|MINUSP|ABS|EVENP|LOGNOT|LOGORC1|BINARY-LOGAND|BINARY-LOGIOR|BINARY-LOGEQV|BINARY-LOGXOR|MEMBER-EQL-EXEC[^ ]*) ' \
  bootstrap/startup-library.lisp > "$d/startup.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
   "$d/startup.statements" > "$d/startup.proofs"
cat "$d/isa.statements" "$p/branch.statements" > "$d/branch.statements"
if ! sh structured/compile.sh --check --startup-audit \
  "$d/startup.statements" "$d/branch.statements" "$p/branch.structured" \
  "$d/startup.proofs" > "$d/branch.proofs" 2> "$d/check.log"
then
  cat "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
test "$(cat "$d/check.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$p/branch.statements" "$p/branch.structured"
python3 -B vm/tools/size.py "$d/branch.proofs" "$d/startup.proofs"
