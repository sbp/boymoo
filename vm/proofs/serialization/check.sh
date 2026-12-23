# Run from the repository root.
set -eu
export LC_ALL=C
p=vm/proofs/serialization
d=${KSI_DIR:-build/vm/serialization/together}
mkdir -p "$d"
reader=build/light-to-native/light-to-core.native
if test ! -x "$reader" || test bootstrap/light-to-core.core -nt "$reader"
then
  sh bootstrap/light-to-native.sh -o "$d/host" vm/fast/gate.lisp
fi
sh vm/proofs/constants/setup.sh "$d"
sh "$p/tokens.sh" "$d"
grep -aE '^\(defun ACL2::KC-(PACKAGE-ROWS|IMAGE) ' "$d/compiler.core" |
  sed 's/ KEYWORD::MODE KEYWORD::PROGRAM//g' > "$d/image-equations.statements"
test "$(wc -l < "$d/image-equations.statements")" = 2
cat "$d/base.statements" "$d/tokens.statements" "$p/lines.statements" \
  "$p/module.statements" "$d/image-equations.statements" "$p/image.statements" "$p/spelling.statements" \
  > "$d/serialization.statements"
cat "$d/base.structured" "$d/tokens.structured" "$p/lines.structured" \
  "$p/module.structured" "$p/image.structured" "$p/spelling.structured" > "$d/serialization.structured"
if ! sh structured/compile.sh --check --startup-audit \
  "$d/kernel.statements" "$d/serialization.statements" "$d/serialization.structured" \
  "$d/kernel.proofs" > "$d/serialization.proofs" 2> "$d/check.log"
then
  head -n 16 "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
test "$(cat "$d/check.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$d/serialization.statements" "$d/serialization.structured"
python3 -B vm/tools/size.py "$d/serialization.proofs" "$d/kernel.proofs"
