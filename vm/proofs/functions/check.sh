# Run from the repository root.
set -eu
export LC_ALL=C
d=${KFI_DIR:-build/vm/functions/checked}
p=vm/proofs/functions
t=$d/serialization
mkdir -p "$d"
mkdir -p "$t"
reader=build/light-to-native/light-to-core.native
if test ! -x "$reader" || test bootstrap/light-to-core.core -nt "$reader"
then
  sh bootstrap/light-to-native.sh -o "$d/host" vm/fast/gate.lisp
fi
sh vm/proofs/constants/assemble.sh "$t"
s=vm/proofs/serialization
grep -aE '^\(defun ACL2::KC-(PACKAGE-ROWS|IMAGE) ' "$t/compiler.core" |
  sed 's/ KEYWORD::MODE KEYWORD::PROGRAM//g' > "$d/image-equations.statements"
test "$(wc -l < "$d/image-equations.statements")" = 2
cat "$t/constants.statements" "$s/module.statements" "$d/image-equations.statements" \
  "$s/image.statements" "$s/spelling.statements" > "$t/serialization.statements"
cat "$t/constants.structured" "$s/module.structured" "$s/image.structured" \
  "$s/spelling.structured" > "$t/serialization.structured"

# Isolate the event selection in this build directory. Use the actual
# pool and directory from the serializer in place of abstract helpers.
sed 's@^out=build/vm/lowering/joint@out=$1/selected\nshift@' vm/lowering/image/joint.sh > "$d/roots.sh"
sh "$d/roots.sh" "$d" > "$d/selection.log"
j=$d/selected/joint-audit
for ext in statements structured; do
  sed '/^(defun KP-SEARCH /,/^$/d
       /^(defun KP-PUT /,/^$/d
       /^(termination kp-search$/,/^$/d
       /^(defchoose KX-SHIFT /,/^(defun KX-ROWS /{ /^(defun KX-ROWS /!d; }
       /^(lemma kx-smaller$/,/^(define kx-add /{ /^(define kx-add /!d; }
       /^(defchoose KC-CONSTANT /d
       s/KX-ASSOC/ASSOC-EQUAL/g
       s/kx-assoc/assoc-equal/g' "$j.$ext" > "$d/joint.$ext"
  cat "$t/serialization.$ext" "$d/joint.$ext" > "$d/base.$ext"
done
for ext in statements structured
do
  cat "$d/base.$ext" "$p/blocks.$ext" "$p/lookup.$ext" \
    "$p/schedule.$ext" "$p/history.$ext" "$p/delivery.$ext" \
    "$p/packages.$ext" "$p/imports.$ext" > "$d/functions.$ext"
done
if ! sh structured/compile.sh --check --startup-audit \
  "$t/kernel.statements" "$d/functions.statements" "$d/functions.structured" \
  "$t/kernel.proofs" > "$d/functions.proofs" 2> "$d/check.log"
then
  head -n 16 "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
test "$(cat "$d/check.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$d/functions.statements" "$d/functions.structured"
python3 -B vm/tools/size.py "$d/functions.proofs" "$t/kernel.proofs"
