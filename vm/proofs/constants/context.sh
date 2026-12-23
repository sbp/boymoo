# Run from the repository root. Additional arguments are proof stems.
set -eu
d=${CONTEXT_DIR:-build/vm/constants/context}
p=vm/proofs/constants
sh "$p/assemble.sh" "$d"
# Get the checked, trimmed dependencies of the IR book in a local build directory.
sed 's@^out=build/vm/ir@out=$1/ir@' vm/proofs/ir/base.sh > "$d/roots.sh"
sh "$d/roots.sh" "$d"
for ext in statements structured
do
  {
    cat "$d/constants.$ext"
    # Each retained event in the dependency book is followed by a blank line.
    # Import the real directory and constant pool from constants instead.
    sed '/^(defun KP-SEARCH /,/^$/d
         /^(defun KP-PUT /,/^$/d
         /^(lemma kp-add$/,/^$/d
         /^(termination kp-search$/,/^$/d
         /^(defun KS-FIND /,/^$/d
         /^(termination ks-find /,/^$/d
         /^(defchoose KX-SHIFT /,/^(defun KX-ROWS /{ /^(defun KX-ROWS /!d; }
         /^(lemma kx-smaller$/,/^(define kx-add /{ /^(define kx-add /!d; }
         /^(defchoose KC-CONSTANT /d
         s/KX-ASSOC/ASSOC-EQUAL/g
         s/kx-assoc/assoc-equal/g' "$d/ir/base-audit.$ext"
    for book in proofs/ir/a-slots proofs/ir/b-rows proofs/ir/c-compose proofs/ir/d-code \
                proofs/ir/e-effect proofs/ir/f-scope proofs/ir/g-pair proofs/ir/h-branch proofs/ir/i-tree
    do
      sed '/^(defun KLR-READ /,/^$/d' "vm/$book.$ext"
    done
    for stem do cat "$stem.$ext"; done
  } > "$d/context.$ext"
done
if ! sh structured/compile.sh --check --startup-audit "$d/kernel.statements" \
      "$d/context.statements" "$d/context.structured" "$d/kernel.proofs" \
      > "$d/context.proofs" 2> "$d/check.log"
then
  head -n 16 "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
grep -qx 'check: accepted' "$d/check.log"
python3 -B vm/tools/size.py "$d/context.statements" "$d/context.structured"
python3 -B vm/tools/size.py "$d/context.proofs" "$d/kernel.proofs"
