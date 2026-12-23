# Check the reader, expression lowering and scheduling in a single context.
# Extra arguments are proof stems to append after these dependencies.
set -eu
export LC_ALL=C
d=${KFI_CONTEXT:-build/vm/functions/context}
p=vm/proofs/functions
t=$d/reader
s=vm/proofs/serialization
j=$d/selected/joint-audit
mkdir -p "$d"
READER_CONTEXT=$t sh vm/proofs/reader/context.sh

# The reader and expression proofs already supply the other events
# of the selected joint book, including KSG-CALL and KSG-START.
sed 's@^out=build/vm/lowering/joint@out=$1/selected\nshift@' vm/lowering/image/joint.sh > "$d/roots.sh"
sh "$d/roots.sh" "$d" > "$d/selection.log"
grep -aE '^\(defun ACL2::KC-(PACKAGE-ROWS|IMAGE) ' "$t/all.core" |
  sed 's/ KEYWORD::MODE KEYWORD::PROGRAM//g' > "$d/image-equations.statements"
test "$(wc -l < "$d/image-equations.statements")" = 2
for ext in statements structured; do
  awk 'BEGIN { RS=""; ORS="\n\n" }
       { name=toupper($2) }
       name ~ /^(KSC-RUN|KSG-CALL|KSG-START)$/ {next}
       name ~ /^(KF-ACONS|KC-FORMALS|KA-HIGH|KC-SHAPE|KX-CLEAR|KX-BOUNDARY|KX-FIRST)$/ ||
       name ~ /^(KY-|KXS-|KSC-|KSG-|KWR-)/' "$j.$ext" |
    sed 's/KX-ASSOC/ASSOC-EQUAL/g;s/kx-assoc/assoc-equal/g' > "$d/schedule-part.$ext"
  {
    cat "$t/context.$ext" "$s/module.$ext"
    if test "$ext" = statements; then
      cat "$d/image-equations.statements"
    fi
    cat "$s/image.$ext" "$s/spelling.$ext" "$d/schedule-part.$ext"
    for book in blocks lookup schedule history delivery packages imports; do
      cat "$p/$book.$ext"
    done
    cat vm/proofs/constant-use/plan.$ext
    for stem do cat "$stem.$ext"; done
  } > "$d/context.$ext"
done
if ! sh structured/compile.sh --check --startup-audit "$t/kernel.statements" \
      "$d/context.statements" "$d/context.structured" "$t/kernel.proofs" \
      > "$d/context.proofs" 2> "$d/check.log"
then
  head -n 16 "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
test "$(cat "$d/check.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$d/context.statements" "$d/context.structured"
python3 -B vm/tools/size.py "$d/context.proofs" "$t/kernel.proofs"
