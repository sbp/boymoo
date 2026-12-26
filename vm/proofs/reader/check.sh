# Verify the Core event reader projection from the repository root.
set -eu
export LC_ALL=C
p=vm/proofs/reader
out=${READER_DIR:-build/vm/reader}
mkdir -p "$out"
grep -aE '^\(defun (COMMON-LISP|ACL2)::(ZIP|MEMBER-EQL-EXEC[^ ]*|NTH|CHAR|ASSOC-EQUAL|NFIX|IFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|BINARY-APPEND|STRING-APPEND|STRING-APPEND-LST|CHAR<|STRING<-L|STRING<|SUBSETP-EQUAL|REVAPPEND|FIRST-N-AC|TAKE|ACONS|REVERSE|LAST|MAX|NTHCDR|EXPT|ASH|SUBSEQ-LIST|SUBSEQ) ' \
  bootstrap/startup-library.lisp > "$out/kernel.statements"
if ! test -s "$out/kernel.proofs" || test bootstrap/startup-library.lisp -nt "$out/kernel.proofs" ||
   test "$p/check.sh" -nt "$out/kernel.proofs"
then
  sh prover/driver/prove.sh structured/examples/empty.statements \
    "$out/kernel.statements" > "$out/new.proofs"
  mv "$out/new.proofs" "$out/kernel.proofs"
fi
build/light-to-native/light-to-core.native < vm/compiler/reader.lisp > "$out/source.core"

# Project the definitions directly from the Light translator. Use the
# directory proof with the concrete startup functions for this reader.
sed -nE '/^[(]defun ACL2::KC-(HASH|PATH|INDEX|GET|PUT) / {
  s/ KEYWORD::MODE KEYWORD::PROGRAM//
  p
}' "$out/source.core" > "$out/reader.statements"
printf '%s\n' '(in-package "ACL2")' >> "$out/reader.statements"
sed -n '/^(defun KX-NEXT /,$p' vm/lowering/index/actual.statements |
  sed 's/KX-SHIFT/ASH/g' >> "$out/reader.statements"
sed '/^(termination kx-assoc /,+1d
  s/kx-shift/ash/g
  s/kx-assoc/assoc-equal/g
  s/kx-acons/acons/g' vm/lowering/index/actual.structured > "$out/reader.structured"
sed -nE '/^[(]defun ACL2::KC-(ELEMENTS|DEFS) / {
  s/ KEYWORD::MODE KEYWORD::PROGRAM//
  p
}' "$out/source.core" >> "$out/reader.statements"
for ext in statements structured
do
  cat "$p/directory.$ext" >> "$out/reader.$ext"
done

sed -n '/^(defun ACL2::KC-BUDGET /,$ {
  /^(defun ACL2::KC-DEFS /d
  s/ KEYWORD::MODE KEYWORD::PROGRAM//
  p
}' "$out/source.core" >> "$out/reader.statements"
cat "$p/parser.structured" >> "$out/reader.structured"
sed -n '/^(lemma ka-neg-type$/,/^(lemma ka-high-bound$/ { /^(lemma ka-high-bound$/!p; }' vm/account/sample.structured >> "$out/reader.structured"
for ext in statements structured
do
  cat "$p/world.$ext" >> "$out/reader.$ext"
  cat "$p/events.$ext" >> "$out/reader.$ext"
  cat "$p/packages.$ext" >> "$out/reader.$ext"
  cat "$p/atoms.$ext" >> "$out/reader.$ext"
  cat "$p/lists.$ext" >> "$out/reader.$ext"
  cat "$p/document.$ext" >> "$out/reader.$ext"
  cat "$p/bounds.$ext" >> "$out/reader.$ext"
  cat "$p/grammar.$ext" >> "$out/reader.$ext"
  cat "$p/quoted.$ext" >> "$out/reader.$ext"
  cat "$p/plain.$ext" >> "$out/reader.$ext"
  cat "$p/space.$ext" >> "$out/reader.$ext"
done
if ! sh structured/compile.sh --check --startup-audit "$out/kernel.statements" \
      "$out/reader.statements" "$out/reader.structured" "$out/kernel.proofs" \
      > "$out/reader.proofs" 2> "$out/check.log"
then
  tail -c 1700 "$out/check.log" >&2
  exit 1
fi
cat "$out/check.log"
grep -qx 'check: accepted' "$out/check.log"
python3 -B vm/tools/size.py "$out/reader.statements" "$out/reader.structured"
python3 -B vm/tools/size.py "$out/reader.proofs"
