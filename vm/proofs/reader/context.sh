# Check the reader in the concrete constants and IR context.
# Additional proof stems appear after the integrated dispatch proof.
set -eu
export LC_ALL=C
p=vm/proofs/reader
d=${READER_CONTEXT:-build/vm/reader/context}
mkdir -p "$d"
CONTEXT_DIR="$d/base" sh vm/proofs/constants/context.sh
READER_DIR="$d/source" sh "$p/check.sh"
cat "$d/base/kernel.statements" "$d/source/kernel.statements" > "$d/names"
awk 'FNR == NR { names[$2] = 1; next }
     $1 == "(defun" && $2 in names' "$d/names" bootstrap/startup-library.lisp > "$d/kernel.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
  "$d/kernel.statements" > "$d/kernel.proofs"

# The combined context supplies the directory, lexical primitives
# for reading constants, and their termination proofs. Require identical
# definitions where both projections mention a compiler function.
pattern='^[(]defun ACL2::KC-(HASH|PATH|INDEX|GET|PUT|BUDGET|UNQUOTE|UNESCAPE|DECODE|SPAN|THROUGH|PART|NAME) '
for part in base source
do
  case "$part" in
    base) name=context ;;
    source) name=reader ;;
  esac
  grep -aE "$pattern" "$d/$part/$name.statements" > "$d/$part/shared"
done
cmp "$d/base/shared" "$d/source/shared"
cat vm/compiler/reader.lisp vm/compiler/data.lisp \
    vm/compiler/lower.lisp vm/compiler/module.lisp |
  build/light-to-native/light-to-core.native > "$d/all.core"
# Replace the abstract binding expansion in the lowering book with
# the executable equations. LAST comes from the reader's startup book.
sed -nE '/^[(]defun ACL2::KC-(PROJECT|APPLY|LET) / {
  s/ KEYWORD::MODE KEYWORD::PROGRAM//
  p
}' "$d/all.core" > "$d/let.statements"
test "$(wc -l < "$d/let.statements")" = 3
grep -q '^(defchoose KC-LET ' "$d/base/context.statements"
sed "/^(defchoose KC-LET / {
  r $d/let.statements
  d
}" "$d/base/context.statements" > "$d/context.statements"
awk '/^\(termination ksc-run / {
       print "(termination kc-project :measure (acl2-count xs)"
       print "  :by (\"built-in-clause-1\" \"built-in-clause-7\"))"
     } { print }' "$d/base/context.structured" > "$d/context.structured"
sed -n '/^(defun ACL2::KC-ELEMENTS /,$p' "$d/source/reader.statements" |
  grep -avE "$pattern" >> "$d/context.statements"
sed -n '/^(termination kc-defs /,$p' "$d/source/reader.structured" |
  sed '/^(termination kc-unquote /,+1d
       /^(termination kc-span /,+1d
       s/ka-/krbase-/g' >> "$d/context.structured"
# Expose the scheduler arguments at the call in KC-MAIN.
{
  printf '%s\n' '(in-package "ACL2")'
  sed -n '/^(defun KSG-CALL /,/^$/p
          /^(defun KSG-START /,/^$/p' vm/lowering/image/image.statements
  cat "$p/launch.statements"
  sed -n '/^(defun ACL2::KC-MAIN / {
    s/ KEYWORD::MODE KEYWORD::PROGRAM//
    s/ACL2::KC-MAIN /ACL2::KRC-MAIN /
    s/ACL2::KC-FUNCTIONS /ACL2::KRC-BUILD /
    p
  }' "$d/all.core"
} >> "$d/context.statements"
grep -q '^(defun ACL2::KRC-MAIN ' "$d/context.statements"
sh vm/proofs/lower/assemble.sh "$d/physical"
for stem in "$d/physical" "$p/dispatch" "$p/projections" "$@"
do
  cat "$stem.statements" >> "$d/context.statements"
  cat "$stem.structured" >> "$d/context.structured"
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
