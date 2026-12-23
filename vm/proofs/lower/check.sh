# Check compiler correspondence and execution from the repository root.
# With --constants use the concrete constant and directory definitions.
set -eu
src=vm/proofs/lower
out=build/vm/lower
mkdir -p "$out"
python3 -B vm/lowering/context/compare.py
books="a-pack b-address c-syntax d-macro e-resolve f-source g-step h-input i-execute"
case ${1-} in
  --constants)
    sh "$src/assemble.sh" "$out/physical"
    CONTEXT_DIR="$out/constants" sh vm/proofs/constants/context.sh "$out/physical"
    test "$(cat "$out/constants/check.log")" = 'check: accepted'
    exit 0 ;;
  '') ;;
  *) echo "Use sh vm/proofs/lower/check.sh [--constants]" >&2
     exit 2 ;;
esac
sh vm/proofs/ir/check.sh
set --
for ext in statements structured
do
  cat "build/vm/ir/ir.$ext" > "$out/lower.$ext"
  for book in $books
  do
    set -- "$@" "$src/$book.$ext"
    cat "$src/$book.$ext" >> "$out/lower.$ext"
  done
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/lower.statements" "$out/lower.structured" > "$out/lower.proofs" 2> "$out/lower.log"
then
  head -n 16 "$out/lower.log" >&2
  exit 1
fi
cat "$out/lower.log"
test "$(cat "$out/lower.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$@"
python3 -B vm/tools/size.py "$out/lower.statements" "$out/lower.structured"
python3 -B vm/tools/size.py "$out/lower.proofs"
