# Check source evaluation against the compiled numeric instruction stream.
# Run from the repository root.
set -eu
src=vm/proofs/compose
out=${COMPOSE_DIR:-build/vm/compose}
mkdir -p "$out"
books="a-first b-eval c-sound d-complete e-coverage f-failure g-replay"
for ext in statements structured
do
  for book in account/sample lowering/pool lowering/predicates proofs/expressions \
              lowering/values proofs/registers proofs/placement proofs/branches transfers/stack \
              lowering/lambda proofs/nested/chain proofs/nested/physical reference/registers \
              reference/jumps reference/absolute/stream reference/absolute/flat \
              reference/absolute/tree transfers/numeric transfers/graph transfers/unique
  do
    cat "vm/$book.$ext"
  done > "$out/compose.$ext"
  for book in $books
  do
    cat "$src/$book.$ext" >> "$out/compose.$ext"
  done
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
    "$out/compose.statements" "$out/compose.structured" > "$out/compose.proofs" 2> "$out/compose.log"
then
  cat "$out/compose.log" >&2
  exit 1
fi
cat "$out/compose.log"
test "$(cat "$out/compose.log")" = 'check: accepted'
set --
for book in $books
do
  set -- "$@" "$src/$book.statements" "$src/$book.structured"
done
python3 -B vm/tools/size.py "$@"
python3 -B vm/tools/size.py "$out/compose.statements" "$out/compose.structured"
python3 -B vm/tools/size.py "$out/compose.proofs"
