# Check the reader, lowering, queue, pool and source-derived call list
# in one logical context. Run from the repository root.
# Extra arguments are proof stems to append after these dependencies.
set -eu
d=${KHB_CONTEXT:-build/vm/bodies/context}
p=vm/proofs/bodies
KFI_CONTEXT="$d" sh vm/proofs/functions/context.sh
COMPOSE_DIR="$d/compose" sh vm/proofs/compose/check.sh
python3 -B "$p/merge.py" "$d/full" "$d/context" "$d/compose/compose" \
  "$p/a-entry" "$p/b-world" "$p/c-evaluate" "$p/d-program" "$@"
# Allow five minutes for the combined book under shared load.
sed 's/timeout -k 5 60 /timeout -k 5 300 /
     s/after 60 seconds/after 300 seconds/
     s/ran for 60 seconds/ran for 300 seconds/' structured/compile.sh > "$d/compile-bodies.sh"
if ! sh "$d/compile-bodies.sh" --check --startup-audit "$d/reader/kernel.statements" \
  "$d/full.statements" "$d/full.structured" "$d/reader/kernel.proofs" \
  > "$d/full.proofs" 2> "$d/full.log"
then
  head -n 16 "$d/full.log" >&2
  exit 1
fi
cat "$d/full.log"
test "$(cat "$d/full.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$d/full.statements" "$d/full.structured"
python3 -B vm/tools/size.py "$d/full.proofs" "$d/reader/kernel.proofs"
