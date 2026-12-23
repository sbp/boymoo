# Check both resource accounts in one book from the repository root.
set -eu
src=vm
out=build/vm/counters
case ${1-} in
  "") set -- ;;
  --twice) out=$out/twice; set -- account/twice resource/twice ;;
  *) echo "Usage: sh vm/resource/check-counters.sh [--twice]" >&2; exit 2 ;;
esac
mkdir -p "$out"
for ext in statements structured
do
  for book in account/sample account/heap account/closure account/forward account/order \
      resource/threshold resource/rename resource/roots resource/sweep \
      account/cursor account/sparse reference/queue reference/priority \
      reference/drain reference/direct reference/roots \
      resource/counters resource/queue resource/reconcile "$@"
  do
    cat "$src/$book.$ext"
  done > "$out/joint.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/joint.statements" "$out/joint.structured" > "$out/joint.proofs" 2> "$out/report"
then
  cat "$out/report" >&2
  exit 1
fi
cat "$out/report"
grep -qx 'check: accepted' "$out/report"
python3 -B "$src/tools/size.py" "$src/resource/counters.statements" "$src/resource/counters.structured" \
  "$src/resource/queue.statements" "$src/resource/queue.structured" \
  "$src/resource/reconcile.statements" "$src/resource/reconcile.structured"
python3 -B "$src/tools/size.py" "$out/joint.statements" "$out/joint.structured"
python3 -B "$src/tools/size.py" "$out/joint.proofs"
if test "$#" -gt 0
then
  python3 -B "$src/tools/size.py" "$src/resource/twice.statements" "$src/resource/twice.structured"
fi
