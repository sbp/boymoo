# Run from the repository root.
set -eu
src=vm
out=build/vm/account
mkdir -p "$out"
for ext in statements structured
do
  for book in resource/reverse account/sample account/heap account/closure \
      resource/threshold resource/live resource/bridge resource/run resource/pad \
      resource/rows resource/cross account/blocks account/flow account/reversal
  do
    cat "$src/$book.$ext"
  done > "$out/reversal.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/reversal.statements" "$out/reversal.structured" \
  > "$out/reversal.proofs" 2> "$out/reversal.report"
then
  cat "$out/reversal.report" >&2
  exit 1
fi
cat "$out/reversal.report"
grep -qx 'check: accepted' "$out/reversal.report"
python3 -B "$src/tools/size.py" "$src/account/reversal.statements" "$src/account/reversal.structured"
python3 -B "$src/tools/size.py" "$out/reversal.proofs"
