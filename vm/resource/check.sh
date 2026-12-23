# Run from the repository root.
set -eu
source=vm/resource/reverse
out=build/vm/resource
mkdir -p "$out"
sh vm/compile.sh --core < "$source.core" > "$out/reverse.vm"
cmp "$source.vm" "$out/reverse.vm"
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$source.statements" "$source.structured" > "$out/reverse.proofs" 2> "$out/report"
then
  cat "$out/report" >&2
  exit 1
fi
cat "$out/report"
grep -qx 'check: accepted' "$out/report"
