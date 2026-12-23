# Run from the repository root with the compiled Boymoo tools.
set -eu
p=vm/proofs/constants
d=build/vm/constants
sh "$p/assemble.sh" "$d"
if ! sh structured/compile.sh --check --startup-audit "$d/kernel.statements" \
      "$d/constants.statements" "$d/constants.structured" "$d/kernel.proofs" \
      > "$d/constants.proofs" 2> "$d/check.log"
then
  head -n 16 "$d/check.log" >&2
  exit 1
fi
cat "$d/check.log"
grep -qx 'check: accepted' "$d/check.log"
python3 -B vm/tools/size.py "$d/constants.statements" "$d/constants.structured"
python3 -B vm/tools/size.py "$d/constants.proofs" "$d/kernel.proofs"
