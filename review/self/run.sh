# Prove the checker's source and startup dependencies from the repository root.
set -eu
export LC_ALL=C

if [ "$#" -gt 1 ]; then
    printf '%s\n' 'Usage: sh review/self/run.sh [STARTUP-STATEMENTS]' >&2
    exit 2
fi

out=${BOYMOO_SCRATCH:-build/self}
startup=${1:-build/export/library.statements}

python3 -B review/self/prepare.py "$out" "$startup"
: > "$out/empty"
cat "$out/library.statements" "$out/checker.statements" > "$out/combined.statements"
cat "$out/library.aids" "$out/checker.aids" > "$out/combined.aids"
BOYMOO_SCRATCH=$out sh prover/driver/prove.sh "$out/empty" "$out/combined.statements" \
    "$out/combined.aids" > "$out/combined.proofs"
python3 -B review/self/entries.py "$out"
python3 -B review/self/derivations.py "$out"
python3 -B review/verify.py "$out"
