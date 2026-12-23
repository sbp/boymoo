# Verify bounded compilation from source bytes through IR execution.
# Additional proof stems follow the execution theorem.
set -eu
d=${KRD_CONTEXT:-build/vm/reader/module}
s=vm/proofs/reader
KHM_CONTEXT="$d" sh vm/proofs/module/check.sh
base=full
if test "${1-}" = --concrete; then
  shift
  python3 -B "$s/links.py" "$d/full" "$d/concrete"
  base=concrete
fi
sh "$s/join.sh" "$d" "$base" "$s/execute" "$@"
