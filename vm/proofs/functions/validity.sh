# Verify instruction formation against the full module proof.
# Run from the repository root. Additional arguments are proof stems.
set -eu
d=${KFX_CONTEXT:-build/vm/functions/validity}
p=vm/proofs/functions
KHM_CONTEXT="$d" sh vm/proofs/module/check.sh \
  "$p/typing" "$p/operators" "$p/fragments" "$p/tree" "$p/lower" "$p/program" \
  "$p/opcodes" "$p/constructors" "$p/numbers" "$p/plans" "$p/validity" "$@"
