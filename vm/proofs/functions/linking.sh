# Verify the correspondence between source names and final indices.
# Run from the repository root. Additional arguments are proof stems.
set -eu
d=${KFR_CONTEXT:-build/vm/functions/linking}
p=vm/proofs/functions
KRD_CONTEXT="$d" sh vm/proofs/reader/source.sh --concrete \
  "$p/typing" "$p/operators" "$p/fragments" "$p/tree" "$p/lower" "$p/program" \
  "$p/opcodes" "$p/constructors" "$p/numbers" "$p/plans" "$p/validity" \
  "$p/links" "$p/extension" "$p/sequence" "$p/flow" "$p/transfer" \
  "$p/advance" "$p/finish" "$p/names" "$@"
