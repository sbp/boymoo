# Verify frame widths in the serialized compiler output.
set -eu
d=${KFW_CONTEXT:-build/vm/functions/frames}
p=vm/proofs/functions
KRS_CONTEXT="$d" sh vm/proofs/reader/scope.sh \
  "$p/addresses" "$p/concatenation" "$p/results" "$p/reads" "$p/moves" "$p/control" \
  "$p/bounds" "$p/targets" "$p/joins" "$p/fallthrough" "$p/branches" "$p/paths" \
  "$p/width" "$p/frames" "$p/loaded" "$p/source" "$@"
