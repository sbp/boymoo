# Verify execution using the function bodies and constants from
# the serialized module. Run from the repository root.
# Further arguments name additional proof book stems.
set -eu
d=${KHM_CONTEXT:-build/vm/module/context}
p=vm/proofs
c=$p/constant-use
KHB_CONTEXT="$d" sh "$p/bodies/context.sh" \
  "$c/keys" "$c/bindings" "$c/lookup" "$c/fit" "$c/vector" "$c/entry" "$c/body" \
  "$p/functions/directory" "$p/module/data" "$p/module/execution" "$@"
