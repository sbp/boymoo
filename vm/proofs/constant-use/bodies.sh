# Verify the entry conditions in the integrated function body proof.
# Run from the repository root.
set -eu
d=${ENTRY_DIR:-build/vm/constant-use/entry}
p=vm/proofs/constant-use
set --
# The function book supplies plan.
for book in keys bindings lookup fit vector entry body
do
  set -- "$@" "$p/$book"
done
set -- "$@" vm/proofs/functions/directory "$p/steps" "$p/schedule"
for book in arguments aligned variables scope arity dispatch legal checks
do
  set -- "$@" "$p/$book"
done
KHB_CONTEXT="$d" sh vm/proofs/bodies/context.sh "$@"
