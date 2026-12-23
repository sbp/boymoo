# Verify call signatures and the decision to omit package records.
set -eu
d=${KFO_CONTEXT:-build/vm/functions/packages}
p=vm/proofs/functions
KQA_CONTEXT="$d" sh vm/proofs/answers/check.sh \
  "$p/signatures" "$p/sites" "$p/actuals" "$p/applications" \
  "$p/vectors" "$p/resolved" "$p/arity" \
  vm/proofs/answers/free \
  "$p/inspection" "$p/needed" "$p/retained" "$p/omitted" \
  "$p/requirements" "$p/indices" "$p/unary" "$p/entry-arity" "$@"
