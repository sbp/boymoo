# Verify the first book of vm/proofs/reader/used.sh. It relates the
# translator of vm/compiler, KC-MAIN, to the source and to the direct
# interpretation of the module, which computes a primitive at each row.
# Run from the repository root. Additional proof stems follow KUM-PLAN.
set -eu
d=${KUM_CONTEXT:-build/vm/reader/direct}
s=vm/proofs/reader
p=vm/proofs/functions
a=vm/proofs/answers
i=vm/proofs/direct-ir
KJD_CONTEXT="$d" sh vm/proofs/derivations/decoded.sh \
  "$p/requirements" "$a/budget" "$a/unbounded" "$s/chains" "$s/construct" \
  "$p/indices" "$p/unary" "$p/entry-arity" "$a/domain" \
  "$i/a-lookup" "$i/b-step" "$i/c-scan" "$i/d-body" "$i/e-trace" \
  "$i/f-trial" "$i/g-observe" "$s/direct" "$@"
