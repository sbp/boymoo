# Verify order independence and observation of the emitted IR.
# Run from the repository root. Additional proof stems follow KJO-DIRECT.
set -eu
d=${KJO_CONTEXT:-build/vm/outcomes/verified}
s=vm/proofs/outcomes
KQA_CONTEXT="$d" sh vm/proofs/answers/check.sh \
  "$s/a-loaded" "$s/b-compare" "$s/c-row" "$s/d-scan" \
  "$s/e-table" "$s/f-valid" "$s/g-build" "$s/h-cover" \
  "$s/i-unique" "$s/j-trace" "$s/k-exclude" "$s/l-behavior" \
  "$s/m-observe" "$s/n-actual" "$s/o-stable" "$s/p-direct" "$@"
