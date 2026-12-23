# Verify instruction-local primitive evaluation against the finite witness.
# Run from the repository root. Additional stems follow KJE-EQUIVALENT.
set -eu
d=${KJE_CONTEXT:-build/vm/direct-ir/verified}
s=vm/proofs/direct-ir
KJD_CONTEXT="$d" sh vm/proofs/derivations/decoded.sh \
  "$s/a-lookup" "$s/b-step" "$s/c-scan" "$s/d-body" \
  "$s/e-trace" "$s/f-trial" "$s/g-observe" "$@"
