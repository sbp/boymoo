# Verify one finite derivation for each terminating source evaluation.
# Run from the repository root. Additional proof stems follow KJD-DIRECT.
set -eu
d=${KJD_CONTEXT:-build/vm/derivations/verified}
s=vm/proofs/derivations
KJO_CONTEXT="$d" sh vm/proofs/outcomes/check.sh \
  "$s/a-schedule" "$s/b-trial" "$s/c-interpret" "$s/d-direct" "$@"
