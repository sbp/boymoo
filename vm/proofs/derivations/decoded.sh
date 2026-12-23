# Verify the finite derivation with package data decoded from the image.
# Additional proof stems follow KJD-DECODED.
set -eu
d=${KJD_CONTEXT:-build/vm/derivations/decoded}
s=vm/proofs/derivations
KQB_CONTEXT="$d" sh vm/proofs/answers/decoded.sh \
  "$s/a-schedule" "$s/b-trial" "$s/c-interpret" "$s/d-direct" \
  "$s/e-decoded" "$@"
