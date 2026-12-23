# Verify refusal from source through serialized Kestrel rows.
# Run from the repository root. Additional book stems follow KHF-SOURCE.
set -eu
d=${KHF_CONTEXT:-build/vm/refusal/context}
p=vm/proofs/refusal
KRD_CONTEXT="$d" sh vm/proofs/reader/source.sh \
  "$p/a-cause" "$p/b-row" "$p/c-sequence" "$p/d-branch" "$p/e-match" \
  "$p/f-tree" "$p/g-body" "$p/h-replay" "$p/i-program" "$p/j-source" "$@"
