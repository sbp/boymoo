# Check the translator within limits, deriving the entry maps for each body.
# Run from the repository root. Additional proof stems follow KRH-REFUSE.
set -eu
d=${KRH_CONTEXT:-build/vm/reader/complete}
s=vm/proofs/reader
p=vm/proofs/refusal
c=vm/proofs/constant-use
f=vm/proofs/functions
KRD_CONTEXT="$d" sh "$s/source.sh" --concrete \
  "$p/a-cause" "$p/b-row" "$p/c-sequence" "$p/d-branch" "$p/e-match" \
  "$p/f-tree" "$p/g-body" "$p/h-replay" "$p/i-program" "$p/j-source" \
  "$c/steps" "$c/schedule" \
  "$f/typing" "$f/operators" "$f/fragments" "$f/tree" "$f/lower" "$f/program" \
  "$f/opcodes" "$f/constructors" "$f/numbers" "$f/plans" "$f/validity" \
  "$s/ready" "$s/verified" "$@"
