# Check direct primitive evaluation against the compiled Core program.
# Run from the repository root. Additional book stems follow KQA-REFUSE.
set -eu
d=${KQA_CONTEXT:-build/vm/answers/verified}
s=vm/proofs/answers
KRU_BITS=1 KUT_CONTEXT="$d" sh vm/proofs/reader/text.sh \
  "$s/operations" "$s/table" "$s/lookup" "$s/evaluation" \
  "$s/values" "$s/paths" "$s/entry" "$@"
