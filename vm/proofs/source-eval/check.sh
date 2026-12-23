# Verify execution and refusal for the resolved source program.
# Run from the repository root. Additional proof stems follow KRX-REFUSE.
set -eu
d=${KRX_CONTEXT:-build/vm/source-eval/verified}
p=vm/proofs/source-eval
KRS_CONTEXT="$d" sh vm/proofs/reader/scope.sh \
  "$p/a-source" "$p/b-lexical" "$p/c-task" "$p/d-children" \
  "$p/e-world" "$p/f-eval" "$p/g-failure" "$p/h-plan" "$p/i-forms" \
  "$p/j-call" "$p/k-resolution" "$p/l-directory" "$p/m-program" \
  "$p/n-keys" "$p/o-done" "$p/p-result" "$@"
