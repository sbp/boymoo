# Verify source determinacy and the interpretation of finite answers.
# Run from the repository root. Additional proof stems follow KQN-SAME.
set -eu
d=${KQN_CONTEXT:-build/vm/answers/limit}
s=vm/proofs/answers
KQB_CONTEXT="$d" sh "$s/decoded.sh" "$s/budget" "$s/unbounded" "$@"
