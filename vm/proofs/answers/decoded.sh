# Verify direct IR semantics with package records read from the module.
# Run from the repository root. Additional proof stems follow KQB-IR.
set -eu
d=${KQB_CONTEXT:-build/vm/answers/decoded}
f=vm/proofs/functions
a=vm/proofs/answers
KJO_CONTEXT="$d" sh vm/proofs/outcomes/check.sh \
  "$f/signatures" "$f/sites" "$f/actuals" "$f/applications" \
  "$f/vectors" "$f/resolved" "$f/arity" \
  "$a/free" "$f/inspection" "$f/needed" "$f/retained" "$f/omitted" \
  "$a/absence" "$a/parts" "$a/children" "$a/neutral" "$a/decoded" "$@"
