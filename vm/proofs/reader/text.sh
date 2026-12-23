# Check the compiler equations, the source evaluator and frame safety.
# Other proof stems may follow the theorems about KC-MAIN.
set -eu
d=${KUT_CONTEXT:-build/vm/reader/text}
s=vm/proofs/reader
f=vm/proofs/functions
KRX_CONTEXT="$d" sh vm/proofs/source-eval/check.sh \
  "$f/addresses" "$f/concatenation" "$f/results" "$f/reads" "$f/moves" "$f/control" \
  "$f/bounds" "$f/targets" "$f/joins" "$f/fallthrough" "$f/branches" "$f/paths" \
  "$f/width" "$f/frames" "$f/loaded" "$f/source" \
  "$s/depth" "$s/extra" "$s/choice" "$s/equations" "$s/recursion" \
  "$s/names" "$s/forms" "$s/indexed" "$s/entrypoint" "$@"
