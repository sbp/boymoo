# Check the compiler using scope checks on the scheduled expressions.
# Additional proof stems follow the source entry corollaries.
set -eu
d=${KRS_CONTEXT:-build/vm/reader/scope}
s=vm/proofs/reader
c=vm/proofs/constant-use
f=vm/proofs/functions
KRH_CONTEXT="$d" sh "$s/verified.sh" \
  "$c/arguments" "$c/aligned" "$c/variables" "$c/scope" "$c/arity" \
  "$c/dispatch" "$c/legal" "$c/checks" \
  "$f/links" "$f/extension" "$f/sequence" "$f/flow" "$f/transfer" \
  "$f/advance" "$f/finish" "$f/names" "$s/entry" "$s/imports" "$s/input" \
  "$c/operators" "$c/source" "$c/definitions" "$c/oracle" "$c/reader" \
  "$s/program" "$@"
