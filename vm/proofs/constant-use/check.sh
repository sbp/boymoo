# Check the constant proofs with the expression compiler and its lowering.
# Run from the repository root.
set -eu
d=${USE_DIR:-build/vm/constant-use}
p=vm/proofs/constant-use
mkdir -p "$d"
sh vm/proofs/lower/assemble.sh "$d/physical"
set -- "$d/physical"
for book in keys plan bindings lookup fit
do
  set -- "$@" "$p/$book"
done
CONTEXT_DIR="$d" sh vm/proofs/constants/context.sh "$@"
