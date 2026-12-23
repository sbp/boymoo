# Run from the repository root with the compiled Boymoo tools.
set -eu
p=vm/proofs/constants
d=$1
sh "$p/setup.sh" "$d"
sh vm/proofs/serialization/tokens.sh "$d"
for ext in statements structured
do
  {
    cat "$d/base.$ext" "$d/tokens.$ext" vm/proofs/serialization/lines.$ext
    for book in digits hex decode tree record effect join number literal datum store rows leaves lexical
    do
      cat "$p/$book.$ext"
    done
  } > "$d/constants.$ext"
done
