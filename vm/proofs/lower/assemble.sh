# Write the lowering books using startup ASSOC-EQUAL.
# Run from the repository root with a file stem as the argument.
set -eu
src=vm/proofs/lower
books="a-pack b-address c-syntax d-macro e-resolve f-source g-step h-input i-execute"
for ext in statements structured
do
  {
    for book in $books
    do
      sed 's/KX-ASSOC/ASSOC-EQUAL/g
           s/kx-assoc/assoc-equal/g' "$src/$book.$ext"
    done
  } > "$1.$ext"
done
