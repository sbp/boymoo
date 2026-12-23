# Run from the repository root.
set -eu
src=vm
out=build/vm/transfers
mkdir -p "$out"
case ${1-} in
  --numeric|--graph|--unique|--price)
    name=${1#--}
    for ext in statements structured
    do
      for book in account/sample lowering/pool lowering/predicates proofs/expressions \
                  lowering/values proofs/registers proofs/placement proofs/branches transfers/stack \
                  lowering/lambda proofs/nested/chain proofs/nested/physical reference/registers \
                  reference/jumps reference/absolute/stream reference/absolute/flat \
                  reference/absolute/tree transfers/numeric
      do
        cat "$src/$book.$ext"
      done > "$out/$name.$ext"
      if test "$name" = price
      then
        for book in account/blocks account/prefix account/flow account/branch transfers/price
        do
          cat "$src/$book.$ext" >> "$out/$name.$ext"
        done
      elif test "$name" != numeric
      then
        cat "$src/transfers/graph.$ext" >> "$out/$name.$ext"
      fi
      if test "$name" = unique
      then
        cat "$src/transfers/unique.$ext" >> "$out/$name.$ext"
      fi
    done ;;
  "")
    name=stack
    for ext in statements structured
    do
      cat "$src/lowering/predicates.$ext" "$src/proofs/expressions.$ext" \
          "$src/proofs/registers.$ext" "$src/proofs/placement.$ext" \
          "$src/transfers/stack.$ext" "$src/transfers/predicate.$ext" > "$out/$name.$ext"
    done ;;
  *) echo 'Usage: sh vm/transfers/check.sh [--numeric | --graph | --unique | --price]' >&2; exit 2 ;;
esac
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/$name.statements" "$out/$name.structured" > "$out/$name.proofs" 2> "$out/$name.log"
then
  cat "$out/$name.log" >&2
  exit 1
fi
cat "$out/$name.log"
grep -qx 'check: accepted' "$out/$name.log"

python3 -B "$src/tools/size.py" "$src/transfers/$name.statements" "$src/transfers/$name.structured"
python3 -B "$src/tools/size.py" "$out/$name.statements" "$out/$name.structured"
python3 -B "$src/tools/size.py" "$out/$name.proofs"
