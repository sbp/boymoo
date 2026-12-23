# Run from the repository root after the branch and ladder checks.
set -eu
src=vm/account/path
out=build/vm/account/path
branch=build/vm/account/branch
ladder=build/vm/reference-ladder/example
mkdir -p "$out"
for ext in statements structured
do
  cat "$ladder.$ext" "$src/path.$ext" > "$out/example.$ext"
done

# The example includes the concrete function body and the compiled rows.
sh structured/compile.sh "$branch.statements" "$out/example.statements" \
  "$out/example.structured" > "$out/example.proofs"
for ext in statements proofs
do
  cat "structured/prelude/prelude.$ext" "$branch.$ext" "$out/example.$ext" \
    > "$out/check.$ext"
done
verify() {
  sh compiler/check.sh structured/examples/empty.statements "$1" "$out/check.proofs"
}
result=$(verify "$out/check.statements")
printf '%s\n' "$result"
test "$result" = accepted

# Change the longest trace's charge by one and require rejection.
sed 's/(IF P (IF Q (QUOTE 11) (QUOTE 10))/(IF P (IF Q (QUOTE 12) (QUOTE 10))/' \
  "$src/path.statements" > "$out/wrong-price.statements"
cat structured/prelude/prelude.statements "$branch.statements" \
  "$ladder.statements" "$out/wrong-price.statements" > "$out/wrong.statements"
case $(verify "$out/wrong.statements") in
  "rejected "*) echo 'Changed instruction charge rejected' ;;
  *) exit 1 ;;
esac
python3 -B vm/tools/size.py "$src/path.statements" "$src/path.structured"
python3 -B vm/tools/size.py "$out/example.statements" "$out/example.structured"
python3 -B vm/tools/size.py "$out/example.proofs"
