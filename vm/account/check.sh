# Run from the repository root.
set -eu
case ${1-} in
  '') set -- sample blocks prefix flow heap closure forward order cursor ;;
  --prefix) set -- prefix ;;
  --twice) set -- twice ;;
  --sparse) set -- sparse ;;
  --space) set -- space ;;
  --words) set -- words ;;
  *) echo 'Usage: sh vm/account/check.sh [--prefix | --twice | --sparse | --space | --words]' >&2; exit 2 ;;
esac
out=build/vm/account
mkdir -p "$out"
for ext in statements structured
do
  cat vm/account/blocks."$ext" vm/account/prefix."$ext" > "$out/prefix.$ext"
  cat vm/account/blocks."$ext" vm/account/flow."$ext" > "$out/flow.$ext"
  cat vm/account/heap."$ext" vm/account/closure."$ext" > "$out/closure.$ext"
  cat "$out/closure.$ext" vm/account/forward."$ext" > "$out/forward.$ext"
  cat "$out/forward.$ext" vm/account/order."$ext" > "$out/order.$ext"
  cat "$out/forward.$ext" vm/account/words."$ext" > "$out/words.$ext"
  cat vm/account/sample."$ext" "$out/order.$ext" \
      vm/resource/threshold."$ext" vm/resource/rename."$ext" \
      vm/resource/roots."$ext" vm/resource/sweep."$ext" \
      vm/account/cursor."$ext" > "$out/cursor.$ext"
  cat "$out/cursor.$ext" vm/account/twice."$ext" > "$out/twice.$ext"
  cat "$out/cursor.$ext" vm/account/sparse."$ext" > "$out/sparse.$ext"
  cat "$out/sparse.$ext" vm/account/space."$ext" > "$out/space.$ext"
done
for name
do
  source=vm/account/$name
  case "$name" in
    prefix|flow|closure|forward|order|cursor|twice|sparse|space|words) source=$out/$name ;;
  esac
  if ! sh structured/compile.sh --check structured/examples/empty.statements \
    "$source.statements" "$source.structured" > "$out/$name.proofs" 2> "$out/$name.report"
  then
    cat "$out/$name.report" >&2
    exit 1
  fi
  cat "$out/$name.report"
  grep -qx 'check: accepted' "$out/$name.report"
done
