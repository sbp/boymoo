# Run from the repository root.
set -eu
case ${1-} in
  '') set -- sample blocks prefix flow heap closure cursor quota pairs ;;
  --prefix) set -- prefix ;;
  --twice) set -- twice ;;
  --sparse) set -- sparse ;;
  --space) set -- space ;;
  --address) set -- address ;;
  --distance) set -- distance ;;
  --early) set -- early ;;
  *) echo 'Usage: sh vm/account/check.sh [--prefix | --twice | --sparse | --space | --address | --distance | --early]' >&2; exit 2 ;;
esac
out=build/vm/account
mkdir -p "$out"
for ext in statements structured
do
  cat vm/account/blocks."$ext" vm/account/prefix."$ext" > "$out/prefix.$ext"
  cat vm/account/blocks."$ext" vm/account/flow."$ext" > "$out/flow.$ext"
  cat vm/account/heap."$ext" vm/account/closure."$ext" > "$out/closure.$ext"
  cat vm/account/sample."$ext" "$out/closure.$ext" \
      vm/resource/threshold."$ext" vm/resource/rename."$ext" \
      vm/resource/roots."$ext" vm/resource/sweep."$ext" \
      vm/account/cursor."$ext" > "$out/cursor.$ext"
  cat "$out/cursor.$ext" vm/account/twice."$ext" > "$out/twice.$ext"
  cat "$out/cursor.$ext" vm/account/sparse."$ext" > "$out/sparse.$ext"
  cat "$out/sparse.$ext" vm/account/quota."$ext" > "$out/quota.$ext"
  cat "$out/quota.$ext" vm/account/early."$ext" > "$out/early.$ext"
  cat vm/account/sample."$ext" vm/account/pairs."$ext" > "$out/pairs.$ext"
  cat "$out/sparse.$ext" vm/account/space."$ext" > "$out/space.$ext"
  cat "$out/space.$ext" vm/account/address."$ext" > "$out/address.$ext"
  cat "$out/space.$ext" vm/account/quota."$ext" vm/account/address."$ext" \
      vm/account/pairs."$ext" vm/account/distance."$ext" vm/account/tables."$ext" > "$out/distance.$ext"
done
for name
do
  source=vm/account/$name
  case "$name" in
    prefix|flow|closure|cursor|twice|sparse|quota|pairs|space|address|distance|early) source=$out/$name ;;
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
