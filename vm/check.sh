# Check the compiler and resource theorems from the repository root.
# Each group includes its dependencies once, in admission order.
set -eu
src=vm
out=build/vm/check
mkdir -p "$out"

translation_input() {
  program="$src/resource/reverse"
  sh vm/compile.sh --core < "$program.core" > "$out/reverse.vm"
  cmp "$program.vm" "$out/reverse.vm"
  test "$(tail -1 "$program.core")" = '(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE KR-REVERSE))'
  # Include both Core functions and quote each emitted line as one string.
  # The comparison above fixes the alphabet and the final line feed.
  {
    sed '$d' "$program.core"
    printf '(defun KRM-LISTING NIL (QUOTE ('
    awk '{printf "%s\"%s\"", (NR>1 ? " " : ""), $0}' "$out/reverse.vm"
    printf ')))\n'
  } > "$out/input.statements"
}

check_group() {
  name=$1
  shift
  echo "$name"
  for ext in statements structured
  do
    for book
    do
      if test "$book.$ext" = resource/actual.statements
      then
        cat "$out/input.statements"
      fi
      cat "$src/$book.$ext"
    done > "$out/$name.$ext"
  done
  if ! sh structured/compile.sh --check structured/examples/empty.statements \
    "$out/$name.statements" "$out/$name.structured" \
    > "$out/$name.proofs" 2> "$out/$name.log"
  then
    cat "$out/$name.log" >&2
    exit 1
  fi
  cat "$out/$name.log"
  grep -qx 'check: accepted' "$out/$name.log"
  python3 -B "$src/tools/size.py" "$out/$name.statements" "$out/$name.structured"
  python3 -B "$src/tools/size.py" "$out/$name.proofs"
}

mode=${1-}
set -- resource/reverse account/sample account/heap \
  account/closure resource/threshold resource/live resource/bridge resource/run \
  resource/pad resource/rows resource/cross

case "$mode" in
  --physical|--translation)
    set -- "$@" resource/rename resource/sweep resource/history resource/sites \
      resource/length resource/roots account/forward account/order account/cursor \
      resource/fresh account/blocks account/flow account/reversal resource/valid
    if test "$mode" = --translation
    then
      translation_input
      check_group translation "$@" account/sparse resource/width resource/actual
      python3 -B "$src/tools/size.py" "$out/input.statements" \
        "$src/resource/width.statements" "$src/resource/width.structured" \
        "$src/resource/actual.statements" "$src/resource/actual.structured"
      exit 0
    fi
    check_group physical "$@"
    python3 -B "$src/tools/size.py" "$src/resource/fresh.statements" "$src/resource/fresh.structured" \
      "$src/resource/valid.statements" "$src/resource/valid.structured"
    exit 0 ;;
  --history)
    check_group history "$@" resource/rename resource/sweep resource/history resource/sites resource/length
    python3 -B "$src/tools/size.py" "$src/resource/history.statements" "$src/resource/history.structured" \
        "$src/resource/sites.statements" "$src/resource/sites.structured" \
        "$src/resource/length.statements" "$src/resource/length.structured"
    exit 0 ;;
  "") ;;
  *) echo "Usage: sh vm/check.sh [--history | --physical | --translation]" >&2; exit 2 ;;
esac

check_group compiler lowering/pool lowering/predicates proofs/expressions \
  lowering/link proofs/index lowering/values lowering/directory lowering/formals \
  proofs/registers proofs/placement proofs/trace \
  transfers/stack transfers/predicate lowering/delivery proofs/frame \
  proofs/branches lowering/lambda proofs/source lowering/calls proofs/binding
check_group resources "$@"
