# Check implementation theorems from the repository root.
set -eu
src=vm
out=build/vm/reference-proofs
mkdir -p "$out"

check_book() {
  name=$1
  shift
  for ext in statements structured
  do
    for book
    do
      cat "$src/$book.$ext"
    done > "$out/$name.$ext"
  done
  echo "$name"
  if ! sh structured/compile.sh --check structured/examples/empty.statements \
    "$out/$name.statements" "$out/$name.structured" \
    > "$out/$name.proofs" 2> "$out/$name.log"
  then
    cat "$out/$name.log" >&2
    exit 1
  fi
  cat "$out/$name.log"
  grep -qx 'check: accepted' "$out/$name.log"
}

case ${1-} in
  --absolute|--flat|--tree|--slots)
    if [ "$1" = --absolute ]
    then
      out=build/vm/reference-absolute
      name=stream
      set --
    elif [ "$1" = --slots ]
    then
      out=build/vm/reference-slots
      name=slots
      set -- reference/absolute/flat reference/absolute/tree reference/absolute/slots
    elif [ "$1" = --tree ]
    then
      out=build/vm/reference-tree
      name=tree
      set -- reference/absolute/flat reference/absolute/tree
    else
      out=build/vm/reference-flat
      name=flat
      set -- reference/absolute/flat
    fi
    mkdir -p "$out"
    check_book "$name" account/sample lowering/pool lowering/predicates proofs/expressions \
      lowering/values proofs/registers proofs/placement proofs/branches transfers/stack \
      lowering/lambda proofs/nested/chain proofs/nested/physical reference/registers \
      reference/jumps reference/absolute/stream "$@"
    python3 -B "$src/tools/size.py" "$src/reference/absolute/$name.statements" \
      "$src/reference/absolute/$name.structured"
    python3 -B "$src/tools/size.py" "$out/$name.statements" "$out/$name.structured"
    python3 -B "$src/tools/size.py" "$out/$name.proofs"
    exit 0 ;;
  --equality)
    out=build/vm/reference-equality
    mkdir -p "$out"
    check_book equality account/sample reference/equality/values
    exit 0 ;;
  "") ;;
  *) echo 'Usage: sh vm/reference/check.sh [--equality | --absolute | --flat | --tree | --slots]' >&2; exit 2 ;;
esac

check_book queue account/sample account/heap reference/queue reference/priority \
  reference/drain reference/direct reference/roots reference/components
check_book registers lowering/pool lowering/predicates proofs/expressions \
  lowering/values lowering/formals proofs/registers proofs/placement \
  proofs/branches transfers/stack reference/registers reference/jumps reference/entry
