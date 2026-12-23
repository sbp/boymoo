# Extract the definitions and lemmas used by the row semantics.
# Run from the repository root.
set -eu
out=build/vm/ir
mkdir -p "$out"
for ext in statements structured
do
  {
    for book in lowering/pool lowering/predicates proofs/expressions \
                lowering/link proofs/index lowering/values lowering/directory lowering/formals \
                proofs/registers proofs/placement proofs/trace transfers/stack transfers/predicate \
                lowering/delivery proofs/frame proofs/branches lowering/lambda proofs/source \
                lowering/calls proofs/binding account/sample account/heap reference/queue \
                reference/priority lowering/shape/frame lowering/index/actual lowering/index/id \
                lowering/shape/dispatch lowering/schedule/schedule
    do
      cat "vm/$book.$ext"
    done
    sed '/^(defchoose KC-BIND /d
         /^(defchoose KC-VALUES /d' "vm/lowering/context/context.$ext"
    for book in reference/absolute/tree transfers/graph transfers/unique \
                proofs/compose/a-first proofs/compose/b-eval
    do
      cat "vm/$book.$ext"
    done
  } > "$out/base.$ext"
done
python3 -B vm/lowering/image/audit.py "$out/base" \
  KUE-COMBINE KUE-TERM-VALUE KUE-LIST-VALUE KUE-CALL-VALUE KTF-OFF KTF-HIT-T \
  KDF-EQUAL KUD-NONEMPTY KD-LEQ KD-TRANSITIVE KA-IRREFLEXIVE KM-ZERO KM-NEXT \
  KSC-RUN KZ-TRAP KZ-PRIMITIVE KZ-EQUATION KZ-TRANSFER KZ-APPEND KC-BIND KC-MOVE KC-RETURN
