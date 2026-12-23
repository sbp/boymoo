# Check structural theorems with concrete definitions of the four helpers.
# Run from the repository root. Additional theorem names are optional.
set -eu
out=build/vm/lowering/joint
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

        # The definitions in source, formals and frame supply these names.
        sed '/^(defchoose KC-BIND /d
             /^(defchoose KC-VALUES /d' "vm/lowering/context/context.$ext"
        sed '/^(defchoose KC-FORMALS /d
             /^(defchoose KC-SHAPE /d' "vm/lowering/image/image.$ext"
        cat "vm/lowering/writes/writes.$ext"
    } > "$out/joint.$ext"
done

python3 -B vm/lowering/image/audit.py "$out/joint" \
    KSG-COUNT KWR-WRITE-BOUND KY-WIDTH KY-PACKAGES KY-COVERS KY-SOURCES \
    KZ-EQUATION KZ-PRIMITIVE KZ-TRANSFER "$@"
