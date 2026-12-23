# Run from the repository root. The examples extend the call certificate
# book and are checked separately from the general compiler theorems.
set -eu
out=build/vm/lowering
sh vm/lowering/check.sh
for ext in statements structured
do
    cat "$out/calls.$ext" > "$out/examples.$ext"
done

# F takes a number X. G adds one. The ordinary body adds the results
# of two identical calls of G. A single key for G suffices.
example() {
    cat >> "$out/examples.statements" <<EOF
(defthm KU-$1
  (EQUAL
   (KU-RETURNS (QUOTE T) (QUOTE (K-F 3)) (QUOTE $2) (QUOTE $3)
               (QUOTE ((K-F (X) $4) (K-G (Y) (BINARY-+ Y ONE) (ONE . 1))))
               (QUOTE (((K-F 3) . 8) ((K-G 3) . 4)
                       ((BINARY-+ 4 4) . 8) ((BINARY-+ 3 1) . 4)))
               (QUOTE (((BINARY-+ 4 4) 8) ((BINARY-+ 3 1) 4))))
   (QUOTE $5))
  KEYWORD::RULE-CLASSES NIL)
EOF
    printf '(proof KU-%s :by (:eval))\n' "$1" >> "$out/examples.structured"
}

keys='((BINARY-+ 4 4) (K-G 3) (BINARY-+ 3 1))'
body='(BINARY-+ (K-G X) (K-G X))'
example SHARED 8 "$keys" "$body" T
example WRONG 7 "$keys" "$body" NIL
example BODY-MISMATCH 8 "$keys" '(K-G X)' NIL
example MISSING 8 '((BINARY-+ 4 4) (K-G 3))' "$body" NIL
example CYCLE 8 NIL '(K-F X)' NIL

sh structured/compile.sh --check structured/examples/empty.statements \
    "$out/examples.statements" "$out/examples.structured" \
    > "$out/examples.proofs" 2> "$out/examples.log" ||
    { cat "$out/examples.log" >&2; exit 1; }
cat "$out/examples.log"
grep -qx 'check: accepted' "$out/examples.log"
