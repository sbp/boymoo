# Run after the constant directory's setup.sh with the same build directory.
set -eu
export LC_ALL=C
p=vm/proofs/serialization
d=$1

# KC-ROWS contains a literal newline in the Light reader's output.
# KC-COPY and KC-FIELDS have termination proofs in the base book.
sed -n '/^(defun ACL2::KC-ROWS /{N;p;}' "$d/compiler.core" |
  sed 's/ KEYWORD::MODE KEYWORD::PROGRAM//g' > "$d/tokens.statements"
test "$(grep -c '^(defun ACL2::KC-ROWS ' "$d/tokens.statements")" = 1
cat "$p/rows.statements" >> "$d/tokens.statements"
sed '/^(termination kc-copy /,+1d
     /^(termination kc-fields /,+1d' "$p/rows.structured" > "$d/tokens.structured"
for book in strings division digits places-results decimal tokens
do
  cat "$p/$book.statements" >> "$d/tokens.statements"
  cat "$p/$book.structured" >> "$d/tokens.structured"
done
