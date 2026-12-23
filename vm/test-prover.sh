# Run from the repository root after sh vm/test-checker.sh.
# The compiled prover and its exported Core are required.
set -eu
. compiler/frame.sh
. vm/native/tools.sh
out=build/vm/prover
fast=${1-}
source=build/compiler/prover-build/prover.input
if [ ! -s build/vm/checker/checker.vm ]
then
    echo 'Run sh vm/test-checker.sh to compile the checker.' >&2
    exit 1
fi
mkdir -p "$out"
: > "$out/empty"
cat > "$out/statements" <<'EOF'
(in-package "ACL2")
(defun K-PROJECT (X Y) (CAR (CONS X Y)))
(defthm K-PROJECT-CORRECT
  (EQUAL (K-PROJECT X Y) X)
  KEYWORD::RULE-CLASSES NIL)
EOF
{
    frame_field spec/ground.txt
    frame_field "$out/empty"
    frame_field "$out/statements"
} > "$out/theory"
{
    cat "$out/theory"
    frame_field "$out/empty"
    frame_field "$out/empty"
    frame_field "$out/empty"
} > "$out/request"

compare() {
    name=$1
    result=$out/$name
    echo "$name"
    sh vm/reference/run.sh "build/vm/$name/$name.vm" \
        < "$2" > "$result.reference" 2> "$result.reference.stats"
    cmp "$3" "$result.reference"
    cat "$result.reference.stats"
    sh vm/build.sh "$host" "build/vm/$name/$name.vm" "$result.program"
    "$result.program" < "$2" > "$result.own" 2> "$result.own-stats"
    cmp "$3" "$result.own"
    sed "s/^$host /reference /" "$result.own-stats" | cmp - "$result.reference.stats"
    cat "$result.own-stats"
    if [ "$fast" = --fast ]
    then
        sh vm/execute.sh "build/vm/$name/$name.vm" \
            < "$2" > "$result.fast-output" 2> "$result.fast.stats"
        cmp "$3" "$result.fast-output"
        sed 's/^fast /reference /' "$result.fast.stats" | cmp - "$result.reference.stats"
        cat "$result.fast.stats"
    fi
}

sh vm/compile.sh --core < "$source" > "$out/prover.vm"
wc -c "$source" "$out/prover.vm"
awk '/^fn / {f++; n += $4} END {print f, "functions,", n, "instructions"}' "$out/prover.vm"
build/compiler/prover < "$out/request" > "$out/native.proofs"
compare prover "$out/request" "$out/native.proofs"
wc -c "$out/prover.reference"

{
    cat "$out/theory"
    frame_field "$out/prover.reference"
    frame_field "$out/empty"
} > "$out/proof"
build/compiler/checker < "$out/proof" > "$out/native"
grep -qx accepted "$out/native"
compare checker "$out/proof" "$out/native"
cat "$out/native"
