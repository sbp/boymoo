# Run from the repository root with the bootstrap products available. Each
# tool, compiled by Kestrel, runs on the reference machine and as an
# executable of this machine.
# Pass --fast to compare both interpreters on both compilers.
set -eu
. compiler/target.sh
. vm/native/tools.sh
need_machine_target test-bootstrap.sh
out=build/vm/bootstrap
mkdir -p "$out"
compiler_world_text > "$out/world"
{
    cat build/bootstrap/core-to-native.core
    compiler_entry_statement "$out/world"
} > "$out/native.core"

translate() {
    name=$1
    source=$2
    program=$3
    native=$4
    module=$out/$name.vm
    sh vm/compile.sh --core < "$source" > "$module"
    echo "$name"
    awk '/^fn / {f++; n += $4} END {print f, "functions,", n, "instructions"}' "$module"
    "$native" < "$program" > "$out/$name.expected"
    sh vm/reference/run.sh "build/vm/bootstrap/$name.vm" \
        < "$program" > "$out/$name.output" 2> "$out/$name.stats"
    cmp "$out/$name.expected" "$out/$name.output"
    wc -c "$out/$name.output"
    cat "$out/$name.stats"
    sh vm/build.sh "$host" "$module" "$out/$name.program"
    "$out/$name.program" < "$program" > "$out/$name.own" 2> "$out/$name.own-stats"
    cmp "$out/$name.expected" "$out/$name.own"
    sed "s/^$host /reference /" "$out/$name.own-stats" | cmp - "$out/$name.stats"
    cat "$out/$name.own-stats"
    if [ "$fast" = --fast ]
    then
        sh vm/execute.sh "build/vm/bootstrap/$name.vm" \
            < "$program" > "$out/$name.result" 2> "$out/$name.fast-stats"
        cmp "$out/$name.expected" "$out/$name.result"
        sed 's/^fast /reference /' "$out/$name.fast-stats" | cmp - "$out/$name.stats"
        cat "$out/$name.fast-stats"
    fi
}

fast=${1-}
printf '%s\n' '(in-package "ACL2")' '(defun KE-SAMPLE (x) (if (equal x "") "empty" x))' \
    > "$out/sample.light"
translate light bootstrap/light-to-core.core "$out/sample.light" build/light-to-native/light-to-core.native
{
    cat "$out/light.output"
    entry_statement ACL2::KE-SAMPLE
    target_statement "$machine"
} > "$out/sample.core"
translate native "$out/native.core" "$out/sample.core" build/compiler/compiler-2
chmod +x "$out/native.output"
printf 'empty' > "$out/empty"
printf 'a\000\377' > "$out/bytes"
: > "$out/zero"
"$out/native.output" < "$out/zero" | cmp - "$out/empty"
"$out/native.output" < "$out/bytes" | cmp - "$out/bytes"
