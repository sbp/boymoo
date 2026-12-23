# The caller supplies the compiler module, its work folder, a file
# called input in that folder, and the expected output module. Every
# target that runs here builds and runs the compiler.
. vm/native/tools.sh
machines=$(runnable)

build_compilers() {
    for target in $machines
    do
        sh vm/build.sh "$target" "$compiler" "$work/compiler-$target"
    done
}

check_compilation() {
    first=
    for target in $machines
    do
        command=$(runner "$target")
        timeout 120 $command "$work/compiler-$target" < "$work/input" \
            > "$work/$target.vm" 2> "$work/$target.stats"
        cmp "$module" "$work/$target.vm"
        awk -v target="$target" '
            NF != 5 || $1 != target || $2 != "instructions" || $4 != "peak-bytes" ||
                $3 !~ /^[0-9]+$/ || $5 !~ /^[0-9]+$/ { exit 1 }
            END { if (NR != 1) exit 1 }
        ' "$work/$target.stats"
        [ -n "$first" ] || first=$target
        sed "s/^$target /$first /" "$work/$target.stats" | cmp - "$work/$first.stats"
    done
}
