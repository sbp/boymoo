# Compile the ACL2 Core checker from the repository root.
set -eu

sources='checker/src/package.core
checker/src/text.core
checker/src/reader.core
checker/src/terms.core
checker/src/admission.core
checker/src/rules.core
checker/src/proofs.core
checker/src/check.core
checker/src/entry.core'

if [ "$#" -eq 1 ] && [ "$1" = --sources ]; then
    printf '%s\n' "$sources"
    exit 0
fi

usage() {
    printf '%s\n' 'Run sh checker/build.sh [--sources | --program | EXECUTABLE] from the repository root.' >&2
    exit 2
}
[ "$#" -le 1 ] && [ -f compiler/target.sh ] || usage

export LC_ALL=C
. compiler/target.sh
need_machine_target checker/build.sh

program() {
    for file in $sources; do
        cat "$file" || return
        printf '\n' || return
    done
    entry_statement BOYMOO-CHECKER::MAIN && target_statement "$machine"
}

case ${1-} in
    --program) program; exit ;;
    -*) usage ;;
esac
need_compiler checker/build.sh

output=${1:-build/compiler/checker}
if [ -d "$output" ]; then
    printf 'checker/build.sh: the executable path %s is a directory\n' "$output" >&2
    exit 1
fi
directory=$(dirname "$output")
mkdir -p "$directory"
work=$(mktemp -d "$directory/.checker-build.XXXXXX")
trap 'rm -f "$work/input" "$work/checker"; rmdir "$work"' 0
trap 'exit 1' HUP INT TERM

program > "$work/input"

if ! "$compiler" < "$work/input" > "$work/checker" || [ ! -s "$work/checker" ]; then
    printf 'checker/build.sh: the compiler failed on %s\n' "$output" >&2
    exit 1
fi
chmod +x "$work/checker"
mv "$work/checker" "$output"
