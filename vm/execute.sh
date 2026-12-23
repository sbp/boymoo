# sh vm/execute.sh MODULE < INPUT > OUTPUT
# Run the fixed fast VM on the supplied module and standard input.
set -eu
if [ "$#" -ne 1 ]; then echo "usage: sh vm/execute.sh MODULE" >&2; exit 2; fi
work=$(mktemp -d build/vm/exec.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
sh vm/frame.sh "$1" > "$work/frame"
build/vm/fast < "$work/frame"
