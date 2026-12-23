# sh vm/build.sh TARGET MODULE EXECUTABLE
#
# Write the executable of a Kestrel module for TARGET, which is x64, a64,
# macos, rv64 or wasm. Any of them can be the machine that this runs on.
# Run from the root of the repository. The first run makes the tools from
# the seed (vm/bootstrap.sh).
set -eu
. vm/native/tools.sh
[ $# -eq 3 ] || {
  echo 'usage: sh vm/build.sh x64|a64|macos|rv64|wasm MODULE EXECUTABLE' >&2
  exit 2
}
is_target "$1" || {
  echo "vm/build.sh: no target '$1'" >&2
  exit 2
}
[ -f "$2" ] || {
  echo "vm/build.sh: no module $2" >&2
  exit 2
}
[ ! -d "$3" ] || {
  echo "vm/build.sh: $3 is a directory" >&2
  exit 2
}
need_tools
work=$(mktemp -d build/vm/build.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
link_module "$tools" "$1" "$2" > "$work/program" || {
  echo "vm/build.sh: $2 is not a well-formed module, or is too large" >&2
  exit 1
}
chmod +x "$work/program"
mv "$work/program" "$3"
