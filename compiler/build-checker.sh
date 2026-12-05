# Build the compiled checker from the repository root.
set -eu
exec sh checker/build.sh "$@"
