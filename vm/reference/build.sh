# Build the executable specification. Run from the repository root.
set -eu
mkdir -p build/vm
sh bootstrap/light-to-native.sh -e ACL2::KD-MAIN -o build/vm/reference.light \
  vm/machine/read.lisp vm/reference/values.lisp vm/reference/heap.lisp \
  vm/reference/load.lisp vm/reference/execute.lisp
