# Run from the repository root. An optional directory holds
# WebAssembly files for decoding and validation only.
set -eu
[ "$#" -le 1 ] || exit 2
out=build/vm/wasm/model
mkdir -p "$out"

compile_model() {
  entry=$1
  executable=$2
  set --
  for source in $(sh isa/wasm/build.sh --files)
  do
    set -- "$@" "$source"
  done
  sh bootstrap/light-to-native.sh -e "BOYMOO-ISA::$entry" -o "$out/$executable" "$@"
}

compile_model WASM-MAIN simulate
compile_model WASM-MODULE-CHECK-MAIN validate
sh vm/build.sh wasm vm/resource/reverse.vm build/vm/wasm/model/reverse.wasm
python3 -B vm/test-fast.py --target wasm
python3 -B vm/wasm/model.py "$@"
