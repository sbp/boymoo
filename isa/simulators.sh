# sh isa/simulators.sh [DIRECTORY]
#
# Compile the four theories as simulators for this machine and compare each
# with real executions. The seeds of bootstrap/, interpreters of Alpha, run
# in the simulators and, for this machine, natively. They must write the
# same bytes and exit with the same status. The compiled program is one
# that Boymoo's compiler writes for x86-64 Linux. The comparison for A64
# needs macOS on Apple silicon, and that for WebAssembly Node.js 22 or
# later. DIRECTORY is build/isa/simulators unless it is given. Run from the
# root of the repository, after the compiler is built.
set -eu
. compiler/target.sh
need_machine_target isa/simulators.sh
out=${1:-build/isa/simulators}
mkdir -p "$out"
seed=bootstrap/alpha.$machine
beta=bootstrap/beta-to-alpha.alpha
gamma=bootstrap/gamma-to-native.beta

simulator() {
  entry=$1
  name=$2
  shift 2
  sh isa/native.sh -e "BOYMOO-ISA::$entry" -h 256 -o "$out/$name" "$@"
}

simulator RV64-MAIN rv64 isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp \
  isa/elf/elf.lisp isa/linux/linux.lisp isa/rv64/state.lisp isa/rv64/decode.lisp \
  isa/rv64/execute.lisp isa/rv64/syscall.lisp isa/rv64/step.lisp isa/rv64/load.lisp \
  isa/rv64/behaviour.lisp
sh isa/rv64/validate.sh "$out/rv64" bootstrap/alpha.rv64 "$seed" "$beta" "$gamma"

simulator X64-MAIN x64 $(sh isa/x64/build.sh --files)
sh isa/x64/validation/seed.sh "$out/x64" bootstrap/alpha.x64 "$seed" "$out/x64-seed"
sh isa/x64/validation/compiled.sh build/light-to-native/light-to-core.native \
  build/compiler/compiler-2 "$out/x64" "$out/x64-compiled"

A64_BUILD=$out/a64 sh isa/a64/build.sh native
if [ "$machine" = macos ]
then
  A64_BUILD=$out/a64 sh isa/a64/test-behaviour.sh "$seed" bootstrap/alpha.a64
else
  echo "The A64 simulator was built and not compared."
fi

simulator WASM-MAIN wasm $(sh isa/wasm/build.sh --files)
if node -e 'process.exit(parseInt(process.versions.node) < 22 ? 1 : 0)' 2> "$out/node.log"
then
  node isa/wasm/differential.mjs --simulator "$out/wasm" --seeds bootstrap/alpha.wasm "$seed" \
    --writer "$beta" "$gamma"
else
  echo "The WebAssembly simulator was built and not compared."
fi
echo "The simulators agree with real executions."
