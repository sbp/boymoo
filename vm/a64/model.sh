# Build the executable A64 behaviour function from the repository root.
set -eu
mkdir -p build/vm/a64-tools
sh bootstrap/light-to-native.sh -e BOYMOO-ISA::A64-MEASURED-MAIN \
  -o build/vm/a64-tools/model \
  isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp \
  isa/elf/elf.lisp isa/linux/linux.lisp isa/a64/state.lisp \
  isa/a64/decode.lisp isa/a64/darwin.lisp isa/a64/system.lisp \
  isa/a64/macho.lisp isa/a64/exec.lisp isa/a64/run.lisp \
  isa/a64/behaviour.lisp
