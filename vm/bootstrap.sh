# sh vm/bootstrap.sh [TARGET]
#
# Build Kestrel for TARGET from the seed of this machine, an interpreter of
# Alpha. TARGET is x64, a64, macos, rv64 or wasm, by default this machine.
# The result, build/vm/tools/TARGET, is all that TARGET needs to compile
# programs for any of the five. Run from the root of the repository.
#
#   alpha.HOST beta-to-alpha.alpha gamma-to-native.beta > gamma
#   alpha.HOST gamma TARGET PROGRAM.gamma > PROGRAM
#   stage0 WORLD vm/compiler/*.lisp > compiler.vm
#   emit.TARGET runtime.TARGET compiler.vm > compiler
#
# HOST is the machine that runs all of this (vm/native/tools.sh). The
# programs in Gamma are stage0, a first compiler that vm/bootstrap
# describes, and emit.*, the back ends. The compiler that results is that
# of vm/compiler, which compiles any program in ACL2 Core to a module, and
# vm/build.sh turns a module into an executable. Nothing here uses
# Boymoo's compiler, an interpreter of ACL2 Core or a generated file.
# ACL2's initial world is spec/ground.txt and bootstrap/startup-library.lisp.
set -eu
. vm/native/tools.sh
[ $# -le 1 ] || {
  echo 'usage: sh vm/bootstrap.sh [x64|a64|macos|rv64|wasm]' >&2
  exit 2
}
goal=${1-$host}
is_target "$goal" || {
  echo "vm/bootstrap.sh: no target '$goal'" >&2
  exit 2
}
for file in $(tool_sources "$goal")
do
  [ -f "$file" ] || {
    echo "vm/bootstrap.sh: no file $file" >&2
    exit 2
  }
done

mkdir -p build/vm/tools
# The tools that run here are those of the host. The host's own are made
# with themselves, each as soon as the last is there.
[ "$goal" = "$host" ] || need_tools
out=$(mktemp -d "build/vm/tools/$goal.XXXXXX")
doing=gamma
trap 'status=$?
rm -rf "$out"
[ "$status" -eq 0 ] || echo "vm/bootstrap.sh: status $status while making $doing" >&2' EXIT
trap 'exit 1' HUP INT TERM
by=$tools
[ "$goal" != "$host" ] || by=$out
tool_sum "$goal" > "$out/sources"

# Compile Gamma for target $1. The rest are the source files.
gamma() {
  machine=$1
  shift
  {
    cat "$by/gamma"
    printf '\0%s\n' "$machine"
    cat "$@"
  } | run "$by/alpha"
}

# Put fast input and output into the program $1.
quicken() {
  run "$by/shim" < "$out/$1" > "$out/quick"
  chmod +x "$out/quick"
  mv "$out/quick" "$out/$1"
}

# Make the program $1. It can read and write from the start, a byte at a
# time.
program() {
  name=$1
  doing=$name
  shift
  gamma "$goal" vm/runtime/globals.gamma vm/bootstrap/gate.gamma vm/runtime/base.gamma "$@" > "$out/$name"
  chmod +x "$out/$name"
  quicken "$name"
  echo "  $name"
}

echo "Kestrel for $goal, from bootstrap/alpha.$host"
cp "bootstrap/alpha.$goal" "$out/alpha"
chmod +x "$out/alpha"
{
  cat bootstrap/beta-to-alpha.alpha
  printf '\0'
  cat bootstrap/gamma-to-native.beta
} | run "$by/alpha" > "$out/gamma"

r=vm/runtime
program shim vm/native/sha256.gamma vm/bootstrap/shim.gamma
program stage0 vm/bootstrap/compile.gamma
set -- "$r/numbers.gamma" "$r/layout.gamma" "$r/loader.gamma"
program emit.x64 "$@" vm/native/code.gamma vm/x64/emit.gamma vm/native/routines.gamma vm/native/link.gamma
program emit.rv64 "$@" vm/native/code.gamma vm/rv64/emit.gamma vm/native/routines.gamma vm/native/link.gamma
program emit.a64 "$@" vm/native/sha256.gamma vm/a64/emit.gamma vm/native/routines.gamma vm/a64/files.gamma
program emit.wasm "$@" vm/wasm/bytes.gamma vm/wasm/ops.gamma vm/wasm/blocks.gamma vm/wasm/link.gamma

for target in $targets
do
  doing=runtime.$target
  printf 'const banner = "%s instructions "\n' "$target" > "$out/banner"
  set -- "$out/banner"
  [ "$target" != wasm ] || set -- vm/wasm/enter.gamma "$out/banner"
  architecture=$target
  [ "$target" = wasm ] || architecture=$target+
  gamma "$architecture" "$r/globals.gamma" "$r/gate.gamma" "$r/base.gamma" "$r/numbers.gamma" \
    "$r/layout.gamma" "$r/primitives.gamma" "$@" "$r/execute.gamma" "$r/main.gamma" > "$out/runtime.$target"
  echo "  runtime.$target"
done
rm "$out/banner"

doing=compiler
{
  world
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::KC-COMPILE))\n\0'
  cat vm/compiler/reader.lisp vm/compiler/data.lisp vm/compiler/lower.lisp vm/compiler/module.lisp \
    vm/compiler/check.lisp
} | run "$by/stage0" > "$out/compiler.vm"
link_module "$by" "$goal" "$out/compiler.vm" > "$out/compiler"
chmod +x "$out/compiler"
echo '  compiler'

rm -rf "build/vm/tools/$goal"
mv "$out" "build/vm/tools/$goal"
echo "The compiler is build/vm/tools/$goal/compiler."
