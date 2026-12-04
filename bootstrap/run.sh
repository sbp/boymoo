#!/bin/sh
# The bootstrap as four runs:
#
#   alpha.native beta-to-alpha.alpha gamma-to-native.beta > gamma-to-native.alpha
#   alpha.native gamma-to-native.alpha native STARTUP core.gamma > core.native
#   core.native light-to-core.core core-to-native.light > core-to-native.core
#   core.native core-to-native.core core-to-native.core > core-to-native.native
#
# Usage, from the root of the repository: sh bootstrap/run.sh [native]
#
# native is the target that core.native is written for: rv64, a64, x64, macos
# or wasm, by default the target of this machine: macos on macOS for arm64,
# x64 on Linux for x86-64, a64 on Linux for aarch64. The inputs are in
# bootstrap/, among them alpha.native for each target. Every output goes
# into build/bootstrap/. The first two runs use the alpha interpreter for
# this machine, bootstrap/alpha.macos, alpha.x64 or alpha.a64 as above,
# copied into build/bootstrap/ and made executable there, and ALPHA may name
# another command to use instead. The last two runs are made
# only where core.native runs here, that is, where native is the target of
# this machine; the many-pass compiler has no target rv64 or wasm, so they
# are not made for those.
#
# Each run takes its program and its inputs on standard input. alpha reads
# its program, a zero byte, then the program's input. gamma-to-native reads a
# target name and a line feed before the Gamma program. The startup
# declarations from spec/ground.txt and bootstrap/startup-library.lisp
# stand as a Gamma string before core.gamma. core.native reads
# program text, which ends with the line on which its entry statement ends:
# after the entry statement, only spaces and a comment may stand on that line.
# The rest of its input begins after the line feed that ends that line, and
# core.native gives it to the entry function as a string.
#
# The last two runs compile the many-pass compiler, core-to-native, from
# its ACL2 Light source, with core.native interpreting each program.
# light-to-core.core is a compiler from ACL2 Light to ACL2 Core, written in
# ACL2 Core, whose text ends with its entry event. LIGHT_TO_CORE names
# it, bootstrap/light-to-core.core unless that is set. core-to-native.light
# is the text of the many-pass compiler in ACL2 Light: compiler/package.lsp
# and then its books, in the order in which ACL2 takes them when it
# includes compile.lisp (each book's include-book forms depth first, a book
# already taken skipped), which is the order of the events that ACL2's
# exporter writes. The assembled document omits includes of books it
# already holds. COMPILER_SOURCES names the directory that holds the
# books, compiler unless that is set. The third run writes
# core-to-native.core, the compiler's program text, or else a line that
# begins with !, which says which form of core-to-native.light is not ACL2
# Light; the script then writes that line to standard error and stops with
# status 1. In the fourth run, core-to-native.core with an entry event for
# BOYMOO-COMPILER::COMPILE-INPUT after it is the program text. The entry
# definition supplies the initial world from build/bootstrap/startup.lisp.
# The same program and entry stand in the rest of the input, which the
# many-pass compiler compiles, followed by the target event when needed
# (compiler/target.sh, which also says which target
# this machine is), so that core-to-native.native is an executable for
# the target that core.native is written for. Each of the last two runs writes its output
# under a name of its own and renames it when the run ends, so that the
# output of the run before stays usable while a run goes on. Where
# LIGHT_TO_CORE or COMPILER_SOURCES names no file or directory, the script
# says so on standard error and makes only the first two runs.

set -eu
. compiler/target.sh
here=$(machine_target)
native=${1:-$here}
if [ "$native" = none ]
then
  echo "bootstrap/run.sh: this machine has no target of its own; name one: rv64, a64, x64, macos or wasm" >&2
  exit 1
fi
in=bootstrap
out=build/bootstrap
mkdir -p "$out"

if [ -z "${ALPHA-}" ]
then
  if [ "$here" = none ]
  then
    echo "bootstrap/run.sh: this machine has no seed; ALPHA must name an alpha interpreter" >&2
    exit 1
  fi
  cp "$in/alpha.$here" "$out/alpha.$here"
  chmod +x "$out/alpha.$here"
  ALPHA=$out/alpha.$here
fi

{
  cat "$in/beta-to-alpha.alpha"
  printf '\0'
  cat "$in/gamma-to-native.beta"
} | $ALPHA > "$out/gamma-to-native.alpha"

{
  cat "$out/gamma-to-native.alpha"
  printf '\0%s\n' "$native"
  sh "$in/startup-gamma.sh" spec/ground.txt "$in/startup-library.lisp"
  cat "$in/core.gamma"
} | $ALPHA > "$out/core.$native"
chmod +x "$out/core.$native"

light=${LIGHT_TO_CORE:-$in/light-to-core.core}
sources=${COMPILER_SOURCES:-compiler}
if [ "$native" != "$here" ]
then
  exit 0
fi
if [ ! -f "$light" ] || [ ! -d "$sources" ]
then
  echo "bootstrap/run.sh: no $light or no $sources; the runs from light-to-core.core are not made" >&2
  exit 0
fi

for book in package.lsp a64.lisp read.lisp index.lisp qir.lisp abi.lisp isel.lisp \
  rega.lisp emit.lisp x64-emit.lisp proofs/rega-check.lisp data.lisp resolve.lisp \
  simplify.lisp lower.lisp expand.lisp rt-qir.lisp opt.lisp sha256.lisp macos.lisp \
  linux.lisp runtime.lisp x64.lisp x64-runtime-memory.lisp x64-runtime-numbers.lisp \
  x64-runtime-primitives.lisp x64-runtime.lisp compile.lisp
do
  sed '/^(include-book /d' "$sources/$book"
  printf '\n'
done > "$out/core-to-native.light"

cat "$light" "$out/core-to-native.light" \
  | "$out/core.$native" > "$out/core-to-native.core.$$"
if [ "$(head -c 1 "$out/core-to-native.core.$$")" = '!' ]
then
  tail -c +2 "$out/core-to-native.core.$$" | sed 's/^/bootstrap\/run.sh: core-to-native.light: /' >&2
  rm -f "$out/core-to-native.core.$$"
  exit 1
fi
mv "$out/core-to-native.core.$$" "$out/core-to-native.core"

compiler_world_text > "$out/startup.lisp.$$"
mv "$out/startup.lisp.$$" "$out/startup.lisp"
{
  cat "$out/core-to-native.core"
  compiler_entry_statement "$out/startup.lisp"
  cat "$out/core-to-native.core"
  compiler_entry_statement "$out/startup.lisp"
  target_statement "$native"
} | "$out/core.$native" > "$out/core-to-native.$native.$$"
chmod +x "$out/core-to-native.$native.$$"
mv "$out/core-to-native.$native.$$" "$out/core-to-native.$native"
