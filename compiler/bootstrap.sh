#!/bin/sh
# Builds the compiler and bootstraps it from the reference
# runner. From the root of the repository:
#
#     sh compiler/bootstrap.sh
#
# compiler/build.sh certifies and exports the books into build/compiler;
# the input build/compiler/compiler.input is the compiler's program text,
# after the package statements of the ground theory and of its statements,
# with the entry BOYMOO-COMPILER::COMPILE-TEXT and then the target
# statement for this machine (compiler/target.sh), so that each compiler
# it writes is an executable for this machine. The reference runner,
# through compiler/compile.sh with a limit of 1,024 megabytes, runs the
# compiler on that input and writes build/compiler/compiler-1; compiler-1
# compiles the same input to compiler-2. The script prints the time of
# each step and compares compiler-1 with compiler-2, which must be the same
# byte for byte.
#
# Each executable is written under a new name and then renamed, so that a
# copy still running from an earlier bootstrap is not changed under it.
# With RUNNER set in the environment, the script uses that runner in place
# of build/runner/boymoo-run.
#
# It runs before any compiled canonicaliser or forms tool can exist, so it
# sets TOOLS_ON_RUNNER, by which canonicaliser/canonicalise.sh and
# forms/forms.sh, here and in compiler/build.sh, run on the reference
# runner.
#
# Under BOYMOO_SUITE, which the suite of suite/README.md sets, it does not
# run compiler/build.sh: the suite's job compiler.build runs it first.
set -eu
TOOLS_ON_RUNNER=1
export TOOLS_ON_RUNNER
. compiler/target.sh
need_machine_target compiler/bootstrap.sh

dir=build/compiler

# No other script writes build/compiler/ while this one does: it holds the
# directory's lock (export/lock.sh) to its end, and the compiler/build.sh
# it runs goes on under it.
. export/lock.sh
lock_directory "$dir"

runner=${RUNNER:-build/runner/boymoo-run}
if [ ! -x "$runner" ]; then
  echo "compiler/bootstrap.sh requires $runner" >&2
  exit 2
fi
export RUNNER="$runner"

# The books of the compiler in order, as compiler/build.sh lists them; a
# book that is not yet written is left out.
books=
for b in a64 x64 read index data sha256 macos linux runtime \
    x64-runtime-memory x64-runtime-numbers x64-runtime-primitives x64-runtime \
    qir rt-qir resolve simplify lower expand opt abi isel rega \
    proofs/rega-check emit x64-emit compile; do
    if [ -f "compiler/$b.lisp" ]; then
        books="$books $b"
    fi
done
if [ -z "${BOYMOO_SUITE-}" ]
then
  # shellcheck disable=SC2086
  sh compiler/build.sh -d "$dir" -x $books
fi

# The package statements of the ground theory and of the compiler's
# statements, which the canonicaliser picks out by reading the forms.
input=$dir/compiler.input
sh canonicaliser/canonicalise.sh -w package -w hidden-package \
  spec/ground.txt "$dir/compiler.statements" > "$dir/packages"
{
  cat "$dir/packages" "$dir/ground.program" "$dir/library.statements" "$dir/compiler.program"
  printf '\n(entry BOYMOO-COMPILER::COMPILE-TEXT)\n'
  target_statement "$machine"
} > "$input"

# Writes the output of a step to $dir/NAME through a new name.
place() {
    chmod +x "$dir/$1.tmp"
    mv "$dir/$1.tmp" "$dir/$1"
}

echo 'Reference runner compiling the compiler:' >&2
time -p sh compiler/compile.sh -v -m 1024 "$input" > "$dir/compiler-1.tmp"
place compiler-1

echo 'compiler-1 compiling the same input:' >&2
time -p "$dir/compiler-1" < "$input" > "$dir/compiler-2.tmp"
place compiler-2

if ! cmp "$dir/compiler-1" "$dir/compiler-2"; then
    exit 1
fi
echo 'The two compiler executables are byte-for-byte identical.'
unlock_directory "$dir"
