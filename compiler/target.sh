# Shell functions for bootstrap/run.sh and for the scripts that compile a
# program with the many-pass compiler and then run the executable it
# writes, which read this file with the command ".". The compiler writes
# an executable for arm64 macOS unless its input holds a target statement
# (compiler/compile.lisp); these functions say which target this machine
# is, how to write the program entry and target settings, and which
# compiled compiler to use.

# Writes the name of this machine's target: macos on macOS for arm64, x64
# on Linux for x86-64, and a64 on Linux for aarch64. These are also the
# names of the bootstrap's targets (bootstrap/run.sh). On any other
# machine, for which the compiler writes no executable, it writes none.
machine_target() {
  case "$(uname -s) $(uname -m)" in
    "Darwin arm64")
      echo macos
      ;;
    "Linux x86_64")
      echo x64
      ;;
    "Linux aarch64")
      echo a64
      ;;
    *)
      echo none
      ;;
  esac
}

# Writes the entry setting for the function named $1 between line feeds,
# so that it may follow a comment with no closing line feed.
entry_statement() {
  printf '\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE %s))\n' "$1"
}

# Writes the startup source shared by the two compiler builds.
compiler_world_text() {
  cat spec/ground.txt bootstrap/startup-library.lisp
}

# Writes the bytes of $1 as a quoted ACL2 Core string. sed escapes the
# quotation mark and backslash and preserves all other bytes.
quote() {
  printf '(COMMON-LISP::QUOTE "'
  LC_ALL=C sed -e 's/\\/\\\\/g' -e 's/"/\\"/g' "$1" || return
  printf '")'
}

# Installs the startup source in $1 at the compiler's standard input entry.
compiler_entry_statement() {
  printf '\n(ACL2::defun BOYMOO-COMPILER::COMPILE-INPUT (ACL2::INPUT) (BOYMOO-COMPILER::COMPILE-TEXT-IN-WORLD '
  quote "$1"
  printf ' ACL2::INPUT))\n'
  entry_statement BOYMOO-COMPILER::COMPILE-INPUT
}

# Writes the target setting for the target named $1 between line feeds.
# The compiler defaults to macos, for which the function writes nothing.
# A name other than macos, x64 or a64 returns status 1.
target_statement() {
  case "$1" in
    macos)
      ;;
    x64)
      printf '\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n'
      ;;
    a64)
      printf '\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::LINUX)\n'
      ;;
    *)
      return 1
      ;;
  esac
}

# Sets machine to the name of this machine's target. On a machine that
# has none, it writes a line saying so to standard error, beginning with
# $1, the name of the script that calls it, and ends that script with
# status 2.
need_machine_target() {
  machine=$(machine_target)
  if [ "$machine" = none ]
  then
    echo "$1: the many-pass compiler writes no executable for this machine, only for arm64 macOS, x86-64 Linux and aarch64 Linux" >&2
    exit 2
  fi
}

# Sets compiler to the compiled many-pass compiler that runs here: the
# executable that COMPILER names, if that is set; under BOYMOO_SUITE, which
# the suite of suite/README.md sets, build/compiler/compiler-2, which the
# suite's job compiler.bootstrap makes; otherwise build/compiler/compiler-2,
# which sh compiler/bootstrap.sh makes with ACL2, if it exists; otherwise
# build/bootstrap/core-to-native.MACHINE, which sh bootstrap/run.sh makes
# with no ACL2, if that exists. The two are the same compiler and write the
# same executable, as sh bootstrap/test/light-bootstrap.sh checks. MACHINE
# is $machine, which need_machine_target sets. With no such compiler, it
# writes a line saying so to standard error, beginning with $1, the name of
# the script that calls it, and ends that script with status 1.
need_compiler() {
  if [ -n "${COMPILER-}" ]
  then
    compiler=$COMPILER
    if [ ! -x "$compiler" ]
    then
      echo "$1: COMPILER names no executable: $compiler" >&2
      exit 1
    fi
    case $compiler in
      */*)
        ;;
      *)
        compiler=./$compiler
        ;;
    esac
  elif [ -n "${BOYMOO_SUITE-}" ]
  then
    compiler=build/compiler/compiler-2
    if [ ! -x "$compiler" ]
    then
      echo "$1: $compiler is missing; under BOYMOO_SUITE the job compiler.bootstrap builds it" >&2
      exit 1
    fi
  elif [ -x build/compiler/compiler-2 ]
  then
    compiler=build/compiler/compiler-2
  elif [ -x "build/bootstrap/core-to-native.$machine" ]
  then
    compiler=build/bootstrap/core-to-native.$machine
  else
    echo "$1: no compiler; sh bootstrap/run.sh makes one with no ACL2, build/bootstrap/core-to-native.$machine" >&2
    exit 1
  fi
}
