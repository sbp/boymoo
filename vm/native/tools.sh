# Shell functions for the scripts that run Kestrel's own programs, read
# from the root of the repository with the command ".".
#
# The host is the machine that those programs run on. It is this machine,
# unless KESTREL_HOST names another of the five targets, whose programs
# then run under the command KESTREL_RUN, or else under the usual emulator.
# The tools of a host are in build/vm/tools/HOST. vm/bootstrap.sh makes them.

targets='x64 a64 macos rv64 wasm'

is_target() {
  case $1 in
    x64|a64|macos|rv64|wasm) ;;
    *) return 1 ;;
  esac
}

# The target that this machine runs, or nothing.
machine() {
  case "$(uname -s) $(uname -m)" in
    "Darwin arm64") echo macos ;;
    "Linux x86_64") echo x64 ;;
    "Linux aarch64") echo a64 ;;
    "Linux riscv64") echo rv64 ;;
  esac
}

# The command that runs a program for target $1 here. It is empty for this
# machine's own. The status is 1 if there is none.
runner() {
  [ "$1" != "$(machine)" ] || return 0
  case $1 in
    a64) command='qemu-aarch64' ;;
    rv64) command='qemu-riscv64 -cpu rv64i,zmmul=true' ;;
    wasm) command='node --no-warnings vm/wasm/run.mjs' ;;
    *) return 1 ;;
  esac
  command -v "${command%% *}" > /dev/null || return 1
  echo "$command"
}

# Whether the seed for target $1 runs here. That for WebAssembly has three
# memories, which Node.js allows from version 22.
seeded() {
  runner "$1" > /dev/null || return 1
  case $1 in
    wasm) node -e 'process.exit(parseInt(process.versions.node) < 22 ? 1 : 0)' ;;
  esac
}

# Set host, tools and the command for run.
use_host() {
  host=$1
  is_target "$host" || {
    echo "Kestrel has no host '$host'. KESTREL_HOST can name one of $targets." >&2
    exit 2
  }
  tools=build/vm/tools/$host
  if [ -n "${KESTREL_RUN-}" ] && [ "$host" != "$(machine)" ]
  then
    running=$KESTREL_RUN
  elif ! running=$(runner "$host")
  then
    echo "No command here runs programs for $host. KESTREL_RUN can name one." >&2
    exit 2
  fi
}

run() {
  $running "$@"
}

# The sources of the tools of host $1.
tool_sources() {
  echo "bootstrap/alpha.$1" bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta \
    spec/ground.txt bootstrap/startup-library.lisp vm/bootstrap.sh vm/native/tools.sh \
    vm/compiler/*.lisp vm/runtime/*.gamma vm/bootstrap/*.gamma vm/native/*.gamma \
    vm/x64/*.gamma vm/rv64/*.gamma vm/a64/*.gamma vm/wasm/*.gamma
}

tool_sum() {
  cat $(tool_sources "$1") | cksum
}

# Whether the tools of the host are all there and are those of the present
# sources.
have_tools() {
  for file in alpha gamma shim stage0 compiler compiler.vm sources \
    emit.x64 emit.a64 emit.rv64 emit.wasm \
    runtime.x64 runtime.a64 runtime.macos runtime.rv64 runtime.wasm
  do
    [ -s "$tools/$file" ] || return 1
  done
  [ "$(cat "$tools/sources")" = "$(tool_sum "$host")" ]
}

need_tools() {
  have_tools || sh vm/bootstrap.sh "$host" >&2
}

# ACL2's initial world, with which every program begins.
world() {
  cat spec/ground.txt bootstrap/startup-library.lisp
  printf '\n'
}

# Make the translator from ACL2 Light to Core, itself a program in Core.
# The first Light program that Kestrel compiles needs it.
need_light() {
  light_sum=$(cksum < bootstrap/light-to-core.core)
  if [ ! -f "$tools/light.source" ] || [ "$(cat "$tools/light.source")" != "$light_sum" ]
  then
    light_work=$(mktemp -d "$tools/light.XXXXXX")
    {
      world
      cat bootstrap/light-to-core.core
    } | run "$tools/compiler" 2> "$light_work/report" > "$light_work/module" || {
      cat "$light_work/report" >&2
      exit 1
    }
    link_module "$tools" "$host" "$light_work/module" > "$light_work/program"
    chmod +x "$light_work/program"
    mv "$light_work/program" "$tools/light"
    echo "$light_sum" > "$light_work/source"
    mv "$light_work/source" "$tools/light.source"
    rm -rf "$light_work"
  fi
}

# The targets whose programs run here.
runnable() {
  for target in $targets
  do
    if runner "$target" > /dev/null
    then
      echo "$target"
    fi
  done
}

# Write the executable for target $2 of the module $3 with the tools in $1.
link_module() {
  case $2 in
    macos) emitter=a64 ;;
    *) emitter=$2 ;;
  esac
  cat "$1/runtime.$2" - < "$3" | run "$1/emit.$emitter"
}

use_host "${KESTREL_HOST:-$(machine)}"
