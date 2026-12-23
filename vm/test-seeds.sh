# sh vm/test-seeds.sh [HOST]
#
# Bootstrap Kestrel from the seed of HOST, by default this machine, in a
# folder that holds nothing else, and compare what the hosts make.
#
# The folder has the five seeds, the compilers in Alpha and Beta,
# ACL2's initial world and vm/. The only commands there are those of
# "commands" below. HOST makes the tools of all five targets in turn. Then
# this machine makes them, and every file must be the same. Last, HOST's
# compiler compiles its own source, with the translator from ACL2 Light
# that it has compiled itself, and must reproduce its module. The SHA-256
# digests are those of the tools of each target, in the order of their
# names, so the output of this test on two machines shows whether they
# agree. Run from the root of the repository.
set -eu
LC_ALL=C
export LC_ALL
. vm/native/tools.sh
[ $# -eq 0 ] || use_host "$1"
here=$(machine)
commands='sh cat chmod cksum cp mkdir mktemp mv rm uname'
kind=${running%% *}
[ -z "$kind" ] || commands="$commands $kind"

mkdir -p build/vm
work=$(mktemp -d build/vm/seeds.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/bin" "$work/root" "$work/root/bootstrap" "$work/root/spec"
for name in $commands
do
  path=$(command -v "$name")
  case $path in
    /*) ln -s "$path" "$work/bin/${name##*/}" ;;
    *)
      echo "vm/test-seeds.sh: no file on the search path for $name" >&2
      exit 2
      ;;
  esac
done
for name in $targets
do
  cp "bootstrap/alpha.$name" "$work/root/bootstrap/"
done
cp bootstrap/beta-to-alpha.alpha bootstrap/gamma-to-native.beta bootstrap/startup-library.lisp \
  "$work/root/bootstrap/"
cp spec/ground.txt "$work/root/spec/"
cp -RL vm "$work/root/vm"
bin=$(cd "$work/bin" && pwd)

# Run a script of vm/ in the folder, with the programs of host $1.
alone() {
  (
    by=$1
    shift
    cd "$work/root"
    env -i PATH="$bin" KESTREL_HOST="$by" KESTREL_RUN="${KESTREL_RUN-}" "$bin/sh" "$@"
  )
}

# The host itself comes first, since the others need its tools.
kits() {
  alone "$1" vm/bootstrap.sh
  for target in $targets
  do
    [ "$target" = "$1" ] || alone "$1" vm/bootstrap.sh "$target" > "$work/log"
  done
  mv "$work/root/build/vm/tools" "$work/$2"
}

kits "$host" first
if [ -n "$here" ] && [ "$host" != "$here" ]
then
  kits "$here" second
  diff -r "$work/first" "$work/second"
  echo "$host and $here make the same tools for" $targets
fi
if command -v sha256sum > /dev/null
then
  digest=sha256sum
else
  digest='shasum -a 256'
fi
for target in $targets
do
  cat "$work/first/$target"/* | $digest > "$work/digest"
  read -r sum name < "$work/digest"
  echo "$target $sum"
done

mv "$work/first" "$work/root/build/vm/tools"
# Joining books takes awk, which building Kestrel does not.
cp bootstrap/light-to-core.core bootstrap/join-books.sh "$work/root/bootstrap/"
path=$(command -v awk) || {
  echo 'vm/test-seeds.sh: no awk on the search path' >&2
  exit 2
}
ln -s "$path" "$work/bin/awk"
set -- vm/compiler/reader.lisp vm/compiler/data.lisp vm/compiler/lower.lisp vm/compiler/module.lisp \
  vm/compiler/check.lisp
alone "$host" vm/compile.sh ACL2::KC-COMPILE "$@" > "$work/again"
cmp "$work/again" "$work/root/build/vm/tools/$host/compiler.vm"
echo "The compiler on $host reproduces its module."
