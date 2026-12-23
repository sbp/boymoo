# Compiles and runs the instruction probe on Rosetta 2.
# Standard output is an ACL2 book containing the observed samples.

set -eu

if [ "$#" -ne 1 ]
then
  echo 'usage: sh isa/x64/validation/rosetta.sh BUILD-DIRECTORY' >&2
  exit 2
fi

work=$1
source=isa/x64/validation
mkdir -p "$work"
TMPDIR=$work clang -arch x86_64 -std=c11 -O2 -Wall -Wextra -Werror \
  "$source/rosetta.c" "$source/rosetta.S" -o "$work/probe"
ulimit -c 0
arch -x86_64 "$work/probe"
