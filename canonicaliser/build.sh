#!/bin/sh
# Builds the compiled canonicaliser, build/canonicaliser/canonicalise, or
# the compiled forms tool, build/forms/forms, with the many-pass compiler of
# compiler/README.md.  From the root of the repository:
#
#   sh canonicaliser/build.sh canonicalise
#   sh canonicaliser/build.sh forms
#
# It builds the executable only when it is missing or older than one of its
# sources or than the compiler, build/compiler/compiler-2, and builds the
# compiler first, with sh compiler/bootstrap.sh, when that is missing.  The
# compiler's input is the package statements of spec/ground.txt and the
# program text of canonicaliser/package.core, canonicaliser.core and
# entry.core, and for the forms tool also forms/forms.core and
# forms/entry.core, then the entry form.  The package statements are taken
# from spec/ground.txt by the canonicaliser run on the reference runner,
# since this script builds the compiled canonicaliser itself.  Each
# executable is written under a temporary name and then renamed.  It prints
# nothing unless something fails, and then it exits with status 1.

if [ $# -ne 1 ]
then
  echo "usage: sh canonicaliser/build.sh canonicalise|forms" >&2
  exit 2
fi
if [ "$1" = canonicalise ]
then
  out=build/canonicaliser/canonicalise
  entry=BOYMOO-CANONICALISER::CANONICALISE-FRAMED
  set -- canonicaliser/package.core canonicaliser/canonicaliser.core canonicaliser/entry.core
elif [ "$1" = forms ]
then
  out=build/forms/forms
  entry=BOYMOO-CANONICALISER::FORMS-FRAMED
  set -- canonicaliser/package.core canonicaliser/canonicaliser.core canonicaliser/entry.core \
    forms/forms.core forms/entry.core
else
  echo "usage: sh canonicaliser/build.sh canonicalise|forms" >&2
  exit 2
fi
compiler=build/compiler/compiler-2

if [ ! -x "$compiler" ]
then
  sh compiler/bootstrap.sh > /dev/null || exit 1
fi

stale=0
if [ ! -x "$out" ] || [ "$compiler" -nt "$out" ] || [ spec/ground.txt -nt "$out" ]
then
  stale=1
fi
for f in "$@"
do
  if [ "$f" -nt "$out" ]
  then
    stale=1
  fi
done
if [ "$stale" -eq 0 ]
then
  exit 0
fi

dir=$(dirname "$out")
mkdir -p "$dir" || exit 1
input=$out.input.$$
trap 'rm -f "$input" "$out.tmp.$$"' 0
{
  TOOLS_ON_RUNNER=1 sh canonicaliser/canonicalise.sh -w package -w hidden-package spec/ground.txt \
    || exit 1
  for f in "$@"
  do
    cat "$f"
    printf '\n'
  done
  printf '(entry %s)\n' "$entry"
} > "$input" || exit 1
if ! "$compiler" < "$input" > "$out.tmp.$$" || [ ! -s "$out.tmp.$$" ]
then
  echo "canonicaliser/build.sh: the compiler failed on $out" >&2
  exit 1
fi
chmod +x "$out.tmp.$$"
mv "$out.tmp.$$" "$out"
