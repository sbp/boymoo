#!/bin/sh
# Compares the output of light-to-core for a component with the program text
# that the exporter wrote for it (bootstrap/test/light-oracle.sh), after
# canonicalising both. From the root of the repository:
#
#   sh bootstrap/test/light-compare.sh ROOT COMPONENT OUTPUT
#
# ROOT is the directory that holds spec/, canonicaliser/, forms/ and the
# builds of the components (. from the root of the repository); COMPONENT is
# checker, compiler or prover; OUTPUT is the program text that light-to-core
# wrote. The compiled canonicaliser and forms tool of ROOT do the reading,
# run under BOYMOO_SUITE so that they never build anything in ROOT; they
# keep their temporary files in WORK/scratch/.
#
# For the prover, the comparison uses the packages and the definitions that
# BOYMOO-PROVER::PROVER-ENTRY reaches in each program (forms.sh reach).
#
# It writes into WORK/compare/: COMPONENT.oracle, the
# oracle's canonical text, and COMPONENT.output, the output's; and, when
# they differ, COMPONENT.missing, the forms of the oracle that the output
# lacks, and COMPONENT.extra, the forms of the output that the oracle lacks,
# each as canonical text, the first 40 runs of consecutive forms of each.
# It compares native event text first and then the program records with
# proof declarations omitted. It prints a summary and exits
# with status 1 when the program records differ or a text cannot be read.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh

if [ $# -ne 3 ]
then
  echo "usage: sh bootstrap/test/light-compare.sh ROOT checker|compiler|prover OUTPUT" >&2
  exit 2
fi
root=$1
component=$2
here=$(pwd)
output=$3
if [ "${output#/}" = "$output" ]
then
  output=$here/$output
fi
scratch=$work/scratch
dir=$work/compare
mkdir -p "$scratch" "$dir"

# Runs the tool $1 of ROOT (canonicaliser/canonicalise.sh or
# forms/forms.sh) with the arguments after it, from ROOT.
tool() {
  script=$1
  shift
  (
    cd "$root"
    BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch sh "$script" "$@"
  )
}

sh bootstrap/test/light-oracle.sh "$root" "$component" > "$dir/$component.oracle.core"
tool canonicaliser/canonicalise.sh "$dir/$component.oracle.core" > "$dir/$component.oracle"
tool canonicaliser/canonicalise.sh "$output" > "$dir/$component.output" || {
  echo "light-compare.sh: $component: the output is not ACL2 Core text" >&2
  exit 1
}
if [ "$component" = prover ]
then
  for program in "$dir/prover.oracle" "$dir/prover.output"
  do
    {
      tool canonicaliser/canonicalise.sh -w package -w hidden-package "$program"
      tool forms/forms.sh reach -r BOYMOO-PROVER::PROVER-ENTRY "$program"
    } > "$dir/prover.reached"
    mv "$dir/prover.reached" "$program"
  done
fi
rm -f "$dir/$component.missing" "$dir/$component.extra"

expected=$(tool forms/forms.sh count "$dir/$component.oracle")
got=$(tool forms/forms.sh count "$dir/$component.output")
if cmp -s "$dir/$component.oracle" "$dir/$component.output"
then
  echo "$component: the output is the oracle, $got forms"
  exit 0
fi
if python3 -B bootstrap/test/light-definitions.py "$dir/$component.output" "$dir/$component.oracle" \
  2> "$dir/$component.comparison"
then
  rm -f "$dir/$component.comparison"
  echo "$component: $got forms with the oracle's program data"
  exit 0
fi
cat "$dir/$component.comparison" >&2

# Writes the forms of the text $1 whose numbers are not among those that
# forms.sh find gives for the pattern $2, as runs of consecutive numbers,
# the first 40 runs; and the number of such forms on standard error.
unmatched() {
  tool forms/forms.sh find "$2" "$1" > "$scratch/found.$$"
  count=$(tool forms/forms.sh count "$1")
  seq 1 "$count" \
    | grep -vxF -f "$scratch/found.$$" \
    > "$scratch/unmatched.$$" || true
  wc -l < "$scratch/unmatched.$$" | tr -d ' ' >&2
  awk 'NR == 1 { first = $1; last = $1; next }
       $1 == last + 1 { last = $1; next }
       { print first, last; first = $1; last = $1 }
       END { if (NR > 0) print first, last }' "$scratch/unmatched.$$" \
    | head -n 40 \
    | while read -r first last
      do
        tool forms/forms.sh range "$first" "$last" "$1"
      done
  rm -f "$scratch/found.$$" "$scratch/unmatched.$$"
}

missing=$(unmatched "$dir/$component.oracle" "$dir/$component.output" 2>&1 > "$dir/$component.missing")
extra=$(unmatched "$dir/$component.output" "$dir/$component.oracle" 2>&1 > "$dir/$component.extra")
if [ "$missing" = 0 ] && [ "$extra" = 0 ]
then
  echo "$component: the output has the oracle's forms in another order: $got forms, $expected expected"
else
  echo "$component: the output differs: $got forms, $expected expected; $missing of the oracle's missing, $extra not in the oracle (see $dir/$component.missing and .extra)"
fi
exit 1
