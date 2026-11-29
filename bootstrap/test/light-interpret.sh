#!/bin/sh
# Runs light-to-core.core interpreted, on core.native, and compiled, on the
# same input, and checks that the two write the same bytes. From the root of
# the repository, after sh bootstrap/test/light-build.sh ROOT:
#
#   sh bootstrap/test/light-interpret.sh INPUT...
#
# For each INPUT, an ACL2 Light text, it gives core.native the program text
# of light-to-core followed by INPUT, and gives INPUT alone to the compiled
# light-to-core. CORE names core.native, build/bootstrap/core.MACHINE
# unless that is set, MACHINE being the name of this machine's target
# (compiler/target.sh); LIGHT_TO_CORE the program text, WORK/
# light-to-core.core unless that is set; COMPILED the compiled program,
# WORK/light-to-core.native unless that is set; and
# INTERPRET_DIR the directory of the outputs, WORK/interpret
# unless that is set. TIME is the option given to time: -l, the default,
# reports the peak memory footprint as on macOS; -p, for a system where -l
# is refused, reports only the times, and the footprint is then printed as
# "not measured". It writes the two outputs into that directory, as
# NAME.interpreted and NAME.compiled, NAME being the file name of INPUT,
# with the reports of time beside them, and prints one line for
# each INPUT: the exit status of each, the real time of each in seconds,
# core.native's peak memory footprint in bytes, and whether the outputs are
# the same. core.native never reclaims memory, so its peak footprint bounds
# what it allocated over the run, together with its deepest stack, from
# above. It exits with status 1 if any pair differs or either program stops
# with a status other than 0.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh
. compiler/target.sh
need_machine_target light-interpret.sh

if [ $# -eq 0 ]
then
  echo "usage: sh bootstrap/test/light-interpret.sh INPUT..." >&2
  exit 2
fi
core=${CORE:-build/bootstrap/core.$machine}
text=${LIGHT_TO_CORE:-$work/light-to-core.core}
compiled=${COMPILED:-$work/light-to-core.native}
dir=${INTERPRET_DIR:-$work/interpret}
timer=${TIME:--l}
if [ "$timer" != -l ] && [ "$timer" != -p ]
then
  echo "light-interpret.sh: TIME must be -l or -p" >&2
  exit 2
fi
mkdir -p "$dir"
if [ ! -f "$text" ]
then
  echo "light-interpret.sh: $text is missing" >&2
  exit 1
fi
for program in "$core" "$compiled"
do
  if [ ! -x "$program" ]
  then
    echo "light-interpret.sh: $program is missing" >&2
    exit 1
  fi
done

# The real time in seconds in the report $1 of time, -l or -p.
seconds() {
  sed -n -e 's/^ *\([0-9.]*\) real.*$/\1/p' -e 's/^real \([0-9.]*\)$/\1/p' "$1" \
    | head -n 1
}

# The value of the field $1 in the report $2 of time -l.
field() {
  sed -n "s/^ *\([0-9.]*\) *$1\$/\1/p" "$2" | head -n 1
}

failed=0
for input in "$@"
do
  name=$(basename "$input")
  interpreted=0
  cat "$text" "$input" \
    | env time "$timer" "$core" > "$dir/$name.interpreted" 2> "$dir/$name.interpreted.time" \
    || interpreted=$?
  cstatus=0
  env time "$timer" "$compiled" < "$input" > "$dir/$name.compiled" 2> "$dir/$name.compiled.time" \
    || cstatus=$?
  itime=$(seconds "$dir/$name.interpreted.time")
  ctime=$(seconds "$dir/$name.compiled.time")
  footprint="not measured"
  if [ "$timer" = -l ]
  then
    footprint=$(field 'peak memory footprint' "$dir/$name.interpreted.time")
  fi
  if cmp -s "$dir/$name.interpreted" "$dir/$name.compiled"
  then
    same=same
  else
    same=different
  fi
  echo "$name: interpreted status $interpreted, ${itime} s, footprint $footprint; compiled status $cstatus, ${ctime} s; outputs $same"
  if [ "$interpreted" -ne 0 ]
  then
    grep -v '^ *[0-9]\|^real \|^user \|^sys ' "$dir/$name.interpreted.time" \
      | sed 's/^/  core.native: /' >&2 \
      || true
  fi
  if [ "$interpreted" -ne 0 ] || [ "$cstatus" -ne 0 ] || [ "$same" = different ]
  then
    failed=1
  fi
done
exit $failed
