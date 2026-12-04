#!/bin/sh
# Read the input files and print the proof text that the compiled driver,
# build/compiler/prover, writes for them.  From the root of the repository,
# after sh compiler/build-prover.sh:
#
#     sh prover/driver/prove.sh [--sets A,B] [--ranks N] [--checked] LIBRARY STATEMENTS [AIDS]
#
# The script uses compiler/frame.sh for the driver's input and gives it
# to build/compiler/prover on standard input. The fields give the ground
# theory, library, statements, aids, comma-separated sets and rank limit.
# Without --checked the last field selects unchecked proof generation.
# An absent option is empty (prover/README.md, "Executable driver"). The exit status is that
# of the driver: 0 when it wrote the proof text.  Its working files go to
# build/prover/driver/, or to BOYMOO_SCRATCH when that is set.

set -eu
export LC_ALL=C
set -f

usage() {
  printf '%s\n' \
    'usage: sh prover/driver/prove.sh [--sets A,B] [--ranks N] [--checked] LIBRARY STATEMENTS [AIDS]' >&2
  exit 2
}

set_names=
rank_limit=
checked=0
while [ "$#" -gt 0 ]
do
  case $1 in
    --sets)
      [ "$#" -ge 2 ] || usage
      case $2 in
        ''|,*|*,|*,,*)
          usage ;;
      esac
      seen=' '
      old_ifs=$IFS
      IFS=,
      for name in $2
      do
        case $name in
          T1|T2|T3|T4|H1|H2|H3|H4|B1|B2|L1) ;;
          *)
            usage ;;
        esac
        case $seen in
          *" $name "*)
            usage ;;
        esac
        seen="$seen$name "
      done
      IFS=$old_ifs
      set_names=$2
      shift 2 ;;
    --ranks)
      [ "$#" -ge 2 ] || usage
      case $2 in
        ''|*[!0-9]*)
          usage ;;
      esac
      limit=$2
      while [ "${limit#0}" != "$limit" ]
      do
        limit=${limit#0}
      done
      rank_limit=${limit:-0}
      shift 2 ;;
    --checked)
      checked=1
      shift ;;
    --)
      shift
      break ;;
    -*)
      usage ;;
    *)
      break ;;
  esac
done
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || usage
for file do
  if [ ! -f "$file" ] || [ ! -r "$file" ]
  then
    printf 'prover/driver/prove.sh: cannot read %s\n' "$file" >&2
    exit 2
  fi
done
if [ ! -x build/compiler/prover ]
then
  printf '%s\n' 'Run sh compiler/build-prover.sh to build the compiled prover.' >&2
  exit 2
fi

work=build/prover/driver
if [ -n "${BOYMOO_SCRATCH-}" ]
then
  work=${BOYMOO_SCRATCH%/}
fi
scratch=$work/prove.$$
mkdir -p "$work"
mkdir "$scratch"
trap 'rm -rf "$scratch"' 0
trap 'exit 2' HUP INT TERM

. compiler/frame.sh

# A file whose name begins with a hyphen is named from the current directory.
frame_input() {
  case $1 in
    -*)
      frame_field "./$1" ;;
    *)
      frame_field "$1" ;;
  esac
}

printf '%s' "$set_names" > "$scratch/sets"
printf '%s' "$rank_limit" > "$scratch/ranks"
printf 'unchecked' > "$scratch/mode"
{
  frame_field spec/ground.txt
  frame_input "$1"
  frame_input "$2"
  if [ "$#" -eq 3 ]
  then
    frame_input "$3"
  else
    printf '\000\000\000\000'
  fi
  frame_field "$scratch/sets"
  frame_field "$scratch/ranks"
  if [ "$checked" -eq 0 ]; then
    frame_field "$scratch/mode"
  fi
} > "$scratch/frame"
build/compiler/prover < "$scratch/frame"
