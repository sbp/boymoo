#!/bin/sh
# Operations on the forms of texts of ACL2 Core, computed by the compiled
# forms tool.  From the root of the repository:
#
#   sh forms/forms.sh [-p FILE]... count FILE...
#   sh forms/forms.sh [-p FILE]... range FIRST LAST FILE
#   sh forms/forms.sh [-p FILE]... find PATTERN FILE
#   sh forms/forms.sh [-p FILE]... reach [-r SYMBOL]... [-c FILE]... [-k FILE]... FILE...
#   sh forms/forms.sh [-p FILE]... repeats [-k FILE]... FILE...
#   sh forms/forms.sh [-p FILE]... obligations [-k FILE]... FILE...
#   sh forms/forms.sh [-p FILE]... skips [-k FILE]... FILE...
#
# forms/README.md says what each operation writes.  Every file named is read
# after spec/ground.txt, in the order of the command line, and the package
# statements of each are in force in the files after it; a file named by -p
# is read for them only.  Forms are numbered from 1 in each file, without
# its in-package statements.  Texts are written as canonical text, but
# for the certificate that repeats writes in package ACL2, and numbers are
# written one to a line.  If a file breaks the rules of the format, it
# writes the file, the number of the form that fails and the reason to
# standard error, writes nothing to standard output, and exits with status
# 1; if the runner stops, it exits with the runner's status.
#
# It runs the executable build/forms/forms, which the compiler of
# compiler/README.md makes from canonicaliser/package.core,
# canonicaliser.core and entry.core and forms/forms.core and entry.core;
# sh canonicaliser/build.sh forms builds it first when it is missing or
# stale.  The one exception is the compiler's own build, which needs the
# tool before any compiler exists: compiler/build.sh sets TOOLS_ON_RUNNER,
# and with TOOLS_ON_RUNNER set this script runs forms/forms.core on the
# reference runner instead, RUNNER or build/runner/boymoo-run, which it
# then builds with runner/Makefile, with the limit of memory
# RUNNER_MEGABYTES in megabytes (its -m) if that is set.  The two give the
# same output.
#
# Under BOYMOO_SUITE, which the suite of suite/README.md sets, it builds
# neither the executable nor the runner, which the suite's jobs
# tools.compiled and runner.build build, and fails if the one it needs is
# missing.  It keeps its temporary files in the directory BOYMOO_SCRATCH
# if that is set.

usage() {
  echo "usage: sh forms/forms.sh [-p FILE]... OPERATION ..." >&2
  echo "  count FILE... | range FIRST LAST FILE | find PATTERN FILE" >&2
  echo "  reach [-r SYMBOL]... [-c FILE]... [-k FILE]... FILE..." >&2
  echo "  repeats|obligations|skips [-k FILE]... FILE..." >&2
  exit 2
}

work=${BOYMOO_SCRATCH:-build/forms}
mkdir -p "$work" || exit 2
work=$work/run.$$
trap 'rm -f "$work".*' 0
: > "$work.roles"
: > "$work.paths"
: > "$work.names"
: > "$work.roots"

# Adds to the inputs the file $2, with the role $1.
input() {
  if [ ! -f "$2" ]
  then
    echo "forms/forms.sh: no file $2" >&2
    exit 2
  fi
  printf '%s\n' "$1" >> "$work.roles"
  printf '%s\n' "$2" >> "$work.paths"
  printf '%s\n' "$2" >> "$work.names"
}

# Sets role and path to those of input $1, counted from 1.
input_at() {
  role=$(sed -n "$1p" "$work.roles")
  path=$(sed -n "$1p" "$work.paths")
}

input GROUND spec/ground.txt
while [ "$1" = -p ]
do
  [ $# -ge 2 ] || usage
  input PACKAGES "$2"
  shift 2
done
[ $# -ge 1 ] || usage
operation=$1
shift
first=0
last=0
subjects=0

if [ "$operation" = range ]
then
  [ $# -eq 3 ] || usage
  if ! printf '%s %s\n' "$1" "$2" | grep -q '^[0-9][0-9]* [0-9][0-9]*$'
  then
    usage
  fi
  first=$1
  last=$2
  shift 2
fi
if [ "$operation" = find ]
then
  [ $# -eq 2 ] || usage
  input KNOWN "$1"
  shift
fi

while [ $# -gt 0 ]
do
  if [ "$operation" = reach ] && [ "$1" = -r ] && [ $# -ge 2 ]
  then
    printf ' %s' "$2" >> "$work.roots"
    shift 2
  elif [ "$operation" = reach ] && [ "$1" = -c ] && [ $# -ge 2 ]
  then
    input CALLERS "$2"
    shift 2
  elif [ "$1" = -k ] && [ $# -ge 2 ] && [ "$operation" != count ] \
    && [ "$operation" != range ] && [ "$operation" != find ]
  then
    input KNOWN "$2"
    shift 2
  else
    if [ "${1#-}" != "$1" ]
    then
      usage
    fi
    input SUBJECT "$1"
    subjects=$((subjects + 1))
    shift
  fi
done
[ "$subjects" -ge 1 ] || usage
if [ "$operation" = range ] || [ "$operation" = find ]
then
  [ "$subjects" -eq 1 ] || usage
fi
if ! printf '%s\n' "$operation" | grep -q -x -E 'count|range|find|reach|repeats|obligations|skips'
then
  usage
fi
if [ -s "$work.roots" ]
then
  printf '(roots%s)\n' "$(cat "$work.roots")" > "$work.rootstext"
  input ROOTS "$work.rootstext"
  sed '$s/.*/the roots given by -r/' "$work.names" > "$work.names2"
  mv "$work.names2" "$work.names"
fi

inputs=$(wc -l < "$work.roles")

# Writes the line of the failure of form $form of input $k, for $message.
failure() {
  echo "forms/forms.sh: $(sed -n "${k}p" "$work.names"): form $form: $message" >&2
  exit 1
}

# Fails, under BOYMOO_SUITE, if the executable $1 is missing.
needs() {
  if [ ! -x "$1" ]
  then
    echo "forms/forms.sh: $1 is missing; under BOYMOO_SUITE the job $2 builds it" >&2
    exit 2
  fi
}

if [ -z "$TOOLS_ON_RUNNER" ]
then
  if [ -n "$BOYMOO_SUITE" ]
  then
    needs build/forms/forms tools.compiled
  else
    sh canonicaliser/build.sh forms || exit 2
  fi
  . compiler/frame.sh
  printf '%s' "$operation" > "$work.operation"
  printf '%s' "$first" > "$work.first"
  printf '%s' "$last" > "$work.last"
  {
    frame_field "$work.operation"
    frame_field "$work.first"
    frame_field "$work.last"
    i=1
    while [ "$i" -le "$inputs" ]
    do
      input_at "$i"
      printf '%s' "$role" > "$work.role"
      frame_field "$work.role"
      frame_field "$path"
      i=$((i + 1))
    done
  } | build/forms/forms > "$work.out"
  status=$?
  if [ $status -ne 0 ]
  then
    exit $status
  fi

  # The value is the text or the numbers that the operation writes, which
  # never begin with !; or a line "!I N MESSAGE" for a text that fails.
  if [ "$(head -c 1 "$work.out")" != '!' ]
  then
    cat "$work.out"
    exit 0
  fi
  place=$(sed -n 's/^!\([0-9]*\) \([0-9]*\) .*$/\1 \2/p' "$work.out")
  if [ -z "$place" ]
  then
    echo "forms/forms.sh: the forms tool wrote neither a value nor a failure" >&2
    exit 2
  fi
  k=${place% *}
  form=${place#* }
  message=$(sed -n 's/^![0-9]* [0-9]* \(.*\)$/\1/p' "$work.out")
  failure
fi

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  if [ -n "$BOYMOO_SUITE" ]
  then
    needs "$RUNNER" runner.build
  else
    if ! make -s -f runner/Makefile > "$work.runner-build" 2>&1
    then
      cat "$work.runner-build" >&2
      exit 2
    fi
  fi
fi
memory=
if [ -n "$RUNNER_MEGABYTES" ]
then
  memory="-m $RUNNER_MEGABYTES"
fi
{
  printf '(BOYMOO-CANONICALISER::FORMS (COMMON-LISP::QUOTE "%s") (COMMON-LISP::QUOTE %s) (COMMON-LISP::QUOTE %s) (COMMON-LISP::QUOTE (' \
    "$operation" "$first" "$last"
  i=1
  while [ "$i" -le "$inputs" ]
  do
    input_at "$i"
    if [ "$i" -gt 1 ]
    then
      printf ' '
    fi
    printf '(BOYMOO-CANONICALISER::%s . "' "$role"
    LC_ALL=C sed 's/[\\"]/\\&/g' "$path"
    printf '")'
    i=$((i + 1))
  done
  printf ')))\n'
} | "$RUNNER" $memory -p canonicaliser/package.core \
  canonicaliser/canonicaliser.core forms/forms.core > "$work.out"
status=$?
if [ $status -ne 0 ]
then
  exit $status
fi

# The value is a text, a string that ends with a line feed unless it is
# empty, so that the last line the runner writes is the closing quotation
# mark alone; or a list of numbers; or a list (I N "MESSAGE"), whose message
# holds no quotation mark and no backslash.
if [ "$(head -c 1 "$work.out")" = '"' ]
then
  tail -c +2 "$work.out" \
    | LC_ALL=C sed -e '$d' -e 's/\\\(.\)/\1/g'
  exit 0
fi
if ! grep -q '"' "$work.out"
then
  if [ "$(cat "$work.out")" != COMMON-LISP::NIL ]
  then
    tr -d '()' < "$work.out" \
      | tr ' ' '\n'
  fi
  exit 0
fi
place=$(sed -n 's/^(\([0-9]*\) \([0-9]*\) "\(.*\)")$/\1 \2/p' "$work.out")
if [ -z "$place" ]
then
  echo "forms/forms.sh: the runner wrote neither a value nor a failure" >&2
  exit 2
fi
message=$(sed -n 's/^([0-9]* [0-9]* "\(.*\)")$/\1/p' "$work.out")
k=${place% *}
form=${place#* }
failure
