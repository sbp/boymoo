#!/bin/sh
# Writes the canonical text of texts of ACL2 Core, computed by the compiled
# canonicaliser.  From the root of the repository:
#
#   sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE...
#
# It writes to standard output the canonical text of each FILE, one after
# another.  The package and hidden-package statements of spec/ground.txt, of
# each file named by -p, in order, and of each FILE are in force in the
# files after them; a file named by -p is read and checked, and its
# canonical text is not written.  With -w it writes only the forms whose
# word is one of the WORDs, though it reads and checks every form.  If a
# file breaks the rules of the format, it writes the file, the number of the
# form that fails and the reason to standard error, writes nothing to
# standard output, and exits with status 1; if the runner stops, it exits
# with the runner's status.
#
# It runs the executable build/canonicaliser/canonicalise, which the
# compiler of compiler/README.md makes from canonicaliser/package.core,
# canonicaliser.core and entry.core; sh canonicaliser/build.sh builds it
# first when it is missing or stale.  The one exception is the compiler's
# own build, which needs the canonicaliser before any compiler exists:
# compiler/build.sh and compiler/bootstrap.sh set TOOLS_ON_RUNNER, and with
# TOOLS_ON_RUNNER set this script runs canonicaliser.core on the reference
# runner instead, RUNNER or build/runner/boymoo-run, which it then builds
# with runner/Makefile, with the limit of memory RUNNER_MEGABYTES in
# megabytes (its -m) if that is set.  CANONICALISER may name a directory
# whose package.core and canonicaliser.core the runner runs in place of
# those of canonicaliser/.  The two give the same output.
#
# Under BOYMOO_SUITE, which the suite of suite/README.md sets, it builds
# neither the executable nor the runner, which the suite's jobs
# tools.compiled and runner.build build, and fails if the one it needs is
# missing.  It keeps its temporary files in the directory BOYMOO_SCRATCH
# if that is set.

usage() {
  echo "usage: sh canonicaliser/canonicalise.sh [-w WORD]... [-p FILE]... FILE..." >&2
  exit 2
}

# The bytes of the file $1 as the text of a string: " and \ each after a
# backslash, and every other byte as itself.
quote() {
  printf '"'
  LC_ALL=C sed 's/[\\"]/\\&/g' "$1"
  printf '"'
}

# Calls the function $1 for each of the arguments after it, with two
# arguments: the kind of the argument, w for a WORD after -w, p for a FILE
# after -p and t for a FILE to canonicalise; and the argument.
each() {
  action=$1
  shift
  while [ $# -gt 0 ]
  do
    if [ "$1" = -w ] || [ "$1" = -p ]
    then
      if [ $# -lt 2 ]
      then
        usage
      fi
      "$action" "${1#-}" "$2"
      shift 2
    else
      "$action" t "$1"
      shift
    fi
  done
}

# Checks one argument of the command line, and counts the words and texts.
check() {
  if [ "$1" = w ]
  then
    if ! printf '%s\n' "$2" | grep -q '^[a-z-][a-z-]*$'
    then
      echo "canonicaliser/canonicalise.sh: not a word: $2" >&2
      exit 2
    fi
    words=$((words + 1))
  elif [ ! -f "$2" ]
  then
    echo "canonicaliser/canonicalise.sh: no file $2" >&2
    exit 2
  elif [ "$1" = t ]
  then
    texts=$((texts + 1))
  fi
}

# Writes one element of the list of the term whose kind is $kind: a word as
# a string, or the bytes of a file as a string; each but the first of the
# list after a space.
element() {
  if [ "$1" = "$kind" ]
  then
    printf '%s' "$space"
    space=' '
    if [ "$1" = w ]
    then
      printf '"%s"' "$2"
    else
      quote "$2"
    fi
  fi
}

# The words named by -w, separated by single spaces.
word_element() {
  if [ "$1" = w ]
  then
    printf '%s%s' "$space" "$2"
    space=' '
  fi
}

# One byte for each file named by -p.
count_p() {
  if [ "$1" = p ]
  then
    printf 'p'
  fi
}

# The file $2, as a field of the compiled canonicaliser's input, if its
# kind is $kind.
frame_element() {
  if [ "$1" = "$kind" ]
  then
    frame_field "$2"
  fi
}

# Sets file to the name of the text numbered $k, counting with i the texts
# of the kind $kind.
name() {
  if [ "$1" = "$kind" ]
  then
    i=$((i + 1))
    if [ "$i" -eq "$k" ]
    then
      file=$2
    fi
  fi
}

texts=0
words=0
each check "$@"
if [ "$texts" -eq 0 ]
then
  usage
fi

work=${BOYMOO_SCRATCH:-build/canonicaliser}
mkdir -p "$work" || exit 2
out=$work/out.$$
trap 'rm -f "$out" "$out".*' 0

# Writes the name of the text numbered $k, counting from 1: spec/ground.txt,
# then the files named by -p, then the others; then the line of the failure.
failure() {
  file=spec/ground.txt
  i=1
  for kind in p t
  do
    each name "$@"
  done
  echo "canonicaliser/canonicalise.sh: $file: form $form: $message" >&2
  exit 1
}

# Fails, under BOYMOO_SUITE, if the executable $1 is missing.
needs() {
  if [ ! -x "$1" ]
  then
    echo "canonicaliser/canonicalise.sh: $1 is missing; under BOYMOO_SUITE the job $2 builds it" >&2
    exit 2
  fi
}

if [ -z "$TOOLS_ON_RUNNER" ]
then
  if [ -n "$BOYMOO_SUITE" ]
  then
    needs build/canonicaliser/canonicalise tools.compiled
  else
    sh canonicaliser/build.sh canonicalise || exit 2
  fi
  . compiler/frame.sh
  kind=w
  space=
  each word_element "$@" > "$out.words"
  echo "$(($(each count_p "$@" | wc -c) + 1))" | tr -d '\n' > "$out.count"
  {
    frame_field "$out.words"
    frame_field "$out.count"
    frame_field spec/ground.txt
    kind=p
    each frame_element "$@"
    kind=t
    each frame_element "$@"
  } | build/canonicaliser/canonicalise > "$out"
  status=$?
  if [ $status -ne 0 ]
  then
    exit $status
  fi

  # The value is the canonical text, which never begins with !; or a line
  # "!I N MESSAGE" for a text that fails.
  if [ "$(head -c 1 "$out")" != '!' ]
  then
    cat "$out"
    exit 0
  fi
  place=$(sed -n 's/^!\([0-9]*\) \([0-9]*\) .*$/\1 \2/p' "$out")
  if [ -z "$place" ]
  then
    echo "canonicaliser/canonicalise.sh: the canonicaliser wrote neither a text nor a failure" >&2
    exit 2
  fi
  k=${place% *}
  form=${place#* }
  message=$(sed -n 's/^![0-9]* [0-9]* \(.*\)$/\1/p' "$out")
  failure "$@"
fi

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  if [ -n "$BOYMOO_SUITE" ]
  then
    needs "$RUNNER" runner.build
  else
    make -s -f runner/Makefile > /dev/null || exit 2
  fi
fi
program=${CANONICALISER:-canonicaliser}
memory=
if [ -n "$RUNNER_MEGABYTES" ]
then
  memory="-m $RUNNER_MEGABYTES"
fi

{
  if [ "$words" -eq 0 ]
  then
    printf '(BOYMOO-CANONICALISER::CANONICALISE'
  else
    printf '(BOYMOO-CANONICALISER::CANONICALISE-WORDS (COMMON-LISP::QUOTE ('
    kind=w
    space=
    each element "$@"
    printf '))'
  fi
  printf ' (COMMON-LISP::QUOTE ('
  quote spec/ground.txt
  kind=p
  space=' '
  each element "$@"
  printf ')) (COMMON-LISP::QUOTE ('
  kind=t
  space=
  each element "$@"
  printf ')))\n'
} | "$RUNNER" $memory -p spec/ground.txt -p "$program/package.core" "$program/canonicaliser.core" \
  > "$out"
status=$?
if [ $status -ne 0 ]
then
  exit $status
fi

# The value is the canonical text as a string, which ends with a line feed
# unless it is empty, so that the last line the runner writes is the closing
# quotation mark alone; or else a list (I N "MESSAGE"), whose message holds
# no quotation mark and no backslash.  The texts are numbered from 1:
# spec/ground.txt, then the files named by -p, then the others.
if [ "$(head -c 1 "$out")" = '"' ]
then
  tail -c +2 "$out" \
    | LC_ALL=C sed -e '$d' -e 's/\\\(.\)/\1/g'
  exit 0
fi
place=$(sed -n 's/^(\([0-9]*\) \([0-9]*\) "\(.*\)")$/\1 \2/p' "$out")
if [ -z "$place" ]
then
  echo "canonicaliser/canonicalise.sh: the runner wrote neither a text nor a failure" >&2
  exit 2
fi
k=${place% *}
form=${place#* }
message=$(sed -n 's/^([0-9]* [0-9]* "\(.*\)")$/\1/p' "$out")
failure "$@"
