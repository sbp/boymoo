# sh suite/isolated.sh PRODUCT... -- COMMAND [ARGUMENT...]
#
# Runs a command for a job of the commit suite in a stand-in for the root
# of the repository, so that a script which writes to a fixed path under
# build/ writes to the job's own directory. The stand-in is
# BOYMOO_SCRATCH/root. It links to everything of the repository that git
# tracks or would add, and its build/ holds only links to the files of the
# PRODUCTs, files or directories under build/ that other jobs have made.
# A new file that the command writes under build/ stays in the stand-in.
# The command must not write to a product. The suite checks that it has not.
#
# Run from the root of the repository, with BOYMOO_SCRATCH set, as the
# suite sets it. Without the suite, run COMMAND itself.

set -eu
usage() {
  echo 'usage: BOYMOO_SCRATCH=DIRECTORY sh suite/isolated.sh PRODUCT... -- COMMAND [ARGUMENT...]' >&2
  exit 2
}
[ -n "${BOYMOO_SCRATCH-}" ] || usage
root=$(pwd -P)
mkdir -p "$BOYMOO_SCRATCH"
scratch=$(cd "$BOYMOO_SCRATCH" && pwd -P)
stand=$scratch/root
rm -rf "$stand"
mkdir -p "$stand/build" "$scratch/work" "$scratch/tmp"

git ls-files --cached --others --exclude-standard > "$scratch/files"
sed 's|/.*||' "$scratch/files" | sort -u > "$scratch/names"
[ -s "$scratch/names" ] || {
  echo 'suite/isolated.sh: git lists no file here' >&2
  exit 1
}
while read -r name
do
  ln -s "$root/$name" "$stand/$name"
done < "$scratch/names"
while [ $# -gt 0 ] && [ "$1" != -- ]
do
  case $1 in
    *..*) usage ;;
    build/?*) ;;
    *) usage ;;
  esac
  if [ ! -e "$1" ]
  then
    echo "suite/isolated.sh: $1 is missing; the job that makes it must run first" >&2
    exit 1
  fi
  find "$1" -type f > "$scratch/files"
  while read -r file
  do
    mkdir -p "$stand/$(dirname "$file")"
    ln -s "$root/$file" "$stand/$file"
  done < "$scratch/files"
  shift
done
[ $# -ge 2 ] || usage
shift

BOYMOO_SCRATCH=$scratch/work
TMPDIR=$scratch/tmp
export BOYMOO_SCRATCH TMPDIR
cd "$stand"
exec "$@"
