# Certifies the x86-64 theory and validation books.
# Run sh isa/x64/build.sh [-d BUILD-DIRECTORY] [-c COMPILER-BOOKS].
# COMPILER-BOOKS supplies certified books for the assembler and ELF writer proofs.
# ACL2 names the command and its arguments, separated by spaces.
# The --files option lists the source files of the executable theory in order.

set -efu

books='bits/bits memory/memory elf/elf linux/linux x64/state x64/decode
x64/linux x64/execute x64/run x64/loader x64/behaviour'

if [ "${1-}" = --files ] && [ "$#" -eq 1 ]
then
  printf '%s\n' isa/package.lsp
  for book in $books
  do
    printf '%s\n' "isa/$book.lisp"
  done
  exit 0
fi

work=build/isa/x64/acl2
compiler_books=

# Report the command-line forms accepted by this build.
usage() {
  echo 'usage: sh isa/x64/build.sh [-d BUILD-DIRECTORY] [-c COMPILER-BOOKS] | --files' >&2
  exit 2
}
while getopts 'd:c:' option
do
  case $option in
    d)
      work=$OPTARG
      ;;
    c)
      compiler_books=$OPTARG
      ;;
    *)
      usage
      ;;
  esac
done
shift "$((OPTIND - 1))"
if [ "$#" -ne 0 ]
then
  usage
fi

acl2=${ACL2:-acl2}
mkdir -p "$work/tmp"
lock=$work/.certifying
if ! mkdir "$lock"
then
  echo "x64/build.sh: cannot acquire the certification lock in $work" >&2
  exit 1
fi
trap 'rmdir "$lock"' EXIT
trap 'exit 1' HUP INT TERM

# Certify a staged book after the supplied setup events.
certify_book() (
  cd "$work"
  book=$1
  setup=$2
  count=$3
  rm -f "$book.cert"
  printf '%s\n(certify-book "%s" %s)\n(good-bye)\n' "$setup" "$book" "$count" > "$book.in"
  TMPDIR="$PWD/tmp"
  export TMPDIR
  if ! $acl2 < "$book.in" > "$book.log" 2>&1 || [ ! -s "$book.cert" ]
  then
    echo "x64/build.sh: certification failed for $book. See $work/$book.log" >&2
    exit 1
  fi
)

# Record the last complete dependency build.
complete=$work/.complete
stale=1
if [ -f "$complete" ]
then
  stale=0
fi
rm -f "$complete"

load_package='(ld "package.lsp" :ld-error-action :error)'
if ! cmp -s isa/package.lsp "$work/package.lsp"
then
  cp isa/package.lsp "$work/package.lsp"
  stale=1
fi

for book in $books x64/validation/rosetta x64/validation/system
do
  mkdir -p "$(dirname "$work/$book")"
  if ! cmp -s "isa/$book.lisp" "$work/$book.lisp"
  then
    cp "isa/$book.lisp" "$work/$book.lisp"
    stale=1
  fi

  if [ "$stale" -ne 0 ] || [ ! -s "$work/$book.cert" ]
  then
    stale=1
    certify_book "$book" "$load_package" 1
  fi
done
: > "$complete"

if [ -n "$compiler_books" ]
then
  if [ ! -f "$compiler_books/package.lsp" ] || [ ! -s "$compiler_books/x64.cert" ] \
    || [ ! -s "$compiler_books/linux.cert" ]
  then
    echo 'x64/build.sh: compiler book directory needs package.lsp, x64.cert and linux.cert' >&2
    exit 2
  fi
  compiler_books=$(cd "$compiler_books" && pwd)
  compiler_path=$(printf '%s' "$compiler_books" \
    | sed -e 's/\\/\\\\/g' -e 's/"/\\"/g')
  setup=$(cat <<LISP
$load_package
(ld "$compiler_path/package.lsp" :ld-error-action :error)
(add-include-book-dir :boymoo-compiler "$compiler_path")
LISP
  )
  for book in x64/decode-assembly x64/assembly-step x64/loader-compiler
  do
    cp "isa/$book.lisp" "$work/$book.lisp"
    certify_book "$book" "$setup" 3
  done
fi

printf 'Certified x86-64 books in %s\n' "$work"
