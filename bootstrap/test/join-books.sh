# Test bootstrap/join-books.sh on small books. From the root of the
# repository:
#
#   sh bootstrap/test/join-books.sh
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives.
set -eu
. bootstrap/test/light-work.sh
dir=$work/join
rm -rf "$dir"
mkdir -p "$dir/a" "$dir/b"

printf '(in-package "ACL2")\n(defun g (x) x)' > "$dir/b/base.lisp"
cat > "$dir/a/top.lisp" <<'EOF'
(in-package "ACL2")
(include-book "../b/base")
(include-book "std/lists/top" :dir :system)
(local (include-book "../b/base"))
; (include-book "in-a-comment")
(defun f (x) (g x))
EOF
cat > "$dir/want" <<'EOF'
(in-package "ACL2")
(defun g (x) x)

(in-package "ACL2")
(local (include-book "../b/base"))
; (include-book "in-a-comment")
(defun f (x) (g x))

EOF
sh bootstrap/join-books.sh "$dir/b/base.lisp" "$dir/a/../a/./top.lisp" > "$dir/got"
cmp "$dir/want" "$dir/got"

# Each of these books is refused, with a message that contains the words.
refused() {
  words=$1
  shift
  if sh bootstrap/join-books.sh "$@" > "$dir/got" 2> "$dir/message"
  then
    echo "join-books.sh accepted $*" >&2
    exit 1
  fi
  grep -qF "$words" "$dir/message" || {
    echo "join-books.sh gave another message for $*:" >&2
    cat "$dir/message" >&2
    exit 1
  }
}
refused 'which is not among the files before it' "$dir/a/top.lisp"
refused 'which is not among the files before it' "$dir/a/top.lisp" "$dir/b/base.lisp"
printf '(local (include-book "absent"))\n' > "$dir/a/local.lisp"
refused 'which does not exist' "$dir/a/local.lisp"
printf '(include-book "base" :dir :elsewhere)\n' > "$dir/a/place.lisp"
refused 'is not known here' "$dir/b/base.lisp" "$dir/a/place.lisp"
printf '(include-book\n "../b/base")\n' > "$dir/a/lines.lisp"
refused 'must stand on one line' "$dir/b/base.lisp" "$dir/a/lines.lisp"
refused 'no file' "$dir/absent.lisp"
echo "join-books.sh: 1 text joined, 6 refused"
