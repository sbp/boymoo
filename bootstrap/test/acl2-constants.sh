#!/bin/sh
# Writes the values of ACL2's constants that ACL2 Light programs use, as ACL2
# 8.7 holds them, in ACL2 Core text. From the root of the repository:
#
#   sh bootstrap/test/acl2-constants.sh ROOT OUTPUT
#
# ROOT is the directory that holds checks/ (. from the root of the
# repository). OUTPUT is the file to write: for each constant, in the order
# below, the form (constant NAME VALUE), NAME the constant's symbol and
# VALUE its value, a datum, as canonical text (spec/formats.md, section 2),
# printed by BM-FORM of ROOT/checks/canon.lisp. It needs acl2, ACL2 8.7, on
# the PATH, and stops under any other version (checks/version.lsp). The
# commands that ACL2 runs are written beside OUTPUT, as OUTPUT.lsp, and
# ACL2's log as OUTPUT.log.

set -eu

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/acl2-constants.sh ROOT OUTPUT" >&2
  exit 2
fi
root=$1
output=$2
if [ "${output#/}" = "$output" ]
then
  output=$(pwd)/$output
fi
mkdir -p "$(dirname "$output")"
rm -f "$output"

constants='*acl2-exports*
*common-lisp-symbols-from-main-lisp-package*'

{
  printf '%s\n' '(ld "checks/version.lsp")'
  printf '%s\n' "(set-ld-error-action '(:exit 1) state)"
  printf '%s\n' '(ld "checks/canon.lisp")'
  printf '%s\n' '(defun lc-write (strings chan state)'
  printf '%s\n' '  (declare (xargs :mode :program :stobjs state))'
  printf '%s\n' '  (if (endp strings)'
  printf '%s\n' '      state'
  printf '%s\n' '    (pprogn (princ$ (car strings) chan state)'
  printf '%s\n' '            (newline chan state)'
  printf '%s\n' '            (lc-write (cdr strings) chan state))))'
  printf '(mv-let (chan state) (open-output-channel "%s" :character state)\n' "$output"
  printf '%s\n' '  (pprogn (lc-write (list'
  for name in $constants
  do
    printf '    (bm-form "constant" (list (quote %s) %s))\n' "$name" "$name"
  done
  printf '%s\n' '    ) chan state)'
  printf '%s\n' '    (close-output-channel chan state)))'
  printf '%s\n' '(good-bye)'
} > "$output.lsp"

(
  cd "$root"
  acl2 < "$output.lsp" > "$output.log" 2>&1
)
if [ ! -s "$output" ]
then
  echo "acl2-constants.sh: ACL2 wrote no $output; see $output.log" >&2
  exit 1
fi
