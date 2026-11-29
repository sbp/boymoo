#!/bin/sh
# Certifies the books of the exporter, from the root of the repository:
#
#     sh export/certify.sh [-d DIR] [--guards | --fresh-guards]
#
# It copies checks/canon.lisp, the printer of the formats, and
# export/core.lisp, the core of the exporter, into the directory DIR,
# build/export/acl2/ unless -d names another, and has ACL2 certify each
# that changed or has no certificate. With --guards it also certifies the
# guard books in dependency order, and with --fresh-guards it certifies
# those books from scratch. export/book.sh runs it with --guards, and the
# scripts of export/proofs/ run it, with -d under the commit suite
# (suite/README.md), so that each set of proofs certifies into a directory
# of its own. It prints nothing unless something fails, and then it exits
# with status 1, or with status 3 under any version of ACL2 but the one
# that checks/version.lsp names.
#
# Under the commit suite, where BOYMOO_SUITE is set, only the suite's job
# export.certify, which also sets BOYMOO_EXPORT_CERTIFY, certifies into
# build/export/acl2/. Run by any other job, the script certifies nothing
# there, and fails if a book there is not certified from its present
# source. The job export.certify ends with one run of ACL2 that includes
# every book it names; if ACL2 refuses a certificate, as it refuses one
# made by another version of ACL2 or with distributed books that have
# since changed, the job removes every certificate and certifies every
# book again.

usage() {
  echo 'usage: sh export/certify.sh [-d DIR] [--guards | --fresh-guards]' >&2
  exit 2
}

dir=build/export/acl2
mode=
while [ "$#" -gt 0 ]
do
  case $1 in
    -d)
      [ "$#" -ge 2 ] || usage
      dir=${2%/}
      shift 2
      ;;
    --guards|--fresh-guards)
      mode=$1
      shift
      ;;
    *)
      usage
      ;;
  esac
done

guard_books='guards-events guards-data guards-terms guards-items guards-report guards-lines guards'
books='canon core'
if [ -n "$mode" ]
then
  books="$books $guard_books"
fi

# Only the job export.certify writes the suite's shared certificates.
readonly_dir=0
if [ -n "${BOYMOO_SUITE-}" ] && [ -z "${BOYMOO_EXPORT_CERTIFY-}" ] &&
  [ "$dir" = build/export/acl2 ]
then
  readonly_dir=1
fi

refuse() {
  echo "export/certify.sh: $1; under the commit suite only the job export.certify certifies into $dir" >&2
  exit 1
}

stale() {
  refuse "$dir/$1 is not certified from its present source"
}

# A run that may write the directory holds its lock (export/lock.sh), so
# that no other script certifies into it at the same time.
if [ "$readonly_dir" -eq 0 ]
then
  mkdir -p "$dir" || exit 1
  . export/lock.sh
  lock_directory "$dir"
fi
if [ "$mode" = --fresh-guards ]
then
  [ "$readonly_dir" -eq 0 ] || refuse 'it cannot certify afresh'
  for b in $guard_books
  do
    rm -f "$dir/$b.cert" || exit 1
  done
fi

certify_books() {
  recertify_guards=0
  for b in $books
  do
    case $b in
      canon)
        f=checks/canon.lisp
        ;;
      core)
        f=export/core.lisp
        ;;
      *)
        f=export/proofs/$b.lisp
        ;;
    esac
    if [ "$readonly_dir" -eq 1 ]
    then
      cmp -s "$f" "$dir/$b.lisp" || stale "$b"
      [ -f "$dir/$b.cert" ] || stale "$b"
      continue
    fi
    if ! cmp -s "$f" "$dir/$b.lisp"
    then
      cp "$f" "$dir/$b.lisp" || exit 1
      rm -f "${dir:?}/${b:?}.cert" || exit 1
    fi
    case $b in
      guards*)
        if [ "$recertify_guards" -eq 1 ]
        then
          rm -f "${dir:?}/${b:?}.cert" || exit 1
        fi
        ;;
    esac
    if [ ! -f "$dir/$b.cert" ]
    then
      if [ "$b" = core ]
      then
        for dependent in $guard_books
        do
          rm -f "$dir/$dependent.cert" || exit 1
        done
      fi
      printf '(ld "checks/version.lsp")\n(certify-book "%s/%s" 0 :default :skip-proofs-okp nil :defaxioms-okp nil :ttags nil :pcert nil)\n' "$dir" "$b" \
        | timeout 1800 acl2 > "$dir/$b.out" 2>&1
      status=$?
      if [ "$status" -eq 3 ]
      then
        echo "export/certify.sh stopped: $(sed -n 's/^version: //p' "$dir/$b.out")" >&2
        exit 3
      fi
      if [ ! -f "$dir/$b.cert" ]
      then
        echo "export/certify.sh: ACL2 did not certify $f; see $dir/$b.out" >&2
        exit 1
      fi
      if [ "$b" != canon ]
      then
        recertify_guards=1
      fi
    fi
  done
}

# ACL2 includes each book with a certificate that it accepts, and then
# prints a line that says so; otherwise it ends with status 1.
included() {
  {
    echo '(ld "checks/version.lsp")'
    echo "(set-ld-error-action '(:exit 1) state)"
    for b in $books
    do
      printf '(include-book "%s/%s" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)\n' "$dir" "$b"
    done
    echo '(cw "~%export-certify: all included~%")'
    echo '(good-bye)'
  } | timeout 600 acl2 > "$dir/include.out" 2>&1 &&
    grep -Fxq 'export-certify: all included' "$dir/include.out"
}

certify_books
if [ -n "${BOYMOO_SUITE-}" ] && [ -n "${BOYMOO_EXPORT_CERTIFY-}" ] && ! included
then
  for b in $books
  do
    rm -f "$dir/$b.cert" || exit 1
  done
  certify_books
  if ! included
  then
    echo "export/certify.sh: ACL2 refuses a certificate it has just written; see $dir/include.out" >&2
    exit 1
  fi
fi
if [ "$readonly_dir" -eq 0 ]
then
  unlock_directory "$dir"
fi
exit 0
