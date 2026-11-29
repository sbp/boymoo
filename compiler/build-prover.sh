# Builds the compiled prover, build/compiler/prover. From the root of the
# repository, after sh prover/build-all.sh:
#
#     sh compiler/build-prover.sh
#     COMPILER=EXECUTABLE sh compiler/build-prover.sh
#
# PROVER_HEAP_LIMIT gives the executable's heap limit in MiB, an integer
# from 1 to 4096, 1024 by default. COMPILER chooses the compiler. With
# COMPILER unset or empty, the compiler build/compiler/compiler-2
# compiles the prover, and the script first runs sh compiler/bootstrap.sh
# when that executable is missing or older than a book of the compiler.
# With COMPILER set to another compiled compiler, that executable
# compiles the prover as it stands. The canonicaliser and the forms tool
# that pick out its input run compiled (canonicaliser/README.md).
#
# With BOYMOO_SUITE set, as the commit suite (suite/README.md) sets it, the
# script neither builds the driver nor bootstraps the compiler, which the
# suite's jobs prover.build and compiler.bootstrap do first.  With
# BOYMOO_SCRATCH set, its lock directory is in that directory.
set -eu
export LC_ALL=C

fail() {
    printf 'compiler/build-prover.sh: %s\n' "$*" >&2
    exit 2
}

. compiler/target.sh
need_machine_target compiler/build-prover.sh

compiler=${COMPILER-}
if [ -n "$compiler" ]; then
    [ -x "$compiler" ] || fail "COMPILER names no executable: $compiler"
    case $compiler in */*) ;; *) compiler=./$compiler ;; esac
fi

limit=${PROVER_HEAP_LIMIT:-1024}
case $limit in ''|*[!0-9]*|0*) fail 'PROVER_HEAP_LIMIT must be an integer from 1 to 4096' ;; esac
[ "${#limit}" -le 4 ] && [ "$limit" -le 4096 ] ||
    fail 'PROVER_HEAP_LIMIT must be an integer from 1 to 4096'

driver=build/prover/driver
exported=$driver/export/driver
book=$driver/acl2/prover-entry
work=build/compiler/prover-build
entry=BOYMOO-PROVER::PROVER-ENTRY
mkdir -p "$work/tmp"
TMPDIR=$PWD/$work/tmp
export TMPDIR
lock=$work/lock
if [ -n "${BOYMOO_SCRATCH-}" ]
then
  lock=${BOYMOO_SCRATCH%/}/prover-build.lock
fi
mkdir "$lock" || fail 'a compiled prover build is already running'
trap 'rm -rf "$lock"; rm -f "$work/prover.tmp"' 0
trap 'exit 2' HUP INT TERM

# No other script writes build/prover/ while this one certifies its entry
# there: it holds the directory's lock (export/lock.sh), under which
# prover/driver/build.sh goes on.
. export/lock.sh
lock_directory build/prover

if [ -z "${BOYMOO_SUITE-}" ]
then
  sh prover/driver/build.sh
fi
if ! cmp -s compiler/prover-entry.lisp "$book.lisp" ||
   [ ! -s "$book.cert" ] || [ "$driver/acl2/driver.cert" -nt "$book.cert" ]; then
    cp compiler/prover-entry.lisp "$book.lisp"
    rm -f "$book.cert"
    {
        printf '%s\n' '(ld "checks/version.lsp")'
        printf '%s\n' "(set-ld-error-action '(:exit 1) state)"
        printf '%s\n' '(ld "build/prover/acl2/package.lsp")'
        printf '%s\n' '(ld "build/prover/driver/acl2/checker/package.lsp")'
        printf '(certify-book "%s" 2 :default :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)\n' "$book"
        printf '%s\n' '(good-bye)'
    } | sh prover/tools/acl2.sh > "$work/certify.log" 2>&1 ||
        fail "ACL2 could not certify the entry. See $work/certify.log."
fi
[ -s "$book.cert" ] || fail "ACL2 did not certify the entry. See $work/certify.log."

out=$work/entry
if [ ! -s "$out.program" ] || [ ! -s "$out.readback" ] || [ "$book.cert" -nt "$out.program" ] ||
  [ build/export/acl2/canon.cert -nt "$out.program" ]
then
    rm -f "$out.program" "$out.readback"
    {
        printf '%s\n' '(ld "checks/version.lsp")'
        printf '%s\n' "(set-ld-error-action '(:exit 1) state)"
        printf '%s\n' "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
        printf '%s\n' '(assign bx-boot-hi (max-absolute-event-number (w state)))'
        printf '%s\n' '(ld "build/prover/acl2/package.lsp")'
        printf '%s\n' '(ld "build/prover/driver/acl2/checker/package.lsp")'
        printf '%s\n' '(include-book "build/prover/driver/acl2/driver" :uncertified-okp nil)'
        printf '%s\n' '(assign bx-lo (max-absolute-event-number (w state)))'
        printf '(include-book "%s" :uncertified-okp nil)\n' "$book"
        printf '%s\n' '(assign bx-hi (max-absolute-event-number (w state)))'
        printf '%s\n' '(ld "build/export/ground-fns.lsp")'
        printf '%s\n' '(include-book "build/export/acl2/canon" :uncertified-okp nil)'
        printf '%s\n' '(include-book "build/export/acl2/guards" :uncertified-okp nil)'
        printf '%s\n' '(ld "export/export.lsp")' '(set-guard-checking t)'
        printf '(bx-export-book (@ bx-ground-fns) (@ bx-boot-hi) (@ bx-lo) (@ bx-hi) "%s" state)\n' "$out"
        printf '%s\n' '(ld "export/readback.lsp")'
        printf '(rb-readback "%s" :book (@ bx-lo) (@ bx-hi) (@ bx-ground-fns) state)\n' "$out"
        printf '%s\n' '(good-bye)'
    } | sh prover/tools/acl2.sh > "$work/export.log" 2>&1 ||
        fail "ACL2 could not export the entry. See $work/export.log."
fi
# The readback has a readback form for each of the two files, and every
# form's two counts agree.
. compiler/readback.sh
[ -s "$out.program" ] && readback_agrees "$out.readback" &&
  sh canonicaliser/canonicalise.sh -w readback "$out.readback" > "$work/readback.files" &&
  [ "$(sh forms/forms.sh count "$work/readback.files")" = 2 ] ||
  fail "The entry did not pass readback. See $work/export.log."

if [ -z "$compiler" ] && [ -n "${BOYMOO_SUITE-}" ]
then
  compiler=build/compiler/compiler-2
  [ -x "$compiler" ] || fail "no $compiler, which the suite's job compiler.bootstrap writes"
elif [ -z "$compiler" ]; then
    compiler=build/compiler/compiler-2
    stale=
    [ -x "$compiler" ] || stale=1
    for source in compiler/*.lisp compiler/proofs/rega-check.lisp compiler/package.lsp; do
        case $source in *checker-entry.lisp|*prover-entry.lisp) continue ;; esac
        [ ! "$source" -nt "$compiler" ] || stale=1
    done
    [ -z "$stale" ] || sh compiler/bootstrap.sh
fi

# The package statements, and the define and attach forms that the entry
# reaches, which the canonicaliser and the forms tool pick out by reading
# the forms.
library=build/export/library
sh canonicaliser/canonicalise.sh -w package -w hidden-package \
  spec/ground.txt "$library.statements" "$exported.statements" "$out.statements" > "$work/packages"
sh forms/forms.sh -p "$library.statements" -p "$exported.statements" -p "$out.statements" \
  reach -r "$entry" "$library.program" "$exported.program" "$out.program" > "$work/program"
{
  cat "$work/packages" "$work/program"
  printf '\n(entry %s)\n' "$entry"
  if [ "$limit" -ne 4096 ]
  then
    printf '(heap-limit %s)\n' "$limit"
  fi
  target_statement "$machine"
} > "$work/prover.input"

time -p "$compiler" < "$work/prover.input" > "$work/prover.tmp"
[ -s "$work/prover.tmp" ] || fail 'The compiler wrote no executable.'
chmod +x "$work/prover.tmp"
mv "$work/prover.tmp" build/compiler/prover
printf 'Built build/compiler/prover with a heap limit of %s MiB.\n' "$limit"
unlock_directory build/prover
