# Verify the theorems about KC-COMPILE, the compiler that is used.
# Run from the repository root:
#
#   sh vm/proofs/reader/used.sh
#
# The book of vm/proofs/reader/direct.sh stands first, with the proofs
# that the checker accepted. It is made again unless two records in its
# folder fit: that of its own files, and that of the files from which it was
# made. Both guard against a book that is out of date. They are no proof of
# its origin: for that, give KUM_CONTEXT and USED_DIR as two new folders, so
# that everything is made from the repository. KUM_CONTEXT is the folder of
# the first book and USED_DIR that of the results. After the first book stand
# the definitions of vm/compiler/check.lisp, as the translator writes them,
# and the parts listed below.
set -eu
export LC_ALL=C
d=${KUM_CONTEXT:-build/vm/reader/direct}
o=${USED_DIR:-build/vm/reader/used}
u=vm/proofs/used
mkdir -p "$o"

origin=$(find vm/compiler vm/lowering vm/proofs structured/prelude bootstrap/startup-library.lisp \
           -type f ! -name '*.md' ! -path 'vm/proofs/used/*' ! -path vm/proofs/reader/used.sh \
           ! -path vm/compiler/check.lisp | sort | xargs cksum | cksum)
if ! test -s "$d/integrated.sum" || ! test -s "$d/reader/all.core" ||
   ! test -s "$d/integrated.origin" ||
   test "$origin" != "$(cat "$d/integrated.origin")" ||
   test "$(cat "$d/integrated.statements" "$d/integrated.structured" "$d/integrated.proofs" \
               "$d/wide.statements" "$d/wide.proofs" | cksum)" != "$(cat "$d/integrated.sum")"
then
  KUM_CONTEXT="$d" sh vm/proofs/reader/direct.sh
  echo "$origin" > "$d/integrated.origin"
fi

# The definitions of the compiler's check. The translation of the four
# books that the first book describes must be the one that it used.
cat vm/compiler/reader.lisp vm/compiler/data.lisp vm/compiler/lower.lisp \
    vm/compiler/module.lisp vm/compiler/check.lisp |
  build/light-to-native/light-to-core.native > "$o/all.core"
python3 -B "$u/check-definitions.py" "$d/reader/all.core" "$o/all.core" definitions > "$o/definitions.statements"
python3 -B "$u/check-definitions.py" "$d/reader/all.core" "$o/all.core" equations > "$o/equations.statements"

# The check also calls BUTLAST and STRING<. STRING< calls STRING<-L, and
# that calls CHAR<.
awk 'BEGIN {
       names["COMMON-LISP::BUTLAST"] = names["COMMON-LISP::STRING<"] = 1
       names["ACL2::STRING<-L"] = names["COMMON-LISP::CHAR<"] = 1
     }
     FNR == NR { names[$2] = 1; next }
     $1 == "(defun" && $2 in names' \
  "$d/wide.statements" bootstrap/startup-library.lisp > "$o/library.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
  "$o/library.statements" > "$o/library.proofs"

# The compiled prover sees two definitions of the first book besides.
{
  cat "$o/library.statements"
  printf '%s\n' '(in-package "ACL2")'
  sed -n '/^(defun KRB-AHEAD /,/^  /p
          /^(defun KRG-GROW /,/^  /p' "$d/integrated.statements"
} > "$o/prover.statements"

# The parts in order. A part can have statements, structured proofs, or
# both. The statements of a part marked + are proved by the compiled
# prover. Two parts also have entries in the kernel's own format.
parts='+measures positions groups definitions walks ends text equations
  +characters +numbers limits source chains reading terms letters tables +arith
  lists forms scope data constants literals own worlds leads sizes texts bodies
  progress names queue finish primitives closing entry functions conclusion
  complete signatures arities'
: > "$o/new.statements"
sources= fills=
for part in $parts
do
  name=${part#+}
  file=$u/$name.statements
  case $name in
    definitions|equations) file=$o/$name.statements ;;
  esac
  if ! test -s "$file" && ! test -s "$u/$name.structured"
  then
    echo "there is no part $name" >&2
    exit 1
  fi
  if test -f "$file"; then cat "$file" >> "$o/new.statements"; fi
  if test "$part" != "$name"
  then
    # The prover names its local facts alike in every run.
    own=USED-$(echo "$name" | tr a-z A-Z)
    sh prover/driver/prove.sh "$o/prover.statements" "$file" |
      sed "s/PROVER-/$own-/g" > "$o/$name.proofs"
    fills="$fills $o/$name.proofs"
  fi
  if test -f "$u/$name.structured"; then sources="$sources $u/$name.structured"; fi
  if test -f "$u/$name.proofs"; then fills="$fills $u/$name.proofs"; fi
done
python3 -B "$u/borrow.py" "$d/integrated.structured" kcf $sources > "$o/new.structured"

# The checker accepts any book whose statements are proved. These must be there.
for name in KC-CORRECT KC-REPORTS KC-ACCEPTS KC-FRAMES KC-ARITIES KCF-COMPLETE KCF-NAMES-ANY \
            KCF-EVALUATES KCF-REPLAYS
do
  if ! grep -q "^(defthm $name\$" "$o/new.statements"
  then
    echo "the book does not state $name" >&2
    exit 1
  fi
done

# Compile the new part alone. The statements of the first book have no
# proof here, so the compiler reports each of them.
cat "$d/integrated.statements" "$o/new.statements" > "$o/integrated.statements"
sed 's/timeout -k 5 60 /timeout -k 5 900 /
     s/ran for 60 seconds/ran for 900 seconds/' structured/compile.sh > "$o/compile.sh"
sh "$o/compile.sh" --startup-audit "$o/library.statements" "$o/integrated.statements" \
  "$o/new.structured" "$o/library.proofs" > "$o/new.proofs" 2> "$o/compile.log" || :
if grep -v ': no proof is given for the statement ' "$o/compile.log" >&2
then
  exit 1
fi
python3 -B "$u/join.py" "$d/integrated.proofs" "$o/new.proofs" $fills > "$o/integrated.proofs"

# The checker reads the whole book, with the proofs of every statement.
cat structured/prelude/prelude.statements "$o/integrated.statements" > "$o/all.statements"
cat structured/prelude/prelude.proofs "$o/integrated.proofs" > "$o/all.proofs"
sh compiler/check.sh --startup-audit "$o/library.statements" "$o/all.statements" \
  "$o/all.proofs" "$o/library.proofs" > "$o/check.log"
cat "$o/check.log"
test "$(cat "$o/check.log")" = accepted
# What was accepted. The tests that use the book compare it with this.
cat "$o/all.statements" "$o/all.proofs" "$o/library.statements" "$o/library.proofs" |
  cksum > "$o/accepted.sum"
python3 -B vm/tools/size.py "$o/integrated.statements" "$o/new.structured"
python3 -B vm/tools/size.py "$o/integrated.proofs" "$o/library.proofs"
