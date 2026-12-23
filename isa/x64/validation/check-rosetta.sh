# Compares the Rosetta instruction samples with the compiled theory.

set -efu

if [ "$#" -ne 2 ]
then
  echo 'usage: sh isa/x64/validation/check-rosetta.sh NATIVE-BUILD BUILD-DIRECTORY' >&2
  exit 2
fi

native_build=$1
work=$2
mkdir -p "$work"
sh isa/x64/validation/rosetta.sh "$work" > "$work/samples.lisp"
cat > "$work/main.lisp" <<'LISP'
(in-package "BOYMOO-ISA")

; Compare each recorded Rosetta state transition with the theory.
(defun x64-probe-main (input)
  (declare (ignore input))
  (x64-probe-report *x64-rosetta-samples*))
LISP

sh "$native_build" -e BOYMOO-ISA::X64-PROBE-MAIN -o "$work/compare" \
  $(sh isa/x64/build.sh --files) isa/x64/validation/rosetta.lisp \
  "$work/samples.lisp" "$work/main.lisp"
(
  ulimit -t 180
  "$work/compare" > "$work/differences" <<'EMPTY'
EMPTY
)
if [ -s "$work/differences" ]
then
  cat "$work/differences" >&2
  exit 1
fi

count=$(grep -c '^    ("' "$work/samples.lisp")
printf '%s Rosetta instruction observations matched.\n' "$count"
