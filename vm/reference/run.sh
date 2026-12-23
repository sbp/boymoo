# sh vm/reference/run.sh MODULE < INPUT > OUTPUT
set -eu
if [ "$#" -ne 1 ]; then echo "usage: sh vm/reference/run.sh MODULE" >&2; exit 2; fi
work=$(mktemp -d build/vm/spec.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if ! sh vm/frame.sh "$1" > "$work/frame" ||
   ! build/vm/reference.light < "$work/frame" > "$work/result"
then
  echo "Reference host failure." >&2
  exit 2
fi
read -r status steps peak < "$work/result" || exit 2
printf 'reference instructions %s peak-bytes %s\n' "$steps" "$peak" >&2
case "$status" in
  0) tail -n +2 "$work/result" ;;
  1) exit 1 ;;
  *) exit 2 ;;
esac
