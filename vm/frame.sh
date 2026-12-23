# sh vm/frame.sh MODULE [INPUT]
# The final instruction line ends in LF. Every subsequent byte is input.
set -eu
case "$#" in
  1) cat "$1" - ;;
  2) cat "$1" "$2" ;;
  *) echo "usage: sh vm/frame.sh MODULE [INPUT]" >&2; exit 2 ;;
esac
