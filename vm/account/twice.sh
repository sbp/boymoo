# Run from the repository root after building both machines.
set -eu
d=build/vm/account/twice
mkdir -p "$d"
python3 -B -c 'import sys; sys.stdout.buffer.write((bytes(range(256))*32768)[:-24])' > "$d/input"
for machine in fast reference
do
  case "$machine" in
    fast) driver=vm/execute.sh ;;
    reference) driver=vm/reference/run.sh ;;
  esac
  sh "$driver" vm/account/twice.vm < "$d/input" > "$d/$machine.out" 2> "$d/$machine.report"
  cmp "$d/input" "$d/$machine.out"
  cat "$d/$machine.report"
  printf '%s instructions 4 peak-bytes 16777248\n' "$machine" > "$d/expected"
  cmp "$d/expected" "$d/$machine.report"
done
