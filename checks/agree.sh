# Compare the three checker execution paths on the fixtures and exported
# books. Run from the repository root with a native compiler, the forms tool
# and the exports available. A standalone run builds the default reference
# runner when RUNNER is unset.
set -eu

if [ "$#" -gt 1 ]; then
    printf '%s\n' 'Usage: sh checks/agree.sh [ENGINE]' >&2
    exit 2
fi
engine=${1:-${BOYMOO_ENGINE:-node}}
if ! executable=$(command -v "$engine"); then
    printf 'checks/agree.sh: no JavaScript engine %s\n' "$engine" >&2
    exit 2
fi
if [ -z "${RUNNER-}" ] && [ -z "${BOYMOO_SUITE-}" ]; then
    make -s -j 1 -f runner/Makefile
fi
export BOYMOO_ENGINE="$executable"
export BOYMOO_SCRATCH=${BOYMOO_SCRATCH:-build/agree}
exec sh compiler/test-checker.sh all
