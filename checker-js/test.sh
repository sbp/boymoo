set -eu
if [ "$#" -gt 1 ]; then
    printf '%s\n' 'Usage: sh checker-js/test.sh [ENGINE]' >&2
    exit 2
fi
export BOYMOO_ENGINE=${1:-${BOYMOO_ENGINE-}}
export BOYMOO_SCRATCH=${BOYMOO_SCRATCH:-build/checker-js/test}
exec sh checker/test-cases.sh --javascript-only
