# The directory of the working files of the tests of light-to-core.core,
# which every script of this directory that writes them sources from the
# root of the repository: build/light-to-core/, or, when BOYMOO_SUITE and
# BOYMOO_SCRATCH are set, light-to-core/ under BOYMOO_SCRATCH, so that a job
# of the suite writes only its own scratch directory. WORK is that
# directory as an absolute path, made if it is missing.

if [ -n "${BOYMOO_SUITE-}" ] && [ -n "${BOYMOO_SCRATCH-}" ]
then
  work=${BOYMOO_SCRATCH%/}/light-to-core
else
  work=$(pwd)/build/light-to-core
fi
mkdir -p "$work"
