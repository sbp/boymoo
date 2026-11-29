#!/bin/sh
# The commit suite: every test, check and proof of the repository, run in
# parallel within budgets of cores and memory, with every job skipped whose
# inputs, deps and tools are unchanged since it passed.  From the root of
# the repository:
#
#   sh test.sh [--all] [--jobs N] [--mem MB] [--list] [--only PATTERN]...
#              [--keep-going] [--verbose]
#
# It ends with "suite: all passed" and status 0, or "suite: failed" and a
# non-zero status.  suite/README.md says what it runs, how it decides what
# to skip, what each option does and how long it takes; suite/suite.py is
# the program.

PYTHONDONTWRITEBYTECODE=1
export PYTHONDONTWRITEBYTECODE

exec python3 suite/suite.py "$@"
