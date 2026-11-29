# The job that tests the suite's core: suite/selftest.py runs the suite on
# tiny jobs in repositories of its own under the job's scratch directory,
# and never runs a job of the repository.

from suite import Job


def jobs(ctx):
    return [
        Job('suite.selftest', ['python3', 'suite/selftest.py'], 'check',
            inputs=['suite/suite.py', 'suite/selftest.py'],
            tools=['python3'], cpu=2, mem=400, est=40, timeout=600),
    ]
