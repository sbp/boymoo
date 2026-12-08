"""Build and test the compiler of the structured proof language."""

import subprocess


def jobs(ctx):
    Job = ctx.Job
    sources = subprocess.check_output(
        ['sh', 'checker/build.sh', '--sources'], cwd=ctx.root, text=True).splitlines()
    return [
        Job(
            'structured.build', ['sh', 'structured/build.sh'], 'build',
            inputs=['structured/build.sh', 'structured/src', 'checker/build.sh',
                    'compiler/target.sh', 'bootstrap/light-to-core.core'] + sources,
            deps=['compiler.bootstrap'],
            outputs=['build/structured/bin'],
            cpu=1, mem=1800, est=5, timeout=900,
        ),
        Job(
            'structured.test', ['sh', 'structured/tests/run.sh'], 'check',
            inputs=['structured', 'compiler/check.sh', 'compiler/frame.sh',
                    'spec/ground.txt'],
            deps=['structured.build', 'checker.build'],
            cpu=1, mem=1200, est=10, timeout=600,
        ),
    ]
