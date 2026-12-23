# The jobs of the bootstrap (bootstrap/README.md):
#
# - the shared build bootstrap.build: sh bootstrap/run.sh for each target,
#   the host target last. The host build produces the many-pass compiler
#   and checker executables;
# - bootstrap.core.programs, .features and .text: the tests of core.native
#   (bootstrap/test/programs.py, features.py and text.py) on the host,
#   against the reference runner;
# - bootstrap.light: the tests of light-to-core.core
#   (bootstrap/test/light-test.sh, and the prover's comparison of
#   bootstrap/test/light-run.sh), which compare program data with ACL2's export;
# - bootstrap.end-to-end: bootstrap/test/light-bootstrap.sh, by which the
#   bootstrap's compiler must lead to build/compiler/compiler-2
#   byte for byte.
#
# bootstrap.build needs neither ACL2 nor the reference runner, so it
# depends on no other job. The host core.native is used by these jobs.
# The other four targets are built for use on their respective machines
# (bootstrap/README.md).

import subprocess

RUNNER = 'build/runner/boymoo-run'
TARGETS = ['x64', 'a64', 'rv64', 'wasm', 'macos']

# What canonicaliser/canonicalise.sh and forms/forms.sh read, compiled.
TOOLS = [
    'canonicaliser/canonicalise.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'forms/forms.sh', 'forms/forms.core',
    'compiler/frame.sh',
]

# The compiler source list is shared by certification and bootstrap.
def compiler_sources(root):
    books = subprocess.check_output(
        ['sh', 'compiler/build.sh', '--books'], cwd=root, text=True)
    return ['compiler/package.lsp'] + ['compiler/%s.lisp' % b for b in books.splitlines()]


# The sources of the prover's Light assembly and its Core dependency.
COMPONENT_SOURCES = [
    'checker/build.sh', 'checker/src/*.core', 'compiler/build.sh',
    'compiler/prover-entry.lisp', 'prover/**/*.lisp',
    'prover/**/*.lsp', 'prover/**/ORDER',
]

def jobs(ctx):
    Job = ctx.Job
    out = []
    machine = subprocess.check_output(
        ['sh', '-c', '. compiler/target.sh\nmachine_target'],
        cwd=ctx.root, text=True).strip()
    if machine not in ('x64', 'a64', 'macos'):
        raise ValueError('the bootstrap needs an arm64 macOS or x64/arm64 Linux host')
    targets = [target for target in TARGETS if target != machine] + [machine]

    # The host seed runs on every target's input. Its native output also
    # builds the compiler and checker.
    out.append(Job(
        'bootstrap.build',
        ['sh', '-c', '\n'.join([
            'for target in %s' % ' '.join(targets),
            'do',
            '  sh bootstrap/run.sh "$target" || exit 1',
            'done'])],
        'build',
        inputs=['bootstrap/run.sh', 'bootstrap/test/light-text.sh',
                'compiler/build.sh', 'compiler/target.sh',
                'checker/build.sh', 'checker/src/*.core',
                f'bootstrap/alpha.{machine}', 'bootstrap/beta-to-alpha.alpha',
                'bootstrap/gamma-to-native.beta', 'bootstrap/core.gamma',
                'bootstrap/startup-gamma.sh', 'bootstrap/startup-library.lisp',
                'spec/ground.txt', 'bootstrap/light-to-core.core']
        + compiler_sources(ctx.root),
        outputs=['build/bootstrap/gamma-to-native.alpha', 'build/bootstrap/startup.lisp',
                 f'build/bootstrap/checker.{machine}']
        + ['build/bootstrap/core.%s' % t for t in TARGETS]
        + ['build/bootstrap/core-to-native.%s' % k
           for k in ('light', 'core', machine)],
        # core.native's heap of 3 GiB, most of which the interpreted run of
        # the many-pass compiler fills, and its stack.
        cpu=1, mem=3600, est=500, timeout=1800))

    # The tests of core.native on the host.
    for name in ('programs', 'features', 'text'):
        inputs = ['bootstrap/test/%s.py' % name, 'bootstrap/startup-library.lisp']
        if name == 'programs':
            inputs += ['bootstrap/test/cases/', 'compiler/target.sh']
        out.append(Job(
            'bootstrap.core.%s' % name,
            ['python3', 'bootstrap/test/%s.py' % name,
             f'build/bootstrap/core.{machine}', RUNNER],
            'check',
            inputs=inputs,
            deps=['bootstrap.build', 'runner.build'],
            tools=['python3'],
            cpu=1, mem=600, est=15, timeout=900))

    # The tests of light-to-core.core: light-test.sh (the build of
    # light-to-core.core by the bootstrap's compiler, its cases, its library
    # and constants against ACL2's, and the many-pass compiler against its
    # export), then the prover against its export.
    # Its working files go into its scratch directory
    # (bootstrap/test/light-work.sh).
    out.append(Job(
        'bootstrap.light',
        ['sh', '-c', '\n'.join([
            'sh bootstrap/test/light-test.sh . || exit 1',
            'sh bootstrap/test/light-run.sh . prover'])],
        'check',
        inputs=sorted(set(
            ['bootstrap/light-to-core.core', 'bootstrap/join-books.sh', 'bootstrap/startup-library.lisp', 'bootstrap/test/',
             'compiler/target.sh', 'spec/ground.txt', 'checks/version.lsp',
             'checks/canon.lisp', 'checks/reader.py', 'checks/admission.py']
            + TOOLS + COMPONENT_SOURCES + compiler_sources(ctx.root))),
        deps=['bootstrap.build', 'tools.compiled', 'export.library',
              'compiler.build', 'compiler.bootstrap',
              'prover.build', 'prover.compiled'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1500, est=60, timeout=1200))

    # The end-to-end check: the bootstrap's compiler, given its own program
    # text, writes compiler-1, which writes compiler-2, byte for byte the
    # compiler that compiler.bootstrap made from ACL2's export. The
    # bootstrapped checker must also accept the specification example.
    out.append(Job(
        'bootstrap.end-to-end',
        ['sh', 'bootstrap/test/light-bootstrap.sh',
         'build/compiler/compiler-2'],
        'check',
        inputs=['bootstrap/test/light-bootstrap.sh', 'bootstrap/test/light-work.sh',
                'compiler/target.sh', 'compiler/frame.sh', 'checker/verdict.sh', 'spec/ground.txt',
                'spec/example/statements.txt', 'spec/example/proofs.txt'],
        deps=['bootstrap.build', 'compiler.bootstrap'],
        cpu=1, mem=600, est=15, timeout=600))

    return out
