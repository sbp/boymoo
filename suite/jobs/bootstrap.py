# The jobs of the bootstrap (bootstrap/README.md):
#
# - the shared build bootstrap.build: sh bootstrap/run.sh for each target,
#   macOS last, which alone makes the last two runs, from the ACL2 Light
#   source of the many-pass compiler to the executable core-to-native.macos;
# - bootstrap.core.programs, .features and .text: the tests of core.native
#   (bootstrap/test/programs.py, features.py and text.py) on core.macos,
#   against the reference runner;
# - bootstrap.light: the tests of light-to-core.core
#   (bootstrap/test/light-test.sh, and the prover's comparison of
#   bootstrap/test/light-run.sh), which compare program data with ACL2's export;
# - bootstrap.end-to-end: bootstrap/test/light-bootstrap.sh, by which the
#   bootstrap's core-to-native.macos must lead to build/compiler/compiler-2
#   byte for byte.
#
# bootstrap.build needs neither ACL2 nor the reference runner, so it
# depends on no other job.  Only the macOS core.native is run by these
# jobs; the other four targets are built, and run only by hand
# (bootstrap/README.md).

import os
import re

RUNNER = 'build/runner/boymoo-run'
TARGETS = ['x64', 'a64', 'rv64', 'wasm', 'macos']

# What canonicaliser/canonicalise.sh and forms/forms.sh read, compiled.
TOOLS = [
    'canonicaliser/canonicalise.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'forms/forms.sh', 'forms/forms.core',
    'compiler/frame.sh',
]

# The sources of the three components, which bootstrap/test/light-text.sh
# reads to make their texts in ACL2 Light.
COMPONENT_SOURCES = [
    'checker/package.lsp', 'checker/*.lisp', 'compiler/package.lsp',
    'compiler/*.lisp', 'compiler/proofs/*.lisp', 'prover/**/*.lisp',
    'prover/**/*.lsp', 'prover/**/ORDER',
]


def compiler_sources(root):
    """The files of compiler/ that bootstrap/run.sh joins into
    core-to-native.light: the words after "for book in" in it."""
    with open(os.path.join(root, 'bootstrap', 'run.sh')) as f:
        text = f.read()
    found = re.search(r'\nfor book in ((?:[^\n]*\\\n)*[^\n]*)\n', text)
    if not found:
        raise ValueError('bootstrap/run.sh: no "for book in" list of books')
    books = found.group(1).replace('\\\n', ' ').split()
    return ['compiler/%s' % b for b in books]


def jobs(ctx):
    Job = ctx.Job
    out = []

    # The bootstrap.  Each run of run.sh writes gamma-to-native.alpha again,
    # the same bytes, and the run for macOS also makes the last two runs.
    out.append(Job(
        'bootstrap.build',
        ['sh', '-c', '\n'.join([
            'for target in %s' % ' '.join(TARGETS),
            'do',
            '  sh bootstrap/run.sh "$target" || exit 1',
            'done'])],
        'build',
        inputs=['bootstrap/run.sh', 'compiler/target.sh',
                'bootstrap/alpha.macos', 'bootstrap/beta-to-alpha.alpha',
                'bootstrap/gamma-to-native.beta', 'bootstrap/core.gamma',
                'bootstrap/startup-gamma.sh', 'bootstrap/startup-library.lisp',
                'spec/ground.txt', 'bootstrap/light-to-core.core']
        + compiler_sources(ctx.root),
        outputs=['build/bootstrap/gamma-to-native.alpha', 'build/bootstrap/startup.lisp']
        + ['build/bootstrap/core.%s' % t for t in TARGETS]
        + ['build/bootstrap/core-to-native.%s' % k
           for k in ('light', 'core', 'macos')],
        # core.native's heap of 3 GiB, most of which the interpreted run of
        # the many-pass compiler fills, and its stack.
        cpu=1, mem=3600, est=500, timeout=1800))

    # The tests of core.native, on the macOS one.
    for name in ('programs', 'features', 'text'):
        inputs = ['bootstrap/test/%s.py' % name, 'bootstrap/startup-library.lisp']
        if name == 'programs':
            inputs += ['bootstrap/test/cases/', 'compiler/target.sh']
        out.append(Job(
            'bootstrap.core.%s' % name,
            ['python3', 'bootstrap/test/%s.py' % name,
             'build/bootstrap/core.macos', RUNNER],
            'check',
            inputs=inputs,
            deps=['bootstrap.build', 'runner.build'],
            tools=['python3'],
            cpu=1, mem=600, est=15, timeout=900))

    # The tests of light-to-core.core: light-test.sh (the build of
    # light-to-core.core by the bootstrap's compiler, its cases, its library
    # and constants against ACL2's, and the checker and the many-pass
    # compiler against their exports), then the prover against its export.
    # Its working files go into its scratch directory
    # (bootstrap/test/light-work.sh).
    out.append(Job(
        'bootstrap.light',
        ['sh', '-c', '\n'.join([
            'sh bootstrap/test/light-test.sh . || exit 1',
            'sh bootstrap/test/light-run.sh . prover'])],
        'check',
        inputs=sorted(set(
            ['bootstrap/light-to-core.core', 'bootstrap/startup-library.lisp', 'bootstrap/test/',
             'compiler/target.sh', 'spec/ground.txt', 'checks/version.lsp',
             'checks/canon.lisp', 'checks/reader.py', 'checks/admission.py']
            + TOOLS + COMPONENT_SOURCES)),
        deps=['bootstrap.build', 'tools.compiled', 'export.library',
              'checker.build', 'compiler.build', 'compiler.bootstrap',
              'prover.build', 'prover.compiled'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1500, est=60, timeout=1200))

    # The end-to-end check: the bootstrap's compiler, given its own program
    # text, writes compiler-1, which writes compiler-2, byte for byte the
    # compiler that compiler.bootstrap made from ACL2's export.
    out.append(Job(
        'bootstrap.end-to-end',
        ['sh', 'bootstrap/test/light-bootstrap.sh',
         'build/compiler/compiler-2'],
        'check',
        inputs=['bootstrap/test/light-bootstrap.sh', 'compiler/target.sh'],
        deps=['bootstrap.build', 'compiler.bootstrap'],
        cpu=1, mem=600, est=15, timeout=600))

    return out
