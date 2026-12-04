# The jobs of the proofs in ACL2: the five sets of proofs about the
# exporter that export/prove.sh runs one after another (round-trip,
# guards, structure, well-formed and faithful), the guard proofs of the
# checker (checker/proofs/guards.sh), the proofs about the compiler
# (compiler/proofs/certify.sh and certify-sets.sh) and the tests of the
# compiler's models (compiler/model/core-test.sh and a64-test.sh).
#
# Every set certifies its books from scratch in a directory of its own
# under build/suite/scratch/, as the scripts do under BOYMOO_SUITE, except
# the guards of the exporter: the job export.certify
# (suite/jobs/export-certify.py) certifies those books into
# build/export/acl2/, where export/book.sh includes them, with the command
# that export/proofs/guards.sh would run, and that set tests them there.
#
# The round-trip set is a build that certifies its books into its own
# scratch directory and runs its tests, all but two, and a check that runs
# those two, which read the exported library and one exported book, on the
# build's books, after the jobs that export them.
#
# The test session of the faithful set is split into two parts that run
# as jobs of their own, after one build job that certifies the set's books
# into its own scratch directory, which the parts read. Each part admits
# the same events in the same order as the whole session and evaluates
# only its own tests, so together the parts test the same hypotheses on
# the same worlds (export/proofs/faithful.sh says how).

import os
import re

ACL2 = ['acl2']

# What export/certify.sh reads to certify the printer and the core.
EXPORT_CERTIFY = ['export/certify.sh', 'checks/canon.lisp',
                  'export/core.lisp', 'checks/version.lsp']

# What export/ground-fns.sh reads to write the ground functions.
GROUND_FNS = ['export/ground-fns.sh', 'export/ground.lsp',
              'checks/acl2-read.lsp', 'checks/canon.lisp', 'spec/ground.txt']

# What export/book.sh reads besides the certificates of export.certify.
EXPORTER = ['export/book.sh', 'export/export.lsp', 'export/readback.lsp',
            'export/proofs/guards*.lisp'] + EXPORT_CERTIFY + GROUND_FNS

# What canonicaliser/canonicalise.sh, forms/forms.sh and checker/library.sh
# read.
TOOLS = ['canonicaliser/canonicalise.sh', 'canonicaliser/package.core',
         'canonicaliser/canonicaliser.core', 'forms/forms.sh',
         'forms/forms.core', 'compiler/frame.sh', 'checker/library.sh']


def scratch(name):
    return 'build/suite/scratch/%s/acl2' % name


def words(root, path, variable):
    """The words of the shell assignment VARIABLE='...' in the file path."""
    with open(os.path.join(root, path)) as f:
        text = f.read()
    found = re.search(r"\n%s='([^']*)'" % re.escape(variable), text)
    if not found:
        raise ValueError("%s: no assignment %s='...'" % (path, variable))
    return found.group(1).split()


def unique(paths):
    return sorted(set(paths))


def jobs(ctx):
    Job = ctx.Job
    out = []

    # export/proofs: the round trip, a build that certifies its books into
    # its own scratch directory and runs every test but the two that read
    # exported files, and a check that runs those two on its books after
    # the exports, so that the build does not wait for them.
    script = 'export/proofs/round-trip.sh'
    round_trip = 'proofs.export.round-trip'
    round_trip_dir = scratch(round_trip)
    out.append(Job(
        round_trip,
        ['sh', script, '--without-exports'],
        'build',
        inputs=EXPORT_CERTIFY + [
            script, 'export/proofs/round-trip*.lisp',
            'export/proofs/round-trip-tests.lsp',
            'export/proofs/round-trip-bare-tests.lsp', 'checker/package.lsp']
        + ['checker/%s.lisp' % b
           for b in ('base', 'read', 'terms', 'rules', 'admit', 'check')],
        outputs=[round_trip_dir],
        tools=ACL2,
        cpu=1, mem=2400, est=35, timeout=1800))
    out.append(Job(
        round_trip + '.exports',
        ['sh', script, '-d', round_trip_dir, '--exports'],
        'check',
        inputs=[script, 'export/proofs/round-trip-bare-tests.lsp',
                'checks/version.lsp', 'build/export/library.statements',
                'build/export/books/std/strings/pretty.statements'],
        deps=[round_trip, 'export.library', 'export.books'],
        tools=ACL2,
        cpu=1, mem=2400, est=5, timeout=900))

    # export/proofs: guards and structure, one job each.
    out.append(Job(
        'proofs.export.guards',
        ['sh', 'export/proofs/guards.sh'],
        'check',
        inputs=unique(EXPORT_CERTIFY + GROUND_FNS + [
            'export/proofs/guards.sh', 'export/proofs/guards*.lisp',
            'export/export.lsp']),
        deps=['export.certify'],
        tools=ACL2,
        cpu=1, mem=1500, est=80, timeout=2400))
    out.append(Job(
        'proofs.export.structure',
        ['sh', 'export/proofs/structure.sh'],
        'check',
        inputs=unique(EXPORT_CERTIFY + [
            'export/proofs/structure.sh', 'export/proofs/structure-*.lisp',
            'export/proofs/structure-*.lsp', 'export/export.lsp',
            'checks/acl2-read.lsp', 'spec/ground.txt']),
        tools=ACL2,
        cpu=1, mem=1500, est=45, timeout=1800))

    # export/proofs: well-formed in one job, since its session is one
    # long test and a short rest (103 seconds alone in all).
    out.append(Job(
        'proofs.export.well-formed',
        ['sh', 'export/proofs/well-formed.sh'],
        'check',
        inputs=unique(EXPORT_CERTIFY + GROUND_FNS + [
            'export/proofs/well-formed.sh', 'export/proofs/well-formed*.lisp',
            'export/export.lsp']),
        tools=ACL2,
        cpu=1, mem=1400, est=120, timeout=2400))

    # export/proofs: faithful, a build of its books and a job for each of
    # the two parts of its tests, of about 180 seconds alone each (359 for
    # the single session).
    script = 'export/proofs/faithful.sh'
    books_job = 'proofs.export.faithful.books'
    books_dir = scratch(books_job)
    out.append(Job(
        books_job,
        ['sh', script, '--books'],
        'build',
        inputs=EXPORT_CERTIFY + [script, 'export/proofs/faithful*.lisp'],
        outputs=[books_dir],
        tools=ACL2,
        cpu=1, mem=1500, est=30, timeout=1800))
    for part in words(ctx.root, script, 'parts'):
        out.append(Job(
            'proofs.export.faithful.%s' % part,
            ['sh', script, '-d', books_dir, '--part', part],
            'check',
            inputs=unique(GROUND_FNS + [
                script, 'export/proofs/faithful-*.lsp', 'export/choice.lisp',
                'checks/version.lsp']),
            deps=[books_job],
            tools=ACL2,
            cpu=1, mem=1000, est=180, timeout=2400))

    # The checker's guard proofs, on the checker that checker.build built.
    out.append(Job(
        'proofs.checker.guards',
        ['sh', 'checker/proofs/guards.sh', '--require-all'],
        'check',
        inputs=['checker/proofs', 'checker/package.lsp']
        + ['checker/%s.lisp' % b
           for b in ('base', 'read', 'terms', 'rules', 'admit', 'check')]
        + ['checker/closed.py', 'checks/reader.py', 'checker/acl2-run.lsp',
           'checker/cases/accept-library-proofs-common-lisp', 'checker/cases/accept-library-proofs-witness',
           'spec/ground.txt', 'checks/version.lsp'],
        deps=['checker.build'],
        tools=['acl2', 'python3'],
        cpu=1, mem=2000, est=25, timeout=1800))

    # The compiler's proofs: certify.sh, and certify-sets.sh with one job
    # for each set, each after its own copy of the foundations.
    model = ['compiler/model/package.lsp', 'compiler/model/core.lisp',
             'compiler/model/a64-state.lisp', 'compiler/model/a64-decode.lisp',
             'compiler/model/a64.lisp']
    compiler = ['compiler/%s.lisp' % b for b in
                words(ctx.root, 'compiler/proofs/certify.sh', 'compiler_books')]
    out.append(Job(
        'proofs.compiler.certify',
        ['sh', 'compiler/proofs/certify.sh'],
        'check',
        inputs=unique(compiler + model + [
            'compiler/proofs/certify.sh', 'compiler/build.sh',
            'compiler/package.lsp', 'compiler/proofs/*.lisp',
            'checks/version.lsp']),
        tools=ACL2,
        cpu=1, mem=1500, est=80, timeout=1800))
    foundations = ['compiler/%s.lisp' % b for b in
                   ('a64', 'read', 'index', 'data', 'sha256', 'macos',
                    'linux')]
    for name, est in (('assembly', 85), ('data', 88), ('linux', 13)):
        out.append(Job(
            'proofs.compiler.%s' % name,
            ['sh', 'compiler/proofs/certify-sets.sh', '--set', name],
            'check',
            inputs=unique(foundations + model + [
                'compiler/proofs/certify-sets.sh', 'compiler/package.lsp',
                'compiler/proofs/foundations', 'compiler/proofs/%s' % name,
                'checks/version.lsp']),
            tools=ACL2,
            cpu=1, mem=1500, est=est, timeout=1800))

    # The models of ACL2 Core and of the A64 machine, against the
    # reference runner and the processor.
    out.append(Job(
        'proofs.model.core',
        ['sh', 'compiler/model/core-test.sh'],
        'check',
        inputs=['compiler/model/core-test.sh', 'compiler/model/core.lisp',
                'compiler/model/package.lsp', 'compiler/model/core-test.lsp',
                'checks/version.lsp', 'checks/canon.lisp', 'checks/canon.lsp',
                'spec/ground.txt', 'compiler/decode.sh'],
        deps=['runner.build'],
        tools=ACL2,
        cpu=1, mem=900, est=3, timeout=600))
    out.append(Job(
        'proofs.model.a64',
        ['sh', 'compiler/model/a64-test.sh'],
        'check',
        inputs=unique(EXPORTER + TOOLS + [
            'compiler/model/a64-test.sh', 'compiler/model/package.lsp',
            'compiler/model/a64-state.lisp', 'compiler/model/a64-decode.lisp',
            'compiler/model/a64.lisp', 'compiler/model/a64-test.lsp',
            'compiler/model/a64-test-compare.lsp',
            'compiler/model/a64-test-image.lisp', 'compiler/package.lsp',
            'compiler/a64.lisp', 'compiler/sha256.lisp', 'compiler/macos.lisp',
            'compiler/readback.sh', 'compiler/decode.sh', 'spec/ground.txt']),
        deps=['runner.build', 'export.certify', 'export.library',
              'tools.compiled'],
        tools=ACL2,
        cpu=1, mem=1100, est=10, timeout=900))
    return out
