# The jobs of the checker, the compiled checker and the JavaScript checker:
# the shared builds checker.build and checker.compiled, and every
# comparison that checker/test.sh, checker-js/test.sh, checks/agree.sh and
# compiler/test-checker.sh make, each made once:
#
#   - checker.cases.N: on spec/example and every case of checker/cases/ and
#     checker-js/cases/, the checker on the reference runner, the compiled
#     checker and checker-js each give the case's verdict.txt
#     (checker/test-cases.sh);
#   - checker.cases.acl2.N: ACL2, computing the checker's functions, gives
#     the same verdicts (checker/test-cases.sh -a);
#   - checker.self: checker/closed.py, and the checker's provisional
#     verdict on its own statements, on the runner and in ACL2
#     (checker/test-self.sh);
#   - checker.books.N: on each book of export/books.txt, checker/skips.py,
#     checker-js/skips.js and the forms tool write skips with the same
#     canonical text, and checker-js and the compiled checker give the
#     same verdict (checker/test-books.sh);
#   - checker.books.runner.N: on each book of checker/runner-books.txt, a
#     fixed set of large and varied books, the checker on the reference
#     runner, checker-js and the compiled checker give the same verdict
#     (checker/test-books.sh -r);
#   - checker-js.stress and checker-js.oracle: the other two tests of
#     checker-js/README.md.

import os
import re

# The slices of the cases (851 inputs, about 0.35 s of processor time
# each), of the books (460, about 2 s each) and of the books of
# checker/runner-books.txt on the reference runner (28, about 4 s each),
# so that each slice takes well under a minute.
CASE_SLICES = 10
BOOK_SLICES = 80
RUNNER_BOOK_SLICES = 6

CHECKER_BOOKS = ['base', 'read', 'terms', 'rules', 'admit', 'check']

# What export/book.sh reads besides the certificates of export.certify.
EXPORTER = [
    'export/book.sh', 'export/certify.sh', 'export/ground-fns.sh',
    'export/ground.lsp', 'export/export.lsp', 'export/readback.lsp',
    'checks/acl2-read.lsp', 'checks/version.lsp',
]

# What canonicaliser/canonicalise.sh and forms/forms.sh read, besides the
# executables of tools.compiled.
CANONICALISE = [
    'canonicaliser/canonicalise.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'compiler/frame.sh',
]
FORMS = [
    'forms/forms.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'forms/forms.core',
    'compiler/frame.sh',
]

# The JavaScript checker under node, through its adapter.
CHECKER_JS = [
    'checker-js/check.sh', 'checker-js/check-node.js', 'checker-js/check.js',
]

# The checker on the reference runner, and in ACL2.
REFERENCE = ['checker/quote.sh', 'spec/ground.txt']
IN_ACL2 = ['checker/acl2-check.sh', 'checker/acl2-run.lsp',
           'checker/build.sh', 'spec/ground.txt']


def export_files(name):
    return ['build/export/books/%s.%s' % (name, kind)
            for kind in ('statements', 'program', 'aids', 'notes',
                         'readback', 'log')]


def book_names(root, path='export/books.txt'):
    """The names of a list of books, export/books.txt by default, as the
    scripts read them: text after # is a comment, and blank lines are
    passed over."""
    names = []
    with open(os.path.join(root, path)) as f:
        for line in f:
            name = re.sub(r'#.*', '', line).strip()
            if name:
                names.append(name)
    return names


def case_directories(ctx):
    """spec/example and every directory of checker/cases/ and
    checker-js/cases/ that holds a verdict.txt."""
    found = set()
    for root in ('checker/cases', 'checker-js/cases'):
        for path in ctx.git_files(root):
            parts = path.split('/')
            if len(parts) == 4 and parts[3] == 'verdict.txt':
                found.add('/'.join(parts[:3]))
    return ['spec/example'] + sorted(found)


def interleave(items, n):
    """Splits items into n slices, the k-th item into slice k mod n, so
    that items next to each other in the list, which are often alike in
    size, go to different slices."""
    return [items[i::n] for i in range(n)]


def jobs(ctx):
    Job = ctx.Job
    out = []

    # The checker: its six books certified and exported, and its startup
    # library. Only this job builds it under
    # the suite (checker/build.sh).
    out.append(Job(
        'checker.build',
        ['sh', 'checker/build.sh'],
        'build',
        inputs=sorted(set(
            ['checker/build.sh', 'checker/library.sh', 'checker/package.lsp',
             'compiler/readback.sh', 'spec/ground.txt']
            + ['checker/%s.lisp' % b for b in CHECKER_BOOKS]
            + EXPORTER + CANONICALISE + FORMS)),
        deps=['export.certify', 'export.library', 'tools.compiled'],
        # Each book's copy, certificate, compiled file and port file: a job
        # that includes the checker's books reads all four.
        outputs=['build/checker/acl2/package.lsp']
        + ['build/checker/acl2/%s.%s' % (b, kind)
           for b in CHECKER_BOOKS for kind in ('lisp', 'cert', 'fasl', 'port')]
        + ['build/checker/checker.statements',
           'build/checker/checker.program',
           'build/checker/library.statements']
        + export_files('build/checker/acl2/check'),
        tools=['acl2'],
        env={'BOYMOO_CHECKER_BUILD': '1'},
        cpu=1, mem=1500, est=10, timeout=900))

    # The compiled checker (compiler/build-checker.sh): its entry book
    # certified beside the checker's books and exported, and compiled by
    # compiler-2. Fresh ACL2 admits the actual compiler input.
    out.append(Job(
        'checker.compiled',
        ['sh', '-c', 'sh compiler/build-checker.sh && '
         'python3 -B checks/admission.py --timeout 900 "${BOYMOO_SCRATCH%/}/checker.input"'],
        'build',
        inputs=sorted(set(
            ['compiler/build-checker.sh', 'compiler/checker-entry.lisp',
             'compiler/readback.sh', 'compiler/target.sh', 'checker/build.sh',
             'checker/library.sh', 'checks/admission.py', 'checks/reader.py',
             'checks/version.lsp', 'spec/ground.txt']
            + EXPORTER + CANONICALISE + FORMS)),
        deps=['checker.build', 'compiler.bootstrap', 'export.certify',
              'export.library', 'tools.compiled'],
        outputs=['build/compiler/checker',
                 'build/checker/acl2/checker-entry.lisp',
                 'build/checker/acl2/checker-entry.cert']
        + export_files('build/checker/acl2/checker-entry'),
        shared=['build/compiler/checker', 'build/checker/acl2/checker-entry.lisp',
                'build/checker/acl2/checker-entry.cert'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1500, est=20, timeout=1800))

    out.append(Job(
        'checks.admission.books.checker',
        ['sh', 'checks/run.sh', 'admission-books', 'checker'],
        'check',
        inputs=['checks/run.sh', 'checks/admission.py', 'bootstrap/test/light-text.sh',
                'checks/version.lsp', 'checker/*.lisp', 'compiler/checker-entry.lisp']
        + ['build/checker/acl2/%s.%s' % (book, kind)
           for book in (*CHECKER_BOOKS, 'checker-entry') for kind in ('lisp', 'cert')],
        deps=['checker.build', 'checker.compiled'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1500, est=6, timeout=900))

    # The cases on the three checkers, in slices.
    cases = case_directories(ctx)
    for i, part in enumerate(interleave(cases, CASE_SLICES), 1):
        out.append(Job(
            'checker.cases.%d' % i,
            ['sh', 'checker/test-cases.sh'] + part,
            'check',
            inputs=sorted(set(['checker/test-cases.sh', 'compiler/frame.sh']
                              + REFERENCE + CHECKER_JS)) + part,
            deps=['runner.build', 'checker.build', 'checker.compiled'],
            tools=['node'],
            cpu=1, mem=800, est=25, timeout=900))

    # The same cases inside ACL2, one process for each set of cases.
    acl2_sets = [[d for d in cases if not d.startswith('checker-js/')],
                 [d for d in cases if d.startswith('checker-js/')]]
    for i, part in enumerate(acl2_sets, 1):
        out.append(Job(
            'checker.cases.acl2.%d' % i,
            ['sh', 'checker/test-cases.sh', '-a'] + part,
            'check',
            inputs=sorted(set(['checker/test-cases.sh'] + IN_ACL2)) + part,
            deps=['checker.build'],
            tools=['acl2'],
            cpu=1, mem=2600, est=18, timeout=900))

    # The rest of checker/test.sh.
    out.append(Job(
        'checker.self',
        ['sh', 'checker/test-self.sh'],
        'check',
        inputs=sorted(set(['checker/test-self.sh', 'checker/closed.py',
                           'checker/skips.py', 'checks/reader.py']
                          + REFERENCE + IN_ACL2)),
        deps=['runner.build', 'checker.build'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1200, est=5, timeout=600))

    # The books on checker-js and the compiled checker, with the three
    # tools that write skips, in slices.
    books = book_names(ctx.root)
    for i, part in enumerate(interleave(books, BOOK_SLICES), 1):
        out.append(Job(
            'checker.books.%d' % i,
            ['sh', 'checker/test-books.sh'] + part,
            'check',
            inputs=sorted(set(
                ['checker/test-books.sh', 'compiler/frame.sh',
                 'checker/skips.py', 'checks/reader.py',
                 'checker-js/skips.js', 'spec/ground.txt']
                + CHECKER_JS + CANONICALISE + FORMS)),
            deps=['checker.compiled', 'export.library', 'export.books',
                  'tools.compiled'],
            tools=['node', 'python3'],
            cpu=1, mem=500, est=15, timeout=1200))

    # The books of checker/runner-books.txt on the reference runner too, in
    # slices.
    runner_books = book_names(ctx.root, 'checker/runner-books.txt')
    unknown = sorted(set(runner_books) - set(books))
    if unknown:
        raise ValueError('checker/runner-books.txt names books that '
                         'export/books.txt does not: %s' % ', '.join(unknown))
    for i, part in enumerate(interleave(runner_books, RUNNER_BOOK_SLICES), 1):
        out.append(Job(
            'checker.books.runner.%d' % i,
            ['sh', 'checker/test-books.sh', '-r'] + part,
            'check',
            inputs=sorted(set(
                ['checker/test-books.sh', 'checker/runner-books.txt',
                 'compiler/frame.sh', 'checker/skips.py', 'checks/reader.py']
                + REFERENCE + CHECKER_JS)),
            deps=['runner.build', 'checker.build', 'checker.compiled',
                  'export.library', 'export.books'],
            tools=['node', 'python3'],
            cpu=1, mem=700, est=35, timeout=1200))

    # The other tests of checker-js/README.md.
    out.append(Job(
        'checker-js.stress',
        ['node', 'checker-js/stress.js', 'node'],
        'check',
        inputs=sorted(set(['checker-js/stress.js', 'checker-js/check-page.js',
                           'spec/ground.txt', 'spec/example/statements.txt',
                           'spec/example/proofs.txt'] + CHECKER_JS)),
        tools=['node'],
        cpu=1, mem=400, est=3, timeout=600))
    out.append(Job(
        'checker-js.oracle',
        ['python3', 'checker-js/oracle.py', 'node'],
        'check',
        inputs=sorted(set(['checker-js/oracle.py', 'spec/ground.txt',
                           'checks/reader.py', 'checks/expected/facts.txt'] + CHECKER_JS)),
        tools=['node', 'python3'],
        cpu=1, mem=400, est=65, timeout=900))

    return out
