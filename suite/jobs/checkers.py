"""Build and test the ACL2 Core checker and the independent JavaScript checker."""

from pathlib import Path
import subprocess


CASE_SLICES = 10
BOOK_SLICES = 80
RUNNER_BOOK_SLICES = 6

CHECKER_BUILD = ['checker/build.sh', 'compiler/build-checker.sh', 'compiler/target.sh']
CHECKER_JS = ['checker-js/check.sh', 'checker-js/check-node.js', 'checker-js/check.js']
REFERENCE = ['checker/reference.sh', 'checker/build.sh', 'compiler/target.sh']
CHECK_INPUTS = ['checker/verdict.sh', 'compiler/frame.sh', 'spec/ground.txt']
FORMS = ['forms/forms.sh', 'forms/forms.core', 'forms/entry.core',
         'canonicaliser/package.core', 'canonicaliser/canonicaliser.core']


def book_names(root, name):
    with (root / name).open() as manifest:
        names = (line.partition('#')[0].strip() for line in manifest)
        return [book for book in names if book]


def case_directories(root):
    cases = ['spec/example']
    for name in ('checker', 'checker-js'):
        cases.extend(str(path.parent.relative_to(root))
                     for path in sorted((root / name / 'cases').glob('*/verdict.txt'))
                     if path.is_file())
    return cases


def jobs(ctx):
    Job = ctx.Job
    root = Path(ctx.root)
    sources = subprocess.check_output(
        ['sh', 'checker/build.sh', '--sources'], cwd=root, text=True).splitlines()
    out = [Job(
        'checker.build', ['sh', 'compiler/build-checker.sh'], 'build',
        inputs=CHECKER_BUILD + sources, deps=['compiler.bootstrap'],
        outputs=['build/compiler/checker'],
        cpu=1, mem=1800, est=3, timeout=120,
    )]

    cases = case_directories(root)
    for i in range(min(CASE_SLICES, len(cases))):
        part = cases[i::CASE_SLICES]
        out.append(Job(
            'checker.cases.%d' % (i + 1),
            ['sh', 'checker/test-cases.sh'] + part, 'check',
            inputs=['checker/test-cases.sh'] + CHECK_INPUTS + REFERENCE + sources
            + CHECKER_JS + part,
            deps=['runner.build', 'checker.build'],
            tools=['node'], cpu=1, mem=1300, est=30, timeout=900,
        ))

    out.append(Job(
        'checker.self', ['sh', 'checker/test-self.sh'], 'check',
        inputs=['checker/test-self.sh', 'checker/closed.py', 'checker/skips.py',
                'checks/reader.py'] + CHECK_INPUTS + REFERENCE + sources + CHECKER_JS + FORMS,
        deps=['runner.build', 'checker.build', 'export.library', 'tools.compiled'],
        tools=['node', 'python3'], cpu=1, mem=1300, est=10, timeout=600,
    ))

    book_manifest = 'export/books.txt'
    runner_manifest = 'checker/runner-books.txt'
    books = book_names(root, book_manifest)
    runner_books = book_names(root, runner_manifest)
    unknown = sorted(set(runner_books) - set(books))
    if unknown:
        raise ValueError('%s names books absent from %s: %s'
                         % (runner_manifest, book_manifest, ', '.join(unknown)))

    book_inputs = ['checker/test-books.sh', book_manifest, 'checker/skips.py',
                   'checker-js/skips.js', 'checks/reader.py'] + CHECK_INPUTS + CHECKER_JS + FORMS
    book_deps = ['checker.build', 'export.library', 'export.books', 'tools.compiled']
    for i in range(min(BOOK_SLICES, len(books))):
        out.append(Job(
            'checker.books.%d' % (i + 1),
            ['sh', 'checker/test-books.sh'] + books[i::BOOK_SLICES], 'check',
            inputs=book_inputs, deps=book_deps,
            tools=['node', 'python3'], cpu=1, mem=1200, est=15, timeout=1200,
        ))
    for i in range(min(RUNNER_BOOK_SLICES, len(runner_books))):
        out.append(Job(
            'checker.books.runner.%d' % (i + 1),
            ['sh', 'checker/test-books.sh', '-r'] + runner_books[i::RUNNER_BOOK_SLICES],
            'check',
            inputs=book_inputs + [runner_manifest] + REFERENCE + sources,
            deps=book_deps + ['runner.build'],
            tools=['node', 'python3'], cpu=1, mem=2000, est=35, timeout=1200,
        ))

    out.append(Job(
        'checker.admission',
        ['python3', '-B', 'checks/admission.py', '--scope', 'checker'], 'check',
        inputs=CHECKER_BUILD + sources + ['checks/admission.py', 'checks/version.lsp'],
        deps=[job.name for job in out],
        tools=['acl2', 'python3'], cpu=1, mem=1500, est=20, timeout=900,
    ))
    return out
