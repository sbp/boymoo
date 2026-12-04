# The jobs of the exporter and of the checks of checks/: the shared builds
# export.library and export.books, which export ACL2's library and the 460
# books of export/books.txt (export/run.sh without -m), the check
# export.measure, which reads every exported file with checks/reader.py
# and measures it (export/run.sh -m), and the data and admission checks
# of checks/run.sh.
#
# Each check runs checks/run.sh with one step; under BOYMOO_SCRATCH it
# writes only there, and certifies its own copies of the small books of
# checks/ there, so that it never meets export.books, which certifies
# build/hidden, build/outer and build/choice to export them.

# Cores and memory of the exports: ACL2 holds about 660 MB, and an export
# a little more.
EXPORT_JOBS = 6
MEASURE_JOBS = 6

# The shares of the reader agreement and ACL2 admission checks.
TEXTS_SHARES = 4
ADMISSION_SHARES = 4
EXPORT_ADMISSION_SHARES = 5

# What export/book.sh reads besides the certificates of export.certify;
# under BOYMOO_SUITE it does not run export/certify.sh.
EXPORTER = [
    'export/book.sh', 'export/ground-fns.sh', 'export/ground.lsp',
    'export/export.lsp', 'export/readback.lsp', 'checks/acl2-read.lsp',
    'checks/version.lsp', 'spec/ground.txt',
]

# What canonicaliser/canonicalise.sh reads to run the compiled
# canonicaliser of tools.compiled.
CANONICALISE = ['canonicaliser/canonicalise.sh', 'compiler/frame.sh',
                'spec/ground.txt']

# The files that a run of checks/run.sh STEP reads for every step, and the
# ACL2 files of checks/ that the steps copy and load.
RUN = ['checks/run.sh']
CHECKS_ACL2 = ['checks/*.lsp', 'checks/*.lisp']

# The texts of the repository that checks/texts.sh reads.  A share takes
# texts by their place in the whole list, so each share reads them all.
TEXTS = [
    'checks/texts.sh', 'checks/reader.py',
    'spec/ground.txt', 'spec/example/statements.txt',
    'spec/example/proofs.txt', 'checks/expected/facts.txt',
    'checks/expected/edge.txt', 'compiler/bench/*.program',
    'compiler/test-symbols.txt', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'forms/forms.core',
    'forms/test/*.txt', 'canonicaliser/test/accept',
    'canonicaliser/test/reject', 'checker/cases', 'checker-js/cases',
    'bootstrap/light-to-core.core',
]

# Admission discovers source and fixture files under these directories.
ADMISSION = ['checks/admission.py', 'checks/version.lsp']
ADMISSION_TEXTS = [
    'bootstrap', 'canonicaliser', 'checker', 'checker-js', 'compiler',
    'forms', 'prover', 'spec',
]
ADMISSION_PRODUCTS = [
    'build/export/library.statements', 'build/export/library.program',
    'build/export/library.readback',
    'build/checker/checker.statements', 'build/checker/checker.program',
    'build/compiler/compiler.statements', 'build/compiler/compiler.program',
    'build/compiler/compiler.input', 'build/bootstrap/core-to-native.light',
    'build/bootstrap/core-to-native.core',
    'build/prover/driver/export/driver.statements',
    'build/prover/driver/export/driver.program',
    'build/compiler/prover-build/prover.input',
]


def books(root):
    """The books of export/books.txt, as export/run.sh takes them."""
    import os
    import re
    names = []
    with open(os.path.join(root, 'export', 'books.txt')) as f:
        for line in f:
            line = re.sub(r'#.*', '', line).rstrip()
            if line:
                names.append(line)
    return names


def jobs(ctx):
    Job = ctx.Job
    out = []

    # ACL2's library, and build/export/ground-fns.lsp, which only this job
    # writes under the suite.
    out.append(Job(
        'export.library', ['sh', 'export/run.sh', '-l'], 'build',
        inputs=EXPORTER + ['export/run.sh'],
        deps=['export.certify'],
        outputs=['build/export/library.%s' % kind
                 for kind in ('statements', 'program', 'notes', 'readback',
                              'log')]
        + ['build/export/ground-fns.lsp'],
        tools=['acl2'],
        env={'BOYMOO_EXPORT_LIBRARY': '1'},
        cpu=1, mem=2200, est=10, timeout=1800))

    # The books, EXPORT_JOBS runs of ACL2 at a time.  It fails if a book
    # is not exported.  Its outputs are the files of the books it names,
    # never the directory, into which other builds export their own books;
    # and the three books of this repository that it certifies to export
    # them, which review.termination includes.
    names = books(ctx.root)
    files = []
    for name in names:
        files += ['build/export/books/%s.%s' % (name, kind)
                  for kind in ('statements', 'program', 'aids', 'notes',
                               'readback', 'log')]
    local = []
    for book in ('hidden', 'outer', 'choice'):
        local += ['build/%s.%s' % (book, kind)
                  for kind in ('lisp', 'cert', 'port', 'log')]
    out.append(Job(
        'export.books',
        ['sh', 'export/run.sh', '-b', '-j', str(EXPORT_JOBS)], 'build',
        inputs=EXPORTER + ['export/run.sh', 'export/books.txt',
                           'export/choice.lisp', 'checks/hidden.lisp',
                           'checks/outer.lisp', 'checks/hidden.lsp',
                           'checks/outer.lsp'],
        deps=['export.certify', 'export.library'],
        outputs=files + ['build/export/books.list'] + local,
        # The logs of the three books it certifies differ from run to run
        # in the times they print, and no job reads them.
        shared=files + ['build/export/books.list']
        + [p for p in local if not p.endswith('.log')],
        tools=['acl2'],
        cpu=EXPORT_JOBS, mem=EXPORT_JOBS * 750, est=110, timeout=1800))

    # Every exported file read by checks/reader.py, the read-back of each
    # confirmed, and the summary of export/measure.py, in MEASURE_JOBS
    # processes.
    out.append(Job(
        'export.measure',
        ['sh', 'export/run.sh', '-m', '-j', str(MEASURE_JOBS)], 'check',
        inputs=['export/run.sh', 'export/measure.py', 'checks/reader.py',
                'spec/ground.txt', 'export/books.txt'],
        deps=['export.library', 'export.books'],
        tools=['python3'],
        cpu=MEASURE_JOBS, mem=2000, est=40))

    # ACL2's initial world, printed as startup source.
    out.append(Job(
        'checks.ground', ['sh', 'checks/run.sh', 'ground'], 'check',
        inputs=RUN + CHECKS_ACL2 + ['checks/reader.py', 'spec/ground.txt'],
        tools=['acl2', 'python3'], cpu=1, mem=1200, est=75))

    # What ACL2 writes and certifies, compared with the canonicaliser.
    for step, est in (('facts', 8), ('edge', 8)):
        out.append(Job(
            'checks.' + step, ['sh', 'checks/run.sh', step], 'check',
            inputs=RUN + CHECKS_ACL2 + CANONICALISE
            + ['checks/expected/facts.txt', 'checks/expected/edge.txt'],
            deps=['tools.compiled'],
            tools=['acl2'],
            cpu=1, mem=1200, est=est))

    # Steps 4 to 6: the counts of the documents.
    out.append(Job(
        'checks.counts', ['sh', 'checks/run.sh', 'counts'], 'check',
        inputs=RUN + ['checks/reader.py', 'spec/ground.txt',
                      'checks/expected/facts.txt', 'spec/logic.md'],
        tools=['python3'],
        cpu=1, mem=200, est=3))

    # Step 3: the canonicaliser and checks/reader.py on every text.
    for k in range(1, TEXTS_SHARES + 1):
        out.append(Job(
            'checks.texts.%d' % k,
            ['sh', 'checks/run.sh', 'texts', str(k), str(TEXTS_SHARES)],
            'check',
            inputs=RUN + TEXTS + CANONICALISE,
            deps=['tools.compiled'],
            tools=['python3'],
            cpu=1, mem=300, est=25))

    # Step 3a: fresh ACL2 sessions admit source texts and generated texts.
    for k in range(1, ADMISSION_SHARES + 1):
        out.append(Job(
            'checks.admission.texts.%d' % k,
            ['sh', 'checks/run.sh', 'admission-texts', str(k), str(ADMISSION_SHARES)],
            'check',
            inputs=RUN + ADMISSION + ADMISSION_TEXTS,
            tools=['acl2', 'python3'],
            cpu=1, mem=1500, est=120, timeout=1800))
    out.append(Job(
        'checks.admission.products', ['sh', 'checks/run.sh', 'admission-products'],
        'check', inputs=RUN + ADMISSION + ADMISSION_PRODUCTS + ['checks/reader.py', 'spec/ground.txt'],
        deps=['checks.ground', 'export.library', 'checker.build', 'compiler.bootstrap',
              'bootstrap.build', 'prover.compiled'],
        tools=['acl2', 'python3'],
        cpu=1, mem=3000, est=45, timeout=1800))

    # Load every ordinary book export as written.
    documents = [p for p in files if p.endswith(('.statements', '.program'))]
    for k in range(1, EXPORT_ADMISSION_SHARES + 1):
        out.append(Job(
            'checks.admission.exports.%d' % k,
            ['sh', 'checks/run.sh', 'admission-exports', str(k), str(EXPORT_ADMISSION_SHARES)],
            'check',
            inputs=RUN + ADMISSION + ['build/export/books.list'] + documents,
            deps=['export.books'], tools=['acl2', 'python3'],
            cpu=1, mem=3000, est=180, timeout=2400))

    return out
