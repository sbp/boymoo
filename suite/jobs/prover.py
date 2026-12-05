# The jobs of the prover and of the reviews:
#
# - the shared builds prover.build (sh prover/build-all.sh), prover.compiled
#   (sh compiler/build-prover.sh) and termination.measures
#   (sh review/termination/one.sh :library, the measures that ACL2 stores
#   for the library, which the driver's table reads);
# - the twelve tables of sh prover/test-all.sh, one job each;
# - sh review/termination/run.sh, as one job for the ground theory, the
#   library and the book of cases (--library) and one job for each slice of
#   the books of export/books.txt (--books);
# - sh review/self/run.sh, and sh review/steps/run.sh, which replays the
#   statement and certificate fields that review.self writes.

import os
import re

SETS = ['t2', 't3', 't4', 'b1', 'b2', 'h1', 'h2', 'h3', 'h4', 'l1']
# The sets whose certificates and exports are under build/prover/SET/; b2
# and h3 certify under build/prover/acl2/ and export, as T1 does, under
# build/export/books/build/prover/.
OWN_DIRECTORY = ['t2', 't3', 't4', 'b1', 'h1', 'h2', 'h4', 'l1']
TERMINATION_SLICES = 8

# Scheduling estimates in seconds for each table. Each H2 row has
# its own job, using the driver's --row selection.
ROW_SECONDS = {'h2': [1, 15, 65]}
TABLE_SECONDS = {'driver': 19, 't1': 58, 't2': 39, 't3': 18, 't4': 44,
                 'b1': 24, 'b2': 39, 'h1': 21, 'h2': 78, 'h3': 15,
                 'h4': 34, 'l1': 12}

# What export/book.sh reads besides the certificates of export.certify and
# build/export/ground-fns.lsp of export.library.
EXPORTER = [
    'export/book.sh', 'export/certify.sh', 'export/ground-fns.sh',
    'export/ground.lsp', 'export/export.lsp', 'export/readback.lsp',
    'export/lock.sh', 'checks/acl2-read.lsp', 'checks/version.lsp',
]
CHECKER_SOURCES = ['checker/build.sh', 'checker/src/*.core']
CHECKER_RUN = CHECKER_SOURCES + ['checker/reference.sh', 'checker-js/check.sh',
                               'checker-js/check-node.js', 'checker-js/check.js',
                               'compiler/frame.sh', 'spec/ground.txt']
# The files of the prover that its builds read: the books, the packages
# and the ACL2 input files, the scripts and the orders.  Its documents and
# tables are not read.
PROVER_SOURCES = ['prover/**/*.lisp', 'prover/**/*.lsp', 'prover/**/*.sh',
                  'prover/**/ORDER']


def read_lines(root, path):
    with open(os.path.join(root, path)) as f:
        return f.read().splitlines()


def books_of(root):
    """The books that sh review/termination/run.sh compares with no
    arguments: the names of export/books.txt, without comments, trailing
    blanks or empty lines."""
    names = []
    for line in read_lines(root, 'export/books.txt'):
        line = re.sub(r'#.*', '', line).rstrip()
        if line:
            names.append(line)
    return names


def table_inputs(root, path):
    """The inputs of a table of the prover's tests: its first column."""
    return [line.split('\t')[0] for line in read_lines(root, path)[1:]
            if line.strip()]


def driver_arguments(root, script):
    """The arguments that SCRIPT, a test.sh of a set, gives
    prover/driver/test.sh, the last being the table."""
    for line in read_lines(root, script):
        words = line.split()
        if words[:3] == ['exec', 'sh', 'prover/driver/test.sh']:
            return words[3:]
    raise ValueError('%s: no "exec sh prover/driver/test.sh" line' % script)


def table_job(Job, name, run, inputs, rows, est):
    """A job of the prover's tests over the inputs ROWS of a table."""
    inputs = list(inputs)
    deps = ['prover.compiled', 'checker.build', 'runner.build']
    tools = ['node']
    if 'spec/example' in rows:
        inputs.append('spec/example/statements.txt')
    if any(r.startswith('library form ') for r in rows):
        inputs.append('checks/reader.py')
        deps.append('termination.measures')
        tools.append('python3')
    if any(r != 'spec/example' for r in rows):
        deps.append('export.library')
    if any(r != 'spec/example' and not r.startswith('library form ')
           for r in rows):
        deps.append('export.books')
    return Job(name, run, 'check', inputs=inputs, deps=deps, tools=tools,
               cpu=1, mem=1300, est=est, timeout=900)


def jobs(ctx):
    Job = ctx.Job
    root = ctx.root
    out = []

    # Certify and export each tactic set in one ACL2 process at a time.
    driver_books = [b for b in read_lines(root, 'prover/driver/ORDER') if b]
    outputs = (['build/prover/acl2',
                'build/export/books/build/prover',
                'build/prover/driver/export',
                'build/prover/driver/acl2/checker']
               + ['build/prover/%s/%s' % (s, d)
                  for s in OWN_DIRECTORY for d in ('acl2', 'export')]
               + ['build/prover/driver/acl2/%s.%s' % (b, k)
                  for b in driver_books
                  for k in ('lisp', 'cert', 'fasl', 'port', 'out')]
               # The reports of how far each part was certified and
               # exported, which prover/acl2-run.sh reads.
               + ['build/prover/%s' % f for f in ('certified', 'exported')]
               + ['build/prover/%s/%s' % (s, f)
                  for s in ('t2', 't3', 't4', 'b1', 'b2', 'h1', 'h2', 'h3',
                            'h4', 'l1')
                  for f in ('certified', 'exported')])
    out.append(Job(
        'prover.build', ['sh', 'prover/build-all.sh'], 'build',
        inputs=PROVER_SOURCES + CHECKER_SOURCES + EXPORTER,
        deps=['export.certify', 'export.library'],
        # The scripts compare each book with its copy and recertify it and
        # every book after it; any other change, the exporter's included,
        # builds from nothing.
        incremental=['prover/**/*.lisp', 'checker/src/*.core'],
        outputs=outputs, tools=['acl2'],
        env={'PROVER_BUILD_JOBS': '1'},
        cpu=1, mem=1800, est=540, timeout=1800))

    out.append(Job(
        'prover.compiled', ['sh', 'compiler/build-prover.sh'], 'build',
        inputs=['compiler/build-prover.sh', 'compiler/prover-entry.lisp',
                'compiler/build.sh',
                'compiler/readback.sh', 'prover/tools/acl2.sh',
                'canonicaliser/canonicalise.sh', 'canonicaliser/build.sh',
                'forms/forms.sh', 'compiler/frame.sh', 'compiler/target.sh',
                'spec/ground.txt', 'export/core.lisp', 'export/export.lsp', 'export/readback.lsp',
                'export/lock.sh', 'checks/version.lsp'],
        deps=['prover.build', 'compiler.bootstrap', 'tools.compiled',
              'export.library', 'export.certify'],
        # The entry book, certified beside the driver, and the script's
        # working files, so that a build from nothing removes them too.
        outputs=['build/compiler/prover', 'build/compiler/prover-build']
        + ['build/prover/driver/acl2/prover-entry.%s' % k
           for k in ('lisp', 'cert', 'fasl', 'port')],
        shared=['build/compiler/prover',
                'build/compiler/prover-build/prover.input',
                'build/compiler/prover-build/entry.statements']
        + ['build/prover/driver/acl2/prover-entry.%s' % k
           for k in ('lisp', 'cert', 'port')],
        tools=['acl2'],
        cpu=1, mem=3400, est=90, timeout=1200))

    out.append(Job(
        'checks.admission.books.prover',
        ['sh', 'checks/run.sh', 'admission-books', 'prover'],
        'check',
        inputs=['checks/run.sh', 'checks/admission.py', 'bootstrap/test/light-text.sh',
                'checks/version.lsp', 'prover/**/*.lisp', 'prover/**/ORDER',
                'compiler/prover-entry.lisp']
        + [path for path in outputs if '/acl2' in path]
        + ['build/prover/driver/acl2/prover-entry.%s' % k
           for k in ('lisp', 'cert', 'port')],
        deps=['prover.build', 'prover.compiled'],
        tools=['acl2', 'python3'],
        cpu=1, mem=2000, est=240, timeout=1800))

    termination = ['review/termination/one.sh', 'review/termination/obligations.lisp',
                   'review/termination/compare.lsp', 'prover/tools/acl2.sh',
                   'checks/version.lsp', 'export/lock.sh', 'spec/ground.txt'] + CHECKER_SOURCES
    out.append(Job(
        'termination.measures',
        ['sh', '-c', 'sh review/termination/one.sh :library'
         ' && test -s build/termination/library.measures'
         ' && grep -q "^functions " build/termination/library.txt'],
        'build',
        inputs=termination,
        deps=['export.certify', 'export.library'],
        outputs=['build/termination/library.measures',
                 'build/termination/library.txt',
                 'build/termination/library.log'],
        tools=['acl2'], cpu=1, mem=1500, est=5, timeout=600))

    # The tables of sh prover/test-all.sh.  Each input is spec/example, an
    # exported book, or "library form NAME", which reads the library with
    # checks/reader.py and takes as aids the measures of
    # termination.measures.  A test runs one program at a time: the compiled
    # prover, the compiled checker, the reference runner, or Node.
    test_files = ['prover/driver/test.sh', 'prover/driver/prove.sh',
                  'prover/tools/certificates.py'] + CHECKER_RUN
    tables = [('driver', 'prover/driver/expected.tsv',
               ['sh', 'prover/driver/test.sh']),
              ('t1', 'prover/expected.tsv', ['sh', 'prover/test.sh'])]
    tables += [(s, 'prover/%s/expected.tsv' % s,
                ['sh', 'prover/%s/test.sh' % s]) for s in SETS]
    for name, table, run in tables:
        rows = table_inputs(root, table)
        if name in ROW_SECONDS:
            # One job for each row, with the arguments that the set's
            # test.sh gives prover/driver/test.sh, and --row.
            words = driver_arguments(root, run[1])
            for i, row in enumerate(rows, 1):
                out.append(table_job(
                    Job, 'prover.test.%s.%d' % (name, i),
                    ['sh', 'prover/driver/test.sh'] + words[:-1]
                    + ['--row', str(i), words[-1]],
                    test_files + [table, run[1]], [row], ROW_SECONDS[name][i - 1]))
        else:
            out.append(table_job(Job, 'prover.test.' + name, run,
                                 test_files + [table, run[1]], rows,
                                 TABLE_SECONDS[name]))

    out.append(Job(
        'prover.test.deductions', ['python3', '-B', 'prover/test/deductions/run.py'],
        'check', inputs=['prover/test/deductions', 'prover/tools/acl2.sh',
                         'checks/version.lsp'] + CHECKER_RUN,
        deps=['prover.build', 'checker.build', 'runner.build'],
        tools=['acl2', 'node', 'python3'], cpu=1, mem=1800, est=4, timeout=300))

    # sh review/termination/run.sh: the ground theory, the library and the
    # book of cases; then the books, a slice to a job, one ACL2 session at
    # a time.  Each job prints and judges the lines of its own targets, so
    # together they compare every definition that the whole command does;
    # the totals of the books in all are per slice.  Each book needs a
    # fresh session of ACL2, whose world is the one in which export.books
    # exported it; a slice computes the checker's world after the library
    # once (sh review/termination/one.sh :world) for all its books.
    termination += ['review/termination/run.sh', 'review/termination/forms.py',
                    'checks/reader.py']
    out.append(Job(
        'review.termination.library',
        ['sh', 'review/termination/run.sh', '--library'], 'check',
        inputs=termination + ['review/termination/cases.lisp',
                              'review/termination/cases.txt'] + EXPORTER,
        deps=['termination.measures', 'export.certify',
              'export.library'],
        tools=['acl2', 'python3'], cpu=1, mem=1500, est=10, timeout=900))
    slices = ctx.shard(books_of(root), TERMINATION_SLICES)
    for i, names in enumerate(slices, 1):
        out.append(Job(
            'review.termination.books.%d' % i,
            ['sh', 'review/termination/run.sh', '--books'] + names, 'check',
            inputs=termination + ['export/books.txt', 'checks/version.lsp'],
            deps=['export.books', 'export.library', 'export.certify'],
            tools=['acl2', 'python3'], env={'TERMINATION_JOBS': '1'},
            cpu=1, mem=1800, est=30, timeout=1800))

    # The self review proves recursive checker definitions and their startup
    # dependencies, then checks the certificate on all three execution paths.
    self_dir = 'build/suite/scratch/review.self'
    out.append(Job(
        'review.self', ['sh', 'review/self/run.sh'], 'build',
        outputs=[self_dir + '/' + name for name in
                 ('library.statements', 'checker.statements', 'checker.proofs', 'library.proofs')],
        inputs=['review/self/run.sh', 'review/self/*.py', 'review/verify.py',
                'checks/reader.py', 'prover/driver/prove.sh'] + CHECKER_RUN,
        deps=['prover.compiled', 'checker.build', 'runner.build', 'export.library'],
        tools=['python3', 'node'], cpu=1, mem=2600, est=70, timeout=600))

    # sh review/steps/run.sh certifies in ACL2 each step of the proofs of
    # the cases and of the checker's own source, with the proofs that
    # review.self wrote.
    out.append(Job(
        'review.steps', ['sh', 'review/steps/run.sh'], 'check',
        inputs=['review/steps/run.sh', 'review/steps/*.py',
                'review/steps/trace.lsp', 'review/verify.py', 'checks/canon.lisp',
                'checks/version.lsp', 'checks/reader.py', 'spec/example',
                'checker/cases', 'checker-js/cases'] + CHECKER_RUN,
        deps=['review.self', 'checker.build', 'runner.build'],
        env={'REVIEW_SELF': self_dir},
        tools=['python3', 'acl2', 'node'], cpu=1, mem=2000, est=300,
        timeout=1200))

    return out
