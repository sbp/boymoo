# The jobs of the reference runner, the compiler, the canonicaliser and the
# forms tool: the shared builds runner.build, compiler.build,
# compiler.bootstrap and tools.compiled, and the tests runner/test.sh,
# compiler/test-front.sh (compiled and on the reference runner),
# compiler/test-symbols.sh (both), compiler/test-numbers.sh,
# compiler/test-a64.sh, the macOS part of compiler/test-targets.sh,
# canonicaliser/test.sh and forms/test.sh.
#
# compiler/test-targets.sh runs with --macos: it compiles the echo program
# for macOS and for Linux, checks both headers and the signature, and runs
# the macOS executable.  Its Linux run needs docker, which the suite never
# runs, so the suite leaves that run out.

import os
import re

RUNNER = 'build/runner/boymoo-run'

# The slices of the long tests: runner/test.sh's books (460, about 0.3 s
# each), compiler/test-front.sh --reference (55 cases, about 1.3 s each) and
# canonicaliser/test.sh (about 30 s in all).
RUNNER_BOOK_SLICES = 8
FRONT_REFERENCE_SLICES = 3
CANONICALISER_SLICES = 3

# What export/book.sh reads besides the certificates of export.certify.
EXPORTER = [
    'export/book.sh', 'export/certify.sh', 'export/ground-fns.sh',
    'export/ground.lsp', 'export/export.lsp', 'export/readback.lsp',
    'checks/acl2-read.lsp', 'checks/version.lsp',
]

# What canonicaliser/canonicalise.sh and forms/forms.sh read, compiled and
# on the reference runner.
CANONICALISE = [
    'canonicaliser/canonicalise.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'compiler/frame.sh',
]
FORMS = [
    'forms/forms.sh', 'canonicaliser/package.core',
    'canonicaliser/canonicaliser.core', 'forms/forms.core',
    'compiler/frame.sh',
]

# What compiler/build.sh reads with -x, but the books it certifies.
COMPILER_BUILD = sorted(set(
    ['compiler/build.sh', 'compiler/package.lsp', 'compiler/readback.sh',
     'checks/version.lsp', 'spec/ground.txt', 'checker/library.sh']
    + CANONICALISE + FORMS + EXPORTER))

# What compiler/compile.sh reads, besides the outputs of compiler.build.
COMPILE = ['compiler/compile.sh', 'compiler/decode.sh', 'checker/quote.sh']


# The outputs of compiler/build.sh in DIR that the jobs after it read: the
# program texts that compiler/compile.sh, compiler/bootstrap.sh,
# compiler/test-numbers.sh and compiler/test-a64.sh give the reference
# runner.  Its certificates and other exports are left out, so that a
# change that leaves these texts the same, such as a comment in a book,
# reruns no job after it.
def compiler_texts(directory):
    return ['%s/%s' % (directory, name)
            for name in ('compiler.statements', 'compiler.program',
                         'ground.program', 'library.statements')]


def compiler_books(root):
    """The books that sh compiler/build.sh certifies with no BOOK: the
    words after "set --" in compiler/build.sh."""
    with open(os.path.join(root, 'compiler', 'build.sh')) as f:
        text = f.read()
    found = re.search(r'\n\s*set -- ((?:[^\n]*\\\n)*[^\n]*)', text)
    if not found:
        raise ValueError('compiler/build.sh: no "set --" list of books')
    books = found.group(1).replace('\\\n', ' ').split()
    return ['compiler/%s.lisp' % b for b in books]


def export_files(name):
    return ['build/export/books/%s.%s' % (name, kind)
            for kind in ('statements', 'program', 'aids', 'notes',
                         'readback', 'log')]


def jobs(ctx):
    Job = ctx.Job
    out = []

    # The reference runner.  It is built in the job's scratch directory
    # every time the job runs, so that a change of the C compiler builds it
    # again.  It takes the place of build/runner/boymoo-run through a new
    # name when its bytes differ, so that a running copy is never changed
    # under it; otherwise the old one is given the current time, so that
    # make sees it as current.
    out.append(Job(
        'runner.build',
        ['sh', '-c', '\n'.join([
            'make -s -f runner/Makefile OUT="$BOYMOO_SCRATCH" > /dev/null'
            ' || exit 1',
            'new="$BOYMOO_SCRATCH/boymoo-run"',
            'mkdir -p build/runner',
            'if cmp -s "$new" %s' % RUNNER,
            'then',
            '  touch %s' % RUNNER,
            'else',
            '  cp "$new" %s.new' % RUNNER,
            '  mv %s.new %s' % (RUNNER, RUNNER),
            'fi'])],
        'build',
        inputs=['runner/Makefile', 'runner/*.c', 'runner/*.h'],
        outputs=[RUNNER],
        tools=['cc', 'make'],
        cpu=1, mem=300, est=3, timeout=600))

    # runner/test.sh in parts: the values that ACL2 gives and the cases of
    # the runner alone; the text of ACL2 Core and the library's program
    # text; and the exported books, in slices.
    runner_test = ['runner/test.sh', 'spec/ground.txt']
    out.append(Job(
        'runner.values',
        ['sh', 'runner/test.sh', '-o', 'values', RUNNER],
        'check',
        inputs=runner_test + EXPORTER + [
            'runner/test/', 'checks/expected/facts.txt',
            'checks/expected/edge.txt', 'checks/reader.py',
            'checks/canon.lsp', 'checks/canon.lisp',
            'runner-fast/test/gen.awk', 'runner-fast/test/expected/large.txt'],
        deps=['runner.build', 'export.certify', 'export.library'],
        tools=['acl2', 'python3'],
        cpu=1, mem=1200, est=12, timeout=900))
    out.append(Job(
        'runner.text',
        ['sh', 'runner/test.sh', '-o', 'text', RUNNER],
        'check',
        inputs=runner_test,
        deps=['runner.build', 'export.library'],
        cpu=1, mem=500, est=3, timeout=600))
    for i in range(1, RUNNER_BOOK_SLICES + 1):
        out.append(Job(
            'runner.books.%d' % i,
            ['sh', 'runner/test.sh', '-o', 'books',
             '-s', '%d/%d' % (i, RUNNER_BOOK_SLICES), RUNNER],
            'check',
            inputs=runner_test,
            deps=['runner.build', 'export.library', 'export.books'],
            cpu=1, mem=500, est=22, timeout=1200))

    # The compiler: its books certified and exported, and the bootstrap.
    books = compiler_books(ctx.root)
    out.append(Job(
        'compiler.build',
        ['sh', 'compiler/build.sh'],
        'build',
        inputs=books + COMPILER_BUILD,
        deps=['runner.build', 'export.certify', 'export.library'],
        outputs=['build/compiler/acl2',
                 'build/compiler/compiler.statements',
                 'build/compiler/compiler.program',
                 'build/compiler/ground.program',
                 'build/compiler/library-needs.statements',
                 'build/compiler/library.statements']
        + export_files('build/compiler/acl2/compile'),
        shared=compiler_texts('build/compiler'),
        tools=['acl2'],
        cpu=1, mem=1500, est=30, timeout=1800))
    out.append(Job(
        'compiler.bootstrap',
        ['sh', 'compiler/bootstrap.sh'],
        'build',
        inputs=['compiler/bootstrap.sh', 'compiler/target.sh',
                'spec/ground.txt'] + COMPILE + CANONICALISE,
        deps=['runner.build', 'compiler.build'],
        outputs=['build/compiler/compiler-1', 'build/compiler/compiler-2',
                 'build/compiler/compiler.input', 'build/compiler/packages'],
        cpu=1, mem=1300, est=100, timeout=1800))

    # The compiled canonicaliser and forms tool, built by compiler-2.
    out.append(Job(
        'tools.compiled',
        ['sh', '-c', 'sh canonicaliser/build.sh canonicalise'
         ' && sh canonicaliser/build.sh forms'],
        'build',
        inputs=sorted(set(
            ['canonicaliser/build.sh', 'canonicaliser/entry.core',
             'forms/entry.core', 'compiler/target.sh', 'spec/ground.txt']
            + CANONICALISE + FORMS)),
        deps=['runner.build', 'compiler.bootstrap'],
        outputs=['build/canonicaliser/canonicalise', 'build/forms/forms'],
        cpu=1, mem=800, est=4, timeout=600))

    # The compiler's tests.
    front = ['compiler/test-front.sh', 'compiler/decode.sh',
             'compiler/target.sh', 'spec/ground.txt'] + CANONICALISE
    out.append(Job(
        'compiler.front',
        ['sh', 'compiler/test-front.sh'],
        'check',
        inputs=front,
        deps=['runner.build', 'compiler.bootstrap', 'tools.compiled'],
        cpu=1, mem=500, est=6, timeout=600))
    for i in range(1, FRONT_REFERENCE_SLICES + 1):
        out.append(Job(
            'compiler.front.reference.%d' % i,
            ['sh', 'compiler/test-front.sh',
             '-s', '%d/%d' % (i, FRONT_REFERENCE_SLICES), '--reference'],
            'check',
            inputs=sorted(set(front + COMPILE)),
            deps=['runner.build', 'compiler.build', 'tools.compiled'],
            cpu=1, mem=700, est=25, timeout=1200))
    symbols = sorted(set(
        ['compiler/test-symbols.sh', 'compiler/test-symbols.txt',
         'compiler/target.sh', 'spec/ground.txt'] + COMPILE + CANONICALISE))
    out.append(Job(
        'compiler.symbols',
        ['sh', 'compiler/test-symbols.sh'],
        'check',
        inputs=symbols,
        deps=['runner.build', 'compiler.build', 'tools.compiled'],
        cpu=1, mem=500, est=10, timeout=600))
    out.append(Job(
        'compiler.symbols.compiled',
        ['sh', 'compiler/test-symbols.sh', 'build/compiler/compiler-2'],
        'check',
        inputs=symbols,
        deps=['runner.build', 'compiler.bootstrap', 'tools.compiled'],
        cpu=1, mem=300, est=2, timeout=600))
    out.append(Job(
        'compiler.numbers',
        ['sh', 'compiler/test-numbers.sh'],
        'check',
        inputs=sorted(set(['compiler/test-numbers.sh', 'compiler/target.sh',
                           'spec/ground.txt']
                          + COMPILE + CANONICALISE)),
        deps=['runner.build', 'compiler.build', 'tools.compiled'],
        cpu=1, mem=700, est=14, timeout=600))
    out.append(Job(
        'compiler.targets',
        ['sh', 'compiler/test-targets.sh', '--macos'],
        'check',
        inputs=['compiler/test-targets.sh', 'spec/ground.txt']
        + CANONICALISE,
        deps=['runner.build', 'compiler.bootstrap', 'tools.compiled'],
        cpu=1, mem=300, est=2, timeout=300))

    # The assembler against clang: the book a64 certified and exported in
    # build/compiler/a64, then compiler/test-a64.sh.
    out.append(Job(
        'compiler.a64',
        ['sh', 'compiler/build.sh', '-d', 'build/compiler/a64', '-x', 'a64'],
        'build',
        inputs=['compiler/a64.lisp'] + COMPILER_BUILD,
        deps=['runner.build', 'export.certify', 'export.library'],
        outputs=['build/compiler/a64/acl2',
                 'build/compiler/a64/compiler.statements',
                 'build/compiler/a64/compiler.program',
                 'build/compiler/a64/ground.program',
                 'build/compiler/a64/library-needs.statements',
                 'build/compiler/a64/library.statements']
        + export_files('build/compiler/a64/acl2/a64'),
        shared=compiler_texts('build/compiler/a64'),
        tools=['acl2'],
        cpu=1, mem=1000, est=10, timeout=900))
    out.append(Job(
        'compiler.a64.test',
        ['sh', 'compiler/test-a64.sh'],
        'check',
        inputs=['compiler/test-a64.sh', 'compiler/decode.sh',
                'checker/quote.sh', 'spec/ground.txt'],
        deps=['runner.build', 'compiler.a64'],
        tools=['cc'],
        cpu=1, mem=300, est=3, timeout=300))

    # The x64 assembler against clang: the books a64 and x64 certified in
    # build/compiler/x64, then compiler/test-x64.sh, which runs them in ACL2.
    out.append(Job(
        'compiler.x64',
        ['sh', 'compiler/build.sh', '-d', 'build/compiler/x64', 'a64', 'x64'],
        'build',
        inputs=['compiler/a64.lisp', 'compiler/x64.lisp'] + COMPILER_BUILD,
        deps=['runner.build', 'export.certify'],
        outputs=['build/compiler/x64/acl2'],
        tools=['acl2'],
        cpu=1, mem=1000, est=20, timeout=900))
    out.append(Job(
        'compiler.x64.test',
        ['sh', 'compiler/test-x64.sh'],
        'check',
        inputs=['compiler/test-x64.sh', 'checks/version.lsp'],
        deps=['compiler.x64'],
        tools=['acl2', 'cc'],
        cpu=1, mem=1000, est=10, timeout=300))

    # The canonicaliser's and the forms tool's tests, each comparing the
    # compiled tool with the tool on the reference runner.
    for i in range(1, CANONICALISER_SLICES + 1):
        out.append(Job(
            'canonicaliser.test.%d' % i,
            ['sh', 'canonicaliser/test.sh',
             '-s', '%d/%d' % (i, CANONICALISER_SLICES)],
            'check',
            inputs=sorted(set(
                ['canonicaliser/test.sh', 'canonicaliser/test/',
                 'spec/ground.txt', 'spec/example/',
                 'checks/expected/facts.txt', 'checks/expected/edge.txt',
                 'compiler/bench/*.program', 'compiler/test-symbols.txt',
                 'checker/cases/', 'checker-js/cases/'] + CANONICALISE)),
            deps=['runner.build', 'tools.compiled'],
            cpu=1, mem=500, est=14, timeout=900))
    out.append(Job(
        'forms.test',
        ['sh', 'forms/test.sh'],
        'check',
        inputs=sorted(set(
            ['forms/test.sh', 'forms/test/', 'spec/ground.txt',
             'spec/example/statements.txt', 'checks/expected/facts.txt',
             'checks/expected/edge.txt'] + FORMS + CANONICALISE)),
        deps=['runner.build', 'tools.compiled'],
        cpu=1, mem=500, est=8, timeout=600))
    return out
