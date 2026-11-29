# The shared build export.certify: the printer (checks/canon.lisp), the
# core of the exporter (export/core.lisp) and the seven books that verify
# the core's guards (export/proofs/guards*.lisp), certified into
# build/export/acl2/ by export/certify.sh --guards, for every job that
# exports a book or includes those certificates.
#
# It stands in a file of its own, apart from the other jobs of the proofs
# (suite/jobs/proofs.py), because the key of a job includes the source of
# its file of jobs, and nearly every job of the suite depends on this one.
#
# export/certify.sh certifies a book again when its source differs from
# its copy, or when a book it includes was certified again; and, under the
# suite, it ends with one run of ACL2 that includes every book, and
# certifies them all afresh if ACL2 refuses a certificate, as it refuses
# one made by another version of ACL2. BOYMOO_EXPORT_CERTIFY marks this
# job as the one that may write build/export/acl2/.  Its outputs are each
# book's copy, certificate, compiled file and port file, which ACL2 reads
# when a later job includes the book; the sources of the books are its
# incremental inputs, and any other change certifies every book afresh.

GUARD_BOOKS = ['guards-events', 'guards-data', 'guards-terms',
               'guards-items', 'guards-report', 'guards-lines', 'guards']


def jobs(ctx):
    certified = ['canon', 'core'] + GUARD_BOOKS
    return [ctx.Job(
        'export.certify',
        ['sh', 'export/certify.sh', '--guards'],
        'build',
        inputs=['export/certify.sh', 'checks/canon.lisp', 'export/core.lisp',
                'checks/version.lsp']
        + ['export/proofs/%s.lisp' % b for b in GUARD_BOOKS],
        incremental=['checks/canon.lisp', 'export/core.lisp']
        + ['export/proofs/%s.lisp' % b for b in GUARD_BOOKS],
        outputs=['build/export/acl2/%s.%s' % (b, kind)
                 for b in certified
                 for kind in ('lisp', 'cert', 'fasl', 'port')],
        env={'BOYMOO_EXPORT_CERTIFY': '1'},
        tools=['acl2'],
        cpu=1, mem=1500, est=120, timeout=1800)]
