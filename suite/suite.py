#!/usr/bin/env python3
# The commit suite of the repository: the scheduler and the cache that run
# the jobs that the files suite/jobs/*.py define.  From the root of the
# repository, through test.sh:
#
#   sh test.sh [--all] [--jobs N] [--mem MB] [--list] [--only PATTERN]...
#              [--keep-going] [--verbose]
#
# Each file suite/jobs/AREA.py defines a function jobs(ctx) that returns a
# list of Job.  A job is a command run from the root of the repository.  Its
# key is the SHA-256 of its definition, of this file and of its own file of
# jobs, of every input file, of the key of each dep that is a check and the
# outputs of each dep that is a build, of the identities of the tools it
# names, and of the PATH and the locale.  A check is skipped when a passing
# run with the same key is recorded; a build is skipped when, besides, every
# output still has the SHA-256 recorded at that run, and otherwise starts
# from nothing unless only its incremental inputs changed.  suite/README.md
# describes the jobs, the options and the files written under build/suite/.
#
# Python 3.8 or later, with its standard library alone.

import sys

sys.dont_write_bytecode = True

import argparse  # noqa: E402
import bisect  # noqa: E402
import fcntl  # noqa: E402
import fnmatch  # noqa: E402
import hashlib  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import shutil  # noqa: E402
import signal  # noqa: E402
import stat  # noqa: E402
import subprocess  # noqa: E402
import time  # noqa: E402
import traceback  # noqa: E402

SUITE_PATH = os.path.abspath(__file__)
ROOT = os.path.dirname(os.path.dirname(SUITE_PATH))
# The SHA-256 of this file as it was when this process loaded it, which
# enters every key: a run that waits for another must not record the hash
# of an edit made while it waited.
with open(SUITE_PATH, 'rb') as _f:
    SUITE_HASH = hashlib.sha256(_f.read()).hexdigest()
OUT = 'build/suite'
TOOLS = ('acl2', 'cc', 'make', 'node', 'python3')
KINDS = ('build', 'check')
NAME = re.compile(r'[A-Za-z0-9][A-Za-z0-9_.+-]*\Z')
GLOB = re.compile(r'[*?[]')
# A line of a shell script that sources a file named by a plain path.
SOURCE_LINE = re.compile(rb'^[ \t]*\.[ \t]+([A-Za-z0-9_./-]+)[ \t]*$', re.M)
# A file whose modification or change time is less than this many
# nanoseconds older than the moment it is read is hashed again next time,
# since a later change within the resolution of the clock could leave its
# size and times as they were.
RACY_NS = 2 * 10 ** 9
# Seconds between SIGTERM and SIGKILL to the process group of a job.
GRACE = 5.0
TAIL = 20
MB = 10 ** 6
# The variables of the suite's environment that a job sees.  Every other
# variable is dropped, so that a variable set by whoever runs the suite
# cannot change what a job does without changing its key.
KEEP = ('PATH', 'HOME', 'USER', 'LOGNAME', 'SHELL', 'TERM', 'LANG')
KEEP_PREFIXES = ('LC_', 'ACL2', 'SBCL')
SUITE_VARIABLES = ('BOYMOO_SUITE', 'BOYMOO_SCRATCH', 'BOYMOO_FRESH',
                   'TMPDIR', 'PYTHONDONTWRITEBYTECODE')
ACL2_QUERY = (b'(cw "~%SUITE-ACL2 ~s0~%SUITE-BOOKS ~s1~%" '
              b'(f-get-global (quote acl2-version) state) '
              b'(project-dir :system (w state)))\n(good-bye)\n')
HAVE_WAITID = all(hasattr(os, n) for n in ('waitid', 'P_PID', 'WNOWAIT'))
# The wait status given to a job whose status cannot be had: exit status 255.
LOST = 255 << 8

WAITING = 'waiting'
READY = 'ready'
RUNNING = 'running'
PASSED = 'passed'
SKIPPED = 'skipped'
CHANGED = 'changed'
FAILED = 'failed'
NOTRUN = 'not run'
INTERRUPTED = 'interrupted'
# A job may start once each of its deps is in OK; a job with a dep in BAD
# is not run.  CHANGED is a pass that is not recorded, because an input
# changed while the job ran: its dependants run, but the suite fails.
OK = (PASSED, SKIPPED, CHANGED)
BAD = (FAILED, NOTRUN, INTERRUPTED)


class Job(object):
    """One job of the suite: a command run from the root of the repository.

    name     unique and dotted, such as "checker.cases.3"
    run      the command, a list of strings
    kind     "build" or "check"
    inputs   paths or globs relative to the root: a file, or a directory,
             meaning every file under it that git tracks or would add
    deps     names of jobs that must pass first
    outputs  for a build, the files or directories it writes under build/
    tools    any of "acl2", "cc", "make", "node", "python3"
    env      extra environment, a dict of strings
    cpu      cores the job uses
    mem      peak memory in MB (10^6 bytes), an honest upper estimate
    est      expected seconds, used until a run has been timed
    timeout  seconds after which the job is stopped and fails
    incremental
             for a build, the inputs whose changes its own script finds
             and handles, such as the sources of books that it compares
             with their copies; see Suite.fresh
    shared   for a build, the outputs that the jobs after it read, each a
             path among or under its outputs; None means every output.
             Only these enter the keys of the jobs that depend on it.
    """

    def __init__(self, name, run, kind, inputs=(), deps=(), outputs=(),
                 tools=(), env=None, cpu=1, mem=500, est=10, timeout=1800,
                 incremental=(), shared=None):
        self.name = name
        self.run = run
        self.kind = kind
        self.inputs = inputs
        self.deps = deps
        self.outputs = outputs
        self.tools = tools
        self.env = env
        self.cpu = cpu
        self.mem = mem
        self.est = est
        self.timeout = timeout
        self.incremental = incremental
        self.shared = shared
        self.area = None

    def __repr__(self):
        return 'Job(%r)' % (self.name,)

    def definition(self):
        return {'name': self.name, 'kind': self.kind, 'run': list(self.run),
                'env': dict(self.env or {}), 'inputs': list(self.inputs),
                'deps': sorted(self.deps), 'outputs': list(self.outputs),
                'tools': sorted(self.tools),
                'incremental': list(self.incremental),
                'shared': None if self.shared is None else list(self.shared)}


class SuiteError(Exception):
    """A fault in the definitions of the jobs or in how the suite is run."""


class InputError(Exception):
    """An input of a job names no file."""


# Hashing.

def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True).encode('ascii')


def digest(value):
    return sha256_bytes(canonical(value))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            block = f.read(1 << 20)
            if not block:
                break
            h.update(block)
    return h.hexdigest()


def read_json(path, default):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def write_json(path, value):
    temporary = '%s.%d.tmp' % (path, os.getpid())
    with open(temporary, 'w') as f:
        json.dump(value, f, sort_keys=True, indent=0)
        f.write('\n')
    os.replace(temporary, path)


def remove(path):
    try:
        os.unlink(path)
    except FileNotFoundError:
        pass


def say(text=''):
    print(text, flush=True)


def remove_tree(path):
    """Removes a directory and everything under it, making writable any
    directory that a job left without write permission."""
    shutil.rmtree(path, ignore_errors=True)
    if not os.path.lexists(path):
        return
    try:
        os.chmod(path, 0o700)
    except OSError:
        pass
    for dirpath, dirnames, filenames in os.walk(path):
        for d in dirnames:
            full = os.path.join(dirpath, d)
            if not os.path.islink(full):
                try:
                    os.chmod(full, 0o700)
                except OSError:
                    pass
    shutil.rmtree(path, ignore_errors=True)


class Files(object):
    """The files that git tracks or would add, as sorted paths from the root.

    A file that git tracks is listed even if it was deleted from the
    working tree; its hash is then null.
    """

    def __init__(self, root):
        try:
            done = subprocess.run(
                ['git', '-C', root, 'ls-files', '-z', '--cached', '--others',
                 '--exclude-standard'],
                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE)
        except OSError as e:
            raise SuiteError('cannot run git: %s' % e)
        if done.returncode != 0:
            raise SuiteError('git ls-files failed: %s'
                             % done.stderr.decode('utf-8', 'replace').strip())
        self.listed = set(os.fsdecode(n) for n in done.stdout.split(b'\0')
                          if n)
        self.all = sorted(self.listed)

    def under(self, path):
        """The listed files that are path or lie under the directory path."""
        if path in ('', '.'):
            return list(self.all)
        found = []
        i = bisect.bisect_left(self.all, path)
        if i < len(self.all) and self.all[i] == path:
            found.append(path)
        prefix = path + '/'
        i = bisect.bisect_left(self.all, prefix)
        while i < len(self.all) and self.all[i].startswith(prefix):
            found.append(self.all[i])
            i += 1
        return found


def glob_regex(pattern):
    """A regular expression for a glob: * and ? match within one part of
    a path, ** matches any number of parts, and [...] matches one of a set
    of characters."""
    out = []
    i = 0
    while i < len(pattern):
        c = pattern[i]
        if pattern.startswith('**/', i):
            out.append('(?:.*/)?')
            i += 3
            continue
        if pattern.startswith('**', i):
            out.append('.*')
            i += 2
            continue
        if c == '*':
            out.append('[^/]*')
        elif c == '?':
            out.append('[^/]')
        elif c == '[':
            j = pattern.find(']', i + 2)
            if j < 0:
                out.append(re.escape(c))
            else:
                body = pattern[i + 1:j]
                if body.startswith('!'):
                    body = '^' + body[1:]
                out.append('[' + body.replace('\\', '\\\\') + ']')
                i = j + 1
                continue
        else:
            out.append(re.escape(c))
        i += 1
    return re.compile(''.join(out) + r'\Z')


def static_prefix(pattern):
    """The directory part of a glob before its first wildcard."""
    first = GLOB.search(pattern).start()
    return pattern[:first].rpartition('/')[0]


class Hasher(object):
    """SHA-256 of files, with a cache keyed on each file's size, times,
    inode and device.  A cached hash is used only when all five are as they
    were when the file was read, and a file is cached only if it was last
    changed at least RACY_NS before it was read; otherwise it is read
    again."""

    def __init__(self, path):
        self.path = path
        self.cache = read_json(path, {})
        if not isinstance(self.cache, dict):
            self.cache = {}
        self.dirty = False

    def save(self):
        if self.dirty:
            write_json(self.path, self.cache)
            self.dirty = False

    def file(self, rel):
        """The hash of the file rel: the SHA-256 of its content; for a
        symbolic link, its target; None if it does not exist."""
        full = os.path.join(ROOT, rel)
        digest_ = None
        for attempt in range(3):
            try:
                st = os.lstat(full)
            except FileNotFoundError:
                self.forget(rel)
                return None
            if stat.S_ISLNK(st.st_mode):
                self.forget(rel)
                return 'link:' + os.readlink(full)
            if not stat.S_ISREG(st.st_mode):
                self.forget(rel)
                return 'special:%o' % stat.S_IFMT(st.st_mode)
            signature = [st.st_size, st.st_mtime_ns, st.st_ctime_ns,
                         st.st_ino, st.st_dev]
            cached = self.cache.get(rel)
            if cached is not None and cached[:5] == signature:
                return cached[5]
            now = time.time_ns()
            try:
                digest_ = sha256_file(full)
                after = os.lstat(full)
            except FileNotFoundError:
                self.forget(rel)
                return None
            if [after.st_size, after.st_mtime_ns, after.st_ctime_ns,
                    after.st_ino, after.st_dev] != signature:
                continue
            if (st.st_mtime_ns < now - RACY_NS
                    and st.st_ctime_ns < now - RACY_NS):
                self.cache[rel] = signature + [digest_]
            else:
                self.cache.pop(rel, None)
            self.dirty = True
            return digest_
        self.forget(rel)
        return digest_

    def forget(self, rel):
        if self.cache.pop(rel, None) is not None:
            self.dirty = True

    def tree(self, rel):
        """The hashes of the file rel, or of every file under the
        directory rel, as a dict from path to hash.  A directory is listed
        as its path with a slash, and a missing path with None."""
        full = os.path.join(ROOT, rel)
        try:
            st = os.lstat(full)
        except FileNotFoundError:
            return {rel: None}
        if not stat.S_ISDIR(st.st_mode):
            return {rel: self.file(rel)}
        found = {rel + '/': 'directory'}
        for dirpath, dirnames, filenames in os.walk(full):
            dirnames.sort()
            base = os.path.relpath(dirpath, ROOT)
            for d in dirnames:
                if os.path.islink(os.path.join(dirpath, d)):
                    found[os.path.join(base, d)] = self.file(
                        os.path.join(base, d))
                else:
                    found[os.path.join(base, d) + '/'] = 'directory'
            for f in filenames:
                found[os.path.join(base, f)] = self.file(os.path.join(base, f))
        return found


class Tools(object):
    """The identities of the tools that jobs name.

    The identity of a tool is what it prints when asked for its version,
    together with the size and modification time of its executable and of
    the files that executable names.  For acl2: the launcher found on the
    PATH and its content, every absolute path it names (the Lisp, its
    directory and the saved image), the variables ACL2* and SBCL*, the
    customization files that ACL2 would load, and the certificate of every
    book under ACL2's directory of books, which ACL2 is asked for, with the
    source, compiled file and port file beside each.  Each identity is
    computed once in a run of the suite.
    """

    def __init__(self, env):
        self.env = env
        self.memo = {}

    def identity(self, tool):
        if tool not in self.memo:
            self.memo[tool] = digest(getattr(self, 'tool_' + tool)())
        return self.memo[tool]

    def which(self, name):
        return shutil.which(name, path=self.env.get('PATH', os.defpath))

    def output(self, argv, data=None, timeout=60):
        try:
            done = subprocess.run(
                argv, cwd=ROOT, env=self.env, input=data,
                stdin=None if data is not None else subprocess.DEVNULL,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=timeout)
            return done.stdout.decode('utf-8', 'replace')
        except (OSError, subprocess.SubprocessError) as e:
            return 'error: %s' % e

    @staticmethod
    def stat(path):
        try:
            st = os.stat(path)
            return [path, st.st_size, st.st_mtime_ns]
        except OSError:
            return [path, None]

    def executable(self, name):
        path = self.which(name)
        if path is None:
            return [name, None]
        return [name, self.stat(path), self.stat(os.path.realpath(path))]

    @staticmethod
    def content(path):
        try:
            return [path, sha256_file(path)]
        except OSError:
            return [path, None]

    def tool_python3(self):
        version = self.output(['python3', '-c', 'import sys\n'
                               'print(sys.version)\n'
                               'print(sys.executable)'])
        lines = version.splitlines()
        real = self.stat(lines[-1]) if lines else None
        return [self.executable('python3'), version, real]

    def tool_node(self):
        return [self.executable('node'), self.output(['node', '--version'])]

    def tool_make(self):
        return [self.executable('make'), self.output(['make', '--version'])]

    def tool_cc(self):
        items = [self.executable(n) for n in ('cc', 'c99', 'clang')]
        version = self.output(['cc', '--version'])
        items.append(version)
        found = re.search(r'^InstalledDir: (.*)$', version, re.M)
        if found:
            items.append(self.stat(os.path.join(found.group(1).strip(),
                                                'clang')))
        if self.which('xcrun'):
            sdk = self.output(['xcrun', '--show-sdk-path']).strip()
            items.append([sdk, self.stat(os.path.join(sdk,
                                                      'SDKSettings.json'))])
        return items

    def tool_acl2(self):
        launcher = self.which('acl2')
        if launcher is None:
            return ['acl2', None]
        items = [self.executable('acl2'), self.content(launcher)]
        try:
            with open(launcher, 'rb') as f:
                text = f.read(1 << 20)
        except OSError:
            text = b''
        named = re.findall(
            rb'(?<![^\s"\'=])(/[A-Za-z0-9._+@%,:~-][A-Za-z0-9._+@%,:~/-]*)',
            text)
        for path in sorted(set(os.fsdecode(p) for p in named)):
            items.append(self.stat(path))
            if os.path.isdir(path):
                try:
                    entries = sorted(os.listdir(path))
                except OSError:
                    entries = []
                for entry in entries:
                    items.append(self.stat(os.path.join(path, entry)))
        items.append(sorted([k, v] for k, v in self.env.items()
                            if k.startswith(('ACL2', 'SBCL'))))
        for folder in (self.env.get('HOME'), ROOT):
            if folder:
                for name in ('acl2-customization.lsp',
                             'acl2-customization.lisp'):
                    items.append(self.content(os.path.join(folder, name)))
        answer = self.output(['acl2'], data=ACL2_QUERY, timeout=300)
        lines = [line.strip() for line in answer.splitlines()
                 if line.startswith(('SUITE-', 'This is SBCL'))
                 or 'ACL2 Version' in line or line.strip().startswith(
                     '+   built')]
        items.append(lines)
        books = [line[len('SUITE-BOOKS '):] for line in lines
                 if line.startswith('SUITE-BOOKS ')]
        if not books:
            found = re.search(r'\(:SYSTEM \. "([^"]*)"\)', answer)
            if found:
                books = [found.group(1)]
        if books and os.path.isdir(books[0]):
            items.append(self.books(books[0]))
        else:
            items.append(['no directory of books', answer[-4000:]])
        return items

    @staticmethod
    def books(top):
        items = []
        for dirpath, dirnames, filenames in os.walk(top):
            dirnames.sort()
            present = set(filenames)
            for name in sorted(filenames):
                if not name.endswith('.cert'):
                    continue
                base = name[:-len('.cert')]
                for extension in ('.cert', '.lisp', '.fasl', '.port',
                                  '.acl2'):
                    if base + extension in present:
                        path = os.path.join(dirpath, base + extension)
                        try:
                            st = os.stat(path)
                            items.append([os.path.relpath(path, top),
                                          st.st_size, st.st_mtime_ns])
                        except OSError:
                            items.append([path, None])
        return digest(items)


class Context(object):
    """What a file of jobs is given: ctx.root, ctx.cpus, ctx.git_files,
    ctx.shard and ctx.Job."""

    Job = Job

    def __init__(self, root, cpus, files):
        self.root = root
        self.cpus = cpus
        self._files = files

    def git_files(self, path=''):
        """The files that git tracks or would add at or under path, sorted,
        as paths from the root."""
        return self._files.under(path.rstrip('/'))

    @staticmethod
    def shard(items, n):
        """Splits items, sorted, into n slices of sizes that differ by at
        most one, the same slices for the same items."""
        n = int(n)
        if n < 1:
            raise ValueError('shard: n must be at least 1')
        items = sorted(items)
        count = len(items)
        return [items[i * count // n:(i + 1) * count // n] for i in range(n)]


def job_environment():
    env = dict((k, v) for k, v in os.environ.items()
               if k in KEEP or k.startswith(KEEP_PREFIXES))
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    return env


def physical_megabytes():
    try:
        return os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE') // MB
    except (ValueError, OSError, AttributeError):
        pass
    try:
        done = subprocess.run(['sysctl', '-n', 'hw.memsize'],
                              stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL)
        return int(done.stdout) // MB
    except (OSError, ValueError):
        return 8000


def default_memory():
    return min(physical_megabytes() * 3 // 4, 12000)


def exit_code(status):
    if os.WIFEXITED(status):
        return os.WEXITSTATUS(status)
    if os.WIFSIGNALED(status):
        return -os.WTERMSIG(status)
    return -1


def killpg(pgid, sig):
    try:
        os.killpg(pgid, sig)
    except (ProcessLookupError, PermissionError):
        pass


def session_members(sid):
    """The processes of the session sid.  Each job starts a session of its
    own, whose number is the job's process number; a process that the job
    starts in a process group of its own, as GNU timeout does, stays in
    that session."""
    try:
        done = subprocess.run(['ps', '-A', '-o', 'pid=,stat='],
                              stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL)
    except OSError:
        return []
    found = []
    for line in done.stdout.decode('ascii', 'replace').splitlines():
        fields = line.split()
        if len(fields) < 2 or fields[1].startswith('Z'):
            continue
        try:
            pid = int(fields[0])
            if pid != os.getpid() and os.getsid(pid) == sid:
                found.append(pid)
        except (ValueError, OSError):
            pass
    return found


def kill_job(sid, sig):
    """Sends sig to every process of a job: its process group and every
    other process of its session.  Returns whether any process was left
    to signal besides the group."""
    killpg(sid, sig)
    members = session_members(sid)
    for pid in members:
        try:
            os.kill(pid, sig)
        except (ProcessLookupError, PermissionError):
            pass
    return bool(members)


def kill_job_hard(sid):
    """Kills every process of a job's session, until none is left."""
    for attempt in range(20):
        if not kill_job(sid, signal.SIGKILL):
            return True
        time.sleep(0.05)
    return False


def describe_exit(code):
    if code >= 0:
        return 'exit status %d' % code
    try:
        return 'killed by %s' % signal.Signals(-code).name
    except ValueError:
        return 'killed by signal %d' % -code


def matches(pattern, name):
    """Whether --only PATTERN selects the job name: a glob if PATTERN holds
    *, ? or [; otherwise the name itself, or a name that begins with it
    followed by a dot (or simply begins with it, if it ends with a dot)."""
    if GLOB.search(pattern):
        return fnmatch.fnmatchcase(name, pattern)
    if pattern.endswith('.'):
        return name.startswith(pattern)
    return name == pattern or name.startswith(pattern + '.')


def plain_path(path):
    """Whether path is relative, normalised and stays in the repository."""
    if not path or path.startswith('/') or '\\' in path or '\0' in path:
        return False
    return all(part not in ('', '.', '..') for part in path.split('/'))


def is_strings(value):
    return (isinstance(value, (list, tuple))
            and all(isinstance(v, str) for v in value))


def is_number(value, minimum):
    return (isinstance(value, (int, float)) and not isinstance(value, bool)
            and value >= minimum)


def check_job(job):
    """The faults of one job's definition, as messages."""
    faults = []
    where = '%s (suite/jobs/%s.py)' % (job.name, job.area)
    if not isinstance(job.name, str) or not NAME.match(job.name):
        return ['%r (suite/jobs/%s.py): a name is letters, digits and . _ + -'
                % (job.name, job.area)]
    if not is_strings(job.run) or not job.run:
        faults.append('%s: run must be a non-empty list of strings' % where)
    if job.kind not in KINDS:
        faults.append('%s: kind must be "build" or "check"' % where)
    for field in ('inputs', 'deps', 'outputs', 'tools', 'incremental'):
        if not is_strings(getattr(job, field)):
            faults.append('%s: %s must be a list of strings' % (where, field))
    if faults:
        return faults
    for path in list(job.inputs) + list(job.incremental):
        if path != '.' and not plain_path(path.rstrip('/')):
            faults.append('%s: input %r is not a relative path inside the '
                          'repository' % (where, path))
    if job.kind == 'check' and job.incremental:
        faults.append('%s: only a build may name incremental inputs' % where)
    if job.shared is not None:
        if job.kind != 'build' or not is_strings(job.shared):
            faults.append('%s: shared must be a list of outputs of a build'
                          % where)
        else:
            for path in job.shared:
                if not any(path == o or path.startswith(o + '/')
                           for o in job.outputs):
                    faults.append('%s: shared output %r is not among its '
                                  'outputs' % (where, path))
    for path in job.outputs:
        if not plain_path(path) or not path.startswith('build/') \
                or GLOB.search(path):
            faults.append('%s: output %r must be a plain path under build/'
                          % (where, path))
        elif (path == OUT or path.startswith(OUT + '/')) and not \
                path.startswith('%s/scratch/%s/' % (OUT, job.name)):
            faults.append('%s: output %r is under %s, which the suite owns, '
                          'and not in its own scratch directory'
                          % (where, path, OUT))
    if job.kind == 'build' and not job.outputs:
        faults.append('%s: a build must name its outputs' % where)
    if job.kind == 'check' and job.outputs:
        faults.append('%s: a check has no outputs; it writes under '
                      'BOYMOO_SCRATCH' % where)
    for tool in job.tools:
        if tool not in TOOLS:
            faults.append('%s: unknown tool %r (known: %s)'
                          % (where, tool, ', '.join(TOOLS)))
    if len(set(job.deps)) != len(job.deps):
        faults.append('%s: a dep is named twice' % where)
    if job.name in job.deps:
        faults.append('%s: depends on itself' % where)
    if job.env is not None:
        if not isinstance(job.env, dict) or not all(
                isinstance(k, str) and isinstance(v, str)
                for k, v in job.env.items()):
            faults.append('%s: env must be a dict of strings' % where)
        else:
            for k in job.env:
                if k in SUITE_VARIABLES:
                    faults.append('%s: env may not set %s' % (where, k))
    if not isinstance(job.cpu, int) or isinstance(job.cpu, bool) \
            or job.cpu < 1:
        faults.append('%s: cpu must be a whole number of at least 1' % where)
    if not is_number(job.mem, 1):
        faults.append('%s: mem must be a number of megabytes' % where)
    if not is_number(job.est, 0):
        faults.append('%s: est must be a number of seconds' % where)
    if not is_number(job.timeout, 1):
        faults.append('%s: timeout must be a number of seconds' % where)
    return faults


def find_cycle(jobs):
    """A cycle of deps as a list of names, or None."""
    colour = {}
    for start in sorted(jobs):
        if colour.get(start):
            continue
        colour[start] = 1
        path = [start]
        stack = [iter(sorted(jobs[start].deps))]
        while stack:
            for dep in stack[-1]:
                if dep not in jobs:
                    continue
                if colour.get(dep) == 1:
                    return path[path.index(dep):] + [dep]
                if not colour.get(dep):
                    colour[dep] = 1
                    path.append(dep)
                    stack.append(iter(sorted(jobs[dep].deps)))
                    break
            else:
                colour[path.pop()] = 2
                stack.pop()
    return None


def topological(jobs):
    """The names of jobs, each after its deps, ties broken by name."""
    order = []
    placed = set()
    pending = sorted(jobs)
    while pending:
        rest = []
        for name in pending:
            if all(d in placed for d in jobs[name].deps):
                order.append(name)
                placed.add(name)
            else:
                rest.append(name)
        if len(rest) == len(pending):
            raise SuiteError('cycle among %s' % ', '.join(rest))
        pending = rest
    return order


def load_jobs(ctx, lenient):
    """The jobs of every suite/jobs/*.py, with the SHA-256 of each file.
    With lenient set, a file that fails to load is reported and left out;
    otherwise it is an error."""
    folder = os.path.join(ROOT, 'suite', 'jobs')
    jobs = {}
    areas = {}
    faults = []
    try:
        names = sorted(os.listdir(folder))
    except OSError:
        names = []
    for filename in names:
        if not filename.endswith('.py') or filename.startswith(('.', '_')):
            continue
        area = filename[:-len('.py')]
        path = os.path.join(folder, filename)
        with open(path, 'rb') as f:
            source = f.read()
        areas[area] = sha256_bytes(source)
        try:
            namespace = {'__name__': 'suite_jobs_' + area, '__file__': path,
                         '__builtins__': __builtins__}
            exec(compile(source, path, 'exec'), namespace)
            if 'jobs' not in namespace:
                raise SuiteError('it defines no function jobs(ctx)')
            made = list(namespace['jobs'](ctx))
        except Exception as e:
            text = 'suite/jobs/%s failed to load: %s' % (filename, e)
            if not isinstance(e, SuiteError):
                text += '\n' + traceback.format_exc().rstrip()
            if lenient:
                say('suite: warning: %s' % text)
                say('suite: warning: its jobs are left out of this run')
                continue
            faults.append(text)
            continue
        for job in made:
            if not isinstance(job, Job):
                faults.append('suite/jobs/%s: %r is not a Job'
                              % (filename, job))
                continue
            job.area = area
            problems = check_job(job)
            if problems:
                faults.extend(problems)
                continue
            if job.name in jobs:
                faults.append('job %s is defined twice: in suite/jobs/%s.py '
                              'and in suite/jobs/%s.py'
                              % (job.name, jobs[job.name].area, area))
                continue
            jobs[job.name] = job
    if faults:
        raise SuiteError('\n'.join(faults))
    return jobs, areas


def ancestors_of(jobs):
    """For each job, the set of jobs it depends on, directly or not."""
    result = {}
    for name in topological(jobs):
        found = set()
        for dep in jobs[name].deps:
            found.add(dep)
            found |= result[dep]
        result[name] = found
    return result


def check_graph(jobs, files):
    """Faults that involve more than one job: unknown deps, cycles,
    outputs claimed twice, inputs that are another job's output without
    depending on it, and inputs that name no file."""
    faults = []
    for name in sorted(jobs):
        for dep in jobs[name].deps:
            if dep not in jobs:
                faults.append('%s (suite/jobs/%s.py): unknown dep %s'
                              % (name, jobs[name].area, dep))
    if faults:
        return faults
    cycle = find_cycle(jobs)
    if cycle:
        return ['cycle of deps: %s' % ' -> '.join(cycle)]
    owners = []
    for name in sorted(jobs):
        for path in jobs[name].outputs:
            owners.append((path, name))
    owners.sort()
    for i, (path, name) in enumerate(owners):
        for other, other_name in owners[i + 1:]:
            if other == path or other.startswith(path + '/'):
                faults.append('the output %s of %s and the output %s of %s '
                              'overlap' % (path, name, other, other_name))
            elif not other.startswith(path):
                break
    ancestors = ancestors_of(jobs)
    for name in sorted(jobs):
        job = jobs[name]
        for pattern in job.inputs:
            base = pattern.rstrip('/')
            if GLOB.search(base):
                base = static_prefix(base)
            for path, owner in owners:
                if not (base == path or base.startswith(path + '/')
                        or path.startswith(base + '/')):
                    continue
                if owner == name:
                    faults.append('%s: its input %s is its own output %s'
                                  % (name, pattern, path))
                elif owner not in ancestors[name]:
                    faults.append('%s: its input %s holds the output %s of '
                                  '%s, which is not among its deps'
                                  % (name, pattern, path, owner))
                elif not any(is_shared(jobs[owner], p)
                             for p in (base, path)):
                    faults.append('%s: its input %s holds the output %s of '
                                  '%s, which %s does not share'
                                  % (name, pattern, path, owner, owner))
            if not base.startswith('build/') and base not in ('', '.'):
                try:
                    expand(pattern, files)
                except InputError as e:
                    faults.append('%s (suite/jobs/%s.py): %s'
                                  % (name, job.area, e))
        # A file of the repository that the command names, such as the
        # script it runs, is read, so it must be an input; and an
        # incremental input must be among the inputs.
        named = [a for a in job.run if a in files.listed]
        if named or job.incremental:
            inputs = set()
            for pattern in job.inputs:
                try:
                    inputs.update(expand(pattern, files))
                except InputError:
                    pass
            for path in named:
                if path not in inputs:
                    faults.append('%s (suite/jobs/%s.py): its command names '
                                  '%s, which is not among its inputs'
                                  % (name, job.area, path))
            for pattern in job.incremental:
                try:
                    extra = sorted(set(expand(pattern, files)) - inputs)
                except InputError as e:
                    faults.append('%s (suite/jobs/%s.py): incremental %s'
                                  % (name, job.area, e))
                    continue
                if extra:
                    faults.append('%s (suite/jobs/%s.py): its incremental '
                                  'input %s names %s, which is not among its '
                                  'inputs' % (name, job.area, pattern,
                                              extra[0]))
    return faults


def is_shared(job, path):
    """Whether the output file path of a build is one that the jobs after
    it read: one of its shared outputs, or lies under one."""
    if job.shared is None:
        return True
    path = path.rstrip('/')
    return any(path == s or path.startswith(s + '/') for s in job.shared)


def shared_outputs(job, outputs):
    """The part of a build's outputs that its dependants read."""
    return sorted((p, h) for p, h in outputs.items() if is_shared(job, p))


def incremental_match(job, path):
    """Whether the input file path is one of the job's incremental
    inputs."""
    for pattern in job.incremental:
        pattern = pattern.rstrip('/')
        if GLOB.search(pattern):
            if glob_regex(pattern).match(path):
                return True
        elif pattern in ('', '.') or path == pattern \
                or path.startswith(pattern + '/'):
            return True
    return False


def expand(pattern, files):
    """The sorted files that an input names.  A glob is matched against
    the files that git tracks or would add.  A path names those files at
    or under it; if there are none, an existing file, or every file under
    an existing directory.  Raises InputError if it names no file."""
    pattern = pattern.rstrip('/')
    if GLOB.search(pattern):
        regex = glob_regex(pattern)
        found = [f for f in files.under(static_prefix(pattern))
                 if regex.match(f)]
    else:
        found = files.under(pattern)
        if not found:
            full = os.path.join(ROOT, pattern)
            if os.path.isfile(full) or os.path.islink(full):
                found = [pattern]
            elif os.path.isdir(full):
                for dirpath, dirnames, filenames in os.walk(full):
                    base = os.path.relpath(dirpath, ROOT)
                    for f in filenames:
                        found.append(os.path.join(base, f))
                found.sort()
    if not found:
        raise InputError('input %s names no file' % pattern)
    return found


class Suite(object):
    def __init__(self, args):
        self.args = args
        self.out = os.path.join(ROOT, OUT)
        for sub in ('logs', 'scratch', 'records'):
            os.makedirs(os.path.join(self.out, sub), exist_ok=True)
        self.lock_file = None
        self.env = job_environment()
        self.cpu_budget = args.jobs or (os.cpu_count() or 1)
        self.mem_budget = args.mem or default_memory()
        self.began = time.monotonic()

    # Locking: two runs of the suite never run at once.  The lock is an
    # exclusive flock on build/suite/lock, held for the whole run; the
    # system releases it when the process that holds it ends in any way,
    # so a lock is never left behind by a run that was killed.

    def lock(self, wait):
        path = os.path.join(self.out, 'lock')
        f = open(path, 'a+')
        said = None
        while True:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                if not wait:
                    f.close()
                    return False
            now = time.monotonic()
            if said is None or now - said >= 60:
                said = now
                f.seek(0)
                holder = f.read().strip()
                say('suite: waiting for another suite run%s'
                    % (' (pid %s)' % holder if holder else ''))
            time.sleep(1)
        f.seek(0)
        f.truncate()
        f.write('%d\n' % os.getpid())
        f.flush()
        self.lock_file = f
        return True

    def recover(self):
        """Stops the jobs that a run of the suite which was killed left
        running, when their leaders are still there with the same
        commands."""
        path = os.path.join(self.out, 'running.json')
        stale = read_json(path, {})
        for pgid, argv in sorted(stale.items()):
            try:
                done = subprocess.run(
                    ['ps', '-o', 'pgid=,command=', '-p', str(int(pgid))],
                    stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            except (OSError, ValueError):
                continue
            fields = done.stdout.decode('utf-8', 'replace').split(None, 1)
            if len(fields) == 2 and fields[0] == str(pgid) \
                    and fields[1].strip() == ' '.join(argv):
                kill_job_hard(int(pgid))
                say('suite: stopped the processes of session %s, left '
                    'running by an earlier run: %s' % (pgid, ' '.join(argv)))
        remove(path)

    # Loading.

    def load(self):
        self.files = Files(ROOT)
        self.ctx = Context(ROOT, os.cpu_count() or 1, self.files)
        self.suite_hash = SUITE_HASH
        lenient = bool(self.args.only)
        self.jobs, self.areas = load_jobs(self.ctx, lenient)
        if self.args.only:
            # Only the selected jobs and their deps must be sound; a fault
            # elsewhere is reported as a warning.
            chosen = set()
            for pattern in self.args.only:
                hit = [n for n in self.jobs if matches(pattern, n)]
                if not hit:
                    raise SuiteError('no job matches %s' % pattern)
                chosen.update(hit)
            selected = set()
            pending = sorted(chosen)
            while pending:
                name = pending.pop()
                if name in selected or name not in self.jobs:
                    continue
                selected.add(name)
                pending.extend(self.jobs[name].deps)
            elsewhere = check_graph(self.jobs, self.files)
            self.jobs = dict((n, self.jobs[n]) for n in selected)
        faults = check_graph(self.jobs, self.files)
        if faults:
            raise SuiteError('\n'.join(faults))
        if self.args.only and elsewhere:
            say('suite: warning: %d faults in jobs outside the selection; '
                'sh test.sh --list shows them' % len(elsewhere))
        self.ancestors = ancestors_of(self.jobs)
        self.order = topological(self.jobs)
        self.selected = set(self.order)
        self.dependants = dict((n, []) for n in self.order)
        for name in self.order:
            for dep in self.jobs[name].deps:
                self.dependants[dep].append(name)
        self.hasher = Hasher(os.path.join(self.out, 'hashes.json'))
        self.sourced_memo = {}
        self.tools = Tools(self.env)
        self.env_hash = digest(sorted(
            [k, v] for k, v in self.env.items()
            if k in ('PATH', 'LANG') or k.startswith('LC_')))
        self.definition = dict((n, digest(j.definition()))
                               for n, j in self.jobs.items())
        self.times = read_json(os.path.join(self.out, 'times.json'), {})
        self.records = {}
        for name in self.order:
            record = read_json(self.record_path(name), None)
            if isinstance(record, dict):
                self.records[name] = record

    def record_path(self, name):
        return os.path.join(self.out, 'records', name + '.json')

    # Keys.

    def inputs(self, job):
        """The hash of each input file of a job.  Besides the files its
        inputs name, a shell script among them brings in every file of
        the repository that it sources with a line ". PATH", and so on
        through those files, since the script reads them when it runs."""
        found = {}
        scripts = []
        for pattern in job.inputs:
            for path in expand(pattern, self.files):
                if path not in found:
                    found[path] = self.hasher.file(path)
                    if path.endswith('.sh'):
                        scripts.append(path)
        while scripts:
            for path in self.sourced(scripts.pop(), found):
                if path not in found:
                    found[path] = self.hasher.file(path)
                    if path.endswith('.sh'):
                        scripts.append(path)
        return found

    def sourced(self, script, hashes):
        """The files of the repository that a shell script sources."""
        key = (script, hashes.get(script))
        if key not in self.sourced_memo:
            try:
                with open(os.path.join(ROOT, script), 'rb') as f:
                    text = f.read()
            except OSError:
                text = b''
            self.sourced_memo[key] = sorted(set(
                p for p in (os.fsdecode(m) for m in SOURCE_LINE.findall(text))
                if p in self.files.listed))
        return self.sourced_memo[key]

    def outputs(self, job):
        found = {}
        for path in job.outputs:
            found.update(self.hasher.tree(path))
        return found

    def key(self, job):
        """The key of a job whose deps are done, with its parts and the
        hash of each input file."""
        inputs = self.inputs(job)
        parts = {
            'definition': self.definition[job.name],
            'suite': self.suite_hash,
            'area': self.areas[job.area],
            'environment': self.env_hash,
            'tools': dict((t, self.tools.identity(t))
                          for t in sorted(set(job.tools))),
            'deps': dict((d, self.depstate[d]) for d in sorted(job.deps)),
            'inputs': digest(sorted(inputs.items())),
        }
        return digest(parts), parts, inputs

    def dep_state(self, job, key, outputs):
        """What a job gives the keys of its dependants.  A build gives the
        hash of every file of its outputs and nothing else, so that a
        build that runs again and writes the same bytes leaves its
        dependants skipped; this is sound because a dependant reads of a
        build only its declared outputs.  A check gives its key."""
        if job.kind == 'build':
            return digest(shared_outputs(job, outputs))
        return key

    def why(self, job, record, parts, inputs):
        """Why a job whose key differs from its record must run."""
        old = record.get('parts', {})
        if old.get('definition') != parts['definition']:
            return 'its definition changed'
        if old.get('suite') != parts['suite']:
            return 'suite/suite.py changed'
        if old.get('area') != parts['area']:
            return 'suite/jobs/%s.py changed' % job.area
        if old.get('environment') != parts['environment']:
            return 'the PATH or the locale changed'
        for tool in sorted(set(old.get('tools', {})) | set(parts['tools'])):
            if old.get('tools', {}).get(tool) != parts['tools'].get(tool):
                return 'the tool %s changed' % tool
        for dep in sorted(set(old.get('deps', {})) | set(parts['deps'])):
            if old.get('deps', {}).get(dep) != parts['deps'].get(dep):
                return 'the dep %s changed' % dep
        before = record.get('inputs', {})
        changed = sorted(p for p in set(before) | set(inputs)
                         if before.get(p, 0) != inputs.get(p, 0))
        if changed:
            more = ' and %d more' % (len(changed) - 3) \
                if len(changed) > 3 else ''
            return 'input changed: %s%s' % (', '.join(changed[:3]), more)
        return 'its key changed'

    def decide(self, job):
        """Whether a job whose deps are done runs or is skipped: a tuple
        (action, reason, key, parts, inputs, outputs)."""
        key, parts, inputs = self.key(job)
        record = self.records.get(job.name)
        if self.args.all:
            return 'run', 'every job runs with --all', key, parts, inputs, None
        if record is None:
            return ('run', 'no passing run is recorded', key, parts, inputs,
                    None)
        if record.get('key') != key:
            return ('run', self.why(job, record, parts, inputs), key, parts,
                    inputs, None)
        if job.kind == 'build':
            outputs = self.outputs(job)
            recorded = record.get('outputs', {})
            changed = sorted(p for p in set(recorded) | set(outputs)
                             if recorded.get(p, 0) != outputs.get(p, 0))
            if changed:
                return ('run', 'output changed: %s' % changed[0], key, parts,
                        inputs, None)
            return ('skip', 'unchanged since a passing run', key, parts,
                    inputs, outputs)
        return ('skip', 'unchanged since a passing run', key, parts, inputs,
                None)

    def fresh(self, job, parts, inputs):
        """Why a build that is about to run must start from nothing, or
        None if it may build on its outputs as they are.

        A build's script may decide by itself what to make again, by
        comparing sources with copies or by the times of files.  It can
        be trusted to do so only for the changes it looks for: those of
        its incremental inputs.  So the build starts from nothing, with
        every output removed, unless a passing run is recorded and, since
        that run, its definition, suite/suite.py, the PATH and the locale,
        its tools, the outputs of the builds it depends on and its own
        outputs are all unchanged, and every input file that changed is
        an incremental input."""
        record = self.records.get(job.name)
        if record is None:
            return 'no passing run is recorded'
        old = record.get('parts', {})
        for part, what in (('definition', 'its definition'),
                           ('suite', 'suite/suite.py'),
                           ('environment', 'the PATH or the locale'),
                           ('tools', 'a tool')):
            if old.get(part) != parts[part]:
                return '%s changed' % what
        before = record.get('dep_outputs', {})
        for dep, now in sorted(self.dep_outputs(job).items()):
            if before.get(dep) != now:
                return 'the outputs of %s changed' % dep
        before = record.get('inputs', {})
        for path in sorted(set(before) | set(inputs)):
            if before.get(path, 0) != inputs.get(path, 0) \
                    and not incremental_match(job, path):
                return 'input changed: %s' % path
        recorded = record.get('outputs', {})
        now = self.outputs(job)
        for path in sorted(set(recorded) | set(now)):
            if recorded.get(path, 0) != now.get(path, 0):
                return 'output changed: %s' % path
        return None

    def dep_outputs(self, job):
        """The SHA-256 of the outputs of each build among a job's deps."""
        return dict((d, digest(shared_outputs(self.jobs[d], self.built[d])))
                    for d in job.deps
                    if self.jobs[d].kind == 'build' and d in self.built)

    def remove_outputs(self, job):
        for path in job.outputs:
            full = os.path.join(ROOT, path)
            if os.path.isdir(full) and not os.path.islink(full):
                remove_tree(full)
            elif os.path.lexists(full):
                os.unlink(full)

    def predict(self):
        """Whether each selected job would run, judged before any runs: a
        job runs if a dep runs, and otherwise as decide says."""
        self.depstate = {}
        verdict = {}
        for name in self.order:
            job = self.jobs[name]
            runs = [d for d in job.deps if verdict[d][0] != 'skip']
            if runs:
                verdict[name] = ('run', 'after %s runs' % runs[0])
                continue
            try:
                action, reason, key, parts, inputs, outputs = self.decide(job)
            except InputError as e:
                verdict[name] = ('run', 'it will fail: %s' % e)
                continue
            verdict[name] = (action, reason)
            if action == 'skip':
                self.depstate[name] = self.dep_state(job, key, outputs)
        self.depstate = {}
        return verdict

    def list(self):
        verdict = self.predict()
        width = max([len(n) for n in self.order] + [4])
        for name in self.order:
            action, reason = verdict[name]
            say('%-4s  %-*s  %s' % (action, width, name, reason))
        runs = sum(1 for n in self.order if verdict[n][0] == 'run')
        say('suite: %d jobs: %d would run, %d unchanged since a passing run'
            % (len(self.order), runs, len(self.order) - runs))

    # Running.

    def expected(self, name):
        if name in self.times:
            return float(self.times[name])
        return float(self.jobs[name].est)

    def need(self, name):
        job = self.jobs[name]
        return min(job.cpu, self.cpu_budget), min(job.mem, self.mem_budget)

    def prepare(self):
        verdict = self.predict()
        self.crit = {}
        for name in reversed(self.order):
            own = 0.0 if verdict[name][0] == 'skip' else self.expected(name)
            self.crit[name] = own + max(
                [self.crit[d] for d in self.dependants[name]] + [0.0])
        self.state = dict((n, WAITING) for n in self.order)
        self.info = dict((n, {}) for n in self.order)
        self.depstate = {}
        self.built = {}
        self.tainted = {}
        self.running = {}
        self.ready = []
        self.signalled = None
        self.hurry = False
        self.started = time.monotonic()

    def on_signal(self, signum, frame):
        if self.signalled is None:
            self.signalled = signum
        else:
            self.hurry = True

    def run(self):
        self.prepare()
        for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            signal.signal(sig, self.on_signal)
        say('suite: %d jobs; at most %d cores and %d MB at once'
            % (len(self.order), self.cpu_budget, self.mem_budget))
        try:
            self.loop()
            if self.signalled is None:
                self.verify_outputs()
        finally:
            if self.running:
                self.stop_all()
            self.save()
        return self.summary()

    def loop(self):
        """Runs until every selected job is done.  When nothing is running
        and nothing is ready after resolve, every job is done, since the
        first waiting job in topological order has all its deps done."""
        last_report = time.monotonic()
        while self.signalled is None:
            self.resolve()
            self.start_ready()
            if not self.running:
                self.resolve()
                if self.ready:
                    continue
                break
            if not self.poll():
                time.sleep(0.05)
            if self.args.verbose and time.monotonic() - last_report > 60:
                last_report = time.monotonic()
                say('suite: running %s' % ', '.join(sorted(self.running)))

    def resolve(self):
        """Moves each waiting job whose deps are done to skipped, ready,
        failed or not run."""
        for name in self.order:
            if self.state[name] != WAITING:
                continue
            job = self.jobs[name]
            bad = [d for d in job.deps if self.state[d] in BAD]
            if bad:
                self.state[name] = NOTRUN
                self.info[name]['message'] = 'its dep %s %s' % (
                    bad[0], 'failed' if self.state[bad[0]] == FAILED
                    else 'was not run')
                continue
            if any(self.state[d] not in OK for d in job.deps):
                continue
            tainted = [b for b in self.tainted if b in self.ancestors[name]]
            if tainted:
                self.state[name] = NOTRUN
                self.info[name]['message'] = self.tainted[tainted[0]]
                continue
            try:
                action, reason, key, parts, inputs, outputs = self.decide(job)
            except InputError as e:
                self.fail(name, str(e))
                continue
            self.info[name]['reason'] = reason
            if action == 'skip':
                self.state[name] = SKIPPED
                self.depstate[name] = self.dep_state(job, key, outputs)
                if job.kind == 'build':
                    self.built[name] = outputs
                if self.args.verbose:
                    say('skip   %s  (%s)' % (name, reason))
            else:
                self.state[name] = READY
                self.ready.append(name)

    def start_ready(self):
        """Starts ready jobs, longest critical path first, within the
        budgets.  When the first job in that order does not fit, a later
        job starts only if it is expected to end before enough resources
        are free for the first, or if it fits in what the first leaves
        free then."""
        if not self.ready:
            return
        now = time.monotonic()
        free_cpu = self.cpu_budget - sum(r['cpu'] for r in
                                         self.running.values())
        free_mem = self.mem_budget - sum(r['mem'] for r in
                                         self.running.values())
        self.ready.sort(key=lambda n: (-self.crit[n], n))
        shadow = None
        for name in list(self.ready):
            cpu, mem = self.need(name)
            fits = cpu <= free_cpu and mem <= free_mem
            if shadow is None:
                if fits:
                    if self.start(name, cpu, mem):
                        free_cpu -= cpu
                        free_mem -= mem
                    continue
                shadow = self.shadow(cpu, mem, free_cpu, free_mem, now)
                continue
            if not fits:
                continue
            until, extra_cpu, extra_mem = shadow
            if now + self.expected(name) <= until:
                if self.start(name, cpu, mem):
                    free_cpu -= cpu
                    free_mem -= mem
            elif cpu <= extra_cpu and mem <= extra_mem:
                if self.start(name, cpu, mem):
                    free_cpu -= cpu
                    free_mem -= mem
                    shadow = (until, extra_cpu - cpu, extra_mem - mem)

    def shadow(self, cpu, mem, free_cpu, free_mem, now):
        """When a job that needs cpu cores and mem MB could start, as the
        running jobs end at their expected times, and what would be left
        free then."""
        ends = sorted((max(r['start'] + self.expected(n), now + 1.0),
                       r['cpu'], r['mem'])
                      for n, r in self.running.items())
        for end, c, m in ends:
            free_cpu += c
            free_mem += m
            if cpu <= free_cpu and mem <= free_mem:
                return end, free_cpu - cpu, free_mem - mem
        return float('inf'), 0, 0

    def start(self, name, cpu, mem):
        """Starts a ready job; returns whether it is running."""
        self.ready.remove(name)
        job = self.jobs[name]
        try:
            key, parts, inputs = self.key(job)
        except InputError as e:
            self.fail(name, str(e))
            return False
        fresh = None
        if job.kind == 'build':
            fresh = self.fresh(job, parts, inputs)
        remove(self.record_path(name))
        self.records.pop(name, None)
        if fresh is not None:
            self.info[name]['fresh'] = fresh
            try:
                self.remove_outputs(job)
            except OSError as e:
                self.fail(name, 'cannot remove its outputs: %s' % e)
                return False
        scratch = os.path.join(self.out, 'scratch', name)
        remove_tree(scratch)
        if os.path.lexists(scratch):
            self.fail(name, 'cannot empty its scratch directory %s'
                      % os.path.relpath(scratch, ROOT))
            return False
        os.makedirs(os.path.join(scratch, 'tmp'))
        env = dict(self.env)
        env.update(job.env or {})
        env['BOYMOO_SUITE'] = '1'
        env['BOYMOO_SCRATCH'] = '%s/scratch/%s/' % (OUT, name)
        if fresh is not None:
            env['BOYMOO_FRESH'] = '1'
        env['TMPDIR'] = os.path.join(scratch, 'tmp') + '/'
        log_path = os.path.join(self.out, 'logs', name + '.log')
        log = open(log_path, 'wb')
        try:
            process = subprocess.Popen(
                list(job.run), cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
                close_fds=True)
        except OSError as e:
            log.write(('suite: cannot start %s: %s\n'
                       % (' '.join(job.run), e)).encode())
            log.close()
            self.fail(name, 'cannot start: %s' % e)
            return False
        now = time.monotonic()
        self.running[name] = {
            'process': process, 'pid': process.pid, 'start': now,
            'deadline': now + job.timeout, 'term_at': None,
            'timed_out': False, 'log': log, 'cpu': cpu, 'mem': mem,
            'key': key, 'parts': parts, 'inputs': inputs}
        self.state[name] = RUNNING
        self.info[name]['start'] = now - self.started
        self.write_running()
        if self.args.verbose:
            say('start  %s  (%s%s)' % (
                name, self.info[name].get('reason'),
                '; from nothing: %s' % fresh if fresh is not None else ''))
        return True

    def write_running(self):
        write_json(os.path.join(self.out, 'running.json'),
                   dict((str(r['pid']), list(self.jobs[n].run))
                        for n, r in self.running.items()))

    def reap(self, r, block=False):
        """The wait status of a job's leader if it has ended, else None.
        Every process of the leader's session is killed while the leader
        is still unreaped, so that no process the job left behind
        survives, even in a process group of its own, and the number of
        the session cannot have been reused."""
        pid = r['pid']
        if HAVE_WAITID:
            flags = os.WEXITED | os.WNOWAIT | (0 if block else os.WNOHANG)
            try:
                info = os.waitid(os.P_PID, pid, flags)
            except ChildProcessError:
                info = True
            if info is None:
                return None
            kill_job_hard(pid)
            try:
                _, status = os.waitpid(pid, 0)
            except ChildProcessError:
                status = LOST
        else:
            try:
                done, status = os.waitpid(pid, 0 if block else os.WNOHANG)
            except ChildProcessError:
                done, status = pid, LOST
            if done == 0:
                return None
            kill_job_hard(pid)
        r['process'].returncode = exit_code(status)
        return status

    def poll(self):
        """Ends the jobs that have ended, and stops those past their
        timeout.  Returns whether any job ended."""
        ended = False
        for name in sorted(self.running):
            r = self.running[name]
            status = self.reap(r)
            if status is not None:
                del self.running[name]
                self.write_running()
                self.finish(name, r, status)
                ended = True
                continue
            now = time.monotonic()
            if r['term_at'] is None and now >= r['deadline']:
                r['timed_out'] = True
                r['term_at'] = now
                kill_job(r['pid'], signal.SIGTERM)
            elif r['term_at'] is not None and now >= r['term_at'] + GRACE:
                kill_job(r['pid'], signal.SIGKILL)
        return ended

    def fail(self, name, message):
        self.state[name] = FAILED
        self.info[name]['message'] = message
        if name in self.ready:
            self.ready.remove(name)
        say('FAIL   %s  (%s)' % (name, message))

    def finish(self, name, r, status):
        r['log'].close()
        job = self.jobs[name]
        seconds = time.monotonic() - r['start']
        self.info[name]['seconds'] = round(seconds, 2)
        self.info[name]['end'] = time.monotonic() - self.started
        code = exit_code(status)
        if r['timed_out']:
            self.fail(name, 'timed out after %d s' % job.timeout)
            return
        if code != 0:
            self.fail(name, '%s after %.1f s' % (describe_exit(code), seconds))
            return
        self.times[name] = round(seconds, 2)
        outputs = None
        if job.kind == 'build':
            outputs = self.outputs(job)
            missing = [p for p in job.outputs
                       if outputs.get(p, 0) is None]
            if missing:
                self.fail(name, 'it did not write its output %s' % missing[0])
                return
        for build, path in self.changed_outputs(self.ancestors[name]):
            self.fail(name, 'the output %s of %s changed while it ran'
                      % (path, build))
            self.taint(build, 'the output %s of %s changed during the run, '
                       'while %s ran' % (path, build, name))
        if self.state[name] == FAILED:
            return
        tainted = [b for b in self.tainted if b in self.ancestors[name]]
        if tainted:
            self.fail(name, 'not recorded: %s' % self.tainted[tainted[0]])
            return
        try:
            after = self.key(job)[0]
        except InputError:
            after = None
        self.depstate[name] = self.dep_state(job, r['key'], outputs)
        if outputs is not None:
            self.built[name] = outputs
        if after != r['key']:
            self.state[name] = CHANGED
            self.info[name]['message'] = (
                'it passed, but its inputs changed while it ran, so the pass '
                'is not recorded')
            say('pass   %s  (%.1f s; not recorded: its inputs changed while '
                'it ran)' % (name, seconds))
            return
        record = {'key': r['key'], 'parts': r['parts'], 'inputs': r['inputs'],
                  'seconds': round(seconds, 2),
                  'when': time.strftime('%Y-%m-%dT%H:%M:%S%z')}
        if outputs is not None:
            record['outputs'] = outputs
            record['dep_outputs'] = self.dep_outputs(job)
        write_json(self.record_path(name), record)
        self.records[name] = record
        self.state[name] = PASSED
        say('pass   %s  (%.1f s)' % (name, seconds))

    def changed_outputs(self, names):
        """The builds among names, done in this run, whose outputs are no
        longer as they were when they were built or found unchanged, each
        with one changed path."""
        found = []
        for build in sorted(names):
            if build not in self.built or build in self.tainted:
                continue
            now = self.outputs(self.jobs[build])
            then = self.built[build]
            changed = sorted(p for p in set(now) | set(then)
                             if now.get(p, 0) != then.get(p, 0))
            if changed:
                found.append((build, changed[0]))
        return found

    def taint(self, build, message):
        """A build's outputs changed after it was done: its record and the
        records of every job of this run that depends on it are removed,
        and those jobs fail."""
        if build in self.tainted:
            return
        self.tainted[build] = message
        remove(self.record_path(build))
        self.records.pop(build, None)
        if self.state[build] != FAILED:
            self.state[build] = FAILED
            self.info[build]['message'] = message
            say('FAIL   %s  (%s)' % (build, message))
        for name in self.order:
            if build in self.ancestors[name] and \
                    self.state[name] in (PASSED, CHANGED):
                remove(self.record_path(name))
                self.records.pop(name, None)
                self.state[name] = FAILED
                self.info[name]['message'] = 'not recorded: ' + message
                say('FAIL   %s  (not recorded: %s)' % (name, message))

    def verify_outputs(self):
        """At the end of a run, every build's outputs must still be as
        they were when it was done."""
        for build, path in self.changed_outputs(list(self.built)):
            self.taint(build, 'its output %s changed during the run, after '
                       'it was done' % path)

    def stop_all(self):
        """Stops every running job: SIGTERM to each process group, then,
        after GRACE seconds or a second signal, SIGKILL."""
        say('suite: stopping %d running jobs' % len(self.running))
        for r in self.running.values():
            kill_job(r['pid'], signal.SIGTERM)
        deadline = time.monotonic() + GRACE
        give_up = deadline + 30
        while self.running:
            for name in sorted(self.running):
                r = self.running[name]
                status = self.reap(r)
                if status is not None:
                    r['log'].close()
                    del self.running[name]
                    self.state[name] = INTERRUPTED
                    self.info[name]['message'] = 'stopped when the suite ' \
                        'was interrupted'
            if not self.running:
                break
            now = time.monotonic()
            if self.hurry or now > deadline:
                for r in self.running.values():
                    kill_job(r['pid'], signal.SIGKILL)
            if now > give_up:
                say('suite: these processes would not end: %s'
                    % ', '.join(str(r['pid'])
                                for r in self.running.values()))
                break
            time.sleep(0.05)
        self.write_running()

    def save(self):
        self.hasher.save()
        write_json(os.path.join(self.out, 'times.json'), self.times)

    def critical_path(self):
        """The chain of jobs that ran in this run and ended last: from the
        job that ended last, back through the dep of each that ended
        last."""
        ran = [n for n in self.order if 'end' in self.info[n]]
        if not ran:
            return []
        chain = [max(ran, key=lambda n: self.info[n]['end'])]
        while True:
            deps = [d for d in self.jobs[chain[-1]].deps
                    if 'end' in self.info[d]]
            if not deps:
                break
            chain.append(max(deps, key=lambda n: self.info[n]['end']))
        chain.reverse()
        return chain

    def summary(self):
        wall = time.monotonic() - self.began
        if self.signalled is not None:
            for name in self.order:
                if self.state[name] in (WAITING, READY):
                    self.state[name] = NOTRUN
                    self.info[name]['message'] = 'the suite was interrupted'
        bad = [n for n in self.order
               if self.state[n] in (FAILED, CHANGED, INTERRUPTED, NOTRUN)]
        chain = self.critical_path()
        write_json(os.path.join(self.out, 'last-run.json'), {
            'wall': round(wall, 2),
            'critical path': chain,
            'jobs': dict((n, dict(self.info[n], state=self.state[n]))
                         for n in self.order)})
        if bad:
            say()
            width = max(len(n) for n in bad)
            for name in bad:
                label = {FAILED: 'FAIL', CHANGED: 'FAIL',
                         INTERRUPTED: 'STOPPED', NOTRUN: 'NOT RUN'}[
                             self.state[name]]
                say('%-7s  %-*s  %s' % (label, width, name,
                                        self.info[name].get('message', '')))
            for name in bad:
                if self.state[name] not in (FAILED, INTERRUPTED):
                    continue
                path = os.path.join(OUT, 'logs', name + '.log')
                tail = self.tail(os.path.join(ROOT, path))
                if tail is None:
                    continue
                say()
                say('--- the last lines of %s' % path)
                for line in tail:
                    say(line)
        if self.args.verbose and chain:
            say()
            say('suite: critical path of this run:')
            for name in chain:
                say('  %-*s  started at %.1f s, took %.1f s'
                    % (max(len(n) for n in chain), name,
                       self.info[name].get('start', 0.0),
                       self.info[name].get('seconds', 0.0)))
        counts = dict((s, sum(1 for n in self.order if self.state[n] == s))
                      for s in (PASSED, SKIPPED, FAILED, CHANGED, NOTRUN,
                                INTERRUPTED))
        say()
        say('suite: %d passed, %d unchanged since a passing run, %d failed, '
            '%d not run' % (counts[PASSED], counts[SKIPPED],
                            counts[FAILED] + counts[CHANGED]
                            + counts[INTERRUPTED], counts[NOTRUN]))
        say('suite: wall time %.1f s' % wall)
        if self.signalled is not None:
            say('suite: interrupted')
            say('suite: failed')
            return 130
        if bad:
            say('suite: failed')
            return 1
        say('suite: all passed')
        return 0

    @staticmethod
    def tail(path):
        try:
            with open(path, 'rb') as f:
                f.seek(0, os.SEEK_END)
                size = f.tell()
                f.seek(max(0, size - 16384))
                text = f.read().decode('utf-8', 'replace')
        except OSError:
            return None
        lines = text.splitlines()
        return lines[-TAIL:] if lines else None


def parse(argv):
    parser = argparse.ArgumentParser(
        prog='sh test.sh',
        description='Runs the commit suite of the repository: every job '
        'of suite/jobs/*.py whose key is not recorded as passing.')
    parser.add_argument('--all', action='store_true',
                        help='run every selected job, ignoring the records '
                        'of passing runs')
    parser.add_argument('--jobs', type=int, metavar='N',
                        help='use at most N cores at once (default: every '
                        'core)')
    parser.add_argument('--mem', type=int, metavar='MB',
                        help='use at most MB megabytes at once (default: '
                        '75%% of physical memory, at most 12000)')
    parser.add_argument('--list', action='store_true',
                        help='print the jobs and whether each would run, '
                        'and run nothing')
    parser.add_argument('--only', action='append', default=[],
                        metavar='PATTERN',
                        help='run only the jobs that PATTERN matches, and '
                        'their deps; may be given more than once')
    parser.add_argument('--keep-going', action='store_true',
                        help='after a failure, run every job that does not '
                        'depend on it (always so)')
    parser.add_argument('--verbose', action='store_true',
                        help='also print each job started and skipped, and '
                        'the critical path')
    args = parser.parse_args(argv)
    if args.jobs is not None and args.jobs < 1:
        parser.error('--jobs must be at least 1')
    if args.mem is not None and args.mem < 1:
        parser.error('--mem must be at least 1')
    return args


def main(argv):
    sys.modules.setdefault('suite', sys.modules[__name__])
    args = parse(argv)
    os.chdir(ROOT)
    suite = Suite(args)
    try:
        if args.list:
            locked = suite.lock(wait=False)
            suite.load()
            suite.list()
            if locked:
                suite.hasher.save()
            return 0
        suite.lock(wait=True)
        suite.began = time.monotonic()
        suite.recover()
        suite.load()
        return suite.run()
    except SuiteError as e:
        for line in str(e).splitlines():
            say('suite: %s' % line)
        say('suite: failed')
        return 2
    except KeyboardInterrupt:
        say('suite: interrupted')
        return 130


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
