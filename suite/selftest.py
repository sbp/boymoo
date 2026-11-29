#!/usr/bin/env python3
# The tests of the commit suite's core, suite/suite.py.  From the root of the
# repository:
#
#   python3 suite/selftest.py [TEST]...
#
# or, as the job suite.selftest of the suite, sh test.sh --only suite.  Each
# test makes a small repository of its own, with git, a copy of
# suite/suite.py and a file of tiny jobs, runs the suite there and checks
# what it ran, skipped, recorded and printed.  The repositories are made
# under BOYMOO_SCRATCH when the suite runs this script, and otherwise in a
# temporary directory that is removed at the end.  It prints one line for
# each test and ends with "selftest: all passed" and status 0, or
# "selftest: failed" and status 1.

import sys

sys.dont_write_bytecode = True

import json  # noqa: E402
import os  # noqa: E402
import shutil  # noqa: E402
import signal  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import time  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SUITE = os.path.join(HERE, 'suite.py')
PYTHON = sys.executable
SLEEPER = 'import time\ntime.sleep(300)'


class Failure(Exception):
    pass


def check(condition, message):
    if not condition:
        raise Failure(message)


class Sandbox(object):
    """A repository of its own with a copy of suite/suite.py."""

    def __init__(self, base, name):
        self.root = os.path.join(base, name)
        shutil.rmtree(self.root, ignore_errors=True)
        os.makedirs(os.path.join(self.root, 'suite', 'jobs'))
        shutil.copyfile(SUITE, os.path.join(self.root, 'suite', 'suite.py'))
        self.write('.gitignore', 'build/\n')
        subprocess.run(['git', 'init', '-q', self.root], check=True)
        self.env = dict(os.environ)
        self.output = ''

    def path(self, rel):
        return os.path.join(self.root, rel)

    def write(self, rel, text):
        full = self.path(rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, 'w') as f:
            f.write(text)

    def read(self, rel):
        with open(self.path(rel)) as f:
            return f.read()

    def jobs(self, body, name='t'):
        """Writes suite/jobs/NAME.py, whose jobs(ctx) returns the list
        that body, a Python expression, gives."""
        self.write('suite/jobs/%s.py' % name,
                   'from suite import Job\n\n\ndef jobs(ctx):\n'
                   '    return %s\n' % body)

    def run(self, *args, timeout=120):
        last = self.path('build/suite/last-run.json')
        if os.path.exists(last):
            os.unlink(last)
        done = subprocess.run([PYTHON, 'suite/suite.py'] + list(args),
                              cwd=self.root, env=self.env,
                              stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=timeout)
        self.output = done.stdout.decode('utf-8', 'replace')
        return done.returncode

    def start(self, *args):
        return subprocess.Popen([PYTHON, 'suite/suite.py'] + list(args),
                                cwd=self.root, env=self.env,
                                stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)

    def last(self):
        with open(self.path('build/suite/last-run.json')) as f:
            return json.load(f)

    def states(self):
        return dict((n, j['state']) for n, j in self.last()['jobs'].items())

    def expect(self, code, states, *args):
        """Runs the suite with args and checks its status and the state of
        each job, given as a dict or as one state for every job."""
        got = self.run(*args)
        check(os.path.exists(self.path('build/suite/last-run.json')),
              'suite %s: status %d, and it ran nothing:\n%s'
              % (' '.join(args), got, self.output))
        found = self.states()
        if isinstance(states, str):
            states = dict((n, states) for n in found)
        check(got == code and found == states,
              'suite %s: expected status %d and %s, got status %d and %s\n%s'
              % (' '.join(args), code, states, got, found, self.output))


def token():
    return 'suite-selftest-%d-%d' % (os.getpid(), time.time_ns())


def processes(mark):
    done = subprocess.run(['pgrep', '-f', mark], stdout=subprocess.PIPE)
    return done.stdout.split()


def no_processes(mark, wait=10.0):
    end = time.monotonic() + wait
    while processes(mark):
        if time.monotonic() > end:
            return False
        time.sleep(0.1)
    return True


def sleeper(mark):
    """A shell command that runs a process carrying mark for 300 s."""
    return '%s -c "%s" %s' % (PYTHON, SLEEPER.replace('\n', '; '), mark)


def escaper(mark):
    """A shell command that runs a process carrying mark for 300 s in a
    process group of its own, as GNU timeout puts itself."""
    return ('%s -c "import os, time; os.setpgid(0, 0); time.sleep(300)" %s'
            % (PYTHON, mark))


def test_rerun(base):
    """An identical rerun skips everything; --all runs everything; a
    change to an input reruns the job and its dependants and nothing else,
    whether the file is changed, added or deleted, and even if its size
    and modification time are kept; a build that writes the same bytes
    again leaves its dependants skipped."""
    s = Sandbox(base, 'rerun')
    s.write('src/a.txt', 'one\n')
    s.write('src/a2.txt', 'two\n')
    s.write('src/d/x.txt', 'xxxx\n')
    s.write('src/note.txt', 'not read\n')
    s.jobs('''[
        Job('b', ['sh', '-c', 'mkdir -p build/b && cat src/a.txt src/a2.txt'
                  ' > build/b/out'], 'build',
            inputs=['src/a.txt', 'src/a2.txt', 'src/note.txt'],
            outputs=['build/b']),
        Job('c', ['grep', '-q', 'two', 'build/b/out'], 'check', deps=['b']),
        Job('d', ['sh', '-c', 'cat src/d/*'], 'check', inputs=['src/d']),
        Job('e', ['true'], 'check', deps=['c']),
    ]''')
    s.expect(0, 'passed')
    check('suite: all passed' in s.output, s.output)
    s.expect(0, 'skipped')
    check('suite: 0 passed, 4 unchanged since a passing run, 0 failed, '
          '0 not run' in s.output, s.output)
    s.expect(0, 'passed', '--all')
    s.write('src/d/x.txt', 'yyyy\n')
    s.expect(0, {'b': 'skipped', 'c': 'skipped', 'd': 'passed',
                 'e': 'skipped'})
    check('input changed: src/d/x.txt' in json.dumps(s.last()), s.last())
    s.write('src/d/new.txt', 'new\n')
    s.expect(0, {'b': 'skipped', 'c': 'skipped', 'd': 'passed',
                 'e': 'skipped'})
    os.unlink(s.path('src/d/new.txt'))
    s.expect(0, {'b': 'skipped', 'c': 'skipped', 'd': 'passed',
                 'e': 'skipped'})
    s.write('src/a2.txt', 'two too\n')
    s.expect(0, {'b': 'passed', 'c': 'passed', 'd': 'skipped',
                 'e': 'passed'})
    jobs = s.last()['jobs']
    check(jobs['c']['reason'] == 'the dep b changed'
          and jobs['e']['reason'] == 'the dep c changed', jobs)
    # A build that runs again and writes the same bytes leaves the jobs
    # after it skipped.
    s.write('src/note.txt', 'still not read\n')
    s.expect(0, {'b': 'passed', 'c': 'skipped', 'd': 'skipped',
                 'e': 'skipped'})
    # Once the files are old enough for their hashes to be cached, a change
    # that keeps the size and the modification time is still seen.
    time.sleep(2.2)
    s.expect(0, 'skipped')
    before = os.stat(s.path('src/d/x.txt'))
    s.write('src/d/x.txt', 'zzzz\n')
    os.utime(s.path('src/d/x.txt'), ns=(before.st_atime_ns,
                                        before.st_mtime_ns))
    after = os.stat(s.path('src/d/x.txt'))
    check(after.st_size == before.st_size
          and after.st_mtime_ns == before.st_mtime_ns, 'utime')
    s.expect(0, {'b': 'skipped', 'c': 'skipped', 'd': 'passed',
                 'e': 'skipped'})
    # --list runs nothing and says what would run.
    s.write('src/d/x.txt', 'wwww\n')
    logs = os.stat(s.path('build/suite/logs/d.log')).st_mtime_ns
    check(s.run('--list') == 0, s.output)
    lines = dict((line.split()[1], line.split()[0])
                 for line in s.output.splitlines()
                 if line.split()[:1] in (['run'], ['skip']))
    check(lines == {'b': 'skip', 'c': 'skip', 'd': 'run', 'e': 'skip'},
          s.output)
    check(os.stat(s.path('build/suite/logs/d.log')).st_mtime_ns == logs,
          '--list ran d')


def test_sourced(base):
    """A file that an input shell script sources, directly or through
    another sourced file, is an input too."""
    s = Sandbox(base, 'sourced')
    s.write('run.sh', '. lib/one.sh\none\n')
    s.write('lib/one.sh', '. lib/two.sh\none() {\n  two\n}\n')
    s.write('lib/two.sh', 'two() {\n  echo two\n}\n')
    s.jobs("[Job('s', ['sh', 'run.sh'], 'check', inputs=['run.sh']), "
           "Job('t', ['true'], 'check')]")
    s.expect(0, 'passed')
    s.write('lib/two.sh', 'two() {\n  echo two, changed\n}\n')
    s.expect(0, {'s': 'passed', 't': 'skipped'})
    check(s.last()['jobs']['s']['reason'] == 'input changed: lib/two.sh',
          s.last())
    s.expect(0, 'skipped')


def test_shared(base):
    """Only a build's shared outputs enter the keys of the jobs after it:
    a build that writes the same shared bytes and a different private
    file leaves them skipped, and a job may not read a private output."""
    s = Sandbox(base, 'shared')
    s.write('src/a.txt', 'one\n')
    s.write('src/note.txt', 'not read\n')
    build = ("Job('b', ['sh', '-c', 'mkdir -p build/b && cp src/a.txt build/b/out"
             " && echo $$ > build/b/stamp && cat src/note.txt > /dev/null'],"
             " 'build', inputs=['src/a.txt', 'src/note.txt'], outputs=['build/b'],"
             " shared=%s)")
    check_job = "Job('c', ['cat', 'build/b/out'], 'check', deps=['b'])"
    s.jobs('[%s, %s]' % (build % "['build/b/out']", check_job))
    s.expect(0, 'passed')
    s.write('src/note.txt', 'still not read\n')
    s.expect(0, {'b': 'passed', 'c': 'skipped'})
    s.write('src/a.txt', 'two\n')
    s.expect(0, {'b': 'passed', 'c': 'passed'})
    s.jobs('[%s, %s]' % (build % 'None', check_job))
    s.expect(0, {'b': 'passed', 'c': 'passed'})
    s.write('src/note.txt', 'not read again\n')
    s.expect(0, {'b': 'passed', 'c': 'passed'})
    s.jobs("[%s, Job('d', ['cat', 'build/b/stamp'], 'check', deps=['b'], "
           "inputs=['build/b/stamp'])]" % (build % "['build/b/out']"))
    check(s.run() == 2 and 'which b does not share' in s.output, s.output)
    s.jobs("[%s]" % (build % "['build/c']"))
    check(s.run() == 2 and "shared output 'build/c' is not among its outputs"
          in s.output, s.output)


def test_outputs(base):
    """A build whose output was changed, added to or removed runs again,
    from nothing; a check that depends on it runs again only if the build
    writes something different."""
    s = Sandbox(base, 'outputs')
    s.write('src/a.txt', 'one\n')
    s.jobs('''[
        Job('b', ['sh', '-c', 'mkdir -p build/b/sub && cp src/a.txt build/b/out'
                  ' && cp src/a.txt build/b/sub/out'], 'build',
            inputs=['src/a.txt'], outputs=['build/b']),
        Job('c', ['cmp', 'src/a.txt', 'build/b/out'], 'check', deps=['b'],
            inputs=['src/a.txt']),
    ]''')
    s.expect(0, 'passed')
    s.write('build/b/out', 'tampered\n')
    s.expect(0, {'b': 'passed', 'c': 'skipped'})
    check(s.last()['jobs']['b']['reason'] == 'output changed: build/b/out',
          s.last())
    shutil.rmtree(s.path('build/b'))
    s.expect(0, {'b': 'passed', 'c': 'skipped'})
    s.write('build/b/extra', 'more\n')
    s.expect(0, {'b': 'passed', 'c': 'skipped'})
    check(not os.path.exists(s.path('build/b/extra')),
          'a build from nothing kept a file it did not write')
    s.expect(0, 'skipped')
    # A build that does not write a declared output fails.
    s.jobs('''[
        Job('b', ['true'], 'build', outputs=['build/never']),
    ]''')
    s.expect(1, {'b': 'failed'})
    check('did not write its output build/never' in s.output, s.output)


def test_failure(base):
    """A failing job stops only its dependants; every other job runs; the
    summary names each failed job and job not run, with the tail of the
    failing log; a failure is never recorded."""
    s = Sandbox(base, 'failure')
    s.jobs('''[
        Job('f', ['sh', '-c', 'echo the-reason-it-broke; exit 3'], 'check'),
        Job('g', ['true'], 'check', deps=['f']),
        Job('h', ['true'], 'check', deps=['g']),
        Job('i', ['sleep', '0.3'], 'check'),
        Job('j', ['true'], 'check', deps=['i']),
    ]''')
    states = {'f': 'failed', 'g': 'not run', 'h': 'not run', 'i': 'passed',
              'j': 'passed'}
    s.expect(1, states)
    for text in ('the-reason-it-broke', 'exit status 3',
                 'its dep f failed', 'its dep g was not run',
                 'suite: 2 passed, 0 unchanged since a passing run, 1 failed,'
                 ' 2 not run', 'suite: wall time'):
        check(text in s.output, 'missing %r in\n%s' % (text, s.output))
    check(s.output.rstrip().endswith('suite: failed'), s.output)
    s.expect(1, {'f': 'failed', 'g': 'not run', 'h': 'not run',
                 'i': 'skipped', 'j': 'skipped'})


def test_budgets(base):
    """The sum of the cores and of the memory of the running jobs never
    exceeds the budgets, which are used; a job that asks for more than a
    budget runs alone."""
    s = Sandbox(base, 'budgets')
    record = ("import os, time\n"
              "p = os.environ['BOYMOO_SCRATCH'] + 't'\n"
              "open(p, 'w').write(repr(time.time()) + chr(10))\n"
              "time.sleep(0.4)\n"
              "open(p, 'a').write(repr(time.time()) + chr(10))\n")
    shapes = [(1, 100), (2, 300), (3, 200), (1, 700), (2, 500), (1, 400),
              (3, 100), (1, 250), (2, 250), (1, 600), (4, 300), (1, 100),
              (6, 1500)]
    s.jobs('[%s]' % ', '.join(
        'Job(%r, [%r, "-c", %r], "check", cpu=%d, mem=%d, est=0.4)'
        % ('j%02d' % i, PYTHON, record, cpu, mem)
        for i, (cpu, mem) in enumerate(shapes)))
    s.expect(0, 'passed', '--jobs', '4', '--mem', '1000')
    spans = []
    for i, (cpu, mem) in enumerate(shapes):
        lines = s.read('build/suite/scratch/j%02d/t' % i).split()
        spans.append((float(lines[0]), float(lines[1]), min(cpu, 4),
                      min(mem, 1000), i))
    most_cpu = 0
    for start, _, _, _, i in spans:
        live = [sp for sp in spans if sp[0] <= start < sp[1]]
        cpu = sum(sp[2] for sp in live)
        mem = sum(sp[3] for sp in live)
        check(cpu <= 4 and mem <= 1000,
              'at the start of j%02d: %d cores, %d MB' % (i, cpu, mem))
        most_cpu = max(most_cpu, cpu)
        if shapes[i][0] > 4:
            check(len(live) == 1, 'j%02d did not run alone' % i)
    check(most_cpu >= 3, 'the budget of cores was not used: %d' % most_cpu)


def test_order(base):
    """With one core, the job with the longest critical path starts
    first."""
    s = Sandbox(base, 'order')
    s.jobs('''[
        Job('y1', ['true'], 'check', est=1),
        Job('y2', ['true'], 'check', est=1),
        Job('x1', ['true'], 'check', est=5),
        Job('x2', ['true'], 'check', est=5, deps=['x1']),
        Job('x3', ['true'], 'check', est=5, deps=['x2']),
        Job('y3', ['true'], 'check', est=12),
    ]''')
    s.expect(0, 'passed', '--jobs', '1')
    jobs = s.last()['jobs']
    order = sorted(jobs, key=lambda n: jobs[n]['start'])
    check(order == ['x1', 'y3', 'x2', 'x3', 'y1', 'y2'], order)


def test_config(base):
    """Faults in the definitions of jobs stop the suite before it runs
    anything, with status 2."""
    cases = [
        ('duplicate', "[Job('a', ['true'], 'check'), "
         "Job('a', ['true'], 'check')]", 'defined twice'),
        ('unknown', "[Job('a', ['true'], 'check', deps=['nothing'])]",
         'unknown dep nothing'),
        ('cycle', "[Job('a', ['true'], 'check', deps=['b']), "
         "Job('b', ['true'], 'check', deps=['a'])]",
         'cycle of deps: a -> b -> a'),
        ('overlap', "[Job('a', ['true'], 'build', outputs=['build/x']), "
         "Job('b', ['true'], 'build', outputs=['build/x/y'])]", 'overlap'),
        ('undeclared', "[Job('a', ['true'], 'build', outputs=['build/x']), "
         "Job('b', ['true'], 'check', inputs=['build/x/f'])]",
         'not among its deps'),
        ('missing', "[Job('a', ['true'], 'check', inputs=['src/none'])]",
         'input src/none names no file'),
        ('outputs', "[Job('a', ['true'], 'check', outputs=['build/x'])]",
         'a check has no outputs'),
        ('tool', "[Job('a', ['true'], 'check', tools=['lisp'])]",
         "unknown tool 'lisp'"),
        ('string', "[Job('a', ['true'], 'check', inputs='src')]",
         'inputs must be a list of strings'),
        ('absolute', "[Job('a', ['true'], 'check', inputs=['/etc/hosts'])]",
         'not a relative path inside the repository'),
        ('outside', "[Job('a', ['true'], 'check', inputs=['../x'])]",
         'not a relative path inside the repository'),
        ('raises', "[1 / 0]", 'failed to load'),
        ('script', "[Job('a', ['sh', 'suite/suite.py'], 'check')]",
         'its command names suite/suite.py, which is not among its inputs'),
    ]
    for name, body, text in cases:
        s = Sandbox(base, 'config-' + name)
        s.jobs(body)
        got = s.run()
        check(got == 2 and text in s.output,
              '%s: expected status 2 and %r, got %d:\n%s'
              % (name, text, got, s.output))
        check(not os.path.exists(s.path('build/suite/last-run.json')),
              '%s: the suite ran' % name)
    s = Sandbox(base, 'config-only')
    s.jobs("[Job('a', ['true'], 'check')]")
    check(s.run('--only', 'b') == 2 and 'no job matches b' in s.output,
          s.output)


def test_only(base):
    """--only runs the jobs it matches and their deps, and no other."""
    s = Sandbox(base, 'only')
    s.jobs('''[
        Job('p.a', ['true'], 'check'),
        Job('p.b', ['true'], 'check', deps=['q.c']),
        Job('q.c', ['true'], 'check'),
        Job('q.d', ['true'], 'check'),
        Job('pp', ['true'], 'check'),
    ]''')
    s.expect(0, {'p.b': 'passed', 'q.c': 'passed'}, '--only', 'p.b')
    s.expect(0, {'p.a': 'passed', 'p.b': 'skipped', 'q.c': 'skipped'},
             '--only', 'p')
    s.expect(0, {'p.a': 'skipped', 'p.b': 'skipped', 'q.c': 'skipped',
                 'q.d': 'passed'}, '--only', 'p.', '--only', 'q.*')


def test_interrupt(base):
    """SIGINT, SIGTERM or SIGHUP to the suite stops every job and every
    process it started, even in a process group of its own, records
    nothing for them, and ends with status 130."""
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        s = Sandbox(base, 'interrupt-%d' % sig)
        mark = token()
        s.jobs('''[
            Job('long', ['sh', '-c', %r], 'check'),
            Job('after', ['true'], 'check', deps=['long']),
        ]''' % ('%s & %s & %s; wait' % (sleeper(mark + '-a'),
                                        escaper(mark + '-e'),
                                        sleeper(mark + '-b'))))
        process = s.start()
        try:
            end = time.monotonic() + 20
            while len(processes(mark)) < 4:
                check(time.monotonic() < end, 'the job did not start')
                time.sleep(0.1)
            process.send_signal(sig)
            output = process.communicate(timeout=30)[0].decode()
            check(process.returncode == 130,
                  'status %s after signal %d:\n%s'
                  % (process.returncode, sig, output))
            check(no_processes(mark), 'processes left running after '
                  'signal %d' % sig)
            check('suite: interrupted' in output, output)
            check(s.states() == {'long': 'interrupted', 'after': 'not run'},
                  s.states())
            check(not os.path.exists(s.path('build/suite/records/long.json')),
                  'an interrupted job was recorded')
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
            subprocess.run(['pkill', '-f', mark])


def test_timeout(base):
    """A job past its timeout fails, and its processes are stopped, even
    in a process group of their own: by SIGTERM, or by SIGKILL if they
    ignore SIGTERM."""
    s = Sandbox(base, 'timeout')
    mark = token()
    stubborn = ('%s -c "import signal, time; '
                'signal.signal(signal.SIGTERM, signal.SIG_IGN); '
                'time.sleep(300)" %s' % (PYTHON, mark + '-c'))
    s.jobs('''[
        Job('slow', ['sh', '-c', %r], 'check', timeout=1),
        Job('stubborn', ['sh', '-c', %r], 'check', timeout=1),
        Job('quick', ['true'], 'check'),
    ]''' % ('%s & %s & wait' % (sleeper(mark + '-a'), escaper(mark + '-e')),
            "trap '' TERM; %s & %s; wait" % (stubborn, sleeper(mark + '-b'))))
    try:
        s.expect(1, {'slow': 'failed', 'stubborn': 'failed',
                     'quick': 'passed'})
        check(s.output.count('timed out after 1 s') >= 2, s.output)
        check(no_processes(mark, 2), 'processes left running')
    finally:
        subprocess.run(['pkill', '-f', mark])


def test_leftover(base):
    """A process that a passing job leaves behind is stopped when the job
    ends, even in a process group of its own."""
    s = Sandbox(base, 'leftover')
    mark = token()
    s.jobs("[Job('quick', ['sh', '-c', %r], 'check')]"
           % ('%s & %s & sleep 0.5; exit 0' % (sleeper(mark + '-a'),
                                              escaper(mark + '-e'))))
    try:
        s.expect(0, {'quick': 'passed'})
        check(no_processes(mark, 2), 'a process was left running')
    finally:
        subprocess.run(['pkill', '-f', mark])


def test_changed(base):
    """A job whose inputs change while it runs is not recorded, and the
    suite fails."""
    s = Sandbox(base, 'changed')
    s.write('src/m.txt', 'one\n')
    s.jobs("[Job('m', ['sh', '-c', 'echo more >> src/m.txt'], 'check', "
           "inputs=['src/m.txt']), Job('n', ['true'], 'check', deps=['m'])]")
    s.expect(1, {'m': 'changed', 'n': 'passed'})
    check('inputs changed while it ran' in s.output, s.output)
    s.expect(1, {'m': 'changed', 'n': 'passed'})


def test_guard(base):
    """A job that changes the output of a build fails, and so does every
    job of the run that depends on that build, and the build runs again
    next time."""
    s = Sandbox(base, 'guard')
    s.write('src/a.txt', 'one\n')
    build = ("Job('b', ['sh', '-c', 'mkdir -p build/b && cp src/a.txt "
             "build/b/out'], 'build', inputs=['src/a.txt'], "
             "outputs=['build/b'])")
    s.jobs("[%s, Job('w', ['sh', '-c', 'echo x >> build/b/out'], 'check', "
           "deps=['b'])]" % build)
    s.expect(1, {'b': 'failed', 'w': 'failed'})
    check('the output build/b/out of b changed while it ran' in s.output,
          s.output)
    s.jobs("[%s, Job('c', ['true'], 'check', deps=['b']), "
           "Job('v', ['sh', '-c', 'sleep 1; echo x >> build/b/out'], "
           "'check')]" % build)
    s.expect(1, {'b': 'failed', 'c': 'failed', 'v': 'passed'}, '--jobs', '2')
    check('changed during the run' in s.output, s.output)
    s.jobs("[%s, Job('c', ['true'], 'check', deps=['b'])]" % build)
    s.expect(0, {'b': 'passed', 'c': 'passed'})


def test_tools(base):
    """A change to a tool that a job names reruns the job."""
    s = Sandbox(base, 'tools')
    s.write('bin/make', '#!/bin/sh\necho a make of the test\n')
    os.chmod(s.path('bin/make'), 0o755)
    s.env['PATH'] = s.path('bin') + os.pathsep + os.environ['PATH']
    s.write('.gitignore', 'build/\nbin/\n')
    s.jobs("[Job('m', ['make'], 'check', tools=['make']), "
           "Job('n', ['true'], 'check')]")
    s.expect(0, 'passed')
    s.expect(0, 'skipped')
    s.write('bin/make', '#!/bin/sh\necho another make of the test\n')
    s.expect(0, {'m': 'passed', 'n': 'skipped'})
    check(s.last()['jobs']['m']['reason'] == 'the tool make changed',
          s.last())


def test_environment(base):
    """A job sees BOYMOO_SUITE, an empty BOYMOO_SCRATCH of its own, even
    if its last run left a directory there without write permission, and
    none of the variables of whoever runs the suite but those it keeps."""
    s = Sandbox(base, 'environment')
    s.env['SELFTEST_VARIABLE'] = 'set'
    probe = ('test "$BOYMOO_SUITE" = 1 '
             '&& test "$BOYMOO_SCRATCH" = build/suite/scratch/e/ '
             '&& test -z "$SELFTEST_VARIABLE" '
             '&& test -z "$(ls -A "$BOYMOO_SCRATCH" | grep -v "^tmp$")" '
             '&& touch "$BOYMOO_SCRATCH"left '
             '&& mkdir -p "$BOYMOO_SCRATCH"ro/sub '
             '&& touch "$BOYMOO_SCRATCH"ro/sub/f '
             '&& chmod 500 "$BOYMOO_SCRATCH"ro/sub "$BOYMOO_SCRATCH"ro '
             '&& test "$(cat /dev/stdin)" = ""')
    s.jobs("[Job('e', ['sh', '-c', %r], 'check')]" % probe)
    s.expect(0, {'e': 'passed'})
    s.expect(0, {'e': 'passed'}, '--all')
    for rel in ('ro', 'ro/sub'):
        os.chmod(s.path('build/suite/scratch/e/' + rel), 0o700)


INCREMENTAL_BUILD = '''#!/bin/sh
# Certifies each book of src/ into build/b/ when its copy differs, as the
# incremental builds of the repository do, with the setting of settings.txt
# written into each certificate.

mkdir -p build/b
for source in src/*.book
do
  name=$(basename "$source" .book)
  if ! cmp -s "$source" "build/b/$name.book"
  then
    cp "$source" "build/b/$name.book"
    { cat settings.txt; cat "$source"; } > "build/b/$name.cert"
  fi
done
'''


def test_fresh(base):
    """A build reruns on its own outputs when only its incremental inputs
    changed, and from nothing, with its outputs removed, when anything
    else changed: another input, such as a setting or its script, its
    outputs, or the outputs of a build it depends on."""
    s = Sandbox(base, 'fresh')
    s.write('build.sh', INCREMENTAL_BUILD)
    s.write('settings.txt', 'flags one\n')
    s.write('src/one.book', 'first\n')
    s.write('src/two.book', 'second\n')
    s.write('a.txt', 'a\n')
    s.jobs('''[
        Job('a', ['sh', '-c', 'mkdir -p build/a && cp a.txt build/a/out'],
            'build', inputs=['a.txt'], outputs=['build/a']),
        Job('b', ['sh', 'build.sh'], 'build',
            inputs=['build.sh', 'settings.txt', 'src'], deps=['a'],
            incremental=['src'], outputs=['build/b']),
    ]''')

    def fresh():
        return s.last()['jobs']['b'].get('fresh')

    def cert(name):
        return s.read('build/b/%s.cert' % name)

    s.expect(0, 'passed')
    check(fresh() == 'no passing run is recorded', s.last())
    two = os.stat(s.path('build/b/two.cert')).st_mtime_ns
    s.write('src/one.book', 'first, changed\n')
    s.expect(0, {'a': 'skipped', 'b': 'passed'})
    check(fresh() is None, 'b ran from nothing: %s' % fresh())
    check(cert('one') == 'flags one\nfirst, changed\n'
          and os.stat(s.path('build/b/two.cert')).st_mtime_ns == two,
          'the incremental build did not keep two.cert')
    s.write('settings.txt', 'flags two\n')
    s.expect(0, {'a': 'skipped', 'b': 'passed'})
    check(fresh() == 'input changed: settings.txt', fresh())
    check(cert('one').startswith('flags two') and
          cert('two').startswith('flags two'), 'not every book again')
    s.write('build.sh', INCREMENTAL_BUILD + '# A comment.\n')
    s.expect(0, {'a': 'skipped', 'b': 'passed'})
    check(fresh() == 'input changed: build.sh', fresh())
    s.write('build/b/two.cert', 'tampered\n')
    s.expect(0, {'a': 'skipped', 'b': 'passed'})
    check(fresh() == 'output changed: build/b/two.cert'
          and cert('two') == 'flags two\nsecond\n', cert('two'))
    s.write('a.txt', 'a, changed\n')
    s.expect(0, {'a': 'passed', 'b': 'passed'})
    check(fresh() == 'the outputs of a changed', fresh())
    s.expect(0, 'skipped')
    s.expect(0, 'passed', '--all')
    check(fresh() is None, 'b ran from nothing with --all and no change')
    s.jobs("[Job('b', ['true'], 'build', inputs=['src'], "
           "incremental=['settings.txt'], outputs=['build/b'])]")
    check(s.run() == 2 and 'its incremental input settings.txt names '
          'settings.txt, which is not among its inputs' in s.output,
          s.output)
    s.jobs("[Job('c', ['true'], 'check', inputs=['src'], "
           "incremental=['src'])]")
    check(s.run() == 2 and 'only a build may name incremental inputs'
          in s.output, s.output)


def test_lock(base):
    """A second run of the suite waits for the first, so that their jobs
    never overlap; a run killed by SIGKILL leaves no lock, and the next run
    stops the jobs it left running."""
    s = Sandbox(base, 'lock')
    record = ("import time\n"
              "f = open('build/spans', 'a')\n"
              "f.write('%r ' % time.time())\n"
              "f.flush()\n"
              "time.sleep(1.5)\n"
              "f.write('%r\\n' % time.time())\n")
    s.jobs("[Job('slow', [%r, '-c', %r], 'check')]" % (PYTHON, record))
    first = s.start('--all')
    try:
        end = time.monotonic() + 20
        while not os.path.exists(s.path('build/spans')):
            check(time.monotonic() < end, 'the first run did not start')
            time.sleep(0.05)
        second = s.run('--all')
        first.communicate(timeout=30)
        check(first.returncode == 0 and second == 0,
              'statuses %s and %s:\n%s' % (first.returncode, second,
                                          s.output))
        check('suite: waiting for another suite run (pid %d)' % first.pid
              in s.output, s.output)
        spans = [[float(x) for x in line.split()]
                 for line in s.read('build/spans').splitlines()]
        check(len(spans) == 2 and spans[0][1] <= spans[1][0],
              'the jobs overlapped: %s' % spans)
    finally:
        if first.poll() is None:
            first.kill()
            first.wait()
    mark = token()
    s.jobs("[Job('long', ['sh', '-c', %r], 'check')]"
           % ('%s; wait' % sleeper(mark)))
    killed = s.start()
    try:
        end = time.monotonic() + 20
        while not processes(mark):
            check(time.monotonic() < end, 'the job did not start')
            time.sleep(0.1)
        killed.kill()
        killed.wait()
        check(processes(mark), 'the job ended with the suite')
        s.jobs("[Job('quick', ['true'], 'check')]")
        s.expect(0, {'quick': 'passed'})
        check('waiting' not in s.output, s.output)
        check('left running by an earlier run' in s.output, s.output)
        check(no_processes(mark), 'the job of the killed run still runs')
    finally:
        if killed.poll() is None:
            killed.kill()
            killed.wait()
        subprocess.run(['pkill', '-f', mark])


TESTS = [test_rerun, test_sourced, test_shared, test_outputs, test_failure, test_budgets, test_order,
         test_config, test_only, test_interrupt, test_timeout, test_leftover,
         test_changed, test_guard, test_tools, test_environment, test_fresh,
         test_lock]


def main(names):
    chosen = [t for t in TESTS if not names or t.__name__[5:] in names]
    scratch = os.environ.get('BOYMOO_SCRATCH')
    if scratch:
        base = os.path.abspath(os.path.join(scratch, 'sandboxes'))
        os.makedirs(base, exist_ok=True)
    else:
        base = tempfile.mkdtemp(prefix='suite-selftest-')
    failed = 0
    try:
        for test in chosen:
            began = time.monotonic()
            try:
                test(base)
                print('ok    %-18s %5.1f s' % (test.__name__[5:],
                                              time.monotonic() - began),
                      flush=True)
            except Exception as e:
                failed += 1
                print('FAIL  %-18s %s' % (test.__name__[5:], e), flush=True)
    finally:
        if not scratch:
            shutil.rmtree(base, ignore_errors=True)
    print('selftest: %d tests, %d failed' % (len(chosen), failed))
    print('selftest: failed' if failed else 'selftest: all passed')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
