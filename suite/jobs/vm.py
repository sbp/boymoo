# The jobs of vm/, the Kestrel virtual machine (vm/README.md):
#
# - vm.bootstrap.* build Kestrel for all five targets from the seed of one
#   host, in a folder that holds only what the bootstrap may use, and
#   compare the result with what this machine makes. There is one job for
#   each host whose seed runs here. They need no other job;
# - vm.build makes Kestrel's own tools for this machine, and the reference
#   machine with the compiled Light-to-Core translator it needs;
# - vm.programs compiles the test programs, compares the reference machine
#   with native code on them, and tests the parts of the compiler;
# - vm.machine tests the reference machine and the accounts of resources;
# - vm.tools compiles Boymoo's checker, prover, Light translator and
#   compiler to Kestrel and compares their answers with those of the
#   native tools, on the reference machine and as executables;
# - vm.proofs.* compile the structured proofs and have the compiled checker
#   accept them. vm.proofs.theorem is the theorem from Core text to IR
#   about the compiler, with all that it rests on. It also compares the
#   meanings in the theorem with executables;
# - vm.targets.* build and run executables for each target that runs here,
#   check the pilots of the back-end proofs, and run executables in the
#   theories of isa/. vm.targets.arithmetic-TARGET compares arithmetic on
#   integers of any size, fractions and complex numbers with Python's, and
#   vm.targets.ceiling-TARGET does so where the heap is full.
#   vm.targets.heap-TARGET compares random programs with a model of the heap,
#   also in Kestrels that collect at nearly every allocation.
#   vm.targets.large-TARGET tests the heap above 4 GiB on the native targets,
#   with heaps of a few MiB. The checks of
#   Kestrel's fixed machine and the comparison with C++ need x86-64 Linux,
#   and are left out elsewhere, and so is the inspection of the signed macOS
#   images, which needs only llvm-objdump;
# - vm.targets.routines assembles the sources of the machine code that the
#   emitters write over procedures of the runtime, compares it with the
#   bytes in the emitters, and sees that each emitter refuses an altered
#   runtime. On Linux it compares all of them. A Mac needs GNU binutils for
#   RV64 and wat2wasm for WebAssembly, and without them the log says which
#   bytes were not compared;
# - vm.acl2.* have ACL2 itself admit the Light programs and the statements
#   of the proofs (vm/acl2.py). Together their documents hold every event
#   of the statement files.
#
# On x86-64 Linux the other checks also run Kestrel's fixed machine, so
# each builds it first.
#
# The scripts of vm/ write to fixed paths under build/, so each check runs
# in a stand-in for the root (suite/isolated.sh).

import hashlib
from pathlib import Path
import shutil
import subprocess

TOOLS = ['build/compiler/compiler-2', 'build/compiler/checker', 'build/compiler/prover',
         'build/structured/bin']
BUILT = ['build/light-to-native/light-to-core.native', 'build/vm/reference.light',
         'build/vm/tools']
# All that Kestrel's bootstrap reads outside vm/, for any host.
CHAIN = ['bootstrap/alpha.*', 'bootstrap/beta-to-alpha.alpha', 'bootstrap/gamma-to-native.beta',
         'bootstrap/startup-library.lisp', 'spec/ground.txt']
# What the scripts of vm/ read outside it.
SHARED = CHAIN + [
    'suite/isolated.sh', 'bootstrap/light-to-native.sh', 'bootstrap/light-to-core.core',
    'bootstrap/join-books.sh',
    'checks/reader.py', 'checks/expected/facts.txt', 'compiler', 'prover/driver/prove.sh',
    'structured/compile.sh', 'structured/examples/empty.statements', 'structured/prelude']
PROGRAMS = 'python3 -B vm/test-compiler.py'

PROGRAM_TESTS = [
    PROGRAMS + ' --reference',
    'python3 -B vm/test-refusals.py',
    'python3 -B vm/proofs/test.py',
    'python3 -B vm/proofs/choice.py',
    'python3 -B vm/proofs/index-test.py',
    'sh vm/lowering/examples.sh',
    'python3 -B vm/lowering/entry-test.py',
    'python3 -B vm/lowering/link-test.py',
    'python3 -B vm/lowering/constant-test.py',
]
MACHINE_TESTS = [
    'python3 -B vm/reference/compare.py',
    'sh vm/transfers/check.sh --graph',
    'python3 -B vm/transfers/test.py',
    'python3 -B vm/reference/test.py',
    'python3 -B vm/reference/collector.py',
    'sh vm/reference/check.sh --tree',
    'python3 -B vm/reference/absolute/test.py',
    'python3 -B vm/resource/test.py --native',
    'python3 -B vm/resource/cycle.py',
    'python3 -B vm/resource/model.py',
    'python3 -B vm/resource/graphs.py',
]

# What the tests of Boymoo's tools on Kestrel read besides.
TOOL_INPUTS = ['checker', 'prover', 'bootstrap']
TOOL_PRODUCTS = ['build/bootstrap/core-to-native.core', 'build/compiler/prover-build/prover.input']

# Each group: its expected seconds, then its commands, in order.
PROOFS = {
    'compiler': (20, [
        'sh vm/check.sh',
        'sh vm/lowering/index/check.sh', 'sh vm/lowering/shape/check.sh',
        'sh vm/lowering/schedule/check.sh', 'sh vm/lowering/context/check.sh',
        'sh vm/lowering/writes/check.sh', 'sh vm/lowering/progress/check.sh',
        'sh vm/lowering/image/check.sh', 'python3 -B vm/lowering/image/negative.py',
        'sh vm/lowering/image/joint.sh']),
    'parts': (35, [
        'sh vm/lowering/check.sh', 'sh vm/proofs/check.sh', 'sh vm/proofs/compose/check.sh', 'sh vm/proofs/ir/check.sh',
        'sh vm/proofs/lower/check.sh', 'sh vm/proofs/bodies/check.sh',
        'sh vm/proofs/constants/check.sh', 'sh vm/proofs/serialization/check.sh',
        'sh vm/proofs/nested/check.sh']),
    'machine': (30, [
        'sh vm/reference/check.sh', 'sh vm/reference/check.sh --equality',
        'sh vm/reference/check.sh --absolute', 'sh vm/reference/check.sh --flat',
        'sh vm/reference/check.sh --tree', 'sh vm/reference/check.sh --slots',
        'python3 -B vm/reference/absolute/ladder.py', 'sh vm/account/check-branch.sh',
        'sh vm/account/path/check.sh', 'python3 -B vm/reference/absolute/negative.py',
        'sh vm/transfers/check.sh', 'sh vm/transfers/check.sh --numeric',
        'sh vm/transfers/check.sh --unique', 'sh vm/transfers/check.sh --price']),
    'resources': (60, [
        'sh vm/check.sh --history', 'sh vm/check.sh --physical', 'sh vm/check.sh --translation',
        'sh vm/account/check.sh', 'sh vm/account/check.sh --prefix',
        'sh vm/account/check.sh --sparse',
        'sh vm/account/check.sh --space', 'sh vm/account/check.sh --address',
        'sh vm/account/check.sh --distance', 'python3 -B vm/account/negative.py',
        'sh vm/account/check.sh --early',
        'sh vm/account/check.sh --twice',
        'sh vm/account/check-reversal.sh', 'sh vm/resource/check.sh',
        'sh vm/resource/check-rename.sh', 'sh vm/resource/check-cycle.sh',
        'sh vm/resource/check-counters.sh', 'sh vm/resource/check-counters.sh --twice']),
    'reader': (20, [
        PROGRAMS, 'sh vm/proofs/reader/check.sh', 'python3 -B vm/proofs/reader/witness.py']),
    'layout': (170, [
        PROGRAMS, 'sh vm/proofs/functions/packages.sh',
        'python3 -B vm/proofs/functions/test-layout.py']),
    'theorem': (450, [
        'sh vm/proofs/reader/used.sh', 'python3 -B vm/proofs/reader/test-evaluation.py',
        'python3 -B vm/proofs/answers/test-primitives.py']),
    'keys': (190, ['KJE_CONTEXT=build/vm/direct-ir/keys sh vm/proofs/direct-ir/check.sh'
                   ' vm/proofs/direct-ir/h-keys']),
}

PILOTS = ['sh vm/x64/pilot/check.sh', 'sh vm/a64/pilot/check.sh', 'sh vm/backend-pilot/check.sh',
          'sh vm/wasm/pilot/check.sh', 'sh vm/wasm/pilot/fetch.sh']

# The groups for x86-64 Linux alone, which the fixed machine and the
# comparison with C++ need, and those for any machine.
X64_TARGETS = {
    'oracles': (40, [PROGRAMS + ' --run --c', 'python3 -B vm/a64/check.py']),
    'accounting': (120, [PROGRAMS, 'sh vm/account/image.sh', 'sh vm/account/marks.sh',
                         'sh vm/account/steps.sh',
                         'sh vm/account/trace.sh', 'sh vm/account/places.sh', 'sh vm/account/limits.sh',
                         'sh vm/account/twice.sh', 'python3 -B vm/account/input.py',
                         'sh vm/account/paired.sh', 'sh vm/reference/check.sh --flat',
                         'python3 -B vm/reference/absolute/ladder.py',
                         'sh vm/account/check-branch.sh', 'sh vm/account/path/check.sh',
                         'python3 -B -m vm.account.path.observe']),
}
TARGETS = {
    'programs': (60, [PROGRAMS + ' --run --reference', 'sh vm/test-self.sh', 'sh vm/test-hosted.sh',
                      'python3 -B vm/resource/test.py --native']),
    'machine': (30, ['python3 -B vm/machine/test.py', 'python3 -B vm/machine/test.py --wide']),
    'pilots': (120, PILOTS),
    'models': (60, [PROGRAMS + ' --run', 'sh vm/wasm/model.sh build/vm/compiler-tests',
                    'sh vm/a64/model.sh', 'python3 -B vm/a64/check.py --model']),
}

# For ACL2: expected seconds, the checks that make statement documents
# under build/vm, and those documents.
ADMITTED = {
    'statements': (300, ['sh vm/check.sh', 'sh vm/check.sh --translation'],
                   ['check/compiler', 'check/resources', 'check/translation']),
    'books': (600, ['sh vm/resource/check-counters.sh --twice', 'sh vm/resource/check-cycle.sh',
                    'sh vm/reference/check.sh', 'sh vm/reference/check.sh --equality',
                    'sh vm/reference/check.sh --slots', 'sh vm/lowering/progress/check.sh',
                    'sh vm/account/check.sh', 'sh vm/account/check.sh --address',
                    'sh vm/account/check.sh --distance', 'sh vm/account/check.sh --early',
                    'sh vm/reference/check.sh --flat', 'python3 -B vm/reference/absolute/ladder.py',
                    'sh vm/account/check-branch.sh', 'sh vm/account/path/check.sh', 'sh vm/transfers/check.sh --price',
                    'sh vm/proofs/lower/check.sh'],
              ['counters/twice/joint', 'cycle/book', 'reference-proofs/queue',
               'reference-proofs/registers', 'lower/lower',
               'reference-equality/equality', 'reference-slots/slots',
               'lowering/progress/progress', 'account/address', 'account/early', 'account/pairs',
               'account/distance', 'account/path/check', 'transfers/price']),
    'theorem': (900, PROOFS['theorem'][1][:1], ['reader/used/integrated']),
    'keys': (600, PROOFS['keys'][1], ['direct-ir/keys/integrated']),
    'pilots': (300, PILOTS, ['x64-pilot/pilot', 'a64-pilot/pilot', 'backend-pilot/pilot',
                             'wasm/pilot/branch', 'wasm/pilot/fetch/all']),
}


# The programs besides Boymoo's own that the checks run. The suite
# identifies none of them, so their files are part of each job's
# definition.
RUNNERS = ['qemu-aarch64', 'qemu-riscv64', 'node']
ORACLES = ['as', 'llvm-objdump', 'c++']
# Those that vm/native/routines.sh looks for. What it compares depends on
# which of them are here.
ASSEMBLERS = ['as', 'x86_64-linux-gnu-as', 'aarch64-linux-gnu-as', 'riscv64-linux-gnu-as',
              'wat2wasm']


def identities(names):
    found = []
    for name in names:
        path = shutil.which(name)
        digest = hashlib.sha256(Path(path).read_bytes()).hexdigest() if path else 'missing'
        found.append('%s:%s' % (name, digest))
    return ' '.join(found)


def isolated(products, commands):
    return ['sh', 'suite/isolated.sh', *products, '--', 'sh', '-ec', '\n'.join(commands)]


def jobs(ctx):
    Job = ctx.Job
    # The targets whose programs run here, this machine's own among them, and
    # those whose seeds do.
    machine, hosts, seeds = (line.split() for line in subprocess.check_output(
        ['sh', '-c', '. vm/native/tools.sh\nmachine\necho $(runnable)\n'
         'for target in $(runnable)\ndo\n  ! seeded "$target" || printf "%s " "$target"\ndone\necho'],
        cwd=ctx.root, text=True).splitlines())
    x64 = machine == ['x64']
    mac = machine == ['macos']
    runners = {'VM_RUNNERS': identities(RUNNERS + (ORACLES if x64 else []))}
    out = [Job(
        'vm.bootstrap.' + host, isolated([], ['sh vm/test-seeds.sh ' + host]), 'check',
        inputs=['vm', 'suite/isolated.sh', 'bootstrap/light-to-core.core', 'bootstrap/join-books.sh'] + CHAIN,
        env=runners, cpu=1, mem=600, est=60, timeout=1200) for host in seeds]
    out.append(Job(
        'vm.build', ['sh', '-ec', 'sh vm/reference/build.sh\n. vm/native/tools.sh\nneed_tools\nneed_light'],
        'build', inputs=['vm'] + SHARED, deps=['compiler.bootstrap'], outputs=BUILT,
        cpu=1, mem=600, est=10, timeout=600))
    deps = ['vm.build', 'compiler.bootstrap', 'checker.build', 'prover.compiled', 'structured.build']
    fixed = ['sh vm/fast/build.sh'] if x64 else []

    def check(name, est, commands, tools=(), inputs=(), products=(), needs=(), timeout=1800, mem=600,
              env=runners):
        out.append(Job(
            name, isolated(TOOLS + BUILT + list(products), fixed + commands), 'check',
            inputs=['vm', 'isa', *inputs] + SHARED, deps=deps + list(needs),
            tools=['python3', *tools], env=env, cpu=1, mem=mem, est=est, timeout=timeout))

    check('vm.programs', 80, PROGRAM_TESTS)
    check('vm.machine', 40, MACHINE_TESTS)
    fast = ' --fast' if x64 else ''
    check('vm.tools', 60, ['sh vm/check.sh'] + ['sh vm/test-%s.sh%s' % (tool, fast)
                                                for tool in ('checker', 'prover', 'bootstrap')],
          inputs=TOOL_INPUTS, products=TOOL_PRODUCTS, needs=['bootstrap.build'])
    for name, (est, commands) in PROOFS.items():
        check('vm.proofs.' + name, est, commands)
    groups = dict(TARGETS)
    for target in hosts:
        groups['modules-' + target] = (30, [
            'python3 -B vm/test-fast.py --target ' + target + rest
            for rest in ('', ' --arithmetic --registers')])
    if x64:
        groups.update(X64_TARGETS)
    for name, (est, commands) in groups.items():
        check('vm.targets.' + name, est, commands, tools=['cc'] if name == 'oracles' else [])
    assembling = {'tools': ['cc'] if mac else [], 'env': {**runners, 'VM_ASSEMBLERS': identities(ASSEMBLERS)}}
    check('vm.targets.routines', 5, ['sh vm/native/routines.sh ' + target
                                     for target in ('x64', 'a64', 'rv64', 'wasm')], **assembling)
    for target in hosts:
        test = 'python3 -B vm/test-heap.py --target ' + target
        check('vm.targets.heap-' + target, 40, [test] + [test + ' --faults'] * (target in machine))
        test = 'python3 -B vm/test-arithmetic.py --target ' + target
        check('vm.targets.arithmetic-' + target, 60, [test + ' --skip ceiling'], mem=900)
        if target != 'wasm':
            check('vm.targets.large-' + target, 25, [
                'python3 -B vm/test-large.py --target ' + target,
                'python3 -B vm/test-heap.py --target %s --heap fffffe00 --programs 10' % target], **assembling)
        # One process fills the smallest heap, 2,304 MiB, and the marks for it.
        # On every machine the test makes Kestrel choose that size.
        check('vm.targets.ceiling-' + target, 60, [test + ' --only ceiling'], mem=2900)

    def admit(name, est, commands, arguments):
        check('vm.acl2.' + name, est, commands + ['python3 -B vm/acl2.py ' + ' '.join(arguments)],
              tools=['acl2'], inputs=['checks/admission.py', 'checks/version.lsp'], mem=4000, timeout=2400)

    admit('programs', 30, [], ['programs'])
    for name, (est, commands, files) in ADMITTED.items():
        admit(name, est, commands, ['build/vm/%s.statements' % file for file in files])
    return out
