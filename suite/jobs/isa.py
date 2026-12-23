# The jobs of isa/, the theories of machines (isa/README.md):
#
# - isa.light: the compiled Light-to-Core translator accepts the books of
#   each theory, joined in their order;
# - isa.simulators: each theory, compiled as a simulator, agrees with real
#   executions (isa/simulators.sh);
# - isa.rv64, isa.x64, isa.a64 and isa.wasm: ACL2 certifies each theory with
#   the shared books it uses. The x64 and A64 theories also use the
#   compiler's own books.
#
# On macOS, isa.a64 also compares the decoder with the system's assembler
# and disassembler.
#
# The scripts write to fixed paths under build/isa/, so each job runs in a
# stand-in for the root (suite/isolated.sh).

import hashlib
from pathlib import Path
import shutil


def digest(program):
    """The digest of a program that the suite does not identify itself."""
    path = shutil.which(program)
    return hashlib.sha256(Path(path).read_bytes()).hexdigest() if path else 'missing'


THEORIES = {
    'rv64': (120, 'sh isa/rv64/build.sh', []),
    'x64': (290, 'sh isa/x64/build.sh -d build/isa/x64/certification -c build/compiler/acl2',
            ['build/compiler/acl2']),
    'a64': (175, 'sh isa/a64/build.sh certify compiler', []),
    'wasm': (85, 'sh isa/wasm/build.sh', []),
}
LIGHT = [
    'files=$(sh isa/x64/build.sh --files)\nsh isa/light.sh $files',
    'files=$(sh isa/wasm/build.sh --files)\nsh isa/light.sh $files',
    'sh isa/a64/build.sh light',
    'sh isa/light.sh isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp isa/elf/elf.lisp'
    ' isa/linux/linux.lisp isa/rv64/state.lisp isa/rv64/decode.lisp isa/rv64/execute.lisp'
    ' isa/rv64/syscall.lisp isa/rv64/step.lisp isa/rv64/load.lisp isa/rv64/behaviour.lisp',
]


def isolated(products, commands):
    return ['sh', 'suite/isolated.sh', *products, '--', 'sh', '-ec', '\n'.join(commands)]


def jobs(ctx):
    Job = ctx.Job
    out = [Job(
        'isa.light', isolated(['build/compiler/compiler-2'], LIGHT), 'check',
        inputs=['isa', 'suite/isolated.sh', 'bootstrap/light-to-core.core', 'bootstrap/join-books.sh',
                'compiler/target.sh'],
        deps=['compiler.bootstrap'], cpu=1, mem=600, est=10, timeout=600)]
    out.append(Job(
        'isa.simulators', isolated(['build/compiler/compiler-2'], ['sh isa/simulators.sh']), 'check',
        inputs=['isa', 'suite/isolated.sh', 'bootstrap/alpha.*', 'bootstrap/beta-to-alpha.alpha',
                'bootstrap/gamma-to-native.beta', 'bootstrap/light-to-core.core',
                'bootstrap/light-to-native.sh', 'bootstrap/join-books.sh', 'bootstrap/startup-library.lisp', 'spec/ground.txt',
                'compiler/target.sh'],
        env={'ISA_NODE': digest('node'), 'ISA_CLANG': digest('clang')},
        deps=['compiler.bootstrap'], cpu=1, mem=1200, est=30, timeout=600))
    for name, (est, command, products) in THEORIES.items():
        out.append(Job(
            'isa.' + name, isolated(products, [command]), 'check',
            inputs=['isa', 'suite/isolated.sh', 'compiler/*.lisp', 'compiler/package.lsp'] + products,
            deps=['compiler.build'] if products else [],
            env={'ISA_OBJDUMP': digest('objdump')} if name == 'a64' else {},
            tools=['acl2', 'cc'] if name == 'a64' else ['acl2'], cpu=1, mem=2500, est=est, timeout=2400))
    return out
