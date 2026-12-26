"""What the machine that runs the tests can run.

Kestrel builds executables for its five targets on any of them. A test
runs those of this machine and those that an emulator runs here. It
compares them with native code by Boymoo's compiler, which writes it for
x86-64 Linux, AArch64 Linux or macOS on Apple silicon. Kestrel's fixed
machine translates to x86-64 as it runs, so it runs on x86-64 Linux alone.
"""

import mmap
from pathlib import Path
import platform
import re
import shutil
import subprocess

HERE = platform.system(), platform.machine()
# The target of this machine. The compiler writes for macOS unless a
# target event says otherwise.
NATIVE = {
    ("Linux", "x86_64"): ("x64", b"X64", b"\x7fELF"),
    ("Linux", "aarch64"): ("a64", b"LINUX", b"\x7fELF"),
    ("Darwin", "arm64"): ("macos", None, b"\xcf\xfa\xed\xfe"),
}
if HERE not in NATIVE:
    raise SystemExit(f"Boymoo compiles no native program for {HERE[0]} on {HERE[1]}.")
MACHINE, TARGET, MAGIC = NATIVE[HERE]
EVENT = re.compile(rb"\((?:ACL2::)?table (?:ACL2::)?BOYMOO-PROGRAM"
                   rb" KEYWORD::TARGET KEYWORD::X64\)")
TARGETS = ("x64", "a64", "macos", "rv64", "wasm")
# The command that runs an executable for each target that runs here, as
# vm/native/tools.sh gives it.
EMULATORS = {
    "a64": ["qemu-aarch64"],
    "rv64": ["qemu-riscv64", "-cpu", "rv64i,zmmul=true"],
    "wasm": ["node", "--no-warnings", "vm/wasm/run.mjs"],
}
RUNNERS = {MACHINE: []}
RUNNERS.update((target, command) for target, command in EMULATORS.items()
               if target != MACHINE and shutil.which(command[0]))
# The tools with which this machine builds executables (vm/bootstrap.sh).
KIT = Path("build/vm/tools") / MACHINE
MACHINES = [("reference", "vm/reference/run.sh")]
if MACHINE == "x64":
    MACHINES.append(("fast", "vm/execute.sh"))


def for_host(source):
    """The Core program SOURCE, bytes, with its x86-64 target event made the host's."""
    return EVENT.sub(lambda event: event[0].replace(b"X64", TARGET) if TARGET else b"", source)


def executable(target, module, program, root="."):
    """Write the executable of a module for TARGET, with the Kestrel at ROOT."""
    module, program = Path(module).resolve(), Path(program).resolve()
    subprocess.run(["sh", "vm/build.sh", target, module, program], cwd=root, timeout=300, check=True)


def large_heaps():
    """Whether the system gives a program the addresses for a heap above 4 GiB. A Linux that counts all
    memory that a process asks for as if it used it, or that limits its addresses, does not. The start-up
    code of a program asks in the same way. If it is refused, the heap has 2,304 MiB."""
    if HERE[0] != "Linux":
        return True
    try:
        mmap.mmap(-1, 128 << 30, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | 0x4000).close()     # MAP_NORESERVE
    except OSError:
        return False
    return True
