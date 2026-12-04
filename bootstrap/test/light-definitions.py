"""Compare Core program events by their program data."""

import argparse
from itertools import zip_longest
from pathlib import Path
import sys

sys.path.insert(0, 'checks')
import reader


PROOF_EVENTS = {b'local', b'in-theory', b'defthm', b'defthmd', b'set-ignore-ok', b'set-irrelevant-formals-ok'}


def records(path, package_sources=()):
    data = path.read_bytes()
    packages = reader.packages_of(Path('spec/ground.txt').read_bytes(),
                                  *(source.read_bytes() for source in package_sources))
    package_events = {}
    text = reader.Text(data, packages)
    while True:
        text.whitespace()
        if text.i == len(data):
            return
        event = text.form()
        if event[0] in PROOF_EVENTS:
            continue
        kind, arguments = reader.semantic(event, packages)
        if kind == b'in-package':
            text.current = reader.in_package(arguments, packages)
        else:
            reader.declare(kind, arguments, packages)
            if kind in (b'package', b'hidden-package'):
                name = arguments[0]
                record = kind, arguments
                if package_events.get(name) == record:
                    continue
                package_events[name] = record
            yield kind, arguments


def compare_library(actual, expected, packages):
    """Check the bootstrap definitions against the native initial library."""
    pending = {arguments[1][0]: arguments for kind, arguments in records(actual)
               if kind == b'define'}
    count = len(pending)
    for kind, arguments in records(expected, (packages,)):
        if kind == b'define':
            name = arguments[1][0]
            if pending.get(name) == arguments:
                del pending[name]
                if not pending:
                    print(f'light-library.sh: all {count} library definitions match the ACL2 startup source')
                    return 0
    for name in pending:
        print(f'light-library.sh: no matching definition of {reader.write(name).decode("ascii")}', file=sys.stderr)
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library-packages', type=Path)
    parser.add_argument('actual', type=Path)
    parser.add_argument('expected', type=Path)
    args = parser.parse_args()
    actual, expected = args.actual, args.expected
    try:
        if args.library_packages:
            return compare_library(actual, expected, args.library_packages)
        pairs = zip_longest(records(actual), records(expected))
        for number, (actual_record, expected_record) in enumerate(pairs, 1):
            if actual_record != expected_record:
                print(f'{actual} and {expected} differ at program record {number}', file=sys.stderr)
                return 1
    except (reader.Bad, reader.ReadError) as error:
        print(f'light-definitions.py: {error}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
