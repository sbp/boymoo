from collections import Counter
from pathlib import Path
import struct
import sys

work = Path(sys.argv[1])
captures = (work / 'depth-captures.bin').read_bytes()
result = (work / 'depth-model.out').read_bytes().decode('ascii')
labels = {'.': 'matched', 'U': 'undefined decode', 'D': 'unmodelled decode',
          'E': 'unmodelled execution or profile', 'F': 'stop', 'R': 'registers',
          'S': 'SP', 'L': 'X30', 'N': 'NZCV', 'M': 'memory'}
catalog = (work / 'depth-cases.tsv').read_text().splitlines()[1:]
names = {int(entry.split('\t', 1)[0]): entry.split('\t')[1] for entry in catalog}
counts = Counter()
trials = Counter()
examples = {}
seek = 0
for status in result:
    index, trial, words, reserved, pc, ret, scratch, x18 = struct.unpack_from('<4I4Q', captures, seek)
    assert reserved == 0 and 0 < words <= 64 and status in labels
    trials[index] += 1
    if status != '.':
        counts[index, status] += 1
        if (index, status) not in examples:
            start = seek + 48
            code = struct.unpack_from(f'<{words}I', captures, start)
            before = struct.unpack_from('<19Q', captures, start + words * 4)
            after = struct.unpack_from('<19Q', captures, start + words * 4 + 152)
            examples[index, status] = (trial, pc, code, x18, before, after, seek)
    seek += 352 + words * 4
assert seek == len(captures)
assert trials.keys() == names.keys()

with (work / 'depth-mismatches.tsv').open('w') as out:
    out.write('case\tmismatch\tcount\ttrial\tPC\tcode words\tx18\tinitial snapshot\tnative final snapshot\tcapture offset\n')
    for (index, status), count in sorted(counts.items()):
        trial, pc, code, x18, before, after, offset = examples[index, status]
        words = ' '.join(f'{word:08x}' for word in code)
        vals = lambda snapshot: ' '.join(f'{value:016x}' for value in snapshot)
        out.write(f'{names[index]}\t{labels[status]}\t{count}\t{trial}\t{pc:#x}\t{words}\t{x18:#x}'
                  f'\t{vals(before)}\t{vals(after)}\t{offset:#x}\n')
print(f'{len(result):,} native snapshots across {len(trials)} snippets')
for status, count in Counter(result).most_common():
    print(f'{labels[status]}: {count:,}')
print(f'{len({index for index, _ in counts})} snippets differ')
