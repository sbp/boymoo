import {
  body as functionBody, constant as encodeConstant, drop, end, i32, i64, name, section,
  type, uleb as unsigned, vector, wasm,
} from './module-test-binary.mjs';

const noResult = 0x40;
const unreachable = 0x00;
const call = (index) => [0x10, ...unsigned(index)];
const indirectCall = (index) => [...constant(index), 0x11, 2, 0];
const constant = (value) => encodeConstant(i32, BigInt.asIntN(32, BigInt(value)));
const constant64 = (value) => encodeConstant(i64, BigInt.asIntN(64, BigInt(value)));
const store = (address, value) => [...constant(address), ...constant(value), 0x36, 2, 0];
const load = (address) => [...constant(address), 0x28, 2, 0];
const memoryGrow = (pages) => [...constant(pages), 0x40, 0];
const read = (...args) => [...args.flatMap(constant), ...call(0)];
const write = (...args) => [...args.flatMap(constant), ...call(1)];
const exit = (code) => [...constant(code), ...call(2)];

// Traps unless the instructions leave the expected i32 on the value stack.
function check(expected, instructions) {
  return [...instructions, ...constant(expected), 0x47, 0x04, noResult, unreachable, end];
}

// Encodes a sequence of unsigned 32-bit words in little-endian order.
function words(...values) {
  const bytes = Buffer.alloc(values.length * 4);
  values.forEach((value, index) => bytes.writeUInt32LE(value >>> 0, index * 4));
  return [...bytes];
}

// Assembles a WASI command with exported memory and an exported entry function.
function command({
  body = [], coreStart, data = [], memories = [[1]], wasiMemory = 0, extraImports = [],
  globals = [], helpers = [], locals = [], entryType = 2, extraTypes = [], tableSize, elements = [],
} = {}) {
  const types = [type([i32, i32, i32, i32], [i32]), type([i32], []), type([], []),
    ...extraTypes.map(([params, results]) => type(params, results))];
  const imports = [['fd_read', 0], ['fd_write', 0], ['proc_exit', 1], ...extraImports]
    .map(([field, signature]) => [...name('wasi_snapshot_preview1'), ...name(field), 0, signature]);
  const entry = imports.length;
  const functions = [{ type: entryType, body, locals }, ...helpers];
  if (coreStart !== undefined) functions.push({ body: coreStart });
  const limits = memories.map(([min, max]) => max === undefined
    ? [0, ...unsigned(min)] : [1, ...unsigned(min), ...unsigned(max)]);
  const exports = [[...name('memory'), 2, ...unsigned(wasiMemory)], [...name('_start'), 0, ...unsigned(entry)]];
  const code = functions.map(({ body, locals }) => functionBody(body, locals));
  const segments = data.map(([offset, bytes, memory = 0]) => {
    if (offset === null) return [1, ...vector(bytes)];
    const mode = memory === 0 ? [0] : [2, ...unsigned(memory)];
    return [...mode, ...constant(offset), end, ...vector(bytes)];
  });
  const table = tableSize === undefined ? [] : section(4, vector([[0x70, 0, ...unsigned(tableSize)]]));
  const elementSection = elements.length ? section(9, vector(elements.map(([offset, indices]) =>
    [0, ...constant(offset), end, ...vector(indices.map(unsigned))]))) : [];
  const globalSection = globals.length ? section(6, vector(globals.map(([type, mutable, value]) =>
    [type, mutable, ...(type === i32 ? constant(value) : constant64(value)), end]))) : [];
  return wasm([
    section(1, vector(types)),
    section(2, vector(imports)),
    section(3, vector(functions.map((definition) => unsigned(definition.type ?? 2)))),
    table,
    section(5, vector(limits)),
    globalSection,
    section(7, vector(exports)),
    coreStart === undefined ? [] : section(8, unsigned(entry + functions.length - 1)),
    elementSection,
    data.some(([offset]) => offset === null) ? section(12, unsigned(data.length)) : [],
    section(10, vector(code)),
    section(11, vector(segments)),
  ]);
}

const exited = (code = 0) => ({ kind: 'exit', code });
const largeVectorData = [
  [0, words(1024, 0x60000000, 1024, 0x60000000, 1024, 0x60000000)],
  [32, words(123)],
  [1024, [65]],
];

// Stores each integer result separately so the test observes comparisons too.
function integerResults(label, width, cases, data = []) {
  const size = width / 8;
  const output = Buffer.alloc(cases.length * size);
  const opcode = width === 32 ? 0x36 : 0x37;
  const alignment = width === 32 ? 2 : 3;
  const body = cases.flatMap(([instructions, expected], index) => {
    const offset = index * size;
    const bits = BigInt.asUintN(width, BigInt(expected));
    if (width === 32) output.writeUInt32LE(Number(bits), offset);
    else output.writeBigUInt64LE(bits, offset);
    return [...constant(32 + offset), ...instructions, opcode, alignment, 0];
  });
  return {
    label,
    file: command({
      data: [[0, words(32, output.length)], ...data],
      body: [...body, ...write(1, 0, 1, 16), drop],
    }),
    stop: exited(), stdout: output,
  };
}

// Exercises the consecutive comparison opcodes of one integer type.
function comparisons(width) {
  const push = width === 32 ? constant : constant64;
  const firstOpcode = width === 32 ? 0x45 : 0x50;
  const cases = [
    [[0], 1],
    [[-1, -1], 1], [[-1, 1], 1],
    [[-1, 1], 1], [[-1, 1], 0],
    [[-1, 1], 0], [[-1, 1], 1],
    [[-1, 1], 1], [[-1, 1], 0],
    [[-1, 1], 0], [[-1, 1], 1],
  ];
  return integerResults(`i${width} comparisons`, 32, cases.map(([args, expected], index) =>
    [[...args.flatMap(push), firstOpcode + index], expected]));
}

// Exercises the consecutive arithmetic opcodes of one integer type.
function arithmetic(width) {
  const push = width === 32 ? constant : constant64;
  const firstOpcode = width === 32 ? 0x67 : 0x79;
  const high = 1n << BigInt(width - 1);
  const mask = 2n * high - 1n;
  const cases = [
    [[0], width], [[high], width - 1], [[mask], width],
    [[mask, 2], 1], [[0, 1], mask], [[mask, 3], mask - 2n],
    [[-7, 3], -2], [[mask, 3], mask / 3n], [[-7, 3], -1], [[mask, 7], mask % 7n],
    [[0x50, 0x38], 0x10], [[0x50, 0x38], 0x78], [[0x50, 0x38], 0x68],
    [[1, width + 1], 2], [[high, width + 1], high + high / 2n],
    [[high, 1], high / 2n], [[high + 1n, 1], 3], [[high + 1n, 1], high + high / 2n],
  ].map(([args, expected], index) => [[...args.flatMap(push), firstOpcode + index], expected]);
  cases.push([[...push(high), ...push(-1), firstOpcode + 8], 0]);
  return integerResults(`i${width} arithmetic`, width, cases);
}

// Exercises integer conversions and sign extensions.
function conversions() {
  return [
    integerResults('i32 conversions and sign extensions', 32, [
      [[...constant64(0xabcdef0198765432n), 0xa7], 0x98765432],
      [[...constant(0x12345680), 0xc0], -128],
      [[...constant(0x12348001), 0xc1], -32767],
    ]),
    integerResults('i64 conversions and sign extensions', 64, [
      [[...constant(-1), 0xac], -1],
      [[...constant(-1), 0xad], 0xffffffff],
      [[...constant64(0x7654321000000080n), 0xc2], -128],
      [[...constant64(0x7654321000008001n), 0xc3], -32767],
      [[...constant64(0x7654321080000001n), 0xc4], -2147483647],
    ]),
  ];
}

// Exercises signed and unsigned integer loads at an unaligned address.
function integerLoads() {
  const at = (opcode, alignment) => [...constant(256), opcode, alignment, 1];
  const data = [[257, [0x80, 0xff, 0xff, 0xff, 0x12, 0x34, 0x56, 0x78]]];
  return [
    integerResults('i32 integer loads', 32, [
      [at(0x28, 2), -128], [at(0x2c, 0), -128], [at(0x2d, 0), 128],
      [at(0x2e, 1), -128], [at(0x2f, 1), 65408],
    ], data),
    integerResults('i64 integer loads', 64, [
      [at(0x29, 3), 0x78563412ffffff80n], [at(0x30, 0), -128], [at(0x31, 0), 128],
      [at(0x32, 1), -128], [at(0x33, 1), 65408],
      [at(0x34, 2), -128], [at(0x35, 2), 0xffffff80],
    ], data),
  ];
}

// Exercises the narrow stores while observing the adjacent untouched bytes.
function narrowStores() {
  const wide = constant64(0x1122334455667788n);
  const stores = [
    [0x3a, 0, constant(-2), [0xfe]],
    [0x3b, 1, constant(0x1234fedc), [0xdc, 0xfe]],
    [0x3c, 0, wide, [0x88]],
    [0x3d, 1, wide, [0x88, 0x77]],
    [0x3e, 2, wide, [0x88, 0x77, 0x66, 0x55]],
  ];
  const stdout = stores.flatMap(([, , , bytes]) => [0, ...bytes, ...Array(4 - bytes.length).fill(0)]);
  const body = stores.flatMap(([opcode, alignment, value], index) =>
    [...constant(32 + 5 * index), ...value, opcode, alignment, 1]);
  return {
    label: 'narrow integer stores',
    file: command({ data: [[0, words(32, stdout.length)]], body: [...body, ...write(1, 0, 1, 16), drop] }),
    stop: exited(), stdout,
  };
}

// Exercises zero divisors and signed quotient overflow in either width.
function arithmeticTraps(width) {
  const push = width === 32 ? constant : constant64;
  const signedDiv = width === 32 ? 0x6d : 0x7f;
  const high = 1n << BigInt(width - 1);
  const cases = [
    ['signed division by zero', signedDiv, 1, 0],
    ['unsigned division by zero', signedDiv + 1, 1, 0],
    ['signed remainder by zero', signedDiv + 2, 1, 0],
    ['unsigned remainder by zero', signedDiv + 3, 1, 0],
    ['signed division overflow', signedDiv, high, -1],
  ];
  return cases.map(([label, opcode, left, right]) => ({
    label: `i${width} ${label}`,
    file: command({ body: [...push(left), ...push(right), opcode, drop] }),
    stop: { kind: 'trap' },
  }));
}

// Exercises typed labels, control transfer, locals, and multi-result calls.
function controlFixtures() {
  const branch = (selector) => [
    0x02, i32, 0x02, i32, ...constant(37), ...constant(selector),
    0x0e, 1, 0, 1, end, ...constant(5), 0x6a, end,
  ];
  return [
    integerResults('branch table and default transfer block results', 32,
      [[branch(0), 42], [branch(1), 37]]),
    integerResults('conditional branches and select instructions', 32, [
      [[0x02, i32, ...constant(12), 0x0c, 0, unreachable, end], 12],
      [[...constant(1), 0x04, i32, ...constant(7), 0x05, ...constant(9), end], 7],
      [[...constant(0), 0x04, i32, ...constant(7), 0x05, ...constant(9), end], 9],
      [[...constant(3), ...constant(5), ...constant(0), 0x1b], 5],
      [[...constant(3), ...constant(5), ...constant(1), 0x1c, 1, i32], 3],
    ]),
    {
      label: 'loop parameters and mutable globals',
      file: command({
        data: [[0, words(32, 4)]], globals: [[i32, 1, 65]],
        extraTypes: [[[i32], [i32]]], locals: [[1, i32]],
        body: [
          ...check(0, [0x20, 0]), ...constant(3), 0x03, 3,
          0x23, 0, ...constant(1), 0x6a, 0x24, 0,
          ...constant(1), 0x6b, 0x22, 0, 0x20, 0, 0x0d, 0, end, drop,
          ...constant(32), 0x23, 0, 0x36, 2, 0, 0x01,
          ...write(1, 0, 1, 16), drop,
        ],
      }),
      stop: exited(), stdout: words(68),
    },
    {
      label: 'direct call and return preserve multiple result order',
      file: command({
        data: [[0, words(32, 12)]], extraTypes: [[[i32], [i32, i64]]],
        helpers: [{ type: 3, body: [0x20, 0, ...constant64(0x1122334455667788n), 0x0f, unreachable] }],
        locals: [[1, i32], [1, i64]],
        body: [
          ...constant(30), ...call(4), 0x21, 1, 0x21, 0,
          ...constant(32), 0x20, 0, 0x36, 2, 0,
          ...constant(36), 0x20, 1, 0x37, 3, 0,
          ...write(1, 0, 1, 16), drop,
        ],
      }),
      stop: exited(), stdout: words(30, 0x55667788, 0x11223344),
    },
    {
      label: 'indirect call with a mismatched function type traps',
      file: command({
        tableSize: 1, elements: [[0, [4]]], body: indirectCall(0),
        extraTypes: [[[i32], []]], helpers: [{ type: 3, body: [] }],
      }),
      stop: { kind: 'trap' },
    },
  ];
}

// Supplies independent observations for the module, WASI, and execution checks.
export function fixtures() {
  return [
    { label: 'normal return', file: command(), stop: exited() },
    {
      label: 'unsigned proc_exit stops the call',
      file: command({ body: [...exit(0xffffffff), unreachable] }),
      stop: exited(0xffffffff),
    },
    {
      label: 'vectored writes to both streams',
      file: command({
        data: [[0, words(32, 2, 34, 3)], [32, [0, 255, 65, 66, 67]]],
        body: [
          ...check(0, write(1, 0, 2, 16)), ...check(5, load(16)),
          ...check(0, write(2, 8, 1, 16)), ...check(3, load(16)),
        ],
      }),
      stop: exited(), stdout: [0, 255, 65, 66, 67], stderr: [65, 66, 67],
    },
    {
      label: 'short read and end of input',
      file: command({
        data: [[0, words(32, 2, 34, 3)], [32, [65, 65, 65, 65, 65]]],
        body: [
          ...check(0, read(0, 0, 2, 16)), ...check(3, load(16)),
          ...check(0, read(0, 0, 2, 16)), ...check(0, load(16)),
          ...check(0, write(1, 0, 2, 16)),
        ],
      }),
      stop: exited(), input: [0, 255, 66], stdout: [0, 255, 66, 65, 65],
    },
    {
      label: 'bad descriptors preserve the count',
      file: command({
        data: [[0, words(32, 1)], [16, words(123)], [32, [65]]],
        body: [
          ...check(8, read(3, 0, 1, 16)), ...check(123, load(16)),
          ...check(8, write(3, 0, 1, 16)), ...check(123, load(16)),
          ...check(8, read(1, 0, 1, 16)), ...check(123, load(16)),
          ...check(8, write(0, 0, 1, 16)), ...check(123, load(16)),
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), stdout: [65],
    },
    {
      label: 'the descriptor argument is an unsigned word',
      file: command({
        data: [[0, words(32, 1)], [16, words(123)], [32, [65]]],
        body: [...read(0xffffffff, 0, 1, 16), ...check(123, load(16)), ...call(2)],
      }),
      stop: exited(28), modelStop: exited(8),
    },
    {
      label: 'the model checks the open mode even for zero vectors',
      file: command({
        data: [[16, words(123)]], locals: [[1, i32]],
        body: [
          ...write(0, 0, 0, 16), 0x22, 0, 0x45, 0x04, noResult,
          ...check(0, load(16)), 0x05, ...check(123, load(16)), end,
          0x20, 0, ...call(2),
        ],
      }),
      stop: exited(), modelStop: exited(8),
    },
    {
      label: 'a vector count cannot wrap the table extent',
      file: command({ body: [...read(0, 0, 0x80000000, 16), ...call(2)] }),
      stop: exited(28), modelStop: { kind: 'unsupported' },
    },
    ...[[0x80000000, 16], [0, 0x80000000]].map(([table, result]) => ({
      label: `WASI read with an in-bounds ${table ? 'table' : 'result word'} above the signed range`,
      file: command({
        memories: [[63521]], locals: [[1, i32]],
        data: [[table, words(32, 1)], [result, words(123)]],
        body: [
          ...read(0, table, 1, result), 0x22, 0, 0x45, 0x04, noResult,
          ...check(1, load(result)), ...check(90, load(32)),
          0x05, ...check(123, load(result)), ...check(0, load(32)), end,
          0x20, 0, ...call(2),
        ],
      }),
      input: [90], stop: exited(28), modelStop: exited(),
    })),
    {
      label: 'an iovec buffer field may use an in-bounds address above the signed range',
      file: command({
        memories: [[63521]], data: [[0, words(0x80000000, 1)], [0x80000000, [255]]],
        body: [...check(0, write(1, 0, 1, 16)), ...check(1, load(16))],
      }),
      stop: exited(), stdout: [255],
    },
    {
      label: 'a large read capacity can still produce a small result',
      file: command({
        memories: [[63521]], locals: [[1, i32]],
        data: largeVectorData,
        body: [
          ...read(0, 0, 3, 32), 0x22, 0, 0x45, 0x04, noResult,
          ...check(1, load(32)), ...check(90, [...constant(1024), 0x2d, 0, 0]), 0x05,
          ...check(123, load(32)), ...check(65, [...constant(1024), 0x2d, 0, 0]), end,
          0x20, 0, ...call(2),
        ],
      }),
      nodePlatform: 'darwin', input: [90], stop: exited(28), modelStop: exited(),
    },
    {
      label: 'a write count outside the WASI size type overflows',
      file: command({
        memories: [[63521]],
        data: largeVectorData,
        body: [...write(1, 0, 3, 32), ...check(123, load(32)), ...call(2)],
      }),
      nodePlatform: 'darwin', limitNodeFileSize: true, stop: exited(28), modelStop: exited(61),
    },
    {
      label: 'empty vectors transfer no bytes',
      file: command({
        data: [[0, words(32, 1)], [16, words(123)], [32, [65]]],
        body: [
          ...check(0, read(0, 0, 0, 16)), ...check(0, load(16)),
          ...check(0, write(1, 0, 0, 16)), ...check(0, load(16)),
          ...check(0, read(0, 0, 1, 16)), ...check(1, load(16)),
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), input: [66], stdout: [66],
    },
    {
      label: 'read takes the complete vector description before writing',
      file: command({
        data: [[0, words(8, 4, 32, 1)], [16, words(32, 1)]],
        body: [
          ...check(0, read(0, 0, 2, 24)), ...check(5, load(24)),
          ...check(0, load(8)), ...check(0, write(1, 16, 1, 24)),
        ],
      }),
      stop: exited(), input: [0, 0, 0, 0, 97], stdout: [97],
    },
    {
      label: 'out-of-bounds WASI result address',
      file: command({
        data: [[0, words(32, 1)], [32, [65]]], body: [...write(1, 0, 1, 65533), ...call(2)],
      }),
      stop: exited(61), modelStop: { kind: 'unsupported' },
    },
    {
      label: 'core start runs before the exported entry',
      file: command({
        data: [[0, words(32, 1)], [32, [65]]],
        coreStart: store(32, 66),
        body: check(0, write(1, 0, 1, 16)),
      }),
      stop: exited(), stdout: [66],
    },
    {
      label: 'core start uses the same instruction budget as the exported entry',
      file: command({
        data: [[0, words(32, 1)]], coreStart: store(32, 66),
        body: check(0, write(1, 0, 1, 16)),
      }),
      stop: exited(), stdout: [66], modelSteps: 3, modelStop: { kind: 'fuel' }, modelStdout: [],
    },
    {
      label: 'core start trap prevents entry execution',
      file: command({ coreStart: [unreachable], body: exit(12) }),
      stop: { kind: 'trap' },
    },
    {
      label: 'WASI uses the named memory in a multiple-memory module',
      file: command({
        memories: [[1], [1]], wasiMemory: 1,
        data: [[0, words(32, 1), 1], [32, [65]], [32, [66], 1]],
        body: check(0, write(1, 0, 1, 16)),
      }),
      stop: exited(), stdout: [66],
    },
    {
      label: 'cross-memory copy uses the encoded source memory',
      file: command({
        memories: [[1], [1]], data: [[0, words(32, 1)], [32, [65]], [32, [66], 1]],
        body: [
          ...constant(32), ...constant(32), ...constant(1), 0xfc, 10, 0, 1,
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), stdout: [66],
    },
    {
      label: 'passive data is available for memory.init',
      file: command({
        data: [[0, words(32, 3)], [null, [1, 2, 3]]],
        body: [
          ...constant(32), ...constant(0), ...constant(3), 0xfc, 8, 1, 0,
          0xfc, 9, 1,
          ...constant(65536), ...constant(0), ...constant(0), 0xfc, 8, 1, 0,
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), stdout: [1, 2, 3],
    },
    {
      label: 'active element overlay and global initialization',
      file: command({
        data: [[0, words(32, 1)]], globals: [[i32, 0, 66]],
        tableSize: 1, elements: [[0, [4]], [0, [5]]], body: indirectCall(0),
        helpers: [{ body: exit(12) },
          { body: [...constant(32), 0x23, 0, 0x3a, 0, 0, ...check(0, write(1, 0, 1, 16))] }],
      }),
      stop: exited(), stdout: [66],
    },
    {
      label: 'active element outside its table traps on instantiation',
      file: command({ tableSize: 1, elements: [[1, [3]]] }), stop: { kind: 'trap' },
    },
    {
      label: 'an uninitialized table entry traps on indirect call',
      file: command({ tableSize: 1, body: indirectCall(0) }), stop: { kind: 'trap' },
    },
    {
      label: 'memory growth and its limit',
      file: command({
        memories: [[1, 2]], data: [[0, words(65536, 4)]],
        body: [
          ...check(1, memoryGrow(0)), ...check(1, memoryGrow(1)),
          ...check(0, load(65536)), ...store(65536, 0x78563412),
          ...check(-1, memoryGrow(1)), ...check(2, [0x3f, 0]),
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), stdout: [0x12, 0x34, 0x56, 0x78],
    },
    {
      label: 'memory addresses do not wrap at 32 bits',
      file: command({ body: [...constant(-1), 0x28, 2, 1, drop] }), stop: { kind: 'trap' },
    },
    {
      label: 'overlapping memory.copy and byte-sized memory.fill',
      file: command({
        data: [[0, words(32, 8)], [32, [65, 66, 67, 68, 69, 70]]],
        body: [
          ...constant(34), ...constant(32), ...constant(4), 0xfc, 10, 0, 0,
          ...constant(38), ...constant(0x112233ff), ...constant(2), 0xfc, 11, 0,
          ...write(1, 0, 1, 16), drop,
        ],
      }),
      stop: exited(), stdout: [65, 66, 65, 66, 67, 68, 255, 255],
    },
    {
      label: 'integer results reach the host',
      file: command({
        data: [[0, words(32, 8)]],
        body: [
          ...constant(32), ...constant64(0xffffffffffffffffn), ...constant64(1), 0x7c,
          ...constant64(0x0123456789abcdefn), 0x84, 0x37, 3, 0,
          ...check(0, write(1, 0, 1, 16)),
        ],
      }),
      stop: exited(), stdout: [0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01],
    },
    comparisons(32), comparisons(64), arithmetic(32), arithmetic(64),
    ...conversions(), ...integerLoads(), narrowStores(), ...arithmeticTraps(32), ...arithmeticTraps(64),
    ...controlFixtures(),
    {
      label: 'execution trap preserves output',
      file: command({
        data: [[0, words(32, 1)], [32, [66]]],
        body: [...write(2, 0, 1, 16), drop, ...load(65533), drop],
      }),
      stop: { kind: 'trap' }, stderr: [66],
    },
    {
      label: 'data segment at the exclusive end fits when empty',
      file: command({ data: [[65536, []]] }), stop: exited(),
    },
    {
      label: 'data segment past memory traps on instantiation',
      file: command({ data: [[65536, [65]]] }), stop: { kind: 'trap' },
    },
    {
      label: 'unsupported WASI import name',
      file: command({ extraImports: [['missing', 2]] }),
      stop: { kind: 'link' }, modelStop: { kind: 'unsupported' },
    },
    {
      label: 'wrong WASI import signature fails to link in the theory',
      file: command({ extraImports: [['fd_read', 2]] }),
      stop: exited(), modelStop: { kind: 'link' },
    },
    {
      label: 'command entry requires an empty parameter and result signature',
      file: command({ entryType: 3, extraTypes: [[[i32], []]], body: [0x20, 0, drop] }),
      stop: exited(), modelStop: { kind: 'link' },
    },
    {
      label: 'invalid function result stack',
      file: command({ body: constant(1) }),
      stop: { kind: 'compile-error' }, modelStop: { kind: 'invalid' },
    },
    {
      label: 'malformed module header',
      file: Buffer.from([0, 97, 115]),
      stop: { kind: 'compile-error' }, modelStop: { kind: 'malformed' },
    },
  ];
}
