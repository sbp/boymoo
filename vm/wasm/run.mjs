// Run a WebAssembly program with WASI preview 1 on the standard streams:
//
//     node --no-warnings vm/wasm/run.mjs PROGRAM < INPUT > OUTPUT
//
// The seed bootstrap/alpha.wasm has three memories, which Node.js allows
// from version 22. Kestrel's own programs have one.
import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";

const wasi = new WASI({ version: "preview1", args: [], env: {}, returnOnExit: true });
const program = await WebAssembly.compile(readFileSync(process.argv[2])).catch((error) => {
  console.error(`Node.js ${process.versions.node} cannot run ${process.argv[2]}: ${error.message}`);
  process.exit(2);
});
const instance = await WebAssembly.instantiate(program, wasi.getImportObject());
process.exitCode = wasi.start(instance);
