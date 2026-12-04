(function (paths) {
    "use strict";

    var inputs = [], count = paths.length, timed = paths[count - 1] === "--timed";
    var audit = paths[0] === "--startup-audit";
    var path, bytes, parts, offset;
    if (timed) {
        count -= 1;
    }
    for (path = audit ? 1 : 0; path < count; path += 1) {
        bytes = readFile(paths[path], "binary");
        if (!(bytes instanceof Uint8Array)) {
            bytes = new Uint8Array(bytes);
        }
        parts = [];
        for (offset = 0; offset < bytes.length; offset += 4096) {
            parts.push(String.fromCharCode.apply(null, bytes.subarray(offset, offset + 4096)));
        }
        inputs.push(parts.join(""));
    }
    if (audit) {
        inputs[5] = true;
    }
    var start = Date.now();
    var verdict = checkBoymoo.apply(null, inputs);
    var elapsed = Date.now() - start;
    print(verdict.slice(0, -1));
    if (timed) {
        print(elapsed);
    }
}(arguments));
