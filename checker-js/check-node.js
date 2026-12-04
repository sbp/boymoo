"use strict";

var fs = require("fs");
var vm = require("vm");

var check = vm.runInThisContext(fs.readFileSync("checker-js/check.js", "ascii") + "\ncheckBoymoo;");
var paths = process.argv.slice(2);
var audit = paths[0] === "--startup-audit";
if (audit) {
    paths.shift();
}
paths.unshift(process.env.BOYMOO_GROUND || "spec/ground.txt");
var inputs = paths.map(function (path) {
    return fs.readFileSync(path, "latin1");
});
if (audit) {
    inputs[5] = true;
}
process.stdout.write(check.apply(null, inputs));
