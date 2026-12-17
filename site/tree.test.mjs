// Run with node site/tree.test.mjs. All imports are local.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";
import paths from "./paths.js";

const file = name => readFileSync(new URL(name, import.meta.url), "utf8");
const rounds = JSON.parse(file("template.html").match(/id="rounds">([^<]+)/)[1]);
const close = (a, b, tolerance = 1e-9) => assert.ok(Math.abs(a - b) < tolerance, a + " != " + b);
const first = rounds.start.numbers.slice(0, 5);
const hard = rounds.phone.numbers;
for (const numbers of [first, hard]) {
    let checked = 0;
    function visit(id, choices, values) {
        const actual = paths.read(id, numbers);
        assert.deepEqual(actual.decisions, choices);
        assert.equal(paths.index(actual.decisions), id);
        assert.deepEqual(actual.values, values);
        assert.equal(actual.sum, values.reduce((a, b) => a + b, 0));
        assert.equal(actual.left, 2 ** (numbers.length - choices.length));
        checked++;
        if (choices.length < numbers.length) {
            visit(id * 2, [...choices, false], values);
            visit(id * 2 + 1, [...choices, true], [...values, numbers[choices.length]]);
        }
    }
    visit(1, [], []);
    assert.equal(checked, 2 ** (numbers.length + 1) - 1);
    console.log(checked + " nodes passed round trips, values, sums and remaining picks.");
}

for (const [numbers, target, count] of [
    [first, 25, 22], [hard.slice(0, 9), 441, 503], [hard, 441, 1005],
    [rounds.wide.numbers, 441, 2802], [first, 0, 1], [first, -1, 32]
]) {
    const results = [...paths.search(numbers, target)];
    assert.equal(results.length, count);
    results.forEach(({ node, tried, found }, i) => {
        assert.equal(node, 2 ** numbers.length + i);
        assert.equal(tried, i + 1);
        assert.equal(found, target >= 0 && i === count - 1);
    });
}
console.log("Search passed in order through the first hit or exhaustion (6 cases).");

assert.ok(paths.press(5, 5, 10).click(8, 10, 309));
assert.ok(!paths.press(5, 5, 10).click(5, 5, 310));
assert.ok(!paths.press(5, 5, 10).click(11, 5, 90));
const drag = paths.press(0, 0, 0);
drag.move(5, 5);
assert.ok(!drag.click(0, 0, 50));
assert.equal(paths.nearest(22, 0, 1, () => ({ x: 0, y: 0, z: 0 })), 1);
assert.equal(paths.nearest(22.01, 0, 1, () => ({ x: 0, y: 0, z: 0 })), 0);
console.log("Click thresholds, out-and-back drag and 44 px target passed.");

function vector(actual, expected, tolerance) {
    assert.equal(actual.length, expected.length);
    expected.forEach((x, i) => close(actual[i], x, tolerance));
}
const { turn, multiply, slerp, matrix, project } = paths;
const identity = [0,0,0,1], right = [1,0,0], up = [0,1,0], front = [0,0,1];
const quarter = axis => turn(axis, Math.PI / 2);
const apply = (q, point) => {
    const { x,y,z } = project(point, matrix(q), 0, 0, 1);
    return [x,-y,-z];
};
vector(matrix(identity), [1,0,0,0,1,0,0,0,1]);
vector(quarter(front), [0,0,Math.SQRT1_2,Math.SQRT1_2]);
vector(matrix(quarter(front)), [0,1,0,-1,0,0,0,0,1]);
vector(apply(quarter(up), front), right);
vector(apply(quarter(right), up), front);
vector(multiply(quarter(right), quarter(up)), [0.5,0.5,0.5,0.5]);
vector(apply(multiply(quarter(up), quarter(right)), up), right);
vector(slerp(identity, [0,1,0,0], 0.5), quarter(up));
vector(slerp(identity, [0,0,0,-1], 0.25), identity);
vector(Object.values(project([2,3,4], matrix(quarter(front)), 500, 300, 20)), [440,260,-4]);
console.log("Known quaternion products, shortest arcs, matrices and screen projection passed.");

const ball = paths.trackball();
const axis = [1,2,-3].map(x => x / Math.sqrt(14));
let last = ball.point(0, 0), q = identity;
for (let i = 0; i < 10000; i++) {
    const next = ball.point(Math.sin(i / 80), 1.5 * Math.cos(i / 50));
    const from = apply([-q[0], -q[1], -q[2], q[3]], last);
    q = ball.rotate(q, last, next);
    close(Math.hypot(...q), 1);
    vector(apply(q, from), next);
    last = next;
}
const atTime = ms => turn(axis, 2 * Math.PI * ms / 1000);
ball.record(0, q);
for (const t of [70, 100, 125]) ball.record(t, atTime(t));
const flick = ball.release(160, atTime(160));
vector(flick.axis, axis);
close(flick.speed, 2 * Math.PI, 1e-6);
ball.record(0, q);
ball.record(50, atTime(50));
assert.equal(ball.release(140, atTime(50)), null);
function sample(speed, rate) {
    let total = 0, previous = Infinity;
    for (let i = 1; i <= rate * 5; i++) {
        const change = paths.spinAngle(speed, i / rate) - paths.spinAngle(speed, (i - 1) / rate);
        assert.ok(change >= 0 && change <= previous);
        total += change;
        previous = change;
    }
    return total;
}
for (const speed of [1, flick.speed, 1000]) {
    close(sample(speed, 60), sample(speed, 120));
    assert.ok(sample(speed, 60) <= 5 * Math.PI);
}
close(sample(flick.speed, 60), 2 * Math.PI, 1e-6);
close(sample(1000, 120), 4.6 * Math.PI);
console.log("10,000 trackball steps, 80 ms release, still hold and bounded 60/120 Hz spin passed.");

for (const n of [10,12]) {
    const times = [];
    for (let i = 0; i < 21; i++) {
        const start = performance.now();
        const { points, lines, count } = paths.layout(n);
        times.push(performance.now() - start);
        assert.ok(points instanceof Float32Array && lines instanceof Uint16Array);
        assert.equal(count, (2 << n) - 1);
        assert.equal(points.length, 7 * count);
        for (let j = 1; j < count; j++) {
            assert.equal(lines[2*j - 2], (j-1) >> 1);
            assert.equal(lines[2*j - 1], j);
            assert.equal(points[7*j + 6], paths.depth(j+1));
        }
    }
    const first = times[0], median = times.sort((a,b) => a-b)[10];
    console.log(n + " levels, CPU build in ms: first " + first.toFixed(3) + ", median of 21 " + median.toFixed(3));
    if (n === 10) assert.ok(median < 10);
}

// Record the renderer's actual calls. Check both sides of the GLSL interface,
// including the types and the indexed/non-indexed draw counts. No GPU needed.
const sources = {}, attributes = {}, uniforms = {}, draws = [];
const gl = {
    VERTEX_SHADER: "vertex", FRAGMENT_SHADER: "fragment", TRIANGLES: "ribbon",
    LINES: "edges", POINTS: "dots", FLOAT: "float", UNSIGNED_SHORT: "uint16",
    createShader: type => type,
    shaderSource(type, source) { sources[type] = source; },
    getProgramParameter: () => true,
    getUniformLocation: (_, name) => name,
    vertexAttribPointer(i, size, type, normalized, stride, offset) {
        assert.equal(type, "float");
        assert.equal(normalized, false);
        assert.equal(stride, 28);
        assert.equal(offset, 12 * i);
        attributes[i] = size === 1 ? "float" : "vec" + size;
    },
    drawArrays(type, first, count) { assert.equal(first, 0); draws.push([type, count]); },
    drawElements(type, count, format, offset) {
        assert.equal(format, "uint16");
        assert.equal(offset, 0);
        draws.push([type, count]);
    }
};
for (const method of `createProgram compileShader attachShader deleteShader linkProgram useProgram
enable createVertexArray bindVertexArray createBuffer bindBuffer enableVertexAttribArray bufferData
viewport clear blendFuncSeparate blendFunc`.split(/\s+/)) gl[method] = () => ({});
for (const [method, type, length] of [
    ["1f","float",1], ["2f","vec2",2], ["3f","vec3",3], ["2fv","vec2[13]",26],
    ["3fv","vec3",3], ["Matrix3fv","mat3",9]
]) {
    gl["uniform" + method] = (name, ...values) => {
        if (type === "mat3") assert.equal(values.shift(), false);
        if (method.endsWith("v")) values = [...values[0]];
        assert.equal(values.length, length, name);
        assert.ok(values.every(Number.isFinite), name);
        uniforms[name] = type;
    };
}
const crown = runInNewContext(file("crown.js") + "\ncrown", { paths });
const tree = crown(gl);
const eye = matrix(identity);
for (let n = 1; n <= 12; n++) {
    const leaves = 1 << n;
    tree.grow(n - 0.99999999);
    assert.equal(tree.count, 2 * leaves - 1);
    for (let leaf = leaves; leaf < 2 * leaves; leaf++) {
        vector(tree.at(leaf), tree.at(leaf >> 1), 1e-6);
    }
    tree.grow(n);
    tree.u.tip = tree.count;
    tree.draw(eye, 630, 300, 300, 930, 600, id => project(tree.at(id), eye, 630, 300, 300));
    assert.deepEqual(draws.splice(0), [["edges", 2*(tree.count-1)], ["ribbon", 6*n], ["dots", tree.count]]);
}
function declarations(source, kind) {
    const result = {};
    for (const [,type,names] of source.matchAll(new RegExp(kind + " (\\w+) ([^;]+);", "g"))) {
        for (const name of names.split(/,\s*/)) {
            const [key, array = ""] = name.split(/(?=\[)/);
            result[key] = type + array;
        }
    }
    return result;
}
const declared = {};
for (const [stage, source] of Object.entries(sources)) {
    const expected = declarations(source, "uniform");
    for (const key in expected) assert.equal(uniforms[key], expected[key], stage + ": " + key);
    Object.assign(declared, expected);
    console.log(stage + " uniforms matched: " + Object.keys(expected).join(", "));
}
assert.deepEqual(declared, uniforms);
const inputs = {};
for (const [,location,type,name] of sources.vertex.matchAll(/layout\(location=(\d+)\) in (\w+) (\w+);/g)) {
    inputs[location] = type;
    assert.equal(name, ["position","before","level"][location]);
}
assert.deepEqual(inputs, attributes);
assert.deepEqual(declarations(sources.vertex, "out"), declarations(sources.fragment, "in"));
console.log("Attributes position, before, level and all varyings matched (mock WebGL2).");

tree.grow(10);
const screen = id => project(tree.at(id), eye, 630, 300, 300);
const mirrored = screen(21);
assert.equal(paths.nearest(mirrored.x, mirrored.y, tree.count, screen), 18);
for (let i = 0; i < 32; i++) {
    const a = i * 0.71, b = 0.36 + i * 1.39, c = i * 0.85, r = 300 * (0.65 + i / 10);
    const m = matrix(multiply(turn(right,a), multiply(turn(up,b), turn(front,c))));
    for (const id of [1, 3, 21, 973, 1024, 1701, 2047]) {
        // Independent rotation by successive Z, Y and X plane rotations.
        const [x,y,z] = tree.at(id);
        const x1 = x*Math.cos(c) - y*Math.sin(c), y1 = x*Math.sin(c) + y*Math.cos(c);
        const x2 = x1*Math.cos(b) + z*Math.sin(b), z2 = z*Math.cos(b) - x1*Math.sin(b);
        const y2 = y1*Math.cos(a) - z2*Math.sin(a);
        assert.equal(paths.nearest(630 + x2*r, 300 - y2*r, tree.count, n =>
            project(tree.at(n), m, 630, 300, r)), id);
    }
}
console.log("Unfolding through 4,096 leaves, ribbon lengths and 224 rotated/zoomed picks passed.");

const guard = runInNewContext(file("tree.js") + "\nspeedGuard()", { location: { protocol: "file:" } });
let now = 0, ratio = guard(0, 0, 2, 2);
function frames(count, ms, expected) {
    for (let i = 0; i < count; i++) {
        ratio = guard(now += ms, ms, ratio, 2);
        assert.equal(ratio, expected);
    }
}
frames(80 + 119, 25, 2);
frames(1, 101, 2);
frames(119, 25, 2);
frames(1, 0, 2);
frames(119, 25, 2);
frames(1, 25, 1.5);
frames(200, 25, 1.5);
frames(312, 16, 1.5);
frames(1, 16, 2);
frames(1000, 1000 / 60, 2);
console.log("DPR warmup, gaps, pause, 3 s drop, 1.5 floor, 5 s recovery and steady 60 Hz passed.");

// The first candidate would cross the lit edge, despite both endpoints
// being clear. A label near a boundary must also stay inside the plot.
assert.deepEqual(paths.label([390,390,200,200], 1, 90, 40, 4, 400, 400), [218,142]);
for (const x of [4, 187, 371]) {
    for (const y of [4, 105, 206]) {
        const [l,t] = paths.label([187,90,x,y], 1, 300, 60, 4, 375, 210);
        assert.ok(l >= 4 && l <= 71 && t >= 4 && t <= 146);
        assert.ok(x <= l-18 || x >= l+318 || y <= t-18 || y >= t+78);
    }
}
console.log("Label placement passed for a crossing edge and nine phone positions.");
