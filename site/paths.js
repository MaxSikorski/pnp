// The leading 1 marks the root. Each following bit skips (0) or takes (1)
// the next number. Dropping the last bit goes back exactly one fork.
const paths = (() => {
    const depth = node => 31 - Math.clz32(node);
    const index = decisions => decisions.reduce((node, take) => node * 2 + Number(take), 1);
    function read(node, numbers) {
        const level = depth(node);
        const decisions = Array.from({ length: level }, (_, i) => Boolean(node & (1 << (level - i - 1))));
        const values = numbers.filter((_, i) => decisions[i]);
        const sum = values.reduce((total, n) => total + n, 0);
        return { decisions, values, sum, left: 2 ** (numbers.length - level) };
    }

    function* search(numbers, target) {
        const count = 2 ** numbers.length;
        for (let i = 0; i < count; i++) {
            const node = count + i;
            const found = read(node, numbers).sum === target;
            yield { node, tried: i + 1, found };
            if (found) return;
        }
    }

    // Each row holds a position, its previous position and its level.
    // Split each angular interval in half, varying deep radii and heights.
    function layout(n, opening = 0) {
        const count = (2 << n) - 1;
        const points = new Float32Array(count * 7);
        const lines = new Uint16Array((count - 1) * 2);
        function level(d, levels, offset) {
            const start = 1 << d, t = d / levels;
            const spread = Math.min(1, Math.max(0, (d - 5) / 4)) * t;
            const r = Math.sin(1.32 * t);
            const y = 0.63 - 0.25 * t - 0.69 * (1 - Math.cos(t * Math.PI / 2));
            for (let i = 0; i < start; i++) {
                const angle = 2 * Math.PI * (i + 0.5) / start;
                const radius = r + spread * (0.14 * Math.sin(i * 2.4 + d) - 0.055);
                const k = (start + i - 1) * 7 + offset;
                points[k] = radius * Math.sin(angle);
                points[k + 1] = y + spread * 0.069 * Math.sin(i * 1.32 + d * 2);
                points[k + 2] = radius * Math.cos(angle);
            }
        }
        for (let d = 0; d <= n; d++) {
            level(d, opening || n, 0);
            if (d < n) level(d, opening || n - 1 || 1, 3);
        }
        for (let i = 1; i < count; i++) {
            const parent = (i - 1) >> 1;
            lines[i * 2 - 2] = parent;
            lines[i * 2 - 1] = i;
            points[i * 7 + 6] = depth(i + 1);
            // New leaves unfold from exactly where the parent was.
            if (i + 1 >= 1 << n) points.copyWithin(i * 7 + 3, parent * 7 + 3, parent * 7 + 6);
        }
        return { points, lines, count, opening };
    }

    // Quaternions are [x,y,z,w]. Left multiplication turns in screen space.
    const unit = v => {
        const length = Math.hypot(...v);
        return v.map(x => x / length);
    };
    const turn = (axis, t) => [...axis.map(x => x * Math.sin(t / 2)), Math.cos(t / 2)];
    const multiply = ([x,y,z,w], [a,b,c,d]) => unit([
        w*a + x*d + y*c - z*b, w*b + y*d + z*a - x*c,
        w*c + z*d + x*b - y*a, w*d - x*a - y*b - z*c
    ]);
    function slerp(a, b, t) {
        const dot = a.reduce((sum, x, i) => sum + x * b[i], 0);
        const angle = Math.acos(Math.min(1, Math.abs(dot)));
        const weight = v => angle < 0.0001 ? v : Math.sin(angle * v);
        return unit(a.map((x, i) => x * weight(1 - t) + b[i] * weight(t) * (dot < 0 ? -1 : 1)));
    }

    // Column major, shared by the vertex shader and CPU picking.
    const matrix = ([x,y,z,w]) => [
        1-2*(y*y+z*z), 2*(x*y+w*z), 2*(x*z-w*y),
        2*(x*y-w*z), 1-2*(x*x+z*z), 2*(y*z+w*x),
        2*(x*z+w*y), 2*(y*z-w*x), 1-2*(x*x+y*y)
    ];
    function project([x,y,z], m, cx, cy, r) {
        return {
            x: cx + r * (m[0]*x + m[3]*y + m[6]*z),
            y: cy - r * (m[1]*x + m[4]*y + m[7]*z),
            z: -(m[2]*x + m[5]*y + m[8]*z)
        };
    }

    function nearest(x, y, count, project) {
        let best = 0, distance = 22 ** 2, front = Infinity;
        for (let node = 1; node <= count; node++) {
            const p = project(node);
            const squared = (x - p.x) ** 2 + (y - p.y) ** 2;
            if (squared < distance || (squared === distance && p.z < front)) {
                best = node;
                distance = squared;
                front = p.z;
            }
        }
        return best;
    }

    // Try each corner around the tip, then the plot corners if clipped.
    // Penalize crossing a segment between nodes as well as covering a node.
    function label(route, depth, w, h, edge, width, height) {
        const x = route[2*depth], y = route[2*depth+1];
        function sides(a, size, low, high, gap) {
            return [a+gap, a-size-gap].map(v => Math.max(low, Math.min(v, high-size-4)));
        }
        let best = Infinity, result;
        for (const gap of [18, Infinity]) {
            for (const left of sides(x, w, edge, width, gap)) {
                for (const top of sides(y, h, 4, height, gap)) {
                    const covers = (a,b,r) => Math.abs(a-left-w/2) < w/2+r && Math.abs(b-top-h/2) < h/2+r;
                    let score = covers(x,y,18) ? 10000 : 0;
                    for (let i = 0; i < depth*2; i += 2) {
                        const a = route[i], b = route[i+1];
                        const dx = route[i+2] - a, dy = route[i+3] - b;
                        const steps = Math.max(1, Math.ceil(Math.hypot(dx,dy) / 12));
                        for (let j = 0; j < steps; j++) {
                            if (covers(a+dx*j/steps, b+dy*j/steps, 8)) score++;
                        }
                    }
                    if (!score) return [left, top];
                    if (score < best) {
                        best = score;
                        result = [left, top];
                    }
                }
            }
        }
        return result;
    }

    function press(x, y, time) {
        let moved = false;
        return {
            move(px, py) {
                moved ||= Math.hypot(px - x, py - y) >= 6;
                return moved;
            },
            click(px, py, end) {
                return !this.move(px, py) && end - time < 300;
            }
        };
    }

    function trackball() {
        function point(x, y) {
            const r2 = x*x + y*y;
            return unit([x, y, r2 < 0.5 ? Math.sqrt(1 - r2) : 0.5 / Math.sqrt(r2)]);
        }
        function rotate(q, [x,y,z], [a,b,c]) {
            return multiply(unit([y*c-z*b, z*a-x*c, x*b-y*a, 1+x*a+y*b+z*c]), q);
        }

        // Interpolate the first sample at the edge of the 80 ms window.
        const history = [];
        function record(time, q) {
            if (history.at(-1)?.time === time) history.pop();
            history.push({ time, q });
            while (history.length > 1 && history[1].time <= time - 80) history.shift();
        }
        function release(time, q) {
            record(time, q);
            const [first, next] = history;
            history.length = 0;
            if (!next) return null;
            const elapsed = Math.min(80, time - first.time);
            const [a,b,c,d] = slerp(first.q, next.q, (time - elapsed - first.time) / (next.time - first.time));
            const [x,y,z,w] = multiply(q, [-a,-b,-c,d]);
            const speed = Math.atan2(Math.hypot(x,y,z), Math.abs(w)) * 2000 / elapsed;
            if (speed < 0.08) return null;
            return { axis: unit(w < 0 ? [-x,-y,-z] : [x,y,z]), speed };
        }
        return { point, rotate, record, release, clear() { history.length = 0; } };
    }

    // Integral of v(1 - t/4)^3. Sampling the absolute angle avoids frame-rate drift.
    function spinAngle(speed, seconds) {
        return Math.min(speed, 4.6 * Math.PI) * (1 - Math.max(0, 1 - seconds / 4) ** 4);
    }

    return { depth, index, read, search, layout, turn, multiply, slerp, matrix, project,
        nearest, label, press, trackball, spinAngle };
})();
if (typeof module !== "undefined") module.exports = paths;
