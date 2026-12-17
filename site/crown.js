// One program draws indexed edges, the path ribbon and point sprites.
// Coordinates in the camera and route uniforms are in CSS pixels.
function crown(gl) {
    const program = gl.createProgram();
    function shader(type, source) {
        const s = gl.createShader(type);
        gl.shaderSource(s, "#version 300 es\nprecision highp float;\n" + source);
        gl.compileShader(s);
        gl.attachShader(program, s);
        gl.deleteShader(s);
    }
    shader(gl.VERTEX_SHADER, `
        layout(location=0) in vec3 position;
        layout(location=1) in vec3 before;
        layout(location=2) in float level;
        uniform mat3 rotation;
        uniform vec3 camera, origin;
        uniform vec2 viewport, route[13];
        uniform float mode, mixLevel, pixel, leaves, prefix, divisor, tip, tried, wave, lit;
        out float alpha, halo, mark;

        vec4 clip(vec2 p) {
            return vec4((p / viewport * 2. - 1.) * vec2(1., -1.), 0., 1.);
        }
        void main() {
            halo = mark = 0.;
            if (mode == 1.) {
                // Two triangles per edge. Widen after projection.
                int i = gl_VertexID / 6;
                int k = gl_VertexID % 6;
                vec2 a = route[i], d = route[i+1] - a;
                vec2 normal = vec2(-d.y, d.x) / max(length(d), 0.0001);
                float t = k == 1 || k >= 4 ? clamp(lit - float(i), 0., 1.) : 0.;
                alpha = k == 2 || k == 3 || k == 5 ? 1. : -1.;
                gl_Position = clip(a + t*d + 11.*alpha*normal);
                return;
            }
            vec3 pos = mix(before, position, mixLevel);
            vec3 world = rotation * pos;
            gl_Position = clip(camera.xy + world.xy * vec2(camera.z, -camera.z));
            float front = smoothstep(-1.1, 1., world.z);
            float id = float(gl_VertexID + 1);
            float leaf = step(leaves, id);
            float dense = clamp((level - 4.) / 6., 0., 1.);
            float focus = prefix == 0. ? 1. :
                (id >= prefix && floor(id * divisor / exp2(level) + 0.00001) == prefix ? 1.85 : 0.4);
            halo = id == tip ? step(level - 0.03, lit) : 0.;
            float past = tried - (id - leaves);
            mark = leaf * step(0.5, past);
            float head = mark * (1. - smoothstep(0., max(2., leaves * 0.025), past));
            float ring = wave < 0. ? 0. : 1. - smoothstep(0., 0.115, abs(distance(pos, origin) - wave));
            float flash = max(ring, head);
            if (mode == 2.) {
                float size = mix(8.5, 2.2, dense) * (0.6 + front) + 2. * mark + 4. * flash;
                gl_PointSize = pixel * mix(level == 0. ? 12. : size, 34., halo);
                alpha = (0.21 + 0.72 * front) * mix(1., 0.79, dense) * focus;
                alpha = max(alpha, 0.55 * mark + flash);
            } else {
                alpha = (0.14 + 0.46 * front) * mix(1., 0.40, dense) * focus;
                alpha = alpha * min(1., sqrt(1024. / leaves)) + 0.47 * flash;
            }
            alpha = mix(min(1., alpha) * mix(1., mixLevel, leaf), 1., halo);
        }
    `);
    shader(gl.FRAGMENT_SHADER, `
        uniform float mode, dark, strength;
        in float alpha, halo, mark;
        out vec4 color;
        void main() {
            float a = alpha;
            if (mode == 1.) {
                float r = abs(alpha);
                a = max(1. - smoothstep(0.12, 0.21, r), dark * 0.42 * exp(-5. * r * r)) * strength;
            } else if (mode == 2.) {
                float r = length(gl_PointCoord - 0.5) * 2.;
                if (halo > 0.) {
                    a = 1. - smoothstep(0.24, 0.30, r)
                      + smoothstep(0.42, 0.48, r) - smoothstep(0.54, 0.60, r)
                      + dark * 0.42 * (1. - smoothstep(0.1, 1., r));
                    a *= strength;
                } else {
                    a *= 1. - smoothstep(0.68, 1., r);
                    a *= 1. - mark * (1. - smoothstep(0.28, 0.5, r));
                }
            }
            color = vec4(vec3(dark), clamp(a, 0., 1.));
        }
    `);
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
        throw Error(gl.getProgramInfoLog(program) + gl.getAttachedShaders(program).map(s => gl.getShaderInfoLog(s)));
    }
    gl.useProgram(program);
    gl.enable(gl.BLEND);
    const u = { dark: 1, strength: 1, mixLevel: 1, pixel: 1, leaves: 0, prefix: 0,
        divisor: 1, tip: 0, tried: 0, wave: -1, lit: 0 };
    const locations = {};
    for (const name of [...Object.keys(u), "mode", "rotation", "camera", "origin", "viewport", "route"]) {
        locations[name] = gl.getUniformLocation(program, name);
    }

    // Reuse the same two buffers and their vertex array through every fold.
    const vao = gl.createVertexArray();
    gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer());
    for (let i = 0; i < 3; i++) {
        gl.enableVertexAttribArray(i);
        gl.vertexAttribPointer(i, i === 2 ? 1 : 3, gl.FLOAT, false, 28, 12 * i);
    }
    const cache = [];
    let data, origin = [0,0,0];
    function grow(value, opening = 0) {
        const n = Math.max(1, Math.ceil(value));
        u.mixLevel = value - n + 1;
        if (data && u.leaves === 1 << n && data.opening === opening) return;
        u.leaves = 1 << n;
        data = opening ? paths.layout(n, opening) : (cache[n] ??= paths.layout(n));
        gl.bindVertexArray(vao);
        gl.bufferData(gl.ARRAY_BUFFER, data.points, gl.DYNAMIC_DRAW);
        gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, data.lines, gl.DYNAMIC_DRAW);
    }
    function at(id) {
        const i = (id - 1) * 7, p = data.points;
        const coord = j => p[j+3] + u.mixLevel * (p[j] - p[j+3]);
        return [coord(i), coord(i+1), coord(i+2)];
    }
    const route = new Float32Array(26);
    function draw(m, cx, cy, r, width, height, project) {
        gl.viewport(0, 0, gl.drawingBufferWidth, gl.drawingBufferHeight);
        gl.clear(gl.COLOR_BUFFER_BIT);
        for (const key in u) gl.uniform1f(locations[key], u[key]);
        gl.uniformMatrix3fv(locations.rotation, false, m);
        gl.uniform3f(locations.camera, cx, cy, r);
        gl.uniform3fv(locations.origin, origin);
        gl.uniform2f(locations.viewport, width, height);
        gl.uniform1f(locations.mode, 0);
        gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
        gl.drawElements(gl.LINES, data.lines.length, gl.UNSIGNED_SHORT, 0);
        if (u.tip && u.tip <= data.count) {
            for (let id = u.tip; id; id >>= 1) {
                const p = project(id), i = 2 * paths.depth(id);
                route[i] = p.x;
                route[i+1] = p.y;
            }
            gl.bindVertexArray(null);
            gl.uniform2fv(locations.route, route);
            gl.uniform1f(locations.mode, 1);
            if (u.dark) gl.blendFunc(gl.SRC_ALPHA, gl.ONE);
            gl.drawArrays(gl.TRIANGLES, 0, 6 * paths.depth(u.tip));
            gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
            gl.bindVertexArray(vao);
        }
        gl.uniform1f(locations.mode, 2);
        gl.drawArrays(gl.POINTS, 0, data.count);
    }
    return { u, route, grow, draw, at, pulse(id) { origin = at(id); }, get count() { return data.count; } };
}
