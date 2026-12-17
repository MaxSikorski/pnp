// Yield the first paint to the text and inline SVG. Start WebGL in the
// following task and submit a frame immediately, even with motion off.
if (location.protocol !== "file:" && window.WebGL2RenderingContext &&
    window.IntersectionObserver && window.ResizeObserver) {
    requestAnimationFrame(() => setTimeout(() => {
        try { startTree(); } catch (error) { console.warn("Using the SVG tree.", error); }
    }, 0));
}

function startTree() {
    const canvas = byId("tree"), plot = canvas.parentElement, viewer = byId("viewer");
    const dialog = byId("space"), tip = byId("tip");
    const tools = [canvas, byId("tree-tools"), byId("drag")], hint = byId("hint");
    const gl = canvas.getContext("webgl2", { alpha: true, antialias: true });
    if (!gl) return;
    let tree = crown(gl), u = tree.u;
    const ball = paths.trackball(), pointers = new Map();
    const axis = [0,1,0];
    const orientation = angle => paths.multiply(paths.turn([1,0,0], angle), paths.turn(axis, 0.36));
    const home = orientation(0.32);
    let width, height, cx, cy, radius, zoom = 1, approach = 0, fade = 0;
    let q = home, matrix, spin, view, hover = 0, label = 0, selection, idleAt = 0, timer;
    let growth, beam, pulse, levels = 0, used = false, lost = false;
    let ratio = Math.min(devicePixelRatio, 2), previous = 0;
    const active = () => !lost && !document.hidden && (dialog.open || (visible && fade < 1));
    try { used = !!localStorage.getItem("pnp-tree-used"); } catch {}
    function useTree() {
        if (used) return;
        used = hint.hidden = true;
        try { localStorage.setItem("pnp-tree-used", "1"); } catch {}
    }

    function project(id) {
        return paths.project(tree.at(id), matrix, cx, cy, radius);
    }
    function pick(event) {
        const count = Math.min(tree.count, (2 << selection.size) - 1);
        return paths.nearest(event.offsetX, event.offsetY, count, project);
    }
    function showLabel(id) {
        label = id;
        tip.hidden = !id;
        if (id) tip.textContent = puzzle.describe(id);
    }

    // ResizeObserver gives the label's actual dimensions before paint.
    // No pointer handler has to force a layout to measure new text.
    let box;
    function placeLabel() {
        if (!box || !label || label > tree.count) return;
        const w = box.inlineSize, h = box.blockSize;
        const edge = phone.matches || dialog.open ? 4 : width * (0.4 + 0.08 * approach);
        const [x,y] = paths.label(tree.route, paths.depth(label), w, h, edge, width, height);
        tip.style.transform = "translate(" + x + "px," + y + "px)";
    }
    new ResizeObserver(([entry]) => {
        box = entry.borderBoxSize[0];
        placeLabel();
    }).observe(tip);

    function draw() {
        matrix = paths.matrix(q);
        const wide = !phone.matches && !dialog.open;
        cx = width * (wide ? 0.695 + 0.04 * approach : 0.5);
        cy = height / 2;
        const up = Math.abs(matrix[4]);
        const extent = Math.max(0.65, 0.39 * up + 1.06 * Math.sqrt(Math.max(0, 1 - up * up)));
        radius = Math.max(10, Math.min((width - cx - 8) / 1.13, (cy - 8) / extent)) * zoom;
        tree.draw(matrix, cx, cy, radius, width, height, project);
        placeLabel();
        if (canvas.hidden) {
            svg.setAttribute("hidden", "");
            for (const el of tools) el.hidden = false;
            hint.hidden = used;
        }
    }
    function resize() {
        canvas.width = width * ratio;
        canvas.height = height * ratio;
        u.pixel = ratio * Math.min(1.15, Math.max(0.72, width / 500), Math.max(0.7, height / 320));
        wake();
    }
    function rest() {
        idleAt = performance.now() + 3500;
        clearTimeout(timer);
        if (!motion.matches) timer = setTimeout(wake, 3510);
    }
    function catchSpin() {
        spin = view = null;
        rest();
    }
    function grow(value, opening) {
        levels = value;
        tree.grow(levels, opening);
        showCount(u.leaves);
    }
    function settle() {
        growth = null;
        grow(selection.size);
    }
    function light(id, animate = false, example = false) {
        u.tip = id;
        u.strength = 1;
        u.lit = Math.max(0, paths.depth(id));
        beam = animate && u.lit && !motion.matches && { start: performance.now(), example };
        wake();
    }
    function select(state) {
        const { size, node, tried, action, win } = state;
        const opening = !selection;
        selection = state;
        hover = 0;
        canvas.style.cursor = "";
        u.tried = tried;
        u.prefix = node && paths.depth(node) < size ? node : 0;
        u.divisor = 1 << Math.max(0, paths.depth(node));
        if (action === "choose") {
            useTree();
            catchSpin();
        }
        if (!motion.matches && levels !== size &&
            (opening ? !interrupted : action === "add" || !node && action !== "motion")) {
            growth = { from: opening ? 0.05 : levels, start: performance.now(), opening };
            grow(growth.from, opening ? size : 0);
        } else settle();
        const trace = action === "choose" && paths.depth(node) === size && !motion.matches;
        light(node, trace);
        showLabel(action === "choose" ? node : 0);
        u.wave = -1;
        pulse = null;
        if (win && !motion.matches && ["choose", "numbers", "finish"].includes(action)) {
            tree.pulse(node);
            pulse = performance.now() + (trace ? 200 : 0);
        }
    }
    function finishOpening() {
        if (growth?.opening) settle();
        if (beam?.example) light(selection.node);
    }
    const speed = speedGuard();
    treeFrame = now => {
        if (!active() || !width || !height) {
            previous = 0;
            return;
        }
        const ms = previous ? now - previous : 0;
        if (interrupted) finishOpening();
        const turning = !motion.matches && !pointers.size && !hover && !spin && !view &&
            selection.action !== "search" && now >= idleAt;
        if (spin) {
            const t = Math.max(0, now - spin.start) / 1000;
            q = paths.multiply(paths.turn(spin.axis, paths.spinAngle(spin.speed, t)), spin.q);
            if (t >= 4) catchSpin();
        } else if (view) {
            const t = 1 - (1 - clamp((now - view.start) / 450)) ** 5;
            q = paths.slerp(view.q, view.to, t);
            if (view.reset) zoomBy((view.zoom + (1 - view.zoom) * t) / zoom);
            if (t === 1) view = null;
        } else if (turning) {
            q = paths.multiply(paths.turn(axis, Math.min(ms, 40) * 0.000026), q);
        }
        if (growth) {
            const { from, start, opening } = growth, size = selection.size;
            const t = clamp((now - start) / (opening ? 680 : 350));
            if (t < 1) grow(from + (size - from) * t*t*(3 - 2*t), opening ? size : 0);
            else {
                settle();
                if (opening && selection.preview && !used) {
                    light(Number(canvas.dataset.example) << (size - 9), true, true);
                }
            }
        }
        if (beam) {
            const t = clamp((now - beam.start) / 200, 0.04, 1);
            u.lit = paths.depth(u.tip) * t;
            if (t === 1) {
                if (!beam.example) beam = null;
                else {
                    u.strength = (1 - clamp((now - beam.start - 200) / 650)) ** 3;
                    if (!u.strength) light(selection.node);
                }
            }
        }
        if (pulse && now >= pulse) {
            const t = clamp((now - pulse) / 850);
            u.wave = t < 1 ? 2.6 * (2*t - t*t) : -1;
            if (t === 1) pulse = null;
        }
        const moving = spin || turning || growth || view || beam || pulse;
        const next = speed(now, moving || dragging ? ms : 0, ratio, devicePixelRatio);
        if (ratio !== next) {
            ratio = next;
            resize();
        }
        draw();
        previous = moving || dragging ? now : 0;
        if (moving) wake();
    };

    function setView(name) {
        catchSpin();
        preview(0);
        const reset = name === "reset";
        const to = reset ? home : orientation({ top: Math.PI / 2, side: 0, under: -Math.PI / 2 }[name]);
        if (motion.matches) {
            q = to;
            if (reset) zoomBy(1 / zoom);
        } else view = { start: performance.now(), q, zoom, to, reset };
        wake();
    }
    function preview(id) {
        if (id === hover) return;
        hover = id;
        canvas.style.cursor = id ? "pointer" : "";
        light(id || selection.node);
        showLabel(id || selection.node);
    }
    function zoomBy(factor) {
        zoom = Math.min(4, Math.max(0.65, zoom * factor));
        byId("scale").textContent = Math.round(zoom * 100) + "%";
        byId("out").disabled = zoom <= 0.65;
        byId("in").disabled = zoom >= 4;
        wake();
    }
    let anchor, press, pinch, dragging, down, dragRadius;
    function point(event) {
        return ball.point((event.offsetX - cx) / dragRadius, (cy - event.offsetY) / dragRadius);
    }
    function gap() {
        const [a, b] = pointers.values();
        return Math.max(1, Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY));
    }
    on(canvas, "pointerdown", event => {
        if (event.button !== 0 || (pointers.size && !dialog.open) || pointers.size >= 2) return;
        catchSpin();
        canvas.setPointerCapture(event.pointerId);
        pointers.set(event.pointerId, event);
        ball.clear();
        if (pointers.size === 2) {
            press = null;
            pinch = gap();
            return;
        }
        press = paths.press(event.clientX, event.clientY, event.timeStamp);
        down = event;
        dragRadius = radius;
        anchor = point(event);
        finishOpening();
        dragging = false;
        ball.record(event.timeStamp, q);
    });
    function move(event) {
        if (!pointers.has(event.pointerId)) {
            if (!pointers.size && event.pointerType === "mouse" && !spin && !view && !growth && (!beam || !selection.node)) {
                preview(pick(event));
            }
            return;
        }
        pointers.set(event.pointerId, event);
        if (pointers.size === 2) {
            const distance = gap();
            zoomBy(distance / pinch);
            pinch = distance;
            return;
        }
        if (!press || !press.move(event.clientX, event.clientY)) return;
        const next = point(event);
        if (!dragging) {
            if (event.pointerType === "touch" && !dialog.open &&
                Math.abs(event.clientY - down.clientY) > Math.abs(event.clientX - down.clientX)) {
                press = null;
                return;
            }
            dragging = true;
            useTree();
            preview(0);
            showLabel(0);
            canvas.style.cursor = "grabbing";
        }
        q = ball.rotate(q, anchor, next);
        anchor = next;
        ball.record(event.timeStamp, q);
        wake();
    }
    on(canvas, "pointermove", move);
    function release(event) {
        if (!pointers.has(event.pointerId)) return;
        const up = event.type === "pointerup";
        const previous = pointers.get(event.pointerId);
        if (up && (previous.clientX !== event.clientX || previous.clientY !== event.clientY)) move(event);
        pointers.delete(event.pointerId);
        if (up && press?.click(event.clientX, event.clientY, event.timeStamp)) {
            puzzle.choose(pick(event));
        } else if (up && press && dragging && !motion.matches) {
            const flick = ball.release(event.timeStamp, q);
            if (flick) spin = { ...flick, start: performance.now(), q };
        }
        canvas.style.cursor = "";
        press = null;
        dragging = false;
        rest();
        wake();
    }
    for (const name of ["pointerup", "pointercancel", "lostpointercapture"]) on(canvas, name, release);
    on(canvas, "pointerleave", () => { if (!pointers.size) preview(0); });
    on(canvas, "wheel", event => {
        if (!dialog.open) return;
        event.preventDefault();
        catchSpin();
        zoomBy(Math.exp(-event.deltaY * (event.deltaMode ? 0.04 : 0.0015)));
    }, { passive: false });

    click("explore", () => {
        catchSpin();
        useTree();
        dialog.append(viewer);
        dialog.showModal();
        byId("close-view").focus();
        wake();
    });
    click("close-view", () => dialog.close());
    on(dialog, "close", () => {
        catchSpin();
        pointers.clear();
        stage.append(viewer);
        zoomBy(1 / zoom);
        wake();
        byId("explore").focus({ preventScroll: true });
    });
    on(dialog, "keydown", event => {
        if (event.key !== "Tab") return;
        const first = dialog.querySelector("button"), last = byId("walk");
        if (document.activeElement === (event.shiftKey ? first : last)) {
            event.preventDefault();
            (event.shiftKey ? last : first).focus();
        }
    });
    click("views", event => {
        if (event.target.dataset.view) setView(event.target.dataset.view);
    });
    click("in", () => zoomBy(1.25));
    click("out", () => zoomBy(0.8));

    treeTheme = () => {
        u.dark = Number(root.dataset.theme !== "light");
        wake();
    };
    new ResizeObserver(([entry]) => {
        if (width === entry.contentRect.width && height === entry.contentRect.height) return;
        ({ width, height } = entry.contentRect);
        resize();
        if (active() && width && height) draw();
    }).observe(plot);
    on(document, "visibilitychange", () => {
        previous = 0;
        if (spin) catchSpin();
    });
    on(motion, "change", () => {
        catchSpin();
        if (!lost) select({ ...selection, action: "motion" });
        measure();
    });
    on(canvas, "webglcontextlost", event => {
        event.preventDefault();
        lost = true;
        if (dialog.open) dialog.close();
        for (const el of tools) el.hidden = true;
        hint.hidden = true;
        svg.removeAttribute("hidden");
        showLabel(0);
        pointers.clear();
        puzzle.connect(null);
        puzzle.preview(false);
    });
    on(canvas, "webglcontextrestored", () => {
        tree = crown(gl);
        u = tree.u;
        lost = false;
        treeTheme();
        resize();
        puzzle.connect(select);
        measure();
    });

    treeScroll = (progress, opacity) => {
        if (dialog.open || lost) return;
        if (interrupted) finishOpening();
        approach = motion.matches ? Number(progress > 0.5) : clamp(progress);
        fade = clamp(opacity);
        stage.style.opacity = 1 - fade;
        puzzle.preview(progress < 0.18);
    };
    width = plot.clientWidth;
    height = plot.clientHeight;
    treeTheme();
    resize();
    puzzle.connect(select, pageProgress < 0.18);
    treeFrame(performance.now());
}

// Require a continuous run of moving frames. One missed vsync must
// never turn a healthy display into a permanently soft one.
function speedGuard() {
    let start, slow = 0, fast = 0, device;
    return (now, ms, ratio, dpr) => {
        start ??= now;
        const cap = Math.min(dpr, 2);
        if (device !== dpr) {
            device = dpr;
            ratio = cap;
            ms = 0;
        }
        if (now - start - ms < 2000 || ms > 100 || ms <= 0) ms = 0;
        slow = ms > 20 ? slow + ms : 0;
        fast = ms && ms <= 18 ? fast + ms : 0;
        if (slow >= 3000) {
            slow = 0;
            return Math.max(Math.min(cap, 1.5), ratio - 0.5);
        }
        if (fast >= 5000) {
            fast = 0;
            return cap;
        }
        return ratio;
    };
}
