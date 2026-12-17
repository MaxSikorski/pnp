const svg = document.querySelector(".tree");
const formatCount = n => n.toLocaleString("en-US");
let shown;
function showCount(count) {
    if (shown === count) return;
    shown = count;
    byId("leaves").textContent = formatCount(count) + " possible picks";
}
const puzzle = (() => {
    const rounds = JSON.parse(byId("rounds").textContent);
    const picks = document.querySelector(".picks");
    const initial = picks.children.length;
    const feedback = byId("feedback");
    const announcer = byId("announcer");
    const add = byId("add");
    const harder = byId("harder");
    const search = byId("try");
    const answer = byId("answer");
    const hard = () => phone.matches ? rounds.phone : rounds.wide;
    const limit = () => hard().numbers.length;
    const openingSize = () => phone.matches &&
        (innerWidth <= 400 || navigator.hardwareConcurrency <= 4 || navigator.deviceMemory <= 4) ? 9 : 10;
    let round = rounds.start, size = initial, node = 0, tried = 0;
    let inputs, numbers, run, preview = false, touched = false;
    let display = drawSVG;
    const summary = () => size + " numbers give " + formatCount(2 ** size) + " possible picks.";
    const progress = () => "Tried " + formatCount(tried) + " of " + formatCount(2 ** size) + ".";

    // Keep the original five levels in the HTML for the no-script puzzle.
    const trail = byId("trail"), leaf = byId("leaf");
    function point(id) {
        const d = paths.depth(id);
        return [(id + 0.5) * 512 / (1 << d) - 768, d * 27];
    }
    let svgSize = initial;
    function drawSVG() {
        if (size !== svgSize) {
            svgSize = size;
            svg.setAttribute("viewBox", "-260 -10 520 " + (27 * size + 27));
            byId("branches").toggleAttribute("hidden", size !== initial);
            let lines = "";
            if (size !== initial) {
                for (let id = 2; id < 2 << size; id++) lines += "M" + point(id >> 1) + "L" + point(id);
            }
            byId("extra").setAttribute("d", lines);
        }
        leaf.toggleAttribute("hidden", !node);
        const points = [];
        for (let id = node; id; id >>= 1) points.push(point(id));
        trail.setAttribute("d", node ? "M" + points.join("L") : "");
        if (node) leaf.setAttribute("transform", "translate(" + points[0] + ")");
    }
    svg.setAttribute("aria-hidden", "true");

    function describe(id) {
        const { values, sum, left } = paths.read(id, numbers);
        const last = values.pop();
        const took = values.length ? values.join(", ") + " and " + last : last || "nothing";
        const next = numbers[paths.depth(id)];
        return "Took " + took + " · sum " + sum + (next ?
            " · " + formatCount(left) + " picks left below · next " + next :
            " · 1 pick · " + (sum === round.target ? "That’s it!" : "target " + round.target));
    }

    function reflect(action, pick) {
        inputs.forEach((input, i) => {
            const open = node !== 0 && i >= pick.decisions.length;
            input.checked = !!pick.decisions[i];
            input.indeterminate = open;
        });
        display({ size, node, tried, action, preview, win: pick.left === 1 && pick.sum === round.target });
    }

    function report(action, prefix = "") {
        const pick = paths.read(node || 1, numbers);
        const { values, sum, left } = pick;
        reflect(action, pick);
        const steps = Math.max(0, values.length - 1);
        const difference = sum - round.target;
        const partial = node && left > 1;
        const verdict = partial ? formatCount(left) + " picks left. Dashed numbers are open." :
            difference === 0 ? "That’s it." : Math.abs(difference) + (difference > 0 ? " over." : " to go.");
        const equation = document.createElement("div");
        equation.className = "equation";
        const check = action === "check";
        equation.textContent = check && steps ? values.join(" + ") + " = " + sum : "Sum " + sum;
        const detail = check ? " " + steps + (steps === 1 ? " addition." : " additions.") : "";
        feedback.replaceChildren(equation, prefix + verdict + detail);
        announcer.textContent = summary() + " Target " + round.target + ". " +
            (node ? describe(node) : "Nothing picked. Sum 0.") + " " + prefix + detail;
    }

    function list(action) {
        numbers = round.numbers.slice(0, size);
        // Clone the original checkbox markup so the accessible names agree.
        const sample = picks.firstElementChild;
        picks.replaceChildren(...numbers.map(value => {
            const label = sample.cloneNode(true);
            label.firstElementChild.value = label.lastElementChild.textContent = value;
            return label;
        }));
        inputs = [...all(".picks input")];
        byId("target").textContent = round.target;
        showCount(2 ** size);
        document.querySelector(".puzzle-note").textContent = summary() +
            " Each extra number doubles the count.";
        add.hidden = size >= limit();
        harder.hidden = round !== rounds.start && size === limit();
        answer.hidden = round !== rounds.start;
        answer.open = false;
        report(action);
    }

    function cancel() {
        if (!run) return;
        clearTimeout(run.timer);
        run = null;
        search.textContent = "Try every pick";
    }
    function interact() {
        cancel();
        touched = true;
        preview = false;
        tried = 0;
    }
    function choose(id) {
        interact();
        node = id;
        report("choose");
    }
    const walk = byId("walk");
    on(walk, "keydown", event => {
        const key = event.key;
        if (!["ArrowLeft", "ArrowRight", "ArrowUp"].includes(key)) return;
        event.preventDefault();
        const here = node || 1;
        if (key === "ArrowUp") choose(Math.max(1, here >> 1));
        else if (paths.depth(here) < size) choose(here * 2 + Number(key === "ArrowRight"));
    });
    on(walk, "click", () => choose(1));
    on(walk, "focus", () => {
        announcer.textContent = "Left skips, right takes, up goes back. " + describe(node || 1);
    });
    function check(action) {
        interact();
        node = paths.index(inputs.map(input => input.checked));
        report(action);
    }
    on(picks, "change", () => check("numbers"));
    click("verify", () => check("check"));
    on(add, "click", () => {
        interact();
        if (size >= limit()) return;
        if (paths.depth(node) === size) node *= 2;
        size++;
        if (round !== rounds.start) round = hard();
        list("add");
        inputs.at(-1).focus({ preventScroll: true });
    });
    function changeRound(next) {
        interact();
        round = next;
        touched = round !== rounds.start;
        size = round === rounds.start ? initial : limit();
        node = 0;
        list("round");
        inputs[0].focus({ preventScroll: true });
    }
    on(harder, "click", () => changeRound(hard()));
    click("reset", () => changeRound(rounds.start));
    on(phone, "change", () => {
        cancel();
        tried = 0;
        if (round !== rounds.start) round = hard();
        size = preview ? openingSize() : Math.min(size, limit());
        while (paths.depth(node) > size) node >>= 1;
        list("resize");
    });

    function stop(reason) {
        cancel();
        report("finish", progress() + " " + reason + " ");
    }
    function step() {
        if (!run || document.hidden) return;
        const now = performance.now();
        if (now < run.next) return schedule();
        // Batch fast rounds, but test every candidate and stop on the first hit.
        const interval = 130 * 0.64 ** (size - initial);
        const batch = Math.min(12, 1 + Math.floor((now - run.next) / interval));
        run.next = Math.max(now, run.next + batch * interval);
        for (let i = 0; i < batch; i++) {
            const result = run.iterator.next().value;
            node = result.node;
            tried = result.tried;
            if (result.found) return stop("Found a pick.");
            if (tried === 2 ** size) return stop("No pick works.");
        }
        if (!motion.matches) reflect("search", paths.read(node, numbers));
        if (!motion.matches || now >= run.update) {
            feedback.textContent = progress();
            run.update = now + 200;
        }
        schedule();
    }
    function schedule() {
        run.timer = setTimeout(step, Math.max(16, run.next - performance.now()));
    }
    on(document, "visibilitychange", () => {
        if (!run) return;
        clearTimeout(run.timer);
        run.next = performance.now();
        step();
    });
    on(search, "click", () => {
        if (run) return stop("Stopped.");
        interact();
        run = { iterator: paths.search(numbers, round.target), next: performance.now(), update: 0 };
        search.textContent = "Stop";
        announcer.textContent = "Trying up to " + formatCount(2 ** size) + " picks in order for " + round.target + ".";
        step();
    });

    list("initial");
    byId("play").hidden = false;
    return {
        choose, describe,
        preview(on) {
            if (touched || on === preview) return;
            preview = on;
            round = on ? rounds.phone : rounds.start;
            size = on ? openingSize() : initial;
            list("fold");
        },
        connect(draw, opening) {
            display = draw || drawSVG;
            if (opening && !touched) return this.preview(true);
            reflect("connect", paths.read(node || 1, numbers));
        }
    };
})();
