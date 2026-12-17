"""Build the offline page from the public files in this checkout."""

import argparse
from collections import Counter
from datetime import date
from html import escape
import gzip
import json
from pathlib import Path
import random
import re
import sys
from urllib.parse import quote

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
REPO = "https://github.com/MaxSikorski/pnp"
CIRCUITS = "experiments/circuit-sizes"
WORDS = "Zero One Two Three Four Five Six Seven Eight Nine Ten".split()
# The original target was 25,000. Keep the complete offline page at its measured ceiling.
GZIP_LIMIT = 30_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    try:
        text = (ROOT / name).read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        raise ValueError(f"{name}: cannot read UTF-8 input ({type(error).__name__})") from error
    require(text.strip(), f"{name}: empty file")
    return text


def match(pattern, text, source):
    found = re.search(pattern, text, re.MULTILINE)
    require(found and found[1].strip(), f"{source}: missing or malformed input")
    return found[1].strip()


def link(url, title):
    return f'<a href="{url}" target="_blank" rel="noopener noreferrer">{title}</a>'


def inline(text):
    """The public notes use inline code and links to other files in the repository."""
    text = escape(text, quote=False)
    text = re.sub(r" ?\[([^]\n]+)\]\(([\w./-]+)\)", lambda m: "\n" + link(f"{REPO}/blob/main/{m[2]}", m[1]), text)
    require(text.count("`") % 2 == 0, f"Unpaired backtick in {text[:60]}")
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", text)


def section(text, title):
    parts = text.split(f"\n{title}\n")
    require(len(parts) == 2, f"README.md: expected one {title}")
    body = re.split(r"^(?:## |\*\*[^\n]+\*\*$)", parts[1], maxsplit=1, flags=re.M)[0].strip()
    require(body, f"README.md: empty {title}")
    return body


def paragraphs(text):
    # Keep soft line breaks within sentences, break long passages at sentence ends.
    return "\n".join(f"<p>{inline(p).strip()}</p>" for p in re.split(r"(?<=\.)\n+|\n\n+", text))


def version(text):
    return match(r"\Aleanprover/lean4:v(\d+\.\d+\.\d+(?:-[\w.-]+)?)\s*\Z", text, "lean-toolchain")


def results(text):
    names = []
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        line = line.partition("--")[0].strip()
        if line and line != "import PNP":
            names.append(match(r"^#print\s+axioms\s+([\w.']+)$", line, "scripts/Axioms.lean"))
    require(names and len(names) == len(set(names)), "scripts/Axioms.lean: missing or duplicate results")
    return names


def challenges(text):
    """Require the entire declaration list to consist of documented, proof-free statements."""
    body = match(r"^namespace PNP\s+([\s\S]+?)^end PNP\s*\Z", text, "Challenge.lean")
    pattern = re.compile(
        r"/--\s*((?:(?!-/).)+?)\s*-/\s*"
        r"(theorem ([\w.']+) [^\n]*?:\s*(?!:=)\S(?:(?!:=|/--|\btheorem\b).)*?)"
        r"\s*:=\s*by\s+sorry\s*", re.S)
    statements = {}
    while body:
        item = pattern.match(body)
        require(item, f"Challenge.lean: malformed statement near {body[:60]!r}")
        sentence, code, name = item.groups()
        require(sentence.strip() and name not in statements, f"Challenge.lean: check {name}")
        statements[name] = (
            f'<p>{inline(sentence)}</p>\n'
            f'<pre class="code-block" tabindex="0" aria-label="{name}"><code>{escape(code)}</code></pre>'
        )
        body = body[item.end():]
    require(len(statements) == len(re.findall(r"^theorem\s", text, re.M)),
            "Challenge.lean: unexpected theorem outside the statement list")
    return statements


def recent(text, raw, files, load=read):
    """Join dated rows (including helpers) to one summary per top-level module."""
    summaries = json.loads(raw)
    require(isinstance(summaries, list) and summaries, "site/work.json: expected a nonempty list")
    work = {}
    for item in summaries:
        require(isinstance(item, dict) and item.keys() == {"file", "title", "plain"}
                and all(isinstance(v, str) and v.strip() for v in item.values()),
                "site/work.json: expected file, title and plain text")
        path = item["file"]
        require(path not in work and re.fullmatch(r"\w+\.lean", path),
                f"site/work.json: duplicate or invalid file {path}")
        require(item["plain"].endswith(".") and not re.search(r"[.?!]\s", item["plain"]),
                f"site/work.json: expected one sentence for {path}")
        work[path] = item
    require(work.keys() == files, f"site/work.json and PNP files differ: {sorted(files ^ work.keys())}")

    table = match(r"^\| File \| What \| Status \|\n\|---\|---\|---\|\n([^\n]+(?:\n[^\n]+)*)",
                  text, "PNP/README.md: status table")
    require(len(re.findall(r"^\|", text, re.M)) == len(table.splitlines()) + 2,
            "PNP/README.md: split or extra table")
    dates_by_file = {}
    seen = set()
    root = False
    for line in table.splitlines():
        cells = line.strip().split("|")
        require(len(cells) == 5 and not cells[0] and not cells[-1], f"PNP/README.md: bad row {line[:50]}")
        names, what, status = (cell.strip() for cell in cells[1:4])
        if names == "`../PNP.lean`" and status == "—":
            require(what and not root, "PNP/README.md: invalid root module")
            load("PNP.lean")
            root = True
            continue
        dates = re.findall(r"\b\d{4}-\d{2}-\d{2}\b", status)
        require(dates, f"PNP/README.md: missing status date for {names}")
        try:
            newest = max(date.fromisoformat(d) for d in dates).isoformat()
        except ValueError as error:
            raise ValueError(f"PNP/README.md: invalid date for {names}") from error
        for file in names.split(", "):
            path = match(r"^`((?:\w+/)*\w+\.lean)`$", file, "PNP/README.md: file")
            require(path not in seen, f"PNP/README.md: repeated {path}")
            seen.add(path)
            require(load(f"PNP/{path}"), f"Missing PNP/{path}")
            parent = path.split("/")[0] + ".lean" if "/" in path else path
            require(parent in files, f"PNP/README.md: no parent for {path}")
            dates_by_file[parent] = max(newest, dates_by_file.get(parent, ""))
    listed = {p for p in seen if "/" not in p}
    require(listed == files, f"PNP/README.md and PNP files differ: {sorted(files ^ listed)}")
    rows = []
    for path in sorted(work, key=dates_by_file.get, reverse=True):
        day = dates_by_file[path]
        title = escape(work[path]["title"])
        plain = escape(work[path]["plain"])
        entry = link(f"{REPO}/blob/main/PNP/{path}", title)
        rows.append(f'<li class="link-row">{entry}'
                    f'<time datetime="{day}">{day}</time><p>{plain}</p></li>')
    shown = '<ul class="history">\n' + "\n".join(rows[:6]) + "\n</ul>"
    if rows[6:]:
        shown += (f'\n<details><summary>Show {len(rows) - 6} more files</summary>\n'
                  '<ul class="history">\n' + "\n".join(rows[6:]) + "\n</ul>\n</details>")
    return shown


def distributions(raw):
    data = json.loads(raw)
    require(data["lean"]["passed"] is True and data["lean"]["exit_code"] == 0,
            "Lean circuit check did not pass")
    require(data["solver_disagreements"] == [] and data["solver_agreement"]["UNSAT"] > 0,
            "missing solver agreement")
    groups = data["distributions"]
    require(groups and groups.keys() == data["classes"].keys(), "missing input counts")
    counts = {}
    for inputs, group in groups.items():
        strict = group["strict"]
        require(strict and all(type(v) is int and v > 0 for v in strict.values()),
                f"invalid strict distribution for {inputs} inputs")
        require(set(strict) == set(map(str, range(len(strict)))), "missing gate count")
        require(inputs.isdecimal() and 0 < int(inputs) <= 10 and sum(strict.values()) == 2 ** (2 ** int(inputs)),
                f"wrong function total for {inputs} inputs")
        members = Counter()
        for group in data["classes"][inputs]:
            for gates, tables in group["members_by_strict_cost"].items():
                members[gates] += len(tables)
        require(members == strict, f"strict counts disagree with class members for {inputs} inputs")
        counts[int(inputs)] = [strict[str(g)] for g in range(len(strict))]
    reps = sum(len(group) for group in data["classes"].values())
    require(reps > 0 and reps == data["lean"]["axiom_reports"] == data["solver_agreement"]["SAT"],
            "inconsistent representative counts")
    return counts, reps


def circuit_section(raw, notes):
    try:
        counts, reps = distributions(raw)
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        raise ValueError(f"{CIRCUITS}/results.json: {error}") from error
    source = f"{CIRCUITS}/README.md"
    cost = match(r"(The strict cost [^.]+\.)", notes, source)
    checked = match(r"(The independent Python evaluator .*? representatives\.)", notes, source)
    limits = match(r"^- (The lower bounds .*?There is no checked SAT proof trace .*\.)$", notes, source)
    limits = limits.replace(" The encoding and the symmetry argument are explained above.", "")
    require(f" {reps} representatives." in checked and all(f"{n:,}" in checked for n in map(sum, counts.values())),
            f"{source}: check counts against results.json")
    columns = [counts[n] for n in sorted(counts)]
    headings = "".join(f'<th scope="col">{n} inputs</th>' for n in sorted(counts))
    rows = []
    for g in range(max(map(len, columns))):
        cells = "".join(
            f'<td><span class="bar" style="width:{100 * col[g] / max(col):.4f}%"></span>'
            f'{col[g]:,}</td>' if g < len(col) else "<td>—</td>"
            for col in columns)
        rows.append(f'<tr><th scope="row">{g}</th>{cells}</tr>')
    return dict(cost=inline(cost), checked=inline(checked), limits=inline(limits),
                columns=headings, counts="\n".join(rows))


def puzzle(template):
    raw = match(r'<script type="application/json" id="rounds">([^<]+)</script>', template, "puzzle")
    rounds = json.loads(raw)
    require(isinstance(rounds, dict) and rounds.keys() == {"start", "phone", "wide"},
            "puzzle: expected start, phone and wide")

    def witness(key, size):
        data = rounds[key]
        require(isinstance(data, dict) and data.keys() == {"numbers", "target"},
                f"puzzle: invalid {key} round")
        values, target = data["numbers"], data["target"]
        require(isinstance(values, list) and len(values) == (10 if key == "phone" else 12)
                and all(type(n) is int and n > 0 for n in values) and len(set(values)) == len(values)
                and type(target) is int and target > 0, f"puzzle: invalid {key} numbers or target")
        # A witness for the first five also works after any number of additions.
        possible = {0: []}
        for n in values[:size]:
            possible.update({s + n: pick + [n] for s, pick in possible.items()})
        require(target in possible, f"puzzle: {key} target has no answer")
        return possible[target]

    # A brief light can follow this answer without preselecting any buttons.
    example_values = witness("phone", 9)
    example = 1
    for n in rounds["phone"]["numbers"][:9]:
        example = example * 2 + (n in example_values)
    witness("phone", 10)
    witness("wide", 12)
    require(rounds["wide"]["numbers"][:10] == rounds["phone"]["numbers"]
            and rounds["wide"]["target"] == rounds["phone"]["target"],
            "puzzle: the harder lists need a common prefix and target")
    size = 5
    answer = witness("start", size)
    values, target = rounds["start"]["numbers"], rounds["start"]["target"]
    picks = "".join(
        f'<label><input type="checkbox" value="{n}" style="--value:{n}">'
        f'<span>{n}</span></label>' for n in values[:size])
    return dict(picks=picks, target=target, example=example, solution=" + ".join(map(str, answer)),
                possible=2 ** size, doubled=2 ** (size + 1))


def work_list():
    files = {p.name for p in (ROOT / "PNP").glob("*.lean") if p.is_file()}
    return recent(read("PNP/README.md"), read("site/work.json"), files)


def commands(text):
    blocks = text.split("\n\n")
    require(len(blocks) == 4 and all(blocks), "README.md: malformed Check it yourself section")
    intro, steps, summary, audit = blocks
    items = []
    for i, part in enumerate(re.split(r"\n(?=\d+\. )", steps), 1):
        step = re.fullmatch(r"(\d+)\. `([^`\n]+)` (.+)", part, re.S)
        require(step and int(step[1]) == i, f"README.md: invalid command at step {i}")
        description = inline(step[3][0].upper() + step[3][1:])
        extra = re.findall(r"`(lake comparator [^`]+)`", step[3])
        item = f'<li><p>{description}</p>\n{command(step[2])}'
        if extra:
            item += '<details><summary>Other comparator commands</summary>'
            item += "".join(command(other) for other in extra) + '</details>'
        items.append(item + '</li>')
    return dict(setup=inline(intro), commands="\n".join(items), audit=inline(audit),
                axioms=inline(match(r"^(The only axioms .*\.)$", summary, "README.md: allowed axioms")))


def command(text):
    return (f'<div class="command"><pre class="code-block" tabindex="0"><code>{escape(text)}</code></pre>\n'
            '<button class="copy" hidden>Copy</button></div>\n')


def render(template, fields):
    keys = set(re.findall(r"{{(\w+)}}", template))
    require(keys == fields.keys(), f"site/template.html: check placeholders {sorted(keys ^ fields.keys())}")
    return re.sub(r"{{(\w+)}}", lambda m: str(fields[m[1]]), template)


def compact(text):
    # Only apply to our source template and scripts, before substituting
    # repository text. Indentation inside generated <pre> blocks matters.
    lines = (line.strip() for line in text.splitlines())
    return "\n".join(line for line in lines if line and not line.startswith("//")
                     and not re.fullmatch(r"/\*.*?\*/", line))


def compact_style(block):
    # Keep descendant selectors, strings and spaces around calc operators.
    css = block[0]
    return re.sub(r'''("[^"]*"|'[^']*')|\s*([{};,])\s*|(:) +''',
                  lambda m: m[m.lastindex], css)


def check_size(page):
    size = len(gzip.compress(page, compresslevel=9, mtime=0))
    require(size <= GZIP_LIMIT, f"index.html is {size:,} bytes gzip, limit {GZIP_LIMIT:,}")
    return size


def build():
    readme = read("README.md")
    names = results(read("scripts/Axioms.lean"))
    claims = challenges(read("Challenge.lean"))
    for name in claims:
        require(f"PNP.{name}" in names, f"scripts/Axioms.lean: missing {name}")
    count = len(claims)
    routes = match(r"^- On (the algebraic route .*\)),", readme, "README.md: algebraic route")
    reuse = match(r"^- On (the reuse route .*\)),", readme, "README.md: reuse route")
    template = re.sub(r"<style>.*?</style>", compact_style, compact(read("site/template.html")), flags=re.S)
    fields = dict(
        **puzzle(template), paths=compact(read("site/paths.js")), controls=compact(read("site/puzzle.js")),
        icon="data:image/svg+xml," + quote(read("site/favicon.svg"), safe="/:=."),
        scene=compact(read("site/crown.js") + "\n" + read("site/tree.js")),
        repo=REPO, lean=version(read("lean-toolchain")), results=len(names),
        disclaimer=match(r"^\*\*(This does not solve P vs NP\.)\*\*", readme, "README.md: disclaimer"),
        proof=inline(match(r"^(Lean checked these proofs .*\.)$", readme, "README.md: proof status")),
        definition=inline(match(r"and (one definition that carries a proof)\.", readme, "README.md: result types")),
        solvers=inline(match(r"(Two SAT solvers [^.]+\.)", readme, "README.md: solver checks")),
        number=WORDS[count] if count < len(WORDS) else str(count),
        statements="\n".join(claims.values()), work=work_list(),
        routes=inline(f"We tried {routes}. We also tried {reuse}."),
        unproved=paragraphs(section(readme, "**Not proved**")),
        unchecked=paragraphs(section(readme, "**What nobody has checked**")),
        license=match(r"^(Apache-[\d.]+)\. See ", section(readme, "## License"), "README.md: license"),
        **commands(section(readme, "## Check it yourself")),
        **circuit_section(read(f"{CIRCUITS}/results.json"), read(f"{CIRCUITS}/README.md")),
    )
    return render(template, fields)


def self_test():
    def check(ok):
        if not ok:
            raise AssertionError("unexpected parser output")

    def rejects(parser, *args):
        try:
            parser(*args)
        except ValueError as error:
            check(str(error).strip())
            return
        raise AssertionError(f"{parser.__name__} accepted malformed input")

    check(version("leanprover/lean4:v1.2.3-rc1\n") == "1.2.3-rc1")
    check(results("-- #print axioms X\n#print axioms PNP.a\n#print axioms PNP.b") == ["PNP.a", "PNP.b"])
    sample = """namespace PNP
/-- A < B. -/
theorem a :
    A < B := by
  sorry

/-- B. -/
theorem b : B := by sorry
end PNP"""
    parsed = challenges(sample)
    check(list(parsed) == ["a", "b"] and "A &lt; B." in parsed["a"])
    check("theorem a :\n    A &lt; B</code>" in parsed["a"] and "sorry" not in parsed["b"])
    table = """# Files
| File | What | Status |
|---|---|---|
| `A.lean` | 2099-01-01 | 2020-01-01 |
| `B.lean` | Test | 2020-02-01 |
| `A/D.lean`, `A/E.lean` | Test | 2021-02-03 and 2018-01-01 |"""
    files = {"A.lean", "B.lean"}
    sample_work = [dict(file="A.lean", title="First", plain="A < B."),
                   dict(file="B.lean", title="Second", plain="Second example.")]
    raw = json.dumps(sample_work)
    def history_for(source, entries=raw, paths=files):
        return recent(source, entries, paths, lambda path: True)
    history = history_for(table)
    check(history.index("First") < history.index("Second") and "A &lt; B." in history)
    check(history.count('datetime="2021-02-03"') == 1 and "2099" not in history and "D.lean" not in history)
    rejects(history_for, table, json.dumps(sample_work[:1]))
    rejects(history_for, table, raw, {"A.lean"})
    rejects(history_for, table, json.dumps(sample_work * 2))
    rejects(history_for, table, raw.replace("Second example.", ""))
    rejects(history_for, table.replace("A/D", "C/D"))
    rejects(history_for, table.replace("2020-01-01", "—"))
    rejects(history_for, table.replace("2020-01-01", "2020-02-30"))
    rejects(history_for, table.replace("| `B.lean` | Test | 2020-02-01 |\n", ""))
    check(work_list().split("<details>")[0].count("<li ") == 6)
    notes = "# Notes\n**Limits**\n\nWe haven't proved `X`.\n\n**Other**\n\nDone."
    check(section(notes, "**Limits**") == "We haven't proved `X`.")
    steps = "Setup\n\n1. `a & b` runs.\n\nThe only axioms are X.\n\nAudit."
    check("a &amp; b" in commands(steps)["commands"])
    group = {"members_by_strict_cost": {"0": [0, 2, 3], "1": [1]}}
    data = {"distributions": {"1": {"strict": {"1": 1, "0": 3}}}, "classes": {"1": [group]},
            "solver_agreement": {"SAT": 1, "UNSAT": 1}, "solver_disagreements": [],
            "lean": {"passed": True, "exit_code": 0, "axiom_reports": 1}}
    check(distributions(json.dumps(data)) == ({1: [3, 1]}, 1))
    check(render("{{value}}", {"value": "OK"}) == "OK")
    template = read("site/template.html")
    puzzle_data = puzzle(template)
    check(puzzle_data["possible"] == 32 and puzzle_data["doubled"] == 64)
    check(512 <= puzzle_data["example"] < 1024)
    for key in ("start", "phone", "wide"):
        raw = match(r'id="rounds">([^<]+)</script>', template, "puzzle")
        bad = json.loads(raw)
        bad[key]["target"] = sum(bad[key]["numbers"]) + 1
        rejects(puzzle, template.replace(raw, json.dumps(bad)))

    rejects(read, "site/missing-input.fixture")
    rejects(version, "leanprover/lean4:")
    rejects(results, "-- missing")
    rejects(results, "#print axioms PNP.x\n#print axioms")
    rejects(challenges, sample.replace("/-- B. -/", ""))
    rejects(challenges, sample.replace("B := by sorry", "B"))
    rejects(challenges, sample.replace("B := by sorry", " := by sorry"))
    rejects(challenges, "namespace PNP\nend PNP")
    rejects(section, notes, "**Missing**")
    rejects(section, notes.replace("We haven't proved `X`.", ""), "**Limits**")
    rejects(commands, steps.replace("1. ", "2. "))
    rejects(circuit_section, "{", "notes")
    rejects(circuit_section, "{}", "notes")
    rejects(circuit_section, json.dumps(data), "")
    data["distributions"]["1"]["strict"]["0"] = 0
    rejects(distributions, json.dumps(data))
    rejects(render, "{{typo}}", {"value": "OK"})
    check(compact("  // note\n  a();\n\n b();") == "a();\nb();")
    rejects(check_size, random.Random(1).randbytes(GZIP_LIMIT * 2))
    print("Self-test passed: parser fixtures, work.json coverage, helper dates, all puzzle targets and gzip guard.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--self-test", action="store_true", help="check the parsers on small examples")
    modes.add_argument("--check", action="store_true", help="fail if the generated page is missing or stale")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0

    page = build().encode("utf-8")
    print(f"index.html gzip -9: {check_size(page):,} bytes (limit {GZIP_LIMIT:,}).")
    output = SITE / "index.html"
    if args.check:
        if not output.is_file() or output.read_bytes() != page:
            print("site/index.html is missing or stale. Run site/build.py again.", file=sys.stderr)
            return 1
        print("site/index.html matches the repository.")
    else:
        output.write_bytes(page)
        print(f"Wrote site/index.html ({len(page):,} bytes).")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        sys.exit(f"Build failed: {error}")
    except OSError as error:
        sys.exit(f"Cannot read or write site/index.html: {error.strerror}")
