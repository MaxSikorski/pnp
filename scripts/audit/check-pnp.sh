#!/usr/bin/env bash
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --self-test ) ]]; then
  printf '%s\n' 'Usage: bash scripts/audit/check-pnp.sh [--self-test]' >&2
  exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
# Keep uv and toolchain scratch files within the repository and clean them up on exit.
scratch="$(mktemp -d "$PWD/.pnp-audit.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
UV_NO_CACHE=1 UV_PYTHON_DOWNLOADS=never TMPDIR="$scratch" uv run --no-project python -I - "$@" <<'PY'
import io
import json
import re
import subprocess
import sys
from pathlib import Path


PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def requested_names(lines):
    names = []
    for number, line in enumerate(lines, 1):
        command = re.match(r"^\s*#print\s+axioms(?=\s|$)", line)
        if command is None:
            continue
        argument = line[command.end():].strip()
        name = re.fullmatch(r"((?:«[^»]+»|[^\s«])+)(?:\s+--.*)?", argument)
        if name is None or argument.startswith("--"):
            raise ValueError(f"scripts/Axioms.lean:{number}: expected a declaration name")
        names.append(name[1])
    if not names:
        raise ValueError("No #print axioms commands found in scripts/Axioms.lean.")
    return list(dict.fromkeys(names))


def stream_export(source, sink, requested):
    # A name entry can occur without a declaration for that name.
    names = {0: ""}
    missing = set(requested)
    for line in source:
        record = json.loads(line)
        if "in" in record:
            if "str" in record:
                part = record["str"]
                segment = part["str"]
            else:
                part = record["num"]
                segment = str(part["i"])
            prefix = names[part["pre"]]
            names[record["in"]] = f"{prefix}.{segment}" if prefix else segment
        else:
            for kind in ("thm", "def", "opaque"):
                if kind in record:
                    missing.discard(names[record[kind]["name"]])
        sink.write(line)
    return missing


def check_summary(output, requested):
    # Nanoda 0.4.31 prints each axiom as a separate pretty-printed block.
    blocks = re.split(r"\n[ \t]*\n", output.strip())
    summary = re.fullmatch(r"Checked ([1-9][0-9]*) declarations with no errors", blocks.pop())
    if summary is None or int(summary[1]) < requested:
        raise ValueError("Missing or insufficient nanoda success summary.")
    for block in blocks:
        header, *continuation = block.splitlines()
        axiom = re.match(r"axiom ([^\s{]+?)(?=\.\{|\s|$)", header)
        if axiom is None or any(not line[:1].isspace() for line in continuation):
            raise ValueError(f"Unexpected nanoda output: {block}")
        if axiom[1] not in PERMITTED_AXIOMS:
            raise ValueError(f"Unexpected nanoda axiom: {axiom[1]}")


def self_test():
    assert requested_names([
        "import PNP", "-- #print axioms PNP.skipped", "#print axioms PNP.one",
        "  #print\t axioms PNP.two -- a note",
    ]) == ["PNP.one", "PNP.two"]
    export = (
        b'{"in":1,"str":{"pre":0,"str":"PNP"}}\n'
        b'{"in":2,"str":{"pre":1,"str":"one"}}\n'
        b'{"in":3,"str":{"pre":1,"str":"two"}}\n'
        b'{"in":4,"str":{"pre":1,"str":"three"}}\n'
        b'{"thm":{"name":2,"type":0,"value":1,"levelParams":[],"all":[2]}}\n'
        b'{"def":{"name":3,"type":0,"value":1,"levelParams":[],"all":[3],"safety":"safe"}}\n'
    )
    sink = io.BytesIO()
    assert stream_export(io.BytesIO(export), sink, ["PNP.one", "PNP.two", "PNP.three"]) == {"PNP.three"}
    assert sink.getvalue() == export

    success = "Checked 4 declarations with no errors\n"
    check_summary(success, 2)
    check_summary("axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α\n\n" + success, 2)
    for failure in (
        "", "Error: kernel rejected a proof\n", success + "Error: invalid declaration\n",
        "axiom sorryAx : False\n\n" + success, "Checked 1 declarations with no errors\n",
    ):
        try:
            check_summary(failure, 2)
        except ValueError:
            continue
        raise AssertionError(f"Accepted failing nanoda output: {failure!r}")
    print("Self-test passed: declaration parsing, export coverage and nanoda success and failure fixtures.")


def check_pnp():
    config_path = Path("scripts/audit/nanoda.json")
    config = json.loads(config_path.read_text(encoding="utf-8"))
    if (sorted(config["permitted_axioms"]) != sorted(PERMITTED_AXIOMS)
            or config.get("unpermitted_axiom_hard_error") is not True
            or config.get("print_axioms", True) is not True):
        raise ValueError(f"{config_path} must report axioms and reject all but the three standard axioms.")

    with Path("scripts/Axioms.lean").open(encoding="utf-8") as source:
        declarations = requested_names(source)
    sysroot = subprocess.check_output(["lake", "env", "printenv", "LEAN_SYSROOT"], text=True).strip()
    bin_dir = Path(sysroot) / "bin"
    export_command = ["lake", "env", bin_dir / "leanexport", "PNP", "--", *declarations]
    print(f"Requested PNP declarations: {len(declarations)}", flush=True)
    with subprocess.Popen(export_command, stdout=subprocess.PIPE) as exporter, \
            subprocess.Popen([bin_dir / "nanoda_bin", config_path], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE) as checker:
        try:
            with exporter.stdout, checker.stdin:
                missing = stream_export(exporter.stdout, checker.stdin, declarations)
        except BrokenPipeError:
            raise ValueError("The export stream to nanoda closed early.") from None
        output = checker.stdout.read().decode("utf-8")
        print(output, end="", flush=True)
        export_status, check_status = exporter.wait(), checker.wait()
    if export_status or check_status:
        raise ValueError(f"leanexport exit status {export_status}, nanoda exit status {check_status}.")
    if missing:
        raise ValueError("Missing declarations in the export: " + ", ".join(sorted(missing)))
    check_summary(output, len(declarations))
    print(f"Checked PNP declarations: {len(declarations)}")
    print("PASS: nanoda checked every requested PNP declaration using only the permitted axioms.")


try:
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    else:
        check_pnp()
except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
    sys.exit(f"PNP check failed: {error}")
PY
