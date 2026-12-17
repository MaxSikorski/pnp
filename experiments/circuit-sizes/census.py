"""Enumerate exact B2 circuit sizes and check the witnesses in Python and Lean."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass
from importlib.metadata import version
from itertools import combinations, count, permutations, product
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter

from pysat.solvers import Solver


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOLVERS = {"cadical195": "CaDiCaL 1.9.5", "glucose42": "Glucose 4.2.1"}
KNUTH = (10, 60, 456, 2474, 10624, 24184, 25008, 2720)
KNUTH_CLASSES = (2, 2, 5, 20, 34, 75, 72, 12)
SEIDLER = {
    3: (8, 30, 114, 80, 24),
    4: (10, 60, 456, 2474, 10624, 24184, 24784, 2944),
}
STRICT_REFERENCES = {
    3: ("Matpic", (5, 33, 114, 80, 24)),
    4: ("Saarinen", (6, 64, 456, 2474, 10624, 24184, 25008, 2720)),
}


@dataclass(frozen=True)
class Circuit:
    # Primary inputs first, then constants 0 and 1, then gates in order.
    # Gate entries hold (left wire, right wire, four-bit operator).
    gates: tuple[tuple[int, int, int], ...]
    output: int
    complemented: bool = False

    def truth_table(self, inputs, *, strict=False):
        """Evaluate one row at a time without SAT variables or encoder helpers."""
        if strict and self.complemented:
            raise ValueError("a strict circuit cannot complement its output for free")
        if not 0 <= self.output < inputs + 2 + len(self.gates):
            raise ValueError("invalid output wire")
        table = 0
        for row in range(1 << inputs):
            wires = [(row // 2**i) % 2 for i in range(inputs)] + [0, 1]
            for left, right, op in self.gates:
                if not (0 <= left < len(wires) and 0 <= right < len(wires) and 0 <= op < 16):
                    raise ValueError("invalid B2 gate")
                gate_row = 2 * wires[left] + wires[right]
                wires.append((op // 2**gate_row) % 2)
            table += (wires[self.output] ^ self.complemented) * 2**row
        return table


@dataclass(frozen=True)
class Transform:
    # The representative receives x[perm[i]] xor bit i of flips on input i.
    perm: tuple[int, ...]
    flips: int
    complement: bool

    def circuit(self, original):
        n = len(self.perm)
        wires = (*self.perm, *range(n, n + 2 + len(original.gates)))
        gates = []
        for index, (left, right, op) in enumerate(original.gates, n + 2):
            a = (self.flips >> left) & 1 if left < n else 0
            b = (self.flips >> right) & 1 if right < n else 0
            phase = int(self.complement and index == original.output)
            changed = sum(((((op >> (row ^ (2 * a + b))) & 1) ^ phase) << row)
                          for row in range(4))
            gates.append((wires[left], wires[right], changed))
        output = original.output
        if gates:
            transformed = Circuit(tuple(gates), wires[output])
            return transformed, transformed
        if output >= n:
            transformed = Circuit((), n + ((output - n) ^ self.complement))
            return transformed, transformed
        wire = wires[output]
        phase = bool(((self.flips >> output) & 1) ^ self.complement)
        free = Circuit((), wire, phase)
        strict = Circuit(((wire, n, 3),), n + 2) if phase else free
        return free, strict


def partition(n):
    """Build checked NPN orbits, choosing the smallest table with row zero false."""
    rows = range(1 << n)
    mask = (1 << len(rows)) - 1
    permutations_and_phases = []
    for perm, flips in product(permutations(range(n)), rows):
        row_map = tuple(sum(((row >> pin) & 1) << i for i, pin in enumerate(perm)) ^ flips
                        for row in rows)
        permutations_and_phases.append((perm, flips, row_map))
    assigned = set()
    classes = {}
    for rep in range(0, mask + 1, 2):
        if rep in assigned:
            continue
        members = {}
        for perm, flips, row_map in permutations_and_phases:
            target = sum(((rep >> src) & 1) << dst for dst, src in enumerate(row_map))
            members[target] = Transform(perm, flips, False)
            members[mask ^ target] = Transform(perm, flips, True)
        if assigned.intersection(members) or rep not in members:
            raise RuntimeError(f"invalid orbit for {n} inputs, table {rep:#x}")
        assigned.update(members)
        classes[rep] = members
    if len(assigned) != mask + 1:
        raise RuntimeError(f"incomplete orbit coverage for {n} inputs")
    return classes


class Encoding:
    """Exact useful-gate count for a normalized, non-literal truth table."""

    def __init__(self, n, target, size):
        self.clauses = []
        self.last_var = 0
        self.gates = []
        # Fixing inessential inputs to zero cannot increase minimum size.
        rows = range(1 << n)
        bits = tuple(bool((target >> row) & 1) for row in rows)
        inputs = [i for i in range(n) if any(bits[row] != bits[row ^ (1 << i)] for row in rows)]
        gate_wires = range(n + 2, n + 2 + size)
        values = {i: tuple(bool(row & (1 << i)) for row in rows) for i in inputs}
        uses = {i: [] for i in (*inputs, *gate_wires)}
        earlier = inputs.copy()
        previous = {}
        for wire in gate_wires:
            # Sort by larger fanin first. This permits nondecreasing fanin pairs
            # across successive gates while retaining an optimal topological order.
            choices = {(lo, hi): self.var() for hi, lo in combinations(earlier[::-1], 2)}
            self.add(*choices.values())
            for a, b in combinations(choices.values(), 2):
                self.add(-a, -b)
            for (lo, hi), choice in choices.items():
                uses[lo].append(choice)
                uses[hi].append(choice)
                for (prev_lo, prev_hi), prev_choice in previous.items():
                    if (prev_hi, prev_lo) > (hi, lo):
                        self.add(-prev_choice, -choice)
            # 00 is false after normalizing each wire. The only allowed operators
            # then have codes 2, 4, 6, 8, 14 (they depend on both pins).
            op = (False, self.var(), self.var(), self.var())
            a, b, c = op[1:]
            self.add(a, b, c)
            self.add(a, -b, -c)
            self.add(-a, b, -c)
            if wire == gate_wires[-1]:
                values[wire] = bits
            else:
                values[wire] = (False, *(self.var() for _ in range(1, 1 << n)))
            for (lo, hi), choice in choices.items():
                for x, y, out in zip(values[lo][1:], values[hi][1:], values[wire][1:]):
                    for idx, op_bit in enumerate(op):
                        x_diff = different(x, idx // 2)
                        y_diff = different(y, idx % 2)
                        self.add(-choice, x_diff, y_diff, negate(out), op_bit)
                        self.add(-choice, x_diff, y_diff, out, negate(op_bit))
            self.gates.append((choices, op))
            earlier.append(wire)
            previous = choices
        for wire in earlier[:-1]:
            self.add(*uses[wire])

    def var(self):
        self.last_var += 1
        return self.last_var

    def add(self, *clause):
        if not any(lit is True for lit in clause):
            self.clauses.append([lit for lit in clause if lit is not False])

    def decode(self, model, n):
        gates = []
        for choices, op in self.gates:
            left, right = next(pair for pair, choice in choices.items() if choice in model)
            code = sum(1 << i for i, lit in enumerate(op) if lit is not False and lit in model)
            gates.append((left, right, code))
        return Circuit(tuple(gates), n + 1 + len(gates))


def negate(literal):
    return not literal if type(literal) is bool else -literal


def different(value, expected):
    return negate(value) if expected else value


def zero_gate(n, target, strict):
    """Select exactly one allowed free output and enforce its entire truth table."""
    mask = (1 << (1 << n)) - 1
    outputs = [(sum(((row >> i) & 1) << row for row in range(1 << n)), Circuit((), i))
               for i in range(n)]
    outputs += [(0, Circuit((), n)), (mask, Circuit((), n + 1))]
    if not strict:
        outputs += [(mask ^ table, Circuit((), circuit.output, True))
                    for table, circuit in outputs[:n]]
    selectors = list(range(1, len(outputs) + 1))
    clauses = [selectors, *([-a, -b] for a, b in combinations(selectors, 2))]
    clauses.extend([-i] for i, (table, _) in enumerate(outputs, 1) if table != target)
    return clauses, outputs


def run_query(n, target, size, *, strict=False):
    if size == 0:
        clauses, outputs = zero_gate(n, target, strict)
        variables = len(outputs)
    else:
        encoding = Encoding(n, target, size)
        clauses = encoding.clauses
        variables = encoding.last_var
    measurements = {}
    witness = None
    for solver in SOLVERS:
        start = perf_counter()
        with Solver(name=solver, bootstrap_with=clauses) as instance:
            sat = instance.solve()
            model = {v for v in instance.get_model() if v > 0} if sat else None
        measurement = {"status": "SAT" if sat else "UNSAT", "seconds": perf_counter() - start}
        if sat:
            circuit = (next(c for i, (_, c) in enumerate(outputs, 1) if i in model)
                       if size == 0 else encoding.decode(model, n))
            if len(circuit.gates) != size or circuit.truth_table(n, strict=strict) != target:
                raise RuntimeError(f"{solver} returned an invalid witness for {n}, {target:#x}, {size}")
            if witness is None:
                witness = circuit
        measurements[solver] = measurement
    statuses = {m["status"] for m in measurements.values()}
    query = {"truth_table": target, "gates": size,
             "convention": "strict" if strict else "free_output_complement",
             "variables": variables, "clauses": len(clauses), "solvers": measurements}
    return query, witness if statuses == {"SAT"} else None, len(statuses) == 1


def solve_class(job):
    n, rep = job
    queries = []
    # Every function of n inputs has a circuit with at most 2 ** n gates (a crude bound; the true
    # maximum is 4 for n = 3 and 7 for n = 4), so a search past it means the encoding is broken.
    for size in count():
        if size > 2 ** n:
            raise RuntimeError(f"no circuit with at most {2 ** n} gates for {rep:#x} on {n} inputs: "
                               "the encoding or a solver is broken")
        query, witness, agreed = run_query(n, rep, size)
        queries.append(query)
        if not agreed or witness is not None:
            break
    # The free zero-gate literal class splits under the strict convention.
    # Check its negative literal separately at strict cost zero.
    if witness is not None and size == 0 and witness.output < n:
        negative = rep ^ ((1 << (1 << n)) - 1)
        query, _, agreed = run_query(n, negative, 0, strict=True)
        if agreed and next(iter(query["solvers"].values()))["status"] != "UNSAT":
            raise RuntimeError("strict zero-gate query accepted a negated input")
        queries.append(query)
    return witness if agreed else None, queries


LEAN_HEADER = """-- Generated by census.py. Each theorem checks a strict B2 witness.
import Lean

namespace CircuitSizes

structure Gate where
  left : Nat
  right : Nat
  op : Nat

structure Circuit where
  gates : List Gate
  output : Nat

def Circuit.eval (c : Circuit) (n row : Nat) : Option Bool := do
  let inputs := (List.range n).map row.testBit
  let wires ← c.gates.foldlM (fun wires g => do
    let a ← wires[g.left]?
    let b ← wires[g.right]?
    let pinRow := 2 * a.toNat + b.toNat
    return wires.push (g.op.testBit pinRow)) (inputs.toArray.push false |>.push true)
  wires[c.output]?

def Circuit.matches (c : Circuit) (n table : Nat) : Bool :=
  (List.range (2 ^ n)).all fun row => c.eval n row == some (table.testBit row)
"""


def check_lean(results):
    lines = [LEAN_HEADER]
    theorems = []
    for n, classes in results.items():
        for entry in classes:
            rep = entry["representative_truth_table"]
            circuit = entry["circuit"]
            name = f"circuit_{n}_{rep:04x}"
            theorem = f"checked_{n}_{rep:04x}"
            gates = ", ".join(f"⟨{a}, {b}, {op}⟩" for a, b, op in circuit["gates"])
            output = circuit["output"]
            cost = entry["strict_cost"]
            lines.extend([
                f"def {name} : Circuit := ⟨[{gates}], {output}⟩",
                f"theorem {theorem} : {name}.gates.length = {cost} ∧",
                f"    {name}.matches {n} {rep} = true := by decide",
                "",
            ])
            theorems.append(theorem)
    lines.extend(f"#print axioms {theorem}" for theorem in theorems)
    lines.extend([
        "",
        f'#eval IO.println "Checked {len(theorems)} representative circuits with decide."',
        "",
        "end CircuitSizes",
        "",
    ])
    path = HERE / "Certificates.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    start = perf_counter()
    run = subprocess.run(["lake", "env", "lean", str(path.relative_to(ROOT))], cwd=ROOT,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    elapsed = perf_counter() - start
    found = {}
    for line in run.stdout.splitlines():
        match = re.fullmatch(r"'CircuitSizes\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if match:
            found[match[1]] = match[2].split(", ") if match[2] else []
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms = sorted({axiom for dependencies in found.values() for axiom in dependencies})
    passed = run.returncode == 0 and found.keys() == set(theorems) and set(axioms) <= allowed
    last_lines = run.stdout.splitlines()[-5:]
    print("\n".join(last_lines) if passed else run.stdout, flush=True)
    return {"passed": passed, "exit_code": run.returncode, "seconds": elapsed,
            "axiom_reports": len(found), "axioms": axioms, "last_lines": last_lines}


def class_result(n, rep, members, witness, queries):
    cost = len(witness.gates)
    by_strict_cost = {}
    for target, transform in sorted(members.items()):
        free, strict = transform.circuit(witness)
        free_cost = len(free.gates)
        strict_cost = len(strict.gates)
        if (free_cost != cost or free.truth_table(n) != target
                or strict.truth_table(n, strict=True) != target):
            raise RuntimeError(f"orbit witness failed for {n} inputs, table {target:#x}")
        by_strict_cost.setdefault(strict_cost, []).append(target)
    representative_strict = next(k for k, tables in by_strict_cost.items() if rep in tables)
    if representative_strict != cost:
        raise RuntimeError("representative must share both gate counts")
    return {"representative_truth_table": rep, "class_size": len(members),
            "free_output_complement_cost": cost, "strict_cost": representative_strict,
            "members_by_strict_cost": by_strict_cost, "circuit": asdict(witness),
            "queries": queries}


def summarize(results):
    summary = {}
    for n, classes in results.items():
        free, strict, class_counts = Counter(), Counter(), Counter()
        for entry in classes:
            cost = entry["free_output_complement_cost"]
            free[cost] += entry["class_size"]
            class_counts[cost] += 1
            for k, tables in entry["members_by_strict_cost"].items():
                strict[k] += len(tables)
        summary[n] = {"free_output_complement": free, "strict": strict, "npn_classes": class_counts}
    return summary


def verdict(actual, expected):
    return "MATCH" if actual == expected else "MISMATCH"


def report(data):
    lines = ["# Exact B2 circuit sizes", "",
             "The tables count functions. The free-output convention gives a complemented input",
             "cost zero. The strict convention charges one gate for it.", ""]
    for n, stats in data["distributions"].items():
        free, strict, classes = (stats[k] for k in ("free_output_complement", "strict", "npn_classes"))
        reference = SEIDLER[3] if n == 3 else KNUTH
        reference_name = "Seidler" if n == 3 else "Knuth"
        strict_name, strict_reference = STRICT_REFERENCES[n]
        max_cost = max(*free, *strict, len(reference) - 1, len(strict_reference) - 1)
        lines.extend([f"## {n} inputs", "",
                      f"| Gates | Free output | {reference_name} | Comparison | Strict | {strict_name} | Comparison | NPN classes |",
                      "| ---: | ---: | ---: | :--- | ---: | ---: | :--- | ---: |"])
        for k in range(max_cost + 1):
            expected = reference[k] if k < len(reference) else 0
            expected_strict = strict_reference[k] if k < len(strict_reference) else 0
            lines.append(f"| {k} | {free[k]:,} | {expected:,} | {verdict(free[k], expected)} | "
                         f"{strict[k]:,} | {expected_strict:,} | {verdict(strict[k], expected_strict)} | {classes[k]:,} |")
        lines.extend([f"| Total | {free.total():,} | {sum(reference):,} | {verdict(free.total(), sum(reference))} | "
                      f"{strict.total():,} | {sum(strict_reference):,} | "
                      f"{verdict(strict.total(), sum(strict_reference))} | {classes.total():,} |", ""])
        if n == 4:
            lines.append(f"Knuth’s NPN class counts {verdict(tuple(classes[k] for k in range(max_cost + 1)), KNUTH_CLASSES)}.")
            lines.extend(["", "Seidler’s Table 4 also reports four-input counts under the free-output convention.",
                          "", "| Gates | Computed | Seidler | Comparison |", "| ---: | ---: | ---: | :--- |"])
            for k in range(max_cost + 1):
                count = SEIDLER[4][k] if k < len(SEIDLER[4]) else 0
                lines.append(f"| {k} | {free[k]:,} | {count:,} | {verdict(free[k], count)} |")
            lines.extend(["", "Seidler discusses a pruning rule in §2.1 that can discard circuits with",
                          "shared gates. The table above compares the reported counts directly.", ""])
    lean = data["lean"]
    sat, unsat = (data["solver_agreement"][k] for k in ("SAT", "UNSAT"))
    lines.extend(["## Verification", "",
                  f"CaDiCaL 1.9.5 and Glucose 4.2.1 (python-sat {data['python_sat']}) agreed on",
                  f"{sat:,} SAT and {unsat:,} UNSAT queries with zero disagreements.",
                  f"Python checked both circuits for every mapped function. Lean exited {lean['exit_code']}.",
                  f"The complete run took {data['elapsed_seconds']:.3f} seconds, including",
                  f"{lean['seconds']:.3f} seconds for Lean.", "", "```text", *lean["last_lines"], "```", "",
                  "Lower bounds depend on the SAT encoding and solver statuses. Lean checked the",
                  "representative upper bounds and their gate counts.", "", "## Sources", "",
                  "- Knuth’s four-input C(f) counts and NPN class counts are reproduced in Table I of",
                  "  [Haaswijk et al., Classifying Functions with Exact Synthesis](https://si2.epfl.ch/demichel/publications/archive/2017/07965003.pdf#page=1).",
                  "  Knuth describes complement-invariant cost and normalized gates under *Optimum chains for n = 4*",
                  "  in D. E. Knuth, *The Art of Computer Programming*, Vol. 4A (Addison-Wesley, 2011), §7.1.2.",
                  "- The three-input counts and the alternate four-input counts come from Table 4, p. 14 of",
                  "  [Seidler, Minimal Circuits for Boolean Functions of Few Variables](https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf#page=14).",
                  "- The strict four-input counts are the Gᵢ column of Table 7.2, p. 89. Definition 7.2",
                  "  specifies the cost convention in [Saarinen’s thesis](https://repository.royalholloway.ac.uk/file/cab6eeab-8d89-3666-b268-4d52256b2de3/1/RHUL-MA-2009-22.pdf#page=91).",
                  "- The strict three-input counts are the left panel of Figure 2 in",
                  "  [Matpic, How many gates a truth table needs](https://www.matpic.com/essays/how-many-gates-a-truth-table-needs/#all-of-them-for-three-letters-and-for-four).",
                  ""])
    (HERE / "results.md").write_text("\n".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="solver worker processes (default: 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    start = perf_counter()
    classes = {n: partition(n) for n in (3, 4)}
    jobs = [(n, rep) for n, orbits in classes.items() for rep in orbits]
    results = {n: [] for n in classes}
    agreements = {"SAT": 0, "UNSAT": 0}
    disagreements = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for index, ((n, rep), (witness, queries)) in enumerate(zip(jobs, pool.map(solve_class, jobs)), 1):
            for query in queries:
                statuses = {m["status"] for m in query["solvers"].values()}
                if len(statuses) == 1:
                    agreements[statuses.pop()] += 1
                else:
                    disagreements.append({"inputs": n, "representative_truth_table": rep, **query})
                    print(f"Solver disagreement for {n} inputs, representative {rep:#x}", flush=True)
            if witness is not None:
                results[n].append(class_result(n, rep, classes[n][rep], witness, queries))
            if index % 10 == 0 or index == len(jobs):
                print(f"Processed {index}/{len(jobs)} classes in {perf_counter() - start:.1f} s", flush=True)
    data = {"python_sat": version("python-sat"), "solvers": SOLVERS, "workers": args.jobs,
            "solver_agreement": agreements, "solver_disagreements": disagreements,
            "classes": results}
    if not disagreements:
        data["distributions"] = summarize(results)
        data["lean"] = check_lean(results)
    data["elapsed_seconds"] = perf_counter() - start
    (HERE / "results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    if disagreements:
        raise SystemExit("Solver disagreements recorded in results.json. Census incomplete.")
    if not data["lean"]["passed"]:
        raise SystemExit("Lean verification failed. See the output and results.json.")
    report(data)
    print(f"Census and Lean check took {data['elapsed_seconds']:.3f} s", flush=True)


if __name__ == "__main__":
    main()
