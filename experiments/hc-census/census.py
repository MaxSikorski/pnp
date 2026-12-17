"""Exact-synthesis queries for small directed Hamiltonian-cycle polynomials."""

import argparse
from dataclasses import dataclass
from itertools import combinations, permutations, product
import json
from multiprocessing import get_context
from multiprocessing.connection import wait
from pathlib import Path
from time import monotonic

from pysat.solvers import Solver


SOLVER = "cadical153"
MEASURES = ("F", "D", "B")
HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Circuit:
    # Wires 0 through n-1 are edges, n is 0, and n+1 is 1.
    # Each gate then adds one wire. The output may also be a free input.
    gates: tuple[tuple[str, int, int], ...]
    output: int

    def evaluate(self, inputs, zero, one, xor, and_):
        wires = [*inputs, zero, one]
        for op, left, right in self.gates:
            wires.append((xor if op == "XOR" else and_)(wires[left], wires[right]))
        return wires[self.output]

    def max_degree(self, n):
        degrees = [1] * n + [0, 0]
        for op, left, right in self.gates:
            a, b = degrees[left], degrees[right]
            degrees.append(max(a, b) if op == "XOR" else a + b)
        return max(degrees[n + 2 :], default=0)


class Target:
    def __init__(self, m):
        self.m = m
        self.edges = tuple((i, j) for i in range(1, m + 1) for j in range(1, m + 1) if i != j)
        self.n = len(self.edges)
        self.monomials = []
        for tail in permutations(range(2, m + 1)):
            cycle = (1, *tail, 1)
            self.monomials.append(tuple(self.edges.index(edge) for edge in zip(cycle, cycle[1:])))
        self.cycle_masks = tuple(sum(1 << edge for edge in monomial) for monomial in self.monomials)
        self.rows = tuple(range(1 << self.n))
        self.truth = sum(self.value(row) << row for row in self.rows)
        self.columns = tuple(sum(((row >> i) & 1) << row for row in self.rows) for i in range(self.n))
        self.ones = (1 << len(self.rows)) - 1

    def value(self, row):
        return sum(row & cycle == cycle for cycle in self.cycle_masks) % 2

    def evaluate(self, circuit):
        return circuit.evaluate(self.columns, 0, self.ones, int.__xor__, int.__and__)

    def seed_rows(self):
        if self.m < 4:
            return self.rows
        # Each bare cycle and each of its single-edge deletions.
        rows = {0, len(self.rows) - 1}
        for cycle, monomial in zip(self.cycle_masks, self.monomials):
            rows.add(cycle)
            rows.update(cycle ^ (1 << i) for i in monomial)
        return sorted(rows)

    def incompatible_pairs(self):
        # Could the answer depend on x_i and x_j only through their AND or XOR?
        for i, j in combinations(range(self.n), 2):
            patterns = [(self.value(row), self.value(row | 1 << i), self.value(row | 1 << j))
                        for row in self.rows if row & ((1 << i) | (1 << j)) == 0]
            if any(a != b or a != c for a, b, c in patterns) and any(b != c for _, b, c in patterns):
                yield i, j

    def first_gate_representatives(self):
        # Vertex relabeling and edge reversal preserve the target.
        maps = []
        for p in permutations(range(1, self.m + 1)):
            for reverse in (False, True):
                edges = ((p[i - 1], p[j - 1]) for i, j in self.edges)
                maps.append(tuple(self.edges.index((b, a) if reverse else (a, b)) for a, b in edges)
                            + (self.n, self.n + 1))
        representatives = set()
        for i, j in combinations((*range(self.n), self.n + 1), 2):
            representatives.add(min((max(p[i], p[j]), min(p[i], p[j])) for p in maps))
        return representatives


def repeat_bound(target):
    """Certify seven excess wire uses for HC_4 by the restriction argument in README."""
    if target.m != 4:
        return 0

    def no_merge(rows, remaining):
        for i, j in combinations(remaining, 2):
            base = rows & ~target.columns[i] & ~target.columns[j]
            offsets = (0, 1 << i, 1 << j, (1 << i) | (1 << j))
            if len({(target.truth >> offset) & base for offset in offsets}) < 3:
                return False
        return True

    variables = set(range(target.n))
    for count in range(7):
        for fixed in combinations(range(target.n), count):
            rows = target.ones
            for i in fixed:
                rows &= target.columns[i]
            remaining = sorted(variables.difference(fixed))
            if no_merge(rows, remaining):
                continue
            if count != 6 or not all(no_merge(rows >> (1 << i), remaining) for i in fixed):
                raise RuntimeError(f"wire-use restriction check failed for {fixed}")
    return 7


def upper_bound(target):
    """Multiply each cycle's edges. For m=4, factor by the edge leaving vertex 1."""
    gates = []

    def gate(op, left, right):
        gates.append((op, left, right))
        return target.n + 1 + len(gates)

    def combine(op, wires):
        result, *rest = wires
        for wire in rest:
            result = gate(op, result, wire)
        return result

    if target.m == 4:
        groups = []
        for edge in range(3):
            products = [combine("AND", sorted(set(term) - {edge}))
                        for term in target.monomials if edge in term]
            groups.append(gate("AND", edge, combine("XOR", products)))
    else:
        groups = [combine("AND", sorted(term)) for term in target.monomials]
    output = combine("XOR", groups)
    return Circuit(tuple(gates), output)


def formal_identity(target, circuit):
    """Compare exponent vectors with coefficients in F2, keeping powers intact."""
    expected = {tuple(int(i in term) for i in range(target.n)) for term in target.monomials}
    inputs = [{tuple(int(i == j) for i in range(target.n))} for j in range(target.n)]

    def multiply(left, right):
        if len(left) * len(right) > 50_000:
            raise OverflowError("formal expansion exceeds its per-gate product limit")
        terms = set()
        for a, b in product(left, right):
            monomial = tuple(x + y for x, y in zip(a, b))
            terms.symmetric_difference_update((monomial,))
        return terms

    try:
        actual = circuit.evaluate(inputs, set(), {(0,) * target.n}, set.__xor__, multiply)
    except OverflowError:
        return None
    return actual == expected


class Encoding:
    def __init__(self, solver, target, k, cap, repeat_lower):
        self.solver = solver
        self.target = target
        self.k = k
        self.last_var = 0
        self.clauses = 0
        self.gates = []
        self.uses = [[] for _ in range(target.n + 2 + k)]
        self.added_rows = set()
        if k == 0:
            self.outputs = self.one_hot(range(target.n + 2))
            return

        # Search for a minimal circuit at k. Each pin has a one-hot source.
        sources = [*range(target.n), target.n + 1]
        first_pairs = target.first_gate_representatives()
        for index in range(k):
            left, right = self.one_hot(sources[:-1]), self.one_hot(sources[1:])
            and_gate = self.new_var()
            for i, l_wire in left.items():
                for j, r_wire in right.items():
                    if i >= j or (index == 0 and (j, i) not in first_pairs):
                        self.add(-l_wire, -r_wire)
            if index:
                prev_left, prev_right, _ = self.gates[-1]
                for i, p_wire in prev_right.items():
                    for j, r_wire in right.items():
                        if i > j:
                            self.add(-p_wire, -r_wire)
                for j in prev_right.keys() & right.keys():
                    for a, p_wire in prev_left.items():
                        for b, l_wire in left.items():
                            if a > b and a < j:
                                self.add(-prev_right[j], -right[j], -p_wire, -l_wire)
            for choices in (left, right):
                for source, selector in choices.items():
                    self.uses[source].append((index, selector))
            if target.n + 1 in right:
                self.add(-right[target.n + 1], -and_gate)
            self.gates.append((left, right, and_gate))
            sources.append(target.n + 2 + index)

        required = [*range(target.n), *range(target.n + 2, target.n + 1 + k)]
        for source in required:
            self.add(*(selector for _, selector in self.uses[source]))
        constant_pins = [selector for _, selector in self.uses[target.n + 1]]
        if repeat_lower:
            slack = k - (target.n - 1 + repeat_lower)
            for pins in combinations(constant_pins, slack + 1):
                self.add(*(-selector for selector in pins))
        if k + 1 == target.n:
            # All 2k pins are occupied by the 2k distinct required sources.
            for source in required:
                for (_, a), (_, b) in combinations(self.uses[source], 2):
                    self.add(-a, -b)
            for _, selector in self.uses[target.n + 1]:
                self.add(-selector)
        for i, j in target.incompatible_pairs():
            for index, (left, right, _) in enumerate(self.gates):
                if i in left and j in right:
                    self.add(-left[i], -right[j], *(selector for use, selector in
                             self.uses[i] + self.uses[j] if use != index))
        if cap is not None:
            self.degree_cap(cap)

    def new_var(self):
        self.last_var += 1
        return self.last_var

    def add(self, *literals):
        clause = []
        for literal in literals:
            if literal is True:
                return
            if literal is not False:
                clause.append(literal)
        self.solver.add_clause(clause)
        self.clauses += 1

    def one_hot(self, sources):
        choices = {i: self.new_var() for i in sources}
        self.add(*choices.values())
        for a, b in combinations(choices.values(), 2):
            self.add(-a, -b)
        return choices

    def degree_cap(self, cap):
        n = self.target.n
        degrees = [(True, True, *([False] * (cap - 1)))] * n
        degrees += [(True, *([False] * cap))] * 2
        for left, right, and_gate in self.gates:
            a, b, out = [(True, *(self.new_var() for _ in range(cap))) for _ in range(3)]
            for choices, pin in ((left, a), (right, b)):
                for source, selector in choices.items():
                    for d in range(1, cap + 1):
                        self.add(-selector, neg(degrees[source][d]), pin[d])
                for d in range(1, cap + 1):
                    # Each input degree is a lower bound for both gate types.
                    self.add(-pin[d], out[d])
            for d, e in product(range(1, cap + 1), repeat=2):
                self.add(-and_gate, -a[d], -b[e], out[d + e] if d + e <= cap else False)
            degrees.append(out)

    def add_row(self, row):
        if row in self.added_rows:
            return
        self.added_rows.add(row)
        values = [bool(row & (1 << i)) for i in range(self.target.n)] + [False, True]
        target_value = bool(self.target.value(row))
        if self.k == 0:
            for wire, selector in self.outputs.items():
                if values[wire] != target_value:
                    self.add(-selector)
            return

        for index, (left, right, and_gate) in enumerate(self.gates):
            a, b = self.new_var(), self.new_var()
            out = target_value if index == self.k - 1 else self.new_var()
            for choices, pin in ((left, a), (right, b)):
                for source, selector in choices.items():
                    self.add(-selector, -pin, values[source])
                    self.add(-selector, pin, neg(values[source]))
            # XOR when and_gate is false, AND when it is true.
            self.add(and_gate, -a, -b, neg(out))
            self.add(and_gate, a, b, neg(out))
            self.add(and_gate, -a, b, out)
            self.add(and_gate, a, -b, out)
            self.add(-and_gate, -a, -b, out)
            self.add(-and_gate, a, neg(out))
            self.add(-and_gate, b, neg(out))
            values.append(out)

    def decode(self):
        model = set(self.solver.get_model())

        def selected(choices):
            return next(source for source, selector in choices.items() if selector in model)

        if self.k == 0:
            return Circuit((), selected(self.outputs))
        gates = tuple(("AND" if op in model else "XOR", selected(left), selected(right))
                      for left, right, op in self.gates)
        return Circuit(gates, self.target.n + 1 + self.k)


def neg(literal):
    return not literal if isinstance(literal, bool) else -literal


def counterexamples(target, difference):
    # Sample at most two counterexamples per (Hamming weight, output) bucket.
    buckets = {}
    while difference:
        bit = difference & -difference
        row = bit.bit_length() - 1
        difference ^= bit
        hits = buckets.setdefault((row.bit_count(), target.value(row)), [])
        if len(hits) < 2:
            hits.append(row)
    return [row for hits in buckets.values() for row in hits]


def solve_query(result, target, k, cap, repeat_lower):
    with result, Solver(name=SOLVER) as solver:
        problem = Encoding(solver, target, k, cap, repeat_lower)
        for row in target.seed_rows():
            problem.add_row(row)
        calls = 0
        while True:
            calls += 1
            satisfiable = solver.solve()
            details = {"solver_calls": calls, "rows": len(problem.added_rows),
                       "clauses": problem.clauses}
            if not satisfiable:
                result.send(("UNSAT", None, details))
                return
            circuit = problem.decode()
            if cap is not None and circuit.max_degree(target.n) > cap:
                raise RuntimeError("SAT model violates the degree cap")
            difference = target.evaluate(circuit) ^ target.truth
            if difference == 0:
                result.send(("SAT", circuit, details))
                return
            for row in counterexamples(target, difference):
                if row in problem.added_rows:
                    raise RuntimeError("SAT model violates an encoded row")
                problem.add_row(row)


def timed_query(target, k, cap, repeat_lower, limit):
    # CaDiCaL cannot be interrupted by PySAT's timer API. Give the worker one
    # wall-clock deadline for CNF construction and all incremental solve calls.
    context = get_context("fork")
    receiver, sender = context.Pipe(duplex=False)
    worker = context.Process(target=solve_query, args=(sender, target, k, cap, repeat_lower))
    started = monotonic()
    worker.start()
    sender.close()
    ready = []
    try:
        remaining = max(0, limit - (monotonic() - started))
        ready = wait([receiver, worker.sentinel], timeout=remaining)
        if not ready:
            status, circuit, details = "timeout", None, {}
        elif receiver in ready and receiver.poll():
            status, circuit, details = receiver.recv()
        else:
            raise RuntimeError(f"SAT worker exited without a result at k={k}")
    finally:
        receiver.close()
        worker.join(timeout=0 if not ready else 0.2)
        if worker.is_alive():
            worker.kill()
            worker.join()
        worker.close()
    return {"k": k, "status": status, "seconds": round(monotonic() - started, 4),
            "limit_seconds": limit, **details}, circuit


def as_wires(target, circuit):
    names = [f"x{i}{j}" for i, j in target.edges] + ["0", "1"]
    lines = []
    for index, (op, left, right) in enumerate(circuit.gates):
        name = f"g{index}"
        lines.append(f"{name} = {names[left]} {op} {names[right]}")
        names.append(name)
    lines.append(f"output = {names[circuit.output]}")
    return lines


def census_for(target, seconds_per_k, deadline):
    initial = upper_bound(target)
    upper = dict.fromkeys(MEASURES, initial)
    queries = {"B": [], "D": []}
    # A one-output circuit with k useful binary gates uses at most k+1 inputs.
    support_bound = target.n - 1
    started = monotonic()
    repeat_lower = repeat_bound(target)
    restriction_seconds = monotonic() - started
    lower = dict.fromkeys(MEASURES, support_bound + repeat_lower)
    formal_seconds = 0.0

    def consider(circuit):
        nonlocal formal_seconds
        if target.evaluate(circuit) != target.truth:
            raise RuntimeError("invalid Boolean upper bound")
        started = monotonic()
        formal = formal_identity(target, circuit)
        formal_seconds += monotonic() - started
        size = len(circuit.gates)
        eligible = ["B"]
        if circuit.max_degree(target.n) <= target.m:
            eligible.append("D")
        if formal:
            eligible.append("F")
        for measure in eligible:
            if size < len(upper[measure].gates):
                upper[measure] = circuit
        return sorted(eligible)

    if initial.max_degree(target.n) > target.m or consider(initial) != sorted(MEASURES):
        raise RuntimeError("invalid initial degree-capped or formal upper bound")

    for measure in ("B", "D"):
        cap = target.m if measure == "D" else None
        stop = len(upper[measure].gates)
        sizes = list(range(lower[measure], stop))
        if measure == "B":
            # Confirm the lower bound at k-1 and find a SAT witness at k for
            # the small exact cases. At m=4 also cross-check the support bound.
            if target.m < 4:
                sizes = [support_bound - 1, *sizes, stop]
            else:
                sizes = [support_bound, *sizes]
        for k in sizes:
            limit = min(seconds_per_k, deadline - monotonic())
            if limit <= 0:
                break
            query_repeat_lower = repeat_lower if k >= support_bound + repeat_lower else 0
            query, circuit = timed_query(target, k, cap, query_repeat_lower, limit)
            queries[measure].append(query)
            print(f"m={target.m} {measure} k={k}: {query['status']} ({query['seconds']:.3f} s)", flush=True)
            if circuit is not None:
                if k < lower[measure]:
                    raise RuntimeError("SAT model contradicts the lower bound")
                query["witness_valid_for"] = consider(circuit)
                break
            if query["status"] == "UNSAT" and k == lower[measure]:
                lower[measure] = k + 1
                if measure == "B":
                    lower["D"] = lower["F"] = lower["B"]

    seconds = {m: sum(q["seconds"] for q in rows) for m, rows in queries.items()}
    return {
        "m": target.m,
        "edge_order": [f"x{i}{j}" for i, j in target.edges],
        "cycle_monomials": [[f"x{target.edges[i][0]}{target.edges[i][1]}" for i in term]
                            for term in target.monomials],
        "support_lower_bound": support_bound,
        "excess_wire_uses_lower_bound": repeat_lower,
        "restriction_check_seconds": round(restriction_seconds, 4),
        "measures": {
            measure: {
                "lower": lower[measure],
                "upper": len(upper[measure].gates),
                "exact": lower[measure] == len(upper[measure].gates),
                "direct_seconds": round(seconds.get(measure, formal_seconds), 4),
                "shared_boolean_query_seconds": round(seconds["B"], 4) if measure != "B" else 0,
                "queries": queries.get(measure, []),
                "upper_circuit": as_wires(target, upper[measure]),
                "upper_syntactic_degree": upper[measure].max_degree(target.n),
            }
            for measure in MEASURES
        },
    }


def read_circuit(target, lines):
    names = [f"x{i}{j}" for i, j in target.edges] + ["0", "1"]
    gates = []
    for index, line in enumerate(lines[:-1]):
        name, equals, left, op, right = line.split()
        if (name, equals) != (f"g{index}", "=") or op not in ("AND", "XOR"):
            raise ValueError(f"invalid gate: {line}")
        gates.append((op, names.index(left), names.index(right)))
        names.append(name)
    output, equals, name = lines[-1].split()
    if (output, equals) != ("output", "="):
        raise ValueError(f"invalid output: {lines[-1]}")
    return Circuit(tuple(gates), names.index(name))


def self_test(results_path):
    saved = json.loads(results_path.read_text()) if results_path.exists() else None
    for m, expected_terms in enumerate((1, 2, 6), start=2):
        target = Target(m)
        # Independently enumerate successor maps and follow the orbit of vertex 1.
        cycles = set()
        for successors in permutations(range(1, m + 1)):
            edges = set()
            vertex = 1
            while (vertex, successors[vertex - 1]) not in edges:
                edge = vertex, successors[vertex - 1]
                edges.add(edge)
                vertex = edge[1]
            if len(edges) == m:
                cycles.add(frozenset(edges))
        generated = {frozenset(target.edges[i] for i in term) for term in target.monomials}
        if len(target.monomials) != expected_terms or generated != cycles:
            raise RuntimeError(f"m={m}: wrong Hamiltonian cycle definition")
        repeats = repeat_bound(target)
        # A truth-table match must not pass the formal check by reducing x² to x.
        witness = upper_bound(target)
        square = Circuit(witness.gates + (("AND", witness.output, witness.output),), witness.output + 1)
        if target.evaluate(square) != target.truth or formal_identity(target, square) is not False:
            raise RuntimeError(f"m={m}: formal check did not distinguish squaring")
        if saved:
            entry, = (row for row in saved["cases"] if row["m"] == m)
            if entry["edge_order"] != [f"x{i}{j}" for i, j in target.edges]:
                raise RuntimeError(f"m={m}: wrong reported edge order")
            if entry["excess_wire_uses_lower_bound"] != repeats:
                raise RuntimeError(f"m={m}: wrong reported wire-use lower bound")
            reported = {frozenset(term) for term in entry["cycle_monomials"]}
            expected = {frozenset(f"x{i}{j}" for i, j in cycle) for cycle in cycles}
            if len(entry["cycle_monomials"]) != expected_terms or reported != expected:
                raise RuntimeError(f"m={m}: wrong reported cycles")
        for measure in MEASURES:
            circuit = witness
            if saved:
                result = entry["measures"][measure]
                circuit = read_circuit(target, result["upper_circuit"])
                if len(circuit.gates) != result["upper"] or circuit.max_degree(target.n) != result["upper_syntactic_degree"]:
                    raise RuntimeError(f"m={m}, {measure}: wrong reported size or degree")
            if target.evaluate(circuit) != target.truth:
                raise RuntimeError(f"m={m}, {measure}: circuit fails the truth table")
            if measure == "D" and circuit.max_degree(target.n) > m:
                raise RuntimeError(f"m={m}, D: circuit fails the degree cap")
            if measure == "F" and formal_identity(target, circuit) is not True:
                raise RuntimeError(f"m={m}, F: circuit fails formal expansion")
        print(f"m={m}: {expected_terms} cycles and all three upper bounds verified on {len(target.rows)} inputs")
    print(f"Self-test passed using {'results.json' if saved else 'the built-in witnesses'}.")


def render_markdown(results):
    lines = ["# Hamiltonian-cycle circuit census", "",
             "Cells give size or inclusive bounds, with runtime in seconds.",
             "Each cell includes the shared restriction check and Boolean SAT time.", "",
             "| m | F | D | B |", "| --- | --- | --- | --- |"]
    for case in results["cases"]:
        cells = []
        for measure in MEASURES:
            row = case["measures"][measure]
            size = str(row["upper"]) if row["exact"] else f"[{row['lower']}, {row['upper']}]"
            runtime = (row["direct_seconds"] + row["shared_boolean_query_seconds"] +
                       case["restriction_check_seconds"])
            cells.append(f"{size} ({runtime:.3f} s)")
        lines.append(f"| {case['m']} | " + " | ".join(cells) + " |")
    lines += ["", f"Total census wall time was {results['wall_seconds']:.3f} s.", "", "## SAT queries", "",
              "| m | Measure | k | Result | Seconds | Limit (s) | Rows | Solver calls |",
              "| --- | --- | --- | --- | --- | --- | --- | --- |"]
    for case in results["cases"]:
        for measure in ("B", "D"):
            for query in case["measures"][measure]["queries"]:
                lines.append(f"| {case['m']} | {measure} | {query['k']} | {query['status']} | "
                             f"{query['seconds']:.3f} | {query['limit_seconds']:.1f} | "
                             f"{query.get('rows', '—')} | {query.get('solver_calls', '—')} |")
    lines += ["", "## Upper-bound circuits", ""]
    for case in results["cases"]:
        groups = {}
        for measure in MEASURES:
            circuit = tuple(case["measures"][measure]["upper_circuit"])
            groups.setdefault(circuit, []).append(measure)
        for circuit, measures in groups.items():
            label = ", ".join(measures)
            lines += [f"### m = {case['m']} ({label})", "", "```text", *circuit, "```", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--seconds-per-k", type=float, default=60, help="wall-clock deadline for each query")
    parser.add_argument("--total-seconds", type=float, default=600, help="total search wall-clock budget")
    args = parser.parse_args()
    results_path = HERE / "results.json"
    if args.self_test:
        self_test(results_path)
        return
    if not 0 < args.seconds_per_k <= args.total_seconds <= 3300:
        parser.error("require 0 < --seconds-per-k <= --total-seconds <= 3300")
    started = monotonic()
    deadline = started + args.total_seconds
    cases = [census_for(Target(m), args.seconds_per_k, deadline) for m in (2, 3, 4)]
    results = {"solver": SOLVER, "seconds_per_k": args.seconds_per_k, "budget_seconds": args.total_seconds,
               "wall_seconds": round(monotonic() - started, 4), "cases": cases}
    results_path.write_text(json.dumps(results, indent=2) + "\n")
    (HERE / "results.md").write_text(render_markdown(results))
    self_test(results_path)


if __name__ == "__main__":
    main()
