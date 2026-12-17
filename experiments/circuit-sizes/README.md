# Exact circuit sizes for three and four inputs

Every gate can compute any of the 16 binary Boolean functions. Wires can be reused freely, and the original inputs and constants 0 and 1 are available at zero cost. Knuth’s cost gives both output polarities the same price. The strict cost charges every gate and gives only the original inputs and constants for free. The two counts differ only for negated inputs. A circuit with a gate at its output can change that gate’s four-bit operator to produce the opposite result at the same cost. [Published comparisons and recorded runtime](results.md)

## Rerun

From the repository root, use uv and the project’s Lean toolchain. On the first run uv installs `python-sat` from `uv.lock`, which needs network. This command runs both solvers, checks the mapped witnesses, regenerates the three outputs, and runs the standalone Lean check. The default is four SAT worker processes. Use `--jobs 1` for a serial run.

```sh
uv run --project experiments/circuit-sizes python -I experiments/circuit-sizes/census.py
```

The recorded run took **101.515 seconds** with four workers, including **52.818 seconds** for Lean.

To check the generated Lean file on its own, run `lake env lean -DwarningAsError=true experiments/circuit-sizes/Certificates.lean` from the root. Each theorem uses `decide` to check the witness’s gate count and all rows of the representative’s truth table. The script checks the Lean exit code and each theorem’s reported axioms. The file is standalone.

## Why the search covers all circuits

- For each number of inputs, group truth tables by input negation, input permutation, and output negation (NPN equivalence). Input negations can be absorbed into the operators at every pin fed by a negated input. Output negation can be absorbed into the last operator. Both changes are reversible and preserve circuit size whenever at least two inputs are essential. Constants and single-input functions are handled by the zero-gate queries and the strict negated-input check.
- In the SAT formula, choose one pair of earlier wires and the operator bits at each gate. Add a value variable for each intermediate gate on each nonzero input row. If a pair is chosen and its values select an operator bit, the gate’s value must equal that bit. The last gate’s values are fixed to the target. This follows the structure of [Kojevnikov, Kulikov, and Yaroslavtsev, §3.1](https://grigory.us/files/sat09.pdf#page=3).
- A minimum circuit can drop gates outside the output’s ancestry. Fix any inessential original inputs to constants. A gate fed by a constant, fed twice by the same wire, or computing an operator that ignores a pin then reduces to a constant, a wire, or a negated wire. Absorb a negation into all consumers, or into the preceding operator if the reduced gate is the output. The zero-gate cases cover reduction to a constant or bare literal. Thus a minimum circuit for a function with at least two essential inputs needs only distinct fanins and operators that depend on both pins. Every essential input and every gate except the last must be used.
- The representative is the numerically smallest table in its orbit whose value on the all-zero input is zero. For each intermediate gate, flip its output if necessary to make that row zero, and compensate in its consumers. This normalizes the entire circuit without increasing its size. Only five four-bit operators with zero on input `00` depend on both pins. Swapping pins and transposing their operator lets the encoding keep the pins in increasing order. Among all topological orders, take the lexicographically least sequence of pin pairs, comparing larger pins first. Adjacent gates with decreasing pairs cannot depend on one another since a wire from the first gate would increase the second pair. Swapping these gates would give a smaller sequence. The formula can therefore require nondecreasing pairs.
- Query successive gate counts with both CaDiCaL and Glucose. For a reported positive minimum `c`, both solvers returned UNSAT at `c − 1` and every smaller count. Each formula at positive size describes exactly that many gates in the form above. Checking every smaller size covers all possible minimum circuits. The literal orbit splits under strict cost. One extra zero-gate query per input count rules out a strict zero-gate witness for a negated input, and permuting inputs covers the other negated literals. One NOT gate reaches the strict upper bound.

## Reading the output

- `results.json` gives the representative and its costs under both conventions. `members_by_strict_cost` enumerates every truth table in the orbit under its own strict cost. Each member shares the representative’s free-output cost. Bit `r` of a truth table is the value on row `r`, with input `i` equal to bit `i` of the row number. Circuit wires `0` through `n−1` are inputs, `n` is zero, and `n+1` is one. The gates follow in list order. Each gate is `[left wire, right wire, op]`, with bit `2 * left_value + right_value` of `op` giving the output. Query timings are wall seconds per solver, including loading the formula.
- The independent Python evaluator checks both solvers’ SAT witnesses and re-evaluates the transformed circuits for all 256 and 65,536 functions under both conventions. The Lean file checks one concrete circuit for each of the 236 representatives. Those circuits also satisfy strict cost, since the representatives of the literal classes are positive inputs.
- The lower bounds are two independent solver results on the same CNF. The encoding and the symmetry argument are explained above. Lean verifies the listed representative circuit evaluations and lengths. There is no checked SAT proof trace or formal verification of the encoding and symmetry reductions.

In `results.json`, every object key is a string, as JSON requires: gate counts appear as `"3"`, not `3`.
