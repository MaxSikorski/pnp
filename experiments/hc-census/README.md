# Does x² = x make Hamiltonian cycles cheaper?

The census counts XOR and AND gates in circuits for the parity of the directed Hamiltonian cycles on two, three, and four vertices. Each possible directed edge is one input bit. A cycle contributes the product of its edge bits, and the circuit XORs those products. The constants 0 and 1 are free and each gate takes two inputs. Counting each cycle from vertex 1 gives 1, 2, and 6 terms, respectively.

- **F** requires the circuit to expand to the same polynomial over F₂. Powers such as x² are kept.
- **D** requires the right answer on every Boolean input and imposes a degree limit of m at every gate. A variable starts at degree 1, a constant at 0, an XOR takes the larger degree, and an AND adds the two degrees.
- **B** requires the right answer on every Boolean input and allows any gate degree.

## Results

| m | F | D | B |
| --- | --- | --- | --- |
| 2 | 1 (0.048 s) | 1 (0.048 s) | 1 (0.048 s) |
| 3 | 5 (0.093 s) | 5 (0.092 s) | 5 (0.092 s) |
| 4 | [18, 20] (122.593 s) | [18, 20] (242.602 s) | [18, 20] (122.593 s) |

Each cell gives an exact size or an inclusive range, followed by elapsed seconds. Times include the shared Boolean search and restriction check where applicable. [Per-query timings and every upper-bound circuit](results.md)

**Inconclusive.** The three measures agree at two and three vertices. At four vertices, the Boolean circuit can save at most two gates over the formal circuit, and the data also allow the sizes to be equal. The census gives no instance of a Boolean saving and leaves the trend at larger sizes open. We had decided in advance to drop the algebraic route (carry the method behind VP ≠ VNP toward Boolean circuits) only if the census showed a large saving that grows with m.

## How the census works

For each gate count, the SAT formula chooses the two earlier wires and the gate type, then applies the standard XOR and AND truth tables on each encoded input row. The degree-capped version also propagates degree lower bounds across the selected wires and rejects any AND whose forced degree exceeds m. Those constraints admit the actual syntactic degrees whenever they fit the cap. At two and three vertices, the search uses all rows. At four vertices, it starts with the all-zero and all-one inputs, each bare cycle, and each cycle with one edge deleted. Every SAT candidate is checked against all 4,096 rows. A failing row is added to the formula, and the search resumes. An UNSAT result on any subset rules out a circuit for the full table. CaDiCaL runs in a separate process with one wall-clock deadline per gate count, including all SAT calls for that count.

Every gate of a minimum circuit contributes to the output, and the circuit uses every input on which the answer depends. A minimum Boolean or degree-capped circuit can omit 0 as a gate input, omit AND with 1, and omit gates with the same wire on both pins, since each such gate simplifies. Pins are sorted because both operators commute. Among equivalent orderings of the gates and relabelings of the vertices (including reversal of all edges), a minimum circuit has a lexicographically first sequence of pin pairs ordered by larger pin first, then smaller pin. Its adjacent pin pairs are nondecreasing. If the second gate depends on the first, its larger pin is greater. Otherwise the two gates can swap places, so a decrease would contradict the choice of sequence. The first pair is smallest in its relabeling orbit by the same choice. These rules preserve at least one representation of each minimum. A raw input pair can feed just one gate together only if the target depends on the pair through one bit. The encoding requires an additional use whenever neither XOR nor AND could supply that bit. An UNSAT query advances a lower bound only after all smaller counts have been excluded.

A Boolean lower bound applies to both D and F, because either kind of circuit must get the Boolean table right. For m = 2 and m = 3, the searches returned UNSAT at 0 and 4, then SAT at 1 and 5 respectively. Both SAT witnesses also met the degree caps and matched the formal polynomials by symbolic expansion. At m = 4, the shared 20-gate witness groups the six terms in pairs by their edge leaving vertex 1 and pulls that edge out of each pair. Its maximum syntactic degree is 4. Lean checks the Boolean identities for every input and the formal identities over `MvPolynomial (Fin n) (ZMod 2)`. Python also compares full exponent vectors, without any x² = x reduction. [Lean certificates](Certificates.lean)

### Why four vertices require at least 18 gates

A circuit with k useful gates and n essential inputs has 2k input pins. At least n pins use original inputs, and at least k − 1 pins use the outputs of the gates other than the final gate. Count the uses after the first use of each wire with a variable upstream, including the input wires themselves. Their total is at most k + 1 − n. For HC₄ all 12 inputs are essential. The check below requires at least seven uses past the first, so k is at least 18. This also limits the constant-1 pins in the SAT formulas at k = 18 and k = 19 to zero and one, respectively.

For each pair of free inputs, fix the pair to 00, 01, 10, and 11 and look at the resulting four truth tables on the other free inputs. If there are at least three distinct tables, that pair cannot reach the output solely through a single bit. The Python check finds this property for every pair after any choice of up to five inputs fixed to 1. For any sixth input, the property still holds with that input fixed to 1 or can be restored by fixing it to 0. For twelve six-input sets, the all-ones choice fails. In each of those sets, whichever input comes sixth can be fixed to 0 while the other five stay at 1.

To see how this counts repeated wire uses, follow the circuit up to the first gate that structurally depends on two free inputs. Its two incoming wires each depend on a different single free input. If neither of those inputs has a wire that branches before the two signals meet, every path from them to the output runs through this one gate. The gate's one-bit result then accounts for the pair's entire effect on the output, contradicting the three distinct truth tables. Thus some wire depending on just one of the two inputs has at least two uses. Fix that input and remove wires with no free inputs upstream. The repeated wire disappears, and deleting wires cannot create another repeat. The verified restriction property lets this argument run once before any restrictions and once after each of six successive restrictions. This forces seven repeats in the original circuit. [Restriction check in `census.py`](census.py)

## Run and verify

From this folder, run the census with uv. On the first run uv installs `python-sat` from `uv.lock`, which needs network. The recorded run used a 60-second deadline per SAT query.

```sh
PYTHONDONTWRITEBYTECODE=1 uv run python census.py --seconds-per-k 60
PYTHONDONTWRITEBYTECODE=1 uv run python census.py --self-test
```

From the repository root, run the standalone Lean check.

```sh
lake env lean -DwarningAsError=true experiments/hc-census/Certificates.lean
```

The self-test constructs the cycles independently, checks every reported circuit on every Boolean input, checks the reported D degrees, and checks the F polynomials symbolically. Lean accepted all six identities with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## What remains open

The recorded run took 242.802 seconds. The Boolean and degree-capped SAT queries at 18 and 19 gates each hit their 60-second deadlines. The four-vertex lower bound comes from the restriction argument and Python check above. Lean checked the upper bounds, and the SAT statuses use CaDiCaL's answers without separate proof-trace checking. The formal four-vertex search used the shared Boolean lower bound and the checked formal witness. The exact four-vertex sizes and all larger cases remain open in this census.
