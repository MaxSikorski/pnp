# Audit of ported lab results, 2026-12-09

| Result | Lean name | Verdict | Caveats |
| --- | --- | --- | --- |
| ETH and SETH refutations | `Cslib.Complexity.CountingNativeEndpoint.not_ETH`, `not_SETH` | Checked. They refute the standard hypotheses. | The general counting bound is Proposition 6.4 of the paper. The sharper arbitrary-density bound in Theorem 1.1 is outside this port. |
| Satisfiability Hypothesis (SH) | `Cslib.Complexity.SH`, `SH.P_ne_NP` | The definition matches the paper. Lean checks the implication to P ≠ NP. | SH is open. The module for its equivalence to Weak ETH is unbuilt here. |
| VP ≠ VNP over every field | `Cslib.Circuits.Arithmetic.VP_ssubset_VNP`, `size_gt_of_charP` | Checked for exact arithmetic circuits. | The approximation and closure results are outside the port. This is the one MEDIUM finding. |
| Boolean circuit lower bound in E^NP | `Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` | Checked. The statement matches Corollary 1.4, with an informal step in the machine-model comparison. | The bound holds at infinitely many lengths with an unspecified constant. |

We audited the cslib-frontier port at `6a7b7715754e6b53c02147f4f9700e28233ad2d1`.
We compared the Lean statements with textbook definitions, the papers and the labs’ Lean
statements where available. We looked for ways the results could be true for a trivial reason.
The [Lean pins](../scripts/audit/AuditPins.lean) record key types and definitions and check
concrete examples. We rechecked twice each of the two findings first rated MEDIUM (below).
Each recheck confirmed the facts, and both findings were lowered to LOW. We then found the MEDIUM scope gap in the VP port.
There were no HIGH findings.

The trust checks were an axiom scan, replay in Lean’s kernel, a second check with nanoda,
and a comparison of source hashes with the build traces. These checks address different
questions. The scan lists the axioms used. Replay rechecks the library layer. Nanoda is a
separate Rust checker and checks the exported proof dependencies, including those from
Mathlib. The source hashes tie the built library modules to the files we inspected.

## ETH, SETH and SH

**Statements.** `not_ETH` and `not_SETH` refute ETH and SETH. For every fixed clause width
`k` and every rate δ > 0, `decidableInSubexpTime_KSAT` gives a deterministic multitape
machine that decides k-SAT in 2^(δn) times a polynomial in the encoded input length.
`satExponent_eq_zero` says the infimum of achievable rates is zero. Here `n` counts
distinct variables that actually occur. ETH says some positive rate is unavoidable for
3-SAT. SETH says rates approach brute force as the width grows.

**SH.** For each real 0 < p < 1, `SH` rules out a general CNF-SAT algorithm with time
2^O(N^p) times a polynomial in the encoded length. `N` counts variables, clauses and
literal occurrences. `SH.ThreeSAT_notMem_P` says that under SH, 3-SAT is outside P.
`SH.P_ne_NP` gives P ≠ NP for the library’s classes on CNF inputs under the same hypothesis.
The algorithms behind the ETH refutation are consistent with SH. [MIT SH paper](https://arxiv.org/abs/2611.02650v2)

**Verdict.** The definitions match the standard hypotheses. The stage that counts models
has a fixed machine for each width. It matches the scale of the reported OpenAI Lean
challenge and Proposition 6.4. The reported Anthropic main theorem targets the sharper
bound with one machine for all widths. Lean examples check simple SAT instances, local
head reads and the step clock. They also show that zero steps cannot halt a machine and
that some bit-string problem is outside linear time. [OpenAI ETH paper](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf), [OpenAI Lean notes](https://github.com/openai/math/blob/main/lean/docs/378.md), [Anthropic ETH release](https://github.com/anthropics/formal-math/blob/main/eth/README.md)

- **LOW, counting rate.** We lowered this from MEDIUM after rechecking it. The arbitrary-density
  port has `n(log log n)²/√log n` in the exponent. Theorem 1.1 uses
  `n log log n/√log n`. The weaker rate still suffices to refute ETH and SETH.
  We flagged a test title that overstates coverage and a stale note on
  Lemma D.2. A fixed-density bound exists separately.
- **LOW, machine per rate.** The public decision types allow the machine to depend on δ.
  The explicit counting rate and the single-machine guarantees live in
  `exists_declaredCounter` and `exists_modelCounter`.
- **LOW, asymptotic bound.** The constants are unspecified and the rate converges slowly.
  The result gives no practical speed estimate for SAT solving.
- **LOW, size conventions.** The SAT statement uses occurring variables and a list encoding
  with binary labels. The time bound allows a polynomial in the encoded bit length.
  The paper’s declared-variable convention gives the same ETH and SETH questions.
- **LOW, zero exponent.** Lean also gives the empty set of rates infimum zero. Here rate 1
  is available by brute force, and the pins also check the equivalence with subexponential
  decidability.
- **LOW, conditional separation.** The two SH implications use SH as a premise and the
  library’s CNF encoding. The project’s separate conditionals carry the implication to
  our P vs NP statement and Cook’s. [Conditional theorems](../PNP/Conditional.lean)
- **LOW, registry citations.** The two ETH registry entries describe their scope accurately
  but omit the proposition number and page. The SH implications and
  `ETH_iff_satExponent_pos` have no entries.
- **LOW, Weak ETH.** We confirmed the locator for the equivalence in the MIT paper
  (§2.3, Theorem 2.4). The Lean equivalence and its fixed-width version were read from
  source only.
- **LOW, other ETH variants.** The refutations of SharpETH, SingleETH, GapETH, rGapETH,
  rETH and rSETH were unbuilt and outside the audit. We found no counterpart
  to the paper’s NSETH refutation.

The counting internals and the registered Lemma D.2 port were outside this audit.
The lab comparators, lab proofs and the library’s fixed-density endpoints were outside
the rerun.

## VP ≠ VNP

**Statements.** `VP_ssubset_VNP` says VP is a proper subset of VNP over every field.
`size_gt_of_charP` gives a superpolynomial node bound for exact circuits for the
Hamiltonian cycle polynomial, and for the permanent outside characteristic 2.
For each characteristic, the bound holds at all sufficiently large matrix sizes `m`.

**Verdict.** VP consists of polynomial families with small arithmetic circuits. VNP allows
an additional sum over Boolean choices. Hamiltonian cycle belongs to VNP and needs circuits
bigger than any polynomial bound. The pins check that its degree and variable count
are small enough, that it has finite circuits, and that VP contains the determinant
and VNP excludes families of excessive degree. The exact statements match Anthropic’s
Theorem M.3 and Corollary M.4. The pins imply the lab’s transcribed `MainTheorem` and
`Separation`, corresponding to Theorem 1.1 and Corollary 1.2. [Anthropic paper and Lean release](https://github.com/anthropics/formal-math/blob/main/vp-vnp/README.md)

- **MEDIUM, exact-only port.** We found that the port covers two of the lab’s four
  statements. `MainTheoremApprox` and `SeparationClosure` cover approximation and show that
  VNP is outside the closure of VP (Theorem 1.4, proved as N.5). The library defines
  `VPBar` and has some supporting lemmas. The two border-complexity conclusions are absent.
- **LOW, algebraic scope.** This is about computing formal polynomials with arithmetic
  circuits. It gives no result about Boolean P vs NP, NP vs P/poly or #P.
- **LOW, size threshold.** The bound is asymptotic. Its threshold is unspecified, and the
  displayed formula exceeds even `m` only once log₂ m exceeds about 1.68 × 10¹⁹.
- **LOW, circuit size translation.** The library derives the paper’s gate list from its
  circuit model. The audit pins prove the converse with the same node count, including inputs.
- **LOW, stale manual.** The library manual still says the separation is absent.
- **LOW, provenance.** The port is marked an upstream candidate and has no results-registry
  entry. The lab reports no human mathematics check of its proof.
- **LOW, explicit constant.** The port fixes `c = 1/1600²` in the bound
  `m^(c(log₂ m)^(1/3))`. The lab’s exact claim asks for some positive absolute `c`.
- **LOW, small Hamiltonian cycles.** The conventions give HC₀ = 1 and HC₁ = x₀₀.
  The audit checked small cases. These conventions have no effect on the large-size bound.
- **LOW, representation.** The audit proved the variable reindexing harmless and checked
  that every field has characteristic zero or prime. The permanent guard matters because
  it equals the determinant in characteristic 2.

The reverse class bridge from the lab’s arbitrary finite variable types was outside the
audit, as were the border lemmas, the real-field intermediate results and OpenAI’s parallel
proof. The exponent pin mutant failed by heartbeat timeout, a weaker check than a type error.

## E^NP circuit lower bound

**Statement.** One language in E^NP needs more than `c n √(ln n)` gates at infinitely many
input lengths, for one fixed `c > 0`. E^NP means time 2^O(n) with access to an NP oracle,
which answers queries to a fixed problem in NP. Queries may be exponentially long.
Every binary Boolean gate is allowed. Inputs and wiring are free, and the measure is the
minimum gate count.

**Verdict.** The statement matches Corollary 1.4 of the OpenAI paper. The audit checked that
the empty language fails the hardness test and that the least gate count is a real minimum.
The oracle class matches Cook’s NP on bit strings. The audit checked that the library
machine has finite control, the stated clock and probability-one correctness. Fixing its
coins to obtain a textbook deterministic oracle machine was argued informally. [OpenAI ETH paper, §1 and Appendix C](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf)

- **LOW, infinitely often and constant.** We lowered this from MEDIUM after rechecking it. The
  paper makes the same claim as Lean. The bound beats every linear bound on an infinite
  set of lengths. It gives no lengths or usable crossover. The older 3.1n − o(n) comparison
  holds at every large length. We also found a newer 4n − O(log n) preprint claim.
  [Li–Yang](https://eccc.weizmann.ac.il/report/2021/023/), [Mishra–Santhanam preprint](https://eccc.weizmann.ac.il/report/2026/260/)
- **LOW, textbook class bridge.** The end-to-end inclusion in textbook E^NP, the reverse
  inclusion and a proof that the class excludes some languages are absent from the pins.
- **LOW, linear-size module.** Corollary C.1 says one E^NP language has no linear-size
  De Morgan circuit family. Its module and hard-length corollary were unbuilt. We
  checked copies using the same proof terms and derived the C.1 statement
  from the built Corollary 1.4. The rerun checks the original built helpers, not C.1 itself
  (see `scripts/audit/README.md`).
- **LOW, review tier.** Both E^NP registry entries default to `recorded`. Their scope
  text matches the statements. The registry validation was outside the run.
- **LOW, lab coverage.** The lab’s Lean release for this paper covers the counting
  algorithm. The two circuit corollaries have no lab Lean statement to compare.
- **LOW, zero-size edge case.** No language has zero-gate De Morgan circuits at every
  length, so the `C = 0` case in C.1 holds for any language. Hardness at arbitrarily
  large linear constants is the content.
- **LOW, PDF text.** The text layer drops the square root. The printed equation has
  `√(ln n)`, as Lean does.
- **LOW, Williams implication.** The registry cites Theorem 6.1, the implication from
  ETH’s failure to the linear-size lower bound. The port derives the conclusion from
  its own SAT algorithm and has no separate statement of the implication.
  [Williams, 2010 version](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf)

The succinct reduction, time hierarchy and witness construction were outside the
mathematical review. The pins also leave the body of `runConfigFrom` unchecked.

## Trust checks and rerun

We replayed 26,579 selected constants from 782 ETH/SH library modules in 121 s
and 16,064 from 361 VP library modules in 63 s. Nanoda 0.4.31 checked 62,948 declarations
for the eight ETH/SH theorems, 62,547 for the model counter and 63,128 for the VP pair.
All passed. We also ran the toolchain’s ordinary `leanchecker` on `AllFields`.
It exited 0.

We matched both package HEADs against the manifest (cslib-frontier `6a7b771`
and cslib `5d861be`). We recomputed Lake source hashes for 1,498 cslib-frontier modules
and 66 cslib modules. All 1,564 matched their local build traces. No inspected package
source was newer than its checkout.
Mathlib came from the downloaded cache. Nanoda checked the Mathlib declarations these
exports use. The source trace check was separate from the rerun.

### Checkout run

On 2026-12-09, the [audit runner](../scripts/audit/README.md) checked 30 library axiom
reports and compiled the merged pins with four more bridge axiom reports. All 34 used
only `propext`, `Classical.choice` and `Quot.sound`. The shell-only self-test passed.
`lake build` completed all 8,030 jobs with no warnings. The project’s separate axiom
check also passed with 113 reports.

| Target | Library modules | Constants selected for replay | Replay time |
| --- | ---: | ---: | ---: |
| ETH/SH | 782 | 26,579 | 153 s |
| VP/VNP | 361 | 16,064 | 95 s |
| E^NP | 1,136 | 43,803 | 203 s |

| Target | Nanoda declarations checked with no errors | Nanoda time |
| --- | ---: | ---: |
| ETH/SH | 62,948 | 54 s |
| ETH model counter | 62,547 | 48 s |
| VP/VNP | 63,128 | 57 s |
| E^NP | 73,243 | 53 s |

Both E^NP checks were new in this run. Nanoda also rejected a small control export
that declared `sorryAx`. The run took about 11½ minutes with a peak resident size
of about 6.8 GiB.

```text
Audit passed: axiom checks, pins, 3 kernel replays, 4 nanoda checks (687s).
Audit peak resident size: 7158064 KB
```

## What we did not check

- We did not review the mathematics of the proofs. The audit checked the statements and
  ran the machine checks listed above.
- We stopped `leanchecker --fresh` before it finished replaying the full closure
  including Mathlib. It had run for about ten minutes and used about 4 GB of RAM.
  The toolchain’s lean4lean reports “incompatible header” on these oleans.
- The lab files were read through web summaries, or transcribed from the printed paper
  for VP. They were not compared byte for byte at pinned commits.
- `SH_iff_WeakETH` and `SH_iff_WeakKETH` have no Lean checks in this checkout.
  Their module and the power-time counting dependency are unbuilt.
- Other registered ports were outside the audit. This includes the sparse polynomial
  counting result (Lemma D.2) and the unbuilt named linear-size endpoints.

None of this is progress on P vs NP. The ETH refutation is an algorithm. VP ≠ VNP is
about algebraic circuits. `SH.P_ne_NP` is conditional on SH, which is open.
