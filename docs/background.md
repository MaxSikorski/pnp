# Background: the problem, the barriers, the prize

## The problem
P is the set of yes/no problems a computer can solve in polynomial time. NP is the set where a "yes" answer comes with a certificate that can be checked in polynomial time. P ⊆ NP is easy. The question is whether P = NP. The official statement is Stephen Cook's problem description for the Clay Mathematics Institute (2000). Our Lean version is `PNP.PvsNP` in `PNP/Basic.lean`.

## Why it is hard: the three barriers
1. **Relativization** (Baker, Gill, Solovay 1975). There are oracles A, B with Pᴬ = NPᴬ and Pᴮ ≠ NPᴮ. Any proof that still works with an oracle added (diagonalization, simulation) cannot settle the question.
2. **Natural proofs** (Razborov, Rudich 1994). If strong pseudorandom functions exist, no "natural" circuit lower-bound argument can show NP ⊄ P/poly. Most known combinatorial lower bounds are natural.
3. **Algebrization** (Aaronson, Wigderson 2008). Arithmetization tricks (behind IP = PSPACE) do not get past the first barrier either.

Programs still alive: geometric complexity theory (Mulmuley–Sohoni), stronger circuit lower bounds (Williams' ACC⁰ result, 2011), proof complexity, hardness magnification.

## What changed in November 2026
- **Riemann Hypothesis:** on 2026-11-20 Levent Alpöge (Anthropic) announced a proof of RH and GRH found with Claude, as a Lean library of about 17 million lines. On 2026-11-21 the Lean FRO and the Mathlib Initiative said, "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." The completed checks used `comparator` and `con-leche --compare` for the statement and Lean's kernel, `con-leche`, `con-ron` and other checkers for the proof (re-checked against the post on 2026-12-09). The joint statement covers RH alone. A shorter Lean proof followed on 2026-11-25. No natural-language proof released and no peer review yet (Scientific American, Lean community blog, Waterloo page). So AI plus Lean can plausibly settle a Millennium-level problem, and a checked *statement* is the step that makes such a claim trustworthy. [Joint statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- **Navier–Stokes (claim, unverified):** also on 2026-11-20, Alpöge and Tristan Buckmaster (NYU) posted a 79-page paper claiming unforced finite-time blow-up for 3D Navier–Stokes, with a Lean package whose key numerical certificate is not yet released and is checked outside Lean. OpenAI had claimed the forced case in 2026-09. Clay has accepted nothing (read 2026-12-05).
- **Exponential Time Hypothesis (claim, under review):** OpenAI claims a refutation of ETH (counting k-CNF solutions in 2^O(n log log n / sqrt(log n)) time) with a Lean formalization, under review by a group including Impagliazzo, Paturi and Williams. An independent analysis (arXiv 2611.00517) says it beats brute force only for n above about 10^32. Even if it holds, P vs NP stays open. Related: on 2026-11-30 Anthropic published lattice-cryptography papers with Lean proofs; the Cryptography Incident Review Group says deployed ML-KEM/ML-DSA parameters lose no practical security (read 2026-12-05). Our audit confirmed that the cslib-frontier port refutes ETH and SETH using the weaker Proposition 6.4 counting bound. [Audit report](audit-lab-results-2026-12.md)
- **VP ≠ VNP (claim, Lean-checked, not human-certified):** Anthropic and OpenAI released Lean-backed claims on 2026-11-23. Our audit checked the cslib-frontier separation over every field for exact arithmetic circuits, with the border-complexity results outside the port. [Anthropic release](https://github.com/anthropics/formal-math/blob/main/vp-vnp/README.md), [OpenAI release](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/README.md), [audit report](audit-lab-results-2026-12.md)
- **Public P vs NP attempt:** pequalnp.com/pnp (OpenGoat, by Amichai and Lior) runs many AI agents on "prove or refute P = NP in Lean", with results in `github.com/open-goat/pequalnp-proofs`. It does not claim a proof (read 2026-11-29).
- Lesson for us: the formal statement must be certified-quality first, or no proof built on it counts.

## The prize: what "winning" means
From the Clay Millennium Prize rules (check the current text on claymath.org before relying on any detail):
- The solution is a proof of P = NP or of P ≠ NP. Either one wins.
- It must be published in a qualifying outlet, meaning a refereed mathematics journal of worldwide repute or a form the Scientific Advisory Board accepts.
- At least **two years** must pass after publication, and the solution must have **general acceptance in the global mathematics community**.
- Clay does **not** take direct submissions. After those conditions are met, the Scientific Advisory Board may set up a special committee of experts to review it, and the Clay board makes the award ($1,000,000) on its recommendation.
- A Lean proof is not a requirement and not enough on its own, but a fully machine-checked proof would make "general acceptance" much easier.

## Reading list
Sipser, *Introduction to the Theory of Computation* (ch. 7) · Arora and Barak, *Computational Complexity: A Modern Approach* · Cook, Clay problem description · Aaronson, "P =? NP" survey (2016) · the three barrier papers above.
