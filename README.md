# pnp: P vs NP in Lean 4

My goal is a proof: either P = NP or P ≠ NP. I know it is one of the hardest open problems there is. I want to help
the world find that proof, and I want a machine to check it, so nobody has to take my word for the proof.

**This does not solve P vs NP.** Nothing here proves it either way. It is a Lean-checked starting point and a place to test ideas.

The [website](https://maxsikorski.github.io/pnp/) explains the question with a puzzle you can try.

I'm Max Sikorski. I'm a builder, not a professional mathematician. I started with the part I could check:
is the question itself written down correctly? So I wrote P vs NP in Lean 4, proved it equivalent to our Lean version
of Stephen Cook's official statement, and tried to break the definitions. So far we also carry over classic results
and run small experiments.

I hope the answer is P ≠ NP. Much of the cryptography we use every day needs it, and the worst case for that
cryptography would be P = NP together with a fast algorithm. A proof of P ≠ NP would not by itself make any system safe:
cryptography needs problems that are hard almost every time, and P ≠ NP only promises some hard cases.
And I don't get to pick the answer: the statement here is neutral, and a proof either way is checked the same way.

A proof and a working algorithm are two different things. I care about what actually runs, but the proof has to come
first, whichever way it goes. I also want to contribute to pequalnp (pequalnp.com/pnp, run by OpenGoat), a public effort
to prove or refute P = NP in Lean ([background](docs/background.md)).

## What is here

P covers yes-or-no questions we can answer in polynomial time.
In NP, every yes has a short certificate we can check in polynomial time.
The certificate's length must also fit a polynomial bound.
“Polynomial time” means the number of steps grows at most like a fixed power of the input length.
Does being able to check a yes that quickly mean we can decide the answer that quickly?

- [PNP/Basic.lean](PNP/Basic.lean) states the question as `PNP.PvsNP`.
  [PNP/CookMain.lean](PNP/CookMain.lean) proves it equivalent to our Lean version of Stephen Cook's statement ([PNP/Cook.lean](PNP/Cook.lean)).
- We try simple examples in [PNP/Sanity.lean](PNP/Sanity.lean).
  Our mutation tests deliberately break the definitions in [PNP/Mutants.lean](PNP/Mutants.lean).
- We carry [Cook–Levin and Ladner's theorem](PNP/Inherited.lean) over to our definitions.
- Two barriers show where arguments can fail. We test what happens when machines can ask
  an oracle for answers in [PNP/Relativization.lean](PNP/Relativization.lean) and when
  circuits can make limited queries in [PNP/Locality.lean](PNP/Locality.lean).
- We count gates for [all three- and four-input Boolean functions](experiments/circuit-sizes/README.md).
  We also count gates for testing whether the number of [directed Hamiltonian cycles](experiments/hc-census/README.md)
  is odd. Each cycle visits every vertex once and returns to the start. The four-vertex result is inconclusive.
- On the algebraic route (carry the method behind VP ≠ VNP toward Boolean circuits),
  we ask what changes when a polynomial only has to agree on [0/1 inputs](PNP/GridRung.lean).
- On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse a gate?),
  we [compare circuits with formulas](PNP/LimitedReuse.lean), where each gate is used at most once.

[PNP/README.md](PNP/README.md) maps the results file by file.
[docs/background.md](docs/background.md) explains the problem, the barriers and the prize rules.

## How this can help you

- **A target to aim at.** `PNP.PvsNP` in [PNP/Basic.lean](PNP/Basic.lean) is the statement. If you prove it, or its
  negation, in Lean with no new axioms, the kernel checks your proof. It can't check that our definitions say what
  Cook meant (see "What nobody has checked" below).
- **Less to read.** [Challenge.lean](Challenge.lean) states six results without their proofs: our question matches Cook's,
  and five more, one of them (P ⊆ NP) carried over from cslib-frontier. The statements use only
  [PNP/Basic.lean](PNP/Basic.lean), [PNP/Cook.lean](PNP/Cook.lean) and Mathlib. Read those three files, and Lean's
  comparator checks that the proofs here prove those statements (step 9 below).
- **What an argument must get past.** The facts behind two known barriers are in Lean here: two oracles that make
  P and NP equal and unequal, carried over from cslib-frontier ([PNP/Relativization.lean](PNP/Relativization.lean)),
  and a test that rules out one kind of argument for an MCSP lower bound ([PNP/Locality.lean](PNP/Locality.lean)).
  The usual conclusion, that such arguments cannot settle P vs NP, is not itself proved in Lean.
- **Open problems.** Two open hypotheses that would each give P ≠ NP are stated in Lean
  ([PNP/Conditional.lean](PNP/Conditional.lean)). "Not proved" below says where each of our two routes is stuck.
- **Found a mistake?** Please open an issue. Corrections are welcome.

## Check it yourself

With elan installed, run these commands from the repository root. Mathlib's prebuilt files take about 7 GB of disk; the other libraries build from source, which takes a while.

1. `elan toolchain install "$(cat lean-toolchain)"` installs the Lean version we use.
2. `lake exe cache get` fetches prebuilt Mathlib files to save build time.
3. `lake build --wfail` checks the library and fails on warnings, including unfinished proofs.
4. `bash scripts/proof-rules.sh` scans our Lean files for proof gaps (allowed only in [Challenge.lean](Challenge.lean), on purpose) and new axioms, then checks every axiom report in order.
5. `lake env lean scripts/Axioms.lean` shows which axioms each listed result uses.
6. `lake env lean -DwarningAsError=true experiments/circuit-sizes/Certificates.lean` checks the gate counts and truth tables of 236 circuits and fails on any warning.
7. `bash scripts/audit/check-pnp.sh` asks nanoda, a second independent kernel, to check the listed proofs and their dependencies.
8. `lake env lean -DwarningAsError=true experiments/hc-census/Certificates.lean` checks the six Hamiltonian-cycle circuit identities from the census and fails on any warning.
9. `lake comparator` checks our proofs against the statements in [Challenge.lean](Challenge.lean). It needs Linux with
   bubblewrap, and it assumes a clean checkout and dependencies you trust (`lake comparator --help`). Elsewhere,
   `lake comparator --inadvisably-no-sandbox` makes the same comparison, but Lean warns that a run without the sandbox is not trustworthy.

As of 2026-12-15, [scripts/Axioms.lean](scripts/Axioms.lean) lists 223 results: 222 theorems and one definition that carries a proof.
The only axioms we allow are `propext`, `Classical.choice` and `Quot.sound`.
The circuit certificates give upper bounds. Two SAT solvers ruled out smaller circuits
in the search, but Lean hasn't checked those solver answers.

The [second check](scripts/audit/README.md) runs outside CI. It needs the built PNP library,
`uv`, an installed Python and the pinned Lean toolchain's `leanexport` and `nanoda_bin`.

## Where this stands

**Proved here**

Lean checked these proofs with no unfinished steps and only the three standard axioms.

- Our bit-string question and Cook's one-tape question are equivalent (`PNP.Cook.PvsNP_iff`).
  `PvsNP_iff_literal` uses Cook's alphabets of at least two letters.
- “Starts with a 1” is in P (`headTrue_mem_PClass`). A broken copy of P that gives the machine
  the same input for every word allows only the empty and the full language, so it loses that
  example (`PClass_ne_mergedInput`).
- Swapping yes and no keeps a problem in P (`compl_mem_PClass`). Every problem in P or NP
  has a decision procedure (`computablePred_of_mem_PClass`, `computablePred_of_mem_NPClass`).
- Our polynomial-time reductions, ways to turn one question into another while keeping
  the answer, match those of cslib-frontier, a Lean library of complexity theory built on cslib
  (`polyReducible_iff_cslib`).
- The Minimum Circuit Size Problem (MCSP) asks whether a truth table has a circuit
  within a given gate count. cslib-frontier's small oracle circuits rule out a stronger
  version of the MCSP lower bound `MCSPHard` (below), one that must also hold for circuits
  with a few oracle gates (`not_MCSPHardLocal`).
- For the Hamiltonian cycle polynomial `HC_m`, we carry the known lower bound for arithmetic circuits
  (circuits of + and × gates that compute a polynomial) over to polynomials that only agree with `HC_m`
  on 0/1 inputs, if their variable degrees or repeated variables are capped
  (`size_gt_of_agreesOnGrid`, `size_gt_of_atMostRepeats`). This is no new lower bound in substance.
  At depth three, `summands_lower_bound` gives a lower bound on the number of products of
  affine forms (sums of bits plus a constant, modulo two) needed to tell if the cycle count
  is odd. It says nothing about whether a Hamiltonian cycle exists.
- For MCSP we use a cubic cutoff. The gate limit grows as the cube of the number of inputs `m`.
  The truth table has `N = 2 ^ m` bits. For infinitely many sizes, De Morgan circuits
  (AND, OR and NOT gates with constants) need at least `N ^ (13 / 12)` gates
  if we cap the number of reused gates plus their total reads (`pow_thirteen_le_of_reuseMass`).
  We can instead cap reused gates and the shared values each piece reads (`pow_thirteen_le_of_cutWidth`),
  or guess a few gates and limit reuse of the rest (`pow_thirteen_hybrid`).
  These bounds start only at `m = 792`, `3267` and `77,832` (truth tables of at least `2 ^ 792` bits).
  We have not checked whether they are already in the literature.
  [PNP/README.md](PNP/README.md) gives the exact limits.

**Carried over from cslib-frontier, not re-proved here**

We use cslib-frontier at a fixed commit (`lakefile.toml`). It also ports several 2026 lab results.

- We use the time hierarchy to put a problem outside P ([OutsideP](PNP/OutsideP.lean)).
  [OutsideNP](PNP/OutsideNP.lean) gives P ⊆ NP (`PClass_subset_NPClass`) and puts the self-halting problem outside NP.
  [Reductions](PNP/Reductions.lean) carries over closure of P and NP under polynomial-time reductions.
- SAT asks whether we can make a Boolean formula true. Cook–Levin says SAT is NP-complete.
  So P = NP exactly when SAT is in P (`PvsNP_iff_SAT_mem_P`).
  If P ≠ NP, some problem in NP is neither in P nor NP-complete (`ladner`).
- [Consequences](PNP/Consequences.lean) uses padding to get EXP = NEXP and E = NE if P = NP.
  Mahaney's theorem says a sparse NP-hard set (polynomially many members per length) would give P = NP.
- P has polynomial-size circuits (`PClass_subset_PPoly`). [Karp–Lipton](PNP/KarpLipton.lean)
  says that if NP does too, the polynomial hierarchy collapses to its second level.
- One oracle makes P and NP equal and another separates them (`baker_gill_solovay`).
  Our question is the empty-oracle case (`PvsNP_iff_empty_oracle`).
- cslib-frontier supplies the bound for `HC_m` as a formal polynomial (`size_gt_of_charP`; [PNP/GridRung.lean](PNP/GridRung.lean)
  cites its source), the MCSP formula bound (`formula_lower_bound_at_cutoff`) and the magnification theorem.
  The `HC_m` bound comes from a 2026 lab claim that VP ≠ VNP. Lean checks it, but no person had certified it
  when we last checked ([background](docs/background.md)). Our [audit](docs/audit-lab-results-2026-12.md)
  checked its statement for exact arithmetic circuits.
- [PNP/Conditional.lean](PNP/Conditional.lean) shows how either of two open hypotheses would imply P ≠ NP,
  and cites their sources: a circuit lower bound for MCSP (`MCSPHard`, `not_PvsNP_of_MCSPHard`), or the
  Satisfiability Hypothesis (SH: no algorithm decides CNF satisfiability in time `2 ^ O(size ^ p)` times a
  polynomial, for any fixed `p < 1`; `not_PvsNP_of_SH`).

**Not proved**

Neither route proves a lower bound for unrestricted Boolean circuits.
When a polynomial only has to agree with `HC_m` on 0/1 inputs, with no cap on degrees or repeats,
the algebraic route gives a bound only for depth-three sums of products over the two-element field.
It gives nothing for depth four or more, for other fields, for formulas, or for general arithmetic or Boolean circuits.
The reuse route's `m ^ 2` target remains open. We want the same `N ^ (13 / 12)` bound for
circuits with up to `m ^ 2` reused gates and no limit on how often each is read (unbounded fan-out).
We haven't proved `MCSPHard` or SH. Both are open, and each implies P ≠ NP, so each is at least as hard to prove. None of this tells us whether P equals NP.

**Parked**

I put aside the lookahead argument on the reuse route, a longer argument aimed at the `m ^ 2` target.
It exists only on paper and is not published here. Our three checks found that it holds after fixes,
but we put the chance of the whole argument surviving at only about 80%, and the small circuit at its
center is the main risk. I estimate 8,000 to 14,000 lines of Lean.
The bound would only start around `m = 2 ^ (3.7e33)`. Its exponent, `13 / 12`, is smaller than the `4 / 3` already known for formulas, though it would also cover circuits with up to `m ^ 2` reused gates.
Only the first probability inequality is here ([PNP/BlockTail.lean](PNP/BlockTail.lean),
`disjointBlockTail`). By itself it says nothing about circuits.

I paused the algebraic route after [PNP/AffineRung.lean](PNP/AffineRung.lean).
The depth-three result over the two-element field is known mathematics and weak.
It gives nothing below `m = 1200`, and below `m = 4800` it only shows that at least one product is needed. I think the next step needs new mathematics.

**What nobody has checked**

No professional complexity theorist has reviewed this repository.
Lean checks proofs. It can't tell us whether a definition says what Cook meant.
We proved equivalence to Cook's model as we wrote it in [PNP/Cook.lean](PNP/Cook.lean).
Three modelling choices there are not proved harmless in Lean: our tape is infinite in both directions
(Cook says only “an infinite tape”), the start state may halt at once, and our NP allows an empty
certificate alphabet, which Cook's does not. Standard arguments say none of them changes P or NP,
but Lean hasn't checked those arguments.
We proved that each of the seven broken copies behaves differently from the real definition.
[PNP/CookContract.lean](PNP/CookContract.lean) pins our definitions and Cook's so the build fails
if one changes. Many results also rest on cslib-frontier's definitions of circuits, MCSP and oracle
machines. Our [audit](docs/audit-lab-results-2026-12.md) covered four of its ported results, and
`lake-manifest.json` fixes its version, but we don't pin its definitions.
A second kernel rechecks every listed result. Corrections are welcome.

[formalization.yaml](formalization.yaml) gives the same summary in a standard form that other tools can read.

## How this is made

AI tools help me with this work, including the drafting and the checking, and the Lean kernel is the judge of every proof.

## Credits

We build on Mathlib, cslib and cslib-frontier, all under Apache-2.0.
We follow Stephen Cook's official problem description for the Clay Mathematics Institute.
For the authors whose results reach us through cslib-frontier, see
[the audit](docs/audit-lab-results-2026-12.md) and [the background](docs/background.md).

## License

Apache-2.0. See [LICENSE](LICENSE).
