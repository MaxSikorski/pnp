# Re-run the lab results audit

From the project root, run the shell-only fixture test, then the audit.

```bash
bash scripts/audit/run-audit.sh --self-test
bash scripts/audit/run-audit.sh
```

The fixture test takes less than a second and needs no Lean tools. It accepts
standard and axiom-free reports, including wrapped output, and rejects `sorryAx`
and missing reports.

The full run needs the toolchain in [lean-toolchain](../../lean-toolchain), its
`leanexport` and `nanoda_bin` executables, and the audit modules already built at
the project's package pins. The runner finds the tools through Lake. The full
module names are in [run-audit.sh](run-audit.sh). The runner uses the existing
build and runs outside CI.

| Check | What a pass means |
| --- | --- |
| [AuditAxioms.lean](AuditAxioms.lean) | The audited library declarations and supporting results use only `propext`, `Classical.choice` and `Quot.sound`. |
| [AuditPins.lean](AuditPins.lean) | Lean accepts the expected theorem types, definition bodies, examples and bridges. The E^NP headline also has a syntactic type check. The runner checks the four printed bridge axiom reports. |
| [Replay.lean](Replay.lean) | Lean's kernel accepts the safe, non-partial cslib and cslib-frontier declarations submitted for replay on top of the imported base. Each requested declaration must be present afterward. The selected-constant count includes declarations the replay API skips. |
| [nanoda.json](nanoda.json) | Nanoda checks the exports for ETH/SH, the model counter, VP/VNP and E^NP. This covers the dependencies actually used, including exported Mathlib declarations. Both sides of each pipeline must succeed and nanoda must report a successful check. |

The export is streamed directly into nanoda, which prints its axiom list and
summary to stdout. The configuration uses six nanoda threads with 1 GiB stacks.
This is a reservation setting. The checks run serially. On the machine we used the
full run took about 11½ minutes and peaked at about 6.8 GiB resident memory.
Times vary with hardware and cache state. See the
[checkout run](../../docs/audit-lab-results-2026-12.md#checkout-run) for the
individual times and declaration counts.

To run just the Lean pins or see the raw library axiom reports, use:

```bash
lake env lean scripts/audit/AuditPins.lean
lake env lean scripts/audit/AuditAxioms.lean
```

The manual statement comparison, build source-hash check and remaining limits are
recorded in the [audit report](../../docs/audit-lab-results-2026-12.md).

## Coverage and known gaps
- The E^NP checks cover Corollary 1.4 (`exists_mem_ENP_frequently_lt_circuitComplexity`) only.
  Corollary C.1 (`exists_mem_ENP_forall_not_mem_SIZE_linear`) lives in a module that is not built
  here, so the runner does not check it; a break in its proof chain would not fail this script.
  To cover it, build `CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.ENPLinearSize`
  and add it to the replay and nanoda lists.
- The axiom check reads every line `lake env lean` prints. Any Lean warning makes it fail. That is
  deliberate: it fails closed, never open.
- `--self-test` covers the axiom filter only; the replay program has no small fixture yet, so a
  regression in it shows up only on a full run (about 11 minutes, 7 GB peak memory).

## Re-check every pnp theorem with a second kernel

```bash
bash scripts/audit/check-pnp.sh --self-test
bash scripts/audit/check-pnp.sh
```

The self-test needs `uv` and Python but runs without Lean. The full check uses
the existing `PNP` build and the pinned toolchain's `leanexport` and `nanoda_bin`.
It runs outside CI. On the machine we used it took about 88 seconds and peaked at
4.85 GiB of resident memory.

A pass means nanoda accepted every declaration listed in `scripts/Axioms.lean` and
its exported dependencies, using only `propext`, `Classical.choice` and
`Quot.sound`. Nanoda independently checks the same exported proof terms that
Lean checked.
