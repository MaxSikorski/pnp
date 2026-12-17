/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Inherited
public import CslibFrontier.Computability.Complexity.Classes.Padding
public import CslibFrontier.Computability.Complexity.Classes.Sparse.Mahaney

/-!
# More classic consequences, carried over to our statement

Through `Inherited.PvsNP_iff_encBits`, cslib-frontier's theorems about `P encBits = NP encBits`
are theorems about our `PvsNP`:

* `EXP_eq_NEXP_of_PvsNP`, `E_eq_NE_of_PvsNP`: **if P = NP, then EXP = NEXP and E = NE**, by
  padding (Book 1974). Read backwards (`not_PvsNP_of_EXP_ne_NEXP`): separating EXP from NEXP for
  any one encoding would prove P ≠ NP.
* `PvsNP_of_sparse_NPHard`: **Mahaney's theorem** (1982). If some sparse language (polynomially
  many members of each length) is NP-hard under polynomial-time many-one reductions, then P = NP.

The classes EXP, NEXP, E, NE, SPARSE and NP-hardness are cslib-frontier's (multi-tape machines,
deterministic and nondeterministic time).

What this does NOT prove: whether P equals NP. These are classical theorems, proved in
cslib-frontier and now stated for our `PvsNP`.
-/

@[expose] public section

namespace PNP.Consequences

open Cslib.Complexity Turing.MultiTapeTM

/-- **If P = NP, then EXP = NEXP**, for every encoding. -/
theorem EXP_eq_NEXP_of_PvsNP (h : PvsNP) {α : Type} (enc : α ↪ List Bool) :
    EXP enc = NEXP enc :=
  EXP_eq_NEXP_of_P_eq_NP (Inherited.PvsNP_iff_encBits.1 h)

/-- **If P = NP, then E = NE**, for every encoding. -/
theorem E_eq_NE_of_PvsNP (h : PvsNP) {α : Type} (enc : α ↪ List Bool) : E enc = NE enc :=
  E_eq_NE_of_P_eq_NP (Inherited.PvsNP_iff_encBits.1 h)

/-- So separating EXP from NEXP, for any one encoding, would prove P ≠ NP. -/
theorem not_PvsNP_of_EXP_ne_NEXP {α : Type} {enc : α ↪ List Bool} (h : EXP enc ≠ NEXP enc) :
    ¬ PvsNP :=
  fun hP => h (EXP_eq_NEXP_of_PvsNP hP enc)

/-- **Mahaney's theorem**: a sparse NP-hard language would make P = NP. -/
theorem PvsNP_of_sparse_NPHard {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (hard : NPHard encB S) (hS : S ∈ SPARSE encB) : PvsNP :=
  Inherited.PvsNP_iff_encBits.2 (hard.P_eq_NP_of_mem_SPARSE hS encBits)

end PNP.Consequences
