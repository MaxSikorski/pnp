/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeModelCount
import CslibFrontier.Computability.Complexity.FineGrained.Exponents
import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis

-- ETH, SETH and SH, with the supporting declarations audited alongside them.
#print axioms Cslib.Complexity.CountingNativeEndpoint.not_ETH
#print axioms Cslib.Complexity.CountingNativeEndpoint.not_SETH
#print axioms Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT
#print axioms Cslib.Complexity.CountingNativeEndpoint.satExponent_eq_zero
#print axioms Cslib.Complexity.CountingNativeEndpoint.exists_declaredCounter
#print axioms Cslib.Complexity.CountingNativeEndpoint.exists_modelCounter
#print axioms Cslib.Complexity.ETH_iff_satExponent_pos
#print axioms Cslib.Complexity.SH
#print axioms Cslib.Complexity.SH.P_ne_NP
#print axioms Cslib.Complexity.SH.ThreeSAT_notMem_P
#print axioms Cslib.Complexity.ETH
#print axioms Cslib.Complexity.SETH
#print axioms Cslib.Complexity.KSAT_decidableInExpTime_one
#print axioms Cslib.Complexity.satExponent_le_one
#print axioms Cslib.Complexity.satExponent_eq_zero_iff_decidableInSubexpTime
#print axioms Cslib.Complexity.DecidableInSubexpTime.KSAT_of_dense_modelCount_interpolationScale
#print axioms Cslib.Complexity.SubexponentialSAT.isLittleO_interpolationScale
#print axioms Cslib.Complexity.SETH_iff_tendsto
#print axioms Cslib.Complexity.ETH_iff_exists_not_decidableInExpTime
#print axioms Cslib.Complexity.SH_iff_KSAT
#print axioms Cslib.Complexity.setOf_timeDiagonal_notMem_DTIME

-- VP vs VNP. The four local bridge lemmas are printed in AuditPins.lean.
#print axioms Cslib.Circuits.Arithmetic.VP_ssubset_VNP
#print axioms Cslib.Circuits.Arithmetic.size_gt_of_charP
#print axioms Cslib.Circuits.Arithmetic.PolynomialFamily.not_mem_VP_of_rpow_lt
#print axioms Cslib.Circuits.Arithmetic.hcFamily_mem_VNP
#print axioms Cslib.Circuits.Arithmetic.VP_subset_VNP
#print axioms Cslib.Circuits.Arithmetic.GridComplete.size_gt

-- E^NP. The separate linear-size endpoint module is unbuilt.
namespace Cslib.Complexity.AlgorithmsToLowerBounds
#print axioms Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity
#print axioms exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction
#print axioms nonempty_linearReduction
end Cslib.Complexity.AlgorithmsToLowerBounds
