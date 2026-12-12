/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Uniform

/-!
# The standing envelope assumption over all probability laws

The uniform square-integrability assumption throughout Section 2.8.2
(van der Vaart and Wellner (2023), p. 260) remains applicable to the all-law
uniform pre-Gaussian remark on p. 262. Applied to Dirac probabilities,
it bounds the original measurable nonnegative envelope pointwise.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

/-- A consequence of the standing uniform square-integrability assumption
of Section 2.8.2 (van der Vaart and Wellner (2023), p. 260) when the family
is ALL probability laws, as in the remark on p. 262: the original envelope
is globally bounded. This is derived from the given assumption, not added
as stronger uniform integrability or a separate bounded-mean premise. -/
theorem exists_bound_of_all_law_uniformlySqIntegrable
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hSI : IsUniformlySqIntegrable (fun Q : ProbabilityMeasure X => (Q : Measure X)) F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, F x ≤ M := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_lintegral_sq_le hF0
  refine ⟨Real.sqrt B, Real.sqrt_nonneg B, fun x => ?_⟩
  have hx := hB (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X)
  change ∫⁻ y, ENNReal.ofReal (F y ^ 2) ∂Measure.dirac x ≤ ENNReal.ofReal B at hx
  rw [lintegral_dirac' _ ((hFm.pow_const 2).ennreal_ofReal)] at hx
  have hs : F x ^ 2 ≤ B := (ENNReal.ofReal_le_ofReal_iff hB0).1 hx
  simpa only [Real.sqrt_sq (hF0 x)] using Real.sqrt_le_sqrt hs

end EmpiricalProcess
