/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The density of an actual C1 probability CDF

For an actual probability measure on the real line, a C1 CDF determines its
canonical continuous density. Proper compact interval integrals precede
measure extensionality; normalization and global L1 integrability follow
from equality of the actual measures. No derivative positivity, derivative
bound, moment, candidate normalization or density-law equality is an input.
Continuity of the density is sufficient; no derivative of it is assumed.
The proof is the fundamental theorem of calculus and uniqueness from Ioc
interval masses.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integral_deriv_cdf_interval (h : ContDiff ℝ 1 (cdf μ)) (a b : ℝ) :
    (∫ x in a..b, deriv (cdf μ) x) = cdf μ b - cdf μ a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact ((h.differentiable (by norm_num)) x).hasDerivAt
  · exact h.continuous_deriv_one.intervalIntegrable a b

private theorem measure_Ioc_eq_lintegral_deriv_cdf (h : ContDiff ℝ 1 (cdf μ))
    {a b : ℝ} (hab : a < b) :
    μ (Ioc a b) = ∫⁻ x in Ioc a b, ENNReal.ofReal (deriv (cdf μ) x) := by
  have hi : IntegrableOn (deriv (cdf μ)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (h.continuous_deriv_one.intervalIntegrable a b)
  have hn : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 ≤ deriv (cdf μ) x :=
    ae_of_all _ fun _ ↦ (monotone_cdf μ).deriv_nonneg
  have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioc a b)) (measure_cdf μ)
  rw [StieltjesFunction.measure_Ioc] at hm
  calc
    μ (Ioc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := hm.symm
    _ = ENNReal.ofReal (∫ x in a..b, deriv (cdf μ) x) := by
      rw [integral_deriv_cdf_interval h a b]
    _ = ∫⁻ x in Ioc a b, ENNReal.ofReal (deriv (cdf μ) x) := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact ofReal_integral_eq_lintegral_ofReal hi hn

/-- An actual probability measure whose CDF is C1 equals Lebesgue measure
with its canonical CDF-derivative density. Compact proper FTC and interval
masses prove equality with the GIVEN probability measure on the left.
No density representation or normalization is assumed. -/
theorem measure_eq_withDensity_deriv_cdf (h : ContDiff ℝ 1 (cdf μ)) :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (deriv (cdf μ) x)) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [withDensity_apply _ measurableSet_Ioc]
  exact measure_Ioc_eq_lintegral_deriv_cdf h hab

/-- Normalization of the canonical density is DERIVED from actual law
equality; it is not a hypothesis of the C1-to-density theorem. -/
theorem lintegral_ofReal_deriv_cdf (h : ContDiff ℝ 1 (cdf μ)) :
    (∫⁻ x, ENNReal.ofReal (deriv (cdf μ) x) ∂volume) = 1 := by
  have hm := congrArg (fun ν : Measure ℝ ↦ ν univ) (measure_eq_withDensity_deriv_cdf h)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at hm
  exact hm.symm

/-- The continuous canonical density is globally proper L1, without an
index moment or a global derivative bound. -/
theorem integrable_deriv_cdf (h : ContDiff ℝ 1 (cdf μ)) : Integrable (deriv (cdf μ)) := by
  refine ⟨h.continuous_deriv_one.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (monotone_cdf μ).deriv_nonneg)]
  rw [lintegral_ofReal_deriv_cdf h]
  exact ENNReal.one_lt_top

/-- The proper REAL integral of the canonical density equals one. -/
theorem integral_deriv_cdf (h : ContDiff ℝ 1 (cdf μ)) :
    (∫ x, deriv (cdf μ) x ∂volume) = 1 := by
  have hn : 0 ≤ ∫ x, deriv (cdf μ) x ∂volume :=
    integral_nonneg fun _ ↦ (monotone_cdf μ).deriv_nonneg
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_deriv_cdf h)
    (ae_of_all _ fun _ ↦ (monotone_cdf μ).deriv_nonneg)
  rw [lintegral_ofReal_deriv_cdf h] at he
  simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using congrArg ENNReal.toReal he

/-- The candidate withDensity measure is a probability as a CONSEQUENCE
of the actual C1 CDF law identity, not a normalization premise. -/
theorem isProbabilityMeasure_withDensity_deriv_cdf (h : ContDiff ℝ 1 (cdf μ)) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (deriv (cdf μ) x))) := by
  rw [← measure_eq_withDensity_deriv_cdf h]
  infer_instance

end EmpiricalProcess
