/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import Mathlib.Probability.Moments.Variance

/-!
# Full pooled covariance domination for paired samples

The comparison used in the all-law uniform pre-Gaussian remark
(van der Vaart and Wellner (2023), p. 262) holds for EVERY measurable
linear combination, not merely for individual coordinate variances.
This is the deterministic covariance input of the signed Gaussian comparison.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The empirical law of two pooled equal-size samples for the paired
comparison in the all-law remark (van der Vaart and Wellner (2023), p. 262).
It is a probability measure for positive sample size; at zero it is zero. -/
noncomputable def pooledEmpiricalMeasure (x y : Fin n → X) : Measure X :=
  empiricalMeasure (Fin.append x y)

/-- The pooled law used in the all-law pre-Gaussian remark (p. 262) is
a probability law when each original sample is nonempty. -/
instance isProbabilityMeasure_pooledEmpiricalMeasure [NeZero n] (x y : Fin n → X) :
    IsProbabilityMeasure (pooledEmpiricalMeasure x y) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact isProbabilityMeasure_empiricalMeasure (Fin.append x y) (by omega)

private theorem integral_pooledEmpiricalMeasure (x y : Fin n → X)
    {v : X → ℝ} (hv : Measurable v) :
    (∫ z, v z ∂pooledEmpiricalMeasure x y) =
      ((n : ℝ) + n)⁻¹ * ((∑ i, v (x i)) + ∑ i, v (y i)) := by
  simpa only [pooledEmpiricalMeasure, Nat.cast_add, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right] using integral_empiricalMeasure (Fin.append x y) hv

/-- FULL covariance domination for paired Gaussian sums in the all-law
remark (van der Vaart and Wellner (2023), p. 262): for EVERY measurable v,
the paired normalized squared coefficient norm is at most four times its
pooled population variance. Thus v may be any signed linear combination
of indexed differences, supplying all Gaussian increment comparisons.
This is stronger than checking only individual marginal variances.
All pooled moments are proper because the empirical law has finite support. -/
theorem paired_empirical_sq_le_four_variance [NeZero n] (x y : Fin n → X)
    {v : X → ℝ} (hv : Measurable v) :
    (n : ℝ)⁻¹ * ∑ i, (v (x i) - v (y i)) ^ 2 ≤
      4 * Var[v; pooledEmpiricalMeasure x y] := by
  have _hv2 : MemLp v 2 (pooledEmpiricalMeasure x y) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    lt_top_iff_ne_top.2 ((isFinitelyDiscrete_empiricalMeasure (Fin.append x y)).eLpNorm_ne_top
      hv two_ne_zero ENNReal.ofNat_ne_top)
  let m := ∫ z, v z ∂pooledEmpiricalMeasure x y
  have he : Var[v; pooledEmpiricalMeasure x y] = ((n : ℝ) + n)⁻¹ *
      ((∑ i, (v (x i) - m) ^ 2) + ∑ i, (v (y i) - m) ^ 2) := by
    rw [variance_eq_integral hv.aemeasurable]
    exact integral_pooledEmpiricalMeasure x y ((hv.sub_const m).pow_const 2)
  have hp : ∀ i, (v (x i) - v (y i)) ^ 2 ≤
      2 * ((v (x i) - m) ^ 2 + (v (y i) - m) ^ 2) := by
    intro i
    nlinarith [sq_nonneg (v (x i) + v (y i) - 2 * m)]
  calc (n : ℝ)⁻¹ * ∑ i, (v (x i) - v (y i)) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i, 2 * ((v (x i) - m) ^ 2 + (v (y i) - m) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hp i)
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = 4 * (((n : ℝ) + n)⁻¹ *
        ((∑ i, (v (x i) - m) ^ 2) + ∑ i, (v (y i) - m) ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        show (n : ℝ) + n = 2 * n by ring, mul_inv]
      norm_num
      ring
    _ = _ := by rw [he]

end EmpiricalProcess
