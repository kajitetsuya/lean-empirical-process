/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBiweightCDF

/-!
# Exact population biweight integral on the linear signed-density band

The local maximum-score model has signed density (2x-1) on [0,1].
Within a fixed neighborhood of its band center, the actual biweight
integral is exactly -2 before the feature mass 1/2 is applied. Thus its
raw signed diagonal mean is -1 and the kernel Hessian's leading minus
produces +1. This specializes Cattaneo, Jansson and Nagasawa (2020),
p. 2212 and supplemental Lemma MS, pp. 15–18; no nonzero leading bias or
AMSE optimality is asserted.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

private theorem biweight_affine_zero_off_unit {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) (x : ℝ)
    (hx : x ∉ Icc (0 : ℝ) 1) : biweightDeriv ((x + a) / h) = 0 := by
  refine biweightDeriv_eq_zero ?_
  intro hu
  have hlo := (le_div_iff₀ hh).1 hu.1
  have hhi := (div_le_iff₀ hh).1 hu.2
  have hab := abs_le.1 ha
  apply hx
  constructor <;> linarith [hab.1, hab.2]

private theorem integrable_biweight_affine_linear {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) :
    Integrable (fun x => biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1)) := by
  have hc : Continuous (fun x : ℝ =>
      biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1)) := by
    have hk : Continuous (fun x : ℝ => biweightDeriv ((x + a) / h)) :=
      continuous_biweightDeriv.comp ((continuous_id.add_const a).div_const h)
    exact (hk.div_const _).mul (by fun_prop)
  have hs : HasCompactSupport (fun x : ℝ =>
      biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1)) :=
    HasCompactSupport.intro isCompact_Icc fun x hx => by
      rw [biweight_affine_zero_off_unit hh hh1 ha x hx, zero_div, zero_mul]
  exact hc.integrable_of_hasCompactSupport hs

private theorem integral_biweight_affine_linear {h a : ℝ} (hh : 0 < h) :
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1)) = -2 := by
  rw [integral_eq_mul_integral_affine
    (fun x => biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1)) hh (-a)]
  have he : (fun s : ℝ => biweightDeriv ((-a + h * s + a) / h) / h ^ 2 *
      (2 * (-a + h * s) - 1)) = fun s =>
      (2 / h) * (s * biweightDeriv s) - ((2 * a + 1) / h ^ 2) * biweightDeriv s := by
    funext s
    have hs : (-a + h * s + a) / h = s := by field_simp; ring
    rw [hs]
    field_simp; ring
  rw [he, integral_sub (integrable_mul_biweightDeriv.const_mul _)
    (integrable_biweightDeriv.const_mul _), integral_const_mul, integral_const_mul,
    integral_mul_biweightDeriv, integral_biweightDeriv]
  field_simp; ring

/-- Proper integrability and the exact conditional signed biweight
integral in the finite-feature IndexRegular model, specializing the bias
step of Cattaneo, Jansson and Nagasawa (2020), p. 2212 and supplement
pp. 17–18. The value -2 precedes feature mass 1/2; the raw signed diagonal
mean is -1, so the empirical Hessian's leading minus yields +I. The fixed
band identity permits nonvanishing small bandwidths and is not a generic
Condition MS or Condition K (iii) implication. -/
theorem integral_biweightDeriv_msVecSignedDensity
    (v : EuclideanSpace ℝ (Fin 2)) {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) :
    Integrable (fun x => biweightDeriv ((x + a) / h) / h ^ 2 * msVecSignedDensity v x) ∧
      (∫ x, biweightDeriv ((x + a) / h) / h ^ 2 * msVecSignedDensity v x) = -2 := by
  have hi := integrable_biweight_affine_linear hh hh1 ha
  have he : (fun x => biweightDeriv ((x + a) / h) / h ^ 2 * msVecSignedDensity v x) =
      fun x => biweightDeriv ((x + a) / h) / h ^ 2 * (2 * x - 1) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [msVecSignedDensity, indicator_of_mem hx]
    · simp only [msVecSignedDensity, indicator_of_notMem hx,
        biweight_affine_zero_off_unit hh hh1 ha x hx, zero_div, zero_mul]
  rw [he]
  exact ⟨hi, integral_biweight_affine_linear hh⟩

end EmpiricalProcess.CubeRoot
