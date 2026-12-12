/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachineSeries

/-!
# Coefficient-only bounded-square contraction

The squared-pair uniform law for the all-law remark of van der Vaart
and Wellner (2023), p. 262, uses bounded contraction, not an entropy
integral. Squaring is clipped and rescaled to a GLOBAL contraction before
using the finite-sign Lipschitz contraction theorem. No P-measurability
closure of a transformed class is asserted here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The coefficient-only square contraction step for the all-law remark
(van der Vaart and Wellner (2023), p. 262). On arrays bounded by2M, the
absolute Rademacher square supremum is at most8M times the original one.
The factor2 in absolute-sup Lipschitz contraction is retained. The map used
in that theorem is a globally clipped/rescaled square, not the unbounded
map u->u^2. The index class is arbitrary and no Pm closure is assumed. -/
theorem lintegral_rademacher_sq_le_of_bounded {n : ℕ} {I : Type*}
    (t : I → Fin n → ℝ) {M : ℝ} (hM : 0 < M) (hT : ∀ j i, |t j i| ≤ 2 * M) :
    (∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i ^ 2‖ₑ ∂rademacherMeasure n) ≤
      (8 * ENNReal.ofReal M) *
        ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂rademacherMeasure n := by
  let clip : ℝ → ℝ := fun u => max (-2 * M) (min (2 * M) u)
  let φ : ℝ → ℝ := fun u => clip u ^ 2 / (4 * M)
  have h4 : 0 < 4 * M := by positivity
  have hb : ∀ u, |clip u| ≤ 2 * M := by
    intro u
    change |max (-2 * M) (min (2 * M) u)| ≤ 2 * M
    refine abs_le.2 ⟨?_, max_le (by linarith) (min_le_left _ _)⟩
    nlinarith [le_max_left (-2 * M) (min (2 * M) u)]
  have hLip : LipschitzWith 1 clip :=
    (LipschitzWith.id.const_min (2 * M)).const_max (-2 * M)
  have hφ : ∀ u v, |φ u - φ v| ≤ |u - v| := by
    intro u v
    change |clip u ^ 2 / (4 * M) - clip v ^ 2 / (4 * M)| ≤ |u - v|
    rw [← sub_div, abs_div, abs_of_pos h4,
      show clip u ^ 2 - clip v ^ 2 = (clip u - clip v) * (clip u + clip v) by ring, abs_mul]
    have hd : |clip u - clip v| ≤ |u - v| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hLip.dist_le_mul u v
    have hs : |clip u + clip v| ≤ 4 * M :=
      (abs_add_le _ _).trans (by linarith [hb u, hb v])
    exact (div_le_div_of_nonneg_right (mul_le_mul hd hs (abs_nonneg _) (abs_nonneg _))
      h4.le).trans_eq (mul_div_cancel_right₀ _ h4.ne')
  have hc0 : clip 0 = 0 := by
    simp only [clip, min_eq_right (by positivity : (0 : ℝ) ≤ 2 * M),
      max_eq_right (by linarith : -2 * M ≤ 0)]
  have hφ0 : φ 0 = 0 := by simp only [φ, hc0, zero_pow two_ne_zero, zero_div]
  have hφt : ∀ j i, φ (t j i) = t j i ^ 2 / (4 * M) := by
    intro j i
    have hc : clip (t j i) = t j i := by
      dsimp only [clip]
      rw [min_eq_right (abs_le.1 (hT j i)).2]
      exact max_eq_right (by have h := (abs_le.1 (hT j i)).1; nlinarith)
    simp only [φ, hc]
  have hCon := SupportVectorMachines.sum_iSup_enorm_contraction_le t (fun _ => φ)
    (fun _ => hφ) (fun _ => hφ0)
  have hInt : (∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * φ (t j i)‖ₑ ∂rademacherMeasure n) ≤
      2 * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂rademacherMeasure n := by
    rw [lintegral_rademacherMeasure_eq_sum, lintegral_rademacherMeasure_eq_sum]
    calc _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ *
        (2 * ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ) :=
          mul_le_mul' le_rfl hCon
      _ = _ := by ring
  have hscale : ∀ e : Fin n → Bool,
      (⨆ j, ‖∑ i, boolSign (e i) * t j i ^ 2‖ₑ) = ENNReal.ofReal (4 * M) *
        ⨆ j, ‖∑ i, boolSign (e i) * φ (t j i)‖ₑ := by
    intro e
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun j => ?_
    have he : (∑ i, boolSign (e i) * t j i ^ 2) =
        (4 * M) * ∑ i, boolSign (e i) * φ (t j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hφt]
      field_simp
    rw [he, enorm_mul, Real.enorm_of_nonneg h4.le]
  calc _ = ENNReal.ofReal (4 * M) *
      ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * φ (t j i)‖ₑ ∂rademacherMeasure n := by
        rw [lintegral_congr hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (4 * M) *
      (2 * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂rademacherMeasure n) :=
        mul_le_mul' le_rfl hInt
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      ring

end EmpiricalProcess
