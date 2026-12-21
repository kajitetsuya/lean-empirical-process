/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Transport
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerBounds

/-!
# Bernstein bounds for mixture log likelihoods

For the true-density-centered form of van der Vaart and Wellner (2023), Lemma 3.4.10,
pp. 441–442, the unhalved squared Hellinger distance controls the squared Bernstein
functional with coefficient two. The comparison applies to arbitrary nonnegative endpoints.
The center is the true density. The Hellinger width uses the original endpoints,
without adding the center to either one. The proof combines the logarithm lower bound
with the square (a − √u √l)².
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory
open scoped ENNReal NNReal

private theorem logRatioBound {a u l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hlu : l ≤ u) :
    a * bernsteinKernel 1 (Real.log ((a + u) / (2 * a)) - Real.log ((a + l) / (2 * a))) ≤
      2 * (Real.sqrt u - Real.sqrt l) ^ 2 := by
  have hu := hl.trans hlu
  have hA : 0 < a + u := by positivity
  have hB : 0 < a + l := by positivity
  have hratio : 0 < (a + u) / (a + l) := div_pos hA hB
  have hlog := Real.one_sub_inv_le_log_of_pos hratio
  have hpos : 0 ≤ Real.log ((a + u) / (a + l)) :=
    Real.log_nonneg ((one_le_div hB).2 (by linarith))
  rw [← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ (by positivity)]
  unfold bernsteinKernel
  rw [one_mul, abs_of_nonneg hpos, Real.exp_log hratio]
  have hsq : a * (Real.sqrt u + Real.sqrt l) ^ 2 ≤ (a + u) * (a + l) := by
    have hid : (a + u) * (a + l) - a * (Real.sqrt u + Real.sqrt l) ^ 2 =
        (a - Real.sqrt u * Real.sqrt l) ^ 2 := by
      conv_lhs =>
        lhs
        rw [← Real.sq_sqrt hu, ← Real.sq_sqrt hl]
      ring
    exact sub_nonneg.mp (hid.symm ▸ sq_nonneg _)
  calc
    _ ≤ a * (2 * ((a + u) / (a + l) - 1 - (1 - ((a + u) / (a + l))⁻¹))) := by
      gcongr
    _ = 2 * (Real.sqrt u - Real.sqrt l) ^ 2 *
        (a * (Real.sqrt u + Real.sqrt l) ^ 2 / ((a + u) * (a + l))) := by
      rw [inv_div]
      have hdiff : (Real.sqrt u - Real.sqrt l) ^ 2 * (Real.sqrt u + Real.sqrt l) ^ 2 =
          (u - l) ^ 2 := by
        rw [← mul_pow, mul_comm, ← sq_sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hl]
      field_simp
      linear_combination -hdiff
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hsq)

/-- Both orders, with the same log normalization as the likelihood criterion.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem mul_bernsteinKernel_log_ratio_le {a u l : ℝ}
    (ha : 0 < a) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    a * bernsteinKernel 1 (Real.log ((a + u) / (2 * a)) - Real.log ((a + l) / (2 * a))) ≤
      2 * (Real.sqrt l - Real.sqrt u) ^ 2 := by
  rcases le_total l u with hlu | hul
  · rw [show (Real.sqrt l - Real.sqrt u) ^ 2 = (Real.sqrt u - Real.sqrt l) ^ 2 by ring]
    exact logRatioBound ha hl hlu
  · rw [← bernsteinKernel_one_neg, neg_sub]
    exact logRatioBound ha hu hul

/-- Even arbitrary nonnegative bracket endpoints are allowed.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem bernsteinFunSq_mixLog_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p₀ : X → ℝ≥0} (hp₀ : Measurable p₀) (l u : X → ℝ≥0) :
    bernsteinFunSq (law μ p₀) (mixLog p₀ u - mixLog p₀ l) ≤ 2 * hellingerFunSq μ l u := by
  unfold bernsteinFunSq hellingerFunSq
  refine (lintegral_law_le μ hp₀ _).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x ↦ ?_
  rcases eq_zero_or_pos (p₀ x) with hx | hx
  · simp [hx]
  rw [Pi.sub_apply, mixLog_of_pos hx, mixLog_of_pos hx, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (p₀ x).coe_nonneg, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (mul_bernsteinKernel_log_ratio_le (by exact_mod_cast hx)
    (l x).coe_nonneg (u x).coe_nonneg)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p₀ : X → ℝ≥0}

/-- The induced width factor is √2.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem bernsteinFun_mixLog_sub_le (hp₀ : Measurable p₀) (l u : X → ℝ≥0) :
    bernsteinFun (law μ p₀) (mixLog p₀ u - mixLog p₀ l) ≤
      ENNReal.ofReal (Real.sqrt 2) * hdist μ l u := by
  unfold bernsteinFun hdist
  calc
    _ ≤ (2 * hellingerFunSq μ l u) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (bernsteinFunSq_mixLog_sub_le hp₀ l u) (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ENNReal.ofReal_ofNat]

/-- Taking the baseline as one endpoint gives the single-criterion bound.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem bernsteinFunSq_mixLog_le (hp₀ : Measurable p₀) (p : X → ℝ≥0) :
    bernsteinFunSq (law μ p₀) (mixLog p₀ p) ≤ 2 * hellingerFunSq μ p₀ p := by
  have he : mixLog p₀ p₀ = 0 := by
    funext x
    rcases eq_zero_or_pos (p₀ x) with hx | hx
    · exact mixLog_of_eq_zero hx
    rw [mixLog_of_pos hx, ← two_mul, div_self (by positivity), Real.log_one]
    rfl
  simpa only [he, sub_zero] using bernsteinFunSq_mixLog_sub_le hp₀ p₀ p

/-- Single-criterion bound at the true density (VW 2023, Lemma 3.4.10, pp. 441–442).
The candidate need not be measurable or normalized. -/
theorem bernsteinFun_mixLog_le (hp₀ : Measurable p₀) (p : X → ℝ≥0) :
    bernsteinFun (law μ p₀) (mixLog p₀ p) ≤ ENNReal.ofReal (Real.sqrt 2) * hdist μ p₀ p := by
  unfold bernsteinFun hdist
  refine (ENNReal.rpow_le_rpow (bernsteinFunSq_mixLog_le hp₀ p)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ENNReal.ofReal_ofNat]

/-- Rescaling for a fixed Hellinger class (VW 2023, p. 441). -/
theorem hBracketingIntegral_mul_le (μ : Measure X) (F : Set (X → ℝ≥0)) {c : ℝ} (hc : 1 ≤ c)
    (t : ℝ) : hBracketingIntegral μ (c * t) F ≤ ENNReal.ofReal c * hBracketingIntegral μ t F :=
  bracketingIntegral_mul_le F hc t

/-- A strict Hellinger bracket maps to a strict Bernstein bracket at radius √2 ε.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem bracketingNumber_mixLogClass_le (hp₀ : IsProbDensity μ p₀)
    (F : Set (X → ℝ≥0)) (ε : ℝ) :
    bracketingNumber (BernsteinAdmissible (law μ p₀)) (bernsteinBracketSize (law μ p₀))
        (ENNReal.ofReal (Real.sqrt 2 * ε)) (mixLogClass p₀ F) ≤
      hBracketingNumber μ (ENNReal.ofReal ε) F := by
  unfold hBracketingNumber
  refine bracketingNumber_le_of_map (fun l u => (mixLog p₀ l, mixLog p₀ u)) ?_ ?_
  · rintro l u ⟨hlm, hum, hli, hui⟩ hlu hw
    refine ⟨⟨measurable_mixLog hp₀.measurable hlm, measurable_mixLog hp₀.measurable hum,
      bernsteinFun_mixLog_lt_top hp₀ hli, bernsteinFun_mixLog_lt_top hp₀ hui⟩,
      mixLog_mono p₀ hlu, ?_⟩
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact (bernsteinFun_mixLog_sub_le hp₀.measurable l u).trans_lt
      (ENNReal.mul_lt_mul_right (by positivity) ENNReal.ofReal_ne_top hw)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, fun _ _ _ hl hu => ⟨mixLog_mono p₀ hl, mixLog_mono p₀ hu⟩⟩

/-- Transfer the full bracketing integral at the improved scale.
True-centered form of VW (2023), Lemma 3.4.10, pp. 441–442. -/
theorem bBracketingIntegral_mixLogClass_le (hp₀ : IsProbDensity μ p₀)
    (F : Set (X → ℝ≥0)) (r : ℝ) :
    bBracketingIntegral (law μ p₀) (Real.sqrt 2 * r) (mixLogClass p₀ F) ≤
      ENNReal.ofReal (Real.sqrt 2) * hBracketingIntegral μ r F := by
  exact bracketingIntegral_le_of_bracketingNumber_le
    (adm := BernsteinAdmissible (law μ p₀)) (size := bernsteinBracketSize (law μ p₀))
    (adm₂ := HellingerAdmissible μ) (size₂ := hdist μ) (F₁ := mixLogClass p₀ F) (F₂ := F)
    (κ := Real.sqrt 2) (by positivity)
    (fun ε _ ↦ bracketingNumber_mixLogClass_le hp₀ F ε) r

end EmpiricalProcess.MaximumLikelihood
