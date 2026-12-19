/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.WeakLaw
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Sieve likelihood rates from one KL approximation

An extension of van der Vaart and Wellner (2023), Theorem 3.4.12, p. 443.
The scalar comparison and change of density adapt Kaji's Hellinger library
(Scalar and MLE.DensityBridge). We use Mathlib's extended KL divergence,
including its singular branch, and the unhalved Hellinger square of p. 441.
-/

namespace EmpiricalProcess.MaximumLikelihood
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {p q : 𝒳 → ℝ≥0}

private theorem sqrt_kl {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ klFun x := by
  suffices ∀ y : ℝ, 0 ≤ y → (y - 1) ^ 2 ≤ klFun (y ^ 2) by
    simpa only [Real.sq_sqrt hx] using this _ (Real.sqrt_nonneg x)
  intro y hy
  have h := mul_nonneg (show (0 : ℝ) ≤ 2 * y by positivity) (klFun_nonneg hy)
  simp only [klFun, Real.log_pow, Nat.cast_ofNat] at *
  nlinarith

private theorem weighted_kl {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ b * klFun (a / b) := by
  have h := mul_le_mul_of_nonneg_left (sqrt_kl (div_nonneg ha hb.le)) hb.le
  refine le_trans (le_of_eq ?_) h
  rw [Real.sqrt_div ha]
  have h0 := Real.sqrt_pos.mpr hb
  conv_rhs => lhs; rw [← Real.sq_sqrt hb.le]
  field_simp

/-- Joint comparison for the two approximation terms in the first-moment
variant of VW (2023), Theorem 3.4.12, p. 443. The reference measure is arbitrary. -/
theorem likelihood_terms_le_klDiv (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) :
    hellingerFunSq μ p q ≤ klDiv (law μ p) (law μ q) ∧
    firstLogTail μ p q ≤ 5 * klDiv (law μ p) (law μ q) := by
  have : IsProbabilityMeasure (law μ p) := isProbabilityMeasure_law hp
  have : IsProbabilityMeasure (law μ q) := isProbabilityMeasure_law hq
  by_cases hac : law μ p ≪ law μ q
  · have ha : ∀ᵐ x ∂μ, q x = 0 → p x = 0 := by
      have hh : ∀ᵐ x ∂law μ p, 0 < q x := hac.ae_le (ae_law_pos hq.measurable)
      rw [law, ae_withDensity_iff hp.measurable.coe_nnreal_ennreal] at hh
      filter_upwards [hh] with x hx he
      by_contra hn
      exact (hx (by exact_mod_cast hn)).ne' he
    have hr : (law μ p).rnDeriv (law μ q) =ᵐ[law μ q]
        fun x => ((p x / q x : ℝ≥0) : ℝ≥0∞) := by
      have hm : Measurable fun x => ((p x / q x : ℝ≥0) : ℝ≥0∞) :=
        (hp.measurable.div hq.measurable).coe_nnreal_ennreal
      have he : law μ p = (law μ q).withDensity fun x => ((p x / q x : ℝ≥0) : ℝ≥0∞) := by
        unfold law
        rw [← withDensity_mul μ hq.measurable.coe_nnreal_ennreal hm]
        apply withDensity_congr_ae
        filter_upwards [ha] with x hx
        rw [Pi.mul_apply, ← ENNReal.coe_mul, mul_comm]
        rcases eq_or_ne (q x) 0 with h|h
        · simp [h, hx h]
        · rw [div_mul_cancel₀ _ h]
      conv_lhs => rw [he]
      exact Measure.rnDeriv_withDensity _ hm
    have he : klDiv (law μ p) (law μ q) =
        ∫⁻ x, ENNReal.ofReal ((q x : ℝ) * klFun ((p x : ℝ) / q x)) ∂μ := by
      rw [klDiv_eq_lintegral_klFun_of_ac hac]
      let f x := ENNReal.ofReal (klFun ((p x : ℝ) / q x))
      have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_klFun.comp
        ((measurable_coe_nnreal_real.comp hp.measurable).div
          (measurable_coe_nnreal_real.comp hq.measurable)))
      refine (lintegral_congr_ae (g := f) ?_).trans ?_
      · filter_upwards [hr] with x hx
        simp [hx, f]
      · rw [lintegral_law hq.measurable hf]
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul (q x).coe_nonneg]
        simp [f]
    rw [he]
    constructor
    · apply lintegral_mono_ae
      filter_upwards [ha] with x hx
      rcases eq_or_ne (q x) 0 with h|h
      · simp [h, hx h]
      · exact ENNReal.ofReal_le_ofReal (weighted_kl (p x).coe_nonneg (by positivity))
    · rw [← lintegral_const_mul' _ _ (by norm_num : (5 : ℝ≥0∞) ≠ ⊤)]
      apply lintegral_mono_ae
      filter_upwards [ha] with x hx
      split_ifs with h4
      · have hb : 0 < (q x : ℝ) := by
          by_contra! hn
          have hq0 : q x = 0 := by exact_mod_cast le_antisymm hn (q x).coe_nonneg
          simp [hq0, hx hq0] at h4
        rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have hH := weighted_kl (p x).coe_nonneg hb
        have hp' := Real.sq_sqrt (p x).coe_nonneg
        have hq' := Real.sq_sqrt hb.le
        have hlt : 2 * Real.sqrt (q x) < Real.sqrt (p x) := by
          nlinarith [Real.sqrt_nonneg (p x : ℝ), Real.sqrt_nonneg (q x : ℝ)]
        have hmass : (p x : ℝ) ≤ 4 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (p x : ℝ), Real.sqrt_nonneg (q x : ℝ)]
        have hiden : (q x : ℝ) * klFun ((p x : ℝ) / q x) =
            (p x : ℝ) * logRatio p q x + q x - p x := by
          unfold klFun logRatio
          field_simp
        linarith
      · simp
  · rw [klDiv_of_not_ac hac, ENNReal.mul_top (by norm_num)]
    exact ⟨le_top, le_top⟩

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}
  {p₀ : 𝒳 → ℝ≥0} {S : ℕ → Set (𝒳 → ℝ≥0)} {phat : ℕ → Ω → 𝒳 → ℝ≥0} {a : ℕ → ℝ}

/-- KL-only approximation version of VW (2023), Theorem 3.4.12, p. 443.
No uniform likelihood ratio bound or second log moment is required. -/
theorem outerBigO_hdist_of_klDiv (hM : IIDDensityModel μ Pr X p₀)
    (hS : ∀ n, ∀ p ∈ S n, IsProbDensity μ p) (hphat : ∀ n ω, phat n ω ∈ S n)
    (ha : ∃ N, ∀ n ≥ N, 0 < a n) {pn : ℕ → 𝒳 → ℝ≥0} (hpn : ∀ n, IsProbDensity μ (pn n))
    {c C : ℝ} (hC : 0 ≤ C) (hsqrt : ∃ N : ℕ, ∀ n ≥ N, (Real.sqrt n)⁻¹ ≤ c * a n)
    (hkl : ∃ N, ∀ n ≥ N, klDiv (law μ p₀) (law μ (pn n)) ≤ ENNReal.ofReal (C * a n ^ 2))
    (hdef : OuterBigO Pr (fun n ω ↦ logLikDeficit (fun i : Fin n ↦ X i ω) (pn n) (phat n ω))
      fun n ↦ a n ^ 2)
    (hD : AnnularTailCondition μ p₀ S a) :
    OuterBigO Pr (fun n ω ↦ hdist μ p₀ (phat n ω)) a := by
  obtain ⟨N, hN⟩ := hkl
  have hh n := likelihood_terms_le_klDiv hM.density (hpn n)
  refine outerBigO_hdist_of_firstLogTail hM hS hphat ha hpn (Real.sqrt_nonneg C)
    hsqrt ?_ (M := 5 * C) ?_ ?_ hdef hD
  · obtain ⟨L, hL⟩ := ha
    refine ⟨max L N, fun n hn => ?_⟩
    obtain ⟨hl, hk⟩ := max_le_iff.mp hn
    refine (ENNReal.rpow_le_rpow ((hh n).1.trans (hN n hk))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hC, Real.sqrt_sq (hL n hl).le]
  · refine ⟨N, fun n hn => (hh n).2.trans ?_⟩
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (hN n hn) _
  · refine ⟨N, fun n hn => ?_⟩
    have hac : law μ p₀ ≪ law μ (pn n) := by
      by_contra h
      exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN n hn)) (klDiv_of_not_ac h)
    apply hac
    rw [measure_eq_zero_iff_ae_notMem]
    exact (ae_law_pos (hpn n).measurable).mono fun x hx => hx.ne'

end EmpiricalProcess.MaximumLikelihood
