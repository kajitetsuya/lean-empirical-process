/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.WeakLaw

/-!
# Moving between fixed log-tail cutoffs

A cutoff-invariant form of the weak-law extension of van der Vaart and Wellner
(2023), Theorem 3.4.12, p. 443. Singular points stay at infinity. The threshold
for a truncated moment may have to increase when the cutoff changes.
-/

namespace EmpiricalProcess.MaximumLikelihood
open MeasureTheory Set Filter
open scoped ENNReal NNReal
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {p q : Z → ℝ≥0}

omit [MeasurableSpace Z] in
private theorem same_above {b c : ℝ} (_hb : 1 < b) (hc : 1 < c) {x : Z}
    (h : ENNReal.ofReal (Real.log (max b c)) < logTailAt c p q x) :
    logTailAt c p q x = logTailAt b p q x := by
  unfold logTailAt at *
  by_cases hs : 0 < p x ∧ q x = 0
  · simp [hs]
  rw [ite_eq_right hs] at h ⊢
  rw [ite_eq_right hs]
  split_ifs at h with hx
  · have hq : 0 < (q x : ℝ) := by
      by_contra! hn
      have hz : q x = 0 := by exact_mod_cast le_antisymm hn (q x).coe_nonneg
      exact hs ⟨by simpa [hz] using hx, hz⟩
    have hp : 0 < (p x : ℝ) := (mul_pos (by linarith : 0 < c) hq).trans hx
    have hlt : b * (q x : ℝ) < p x := by
      by_contra! hn
      exact h.not_ge (ENNReal.ofReal_le_ofReal
        (Real.log_le_log (div_pos hp hq) (((div_le_iff₀ hq).2 hn).trans (le_max_left _ _))))
    simp [hx, hlt]
  · exact (not_lt_of_ge zero_le h).elim

private theorem mass_bound {c a b : ℝ} (hc : 1 < c) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (h : c * b < a) :
    a ≤ (Real.sqrt c / (Real.sqrt c - 1)) ^ 2 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have h1 : 1 < Real.sqrt c := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hc
  have h2 : Real.sqrt c * Real.sqrt b ≤ Real.sqrt a := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ c)]
    exact Real.sqrt_le_sqrt h.le
  have h3 : Real.sqrt a ≤ Real.sqrt c / (Real.sqrt c - 1) * (Real.sqrt a - Real.sqrt b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  rw [← mul_pow]
  exact (Real.sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2)

private noncomputable def cut (L : ℝ≥0∞) (y : ℝ≥0∞) := if y ≤ L then y else 0

private theorem measurable_cut (hp : Measurable p) (hq : Measurable q) (b : ℝ) (L : ℝ≥0∞) :
    Measurable fun x => cut L (logTailAt b p q x) := by
  have ht : Measurable (logTailAt b p q) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := 0)) hp).inter
      (measurableSet_eq_fun hq (measurable_const (a := 0)))) measurable_const
      (Measurable.ite (measurableSet_lt (measurable_const.mul
        (measurable_coe_nnreal_real.comp hq)) (measurable_coe_nnreal_real.comp hp))
        (measurable_logRatio hp hq).ennreal_ofReal measurable_const)
  exact Measurable.ite (measurableSet_le ht measurable_const) ht measurable_const

/-- Truncated moment comparison for the weak-law extension of VW (2023),
Theorem 3.4.12, p. 443. Taking L = ∞ compares full extended first moments. -/
theorem logTailAt_integral_le (μ : Measure Z) (hp : Measurable p) (hq : Measurable q)
    {b c : ℝ} (hb : 1 < b) (hc : 1 < c) (L : ℝ≥0∞) :
    (∫⁻ x, (if logTailAt c p q x ≤ max L (ENNReal.ofReal (Real.log (max b c)))
      then logTailAt c p q x else 0) ∂law μ p) ≤
    (∫⁻ x, (if logTailAt b p q x ≤ L then logTailAt b p q x else 0) ∂law μ p) +
      ENNReal.ofReal (Real.log (max b c) * (Real.sqrt c / (Real.sqrt c - 1)) ^ 2) *
        hellingerFunSq μ p q := by
  let U := ENNReal.ofReal (Real.log (max b c))
  have hlog := Real.log_nonneg (hb.le.trans (le_max_left b c))
  let C := Real.log (max b c) * (Real.sqrt c / (Real.sqrt c - 1)) ^ 2
  have hm : Measurable fun x => (p x : ℝ≥0∞) * cut L (logTailAt b p q x) :=
    hp.coe_nnreal_ennreal.mul (measurable_cut hp hq b L)
  change (∫⁻ x, cut (max L U) (logTailAt c p q x) ∂law μ p) ≤
    (∫⁻ x, cut L (logTailAt b p q x) ∂law μ p) + ENNReal.ofReal C * _
  rw [lintegral_law hp (measurable_cut hp hq c _), lintegral_law hp (measurable_cut hp hq b _),
    hellingerFunSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  apply lintegral_mono
  intro x
  simp only [cut]
  by_cases hu : U < logTailAt c p q x
  · have he := same_above hb hc hu
    simp only [← he, show (logTailAt c p q x ≤ max L U) = (logTailAt c p q x ≤ L) from
      propext (by rw [le_max_iff, or_iff_left hu.not_ge])]
    exact le_add_of_nonneg_right zero_le
  · have hu' := le_of_not_gt hu
    rw [ite_eq_left (hu'.trans (le_max_right L U))]
    by_cases ht : c * (q x : ℝ) < p x
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      refine le_trans (mul_le_mul_right hu' _) ?_
      have hx := mass_bound hc (p x).coe_nonneg (q x).coe_nonneg ht
      unfold U C
      rw [← ENNReal.ofReal_mul (mul_nonneg hlog (sq_nonneg _)),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p x).coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hx hlog])
    · have hs : ¬(0 < p x ∧ q x = 0) := by
        rintro ⟨h1,h2⟩
        exact ht (by simpa [h2] using h1)
      simp [logTailAt, hs, ht]

/-- In the presence of the squared Hellinger approximation, any two fixed cutoffs
above one agree for the weak-law extension of VW (2023), Theorem 3.4.12, p. 443. -/
theorem weakLawTruncationAt_iff {q : ℕ → Z → ℝ≥0} {a : ℕ → ℝ} (hp : Measurable p)
    (hq : ∀ n, Measurable (q n)) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∃ N, ∀ n ≥ N, hellingerFunSq μ p (q n) ≤ ENNReal.ofReal (D * a n ^ 2))
    {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    WeakLawTruncationAt b μ p q a ↔ WeakLawTruncationAt c μ p q a := by
  suffices ∀ u v : ℝ, 1 < u → 1 < v → WeakLawTruncationAt u μ p q a → WeakLawTruncationAt v μ p q a from
    ⟨this b c hb hc, this c b hc hb⟩
  rintro u v hu hv ⟨L, M, hL, N, hN⟩
  let U := ENNReal.ofReal (Real.log (max u v))
  let C := Real.log (max u v) * (Real.sqrt v / (Real.sqrt v - 1)) ^ 2
  have hC : 0 ≤ C := mul_nonneg (Real.log_nonneg (hu.le.trans (le_max_left _ _))) (sq_nonneg _)
  refine ⟨fun n => max (L n) U, max M 0 + C * D, ?_, ?_⟩
  · intro ε hε
    obtain ⟨k,hk⟩ := hL ε hε
    refine ⟨k, fun n hn => le_trans (mul_le_mul_right (measure_mono ?_) _) (hk n hn)⟩
    intro x hx
    obtain ⟨h1,h2⟩ := max_lt_iff.mp (show max (L n) U < logTailAt v p (q n) x from hx)
    exact h1.trans_eq (same_above hu hv h2)
  · obtain ⟨k,hk⟩ := ha
    refine ⟨max k N, fun n hn => (logTailAt_integral_le μ hp (hq n) hu hv (L n)).trans ?_⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    rw [add_mul, mul_assoc C, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hC]
    exact add_le_add ((hN n h2).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
      (mul_le_mul_right (hk n h1) _)

end EmpiricalProcess.MaximumLikelihood
