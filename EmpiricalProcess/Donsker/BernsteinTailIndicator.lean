/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lemma 2.11.17: restricted first moments under a Bernstein-type tail

van der Vaart and Wellner (2023), §2.11.2, Lemma 2.11.17 (p. 306), the lemma that controls the
finite suprema over the links at a fixed level in the majorizing-measure chaining behind
Theorems 2.11.9 and 2.11.11: if `P(|X| > x) ≤ 2 exp(−½ x²/(b + a x))` for every `x > 0`, then
`E|X| 1_A ≤ K (a log(1/μ) + √b √(log(1/μ))) (μ + P(A))` for every measurable `A` (here any `A`) and
`0 < μ < e⁻¹`, with a universal constant `K`.

## Main declarations

* `exp_neg_half_sq_div_le`: the split of the Bernstein tail,
  `exp(−½ x²/(b + a x)) ≤ exp(−x²/(4b)) + exp(−x/(4a))` (first lines of the book's proof).
* `lintegral_restrict_enorm_le_of_bernsteinTail`: **Lemma 2.11.17** with `K = 8`;
  non-vacuity in `lintegral_restrict_enorm_le_of_abs_le_one`.

## Proof and deviations

The book passes through the Orlicz norms `‖X 1{|X| ≤ b/a}‖_{ψ₂} ≲ √b`,
`‖X 1{|X| > b/a}‖_{ψ₁} ≲ a` (Lemma 2.2.1) and Jensen's inequality. Here the bound is proved
directly from the layer-cake formula `E|X| 1_A = ∫₀^∞ P(|X| 1_A > x) dx`: below
`x₀ = 4aL + 2√(bL)`, `L = log(1/μ) ≥ 1`, the integrand is at most `P(A)`; above `x₀` it is at
most `2 exp(−x x₀/(4b)) + 2 exp(−x/(4a))`, whose integral is at most `8 (aL + √b √L) μ`. This
gives the explicit constant `K = 8`. The scales are taken positive (`a, b > 0`). The book also
allows `a = 0` (and `b = 0`); that case follows from this one since the tail bound is
monotone in `a` and the right side is continuous as `a ↓ 0` (not formalized). `P` is any
measure (no finiteness is used) and `X` is a.e.-measurable.
-/

namespace EmpiricalProcess

open MeasureTheory Set Real
open scoped ENNReal

/-- **The split of the Bernstein tail** (proof of Lemma 2.11.17, p. 306): for `a, b > 0` and
`x > 0`, `exp(−½ x²/(b + a x)) ≤ exp(−x²/(4b)) + exp(−x/(4a))`. -/
theorem exp_neg_half_sq_div_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    exp (-(1 / 2) * (x ^ 2 / (b + a * x))) ≤ exp (-(x ^ 2 / (4 * b))) + exp (-(x / (4 * a))) := by
  have hd : 0 < b + a * x := by positivity
  rcases le_or_gt (a * x) b with h | h
  · refine le_trans (exp_le_exp.2 ?_) (le_add_of_nonneg_right (exp_pos _).le)
    have h1 : x ^ 2 / (4 * b) ≤ (1 / 2) * (x ^ 2 / (b + a * x)) := by
      rw [div_le_iff₀ (by positivity)]
      rw [show (1 / 2) * (x ^ 2 / (b + a * x)) * (4 * b) = x ^ 2 * (2 * b / (b + a * x)) by
        field_simp; ring]
      have : 1 ≤ 2 * b / (b + a * x) := by rw [le_div_iff₀ hd]; linarith
      nlinarith [sq_nonneg x]
    linarith
  · refine le_trans (exp_le_exp.2 ?_) (le_add_of_nonneg_left (exp_pos _).le)
    have h1 : x / (4 * a) ≤ (1 / 2) * (x ^ 2 / (b + a * x)) := by
      rw [div_le_iff₀ (by positivity)]
      rw [show (1 / 2) * (x ^ 2 / (b + a * x)) * (4 * a) = x * (2 * a * x / (b + a * x)) by
        field_simp; ring]
      have : 1 ≤ 2 * a * x / (b + a * x) := by rw [le_div_iff₀ hd]; linarith
      nlinarith
    linarith

/-- `∫_{(c, ∞)} e^{−λx} dx = e^{−λc}/λ` in `[0, ∞]`. -/
theorem lintegral_Ioi_ofReal_exp_neg_mul {l : ℝ} (hl : 0 < l) (c : ℝ) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (exp (-l * x)) = ENNReal.ofReal (exp (-l * c) / l) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) c)
    (ae_of_all _ fun x => (exp_pos _).le), integral_exp_mul_Ioi (by linarith) c]
  congr 1
  rw [neg_div_neg_eq]

/-- **Lemma 2.11.17** (van der Vaart and Wellner (2023), p. 306), with the universal constant
`K = 8`. Let `X` be a random variable with `P(|X| > x) ≤ 2 exp(−½ x²/(b + a x))` for every
`x > 0`, where `a, b > 0`. Then for every set `A` and `0 < μ < e⁻¹`,
`E|X| 1_A ≤ 8 (a log(1/μ) + √b √(log(1/μ))) (μ + P(A))`.

**Deviations**: positive scales `a, b` (the book allows `a = 0`, `b = 0`, which follow by
monotonicity in `a` and a limit `a ↓ 0`; not formalized); an explicit constant; `P` any measure, `X`
a.e.-measurable; `A` need not be measurable (the book: measurable `A`). The proof is the
layer-cake formula instead of the book's Orlicz-norm route (see the module docstring). -/
theorem lintegral_restrict_enorm_le_of_bernsteinTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ x : ℝ, 0 < x →
      P {ω | x < |X ω|} ≤ ENNReal.ofReal (2 * exp (-(1 / 2) * (x ^ 2 / (b + a * x)))))
    (A : Set Ω) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < exp (-1)) :
    ∫⁻ ω in A, ‖X ω‖ₑ ∂P ≤
      ENNReal.ofReal (8 * (a * log (1 / μ) + √b * √(log (1 / μ)))) *
        (ENNReal.ofReal μ + P A) := by
  set L := log (1 / μ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, one_div, log_inv, le_neg]
    have := (log_lt_log hμ0 hμ)
    rw [log_exp] at this
    linarith
  have hL0 : 0 < L := by linarith
  have hμL : exp (-L) = μ := by rw [hLdef, one_div, log_inv, neg_neg, exp_log hμ0]
  set s := √b * √L with hsdef
  have hs : 0 < s := by positivity
  have hsL : √b ≤ s := le_mul_of_one_le_right (sqrt_nonneg _) (by
    rw [← sqrt_one]; exact sqrt_le_sqrt hL1)
  set x₀ := 4 * a * L + 2 * s with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  -- the layer-cake formula
  have hlc : ∫⁻ ω in A, ‖X ω‖ₑ ∂P = ∫⁻ t in Ioi 0, (P.restrict A) {ω | t < |X ω|} := by
    rw [← lintegral_eq_lintegral_meas_lt (P.restrict A) (ae_of_all _ fun ω => abs_nonneg _)
      (continuous_abs.measurable.comp_aemeasurable hX.restrict)]
    exact lintegral_congr fun ω => Real.eNorm_eq_ofReal_abs _
  -- the tail bound above `x₀`
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * exp (-(x₀ / (4 * b)) * t)) +
    ENNReal.ofReal (2 * exp (-(1 / (4 * a)) * t)) with hgdef
  have htail' : ∀ t ∈ Ioi x₀, (P.restrict A) {ω | t < |X ω|} ≤ g t := by
    intro t ht
    have ht0 : 0 < t := hx₀.trans ht
    refine (Measure.restrict_le_self _).trans ((htail t ht0).trans ?_)
    show _ ≤ ENNReal.ofReal (2 * exp (-(x₀ / (4 * b)) * t)) +
      ENNReal.ofReal (2 * exp (-(1 / (4 * a)) * t))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := exp_neg_half_sq_div_le ha hb ht0
    have h2 : exp (-(t ^ 2 / (4 * b))) ≤ exp (-(x₀ / (4 * b)) * t) := by
      refine exp_le_exp.2 ?_
      have : x₀ * t ≤ t ^ 2 := by nlinarith [mem_Ioi.1 ht]
      have h4b : 0 < 4 * b := by positivity
      rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h4b]
      exact this
    have h3 : exp (-(t / (4 * a))) = exp (-(1 / (4 * a)) * t) := by
      congr 1; field_simp
    nlinarith
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 x₀ ∪ Ioi x₀ := by
    intro t ht
    rcases le_or_gt t x₀ with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  have hint : ∫⁻ t in Ioi x₀, g t ≤
      ENNReal.ofReal (2 * (exp (-(x₀ / (4 * b)) * x₀) / (x₀ / (4 * b))) +
        2 * (exp (-(1 / (4 * a)) * x₀) / (1 / (4 * a)))) := by
    rw [hgdef, lintegral_add_left]
    · simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_ofReal_exp_neg_mul (by positivity),
        lintegral_Ioi_ofReal_exp_neg_mul (by positivity),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  -- the numerical bound on the tail integral
  have hnum : 2 * (exp (-(x₀ / (4 * b)) * x₀) / (x₀ / (4 * b))) +
      2 * (exp (-(1 / (4 * a)) * x₀) / (1 / (4 * a))) ≤ 8 * (a * L + s) * μ := by
    have he1 : exp (-(x₀ / (4 * b)) * x₀) ≤ μ := by
      rw [← hμL]
      refine exp_le_exp.2 ?_
      have hx2 : 4 * b * L ≤ x₀ ^ 2 := by
        have hs2 : s ^ 2 = b * L := by rw [hsdef, mul_pow, sq_sqrt hb.le, sq_sqrt hL0.le]
        nlinarith [mul_pos ha hL0]
      rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have he2 : exp (-(1 / (4 * a)) * x₀) ≤ μ := by
      rw [← hμL]
      refine exp_le_exp.2 ?_
      rw [neg_mul, neg_le_neg_iff, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [hs]
    have hq1 : 4 * b / x₀ ≤ 2 * s := by
      rw [div_le_iff₀ hx₀]
      have hs2 : s ^ 2 = b * L := by rw [hsdef, mul_pow, sq_sqrt hb.le, sq_sqrt hL0.le]
      nlinarith [mul_pos ha hL0, mul_pos hs hs]
    have hfrac1 : exp (-(x₀ / (4 * b)) * x₀) / (x₀ / (4 * b)) ≤ μ * (2 * s) := by
      rw [div_div_eq_mul_div, mul_div_assoc]
      exact mul_le_mul he1 hq1 (by positivity) hμ0.le
    have hfrac2 : exp (-(1 / (4 * a)) * x₀) / (1 / (4 * a)) ≤ μ * (4 * a * L) := by
      rw [div_div_eq_mul_div, div_one]
      calc exp (-(1 / (4 * a)) * x₀) * (4 * a) ≤ μ * (4 * a) :=
            mul_le_mul_of_nonneg_right he2 (by positivity)
        _ ≤ μ * (4 * a * L) := by
            refine mul_le_mul_of_nonneg_left ?_ hμ0.le
            nlinarith
    nlinarith
  calc ∫⁻ ω in A, ‖X ω‖ₑ ∂P = ∫⁻ t in Ioi 0, (P.restrict A) {ω | t < |X ω|} := hlc
    _ ≤ (∫⁻ t in Ioc 0 x₀, (P.restrict A) {ω | t < |X ω|}) +
          ∫⁻ t in Ioi x₀, (P.restrict A) {ω | t < |X ω|} :=
        (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ _ in Ioc 0 x₀, P A) + ∫⁻ t in Ioi x₀, g t := by
        refine add_le_add (lintegral_mono fun t => ?_)
          (setLIntegral_mono' measurableSet_Ioi htail')
        calc (P.restrict A) {ω | t < |X ω|} ≤ (P.restrict A) univ := measure_mono (subset_univ _)
          _ = P A := by rw [Measure.restrict_apply_univ]
    _ ≤ P A * ENNReal.ofReal x₀ + ENNReal.ofReal (8 * (a * L + s) * μ) := by
        refine add_le_add (le_of_eq ?_) (hint.trans (ENNReal.ofReal_le_ofReal hnum))
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ ENNReal.ofReal (8 * (a * L + s)) * (ENNReal.ofReal μ + P A) := by
        have hx : x₀ ≤ 8 * (a * L + s) := by
          rw [hx₀def]
          nlinarith [mul_pos ha hL0]
        rw [mul_add (ENNReal.ofReal (8 * (a * L + s))) (ENNReal.ofReal μ) (P A),
          ← ENNReal.ofReal_mul (by positivity), add_comm (P A * _),
          mul_comm (ENNReal.ofReal (8 * _)) (P A)]
        exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) _)

/-- **Non-vacuity of Lemma 2.11.17**: a random variable with `|X| ≤ 1` under a probability
measure satisfies the tail hypothesis with `a = b = 1`, so
`E|X| 1_A ≤ 8 (log(1/μ) + √(log(1/μ))) (μ + P(A))`. -/
theorem lintegral_restrict_enorm_le_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (h1 : ∀ ω, |X ω| ≤ 1) (A : Set Ω) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < exp (-1)) :
    ∫⁻ ω in A, ‖X ω‖ₑ ∂P ≤
      ENNReal.ofReal (8 * (1 * log (1 / μ) + √1 * √(log (1 / μ)))) *
        (ENNReal.ofReal μ + P A) := by
  refine lintegral_restrict_enorm_le_of_bernsteinTail hX.aemeasurable one_pos one_pos
    (fun x hx => ?_) A hμ0 hμ
  rcases le_or_gt 1 x with hx1 | hx1
  · have : {ω | x < |X ω|} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => absurd (h1 ω) (not_le.2 (hx1.trans_lt hω))
    rw [this, measure_empty]
    exact zero_le
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : x ^ 2 / (1 + 1 * x) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have he : exp (-(1 / 2 : ℝ)) ≤ exp (-(1 / 2) * (x ^ 2 / (1 + 1 * x))) :=
      exp_le_exp.2 (by nlinarith)
    have h2 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by
      have := add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    linarith

end EmpiricalProcess
