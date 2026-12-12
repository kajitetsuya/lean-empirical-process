/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Uniform
import EmpiricalProcess.Probability.LogConcaveBorell

/-!
# The Prékopa–Leindler inequality and log-concave measures

**Prékopa–Leindler inequality.** Let `E` be a finite-dimensional real normed space (for example
`ℝⁿ`, or any finite-dimensional real inner-product space) with an additive Haar measure `μ` (for
example Lebesgue measure), and let `0 < λ < 1`. If `f, g, h : E → [0, ∞]` are measurable and
`h(λx + (1 − λ)y) ≥ f(x)^λ g(y)^{1−λ}` for all `x, y`, then
`∫ h dμ ≥ (∫ f dμ)^λ (∫ g dμ)^{1−λ}`.

This is the classical inequality of A. Prékopa (1971), Logarithmic concave measures with
application to stochastic programming, *Acta Sci. Math. (Szeged)* 32, 301–316, and L. Leindler
(1972), On a certain converse of Hölder's inequality II, *Acta Sci. Math. (Szeged)* 33, 217–223
(cited for attribution only; neither paper was checked against a copy). It is proved here, not
assumed. Log-concavity of measures is in the compact-set form recalled in Chernozhukov,
Chetverikov and Kato (2017), *Ann. Probab.* 45, p. 2316 (`IsLogConcaveMeasure`).

## Main results

* `volume_add_le_of_convexComb`: Brunn–Minkowski on `ℝ`, `λ|A| + (1 − λ)|B| ≤ |C|` for nonempty
  measurable `A, B` and any `C ⊇ λA + (1 − λ)B`.
* `lintegral_rpow_mul_rpow_le_real`, `lintegral_rpow_mul_rpow_le_pi`,
  `lintegral_rpow_mul_rpow_le`: the Prékopa–Leindler inequality on `ℝ`, on `Fin n → ℝ` and on a
  finite-dimensional real normed space with any additive Haar measure.
* `measure_rpow_mul_rpow_le`: the multiplicative Brunn–Minkowski inequality
  `μ(A)^λ μ(B)^{1−λ} ≤ μ(S)` for measurable `A, B` and any `S ⊇ λA + (1 − λ)B`;
  `isLogConcaveMeasure_of_isAddHaarMeasure`: Haar measures are log-concave
  (`IsLogConcaveMeasure`).
* `IsLogConcaveFun`: `f(λx + (1 − λ)y) ≥ f(x)^λ f(y)^{1−λ}`; examples
  `isLogConcaveFun_indicator_exp_neg` (`e^{−V}` on a convex set `K`, `0` off `K`, `V` convex on
  `K`), `isLogConcaveFun_indicator_one`, and products over coordinates
  (`IsLogConcaveFun.prod_pi`).
* `isLogConcaveMeasure_withDensity`: **a measure with a log-concave density with respect to a Haar
  measure is log-concave**; `isLogConcaveMeasure_restrict`, `isLogConcaveMeasure_cond`: the
  restriction of a Haar measure to a convex measurable set, and the uniform law on it
  (`μ[· | K]`), are log-concave; `isLogConcaveMeasure_map_of_isUniform`: the law of a random
  vector uniformly distributed on a convex set is log-concave.

## Method

On `ℝ`: Brunn–Minkowski for compact sets (the translates `λK₁ + (1 − λ)min K₂` and
`λ max K₁ + (1 − λ)K₂` lie in `C` and meet in at most one point), extended by inner regularity;
for bounded `f, g` normalized to `sup f = sup g = 1`, the superlevel sets satisfy
`{h > t} ⊇ λ{f > t} + (1 − λ){g > t}` for `0 < t < 1`, so the layer-cake formula gives
`∫ h ≥ λ∫ f + (1 − λ)∫ g ≥ (∫ f)^λ (∫ g)^{1−λ}` (weighted AM–GM); general `[0, ∞]`-valued
functions by truncation at levels `N` and monotone convergence. On `ℝⁿ`: induction on `n`,
splitting off the first coordinate (Tonelli) and applying the one-dimensional inequality to the
sections. On `E`: a continuous linear equivalence `E ≃ ℝⁿ` carries `μ` to a positive multiple of
Lebesgue measure, and the inequality is homogeneous of degree one in the measure.

## Conventions

* Functions take values in `[0, ∞]` and integrals are lower Lebesgue integrals; no integrability
  is assumed. Measurability of `f`, `g` and `h` is assumed.
* `IsLogConcaveMeasure` is the compact-set definition of
  `EmpiricalProcess.Probability.LogConcaveBorell`. Degenerate cases are allowed: `μ[· | K]` is
  the zero measure when `μ(K) ∈ {0, ∞}`, and the zero measure is log-concave.
* The equality cases and the dimensional (`1/n`-power) form of Brunn–Minkowski are not
  formalized.
-/

namespace EmpiricalProcess
namespace LogConcave

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise

section Line

/-- **Brunn–Minkowski on `ℝ`, compact case.** For nonempty compact `K₁, K₂`, `0 < λ < 1` and
`C ∋ λa + (1 − λ)b` for all `a ∈ K₁`, `b ∈ K₂`: `λ|K₁| + (1 − λ)|K₂| ≤ |C|` (`|·|` Lebesgue
outer measure). -/
theorem volume_add_le_of_convexComb_compact {K₁ K₂ C : Set ℝ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (h : ∀ a ∈ K₁, ∀ b ∈ K₂, lam * a + (1 - lam) * b ∈ C) :
    ENNReal.ofReal lam * volume K₁ + ENNReal.ofReal (1 - lam) * volume K₂ ≤ volume C := by
  set a₁ := sSup K₁
  set b₀ := sInf K₂
  have ha₁ : a₁ ∈ K₁ := hK₁.sSup_mem hne₁
  have hb₀ : b₀ ∈ K₂ := hK₂.sInf_mem hne₂
  have hl1' : 0 < 1 - lam := by linarith
  have hvol : ∀ (r c : ℝ), 0 < r → ∀ (K : Set ℝ),
      volume ((fun z : ℝ => r⁻¹ * z - c) ⁻¹' K) = ENNReal.ofReal r * volume K := by
    intro r c hr K
    have : (fun z : ℝ => r⁻¹ * z - c) ⁻¹' K =
        (fun z : ℝ => r⁻¹ * z) ⁻¹' ((fun w => w + -c) ⁻¹' K) := by
      ext z; simp [sub_eq_add_neg]
    rw [this, Real.volume_preimage_mul_left (inv_ne_zero hr.ne'), measure_preimage_add_right,
      inv_inv, abs_of_pos hr]
  set P := (fun z : ℝ => lam⁻¹ * z - lam⁻¹ * ((1 - lam) * b₀)) ⁻¹' K₁
  set Q := (fun z : ℝ => (1 - lam)⁻¹ * z - (1 - lam)⁻¹ * (lam * a₁)) ⁻¹' K₂
  have hPC : P ⊆ C := by
    intro z hz
    have := h _ hz _ hb₀
    have e : lam * (lam⁻¹ * z - lam⁻¹ * ((1 - lam) * b₀)) + (1 - lam) * b₀ = z := by
      field_simp; ring
    rwa [e] at this
  have hQC : Q ⊆ C := by
    intro z hz
    have := h _ ha₁ _ hz
    have e : lam * a₁ + (1 - lam) * ((1 - lam)⁻¹ * z - (1 - lam)⁻¹ * (lam * a₁)) = z := by
      field_simp; ring
    rwa [e] at this
  have hPQ : P ∩ Q ⊆ {lam * a₁ + (1 - lam) * b₀} := by
    intro z ⟨hzP, hzQ⟩
    have h1 : lam⁻¹ * z - lam⁻¹ * ((1 - lam) * b₀) ≤ a₁ := le_csSup hK₁.bddAbove hzP
    have h2 : b₀ ≤ (1 - lam)⁻¹ * z - (1 - lam)⁻¹ * (lam * a₁) := csInf_le hK₂.bddBelow hzQ
    have h1' : z ≤ lam * a₁ + (1 - lam) * b₀ := by
      have := mul_le_mul_of_nonneg_left h1 hl0.le
      field_simp at this; linarith
    have h2' : lam * a₁ + (1 - lam) * b₀ ≤ z := by
      have := mul_le_mul_of_nonneg_left h2 hl1'.le
      field_simp at this; linarith
    simp only [mem_singleton_iff]
    linarith
  have hQm : MeasurableSet Q := hK₂.isClosed.measurableSet.preimage (by fun_prop)
  have hun := measure_union_add_inter P hQm (μ := volume)
  have hint : volume (P ∩ Q) = 0 := measure_mono_null hPQ (by simp)
  rw [hint, add_zero, hvol _ _ hl0, hvol _ _ hl1'] at hun
  rw [← hun]
  exact measure_mono (union_subset hPC hQC)

/-- **Brunn–Minkowski on `ℝ`.** For nonempty measurable `A, B ⊆ ℝ`, `0 < λ < 1` and any
`C ∋ λa + (1 − λ)b` for all `a ∈ A`, `b ∈ B`: `λ|A| + (1 − λ)|B| ≤ |C|`. From the compact case by
inner regularity. -/
theorem volume_add_le_of_convexComb {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hneA : A.Nonempty) (hneB : B.Nonempty) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (h : ∀ a ∈ A, ∀ b ∈ B, lam * a + (1 - lam) * b ∈ C) :
    ENNReal.ofReal lam * volume A + ENNReal.ofReal (1 - lam) * volume B ≤ volume C := by
  obtain ⟨a, ha⟩ := hneA
  obtain ⟨b, hb⟩ := hneB
  have key : ∀ K₁, K₁ ⊆ A → IsCompact K₁ → ∀ K₂, K₂ ⊆ B → IsCompact K₂ →
      ENNReal.ofReal lam * volume K₁ + ENNReal.ofReal (1 - lam) * volume K₂ ≤ volume C := by
    intro K₁ h₁ c₁ K₂ h₂ c₂
    calc ENNReal.ofReal lam * volume K₁ + ENNReal.ofReal (1 - lam) * volume K₂
        ≤ ENNReal.ofReal lam * volume (insert a K₁) +
            ENNReal.ofReal (1 - lam) * volume (insert b K₂) := by
          gcongr <;> exact subset_insert _ _
      _ ≤ volume C := volume_add_le_of_convexComb_compact (c₁.insert a)
          (c₂.insert b) (insert_nonempty _ _) (insert_nonempty _ _) hl0 hl1 fun x hx y hy =>
            h x (insert_subset ha h₁ hx) y (insert_subset hb h₂ hy)
  have e : ∀ (r : ℝ≥0∞) (S : Set ℝ), MeasurableSet S →
      r * volume S = ⨆ K, ⨆ (_ : K ⊆ S ∧ IsCompact K), r * volume K := by
    intro r S hS
    rw [hS.measure_eq_iSup_isCompact volume, ENNReal.mul_iSup]
    simp_rw [ENNReal.mul_iSup, iSup_and]
  rw [e _ A hA, e _ B hB]
  exact ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ fun K₁ h₁ K₂ h₂ => key K₁ h₁.1 h₁.2 K₂ h₂.1 h₂.2


/-- Weighted AM–GM in `[0, ∞]`: `a^λ b^{1−λ} ≤ λa + (1 − λ)b`. -/
private theorem rpow_mul_rpow_le_add_ennreal (a b : ℝ≥0∞) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) :
    a ^ lam * b ^ (1 - lam) ≤ ENNReal.ofReal lam * a + ENNReal.ofReal (1 - lam) * b := by
  have := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal lam)
    (Real.toNNReal (1 - lam)) a b (by
      rw [← Real.toNNReal_add hl0 (by linarith)]; simp)
  rwa [Real.coe_toNNReal _ hl0, Real.coe_toNNReal _ (by linarith)] at this

/-- `N^λ N^{1−λ} = N` in `[0, ∞)`. -/
private theorem rpow_mul_rpow_one_sub_self {N : ℝ≥0∞} (hN : N ≠ ⊤) {lam : ℝ} (hl0 : 0 < lam) :
    N ^ lam * N ^ (1 - lam) = N := by
  rcases eq_or_ne N 0 with rfl | h0
  · simp [ENNReal.zero_rpow_of_pos hl0]
  rw [← ENNReal.rpow_add _ _ h0 hN, add_sub_cancel, ENNReal.rpow_one]

/-- Prékopa–Leindler on `ℝ`, normalized real case (`f, g ≤ 1`, `sup f = sup g = 1`): the
layer-cake formula and Brunn–Minkowski give `λ∫f + (1 − λ)∫g ≤ ∫h`. -/
private theorem prekopaLeindler_real_of_normalized {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ t < 1, ∃ x, t < f x) (hgs : ∀ t < 1, ∃ x, t < g x) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hfgh : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ lam * (∫⁻ x, ENNReal.ofReal (g x)) ^ (1 - lam) ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  have key : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal lam * volume {x | t < f x} +
      ENNReal.ofReal (1 - lam) * volume {x | t < g x} ≤ volume {x | t < h x} := by
    intro t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · refine volume_add_le_of_convexComb (measurableSet_lt measurable_const hfm)
        (measurableSet_lt measurable_const hgm) (hfs t ht1) (hgs t ht1) hl0 hl1 ?_
      intro x hx y hy
      simp only [mem_ofPred_eq] at hx hy ⊢
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have h1 : t ^ lam < f x ^ lam := Real.rpow_lt_rpow ht0 hx hl0
      have h2 : t ^ (1 - lam) < g y ^ (1 - lam) := Real.rpow_lt_rpow ht0 hy (by linarith)
      have h3 : t ^ lam * t ^ (1 - lam) < f x ^ lam * g y ^ (1 - lam) :=
        mul_lt_mul'' h1 h2 (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg ht0 _)
      rw [← Real.rpow_add (show (0:ℝ) < t from ht), add_sub_cancel,
        Real.rpow_one] at h3
      exact h3.trans_le (hfgh x y)
    · have ef : {x | t < f x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hf1 x).trans ht1
      have eg : {x | t < g x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hg1 x).trans ht1
      simp [ef, eg]
  have hsum : ENNReal.ofReal lam * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal (1 - lam) * (∫⁻ x, ENNReal.ofReal (g x)) ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
    rw [lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hf0) hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hg0) hgm.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hh0) hhm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal lam * volume {x | t < f x} +
            ENNReal.ofReal (1 - lam) * volume {x | t < g x}) :=
          le_lintegral_add _ _
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi key
  exact (rpow_mul_rpow_le_add_ennreal _ _ hl0.le hl1.le).trans hsum

/-- Prékopa–Leindler on `ℝ` for bounded nonnegative real functions, by scaling `f`, `g`, `h` by
`sup f`, `sup g` and `(sup f)^λ (sup g)^{1−λ}`. -/
private theorem prekopaLeindler_real_of_bdd {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hfgh : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ lam * (∫⁻ x, ENNReal.ofReal (g x)) ^ (1 - lam) ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  have hl1' : 0 < 1 - lam := by linarith
  set a := ⨆ x, f x
  set b := ⨆ x, g x
  have hfa : ∀ x, f x ≤ a := fun x => le_ciSup hfb x
  have hgb' : ∀ x, g x ≤ b := fun x => le_ciSup hgb x
  have ha0 : 0 ≤ a := (hf0 0).trans (hfa 0)
  have hb0 : 0 ≤ b := (hg0 0).trans (hgb' 0)
  rcases ha0.eq_or_lt with ha | ha
  · have : ∀ x, ENNReal.ofReal (f x) = 0 := fun x => by
      rw [ENNReal.ofReal_eq_zero]; rw [ha]; exact hfa x
    simp [this, ENNReal.zero_rpow_of_pos hl0]
  rcases hb0.eq_or_lt with hb | hb
  · have : ∀ x, ENNReal.ofReal (g x) = 0 := fun x => by
      rw [ENNReal.ofReal_eq_zero]; rw [hb]; exact hgb' x
    simp [this, ENNReal.zero_rpow_of_pos hl1']
  set c := a ^ lam * b ^ (1 - lam)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hN := prekopaLeindler_real_of_normalized (f := fun x => f x / a)
    (g := fun x => g x / b) (h := fun x => h x / c) (fun x => div_nonneg (hf0 x) ha.le)
    (fun x => div_nonneg (hg0 x) hb.le) (fun x => div_nonneg (hh0 x) hc.le)
    (hfm.div_const a) (hgm.div_const b) (hhm.div_const c)
    (fun x => (div_le_one ha).2 (hfa x)) (fun x => (div_le_one hb).2 (hgb' x))
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * a < a by nlinarith)
      exact ⟨x, (lt_div_iff₀ ha).2 hx⟩)
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * b < b by nlinarith)
      exact ⟨x, (lt_div_iff₀ hb).2 hx⟩) hl0 hl1
    (fun x y => by
      rw [Real.div_rpow (hf0 x) ha.le, Real.div_rpow (hg0 y) hb.le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hfgh x y) hc.le)
  have scale : ∀ (u : ℝ → ℝ) (r : ℝ), 0 < r → Measurable u →
      ∫⁻ x, ENNReal.ofReal (u x) = ENNReal.ofReal r * ∫⁻ x, ENNReal.ofReal (u x / r) := by
    intro u r hr hu
    rw [← lintegral_const_mul _ (hu.div_const r).ennreal_ofReal]
    congr 1 with x
    rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  rw [scale f a ha hfm, scale g b hb hgm, scale h c hc hhm,
    ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ hl1'.le,
    ENNReal.ofReal_rpow_of_nonneg ha.le hl0.le, ENNReal.ofReal_rpow_of_nonneg hb.le hl1'.le]
  calc ENNReal.ofReal (a ^ lam) * (∫⁻ x, ENNReal.ofReal (f x / a)) ^ lam *
        (ENNReal.ofReal (b ^ (1 - lam)) * (∫⁻ x, ENNReal.ofReal (g x / b)) ^ (1 - lam))
      = ENNReal.ofReal c * ((∫⁻ x, ENNReal.ofReal (f x / a)) ^ lam *
          (∫⁻ x, ENNReal.ofReal (g x / b)) ^ (1 - lam)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]; ring
    _ ≤ _ := by gcongr

/-- **Prékopa–Leindler inequality on `ℝ`.** For measurable `f, g, h : ℝ → [0, ∞]`,
`0 < λ < 1` and `f(x)^λ g(y)^{1−λ} ≤ h(λx + (1 − λ)y)` for all `x, y`:
`(∫ f)^λ (∫ g)^{1−λ} ≤ ∫ h` (Lebesgue integrals). -/
theorem lintegral_rpow_mul_rpow_le_real {f g h : ℝ → ℝ≥0∞} (hfm : Measurable f)
    (hgm : Measurable g) (hhm : Measurable h) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hfgh : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) ≤ ∫⁻ x, h x := by
  have hl1' : 0 < 1 - lam := by linarith
  set T : ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞ := fun N u x => min (u x) N
  have hT_ne : ∀ N u x, T N u x ≠ ⊤ := fun N u x =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
  have hTm : ∀ N u, Measurable u → Measurable (T N u) := fun N u hu =>
    hu.min measurable_const
  have hTo : ∀ N u x, ENNReal.ofReal (T N u x).toReal = T N u x := fun N u x =>
    ENNReal.ofReal_toReal (hT_ne N u x)
  have step : ∀ N, (∫⁻ x, T N f x) ^ lam * (∫⁻ x, T N g x) ^ (1 - lam) ≤ ∫⁻ x, h x := by
    intro N
    have hbdd : ∀ u : ℝ → ℝ≥0∞, BddAbove (range fun x => (T N u x).toReal) := fun u =>
      ⟨N, by
        rintro _ ⟨x, rfl⟩
        exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg N)
          (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)⟩
    have := prekopaLeindler_real_of_bdd (f := fun x => (T N f x).toReal)
      (g := fun x => (T N g x).toReal) (h := fun x => (T N h x).toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (hTm N f hfm).ennreal_toReal
      (hTm N g hgm).ennreal_toReal (hTm N h hhm).ennreal_toReal
      (hbdd f) (hbdd g) hl0 hl1 (fun x y => by
        rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
        refine ENNReal.toReal_mono (hT_ne _ _ _) (le_min ?_ ?_)
        · calc T N f x ^ lam * T N g y ^ (1 - lam) ≤ f x ^ lam * g y ^ (1 - lam) := by
                gcongr <;> exact min_le_left _ _
            _ ≤ _ := hfgh x y
        · calc T N f x ^ lam * T N g y ^ (1 - lam)
              ≤ (N : ℝ≥0∞) ^ lam * (N : ℝ≥0∞) ^ (1 - lam) := by
                gcongr <;> exact min_le_right _ _
            _ = N := rpow_mul_rpow_one_sub_self (ENNReal.natCast_ne_top N) hl0)
    simp only [hTo] at this
    exact this.trans (lintegral_mono fun x => min_le_left _ _)
  have hlim : ∀ u : ℝ → ℝ≥0∞, Measurable u → ∫⁻ x, u x = ⨆ N, ∫⁻ x, T N u x := by
    intro u hu
    rw [← lintegral_iSup (fun N => hTm N u hu) (fun M N hMN x => min_le_min_left _
      (by exact_mod_cast hMN))]
    congr 1 with x
    simp only [T]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono : ∀ u : ℝ → ℝ≥0∞, Monotone fun N => ∫⁻ x, T N u x := fun u M N hMN =>
    lintegral_mono fun x => min_le_min_left _ (by exact_mod_cast hMN)
  have hpow : ∀ (r : ℝ), 0 < r → ∀ v : ℕ → ℝ≥0∞, (⨆ N, v N) ^ r = ⨆ N, v N ^ r := by
    intro r hr v
    exact Monotone.map_iSup_of_continuousAt (ENNReal.continuous_rpow_const.continuousAt)
      (fun x y hxy => ENNReal.rpow_le_rpow hxy hr.le) (ENNReal.zero_rpow_of_pos hr)
  rw [hlim f hfm, hlim g hgm, hpow _ hl0, hpow _ hl1', ENNReal.iSup_mul]
  refine iSup_le fun M => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun N => ?_
  calc (∫⁻ x, T M f x) ^ lam * (∫⁻ x, T N g x) ^ (1 - lam)
      ≤ (∫⁻ x, T (max M N) f x) ^ lam * (∫⁻ x, T (max M N) g x) ^ (1 - lam) := by
        gcongr ?_ ^ _ * ?_ ^ _
        · exact hmono f (le_max_left M N)
        · exact hmono g (le_max_right M N)
    _ ≤ _ := step _


end Line

section Pi

private theorem fin_cons_convexComb {n : ℕ} (lam s t : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons (lam * s + (1 - lam) * t) (lam • x + (1 - lam) • y) : Fin (n + 1) → ℝ) =
      lam • (Fin.cons s x : Fin (n + 1) → ℝ) + (1 - lam) • Fin.cons t y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **Prékopa–Leindler inequality on `ℝⁿ`** (`Fin n → ℝ` with Lebesgue measure): for measurable
`f, g, h : ℝⁿ → [0, ∞]`, `0 < λ < 1` and `f(x)^λ g(y)^{1−λ} ≤ h(λx + (1 − λ)y)` for all `x, y`,
`(∫ f)^λ (∫ g)^{1−λ} ≤ ∫ h`. By induction on `n` (Tonelli on the first coordinate). -/
theorem lintegral_rpow_mul_rpow_le_pi (n : ℕ) :
    ∀ {f g h : (Fin n → ℝ) → ℝ≥0∞}, Measurable f → Measurable g → Measurable h →
    ∀ {lam : ℝ}, 0 < lam → lam < 1 →
    (∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)) →
    (∫⁻ x, f x) ^ lam * (∫⁻ x, g x) ^ (1 - lam) ≤ ∫⁻ x, h x := by
  induction n with
  | zero =>
    intro f g h _ _ _ lam _ _ hfgh
    have hd : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => Fin.elim0 i) := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    rw [hd, lintegral_dirac, lintegral_dirac, lintegral_dirac]
    set x : Fin 0 → ℝ := fun i => Fin.elim0 i
    have := hfgh x x
    rwa [Subsingleton.elim (lam • x + (1 - lam) • x) x] at this
  | succ n ih =>
    intro f g h hfm hgm hhm lam hl0 hl1 hfgh
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ))
      0).symm
    let S : ((Fin (n + 1) → ℝ) → ℝ≥0∞) → (Fin n → ℝ) → ℝ≥0∞ := fun u x =>
      ∫⁻ s, u (Fin.cons s x)
    have hcons : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) :=
      by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hS : ∀ u : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable u →
        Measurable (S u) ∧ ∫⁻ x, u x = ∫⁻ x, S u x := by
      intro u hu
      refine ⟨Measurable.lintegral_prod_left' (hu.comp hcons), ?_⟩
      rw [volume_pi, ← hmp.lintegral_comp hu]
      rw [lintegral_prod_symm (f := fun a : ℝ × (Fin n → ℝ) =>
          u ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm a))
          ((hu.comp (MeasurableEquiv.measurable _)).aemeasurable)]
      rw [volume_pi]
      congr 1 with x
      congr 1 with s
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    obtain ⟨hFm, hFi⟩ := hS f hfm
    obtain ⟨hGm, hGi⟩ := hS g hgm
    obtain ⟨hHm, hHi⟩ := hS h hhm
    rw [hFi, hGi, hHi]
    refine ih hFm hGm hHm hl0 hl1 fun x y => ?_
    refine lintegral_rpow_mul_rpow_le_real (f := fun s => f (Fin.cons s x))
      (g := fun t => g (Fin.cons t y)) (h := fun u => h (Fin.cons u (lam • x + (1 - lam) • y)))
      (hfm.comp (by fun_prop)) (hgm.comp (by fun_prop)) (hhm.comp (by fun_prop)) hl0 hl1
      fun s t => ?_
    rw [fin_cons_convexComb]; exact hfgh _ _

end Pi

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Prékopa–Leindler inequality.** On a finite-dimensional real normed space `E` with an
additive Haar measure `μ` (e.g. Lebesgue measure on `ℝⁿ` or on a Euclidean space): for
measurable `f, g, h : E → [0, ∞]`, `0 < λ < 1` and `f(x)^λ g(y)^{1−λ} ≤ h(λx + (1 − λ)y)` for
all `x, y`, `(∫ f dμ)^λ (∫ g dμ)^{1−λ} ≤ ∫ h dμ`. -/
theorem lintegral_rpow_mul_rpow_le {f g h : E → ℝ≥0∞} (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hfgh : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)) :
    (∫⁻ x, f x ∂μ) ^ lam * (∫⁻ x, g x ∂μ) ^ (1 - lam) ≤ ∫⁻ x, h x ∂μ := by
  have hl1' : 0 < 1 - lam := by linarith
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Fin (Module.finrank ℝ E) → ℝ) := by simp
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim
  set c := μ.addHaarScalarFactor ((volume : Measure (Fin (Module.finrank ℝ E) → ℝ)).map e.symm)
  have hc : μ = c • ((volume : Measure (Fin (Module.finrank ℝ E) → ℝ)).map e.symm) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hint : ∀ u : E → ℝ≥0∞, Measurable u →
      ∫⁻ x, u x ∂μ = (c : ℝ≥0∞) * ∫⁻ y, u (e.symm y) := by
    intro u hu
    conv_lhs => rw [hc]
    rw [lintegral_smul_measure, lintegral_map hu e.symm.continuous.measurable]
    rfl
  rw [hint f hfm, hint g hgm, hint h hhm, ENNReal.mul_rpow_of_nonneg _ _ hl0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hl1'.le]
  calc (c : ℝ≥0∞) ^ lam * (∫⁻ y, f (e.symm y)) ^ lam *
        ((c : ℝ≥0∞) ^ (1 - lam) * (∫⁻ y, g (e.symm y)) ^ (1 - lam))
      = ((c : ℝ≥0∞) ^ lam * (c : ℝ≥0∞) ^ (1 - lam)) *
          ((∫⁻ y, f (e.symm y)) ^ lam * (∫⁻ y, g (e.symm y)) ^ (1 - lam)) := by ring
    _ ≤ (c : ℝ≥0∞) * ∫⁻ y, h (e.symm y) := by
        rw [rpow_mul_rpow_one_sub_self ENNReal.coe_ne_top hl0]
        gcongr
        refine lintegral_rpow_mul_rpow_le_pi _ (hfm.comp e.symm.continuous.measurable)
          (hgm.comp e.symm.continuous.measurable) (hhm.comp e.symm.continuous.measurable)
          hl0 hl1 fun x y => ?_
        simp only [Function.comp, map_add, map_smul]
        exact hfgh _ _

/-- **Brunn–Minkowski inequality, multiplicative form.** For an additive Haar measure `μ` on a
finite-dimensional real normed space, measurable `A, B`, `0 < λ < 1` and any set
`S ⊇ λA + (1 − λ)B` (measurable or not): `μ(A)^λ μ(B)^{1−λ} ≤ μ(S)`. -/
theorem measure_rpow_mul_rpow_le {A B S : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hS : lam • A + (1 - lam) • B ⊆ S) :
    μ A ^ lam * μ B ^ (1 - lam) ≤ μ S := by
  have hl1' : 0 < 1 - lam := by linarith
  classical
  have key := lintegral_rpow_mul_rpow_le μ (f := A.indicator 1) (g := B.indicator 1)
    (h := (toMeasurable μ S).indicator 1) (measurable_one.indicator hA)
    (measurable_one.indicator hB) (measurable_one.indicator (measurableSet_toMeasurable μ S))
    hl0 hl1 fun x y => ?_
  · rwa [lintegral_indicator_one hA, lintegral_indicator_one hB,
      lintegral_indicator_one (measurableSet_toMeasurable μ S), measure_toMeasurable] at key
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hz : lam • x + (1 - lam) • y ∈ toMeasurable μ S :=
        subset_toMeasurable μ S (hS (Set.add_mem_add (Set.smul_mem_smul_set hx)
          (Set.smul_mem_smul_set hy)))
      simp [hx, hy, hz]
    · simp [hy, ENNReal.zero_rpow_of_pos hl1']
  · simp [hx, ENNReal.zero_rpow_of_pos hl0]

/-- Additive Haar measures on finite-dimensional real normed spaces (e.g. Lebesgue measure on
`ℝⁿ`) are log-concave. -/
theorem isLogConcaveMeasure_of_isAddHaarMeasure : IsLogConcaveMeasure μ :=
  fun _ _ hA hB _ hl0 hl1 => measure_rpow_mul_rpow_le μ hA.measurableSet hB.measurableSet
    hl0 hl1 subset_rfl

end Haar

section Densities

/-- A **log-concave function** `f : E → [0, ∞]`: `f(x)^λ f(y)^{1−λ} ≤ f(λx + (1 − λ)y)` for all
`x, y` and `0 < λ < 1` (for `f < ∞`, equivalently `f = e^{−V}` with `V : E → (−∞, ∞]`
convex). -/
def IsLogConcaveFun {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ≥0∞) : Prop :=
  ∀ x y : E, ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
    f x ^ lam * f y ^ (1 - lam) ≤ f (lam • x + (1 - lam) • y)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `exp(−V)` on a convex set `K` (and `0` off `K`) is log-concave when `V` is convex on `K`. -/
theorem isLogConcaveFun_indicator_exp_neg {K : Set E} (hK : Convex ℝ K) {V : E → ℝ}
    (hV : ConvexOn ℝ K V) :
    IsLogConcaveFun (K.indicator fun x => ENNReal.ofReal (Real.exp (-V x))) := by
  intro x y lam hl0 hl1
  have hl1' : 0 < 1 - lam := by linarith
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have hz : lam • x + (1 - lam) • y ∈ K := hK hx hy hl0.le hl1'.le (by ring)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hl0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hl1'.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := hV.2 hx hy hl0.le hl1'.le (by ring)
      simp only [smul_eq_mul] at this
      linarith
    · simp [hy, ENNReal.zero_rpow_of_pos hl1']
  · simp [hx, ENNReal.zero_rpow_of_pos hl0]

/-- The indicator of a convex set is log-concave. -/
theorem isLogConcaveFun_indicator_one {K : Set E} (hK : Convex ℝ K) :
    IsLogConcaveFun (K.indicator (1 : E → ℝ≥0∞)) := by
  have := isLogConcaveFun_indicator_exp_neg hK (convexOn_const (0 : ℝ) hK)
  simpa [Pi.one_def] using this

/-- A product `x ↦ ∏ⱼ fⱼ(xⱼ)` of log-concave functions of the coordinates is log-concave. -/
theorem IsLogConcaveFun.prod_pi {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ j, IsLogConcaveFun (f j)) : IsLogConcaveFun fun x : ι → ℝ => ∏ j, f j (x j) := by
  intro x y lam hl0 hl1
  have hl1' : 0 < 1 - lam := by linarith
  rw [← ENNReal.prod_rpow_of_nonneg hl0.le, ← ENNReal.prod_rpow_of_nonneg hl1'.le,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun j _ => by simpa using hf j (x j) (y j) hl0 hl1

end Densities

section DensityMeasures

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E]

/-- Finite multiples (`c ≠ ∞`) of log-concave measures are log-concave. -/
theorem IsLogConcaveMeasure.smul {μ : Measure E} (h : IsLogConcaveMeasure μ) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : IsLogConcaveMeasure (c • μ) := by
  intro A B hA hB lam hl0 hl1
  have hl1' : 0 < 1 - lam := by linarith
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ hl1'.le]
  calc c ^ lam * μ A ^ lam * (c ^ (1 - lam) * μ B ^ (1 - lam))
      = (c ^ lam * c ^ (1 - lam)) * (μ A ^ lam * μ B ^ (1 - lam)) := by ring
    _ ≤ c * μ (lam • A + (1 - lam) • B) := by
        rw [rpow_mul_rpow_one_sub_self hc hl0]; gcongr; exact h hA hB hl0 hl1

end DensityMeasures

section HaarDensities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Measures with log-concave densities are log-concave.** If `f` is measurable and
log-concave, then `μ.withDensity f` is log-concave for every additive Haar measure `μ` on a
finite-dimensional real normed space. By Prékopa–Leindler applied to `1_A f`, `1_B f` and
`1_C f`, `C = λA + (1 − λ)B`. -/
theorem isLogConcaveMeasure_withDensity {f : E → ℝ≥0∞} (hf : Measurable f)
    (hlc : IsLogConcaveFun f) : IsLogConcaveMeasure (μ.withDensity f) := by
  intro A B hA hB lam hl0 hl1
  have hl1' : 0 < 1 - lam := by linarith
  have hC : IsCompact (lam • A + (1 - lam) • B) := (hA.smul lam).add (hB.smul (1 - lam))
  rw [withDensity_apply _ hA.measurableSet, withDensity_apply _ hB.measurableSet,
    withDensity_apply _ hC.measurableSet, ← lintegral_indicator hA.measurableSet,
    ← lintegral_indicator hB.measurableSet, ← lintegral_indicator hC.measurableSet]
  refine lintegral_rpow_mul_rpow_le μ (hf.indicator hA.measurableSet)
    (hf.indicator hB.measurableSet) (hf.indicator hC.measurableSet) hl0 hl1 fun x y => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hz : lam • x + (1 - lam) • y ∈ lam • A + (1 - lam) • B :=
        Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
      exact hlc x y hl0 hl1
    · simp [hy, ENNReal.zero_rpow_of_pos hl1']
  · simp [hx, ENNReal.zero_rpow_of_pos hl0]

/-- The restriction of a Haar measure to a convex measurable set is log-concave. -/
theorem isLogConcaveMeasure_restrict {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    IsLogConcaveMeasure (μ.restrict K) := by
  rw [← withDensity_indicator_one hKm]
  exact isLogConcaveMeasure_withDensity μ (measurable_one.indicator hKm)
    (isLogConcaveFun_indicator_one hK)

/-- **Uniform laws on convex sets are log-concave**: `μ[· | K] = μ(K)⁻¹ μ(· ∩ K)` for a convex
measurable `K` (the uniform law on `K` when `0 < μ(K) < ∞`; otherwise `μ[· | K] = 0`). -/
theorem isLogConcaveMeasure_cond {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    IsLogConcaveMeasure (ProbabilityTheory.cond μ K) := by
  rcases eq_or_ne (μ K) 0 with h0 | h0
  · have : ProbabilityTheory.cond μ K = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0, smul_zero]
    rw [this]
    intro A B _ _ lam hl0 _
    simp [ENNReal.zero_rpow_of_pos hl0]
  exact (isLogConcaveMeasure_restrict μ hK hKm).smul (ENNReal.inv_ne_top.2 h0)

/-- **A random vector uniform on a convex set has a log-concave law**: if `Z` is uniformly
distributed on a convex measurable `K` with respect to `μ` (`pdf.IsUniform`), then the law of `Z`
is log-concave. -/
theorem isLogConcaveMeasure_map_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → E} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hZ : MeasureTheory.pdf.IsUniform Z K P μ) : IsLogConcaveMeasure (P.map Z) := by
  rw [hZ.map_eq]; exact isLogConcaveMeasure_cond μ hK hKm

end HaarDensities

end LogConcave
end EmpiricalProcess