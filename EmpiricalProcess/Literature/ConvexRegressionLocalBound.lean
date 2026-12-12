/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pointwise bounds for convex functions by their local `L_p` averages

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The proof of their Theorem 4.5
(Supplement, Appendix B.5, Lemma B.6, p. 18) rests on the observation that "on `Ω₀`, each function
in `C_p(Ω, t)` is uniformly bounded by a constant multiple of `t`": a convex function whose
`L_p` norm on `Ω` is at most `t` is bounded on a core `Ω₀` of `Ω` by `C t`. This file proves that
observation in a form that does not depend on the shape of `Ω`.

## Main results

* `IsSymmetricCorePoint δ S x`: every homothety of `S` about `x` with ratio in `[−δ, δ]` maps `S`
  into `S`. For `S = {a_j ≤ ℓ_j ≤ b_j}` with affine `ℓ_j`, the points with
  `a_j + δ' (b_j − a_j) ≤ ℓ_j ≤ b_j − δ' (b_j − a_j)` are such points for suitable `δ'`.
* `ofReal_rpow_mul_measure_le_lintegral`: if `x` is a symmetric core point of a convex `S` and
  `g` is convex on `S`, then `g(x)₊^p δ^n μ(S) ≤ 2 ∫_S |g|^p dμ` (`μ` an additive Haar measure,
  `n = dim E`).
* `abs_rpow_mul_measure_le_lintegral`: the two-sided bound
  `|g(x)|^p μ(S) ≤ 2 · 4^p (8/δ)^n ∫_S |g|^p dμ` for measurable convex `S` and `0 < δ ≤ 1`.

No measurability of `g` is assumed; the integrals are lower Lebesgue integrals.

## Method

Upper bound: the strict sublevel set `{y ∈ int S : g(y) < g(x)}` is open and convex and misses
`x`, so a closed half-space `H` through `x` avoids it (Hahn–Banach), and `g ≥ g(x)` on
`int S ∩ H`. The homothets `x + δ(S − x)` and `x − δ(S − x)` lie in `S` and are exchanged by the
reflection through `x`, which exchanges the two half-spaces bounded by `∂H`; hence
`μ(S ∩ H) ≥ δ^n μ(S)/2`. The frontier of a convex set is null. Lower bound: if `g(x) = −a < 0`,
either `g ≥ a/2` somewhere on `x + (δ/4)(S − x)` (whose points are symmetric core points with
ratio `δ/2`, so the upper bound applies), or `g < a/2` there and, by convexity along segments from
`x`, `g < −a/4` on `x + (δ/8)(S − x)`.
-/

namespace EmpiricalProcess.ConvexRegression

open Set MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` is a *symmetric core point* of `S` with ratio `δ`: `x + c (z − x) ∈ S` for every
`z ∈ S` and every `|c| ≤ δ`. -/
def IsSymmetricCorePoint (δ : ℝ) (S : Set E) (x : E) : Prop :=
  ∀ z ∈ S, ∀ c : ℝ, |c| ≤ δ → x + c • (z - x) ∈ S

theorem homothety_apply_eq_add (x z : E) (c : ℝ) :
    AffineMap.homothety x c z = x + c • (z - x) := by
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- Points of `x + (δ/4)(S − x)` are symmetric core points with ratio `δ/2`. -/
theorem IsSymmetricCorePoint.homothety_quarter {S : Set E} (hS : Convex ℝ S) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x : E} (hx : IsSymmetricCorePoint δ S x) {z : E}
    (hz : z ∈ S) : IsSymmetricCorePoint (δ / 2) S (x + (δ / 4) • (z - x)) := by
  intro w hw c hc
  have hc' := abs_le.1 hc
  have h1 : x + ((δ / 2) * (1 - c)) • (z - x) ∈ S := by
    refine hx z hz _ ?_
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : x + (2 * c) • (w - x) ∈ S := by
    refine hx w hw _ ?_
    rw [abs_mul, abs_two]
    linarith
  have h := hS h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  convert h using 1
  module

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem homothety_image_eq_preimage (x : E) {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    AffineMap.homothety x c '' S = AffineMap.homothety x c⁻¹ ⁻¹' S := by
  ext y
  simp only [mem_image, mem_preimage, homothety_apply_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    convert hz using 1
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul, add_sub_cancel]
  · intro hy
    refine ⟨_, hy, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]

theorem measurableSet_homothety_image (x : E) {c : ℝ} (hc : c ≠ 0) {S : Set E}
    (hS : MeasurableSet S) : MeasurableSet (AffineMap.homothety x c '' S) := by
  rw [homothety_image_eq_preimage x hc]
  exact hS.preimage (AffineMap.homothety x c⁻¹).continuous_of_finiteDimensional.measurable

/-- **Upper bound by the local `L_p` mass.** Let `μ` be an additive Haar measure on a
finite-dimensional real normed space of dimension `n`, `S` convex, `x` a symmetric core point of
`S` with ratio `δ ≥ 0`, `g` convex on `S` and `p > 0`. Then
`g(x)₊^p · δ^n μ(S) ≤ 2 ∫_S |g|^p dμ`. Here `g` need not be measurable (lower integral). This is
the upper half of the bound used in Kur, Gao, Guntuboyina and Sen (2024), Supplement, Lemma B.6
(p. 18), "on `Ω₀`, each function in `C_p(Ω, t)` is uniformly bounded by a constant multiple of
`t`", with the core `x ± δ(S − x) ⊆ S` in place of the shrunken slabs of `Ω₀`. -/
theorem ofReal_rpow_mul_measure_le_lintegral {S : Set E} (hS : Convex ℝ S) {δ : ℝ}
    (hδ : 0 ≤ δ) {x : E} (hx : IsSymmetricCorePoint δ S x) {g : E → ℝ} (hg : ConvexOn ℝ S g)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (g x) ^ p * (ENNReal.ofReal (δ ^ finrank ℝ E) * μ S) ≤
      2 * ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by
  classical
  rcases le_or_gt (g x) 0 with hgx | hgx
  · rw [ENNReal.ofReal_of_nonpos hgx, ENNReal.zero_rpow_of_pos hp, zero_mul]
    exact zero_le
  set U := {y | y ∈ interior S ∧ g y < g x} with hUdef
  have hUc : Convex ℝ U := (hg.subset interior_subset hS.interior).convex_lt (g x)
  have hUo : IsOpen U :=
    (hg.continuousOn_interior).isOpen_inter_preimage isOpen_interior isOpen_Iio
  have hxU : x ∉ U := fun h => lt_irrefl _ h.2
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hUc hUo hxU
  set H := {y | φ x ≤ φ y} with hHdef
  set Hm := {y | φ y ≤ φ x} with hHmdef
  have hHm : MeasurableSet H := measurableSet_le measurable_const φ.continuous.measurable
  have hge : ∀ y ∈ interior S ∩ H, g x ≤ g y := by
    rintro y ⟨hyS, hyH⟩
    by_contra h
    push Not at h
    exact absurd hyH (not_le.2 (hφ y ⟨hyS, h⟩))
  set A := AffineMap.homothety x δ '' S
  set A' := AffineMap.homothety x (-δ) '' S
  have hAS : A ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    rw [homothety_apply_eq_add]
    exact hx z hz δ (by rw [abs_of_nonneg hδ])
  have hA'S : A' ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    rw [homothety_apply_eq_add]
    exact hx z hz (-δ) (by rw [abs_neg, abs_of_nonneg hδ])
  have hμA : μ A = ENNReal.ofReal (δ ^ finrank ℝ E) * μ S := by
    rw [Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg hδ _)]
  -- the reflection through `x` maps `A ∩ Hm` into `A' ∩ H`
  set ρ := AffineMap.homothety x (-1 : ℝ)
  have hρ : ρ '' (A ∩ Hm) ⊆ A' ∩ H := by
    rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, hyH⟩, rfl⟩
    refine ⟨⟨z, hz, ?_⟩, ?_⟩
    · simp only [ρ, homothety_apply_eq_add]
      module
    · simp only [hHmdef, mem_ofPred_eq] at hyH
      simp only [hHdef, mem_ofPred_eq, ρ, homothety_apply_eq_add, map_add, map_smul, map_sub,
        smul_eq_mul] at hyH ⊢
      nlinarith
  have hμρ : μ (A ∩ Hm) ≤ μ (A' ∩ H) := by
    have h := Measure.addHaar_image_homothety μ x (-1 : ℝ) (A ∩ Hm)
    rw [neg_one_pow_eq_pow_mod_two, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one,
      one_mul] at h
    rw [← h]
    exact measure_mono hρ
  have hμA2 : μ A ≤ 2 * μ (S ∩ H) := by
    have hsplit : A ⊆ (A ∩ H) ∪ (A ∩ Hm) := by
      intro y hy
      rcases le_total (φ x) (φ y) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    calc μ A ≤ μ (A ∩ H) + μ (A ∩ Hm) := (measure_mono hsplit).trans (measure_union_le _ _)
      _ ≤ μ (S ∩ H) + μ (S ∩ H) :=
          add_le_add (measure_mono (inter_subset_inter_left _ hAS))
            (hμρ.trans (measure_mono (inter_subset_inter_left _ hA'S)))
      _ = 2 * μ (S ∩ H) := by rw [two_mul]
  have hint : μ (S ∩ H) ≤ μ (interior S ∩ H) := by
    have hsub : S ∩ H ⊆ (interior S ∩ H) ∪ frontier S := by
      rintro y ⟨hyS, hyH⟩
      have := subset_closure hyS
      rw [closure_eq_interior_union_frontier] at this
      rcases this with h | h
      · exact Or.inl ⟨h, hyH⟩
      · exact Or.inr h
    calc μ (S ∩ H) ≤ μ (interior S ∩ H) + μ (frontier S) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (interior S ∩ H) := by rw [hS.addHaar_frontier μ, add_zero]
  have hTm : MeasurableSet (interior S ∩ H) := isOpen_interior.measurableSet.inter hHm
  have hlow : ENNReal.ofReal (g x) ^ p * μ (interior S ∩ H) ≤
      ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by
    calc ENNReal.ofReal (g x) ^ p * μ (interior S ∩ H)
        = ∫⁻ y in S, (interior S ∩ H).indicator (fun _ => ENNReal.ofReal (g x) ^ p) y ∂μ := by
          rw [lintegral_indicator_const hTm, Measure.restrict_apply hTm,
            inter_eq_left.2 (inter_subset_left.trans interior_subset)]
      _ ≤ ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ interior S ∩ H
          · rw [indicator_of_mem hy, ENNReal.ofReal_rpow_of_nonneg hgx.le hp.le]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hgx.le ?_ hp.le)
            exact (hge y hy).trans (le_abs_self _)
          · rw [indicator_of_notMem hy]
            exact zero_le
  calc ENNReal.ofReal (g x) ^ p * (ENNReal.ofReal (δ ^ finrank ℝ E) * μ S)
      = ENNReal.ofReal (g x) ^ p * μ A := by rw [hμA]
    _ ≤ ENNReal.ofReal (g x) ^ p * (2 * μ (interior S ∩ H)) := by
        gcongr
        exact hμA2.trans (by gcongr)
    _ = 2 * (ENNReal.ofReal (g x) ^ p * μ (interior S ∩ H)) := by ring
    _ ≤ 2 * ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by gcongr

/-- The upper bound with a positive part on the left, as a bound for `ofReal (g x ^ p)`. -/
theorem ofReal_rpow_mul_measure_le_lintegral' {S : Set E} (hS : Convex ℝ S) {δ : ℝ}
    (hδ : 0 ≤ δ) {x : E} (hx : IsSymmetricCorePoint δ S x) {g : E → ℝ} (hg : ConvexOn ℝ S g)
    {p : ℝ} (hp : 0 < p) {b : ℝ} (hb : 0 ≤ b) (hbg : b ≤ g x) :
    ENNReal.ofReal (b ^ p * δ ^ finrank ℝ E) * μ S ≤
      2 * ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by
  refine le_trans ?_ (ofReal_rpow_mul_measure_le_lintegral μ hS hδ hx hg hp)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb _), ← ENNReal.ofReal_rpow_of_nonneg hb hp.le,
    mul_assoc]
  gcongr

/-- **Two-sided pointwise bound by the local `L_p` mass.** Let `μ` be an additive Haar measure on
a finite-dimensional real normed space of dimension `n`, `S` convex and measurable, `x` a
symmetric core point of `S` with ratio `0 < δ ≤ 1`, `g` convex on `S` and `p > 0`. Then
`|g(x)|^p μ(S) ≤ 2 · 4^p (8/δ)^n ∫_S |g|^p dμ`, that is,
`|g(x)| ≤ (2 · 4^p (8/δ)^n)^{1/p} (μ(S)^{−1} ∫_S |g|^p dμ)^{1/p}`. This is the uniform bound
behind Kur, Gao, Guntuboyina and Sen (2024), Supplement, Lemma B.6 (p. 18), with a constant that
depends only on `n`, `p` and `δ`, not on the shape of `S`; `g` need not be measurable. -/
theorem abs_rpow_mul_measure_le_lintegral {S : Set E} (hS : Convex ℝ S) (hSm : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : E} (hx : IsSymmetricCorePoint δ S x) {g : E → ℝ}
    (hg : ConvexOn ℝ S g) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (|g x| ^ p) * μ S ≤
      ENNReal.ofReal (2 * 4 ^ p * (8 / δ) ^ finrank ℝ E) *
        ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ := by
  classical
  set n := finrank ℝ E
  set I := ∫⁻ y in S, ENNReal.ofReal (|g y| ^ p) ∂μ
  rcases S.eq_empty_or_nonempty with hSe | ⟨z₀, hz₀⟩
  · simp [hSe]
  have hxS : x ∈ S := by simpa using hx z₀ hz₀ 0 (by simp [hδ.le])
  set c₀ : ℝ := (δ / 8) ^ n / 4 ^ p
  have hc₀ : 0 < c₀ := by positivity
  have hκ : 2 * 4 ^ p * (8 / δ) ^ n = 2 / c₀ := by
    simp only [c₀, div_pow]
    field_simp
  -- it suffices to prove `|g x|^p c₀ μ(S) ≤ 2 I`
  suffices h : ENNReal.ofReal (|g x| ^ p * c₀) * μ S ≤ 2 * I by
    rw [hκ]
    have key : ENNReal.ofReal (2 / c₀) * 2⁻¹ * ENNReal.ofReal c₀ = 1 := by
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [show 2 / c₀ * 2⁻¹ * c₀ = 1 by field_simp, ENNReal.ofReal_one]
    calc ENNReal.ofReal (|g x| ^ p) * μ S
        = (ENNReal.ofReal (2 / c₀) * 2⁻¹ * ENNReal.ofReal c₀) *
            (ENNReal.ofReal (|g x| ^ p) * μ S) := by rw [key, one_mul]
      _ = ENNReal.ofReal (2 / c₀) * 2⁻¹ * (ENNReal.ofReal (|g x| ^ p * c₀) * μ S) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (2 / c₀) * 2⁻¹ * (2 * I) := by gcongr
      _ = ENNReal.ofReal (2 / c₀) * I := by
          rw [mul_assoc (ENNReal.ofReal _) 2⁻¹, ← mul_assoc 2⁻¹,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rcases le_or_gt 0 (g x) with hgx | hgx
  · -- upper bound with ratio `δ`, and `c₀ ≤ δ^n`
    rw [abs_of_nonneg hgx]
    refine le_trans ?_ (ofReal_rpow_mul_measure_le_lintegral' μ hS hδ.le hx hg hp hgx le_rfl)
    gcongr
    have h4 : 1 ≤ (4 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp.le
    calc c₀ ≤ (δ / 8) ^ n := div_le_self (by positivity) h4
      _ ≤ δ ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
  -- `g x = −a < 0`
  set a := -g x with ha
  have ha0 : 0 < a := by linarith
  rw [abs_of_neg hgx, ← ha]
  by_cases hD : ∃ z ∈ S, a / 2 ≤ g (x + (δ / 4) • (z - x))
  · obtain ⟨z, hz, hgz⟩ := hD
    have hcore := hx.homothety_quarter hS hδ.le hδ1 hz
    refine le_trans ?_ (ofReal_rpow_mul_measure_le_lintegral' μ hS (by positivity) hcore hg hp
      (by positivity) hgz)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Real.div_rpow ha0.le (by norm_num)]
    have h2 : (2 : ℝ) ^ p ≤ 4 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp.le
    have h2' : (0 : ℝ) < 2 ^ p := by positivity
    have hn : (δ / 8) ^ n ≤ (δ / 2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hap : 0 ≤ a ^ p := by positivity
    simp only [c₀]
    calc a ^ p * ((δ / 8) ^ n / 4 ^ p) = a ^ p * (δ / 8) ^ n / 4 ^ p := by ring
      _ ≤ a ^ p * (δ / 2) ^ n / 2 ^ p := by
          rw [div_le_div_iff₀ (by positivity) h2']
          exact mul_le_mul (mul_le_mul_of_nonneg_left hn hap) h2 h2'.le (by positivity)
      _ = a ^ p / 2 ^ p * (δ / 2) ^ n := by ring
  · push Not at hD
    -- on `x + (δ/8)(S − x)`, `g < −a/4`
    set D := AffineMap.homothety x (δ / 8) '' S
    have hDm : MeasurableSet D := measurableSet_homothety_image x (by positivity) hSm
    have hDS : D ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      rw [homothety_apply_eq_add]
      exact hx z hz _ (by rw [abs_of_nonneg (by positivity)]; linarith)
    have hgD : ∀ y ∈ D, a / 4 < |g y| := by
      rintro _ ⟨z, hz, rfl⟩
      have hy' : x + (δ / 4) • (z - x) ∈ S :=
        hx z hz _ (by rw [abs_of_nonneg (by positivity)]; linarith)
      have hconv := hg.2 hxS hy' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + (δ / 4) • (z - x)) =
          AffineMap.homothety x (δ / 8) z := by
        rw [homothety_apply_eq_add]
        module
      rw [heq, smul_eq_mul, smul_eq_mul] at hconv
      have := hD z hz
      rw [abs_of_neg (by linarith)]
      linarith
    have hμD : μ D = ENNReal.ofReal ((δ / 8) ^ n) * μ S := by
      rw [Measure.addHaar_image_homothety, abs_of_nonneg (by positivity)]
    calc ENNReal.ofReal (a ^ p * c₀) * μ S
        = ENNReal.ofReal ((a / 4) ^ p) * μ D := by
          rw [hμD, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          simp only [c₀]
          rw [Real.div_rpow ha0.le (by norm_num)]
          field_simp
      _ = ∫⁻ y in S, D.indicator (fun _ => ENNReal.ofReal ((a / 4) ^ p)) y ∂μ := by
          rw [lintegral_indicator_const hDm, Measure.restrict_apply hDm, inter_eq_left.2 hDS]
      _ ≤ I := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ D
          · rw [indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (by positivity) (hgD y hy).le hp.le)
          · rw [indicator_of_notMem hy]
            exact zero_le
      _ ≤ 2 * I := le_mul_of_one_le_left zero_le one_le_two

end EmpiricalProcess.ConvexRegression
