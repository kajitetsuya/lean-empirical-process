/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Orlicz

/-!
# The finite-maximum inequality

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Lemma 2.2.2 (Finite maximum), p. 146: if `ψ` is a Young function with
`limsup_{x, y → ∞} ψ(x) ψ(y) / ψ(c x y) < ∞` for some `c`, then there is a constant `K`
depending only on `ψ` such that `‖max_{i ≤ m} Xᵢ‖_ψ ≤ K ψ⁻¹(m) max_i ‖Xᵢ‖_ψ` for any random
variables `X₁, …, Xₘ`.

## Proof

The book first treats a normalized `ψ` (with `ψ(x) ψ(y) ≤ ψ(c x y)` for `x, y ≥ 1` and
`ψ(1) ≤ 1/2`) and reduces the general case to it by the rescaling `φ(x) = σ ψ(τ x)`
(Problem 2.2.3). Here the rescaling is built into the pointwise inequality instead: with
`ψ(x) ψ(y) ≤ M ψ(c x y)` for `x, y ≥ x₀`, and `a ≥ max(1, 2 ψ(x₀))`,
`ψ(t / (a c y)) ≤ (M / ψ(y)) ψ(t) + 1/2` for `t ≥ 0`, `y ≥ x₀`
(`IsYoung.le_div_mul_add_half`). Taking `t = Yᵢ / C` for any `C` strictly above `max ‖Yᵢ‖_ψ`
(so that variables of norm `0` need no special treatment), bounding the maximum by the sum, and
taking `y = L x` with `x > ψ⁻¹(m)` and `L ≥ 2 M` gives `‖max Yᵢ‖_ψ ≤ a c L x C`; letting
`x ↓ ψ⁻¹(m)` and `C ↓ max ‖Yᵢ‖_ψ` gives the claim with `K = a c L`.

## Main results

* `IsYoung.orliczNormENN_finsetSup_le`: the core estimate, for one admissible `C` and one `y`.
* `IsYoung.exists_finiteMaxBound`: Lemma 2.2.2, in the form `FiniteMaxBound ψ K μ` for every
  probability measure `μ`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

/-- The pointwise inequality behind Lemma 2.2.2 (p. 146), with the rescaling of Problem 2.2.3
built in. If `ψ(u) ψ(y) ≤ M ψ(c u y)` for all `u ≥ x₀`, then for `t ≥ 0` and
`a ≥ max(1, 2 ψ(x₀))`, `ψ(t / (a c y)) ≤ (M / ψ(y)) ψ(t) + 1/2`. -/
theorem le_div_mul_add_half {c M x₀ a y : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hx₀ : 0 ≤ x₀)
    (hgrowth : ∀ u, x₀ ≤ u → ψ u * ψ y ≤ M * ψ (c * u * y)) (hy0 : 0 < y) (hψy : 0 < ψ y)
    (ha1 : 1 ≤ a) (ha : 2 * ψ x₀ ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    ψ (t / (a * c * y)) ≤ M / ψ y * ψ t + 1 / 2 := by
  have hcy : 0 < c * y := mul_pos hc hy0
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
  have hu0 : 0 ≤ t / (c * y) := div_nonneg ht hcy.le
  have hB : 0 ≤ M / ψ y * ψ t := mul_nonneg (div_nonneg hM hψy.le) (hψ.nonneg ht)
  have h1 : ψ (t / (c * y)) ≤ M / ψ y * ψ t + ψ x₀ := by
    by_cases h : x₀ ≤ t / (c * y)
    · have hg := hgrowth _ h
      have he : c * (t / (c * y)) * y = t := by field_simp
      rw [he] at hg
      have : ψ (t / (c * y)) ≤ M / ψ y * ψ t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hψy]
        exact hg
      linarith [hψ.nonneg hx₀]
    · have : ψ (t / (c * y)) ≤ ψ x₀ := hψ.mono hu0 (le_of_not_ge h)
      linarith
  have he : t / (a * c * y) = a⁻¹ * (t / (c * y)) := by
    field_simp
  have hinv0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha0.le
  have hinv1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  rw [he]
  have h2 := hψ.le_mul_self hinv0 hinv1 hu0
  have h3 : a⁻¹ * ψ x₀ ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ ha0]
    linarith
  have h4 : a⁻¹ * (M / ψ y * ψ t) ≤ M / ψ y * ψ t := by
    calc a⁻¹ * (M / ψ y * ψ t) ≤ 1 * (M / ψ y * ψ t) :=
          mul_le_mul_of_nonneg_right hinv1 hB
      _ = M / ψ y * ψ t := one_mul _
  calc ψ (a⁻¹ * (t / (c * y))) ≤ a⁻¹ * ψ (t / (c * y)) := h2
    _ ≤ a⁻¹ * (M / ψ y * ψ t + ψ x₀) := mul_le_mul_of_nonneg_left h1 hinv0
    _ = a⁻¹ * (M / ψ y * ψ t) + a⁻¹ * ψ x₀ := mul_add _ _ _
    _ ≤ M / ψ y * ψ t + 1 / 2 := add_le_add h4 h3

/-- The pointwise inequality behind Lemma 2.2.2 (p. 146) on `[0, ∞]`, for `t / C` in place of
`t` (Problem 2.2.3 for the rescaling): `ψ(t / (C a c y)) ≤ (M / ψ(y)) ψ(t / C) + 1/2`. -/
theorem youngExt_div_le {c M x₀ a y : ℝ} (hc : 0 < c) (hM : 0 < M) (hx₀ : 0 ≤ x₀)
    (hgrowth : ∀ u, x₀ ≤ u → ψ u * ψ y ≤ M * ψ (c * u * y)) (hy0 : 0 < y) (hψy : 0 < ψ y)
    (ha1 : 1 ≤ a) (ha : 2 * ψ x₀ ≤ a) {C : ℝ≥0} (hC : 0 < C) (t : ℝ≥0∞) :
    youngExt ψ (t / ((C : ℝ≥0∞) * ENNReal.ofReal (a * c * y))) ≤
      ENNReal.ofReal (M / ψ y) * youngExt ψ (t / C) + ENNReal.ofReal (1 / 2) := by
  have hD : 0 < a * c * y := mul_pos (mul_pos (lt_of_lt_of_le one_pos ha1) hc) hy0
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hk : ENNReal.ofReal (M / ψ y) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hM hψy)).ne'
  by_cases ht : t = ⊤
  · subst ht
    rw [ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, youngExt_top, ENNReal.mul_top hk]
    simp
  have hCD : (C : ℝ≥0∞) * ENNReal.ofReal (a * c * y) ≠ 0 :=
    mul_ne_zero hC0 (ENNReal.ofReal_pos.2 hD).ne'
  have h1 : t / ((C : ℝ≥0∞) * ENNReal.ofReal (a * c * y)) ≠ ⊤ := ENNReal.div_ne_top ht hCD
  have h2 : t / (C : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ht hC0
  rw [youngExt_of_ne_top ψ h1, youngExt_of_ne_top ψ h2, ← ENNReal.ofReal_mul (div_pos hM hψy).le,
    ← ENNReal.ofReal_add (mul_nonneg (div_pos hM hψy).le (hψ.nonneg ENNReal.toReal_nonneg))
      (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have he : (t / ((C : ℝ≥0∞) * ENNReal.ofReal (a * c * y))).toReal =
      (t / (C : ℝ≥0∞)).toReal / (a * c * y) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hD.le, div_div]
  rw [he]
  exact hψ.le_div_mul_add_half hc hM.le hx₀ hgrowth hy0 hψy ha1 ha ENNReal.toReal_nonneg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The core estimate of Lemma 2.2.2 (p. 146), for one admissible constant `C` and one `y`:
if `ψ(u) ψ(y) ≤ M ψ(c u y)` for all `u ≥ x₀`, `a ≥ max(1, 2 ψ(x₀))`, `ψ(y) ≥ 2 M m`, and `C`
lies strictly above the Orlicz norms of the `m` variables, then the maximum has Orlicz norm at
most `C a c y`. The factor `a` plays the role of the rescaling of Problem 2.2.3. -/
theorem orliczNormENN_finsetSup_le [IsProbabilityMeasure μ] {c M x₀ a y : ℝ} (hc : 0 < c)
    (hM : 0 < M) (hx₀ : 0 ≤ x₀) (hgrowth : ∀ u, x₀ ≤ u → ψ u * ψ y ≤ M * ψ (c * u * y))
    (hy0 : 0 < y) (hψy : 0 < ψ y) (ha1 : 1 ≤ a) (ha : 2 * ψ x₀ ≤ a)
    {s : Finset (Ω → ℝ≥0∞)} (hne : s.Nonempty) (hs : ∀ Y ∈ s, AEMeasurable Y μ)
    (hm : 2 * M * s.card ≤ ψ y) {C : ℝ≥0} (hC : (s.sup fun Y => orliczNormENN ψ Y μ) < C) :
    orliczNormENN ψ (fun ω => s.sup fun Y => Y ω) μ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (a * c * y) := by
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  have hD : 0 < a * c * y := mul_pos (mul_pos (lt_of_lt_of_le one_pos ha1) hc) hy0
  set k : ℝ≥0∞ := ENNReal.ofReal (M / ψ y) with hk
  set E : ℝ≥0 := C * (a * c * y).toNNReal with hE
  have hE0 : 0 < E := mul_pos hC0 (Real.toNNReal_pos.2 hD)
  have hEc : (E : ℝ≥0∞) = (C : ℝ≥0∞) * ENNReal.ofReal (a * c * y) := by
    rw [hE, ENNReal.coe_mul]
    rfl
  rw [← hEc]
  refine orliczNormENN_le hE0 ?_
  -- pointwise: the maximum is bounded by the sum
  have hpt : ∀ ω, youngExt ψ ((s.sup fun Y => Y ω) / E) ≤
      k * ∑ Y ∈ s, youngExt ψ (Y ω / C) + ENNReal.ofReal (1 / 2) := by
    intro ω
    obtain ⟨Y₀, hY₀, hsup⟩ := Finset.exists_mem_eq_sup s hne fun Y => Y ω
    rw [hsup, hEc]
    refine (hψ.youngExt_div_le hc hM hx₀ hgrowth hy0 hψy ha1 ha hC0 (Y₀ ω)).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun Y => youngExt ψ (Y ω / C)) (fun _ _ => zero_le) hY₀
  have hint : ∀ Y ∈ s, ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ ≤ 1 := fun Y hY =>
    hψ.lintegral_le_one_of_lt (lt_of_le_of_lt (Finset.le_sup (f := fun Y => orliczNormENN ψ Y μ)
      hY) hC)
  have hkm : k * (s.card : ℝ≥0∞) + ENNReal.ofReal (1 / 2) ≤ 1 := by
    rw [hk, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_pos hM hψy).le,
      ← ENNReal.ofReal_add (mul_nonneg (div_pos hM hψy).le (Nat.cast_nonneg _)) (by norm_num),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : M / ψ y * s.card ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hψy]
      linarith
    linarith
  calc ∫⁻ ω, youngExt ψ ((s.sup fun Y => Y ω) / E) ∂μ
      ≤ ∫⁻ ω, k * ∑ Y ∈ s, youngExt ψ (Y ω / C) + ENNReal.ofReal (1 / 2) ∂μ := lintegral_mono hpt
    _ = k * ∑ Y ∈ s, ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ + ENNReal.ofReal (1 / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' s (f := fun Y ω => youngExt ψ (Y ω / C)) fun Y hY =>
            hψ.measurable_youngExt.comp_aemeasurable ((hs Y hY).div_const _)]
    _ ≤ k * ∑ _Y ∈ s, (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) := by
        gcongr with Y hY
        exact hint Y hY
    _ = k * (s.card : ℝ≥0∞) + ENNReal.ofReal (1 / 2) := by simp
    _ ≤ 1 := hkm

/-- **Lemma 2.2.2 (Finite maximum)**, van der Vaart and Wellner (2023), p. 146. If `ψ` is a Young
function satisfying the growth condition `limsup_{x, y → ∞} ψ(x) ψ(y) / ψ(c x y) < ∞`, then there
is a constant `K` depending only on `ψ` such that, for every probability measure and every finite
set of `m` (a.e.-measurable, `[0, ∞]`-valued) variables, `‖max Yᵢ‖_ψ ≤ K ψ⁻¹(m) max ‖Yᵢ‖_ψ`.

The book's hypotheses "convex, nondecreasing, nonzero, `ψ(0) = 0`" are `IsYoung ψ` (monotonicity
is automatic, `IsYoung.monotoneOn`). The reduction of the book's proof to a normalized `ψ` by the
rescaling `φ(x) = σ ψ(τ x)` of Problem 2.2.3 is replaced by the factor `a` in
`IsYoung.orliczNormENN_finsetSup_le`, and the inequality `ψ⁻¹(2m) ≤ 2 ψ⁻¹(m)` by the convexity
bound `ψ(L x) ≥ L ψ(x)` for `L ≥ 1`. Variables of Orlicz norm `0` or `∞` need no special
treatment, and the maximum need not be measurable. -/
theorem exists_finiteMaxBound (hg : GrowthCondition ψ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      FiniteMaxBound ψ K μ := by
  obtain ⟨c, hc, M, x₀, hg⟩ := hg
  set M' : ℝ := max M 1 with hM'
  set x₁ : ℝ := max x₀ 1 with hx₁
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx₁0 : 0 ≤ x₁ := zero_le_one.trans (le_max_right _ _)
  have hg' : ∀ u y, x₁ ≤ u → x₁ ≤ y → ψ u * ψ y ≤ M' * ψ (c * u * y) := by
    intro u y hu hy
    have hu0 : 0 ≤ u := hx₁0.trans hu
    have hy0 : 0 ≤ y := hx₁0.trans hy
    calc ψ u * ψ y ≤ M * ψ (c * u * y) :=
          hg u y ((le_max_left _ _).trans hu) ((le_max_left _ _).trans hy)
      _ ≤ M' * ψ (c * u * y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ.nonneg (by positivity))
  have hψ1 : 0 ≤ ψ 1 := hψ.nonneg zero_le_one
  set δ : ℝ := 1 / (ψ 1 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    linarith
  have hψδ : ψ δ ≤ 1 := by
    have := hψ.le_mul_self hδ0.le hδ1 zero_le_one
    rw [mul_one] at this
    refine this.trans ?_
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  set L : ℝ := max (max (2 * M') (x₁ / δ)) 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hLM : 2 * M' ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hLx : x₁ / δ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  set a : ℝ := max 1 (2 * ψ x₁) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha2 : 2 * ψ x₁ ≤ a := le_max_right _ _
  have hK0 : 0 < a * c * L := mul_pos (mul_pos (lt_of_lt_of_le one_pos ha1) hc) hL0
  set K : ℝ≥0 := (a * c * L).toNNReal with hK
  have hK' : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 hK0).ne'
  refine ⟨K, fun {Ω} _ μ _ s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sup_empty, bot_eq_zero]
    rw [hψ.orliczNormENN_zero]
    exact zero_le
  have hm1 : 1 ≤ s.card := Finset.card_pos.2 hne
  set v : ℝ≥0∞ := youngInv ψ s.card with hv
  have hvδ : ENNReal.ofReal δ ≤ v := by
    refine le_youngInv ?_
    rw [youngExt_coe, Real.coe_toNNReal _ hδ0.le]
    calc ENNReal.ofReal (ψ δ) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hψδ
      _ = 1 := ENNReal.ofReal_one
      _ ≤ s.card := by exact_mod_cast hm1
  have hv0 : v ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ0) hvδ).ne'
  have hvtop : v ≠ ⊤ := by
    obtain ⟨R, hR⟩ :=
      (hψ.tendsto_atTop.eventually_gt_atTop (s.card : ℝ)).exists_forall_of_atTop
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R))
      (youngInv_le_iff.2 fun x hx => ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hRx => ?_)
    have h1 := hR x hRx.le
    rw [youngExt_coe, ← ENNReal.ofReal_natCast] at hx
    have := (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 hx
    linarith
  have hgt : ∀ x : ℝ≥0, v < x → (s.card : ℝ) < ψ x := by
    intro x hx
    refine lt_of_not_ge fun h => ?_
    have : youngExt ψ x ≤ s.card := by
      rw [youngExt_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h
    exact absurd (le_youngInv this) (not_le.2 hx)
  -- the estimate for one `x > ψ⁻¹(m)` and one `C > max ‖Yᵢ‖_ψ`
  have hmain : ∀ x : ℝ≥0, v < x → ∀ C : ℝ≥0, (s.sup fun Y => orliczNormENN ψ Y μ) < C →
      orliczNormENN ψ (fun ω => s.sup fun Y => Y ω) μ ≤ (K : ℝ≥0∞) * x * C := by
    intro x hx C hC
    have hδx : δ ≤ x := by
      have : ENNReal.ofReal δ < ENNReal.ofReal x := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact lt_of_le_of_lt hvδ hx
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0.le).1 this).le
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hδ0 hδx
    have hy0 : 0 < L * x := mul_pos hL0 hx0
    have hyx : x₁ ≤ L * x :=
      calc x₁ = x₁ / δ * δ := by field_simp
        _ ≤ L * x := mul_le_mul hLx hδx hδ0.le hL0.le
    have hψx := hgt x hx
    have hLψ : L * ψ x ≤ ψ (L * x) := by
      have := hψ.le_mul_self (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1) hy0.le
      rw [← mul_assoc, inv_mul_cancel₀ hL0.ne', one_mul] at this
      calc L * ψ x ≤ L * (L⁻¹ * ψ (L * x)) := mul_le_mul_of_nonneg_left this hL0.le
        _ = ψ (L * x) := by field_simp
    have hm1' : (1 : ℝ) ≤ s.card := by exact_mod_cast hm1
    have hψy : 0 < ψ (L * x) := by nlinarith
    have hmy : 2 * M' * s.card ≤ ψ (L * x) := by nlinarith
    refine (hψ.orliczNormENN_finsetSup_le hc hM'0 hx₁0 (fun u hu => hg' u (L * x) hu hyx) hy0
      hψy ha1 ha2 hne hs hmy hC).trans (le_of_eq ?_)
    rw [show a * c * (L * x) = (a * c * L) * x by ring, ENNReal.ofReal_mul hK0.le,
      ENNReal.ofReal_coe_nnreal, mul_comm]
    rfl
  refine ENNReal.le_mul_of_forall_lt (Or.inl (mul_ne_zero hK' hv0))
    (Or.inl (ENNReal.mul_ne_top ENNReal.coe_ne_top hvtop)) fun A hA B hB => ?_
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top (ne_of_gt (lt_of_le_of_lt zero_le hA))]
    exact le_top
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.top_mul (ne_of_gt (lt_of_le_of_lt zero_le hB))]
    exact le_top
  lift B to ℝ≥0 using hBt
  have hvA : v < A / K := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hK') (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact hA
  obtain ⟨x, hx1, hx2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hvA
  have hKx : (K : ℝ≥0∞) * x ≤ A := (ENNReal.mul_lt_of_lt_div' hx2).le
  calc orliczNormENN ψ (fun ω => s.sup fun Y => Y ω) μ ≤ (K : ℝ≥0∞) * x * B := hmain x hx1 B hB
    _ ≤ A * B := by gcongr

end IsYoung

end EmpiricalProcess
