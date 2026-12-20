/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.TalagrandForms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.UniformOn

/-!
# Tail bounds for `‖𝔾ₙ‖_F` from the Bousquet–Talagrand inequality

van der Vaart and Wellner (2023), §2.14.6 (printed pp. 346–350): **Theorem 2.14.38** (p. 349) and
**Lemma 2.14.40** (p. 350), the results of that section that follow from Theorem 2.15.5, for
pointwise separable classes.

## Main results

* `TailBounds.mul_one_add_log_div_three_le_bennettH`: `h(1 + u) ≥ u log(eu)/3` for `u ≥ 1`
  (used in the proof of Theorem 2.14.38, p. 349); `sq_div_le_bennettH_one_add`:
  `h(1 + u) ≥ u²/(2(1 + u/3))` for `u ≥ 0` (from (2.15.6)).
* `TailBounds.isPointwiseSeparable_union_neg`: `F ∪ (−F)` is pointwise separable through
  `G ∪ (−G)` when `F` is through `G`.
* `TailBounds.measure_iSup_abs_empProc_ge_le_of_pointwiseSeparable`: the second assertion of
  **Theorem 2.15.5** (the norm `‖𝔾ₙ‖_F`) for pointwise separable classes.
* `TailBounds.measure_four_mul_lt_iSup_abs_empProc_le`,
  `TailBounds.measure_four_mul_lt_iSup_abs_empProc_le_log`: **Theorem 2.14.38**, the two ranges
  of `t`.
* `TailBounds.smallVarianceConst`, `TailBounds.measure_lt_iSup_abs_empProc_le_exp`:
  **Lemma 2.14.40** with the explicit constant `σ₀² = e^{−65}/400`.

## Deviations from the book (the library's own)

* The book assumes `0 ≤ f ≤ 1`; the proofs use only `|f − Pf| ≤ 1`, which is the hypothesis here.
* `σ²_F` may be replaced by any `σ² ≥ sup_F Var f` (with `σ² ≥ 0`); the bounds then hold with
  `σ²` in place of `σ²_F`.
* `n ≥ 1` is assumed (for `n = 0` the empirical process vanishes).
* In Lemma 2.14.40 the universal constant is explicit, `σ₀² = e^{−65}/400`; the book only asserts
  its existence. Its proof (as the book's) uses the Bernstein form (2.15.8) for
  `t ≤ 3ε√n` (here `ε = 1/200`) and the logarithmic growth of `h` for larger `t`.
* Pointwise separability is the library's `IsPointwiseSeparable` (§2.3.3, p. 180): `‖𝔾ₙ‖_F` agrees
  `Pⁿ`-almost surely with the measurable `‖𝔾ₙ‖_G` for a countable `G ⊆ F`, so `E‖𝔾ₙ‖_F` is an
  ordinary integral and `Pⁿ` is applied to the possibly nonmeasurable event as an outer measure.

## Non-vacuity

Theorem 2.14.38 applies to a single indicator function (`example` at the end of the file).
Lemma 2.14.40 applies, already for `n = 1`, to the single function `f = ±σ₀²` under the uniform
law on `Bool` (`Var f = σ₀⁴ ≤ σ₀²`, `μ₁ = σ₀²`), giving `exp(−11t²) < 1` for `t ≥ 2σ₀²`
(`measure_lt_iSup_abs_empProc_le_exp_twoPoint`).

## A misprint in the book

In the proof of Theorem 2.14.37 (p. 355), "Combination of Lemma 2.14.41 and (2.14.25)" should
read (2.14.27), the entropy condition assumed in that theorem.
-/

namespace EmpiricalProcess.TailBounds

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open EmpiricalProcess.TalagrandProof EmpiricalProcess.TalagrandForms
open scoped ENNReal

/-! ### Two inequalities for `h(t) = t(log t − 1) + 1` -/

/-- `h(1 + u) ≥ u log(eu)/3 = u(1 + log u)/3` for `u ≥ 1` (p. 349, proof of Theorem 2.14.38). -/
theorem mul_one_add_log_div_three_le_bennettH {u : ℝ} (hu : 1 ≤ u) :
    u * (1 + log u) / 3 ≤ Talagrand.bennettH (1 + u) := by
  let k : ℝ → ℝ := fun x => (1 + x) * (log (1 + x) - 1) + 1 - x * (1 + log x) / 3
  let k' : ℝ → ℝ := fun x => 1 * (log (1 + x) - 1) + (1 + x) * (1 / (1 + x)) -
    (1 * (1 + log x) + x * x⁻¹) / 3
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt k (k' x) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x :=
      h1.log (by positivity)
    have h3 : HasDerivAt (fun y : ℝ => 1 + log y) x⁻¹ x := (hasDerivAt_log hx.ne').const_add 1
    exact (((h1.mul (h2.sub_const 1)).add_const 1).sub (((hasDerivAt_id x).mul h3).div_const 3))
  have hk'eq : ∀ x : ℝ, 0 < x → k' x = log (1 + x) - (2 + log x) / 3 := fun x hx => by
    simp only [k']; field_simp; ring
  -- `exp 2 ≤ 8`
  have he2 : exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hk'nn : ∀ x : ℝ, 1 ≤ x → 0 ≤ k' x := fun x hx => by
    rw [hk'eq x (by linarith)]
    have hx0 : 0 < x := by linarith
    have hq : (0 : ℝ) ≤ x ^ 2 + 4 * x - 1 := by nlinarith
    have hpoly : 8 * x ≤ (1 + x) ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hx) hq]
    have hlog : 2 ≤ log ((1 + x) ^ 3 / x) := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) (by
        rw [le_div_iff₀ hx0]; nlinarith)
    rw [Real.log_div (by positivity) hx0.ne', Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hmono : MonotoneOn k (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (f' := k') ?_ ?_ ?_
    · exact fun x hx => (hderiv x (by simp at hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (by simp at hx; linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hk'nn x (le_of_lt hx)
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only [k] at this
  norm_num at this
  have h2 := Real.log_two_gt_d9
  unfold Talagrand.bennettH
  linarith

/-- `h(1 + u) ≥ u²/(2(1 + u/3))` for `u ≥ 0`, i.e. `h(1 + u) ≥ 9h₀(u/3)` ((2.15.6), p. 367). -/
theorem sq_div_le_bennettH_one_add {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ Talagrand.bennettH (1 + u) := by
  have h1 := Talagrand.nine_mul_bennettH1_le (y := u / 3) (by positivity)
  have h0 := Talagrand.bennettH0_le_bennettH1 (y := u / 3) (by positivity)
  rw [show 1 + 3 * (u / 3) = 1 + u by ring] at h1
  have : u ^ 2 / (2 * (1 + u / 3)) = 9 * Talagrand.bennettH0 (u / 3) := by
    unfold Talagrand.bennettH0; field_simp; ring
  rw [this]; linarith

/-! ### Theorem 2.15.5 for the norm over a pointwise separable class -/

section Separable

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- If `F` is pointwise separable through `G`, then `F ∪ (−F)` is pointwise separable through
`G ∪ (−G)`. -/
theorem isPointwiseSeparable_union_neg {F G : Set (𝒳 → ℝ)} (hFG : IsPointwiseSeparable P F G) :
    IsPointwiseSeparable P (F ∪ (fun f x => -f x) '' F) (G ∪ (fun f x => -f x) '' G) := by
  obtain ⟨hGF, hGc, hN⟩ := hFG
  refine ⟨union_subset_union hGF (image_mono hGF), hGc.union (hGc.image _), fun n => ?_⟩
  obtain ⟨N, hN0, hNy⟩ := hN n
  refine ⟨N, hN0, fun y hy f hf => ?_⟩
  rcases hf with hf | ⟨f, hf, rfl⟩
  · obtain ⟨g, hg, h2, h3⟩ := hNy y hy f hf
    exact ⟨g, fun m => Or.inl (hg m), h2, h3⟩
  · obtain ⟨g, hg, h2, h3⟩ := hNy y hy f hf
    refine ⟨fun m x => -g m x, fun m => Or.inr ⟨g m, hg m, rfl⟩, ?_, fun i => (h3 i).neg⟩
    have : ∀ m, eLpNorm ((fun x => -g m x) - fun x => -f x) 2 P = eLpNorm (g m - f) 2 P :=
      fun m => by
        rw [show ((fun x => -g m x) - fun x => -f x) = -(g m - f) by
          ext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring, eLpNorm_neg]
    simpa only [this] using h2

/-- **Theorem 2.15.5**, second assertion (p. 366), for a class `F` pointwise separable through a
countable `G ⊆ F` (the book: countable classes): if `|f − Pf| ≤ b` on `F` (`b > 0`; book: `b = 1`),
`Var f ≤ σ²` on `F`, `w > 0` and `w ≥ σ² + 2b n^{−1/2} E‖𝔾ₙ‖_F`, then for `t ≥ 0`,
`Pⁿ(‖𝔾ₙ‖_F ≥ E‖𝔾ₙ‖_F + t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))`. Proof: the first assertion for
the pointwise separable class `F ∪ (−F)`. -/
theorem measure_iSup_abs_empProc_ge_le_of_pointwiseSeparable (F G : Set (𝒳 → ℝ))
    (hFG : IsPointwiseSeparable P F G) (hFm : ∀ f ∈ F, Measurable f) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w)))) := by
  have hGF := hFG.1
  have hGc := hFG.2.1
  have hGb : ∀ g ∈ G, ∀ x, |g x - ∫ z, g z ∂P| ≤ b := fun g hg => hFb g (hGF hg)
  have hZF : ∀ y : Fin n → 𝒳, (⨆ g : ↥(F ∪ (fun f x => -f x) '' F),
      empProc P (g : 𝒳 → ℝ) y) = ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| :=
    iSup_union_neg_eq hFb
  have hZG : ∀ y : Fin n → 𝒳, (⨆ g : ↥(G ∪ (fun f x => -f x) '' G),
      empProc P (g : 𝒳 → ℝ) y) = ⨆ f : G, |empProc P (f : 𝒳 → ℝ) y| :=
    iSup_union_neg_eq hGb
  have hGm' : ∀ g ∈ F ∪ (fun f x => -f x) '' F, Measurable g := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hFm g hg
    · exact (hFm f hf).neg
  have hGL2' : ∀ g ∈ F ∪ (fun f x => -f x) '' F, MemLp g 2 P := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact memLp_two_of_abs_sub_le (hFm g hg) (hFb g hg)
    · exact (memLp_two_of_abs_sub_le (hFm f hf) (hFb f hf)).neg
  have hGb' : ∀ g ∈ F ∪ (fun f x => -f x) '' F, ∀ x, g x - ∫ z, g z ∂P ≤ b := by
    rintro g (hg | ⟨f, hf, rfl⟩) x
    · exact (le_abs_self _).trans (hFb g hg x)
    · simp only; rw [integral_neg]
      have := neg_abs_le (f x - ∫ z, f z ∂P); have := hFb f hf x; linarith
  have hGv' : ∀ g ∈ F ∪ (fun f x => -f x) '' F, variance g P ≤ σ2 := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hvar g hg
    · rw [variance_fun_neg]; exact hvar f hf
  have hGint := integrable_iSup_abs_empProc (P := P) (n := n) hGc
    (fun g hg => hFm g (hGF hg)) hb.le hGb
  have h := measure_iSup_empProc_ge_le_of_pointwiseSeparable (n := n)
    (F ∪ (fun f x => -f x) '' F) (G ∪ (fun f x => -f x) '' G)
    (isPointwiseSeparable_union_neg hFG) hGm' hGL2' hb hGb' hGv'
    (by simp only [hZG]; exact hGint) hw (by simp only [hZF]; exact hwn) ht
  simpa only [hZF] using h

end Separable

/-! ### Theorem 2.14.38 -/

section Theorem38

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- `‖𝔾ₙ‖_F ≥ 0`. -/
theorem iSup_abs_empProc_nonneg (F : Set (𝒳 → ℝ)) (y : Fin n → 𝒳) :
    0 ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- The common step of Theorem 2.14.38 and Lemma 2.14.40: for `s ≥ 0` and `w` as in
Theorem 2.15.5 (with `b = 1`), `Pⁿ(‖𝔾ₙ‖_F ≥ μₙ + s) ≤ exp(−E)` for every `E` below the exponent
`nw h(1 + s/(√n w))`. -/
private theorem measure_ge_le_of_exponent (F G : Set (𝒳 → ℝ)) (hFG : IsPointwiseSeparable P F G)
    (hFm : ∀ f ∈ F, Measurable f) (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ 1) {σ2 w s E : ℝ}
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) (hw : 0 < w)
    (hwn : σ2 + 2 * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (hs : 0 ≤ s) (hE : E ≤ n * w * Talagrand.bennettH (1 + s / (√n * w))) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) + s ≤
        ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤ ENNReal.ofReal (exp (-E)) := by
  have h := measure_iSup_abs_empProc_ge_le_of_pointwiseSeparable F G hFG hFm one_pos hFb hvar hw
    (by simpa using hwn) hs
  refine h.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  simp only [one_pow, div_one, one_mul] at *
  linarith

/-- **Theorem 2.14.38** (p. 349), first range: for a pointwise separable class `F` of measurable
functions with `|f − Pf| ≤ 1` (book: `0 ≤ f ≤ 1`), `σ² ≥ sup_F Var f`,
`μₙ = E‖𝔾ₙ‖_F`, `n ≥ 1` and `0 < t` with `μₙ ≤ t ≤ μₙ + σ²√n`,
`Pⁿ(‖𝔾ₙ‖_F > 4t) ≤ exp(−t²√n/(μₙ + √n σ²))`. -/
theorem measure_four_mul_lt_iSup_abs_empProc_le (F G : Set (𝒳 → ℝ))
    (hFG : IsPointwiseSeparable P F G) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ 1) {σ2 : ℝ}
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) (hn : 0 < n) {t : ℝ} (ht0 : 0 < t)
    (ht1 : ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ t)
    (ht2 : t ≤ (∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P)) +
      √n * σ2) :
    (Measure.pi fun _ : Fin n => P) {y | 4 * t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(t ^ 2 * √n /
        ((∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P)) +
          √n * σ2)))) := by
  set m := ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun y => iSup_abs_empProc_nonneg F y
  have hr : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrr : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  set D := m + √n * σ2 with hD
  have hD0 : 0 < D := by linarith
  set w := σ2 + 2 * (√n)⁻¹ * m with hw
  set a := √n * w with ha
  have ha_eq : a = D + m := by
    simp only [ha, hw, hD]; field_simp; ring
  have ha0 : 0 < a := by rw [ha_eq]; linarith
  have hw0 : 0 < w := by
    by_contra h; push Not at h; nlinarith
  set s := 4 * t - m with hs
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ s / a := div_nonneg hs0 ha0.le
  -- the exponent
  have hexp : t ^ 2 * √n / D ≤ n * w * Talagrand.bennettH (1 + s / (√n * w)) := by
    have hb := sq_div_le_bennettH_one_add hu0
    rw [← ha]
    have hnw : (n : ℝ) * w = √n * a := by
      rw [ha]; linear_combination w * hrr
    rw [hnw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    have heq : √n * a * ((s / a) ^ 2 / (2 * (1 + s / a / 3))) = 3 * √n * s ^ 2 /
        (2 * (3 * a + s)) := by field_simp
    rw [heq, div_le_div_iff₀ hD0 (by positivity)]
    have h1 : 3 * t ≤ s := by linarith
    have h2 : s ≤ 4 * t := by linarith
    have h3 : a ≤ 2 * D := by linarith
    have e1 : 9 * t ^ 2 ≤ s ^ 2 := by nlinarith
    have e2 : 3 * a + s ≤ 10 * D := by linarith
    have : 2 * t ^ 2 * (3 * a + s) ≤ 3 * s ^ 2 * D := by
      nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg t),
        mul_le_mul_of_nonneg_right e1 hD0.le, sq_nonneg t]
    nlinarith
  have hsub : {y : Fin n → 𝒳 | 4 * t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ⊆
      {y : Fin n → 𝒳 | m + s ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hs]; linarith
  exact (measure_mono hsub).trans (measure_ge_le_of_exponent F G hFG hFm hFb hvar hw0 le_rfl
    hs0 hexp)

/-- **Theorem 2.14.38** (p. 349), second range: under the hypotheses of
`measure_four_mul_lt_iSup_abs_empProc_le` and `σ² ≥ 0`, for `t ≥ μₙ + √n σ²` (and `t > 0`),
`Pⁿ(‖𝔾ₙ‖_F > 4t) ≤ exp(−t√n log(et/(μₙ + √n σ²)))`. (When `μₙ + √n σ² = 0` the right side is `1`
by Lean's convention `x/0 = 0`, `log 0 = 0`.) -/
theorem measure_four_mul_lt_iSup_abs_empProc_le_log (F G : Set (𝒳 → ℝ))
    (hFG : IsPointwiseSeparable P F G) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ 1) {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) (hn : 0 < n) {t : ℝ} (ht0 : 0 < t)
    (ht : (∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P)) +
      √n * σ2 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {y | 4 * t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(t * √n * log (exp 1 * t /
        ((∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P)) +
          √n * σ2))))) := by
  set m := ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun y => iSup_abs_empProc_nonneg F y
  have hr : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrr : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  set D := m + √n * σ2 with hD
  rcases (show 0 ≤ D by positivity).eq_or_lt with hD0 | hD0
  · -- degenerate case: the bound is `1`
    rw [← hD0, div_zero, Real.log_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  set w := σ2 + 2 * (√n)⁻¹ * m with hw
  set a := √n * w with ha
  have ha_eq : a = D + m := by
    simp only [ha, hw, hD]; field_simp; ring
  have ha0 : 0 < a := by rw [ha_eq]; linarith
  have hw0 : 0 < w := by
    by_contra h; push Not at h; nlinarith
  set s := 4 * t - m with hs
  have hmD : m ≤ D := by linarith [mul_nonneg hr.le hσ]
  have hs0 : 0 ≤ s := by linarith
  have h3t : 3 * t ≤ s := by linarith
  have ha2 : a ≤ 2 * t := by linarith
  have hu1 : 1 ≤ s / a := by rw [le_div_iff₀ ha0]; linarith
  have htD : t / D ≤ s / a := by
    rw [div_le_div_iff₀ hD0 ha0]; nlinarith
  have htD0 : 0 < t / D := div_pos ht0 hD0
  -- the exponent
  have hexp : t * √n * log (exp 1 * t / D) ≤
      n * w * Talagrand.bennettH (1 + s / (√n * w)) := by
    have hb := mul_one_add_log_div_three_le_bennettH hu1
    rw [← ha]
    have hnw : (n : ℝ) * w = √n * a := by
      rw [ha]; linear_combination w * hrr
    rw [hnw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    have heq : √n * a * (s / a * (1 + log (s / a)) / 3) = √n * s * (1 + log (s / a)) / 3 := by
      field_simp
    rw [heq, mul_div_assoc, Real.log_mul (exp_pos 1).ne' htD0.ne', Real.log_exp]
    have hlog : log (t / D) ≤ log (s / a) := Real.log_le_log htD0 htD
    have hlog0 : 0 ≤ 1 + log (s / a) := by linarith [Real.log_nonneg hu1]
    have : t * (1 + log (t / D)) ≤ s * (1 + log (s / a)) / 3 := by
      have h1 : t * (1 + log (t / D)) ≤ t * (1 + log (s / a)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h2 : t * (1 + log (s / a)) ≤ s / 3 * (1 + log (s / a)) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog0
      linarith
    calc t * √n * (1 + log (t / D)) = √n * (t * (1 + log (t / D))) := by ring
      _ ≤ √n * (s * (1 + log (s / a)) / 3) := mul_le_mul_of_nonneg_left this hr.le
      _ = √n * s * (1 + log (s / a)) / 3 := by ring
  have hsub : {y : Fin n → 𝒳 | 4 * t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ⊆
      {y : Fin n → 𝒳 | m + s ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hs]; linarith
  exact (measure_mono hsub).trans (measure_ge_le_of_exponent F G hFG hFm hFb hvar hw0 le_rfl
    hs0 hexp)

end Theorem38

/-! ### Lemma 2.14.40 -/

/-- The explicit universal constant `σ₀² = e^{−65}/400` of Lemma 2.14.40. -/
noncomputable def smallVarianceConst : ℝ := exp (-65) / 400

theorem smallVarianceConst_pos : 0 < smallVarianceConst := by
  unfold smallVarianceConst; positivity

section Lemma40

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- **Lemma 2.14.40** (uniform small variance exponential bound, p. 350), with the explicit
constant `σ₀² = smallVarianceConst = e^{−65}/400`: for a pointwise separable class `F` of
measurable functions with `|f − Pf| ≤ 1` (book: `0 ≤ f ≤ 1`), `Var f ≤ σ₀²` on `F` and
`μₙ = E‖𝔾ₙ‖_F ≤ σ₀²√n`, `Pⁿ(‖𝔾ₙ‖_F > t) ≤ exp(−11t²)` for every `t ≥ 2μₙ`. -/
theorem measure_lt_iSup_abs_empProc_le_exp (F G : Set (𝒳 → ℝ))
    (hFG : IsPointwiseSeparable P F G) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ 1)
    (hvar : ∀ f ∈ F, variance f P ≤ smallVarianceConst)
    (hμ : ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤
      smallVarianceConst * √n)
    {t : ℝ} (ht : 2 * ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|)
      ∂(Measure.pi fun _ : Fin n => P) ≤ t) :
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(11 * t ^ 2))) := by
  set m := ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) with hm
  set c := smallVarianceConst with hc
  have hc0 : 0 < c := smallVarianceConst_pos
  have hm0 : 0 ≤ m := integral_nonneg fun y => iSup_abs_empProc_nonneg F y
  have ht0 : 0 ≤ t := by linarith
  -- the event is empty for `t ≥ √n`
  have hZ : ∀ y : Fin n → 𝒳, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ≤ √n := fun y => by
    have := abs_iSup_abs_empProc_le (P := P) zero_le_one hFb y
    rw [mul_one] at this; exact (le_abs_self _).trans this
  by_cases htn : √n ≤ t
  · have : {y : Fin n → 𝒳 | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hZ y).trans htn
    rw [this, measure_empty]; exact bot_le
  push Not at htn
  rcases ht0.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  have hr : 0 < √n := lt_of_le_of_lt ht0 htn
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hr
    · exact h
  have hrr : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  set w := 3 * c with hw
  have hw0 : 0 < w := by positivity
  have hwn : c + 2 * (√n)⁻¹ * m ≤ w := by
    have : (√n)⁻¹ * m ≤ c := by
      rw [inv_mul_le_iff₀ hr]; linarith
    linarith
  set s := t - m with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : t / 2 ≤ s := by linarith
  have hs2 : s ≤ t := by linarith
  set a := √n * w with ha
  have ha0 : 0 < a := by positivity
  have hnw : (n : ℝ) * w = √n * a := by
    rw [ha]; linear_combination w * hrr
  have hexp : 11 * t ^ 2 ≤ n * w * Talagrand.bennettH (1 + s / (√n * w)) := by
    rw [← ha, hnw]
    by_cases hsmall : t ≤ 3 * (1 / 200) * √n
    · -- the Bernstein range
      have hb := sq_div_le_bennettH_one_add (div_nonneg hs0 ha0.le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
      have heq : √n * a * ((s / a) ^ 2 / (2 * (1 + s / a / 3))) = 3 * √n * s ^ 2 /
          (2 * (3 * a + s)) := by field_simp
      rw [heq, le_div_iff₀ (by positivity)]
      have hcsmall : 9 * c ≤ 1 / 1000 := by
        simp only [hc, smallVarianceConst]
        have h1 := Real.add_one_le_exp (65 : ℝ)
        have h2 : exp (-65) * exp 65 = 1 := by rw [← Real.exp_add]; norm_num
        have h3 := Real.exp_pos (-65)
        nlinarith
      have hden : 2 * (3 * a + s) ≤ 2 * √n * (9 * c + 3 * (1 / 200)) := by
        simp only [ha, hw]; nlinarith
      have hnum : 3 * √n * (t / 2) ^ 2 ≤ 3 * √n * s ^ 2 := by
        have : (t / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
        nlinarith
      have hden0 : 0 ≤ 2 * (3 * a + s) := by positivity
      calc 11 * t ^ 2 * (2 * (3 * a + s)) ≤ 11 * t ^ 2 * (2 * √n * (9 * c + 3 * (1 / 200))) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ ≤ 3 * √n * (t / 2) ^ 2 := by
            have hk : 2 * (9 * c + 3 * (1 / 200)) * 11 ≤ 3 / 4 := by linarith [hcsmall]
            have hp : 0 ≤ t ^ 2 * √n := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hk hp]
        _ ≤ 3 * √n * s ^ 2 := hnum
    · -- the logarithmic range
      push Not at hsmall
      have hu : exp 65 ≤ s / a := by
        rw [le_div_iff₀ ha0]
        simp only [ha, hw, hc, smallVarianceConst]
        have h65 : exp 65 * exp (-65) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hu1 : 1 ≤ s / a := le_trans (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 65)) hu
      have hb := mul_one_add_log_div_three_le_bennettH hu1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
      have hlog : 65 ≤ log (s / a) := by
        rw [← Real.log_exp 65]; exact Real.log_le_log (exp_pos _) hu
      have heq : √n * a * (s / a * (1 + log (s / a)) / 3) = √n * s * (1 + log (s / a)) / 3 := by
        field_simp
      rw [heq]
      calc 11 * t ^ 2 ≤ 11 * √n * t := by nlinarith
        _ ≤ √n * (t / 2) * 66 / 3 := by ring_nf; nlinarith
        _ ≤ √n * s * (1 + log (s / a)) / 3 := by
            have : (t / 2) * 66 ≤ s * (1 + log (s / a)) :=
              mul_le_mul hs1 (by linarith) (by norm_num) hs0
            have := mul_le_mul_of_nonneg_left this hr.le
            linarith
  have hsub : {y : Fin n → 𝒳 | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ⊆
      {y : Fin n → 𝒳 | m + s ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hs]; linarith
  exact (measure_mono hsub).trans (measure_ge_le_of_exponent F G hFG hFm hFb hvar hw0 hwn
    hs0 hexp)

end Lemma40

/-! ### Bridge from the book's hypothesis and non-vacuity -/

section Examples

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The book's hypothesis `0 ≤ f ≤ 1` (§2.14.6, p. 346) implies the one used here,
`|f − Pf| ≤ 1`. -/
theorem abs_sub_integral_le_one {f : 𝒳 → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (x : 𝒳) : |f x - ∫ z, f z ∂P| ≤ 1 := by
  have hi : Integrable f P := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have ha : 0 ≤ ∫ z, f z ∂P := integral_nonneg h0
  have hb : ∫ z, f z ∂P ≤ 1 :=
    (integral_mono hi (integrable_const 1) h1).trans (by simp)
  rw [abs_le]; constructor <;> linarith [h0 x, h1 x]

omit [IsProbabilityMeasure P] in
/-- A countable class is pointwise separable through itself. -/
theorem isPointwiseSeparable_self_of_countable {F : Set (𝒳 → ℝ)} (hF : F.Countable) :
    IsPointwiseSeparable P F F :=
  isPointwiseSeparable_of_forall subset_rfl hF fun f hf =>
    ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩

/-- Non-vacuity of Theorem 2.14.38: for a single indicator `f = 1{x ∈ A}` of a measurable set
(any law `P`, `σ² = Var f`), the first-range bound applies. -/
example {A : Set 𝒳} (hA : MeasurableSet A) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 < t)
    (ht1 : ∫ y, (⨆ f : ({A.indicator 1} : Set (𝒳 → ℝ)), |empProc P (f : 𝒳 → ℝ) y|)
      ∂(Measure.pi fun _ : Fin n => P) ≤ t)
    (ht2 : t ≤ (∫ y, (⨆ f : ({A.indicator 1} : Set (𝒳 → ℝ)), |empProc P (f : 𝒳 → ℝ) y|)
      ∂(Measure.pi fun _ : Fin n => P)) + √n * variance (A.indicator 1) P) :
    (Measure.pi fun _ : Fin n => P)
      {y | 4 * t < ⨆ f : ({A.indicator 1} : Set (𝒳 → ℝ)), |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(t ^ 2 * √n /
        ((∫ y, (⨆ f : ({A.indicator 1} : Set (𝒳 → ℝ)), |empProc P (f : 𝒳 → ℝ) y|)
          ∂(Measure.pi fun _ : Fin n => P)) + √n * variance (A.indicator 1) P)))) := by
  have hm : Measurable (A.indicator (1 : 𝒳 → ℝ)) := measurable_one.indicator hA
  refine measure_four_mul_lt_iSup_abs_empProc_le _ _
    (isPointwiseSeparable_self_of_countable (countable_singleton _)) ?_ ?_ ?_ hn ht0 ht1 ht2
  · rintro f rfl; exact hm
  · rintro f rfl x
    exact abs_sub_integral_le_one hm (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      (fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x |>.trans (le_refl _)) x
  · rintro f rfl; exact le_rfl

/-- The two-point function `b ↦ ±σ₀²` on `Bool`, used to show that Lemma 2.14.40 is not vacuous. -/
noncomputable def twoPointFn : Bool → ℝ := fun b => if b then smallVarianceConst else
  -smallVarianceConst

/-- Non-vacuity of **Lemma 2.14.40**: for `P` uniform on `Bool`, `n = 1` and the single function
`f = ±σ₀²` (`Pf = 0`, `Var f = σ₀⁴ ≤ σ₀²`, `μ₁ = σ₀²`), the lemma gives
`P(|𝔾₁ f| > t) ≤ exp(−11t²)` for every `t ≥ 2σ₀²`. -/
theorem measure_lt_iSup_abs_empProc_le_exp_twoPoint {t : ℝ} (ht : 2 * smallVarianceConst ≤ t) :
    (Measure.pi fun _ : Fin 1 => (uniformOn Set.univ : Measure Bool))
      {y | t < ⨆ f : ({twoPointFn} : Set (Bool → ℝ)),
        |empProc (uniformOn Set.univ) (f : Bool → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(11 * t ^ 2))) := by
  set P : Measure Bool := uniformOn Set.univ with hP
  set c := smallVarianceConst with hc
  have hc0 : 0 < c := smallVarianceConst_pos
  have hc1 : c ≤ 1 := by
    simp only [hc, smallVarianceConst]
    have : exp (-65) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    linarith
  have hreal : ∀ b : Bool, P.real {b} = 1 / 2 := by
    intro b
    rw [measureReal_def, hP, uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
      ENNReal.toReal_div]
    simp
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (f true + f false) / 2 := by
    intro f
    rw [integral_fintype (Integrable.of_finite)]
    simp only [hreal, smul_eq_mul, Fintype.sum_bool]; ring
  have hmean : ∫ b, twoPointFn b ∂P = 0 := by
    rw [hint]; simp [twoPointFn]
  have hm : Measurable twoPointFn := .of_discrete
  have hemp : ∀ y : Fin 1 → Bool, |empProc P twoPointFn y| = c := by
    intro y
    have he : empProc P twoPointFn y = twoPointFn (y 0) := by
      simp only [empProc, hmean, sub_zero, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one,
        inv_one, one_mul]
    rw [he]
    unfold twoPointFn
    split_ifs
    · exact abs_of_pos hc0
    · rw [abs_neg]; exact abs_of_pos hc0
  have hsup : ∀ y : Fin 1 → Bool, (⨆ f : ({twoPointFn} : Set (Bool → ℝ)),
      |empProc P (f : Bool → ℝ) y|) = c := by
    intro y
    rw [ciSup_unique]
    exact hemp y
  have hμ : ∫ y, (⨆ f : ({twoPointFn} : Set (Bool → ℝ)), |empProc P (f : Bool → ℝ) y|)
      ∂(Measure.pi fun _ : Fin 1 => P) = c := by
    simp only [hsup, integral_const, probReal_univ, one_smul]
  refine measure_lt_iSup_abs_empProc_le_exp _ _
    (isPointwiseSeparable_self_of_countable (countable_singleton _)) ?_ ?_ ?_ ?_ ?_
  · rintro f rfl; exact hm
  · rintro f rfl x
    rw [hmean, sub_zero]
    unfold twoPointFn
    split_ifs
    · rw [abs_of_pos hc0]; exact hc1
    · rw [abs_neg, abs_of_pos hc0]; exact hc1
  · rintro f rfl
    rw [variance_eq_integral hm.aemeasurable, hmean, hint]
    simp only [twoPointFn, sub_zero, ite_true, Bool.false_eq_true, ite_false]
    nlinarith
  · rw [hμ, Nat.cast_one, Real.sqrt_one, mul_one]
  · rw [hμ]; exact ht

end Examples

end EmpiricalProcess.TailBounds
