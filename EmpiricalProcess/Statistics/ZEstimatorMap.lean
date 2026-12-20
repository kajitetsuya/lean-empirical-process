/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimators
import EmpiricalProcess.Literature.FangSantosBootstrap

/-!
# The Z-functional: Hadamard differentiability of the zero map and the bootstrap

van der Vaart and Wellner (2023), §3.10.5.7 "Z-Functionals" (pp. 543–544): **Lemma 3.10.36**
(p. 544; the map assigning a zero to a function is Hadamard differentiable) and
**Example 3.10.37** (p. 544; the delta method for Z-estimators). The book's setting
(p. 543): `Θ` a subset of a Banach space, `𝕃` a Banach space, `ℓ^∞(Θ, 𝕃)` the uniformly
norm-bounded maps `z : Θ → 𝕃`, `Z(Θ, 𝕃)` the maps with at least one zero, and
`φ : Z(Θ, 𝕃) → Θ` any map assigning a zero `φ(z)` to each `z`.

## Main declarations

* `hadamardDirDiff_zeroMap` — **Lemma 3.10.36, general directional form** (the library's own
  generalization). Perturbation form: `φ(d)` is a zero of `θ ↦ Ψ(θ) + ev_θ(d)` for `d` in a
  normed space `D` of perturbations, where `ev_θ : D →L[ℝ] 𝕃` are evaluations uniformly bounded
  on `Θ` (for `D = ℓ^∞(Θ, 𝕃)`, `ev_θ(d) = d(θ)`). Then `φ` is Hadamard *directionally*
  differentiable at `0` tangentially to `{z : θ ↦ ev_θ(z) continuous at θ₀ within Θ}`
  (`evalContSubmodule`), with derivative `z ↦ G(−ev_{θ₀}(z))`, where `Ψ` is Fréchet
  directionally differentiable within `Θ` (`FrechetDirDiff`, any derivative `Ψ'`) and
  `G : 𝕃 → E` is a left inverse of `Ψ'` on the cone `ℝ₊(Θ − θ₀)`, continuous at `0` and at
  the points `−ev_{θ₀}(z)`. The hypothesis `φ(0) = θ₀` follows from `0 ∈ D_φ`
  (`zeroMap_zero_eq`).
* `hadamardDiff_zeroMap` — the linear case: `HasFDerivWithinAt` with a continuous linear
  `G : 𝕃 →L[ℝ] E` inverting `Ψ̇` on `Θ − θ₀` gives two-sided Hadamard differentiability
  (`HadamardDiff`), through Fang and Santos's Proposition 2.1
  (`hadamardDirDiff_and_isLinearOn_iff`).
* `hadamardDirDiff_zeroMap_linf_of_ident`, `hadamardDirDiff_zeroMap_linf`,
  `hadamardDiff_zeroMap_linf` — **Lemma 3.10.36 in the book's form**: `φ : ℓ^∞(Θ, 𝕃) → Θ` at
  the point `Ψ ∈ ℓ^∞(Θ, 𝕃)`, tangentially to the maps continuous at `θ₀`
  (`mem_evalContSubmodule_linfEval_iff`), derivative `z ↦ G(−z(θ₀))` (the book's
  `−Ψ̇_{θ₀}⁻¹(z(θ₀))`). The first takes the well-separated-zero condition directly; the other
  two take the book's identifiability hypothesis (`Ψ` one-to-one on `Θ` with inverse continuous
  at `0`, converted by `ident_of_injOn`). `linfEval` is evaluation on
  `ℓ^∞(Θ, 𝕃) = lp (fun _ : Θ => 𝕃) ∞`.
* `weakConv_zeroMap_linf` — **Example 3.10.37** (delta method for Z-estimators):
  `r_n(θ̂_n − θ₀) ⇝ G(−ℤ(θ₀))` when `r_n(Ψ_n − Ψ) ⇝ ℤ` in `ℓ^∞(Θ, 𝕃)` with `ℤ` concentrated on
  compacts of maps continuous at `θ₀`.
* `tendsto_measure_dBL_bootstrap_zeroMap` — the bootstrap of Z-estimators (the bootstrap form
  of Example 3.10.37, not stated in the book), for general bootstrap weights, when `G` is
  additive, as a corollary of `HadamardDirDiff.standardBootstrap_of_additive_weights`
  (Theorem 3.10.11 in general form).
* `tendsto_measure_dBL_numericalBootstrap_zeroMap` — for a nonadditive `G` (kinked estimating
  equations), the numerical-derivative bootstrap of Fang and Santos (2019), Theorem 3.2 with
  Lemma S.3.8 (`tendsto_measure_dBL_derivBootstrap_weights`,
  `HadamardDirDiff.derivEstConsistent_numerical_of_weakConv_local`). **Domain caveat.** The
  numerical derivative evaluates `φ` at `P_n + s_n h`, so perturbations near `P_n` must have
  zeros. The library's original form of Lemma S.3.8 asks `P_n + s_n h ∈ D_φ` for *all* `h`,
  which is equivalent to `D_φ = D` (every perturbation has a zero); this never holds for
  `D = ℓ^∞(Θ, 𝕃)` with `D_φ = Z(Θ, 𝕃)` (the perturbation `−Ψ + c`, `c ≠ 0` constant, has no
  zero). The theorem here uses the local form (only `‖h‖ ≤ R`, with outer probability tending
  to one); `tendsto_measure_exists_not_mem_of_ball_subset` derives it when `D_φ` contains a
  ball around `0` (all small perturbations have a zero). Even this fails for `ℓ^∞(Θ, 𝕃)` in
  general (a small discontinuous perturbation can jump over `0`); it holds, for instance, for
  bounded continuous perturbations of a continuous `Ψ` on `ℝ` as in the example below.
* Non-vacuity (the library's own example): `kinkedZero` assigns a zero of `θ ↦ 2θ + |θ| + d(θ)`
  to each bounded continuous `d : ℝ →ᵇ ℝ`; every `d` has one (`kinkedZero_spec`, intermediate
  value theorem), so `D_φ` is the whole space, and `hadamardDirDiff_kinkedZero` gives the
  derivative `z ↦ min(−z(0), −z(0)/3)`, which is not additive (`kinkedZeroDeriv_not_additive`):
  the standard bootstrap theorem does not apply, the numerical-derivative bootstrap does
  (its domain condition holds trivially).

## Generality and deviations (the library's own conventions)

* Book hypotheses dropped or weakened (Part 3 generality):
  - uniform boundedness of `Ψ` (only used by the book to place `Ψ` in `ℓ^∞(Θ, 𝕃)`; in the
    perturbation form `Ψ` is arbitrary);
  - "`Ψ` one-to-one with an inverse continuous at `0`" is replaced by the identifiability
    condition `∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ(θ)‖ < δ → ‖θ − θ₀‖ < ε` (well-separated zero),
    which is all the proof uses and which the book's hypothesis implies (`ident_of_injOn`);
    injectivity away from `θ₀` is not needed;
  - Fréchet differentiability with a continuously invertible linear `Ψ̇_{θ₀}` is replaced by
    `FrechetDirDiff` with an arbitrary (e.g. kinked, positively homogeneous) `Ψ'` and a
    left inverse `G` on the cone `ℝ₊(Θ − θ₀)`, continuous at `0` (continuous invertibility
    then follows, `exists_pos_mul_norm_le_of_continuous_leftInverse`) and at the points
    `−ev_{θ₀}(z)` of the tangent set;
  - completeness of `E`, `𝕃` and of the space of perturbations is never used; the evaluation
    bound `‖ev_θ‖ ≤ C` may have any constant `C` (the book's `ℓ^∞` has `C = 1`,
    `norm_linfEval_le`).
* The book's proof uses only `t ↓ 0`, so it proves Hadamard *directional* differentiability;
  the book's two-sided statement needs the linearity of the derivative (Fang and Santos,
  Proposition 2.1), supplied in `hadamardDiff_zeroMap`. This is a small gap in the book's
  proof, not in the result.
* **The book's formula off the range.** `Ψ̇_{θ₀}⁻¹` is defined on the range of `Ψ̇_{θ₀}`.
  Along an admissible sequence (`Ψ + t_n h_n` having zeros `θ_n`), the proof shows that `−z(θ₀)`
  lies in the closure of `Ψ̇_{θ₀}(ℝ₊(Θ − θ₀))`, where the bounded-below `Ψ̇_{θ₀}⁻¹` extends
  uniquely; there the book's derivative is meaningful. The real gap is that the book's tangent
  set contains maps `z` with `z(θ₀)` outside that closure, where the formula is undefined:
  e.g. `Θ = E = ℝ`, `𝕃 = ℝ²`, `Ψ(θ) = (θ, 0)`, `z ≡ (0, 1)` (then `Ψ + tz` has no zero, so the
  derivative at `z` is never tested, but it must still be specified). Here `G` is a map on all
  of `𝕃`, which fixes a value everywhere.
* **Existence of `G`.** A continuous *linear* left inverse `G : 𝕃 →L[ℝ] E` of `Ψ̇_{θ₀}` exists
  only when the closure of `Ψ̇_{θ₀}(lin Θ)` is complemented in `𝕃` (automatic when `E` is
  finite-dimensional, `exists_continuousLinearMap_leftInverse`); so `hadamardDiff_zeroMap` and
  `hadamardDiff_zeroMap_linf` cover the book's lemma only under that condition. In general the
  continuous inverse on the (closed) range extends to a continuous, possibly nonlinear,
  `G : 𝕃 → E` by Dugundji's extension theorem, and the directional forms
  (`hadamardDirDiff_zeroMap`, `hadamardDirDiff_zeroMap_linf`) then give only Hadamard
  *directional* differentiability. `Statistics/ZEstimatorMapDugundji.lean` carries out this
  extension from a closed set (`hadamardDirDiff_zeroMap_dugundji`).
* `φ` is a total map with domain `D_φ`; the book's `D_φ = Z(Θ, 𝕃)` is replaced by any set of
  maps with a zero, on which `φ` picks one. Outside `D_φ` the values of `φ` are irrelevant.
* Example 3.10.37 needs `ℤ` concentrated on compacts of maps continuous at `θ₀` (the library's
  form of a tight limit with such sample paths) and a continuous `G`. Only the first line of
  (3.10.10) is derived here; the second lines are in `Statistics/DeltaMethodMeasurable.lean` and
  are not instantiated for this example.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ZEstimator

section ZeroMap

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The tangent set of Lemma 3.10.36 (van der Vaart and Wellner (2023), p. 544) in the
perturbation form: the perturbations `z` for which `θ ↦ ev_θ(z)` is continuous at `θ₀` within
`Θ`. It is a submodule. For `D = ℓ^∞(Θ, 𝕃)` and `ev = linfEval` it is the set of maps
`z : Θ → 𝕃` continuous at `θ₀` (`mem_evalContSubmodule_linfEval_iff`), the book's tangent
set. -/
def evalContSubmodule (ev : E → D →L[ℝ] F) (Θ : Set E) (θ0 : E) : Submodule ℝ D where
  carrier := {z | ContinuousWithinAt (fun θ => ev θ z) Θ θ0}
  add_mem' {x y} hx hy := by
    have hx' : ContinuousWithinAt (fun θ => ev θ x) Θ θ0 := hx
    have hy' : ContinuousWithinAt (fun θ => ev θ y) Θ θ0 := hy
    show ContinuousWithinAt (fun θ => ev θ (x + y)) Θ θ0
    simp only [map_add]
    exact hx'.add hy'
  zero_mem' := by
    show ContinuousWithinAt (fun θ => ev θ 0) Θ θ0
    simp only [map_zero]
    exact continuousWithinAt_const
  smul_mem' c x hx := by
    have hx' : ContinuousWithinAt (fun θ => ev θ x) Θ θ0 := hx
    show ContinuousWithinAt (fun θ => ev θ (c • x)) Θ θ0
    simp only [map_smul]
    exact hx'.const_smul c

omit [NormedSpace ℝ E] in
theorem mem_evalContSubmodule {ev : E → D →L[ℝ] F} {Θ : Set E} {θ0 : E} {z : D} :
    z ∈ evalContSubmodule ev Θ θ0 ↔ ContinuousWithinAt (fun θ => ev θ z) Θ θ0 :=
  Iff.rfl

omit [NormedSpace ℝ E] in
/-- The zero map sends the unperturbed function to `θ₀`: if `φ(0)` is a zero of `Ψ` in `Θ`
(`0 ∈ D_φ`) and the zero `θ₀` is well separated, then `φ(0) = θ₀`. -/
theorem zeroMap_zero_eq {Θ : Set E} {θ0 : E} {Ψ : E → F} {ev : E → D →L[ℝ] F} {φ : D → E}
    {Dφ : Set D} (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (h0 : (0 : D) ∈ Dφ)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε) :
    φ 0 = θ0 := by
  obtain ⟨hΘ, heq⟩ := hφ 0 h0
  rw [map_zero, add_zero] at heq
  by_contra hne
  have hpos : 0 < ‖φ 0 - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, hδ'⟩ := hident _ hpos
  exact lt_irrefl _ (hδ' _ hΘ (by rw [heq, norm_zero]; exact hδ))

/-- **Lemma 3.10.36, general directional form** (van der Vaart and Wellner (2023), p. 544; the
library's own generalization). Perturbation form: `D` is a normed space of perturbations and
`ev_θ : D →L[ℝ] 𝕃` evaluates a perturbation at `θ`, with `‖ev_θ‖ ≤ C` on `Θ`; for every `d ∈ D_φ`,
`φ(d) ∈ Θ` is a zero of `θ ↦ Ψ(θ) + ev_θ(d)`, and `φ(0) = θ₀` (which follows from `0 ∈ D_φ`
and the identifiability condition below, `zeroMap_zero_eq`). Assume

* `Ψ(θ₀) = 0` and the zero is well separated:
  `∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ(θ)‖ < δ → ‖θ − θ₀‖ < ε`;
* `Ψ` is Fréchet directionally differentiable within `Θ` at `θ₀` with an arbitrary derivative
  `Ψ'` (`FrechetDirDiff`);
* `G : 𝕃 → E` inverts `Ψ'` on the cone: `G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for `θ ∈ Θ`, `t > 0`, and
  is continuous at `0` and at each `−ev_{θ₀}(z)`, `z` in the tangent set.

Then `φ` is Hadamard directionally differentiable at `0` tangentially to
`evalContSubmodule ev Θ θ₀` with derivative `z ↦ G(−ev_{θ₀}(z))`.

For `D = ℓ^∞(Θ, 𝕃)` this is the book's lemma at the point `Ψ` (`hadamardDirDiff_zeroMap_linf`).
The proof follows the book's: with `θ_n = φ(t_n h_n)`, `Ψ(θ_n) = −t_n ev_{θ_n}(h_n) = O(t_n)`,
so `θ_n → θ₀` by identifiability; the invertibility bound `c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` (from the
continuity of `G` at `0`) and the Fréchet remainder give `‖θ_n − θ₀‖ = O(t_n)`; then
`t_n⁻¹Ψ'(θ_n − θ₀) = −ev_{θ_n}(h_n) + o(1) → −ev_{θ₀}(h)` by uniform boundedness of `ev` and
continuity of `θ ↦ ev_θ(h)` at `θ₀`, and applying `G` gives
`t_n⁻¹(θ_n − θ₀) → G(−ev_{θ₀}(h))`. Only `t_n > 0` is used. -/
theorem hadamardDirDiff_zeroMap {Θ : Set E} {θ0 : E} {Ψ Ψ' : E → F} {ev : E → D →L[ℝ] F}
    {C : ℝ} {φ : D → E} {Dφ : Set D} {G : F → E}
    (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (hφ0 : φ 0 = θ0)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hev : ∀ θ ∈ Θ, ‖ev θ‖ ≤ C) (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ')
    (hG0 : ContinuousAt G 0)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hGc : ∀ z ∈ evalContSubmodule ev Θ θ0, ContinuousAt G (-(ev θ0 z))) :
    HadamardDirDiff φ Dφ 0 (evalContSubmodule ev Θ θ0) (fun z => G (-(ev θ0 z))) := by
  refine ⟨fun z hz => (ContinuousAt.comp (g := G) (f := fun w => -(ev θ0 w)) (hGc z hz)
    ((ev θ0).continuous.neg.continuousAt)).continuousWithinAt,
    fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
  simp only [zero_add] at hdom ⊢
  rw [hφ0]
  set θs : ℕ → E := fun n => φ (t n • h n) with hθs
  have hθΘ : ∀ n, θs n ∈ Θ := fun n => (hφ _ (hdom n)).1
  have hΨθ : ∀ n, Ψ (θs n) = -(t n • ev (θs n) (h n)) := fun n => by
    have := (hφ _ (hdom n)).2
    rw [map_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  -- bounds
  obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto h hh).exists_norm_le
  set C0 : ℝ := max C 0 with hC0def
  set M0 : ℝ := max M 0 with hM0def
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hevC : ∀ n, ‖ev (θs n)‖ ≤ C0 := fun n => (hev _ (hθΘ n)).trans (le_max_left _ _)
  set K : ℝ := C0 * M0 with hKdef
  have hK : 0 ≤ K := mul_nonneg hC0 hM0
  have hevh : ∀ n, ‖ev (θs n) (h n)‖ ≤ K := fun n =>
    ((ev (θs n)).le_opNorm (h n)).trans (mul_le_mul (hevC n)
      ((hM _ (mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg _) hC0)
  have hΨb : ∀ n, ‖Ψ (θs n)‖ ≤ t n * K := fun n => by
    rw [hΨθ, norm_neg, norm_smul, Real.norm_of_nonneg (ht n).le]
    exact mul_le_mul_of_nonneg_left (hevh n) (ht n).le
  have htK : Tendsto (fun n => t n * K) atTop (𝓝 0) := by simpa using ht0.mul_const K
  -- consistency: `θ_n → θ₀`
  have hθlim : Tendsto θs atTop (𝓝 θ0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hident ε hε
    filter_upwards [htK.eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_eq_norm]
    exact hδ' _ (hθΘ n) ((hΨb n).trans_lt hn)
  have hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ‖θs n - θ0‖ < δ := fun δ hδ =>
    (Metric.tendsto_nhds.1 hθlim δ hδ).mono fun n hn => by rwa [dist_eq_norm] at hn
  -- rate: `‖θ_n − θ₀‖ = O(t_n)`
  obtain ⟨c, hc, hinv⟩ := exists_pos_mul_norm_le_of_continuous_leftInverse hG0 hGinv
  obtain ⟨δ₁, hδ₁, hrem₁⟩ := hdiff (c / 2) (half_pos hc)
  set B : ℝ := 2 * K / c with hBdef
  have hB : 0 ≤ B := div_nonneg (mul_nonneg zero_le_two hK) hc.le
  have hrate : ∀ᶠ n in atTop, ‖θs n - θ0‖ ≤ t n * B := by
    filter_upwards [hnear δ₁ hδ₁] with n hn
    have h1 := hrem₁ _ (hθΘ n) hn
    have h2 := hinv _ (hθΘ n)
    rw [hzero, sub_zero] at h1
    have h3 : ‖Ψ' (θs n - θ0)‖ ≤ ‖Ψ (θs n)‖ + c / 2 * ‖θs n - θ0‖ := by
      have := norm_sub_le (Ψ (θs n)) (Ψ (θs n) - Ψ' (θs n - θ0))
      rw [sub_sub_cancel] at this
      linarith
    have h4 := hΨb n
    rw [show t n * B = 2 * (t n * K) / c by rw [hBdef]; ring, le_div_iff₀ hc]
    linarith
  -- the evaluations converge
  have hev_lim : Tendsto (fun n => ev (θs n) (h n)) atTop (𝓝 (ev θ0 h₀)) := by
    have hA : Tendsto (fun n => ev (θs n) h₀) atTop (𝓝 (ev θ0 h₀)) :=
      (show ContinuousWithinAt (fun θ => ev θ h₀) Θ θ0 from h₀D).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hθlim, Eventually.of_forall hθΘ⟩)
    have hB' : Tendsto (fun n => ev (θs n) (h n - h₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ((ev (θs n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hevC n) (norm_nonneg _))) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hh).const_mul C0
    have := hA.add hB'
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [← map_add, add_sub_cancel]
  -- the Fréchet remainder is `o(t_n)`
  have hR : Tendsto (fun n => (t n)⁻¹ • (Ψ (θs n) - Ψ θ0 - Ψ' (θs n - θ0))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    obtain ⟨δ, hδ, hδ'⟩ := hdiff (ε / (B + 1)) (div_pos hε hB1)
    filter_upwards [hnear δ hδ, hrate] with n hn hr
    have htn := ht n
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 htn).le]
    have h2 : ‖Ψ (θs n) - Ψ θ0 - Ψ' (θs n - θ0)‖ ≤ ε / (B + 1) * (t n * B) :=
      (hδ' _ (hθΘ n) hn).trans (mul_le_mul_of_nonneg_left hr (div_nonneg hε.le hB1.le))
    calc (t n)⁻¹ * ‖Ψ (θs n) - Ψ θ0 - Ψ' (θs n - θ0)‖
        ≤ (t n)⁻¹ * (ε / (B + 1) * (t n * B)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 htn.le)
      _ = ε * (B / (B + 1)) := by field_simp
      _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one hB1).2 (by linarith))
  -- the rescaled linearization converges
  have ha : Tendsto (fun n => (t n)⁻¹ • Ψ' (θs n - θ0)) atTop (𝓝 (-(ev θ0 h₀))) := by
    have := hev_lim.neg.sub hR
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [hzero, sub_zero, smul_sub, hΨθ, smul_neg, smul_smul, inv_mul_cancel₀ (ht n).ne',
      one_smul]
    abel
  refine ((hGc h₀ h₀D).tendsto.comp ha).congr fun n => ?_
  exact hGinv _ (hθΘ n) _ (inv_pos.2 (ht n))

/-- **Lemma 3.10.36, linear form** (van der Vaart and Wellner (2023), p. 544), in the
perturbation form of `hadamardDirDiff_zeroMap`: if `Ψ` is Fréchet differentiable within `Θ` at
`θ₀` with derivative `Ψ̇ : E →L[ℝ] 𝕃` and `G : 𝕃 →L[ℝ] E` is continuous linear with
`G(Ψ̇(θ − θ₀)) = θ − θ₀` for `θ ∈ Θ` (a left inverse on `Θ − θ₀`, hence on `lin Θ`), then the
zero map is (two-sided) Hadamard differentiable at `0` tangentially to
`evalContSubmodule ev Θ θ₀` with the linear derivative `z ↦ G(−ev_{θ₀}(z))`. The book's proof
treats only `t ↓ 0`; the two-sided statement follows from linearity of the derivative by Fang
and Santos's Proposition 2.1 (`hadamardDirDiff_and_isLinearOn_iff`). Such a linear `G` exists
only when the closure of `Ψ̇(lin Θ)` is complemented in `𝕃` (always if `E` is
finite-dimensional); otherwise use `hadamardDirDiff_zeroMap` with a nonlinear continuous
extension of the inverse (Dugundji; see `hadamardDirDiff_zeroMap_dugundji`), which gives only
directional differentiability. -/
theorem hadamardDiff_zeroMap {Θ : Set E} {θ0 : E} {Ψ : E → F} {Ψ' : E →L[ℝ] F}
    {ev : E → D →L[ℝ] F} {C : ℝ} {φ : D → E} {Dφ : Set D} {G : F →L[ℝ] E}
    (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (hφ0 : φ 0 = θ0)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hev : ∀ θ ∈ Θ, ‖ev θ‖ ≤ C) (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0)
    (hG : ∀ θ ∈ Θ, G (Ψ' (θ - θ0)) = θ - θ0) :
    HadamardDiff φ Dφ 0 (evalContSubmodule ev Θ θ0) (fun z => G (-(ev θ0 z))) := by
  refine (hadamardDirDiff_and_isLinearOn_iff (evalContSubmodule ev Θ θ0)).1
    ⟨hadamardDirDiff_zeroMap hφ hφ0 hzero hident hev (frechetDirDiff_of_hasFDerivWithinAt hdiff)
      G.continuous.continuousAt (fun θ hθ t _ => by rw [map_smul, hG θ hθ])
      (fun _ _ => G.continuous.continuousAt), fun x _ y _ => ?_, fun c x _ => ?_⟩
  · simp only [map_add, neg_add]
  · show G (-(ev θ0 (c • x))) = c • G (-(ev θ0 x))
    rw [map_smul, ← smul_neg, map_smul]

/-- Translating the base point of a Hadamard directional derivative: the zero-map theorems are
stated at the perturbation `0`; the book's form is at the point `Ψ`. -/
theorem hadamardDirDiff_of_translate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X → Y} {Dφ : Set X} {P : X} {D₀ : Set X}
    {φ' : X → Y} (h : HadamardDirDiff (fun d => φ (P + d)) {d | P + d ∈ Dφ} 0 D₀ φ') :
    HadamardDirDiff φ Dφ P D₀ φ' := by
  refine ⟨h.continuousOn, fun t k k₀ hk₀ ht ht0 hk hdom => ?_⟩
  have := h.tendsto t k k₀ hk₀ ht ht0 hk (fun n => by
    show P + (0 + t n • k n) ∈ Dφ
    rw [zero_add]
    exact hdom n)
  simp only [zero_add, add_zero] at this
  exact this

end ZeroMap

/-! ### The book's form: `ℓ^∞(Θ, 𝕃)` -/

section Linf

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (F) in
/-- Evaluation at `θ` on `ℓ^∞(Θ, 𝕃) = lp (fun _ : Θ => 𝕃) ∞` (van der Vaart and Wellner (2023),
p. 543), as a continuous linear map; `0` for `θ ∉ Θ` (the library's encoding). -/
noncomputable def linfEval (Θ : Set E) (θ : E) : lp (fun _ : Θ => F) ∞ →L[ℝ] F := by
  classical exact if h : θ ∈ Θ then lp.evalCLM ℝ (fun _ : Θ => F) ∞ ⟨θ, h⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem linfEval_apply_of_mem {Θ : Set E} {θ : E} (h : θ ∈ Θ) (z : lp (fun _ : Θ => F) ∞) :
    linfEval F Θ θ z = z ⟨θ, h⟩ := by
  simp only [linfEval, dite_eq_left_of_eq_true (eq_true h)]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem norm_linfEval_le (Θ : Set E) (θ : E) : ‖linfEval F Θ θ‖ ≤ 1 := by
  unfold linfEval
  split_ifs with h
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · simp

omit [NormedSpace ℝ E] in
/-- The book's tangent set (p. 544): `z ∈ ℓ^∞(Θ, 𝕃)` belongs to `evalContSubmodule` for the
evaluations `linfEval` iff `z : Θ → 𝕃` is continuous at `θ₀` (for the subspace topology). -/
theorem mem_evalContSubmodule_linfEval_iff {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ)
    (z : lp (fun _ : Θ => F) ∞) :
    z ∈ evalContSubmodule (linfEval F Θ) Θ θ0 ↔ ContinuousAt (⇑z) ⟨θ0, hθ0⟩ := by
  rw [mem_evalContSubmodule, continuousWithinAt_iff_continuousAt_domRestrict _ hθ0]
  have : Θ.domRestrict (fun θ => linfEval F Θ θ z) = ⇑z :=
    funext fun θ => linfEval_apply_of_mem θ.2 z
  rw [this]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The book's identifiability hypothesis (`Ψ` one-to-one on `Θ` with an inverse continuous at
`0`, p. 544) implies the well-separated-zero condition used by `hadamardDirDiff_zeroMap`. -/
theorem ident_of_injOn {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {Ψ : E → F} (hinj : InjOn Ψ Θ)
    (hzero : Ψ θ0 = 0) (hinv : ContinuousWithinAt (Function.invFunOn Ψ Θ) (Ψ '' Θ) 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hinv ε hε
  refine ⟨δ, hδ, fun θ hθ hΨ => ?_⟩
  have h1 := hδ' (mem_image_of_mem Ψ hθ) (by rwa [dist_zero_right])
  rwa [hinj.leftInvOn_invFunOn hθ, ← hzero, hinj.leftInvOn_invFunOn hθ0, dist_eq_norm] at h1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The zero map at the book's base point: `φ(Ψ) = θ₀` when `Ψ ∈ D_φ` and `Ψ` is one-to-one on
`Θ` with `Ψ(θ₀) = 0`. -/
theorem zeroMap_linf_base_eq {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {Ψ : E → F}
    {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ) (hinj : InjOn Ψ Θ)
    (hzero : Ψ θ0 = 0) {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) : φ Ψb = θ0 := by
  obtain ⟨hm, hz⟩ := hφ _ hΨD
  rw [hΨb _ hm] at hz
  exact hinj hm hθ0 (hz.trans hzero.symm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The zero map at the book's base point from the well-separated-zero condition:
`φ(Ψ) = θ₀` when `Ψ ∈ D_φ` (no injectivity of `Ψ` is needed). -/
theorem zeroMap_linf_base_eq_of_ident {Θ : Set E} {θ0 : E} {Ψ : E → F}
    {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) : φ Ψb = θ0 := by
  obtain ⟨hm, hz⟩ := hφ _ hΨD
  rw [hΨb _ hm] at hz
  by_contra hne
  have hpos : 0 < ‖φ Ψb - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, hδ'⟩ := hident _ hpos
  exact lt_irrefl _ (hδ' _ hm (by rw [hz, norm_zero]; exact hδ))

/-- **Lemma 3.10.36** (van der Vaart and Wellner (2023), p. 544), in the book's setting and
directional form, with the well-separated-zero condition in place of the book's injectivity.
`Ψb ∈ ℓ^∞(Θ, 𝕃)` is the book's `Ψ` (equal to `Ψ : E → 𝕃` on `Θ`), `Ψ(θ₀) = 0`, `θ₀ ∈ Θ`, and
`∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ(θ)‖ < δ → ‖θ − θ₀‖ < ε`; `φ : ℓ^∞(Θ, 𝕃) → E` assigns to each
`z ∈ D_φ` a zero `φ(z) ∈ Θ` of `z` (the book: `D_φ = Z(Θ, 𝕃)`), and `Ψb ∈ D_φ`. If `Ψ` is
Fréchet directionally differentiable within `Θ` at `θ₀` (`FrechetDirDiff`, any derivative `Ψ'`)
and `G` is a left inverse of `Ψ'` on the cone `ℝ₊(Θ − θ₀)`, continuous at `0` and at the points
`−z(θ₀)`, then `φ` is Hadamard directionally differentiable at `Ψb` tangentially to the maps
continuous at `θ₀` (`mem_evalContSubmodule_linfEval_iff`) with derivative `z ↦ G(−z(θ₀))`.
Uniform boundedness of `Ψ` is automatic here (`Ψb ∈ ℓ^∞`); see `hadamardDirDiff_zeroMap` for
the general form. -/
theorem hadamardDirDiff_zeroMap_linf_of_ident {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ)
    {Ψ Ψ' : E → F} {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') {G : F → E} (hG0 : ContinuousAt G 0)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hGc : ∀ z ∈ evalContSubmodule (linfEval F Θ) Θ θ0, ContinuousAt G (-(z ⟨θ0, hθ0⟩)))
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) :
    HadamardDirDiff φ Dφ Ψb (evalContSubmodule (linfEval F Θ) Θ θ0)
      (fun z => G (-(z ⟨θ0, hθ0⟩))) := by
  have hcore := hadamardDirDiff_zeroMap (D := lp (fun _ : Θ => F) ∞) (ev := linfEval F Θ)
    (φ := fun d => φ (Ψb + d)) (Dφ := {d | Ψb + d ∈ Dφ}) (C := 1) (Ψ' := Ψ') (G := G)
    (fun d hd => by
      obtain ⟨hm, hz⟩ := hφ _ hd
      refine ⟨hm, ?_⟩
      rw [linfEval_apply_of_mem hm, ← hΨb _ hm]
      rw [FunLike.coe_add, Pi.add_apply] at hz
      exact hz)
    (by rw [add_zero]; exact zeroMap_linf_base_eq_of_ident hΨb hident hφ hΨD) hzero
    hident (fun θ _ => norm_linfEval_le Θ θ) hdiff hG0 hGinv
    (fun z hz => by rw [linfEval_apply_of_mem hθ0]; exact hGc z hz)
  have e : (fun z => G (-(linfEval F Θ θ0 z))) = fun z => G (-(z ⟨θ0, hθ0⟩)) :=
    funext fun z => by rw [linfEval_apply_of_mem hθ0]
  rw [e] at hcore
  exact hadamardDirDiff_of_translate hcore

/-- **Lemma 3.10.36** (van der Vaart and Wellner (2023), p. 544), in the book's setting and
directional form, with the book's identifiability hypothesis: `Ψ` is one-to-one on `Θ` and its
inverse (on `Ψ(Θ)`) is continuous at `0`. A wrapper of `hadamardDirDiff_zeroMap_linf_of_ident`
through `ident_of_injOn`; see there for the other hypotheses. -/
theorem hadamardDirDiff_zeroMap_linf {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {Ψ Ψ' : E → F}
    {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hinj : InjOn Ψ Θ) (hzero : Ψ θ0 = 0)
    (hinv : ContinuousWithinAt (Function.invFunOn Ψ Θ) (Ψ '' Θ) 0)
    (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') {G : F → E} (hG0 : ContinuousAt G 0)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hGc : ∀ z ∈ evalContSubmodule (linfEval F Θ) Θ θ0, ContinuousAt G (-(z ⟨θ0, hθ0⟩)))
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) :
    HadamardDirDiff φ Dφ Ψb (evalContSubmodule (linfEval F Θ) Θ θ0)
      (fun z => G (-(z ⟨θ0, hθ0⟩))) :=
  hadamardDirDiff_zeroMap_linf_of_ident hθ0 hΨb hzero (ident_of_injOn hθ0 hinj hzero hinv)
    hdiff hG0 hGinv hGc hφ hΨD

/-- **Lemma 3.10.36** (van der Vaart and Wellner (2023), p. 544), the book's statement:
`Ψ` Fréchet differentiable within `Θ` at `θ₀` with derivative `Ψ̇ : E →L[ℝ] 𝕃`, continuously
invertible in the form of a continuous linear `G : 𝕃 →L[ℝ] E` with `G(Ψ̇(θ − θ₀)) = θ − θ₀` for
`θ ∈ Θ`; then `φ` is (two-sided) Hadamard differentiable at `Ψb` tangentially to the maps
continuous at `θ₀`, with derivative `z ↦ G(−z(θ₀))` (the book's `−Ψ̇_{θ₀}⁻¹(z(θ₀))`). The other
hypotheses are those of `hadamardDirDiff_zeroMap_linf`. Such a linear `G` exists only when the
closure of `Ψ̇(lin Θ)` is complemented in `𝕃` (always if `E` is finite-dimensional); in general
the book's continuous inverse on the range extends only to a nonlinear continuous `G`
(Dugundji's theorem; see `hadamardDirDiff_zeroMap_linf_dugundji`), and
`hadamardDirDiff_zeroMap_linf` then gives directional differentiability only. -/
theorem hadamardDiff_zeroMap_linf {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {Ψ : E → F}
    {Ψ' : E →L[ℝ] F} {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hinj : InjOn Ψ Θ) (hzero : Ψ θ0 = 0)
    (hinv : ContinuousWithinAt (Function.invFunOn Ψ Θ) (Ψ '' Θ) 0)
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) {G : F →L[ℝ] E}
    (hG : ∀ θ ∈ Θ, G (Ψ' (θ - θ0)) = θ - θ0)
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) :
    HadamardDiff φ Dφ Ψb (evalContSubmodule (linfEval F Θ) Θ θ0)
      (fun z => G (-(z ⟨θ0, hθ0⟩))) := by
  refine (hadamardDirDiff_and_isLinearOn_iff (evalContSubmodule (linfEval F Θ) Θ θ0)).1
    ⟨hadamardDirDiff_zeroMap_linf hθ0 hΨb hinj hzero hinv
      (frechetDirDiff_of_hasFDerivWithinAt hdiff) G.continuous.continuousAt
      (fun θ hθ t _ => by rw [map_smul, hG θ hθ])
      (fun _ _ => G.continuous.continuousAt) hφ hΨD, fun x _ y _ => ?_, fun c x _ => ?_⟩
  · show G (-((x + y : lp (fun _ : Θ => F) ∞) ⟨θ0, hθ0⟩)) =
      G (-(x ⟨θ0, hθ0⟩)) + G (-(y ⟨θ0, hθ0⟩))
    rw [FunLike.coe_add, Pi.add_apply, neg_add, map_add]
  · show G (-((c • x : lp (fun _ : Θ => F) ∞) ⟨θ0, hθ0⟩)) = c • G (-(x ⟨θ0, hθ0⟩))
    rw [FunLike.coe_smul, Pi.smul_apply, ← smul_neg, map_smul]

/-- **Example 3.10.37** (Z-estimators, van der Vaart and Wellner (2023), p. 544): if
`θ̂_n = φ(Ψ_n)` solves `Ψ_n(θ̂_n) = 0` (`Ψ_n ∈ D_φ`), `r_n → ∞` and `r_n(Ψ_n − Ψ) ⇝ ℤ` in
`ℓ^∞(Θ, 𝕃)` with `ℤ` concentrated on compacts of maps continuous at `θ₀` (the book: `√n` and
almost all sample paths continuous at `θ₀`), then under the hypotheses of
`hadamardDirDiff_zeroMap_linf_of_ident` with a continuous `G` (the book's injectivity hypothesis
gives the well-separated-zero condition by `ident_of_injOn`), `r_n(θ̂_n − θ₀) ⇝ G(−ℤ(θ₀))`
(the book's `−Ψ̇_{θ₀}⁻¹ℤ(θ₀)`). A corollary of `HadamardDirDiff.weakConv_map`. Theorem 3.3.1
(`weakConv_dirDiff`) gives the same conclusion under weaker conditions (p. 544). -/
theorem weakConv_zeroMap_linf {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ)
    [MeasurableSpace (lp (fun _ : Θ => F) ∞)] [BorelSpace (lp (fun _ : Θ => F) ∞)]
    [MeasurableSpace E] [BorelSpace E] {Ψ Ψ' : E → F}
    {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') {G : F → E} (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Ψn : ∀ n, Ω n → lp (fun _ : Θ => F) ∞} (hΨn : ∀ n ω, Ψn n ω ∈ Dφ)
    {L : Measure (lp (fun _ : Θ => F) ∞)} [IsFiniteMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (Ψn n ω - Ψb)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ evalContSubmodule (linfEval F Θ) Θ θ0 ∧
      L Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (φ (Ψn n ω) - θ0)) atTop
      (L.map fun z => G (-(z ⟨θ0, hθ0⟩))) := by
  have hHad := hadamardDirDiff_zeroMap_linf_of_ident hθ0 hΨb hzero hident hdiff
    hG.continuousAt hGinv (fun _ _ => hG.continuousAt) hφ hΨD
  have hev : Continuous fun z : lp (fun _ : Θ => F) ∞ => z ⟨θ0, hθ0⟩ :=
    (lp.evalCLM ℝ (fun _ : Θ => F) ∞ ⟨θ0, hθ0⟩).continuous
  have := hHad.weakConv_map (hG.comp hev.neg) hr hΨn hconv hcpt
  rwa [zeroMap_linf_base_eq_of_ident hΨb hident hφ hΨD] at this

end Linf

/-! ### The bootstrap of Z-estimators -/

section Bootstrap

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E]

/-- **The bootstrap of Z-estimators** (the bootstrap counterpart of Example 3.10.37, van der
Vaart and Wellner (2023), p. 544, through Theorem 3.10.11, p. 524, in general form), for an
additive inverse `G`. Perturbation form of `hadamardDirDiff_zeroMap`: the estimator is
`θ̂_n = φ(P_n)` with `P_n = Ψ_n − Ψ` (a zero of `Ψ + ev(P_n)`), the bootstrap estimator
`θ̂*_n = φ(P̂_n)` with `P̂_n = Ψ*_n − Ψ`, so `r_n(P̂_n − P_n) = r_n(Ψ*_n − Ψ_n)`. Bootstrap weights
follow any law `ξ_n` (the model of `HadamardDirDiff.standardBootstrap_of_additive_weights`).
If `r_n(Ψ_n − Ψ) ⇝ L`, `L` is concentrated on compacts inside the tangent set, the bootstrap
of `Ψ_n` is consistent in outer probability, `G` is continuous and additive on
`−ev_{θ₀}(tangent set)`, then the conditional law of `r_n(θ̂*_n − θ̂_n)` consistently estimates
`L ∘ (z ↦ G(−ev_{θ₀}(z)))⁻¹`. In the linear case (`hadamardDiff_zeroMap`) `G` is linear. -/
theorem tendsto_measure_dBL_bootstrap_zeroMap {Θ : Set E} {θ0 : E} {Ψ Ψ' : E → F}
    {ev : E → D →L[ℝ] F} {C : ℝ} {φ : D → E} {Dφ : Set D} {G : F → E}
    (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (hφ0 : φ 0 = θ0)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hev : ∀ θ ∈ Θ, ‖ev θ‖ ≤ C) (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hGadd : ∀ x ∈ evalContSubmodule ev Θ θ0, ∀ y ∈ evalContSubmodule ev Θ θ0,
      G (-(ev θ0 (x + y))) = G (-(ev θ0 x)) + G (-(ev θ0 y)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • Pn n ω) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ evalContSubmodule ev Θ θ0 ∧
      L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
        (L.map fun z => G (-(ev θ0 z)))}) atTop (𝓝 0) := by
  have hHad := hadamardDirDiff_zeroMap hφ hφ0 hzero hident hev hdiff hG.continuousAt hGinv
    (fun _ _ => hG.continuousAt)
  have hconv' : WeakConv μ (fun n ω => r n • (Pn n ω - 0)) atTop L := by
    simp only [sub_zero]
    exact hconv
  exact hHad.standardBootstrap_of_additive_weights (hG.comp (ev θ0).continuous.neg)
    (fun x hx y hy => (evalContSubmodule ev Θ θ0).add_mem hx hy) hGadd hr hPn hPh hPhm hφm
    hconv' hcpt hboot

omit [MeasurableSpace E] [BorelSpace E] in
/-- The local domain condition of `tendsto_measure_dBL_numericalBootstrap_zeroMap` when every
small perturbation has a zero: if `D_φ` contains the ball of radius `ρ > 0` around `0`,
`r_n P_n ⇝ L` with `L` concentrated on compacts and `r_n → ∞`, and `s_n → 0`, then for every
`R` the outer probability that `P_n + s_n h ∉ D_φ` for some `‖h‖ ≤ R` tends to `0`. -/
theorem tendsto_measure_exists_not_mem_of_ball_subset {Dφ : Set D} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ d : D, ‖d‖ < ρ → d ∈ Dφ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Pn : ∀ n, Ω n → D} {L : Measure D} [IsFiniteMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • Pn n ω) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => μ n {ω | ∃ h : D, ‖h‖ ≤ R ∧ Pn n ω + s n • h ∉ Dφ}) atTop (𝓝 0) := by
  have hT := tendsto_measure_lt_norm_inv_smul hconv hcpt hr (half_pos hρ)
  have hsR : Tendsto (fun n => s n * |R|) atTop (𝓝 0) := by simpa using hs0.mul_const |R|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hr.eventually_gt_atTop 0, hsR.eventually (gt_mem_nhds (half_pos hρ))]
    with n hrn hsn
  refine measure_mono fun ω hω => ?_
  obtain ⟨h, hh, hnot⟩ := hω
  show ρ / 2 < ‖(r n)⁻¹ • (r n • Pn n ω)‖
  rw [inv_smul_smul₀ hrn.ne']
  by_contra hle
  rw [not_lt] at hle
  refine hnot (hball _ ?_)
  have h1 := norm_add_le (Pn n ω) (s n • h)
  rw [norm_smul, Real.norm_of_nonneg (hs n).le] at h1
  have h2 : s n * ‖h‖ ≤ s n * |R| :=
    mul_le_mul_of_nonneg_left (hh.trans (le_abs_self R)) (hs n).le
  linarith

/-- **The numerical-derivative bootstrap of Z-estimators** (Fang and Santos (2019), Theorem 3.2,
p. 390, with Lemma S.3.8, Supplementary Appendix p. 23; applied to Lemma 3.10.36 of van der
Vaart and Wellner (2023), p. 544, in the form `hadamardDirDiff_zeroMap`). For a nonadditive
`G` (e.g. a kinked estimating equation) the standard bootstrap is in general inconsistent; the
numerical derivative `φ̂'_n(h) = (φ(P_n + s_n h) − φ(P_n))/s_n` with `s_n ↓ 0`, `r_n s_n → ∞`,
applied to a consistent bootstrap `G*_n` of `L` (e.g. `r_n(Ψ*_n − Ψ_n)`), consistently estimates
the law of `G(−ev_{θ₀}(ℤ))`, `ℤ ∼ L`. Perturbation form as in
`tendsto_measure_dBL_bootstrap_zeroMap`.

**Domain condition.** The numerical derivative evaluates `φ` at `P_n + s_n h`. The theorem
needs `P_n ∈ D_φ` (the estimator exists) and the *local* condition `hdom`: for every radius `R`,
the outer probability that `P_n + s_n h ∉ D_φ` for some `‖h‖ ≤ R` tends to `0` (through
`HadamardDirDiff.derivEstConsistent_numerical_of_weakConv_local`). It holds when `D_φ`
contains a ball around `0`, i.e. all small perturbations have a zero
(`tendsto_measure_exists_not_mem_of_ball_subset`), e.g. `D_φ = D` in
`hadamardDirDiff_kinkedZero`. The global condition "`P_n + s_n h ∈ D_φ` for all `h`" of
`HadamardDirDiff.derivEstConsistent_numerical_of_weakConv` is equivalent to `D_φ = D` and never
holds for `D = ℓ^∞(Θ, 𝕃)`, `D_φ = Z(Θ, 𝕃)` (the perturbation `−Ψ + c`, `c ≠ 0` constant, has no
zero); for `ℓ^∞` even the local condition fails in general, since a small discontinuous
perturbation can jump over `0`. -/
theorem tendsto_measure_dBL_numericalBootstrap_zeroMap {Θ : Set E} {θ0 : E} {Ψ Ψ' : E → F}
    {ev : E → D →L[ℝ] F} {C : ℝ} {φ : D → E} {Dφ : Set D} {G : F → E}
    (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (hφ0 : φ 0 = θ0)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hev : ∀ θ ∈ Θ, ‖ev θ‖ ≤ C) (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Pn : ∀ n, Ω n → D}
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • Pn n ω) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ evalContSubmodule ev Θ θ0 ∧
      L Kᶜ ≤ ENNReal.ofReal η)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0))
    (hrs : Tendsto (fun n => r n * s n) atTop atTop) (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hdom : ∀ R : ℝ, Tendsto (fun n => μ n {ω | ∃ h : D, ‖h‖ ≤ R ∧ Pn n ω + s n • h ∉ Dφ})
      atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable
      (fun w => (s n)⁻¹ • (φ (Pn n ω + s n • Gs n ω w) - φ (Pn n ω))) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => (s n)⁻¹ • (φ (Pn n ω + s n • Gs n ω w) - φ (Pn n ω)))
        (L.map fun z => G (-(ev θ0 z)))}) atTop (𝓝 0) := by
  have hHad := hadamardDirDiff_zeroMap hφ hφ0 hzero hident hev hdiff hG.continuousAt hGinv
    (fun _ _ => hG.continuousAt)
  have hcont : Continuous fun z => G (-(ev θ0 z)) := hG.comp (ev θ0).continuous.neg
  have hconv' : WeakConv μ (fun n ω => r n • (Pn n ω - 0)) atTop L := by
    simp only [sub_zero]
    exact hconv
  have := WeakConv.isProbabilityMeasure hconv
  have hA4 : DerivEstConsistent μ
      (fun n ω h => (s n)⁻¹ • (φ (Pn n ω + s n • h) - φ (Pn n ω)))
      (fun z => G (-(ev θ0 z))) (evalContSubmodule ev Θ θ0) :=
    HadamardDirDiff.derivEstConsistent_numerical_of_weakConv_local (θh := Pn) hHad hcont hr
      hconv' hcpt hs hs0 hrs (fun n ω => by simpa using hPn n ω) (fun R => by
        simpa using hdom R)
  exact tendsto_measure_dBL_derivBootstrap_weights (ψ := fun z => G (-(ev θ0 z)))
    (φh := fun n ω h => (s n)⁻¹ • (φ (Pn n ω + s n • h) - φ (Pn n ω))) hcont hGm hφm hcpt
    hboot hA4

end Bootstrap

/-! ### Non-vacuity: a kinked estimating equation with bounded continuous perturbations -/

section Kinked

open BoundedContinuousFunction

/-- A zero of `θ ↦ 2θ + |θ| + d(θ)` for a bounded continuous perturbation `d : ℝ →ᵇ ℝ` (one
exists, `kinkedZero_spec`); the library's own example of a zero map `φ` with `D_φ` the whole
space. -/
noncomputable def kinkedZero (d : ℝ →ᵇ ℝ) : ℝ := by
  classical exact if h : ∃ θ : ℝ, 2 * θ + |θ| + d θ = 0 then h.choose else 0

/-- Every bounded continuous perturbation of `Ψ(θ) = 2θ + |θ|` has a zero, in `[−‖d‖, ‖d‖]`, by
the intermediate value theorem; `kinkedZero d` is one. -/
theorem kinkedZero_spec (d : ℝ →ᵇ ℝ) :
    2 * kinkedZero d + |kinkedZero d| + d (kinkedZero d) = 0 := by
  have hex : ∃ θ : ℝ, 2 * θ + |θ| + d θ = 0 := by
    have hM : 0 ≤ ‖d‖ := norm_nonneg d
    have hcont : ContinuousOn (fun θ : ℝ => 2 * θ + |θ| + d θ) (Icc (-‖d‖) ‖d‖) :=
      (((continuous_const.mul continuous_id).add continuous_abs).add d.continuous).continuousOn
    have h1 : |d ‖d‖| ≤ ‖d‖ := by
      have := d.norm_coe_le_norm ‖d‖
      rwa [Real.norm_eq_abs] at this
    have h2 : |d (-‖d‖)| ≤ ‖d‖ := by
      have := d.norm_coe_le_norm (-‖d‖)
      rwa [Real.norm_eq_abs] at this
    have hlo : 2 * (-‖d‖) + |-‖d‖| + d (-‖d‖) ≤ 0 := by
      rw [abs_neg, abs_of_nonneg hM]
      linarith [(abs_le.1 h2).2]
    have hhi : 0 ≤ 2 * ‖d‖ + |‖d‖| + d ‖d‖ := by
      rw [abs_of_nonneg hM]
      linarith [(abs_le.1 h1).1]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith : -‖d‖ ≤ ‖d‖) hcont ⟨hlo, hhi⟩
    exact ⟨θ, hθ⟩
  unfold kinkedZero
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **Non-vacuity of `hadamardDirDiff_zeroMap`** (the library's own example): the estimating
equation `Ψ(θ) = 2θ + |θ|` is not differentiable at its zero `θ₀ = 0`, so the book's
Lemma 3.10.36 does not apply; with bounded continuous perturbations `d : ℝ →ᵇ ℝ`
(`ev_θ(d) = d(θ)`), the zero map `kinkedZero` is defined on the whole space and is Hadamard
directionally differentiable at `0` tangentially to the whole space, with the nonlinear
derivative `z ↦ min(−z(0), −z(0)/3)` (`G(y) = min(y, y/3)` inverts `Ψ'(h) = 2h + |h|`). -/
theorem hadamardDirDiff_kinkedZero :
    HadamardDirDiff kinkedZero univ 0 univ (fun z : ℝ →ᵇ ℝ => min (-z 0) (-z 0 / 3)) := by
  obtain ⟨hdiff, -, hGcont, -, hGinv, -⟩ := frechetDirDiff_two_mul_add_abs
  have hφ : ∀ d ∈ (univ : Set (ℝ →ᵇ ℝ)), kinkedZero d ∈ (univ : Set ℝ) ∧
      (fun θ : ℝ => 2 * θ + |θ|) (kinkedZero d) + evalCLM ℝ (kinkedZero d) d = 0 :=
    fun d _ => ⟨trivial, by simpa using kinkedZero_spec d⟩
  have hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ (univ : Set ℝ),
      ‖(fun θ : ℝ => 2 * θ + |θ|) θ‖ < δ → ‖θ - 0‖ < ε := by
    refine fun ε hε => ⟨ε, hε, fun θ _ hθ => lt_of_le_of_lt ?_ hθ⟩
    simp only [sub_zero, Real.norm_eq_abs]
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_neg h, show 2 * θ + -θ = θ by ring, abs_of_neg h]
  have hev : ∀ θ ∈ (univ : Set ℝ), ‖(evalCLM ℝ θ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ)‖ ≤ 1 := fun θ _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      simpa using f.norm_coe_le_norm θ
  have hcore := hadamardDirDiff_zeroMap (Θ := (univ : Set ℝ)) (θ0 := (0 : ℝ))
    (Ψ := fun θ : ℝ => 2 * θ + |θ|)
    (Ψ' := fun h : ℝ => 2 * h + |h|) (ev := fun θ => evalCLM ℝ θ) (G := fun y => min y (y / 3))
    hφ (zeroMap_zero_eq hφ (mem_univ 0) hident) (by simp) hident hev hdiff
    hGcont.continuousAt hGinv (fun _ _ => hGcont.continuousAt)
  have hsub : (univ : Set (ℝ →ᵇ ℝ)) ⊆
      (evalContSubmodule (fun θ : ℝ => (evalCLM ℝ θ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ)) univ (0 : ℝ) :
        Set (ℝ →ᵇ ℝ)) :=
    fun z _ => by
      show ContinuousWithinAt (fun θ => (evalCLM ℝ θ : (ℝ →ᵇ ℝ) →L[ℝ] ℝ) z) univ 0
      exact z.continuous.continuousWithinAt
  exact hcore.mono hsub

/-- The derivative of `hadamardDirDiff_kinkedZero` is not additive (take the constants `1` and
`−1`), so the standard bootstrap theorem `tendsto_measure_dBL_bootstrap_zeroMap` does not apply,
while `tendsto_measure_dBL_numericalBootstrap_zeroMap` does (its domain condition is trivial for
`D_φ = univ`). -/
theorem kinkedZeroDeriv_not_additive :
    ∃ x y : ℝ →ᵇ ℝ, min (-(x + y) 0) (-(x + y) 0 / 3) ≠
      min (-x 0) (-x 0 / 3) + min (-y 0) (-y 0 / 3) := by
  refine ⟨const ℝ 1, const ℝ (-1), ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, const_apply]
  norm_num

end Kinked

end ZEstimator

end EmpiricalProcess
