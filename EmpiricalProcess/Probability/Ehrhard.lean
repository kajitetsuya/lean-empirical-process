/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianHeatFlow
import EmpiricalProcess.Probability.GeometricBorell
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Ehrhard–Latała–Borell inequality

van der Vaart and Wellner (2023), Appendix A.2, Proposition A.2.7 (p. 607): for a Gaussian
random element `X` of a separable Banach space, Borel sets `A, B` and `λ ∈ (0, 1)`,
`Φ⁻¹(P(X ∈ λA + (1 − λ)B)) ≥ λ Φ⁻¹(P(X ∈ A)) + (1 − λ) Φ⁻¹(P(X ∈ B))`, where `Φ` is the
distribution function of `N(0, 1)`. Throughout `γ = N(0, I_E)` is the standard Gaussian measure on
a finite-dimensional real inner product space `E`.

## Main results

* `ehrhardGap_nonneg`: **the maximum principle** of the book's proof (pp. 608–609) for
  `C(t, x, y) = Φ⁻¹(u_h(t, λx + (1 − λ)y)) − λ Φ⁻¹(u_f(t, x)) − (1 − λ) Φ⁻¹(u_g(t, y))`,
  `u_f(t, x) = E f(x + √t Z)`, for smooth `f, g, h` with values in compact subintervals of
  `(0, 1)` (`SmoothBounded`).
* `cdf_le_stdGaussian_add_of_isCompact`: compact `A, B`, strict hypotheses.
* `exists_sigmaCompact_subset_add`: **Proposition A.2.7 for `γ`**, Borel `A, B`: if
  `Φ(a) ≤ γ(A)` and `Φ(b) ≤ γ(B)` then `λA + (1 − λ)B` contains a σ-compact set `S` with
  `γ(S) ≥ Φ(λa + (1 − λ)b)`; `cdf_quantile_le_of_subset_add`: the book's `Φ⁻¹` form.
* `exists_sigmaCompact_subset_add_map`: every Gaussian law `m + TZ` of finite rank in a real
  normed space (in particular every Gaussian measure on a finite-dimensional space).
* `cdf_le_gaussianSeq_add`, `exists_measurableSet_subset_add_gaussianSeq`: `N(0, 1)^ℕ` on `ℝ^ℕ`.
* `exists_measurableSet_subset_seriesPreimage_add`, `exists_measurableSet_subset_preimage_add`:
  **Proposition A.2.7 for a Gaussian series** `X = ∑ⱼ Zⱼ hⱼ` in a real Banach space.
* Non-vacuity: `exists_sigmaCompact_subset_add_Iic`,
  `exists_measurableSet_subset_seriesPreimage_add_Iic` (half-lines, where the bound is sharp).

## Method

The book's (Borell's) argument. Compact `A, B` are approximated by smooth cut-offs: `f = β` on
`A`, `f = α` off `A^δ`; `g` likewise for `B`; `h = η` on the closed `δ`-enlargement of
`C = λA + (1 − λ)B` and `h = α_h` off `C^{2δ}`, with `α < β < η < 1` and
`λ Φ⁻¹(2α) + (1 − λ) Φ⁻¹(β) ≤ Φ⁻¹(α_h)` (and symmetrically), so that `C(0, ·, ·) ≥ 0`
(`ehrhardGap_zero_nonneg`) and, since `u_f(t, x) ≤ 2α` for large `‖x‖` uniformly in `t ∈ [0, 1]`
(`heatFlow_le_of_far`), `C ≥ 0` off a compact set. If `C < 0` somewhere, `D = εt + C` attains a
negative minimum on `[0, 1] × E × E` at some `t > 0`. There, the first-order conditions in `x`
and in `y` along an orthonormal basis `bᵢ` give `∂ᵢF = ∂ᵢH = ∂ᵢG` (`F = Φ⁻¹ ∘ u_f` etc.); the
second-order condition along the diagonal direction `(bᵢ, bᵢ)` gives
`∂ᵢᵢH − λ∂ᵢᵢF − (1 − λ)∂ᵢᵢG ≥ 0`; and with `∂ₜU = ½ ∑ᵢ (∂ᵢᵢU − U (∂ᵢU)²)` for each of `F, G, H`
(`hasDerivAt_quantile_time`, from the heat equation `GaussianHeatFlow.hasDerivAt_heatFlow_time`)
this gives `∂ₜC ≥ −½ ∑ᵢ (∂ᵢH)² C ≥ 0`, so `∂ₜD > 0`, contradicting minimality from the left.
At `t = 1`, `x = y = 0` this is the inequality for `E f(Z), E g(Z), E h(Z)`; letting `α_h → 0`
and `δ → 0` gives it for `A, B` (continuity of `γ` along the enlargements of the compact `C`),
and inner regularity gives Borel sets. Infinite dimension: for `A, B ⊆ ℝ^ℕ` the sections at a
tail `w` satisfy `(λA + (1 − λ)B)_w ⊇ λA_w + (1 − λ)B_w`; the finite-dimensional inequality
applies to the sections and `γₙ(A_w) → P(A)` in probability
(`GeometricBorell.exists_gaussianSeq_seqSection_lt_le`).

## Deviations from the book

* **Route of the maximum principle.** The book writes `Cₜ = 𝒜C + b₁ · Cₓ + b₂ · C_y − aC` with
  an elliptic operator `𝒜` and uses that the Hessian is nonnegative definite at a minimum
  (Problem A.2.12). Here only the diagonal second derivatives along `(bᵢ, bᵢ)` and the first
  derivatives along `bᵢ` are used, through the one-variable functions `s ↦ C(t, x + s bᵢ, y)`,
  `s ↦ C(t, x, y + s bᵢ)`, `s ↦ C(t, x + s bᵢ, y + s bᵢ)`; at the minimum the identity
  `Cₜ = ½ ∑ᵢ ∂²_{(bᵢ, bᵢ)} C − ½ |∇H|² C` replaces the general equation.
* **`Φ`-form.** For real `a, b` with `Φ(a) ≤ P(A)`, `Φ(b) ≤ P(B)` the conclusion is
  `Φ(λa + (1 − λ)b) ≤ P(…)`. With `a = Φ⁻¹(P(A))`, `b = Φ⁻¹(P(B))` this is the book's inequality;
  it also covers the conventions of the book's footnote: nothing to prove if `P(A) = 0` or
  `P(B) = 0`, and probability `1` for `λA + (1 − λ)B` if `P(A) = 1` and `P(B) > 0`.
* **Measurability.** The book reads the left side in the completion (`λA + (1 − λ)B` is analytic).
  Here the conclusion is a Borel (in finite dimension σ-compact) subset of `λA + (1 − λ)B`, or of
  the event `{X ∈ λA + (1 − λ)B}`, with the stated probability (inner-measure form), which
  implies every such reading.
* **Generality and the Banach-space case.** Proved for the standard Gaussian measure on any
  finite-dimensional real inner product space, for every law `m + TZ` with `T` continuous linear
  from a finite-dimensional space into any real normed space (non-centred allowed), for
  `N(0, 1)^ℕ`, and for Gaussian series `X = ∑ⱼ Zⱼ hⱼ` almost surely in a real Banach space with
  any sequence `hⱼ` (completeness only). The book reduces a general Gaussian random element of a
  separable Banach space to the finite-dimensional case through its series representation (van
  der Vaart and van Zanten (2008), Section 4, cited in the proof of Proposition A.2.13). Here the
  results are stated for Gaussian series through the hypothesis `hX` of
  `exists_measurableSet_subset_preimage_add`; the non-centred case `X = m + ∑ⱼ Zⱼ hⱼ` follows by
  translation (`exists_measurableSet_subset_preimage_add_of_add`). The representation is proved
  in `GaussianSeriesRepresentation.lean`, and `GaussianBanachIsoperimetry.lean` derives the
  proposition for every Gaussian measure on a separable Banach space
  (`GaussianBanach.exists_sigmaCompact_subset_add_of_isGaussian`) and every Gaussian random
  element (`GaussianBanach.exists_measurableSet_subset_preimage_add_of_map_eq`).
-/

namespace EmpiricalProcess
namespace Ehrhard

open MeasureTheory ProbabilityTheory Real Set Filter Metric GaussianHeatFlow
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
/-- `Φ⁻¹` on `(0, 1)`. -/
local notation "Ψ" => GaussianIsoperimetry.stdGaussianQuantile
/-- The Gaussian isoperimetric profile `φ ∘ Φ⁻¹`. -/
local notation "𝓘" => GaussianIsoperimetry.gaussianIsoperimetricProfile

/-! ### Calculus facts on the line -/

/-- **Second-order necessary condition for a minimum.** If `φ` has derivative `φ' s` at every
`s`, `φ'` has derivative `c` at `0`, and `φ` attains its minimum at `0`, then `c ≥ 0`. -/
lemma nonneg_of_isMinOn_of_hasDerivAt {φ φ' : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : HasDerivAt φ' c 0) (hmin : ∀ s, φ 0 ≤ φ s) :
    0 ≤ c := by
  by_contra hc
  push Not at hc
  have h0 : φ' 0 = 0 :=
    (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin) (hφ 0))
  -- `φ'(s)/s → c < 0`, so `φ' < 0` just to the right of `0`
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hφ').mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope φ' 0 s < 0 := hsl.eventually (gt_mem_nhds hc)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, slope φ' 0 s < 0 := by
    rcases (mem_nhdsGT_iff_exists_Ioo_subset).1 hev with ⟨u, hu, hsub⟩
    exact ⟨u, hu, fun s hs => hsub hs⟩
  have hneg : ∀ s ∈ Ioo 0 δ, φ' s < 0 := fun s hs => by
    have := hδ s hs
    rw [slope_def_field, h0, sub_zero, sub_zero] at this
    exact (div_neg_iff.1 this).resolve_left (fun h => (lt_asymm hs.1 h.2).elim) |>.1
  -- strict decrease on `[0, δ/2]`
  have hanti : StrictAntiOn φ (Icc 0 (δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (fun s _ => (hφ s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hφ s).deriv]
    exact hneg s ⟨hs.1, by linarith [hs.2]⟩
  have := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith [hmin (δ / 2)]

/-- **First-order condition at a minimum from the left.** If `ψ` has derivative `d` at `t > 0`
and `ψ(τ) ≥ ψ(t)` for `τ ∈ (0, t)`, then `d ≤ 0`. -/
lemma nonpos_of_hasDerivAt_of_le_left {ψ : ℝ → ℝ} {d t : ℝ} (hψ : HasDerivAt ψ d t)
    (ht : 0 < t) (hmin : ∀ τ ∈ Ioo 0 t, ψ t ≤ ψ τ) : d ≤ 0 := by
  by_contra hd
  push Not at hd
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hψ).mono_left (nhdsLT_le_nhdsNE t)
  have hev : ∀ᶠ τ in 𝓝[<] t, 0 < slope ψ t τ := hsl.eventually (lt_mem_nhds hd)
  have hev2 : ∀ᶠ τ in 𝓝[<] t, τ ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  obtain ⟨τ, h1, h2⟩ := (hev.and hev2).exists
  rw [slope_def_field] at h1
  have hτ : τ - t < 0 := by linarith [h2.2]
  have := hmin τ h2
  have : (ψ τ - ψ t) / (τ - t) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hτ.le
  linarith

/-! ### Smooth bounded functions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The directional derivative `D_v f = Df(·) v`. -/
noncomputable def dirDeriv (f : E → ℝ) (v : E) : E → ℝ := fun y => fderiv ℝ f y v

/-- The class of functions used in the smooth form of the Ehrhard inequality: twice continuously
differentiable, with compactly supported derivative and values in `[m, M] ⊆ (0, 1)`. -/
structure SmoothBounded (f : E → ℝ) (m M : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  hasCompactSupport_fderiv : HasCompactSupport (fderiv ℝ f)
  pos : 0 < m
  lt_one : M < 1
  mem : ∀ x, f x ∈ Icc m M

namespace SmoothBounded

variable {f : E → ℝ} {m M : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma differentiable (hf : SmoothBounded f m M) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous (hf : SmoothBounded f m M) : Continuous f := hf.differentiable.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma abs_le (hf : SmoothBounded f m M) (y : E) : |f y| ≤ 1 := by
  rw [_root_.abs_le]
  exact ⟨by linarith [hf.pos, (hf.mem y).1], by linarith [hf.lt_one, (hf.mem y).2]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_bound_fderiv (hf : SmoothBounded f m M) : ∃ K, ∀ y, ‖fderiv ℝ f y‖ ≤ K :=
  hf.hasCompactSupport_fderiv.exists_bound_of_continuous
    (hf.contDiff.continuous_fderiv (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma contDiff_dirDeriv (hf : SmoothBounded f m M) (v : E) : ContDiff ℝ 1 (dirDeriv f v) :=
  (hf.contDiff.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma differentiable_dirDeriv (hf : SmoothBounded f m M) (v : E) :
    Differentiable ℝ (dirDeriv f v) :=
  (hf.contDiff_dirDeriv v).differentiable one_ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma hasCompactSupport_dirDeriv (hf : SmoothBounded f m M) (v : E) :
    HasCompactSupport (dirDeriv f v) :=
  hf.hasCompactSupport_fderiv.comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_bound_dirDeriv (hf : SmoothBounded f m M) (v : E) :
    ∃ K, ∀ y, |dirDeriv f v y| ≤ K := by
  obtain ⟨K, hK⟩ := (hf.hasCompactSupport_dirDeriv v).exists_bound_of_continuous
    (hf.differentiable_dirDeriv v).continuous
  exact ⟨K, fun y => by rw [← Real.norm_eq_abs]; exact hK y⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_bound_fderiv_dirDeriv (hf : SmoothBounded f m M) (v : E) :
    ∃ K, ∀ y, ‖fderiv ℝ (dirDeriv f v) y‖ ≤ K :=
  (hf.hasCompactSupport_dirDeriv v).fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
    ((hf.contDiff_dirDeriv v).continuous_fderiv (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_bound_dirDeriv_dirDeriv (hf : SmoothBounded f m M) (v w : E) :
    ∃ K, ∀ y, |dirDeriv (dirDeriv f v) w y| ≤ K := by
  obtain ⟨K, hK⟩ := hf.exists_bound_fderiv_dirDeriv v
  refine ⟨K * ‖w‖, fun y => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (dirDeriv f v) y).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hK y) (norm_nonneg w))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_dirDeriv_dirDeriv (hf : SmoothBounded f m M) (v w : E) :
    Continuous (dirDeriv (dirDeriv f v) w) :=
  ((hf.contDiff_dirDeriv v).continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma heatFlow_mem (hf : SmoothBounded f m M) (t : ℝ) (x : E) :
    heatFlow f t x ∈ Ioo 0 1 :=
  ⟨hf.pos.trans_le (le_heatFlow hf.continuous (fun y => (hf.mem y).2) (fun y => (hf.mem y).1)
      t x),
    (heatFlow_le hf.continuous (fun y => (hf.mem y).2) (fun y => (hf.mem y).1) t x).trans_lt
      hf.lt_one⟩

/-- First derivative of `s ↦ Φ⁻¹(u_f(t, x + s v))`. -/
theorem hasDerivAt_quantile_line (hf : SmoothBounded f m M) (t : ℝ) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Ψ (heatFlow f t (x + s • v)))
      ((𝓘 (heatFlow f t (x + s • v)))⁻¹ * heatFlow (dirDeriv f v) t (x + s • v)) s := by
  obtain ⟨K, hK⟩ := hf.exists_bound_fderiv
  have hu := hf.heatFlow_mem t (x + s • v)
  have h1 := hasDerivAt_heatFlow_line hf.differentiable hf.abs_le hK t x v s
  have h2 := (GaussianIsoperimetry.hasDerivAt_stdGaussianQuantile hu.1 hu.2).comp s h1
  rw [← GaussianIsoperimetry.gaussianIsoperimetricProfile_of_mem hu.1 hu.2] at h2
  exact h2

/-- Second derivative of `s ↦ Φ⁻¹(u_f(t, x + s v))`: the derivative of its first derivative is
`Φ⁻¹(u) W² + I(u)⁻¹ u_{vv}` with `W = I(u)⁻¹ u_v`. -/
theorem hasDerivAt_quantile_line_deriv (hf : SmoothBounded f m M) (t : ℝ) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ =>
        (𝓘 (heatFlow f t (x + s • v)))⁻¹ * heatFlow (dirDeriv f v) t (x + s • v))
      (Ψ (heatFlow f t (x + s • v)) *
          ((𝓘 (heatFlow f t (x + s • v)))⁻¹ * heatFlow (dirDeriv f v) t (x + s • v)) ^ 2 +
        (𝓘 (heatFlow f t (x + s • v)))⁻¹ *
          heatFlow (dirDeriv (dirDeriv f v) v) t (x + s • v)) s := by
  obtain ⟨K, hK⟩ := hf.exists_bound_fderiv
  obtain ⟨K1, hK1⟩ := hf.exists_bound_dirDeriv v
  obtain ⟨K2, hK2⟩ := hf.exists_bound_fderiv_dirDeriv v
  have hu := hf.heatFlow_mem t (x + s • v)
  have hI := GaussianIsoperimetry.gaussianIsoperimetricProfile_pos hu.1 hu.2
  have h1 := hasDerivAt_heatFlow_line hf.differentiable hf.abs_le hK t x v s
  have h2 := hasDerivAt_heatFlow_line (hf.differentiable_dirDeriv v) hK1 hK2 t x v s
  have h3 := (GaussianIsoperimetry.hasDerivAt_gaussianIsoperimetricProfile hu.1 hu.2).comp s h1
  have h4 := (h3.inv hI.ne').mul h2
  refine h4.congr_deriv ?_
  have e1 : (fun y => fderiv ℝ f y v) = dirDeriv f v := rfl
  have e2 : (fun y => fderiv ℝ (dirDeriv f v) y v) = dirDeriv (dirDeriv f v) v := rfl
  simp only [Function.comp_apply, Pi.inv_apply, e1, e2]
  field_simp

/-- Time derivative of `τ ↦ Φ⁻¹(u_f(τ, x))` at `t > 0`: `I(u)⁻¹ · ½ ∑ᵢ u_{bᵢbᵢ}`. -/
theorem hasDerivAt_quantile_time (hf : SmoothBounded f m M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun τ => Ψ (heatFlow f τ x))
      ((𝓘 (heatFlow f t x))⁻¹ *
        ((1 / 2) * ∑ i, heatFlow (dirDeriv (dirDeriv f (b i)) (b i)) t x)) t := by
  obtain ⟨K, hK⟩ := hf.exists_bound_fderiv
  have hK2 : ∃ K2, ∀ i y, ‖fderiv ℝ (dirDeriv f (b i)) y‖ ≤ K2 := by
    choose K2 hK2 using fun i => hf.exists_bound_fderiv_dirDeriv (b i)
    exact ⟨∑ i, |K2 i|, fun i y => (hK2 i y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K2 i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))⟩
  obtain ⟨K2, hK2⟩ := hK2
  have hu := hf.heatFlow_mem t x
  have h1 := hasDerivAt_heatFlow_time b hf.differentiable hf.abs_le hK
    (fun i => hf.differentiable_dirDeriv (b i)) hK2 ht x
  have h2 := (GaussianIsoperimetry.hasDerivAt_stdGaussianQuantile hu.1 hu.2).comp t h1
  rw [← GaussianIsoperimetry.gaussianIsoperimetricProfile_of_mem hu.1 hu.2] at h2
  exact h2

end SmoothBounded


/-! ### The maximum principle -/

/-- The function of Borell's proof:
`C(t, x, y) = Φ⁻¹(u_h(t, λx + (1 − λ)y)) − λ Φ⁻¹(u_f(t, x)) − (1 − λ) Φ⁻¹(u_g(t, y))`. -/
noncomputable def ehrhardGap (f g h : E → ℝ) (lam t : ℝ) (x y : E) : ℝ :=
  Ψ (heatFlow h t (lam • x + (1 - lam) • y)) - lam * Ψ (heatFlow f t x) -
    (1 - lam) * Ψ (heatFlow g t y)

lemma SmoothBounded.continuous_quantile_heatFlow {f : E → ℝ} {m M : ℝ}
    (hf : SmoothBounded f m M) : Continuous fun p : ℝ × E => Ψ (heatFlow f p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hu := hf.heatFlow_mem p.1 p.2
  exact (GaussianIsoperimetry.continuousAt_stdGaussianQuantile hu.1 hu.2).comp
    (f := fun p : ℝ × E => heatFlow f p.1 p.2)
    (continuous_heatFlow hf.continuous hf.abs_le).continuousAt

/-- **The maximum principle of Borell's proof of the Ehrhard inequality** (vdV&W (2023), proof of
Proposition A.2.7, pp. 608–609). For `f, g, h` smooth with compactly supported derivatives and
values in compact subintervals of `(0, 1)`, and `0 < λ < 1`: if `C(0, ·, ·) ≥ 0` and `C ≥ 0` on
`[0, 1] × {(x, y) : max(‖x‖, ‖y‖) > R}` for some `R`, then `C ≥ 0` on `[0, 1] × E × E`. -/
theorem ehrhardGap_nonneg {f g h : E → ℝ} {mf Mf mg Mg mh Mh : ℝ}
    (hf : SmoothBounded f mf Mf) (hg : SmoothBounded g mg Mg) (hh : SmoothBounded h mh Mh)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h0 : ∀ x y, 0 ≤ ehrhardGap f g h lam 0 x y)
    (hinf : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, R < ‖x‖ ∨ R < ‖y‖ →
      0 ≤ ehrhardGap f g h lam t x y) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, 0 ≤ ehrhardGap f g h lam t x y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, x0, y0, hneg⟩ := hcon
  obtain ⟨R, hR⟩ := hinf
  set G := ehrhardGap f g h lam with hGdef
  set ε0 := -G t0 x0 y0 / 2 with hε0def
  have hε0 : 0 < ε0 := by rw [hε0def]; linarith
  set R' := max R (max ‖x0‖ ‖y0‖)
  set D : ℝ × E × E → ℝ := fun p => ε0 * p.1 + G p.1 p.2.1 p.2.2 with hDdef
  have hDc : Continuous D := by
    have h1 := hh.continuous_quantile_heatFlow.comp (continuous_fst.prodMk
      ((continuous_const.smul (continuous_fst.comp continuous_snd)).add
        (continuous_const.smul (continuous_snd.comp continuous_snd))) :
        Continuous fun p : ℝ × E × E => (p.1, lam • p.2.1 + (1 - lam) • p.2.2))
    have h2 := hf.continuous_quantile_heatFlow.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd) : Continuous fun p : ℝ × E × E => (p.1, p.2.1))
    have h3 := hg.continuous_quantile_heatFlow.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd) : Continuous fun p : ℝ × E × E => (p.1, p.2.2))
    exact (continuous_const.mul continuous_fst).add
      ((h1.sub (continuous_const.mul h2)).sub (continuous_const.mul h3))
  set Kset : Set (ℝ × E × E) := Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : E) R' ×ˢ closedBall (0 : E) R')
  have hK : IsCompact Kset :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hp0 : (t0, x0, y0) ∈ Kset :=
    ⟨ht0, mem_closedBall_zero_iff.2 (le_max_of_le_right (le_max_left _ _)),
      mem_closedBall_zero_iff.2 (le_max_of_le_right (le_max_right _ _))⟩
  obtain ⟨⟨ts, xs, ys⟩, hps, hmin⟩ := hK.exists_isMinOn ⟨_, hp0⟩ hDc.continuousOn
  have hDs : D (ts, xs, ys) ≤ -ε0 := by
    have := hmin hp0
    simp only [mem_ofPred_eq, hDdef] at this
    simp only [hDdef]
    have hG0 : G t0 x0 y0 = -2 * ε0 := by rw [hε0def]; ring
    nlinarith [mul_le_mul_of_nonneg_left ht0.2 hε0.le]
  have hglob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, D (ts, xs, ys) ≤ D (t, x, y) := by
    intro t ht x y
    by_cases hxy : ‖x‖ ≤ R' ∧ ‖y‖ ≤ R'
    · exact hmin ⟨ht, mem_closedBall_zero_iff.2 hxy.1, mem_closedBall_zero_iff.2 hxy.2⟩
    · have hRR : R ≤ R' := le_max_left _ _
      have hout : R < ‖x‖ ∨ R < ‖y‖ := by
        rcases not_and_or.1 hxy with h | h
        · exact Or.inl (lt_of_le_of_lt hRR (not_le.1 h))
        · exact Or.inr (lt_of_le_of_lt hRR (not_le.1 h))
      have := hR t ht x y hout
      simp only [hDdef]
      nlinarith [ht.1]
  have hts : 0 < ts := by
    rcases eq_or_lt_of_le hps.1.1 with h | h
    · exfalso
      have := h0 xs ys
      have h' : ts = 0 := h.symm
      simp only [hDdef, h', mul_zero, zero_add] at hDs
      linarith
    · exact h
  have hGs : G ts xs ys < 0 := by
    simp only [hDdef] at hDs
    nlinarith
  have hspace : ∀ x y, G ts xs ys ≤ G ts x y := by
    intro x y
    have := hglob ts hps.1 x y
    simp only [hDdef] at this
    linarith
  -- notation at the minimum point
  set b := stdOrthonormalBasis ℝ E
  set zs := lam • xs + (1 - lam) • ys with hzs
  set uh := heatFlow h ts zs
  set uf := heatFlow f ts xs
  set ug := heatFlow g ts ys
  set Wh : _ → ℝ := fun i => (𝓘 uh)⁻¹ * heatFlow (dirDeriv h (b i)) ts zs
  set Wf : _ → ℝ := fun i => (𝓘 uf)⁻¹ * heatFlow (dirDeriv f (b i)) ts xs
  set Wg : _ → ℝ := fun i => (𝓘 ug)⁻¹ * heatFlow (dirDeriv g (b i)) ts ys
  set Sh : _ → ℝ := fun i => Ψ uh * Wh i ^ 2 +
    (𝓘 uh)⁻¹ * heatFlow (dirDeriv (dirDeriv h (b i)) (b i)) ts zs
  set Sf : _ → ℝ := fun i => Ψ uf * Wf i ^ 2 +
    (𝓘 uf)⁻¹ * heatFlow (dirDeriv (dirDeriv f (b i)) (b i)) ts xs
  set Sg : _ → ℝ := fun i => Ψ ug * Wg i ^ 2 +
    (𝓘 ug)⁻¹ * heatFlow (dirDeriv (dirDeriv g (b i)) (b i)) ts ys
  have hGval : G ts xs ys = Ψ uh - lam * Ψ uf - (1 - lam) * Ψ ug := rfl
  -- line derivatives at `s = 0`
  have line0 : ∀ {k : E → ℝ} {m M : ℝ}, SmoothBounded k m M → ∀ (p v : E),
      HasDerivAt (fun s : ℝ => Ψ (heatFlow k ts (p + s • v)))
        ((𝓘 (heatFlow k ts p))⁻¹ * heatFlow (dirDeriv k v) ts p) 0 := by
    intro k m M hk p v
    simpa using hk.hasDerivAt_quantile_line ts p v 0
  have lineScaled : ∀ {k : E → ℝ} {m M : ℝ}, SmoothBounded k m M → ∀ (p v : E) (c : ℝ),
      HasDerivAt (fun s : ℝ => Ψ (heatFlow k ts (p + (c * s) • v)))
        ((𝓘 (heatFlow k ts p))⁻¹ * heatFlow (dirDeriv k v) ts p * c) 0 := by
    intro k m M hk p v c
    have h1 := hk.hasDerivAt_quantile_line ts p v (c * 0)
    have h2 : HasDerivAt (fun s : ℝ => c * s) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have h3 := h1.comp (0 : ℝ) h2
    simp only [mul_zero, zero_smul, add_zero, Function.comp_def] at h3
    exact h3
  -- first-order conditions in `x` and in `y`
  have hWf : ∀ i, Wh i = Wf i := by
    intro i
    have e : ∀ s : ℝ, lam • (xs + s • b i) + (1 - lam) • ys = zs + (lam * s) • b i := by
      intro s; rw [hzs, smul_add, smul_smul]; abel
    have hd := ((lineScaled hh zs (b i) lam).sub ((line0 hf xs (b i)).const_mul lam)).sub_const
      ((1 - lam) * Ψ ug)
    have hfun : (fun s : ℝ => G ts (xs + s • b i) ys) = fun s =>
        Ψ (heatFlow h ts (zs + (lam * s) • b i)) - lam * Ψ (heatFlow f ts (xs + s • b i)) -
          (1 - lam) * Ψ ug := by
      funext s; rw [hGdef]; unfold ehrhardGap; rw [e]
    have hd2 : HasDerivAt (fun s : ℝ => G ts (xs + s • b i) ys) (Wh i * lam - lam * Wf i) 0 := by
      rw [hfun]; exact hd
    have hlm : IsLocalMin (fun s : ℝ => G ts (xs + s • b i) ys) 0 :=
      Eventually.of_forall fun s => by simpa using hspace (xs + s • b i) ys
    have := hlm.hasDerivAt_eq_zero hd2
    have : lam * (Wh i - Wf i) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hl0.ne'
    · linarith
  have hWg : ∀ i, Wh i = Wg i := by
    intro i
    have e : ∀ s : ℝ, lam • xs + (1 - lam) • (ys + s • b i) = zs + ((1 - lam) * s) • b i := by
      intro s; rw [hzs, smul_add, smul_smul]; abel
    have hd := ((lineScaled hh zs (b i) (1 - lam)).sub_const (lam * Ψ uf)).sub
      ((line0 hg ys (b i)).const_mul (1 - lam))
    have hfun : (fun s : ℝ => G ts xs (ys + s • b i)) = fun s =>
        Ψ (heatFlow h ts (zs + ((1 - lam) * s) • b i)) - lam * Ψ uf -
          (1 - lam) * Ψ (heatFlow g ts (ys + s • b i)) := by
      funext s; rw [hGdef]; unfold ehrhardGap; rw [e]
    have hd2 : HasDerivAt (fun s : ℝ => G ts xs (ys + s • b i))
        (Wh i * (1 - lam) - (1 - lam) * Wg i) 0 := by
      rw [hfun]; exact hd
    have hlm : IsLocalMin (fun s : ℝ => G ts xs (ys + s • b i)) 0 :=
      Eventually.of_forall fun s => by simpa using hspace xs (ys + s • b i)
    have := hlm.hasDerivAt_eq_zero hd2
    have : (1 - lam) * (Wh i - Wg i) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · linarith
  -- second-order condition along the diagonal direction `(bᵢ, bᵢ)`
  have hS : ∀ i, 0 ≤ Sh i - lam * Sf i - (1 - lam) * Sg i := by
    intro i
    have e : ∀ s : ℝ, lam • (xs + s • b i) + (1 - lam) • (ys + s • b i) = zs + s • b i := by
      intro s; rw [hzs, smul_add, smul_add]
      rw [smul_smul, smul_smul, ← add_assoc]
      rw [show lam • xs + (lam * s) • b i + (1 - lam) • ys + ((1 - lam) * s) • b i =
        lam • xs + (1 - lam) • ys + ((lam * s) • b i + ((1 - lam) * s) • b i) by abel,
        ← add_smul]
      congr 2; ring
    set A : (E → ℝ) → E → ℝ → ℝ := fun k p s =>
      (𝓘 (heatFlow k ts (p + s • b i)))⁻¹ * heatFlow (dirDeriv k (b i)) ts (p + s • b i)
    have hφ : ∀ s, HasDerivAt (fun s : ℝ => G ts (xs + s • b i) (ys + s • b i))
        (A h zs s - lam * A f xs s - (1 - lam) * A g ys s) s := by
      intro s
      have hd := ((hh.hasDerivAt_quantile_line ts zs (b i) s).sub
        ((hf.hasDerivAt_quantile_line ts xs (b i) s).const_mul lam)).sub
        ((hg.hasDerivAt_quantile_line ts ys (b i) s).const_mul (1 - lam))
      have hfun : (fun s : ℝ => G ts (xs + s • b i) (ys + s • b i)) = fun s =>
          Ψ (heatFlow h ts (zs + s • b i)) - lam * Ψ (heatFlow f ts (xs + s • b i)) -
            (1 - lam) * Ψ (heatFlow g ts (ys + s • b i)) := by
        funext s; rw [hGdef]; unfold ehrhardGap; rw [e]
      rw [hfun]
      exact hd
    have hφ' : HasDerivAt (fun s => A h zs s - lam * A f xs s - (1 - lam) * A g ys s)
        (Sh i - lam * Sf i - (1 - lam) * Sg i) 0 := by
      have hd := ((hh.hasDerivAt_quantile_line_deriv ts zs (b i) 0).sub
        ((hf.hasDerivAt_quantile_line_deriv ts xs (b i) 0).const_mul lam)).sub
        ((hg.hasDerivAt_quantile_line_deriv ts ys (b i) 0).const_mul (1 - lam))
      simp only [zero_smul, add_zero] at hd
      exact hd
    refine nonneg_of_isMinOn_of_hasDerivAt hφ hφ' fun s => ?_
    simpa using hspace (xs + s • b i) (ys + s • b i)
  -- time derivative at the minimum point
  set Th := (𝓘 uh)⁻¹ * ((1 / 2) * ∑ i, heatFlow (dirDeriv (dirDeriv h (b i)) (b i)) ts zs)
  set Tf := (𝓘 uf)⁻¹ * ((1 / 2) * ∑ i, heatFlow (dirDeriv (dirDeriv f (b i)) (b i)) ts xs)
  set Tg := (𝓘 ug)⁻¹ * ((1 / 2) * ∑ i, heatFlow (dirDeriv (dirDeriv g (b i)) (b i)) ts ys)
  have hψ : HasDerivAt (fun τ => D (τ, xs, ys)) (ε0 + (Th - lam * Tf - (1 - lam) * Tg)) ts := by
    have hd := ((hasDerivAt_id ts).const_mul ε0).add
      (((hh.hasDerivAt_quantile_time b hts zs).sub
        ((hf.hasDerivAt_quantile_time b hts xs).const_mul lam)).sub
        ((hg.hasDerivAt_quantile_time b hts ys).const_mul (1 - lam)))
    simp only [mul_one, id] at hd
    exact hd
  have hψle : ε0 + (Th - lam * Tf - (1 - lam) * Tg) ≤ 0 :=
    nonpos_of_hasDerivAt_of_le_left hψ hts fun τ hτ =>
      hglob τ ⟨hτ.1.le, hτ.2.le.trans hps.1.2⟩ xs ys
  have hT : Th - lam * Tf - (1 - lam) * Tg =
      ∑ i, (1 / 2) * ((Sh i - lam * Sf i - (1 - lam) * Sg i) - Wh i ^ 2 * G ts xs ys) := by
    simp only [Th, Tf, Tg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hWf i
    have h2 := hWg i
    simp only [Sh, Sf, Sg, hGval]
    rw [← h1, ← h2]
    ring
  have hT0 : 0 ≤ Th - lam * Tf - (1 - lam) * Tg := by
    rw [hT]
    refine Finset.sum_nonneg fun i _ => ?_
    have := hS i
    nlinarith [sq_nonneg (Wh i)]
  linarith


/-! ### Smooth approximation of indicators -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth function equal to `hi` on a closed set `K`, to `lo` off a bounded open set `U ⊇ K`,
and with values in `[lo, hi]`. -/
lemma exists_smoothBounded_cutoff {K U : Set E} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUb : Bornology.IsBounded U) {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : hi < 1) :
    ∃ f : E → ℝ, SmoothBounded f lo hi ∧ (∀ x ∈ K, f x = hi) ∧ (∀ x ∉ U, f x = lo) := by
  obtain ⟨χ, hχc, hχ01, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) hU hK hKU
  have hχ0 : ∀ x ∉ U, χ x = 0 := fun x hx => by
    rw [← hχs] at hx; exact Function.notMem_support.1 hx
  have hχm : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => hχ01 (mem_range_self x)
  refine ⟨fun x => lo + (hi - lo) * χ x, ⟨contDiff_const.add (contDiff_const.mul hχc), ?_, hlo,
    hhi, fun x => ⟨?_, ?_⟩⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have hcs : HasCompactSupport fun x => (hi - lo) * χ x :=
      HasCompactSupport.intro hUb.isCompact_closure fun x hx => by
        rw [hχ0 x fun h => hx (subset_closure h), mul_zero]
    have := hcs.fderiv (𝕜 := ℝ)
    convert this using 1
    funext x
    exact fderiv_const_add _
  · nlinarith [(hχm x).1]
  · nlinarith [(hχm x).2]
  · simp [(hχ1 x).1 hx]
  · simp [hχ0 x hx]

lemma quantile_le_quantile {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) : Ψ p ≤ Ψ q :=
  GaussianIsoperimetry.strictMonoOn_stdGaussianQuantile.monotoneOn ⟨hp0, hpq.trans_lt hq1⟩
    ⟨hp0.trans_le hpq, hq1⟩ hpq

omit [MeasurableSpace E] [BorelSpace E] in
lemma heatFlow_one [MeasurableSpace E] (f : E → ℝ) :
    heatFlow f 1 0 = ∫ z, f z ∂stdGaussian E := by
  simp [heatFlow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The convex combination of points within `δ` of `A` and of `B` is within `δ` of
`λA + (1 − λ)B`. -/
lemma mem_thickening_add {A B : Set E} {lam δ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {x y : E}
    (hx : x ∈ thickening δ A) (hy : y ∈ thickening δ B) :
    lam • x + (1 - lam) • y ∈ thickening δ (lam • A + (1 - lam) • B) := by
  have hl1' : 0 < 1 - lam := by linarith
  obtain ⟨a', ha', hxa⟩ := mem_thickening_iff.1 hx
  obtain ⟨b', hb', hyb⟩ := mem_thickening_iff.1 hy
  refine mem_thickening_iff.2 ⟨lam • a' + (1 - lam) • b',
    Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb'), ?_⟩
  rw [dist_eq_norm]
  have : lam • x + (1 - lam) • y - (lam • a' + (1 - lam) • b') =
      lam • (x - a') + (1 - lam) • (y - b') := by
    simp only [smul_sub]; abel
  rw [this]
  calc ‖lam • (x - a') + (1 - lam) • (y - b')‖
      ≤ ‖lam • (x - a')‖ + ‖(1 - lam) • (y - b')‖ := norm_add_le _ _
    _ = lam * dist x a' + (1 - lam) * dist y b' := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0.le,
          Real.norm_of_nonneg hl1'.le, dist_eq_norm, dist_eq_norm]
    _ < lam * δ + (1 - lam) * δ := by
        have := mul_lt_mul_of_pos_left hxa hl0
        have := mul_lt_mul_of_pos_left hyb hl1'
        linarith
    _ = δ := by ring

omit [BorelSpace E] in
/-- The initial condition `C(0, ·, ·) ≥ 0` for the cut-off functions. -/
lemma ehrhardGap_zero_nonneg {A B : Set E} {f g h : E → ℝ} {lam δ α α' β η αh c : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hf : SmoothBounded f α β) (hg : SmoothBounded g α β) (hh : SmoothBounded h αh η)
    (hfA : ∀ x ∉ thickening δ A, f x = α) (hgB : ∀ x ∉ thickening δ B, g x = α)
    (hhC : ∀ z ∈ cthickening δ (lam • A + (1 - lam) • B), h z = η)
    (hαα' : α ≤ α') (hα'β : α' < β) (hβη : β ≤ η) (hΨα' : Ψ α' = c)
    (hc1 : lam * c ≤ Ψ αh - (1 - lam) * Ψ β) (hc2 : (1 - lam) * c ≤ Ψ αh - lam * Ψ β) :
    ∀ x y, 0 ≤ ehrhardGap f g h lam 0 x y := by
  intro x y
  have hl1' : 0 < 1 - lam := by linarith
  simp only [ehrhardGap, heatFlow_zero]
  set z := lam • x + (1 - lam) • y
  have hα0 := hf.pos
  have hη1 := hh.lt_one
  have hβ1 : β < 1 := hβη.trans_lt hη1
  have hfx := hf.mem x
  have hgy := hg.mem y
  have hhz := hh.mem z
  have hΨh : Ψ αh ≤ Ψ (h z) := quantile_le_quantile hh.pos hhz.1 (hhz.2.trans_lt hη1)
  have hΨg : Ψ (g y) ≤ Ψ β := quantile_le_quantile (hα0.trans_le hgy.1) hgy.2 hβ1
  have hΨf : Ψ (f x) ≤ Ψ β := quantile_le_quantile (hα0.trans_le hfx.1) hfx.2 hβ1
  have hΨα : Ψ α ≤ c := by
    rw [← hΨα']; exact quantile_le_quantile hα0 hαα' (hα'β.trans hβ1)
  by_cases hx : x ∈ thickening δ A
  · by_cases hy : y ∈ thickening δ B
    · rw [hhC z (thickening_subset_cthickening _ _ (mem_thickening_add hl0 hl1 hx hy))]
      have hΨβη : Ψ β ≤ Ψ η := quantile_le_quantile (hα0.trans (lt_of_le_of_lt hαα' hα'β))
        hβη hη1
      nlinarith
    · rw [hgB y hy]
      nlinarith
  · rw [hfA x hx]
    nlinarith

/-- Far from a bounded set `S`, the heat flow of a cut-off function of `S` is small: if `k` takes
values in `[α, β]`, equals `α` off `S^δ`, `S ⊆ B(0, ρ)`, `0 ≤ t ≤ 1` and
`‖x‖ > ρ + δ + (β − α) E‖Z‖/α + 1`, then `u_k(t, x) ≤ 2α`. -/
lemma heatFlow_le_of_far {k : E → ℝ} {S : Set E} {α β ρ δ : ℝ} (hk : SmoothBounded k α β)
    (hαβ : α ≤ β) (hS : S ⊆ closedBall 0 ρ) (hkS : ∀ x ∉ thickening δ S, k x = α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E}
    (hx : ρ + δ + (β - α) * (∫ z, ‖z‖ ∂stdGaussian E) / α + 1 < ‖x‖) :
    heatFlow k t x ≤ 2 * α := by
  set mZ := ∫ z, ‖z‖ ∂stdGaussian E
  set r := ρ + δ
  have hα0 := hk.pos
  have hmZ : 0 ≤ mZ := integral_nonneg fun z => norm_nonneg z
  have hint : Integrable (fun z : E => ‖z‖) (stdGaussian E) :=
    GaussianConcentration.integrable_norm_stdGaussian
  have hq : 0 ≤ (β - α) * mZ / α := div_nonneg (mul_nonneg (by linarith) hmZ) hα0.le
  have hxr : 0 < ‖x‖ - r := by linarith
  have hpt : ∀ z, k (x + √t • z) ≤ α + (β - α) * (‖z‖ / (‖x‖ - r)) := by
    intro z
    by_cases hz : x + √t • z ∈ thickening δ S
    · have h1 : ‖x + √t • z‖ < r := by
        obtain ⟨s', hs', hd⟩ := mem_thickening_iff.1 hz
        have := mem_closedBall_zero_iff.1 (hS hs')
        have : ‖x + √t • z‖ ≤ ‖x + √t • z - s'‖ + ‖s'‖ := norm_le_norm_sub_add _ _
        rw [← dist_eq_norm] at this
        linarith
      have h2 : ‖x‖ ≤ ‖x + √t • z‖ + ‖z‖ := by
        have hst : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
        have : ‖x‖ ≤ ‖x + √t • z‖ + ‖√t • z‖ := by
          have := norm_sub_le (x + √t • z) (√t • z)
          simpa using this
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
        nlinarith [norm_nonneg z]
      have h3 : 1 ≤ ‖z‖ / (‖x‖ - r) := by
        rw [le_div_iff₀ hxr]; linarith
      have := (hk.mem (x + √t • z)).2
      nlinarith
    · rw [hkS _ hz]
      have : 0 ≤ ‖z‖ / (‖x‖ - r) := div_nonneg (norm_nonneg z) hxr.le
      nlinarith
  have hle : heatFlow k t x ≤ α + (β - α) * (mZ / (‖x‖ - r)) := by
    have hi2 : Integrable (fun z : E => (β - α) * (‖z‖ / (‖x‖ - r))) (stdGaussian E) :=
      (hint.div_const (‖x‖ - r)).const_mul (β - α)
    have hi1 : Integrable (fun z : E => α + (β - α) * (‖z‖ / (‖x‖ - r))) (stdGaussian E) :=
      (integrable_const α).add hi2
    have e : ∫ z, α + (β - α) * (‖z‖ / (‖x‖ - r)) ∂stdGaussian E =
        α + (β - α) * (mZ / (‖x‖ - r)) := by
      rw [integral_add (integrable_const α) hi2, integral_const, integral_const_mul,
        integral_div]
      simp [mZ]
    have := integral_mono (integrable_comp_of_bound hk.continuous hk.abs_le t x) hi1 hpt
    rw [e] at this
    exact this
  have hR : (β - α) * (mZ / (‖x‖ - r)) ≤ α := by
    rw [← mul_div_assoc, div_le_iff₀ hxr]
    have h1 : (β - α) * mZ = α * ((β - α) * mZ / α) := by
      rw [mul_div_cancel₀ _ hα0.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hα0.le
  linarith

/-- Lower bound for the integral of a function that equals `hi` on `K`. -/
lemma lo_add_mul_le_integral {k : E → ℝ} {lo hi : ℝ} (hk : SmoothBounded k lo hi) {K : Set E}
    (hKm : MeasurableSet K) (hkK : ∀ x ∈ K, k x = hi) :
    lo + (hi - lo) * (stdGaussian E).real K ≤ ∫ z, k z ∂stdGaussian E := by
  have hpt : ∀ z, lo + (hi - lo) * K.indicator (fun _ => (1 : ℝ)) z ≤ k z := by
    intro z
    by_cases hz : z ∈ K
    · simp [hz, hkK z hz]
    · simp only [indicator_of_notMem hz, mul_zero, add_zero]; exact (hk.mem z).1
  have hi2 : Integrable (fun z => (hi - lo) * K.indicator (fun _ => (1 : ℝ)) z)
      (stdGaussian E) := ((integrable_const (1 : ℝ)).indicator hKm).const_mul (hi - lo)
  have hint : Integrable (fun z => lo + (hi - lo) * K.indicator (fun _ => (1 : ℝ)) z)
      (stdGaussian E) := (integrable_const lo).add hi2
  have hk' : Integrable k (stdGaussian E) :=
    Integrable.of_bound hk.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hk.abs_le z)
  have e : ∫ z, lo + (hi - lo) * K.indicator (fun _ => (1 : ℝ)) z ∂stdGaussian E =
      lo + (hi - lo) * (stdGaussian E).real K := by
    rw [integral_add (integrable_const lo) hi2, integral_const, integral_const_mul,
      integral_indicator_const _ hKm]
    simp
  have := integral_mono hint hk' hpt
  rwa [e] at this

/-- Upper bound for the integral of a function that equals `lo` off `U`. -/
lemma integral_le_lo_add {k : E → ℝ} {lo hi : ℝ} (hk : SmoothBounded k lo hi) {U : Set E}
    (hUm : MeasurableSet U) (hkU : ∀ x ∉ U, k x = lo) :
    ∫ z, k z ∂stdGaussian E ≤ lo + (stdGaussian E).real U := by
  have hpt : ∀ z, k z ≤ lo + U.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ U
    · simp only [indicator_of_mem hz]
      linarith [(hk.mem z).2, hk.lt_one, hk.pos]
    · rw [hkU z hz, indicator_of_notMem hz, add_zero]
  have hk' : Integrable k (stdGaussian E) :=
    Integrable.of_bound hk.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hk.abs_le z)
  have hi2 : Integrable (fun z => U.indicator (fun _ => (1 : ℝ)) z) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator hUm
  have hint : Integrable (fun z => lo + U.indicator (fun _ => (1 : ℝ)) z) (stdGaussian E) :=
    (integrable_const lo).add hi2
  have e : ∫ z, lo + U.indicator (fun _ => (1 : ℝ)) z ∂stdGaussian E =
      lo + (stdGaussian E).real U := by
    rw [integral_add (integrable_const lo) hi2, integral_const, integral_indicator_const _ hUm]
    simp
  have := integral_mono hk' hint hpt
  rwa [e] at this

/-- The Ehrhard inequality for the integrals of the cut-off functions: the maximum principle
`ehrhardGap_nonneg` at `t = 1`, `x = y = 0`. -/
lemma quantile_integral_le {f g h : E → ℝ} {mf Mf mg Mg mh Mh lam : ℝ}
    (hf : SmoothBounded f mf Mf) (hg : SmoothBounded g mg Mg) (hh : SmoothBounded h mh Mh)
    (hl0 : 0 < lam) (hl1 : lam < 1) (h0 : ∀ x y, 0 ≤ ehrhardGap f g h lam 0 x y)
    (hinf : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, R < ‖x‖ ∨ R < ‖y‖ →
      0 ≤ ehrhardGap f g h lam t x y) :
    lam * Ψ (∫ z, f z ∂stdGaussian E) + (1 - lam) * Ψ (∫ z, g z ∂stdGaussian E) ≤
      Ψ (∫ z, h z ∂stdGaussian E) := by
  have key := ehrhardGap_nonneg hf hg hh hl0 hl1 h0 hinf 1 ⟨zero_le_one, le_rfl⟩ 0 0
  simp only [ehrhardGap, smul_zero, add_zero, heatFlow_one] at key
  linarith

/-- **Ehrhard's inequality for compact sets, approximate form.** For compact `A, B ⊆ E`,
`0 < λ < 1` and reals `a, b` with `Φ(a) < γ(A)`, `Φ(b) < γ(B)`, and every `δ, θ > 0`,
`Φ(λa + (1 − λ)b) ≤ θ + γ((λA + (1 − λ)B)^{2δ})`. -/
theorem cdf_le_add_stdGaussian_thickening {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a < (stdGaussian E).real A) (hb : Φ b < (stdGaussian E).real B)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    Φ (lam * a + (1 - lam) * b) ≤
      θ + (stdGaussian E).real (thickening (2 * δ) (lam • A + (1 - lam) • B)) := by
  set γ := stdGaussian E
  set C := lam • A + (1 - lam) • B with hCdef
  have hC : IsCompact C := (hA.smul lam).add (hB.smul (1 - lam))
  have hΦa := GaussianIsoperimetry.cdf_stdGaussian_pos a
  have hΦb := GaussianIsoperimetry.cdf_stdGaussian_pos b
  have hpA : 0 < γ.real A := hΦa.trans ha
  have hpB : 0 < γ.real B := hΦb.trans hb
  have hpA1 : γ.real A ≤ 1 := measureReal_le_one
  have hpB1 : γ.real B ≤ 1 := measureReal_le_one
  -- the levels
  obtain ⟨β, hβ0, hβ1, hβa, hβb⟩ : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ Φ a ≤ β * γ.real A ∧
      Φ b ≤ β * γ.real B := by
    refine ⟨max (Φ a / γ.real A) (Φ b / γ.real B), lt_max_of_lt_left (div_pos hΦa hpA),
      max_lt ((div_lt_one hpA).2 ha) ((div_lt_one hpB).2 hb), ?_, ?_⟩
    · rw [← div_le_iff₀ hpA]; exact le_max_left _ _
    · rw [← div_le_iff₀ hpB]; exact le_max_right _ _
  obtain ⟨αh, hαh0, hαhβ, hαhθ⟩ : ∃ αh : ℝ, 0 < αh ∧ αh < β ∧ αh ≤ θ :=
    ⟨min θ β / 2, half_pos (lt_min hθ hβ0), by linarith [min_le_right θ β],
      by linarith [min_le_left θ β]⟩
  set η := (1 + β) / 2 with hηdef
  have hβη : β < η := by rw [hηdef]; linarith
  have hη1 : η < 1 := by rw [hηdef]; linarith
  have hl1' : 0 < 1 - lam := by linarith
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, lam * c ≤ Ψ αh - (1 - lam) * Ψ β ∧
      (1 - lam) * c ≤ Ψ αh - lam * Ψ β := by
    refine ⟨min ((Ψ αh - (1 - lam) * Ψ β) / lam) ((Ψ αh - lam * Ψ β) / (1 - lam)), ?_, ?_⟩
    · have := min_le_left ((Ψ αh - (1 - lam) * Ψ β) / lam) ((Ψ αh - lam * Ψ β) / (1 - lam))
      rw [le_div_iff₀ hl0] at this; linarith
    · have := min_le_right ((Ψ αh - (1 - lam) * Ψ β) / lam) ((Ψ αh - lam * Ψ β) / (1 - lam))
      rw [le_div_iff₀ hl1'] at this; linarith
  have hΨαhβ : Ψ αh < Ψ β :=
    GaussianIsoperimetry.strictMonoOn_stdGaussianQuantile ⟨hαh0, hαhβ.trans hβ1⟩ ⟨hβ0, hβ1⟩ hαhβ
  have hcβ : c < Ψ β := by
    have : lam * c < lam * Ψ β := by nlinarith
    exact lt_of_mul_lt_mul_left this hl0.le
  have hα'0 : 0 < Φ c := GaussianIsoperimetry.cdf_stdGaussian_pos c
  have hα'β : Φ c < β := by
    rw [← GaussianIsoperimetry.cdf_stdGaussianQuantile hβ0 hβ1]
    exact GaussianIsoperimetry.strictMono_cdf_stdGaussian hcβ
  have hα0 : 0 < Φ c / 2 := half_pos hα'0
  have hαβ : Φ c / 2 < β := by linarith
  -- the smooth functions
  obtain ⟨f, hf, hfA, hfA'⟩ := exists_smoothBounded_cutoff hA.isClosed isOpen_thickening
    (self_subset_thickening hδ A) hA.isBounded.thickening hα0 hαβ hβ1
  obtain ⟨g, hg, hgB, hgB'⟩ := exists_smoothBounded_cutoff hB.isClosed isOpen_thickening
    (self_subset_thickening hδ B) hB.isBounded.thickening hα0 hαβ hβ1
  obtain ⟨h, hh, hhC, hhC'⟩ := exists_smoothBounded_cutoff isClosed_cthickening
    isOpen_thickening (cthickening_subset_thickening' (δ₁ := δ) (δ₂ := 2 * δ) (by linarith)
      (by linarith) C) hC.isBounded.thickening hαh0 (hαhβ.trans hβη) hη1
  have h0 := ehrhardGap_zero_nonneg (A := A) (B := B) hl0 hl1 hf hg hh hfA' hgB' hhC
    (by linarith) hα'β hβη.le (GaussianIsoperimetry.stdGaussianQuantile_cdf c) hc1 hc2
  -- coercivity
  obtain ⟨ρA, hρA⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨ρB, hρB⟩ := hB.isBounded.subset_closedBall 0
  set ρ := max ρA ρB
  set R := ρ + δ + (β - Φ c / 2) * (∫ z, ‖z‖ ∂γ) / (Φ c / 2) + 1
  have hinf : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, R < ‖x‖ ∨ R < ‖y‖ →
      0 ≤ ehrhardGap f g h lam t x y := by
    refine ⟨R, fun t ht x y hxy => ?_⟩
    simp only [ehrhardGap]
    set z := lam • x + (1 - lam) • y
    have huh := hh.heatFlow_mem t z
    have huf := hf.heatFlow_mem t x
    have hug := hg.heatFlow_mem t y
    have hΨh : Ψ αh ≤ Ψ (heatFlow h t z) := quantile_le_quantile hαh0
      (le_heatFlow hh.continuous (fun y => (hh.mem y).2) (fun y => (hh.mem y).1) t z) huh.2
    have hΨf : Ψ (heatFlow f t x) ≤ Ψ β := quantile_le_quantile huf.1
      (heatFlow_le hf.continuous (fun y => (hf.mem y).2) (fun y => (hf.mem y).1) t x) hβ1
    have hΨg : Ψ (heatFlow g t y) ≤ Ψ β := quantile_le_quantile hug.1
      (heatFlow_le hg.continuous (fun y => (hg.mem y).2) (fun y => (hg.mem y).1) t y) hβ1
    rcases hxy with hx | hy
    · have := heatFlow_le_of_far hf hαβ.le (hρA.trans (closedBall_subset_closedBall
        (le_max_left _ _))) hfA' ht hx
      have h2 : Ψ (heatFlow f t x) ≤ c := by
        rw [← GaussianIsoperimetry.stdGaussianQuantile_cdf c]
        exact quantile_le_quantile huf.1 (by linarith) (hα'β.trans hβ1)
      nlinarith
    · have := heatFlow_le_of_far hg hαβ.le (hρB.trans (closedBall_subset_closedBall
        (le_max_right _ _))) hgB' ht hy
      have h2 : Ψ (heatFlow g t y) ≤ c := by
        rw [← GaussianIsoperimetry.stdGaussianQuantile_cdf c]
        exact quantile_le_quantile hug.1 (by linarith) (hα'β.trans hβ1)
      nlinarith
  have key := quantile_integral_le hf hg hh hl0 hl1 h0 hinf
  -- lower bounds for `∫ f` and `∫ g`, upper bound for `∫ h`
  have hlowA := lo_add_mul_le_integral hf hA.isClosed.measurableSet hfA
  have hlowB := lo_add_mul_le_integral hg hB.isClosed.measurableSet hgB
  have hupC := integral_le_lo_add hh isOpen_thickening.measurableSet hhC'
  have hf1 := hf.heatFlow_mem 1 0
  have hg1 := hg.heatFlow_mem 1 0
  have hh1 := hh.heatFlow_mem 1 0
  rw [heatFlow_one] at hf1 hg1 hh1
  have hΨf : a ≤ Ψ (∫ z, f z ∂γ) := by
    rw [← GaussianIsoperimetry.stdGaussianQuantile_cdf a]
    exact quantile_le_quantile hΦa (by nlinarith) hf1.2
  have hΨg : b ≤ Ψ (∫ z, g z ∂γ) := by
    rw [← GaussianIsoperimetry.stdGaussianQuantile_cdf b]
    exact quantile_le_quantile hΦb (by nlinarith) hg1.2
  have hcomb : lam * a + (1 - lam) * b ≤ Ψ (∫ z, h z ∂γ) := by nlinarith
  have := GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone hcomb
  rw [GaussianIsoperimetry.cdf_stdGaussianQuantile hh1.1 hh1.2] at this
  linarith


/-! ### The Ehrhard inequality for Borel sets -/

/-- **Proposition A.2.7 for compact sets** (vdV&W (2023), p. 607). For compact `A, B ⊆ E`,
`0 < λ < 1` and reals `a, b` with `Φ(a) < γ(A)`, `Φ(b) < γ(B)`:
`Φ(λa + (1 − λ)b) ≤ γ(λA + (1 − λ)B)`. -/
theorem cdf_le_stdGaussian_add_of_isCompact {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a < (stdGaussian E).real A) (hb : Φ b < (stdGaussian E).real B) :
    Φ (lam * a + (1 - lam) * b) ≤ (stdGaussian E).real (lam • A + (1 - lam) • B) := by
  set C := lam • A + (1 - lam) • B
  have hC : IsCompact C := (hA.smul lam).add (hB.smul (1 - lam))
  have hδ : ∀ r > 0, Φ (lam * a + (1 - lam) * b) ≤ (stdGaussian E).real (thickening r C) := by
    intro r hr
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    have := cdf_le_add_stdGaussian_thickening hA hB hl0 hl1 ha hb (half_pos hr) hθ
    rw [show 2 * (r / 2) = r by ring] at this
    linarith
  have hlim : Tendsto (fun r => (stdGaussian E).real (thickening r C)) (𝓝[>] 0)
      (𝓝 ((stdGaussian E).real C)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hC.isClosed)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => hδ r hr)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Inner regularity in the form used below. -/
lemma exists_isCompact_subset_lt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {A : Set X} (hA : MeasurableSet A) {q : ℝ}
    (hq : q < μ.real A) : ∃ K ⊆ A, IsCompact K ∧ q < μ.real K := by
  obtain ⟨K, hKA, hKc, hKm⟩ := hA.exists_isCompact_lt_add (measure_ne_top μ A)
    (ENNReal.ofReal_pos.2 (sub_pos.2 hq)).ne'
  refine ⟨K, hKA, hKc, ?_⟩
  have := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K,
    ENNReal.ofReal_ne_top⟩) hKm
  rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_pos.2 hq).le] at this
  change μ.real A < μ.real K + (μ.real A - q) at this
  linarith

/-- **Proposition A.2.7 (Ehrhard–Latała–Borell inequality) for the standard Gaussian measure on a
finite-dimensional space, with σ-compact witnesses** (vdV&W (2023), p. 607). For Borel
`A, B ⊆ E`, `0 < λ < 1` and reals `a, b` with `Φ(a) ≤ γ(A)` and `Φ(b) ≤ γ(B)`, the set
`λA + (1 − λ)B` contains a countable union `S` of compact sets with
`γ(S) ≥ Φ(λa + (1 − λ)b)`. The hypotheses hold with a sharp conclusion for half-lines
(`exists_sigmaCompact_subset_add_Iic`). -/
theorem exists_sigmaCompact_subset_add {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a ≤ (stdGaussian E).real A) (hb : Φ b ≤ (stdGaussian E).real B) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧ (⋃ k, K k) ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * a + (1 - lam) * b) ≤ (stdGaussian E).real (⋃ k, K k) := by
  set γ := stdGaussian E
  set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hu
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hKA : ∀ k, ∃ K ⊆ A, IsCompact K ∧ Φ (a - u k) < γ.real K := fun k =>
    exists_isCompact_subset_lt hA (lt_of_lt_of_le
      (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith [hu0 k])) ha)
  have hKB : ∀ k, ∃ K ⊆ B, IsCompact K ∧ Φ (b - u k) < γ.real K := fun k =>
    exists_isCompact_subset_lt hB (lt_of_lt_of_le
      (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith [hu0 k])) hb)
  choose KA hKAA hKAc hKAm using hKA
  choose KB hKBB hKBc hKBm using hKB
  refine ⟨fun k => lam • KA k + (1 - lam) • KB k,
    fun k => ((hKAc k).smul lam).add ((hKBc k).smul (1 - lam)), ?_, ?_⟩
  · refine iUnion_subset fun k => ?_
    exact Set.add_subset_add (Set.smul_set_mono (hKAA k)) (Set.smul_set_mono (hKBB k))
  · have hmeas : MeasurableSet (⋃ k, lam • KA k + (1 - lam) • KB k) :=
      MeasurableSet.iUnion fun k =>
        (((hKAc k).smul lam).add ((hKBc k).smul (1 - lam))).isClosed.measurableSet
    have hlow : ∀ k, Φ (lam * (a - u k) + (1 - lam) * (b - u k)) ≤
        γ.real (⋃ k, lam • KA k + (1 - lam) • KB k) := fun k =>
      (cdf_le_stdGaussian_add_of_isCompact (hKAc k) (hKBc k) hl0 hl1 (hKAm k)
        (hKBm k)).trans (measureReal_mono (subset_iUnion (fun k =>
          lam • KA k + (1 - lam) • KB k) k))
    have hu' : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k => Φ (lam * (a - u k) + (1 - lam) * (b - u k))) atTop
        (𝓝 (Φ (lam * a + (1 - lam) * b))) := by
      have h1 : Tendsto (fun k => lam * (a - u k) + (1 - lam) * (b - u k)) atTop
          (𝓝 (lam * (a - 0) + (1 - lam) * (b - 0))) :=
        ((tendsto_const_nhds.sub hu').const_mul lam).add
          ((tendsto_const_nhds.sub hu').const_mul (1 - lam))
      simp only [sub_zero] at h1
      exact (GaussianIsoperimetry.continuous_cdf_stdGaussian.tendsto _).comp h1
    exact le_of_tendsto' hlim hlow


/-! ### Gaussian measures: affine images of the standard Gaussian -/

omit [BorelSpace E] in
/-- **Proposition A.2.7 for a Gaussian measure of finite rank** (vdV&W (2023), p. 607). Let `ν`
be the law of `m + T Z`, `Z ~ N(0, I_E)`, for a continuous linear map `T : E → F` into a real normed
space `F` and `m ∈ F` (every Gaussian measure on a finite-dimensional space is of this form).
For Borel `A, B ⊆ F`, `0 < λ < 1` and reals `a, b` with `Φ(a) ≤ ν(A)`, `Φ(b) ≤ ν(B)`, the set
`λA + (1 − λ)B` contains a countable union `S` of compact sets with `ν(S) ≥ Φ(λa + (1 − λ)b)`.
It contains the standard case (`T = id`, `m = 0`), whose hypotheses can hold
(`exists_sigmaCompact_subset_add_Iic`). -/
theorem exists_sigmaCompact_subset_add_map [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (T : E →L[ℝ] F) (m : F)
    {A B : Set F} (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a ≤ ((stdGaussian E).map fun x => m + T x).real A)
    (hb : Φ b ≤ ((stdGaussian E).map fun x => m + T x).real B) :
    ∃ K : ℕ → Set F, (∀ k, IsCompact (K k)) ∧ (⋃ k, K k) ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * a + (1 - lam) * b) ≤ ((stdGaussian E).map fun x => m + T x).real (⋃ k, K k) := by
  set τ : E → F := fun x => m + T x with hτ
  have hτc : Continuous τ := continuous_const.add T.continuous
  have hτm : Measurable τ := hτc.measurable
  rw [map_measureReal_apply hτm hA] at ha
  rw [map_measureReal_apply hτm hB] at hb
  obtain ⟨K, hKc, hKsub, hKm⟩ := exists_sigmaCompact_subset_add (hτm hA) (hτm hB) hl0 hl1 ha hb
  refine ⟨fun k => τ '' K k, fun k => (hKc k).image hτc, ?_, ?_⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, ⟨z, hz, rfl⟩⟩
    obtain ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ := hKsub (mem_iUnion.2 ⟨k, hz⟩)
    refine ⟨lam • τ a', Set.smul_mem_smul_set ha', (1 - lam) • τ b',
      Set.smul_mem_smul_set hb', ?_⟩
    simp only [hτ, map_add, map_smul, smul_add]
    module
  · have hmeas : MeasurableSet (⋃ k, τ '' K k) :=
      MeasurableSet.iUnion fun k => ((hKc k).image hτc).isClosed.measurableSet
    rw [map_measureReal_apply hτm hmeas]
    refine hKm.trans (measureReal_mono ?_)
    exact iUnion_subset fun k z hz => mem_iUnion.2 ⟨k, ⟨z, hz, rfl⟩⟩

/-- The product measure `N(0, 1)^n` on `ℝⁿ` is the image of the standard Gaussian measure on
Euclidean space `ℝⁿ` under the identification `EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ)`. -/
lemma gaussianFin_eq_map (n : ℕ) :
    GeometricBorell.gaussianFin n = (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      fun x => (0 : Fin n → ℝ) + (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap x := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_lhs => rw [← Measure.map_id (μ := GeometricBorell.gaussianFin n)]
  congr 1
  funext x
  simp only [id, Function.comp_apply, zero_add]
  rfl

/-- Ehrhard's inequality for `N(0, 1)^n` on `ℝⁿ = Fin n → ℝ`. -/
theorem exists_measurableSet_subset_add_gaussianFin {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    {a b : ℝ} (ha : Φ a ≤ (GeometricBorell.gaussianFin n).real A)
    (hb : Φ b ≤ (GeometricBorell.gaussianFin n).real B) :
    ∃ S, MeasurableSet S ∧ S ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * a + (1 - lam) * b) ≤ (GeometricBorell.gaussianFin n).real S := by
  have hmap := gaussianFin_eq_map n
  obtain ⟨K, hKc, hKsub, hKm⟩ := exists_sigmaCompact_subset_add_map
    (E := EuclideanSpace ℝ (Fin n)) (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap 0
    hA hB hl0 hl1 (by rw [← hmap]; exact ha) (by rw [← hmap]; exact hb)
  refine ⟨⋃ k, K k, MeasurableSet.iUnion fun k => (hKc k).isClosed.measurableSet, hKsub, ?_⟩
  rw [hmap]
  exact hKm


/-! ### The Gaussian sequence space and Gaussian series -/

section Sequence

open GeometricBorell

lemma seqJoin_add_smul {n : ℕ} (x₁ x₂ : Fin n → ℝ) (w : ℕ → ℝ) (lam : ℝ) :
    seqJoin n (lam • x₁ + (1 - lam) • x₂, w) =
      lam • seqJoin n (x₁, w) + (1 - lam) • seqJoin n (x₂, w) := by
  funext j
  by_cases hj : j < n
  · simp [seqJoin, hj]
  · simp only [seqJoin, hj, dite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma add_seqSection_subset (n : ℕ) (A B : Set (ℕ → ℝ)) (w : ℕ → ℝ) (lam : ℝ) :
    lam • seqSection n A w + (1 - lam) • seqSection n B w ⊆
      seqSection n (lam • A + (1 - lam) • B) w := by
  rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  change seqJoin n (lam • x₁ + (1 - lam) • x₂, w) ∈ lam • A + (1 - lam) • B
  rw [seqJoin_add_smul]
  exact Set.add_mem_add (Set.smul_mem_smul_set hx₁) (Set.smul_mem_smul_set hx₂)

/-- **Proposition A.2.7 in `ℝ^ℕ` with `N(0, 1)^ℕ`** (vdV&W (2023), p. 607; outer-measure form).
For Borel `A, B ⊆ ℝ^ℕ`, `0 < λ < 1` and reals `a, b` with `Φ(a) ≤ P(A)`, `Φ(b) ≤ P(B)`:
`P*(λA + (1 − λ)B) ≥ Φ(λa + (1 − λ)b)`. -/
theorem cdf_le_gaussianSeq_add {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a ≤ gaussianSeq.real A) (hb : Φ b ≤ gaussianSeq.real B) :
    Φ (lam * a + (1 - lam) * b) ≤ gaussianSeq.real (lam • A + (1 - lam) • B) := by
  set μ := gaussianSeq
  set T := lam • A + (1 - lam) • B
  have step : ∀ u > 0, Φ (lam * (a - u) + (1 - lam) * (b - u)) ≤ μ.real T := by
    intro u hu
    have ha' : Φ (a - u) < μ.real A :=
      lt_of_lt_of_le (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith)) ha
    have hb' : Φ (b - u) < μ.real B :=
      lt_of_lt_of_le (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith)) hb
    refine GeometricBorell.le_of_forall_one_sub_le_mul (cdf_nonneg _ _) (cdf_le_one _ _)
      fun η hη => ?_
    obtain ⟨N₁, hN₁⟩ := exists_gaussianSeq_seqSection_lt_le hA ha' (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := exists_gaussianSeq_seqSection_lt_le hB hb' (half_pos hη)
    set n := max N₁ N₂
    set badA := {w | (gaussianFin n).real (seqSection n A w) < Φ (a - u)}
    set badB := {w | (gaussianFin n).real (seqSection n B w) < Φ (b - u)}
    have hbadA : MeasurableSet badA :=
      measurableSet_lt (measurable_gaussianFin_seqSection n hA).ennreal_toReal measurable_const
    have hbadB : MeasurableSet badB :=
      measurableSet_lt (measurable_gaussianFin_seqSection n hB).ennreal_toReal measurable_const
    have hG := (hbadA.union hbadB).compl
    refine ⟨μ.real (badA ∪ badB)ᶜ, ?_, ?_⟩
    · rw [measureReal_compl (hbadA.union hbadB), probReal_univ]
      have := measureReal_union_le (μ := μ) badA badB
      have h1 := hN₁ n (le_max_left _ _)
      have h2 := hN₂ n (le_max_right _ _)
      linarith
    have hpt : ∀ w ∈ (badA ∪ badB)ᶜ, ENNReal.ofReal (Φ (lam * (a - u) + (1 - lam) * (b - u)))
        ≤ gaussianFin n (seqSection n T w) := by
      intro w hw
      simp only [badA, badB, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hw
      obtain ⟨S, hSm, hSsub, hSμ⟩ := exists_measurableSet_subset_add_gaussianFin
        (measurableSet_seqSection n hA w) (measurableSet_seqSection n hB w) hl0 hl1 hw.1 hw.2
      calc ENNReal.ofReal (Φ (lam * (a - u) + (1 - lam) * (b - u)))
          ≤ ENNReal.ofReal ((gaussianFin n).real S) := ENNReal.ofReal_le_ofReal hSμ
        _ ≤ gaussianFin n S := ENNReal.ofReal_toReal_le
        _ ≤ gaussianFin n (seqSection n T w) :=
            measure_mono (hSsub.trans (add_seqSection_subset n A B w lam))
    have hlint : ENNReal.ofReal (Φ (lam * (a - u) + (1 - lam) * (b - u))) * μ (badA ∪ badB)ᶜ
        ≤ μ T := by
      calc _ = ∫⁻ w, (badA ∪ badB)ᶜ.indicator
              (fun _ => ENNReal.ofReal (Φ (lam * (a - u) + (1 - lam) * (b - u)))) w ∂μ := by
            rw [lintegral_indicator_const hG]
        _ ≤ ∫⁻ w, gaussianFin n (seqSection n T w) ∂μ := by
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ (badA ∪ badB)ᶜ
            · rw [indicator_of_mem hw]; exact hpt w hw
            · rw [indicator_of_notMem hw]; exact zero_le
        _ ≤ μ T := lintegral_le_gaussianSeq n T
    have := ENNReal.toReal_mono (measure_ne_top μ T) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (cdf_nonneg _ _)] at this
  have hlim : Tendsto (fun u => Φ (lam * (a - u) + (1 - lam) * (b - u))) (𝓝[>] 0)
      (𝓝 (Φ (lam * a + (1 - lam) * b))) := by
    have h1 : Tendsto (fun u : ℝ => lam * (a - u) + (1 - lam) * (b - u)) (𝓝 0)
        (𝓝 (lam * (a - 0) + (1 - lam) * (b - 0))) :=
      ((tendsto_const_nhds.sub tendsto_id).const_mul lam).add
        ((tendsto_const_nhds.sub tendsto_id).const_mul (1 - lam))
    simp only [sub_zero] at h1
    exact ((GaussianIsoperimetry.continuous_cdf_stdGaussian.tendsto _).comp h1).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => step u hu)

/-- **Proposition A.2.7 in `ℝ^ℕ` with `N(0, 1)^ℕ`** (vdV&W (2023), p. 607; inner form). For
Borel `A, B ⊆ ℝ^ℕ`, `0 < λ < 1` and reals `a, b` with `Φ(a) ≤ P(A)`, `Φ(b) ≤ P(B)`, the set
`λA + (1 − λ)B` contains a Borel set `S` with `P(S) ≥ Φ(λa + (1 − λ)b)`. -/
theorem exists_measurableSet_subset_add_gaussianSeq {A B : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    {a b : ℝ} (ha : Φ a ≤ gaussianSeq.real A) (hb : Φ b ≤ gaussianSeq.real B) :
    ∃ S, MeasurableSet S ∧ S ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * a + (1 - lam) * b) ≤ gaussianSeq.real S := by
  set μ := gaussianSeq
  set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hu
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hKA : ∀ k, ∃ K ⊆ A, IsCompact K ∧ Φ (a - u k) < μ.real K := fun k =>
    exists_isCompact_subset_lt hA (lt_of_lt_of_le
      (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith [hu0 k])) ha)
  have hKB : ∀ k, ∃ K ⊆ B, IsCompact K ∧ Φ (b - u k) < μ.real K := fun k =>
    exists_isCompact_subset_lt hB (lt_of_lt_of_le
      (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith [hu0 k])) hb)
  choose KA hKAA hKAc hKAm using hKA
  choose KB hKBB hKBc hKBm using hKB
  have hc : ∀ k, IsCompact (lam • KA k + (1 - lam) • KB k) := fun k =>
    ((hKAc k).smul lam).add ((hKBc k).smul (1 - lam))
  refine ⟨⋃ k, lam • KA k + (1 - lam) • KB k,
    MeasurableSet.iUnion fun k => (hc k).isClosed.measurableSet, ?_, ?_⟩
  · refine iUnion_subset fun k => ?_
    exact Set.add_subset_add (Set.smul_set_mono (hKAA k)) (Set.smul_set_mono (hKBB k))
  · have hlow : ∀ k, Φ (lam * (a - u k) + (1 - lam) * (b - u k)) ≤
        μ.real (⋃ k, lam • KA k + (1 - lam) • KB k) := fun k =>
      (cdf_le_gaussianSeq_add (hKAc k).isClosed.measurableSet (hKBc k).isClosed.measurableSet
        hl0 hl1 (hKAm k).le (hKBm k).le).trans
        (measureReal_mono (subset_iUnion (fun k => lam • KA k + (1 - lam) • KB k) k))
    have hu' : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k => Φ (lam * (a - u k) + (1 - lam) * (b - u k))) atTop
        (𝓝 (Φ (lam * a + (1 - lam) * b))) := by
      have h1 : Tendsto (fun k => lam * (a - u k) + (1 - lam) * (b - u k)) atTop
          (𝓝 (lam * (a - 0) + (1 - lam) * (b - 0))) :=
        ((tendsto_const_nhds.sub hu').const_mul lam).add
          ((tendsto_const_nhds.sub hu').const_mul (1 - lam))
      simp only [sub_zero] at h1
      exact (GaussianIsoperimetry.continuous_cdf_stdGaussian.tendsto _).comp h1
    exact le_of_tendsto' hlim hlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
lemma add_seriesPreimage_subset (h : ℕ → V) (A B : Set V) (lam : ℝ) :
    lam • seriesPreimage h A + (1 - lam) • seriesPreimage h B ⊆
      seriesPreimage h (lam • A + (1 - lam) • B) := by
  rintro _ ⟨_, ⟨z₁, ⟨y₁, hy₁, ht₁⟩, rfl⟩, _, ⟨z₂, ⟨y₂, hy₂, ht₂⟩, rfl⟩, rfl⟩
  refine ⟨lam • y₁ + (1 - lam) • y₂,
    Set.add_mem_add (Set.smul_mem_smul_set hy₁) (Set.smul_mem_smul_set hy₂), ?_⟩
  have : (fun n => ∑ j ∈ Finset.range n, (lam • z₁ + (1 - lam) • z₂) j • h j) =
      fun n => lam • ∑ j ∈ Finset.range n, z₁ j • h j +
        (1 - lam) • ∑ j ∈ Finset.range n, z₂ j • h j := by
    funext n
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_smul, smul_smul]
  rw [this]
  exact (ht₁.const_smul lam).add (ht₂.const_smul (1 - lam))

variable [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Proposition A.2.7 (Ehrhard–Latała–Borell inequality) for Gaussian series, canonical
space.** Let `hⱼ` be a sequence in a real Banach space `V` and `X(z) = ∑ⱼ zⱼ hⱼ` (limit of the
partial sums, where it exists) under `z ~ N(0, 1)^ℕ`. For Borel `A, B ⊆ V`, `0 < λ < 1` and reals
`a, b` with `Φ(a) ≤ P(X ∈ A)`, `Φ(b) ≤ P(X ∈ B)`, the event `{X ∈ λA + (1 − λ)B}` contains a
Borel set of probability at least `Φ(λa + (1 − λ)b)` (vdV&W (2023), p. 607). The hypotheses hold
with a sharp conclusion for `X = Z₀` and half-lines
(`exists_measurableSet_subset_seriesPreimage_add_Iic`). -/
theorem exists_measurableSet_subset_seriesPreimage_add (h : ℕ → V) {A B : Set V}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    {a b : ℝ} (ha : Φ a ≤ gaussianSeq.real (seriesPreimage h A))
    (hb : Φ b ≤ gaussianSeq.real (seriesPreimage h B)) :
    ∃ S, MeasurableSet S ∧ S ⊆ seriesPreimage h (lam • A + (1 - lam) • B) ∧
      Φ (lam * a + (1 - lam) * b) ≤ gaussianSeq.real S := by
  obtain ⟨S, hSm, hSsub, hSμ⟩ := exists_measurableSet_subset_add_gaussianSeq
    (measurableSet_seriesPreimage h hA) (measurableSet_seriesPreimage h hB) hl0 hl1 ha hb
  exact ⟨S, hSm, hSsub.trans (add_seriesPreimage_subset h A B lam), hSμ⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Proposition A.2.7 (Ehrhard–Latała–Borell inequality)** (vdV&W (2023), p. 607), for a
Gaussian random element given by its series representation. Let `Z₀, Z₁, …` be i.i.d. `N(0, 1)`
on a probability space, `hⱼ` a sequence in a real Banach space `V`, and `X` a map with
`X = ∑ⱼ Zⱼ hⱼ` almost surely (limit of the partial sums). For Borel `A, B ⊆ V`, `0 < λ < 1` and
reals `a, b` with `Φ(a) ≤ P(X ∈ A)` and `Φ(b) ≤ P(X ∈ B)`, the event `{X ∈ λA + (1 − λ)B}`
contains a measurable set of probability at least `Φ(λa + (1 − λ)b)`; that is,
`Φ⁻¹(P_*(X ∈ λA + (1 − λ)B)) ≥ λ Φ⁻¹(P(X ∈ A)) + (1 − λ) Φ⁻¹(P(X ∈ B))`, with the conventions
of the book's footnote.

The book cites van der Vaart and van Zanten (2008), Section 4, in the proof of Proposition A.2.13
for the fact that every zero-mean Gaussian random element of a separable Banach space has such a
representation; here the representation is the hypothesis `hX`. That fact is proved in
`GaussianSeries.ae_tendsto_seriesVec_of_iIndepFun` and
`GaussianSeries.map_seriesLimit_of_iIndepFun`, and
`GaussianBanach.exists_measurableSet_subset_preimage_add_of_map_eq` is the resulting form without
the hypothesis. For the non-centred case see `exists_measurableSet_subset_preimage_add_of_add`. -/
theorem exists_measurableSet_subset_preimage_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z P) (h : ℕ → V) {X : Ω → V}
    (hX : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop (𝓝 (X ω)))
    {A B : Set V} (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {a b : ℝ} (ha : Φ a ≤ P.real (X ⁻¹' A)) (hb : Φ b ≤ P.real (X ⁻¹' B)) :
    ∃ S, MeasurableSet S ∧ S ⊆ X ⁻¹' (lam • A + (1 - lam) • B) ∧
      Φ (lam * a + (1 - lam) * b) ≤ P.real S := by
  set Ψ' : Ω → ℕ → ℝ := fun ω j => Z j ω
  have hΨ : Measurable Ψ' := measurable_pi_iff.2 hZm
  have hlaw : P.map Ψ' = gaussianSeq := by
    rw [hind.map_fun_eq_infinitePi_map hZm]
    simp_rw [hZ]
  have hpre : ∀ C : Set V, MeasurableSet C →
      P.real (X ⁻¹' C) = gaussianSeq.real (seriesPreimage h C) := by
    intro C hC
    have he : (X ⁻¹' C : Set Ω) =ᵐ[P] (Ψ' ⁻¹' seriesPreimage h C : Set Ω) := by
      refine hX.mono fun ω hω => propext ⟨fun hxC => ⟨X ω, hxC, hω⟩, ?_⟩
      rintro ⟨y, hy, hyt⟩
      change X ω ∈ C
      rwa [tendsto_nhds_unique hω hyt]
    rw [← hlaw, map_measureReal_apply hΨ (measurableSet_seriesPreimage h hC), measureReal_def,
      measureReal_def, measure_congr he]
  rw [hpre A hA] at ha
  rw [hpre B hB] at hb
  obtain ⟨S0, hS0m, hS0, hS0μ⟩ :=
    exists_measurableSet_subset_seriesPreimage_add h hA hB hl0 hl1 ha hb
  set N := toMeasurable P {ω | ¬ Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop
    (𝓝 (X ω))}
  have hN : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hX
  refine ⟨Ψ' ⁻¹' S0 ∩ Nᶜ, (hΨ hS0m).inter (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rintro ω ⟨hω0, hωN⟩
    have hgood : Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop (𝓝 (X ω)) := by
      by_contra hc
      exact hωN (subset_toMeasurable _ _ hc)
    obtain ⟨y, hy, hyt⟩ := hS0 hω0
    show X ω ∈ lam • A + (1 - lam) • B
    rwa [tendsto_nhds_unique hgood hyt]
  · have e : P.real (Ψ' ⁻¹' S0) = gaussianSeq.real S0 := by
      rw [← hlaw, map_measureReal_apply hΨ hS0m]
    rw [measureReal_def, measure_inter_conull (by rwa [compl_compl]), ← measureReal_def, e]
    exact hS0μ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Proposition A.2.7 for a non-centred Gaussian series** (vdV&W (2023), p. 607). As
`exists_measurableSet_subset_preimage_add`, for `Y = m + ∑ⱼ Zⱼ hⱼ` almost surely with `m ∈ V`,
by translation: `λ(A − m) + (1 − λ)(B − m) = λA + (1 − λ)B − m`. -/
theorem exists_measurableSet_subset_preimage_add_of_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z P) (h : ℕ → V) (m : V)
    {Y : Ω → V}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => m + ∑ j ∈ Finset.range n, Z j ω • h j) atTop (𝓝 (Y ω)))
    {A B : Set V} (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {a b : ℝ} (ha : Φ a ≤ P.real (Y ⁻¹' A)) (hb : Φ b ≤ P.real (Y ⁻¹' B)) :
    ∃ S, MeasurableSet S ∧ S ⊆ Y ⁻¹' (lam • A + (1 - lam) • B) ∧
      Φ (lam * a + (1 - lam) * b) ≤ P.real S := by
  have hτ : Measurable fun y : V => y + m := (continuous_id.add continuous_const).measurable
  have hpre : ∀ C : Set V, (fun ω => Y ω - m) ⁻¹' ((fun y => y + m) ⁻¹' C) = Y ⁻¹' C := by
    intro C; ext ω; simp
  have hX : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop
      (𝓝 (Y ω - m)) :=
    hY.mono fun ω hω => by simpa using hω.sub_const m
  obtain ⟨S, hSm, hSsub, hSμ⟩ := exists_measurableSet_subset_preimage_add hZm hZ hind h hX
    (hτ hA) (hτ hB) hl0 hl1 (by rwa [hpre]) (by rwa [hpre])
  refine ⟨S, hSm, fun ω hω => ?_, hSμ⟩
  obtain ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, he⟩ := hSsub hω
  have hY' : Y ω = lam • (a' + m) + (1 - lam) • (b' + m) := by
    have : Y ω = (lam • a' + (1 - lam) • b') + m := by
      have he' : lam • a' + (1 - lam) • b' = Y ω - m := he
      rw [he']; abel
    rw [this]; module
  show Y ω ∈ lam • A + (1 - lam) • B
  rw [hY']
  exact Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb')

end Sequence


/-! ### The book's form and non-vacuity -/

/-- **Proposition A.2.7 in the book's `Φ⁻¹` form** (vdV&W (2023), p. 607), for the standard
Gaussian measure `γ` on a finite-dimensional space and Borel sets with `0 < γ(A), γ(B) < 1`:
`λA + (1 − λ)B` contains a Borel set `S` with
`Φ⁻¹(γ(S)) ≥ λ Φ⁻¹(γ(A)) + (1 − λ) Φ⁻¹(γ(B))` (stated after applying `Φ`). -/
theorem cdf_quantile_le_of_subset_add {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA0 : 0 < (stdGaussian E).real A) (hA1 : (stdGaussian E).real A < 1)
    (hB0 : 0 < (stdGaussian E).real B) (hB1 : (stdGaussian E).real B < 1) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ S, MeasurableSet S ∧ S ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * Ψ ((stdGaussian E).real A) + (1 - lam) * Ψ ((stdGaussian E).real B)) ≤
        (stdGaussian E).real S := by
  obtain ⟨K, hKc, hKsub, hKm⟩ := exists_sigmaCompact_subset_add hA hB hl0 hl1
    (GaussianIsoperimetry.cdf_stdGaussianQuantile hA0 hA1).le
    (GaussianIsoperimetry.cdf_stdGaussianQuantile hB0 hB1).le
  exact ⟨⋃ k, K k, MeasurableSet.iUnion fun k => (hKc k).isClosed.measurableSet, hKsub, hKm⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Non-vacuity of Proposition A.2.7 (finite dimension).** On `E = ℝ` with `A = (−∞, 0]`,
`B = (−∞, 2]` and `λ = 1/2`, the hypotheses hold with `a = 0`, `b = 2`, and the conclusion is
the sharp bound `γ(S) ≥ Φ(1)` for a σ-compact `S ⊆ ½A + ½B = (−∞, 1]` (half-lines are the
equality case). -/
theorem exists_sigmaCompact_subset_add_Iic :
    ∃ K : ℕ → Set ℝ, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ (1 / 2 : ℝ) • Iic (0 : ℝ) + (1 - 1 / 2 : ℝ) • Iic (2 : ℝ) ∧
      Φ 1 ≤ (stdGaussian ℝ).real (⋃ k, K k) := by
  have h := exists_sigmaCompact_subset_add (E := ℝ) (A := Iic (0 : ℝ)) (B := Iic (2 : ℝ))
    measurableSet_Iic measurableSet_Iic (lam := 1 / 2) (by norm_num) (by norm_num) (a := 0)
    (b := 2) (by rw [GaussianIsoperimetry.stdGaussian_real,
      GaussianIsoperimetry.cdf_stdGaussian_eq_real])
    (by rw [GaussianIsoperimetry.stdGaussian_real,
      GaussianIsoperimetry.cdf_stdGaussian_eq_real])
  norm_num at h ⊢
  exact h

/-- **Non-vacuity of Proposition A.2.7 for Gaussian series.** For `X = Z₀` (the series with
coefficients `e₀ = (1, 0, 0, …)` in `V = ℝ`), `A = (−∞, 0]`, `B = (−∞, 2]` and `λ = 1/2`, the
hypotheses hold with `a = 0`, `b = 2`, and the conclusion is the sharp bound
`P_*(X ∈ ½A + ½B) ≥ Φ(1)`. -/
theorem exists_measurableSet_subset_seriesPreimage_add_Iic :
    ∃ S, MeasurableSet S ∧ S ⊆ GeometricBorell.seriesPreimage GeometricBorell.seriesSingle
        ((1 / 2 : ℝ) • Iic (0 : ℝ) + (1 - 1 / 2 : ℝ) • Iic (2 : ℝ)) ∧
      Φ 1 ≤ GeometricBorell.gaussianSeq.real S := by
  have h := exists_measurableSet_subset_seriesPreimage_add GeometricBorell.seriesSingle
    measurableSet_Iic
    measurableSet_Iic (lam := 1 / 2) (by norm_num) (by norm_num) (a := 0) (b := 2)
    (GeometricBorell.gaussianSeq_real_seriesPreimage_seriesSingle_Iic 0).ge
    (GeometricBorell.gaussianSeq_real_seriesPreimage_seriesSingle_Iic 2).ge
  norm_num at h ⊢
  exact h

end Ehrhard
end EmpiricalProcess
