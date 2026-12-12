/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm
import EmpiricalProcess.Statistics.ZEstimatorSemiparametricHilbert
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Z-estimators: the mixture model of Example 3.3.10

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.10 (pp. 422–427). One observes `(X, Y)` with law `p_θ(x | η) dμ(x) dη(y)`, where
`p_θ(x | η) = ∫ p_θ(x | z) dη(z)` is a mixture density with kernel `p_θ(x | z)` and `Y ~ η` is a
direct observation of the mixing distribution. The score operators are
`B h(x) = ∫ h(z) p(x | z) dη(z) / p(x | η)` (`mixtureScoreOperator`) and
`A h(x, y) = B h(x) + h(y)`. This file formalizes the concrete model-level steps of pp. 423–427
that sit between the model and the abstract Hilbert-space steps of
`EmpiricalProcess.Statistics.ZEstimatorSemiparametricHilbert`, and the book's own route through
the (3.3.12) dichotomy. Throughout, `θ` is fixed and suppressed, `P = p(· | η) μ`, and
`L₂(P ⊗ η)` integrals are written as `μ ⊗ η` integrals with the weight `p(x | η)`.

## Main results

* `IsDensityKernel`: `p(x | z)` jointly measurable, nonnegative, `∫ p(x | z) dμ(x) = 1`; then
  `p(· | η)` is a probability density (`IsDensityKernel.integral_mixtureDensity`).
* `IsDensityKernel.integral_mul_mixtureScoreOperator_mul`: **the adjoint** (p. 425),
  `∫ g · Bh dP = ∫ h · B*g dη` with `B*g(z) = ∫ g(x) p(x | z) dμ(x)`, for bounded measurable `h`
  and `g ∈ L₁(P)`.
* `IsDensityKernel.integral_mixtureScoreOperator_mul`: `∫ Bh dP = ∫ h dη`;
  `IsDensityKernel.integral_sq_mixtureScoreOperator_mul_le`: `∫ (Bh)² dP ≤ ∫ h² dη`
  (`B` is an `L₂` contraction); `IsDensityKernel.abs_mixtureScoreOperator_le`: `|Bh| ≤ sup|h|`.
* `IsDensityKernel.integral_prod_mixtureScore_mul`: **`A*ℓ = B*ℓ`** for mean-zero `ℓ(x)`
  (p. 425), so `P₀(A₀h ℓ̇₀) = ⟪B₀h, ℓ̇₀⟫_{L₂(P₀)}`;
  `IsDensityKernel.integral_prod_mixtureScore_mul_mixtureScore`: **`A*A = I + B*B`** on
  zero-mean functions (p. 425), with the exact correction `2 ∫ h dη ∫ g dη` in general.
* `IsDensityKernel.integral_prod_sub_mixtureScore_sq` and
  `IsDensityKernel.half_integral_sq_le_integral_prod`: **positivity of the efficient
  information** (p. 426): for every mean-zero `ℓ ∈ L₂(P)` and bounded measurable `h`,
  `P ⊗ η (ℓ − Ah)² = P(ℓ − Bh)² + η h² + 2(η h)² ≥ Pℓ²/2`. For `ℓ = ℓ̇₀` this bounds the squared
  distance from `ℓ̇₀` to `{Ah : h bounded measurable}` below by `I₀/2`, for every kernel.
* `integral_integral_score_mul_eq_zero`: mixture scores have mean zero when the conditional
  scores do (p. 425).
* `one_add_adjoint_dichotomy`: **the (3.3.12) dichotomy** (p. 426): a solution `h` of
  `h + B*Bh − (⟪Bh, ℓ⟫/‖ℓ‖²)B*ℓ = 0` has `⟪Bh, ℓ⟫ = 0` or `⟪B(I + B*B)⁻¹B*ℓ, ℓ⟫ = ‖ℓ‖²`;
  `norm_sq_sub_inner_ge`, `inner_lt_norm_sq_of_ne_zero`: the gap
  `‖ℓ‖² − ⟪B(I + B*B)⁻¹B*ℓ, ℓ⟫` equals `‖ℓ − Bu‖² + ‖u‖²` for `u = (I + B*B)⁻¹B*ℓ` and is at least
  `‖ℓ‖²/(1 + ‖B‖²)`, so the second alternative is impossible when `ℓ ≠ 0` (p. 427);
  `eq_zero_of_one_add_adjoint_sub`: hence (3.3.12) has only the zero solution, by the book's
  route (the inverse `(I + B*B)⁻¹` comes from Lax–Milgram).
* The book's normal location kernel `p_θ(x | z) = φ((x − z)/θ)/θ` (scale `θ`, written in Lean
  through the variance `v = θ²` as `gaussianPDFReal z v x`):
  `isDensityKernel_gaussianPDFReal`; `hasDerivAt_log_gaussianPDFReal`,
  `∂ₓ log p_θ(x | z) = −(x − z)/θ²`, and `abs_deriv_log_gaussianPDFReal_le`, the bound
  `(|x| + M)/θ²` for
  `|z| ≤ M` used for (3.3.11); `integral_gaussianScore_mul` and
  `integral_integral_gaussianScore_mul_eq_zero`: the scale scores `(x − z)²/θ² − 1` (`θ` times
  the `θ`-score) have mean zero under every `p_θ(· | z)` and under every mixture `P_{θ,η}`.

## Findings

* The efficient information is positive in the mixture model for every kernel with `I₀ > 0`,
  with the explicit bound `I₀/2` (the book: "positive in most examples, including the present
  one"). In the abstract form the bound is `‖ℓ‖²/(1 + ‖B‖²)`; in the model
  `∫ (Bh)² dP ≤ ∫ h² dη` is proved here for bounded measurable `h`; its extension to all
  measurable `h`, the operator `B : L₂(η) → L₂(P)` with `‖B‖ ≤ 1` and the bound on all of
  `L₂(η)` are in `EmpiricalProcess.Statistics.ZEstimatorMixtureScore`.
* Imprecision, p. 424: `|∂ₓ log p_θ(x | z)| = |x − z|/θ²` is said to be "bounded by a constant
  times `|x|`" for `z` in a fixed compact interval of `(0, ∞)`; no such constant exists (look at
  `x = 0`, the `example` after `abs_deriv_log_gaussianPDFReal_le`). A constant times `1 + |x|`
  is correct and serves the same purpose.

## Deviations from the book and what is not formalized

The scale parameter is the book's `θ`; the normal kernel is parametrized in Lean by the variance
`v = θ²`. The functions `h` are bounded and measurable (the book's class `H` and the submodel
directions). The abstract dichotomy is stated for bounded operators between real Hilbert spaces.

The `x`-derivative `∂ₓBh = cov_x(h(Z), ∂ₓ log p(x | Z))`, the mixture part of the Donsker
condition (3.3.11) via Theorem 2.10.27 in the normal model, the identification of `B₀` with a
bounded operator `L₂(η₀) → L₂(P₀)` and the closure step from bounded `h` to `L₂(η₀)` are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureScore`.

The remaining parts of (3.3.11) (the `y`-part of `A_{θ,η}h`, the `θ`-scores and the
`L₂`-continuity condition) are in `EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`.

The derivative `Ψ̇₀` (its verification is omitted in the book) is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`, for general kernels under explicit
hypotheses; for the normal kernel all of them are verified and the differentiability holds
unconditionally (`frechetDirDiff_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`).
The compactness of `K` (on `C([−M, M])` instead of `C¹(𝒵)`), the injectivity of `I + K` and
the Schur-complement passage are in `EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`
and `EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`; the book's final step on
p. 427 (reinserting the `η₀`-null solution to get `h = 0` pointwise) and the asymptotic
normality of `θ̂ₙ` are in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`.
Not formalized: consistency (its discussion is omitted in the book).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set

open scoped RealInnerProductSpace ENNReal NNReal

/-! ### The (3.3.12) dichotomy and the exclusion of its second alternative -/

/-- If `‖v‖ ≤ ct` then `‖ℓ‖² ≤ (1 + c²)(‖ℓ − v‖² + t²)` (triangle inequality and
Cauchy–Schwarz in `ℝ²`). With `v = Bh`, `t = ‖h‖` and `c = ‖B‖` the right side is `(1 + ‖B‖²)`
times the squared distance `‖ℓ − Bh‖² + ‖h‖²` from `(ℓ, 0)` to `(Bh, h)`. -/
private theorem norm_sq_le_one_add_sq_mul {E : Type*} [SeminormedAddCommGroup E] {ℓ v : E}
    {c t : ℝ} (hv : ‖v‖ ≤ c * t) :
    ‖ℓ‖ ^ 2 ≤ (1 + c ^ 2) * (‖ℓ - v‖ ^ 2 + t ^ 2) := by
  have h1 : ‖ℓ‖ ≤ ‖ℓ - v‖ + c * t := by
    calc ‖ℓ‖ = ‖(ℓ - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖ℓ - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖ℓ - v‖ + c * t := by linarith
  have h0 : 0 ≤ ‖ℓ‖ := norm_nonneg _
  have h2 : ‖ℓ‖ ^ 2 ≤ (‖ℓ - v‖ + c * t) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (c * ‖ℓ - v‖ - t)]

section Dichotomy

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable [CompleteSpace H] [CompleteSpace G]

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

/-- **The (3.3.12) dichotomy** (Example 3.3.10, p. 426: "(3.3.12) can be solved to give either
`P₀A₀h ℓ̇₀ = 0` or `P₀(A₀(I + B₀*B₀)⁻¹B₀*ℓ̇₀ ℓ̇₀) = I₀`"). For a bounded operator `B` between real
Hilbert spaces, `ℓ ∈ G`, and a solution `h` of
`h + B*Bh − (⟪Bh, ℓ⟫/‖ℓ‖²)B*ℓ = 0`, either `⟪Bh, ℓ⟫ = 0` or `⟪B(I + B*B)⁻¹B*ℓ, ℓ⟫ = ‖ℓ‖²`.
Here `(I + B*B)⁻¹` is any linear left inverse `N` of `I + B*B`. In the model,
`⟪B₀h, ℓ̇₀⟫ = P₀(A₀h ℓ̇₀)` and `⟪B₀u, ℓ̇₀⟫ = P₀(A₀u ℓ̇₀)` (`integral_prod_mixtureScore_mul`) and
`‖ℓ̇₀‖² = I₀`. -/
theorem one_add_adjoint_dichotomy (B : H →L[ℝ] G) (ℓ : G) (N : H →L[ℝ] H)
    (hN : ∀ v, N (v + adjoint B (B v)) = v) {h : H}
    (hh : h + adjoint B (B h) - (⟪B h, ℓ⟫ / ‖ℓ‖ ^ 2) • adjoint B ℓ = 0) :
    ⟪B h, ℓ⟫ = 0 ∨ ⟪B (N (adjoint B ℓ)), ℓ⟫ = ‖ℓ‖ ^ 2 := by
  set c := ⟪B h, ℓ⟫ / ‖ℓ‖ ^ 2 with hc
  have hsol : h + adjoint B (B h) = c • adjoint B ℓ := sub_eq_zero.1 hh
  have hh' : h = c • N (adjoint B ℓ) := by rw [← map_smul, ← hsol, hN]
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · left; simp
  have hℓ2 : ‖ℓ‖ ^ 2 ≠ 0 := by positivity
  have h1 : ⟪B h, ℓ⟫ = c * ‖ℓ‖ ^ 2 := by rw [hc, div_mul_cancel₀ _ hℓ2]
  have h2 : ⟪B h, ℓ⟫ = c * ⟪B (N (adjoint B ℓ)), ℓ⟫ := by
    conv_lhs => rw [hh', map_smul, real_inner_smul_left]
  rcases eq_or_ne c 0 with h0 | h0
  · left; rw [h1, h0, zero_mul]
  · right
    exact (mul_left_cancel₀ h0 (h2.symm.trans h1))

/-- **The second alternative of (3.3.12) is impossible when `ℓ ≠ 0`** (Example 3.3.10, p. 427:
the difference of the two sides "is the efficient Fisher information, which is nonzero"). If
`u + B*Bu = B*ℓ` (that is, `u = (I + B*B)⁻¹B*ℓ`), then
`‖ℓ‖² − ⟪Bu, ℓ⟫ = ‖ℓ − Bu‖² + ‖u‖² ≥ ‖ℓ‖²/(1 + ‖B‖²)`. Since `u` solves the normal equation of
`h ↦ ‖ℓ − Bh‖² + ‖h‖²`, the middle term is the squared distance from `(ℓ, 0)` to the range of
`h ↦ (Bh, h)` (the efficient information in the model; this interpretation is not used). The gap
is positive as soon as `ℓ ≠ 0`, with no further hypothesis. -/
theorem norm_sq_sub_inner_ge (B : H →L[ℝ] G) (ℓ : G) {u : H}
    (hu : u + adjoint B (B u) = adjoint B ℓ) :
    ‖ℓ‖ ^ 2 - ⟪B u, ℓ⟫ = ‖ℓ - B u‖ ^ 2 + ‖u‖ ^ 2 ∧
      ‖ℓ‖ ^ 2 / (1 + ‖B‖ ^ 2) ≤ ‖ℓ‖ ^ 2 - ⟪B u, ℓ⟫ := by
  have hBu : ⟪B u, ℓ⟫ = ‖u‖ ^ 2 + ‖B u‖ ^ 2 := by
    rw [real_inner_comm, ← adjoint_inner_left, ← hu, inner_add_left, adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hid : ‖ℓ‖ ^ 2 - ⟪B u, ℓ⟫ = ‖ℓ - B u‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have := real_inner_comm ℓ (B u)
    linarith
  refine ⟨hid, ?_⟩
  rw [hid, div_le_iff₀ (by positivity), mul_comm]
  exact norm_sq_le_one_add_sq_mul (B.le_opNorm u)

/-- **`ℓ ≠ 0` excludes the second alternative**: `⟪B(I + B*B)⁻¹B*ℓ, ℓ⟫ < ‖ℓ‖²`. -/
theorem inner_lt_norm_sq_of_ne_zero (B : H →L[ℝ] G) {ℓ : G} (hℓ : ℓ ≠ 0) {u : H}
    (hu : u + adjoint B (B u) = adjoint B ℓ) : ⟪B u, ℓ⟫ < ‖ℓ‖ ^ 2 := by
  have h := (norm_sq_sub_inner_ge B ℓ hu).2
  have : 0 < ‖ℓ‖ ^ 2 / (1 + ‖B‖ ^ 2) := by positivity
  linarith

/-- **Injectivity of `I + K` by the book's route** (Example 3.3.10, pp. 426–427): a solution `h`
of (3.3.12), `h + B*Bh − (⟪Bh, ℓ⟫/‖ℓ‖²)B*ℓ = 0`, is zero. The dichotomy
(`one_add_adjoint_dichotomy`, with `N = (I + B*B)⁻¹` from Lax–Milgram) leaves only
`⟪Bh, ℓ⟫ = 0`, since the second alternative contradicts `inner_lt_norm_sq_of_ne_zero`; then
`h + B*Bh = 0`, so `‖h‖² + ‖Bh‖² = 0`. -/
theorem eq_zero_of_one_add_adjoint_sub (B : H →L[ℝ] G) (ℓ : G) {h : H}
    (hh : h + adjoint B (B h) - (⟪B h, ℓ⟫ / ‖ℓ‖ ^ 2) • adjoint B ℓ = 0) : h = 0 := by
  obtain ⟨e, he, -⟩ := exists_continuousLinearEquiv_one_add_adjoint_comp_self B
  have hN : ∀ v, (e.symm : H →L[ℝ] H) (v + adjoint B (B v)) = v := fun v => by
    rw [← he]; exact e.symm_apply_apply v
  have hinner : ⟪B h, ℓ⟫ = 0 := by
    rcases one_add_adjoint_dichotomy B ℓ _ hN hh with h0 | h2
    · exact h0
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp
      · have hu : (e.symm (adjoint B ℓ)) + adjoint B (B (e.symm (adjoint B ℓ))) =
            adjoint B ℓ := by rw [← he]; exact e.apply_symm_apply _
        exact absurd h2 (inner_lt_norm_sq_of_ne_zero B hℓ hu).ne
  rw [hinner, zero_div, zero_smul, sub_zero] at hh
  have h1 := congrArg (fun v => ⟪v, h⟫) hh
  simp only [inner_zero_left] at h1
  rw [inner_one_add_adjoint_comp_self_apply] at h1
  have : ‖h‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖B h‖]) (sq_nonneg _)
  simpa using this

/-- Non-vacuity of the dichotomy results with `B ≠ 0`: on `H = G = ℝ` with `B = 2`
(`B* = 2`, `I + B*B = 5`) and `ℓ = 1`, the vector `u = 2/5` solves `u + B*Bu = B*ℓ`, and
`⟪Bu, ℓ⟫ = 4/5 < 1 = ‖ℓ‖²`; the gap `1/5` is at least `‖ℓ‖²/(1 + ‖B‖²) = 1/5`. -/
example : (2 / 5 : ℝ) + adjoint ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (2 / 5)) =
      adjoint ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 ∧
    ⟪((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (2 / 5), (1 : ℝ)⟫ < ‖(1 : ℝ)‖ ^ 2 := by
  have hadj : adjoint ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    simp
  have hu : (2 / 5 : ℝ) + adjoint ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (2 / 5)) =
      adjoint ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 := by
    rw [hadj]; simp; norm_num
  exact ⟨hu, inner_lt_norm_sq_of_ne_zero _ one_ne_zero hu⟩

end Dichotomy

/-! ### The mixture model: kernel, mixture density, score operator -/

section Mixture

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- A **density kernel** `p(x | z)` with respect to `μ`: jointly measurable, nonnegative, and a
probability density in `x` for every `z` (Example 3.3.10, p. 422: "the map `x ↦ p(x | z)` is for
each `z` a probability density with respect to a measure `μ`"). The parameter `θ` is fixed. -/
structure IsDensityKernel (μ : Measure 𝒳) (p : 𝒳 → 𝒵 → ℝ) : Prop where
  measurable : Measurable fun q : 𝒳 × 𝒵 => p q.1 q.2
  nonneg : ∀ x z, 0 ≤ p x z
  integral_eq_one : ∀ z, ∫ x, p x z ∂μ = 1

/-- The **mixture density** `p(x | η) = ∫ p(x | z) dη(z)` (p. 422). -/
noncomputable def mixtureDensity (p : 𝒳 → 𝒵 → ℝ) (η : Measure 𝒵) (x : 𝒳) : ℝ :=
  ∫ z, p x z ∂η

variable {μ : Measure 𝒳} [SigmaFinite μ] {η : Measure 𝒵} [IsProbabilityMeasure η]
  {p : 𝒳 → 𝒵 → ℝ}

namespace IsDensityKernel

variable (hp : IsDensityKernel μ p)
include hp

omit [SigmaFinite μ] in
theorem integrable_left (z : 𝒵) : Integrable (fun x => p x z) μ := by
  by_contra h
  have := hp.integral_eq_one z
  rw [integral_undef h] at this
  exact zero_ne_one this

omit [SigmaFinite μ] [IsProbabilityMeasure η] in
theorem mixtureDensity_nonneg (x : 𝒳) : 0 ≤ mixtureDensity p η x :=
  integral_nonneg fun z => hp.nonneg x z

/-- The kernel is integrable for `μ ⊗ η`. -/
theorem integrable_prod : Integrable (fun q : 𝒳 × 𝒵 => p q.1 q.2) (μ.prod η) := by
  rw [integrable_prod_iff' hp.measurable.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun z => hp.integrable_left z, ?_⟩
  have : (fun z => ∫ x, ‖p x z‖ ∂μ) = fun _ => (1 : ℝ) := by
    funext z
    simp_rw [Real.norm_of_nonneg (hp.nonneg _ z)]
    exact hp.integral_eq_one z
  rw [this]
  exact integrable_const _

theorem ae_integrable_right : ∀ᵐ x ∂μ, Integrable (fun z => p x z) η :=
  (hp.integrable_prod (η := η)).prod_right_ae

theorem integrable_mixtureDensity : Integrable (mixtureDensity p η) μ :=
  (hp.integrable_prod (η := η)).integral_prod_left

omit [SigmaFinite μ] in
theorem measurable_mixtureDensity : Measurable (mixtureDensity p η) :=
  (hp.measurable.stronglyMeasurable.integral_prod_right' (ν := η)).measurable

/-- `p(· | η)` is a probability density: `∫ p(x | η) dμ(x) = 1`. -/
theorem integral_mixtureDensity : ∫ x, mixtureDensity p η x ∂μ = 1 := by
  have hI := hp.integrable_prod (η := η)
  refine (integral_prod _ hI).symm.trans ((integral_prod_symm _ hI).trans ?_)
  simp [hp.integral_eq_one]

/-- `(x, z) ↦ g(x) h(z) p(x | z)` is integrable for `μ ⊗ η` when `h` is bounded and
`g ∈ L₁(p(· | η)μ)`. -/
theorem integrable_prod_mul_mul {g : 𝒳 → ℝ} (hg : Measurable g)
    (hgm : Integrable (fun x => g x * mixtureDensity p η x) μ) {h : 𝒵 → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    Integrable (fun q : 𝒳 × 𝒵 => g q.1 * (h q.2 * p q.1 q.2)) (μ.prod η) := by
  have hmeas : Measurable fun q : 𝒳 × 𝒵 => g q.1 * (h q.2 * p q.1 q.2) :=
    (hg.comp measurable_fst).mul ((hh.comp measurable_snd).mul hp.measurable)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hp.ae_integrable_right (η := η)] with x hx
    exact (hx.bdd_mul hh.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)).const_mul
      (g x)
  · refine (hgm.norm.const_mul C).mono'
      (hmeas.norm.stronglyMeasurable.integral_prod_right' (ν := η)).aestronglyMeasurable ?_
    filter_upwards [hp.ae_integrable_right (η := η)] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _), norm_mul,
      Real.norm_of_nonneg (hp.mixtureDensity_nonneg x), mixtureDensity, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
      ((hx.const_mul _).const_mul _) (Filter.Eventually.of_forall fun z => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x z)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC z) (hp.nonneg x z))
      (abs_nonneg (g x))
    linarith

theorem integrable_prod_mul {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    Integrable (fun q : 𝒳 × 𝒵 => h q.2 * p q.1 q.2) (μ.prod η) := by
  have := hp.integrable_prod_mul_mul (η := η) (g := fun _ => (1 : ℝ)) measurable_const
    (by simpa using hp.integrable_mixtureDensity (η := η)) hh hC
  simpa using this

/-- **The tower property**: `∫∫ h(z) p(x | z) dη(z) dμ(x) = ∫ h dη` for bounded measurable `h`. -/
theorem integral_integral_mul {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) : ∫ x, ∫ z, h z * p x z ∂η ∂μ = ∫ z, h z ∂η := by
  have hI := hp.integrable_prod_mul (η := η) hh hC
  refine (integral_prod _ hI).symm.trans ((integral_prod_symm _ hI).trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [integral_const_mul, hp.integral_eq_one]

/-- `Bh · p(· | η) = ∫ h(z) p(· | z) dη(z)`, `μ`-almost everywhere. -/
theorem ae_mixtureScoreOperator_mul (h : 𝒵 → ℝ) :
    ∀ᵐ x ∂μ, mixtureScoreOperator p η h x * mixtureDensity p η x = ∫ z, h z * p x z ∂η := by
  filter_upwards [hp.ae_integrable_right (η := η)] with x hx
  rcases eq_or_ne (mixtureDensity p η x) 0 with h0 | h0
  · have hz : (fun z => p x z) =ᵐ[η] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => hp.nonneg x z) hx).1 h0
    rw [h0, mul_zero, integral_eq_zero_of_ae]
    filter_upwards [hz] with z hz'
    simp only [Pi.zero_apply] at hz' ⊢
    rw [hz', mul_zero]
  · exact div_mul_cancel₀ _ h0

omit [SigmaFinite μ] in
/-- `|Bh| ≤ C` everywhere when `|h| ≤ C`. -/
theorem abs_mixtureScoreOperator_le {h : 𝒵 → ℝ} {C : ℝ} (hC : ∀ z, |h z| ≤ C) (x : 𝒳) :
    |mixtureScoreOperator p η h x| ≤ C := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure η
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  rcases (hp.mixtureDensity_nonneg (η := η) x).eq_or_lt with h0 | hpos
  · rw [mixtureScoreOperator, show (∫ z, p x z ∂η) = 0 from h0.symm, div_zero, abs_zero]
    exact hC0
  · have hx : Integrable (fun z => p x z) η := by
      by_contra hni
      rw [mixtureDensity, integral_undef hni] at hpos
      exact lt_irrefl _ hpos
    rw [mixtureScoreOperator, abs_div]
    change _ / |mixtureDensity p η x| ≤ C
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∫ z, h z * p x z ∂η| ≤ ∫ z, |h z * p x z| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ z, C * p x z ∂η := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
            (hx.const_mul C) (Filter.Eventually.of_forall fun z => ?_)
          show |h z * p x z| ≤ C * p x z
          rw [abs_mul, abs_of_nonneg (hp.nonneg x z)]
          exact mul_le_mul_of_nonneg_right (hC z) (hp.nonneg x z)
      _ = C * mixtureDensity p η x := integral_const_mul _ _

omit [SigmaFinite μ] in
theorem measurable_mixtureScoreOperator {h : 𝒵 → ℝ} (hh : Measurable h) :
    Measurable (mixtureScoreOperator p η h) := by
  have h1 : Measurable fun q : 𝒳 × 𝒵 => h q.2 * p q.1 q.2 :=
    (hh.comp measurable_snd).mul hp.measurable
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := η)).measurable.div
    (hp.measurable_mixtureDensity (η := η))

/-- **The adjoint of the score operator** (Example 3.3.10, p. 425:
`B*_{θ,η}g(z) = ∫ g(x) p(x | z) dμ(x)`): for bounded measurable `h` and `g ∈ L₁(P_{θ,η})`,
`∫ g · Bh dP_{θ,η} = ∫ h · B*g dη`, where `dP_{θ,η} = p(· | η) dμ`. -/
theorem integral_mul_mixtureScoreOperator_mul {g : 𝒳 → ℝ} (hg : Measurable g)
    (hgm : Integrable (fun x => g x * mixtureDensity p η x) μ) {h : 𝒵 → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    ∫ x, g x * mixtureScoreOperator p η h x * mixtureDensity p η x ∂μ =
      ∫ z, h z * ∫ x, g x * p x z ∂μ ∂η := by
  have hI := hp.integrable_prod_mul_mul hg hgm hh hC
  calc ∫ x, g x * mixtureScoreOperator p η h x * mixtureDensity p η x ∂μ
      = ∫ x, ∫ z, g x * (h z * p x z) ∂η ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hp.ae_mixtureScoreOperator_mul (η := η) h] with x hx
        rw [mul_assoc, hx, integral_const_mul]
    _ = ∫ z, ∫ x, g x * (h z * p x z) ∂μ ∂η :=
        (integral_prod _ hI).symm.trans (integral_prod_symm _ hI)
    _ = ∫ z, h z * ∫ x, g x * p x z ∂μ ∂η := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

/-- **`Bh` has mean `∫ h dη`** under `P_{θ,η}`: `∫ Bh · p(· | η) dμ = ∫ h dη`. -/
theorem integral_mixtureScoreOperator_mul {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ x, mixtureScoreOperator p η h x * mixtureDensity p η x ∂μ = ∫ z, h z ∂η :=
  (integral_congr_ae (hp.ae_mixtureScoreOperator_mul h)).trans (hp.integral_integral_mul hh hC)

/-- **The score operator is an `L₂` contraction**: `∫ (Bh)² dP_{θ,η} ≤ ∫ h² dη` (pointwise
Cauchy–Schwarz for the conditional law of `Z` given `X = x`, then the tower property). -/
theorem integral_sq_mixtureScoreOperator_mul_le {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ x, mixtureScoreOperator p η h x ^ 2 * mixtureDensity p η x ∂μ ≤ ∫ z, h z ^ 2 ∂η := by
  have hC2 : ∀ z, |h z ^ 2| ≤ C ^ 2 := fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
  have hh2 : Measurable fun z => h z ^ 2 := hh.pow_const 2
  have hpw : ∀ᵐ x ∂μ, mixtureScoreOperator p η h x ^ 2 * mixtureDensity p η x ≤
      ∫ z, h z ^ 2 * p x z ∂η := by
    filter_upwards [hp.ae_integrable_right (η := η), hp.ae_mixtureScoreOperator_mul (η := η) h]
      with x hx hB
    set c := mixtureScoreOperator p η h x
    have hbd : ∀ {f : 𝒵 → ℝ} {D : ℝ}, Measurable f → (∀ z, |f z| ≤ D) →
        Integrable (fun z => f z * p x z) η := fun hf hD =>
      hx.bdd_mul hf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hD z)
    have i1 := hbd hh hC
    have i2 := hbd hh2 hC2
    have key : 0 ≤ ∫ z, (h z - c) ^ 2 * p x z ∂η :=
      integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hp.nonneg x z)
    have expand : ∫ z, (h z - c) ^ 2 * p x z ∂η = ∫ z, h z ^ 2 * p x z ∂η -
        2 * c * ∫ z, h z * p x z ∂η + c ^ 2 * mixtureDensity p η x := by
      have : (fun z => (h z - c) ^ 2 * p x z) =
          fun z => h z ^ 2 * p x z - 2 * c * (h z * p x z) + c ^ 2 * p x z := by
        funext z; ring
      have e1 : ∫ z, (h z ^ 2 * p x z - 2 * c * (h z * p x z) + c ^ 2 * p x z) ∂η =
          ∫ z, (h z ^ 2 * p x z - 2 * c * (h z * p x z)) ∂η + ∫ z, c ^ 2 * p x z ∂η :=
        integral_add (i2.sub (i1.const_mul _)) (hx.const_mul _)
      have e2 : ∫ z, (h z ^ 2 * p x z - 2 * c * (h z * p x z)) ∂η =
          ∫ z, h z ^ 2 * p x z ∂η - ∫ z, 2 * c * (h z * p x z) ∂η :=
        integral_sub i2 (i1.const_mul _)
      rw [this, e1, e2, integral_const_mul, integral_const_mul]
      rfl
    rw [expand, ← hB] at key
    nlinarith
  have hint1 : Integrable (fun x => mixtureScoreOperator p η h x ^ 2 * mixtureDensity p η x)
      μ := (hp.integrable_mixtureDensity (η := η)).bdd_mul
        ((hp.measurable_mixtureScoreOperator hh).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp.abs_mixtureScoreOperator_le hC x) 2)
  calc ∫ x, mixtureScoreOperator p η h x ^ 2 * mixtureDensity p η x ∂μ
      ≤ ∫ x, ∫ z, h z ^ 2 * p x z ∂η ∂μ :=
        integral_mono_ae hint1 (hp.integrable_prod_mul hh2 hC2).integral_prod_left hpw
    _ = ∫ z, h z ^ 2 ∂η := hp.integral_integral_mul hh2 hC2

end IsDensityKernel

omit [IsProbabilityMeasure η] in
/-- **Mixture scores have mean zero** (p. 425: "the expectation `∫ ℓ̇₀(x | z)p₀(x | z) dμ(x) = 0`
for every `z`"): if `∫ s(x, z) p(x | z) dμ(x) = 0` for `η`-almost every `z`, then
`∫∫ s(x, z) p(x | z) dη(z) dμ(x) = 0`. This is `∫ ℓ dP_{θ,η} = 0` for the mixture score
`ℓ(x) = ∫ s(x, z) p(x | z) dη(z) / p(x | η)` once `ℓ p(· | η) = ∫ s p dη` is used (not
formalized here). Only `σ`-finiteness of `μ` and `η` is needed. -/
theorem integral_integral_score_mul_eq_zero [SigmaFinite η] {s : 𝒳 → 𝒵 → ℝ}
    (hs : Integrable (fun q : 𝒳 × 𝒵 => s q.1 q.2 * p q.1 q.2) (μ.prod η))
    (hs0 : ∀ᵐ z ∂η, ∫ x, s x z * p x z ∂μ = 0) : ∫ x, ∫ z, s x z * p x z ∂η ∂μ = 0 := by
  refine (integral_prod _ hs).symm.trans ((integral_prod_symm _ hs).trans ?_)
  rw [integral_congr_ae hs0, integral_zero]

/-! ### The score operator `A` on the product `P_{θ,η} ⊗ η` -/

namespace IsDensityKernel

variable (hp : IsDensityKernel μ p)
include hp

/-- **The `L₂(P ⊗ η)` norm of `f(x) + g(y)`**: with weight `p(x | η)` for `x` and `η` for `y`,
`∫ (f(x) + g(y))² = ∫ f² dP + ∫ g² dη + 2 ∫ f dP ∫ g dη` for `f ∈ L₂(P)` and bounded `g`. -/
theorem integral_prod_add_sq {f : 𝒳 → ℝ}
    (hf1 : Integrable (fun x => mixtureDensity p η x * f x) μ)
    (hf2 : Integrable (fun x => mixtureDensity p η x * f x ^ 2) μ) {g : 𝒵 → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ q, mixtureDensity p η q.1 * (f q.1 + g q.2) ^ 2 ∂(μ.prod η) =
      ∫ x, mixtureDensity p η x * f x ^ 2 ∂μ + ∫ z, g z ^ 2 ∂η +
        2 * (∫ x, mixtureDensity p η x * f x ∂μ) * ∫ z, g z ∂η := by
  have ig : Integrable g η := (integrable_const C).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have ig2 : Integrable (fun z => g z ^ 2) η := (integrable_const (C ^ 2)).mono'
    (hg.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2)
  have im := hp.integrable_mixtureDensity (η := η)
  have hm1 := hp.integral_mixtureDensity (η := η)
  set m := mixtureDensity p η with hm
  have iA : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * f q.1 ^ 2 * 1) (μ.prod η) :=
    hf2.mul_prod (g := fun _ : 𝒵 => (1 : ℝ)) (integrable_const 1)
  have iB : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * g q.2 ^ 2) (μ.prod η) := im.mul_prod ig2
  have iC : Integrable (fun q : 𝒳 × 𝒵 => 2 * (m q.1 * f q.1) * g q.2) (μ.prod η) :=
    (hf1.const_mul 2).mul_prod ig
  have s1 : ∫ q, (m q.1 * f q.1 ^ 2 * 1 + m q.1 * g q.2 ^ 2 + 2 * (m q.1 * f q.1) * g q.2)
      ∂(μ.prod η) = ∫ q, (m q.1 * f q.1 ^ 2 * 1 + m q.1 * g q.2 ^ 2) ∂(μ.prod η) +
        ∫ q, 2 * (m q.1 * f q.1) * g q.2 ∂(μ.prod η) := integral_add (iA.add iB) iC
  have s2 : ∫ q, (m q.1 * f q.1 ^ 2 * 1 + m q.1 * g q.2 ^ 2) ∂(μ.prod η) =
      ∫ q, m q.1 * f q.1 ^ 2 * 1 ∂(μ.prod η) + ∫ q, m q.1 * g q.2 ^ 2 ∂(μ.prod η) :=
    integral_add iA iB
  have pA : ∫ q, m q.1 * f q.1 ^ 2 * 1 ∂(μ.prod η) =
      (∫ x, m x * f x ^ 2 ∂μ) * ∫ _z, (1 : ℝ) ∂η :=
    integral_prod_mul (fun x => m x * f x ^ 2) (fun _ => (1 : ℝ))
  have pB : ∫ q, m q.1 * g q.2 ^ 2 ∂(μ.prod η) = (∫ x, m x ∂μ) * ∫ z, g z ^ 2 ∂η :=
    integral_prod_mul m (fun z => g z ^ 2)
  have pC : ∫ q, 2 * (m q.1 * f q.1) * g q.2 ∂(μ.prod η) =
      (∫ x, 2 * (m x * f x) ∂μ) * ∫ z, g z ∂η :=
    integral_prod_mul (fun x => 2 * (m x * f x)) g
  have e : (fun q : 𝒳 × 𝒵 => m q.1 * (f q.1 + g q.2) ^ 2) = fun q =>
      m q.1 * f q.1 ^ 2 * 1 + m q.1 * g q.2 ^ 2 + 2 * (m q.1 * f q.1) * g q.2 := by
    funext q; ring
  rw [e, s1, s2, pA, pB, pC, hm1, integral_const_mul]
  simp

/-- **`A*ℓ = B*ℓ`** (Example 3.3.10, p. 425) in weak form: for a mean-zero
`ℓ ∈ L₁(P_{θ,η})` depending on `x` only and the score `Ah(x, y) = Bh(x) + h(y)`,
`P_{θ,η} ⊗ η (Ah · ℓ) = ∫ h · B*ℓ dη`. In particular `P₀(A₀h ℓ̇₀) = ⟪B₀h, ℓ̇₀⟫_{L₂(P₀)}`, the
identification used in (3.3.12). -/
theorem integral_prod_mixtureScore_mul {ℓ : 𝒳 → ℝ} (hℓ : Measurable ℓ)
    (hℓ1 : Integrable (fun x => mixtureDensity p η x * ℓ x) μ)
    (hℓ0 : ∫ x, mixtureDensity p η x * ℓ x ∂μ = 0) {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ q, mixtureDensity p η q.1 * ((mixtureScoreOperator p η h q.1 + h q.2) * ℓ q.1)
        ∂(μ.prod η) = ∫ z, h z * ∫ x, ℓ x * p x z ∂μ ∂η := by
  have ih : Integrable h η := (integrable_const C).mono' hh.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have hgm : Integrable (fun x => ℓ x * mixtureDensity p η x) μ := by
    simpa only [mul_comm] using hℓ1
  have hadj := hp.integral_mul_mixtureScoreOperator_mul hℓ hgm hh hC
  have i1 : Integrable (fun x => mixtureDensity p η x * ℓ x * mixtureScoreOperator p η h x) μ :=
    by
    have := hℓ1.bdd_mul (hp.measurable_mixtureScoreOperator hh).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hp.abs_mixtureScoreOperator_le (η := η) hC x)
    simpa only [mul_comm] using this
  set m := mixtureDensity p η with hm
  set B := mixtureScoreOperator p η h with hB
  have iA : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * ℓ q.1 * B q.1 * 1) (μ.prod η) :=
    i1.mul_prod (g := fun _ : 𝒵 => (1 : ℝ)) (integrable_const 1)
  have iC : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * ℓ q.1 * h q.2) (μ.prod η) := hℓ1.mul_prod ih
  have s1 : ∫ q, (m q.1 * ℓ q.1 * B q.1 * 1 + m q.1 * ℓ q.1 * h q.2) ∂(μ.prod η) =
      ∫ q, m q.1 * ℓ q.1 * B q.1 * 1 ∂(μ.prod η) + ∫ q, m q.1 * ℓ q.1 * h q.2 ∂(μ.prod η) :=
    integral_add iA iC
  have pA : ∫ q, m q.1 * ℓ q.1 * B q.1 * 1 ∂(μ.prod η) =
      (∫ x, m x * ℓ x * B x ∂μ) * ∫ _z, (1 : ℝ) ∂η :=
    integral_prod_mul (fun x => m x * ℓ x * B x) (fun _ => (1 : ℝ))
  have pC : ∫ q, m q.1 * ℓ q.1 * h q.2 ∂(μ.prod η) = (∫ x, m x * ℓ x ∂μ) * ∫ z, h z ∂η :=
    integral_prod_mul (fun x => m x * ℓ x) h
  have e : (fun q : 𝒳 × 𝒵 => m q.1 * ((B q.1 + h q.2) * ℓ q.1)) = fun q =>
      m q.1 * ℓ q.1 * B q.1 * 1 + m q.1 * ℓ q.1 * h q.2 := by
    funext q; ring
  have e2 : ∫ x, m x * ℓ x * B x ∂μ = ∫ x, ℓ x * B x * m x ∂μ := by
    congr 1; funext x; ring
  rw [e, s1, pA, pC, hℓ0, e2, hadj]
  simp

/-- **`A*A = I + B*B`** (Example 3.3.10, p. 425: "on the set of zero-mean functions in
`L₂(η)`, we have the identity `A*A = I + B*B`") in weak form: for bounded measurable `h`, `g`,
`P ⊗ η(Ah · Ag) = ∫ hg dη + ∫ h B*Bg dη + 2 ∫ h dη ∫ g dη`; the last term vanishes when `h` or
`g` has mean zero. -/
theorem integral_prod_mixtureScore_mul_mixtureScore {h g : 𝒵 → ℝ} (hh : Measurable h)
    (hg : Measurable g) {C : ℝ} (hCh : ∀ z, |h z| ≤ C) (hCg : ∀ z, |g z| ≤ C) :
    ∫ q, mixtureDensity p η q.1 * ((mixtureScoreOperator p η h q.1 + h q.2) *
        (mixtureScoreOperator p η g q.1 + g q.2)) ∂(μ.prod η) =
      ∫ z, h z * g z ∂η + ∫ z, h z * ∫ x, mixtureScoreOperator p η g x * p x z ∂μ ∂η +
        2 * (∫ z, h z ∂η) * ∫ z, g z ∂η := by
  have ibd : ∀ {f : 𝒵 → ℝ}, Measurable f → (∀ z, |f z| ≤ C) → Integrable f η := fun hf hC =>
    (integrable_const C).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have im := hp.integrable_mixtureDensity (η := η)
  have hm1 := hp.integral_mixtureDensity (η := η)
  have mB : ∀ {f : 𝒵 → ℝ}, Measurable f → (∀ z, |f z| ≤ C) →
      Integrable (fun x => mixtureDensity p η x * mixtureScoreOperator p η f x) μ :=
    fun hf hC => by
      have := im.bdd_mul (hp.measurable_mixtureScoreOperator hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using hp.abs_mixtureScoreOperator_le (η := η) hC x)
      simpa only [mul_comm] using this
  have hBh : ∫ x, mixtureDensity p η x * mixtureScoreOperator p η h x ∂μ = ∫ z, h z ∂η := by
    rw [← hp.integral_mixtureScoreOperator_mul hh hCh]
    congr 1; funext x; ring
  have hBg : ∫ x, mixtureDensity p η x * mixtureScoreOperator p η g x ∂μ = ∫ z, g z ∂η := by
    rw [← hp.integral_mixtureScoreOperator_mul hg hCg]
    congr 1; funext x; ring
  have hadj : ∫ x, mixtureDensity p η x * mixtureScoreOperator p η h x *
      mixtureScoreOperator p η g x ∂μ =
      ∫ z, h z * ∫ x, mixtureScoreOperator p η g x * p x z ∂μ ∂η := by
    rw [← hp.integral_mul_mixtureScoreOperator_mul (hp.measurable_mixtureScoreOperator hg)
      (by simpa only [mul_comm] using mB hg hCg) hh hCh]
    congr 1; funext x; ring
  have iBh := mB hh hCh
  have iBg := mB hg hCg
  have ih := ibd hh hCh
  have ig := ibd hg hCg
  have ihg : Integrable (fun z => h z * g z) η := by
    have := ig.bdd_mul hh.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hCh z)
    exact this
  have iBB : Integrable (fun x => mixtureDensity p η x * mixtureScoreOperator p η h x *
      mixtureScoreOperator p η g x) μ :=
    (iBh.bdd_mul (hp.measurable_mixtureScoreOperator hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hp.abs_mixtureScoreOperator_le (η := η) hCg x)).congr
      (Filter.Eventually.of_forall fun x => by simp only; ring)
  set m := mixtureDensity p η with hm
  set Bh := mixtureScoreOperator p η h with hBhdef
  set Bg := mixtureScoreOperator p η g with hBgdef
  have i1 : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * Bh q.1 * Bg q.1 * 1) (μ.prod η) :=
    iBB.mul_prod (g := fun _ : 𝒵 => (1 : ℝ)) (integrable_const 1)
  have i2 : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * Bh q.1 * g q.2) (μ.prod η) := iBh.mul_prod ig
  have i3 : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * Bg q.1 * h q.2) (μ.prod η) := iBg.mul_prod ih
  have i4 : Integrable (fun q : 𝒳 × 𝒵 => m q.1 * (h q.2 * g q.2)) (μ.prod η) :=
    im.mul_prod ihg
  have s1 : ∫ q, (m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2 + m q.1 * Bg q.1 * h q.2
      + m q.1 * (h q.2 * g q.2)) ∂(μ.prod η) =
      ∫ q, (m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2 + m q.1 * Bg q.1 * h q.2)
        ∂(μ.prod η) + ∫ q, m q.1 * (h q.2 * g q.2) ∂(μ.prod η) :=
    integral_add ((i1.add i2).add i3) i4
  have s2 : ∫ q, (m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2 + m q.1 * Bg q.1 * h q.2)
      ∂(μ.prod η) = ∫ q, (m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2) ∂(μ.prod η) +
        ∫ q, m q.1 * Bg q.1 * h q.2 ∂(μ.prod η) :=
    integral_add (i1.add i2) i3
  have s3 : ∫ q, (m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2) ∂(μ.prod η) =
      ∫ q, m q.1 * Bh q.1 * Bg q.1 * 1 ∂(μ.prod η) + ∫ q, m q.1 * Bh q.1 * g q.2 ∂(μ.prod η) :=
    integral_add i1 i2
  have p1 : ∫ q, m q.1 * Bh q.1 * Bg q.1 * 1 ∂(μ.prod η) =
      (∫ x, m x * Bh x * Bg x ∂μ) * ∫ _z, (1 : ℝ) ∂η :=
    integral_prod_mul (fun x => m x * Bh x * Bg x) (fun _ => (1 : ℝ))
  have p2 : ∫ q, m q.1 * Bh q.1 * g q.2 ∂(μ.prod η) = (∫ x, m x * Bh x ∂μ) * ∫ z, g z ∂η :=
    integral_prod_mul (fun x => m x * Bh x) g
  have p3 : ∫ q, m q.1 * Bg q.1 * h q.2 ∂(μ.prod η) = (∫ x, m x * Bg x ∂μ) * ∫ z, h z ∂η :=
    integral_prod_mul (fun x => m x * Bg x) h
  have p4 : ∫ q, m q.1 * (h q.2 * g q.2) ∂(μ.prod η) = (∫ x, m x ∂μ) * ∫ z, h z * g z ∂η :=
    integral_prod_mul m (fun z => h z * g z)
  have e : (fun q : 𝒳 × 𝒵 => m q.1 * ((Bh q.1 + h q.2) * (Bg q.1 + g q.2))) = fun q =>
      m q.1 * Bh q.1 * Bg q.1 * 1 + m q.1 * Bh q.1 * g q.2 + m q.1 * Bg q.1 * h q.2 +
        m q.1 * (h q.2 * g q.2) := by
    funext q; ring
  rw [e, s1, s2, s3, p1, p2, p3, p4, hBh, hBg, hadj, hm1]
  simp
  ring

/-- **The efficient-information decomposition** in the mixture model: for a mean-zero score
`ℓ ∈ L₂(P_{θ,η})` and bounded measurable `h`,
`P ⊗ η (ℓ − Ah)² = ∫ (ℓ − Bh)² dP + ∫ h² dη + 2 (∫ h dη)²`. -/
theorem integral_prod_sub_mixtureScore_sq {ℓ : 𝒳 → ℝ}
    (hℓ1 : Integrable (fun x => mixtureDensity p η x * ℓ x) μ)
    (hℓ2 : Integrable (fun x => mixtureDensity p η x * ℓ x ^ 2) μ)
    (hℓ0 : ∫ x, mixtureDensity p η x * ℓ x ∂μ = 0) {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ q, mixtureDensity p η q.1 * (ℓ q.1 - mixtureScoreOperator p η h q.1 - h q.2) ^ 2
        ∂(μ.prod η) =
      ∫ x, mixtureDensity p η x * (ℓ x - mixtureScoreOperator p η h x) ^ 2 ∂μ +
        ∫ z, h z ^ 2 ∂η + 2 * (∫ z, h z ∂η) ^ 2 := by
  set B := mixtureScoreOperator p η h with hB
  have im := hp.integrable_mixtureDensity (η := η)
  have hBm := hp.measurable_mixtureScoreOperator (η := η) hh
  have hBb : ∀ x, ‖B x‖ ≤ C := fun x => by
    simpa [Real.norm_eq_abs] using hp.abs_mixtureScoreOperator_le (η := η) hC x
  have iB : Integrable (fun x => mixtureDensity p η x * B x) μ := by
    have := im.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
    simpa only [mul_comm] using this
  have iB2 : Integrable (fun x => mixtureDensity p η x * B x ^ 2) μ := by
    have := iB.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  have iℓB : Integrable (fun x => mixtureDensity p η x * ℓ x * B x) μ := by
    have := hℓ1.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
    simpa only [mul_comm] using this
  have hf1 : Integrable (fun x => mixtureDensity p η x * (ℓ x - B x)) μ := by
    refine (hℓ1.sub iB).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hf2 : Integrable (fun x => mixtureDensity p η x * (ℓ x - B x) ^ 2) μ := by
    refine ((hℓ2.sub (iℓB.const_mul 2)).add iB2).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hneg : Measurable fun z => -h z := hh.neg
  have hCn : ∀ z, |-h z| ≤ C := fun z => by rw [abs_neg]; exact hC z
  have key := hp.integral_prod_add_sq hf1 hf2 hneg hCn
  have hmean : ∫ x, mixtureDensity p η x * (ℓ x - B x) ∂μ = -∫ z, h z ∂η := by
    have e1 : (fun x => mixtureDensity p η x * (ℓ x - B x)) =
        fun x => mixtureDensity p η x * ℓ x - B x * mixtureDensity p η x := by
      funext x; ring
    have iB' : Integrable (fun x => B x * mixtureDensity p η x) μ := by
      simpa only [mul_comm] using iB
    rw [e1, integral_sub hℓ1 iB', hℓ0, hB, hp.integral_mixtureScoreOperator_mul hh hC,
      zero_sub]
  have e2 : (fun q : 𝒳 × 𝒵 => mixtureDensity p η q.1 * (ℓ q.1 - B q.1 - h q.2) ^ 2) =
      fun q => mixtureDensity p η q.1 * ((ℓ q.1 - B q.1) + -h q.2) ^ 2 := by
    funext q; ring
  rw [e2, key, hmean, integral_neg]
  simp only [neg_sq]
  ring

/-- **Positivity of the efficient information in the mixture model** (Example 3.3.10, p. 426:
the efficient information "is positive in most examples, including the present one"): for every
bounded measurable `h`, `P ⊗ η (ℓ − Ah)² ≥ (1/2) P ℓ²`. Hence the squared distance from the
mean-zero score `ℓ` to `{Ah : h bounded measurable}` is at least `Pℓ²/2`; for `ℓ = ℓ̇₀` this is
`I₀/2`, positive whenever `I₀ > 0`, for every kernel and mixing distribution. (The efficient
information is the distance to the `L₂` closure; the same lower bound on all of `L₂(η)`, in the
Hilbert form `‖ℓ − Bf‖² + ‖f‖² ≥ ‖ℓ‖²/2`, is `norm_sq_le_two_mul_mixtureScoreL2` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureScore`.) -/
theorem half_integral_sq_le_integral_prod {ℓ : 𝒳 → ℝ}
    (hℓ1 : Integrable (fun x => mixtureDensity p η x * ℓ x) μ)
    (hℓ2 : Integrable (fun x => mixtureDensity p η x * ℓ x ^ 2) μ)
    (hℓ0 : ∫ x, mixtureDensity p η x * ℓ x ∂μ = 0) {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    (∫ x, mixtureDensity p η x * ℓ x ^ 2 ∂μ) / 2 ≤
      ∫ q, mixtureDensity p η q.1 * (ℓ q.1 - mixtureScoreOperator p η h q.1 - h q.2) ^ 2
        ∂(μ.prod η) := by
  rw [hp.integral_prod_sub_mixtureScore_sq hℓ1 hℓ2 hℓ0 hh hC]
  set B := mixtureScoreOperator p η h with hB
  have im := hp.integrable_mixtureDensity (η := η)
  have hBm := hp.measurable_mixtureScoreOperator (η := η) hh
  have hBb : ∀ x, ‖B x‖ ≤ C := fun x => by
    simpa [Real.norm_eq_abs] using hp.abs_mixtureScoreOperator_le (η := η) hC x
  have iB : Integrable (fun x => B x * mixtureDensity p η x) μ :=
    im.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
  have iB2 : Integrable (fun x => B x ^ 2 * mixtureDensity p η x) μ := by
    have := iB.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  have iℓB : Integrable (fun x => mixtureDensity p η x * ℓ x * B x) μ := by
    have := hℓ1.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
    simpa only [mul_comm] using this
  have hf2 : Integrable (fun x => mixtureDensity p η x * (ℓ x - B x) ^ 2) μ := by
    refine ((hℓ2.sub (iℓB.const_mul 2)).add iB2).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hpt : ∫ x, mixtureDensity p η x * ℓ x ^ 2 ∂μ ≤
      ∫ x, (2 * (mixtureDensity p η x * (ℓ x - B x) ^ 2) + 2 * (B x ^ 2 *
        mixtureDensity p η x)) ∂μ := by
    refine integral_mono hℓ2 ((hf2.const_mul 2).add (iB2.const_mul 2)) fun x => ?_
    have hm := hp.mixtureDensity_nonneg (η := η) x
    have : ℓ x ^ 2 ≤ 2 * (ℓ x - B x) ^ 2 + 2 * B x ^ 2 := by nlinarith [sq_nonneg (ℓ x - 2 * B x)]
    nlinarith [mul_le_mul_of_nonneg_left this hm]
  rw [integral_add (hf2.const_mul 2) (iB2.const_mul 2), integral_const_mul,
    integral_const_mul] at hpt
  have hcon := hp.integral_sq_mixtureScoreOperator_mul_le (η := η) hh hC
  rw [← hB] at hcon
  nlinarith [sq_nonneg (∫ z, h z ∂η)]

end IsDensityKernel

end Mixture

/-! ### The normal location kernel -/

section NormalKernel

/-- **The book's special kernel is a density kernel**: the normal location kernel
`p_θ(x | z) = φ((x − z)/θ)/θ`, written `gaussianPDFReal z θ² x`, with Lebesgue measure. -/
theorem isDensityKernel_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    IsDensityKernel (volume : Measure ℝ) fun x z => gaussianPDFReal z v x where
  measurable := by simp only [gaussianPDFReal_def]; fun_prop
  nonneg x z := gaussianPDFReal_nonneg z v x
  integral_eq_one z := integral_gaussianPDFReal_eq_one z hv

/-- **The `x`-score of the normal kernel** (p. 424: `∂/∂x log p_θ(x | z)`, with absolute value
`|x − z|/θ²`): `∂/∂x log p_θ(x | z) = −(x − z)/θ²`. -/
theorem hasDerivAt_log_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (z x : ℝ) :
    HasDerivAt (fun x => Real.log (gaussianPDFReal z v x)) (-(x - z) / v) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv')
  have hc : (√(2 * Real.pi * v))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  have heq : (fun x => Real.log (gaussianPDFReal z v x)) =
      fun x => Real.log (√(2 * Real.pi * v))⁻¹ + -(x - z) ^ 2 / (2 * v) := by
    funext x
    rw [gaussianPDFReal_def, Real.log_mul hc (Real.exp_pos _).ne', Real.log_exp]
  rw [heq]
  have := ((((hasDerivAt_id x).sub_const z).pow 2).neg.div_const (2 * (v : ℝ))).const_add
    (Real.log (√(2 * Real.pi * v))⁻¹)
  convert this using 1
  · funext y
    simp
  · simp
    field_simp
    ring

/-- **The bound on the `x`-score used for (3.3.11)** (p. 424): for `v > 0` and `|z| ≤ M`,
`|−(x − z)/v| ≤ (|x| + M)/v`. With `v = θ²` and `−(x − z)/θ² = ∂/∂x log p_θ(x | z)`
(`hasDerivAt_log_gaussianPDFReal`), this bounds the `x`-score uniformly over mixing
distributions on `[−M, M]` (the book's fixed compact interval) by a constant times `1 + |x|`. -/
theorem abs_deriv_log_gaussianPDFReal_le {v M x z : ℝ} (hv : 0 < v) (hz : |z| ≤ M) :
    |-(x - z) / v| ≤ (|x| + M) / v := by
  rw [abs_div, abs_neg, abs_of_pos hv]
  gcongr
  calc |x - z| ≤ |x| + |z| := abs_sub _ _
    _ ≤ |x| + M := by linarith

/-- **Imprecision on p. 424**: the book says `|∂/∂x log p_θ(x | z)| = |x − z|/θ²` "is bounded by a
constant times `|x|`" for `z` in a fixed compact interval of `(0, ∞)`. No such constant exists:
at `x = 0` the left side is `|z|/θ² > 0`. The correct bound is a constant times `1 + |x|`
(`abs_deriv_log_gaussianPDFReal_le`), which serves the same purpose. -/
example {v z : ℝ} (hv : 0 < v) (hz : z ≠ 0) :
    ¬ ∃ K : ℝ, ∀ x : ℝ, |-(x - z) / v| ≤ K * |x| := by
  rintro ⟨K, hK⟩
  have := hK 0
  simp only [zero_sub, neg_neg, abs_zero, mul_zero] at this
  have : 0 < |z / v| := abs_pos.2 (div_ne_zero hz hv.ne')
  linarith

/-- `x ↦ (x − z)² φ_{z,v}(x)` is Lebesgue integrable. -/
private theorem integrable_gaussianPDFReal_mul_sub_sq {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    Integrable fun x => gaussianPDFReal z v x * (x - z) ^ 2 := by
  have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal z v) := by
    have := memLp_id_gaussianReal (μ := z) (v := v) 2
    simp only [ENNReal.coe_ofNat] at this
    exact this
  have h1 : Integrable (fun x => (x - z) ^ 2) (gaussianReal z v) :=
    (h2.sub (memLp_const z)).integrable_sq
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using h1

/-- `∫ (x − z)² φ_{z,v}(x) dx = v`. -/
private theorem integral_gaussianPDFReal_mul_sub_sq {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    ∫ x, gaussianPDFReal z v x * (x - z) ^ 2 = v := by
  have h1 := variance_id_gaussianReal (μ := z) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable,
    integral_gaussianReal_eq_integral_smul hv] at h1
  simpa [integral_id_gaussianReal] using h1

/-- **The scale score of the normal kernel has mean zero** (p. 425: "the expectation
`∫ ℓ̇₀(x | z)p₀(x | z) dμ(x) = 0` for every `z`"): with `s(x, z) = (x − z)²/v − 1`, which is
`2v` times `∂/∂v log p_v(x | z)` and `θ` times `∂/∂θ log p_θ(x | z)` for `v = θ²` (a direct
computation from the explicit density, not formalized),
`∫ s(x, z) p_v(x | z) dx = 0`. -/
theorem integral_gaussianScore_mul {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    ∫ x, ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x = 0 := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have e : (fun x => ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x) =
      fun x => (v : ℝ)⁻¹ * (gaussianPDFReal z v x * (x - z) ^ 2) - gaussianPDFReal z v x := by
    funext x; field_simp
  rw [e, integral_sub ((integrable_gaussianPDFReal_mul_sub_sq hv z).const_mul _)
    (integrable_gaussianPDFReal z v), integral_const_mul, integral_gaussianPDFReal_mul_sub_sq hv,
    integral_gaussianPDFReal_eq_one z hv, inv_mul_cancel₀ hv', sub_self]

/-- **The mixture scale score of the normal location mixture has mean zero** under
`P_{v,η}`, for every mixing probability `η` on `ℝ` (no compactness needed): in the form
`∫∫ s(x, z) p_v(x | z) dη(z) dx = 0` of `integral_integral_score_mul_eq_zero`. It corresponds
to the hypothesis `∫ p(x | η) ℓ(x) dx = 0` of `half_integral_sq_le_integral_prod` for the mixture
score `ℓ = ℓ̇_{v,η}` through `p(x | η) ℓ̇_{v,η}(x) = ∫ s(x, z) p_v(x | z) dη(z)`; that bridge is
`integral_gaussianScaleScore_mul_eq_zero` in `EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`,
and `ℓ̇_{v,η} ∈ L₂(P_{v,η})` is not formalized. -/
theorem integral_integral_gaussianScore_mul_eq_zero {v : ℝ≥0} (hv : v ≠ 0) (η : Measure ℝ)
    [IsProbabilityMeasure η] :
    ∫ x, ∫ z, ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x ∂η = 0 := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv')
  have hmeas : Measurable fun q : ℝ × ℝ => ((q.1 - q.2) ^ 2 / v - 1) * gaussianPDFReal q.2 v q.1 :=
    by simp only [gaussianPDFReal_def]; fun_prop
  have hint : ∀ z, Integrable (fun x => ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x) := by
    intro z
    have e : (fun x => ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x) =
        fun x => (v : ℝ)⁻¹ * (gaussianPDFReal z v x * (x - z) ^ 2) - gaussianPDFReal z v x := by
      funext x; field_simp
    rw [e]
    exact ((integrable_gaussianPDFReal_mul_sub_sq hv z).const_mul _).sub
      (integrable_gaussianPDFReal z v)
  have hbd : ∀ z, ∫ x, ‖((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x‖ ≤ 2 := by
    intro z
    have hi2 : Integrable fun x =>
        (v : ℝ)⁻¹ * (gaussianPDFReal z v x * (x - z) ^ 2) + gaussianPDFReal z v x :=
      ((integrable_gaussianPDFReal_mul_sub_sq hv z).const_mul _).add
        (integrable_gaussianPDFReal z v)
    calc ∫ x, ‖((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x‖
        ≤ ∫ x, ((v : ℝ)⁻¹ * (gaussianPDFReal z v x * (x - z) ^ 2) + gaussianPDFReal z v x) := by
          refine integral_mono (hint z).norm hi2 fun x => ?_
          have hp := gaussianPDFReal_nonneg z v x
          have hs : 0 ≤ (x - z) ^ 2 / v := by positivity
          simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
          have : |(x - z) ^ 2 / v - 1| ≤ (x - z) ^ 2 / v + 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |(x - z) ^ 2 / v - 1| * gaussianPDFReal z v x
              ≤ ((x - z) ^ 2 / v + 1) * gaussianPDFReal z v x :=
                mul_le_mul_of_nonneg_right this hp
            _ = _ := by field_simp
      _ = 2 := by
          rw [integral_add ((integrable_gaussianPDFReal_mul_sub_sq hv z).const_mul _)
            (integrable_gaussianPDFReal z v), integral_const_mul,
            integral_gaussianPDFReal_mul_sub_sq hv, integral_gaussianPDFReal_eq_one z hv,
            inv_mul_cancel₀ hv']
          norm_num
  have hI : Integrable (fun q : ℝ × ℝ => ((q.1 - q.2) ^ 2 / v - 1) * gaussianPDFReal q.2 v q.1)
      ((volume : Measure ℝ).prod η) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hint, ?_⟩
    refine (integrable_const (2 : ℝ)).mono'
      (hmeas.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    exact hbd z
  exact integral_integral_score_mul_eq_zero (μ := volume) (η := η)
    (p := fun x z => gaussianPDFReal z v x) (s := fun x z => (x - z) ^ 2 / v - 1) hI
    (Filter.Eventually.of_forall (integral_gaussianScore_mul hv))

end NormalKernel

/-! ### Non-vacuity -/

section Examples

/-- The mixing law of the discrete example: uniform on `Fin 2`. -/
private noncomputable def exMixing : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance : IsProbabilityMeasure exMixing :=
  ⟨by
    simp [exMixing, Measure.count_univ]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The kernel of the discrete example: `p(x | z) = 3/4` if `x = z`, `1/4` otherwise. -/
private noncomputable def exKernel (x z : Fin 2) : ℝ := if x = z then 3 / 4 else 1 / 4

private theorem exKernel_isDensityKernel :
    IsDensityKernel (Measure.count : Measure (Fin 2)) exKernel where
  measurable := Measurable.of_discrete
  nonneg x z := by unfold exKernel; split_ifs <;> norm_num
  integral_eq_one z := by
    rw [integral_fintype Integrable.of_finite]
    fin_cases z <;> simp [exKernel, Fin.sum_univ_two] <;> norm_num

private theorem exKernel_mixtureDensity (x : Fin 2) :
    mixtureDensity exKernel exMixing x = 1 / 2 := by
  rw [mixtureDensity, integral_fintype Integrable.of_finite]
  fin_cases x <;> simp [exKernel, exMixing, Fin.sum_univ_two, Measure.real] <;> norm_num

/-- **Non-vacuity of the mixture-model results**, with a non-degenerate kernel and mixing law
and a nonzero score: `𝒳 = 𝒵 = {0, 1}`, `μ` counting measure, `η` uniform,
`p(x | z) = 3/4` if `x = z` and `1/4` otherwise (so `p(· | η) = 1/2`), the mean-zero score
`ℓ = (1, −1)` with `P ℓ² = 1`, and `h = 1_{z = 0}`. Every hypothesis of
`half_integral_sq_le_integral_prod` is discharged; those of `integral_prod_mixtureScore_mul`,
`integral_prod_mixtureScore_mul_mixtureScore` (with `g = h`) and
`integral_sq_mixtureScoreOperator_mul_le` are among them (all functions on `Fin 2` are
measurable). -/
example :
    IsDensityKernel (Measure.count : Measure (Fin 2)) exKernel ∧
    ∫ x, mixtureDensity exKernel exMixing x * (if x = 0 then (1 : ℝ) else -1)
        ∂(Measure.count : Measure (Fin 2)) = 0 ∧
    ∫ x, mixtureDensity exKernel exMixing x * (if x = 0 then (1 : ℝ) else -1) ^ 2
        ∂(Measure.count : Measure (Fin 2)) = 1 ∧
    1 / 2 ≤ ∫ q, mixtureDensity exKernel exMixing q.1 * ((if q.1 = 0 then (1 : ℝ) else -1) -
        mixtureScoreOperator exKernel exMixing (fun z => if z = 0 then (1 : ℝ) else 0) q.1 -
        (if q.2 = 0 then (1 : ℝ) else 0)) ^ 2
          ∂((Measure.count : Measure (Fin 2)).prod exMixing) := by
  have hp := exKernel_isDensityKernel
  have h0 : ∫ x, mixtureDensity exKernel exMixing x * (if x = 0 then (1 : ℝ) else -1)
      ∂(Measure.count : Measure (Fin 2)) = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two, exKernel_mixtureDensity]
  have h1 : ∫ x, mixtureDensity exKernel exMixing x * (if x = 0 then (1 : ℝ) else -1) ^ 2
      ∂(Measure.count : Measure (Fin 2)) = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [exKernel_mixtureDensity]
  refine ⟨hp, h0, h1, ?_⟩
  have := hp.half_integral_sq_le_integral_prod (η := exMixing) Integrable.of_finite
    Integrable.of_finite h0 (h := fun z => if z = 0 then (1 : ℝ) else 0) Measurable.of_discrete
    (C := 1) (fun z => by split_ifs <;> norm_num)
  rw [h1] at this
  exact this

end Examples

end ZEstimator

end EmpiricalProcess
