/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureModel

/-!
# The mixture model: exact expansions behind the derivative `Ψ̇₀`

Example 3.3.10 of van der Vaart and Wellner (2023), p. 425, derives the derivative
`Ψ̇₀ = [[Ψ̇₁₁, Ψ̇₁₂], [Ψ̇₂₁, Ψ̇₂₂]]` of `Ψ = (Ψ₁, Ψ₂)` at `(θ₀, η₀)` "informally", with
`Ψ̇₁₂(η − η₀) = −∫ B₀*ℓ̇₀ d(η − η₀)` and `Ψ̇₂₂(η − η₀)h = −∫ (I + B₀*B₀)h d(η − η₀)`, and omits the
verification (p. 426). This file proves the `η`-direction expansions at `θ = θ₀` as **exact
identities with an explicit remainder**, for an arbitrary density kernel `p(x | z)` (the parameter
`θ` is fixed and suppressed, as in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`).

Write `p_η = p(· | η) = ∫ p(· | z) dη(z)`, `P_η = p_η μ`, `B_η` for the score operator
`mixtureScoreOperator p η` and `B*g(z) = ∫ g(x) p(x | z) dμ(x)` for its adjoint (which does not
depend on `η`).

## Main results

* `IsDensityKernel.integral_mul_mixtureDensity_eq_integral_adjoint`: `∫ g dP_η = ∫ B*g dη`.
* `IsDensityKernel.integral_mul_mixtureDensity_eq_sub`: **the two-point expansion**
  `∫ g dP_{η₀} = ∫ g dP_η − ∫ B*g₀ d(η − η₀) − ∫ (g − g₀)(p_η − p_{η₀}) dμ` for any `g`, `g₀`.
* `IsDensityKernel.integral_mul_mixtureDensity_eq_of_mean_zero`: **the first row**: if
  `P_ηg = 0` (the book's use is the `θ`-score `g = ℓ̇_{θ₀,η}`; its mean-zero property for the
  library's `gaussianScaleScore` is `integral_gaussianScaleScore_mul_eq_zero` in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`), then
  `Ψ₁(θ₀, η) = P₀g = −∫ B*g₀ d(η − η₀) − ∫ (g − g₀)(p_η − p₀) dμ`; with `g₀ = ℓ̇₀` the first term is
  the book's `Ψ̇₁₂(η − η₀)`. `IsDensityKernel.integral_mixtureScoreOperator_sub_mul_eq_zero`
  (`B_ηh − ∫ h dη` has mean zero under `P_η`) and
  `IsDensityKernel.integral_mul_mixtureDensity_eq_of_mean_zero_example` instantiate it.
* `IsDensityKernel.integral_prod_mixtureScore_sub_eq`: **the second row**: for bounded
  measurable `h`,
  `Ψ₂(θ₀, η)h = P₀A_ηh − P_ηA_ηh = −∫ (I + B₀*B₀)h d(η − η₀) − ∫ (B_ηh − B₀h)(p_η − p₀) dμ`,
  the book's `Ψ̇₂₂(η − η₀)h` plus an explicit remainder, with `P₀ = P_{η₀} ⊗ η₀`,
  `P_η ⊗ η` the model law at `η`, and `A_ηh(x, y) = B_ηh(x) + h(y)`;
  `IsDensityKernel.integral_mixtureScoreOperator_mul_sub_eq` is the same identity with the
  `y`-parts integrated out.

## What is not formalized here

The remainders are products of two differences, each of the order of `η − η₀`. The joint
expansions in `θ` and `η`, the `θ`-direction entries `Ψ̇₁₁ = −I₀` and `Ψ̇₂₁`, are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`; the remainder bounds, `Ψ̇₀` as a bounded
linear map on `ℝ × ℓ^∞(H)` and Fréchet differentiability (under explicit `χ²` and
`L₂`-continuity hypotheses) are in `EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`.
The continuous invertibility of `Ψ̇₀` on differences of parameters (compactness of `K`,
injectivity of `I + K` and the Schur-complement step) is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator` for a general kernel and in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible` for the normal kernel; the
abstract block inverse and Fredholm steps are in
`EmpiricalProcess.Statistics.ZEstimatorSemiparametric` and
`EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm`. For the normal kernel the
hypotheses of the Fréchet step are verified, so the differentiability holds unconditionally
(`frechetDirDiff_gaussianMixture` in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter

section Derivative

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ]
  {p : 𝒳 → 𝒵 → ℝ}

namespace IsDensityKernel

variable (hp : IsDensityKernel μ p)
include hp

/-- **`P_η g = ∫ B*g dη`**: for measurable `g` with `g p_η ∈ L₁(μ)`,
`∫ g(x) p_η(x) dμ(x) = ∫ (∫ g(x) p(x | z) dμ(x)) dη(z)` (Fubini). -/
theorem integral_mul_mixtureDensity_eq_integral_adjoint (η : Measure 𝒵) [IsProbabilityMeasure η]
    {g : 𝒳 → ℝ} (hg : Measurable g) (hgm : Integrable (fun x => g x * mixtureDensity p η x) μ) :
    ∫ x, g x * mixtureDensity p η x ∂μ = ∫ z, ∫ x, g x * p x z ∂μ ∂η := by
  have hI := hp.integrable_prod_mul_mul (η := η) hg hgm (h := fun _ => (1 : ℝ)) measurable_const
    (C := 1) (fun _ => by simp)
  calc ∫ x, g x * mixtureDensity p η x ∂μ = ∫ x, ∫ z, g x * (1 * p x z) ∂η ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [mixtureDensity, one_mul]
        exact (integral_const_mul _ _).symm
    _ = ∫ z, ∫ x, g x * (1 * p x z) ∂μ ∂η :=
        (integral_prod _ hI).symm.trans (integral_prod_symm _ hI)
    _ = ∫ z, ∫ x, g x * p x z ∂μ ∂η := by simp only [one_mul]

/-- **The two-point expansion** (Example 3.3.10, p. 425, made exact): for mixing laws `η`, `η₀`
and functions `g`, `g₀` with `g p_η`, `g p_{η₀}`, `g₀ p_η`, `g₀ p_{η₀}` integrable,
`∫ g p_{η₀} dμ = ∫ g p_η dμ − (∫ B*g₀ dη − ∫ B*g₀ dη₀) − ∫ (g − g₀)(p_η − p_{η₀}) dμ`, with
`B*g₀(z) = ∫ g₀(x) p(x | z) dμ(x)`. -/
theorem integral_mul_mixtureDensity_eq_sub (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {g g₀ : 𝒳 → ℝ} (hg₀ : Measurable g₀)
    (hgη : Integrable (fun x => g x * mixtureDensity p η x) μ)
    (hg0 : Integrable (fun x => g x * mixtureDensity p η₀ x) μ)
    (hg₀η : Integrable (fun x => g₀ x * mixtureDensity p η x) μ)
    (hg₀0 : Integrable (fun x => g₀ x * mixtureDensity p η₀ x) μ) :
    ∫ x, g x * mixtureDensity p η₀ x ∂μ = ∫ x, g x * mixtureDensity p η x ∂μ -
      (∫ z, ∫ x, g₀ x * p x z ∂μ ∂η - ∫ z, ∫ x, g₀ x * p x z ∂μ ∂η₀) -
      ∫ x, (g x - g₀ x) * (mixtureDensity p η x - mixtureDensity p η₀ x) ∂μ := by
  rw [← hp.integral_mul_mixtureDensity_eq_integral_adjoint η hg₀ hg₀η,
    ← hp.integral_mul_mixtureDensity_eq_integral_adjoint η₀ hg₀ hg₀0]
  have e : (fun x => (g x - g₀ x) * (mixtureDensity p η x - mixtureDensity p η₀ x)) =
      fun x => g x * mixtureDensity p η x - g x * mixtureDensity p η₀ x -
        (g₀ x * mixtureDensity p η x - g₀ x * mixtureDensity p η₀ x) := by
    funext x; ring
  have s1 : ∫ x, (g x * mixtureDensity p η x - g x * mixtureDensity p η₀ x -
      (g₀ x * mixtureDensity p η x - g₀ x * mixtureDensity p η₀ x)) ∂μ =
      ∫ x, (g x * mixtureDensity p η x - g x * mixtureDensity p η₀ x) ∂μ -
        ∫ x, (g₀ x * mixtureDensity p η x - g₀ x * mixtureDensity p η₀ x) ∂μ :=
    integral_sub (hgη.sub hg0) (hg₀η.sub hg₀0)
  have s2 : ∫ x, (g x * mixtureDensity p η x - g x * mixtureDensity p η₀ x) ∂μ =
      ∫ x, g x * mixtureDensity p η x ∂μ - ∫ x, g x * mixtureDensity p η₀ x ∂μ :=
    integral_sub hgη hg0
  have s3 : ∫ x, (g₀ x * mixtureDensity p η x - g₀ x * mixtureDensity p η₀ x) ∂μ =
      ∫ x, g₀ x * mixtureDensity p η x ∂μ - ∫ x, g₀ x * mixtureDensity p η₀ x ∂μ :=
    integral_sub hg₀η hg₀0
  rw [e, s1, s2, s3]
  ring

/-- **The first row of `Ψ̇₀` with an exact remainder** (Example 3.3.10, p. 425): if `g` has mean
zero under `P_η` (the book uses this for the `θ`-score `g = ℓ̇_{θ₀,η}`; that the library's
`gaussianScaleScore` has mean zero under `P_η` is `integral_gaussianScaleScore_mul_eq_zero` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`), then
`P_{η₀}g = −(∫ B*g₀ dη − ∫ B*g₀ dη₀) − ∫ (g − g₀)(p_η − p_{η₀}) dμ`. With `g = ℓ̇_{θ₀,η}` and
`g₀ = ℓ̇₀` the left side is `Ψ₁(θ₀, η)` and the first term on the right is the book's
`Ψ̇₁₂(η − η₀) = −∫ B₀*ℓ̇₀ d(η − η₀)` (the adjoint `B*` does not depend on the mixing law). -/
theorem integral_mul_mixtureDensity_eq_of_mean_zero (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {g g₀ : 𝒳 → ℝ} (hg₀ : Measurable g₀)
    (hgη : Integrable (fun x => g x * mixtureDensity p η x) μ)
    (hg0 : Integrable (fun x => g x * mixtureDensity p η₀ x) μ)
    (hg₀η : Integrable (fun x => g₀ x * mixtureDensity p η x) μ)
    (hg₀0 : Integrable (fun x => g₀ x * mixtureDensity p η₀ x) μ)
    (hmean : ∫ x, g x * mixtureDensity p η x ∂μ = 0) :
    ∫ x, g x * mixtureDensity p η₀ x ∂μ =
      -(∫ z, ∫ x, g₀ x * p x z ∂μ ∂η - ∫ z, ∫ x, g₀ x * p x z ∂μ ∂η₀) -
      ∫ x, (g x - g₀ x) * (mixtureDensity p η x - mixtureDensity p η₀ x) ∂μ := by
  rw [hp.integral_mul_mixtureDensity_eq_sub η η₀ hg₀ hgη hg0 hg₀η hg₀0, hmean]
  ring

private theorem integrable_mixtureScoreOperator_mul (η η' : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η'] {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    Integrable (fun x => mixtureScoreOperator p η h x * mixtureDensity p η' x) μ :=
  (hp.integrable_mixtureDensity (η := η')).bdd_mul
    (hp.measurable_mixtureScoreOperator (η := η) hh).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hp.abs_mixtureScoreOperator_le (η := η) hC x)

/-- **A mean-zero function of `x`**: `B_ηh − ∫ h dη` has mean zero under `P_η` for bounded
measurable `h`. -/
theorem integral_mixtureScoreOperator_sub_mul_eq_zero (η : Measure 𝒵) [IsProbabilityMeasure η]
    {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    ∫ x, (mixtureScoreOperator p η h x - ∫ z, h z ∂η) * mixtureDensity p η x ∂μ = 0 := by
  have i1 := integrable_mixtureScoreOperator_mul hp η η hh hC
  have i2 := (hp.integrable_mixtureDensity (η := η)).const_mul (∫ z, h z ∂η)
  have e : (fun x => (mixtureScoreOperator p η h x - ∫ z, h z ∂η) * mixtureDensity p η x) =
      fun x => mixtureScoreOperator p η h x * mixtureDensity p η x -
        (∫ z, h z ∂η) * mixtureDensity p η x := by
    funext x; ring
  have s1 : ∫ x, (mixtureScoreOperator p η h x * mixtureDensity p η x -
      (∫ z, h z ∂η) * mixtureDensity p η x) ∂μ =
      ∫ x, mixtureScoreOperator p η h x * mixtureDensity p η x ∂μ -
        ∫ x, (∫ z, h z ∂η) * mixtureDensity p η x ∂μ := integral_sub i1 i2
  rw [e, s1, hp.integral_mixtureScoreOperator_mul (η := η) hh hC, integral_const_mul,
    hp.integral_mixtureDensity, mul_one, sub_self]

/-- **Non-vacuity of `integral_mul_mixtureDensity_eq_of_mean_zero`** for every density kernel
and distinct mixing laws: `g = B_ηh − ∫ h dη` (mean zero under `P_η`) and `g₀ = B_{η₀}h`. -/
theorem integral_mul_mixtureDensity_eq_of_mean_zero_example (η η₀ : Measure 𝒵)
    [IsProbabilityMeasure η] [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ x, (mixtureScoreOperator p η h x - ∫ z, h z ∂η) * mixtureDensity p η₀ x ∂μ =
      -(∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η -
        ∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η₀) -
      ∫ x, ((mixtureScoreOperator p η h x - ∫ z, h z ∂η) - mixtureScoreOperator p η₀ h x) *
        (mixtureDensity p η x - mixtureDensity p η₀ x) ∂μ := by
  have hint : ∀ (η' : Measure 𝒵) [IsProbabilityMeasure η'],
      Integrable (fun x => (mixtureScoreOperator p η h x - ∫ z, h z ∂η) *
        mixtureDensity p η' x) μ := fun η' _ =>
    ((integrable_mixtureScoreOperator_mul hp η η' hh hC).sub
      ((hp.integrable_mixtureDensity (η := η')).const_mul (∫ z, h z ∂η))).congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  exact hp.integral_mul_mixtureDensity_eq_of_mean_zero η η₀
    (hp.measurable_mixtureScoreOperator (η := η₀) hh) (hint η) (hint η₀)
    (integrable_mixtureScoreOperator_mul hp η₀ η hh hC)
    (integrable_mixtureScoreOperator_mul hp η₀ η₀ hh hC)
    (hp.integral_mixtureScoreOperator_sub_mul_eq_zero η hh hC)

/-- **The second row of `Ψ̇₀` with an exact remainder, `y`-parts integrated out**
(Example 3.3.10, p. 425): for bounded measurable `h`,
`∫ B_ηh dP_{η₀} + ∫ h dη₀ − 2∫ h dη = −((∫ h dη − ∫ h dη₀) + (∫ B₀*B₀h dη − ∫ B₀*B₀h dη₀))
− ∫ (B_ηh − B₀h)(p_η − p_{η₀}) dμ`, with `B₀ = B_{η₀}` and `B₀*B₀h(z) = ∫ B₀h(x) p(x | z) dμ(x)`.
The left side is `Ψ₂(θ₀, η)h` (see `integral_prod_mixtureScore_sub_eq`). -/
theorem integral_mixtureScoreOperator_mul_sub_eq (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    ∫ x, mixtureScoreOperator p η h x * mixtureDensity p η₀ x ∂μ + ∫ z, h z ∂η₀ -
        2 * ∫ z, h z ∂η =
      -((∫ z, h z ∂η - ∫ z, h z ∂η₀) +
        (∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η -
          ∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η₀)) -
      ∫ x, (mixtureScoreOperator p η h x - mixtureScoreOperator p η₀ h x) *
        (mixtureDensity p η x - mixtureDensity p η₀ x) ∂μ := by
  rw [hp.integral_mul_mixtureDensity_eq_sub η η₀
    (hp.measurable_mixtureScoreOperator (η := η₀) hh)
    (integrable_mixtureScoreOperator_mul hp η η hh hC)
    (integrable_mixtureScoreOperator_mul hp η η₀ hh hC)
    (integrable_mixtureScoreOperator_mul hp η₀ η hh hC)
    (integrable_mixtureScoreOperator_mul hp η₀ η₀ hh hC),
    hp.integral_mixtureScoreOperator_mul (η := η) hh hC]
  ring

private theorem integral_prod_mixtureDensity_mul_add (η' ν : Measure 𝒵) [IsProbabilityMeasure η']
    [IsProbabilityMeasure ν] {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {g : 𝒵 → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D) :
    ∫ q, mixtureDensity p η' q.1 * (f q.1 + g q.2) ∂(μ.prod ν) =
      ∫ x, mixtureDensity p η' x * f x ∂μ + ∫ z, g z ∂ν := by
  have im := hp.integrable_mixtureDensity (η := η')
  have hm1 := hp.integral_mixtureDensity (η := η')
  have imf : Integrable (fun x => mixtureDensity p η' x * f x) μ :=
    (im.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC x)).congr (Eventually.of_forall fun x => mul_comm _ _)
  have ig : Integrable g ν := (integrable_const D).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hD z)
  have iA : Integrable (fun q : 𝒳 × 𝒵 => mixtureDensity p η' q.1 * f q.1 * 1) (μ.prod ν) :=
    imf.mul_prod (g := fun _ : 𝒵 => (1 : ℝ)) (integrable_const 1)
  have iB : Integrable (fun q : 𝒳 × 𝒵 => mixtureDensity p η' q.1 * g q.2) (μ.prod ν) :=
    im.mul_prod ig
  have e : (fun q : 𝒳 × 𝒵 => mixtureDensity p η' q.1 * (f q.1 + g q.2)) =
      fun q => mixtureDensity p η' q.1 * f q.1 * 1 + mixtureDensity p η' q.1 * g q.2 := by
    funext q; ring
  rw [e, integral_add iA iB,
    integral_prod_mul (fun x => mixtureDensity p η' x * f x) (fun _ => (1 : ℝ)),
    integral_prod_mul (mixtureDensity p η') g, hm1]
  simp

/-- **The second row of `Ψ̇₀` with an exact remainder** (Example 3.3.10, p. 425: "Uniformly in
`h`, `Ψ₂(θ, η)h − Ψ₂(θ₀, η₀)h ≈ … − ∫ (I + B₀*B₀)h d(η − η₀)`", at `θ = θ₀`): for bounded
measurable `h` and the score `A_ηh(x, y) = B_ηh(x) + h(y)`,
`Ψ₂(θ₀, η)h = P₀A_ηh − P_ηA_ηh
  = −((∫ h dη − ∫ h dη₀) + (∫ B₀*B₀h dη − ∫ B₀*B₀h dη₀)) − ∫ (B_ηh − B₀h)(p_η − p_{η₀}) dμ`,
where `P₀ = P_{η₀} ⊗ η₀` and `P_η ⊗ η` are written as `μ ⊗ η` integrals with the weight
`p(x | η)`. The first term is the book's `Ψ̇₂₂(η − η₀)h = −∫ (I + B₀*B₀)h d(η − η₀)`; the
second is the remainder, a product of two differences. No regularity of the kernel is used. -/
theorem integral_prod_mixtureScore_sub_eq (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    ∫ q, mixtureDensity p η₀ q.1 * (mixtureScoreOperator p η h q.1 + h q.2) ∂(μ.prod η₀) -
        ∫ q, mixtureDensity p η q.1 * (mixtureScoreOperator p η h q.1 + h q.2) ∂(μ.prod η) =
      -((∫ z, h z ∂η - ∫ z, h z ∂η₀) +
        (∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η -
          ∫ z, ∫ x, mixtureScoreOperator p η₀ h x * p x z ∂μ ∂η₀)) -
      ∫ x, (mixtureScoreOperator p η h x - mixtureScoreOperator p η₀ h x) *
        (mixtureDensity p η x - mixtureDensity p η₀ x) ∂μ := by
  have hBm := hp.measurable_mixtureScoreOperator (η := η) hh
  have hB : ∀ x, |mixtureScoreOperator p η h x| ≤ C := hp.abs_mixtureScoreOperator_le (η := η) hC
  rw [integral_prod_mixtureDensity_mul_add hp η₀ η₀ hBm hB hh hC,
    integral_prod_mixtureDensity_mul_add hp η η hBm hB hh hC,
    ← hp.integral_mixtureScoreOperator_mul_sub_eq η η₀ hh hC]
  have e1 : ∫ x, mixtureDensity p η₀ x * mixtureScoreOperator p η h x ∂μ =
      ∫ x, mixtureScoreOperator p η h x * mixtureDensity p η₀ x ∂μ := by
    simp only [mul_comm]
  have e2 : ∫ x, mixtureDensity p η x * mixtureScoreOperator p η h x ∂μ = ∫ z, h z ∂η := by
    rw [← hp.integral_mixtureScoreOperator_mul (η := η) hh hC]
    simp only [mul_comm]
  rw [e1, e2]
  ring

end IsDensityKernel

end Derivative

section Examples

open scoped NNReal

/-- **Non-vacuity of `IsDensityKernel.integral_prod_mixtureScore_sub_eq`** in the book's normal
location kernel (`θ₀ = 1`), with distinct mixing laws `η = δ₁`, `η₀ = δ₀` and the non-constant
direction `h(z) = min(1, max(0, z))`. -/
example :
    ∫ q, mixtureDensity (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 0) q.1 *
        (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1)
          (fun z => min 1 (max 0 z)) q.1 + min 1 (max 0 q.2))
        ∂((volume : Measure ℝ).prod (Measure.dirac 0)) -
      ∫ q, mixtureDensity (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1) q.1 *
        (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1)
          (fun z => min 1 (max 0 z)) q.1 + min 1 (max 0 q.2))
        ∂((volume : Measure ℝ).prod (Measure.dirac 1)) =
      -((∫ z, min 1 (max 0 z) ∂(Measure.dirac 1) - ∫ z, min 1 (max 0 z) ∂(Measure.dirac 0)) +
        (∫ z, ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 0)
            (fun z => min 1 (max 0 z)) x * gaussianPDFReal z 1 x ∂volume ∂(Measure.dirac 1) -
          ∫ z, ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 0)
            (fun z => min 1 (max 0 z)) x * gaussianPDFReal z 1 x ∂volume
              ∂(Measure.dirac 0))) -
      ∫ x, (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1)
          (fun z => min 1 (max 0 z)) x -
        mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 0)
          (fun z => min 1 (max 0 z)) x) *
        (mixtureDensity (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1) x -
          mixtureDensity (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 0) x) ∂volume :=
  (isDensityKernel_gaussianPDFReal one_ne_zero).integral_prod_mixtureScore_sub_eq
    (Measure.dirac 1) (Measure.dirac 0) (C := 1) (by fun_prop) fun z => by
      rw [abs_le]; constructor <;> linarith [le_min zero_le_one (le_max_left 0 z),
        min_le_left 1 (max 0 z)]

/-- **Non-vacuity of the mean-zero hypothesis** of
`IsDensityKernel.integral_mul_mixtureDensity_eq_of_mean_zero`, in the normal location kernel
with `η = δ₁` and `h(z) = min(1, max(0, z))`: `g = B_ηh − ∫ h dη` has mean zero under `P_η`. -/
example : ∫ x, (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1)
      (fun z => min 1 (max 0 z)) x - ∫ z, min 1 (max 0 z) ∂(Measure.dirac 1)) *
      mixtureDensity (fun x z => gaussianPDFReal z 1 x) (Measure.dirac 1) x ∂volume = 0 :=
  (isDensityKernel_gaussianPDFReal one_ne_zero).integral_mixtureScoreOperator_sub_mul_eq_zero
    (Measure.dirac 1) (C := 1) (by fun_prop) fun z => by
      rw [abs_le]; constructor <;> linarith [le_min zero_le_one (le_max_left 0 z),
        min_le_left 1 (max 0 z)]

end Examples

end ZEstimator

end EmpiricalProcess
