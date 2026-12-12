/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureDerivative
import EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker

/-!
# The mixture model: mean-zero `θ`-scores and the `θ`-row of `Ψ̇₀`

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427. The maps are
`Ψ₁(θ, η) = P₀ℓ̇_{θ,η}` and `Ψ₂(θ, η)h = P₀A_{θ,η}h − P_{θ,η}A_{θ,η}h` (p. 423), and the book
derives the derivative `Ψ̇₀` "informally" (p. 425), with `Ψ̇₁₁(θ − θ₀) = −I₀(θ − θ₀)` and
`Ψ̇₂₁(θ − θ₀)h = −P₀A₀hℓ̇₀ (θ − θ₀)`. The `η`-direction identities at `θ = θ₀` are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureDerivative`. This file adds the mean-zero property
of the `θ`-scores and the expansions in **both** directions, `θ` and `η`, as exact identities
with explicit remainders, for arbitrary density kernels.

## Setting

Two density kernels with respect to the same `μ`: `p(x | z)` (the kernel at `θ`) and
`p₀(x | z)` (the kernel at `θ₀`), and two mixing laws `η`, `η₀`. Write
`q = p(· | η)`, `q₁ = p₀(· | η)` and `q₀ = p₀(· | η₀)` for the mixture densities, `t = θ − θ₀`,
`B*₀f(z) = ∫ f(x) p₀(x | z) dμ(x)` and `d₀` for any function playing the role of the
`θ`-derivative of the density at `(θ₀, η₀)`; in the book's smooth case `d₀ = ℓ̇₀ q₀`.

## Main results

* `IsDensityKernel.integral_mixtureScore_mul_mixtureDensity_eq_zero`: a mixture score
  `ℓ(x) = ∫ s(x, z) p(x | z) dη(z) / p(x | η)` has mean zero under `P_η` whenever every
  conditional score `s(·, z)` has mean zero under `p(· | z)` (p. 425); with the integrability
  `IsDensityKernel.integrable_mixtureScore_mul_mixtureDensity`.
* `integral_gaussianScaleScore_mul_eq_zero`: **the `θ`-score of the normal location mixture has
  mean zero**, `∫ ℓ̇_{θ,η} dP_{θ,η} = 0`, for every mixing probability `η` on `ℝ`; so
  `Ψ₁(θ₀, η₀) = 0`.
* `IsDensityKernel.integral_mul_sub_mixtureDensity_eq`: **the joint expansion of a linear
  functional of the density**: `∫ f(q − q₀) dμ = t ∫ f d₀ dμ + ∫ B*₀f d(η − η₀) +
  ∫ f(q − q₁ − td₀) dμ`.
* `IsDensityKernel.integral_mul_mixtureDensity_eq_theta_eta`: **the first row**: if
  `∫ g q dμ = 0` (`g = ℓ̇_{θ,η}`), then for every `ℓ₀`
  `P₀g = −t ∫ ℓ₀ d₀ − ∫ B*₀ℓ₀ d(η − η₀) − ∫ ℓ₀(q − q₁ − td₀) − ∫ (g − ℓ₀)(q − q₀)`; with
  `d₀ = ℓ̇₀q₀` the first two terms are `Ψ̇₁₁(θ − θ₀) + Ψ̇₁₂(η − η₀)`.
* `IsDensityKernel.integral_prod_mixtureScore_sub_eq_theta_eta`: **the second row**: for
  bounded measurable `h`, `Ψ₂(θ, η)h = −t ∫ B₀h d₀ − [∫ h d(η − η₀) + ∫ B*₀B₀h d(η − η₀)]
  − ∫ B₀h (q − q₁ − td₀) − ∫ (B_{θ,η}h − B₀h)(q − q₀)`, with `Ψ₂` in the book's product form.
* `IsDensityKernel.integral_mul_mixtureDensity_eq_theta` and
  `IsDensityKernel.integral_prod_mixtureScore_sub_eq_theta`: the **`θ`-row** (`η = η₀`):
  `Ψ₁(θ, η₀) = −I₀t − ∫ ℓ̇₀(q − q₀ − tℓ̇₀q₀) − ∫ (ℓ̇_{θ,η₀} − ℓ̇₀)(q − q₀)` and
  `Ψ₂(θ, η₀)h = −t P₀(A₀h ℓ̇₀) − ∫ B₀h (q − q₀ − tℓ̇₀q₀) − ∫ (B_θh − B₀h)(q − q₀)`; the leading
  terms are the book's `Ψ̇₁₁` and `Ψ̇₂₁` (p. 425).

## Relation to the book and what is not formalized

The identities hold for every pair of density kernels and every choice of `ℓ₀` and `d₀`; no
differentiability enters. The book's `≈` becomes the statement that the remainders are
`o(|θ − θ₀| + ‖η − η₀‖)`; that step, under explicit `χ²`- and `L₂`-conditions, is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`; the integrability of the normal-mixture
`θ`-scores under a different mixture law and the remainder bounds for the normal kernel are verified
in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet` (`frechetDirDiff_gaussianMixture`).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter

open scoped NNReal

section MeanZero

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ]
  {p : 𝒳 → 𝒵 → ℝ}

namespace IsDensityKernel

variable (hp : IsDensityKernel μ p)
include hp

/-- `(∫ s(x, z) p(x | z) dη(z) / p(x | η)) · p(x | η) = ∫ s(x, z) p(x | z) dη(z)` for
`μ`-almost every `x` (where `p(x | η) = 0` the kernel vanishes `η`-almost everywhere). -/
theorem ae_integral_mul_div_mixtureDensity_mul (η : Measure 𝒵) [IsProbabilityMeasure η]
    (s : 𝒳 → 𝒵 → ℝ) :
    ∀ᵐ x ∂μ, (∫ z, s x z * p x z ∂η) / mixtureDensity p η x * mixtureDensity p η x =
      ∫ z, s x z * p x z ∂η := by
  filter_upwards [hp.ae_integrable_right (η := η)] with x hx
  rcases eq_or_ne (mixtureDensity p η x) 0 with h0 | h0
  · have hz : (fun z => p x z) =ᵐ[η] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => hp.nonneg x z) hx).1 h0
    rw [h0, mul_zero, integral_eq_zero_of_ae]
    filter_upwards [hz] with z hz'
    simp only [Pi.zero_apply] at hz' ⊢
    rw [hz', mul_zero]
  · exact div_mul_cancel₀ _ h0

/-- A **mixture score is integrable** under `P_η`: if `(x, z) ↦ s(x, z) p(x | z)` is
`μ ⊗ η`-integrable, then `ℓ · p(· | η)` is `μ`-integrable for
`ℓ(x) = ∫ s(x, z) p(x | z) dη(z) / p(x | η)`. -/
theorem integrable_mixtureScore_mul_mixtureDensity (η : Measure 𝒵) [IsProbabilityMeasure η]
    {s : 𝒳 → 𝒵 → ℝ} (hs : Integrable (fun q : 𝒳 × 𝒵 => s q.1 q.2 * p q.1 q.2) (μ.prod η)) :
    Integrable (fun x => (∫ z, s x z * p x z ∂η) / mixtureDensity p η x *
      mixtureDensity p η x) μ :=
  hs.integral_prod_left.congr
    ((hp.ae_integral_mul_div_mixtureDensity_mul η s).mono fun _ hx => hx.symm)

/-- **Mixture scores have mean zero** (Example 3.3.10, p. 425: "the expectation
`∫ ℓ̇₀(x | z) p₀(x | z) dμ(x) = 0` for every `z`"): if `(x, z) ↦ s(x, z) p(x | z)` is
`μ ⊗ η`-integrable and `∫ s(x, z) p(x | z) dμ(x) = 0` for `η`-almost every `z`, then the
mixture score `ℓ(x) = ∫ s(x, z) p(x | z) dη(z) / p(x | η)` satisfies `∫ ℓ dP_η = 0`. -/
theorem integral_mixtureScore_mul_mixtureDensity_eq_zero (η : Measure 𝒵)
    [IsProbabilityMeasure η] {s : 𝒳 → 𝒵 → ℝ}
    (hs : Integrable (fun q : 𝒳 × 𝒵 => s q.1 q.2 * p q.1 q.2) (μ.prod η))
    (hs0 : ∀ᵐ z ∂η, ∫ x, s x z * p x z ∂μ = 0) :
    ∫ x, (∫ z, s x z * p x z ∂η) / mixtureDensity p η x * mixtureDensity p η x ∂μ = 0 := by
  rw [integral_congr_ae (hp.ae_integral_mul_div_mixtureDensity_mul η s)]
  exact integral_integral_score_mul_eq_zero hs hs0

end IsDensityKernel

end MeanZero

section GaussianMeanZero

/-- **The `θ`-score of the normal location mixture has mean zero** (Example 3.3.10, p. 425):
`∫ ℓ̇_{θ,η}(x) p_θ(x | η) dx = 0` for `gaussianScaleScore` (variance `v = θ² ≠ 0`) and every
mixing probability `η` on `ℝ`; no compactness of the support of `η` is needed. In particular
`Ψ₁(θ₀, η₀) = P₀ℓ̇₀ = 0`. Proof: `p_θ(· | η) > 0`, so `ℓ̇_{θ,η} p_θ(· | η) = θ⁻¹ ∫ s p dη` with
`s(x, z) = (x − z)²/θ² − 1`, and `integral_integral_gaussianScore_mul_eq_zero`. -/
theorem integral_gaussianScaleScore_mul_eq_zero {v : ℝ≥0} (hv : v ≠ 0) (η : Measure ℝ)
    [IsProbabilityMeasure η] :
    ∫ x, gaussianScaleScore v η x * mixtureDensity (fun x z => gaussianPDFReal z v x) η x = 0 :=
  by
  have e : ∀ x, gaussianScaleScore v η x *
      mixtureDensity (fun x z => gaussianPDFReal z v x) η x =
      (√(v : ℝ))⁻¹ * ∫ z, ((x - z) ^ 2 / v - 1) * gaussianPDFReal z v x ∂η := by
    intro x
    rw [gaussianScaleScore,
      div_mul_cancel₀ _ (mixtureDensity_gaussianPDFReal_pos (η := η) hv x).ne',
      ← integral_const_mul]
    congr 1
    funext z
    rw [div_eq_mul_inv]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_integral_gaussianScore_mul_eq_zero hv η, mul_zero]

end GaussianMeanZero

section Expansion

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ]
  {p p₀ : 𝒳 → 𝒵 → ℝ}

/-- **Integrating out `y`**: `∫ q(x)(f(x) + g(y)) d(μ ⊗ ν) = ∫ f q dμ + ∫ g dν` for the
mixture density `q = p(· | η')` and bounded measurable `f`, `g`. -/
theorem integral_prod_mixtureDensity_mul_add_eq (hp : IsDensityKernel μ p)
    (η' ν : Measure 𝒵) [IsProbabilityMeasure η'] [IsProbabilityMeasure ν] {f : 𝒳 → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {g : 𝒵 → ℝ} (hg : Measurable g) {D : ℝ}
    (hD : ∀ z, |g z| ≤ D) :
    ∫ q, mixtureDensity p η' q.1 * (f q.1 + g q.2) ∂(μ.prod ν) =
      ∫ x, f x * mixtureDensity p η' x ∂μ + ∫ z, g z ∂ν := by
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
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-- A bounded measurable function times a mixture density is integrable. -/
private theorem integrable_bdd_mul_mixtureDensity (hp : IsDensityKernel μ p) (η : Measure 𝒵)
    [IsProbabilityMeasure η] {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x * mixtureDensity p η x) μ :=
  (hp.integrable_mixtureDensity (η := η)).bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

namespace IsDensityKernel

/-- **The joint expansion of a linear functional of the mixture density** (Example 3.3.10,
p. 425, made exact). With `q = p(· | η)`, `q₁ = p₀(· | η)`, `q₀ = p₀(· | η₀)`, any real `t`
and any integrable `d₀`,
`∫ f(q − q₀) dμ = t ∫ f d₀ dμ + (∫ B*₀f dη − ∫ B*₀f dη₀) + ∫ f(q − q₁ − td₀) dμ`, where
`B*₀f(z) = ∫ f(x) p₀(x | z) dμ(x)`. Only `p₀` needs to be a density kernel; `q` may be any
function. -/
theorem integral_mul_sub_mixtureDensity_eq (hp₀ : IsDensityKernel μ p₀) (η η₀ : Measure 𝒵)
    [IsProbabilityMeasure η] [IsProbabilityMeasure η₀] {f q d₀ : 𝒳 → ℝ} (t : ℝ)
    (hf : Measurable f) (hfq : Integrable (fun x => f x * q x) μ)
    (hf1 : Integrable (fun x => f x * mixtureDensity p₀ η x) μ)
    (hf0 : Integrable (fun x => f x * mixtureDensity p₀ η₀ x) μ)
    (hfd : Integrable (fun x => f x * d₀ x) μ) :
    ∫ x, f x * (q x - mixtureDensity p₀ η₀ x) ∂μ =
      t * ∫ x, f x * d₀ x ∂μ +
        (∫ z, ∫ x, f x * p₀ x z ∂μ ∂η - ∫ z, ∫ x, f x * p₀ x z ∂μ ∂η₀) +
        ∫ x, f x * (q x - mixtureDensity p₀ η x - t * d₀ x) ∂μ := by
  rw [← hp₀.integral_mul_mixtureDensity_eq_integral_adjoint η hf hf1,
    ← hp₀.integral_mul_mixtureDensity_eq_integral_adjoint η₀ hf hf0]
  have e1 : (fun x => f x * (q x - mixtureDensity p₀ η₀ x)) =
      fun x => f x * q x - f x * mixtureDensity p₀ η₀ x := by funext x; ring
  have e2 : (fun x => f x * (q x - mixtureDensity p₀ η x - t * d₀ x)) =
      fun x => f x * q x - f x * mixtureDensity p₀ η x - t * (f x * d₀ x) := by
    funext x; ring
  have i1 : Integrable (fun x => f x * q x - f x * mixtureDensity p₀ η x) μ := hfq.sub hf1
  rw [e1, e2, integral_sub hfq hf0, integral_sub i1 (hfd.const_mul t),
    integral_sub hfq hf1, integral_const_mul]
  ring

/-- **The first row of `Ψ̇₀`, jointly in `θ` and `η`, with exact remainders** (Example 3.3.10,
p. 425). Let `q = p(· | η)` (the model at `(θ, η)`), `q₁ = p₀(· | η)`, `q₀ = p₀(· | η₀)` (the
truth), `t = θ − θ₀`. If `g` has mean zero under `q` (the book's `g = ℓ̇_{θ,η}`; see
`integral_gaussianScaleScore_mul_eq_zero`), then for every measurable `ℓ₀` and `d₀`,
`∫ g q₀ dμ = −t ∫ ℓ₀ d₀ − (∫ B*₀ℓ₀ dη − ∫ B*₀ℓ₀ dη₀) − ∫ ℓ₀(q − q₁ − td₀) − ∫ (g − ℓ₀)(q − q₀)`.
With `ℓ₀ = ℓ̇₀` and `d₀ = ℓ̇₀q₀` the first two terms are the book's
`Ψ̇₁₁(θ − θ₀) = −I₀(θ − θ₀)` and `Ψ̇₁₂(η − η₀) = −∫ B₀*ℓ̇₀ d(η − η₀)`; the last two are the
remainder. The kernel `p` enters only through `q`. -/
theorem integral_mul_mixtureDensity_eq_theta_eta (hp₀ : IsDensityKernel μ p₀)
    (η η₀ : Measure 𝒵) [IsProbabilityMeasure η] [IsProbabilityMeasure η₀] {g ℓ₀ q d₀ : 𝒳 → ℝ}
    (t : ℝ) (hℓ₀ : Measurable ℓ₀) (hgq : Integrable (fun x => g x * q x) μ)
    (hg0 : Integrable (fun x => g x * mixtureDensity p₀ η₀ x) μ)
    (hℓq : Integrable (fun x => ℓ₀ x * q x) μ)
    (hℓ1 : Integrable (fun x => ℓ₀ x * mixtureDensity p₀ η x) μ)
    (hℓ0 : Integrable (fun x => ℓ₀ x * mixtureDensity p₀ η₀ x) μ)
    (hℓd : Integrable (fun x => ℓ₀ x * d₀ x) μ) (hmean : ∫ x, g x * q x ∂μ = 0) :
    ∫ x, g x * mixtureDensity p₀ η₀ x ∂μ =
      -(t * ∫ x, ℓ₀ x * d₀ x ∂μ) -
        (∫ z, ∫ x, ℓ₀ x * p₀ x z ∂μ ∂η - ∫ z, ∫ x, ℓ₀ x * p₀ x z ∂μ ∂η₀) -
        ∫ x, ℓ₀ x * (q x - mixtureDensity p₀ η x - t * d₀ x) ∂μ -
        ∫ x, (g x - ℓ₀ x) * (q x - mixtureDensity p₀ η₀ x) ∂μ := by
  have hexp := integral_mul_sub_mixtureDensity_eq hp₀ η η₀ t hℓ₀ hℓq hℓ1 hℓ0 hℓd
  have e : (fun x => (g x - ℓ₀ x) * (q x - mixtureDensity p₀ η₀ x)) =
      fun x => (g x * q x - g x * mixtureDensity p₀ η₀ x) -
        ℓ₀ x * (q x - mixtureDensity p₀ η₀ x) := by funext x; ring
  have hℓ' : Integrable (fun x => ℓ₀ x * (q x - mixtureDensity p₀ η₀ x)) μ :=
    (hℓq.sub hℓ0).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have i1 : Integrable (fun x => g x * q x - g x * mixtureDensity p₀ η₀ x) μ := hgq.sub hg0
  rw [e, integral_sub i1 hℓ', integral_sub hgq hg0, hmean, hexp]
  ring

/-- **The second row of `Ψ̇₀`, jointly in `θ` and `η`, with exact remainders** (Example 3.3.10,
p. 425: "Uniformly in `h`, `Ψ₂(θ, η)h − Ψ₂(θ₀, η₀)h ≈ −(θ − θ₀) ∫ A₀h ℓ̇₀ dP₀ −
∫ (I + B₀*B₀)h d(η − η₀)`"; on p. 425 the book prints `Ψ₂(θ, h)h`, a misprint for
`Ψ₂(θ, η)h`). For density kernels `p` (at `θ`) and `p₀` (at `θ₀`), mixing laws
`η`, `η₀`, a bounded measurable `h`, `t = θ − θ₀` and any integrable `d₀`,
`Ψ₂(θ, η)h = P₀A_{θ,η}h − P_{θ,η}A_{θ,η}h` equals
`−t ∫ B₀h d₀ − ((∫ h dη − ∫ h dη₀) + (∫ B*₀B₀h dη − ∫ B*₀B₀h dη₀))
 − ∫ B₀h (q − q₁ − td₀) − ∫ (B_{θ,η}h − B₀h)(q − q₀)`,
where `A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)`, `B_{θ,η} = mixtureScoreOperator p η`,
`B₀ = mixtureScoreOperator p₀ η₀`, `P₀ = q₀μ ⊗ η₀` and `P_{θ,η} = qμ ⊗ η`. With `d₀ = ℓ̇₀q₀`
the first term is `Ψ̇₂₁(θ − θ₀)h = −P₀(A₀hℓ̇₀)(θ − θ₀)` (see `integral_prod_mixtureScore_mul`)
and the second is `Ψ̇₂₂(η − η₀)h`. -/
theorem integral_prod_mixtureScore_sub_eq_theta_eta (hp : IsDensityKernel μ p)
    (hp₀ : IsDensityKernel μ p₀) (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C)
    {d₀ : 𝒳 → ℝ} (t : ℝ) (hd : Integrable d₀ μ) :
    ∫ q, mixtureDensity p₀ η₀ q.1 * (mixtureScoreOperator p η h q.1 + h q.2) ∂(μ.prod η₀) -
        ∫ q, mixtureDensity p η q.1 * (mixtureScoreOperator p η h q.1 + h q.2) ∂(μ.prod η) =
      -(t * ∫ x, mixtureScoreOperator p₀ η₀ h x * d₀ x ∂μ) -
        ((∫ z, h z ∂η - ∫ z, h z ∂η₀) +
          (∫ z, ∫ x, mixtureScoreOperator p₀ η₀ h x * p₀ x z ∂μ ∂η -
            ∫ z, ∫ x, mixtureScoreOperator p₀ η₀ h x * p₀ x z ∂μ ∂η₀)) -
        ∫ x, mixtureScoreOperator p₀ η₀ h x *
          (mixtureDensity p η x - mixtureDensity p₀ η x - t * d₀ x) ∂μ -
        ∫ x, (mixtureScoreOperator p η h x - mixtureScoreOperator p₀ η₀ h x) *
          (mixtureDensity p η x - mixtureDensity p₀ η₀ x) ∂μ := by
  set B := mixtureScoreOperator p η h with hBdef
  set B₀ := mixtureScoreOperator p₀ η₀ h with hB₀def
  have hBm : Measurable B := hp.measurable_mixtureScoreOperator (η := η) hh
  have hB : ∀ x, |B x| ≤ C := hp.abs_mixtureScoreOperator_le (η := η) hC
  have hB₀m : Measurable B₀ := hp₀.measurable_mixtureScoreOperator (η := η₀) hh
  have hB₀ : ∀ x, |B₀ x| ≤ C := hp₀.abs_mixtureScoreOperator_le (η := η₀) hC
  rw [integral_prod_mixtureDensity_mul_add_eq hp₀ η₀ η₀ hBm hB hh hC,
    integral_prod_mixtureDensity_mul_add_eq hp η η hBm hB hh hC]
  have hBq : ∫ x, B x * mixtureDensity p η x ∂μ = ∫ z, h z ∂η :=
    hp.integral_mixtureScoreOperator_mul (η := η) hh hC
  have iBq := integrable_bdd_mul_mixtureDensity hp η hBm hB
  have iBq0 := integrable_bdd_mul_mixtureDensity hp₀ η₀ hBm hB
  have iB₀q := integrable_bdd_mul_mixtureDensity hp η hB₀m hB₀
  have iB₀q1 := integrable_bdd_mul_mixtureDensity hp₀ η hB₀m hB₀
  have iB₀q0 := integrable_bdd_mul_mixtureDensity hp₀ η₀ hB₀m hB₀
  have iB₀d : Integrable (fun x => B₀ x * d₀ x) μ :=
    hd.bdd_mul hB₀m.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hB₀ x)
  have hexp := integral_mul_sub_mixtureDensity_eq hp₀ η η₀ t hB₀m iB₀q iB₀q1 iB₀q0 iB₀d
  have e : (fun x => (B x - B₀ x) * (mixtureDensity p η x - mixtureDensity p₀ η₀ x)) =
      fun x => (B x * mixtureDensity p η x - B x * mixtureDensity p₀ η₀ x) -
        B₀ x * (mixtureDensity p η x - mixtureDensity p₀ η₀ x) := by funext x; ring
  have iB₀' : Integrable (fun x => B₀ x * (mixtureDensity p η x - mixtureDensity p₀ η₀ x)) μ :=
    (iB₀q.sub iB₀q0).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have i1 : Integrable (fun x => B x * mixtureDensity p η x - B x * mixtureDensity p₀ η₀ x) μ :=
    iBq.sub iBq0
  rw [e, integral_sub i1 iB₀', integral_sub iBq iBq0, hBq, hexp]
  ring

/-- **The `θ`-row, first component** (Example 3.3.10, p. 425: `Ψ̇₁₁(θ − θ₀) = −I₀(θ − θ₀)`), with
an exact remainder: for density kernels `p` (at `θ`) and `p₀` (at `θ₀`) and the true mixing law
`η₀`, if `g` (the book's `ℓ̇_{θ,η₀}`) has mean zero under `q = p(· | η₀)`, then for every
measurable `ℓ₀` (the book's `ℓ̇₀`) with `ℓ₀² q₀` integrable,
`Ψ₁(θ, η₀) = ∫ g q₀ dμ = −I₀t − ∫ ℓ₀(q − q₀ − tℓ₀q₀) dμ − ∫ (g − ℓ₀)(q − q₀) dμ`, where
`I₀ = ∫ ℓ₀² q₀ dμ` and `t = θ − θ₀`. -/
theorem integral_mul_mixtureDensity_eq_theta (hp₀ : IsDensityKernel μ p₀)
    (η₀ : Measure 𝒵) [IsProbabilityMeasure η₀] {g ℓ₀ q : 𝒳 → ℝ} (t : ℝ) (hℓ₀ : Measurable ℓ₀)
    (hgq : Integrable (fun x => g x * q x) μ)
    (hg0 : Integrable (fun x => g x * mixtureDensity p₀ η₀ x) μ)
    (hℓq : Integrable (fun x => ℓ₀ x * q x) μ)
    (hℓ0 : Integrable (fun x => ℓ₀ x * mixtureDensity p₀ η₀ x) μ)
    (hI : Integrable (fun x => ℓ₀ x ^ 2 * mixtureDensity p₀ η₀ x) μ)
    (hmean : ∫ x, g x * q x ∂μ = 0) :
    ∫ x, g x * mixtureDensity p₀ η₀ x ∂μ =
      -((∫ x, ℓ₀ x ^ 2 * mixtureDensity p₀ η₀ x ∂μ) * t) -
        ∫ x, ℓ₀ x * (q x - mixtureDensity p₀ η₀ x - t * (ℓ₀ x * mixtureDensity p₀ η₀ x)) ∂μ -
        ∫ x, (g x - ℓ₀ x) * (q x - mixtureDensity p₀ η₀ x) ∂μ := by
  have hℓd : Integrable (fun x => ℓ₀ x * (ℓ₀ x * mixtureDensity p₀ η₀ x)) μ :=
    hI.congr (Eventually.of_forall fun x => by ring)
  have := integral_mul_mixtureDensity_eq_theta_eta hp₀ η₀ η₀ t hℓ₀ hgq hg0 hℓq hℓ0 hℓ0 hℓd hmean
  rw [this, sub_self]
  have e : ∫ x, ℓ₀ x * (ℓ₀ x * mixtureDensity p₀ η₀ x) ∂μ =
      ∫ x, ℓ₀ x ^ 2 * mixtureDensity p₀ η₀ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e]
  ring

/-- **The `θ`-row, second component** (Example 3.3.10, p. 425:
`Ψ̇₂₁(θ − θ₀)h = −P₀A₀hℓ̇₀ (θ − θ₀)`), with exact remainders: for density kernels `p` (at `θ`)
and `p₀` (at `θ₀`), the true mixing law `η₀`, a bounded measurable `h`, and a measurable mean-zero
`ℓ₀` with `ℓ₀ q₀` integrable,
`Ψ₂(θ, η₀)h = −t P₀(A₀h ℓ₀) − ∫ B₀h (q − q₀ − tℓ₀q₀) dμ − ∫ (B_θh − B₀h)(q − q₀) dμ`, with
`P₀(A₀h ℓ₀)` written as the `μ ⊗ η₀`-integral of `q₀(x)(B₀h(x) + h(y))ℓ₀(x)`. -/
theorem integral_prod_mixtureScore_sub_eq_theta (hp : IsDensityKernel μ p)
    (hp₀ : IsDensityKernel μ p₀) (η₀ : Measure 𝒵) [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) {ℓ₀ : 𝒳 → ℝ} (hℓ₀ : Measurable ℓ₀)
    (hℓ0 : Integrable (fun x => mixtureDensity p₀ η₀ x * ℓ₀ x) μ)
    (hℓ00 : ∫ x, mixtureDensity p₀ η₀ x * ℓ₀ x ∂μ = 0) (t : ℝ) :
    ∫ q, mixtureDensity p₀ η₀ q.1 * (mixtureScoreOperator p η₀ h q.1 + h q.2) ∂(μ.prod η₀) -
        ∫ q, mixtureDensity p η₀ q.1 * (mixtureScoreOperator p η₀ h q.1 + h q.2)
          ∂(μ.prod η₀) =
      -(t * ∫ q, mixtureDensity p₀ η₀ q.1 *
          ((mixtureScoreOperator p₀ η₀ h q.1 + h q.2) * ℓ₀ q.1) ∂(μ.prod η₀)) -
        ∫ x, mixtureScoreOperator p₀ η₀ h x *
          (mixtureDensity p η₀ x - mixtureDensity p₀ η₀ x -
            t * (ℓ₀ x * mixtureDensity p₀ η₀ x)) ∂μ -
        ∫ x, (mixtureScoreOperator p η₀ h x - mixtureScoreOperator p₀ η₀ h x) *
          (mixtureDensity p η₀ x - mixtureDensity p₀ η₀ x) ∂μ := by
  have hd : Integrable (fun x => ℓ₀ x * mixtureDensity p₀ η₀ x) μ :=
    hℓ0.congr (Eventually.of_forall fun x => mul_comm _ _)
  rw [integral_prod_mixtureScore_sub_eq_theta_eta hp hp₀ η₀ η₀ hh hC t hd, sub_self, sub_self,
    add_zero, hp₀.integral_prod_mixtureScore_mul hℓ₀ hℓ0 hℓ00 hh hC]
  have hadj := hp₀.integral_mul_mixtureScoreOperator_mul (η := η₀) hℓ₀ hd hh hC
  have e : ∫ x, mixtureScoreOperator p₀ η₀ h x * (ℓ₀ x * mixtureDensity p₀ η₀ x) ∂μ =
      ∫ x, ℓ₀ x * mixtureScoreOperator p₀ η₀ h x * mixtureDensity p₀ η₀ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e, hadj]
  simp only [sub_zero]

end IsDensityKernel

end Expansion

section Examples

/-- The kernel of the discrete example: `p(x | z) = 3/4` if `x = z`, `1/4` otherwise. -/
private noncomputable def exKer (x z : Fin 2) : ℝ := if x = z then 3 / 4 else 1 / 4

private theorem exKer_isDensityKernel :
    IsDensityKernel (Measure.count : Measure (Fin 2)) exKer where
  measurable := Measurable.of_discrete
  nonneg x z := by unfold exKer; split_ifs <;> norm_num
  integral_eq_one z := by
    rw [integral_fintype Integrable.of_finite]
    fin_cases z <;> simp [exKer, Fin.sum_univ_two] <;> norm_num

/-- **Non-vacuity of `IsDensityKernel.integral_mixtureScore_mul_mixtureDensity_eq_zero`** with a
non-constant conditional score: on `𝒳 = 𝒵 = {0, 1}` with counting measure, the kernel
`p(x | z) = 3/4` if `x = z` and `1/4` otherwise, the conditional score `s(x, z) = 1` if `x = z`
and `−3` otherwise (mean zero under every `p(· | z)`), and every mixing probability `η`. -/
example (η : Measure (Fin 2)) [IsProbabilityMeasure η] :
    ∫ x, (∫ z, (if x = z then (1 : ℝ) else -3) * exKer x z ∂η) / mixtureDensity exKer η x *
      mixtureDensity exKer η x ∂(Measure.count : Measure (Fin 2)) = 0 :=
  exKer_isDensityKernel.integral_mixtureScore_mul_mixtureDensity_eq_zero η Integrable.of_finite
    (Eventually.of_forall fun z => by
      rw [integral_fintype Integrable.of_finite]
      fin_cases z <;> simp [exKer, Fin.sum_univ_two] <;> norm_num)

/-- The normal location kernel with variance `2` (the model at `θ = √2`). -/
private noncomputable def exP (x z : ℝ) : ℝ := gaussianPDFReal z 2 x

/-- The normal location kernel with variance `1` (the truth, `θ₀ = 1`). -/
private noncomputable def exP₀ (x z : ℝ) : ℝ := gaussianPDFReal z 1 x

/-- The direction `h(z) = min(1, max(0, z))`. -/
private noncomputable def exH (z : ℝ) : ℝ := min 1 (max 0 z)

private theorem exP_isDensityKernel : IsDensityKernel (volume : Measure ℝ) exP :=
  isDensityKernel_gaussianPDFReal (by norm_num)

private theorem exP₀_isDensityKernel : IsDensityKernel (volume : Measure ℝ) exP₀ :=
  isDensityKernel_gaussianPDFReal one_ne_zero

private theorem measurable_exH : Measurable exH := by unfold exH; fun_prop

private theorem abs_exH_le (z : ℝ) : |exH z| ≤ 1 := by
  unfold exH
  rw [abs_le]; constructor <;> linarith [le_min zero_le_one (le_max_left 0 z),
    min_le_left 1 (max 0 z)]

/-- **Non-vacuity of `IsDensityKernel.integral_prod_mixtureScore_sub_eq_theta_eta`** with both
coordinates moving: normal location kernels with variances `2` (model) and `1` (truth), mixing
laws `η = δ₁` and `η₀ = δ₀`, `h(z) = min(1, max(0, z))`, `t = √2 − 1` and `d₀ = p₀(· | η₀)`. -/
example :
    ∫ q, mixtureDensity exP₀ (Measure.dirac 0) q.1 *
        (mixtureScoreOperator exP (Measure.dirac 1) exH q.1 + exH q.2)
          ∂((volume : Measure ℝ).prod (Measure.dirac 0)) -
      ∫ q, mixtureDensity exP (Measure.dirac 1) q.1 *
        (mixtureScoreOperator exP (Measure.dirac 1) exH q.1 + exH q.2)
          ∂((volume : Measure ℝ).prod (Measure.dirac 1)) =
      -((√2 - 1) * ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x *
          mixtureDensity exP₀ (Measure.dirac 0) x ∂volume) -
        ((∫ z, exH z ∂(Measure.dirac 1) - ∫ z, exH z ∂(Measure.dirac 0)) +
          (∫ z, ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x * exP₀ x z
              ∂volume ∂(Measure.dirac 1) -
            ∫ z, ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x * exP₀ x z
              ∂volume ∂(Measure.dirac 0))) -
        ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x *
          (mixtureDensity exP (Measure.dirac 1) x - mixtureDensity exP₀ (Measure.dirac 1) x -
            (√2 - 1) * mixtureDensity exP₀ (Measure.dirac 0) x) ∂volume -
        ∫ x, (mixtureScoreOperator exP (Measure.dirac 1) exH x -
            mixtureScoreOperator exP₀ (Measure.dirac 0) exH x) *
          (mixtureDensity exP (Measure.dirac 1) x - mixtureDensity exP₀ (Measure.dirac 0) x)
            ∂volume :=
  exP_isDensityKernel.integral_prod_mixtureScore_sub_eq_theta_eta exP₀_isDensityKernel
    (Measure.dirac 1) (Measure.dirac 0) measurable_exH abs_exH_le (√2 - 1)
    (exP₀_isDensityKernel.integrable_mixtureDensity (η := Measure.dirac 0))

/-- **Non-vacuity of `IsDensityKernel.integral_mul_mixtureDensity_eq_theta_eta`** with both
coordinates moving and a non-constant mean-zero `g`: the kernels and laws of the previous
example, `g = B_{θ,η}h − ∫ h dη` (mean zero under `p(· | η)`), `ℓ₀ = B₀h` and `d₀ = p₀(· | η₀)`.
-/
example :
    ∫ x, (mixtureScoreOperator exP (Measure.dirac 1) exH x - ∫ z, exH z ∂(Measure.dirac 1)) *
        mixtureDensity exP₀ (Measure.dirac 0) x =
      -((√2 - 1) * ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x *
          mixtureDensity exP₀ (Measure.dirac 0) x ∂volume) -
        (∫ z, ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x * exP₀ x z
            ∂volume ∂(Measure.dirac 1) -
          ∫ z, ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x * exP₀ x z
            ∂volume ∂(Measure.dirac 0)) -
        ∫ x, mixtureScoreOperator exP₀ (Measure.dirac 0) exH x *
          (mixtureDensity exP (Measure.dirac 1) x - mixtureDensity exP₀ (Measure.dirac 1) x -
            (√2 - 1) * mixtureDensity exP₀ (Measure.dirac 0) x) ∂volume -
        ∫ x, ((mixtureScoreOperator exP (Measure.dirac 1) exH x -
            ∫ z, exH z ∂(Measure.dirac 1)) - mixtureScoreOperator exP₀ (Measure.dirac 0) exH x) *
          (mixtureDensity exP (Measure.dirac 1) x - mixtureDensity exP₀ (Measure.dirac 0) x)
            ∂volume := by
  have hp := exP_isDensityKernel
  have hp₀ := exP₀_isDensityKernel
  have hB := hp.measurable_mixtureScoreOperator (η := Measure.dirac 1) measurable_exH
  have hBb := hp.abs_mixtureScoreOperator_le (η := Measure.dirac 1) abs_exH_le
  have hB₀ := hp₀.measurable_mixtureScoreOperator (η := Measure.dirac 0) measurable_exH
  have hB₀b := hp₀.abs_mixtureScoreOperator_le (η := Measure.dirac 0) abs_exH_le
  have hgm : Measurable fun x =>
      mixtureScoreOperator exP (Measure.dirac 1) exH x - ∫ z, exH z ∂(Measure.dirac 1) :=
    hB.sub measurable_const
  have hgb : ∀ x, |mixtureScoreOperator exP (Measure.dirac 1) exH x -
      ∫ z, exH z ∂(Measure.dirac 1)| ≤ 2 := fun x => by
    have := abs_exH_le 1
    rw [integral_dirac]
    calc _ ≤ |mixtureScoreOperator exP (Measure.dirac 1) exH x| + |exH 1| := abs_sub _ _
      _ ≤ 2 := by linarith [hBb x]
  exact hp₀.integral_mul_mixtureDensity_eq_theta_eta (Measure.dirac 1) (Measure.dirac 0)
    (√2 - 1) hB₀
    (integrable_bdd_mul_mixtureDensity hp (Measure.dirac 1) hgm hgb)
    (integrable_bdd_mul_mixtureDensity hp₀ (Measure.dirac 0) hgm hgb)
    (integrable_bdd_mul_mixtureDensity hp (Measure.dirac 1) hB₀ hB₀b)
    (integrable_bdd_mul_mixtureDensity hp₀ (Measure.dirac 1) hB₀ hB₀b)
    (integrable_bdd_mul_mixtureDensity hp₀ (Measure.dirac 0) hB₀ hB₀b)
    (integrable_bdd_mul_mixtureDensity hp₀ (Measure.dirac 0) hB₀ hB₀b)
    (hp.integral_mixtureScoreOperator_sub_mul_eq_zero (Measure.dirac 1) measurable_exH
      abs_exH_le)

end Examples

end ZEstimator

end EmpiricalProcess
