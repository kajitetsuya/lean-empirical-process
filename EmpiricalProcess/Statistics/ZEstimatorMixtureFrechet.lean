/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureTheta
import EmpiricalProcess.Statistics.ZEstimators

/-!
# The mixture model: Fréchet differentiability of `Ψ` at `(θ₀, η₀)`

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427. Theorem 3.3.1 (p. 418) needs
`Ψ = (Ψ₁, Ψ₂)` to be Fréchet differentiable at `(θ₀, η₀)` as a map into `ℝ × ℓ^∞(H)`; the book
derives the derivative "informally" (p. 425) and omits "the somewhat tedious verification in our
concrete example" (p. 426). This file proves the differentiability, with remainder
`o(dev(θ, η))` uniformly in `h ∈ H`, for an **arbitrary family of density kernels**, under
explicit `χ²`- and `L₂`-conditions on the model, from the exact identities of
`EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`.

## Setting

The parameters are indexed by a type `ι` with a parameter set `S ∋ i₀` (the truth). Each `i`
carries a real coordinate `θ i`, a density kernel `ker i` (the book's `p_θ(x | z)`), a mixing
probability `mix i` (the book's `η`) and a `θ`-score `score i` (the book's `ℓ̇_{θ,η}`). Write
`q i = p(· | mix i)` for the mixture density at `i`, `q₀ = q i₀`,
`q₁ i = ker i₀(· | mix i)` (the true kernel mixed by `mix i`), `t = θ i − θ i₀`, `ℓ₀ = score i₀`,
`B_i = mixtureScoreOperator (ker i) (mix i)`, `B₀ = B_{i₀}` and
`B*₀f(z) = ∫ f(x) ker i₀(x | z) dμ(x)`. The distance to the truth is an arbitrary function
`dev : ι → ℝ` (in the book `|θ − θ₀| + ‖η − η₀‖_H`). A function `d₀` plays the role of the
`θ`-derivative of the density at the truth (in the smooth case `d₀ = ℓ̇₀ q₀`, giving
`Ψ̇₁₁ = −I₀`).

## Main results

* `abs_integral_mul_le_of_sq_div`: the weighted Cauchy–Schwarz bound
  `|∫ f r dμ| ≤ ‖f‖_{q₀μ, 2} (∫ r²/q₀ dμ)^{1/2}` used for every remainder.
* `mixtureModel_frechet`: **Fréchet differentiability of `Ψ`** in the deviation form: for every
  `ε > 0` there is `δ > 0` with
  `|Ψ₁(i) − Ψ̇₀,₁(i)| ≤ ε dev i` and `sup_{h ∈ H} |Ψ₂(i)h − Ψ̇₀,₂(i)h| ≤ ε dev i` for `i ∈ S`
  with `dev i < δ`, where `Ψ̇₀,₁(i) = −t ∫ ℓ₀ d₀ − ∫ B*₀ℓ₀ d(mix i − mix i₀)` and
  `Ψ̇₀,₂(i)h = −t ∫ B₀h d₀ − ∫ (I + B*₀B₀)h d(mix i − mix i₀)` (the book's `Ψ̇₀`, p. 425).
  The hypotheses are: `q₀ > 0`; the `θ`-scores have mean zero and the integrability needed for
  the identities; `I₀ = ∫ ℓ₀² q₀ < ∞`; **`χ²`-Lipschitz** `∫ (q i − q₀)²/q₀ ≤ (K dev i)²` near
  the truth; **`χ²`-differentiability** `∫ (q i − q₁ i − t d₀)²/q₀ = o(dev i²)`; and the
  **`L₂(P₀)`-continuity** of `ℓ̇_{θ,η}` and of `B_{θ,η}h` uniformly in `h ∈ H`, which is the
  second part of (3.3.11) (`gaussianMixture_l2Continuity` for the normal model). For the normal
  location mixture every hypothesis is verified in `frechetDirDiff_gaussianMixture`
  (`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`).
* `mixtureDerivCLM`: **`Ψ̇₀` as a bounded linear map** `ℝ × ℓ^∞(T) → ℝ × ℓ^∞(T)`,
  `(s, e) ↦ (a s + c₁ e(k₁), h ↦ s m(h) + e(h) + c(h) e(k(h)))`, with `‖Ψ̇₀‖` bounded by an
  explicit constant (`norm_mixtureDerivCLM_le`). For the mixture model, `e = ι(η) − ι(η₀)` with
  `ι(η)(h) = ∫ h dη`, `a = −∫ ℓ₀ d₀`, `m(h) = −∫ B₀h d₀`, and `c₁ e(k₁)`, `c(h) e(k(h))` represent
  `−∫ B*₀ℓ₀ d(η − η₀)` and `−∫ B*₀B₀h d(η − η₀)` once `B*₀ℓ₀` and `B*₀B₀h` are affine images of
  members of `H` on the support of the mixing laws.
* `frechetDirDiff_of_dev`: the passage from the deviation form to `FrechetDirDiff` of
  Theorem 3.3.1 on a normed space `E`, for any embedding of the parameters into `E` whose norm
  distance to the truth dominates a multiple of `dev`, and any map on `E` that agrees with `Ψ`
  on the embedded parameter set.

## Deviations and what is not formalized

* The book's `Ψ` is defined on the product of `Θ` and a set of probability measures, viewed as a
  subset of `ℝ × ℓ^∞(H)` through `η ↦ (h ↦ ∫ h dη)`. Here the parameter is abstract, and the
  passage to `ℝ × ℓ^∞(H)` is `frechetDirDiff_of_dev`. That a probability measure on `ℝ` is
  determined by its integrals of the functions of `lipUnitClass`, which defines `Ψ` on the
  embedded set, is `eq_of_forall_integral_lipUnitClass_eq`
  (`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`).
* For the normal location mixture all hypotheses of `frechetDirDiff_mixtureModel` (the
  `χ²`-bounds `hχ`, `hdiff`, the `L₂`-continuity `hL2ℓ`, `hL2B`, the representations `hrep₁`,
  `hrep₂`, `hcB` and the factorization `hfac`) are verified, and the differentiability of `Ψ`
  holds unconditionally: `frechetDirDiff_gaussianMixture` (same module).
* The continuous invertibility of `Ψ̇₀` for the normal location mixture, on differences of
  embedded parameters, is `exists_invertibility_bound_gaussianMixture`
  (`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`); the compactness,
  injectivity and Schur-complement steps for a general kernel are in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`.
* The final asymptotic normality for the normal location mixture is in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`.
* Not formalized: consistency of `(θ̂ₙ, η̂ₙ)`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter

section CauchySchwarz

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}

/-- `f g w` is integrable when `f² w` and `g² w` are, for `w ≥ 0`. -/
private theorem integrable_mul_mul_of_sq {f g w : 𝒳 → ℝ}
    (hm : AEStronglyMeasurable (fun x => f x * g x * w x) μ) (hw : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => f x ^ 2 * w x) μ) (hg : Integrable (fun x => g x ^ 2 * w x) μ) :
    Integrable (fun x => f x * g x * w x) μ :=
  ((hf.add hg).div_const 2).mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw x)]
    simp only [Pi.add_apply]
    have e : (f x ^ 2 * w x + g x ^ 2 * w x) / 2 - |f x| * |g x| * w x =
        w x * (|f x| - |g x|) ^ 2 / 2 := by
      rw [← sq_abs (f x), ← sq_abs (g x)]; ring
    have : 0 ≤ w x * (|f x| - |g x|) ^ 2 / 2 := by have := hw x; positivity
    linarith)

/-- **Weighted Cauchy–Schwarz**: for `w ≥ 0`, if `∫ f² w ≤ A²` and `∫ g² w ≤ B²` (with `A, B ≥ 0`
and the three functions integrable), then `|∫ f g w| ≤ AB`. Proof: the quadratic
`s ↦ ∫ (sf − g)² w` is nonnegative, so its discriminant is nonpositive. -/
theorem abs_integral_mul_mul_le {f g w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => f x ^ 2 * w x) μ) (hg : Integrable (fun x => g x ^ 2 * w x) μ)
    (hfg : Integrable (fun x => f x * g x * w x) μ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∫ x, f x ^ 2 * w x ∂μ ≤ A ^ 2) (hgB : ∫ x, g x ^ 2 * w x ∂μ ≤ B ^ 2) :
    |∫ x, f x * g x * w x ∂μ| ≤ A * B := by
  set a := ∫ x, f x ^ 2 * w x ∂μ with ha
  set b := ∫ x, f x * g x * w x ∂μ with hb
  set c := ∫ x, g x ^ 2 * w x ∂μ with hc
  have key : ∀ s : ℝ, 0 ≤ a * (s * s) + (-2 * b) * s + c := by
    intro s
    have h0 : 0 ≤ ∫ x, (s * f x - g x) ^ 2 * w x ∂μ :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x)
    have e : (fun x => (s * f x - g x) ^ 2 * w x) =
        fun x => (s * s) * (f x ^ 2 * w x) + (-2 * s) * (f x * g x * w x) + g x ^ 2 * w x := by
      funext x; ring
    have i1 : Integrable (fun x => (s * s) * (f x ^ 2 * w x)) μ := hf.const_mul _
    have i2 : Integrable (fun x => (-2 * s) * (f x * g x * w x)) μ := hfg.const_mul _
    have i12 : Integrable (fun x => (s * s) * (f x ^ 2 * w x) + (-2 * s) * (f x * g x * w x)) μ :=
      i1.add i2
    rw [e, integral_add i12 hg, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have hc0 : 0 ≤ c := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x)
  have hb2 : b ^ 2 ≤ (A * B) ^ 2 := by
    have h1 : b ^ 2 ≤ a * c := by nlinarith
    calc b ^ 2 ≤ a * c := h1
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hfA hgB hc0 (sq_nonneg _)
      _ = (A * B) ^ 2 := by ring
  have := Real.sqrt_le_sqrt hb2
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hA hB)] at this

/-- **The remainder bound in `χ²` form**: for a positive measurable weight `q₀`, if
`∫ f² q₀ ≤ A²` and `∫ r²/q₀ ≤ B²`, then `|∫ f r| ≤ AB`. With `r = q − q₀` this bounds
`∫ f d(Q − Q₀)` by `‖f‖_{Q₀,2}` times the `χ²`-distance. -/
theorem abs_integral_mul_le_of_sq_div {f r q₀ : 𝒳 → ℝ} (hq₀ : ∀ x, 0 < q₀ x)
    (hfm : Measurable f) (hrm : Measurable r) (hq₀m : Measurable q₀)
    (hf : Integrable (fun x => f x ^ 2 * q₀ x) μ) (hr : Integrable (fun x => r x ^ 2 / q₀ x) μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hfA : ∫ x, f x ^ 2 * q₀ x ∂μ ≤ A ^ 2)
    (hrB : ∫ x, r x ^ 2 / q₀ x ∂μ ≤ B ^ 2) :
    |∫ x, f x * r x ∂μ| ≤ A * B := by
  have e1 : (fun x => (r x / q₀ x) ^ 2 * q₀ x) = fun x => r x ^ 2 / q₀ x := by
    funext x; have := (hq₀ x).ne'; field_simp
  have e2 : (fun x => f x * (r x / q₀ x) * q₀ x) = fun x => f x * r x := by
    funext x; have := (hq₀ x).ne'; field_simp
  have hg : Integrable (fun x => (r x / q₀ x) ^ 2 * q₀ x) μ := by rw [e1]; exact hr
  have hfg : Integrable (fun x => f x * (r x / q₀ x) * q₀ x) μ :=
    integrable_mul_mul_of_sq ((hfm.mul (hrm.div hq₀m)).mul hq₀m).aestronglyMeasurable
      (fun x => (hq₀ x).le) hf hg
  have := abs_integral_mul_mul_le (fun x => (hq₀ x).le) hf hg hfg hA hB hfA
    (by rw [e1]; exact hrB)
  rwa [e2] at this

end CauchySchwarz

section Frechet

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ]

/-- **Fréchet differentiability of `Ψ` for the mixture model** (Example 3.3.10, pp. 425–426;
Theorem 3.3.1, p. 418), in the deviation form, for an arbitrary family of density kernels.
Notation as in the module docstring: `q i = ker i(· | mix i)`, `q₀ = q i₀`,
`q₁ i = ker i₀(· | mix i)`, `t = θ i − θ i₀`, `ℓ₀ = score i₀`, `B_i`, `B₀ = B_{i₀}`,
`Ψ₁(i) = ∫ ℓ̇_i q₀ dμ` and `Ψ₂(i)h = P₀A_ih − P_iA_ih` (product form,
`A_ih(x, y) = B_ih(x) + h(y)`).

Hypotheses: `q₀ > 0`; each `ℓ̇_i` has mean zero under `q i` (`hmean`) and the integrability of
`hint`; `ℓ₀² q₀`, `ℓ₀ q₀`, `ℓ₀ d₀` and `d₀` integrable; `H` consists of measurable functions
with `|h| ≤ 1`; the `χ²`-Lipschitz bound `hχ`, the `χ²`-differentiability `hdiff`, and the
`L₂(q₀μ)`-continuity `hL2ℓ`, `hL2B` (uniform in `h ∈ H`).

Conclusion: for every `ε > 0` there is `δ > 0` such that for all `i ∈ S` with `dev i < δ`,
`|Ψ₁(i) − (−t ∫ ℓ₀ d₀ − ∫ B*₀ℓ₀ d(mix i − mix i₀))| ≤ ε dev i` and, for all `h ∈ H`,
`|Ψ₂(i)h − (−t ∫ B₀h d₀ − (∫ h d(mix i − mix i₀) + ∫ B*₀B₀h d(mix i − mix i₀)))| ≤ ε dev i`.
Since `Ψ(i₀) = 0` when `i₀ ∈ S` (`hmean` at `i₀`), this is
`Ψ(i) − Ψ(i₀) − Ψ̇₀(i − i₀) = o(dev i)` in `ℝ × ℓ^∞(H)`, with the book's `Ψ̇₀` when `d₀ = ℓ̇₀q₀`. -/
theorem mixtureModel_frechet {ι : Type*} (S : Set ι) (i₀ : ι) (dev θ : ι → ℝ)
    (ker : ι → 𝒳 → 𝒵 → ℝ) (mix : ι → Measure 𝒵) [∀ i, IsProbabilityMeasure (mix i)]
    (score : ι → 𝒳 → ℝ) (d₀ : 𝒳 → ℝ) (𝓗 : Set (𝒵 → ℝ))
    (hker : ∀ i, IsDensityKernel μ (ker i))
    (hq₀ : ∀ x, 0 < mixtureDensity (ker i₀) (mix i₀) x)
    (hdev : ∀ i ∈ S, 0 ≤ dev i)
    (h𝓗 : ∀ h ∈ 𝓗, Measurable h ∧ ∀ z, |h z| ≤ 1)
    (hsm : ∀ i ∈ S, Measurable (score i)) (hℓ₀m : Measurable (score i₀))
    (hd₀m : Measurable d₀) (hd₀ : Integrable d₀ μ)
    (hI : Integrable (fun x => score i₀ x ^ 2 * mixtureDensity (ker i₀) (mix i₀) x) μ)
    (hℓ0 : Integrable (fun x => score i₀ x * mixtureDensity (ker i₀) (mix i₀) x) μ)
    (hℓd : Integrable (fun x => score i₀ x * d₀ x) μ)
    (hint : ∀ i ∈ S, Integrable (fun x => score i x * mixtureDensity (ker i) (mix i) x) μ ∧
      Integrable (fun x => score i x * mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      Integrable (fun x => score i₀ x * mixtureDensity (ker i) (mix i) x) μ ∧
      Integrable (fun x => score i₀ x * mixtureDensity (ker i₀) (mix i) x) μ)
    (hmean : ∀ i ∈ S, ∫ x, score i x * mixtureDensity (ker i) (mix i) x ∂μ = 0)
    (hχ : ∃ K, 0 ≤ K ∧ ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (mixtureDensity (ker i) (mix i) x -
        mixtureDensity (ker i₀) (mix i₀) x) ^ 2 / mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (mixtureDensity (ker i) (mix i) x - mixtureDensity (ker i₀) (mix i₀) x) ^ 2 /
        mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ (K * dev i) ^ 2)
    (hdiff : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (mixtureDensity (ker i) (mix i) x -
        mixtureDensity (ker i₀) (mix i) x - (θ i - θ i₀) * d₀ x) ^ 2 /
          mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (mixtureDensity (ker i) (mix i) x - mixtureDensity (ker i₀) (mix i) x -
        (θ i - θ i₀) * d₀ x) ^ 2 / mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ (ε * dev i) ^ 2)
    (hL2ℓ : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (score i x - score i₀ x) ^ 2 *
        mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (score i x - score i₀ x) ^ 2 * mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ ε ^ 2)
    (hL2B : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ → ∀ h ∈ 𝓗,
      ∫ x, (mixtureScoreOperator (ker i) (mix i) h x -
        mixtureScoreOperator (ker i₀) (mix i₀) h x) ^ 2 *
          mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ ε ^ 2) :
    ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      |∫ x, score i x * mixtureDensity (ker i₀) (mix i₀) x ∂μ -
          (-((θ i - θ i₀) * ∫ x, score i₀ x * d₀ x ∂μ) -
            (∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i -
              ∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i₀))| ≤ ε * dev i ∧
      ∀ h ∈ 𝓗,
        |(∫ q, mixtureDensity (ker i₀) (mix i₀) q.1 *
              (mixtureScoreOperator (ker i) (mix i) h q.1 + h q.2) ∂(μ.prod (mix i₀)) -
            ∫ q, mixtureDensity (ker i) (mix i) q.1 *
              (mixtureScoreOperator (ker i) (mix i) h q.1 + h q.2) ∂(μ.prod (mix i))) -
          (-((θ i - θ i₀) * ∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * d₀ x ∂μ) -
            ((∫ z, h z ∂mix i - ∫ z, h z ∂mix i₀) +
              (∫ z, ∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * ker i₀ x z ∂μ ∂mix i -
                ∫ z, ∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * ker i₀ x z ∂μ
                  ∂mix i₀)))| ≤ ε * dev i := by
  intro ε hε
  obtain ⟨K, hK, δχ, hδχ, hχ'⟩ := hχ
  set q₀ := mixtureDensity (ker i₀) (mix i₀) with hq₀def
  have hq₀m : Measurable q₀ := (hker i₀).measurable_mixtureDensity
  set A := √(∫ x, score i₀ x ^ 2 * q₀ x ∂μ) with hAdef
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : ∫ x, score i₀ x ^ 2 * q₀ x ∂μ ≤ A ^ 2 := by
    rw [hAdef, Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq₀ x).le)]
  set ε₁ := ε / (2 * (A + 1)) with hε₁
  set ε₂ := ε / (2 * (K + 1)) with hε₂
  have hε₁p : 0 < ε₁ := by positivity
  have hε₂p : 0 < ε₂ := by positivity
  obtain ⟨δd, hδd, hd'⟩ := hdiff ε₁ hε₁p
  obtain ⟨δℓ, hδℓ, hℓ'⟩ := hL2ℓ ε₂ hε₂p
  obtain ⟨δB, hδB, hB'⟩ := hL2B ε₂ hε₂p
  refine ⟨min (min δχ δd) (min δℓ δB), by positivity, fun i hi hdi => ?_⟩
  have hdχ : dev i < δχ := lt_of_lt_of_le hdi ((min_le_left _ _).trans (min_le_left _ _))
  have hdd : dev i < δd := lt_of_lt_of_le hdi ((min_le_left _ _).trans (min_le_right _ _))
  have hdℓ : dev i < δℓ := lt_of_lt_of_le hdi ((min_le_right _ _).trans (min_le_left _ _))
  have hdB : dev i < δB := lt_of_lt_of_le hdi ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 := hdev i hi
  obtain ⟨hχi, hχb⟩ := hχ' i hi hdχ
  obtain ⟨hdi', hdb⟩ := hd' i hi hdd
  obtain ⟨hℓi, hℓb⟩ := hℓ' i hi hdℓ
  obtain ⟨hgq, hg0, hℓq, hℓ1⟩ := hint i hi
  set q := mixtureDensity (ker i) (mix i) with hqdef
  set q₁ := mixtureDensity (ker i₀) (mix i) with hq₁def
  have hqm : Measurable q := (hker i).measurable_mixtureDensity
  have hq₁m : Measurable q₁ := (hker i₀).measurable_mixtureDensity
  set t := θ i - θ i₀ with htdef
  have hrm : Measurable fun x => q x - q₁ x - t * d₀ x :=
    (hqm.sub hq₁m).sub (hd₀m.const_mul t)
  have hr0m : Measurable fun x => q x - q₀ x := hqm.sub hq₀m
  have hKε : K * ε₂ ≤ ε / 2 := by
    rw [hε₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hAε : A * ε₁ ≤ ε / 2 := by
    rw [hε₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε₁' : ε₁ ≤ ε / 2 := by
    rw [hε₁, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨?_, fun h hh => ?_⟩
  · -- the first row
    have hid := (hker i₀).integral_mul_mixtureDensity_eq_theta_eta (mix i) (mix i₀) t hℓ₀m
      hgq hg0 hℓq hℓ1 hℓ0 hℓd (hmean i hi)
    have hR1 := abs_integral_mul_le_of_sq_div hq₀ hℓ₀m hrm hq₀m hI hdi' hA
      (mul_nonneg hε₁p.le hd0) hA2 hdb
    have hR2 := abs_integral_mul_le_of_sq_div hq₀ ((hsm i hi).sub hℓ₀m) hr0m hq₀m hℓi hχi
      hε₂p.le (mul_nonneg hK hd0) hℓb hχb
    rw [hid]
    set R1 := ∫ x, score i₀ x * (q x - q₁ x - t * d₀ x) ∂μ
    set R2 := ∫ x, (score i x - score i₀ x) * (q x - q₀ x) ∂μ
    have e : -(t * ∫ x, score i₀ x * d₀ x ∂μ) -
        (∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i -
          ∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i₀) - R1 - R2 -
        (-(t * ∫ x, score i₀ x * d₀ x ∂μ) -
          (∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i -
            ∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i₀)) = -(R1 + R2) := by ring
    rw [e, abs_neg]
    calc |R1 + R2| ≤ |R1| + |R2| := abs_add_le _ _
      _ ≤ A * (ε₁ * dev i) + ε₂ * (K * dev i) := add_le_add hR1 hR2
      _ = (A * ε₁) * dev i + (K * ε₂) * dev i := by ring
      _ ≤ ε / 2 * dev i + ε / 2 * dev i :=
          add_le_add (mul_le_mul_of_nonneg_right hAε hd0) (mul_le_mul_of_nonneg_right hKε hd0)
      _ = ε * dev i := by ring
  · -- the second row
    obtain ⟨hhm, hh1⟩ := h𝓗 h hh
    have hid := (hker i).integral_prod_mixtureScore_sub_eq_theta_eta (hker i₀) (mix i) (mix i₀)
      hhm hh1 t hd₀
    set B := mixtureScoreOperator (ker i) (mix i) h with hBdef
    set B₀ := mixtureScoreOperator (ker i₀) (mix i₀) h with hB₀def
    have hBm : Measurable B := (hker i).measurable_mixtureScoreOperator hhm
    have hB₀m : Measurable B₀ := (hker i₀).measurable_mixtureScoreOperator hhm
    have hBb : ∀ x, |B x| ≤ 1 := (hker i).abs_mixtureScoreOperator_le hh1
    have hB₀b : ∀ x, |B₀ x| ≤ 1 := (hker i₀).abs_mixtureScoreOperator_le hh1
    have hsqb : ∀ {f : 𝒳 → ℝ}, Measurable f → (∀ x, |f x| ≤ 2) →
        Integrable (fun x => f x ^ 2 * q₀ x) μ := fun {f} hf hfb =>
      ((hker i₀).integrable_mixtureDensity (η := mix i₀)).bdd_mul
        (hf.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2)
    have hB₀2 : ∫ x, B₀ x ^ 2 * q₀ x ∂μ ≤ 1 ^ 2 := by
      have h1 := (hker i₀).integral_sq_mixtureScoreOperator_mul_le (η := mix i₀) hhm hh1
      have h2 : ∫ z, h z ^ 2 ∂mix i₀ ≤ ∫ _z, (1 : ℝ) ∂mix i₀ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun z => ?_)
        have := hh1 z
        simp only
        nlinarith [abs_nonneg (h z), sq_abs (h z)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
      simpa using h1.trans h2
    have hR1 := abs_integral_mul_le_of_sq_div hq₀ hB₀m hrm hq₀m
      (hsqb hB₀m fun x => (hB₀b x).trans (by norm_num)) hdi' zero_le_one
      (mul_nonneg hε₁p.le hd0) hB₀2 hdb
    have hR2 := abs_integral_mul_le_of_sq_div hq₀ (hBm.sub hB₀m) hr0m hq₀m
      (hsqb (hBm.sub hB₀m) fun x => (abs_sub (B x) (B₀ x)).trans
        (by linarith only [hBb x, hB₀b x])) hχi
      hε₂p.le (mul_nonneg hK hd0) (hB' i hi hdB h hh) hχb
    rw [hid]
    set R1 := ∫ x, B₀ x * (q x - q₁ x - t * d₀ x) ∂μ
    set R2 := ∫ x, (B x - B₀ x) * (q x - q₀ x) ∂μ
    have e : ∀ a b : ℝ, a - b - R1 - R2 - (a - b) = -(R1 + R2) := fun a b => by ring
    rw [e, abs_neg]
    calc |R1 + R2| ≤ |R1| + |R2| := abs_add_le _ _
      _ ≤ 1 * (ε₁ * dev i) + ε₂ * (K * dev i) := add_le_add hR1 hR2
      _ = ε₁ * dev i + (K * ε₂) * dev i := by ring
      _ ≤ ε / 2 * dev i + ε / 2 * dev i :=
          add_le_add (mul_le_mul_of_nonneg_right hε₁' hd0) (mul_le_mul_of_nonneg_right hKε hd0)
      _ = ε * dev i := by ring

end Frechet

section DerivativeMap

variable {T : Type*}

/-- A bounded real function on `T`, as an element of `ℓ^∞(T)`. -/
noncomputable def lInfOfBound (f : T → ℝ) {C : ℝ} (hf : ∀ t, |f t| ≤ C) : LInf T :=
  ⟨f, memℓp_infty_iff.2 ⟨C, by rintro _ ⟨t, rfl⟩; simpa [Real.norm_eq_abs] using hf t⟩⟩

@[simp]
theorem lInfOfBound_apply (f : T → ℝ) {C : ℝ} (hf : ∀ t, |f t| ≤ C) (t : T) :
    lInfOfBound f hf t = f t := rfl

private theorem abs_derivRow_le (b : ℝ) (m c : T → ℝ) (k : T → T) {M C : ℝ}
    (hm : ∀ h, |m h| ≤ M) (hc : ∀ h, |c h| ≤ C) (s : ℝ) (e : LInf T) (h : T) :
    |s * m h + b * e h + c h * e (k h)| ≤ M * |s| + (|b| + C) * ‖e‖ := by
  have he := abs_apply_le_norm e h
  have hek := abs_apply_le_norm e (k h)
  calc |s * m h + b * e h + c h * e (k h)| ≤ |s * m h| + |b * e h| + |c h * e (k h)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |s| * |m h| + |b| * |e h| + |c h| * |e (k h)| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |s| * M + |b| * ‖e‖ + C * ‖e‖ := by
        gcongr
        all_goals first | exact hm h | exact hc h | exact (abs_nonneg _).trans (hc h)
    _ = M * |s| + (|b| + C) * ‖e‖ := by ring

/-- **`Ψ̇₀` as a bounded linear map** on `ℝ × ℓ^∞(T)` (Example 3.3.10, p. 425): the block map
`(s, e) ↦ (a s + c₁ e(k₁), h ↦ s m(h) + b e(h) + c(h) e(k(h)))`, for reals `a`, `b`, `c₁`, an
index `k₁`, bounded `m`, `c : T → ℝ` and any `k : T → T`. For the mixture model, evaluated at
`(θ − θ₀, ι(η) − ι(η₀))` with `ι(η)(h) = ∫ h dη`: `a = −I₀` gives `Ψ̇₁₁`;
`c₁ e(k₁) = −∫ B₀*ℓ̇₀ d(η − η₀)` gives `Ψ̇₁₂`; `s m(h) = −s P₀(A₀hℓ̇₀)` gives `Ψ̇₂₁`; and `b = −1`
with `c(h) e(k(h)) = −∫ B₀*B₀h d(η − η₀)` gives `Ψ̇₂₂(η − η₀)h = −∫ (I + B₀*B₀)h d(η − η₀)`,
once `B₀*ℓ̇₀` and each `B₀*B₀h` are affine images `−c₁ k₁ + const`, `−c(h) k(h) + const` of
members of `H` on the support of the mixing laws (see `frechetDirDiff_mixtureModel`). -/
noncomputable def mixtureDerivCLM (a b c₁ : ℝ) (k₁ : T) (m c : T → ℝ) (k : T → T) {M C : ℝ}
    (hm : ∀ h, |m h| ≤ M) (hc : ∀ h, |c h| ≤ C) : (ℝ × LInf T) →L[ℝ] (ℝ × LInf T) :=
  LinearMap.mkContinuous
    { toFun := fun x => (a * x.1 + c₁ * x.2 k₁,
        lInfOfBound (fun h => x.1 * m h + b * x.2 h + c h * x.2 (k h))
          (abs_derivRow_le b m c k hm hc x.1 x.2))
      map_add' := fun x y => by
        refine Prod.ext ?_ (lp.ext (funext fun h => ?_))
        · simp only [Prod.fst_add, Prod.snd_add, FunLike.coe_add, Pi.add_apply]; ring
        · simp only [Prod.fst_add, Prod.snd_add, lInfOfBound_apply, FunLike.coe_add, Pi.add_apply]
          ring
      map_smul' := fun r x => by
        refine Prod.ext ?_ (lp.ext (funext fun h => ?_))
        · simp only [Prod.smul_fst, Prod.smul_snd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
        · simp only [Prod.smul_fst, Prod.smul_snd, lInfOfBound_apply, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    (|a| + |c₁| + M + |b| + C) (fun x => by
      have h1 : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
      have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
      have hk := abs_apply_le_norm x.2 k₁
      have hn := norm_nonneg x
      have M0 : 0 ≤ M := (abs_nonneg _).trans (hm k₁)
      have C0 : 0 ≤ C := (abs_nonneg _).trans (hc k₁)
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |a * x.1 + c₁ * x.2 k₁| ≤ |a| * |x.1| + |c₁| * |x.2 k₁| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |a| * ‖x‖ + |c₁| * ‖x‖ := by
              gcongr
              exact hk.trans h2
          _ ≤ (|a| + |c₁| + M + |b| + C) * ‖x‖ := by
              nlinarith [abs_nonneg a, abs_nonneg c₁, abs_nonneg b]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine lp.norm_le_of_forall_le (by positivity) fun h => ?_
        rw [lInfOfBound_apply, Real.norm_eq_abs]
        calc _ ≤ M * |x.1| + (|b| + C) * ‖x.2‖ := abs_derivRow_le b m c k hm hc x.1 x.2 h
          _ ≤ M * ‖x‖ + (|b| + C) * ‖x‖ := by gcongr
          _ ≤ (|a| + |c₁| + M + |b| + C) * ‖x‖ := by
              nlinarith [abs_nonneg a, abs_nonneg c₁, abs_nonneg b])

theorem mixtureDerivCLM_apply_fst (a b c₁ : ℝ) (k₁ : T) (m c : T → ℝ) (k : T → T) {M C : ℝ}
    (hm : ∀ h, |m h| ≤ M) (hc : ∀ h, |c h| ≤ C) (x : ℝ × LInf T) :
    (mixtureDerivCLM a b c₁ k₁ m c k hm hc x).1 = a * x.1 + c₁ * x.2 k₁ := rfl

theorem mixtureDerivCLM_apply_snd (a b c₁ : ℝ) (k₁ : T) (m c : T → ℝ) (k : T → T) {M C : ℝ}
    (hm : ∀ h, |m h| ≤ M) (hc : ∀ h, |c h| ≤ C) (x : ℝ × LInf T) (h : T) :
    (mixtureDerivCLM a b c₁ k₁ m c k hm hc x).2 h = x.1 * m h + b * x.2 h + c h * x.2 (k h) :=
  rfl

/-- The operator norm of `mixtureDerivCLM` is at most `|a| + |c₁| + M + |b| + C`. -/
theorem norm_mixtureDerivCLM_le (a b c₁ : ℝ) (k₁ : T) (m c : T → ℝ) (k : T → T) {M C : ℝ}
    (hm : ∀ h, |m h| ≤ M) (hc : ∀ h, |c h| ≤ C) :
    ‖mixtureDerivCLM a b c₁ k₁ m c k hm hc‖ ≤ |a| + |c₁| + M + |b| + C := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm k₁)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc k₁)
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end DerivativeMap

section Transfer

/-- **From the deviation form to `FrechetDirDiff`** (Theorem 3.3.1, p. 418): let parameters
`i ∈ S` be embedded in a normed space `E` by `emb`, with `dev i ≤ c ‖emb i − emb i₀‖`, and let
`Ψ_E : E → F` agree with `Ψ` on the embedded parameter set. If
`‖Ψ(i) − Ψ(i₀) − L(emb i − emb i₀)‖ ≤ ε dev i` for `dev i` small (for every `ε > 0`), then
`Ψ_E` is Fréchet (directionally) differentiable at `emb i₀` within `emb '' S`, with derivative
`L`. -/
theorem frechetDirDiff_of_dev {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ S) (dev : ι → ℝ) (emb : ι → E) (Ψ : ι → F) (ΨE : E → F)
    (L : E → F) (hfac : ∀ i ∈ S, ΨE (emb i) = Ψ i) {c : ℝ} (hc : 0 < c)
    (hdev : ∀ i ∈ S, dev i ≤ c * ‖emb i - emb i₀‖)
    (hrem : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      ‖Ψ i - Ψ i₀ - L (emb i - emb i₀)‖ ≤ ε * dev i) :
    FrechetDirDiff ΨE (emb '' S) (emb i₀) L := by
  intro η hη
  obtain ⟨δ, hδ, hr⟩ := hrem (η / c) (div_pos hη hc)
  refine ⟨δ / c, div_pos hδ hc, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ hiδ
  have hd : dev i < δ := by
    have := hdev i hi
    rw [lt_div_iff₀ hc] at hiδ
    linarith
  rw [hfac i hi, hfac i₀ hi₀]
  calc ‖Ψ i - Ψ i₀ - L (emb i - emb i₀)‖ ≤ η / c * dev i := hr i hi hd
    _ ≤ η / c * (c * ‖emb i - emb i₀‖) :=
        mul_le_mul_of_nonneg_left (hdev i hi) (div_pos hη hc).le
    _ = η * ‖emb i - emb i₀‖ := by field_simp

/-- **The deviation form in `ℝ × ℓ^∞(T)`**: componentwise remainder bounds, with
`dev i ≤ c (|θ i − θ i₀| + ‖ν i − ν i₀‖)`, give `FrechetDirDiff` for any map on `ℝ × ℓ^∞(T)`
that agrees with `(Ψ₁, Ψ₂)` on the embedded parameter set `{(θ i, ν i) : i ∈ S}`. -/
theorem frechetDirDiff_prod_lInf_of_dev {ι T : Type*} {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ S)
    (dev θ : ι → ℝ) (ν : ι → LInf T) (Ψ₁ : ι → ℝ) (Ψ₂ : ι → LInf T)
    (ΨE L : ℝ × LInf T → ℝ × LInf T) (hfac : ∀ i ∈ S, ΨE (θ i, ν i) = (Ψ₁ i, Ψ₂ i)) {c : ℝ}
    (hc : 0 < c) (hdev : ∀ i ∈ S, dev i ≤ c * (|θ i - θ i₀| + ‖ν i - ν i₀‖))
    (hrem : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      |Ψ₁ i - Ψ₁ i₀ - (L (θ i - θ i₀, ν i - ν i₀)).1| ≤ ε * dev i ∧
      ∀ h, |Ψ₂ i h - Ψ₂ i₀ h - (L (θ i - θ i₀, ν i - ν i₀)).2 h| ≤ ε * dev i) :
    FrechetDirDiff ΨE ((fun i => (θ i, ν i)) '' S) (θ i₀, ν i₀) L := by
  refine frechetDirDiff_of_dev hi₀ dev (fun i => (θ i, ν i)) (fun i => (Ψ₁ i, Ψ₂ i)) ΨE L hfac
    (c := 2 * c) (by positivity) (fun i hi => ?_) (fun ε hε => ?_)
  · have h1 : |θ i - θ i₀| ≤ ‖(θ i, ν i) - (θ i₀, ν i₀)‖ := by
      simp [Real.norm_eq_abs]
    have h2 : ‖ν i - ν i₀‖ ≤ ‖(θ i, ν i) - (θ i₀, ν i₀)‖ := by
      simp
    calc dev i ≤ c * (|θ i - θ i₀| + ‖ν i - ν i₀‖) := hdev i hi
      _ ≤ c * (‖(θ i, ν i) - (θ i₀, ν i₀)‖ + ‖(θ i, ν i) - (θ i₀, ν i₀)‖) := by gcongr
      _ = 2 * c * ‖(θ i, ν i) - (θ i₀, ν i₀)‖ := by ring
  · obtain ⟨δ, hδ, hr⟩ := hrem ε hε
    refine ⟨δ, hδ, fun i hi hd => ?_⟩
    obtain ⟨r1, r2⟩ := hr i hi hd
    have hdi : 0 ≤ ε * dev i := (abs_nonneg _).trans r1
    have e : (fun i => (θ i, ν i)) i - (fun i => (θ i, ν i)) i₀ = (θ i - θ i₀, ν i - ν i₀) := rfl
    show ‖(Ψ₁ i, Ψ₂ i) - (Ψ₁ i₀, Ψ₂ i₀) - L ((fun i => (θ i, ν i)) i -
      (fun i => (θ i, ν i)) i₀)‖ ≤ ε * dev i
    rw [e]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · simpa [Real.norm_eq_abs] using r1
    · refine lp.norm_le_of_forall_le hdi fun h => ?_
      simpa [Real.norm_eq_abs, FunLike.coe_sub] using r2 h

end Transfer

section Assembly

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ]

/-- `|∫ f p(· | η) dμ| ≤ 1` for `|f| ≤ 1`. -/
private theorem abs_integral_mul_mixtureDensity_le {p : 𝒳 → 𝒵 → ℝ} (hp : IsDensityKernel μ p)
    (η : Measure 𝒵) [IsProbabilityMeasure η] {f : 𝒳 → ℝ} (hf1 : ∀ x, |f x| ≤ 1) :
    |∫ x, f x * mixtureDensity p η x ∂μ| ≤ 1 := by
  calc |∫ x, f x * mixtureDensity p η x ∂μ| ≤ ∫ x, |f x * mixtureDensity p η x| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, mixtureDensity p η x ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hp.integrable_mixtureDensity (η := η)) (ae_of_all _ fun x => by
            simp only
            rw [abs_mul, abs_of_nonneg (hp.mixtureDensity_nonneg x)]
            exact mul_le_of_le_one_left (hp.mixtureDensity_nonneg x) (hf1 x))
    _ = 1 := hp.integral_mixtureDensity

/-- `|∫ h dη| ≤ 1` for a probability `η` and `|h| ≤ 1`. -/
private theorem abs_integral_le_one {η : Measure 𝒵} [IsProbabilityMeasure η] {h : 𝒵 → ℝ}
    (hh1 : ∀ z, |h z| ≤ 1) : |∫ z, h z ∂η| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := η) (f := h) (C := 1)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hh1 z)
  simpa [Real.norm_eq_abs] using this

/-- **`Ψ₂` is bounded on `H`**: `|Ψ₂(θ, η)h| = |P₀A_{θ,η}h − P_{θ,η}A_{θ,η}h| ≤ 4` for measurable
`h` with `|h| ≤ 1`, so `h ↦ Ψ₂(θ, η)h` is an element of `ℓ^∞(H)` (p. 423: "The map
`h ↦ Ψ_{n2}(θ, η)h` is indeed uniformly bounded on `H`"). -/
theorem abs_integral_prod_mixtureScore_sub_le {p p₀ : 𝒳 → 𝒵 → ℝ} (hp : IsDensityKernel μ p)
    (hp₀ : IsDensityKernel μ p₀) (η η₀ : Measure 𝒵) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] {h : 𝒵 → ℝ} (hh : Measurable h) (hh1 : ∀ z, |h z| ≤ 1) :
    |∫ q, mixtureDensity p₀ η₀ q.1 * (mixtureScoreOperator p η h q.1 + h q.2) ∂(μ.prod η₀) -
        ∫ q, mixtureDensity p η q.1 * (mixtureScoreOperator p η h q.1 + h q.2)
          ∂(μ.prod η)| ≤ 4 := by
  have hBm := hp.measurable_mixtureScoreOperator (η := η) hh
  have hB := hp.abs_mixtureScoreOperator_le (η := η) hh1
  rw [integral_prod_mixtureDensity_mul_add_eq hp₀ η₀ η₀ hBm hB hh hh1,
    integral_prod_mixtureDensity_mul_add_eq hp η η hBm hB hh hh1]
  have h1 := abs_integral_mul_mixtureDensity_le hp₀ η₀ hB
  have h2 := abs_integral_mul_mixtureDensity_le hp η hB
  have h3 := abs_integral_le_one (η := η₀) hh1
  have h4 := abs_integral_le_one (η := η) hh1
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

omit [SigmaFinite μ] in
/-- `|∫ B h d₀ dμ| ≤ ∫ |d₀| dμ` for `|h| ≤ 1`: the coefficient `m(h) = −∫ B₀h d₀` of `Ψ̇₂₁` is
bounded on `H`. -/
theorem abs_integral_mixtureScoreOperator_mul_le {p : 𝒳 → 𝒵 → ℝ} (hp : IsDensityKernel μ p)
    (η : Measure 𝒵) [IsProbabilityMeasure η] {h : 𝒵 → ℝ} (hh1 : ∀ z, |h z| ≤ 1) {d₀ : 𝒳 → ℝ}
    (hd : Integrable d₀ μ) :
    |∫ x, mixtureScoreOperator p η h x * d₀ x ∂μ| ≤ ∫ x, |d₀ x| ∂μ := by
  have hB := hp.abs_mixtureScoreOperator_le (η := η) hh1
  calc |∫ x, mixtureScoreOperator p η h x * d₀ x ∂μ| ≤
        ∫ x, |mixtureScoreOperator p η h x * d₀ x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |d₀ x| ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hd.abs
          (ae_of_all _ fun x => by
            simp only
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hB x))

/-- **The embedding of mixing laws into `ℓ^∞(H)`** (Example 3.3.10, p. 423: "We identify each
probability measure `η` with an element of `ℓ^∞(H)` through `ηh = ∫ h dη`"), with `H` formalized
as `lipUnitClass`. -/
noncomputable def lipUnitEmb (η : Measure ℝ) [IsProbabilityMeasure η] : LInf lipUnitClass :=
  lInfOfBound (fun h : lipUnitClass => ∫ z, (h : ℝ → ℝ) z ∂η) (C := 1)
    (fun h => abs_integral_le_one (abs_le_one_of_mem_lipUnitClass h.2))

theorem lipUnitEmb_apply (η : Measure ℝ) [IsProbabilityMeasure η] (h : lipUnitClass) :
    lipUnitEmb η h = ∫ z, (h : ℝ → ℝ) z ∂η := rfl

/-- The `ℓ^∞(H)` distance of the embedded mixing laws is `lipUnitDist`. -/
theorem norm_lipUnitEmb_sub (η η₀ : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure η₀] : ‖lipUnitEmb η - lipUnitEmb η₀‖ = lipUnitDist η η₀ := by
  rw [lp.norm_eq_ciSup, lipUnitDist]
  congr 1

/-- **Fréchet differentiability of the mixture model's `Ψ` in `ℝ × ℓ^∞(H)`, in the sense of
Theorem 3.3.1** (p. 418; Example 3.3.10, pp. 423–426), for an arbitrary family of density
kernels. Under the hypotheses of `mixtureModel_frechet`, let `ν i ∈ ℓ^∞(H)` be the embedded
mixing law (`ν i h = ∫ h d(mix i)`) and `Ψ₂ i ∈ ℓ^∞(H)` the second component of `Ψ` (bounded by
`abs_integral_prod_mixtureScore_sub_le`), with `dev i ≤ c(|θ i − θ i₀| + ‖ν i − ν i₀‖)`.
Suppose `B*₀ℓ₀` and each `B*₀B₀h` act on the mixing laws through members of `H`:
`∫ B*₀ℓ₀ d(mix i − mix i₀) = −c₁ ∫ k₁ d(mix i − mix i₀)` and
`∫ B*₀B₀h d(mix i − mix i₀) = −cB(h) ∫ kB(h) d(mix i − mix i₀)` with `cB` bounded. Then every map
`Ψ_E` on `ℝ × ℓ^∞(H)` agreeing with `(Ψ₁, Ψ₂)` on the embedded parameter set is
`FrechetDirDiff` at `(θ i₀, ν i₀)` with the bounded linear derivative
`Ψ̇₀ = mixtureDerivCLM (−∫ ℓ₀ d₀) (−1) c₁ k₁ m cB kB`, `m(h) = −∫ B₀h d₀`, that is
`Ψ̇₀(s, e) = (−s ∫ ℓ₀ d₀ + c₁ e(k₁), h ↦ −s ∫ B₀h d₀ − e(h) + cB(h) e(kB(h)))`; with
`d₀ = ℓ̇₀q₀` this is the book's `Ψ̇₀` (p. 425). -/
theorem frechetDirDiff_mixtureModel {ι : Type*} (S : Set ι) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (dev θ : ι → ℝ) (ker : ι → 𝒳 → 𝒵 → ℝ) (mix : ι → Measure 𝒵)
    [∀ i, IsProbabilityMeasure (mix i)] (score : ι → 𝒳 → ℝ) (d₀ : 𝒳 → ℝ)
    (𝓗 : Set (𝒵 → ℝ))
    (hker : ∀ i, IsDensityKernel μ (ker i))
    (hq₀ : ∀ x, 0 < mixtureDensity (ker i₀) (mix i₀) x)
    (hdev : ∀ i ∈ S, 0 ≤ dev i)
    (h𝓗 : ∀ h ∈ 𝓗, Measurable h ∧ ∀ z, |h z| ≤ 1)
    (hsm : ∀ i ∈ S, Measurable (score i)) (hℓ₀m : Measurable (score i₀))
    (hd₀m : Measurable d₀) (hd₀ : Integrable d₀ μ)
    (hI : Integrable (fun x => score i₀ x ^ 2 * mixtureDensity (ker i₀) (mix i₀) x) μ)
    (hℓ0 : Integrable (fun x => score i₀ x * mixtureDensity (ker i₀) (mix i₀) x) μ)
    (hℓd : Integrable (fun x => score i₀ x * d₀ x) μ)
    (hint : ∀ i ∈ S, Integrable (fun x => score i x * mixtureDensity (ker i) (mix i) x) μ ∧
      Integrable (fun x => score i x * mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      Integrable (fun x => score i₀ x * mixtureDensity (ker i) (mix i) x) μ ∧
      Integrable (fun x => score i₀ x * mixtureDensity (ker i₀) (mix i) x) μ)
    (hmean : ∀ i ∈ S, ∫ x, score i x * mixtureDensity (ker i) (mix i) x ∂μ = 0)
    (hχ : ∃ K, 0 ≤ K ∧ ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (mixtureDensity (ker i) (mix i) x -
        mixtureDensity (ker i₀) (mix i₀) x) ^ 2 / mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (mixtureDensity (ker i) (mix i) x - mixtureDensity (ker i₀) (mix i₀) x) ^ 2 /
        mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ (K * dev i) ^ 2)
    (hdiff : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (mixtureDensity (ker i) (mix i) x -
        mixtureDensity (ker i₀) (mix i) x - (θ i - θ i₀) * d₀ x) ^ 2 /
          mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (mixtureDensity (ker i) (mix i) x - mixtureDensity (ker i₀) (mix i) x -
        (θ i - θ i₀) * d₀ x) ^ 2 / mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ (ε * dev i) ^ 2)
    (hL2ℓ : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ →
      Integrable (fun x => (score i x - score i₀ x) ^ 2 *
        mixtureDensity (ker i₀) (mix i₀) x) μ ∧
      ∫ x, (score i x - score i₀ x) ^ 2 * mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ ε ^ 2)
    (hL2B : ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, dev i < δ → ∀ h ∈ 𝓗,
      ∫ x, (mixtureScoreOperator (ker i) (mix i) h x -
        mixtureScoreOperator (ker i₀) (mix i₀) h x) ^ 2 *
          mixtureDensity (ker i₀) (mix i₀) x ∂μ ≤ ε ^ 2)
    (ν : ι → LInf 𝓗) (hν : ∀ i, ∀ h : 𝓗, ν i h = ∫ z, (h : 𝒵 → ℝ) z ∂mix i)
    (Ψ₂ : ι → LInf 𝓗)
    (hΨ₂ : ∀ i ∈ S, ∀ h : 𝓗, Ψ₂ i h =
      ∫ q, mixtureDensity (ker i₀) (mix i₀) q.1 *
          (mixtureScoreOperator (ker i) (mix i) h q.1 + (h : 𝒵 → ℝ) q.2) ∂(μ.prod (mix i₀)) -
        ∫ q, mixtureDensity (ker i) (mix i) q.1 *
          (mixtureScoreOperator (ker i) (mix i) h q.1 + (h : 𝒵 → ℝ) q.2) ∂(μ.prod (mix i)))
    {c : ℝ} (hc : 0 < c) (hdevle : ∀ i ∈ S, dev i ≤ c * (|θ i - θ i₀| + ‖ν i - ν i₀‖))
    (c₁ : ℝ) (k₁ : 𝓗)
    (hrep₁ : ∀ i ∈ S, ∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i -
        ∫ z, ∫ x, score i₀ x * ker i₀ x z ∂μ ∂mix i₀ =
      -(c₁ * (∫ z, (k₁ : 𝒵 → ℝ) z ∂mix i - ∫ z, (k₁ : 𝒵 → ℝ) z ∂mix i₀)))
    (cB : 𝓗 → ℝ) (kB : 𝓗 → 𝓗) {C : ℝ} (hcB : ∀ h, |cB h| ≤ C)
    (hrep₂ : ∀ i ∈ S, ∀ h : 𝓗,
      ∫ z, ∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * ker i₀ x z ∂μ ∂mix i -
          ∫ z, ∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * ker i₀ x z ∂μ ∂mix i₀ =
        -(cB h * (∫ z, (kB h : 𝒵 → ℝ) z ∂mix i - ∫ z, (kB h : 𝒵 → ℝ) z ∂mix i₀)))
    (ΨE : ℝ × LInf 𝓗 → ℝ × LInf 𝓗)
    (hfac : ∀ i ∈ S,
      ΨE (θ i, ν i) = (∫ x, score i x * mixtureDensity (ker i₀) (mix i₀) x ∂μ, Ψ₂ i)) :
    FrechetDirDiff ΨE ((fun i => (θ i, ν i)) '' S) (θ i₀, ν i₀)
      (mixtureDerivCLM (-∫ x, score i₀ x * d₀ x ∂μ) (-1) c₁ k₁
        (fun h : 𝓗 => -∫ x, mixtureScoreOperator (ker i₀) (mix i₀) h x * d₀ x ∂μ) cB kB
        (M := ∫ x, |d₀ x| ∂μ) (fun h => by
          rw [abs_neg]
          exact abs_integral_mixtureScoreOperator_mul_le (hker i₀) (mix i₀) (h𝓗 h h.2).2 hd₀)
        hcB) := by
  have hfr := mixtureModel_frechet S i₀ dev θ ker mix score d₀ 𝓗 hker hq₀ hdev h𝓗 hsm hℓ₀m
    hd₀m hd₀ hI hℓ0 hℓd hint hmean hχ hdiff hL2ℓ hL2B
  refine frechetDirDiff_prod_lInf_of_dev hi₀ dev θ ν
    (fun i => ∫ x, score i x * mixtureDensity (ker i₀) (mix i₀) x ∂μ) Ψ₂ ΨE _ hfac hc hdevle
    (fun ε hε => ?_)
  obtain ⟨δ, hδ, hr⟩ := hfr ε hε
  refine ⟨δ, hδ, fun i hi hd => ⟨?_, fun h => ?_⟩⟩
  · have r1 := (hr i hi hd).1
    rw [hrep₁ i hi] at r1
    rw [hmean i₀ hi₀, mixtureDerivCLM_apply_fst, FunLike.coe_sub, Pi.sub_apply, hν, hν]
    convert r1 using 2
    ring
  · have r2 := (hr i hi hd).2 h h.2
    rw [hrep₂ i hi h] at r2
    rw [hΨ₂ i hi, hΨ₂ i₀ hi₀, sub_self, mixtureDerivCLM_apply_snd, FunLike.coe_sub, Pi.sub_apply,
      Pi.sub_apply, hν, hν, hν, hν]
    convert r2 using 2
    ring

end Assembly

section Examples

/-! ### Non-vacuity: a two-point model with a moving scale and a moving mixing law

`𝒳 = {0, 1}` with counting measure, `𝒵 = ℝ`, the kernel `p_θ(x | z) = (1 + θ σ(x))/2` with
`σ(0) = 1`, `σ(1) = −1` (for `|θ| ≤ 1/2`; clamped outside so that every kernel is a density),
mixing laws `η = δ_a`, `a ∈ [0, 1]`, truth `(θ₀, η₀) = (0, δ₀)`, `H = lipUnitClass`, and
`dev(θ, a) = |θ| + lipUnitDist δ_a δ₀`. The kernel does not depend on `z`, so `B_{θ,η}h = ∫ h dη`
and `B₀*B₀h` is constant; the `θ`-score is `σ/(1 + θσ)`, `I₀ = 1`, and both coordinates move. -/

private noncomputable def exClamp (θ : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) θ)

private noncomputable def exSgn (x : Fin 2) : ℝ := if x = 0 then 1 else -1

private noncomputable def exF (θ : ℝ) (x : Fin 2) : ℝ := (1 + exClamp θ * exSgn x) / 2

private noncomputable def exScore (θ : ℝ) (x : Fin 2) : ℝ := exSgn x / (1 + exClamp θ * exSgn x)

private theorem abs_exClamp_le (θ : ℝ) : |exClamp θ| ≤ 1 / 2 := by
  unfold exClamp
  rw [abs_le]; constructor
  · exact (show -(1 / 2 : ℝ) ≤ -1 / 2 by norm_num).trans (le_max_left _ _)
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem exClamp_eq {θ : ℝ} (h : |θ| ≤ 1 / 2) : exClamp θ = θ := by
  unfold exClamp
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (by linarith [(abs_le.1 h).1])]

private theorem exClamp_zero : exClamp 0 = 0 := exClamp_eq (by norm_num)

private theorem abs_exSgn (x : Fin 2) : |exSgn x| = 1 := by
  unfold exSgn; split_ifs <;> norm_num

private theorem exSgn_sq (x : Fin 2) : exSgn x ^ 2 = 1 := by
  rw [← sq_abs, abs_exSgn, one_pow]

private theorem one_add_exClamp_ge (θ : ℝ) (x : Fin 2) : 1 / 2 ≤ 1 + exClamp θ * exSgn x := by
  have h1 : |exClamp θ * exSgn x| ≤ 1 / 2 := by
    rw [abs_mul, abs_exSgn, mul_one]; exact abs_exClamp_le θ
  linarith [(abs_le.1 h1).1]

private theorem exF_ge (θ : ℝ) (x : Fin 2) : 1 / 4 ≤ exF θ x := by
  unfold exF; linarith [one_add_exClamp_ge θ x]

private theorem exF_zero (x : Fin 2) : exF 0 x = 1 / 2 := by
  simp [exF, exClamp_zero]

private theorem exFKer_isDensityKernel (θ : ℝ) :
    IsDensityKernel (Measure.count : Measure (Fin 2)) fun x (_ : ℝ) => exF θ x where
  measurable := (Measurable.of_discrete (f := exF θ)).comp measurable_fst
  nonneg x _ := le_trans (by norm_num) (exF_ge θ x)
  integral_eq_one _ := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, exF, exSgn, count_real_singleton, smul_eq_mul]
    simp
    ring

private theorem exMix (θ a : ℝ) (x : Fin 2) :
    mixtureDensity (fun x (_ : ℝ) => exF θ x) (Measure.dirac a) x = exF θ x := by
  simp [mixtureDensity]

private theorem exB (θ a : ℝ) (h : ℝ → ℝ) (x : Fin 2) :
    mixtureScoreOperator (fun x (_ : ℝ) => exF θ x) (Measure.dirac a) h x = h a := by
  rw [mixtureScoreOperator, integral_dirac, integral_dirac]
  exact mul_div_cancel_right₀ _ (lt_of_lt_of_le (show (0 : ℝ) < 1 / 4 by norm_num)
    (exF_ge θ x)).ne'

private theorem exScore_mul_exF (θ : ℝ) (x : Fin 2) : exScore θ x * exF θ x = exSgn x / 2 := by
  have h1 := (lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) (one_add_exClamp_ge θ x)).ne'
  have h2 : 1 + exSgn x * exClamp θ ≠ 0 := by rwa [mul_comm] at h1
  unfold exScore exF
  field_simp

private theorem integral_exSgn_div_two :
    ∫ x, exSgn x / 2 ∂(Measure.count : Measure (Fin 2)) = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fin.sum_univ_two, exSgn]
  norm_num

private theorem exScore_sub_sq_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) (x : Fin 2) :
    (exScore θ x - exScore 0 x) ^ 2 ≤ 4 * θ ^ 2 := by
  have hpos := one_add_exClamp_ge θ x
  unfold exScore
  rw [exClamp_eq hθ, exClamp_zero] at *
  have hne : 1 + θ * exSgn x ≠ 0 :=
    (lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) hpos).ne'
  have e : exSgn x / (1 + θ * exSgn x) - exSgn x / (1 + 0 * exSgn x) =
      -(θ * exSgn x ^ 2) / (1 + θ * exSgn x) := by
    have hne2 : 1 + exSgn x * θ ≠ 0 := by rwa [mul_comm] at hne
    field_simp
    ring
  rw [e, exSgn_sq, mul_one, div_pow, neg_sq, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg θ, mul_le_mul_of_nonneg_left
    (show 1 / 4 ≤ (1 + θ * exSgn x) ^ 2 by nlinarith) (sq_nonneg θ)]

private theorem clamp01_mem_lipUnitClass' : (fun z : ℝ => max 0 (min 1 z)) ∈ lipUnitClass :=
  ⟨fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    (LipschitzWith.id.const_min 1).const_max 0⟩

/-- The parameter set of the example: `|θ| ≤ 1/2` and `a ∈ [0, 1]`. -/
private def exS : Set (ℝ × ℝ) := {i | |i.1| ≤ 1 / 2 ∧ i.2 ∈ Icc (0 : ℝ) 1}

/-- The embedding `(θ, a) ↦ (θ, ι(δ_a))` into `ℝ × ℓ^∞(H)`. -/
private noncomputable def exEmb (i : ℝ × ℝ) : ℝ × LInf lipUnitClass :=
  (i.1, lipUnitEmb (Measure.dirac i.2))

private theorem exEmb_injOn : InjOn exEmb exS := by
  intro i hi j hj hij
  have h1 : (exEmb i).1 = (exEmb j).1 := by rw [hij]
  have h2 : (exEmb i).2 ⟨_, clamp01_mem_lipUnitClass'⟩ =
      (exEmb j).2 ⟨_, clamp01_mem_lipUnitClass'⟩ := by rw [hij]
  simp only [exEmb, lipUnitEmb_apply, integral_dirac] at h2
  rw [min_eq_right hi.2.2, max_eq_right hi.2.1, min_eq_right hj.2.2, max_eq_right hj.2.1] at h2
  exact Prod.ext h1 h2

/-- `Ψ₁` of the example. -/
private noncomputable def exΨ₁ (i : ℝ × ℝ) : ℝ :=
  ∫ x, exScore i.1 x * mixtureDensity (fun x (_ : ℝ) => exF 0 x) (Measure.dirac 0) x
    ∂(Measure.count : Measure (Fin 2))

/-- `Ψ₂` of the example, as an element of `ℓ^∞(H)`. -/
private noncomputable def exΨ₂ (i : ℝ × ℝ) : LInf lipUnitClass :=
  lInfOfBound (fun h : lipUnitClass =>
    ∫ q, mixtureDensity (fun x (_ : ℝ) => exF 0 x) (Measure.dirac 0) q.1 *
        (mixtureScoreOperator (fun x (_ : ℝ) => exF i.1 x) (Measure.dirac i.2) h q.1 +
          (h : ℝ → ℝ) q.2) ∂((Measure.count : Measure (Fin 2)).prod (Measure.dirac 0)) -
      ∫ q, mixtureDensity (fun x (_ : ℝ) => exF i.1 x) (Measure.dirac i.2) q.1 *
        (mixtureScoreOperator (fun x (_ : ℝ) => exF i.1 x) (Measure.dirac i.2) h q.1 +
          (h : ℝ → ℝ) q.2) ∂((Measure.count : Measure (Fin 2)).prod (Measure.dirac i.2)))
    (fun h => abs_integral_prod_mixtureScore_sub_le (exFKer_isDensityKernel i.1)
      (exFKer_isDensityKernel 0) _ _ (measurable_of_mem_lipUnitClass h.2)
      (abs_le_one_of_mem_lipUnitClass h.2))

/-- **Non-vacuity of `frechetDirDiff_mixtureModel`** (and hence of `mixtureModel_frechet`,
whose hypotheses it contains): in the two-point model above, with both the scale `θ` and the
mixing law `δ_a` moving, every hypothesis is discharged and `Ψ` (extended to `ℝ × ℓ^∞(H)` through
the injective embedding) is `FrechetDirDiff` at the truth with the derivative
`Ψ̇₀(s, e) = (−s, −e)`: `Ψ̇₁₁ = −I₀ = −1`, `Ψ̇₁₂ = 0`, `Ψ̇₂₁ = 0`, `Ψ̇₂₂ = −I` (here `B₀*B₀h` is
constant). The example is degenerate in three respects: the representation hypotheses hold with
`c₁ = cB = 0` (the kernel does not depend on `z`), so the off-diagonal part of `mixtureDerivCLM`
is not exercised, and the `χ²`-differentiability remainder is identically zero (`θ` enters
linearly). The next example has `c₁ ≠ 0` and a nonzero remainder; `cB = 0` persists there,
because `η₀` is a point mass. -/
example : ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
    (∀ i ∈ exS, ΨE (exEmb i) = (exΨ₁ i, exΨ₂ i)) ∧
    FrechetDirDiff ΨE (exEmb '' exS) (exEmb (0, 0)) fun x => -x := by
  set ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass :=
    fun e => (exΨ₁ (Function.invFunOn exEmb exS e), exΨ₂ (Function.invFunOn exEmb exS e))
  have hfac : ∀ i ∈ exS, ΨE (exEmb i) = (exΨ₁ i, exΨ₂ i) := fun i hi => by
    simp only [ΨE, exEmb_injOn.leftInvOn_invFunOn hi]
  refine ⟨ΨE, hfac, ?_⟩
  have hi₀ : ((0 : ℝ), (0 : ℝ)) ∈ exS := ⟨by norm_num, by norm_num, by norm_num⟩
  have hker : ∀ i : ℝ × ℝ, IsDensityKernel (Measure.count : Measure (Fin 2))
      ((fun i : ℝ × ℝ => fun x (_ : ℝ) => exF i.1 x) i) := fun i => exFKer_isDensityKernel i.1
  have hdist : ∀ a : ℝ, ∀ h ∈ lipUnitClass, |h a - h 0| ≤
      lipUnitDist (Measure.dirac a) (Measure.dirac 0) := fun a h hh => by
    have := abs_integral_sub_le_lipUnitDist (η := Measure.dirac a) (η₀ := Measure.dirac 0) hh
    simpa only [integral_dirac] using this
  have hdev0 : ∀ i : ℝ × ℝ, |i.1| ≤ |i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0) :=
    fun i => le_add_of_nonneg_right lipUnitDist_nonneg
  have hL : (⇑(mixtureDerivCLM (T := lipUnitClass) (-∫ x, exScore 0 x * (exSgn x / 2)
      ∂(Measure.count : Measure (Fin 2))) (-1) 0 ⟨_, one_mem_lipUnitClass⟩
      (fun h : lipUnitClass => -∫ x, mixtureScoreOperator (fun x (_ : ℝ) => exF 0 x)
        (Measure.dirac 0) h x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2)))
      (fun _ => 0) id (M := ∫ x, |exSgn x / 2| ∂(Measure.count : Measure (Fin 2)))
      (fun h => by
        rw [abs_neg]
        exact abs_integral_mixtureScoreOperator_mul_le (exFKer_isDensityKernel 0) _
          (abs_le_one_of_mem_lipUnitClass h.2) Integrable.of_finite)
      (C := 0) (fun _ => by simp))) = fun x => -x := by
    funext x
    have e1 : ∫ x, exScore 0 x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2)) = 1 := by
      rw [integral_fintype Integrable.of_finite]
      simp [Fin.sum_univ_two, exScore, exSgn, exClamp_zero]
      norm_num
    have e2 : ∀ h : lipUnitClass, ∫ x, mixtureScoreOperator (fun x (_ : ℝ) => exF 0 x)
        (Measure.dirac 0) h x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2)) = 0 := by
      intro h
      simp only [exB]
      rw [integral_const_mul, integral_exSgn_div_two, mul_zero]
    refine Prod.ext ?_ (lp.ext (funext fun h => ?_))
    · rw [mixtureDerivCLM_apply_fst, e1]; simp
    · rw [mixtureDerivCLM_apply_snd, e2]
      simp
  rw [← hL]
  refine frechetDirDiff_mixtureModel (μ := (Measure.count : Measure (Fin 2))) exS (0, 0) hi₀
    (fun i => |i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0)) (fun i => i.1)
    (fun i x _ => exF i.1 x) (fun i => Measure.dirac i.2) (fun i => exScore i.1)
    (fun x => exSgn x / 2) lipUnitClass hker
    (fun x => by rw [exMix]; exact lt_of_lt_of_le (by norm_num) (exF_ge 0 x))
    (fun i _ => (abs_nonneg _).trans (hdev0 i))
    (fun h hh => ⟨measurable_of_mem_lipUnitClass hh, abs_le_one_of_mem_lipUnitClass hh⟩)
    (fun _ _ => Measurable.of_discrete) Measurable.of_discrete Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (fun _ _ => ⟨Integrable.of_finite, Integrable.of_finite, Integrable.of_finite,
      Integrable.of_finite⟩)
    (fun i _ => by
      simp only [exMix, exScore_mul_exF]
      exact integral_exSgn_div_two)
    ⟨1, zero_le_one, 1, one_pos, fun i hi _ => ⟨Integrable.of_finite, ?_⟩⟩
    (fun ε hε => ⟨1, one_pos, fun i hi _ => ⟨Integrable.of_finite, ?_⟩⟩)
    (fun ε hε => ⟨ε / 2, by positivity, fun i hi hd => ⟨Integrable.of_finite, ?_⟩⟩)
    (fun ε hε => ⟨ε, hε, fun i hi hd h hh => ?_⟩)
    (fun i => lipUnitEmb (Measure.dirac i.2)) (fun i h => rfl) exΨ₂ (fun i _ h => rfl)
    one_pos (fun i hi => ?_) 0 ⟨_, one_mem_lipUnitClass⟩ (fun i _ => by simp)
    (fun _ => 0) id (C := 0) (fun _ => by simp) (fun i _ h => by simp [integral_dirac]) ΨE hfac
  · -- the `χ²`-Lipschitz bound
    simp only [exMix]
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, exF, exClamp_eq hi.1, exClamp_zero, exSgn,
      count_real_singleton]
    norm_num
    have := hdev0 i
    have h0 : 0 ≤ |i.1| := abs_nonneg _
    nlinarith [sq_abs i.1]
  · -- the `χ²`-differentiability: the remainder vanishes
    simp only [exMix]
    have hz : ∀ x : Fin 2, (exF i.1 x - exF 0 x - (i.1 - 0) * (exSgn x / 2)) ^ 2 /
        exF 0 x = 0 := fun x => by
      simp only [exF, exClamp_eq hi.1, exClamp_zero]; ring
    simp only [hz, integral_zero]
    positivity
  · -- `L₂`-continuity of the `θ`-scores
    simp only [exMix]
    simp only [exF_zero]
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, count_real_singleton, one_smul]
    have h1 := exScore_sub_sq_le hi.1 0
    have h2 := exScore_sub_sq_le hi.1 1
    have hθ : |i.1| < ε / 2 := lt_of_le_of_lt (hdev0 i) hd
    have : 4 * i.1 ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_abs i.1, abs_nonneg i.1]
    nlinarith
  · -- `L₂`-continuity of the scores `B h`, uniformly in `h`
    simp only [exMix, exB]
    simp only [exF_zero]
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, count_real_singleton, smul_eq_mul, one_mul]
    have h1 : |h i.2 - h 0| < ε := lt_of_le_of_lt (hdist i.2 h hh)
      (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hd)
    have : (h i.2 - h 0) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    linarith
  · -- the deviation is the norm distance
    simp only [one_mul, sub_zero, norm_lipUnitEmb_sub]
    rfl

/-! ### Non-vacuity with a `z`-dependent kernel and a nonlinear scale

The same two-point space, now with the kernel `p_θ(x | z) = (1 + s σ(x))/2`,
`s = θ + θ² + β(z)`, `β(z) = min(1, max(0, z))/4`, for `|θ| ≤ 1/8` and mixing laws `δ_a`,
`a ∈ [0, 1]`. The kernel depends on `z`, so `B*₀ℓ̇₀ = β` is not constant and the off-diagonal
entry `Ψ̇₁₂` of the derivative is nonzero; the scale enters nonlinearly, so the
`χ²`-differentiability remainder is `θ⁴ ≠ 0`. With `η₀ = δ₀` the operator `B₀h = h(0)` is
constant, so `B₀*B₀h` is constant and `cB = 0`. -/

private noncomputable def exβ (z : ℝ) : ℝ := max 0 (min 1 z) / 4

private theorem exβ_nonneg (z : ℝ) : 0 ≤ exβ z :=
  div_nonneg (le_max_left _ _) (by norm_num)

private theorem exβ_le (z : ℝ) : exβ z ≤ 1 / 4 := by
  unfold exβ
  have : max 0 (min 1 z) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  linarith

private theorem exβ_zero : exβ 0 = 0 := by simp [exβ]

private noncomputable def exs (i : ℝ × ℝ) (z : ℝ) : ℝ := i.1 + i.1 ^ 2 + exβ z

private theorem exs_zero_left (z : ℝ) : exs (0, 0) z = exβ z := by simp [exs]

private theorem exs_zero : exs (0, 0) 0 = 0 := by rw [exs_zero_left, exβ_zero]

private theorem abs_exs_le {i : ℝ × ℝ} (hi : |i.1| ≤ 1 / 8) (z : ℝ) : |exs i z| ≤ 1 / 2 := by
  have h1 := abs_le.1 hi
  have h2 : i.1 ^ 2 ≤ 1 / 64 := by nlinarith [sq_abs i.1, abs_nonneg i.1]
  unfold exs
  rw [abs_le]; constructor <;> nlinarith [exβ_nonneg z, exβ_le z, sq_nonneg i.1]

private noncomputable def ex2Ker (i : ℝ × ℝ) (x : Fin 2) (z : ℝ) : ℝ := exF (exs i z) x

private theorem continuous_exClamp : Continuous exClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem continuous_exβ : Continuous exβ :=
  (continuous_const.max (continuous_const.min continuous_id)).div_const _

private theorem ex2Ker_isDensityKernel (i : ℝ × ℝ) :
    IsDensityKernel (Measure.count : Measure (Fin 2)) (ex2Ker i) where
  measurable := by
    have h1 : Measurable fun q : Fin 2 × ℝ => exClamp (exs i q.2) :=
      (continuous_exClamp.comp (continuous_const.add continuous_exβ)).measurable.comp
        measurable_snd
    have h2 : Measurable fun q : Fin 2 × ℝ => exSgn q.1 :=
      (Measurable.of_discrete (f := exSgn)).comp measurable_fst
    exact ((h1.mul h2).const_add 1).div_const 2
  nonneg x z := le_trans (by norm_num) (exF_ge _ x)
  integral_eq_one z := (exFKer_isDensityKernel (exs i z)).integral_eq_one 0

private theorem ex2Mix (i : ℝ × ℝ) (a : ℝ) (x : Fin 2) :
    mixtureDensity (ex2Ker i) (Measure.dirac a) x = exF (exs i a) x := by
  simp only [mixtureDensity, integral_dirac, ex2Ker]

private theorem ex2B (i : ℝ × ℝ) (a : ℝ) (h : ℝ → ℝ) (x : Fin 2) :
    mixtureScoreOperator (ex2Ker i) (Measure.dirac a) h x = h a := by
  rw [mixtureScoreOperator, integral_dirac, integral_dirac]
  exact mul_div_cancel_right₀ _ (lt_of_lt_of_le (show (0 : ℝ) < 1 / 4 by norm_num)
    (exF_ge _ x)).ne'

private theorem exScore_zero (x : Fin 2) : exScore 0 x = exSgn x := by
  simp [exScore, exClamp_zero]

/-- The `χ²`-type sums of the example in closed form. -/
private theorem integral_exF_sub_sq {s s' : ℝ} (hs : |s| ≤ 1 / 2) (hs' : |s'| ≤ 1 / 2) (t : ℝ) :
    ∫ x, (exF s x - exF s' x - t * (exSgn x / 2)) ^ 2 / exF 0 x
      ∂(Measure.count : Measure (Fin 2)) = (s - s' - t) ^ 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fin.sum_univ_two, exF, exSgn, exClamp_eq hs, exClamp_eq hs', exClamp_zero]
  ring

private theorem integral_exSgn_mul_exF {s : ℝ} (hs : |s| ≤ 1 / 2) :
    ∫ x, exSgn x * exF s x ∂(Measure.count : Measure (Fin 2)) = s := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fin.sum_univ_two, exF, exSgn, exClamp_eq hs]
  ring

/-- The parameter set of the second example: `|θ| ≤ 1/8` and `a ∈ [0, 1]`. -/
private def ex2S : Set (ℝ × ℝ) := {i | |i.1| ≤ 1 / 8 ∧ i.2 ∈ Icc (0 : ℝ) 1}

private theorem ex2S_subset : ex2S ⊆ exS := fun _ hi => ⟨hi.1.trans (by norm_num), hi.2⟩

/-- `Ψ₁` of the second example. -/
private noncomputable def ex2Ψ₁ (i : ℝ × ℝ) : ℝ :=
  ∫ x, exScore (exs i i.2) x * mixtureDensity (ex2Ker (0, 0)) (Measure.dirac 0) x
    ∂(Measure.count : Measure (Fin 2))

/-- `Ψ₂` of the second example, as an element of `ℓ^∞(H)`. -/
private noncomputable def ex2Ψ₂ (i : ℝ × ℝ) : LInf lipUnitClass :=
  lInfOfBound (fun h : lipUnitClass =>
    ∫ q, mixtureDensity (ex2Ker (0, 0)) (Measure.dirac 0) q.1 *
        (mixtureScoreOperator (ex2Ker i) (Measure.dirac i.2) h q.1 +
          (h : ℝ → ℝ) q.2) ∂((Measure.count : Measure (Fin 2)).prod (Measure.dirac 0)) -
      ∫ q, mixtureDensity (ex2Ker i) (Measure.dirac i.2) q.1 *
        (mixtureScoreOperator (ex2Ker i) (Measure.dirac i.2) h q.1 +
          (h : ℝ → ℝ) q.2) ∂((Measure.count : Measure (Fin 2)).prod (Measure.dirac i.2)))
    (fun h => abs_integral_prod_mixtureScore_sub_le (ex2Ker_isDensityKernel i)
      (ex2Ker_isDensityKernel (0, 0)) _ _ (measurable_of_mem_lipUnitClass h.2)
      (abs_le_one_of_mem_lipUnitClass h.2))

/-- The clamp `z ↦ min(1, max(0, z))` as a member of `H = lipUnitClass`. -/
private def exK₁ : lipUnitClass := ⟨_, clamp01_mem_lipUnitClass'⟩

/-- **Non-vacuity of `frechetDirDiff_mixtureModel` with a nonzero off-diagonal entry**: in the
second two-point model, with a `z`-dependent kernel, every hypothesis is discharged with
`c₁ = −1/4 ≠ 0` (`B*₀ℓ̇₀ = β = k₁/4` with `k₁` the clamp) and a nonzero `χ²`-differentiability
remainder (`θ⁴`), and `Ψ` (extended through the injective embedding) is `FrechetDirDiff` at the
truth with derivative `Ψ̇₀(s, e) = (−s − e(k₁)/4, −e)`: `Ψ̇₁₁ = −1`, `Ψ̇₁₂e = −e(k₁)/4`,
`Ψ̇₂₁ = 0`, `Ψ̇₂₂ = −I`. Here `cB = 0`, since `B₀h = h(0)` is constant for `η₀ = δ₀`. -/
example : ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
    (∀ i ∈ ex2S, ΨE (exEmb i) = (ex2Ψ₁ i, ex2Ψ₂ i)) ∧
    FrechetDirDiff ΨE (exEmb '' ex2S) (exEmb (0, 0))
      fun x => (-x.1 - x.2 exK₁ / 4, -x.2) := by
  have hinj : InjOn exEmb ex2S := exEmb_injOn.mono ex2S_subset
  set ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass :=
    fun e => (ex2Ψ₁ (Function.invFunOn exEmb ex2S e), ex2Ψ₂ (Function.invFunOn exEmb ex2S e))
  have hfac : ∀ i ∈ ex2S, ΨE (exEmb i) = (ex2Ψ₁ i, ex2Ψ₂ i) := fun i hi => by
    simp only [ΨE, hinj.leftInvOn_invFunOn hi]
  refine ⟨ΨE, hfac, ?_⟩
  have hi₀ : ((0 : ℝ), (0 : ℝ)) ∈ ex2S := ⟨by norm_num, by norm_num, by norm_num⟩
  have hdist : ∀ a : ℝ, ∀ h ∈ lipUnitClass, |h a - h 0| ≤
      lipUnitDist (Measure.dirac a) (Measure.dirac 0) := fun a h hh => by
    have := abs_integral_sub_le_lipUnitDist (η := Measure.dirac a) (η₀ := Measure.dirac 0) hh
    simpa only [integral_dirac] using this
  have hdev0 : ∀ i : ℝ × ℝ, |i.1| ≤ |i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0) :=
    fun i => le_add_of_nonneg_right lipUnitDist_nonneg
  have hβ : ∀ a : ℝ, exβ a ≤ lipUnitDist (Measure.dirac a) (Measure.dirac 0) / 4 := fun a => by
    have h := hdist a _ clamp01_mem_lipUnitClass'
    have h0 : max 0 (min 1 (0 : ℝ)) = 0 := by norm_num
    rw [h0, sub_zero, abs_of_nonneg (le_max_left _ _)] at h
    unfold exβ; linarith
  have hs : ∀ i ∈ ex2S, |exs i i.2| ≤
      2 * (|i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0)) := fun i hi => by
    have h1 := abs_le.1 hi.1
    have h2 : i.1 ^ 2 ≤ |i.1| / 8 := by
      have := mul_le_mul_of_nonneg_left hi.1 (abs_nonneg i.1)
      rw [← sq_abs]; nlinarith
    have h3 := hβ i.2
    have h4 := exβ_nonneg i.2
    have h5 : (0 : ℝ) ≤ lipUnitDist (Measure.dirac i.2) (Measure.dirac 0) := lipUnitDist_nonneg
    unfold exs
    rw [abs_le]; constructor
    · nlinarith [neg_abs_le i.1, sq_nonneg i.1]
    · nlinarith [le_abs_self i.1]
  have hL : (⇑(mixtureDerivCLM (T := lipUnitClass)
      (-∫ x, exScore (exs (0, 0) 0) x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2))) (-1)
      (-1 / 4) exK₁
      (fun h : lipUnitClass => -∫ x, mixtureScoreOperator (ex2Ker (0, 0))
        (Measure.dirac 0) h x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2)))
      (fun _ => 0) id (M := ∫ x, |exSgn x / 2| ∂(Measure.count : Measure (Fin 2)))
      (fun h => by
        rw [abs_neg]
        exact abs_integral_mixtureScoreOperator_mul_le (ex2Ker_isDensityKernel (0, 0)) _
          (abs_le_one_of_mem_lipUnitClass h.2) Integrable.of_finite)
      (C := 0) (fun _ => by simp))) = fun x => (-x.1 - x.2 exK₁ / 4, -x.2) := by
    funext x
    have e1 : ∫ x, exScore (exs (0, 0) 0) x * (exSgn x / 2)
        ∂(Measure.count : Measure (Fin 2)) = 1 := by
      rw [exs_zero, integral_fintype Integrable.of_finite]
      simp [Fin.sum_univ_two, exScore, exSgn, exClamp_zero]
      norm_num
    have e2 : ∀ h : lipUnitClass, ∫ x, mixtureScoreOperator (ex2Ker (0, 0))
        (Measure.dirac 0) h x * (exSgn x / 2) ∂(Measure.count : Measure (Fin 2)) = 0 := by
      intro h
      simp only [ex2B]
      rw [integral_const_mul, integral_exSgn_div_two, mul_zero]
    refine Prod.ext ?_ (lp.ext (funext fun h => ?_))
    · rw [mixtureDerivCLM_apply_fst, e1]; ring
    · rw [mixtureDerivCLM_apply_snd, e2]
      simp
  rw [← hL]
  refine frechetDirDiff_mixtureModel (μ := (Measure.count : Measure (Fin 2))) ex2S (0, 0) hi₀
    (fun i => |i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0)) (fun i => i.1)
    ex2Ker (fun i => Measure.dirac i.2) (fun i => exScore (exs i i.2))
    (fun x => exSgn x / 2) lipUnitClass ex2Ker_isDensityKernel
    (fun x => by rw [ex2Mix]; exact lt_of_lt_of_le (by norm_num) (exF_ge _ x))
    (fun i _ => (abs_nonneg _).trans (hdev0 i))
    (fun h hh => ⟨measurable_of_mem_lipUnitClass hh, abs_le_one_of_mem_lipUnitClass hh⟩)
    (fun _ _ => Measurable.of_discrete) Measurable.of_discrete Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (fun _ _ => ⟨Integrable.of_finite, Integrable.of_finite, Integrable.of_finite,
      Integrable.of_finite⟩)
    (fun i _ => by
      simp only [ex2Mix, exScore_mul_exF]
      exact integral_exSgn_div_two)
    ⟨2, by norm_num, 1, one_pos, fun i hi _ => ⟨Integrable.of_finite, ?_⟩⟩
    (fun ε hε => ⟨min ε 1, by positivity, fun i hi hd => ⟨Integrable.of_finite, ?_⟩⟩)
    (fun ε hε => ⟨ε / 4, by positivity, fun i hi hd => ⟨Integrable.of_finite, ?_⟩⟩)
    (fun ε hε => ⟨ε, hε, fun i hi hd h hh => ?_⟩)
    (fun i => lipUnitEmb (Measure.dirac i.2)) (fun i h => rfl) ex2Ψ₂ (fun i _ h => rfl)
    one_pos (fun i hi => ?_) (-1 / 4) exK₁ (fun i hi => ?_)
    (fun _ => 0) id (C := 0) (fun _ => by simp) (fun i _ h => ?_) ΨE hfac
  · -- the `χ²`-Lipschitz bound, with `K = 2`
    simp only [ex2Mix, exs_zero]
    have e := integral_exF_sub_sq (abs_exs_le hi.1 i.2) (s' := 0) (by norm_num) 0
    simp only [zero_mul, sub_zero] at e
    rw [e]
    have h := hs i hi
    have h0 := abs_nonneg (exs i i.2)
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 h 2
  · -- the `χ²`-differentiability, with the nonzero remainder `θ⁴`
    simp only [ex2Mix, exs_zero]
    rw [integral_exF_sub_sq (abs_exs_le hi.1 i.2) (abs_exs_le hi₀.1 i.2), exs_zero_left]
    have e : exs i i.2 - exβ i.2 - (i.1 - 0) = i.1 ^ 2 := by unfold exs; ring
    rw [e]
    have hθ : |i.1| < ε := lt_of_le_of_lt (hdev0 i) (lt_of_lt_of_le hd (min_le_left _ _))
    have h1 : i.1 ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ.le 2
    have h2 : i.1 ^ 2 ≤ (|i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdev0 i) 2
    have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow]
    nlinarith
  · -- `L₂`-continuity of the `θ`-scores
    simp only [ex2Mix, exs_zero, exF_zero]
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, count_real_singleton, one_smul]
    have hsi := abs_exs_le hi.1 i.2
    have h1 := exScore_sub_sq_le hsi 0
    have h2 := exScore_sub_sq_le hsi 1
    have h3 := hs i hi
    have h4 : 2 * (|i.1| + lipUnitDist (Measure.dirac i.2) (Measure.dirac 0)) < ε / 2 := by
      linarith
    have : 4 * exs i i.2 ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_abs (exs i i.2), abs_nonneg (exs i i.2)]
    nlinarith
  · -- `L₂`-continuity of the scores `B h`, uniformly in `h`
    simp only [ex2Mix, ex2B, exs_zero, exF_zero]
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_two, count_real_singleton, smul_eq_mul, one_mul]
    have h1 : |h i.2 - h 0| < ε := lt_of_le_of_lt (hdist i.2 h hh)
      (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hd)
    have : (h i.2 - h 0) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    linarith
  · -- the deviation is the norm distance
    simp only [one_mul, sub_zero, norm_lipUnitEmb_sub]
    rfl
  · -- `B*₀ℓ̇₀ = β = k₁/4` on the mixing laws
    simp only [integral_dirac, ex2Ker, exs_zero, exScore_zero]
    rw [integral_exSgn_mul_exF (s := 0) (by norm_num), exs_zero_left,
      integral_exSgn_mul_exF
        (by rw [abs_le]; constructor <;> linarith [exβ_nonneg i.2, exβ_le i.2])]
    show max 0 (min 1 i.2) / 4 - 0 = -(-1 / 4 * (max 0 (min 1 i.2) - max 0 (min 1 0)))
    have h0 : max 0 (min 1 (0 : ℝ)) = 0 := by norm_num
    rw [h0]; ring
  · -- `B*₀B₀h` is constant
    simp only [integral_dirac, ex2B, integral_const_mul,
      (ex2Ker_isDensityKernel (0, 0)).integral_eq_one]
    simp

end Examples

end ZEstimator

end EmpiricalProcess
