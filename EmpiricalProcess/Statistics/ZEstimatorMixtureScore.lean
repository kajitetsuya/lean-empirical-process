/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureModel
import EmpiricalProcess.Donsker.SmoothPartition

/-!
# Z-estimators: the score operator of the mixture model (Example 3.3.10)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.10 (pp. 422–427). In the mixture model `p_θ(x | η) = ∫ p_θ(x | z) dη(z)` the score
operator of the mixture part is `B h(x) = ∫ h(z) p(x | z) dη(z) / p(x | η)`
(`mixtureScoreOperator`), the conditional expectation of `h(Z)` given `X = x` when
`Z ~ η` and `X | Z = z ~ p(· | z) μ`. This file proves two groups of facts about `B` used on
pp. 424–427: the smoothness of `x ↦ Bh(x)` that gives the Donsker condition (3.3.11) through
Theorem 2.10.27 (p. 292), and the identification of `B` with a bounded operator between `L₂`
spaces, with the closure step of the efficient-information argument.

## Main results

* `hasDerivAt_mixtureScoreOperator`, `hasDerivAt_mixtureScoreOperator_cov`: **the
  `x`-derivative** (p. 424, "straightforward differentiation yields"). If
  `∂ₓ p(x | z) = p(x | z) s(x, z)` with `|p(x | z) s(x, z)|` bounded near `x₀` by an
  `η`-integrable function of `z`, `p(x₀ | η) > 0` and `h` is bounded measurable, then
  `∂ₓ Bh(x₀) = ∫ (h(z) − Bh(x₀)) s(x₀, z) p(x₀ | z) dη(z) / p(x₀ | η)
  = cov_{x₀}(h(Z), ∂ₓ log p(x₀ | Z))`, the covariance under the conditional law of `Z` given
  `X = x₀`.
* `mixtureScoreOperator_mem_Icc_of_pos`, `abs_integral_sub_mixtureScoreOperator_mul_le`: **the
  covariance bound** `|cov_x(h(Z), S)| ≤ (b − a) E_x|S|` for `a ≤ h ≤ b`. With `a = 0`,
  `b = 1` (the book's class `H`) it is `E_x|S|`; the book's form `‖h‖_∞ E_x|S|` is the case
  `a = 0`, `b = ‖h‖_∞` (nonnegative `h`); for a signed `h` it gives `2‖h‖_∞ E_x|S|`.
* The book's normal location kernel `p_θ(x | z) = φ((x − z)/θ)/θ`, in Lean through the variance
  `v = θ²` as `gaussianPDFReal z v x`, with `η` concentrated on `[−M, M]`:
  `hasDerivAt_mixtureScoreOperator_gaussian` (the derivative),
  `abs_deriv_mixtureScoreOperator_gaussian_le` (`|∂ₓBh(x)| ≤ (b − a)(|x| + M)/v`) and
  `abs_mixtureScoreOperator_gaussian_sub_le` (Lipschitz on `[−R, R]` with constant
  `(b − a)(R + M)/v`).
* `gaussianMixtureScoreClass v₁ M`: the functions `x ↦ B_{v,η}h(x)` over all `v ≥ v₁`, all
  mixing laws `η` concentrated on `[−M, M]` and all measurable `h : ℝ → [0, 1]`. On each unit
  cell `[k, k + 1)` its members are bounded and Lipschitz with constant
  `((M + 1)/v₁ + 1)(|k| + 2)` (`mem_jetClass_intCell_of_mem_gaussianMixtureScoreClass`), so
  **the class is `P`-Donsker** (`isDonskerL2_gaussianMixtureScoreClass`, Theorem 2.10.27 in the
  form of Example 2.10.28 with `d = 1`, `α = 1`) for every law `P` with
  `∑ₖ (|k| + 2) P[k, k + 1)^{1/2} < ∞`. A finite moment `E(2 + |X|)⁶ < ∞` implies this
  (`summable_intCellWeight_of_integrable`).
* `gaussianMixtureLaw`, `integrable_gaussianMixtureLaw_pow`,
  `isDonskerL2_gaussianMixtureScoreClass_gaussianMixtureLaw`: the true law `P₀ = P_{θ₀,η₀}` of
  the book's example (normal location mixture, `η₀` concentrated on a compact interval) has this
  moment, so **the mixture part of (3.3.11) holds in the book's example**: the scores
  `B_{θ,η}h`, `h ∈ H`, over all `θ` bounded away from `0` and all `η` on a fixed compact interval,
  form a `P₀`-Donsker class.
* `mixtureLaw`, `mixtureScoreL2`, `norm_mixtureScoreL2_le`: **`B` as a bounded operator
  `L₂(η) → L₂(P)` with norm at most `1`**, `P = p(· | η) μ`; `mixtureScoreL2_toLp_ae_eq`: it
  agrees `P`-almost everywhere with the pointwise `Bh` for every `h ∈ L₂(η)` (no measurability
  needed), bounded `h` included; `lintegral_sq_mixtureScoreOperator_le`:
  `∫ (Bh)² dP ≤ ∫ h² dη` for every measurable `h`, in `[0, ∞]`.
* **The closure step**: `norm_sq_le_two_mul_mixtureScoreL2`: for every `f ∈ L₂(η)` and
  `ℓ ∈ L₂(P)`, `‖ℓ − Bf‖² + ‖f‖² ≥ ‖ℓ‖²/2`, so the lower bound `I₀/2` for the efficient
  information, proved for bounded `h` in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`,
  holds on all of `L₂(η)`; `half_norm_sq_le_sub_inner_mixtureScoreL2`,
  `exists_half_norm_sq_le_sub_inner_mixtureScoreL2`: the gap
  `‖ℓ‖² − ⟪B(I + B*B)⁻¹B*ℓ, ℓ⟫` (the efficient information when `ℓ = ℓ̇₀`, p. 426) is at least
  `‖ℓ‖²/2`; `eq_zero_of_mixtureScoreL2_eq`: (3.3.12) with the concrete `B₀` has only the zero
  solution in `L₂(η₀)`, that is, `h = 0` `η₀`-almost surely (the first half of the book's last
  step on p. 427).

## Findings

* The `x`-smoothness of `Bh` needs no smoothness of `h`: the class over all measurable
  `h : ℝ → [0, 1]`, a superset of the book's `H` (the positive part of the unit ball of
  `C¹(𝒵)`), is Donsker; only a lower bound `θ² ≥ v₁ > 0` on the scale is used, no upper bound.
* As recorded in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`, the bound on p. 424 by a
  constant times `|x|` must read a constant times `1 + |x|`; the latter is what is used here.

## Deviations from the book

The Donsker class lives on `Fin 1 → ℝ` (the library's smooth-function classes are on `ℝ^d`);
`x` stands for `x 0`. The mixing laws are concentrated on `[−M, M]` (the book: "probability
measures on a fixed interval"); the book's restriction of `Θ` and `𝒵` to subsets of `(0, ∞)` is
not needed. The covariance `cov_x(h(Z), S)` is written as `E_x[(h(Z) − E_x h(Z)) S]`. The
`L₂(P ⊗ η)` norm of `ℓ − Ah`, `Ah(x, y) = Bh(x) + h(y)`, is represented in the Hilbert-space
form `‖ℓ − Bh‖² + ‖h‖²` (equal to it for mean-zero `ℓ` and `h`; the identity is proved for
bounded `h` in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`).

## Not formalized

The other parts of (3.3.11) (the class `{A_{θ,η}h}` on the product space, the `θ`-scores
`ℓ̇_{θ,η}` and the `L₂`-continuity condition) are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`. Not formalized:

Consistency. The compactness of `K` (on `C([−M, M])` instead of `C¹(𝒵)`) and the
Schur-complement passage are in `EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`
and `EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`; the pointwise reinsertion
on p. 427 and the asymptotic normality of `θ̂ₙ` are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`.
The derivative `Ψ̇₀` (omitted in the book) is `mixtureDerivCLM` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`, and the Fréchet differentiability for
the normal kernel is `frechetDirDiff_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Metric

open scoped NNReal ENNReal RealInnerProductSpace

section Derivative

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {η : Measure 𝒵}

/-- **The `x`-derivative of the mixture score** (Example 3.3.10, p. 424), quotient-rule form.
Let `x ↦ p(x | z)` have derivative `p'(x, z)` on `ball x₀ ε` for `η`-almost every `z`, with
`|p'(x, z)| ≤ b(z)` there for an `η`-integrable `b`, let `p(x₀ | ·)` be `η`-integrable,
`p(x₀ | η) > 0`, and `h` bounded and a.e. strongly measurable. Then `Bh` is differentiable at
`x₀` with derivative `(∫ h p'(x₀, ·) dη − Bh(x₀) ∫ p'(x₀, ·) dη) / p(x₀ | η)` (differentiation
under the integral sign in numerator and denominator). -/
theorem hasDerivAt_mixtureScoreOperator {p p' : ℝ → 𝒵 → ℝ} {x₀ ε : ℝ} (hε : 0 < ε)
    (hpm : ∀ x, AEStronglyMeasurable (p x) η) (hpi : Integrable (p x₀) η)
    (hp'm : AEStronglyMeasurable (p' x₀) η) {b : 𝒵 → ℝ} (hb : Integrable b η)
    (hbd : ∀ᵐ z ∂η, ∀ x ∈ ball x₀ ε, |p' x z| ≤ b z)
    (hd : ∀ᵐ z ∂η, ∀ x ∈ ball x₀ ε, HasDerivAt (fun x => p x z) (p' x z) x)
    (hpos : 0 < mixtureDensity p η x₀) {h : 𝒵 → ℝ} (hh : AEStronglyMeasurable h η) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    HasDerivAt (mixtureScoreOperator p η h)
      ((∫ z, h z * p' x₀ z ∂η - mixtureScoreOperator p η h x₀ * ∫ z, p' x₀ z ∂η) /
        mixtureDensity p η x₀) x₀ := by
  have hs := ball_mem_nhds x₀ hε
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := η) (F := fun x z => p x z)
    (F' := p') hs (Filter.Eventually.of_forall hpm) hpi hp'm
    (by simpa only [Real.norm_eq_abs] using hbd) hb hd
  have hN := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := η)
    (F := fun x z => h z * p x z) (F' := fun x z => h z * p' x z) (bound := fun z => |C| * b z)
    hs (Filter.Eventually.of_forall fun x => hh.mul (hpm x))
    (hpi.bdd_mul hh (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hC z)) (hh.mul hp'm)
    (by
      filter_upwards [hbd] with z hz x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ((hC z).trans (le_abs_self C)) (hz x hx) (abs_nonneg _) (abs_nonneg _))
    (hb.const_mul |C|)
    (by
      filter_upwards [hd] with z hz x hx
      exact (hz x hx).const_mul (h z))
  have := hN.2.div hD.2 hpos.ne'
  convert this using 1
  · funext y; rfl
  have hD0 : (∫ z, p x₀ z ∂η) ≠ 0 := hpos.ne'
  rw [mixtureScoreOperator, mixtureDensity]
  field_simp

/-- **The `x`-derivative as a conditional covariance** (Example 3.3.10, p. 424:
`∂/∂xᵢ B h(x) = cov_x(h(Z), ∂/∂xᵢ log p(x | Z))`). If `∂ₓ p(x | z) = p(x | z) s(x, z)`
(`s = ∂ₓ log p` where `p > 0`) with the domination of `hasDerivAt_mixtureScoreOperator`, then
`∂ₓ Bh(x₀) = ∫ (h(z) − Bh(x₀)) s(x₀, z) p(x₀ | z) dη(z) / p(x₀ | η)`, the covariance of `h(Z)`
and `s(x₀, Z)` under the conditional law `p(x₀ | z) dη(z) / p(x₀ | η)` of `Z` given `X = x₀`. -/
theorem hasDerivAt_mixtureScoreOperator_cov {p s : ℝ → 𝒵 → ℝ} {x₀ ε : ℝ} (hε : 0 < ε)
    (hpm : ∀ x, AEStronglyMeasurable (p x) η) (hpi : Integrable (p x₀) η)
    (hsm : AEStronglyMeasurable (fun z => p x₀ z * s x₀ z) η) {b : 𝒵 → ℝ}
    (hb : Integrable b η) (hbd : ∀ᵐ z ∂η, ∀ x ∈ ball x₀ ε, |p x z * s x z| ≤ b z)
    (hd : ∀ᵐ z ∂η, ∀ x ∈ ball x₀ ε, HasDerivAt (fun x => p x z) (p x z * s x z) x)
    (hpos : 0 < mixtureDensity p η x₀) {h : 𝒵 → ℝ} (hh : AEStronglyMeasurable h η) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    HasDerivAt (mixtureScoreOperator p η h)
      ((∫ z, (h z - mixtureScoreOperator p η h x₀) * (s x₀ z * p x₀ z) ∂η) /
        mixtureDensity p η x₀) x₀ := by
  have hD := hasDerivAt_mixtureScoreOperator (p' := fun x z => p x z * s x z) hε hpm hpi hsm hb
    hbd hd hpos hh hC
  convert hD using 2
  have hi : Integrable (fun z => p x₀ z * s x₀ z) η := hb.mono' hsm (by
    filter_upwards [hbd] with z hz
    simpa only [Real.norm_eq_abs] using hz x₀ (mem_ball_self hε))
  have hhi : Integrable (fun z => h z * (p x₀ z * s x₀ z)) η := hi.bdd_mul hh
    (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z)
  rw [← integral_const_mul, ← integral_sub hhi (hi.const_mul _)]
  congr 1
  funext z
  ring

end Derivative

section Bound

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒵] {η : Measure 𝒵} {p : 𝒳 → 𝒵 → ℝ}

/-- `Bh(x)` lies in `[a, b]` when `h` does, `p(x | ·)` is `η`-integrable and `p(x | η) > 0`
(a conditional expectation; compare `mixtureScoreOperator_mem_Icc`, which needs no positivity
but only covers `[0, 1]`). -/
theorem mixtureScoreOperator_mem_Icc_of_pos {x : 𝒳} (hp : ∀ z, 0 ≤ p x z)
    (hpi : Integrable (p x) η) (hpos : 0 < mixtureDensity p η x) {h : 𝒵 → ℝ}
    (hh : AEStronglyMeasurable h η) {a b : ℝ} (hab : ∀ z, h z ∈ Icc a b) :
    mixtureScoreOperator p η h x ∈ Icc a b := by
  have hhi : Integrable (fun z => h z * p x z) η := hpi.bdd_mul hh
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hab z).1 (hab z).2)
  have hD : mixtureDensity p η x = ∫ z, p x z ∂η := rfl
  rw [mixtureScoreOperator, ← hD, mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos, hD,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono (hpi.const_mul a) hhi fun z => mul_le_mul_of_nonneg_right (hab z).1 (hp z)
  · exact integral_mono hhi (hpi.const_mul b) fun z => mul_le_mul_of_nonneg_right (hab z).2 (hp z)

/-- **The covariance bound** (Example 3.3.10, p. 424, corrected for signed `h`): for
`a ≤ h ≤ b`, `|∫ (h − Bh(x)) s p(x | ·) dη| ≤ (b − a) ∫ |s| p(x | ·) dη`, that is,
`|cov_x(h(Z), S)| ≤ (b − a) E_x|S|` after division by `p(x | η)`. With `a = 0`, `b = 1` (the
book's class `H`) the bound is `E_x|S|`; the book's form `‖h‖_∞ E_x|S|` is the case `a = 0`,
`b = ‖h‖_∞`, valid for nonnegative `h`; for `|h| ≤ C` the bound is `2C E_x|S|`. -/
theorem abs_integral_sub_mixtureScoreOperator_mul_le {x : 𝒳} (hp : ∀ z, 0 ≤ p x z)
    (hpi : Integrable (p x) η) (hpos : 0 < mixtureDensity p η x) {h : 𝒵 → ℝ}
    (hh : AEStronglyMeasurable h η) {a b : ℝ} (hab : ∀ z, h z ∈ Icc a b) {s : 𝒵 → ℝ}
    (hsi : Integrable (fun z => s z * p x z) η) :
    |∫ z, (h z - mixtureScoreOperator p η h x) * (s z * p x z) ∂η| ≤
      (b - a) * ∫ z, |s z| * p x z ∂η := by
  have hB := mixtureScoreOperator_mem_Icc_of_pos hp hpi hpos hh hab
  have hdiff : ∀ z, |h z - mixtureScoreOperator p η h x| ≤ b - a := fun z => by
    rw [abs_le]; constructor <;> linarith [(hab z).1, (hab z).2, hB.1, hB.2]
  have habs : Integrable (fun z => |s z| * p x z) η := by
    refine hsi.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp z)]
  calc |∫ z, (h z - mixtureScoreOperator p η h x) * (s z * p x z) ∂η|
      ≤ ∫ z, |(h z - mixtureScoreOperator p η h x) * (s z * p x z)| ∂η :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (b - a) * (|s z| * p x z) ∂η := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
          (habs.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (hp z)]
        exact mul_le_mul_of_nonneg_right (hdiff z) (mul_nonneg (abs_nonneg _) (hp z))
    _ = (b - a) * ∫ z, |s z| * p x z ∂η := integral_const_mul _ _

end Bound

section Gaussian

/-- The normal density is at most `(2πv)^{−1/2}`. -/
private theorem gaussianPDFReal_le_inv_sqrt (z : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal z v x ≤ (√(2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (x - z) ^ 2 / (2 * v) := by positivity
  rw [neg_div]; linarith

/-- `∂ₓ φ_{z,v}(x) = φ_{z,v}(x) · (−(x − z)/v)`. -/
private theorem hasDerivAt_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (z x : ℝ) :
    HasDerivAt (fun x => gaussianPDFReal z v x) (gaussianPDFReal z v x * (-(x - z) / v)) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun y => -(y - z) ^ 2 / (2 * (v : ℝ))) (-(x - z) / v) x := by
    have := (((hasDerivAt_id' x).sub_const z).pow 2).neg.div_const (2 * (v : ℝ))
    convert this using 1
    field_simp
    ring
  have e : (fun x => gaussianPDFReal z v x) =
      fun y => (√(2 * Real.pi * v))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * (v : ℝ))) := by
    funext y; rw [gaussianPDFReal_def]
  rw [e]
  convert h1.exp.const_mul (√(2 * Real.pi * v))⁻¹ using 1
  simp only [gaussianPDFReal_def]
  ring

variable {v : ℝ≥0} {η : Measure ℝ} [IsProbabilityMeasure η] {M : ℝ}

/-- Measurability of the normal density in its mean. -/
private theorem measurable_gaussianPDFReal_left (v : ℝ≥0) (x : ℝ) :
    Measurable fun z => gaussianPDFReal z v x := by
  simp only [gaussianPDFReal_def]; fun_prop

/-- The normal density is bounded, hence integrable in its mean against a probability. -/
private theorem integrable_gaussianPDFReal_left (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => gaussianPDFReal z v x) η :=
  (integrable_const (√(2 * Real.pi * v))⁻¹).mono'
    (measurable_gaussianPDFReal_left v x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_inv_sqrt z v x)

/-- The normal location mixture density is positive everywhere, for every mixing probability. -/
theorem mixtureDensity_gaussianPDFReal_pos (hv : v ≠ 0) (x : ℝ) :
    0 < mixtureDensity (fun x z => gaussianPDFReal z v x) η x := by
  rw [mixtureDensity, integral_pos_iff_support_of_nonneg
    (fun z => gaussianPDFReal_nonneg z v x) (integrable_gaussianPDFReal_left v x)]
  have : Function.support (fun z => gaussianPDFReal z v x) = univ :=
    Function.support_eq_univ fun z => (gaussianPDFReal_pos z v x hv).ne'
  rw [this, measure_univ]
  exact one_pos

/-- **The `x`-derivative for the normal location kernel** (Example 3.3.10, p. 424). For
`p(x | z) = φ_{z,v}(x)` (variance `v = θ²`), `η` concentrated on `[−M, M]` and bounded measurable
`h`, `∂ₓ Bh(x₀) = ∫ (h(z) − Bh(x₀)) (−(x₀ − z)/v) φ_{z,v}(x₀) dη(z) / p(x₀ | η)`. -/
theorem hasDerivAt_mixtureScoreOperator_gaussian (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M)
    {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) (x₀ : ℝ) :
    HasDerivAt (mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h)
      ((∫ z, (h z - mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h x₀) *
          (-(x₀ - z) / v * gaussianPDFReal z v x₀) ∂η) /
        mixtureDensity (fun x z => gaussianPDFReal z v x) η x₀) x₀ := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  refine hasDerivAt_mixtureScoreOperator_cov (s := fun x z => -(x - z) / v) one_pos
    (fun x => (measurable_gaussianPDFReal_left v x).aestronglyMeasurable)
    (integrable_gaussianPDFReal_left v x₀)
    (((measurable_gaussianPDFReal_left v x₀).mul (by fun_prop)).aestronglyMeasurable)
    (b := fun _ => (√(2 * Real.pi * v))⁻¹ * ((|x₀| + 1 + M) / v)) (integrable_const _) ?_
    (Filter.Eventually.of_forall fun z x _ => hasDerivAt_gaussianPDFReal hv z x)
    (mixtureDensity_gaussianPDFReal_pos hv x₀) hh.aestronglyMeasurable hC
  filter_upwards [hη] with z hz x hx
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hx' : |x| ≤ |x₀| + 1 := by
    have := mem_ball.1 hx
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub x x₀]
  refine mul_le_mul (gaussianPDFReal_le_inv_sqrt z v x)
    ((abs_deriv_log_gaussianPDFReal_le hvpos hz).trans ?_) (abs_nonneg _) (by positivity)
  gcongr

/-- The `x`-score times the normal density is bounded in `z` on `[−M, M]`, hence integrable. -/
private theorem integrable_gaussianScore_left (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M) (x₀ : ℝ) :
    Integrable (fun z => -(x₀ - z) / v * gaussianPDFReal z v x₀) η := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  refine (integrable_const ((|x₀| + M) / v * (√(2 * Real.pi * v))⁻¹)).mono'
    ((Measurable.mul (by fun_prop) (measurable_gaussianPDFReal_left v x₀)).aestronglyMeasurable)
    ?_
  filter_upwards [hη] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul (abs_deriv_log_gaussianPDFReal_le hvpos hz)
    (gaussianPDFReal_le_inv_sqrt z v x₀) (gaussianPDFReal_nonneg _ _ _)
    (div_nonneg (by linarith [abs_nonneg z, abs_nonneg x₀]) hvpos.le)

/-- **The derivative bound for the normal kernel** (Example 3.3.10, p. 424): for `a ≤ h ≤ b` and
`η` concentrated on `[−M, M]`, `|∂ₓ Bh(x₀)| ≤ (b − a)(|x₀| + M)/v`, a constant times `1 + |x₀|`
(the book: a constant times `|x|`, see `abs_deriv_log_gaussianPDFReal_le`). -/
theorem abs_deriv_mixtureScoreOperator_gaussian_le (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M)
    {h : ℝ → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ z, h z ∈ Icc a b) (x₀ : ℝ) :
    |(∫ z, (h z - mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h x₀) *
          (-(x₀ - z) / v * gaussianPDFReal z v x₀) ∂η) /
        mixtureDensity (fun x z => gaussianPDFReal z v x) η x₀| ≤
      (b - a) * ((|x₀| + M) / v) := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hD := mixtureDensity_gaussianPDFReal_pos (η := η) hv x₀
  have hpi := integrable_gaussianPDFReal_left (η := η) v x₀
  have hsi := integrable_gaussianScore_left hv hη x₀
  have hab0 : a ≤ b := ((hab 0).1).trans (hab 0).2
  have h1 := abs_integral_sub_mixtureScoreOperator_mul_le (p := fun x z => gaussianPDFReal z v x)
    (fun z => gaussianPDFReal_nonneg z v x₀) hpi hD hh.aestronglyMeasurable hab hsi
  have h2 : ∫ z, |-(x₀ - z) / v| * gaussianPDFReal z v x₀ ∂η ≤
      (|x₀| + M) / v * mixtureDensity (fun x z => gaussianPDFReal z v x) η x₀ := by
    rw [mixtureDensity, ← integral_const_mul]
    refine integral_mono_ae ?_ (hpi.const_mul _) ?_
    · refine hsi.norm.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg z v x₀)]
    · filter_upwards [hη] with z hz
      exact mul_le_mul_of_nonneg_right (abs_deriv_log_gaussianPDFReal_le hvpos hz)
        (gaussianPDFReal_nonneg z v x₀)
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  calc _ ≤ (b - a) * ∫ z, |-(x₀ - z) / v| * gaussianPDFReal z v x₀ ∂η := h1
    _ ≤ (b - a) * ((|x₀| + M) / v * mixtureDensity (fun x z => gaussianPDFReal z v x) η x₀) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = _ := by ring

/-- **Lipschitz bound** for the normal kernel: on `[−R, R]`,
`|Bh(y) − Bh(x)| ≤ (b − a)((R + M)/v)|y − x|` (mean value theorem). -/
theorem abs_mixtureScoreOperator_gaussian_sub_le (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M)
    {h : ℝ → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ z, h z ∈ Icc a b) {R x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h y -
        mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h x| ≤
      (b - a) * ((R + M) / v) * |y - x| := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hab0 : a ≤ b := ((hab 0).1).trans (hab 0).2
  have hC : ∀ z, |h z| ≤ max |a| |b| := fun z => abs_le_max_abs_abs (hab z).1 (hab z).2
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h) (s := Icc (-R) R)
    (C := (b - a) * ((R + M) / v))
    (f' := fun t => (∫ z, (h z - mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h t) *
          (-(t - z) / v * gaussianPDFReal z v t) ∂η) /
        mixtureDensity (fun x z => gaussianPDFReal z v x) η t)
    (fun t _ => (hasDerivAt_mixtureScoreOperator_gaussian hv hη hh hC t).hasDerivWithinAt)
    (fun t ht => ?_) (convex_Icc _ _) (abs_le.1 hx) (abs_le.1 hy)
  · simpa only [Real.norm_eq_abs] using this
  rw [Real.norm_eq_abs]
  refine (abs_deriv_mixtureScoreOperator_gaussian_le hv hη hh hab t).trans ?_
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hvpos.le) (sub_nonneg.2 hab0)
  linarith [abs_le.2 ⟨ht.1, ht.2⟩]

end Gaussian

section Donsker

/-- **The mixture scores of the normal location model** (Example 3.3.10, pp. 423–424): the
functions `x ↦ B_{v,η}h(x 0)` on `Fin 1 → ℝ` with `B_{v,η}` the score operator of the kernel
`φ_{z,v}`, over all variances `v ≥ v₁`, all probabilities `η` concentrated on `[−M, M]` and all
measurable `h : ℝ → [0, 1]`. The book's class `H` (the positive part of the unit ball of `C¹`)
consists of such `h`. -/
def gaussianMixtureScoreClass (v₁ M : ℝ) : Set ((Fin 1 → ℝ) → ℝ) :=
  {f | ∃ v : ℝ≥0, v₁ ≤ v ∧ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ (∀ᵐ z ∂η, |z| ≤ M) ∧
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ z, h z ∈ Icc (0 : ℝ) 1) ∧
      f = fun x => mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h (x 0)}

/-- **Smoothness on the unit cells**: every member of `gaussianMixtureScoreClass v₁ M` lies, on
the cell `[zⱼ, zⱼ + 1)`, in the jet class of order `α = 1` (bounded by `Kⱼ` and Lipschitz with
constant `Kⱼ`) with `Kⱼ = ((M + 1)/v₁ + 1)(|zⱼ| + 2)`. Proof: `0 ≤ Bh ≤ 1` and
`abs_mixtureScoreOperator_gaussian_sub_le` with `R = |zⱼ| + 1`. -/
theorem mem_jetClass_intCell_of_mem_gaussianMixtureScoreClass {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (hM : 0 ≤ M) {f : (Fin 1 → ℝ) → ℝ} (hf : f ∈ gaussianMixtureScoreClass v₁ M) (j : ℕ) :
    f ∈ jetClass (intCell j) 0 1 (((M + 1) / v₁ + 1) * intCellWeight j)
      (((M + 1) / v₁ + 1) * intCellWeight j) := by
  obtain ⟨v, hv1, η, hη, hηM, h, hh, h01, rfl⟩ := hf
  have hvpos : (0 : ℝ) < v := hv₁.trans_le hv1
  have hv : v ≠ 0 := fun h0 => by simp [h0] at hvpos
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ) with hz
  set K : ℝ := (M + 1) / v₁ + 1 with hK
  have hW : intCellWeight j = |z| + 2 := rfl
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (M + 1) / v₁ := by positivity
    linarith
  have hcell : ∀ x ∈ intCell j, |x 0| ≤ |z| + 1 := by
    intro x hx
    have hx' : z ≤ x 0 ∧ x 0 < z + 1 := hx
    rw [abs_le]; constructor <;> cases abs_cases z <;> linarith
  refine ⟨fun _ _ x => mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h (x 0),
    fun x _ => rfl, ?_, ?_⟩
  · intro n _ c x _
    have h1 := mixtureScoreOperator_mem_Icc (fun x z => gaussianPDFReal_nonneg z v x) η h01 (x 0)
    rw [abs_le, hW]
    constructor <;> nlinarith [h1.1, h1.2, abs_nonneg z]
  · intro k hk a x hx y hy
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [jetTaylor, Nat.sub_self, zero_add, Finset.sum_range_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.prod_univ_zero,
      Finset.sum_singleton, Nat.cast_zero, sub_zero, Real.rpow_one]
    have hL := abs_mixtureScoreOperator_gaussian_sub_le hv hηM hh h01 (hcell x hx) (hcell y hy)
    have hn : |y 0 - x 0| ≤ ‖y - x‖ := by
      have := norm_le_pi_norm (y - x) 0
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have hc1 : (|z| + 1 + M) / v ≤ (|z| + 1 + M) / v₁ :=
      div_le_div_of_nonneg_left (by positivity) hv₁ hv1
    have hc2 : (|z| + 1 + M) / v₁ ≤ K * (|z| + 2) := by
      have e1 : |z| + 1 + M ≤ (M + 1) * (|z| + 2) := by nlinarith [abs_nonneg z]
      calc (|z| + 1 + M) / v₁ ≤ (M + 1) * (|z| + 2) / v₁ :=
            div_le_div_of_nonneg_right e1 hv₁.le
        _ = (M + 1) / v₁ * (|z| + 2) := by ring
        _ ≤ K * (|z| + 2) := by
            gcongr
            linarith
    rw [hW]
    calc _ ≤ (1 - 0) * ((|z| + 1 + M) / v) * |y 0 - x 0| := hL
      _ ≤ K * (|z| + 2) * ‖y - x‖ := by
          rw [sub_zero, one_mul]
          exact mul_le_mul (hc1.trans hc2) hn (abs_nonneg _) (by positivity)

/-- The unit cells are measurable. -/
private theorem intCell_measurableSet (j : ℕ) : MeasurableSet (intCell j) :=
  measurableSet_Ico.preimage (measurable_pi_apply 0)

/-- The unit cells are pairwise disjoint. -/
private theorem intCell_pairwise_disjoint : Pairwise (Function.onFun Disjoint intCell) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  rw [mem_intCell_iff] at hi hj
  exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)

/-- The unit cells cover `Fin 1 → ℝ`. -/
private theorem intCell_iUnion : ⋃ j, intCell j = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨Equiv.intEquivNat ⌊x 0⌋, ?_⟩
  rw [mem_intCell_iff, Equiv.symm_apply_apply]

/-- The unit cells are preconnected. -/
private theorem intCell_isPreconnected (j : ℕ) : IsPreconnected (intCell j) :=
  Convex.isPreconnected ((convex_Ico _ _).is_linear_preimage (f := fun x : Fin 1 → ℝ => x 0)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear)

/-- The unit cell `[zⱼ, zⱼ + 1)` lies in the box `zⱼ + [−1, 1]`. -/
private theorem intCell_subset_box (j : ℕ) : ∀ x ∈ intCell j, ∀ i,
    |x i - (fun _ : Fin 1 => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) i| ≤ 1 := by
  intro x hx i
  rw [Fin.fin_one_eq_zero i]
  have hx' := hx
  simp only [intCell, mem_preimage, mem_Ico] at hx'
  rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]

/-- **The mixture scores are Donsker** (Example 3.3.10, p. 424: "Theorem 2.10.27 implies that
(3.3.11) is satisfied", mixture part). For every law `P` on `Fin 1 → ℝ` with
`∑ⱼ (|zⱼ| + 2) P[zⱼ, zⱼ + 1)^{1/2} < ∞`, `v₁ > 0` and `M ≥ 0`, the class
`gaussianMixtureScoreClass v₁ M` satisfies `IsDonskerL2 P`. Proof: Theorem 2.10.27 in the form of
Example 2.10.28 (`isDonskerL2_jetPartition`, `d = 1`, `α = 1 > d/2`) with the unit cells and
`mem_jetClass_intCell_of_mem_gaussianMixtureScoreClass`. -/
theorem isDonskerL2_gaussianMixtureScoreClass (P : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure P]
    {v₁ M : ℝ} (hv₁ : 0 < v₁) (hM : 0 ≤ M)
    (hP : Summable fun j => intCellWeight j * √(P (intCell j)).toReal) :
    IsDonskerL2 P (gaussianMixtureScoreClass v₁ M) := by
  refine isDonskerL2_jetPartition P (X := intCell) intCell_measurableSet intCell_pairwise_disjoint
    intCell_iUnion intCell_isPreconnected
    (c := fun j _ => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) zero_le_one intCell_subset_box
    (m := 0) (α := 1) (by norm_num) (by norm_num)
    (M := fun j => ((M + 1) / v₁ + 1) * intCellWeight j)
    (fun j => by simp only [intCellWeight]; positivity) ?_ ?_
    (fun f hf j => mem_jetClass_intCell_of_mem_gaussianMixtureScoreClass hv₁ hM hf j)
  · simpa only [mul_assoc] using hP.mul_left ((M + 1) / v₁ + 1)
  · rintro f ⟨v, hv1, η, hη, -, h, hh, -, rfl⟩
    have hv : v ≠ 0 := fun h0 => by
      have := hv₁.trans_le hv1
      simp [h0] at this
    exact ((isDensityKernel_gaussianPDFReal hv).measurable_mixtureScoreOperator (η := η)
      hh).comp (measurable_pi_apply 0)

/-- **A sixth moment gives the tail condition**: if `E(2 + |X|)⁶ < ∞` under `P`, then
`∑ⱼ (|zⱼ| + 2) P[zⱼ, zⱼ + 1)^{1/2} < ∞`. Proof: by Markov's inequality
`P[z, z + 1) ≤ E(2 + |X|)⁶/(|z| + 1)⁶`, so the terms are at most
`2 (E(2 + |X|)⁶)^{1/2}/|z + 1/2|²`, which is summable over `z ∈ ℤ`. -/
theorem summable_intCellWeight_of_integrable (P : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure P]
    (hm : Integrable (fun x => (2 + |x 0|) ^ 6) P) :
    Summable fun j => intCellWeight j * √(P (intCell j)).toReal := by
  set m : ℝ := ∫ x, (2 + |x 0|) ^ 6 ∂P with hmdef
  have hm0 : 0 ≤ m := integral_nonneg fun x => by positivity
  set u : ℤ → ℝ := fun n => 1 / |(n : ℝ) + 1 / 2| ^ (2 : ℝ) with hu
  have hus : Summable u := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  have hus' : Summable fun j : ℕ => 2 * √m * u (Equiv.intEquivNat.symm j) :=
    ((Equiv.summable_iff Equiv.intEquivNat.symm).2 hus).mul_left (2 * √m)
  refine Summable.of_nonneg_of_le (fun j => by simp only [intCellWeight]; positivity)
    (fun j => ?_) hus'
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ) with hz
  set t : ℝ := |z| + 1 with ht
  have ht1 : 1 ≤ t := by have := abs_nonneg z; linarith
  have htpos : 0 < t := by linarith
  have hsub : intCell j ⊆ {x | t ^ 6 ≤ (2 + |x 0|) ^ 6} := by
    intro x hx
    have hx' : z ≤ x 0 ∧ x 0 < z + 1 := hx
    have : t ≤ 2 + |x 0| := by
      rw [ht]; cases abs_cases z <;> cases abs_cases (x 0) <;> linarith
    exact pow_le_pow_left₀ htpos.le this 6
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => by
    simp only [Pi.zero_apply]; positivity) hm (t ^ 6)
  have hP : (P (intCell j)).toReal ≤ m / t ^ 6 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ hmk
    gcongr
    exact measureReal_mono hsub
  have hsq : √(P (intCell j)).toReal ≤ √m / t ^ 3 := by
    calc √(P (intCell j)).toReal ≤ √(m / t ^ 6) := Real.sqrt_le_sqrt hP
      _ = √m / t ^ 3 := by
          rw [Real.sqrt_div hm0, show t ^ 6 = (t ^ 3) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have habs : 0 < |z + 1 / 2| := by
    refine abs_pos.2 fun h0 => ?_
    have h2 : (2 : ℝ) * (Equiv.intEquivNat.symm j : ℤ) + 1 = 0 := by rw [← hz]; linarith
    have h3 : (2 : ℤ) * (Equiv.intEquivNat.symm j : ℤ) + 1 = 0 := by exact_mod_cast h2
    omega
  have hzt : |z + 1 / 2| ≤ t := by
    rw [ht]; cases abs_cases z <;> cases abs_cases (z + 1 / 2) <;> linarith
  have hut : 1 / t ^ 2 ≤ u (Equiv.intEquivNat.symm j) := by
    simp only [hu, ← hz]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact one_div_le_one_div_of_le (pow_pos habs 2) (pow_le_pow_left₀ habs.le hzt 2)
  have hW : intCellWeight j = t + 1 := by simp only [intCellWeight, ht, ← hz]; ring
  rw [hW]
  calc (t + 1) * √(P (intCell j)).toReal ≤ (t + 1) * (√m / t ^ 3) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 2 * √m * (1 / t ^ 2) := by
        rw [div_eq_mul_inv, one_div, show t ^ 3 = t ^ 2 * t by ring, mul_inv]
        have h1 : (t + 1) * t⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ htpos]; linarith
        have : 0 ≤ √m * (t ^ 2)⁻¹ := by positivity
        calc (t + 1) * (√m * ((t ^ 2)⁻¹ * t⁻¹)) = ((t + 1) * t⁻¹) * (√m * (t ^ 2)⁻¹) := by ring
          _ ≤ 2 * (√m * (t ^ 2)⁻¹) := mul_le_mul_of_nonneg_right h1 this
          _ = _ := by ring
    _ ≤ 2 * √m * u (Equiv.intEquivNat.symm j) :=
        mul_le_mul_of_nonneg_left hut (by positivity)

/-- `isDonskerL2_gaussianMixtureScoreClass` under the moment condition `E(2 + |X|)⁶ < ∞`. -/
theorem isDonskerL2_gaussianMixtureScoreClass_of_integrable (P : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure P] {v₁ M : ℝ} (hv₁ : 0 < v₁) (hM : 0 ≤ M)
    (hm : Integrable (fun x => (2 + |x 0|) ^ 6) P) :
    IsDonskerL2 P (gaussianMixtureScoreClass v₁ M) :=
  isDonskerL2_gaussianMixtureScoreClass P hv₁ hM (summable_intCellWeight_of_integrable P hm)

/-- **The law of the observation `X` in the normal location mixture** (Example 3.3.10, p. 422):
density `p(x | η) = ∫ φ_{z,v}(x) dη(z)` with respect to Lebesgue measure, transported to
`Fin 1 → ℝ`. -/
noncomputable def gaussianMixtureLaw (v : ℝ≥0) (η : Measure ℝ) : Measure (Fin 1 → ℝ) :=
  ((volume : Measure ℝ).withDensity fun x =>
    ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η x)).map fun t _ => t

/-- The normal location mixture law is a probability for `v ≠ 0`. -/
instance isProbabilityMeasure_gaussianMixtureLaw (v : ℝ≥0) [hv : Fact (v ≠ 0)] (η : Measure ℝ)
    [IsProbabilityMeasure η] : IsProbabilityMeasure (gaussianMixtureLaw v η) := by
  have hp := isDensityKernel_gaussianPDFReal hv.out
  refine ⟨?_⟩
  rw [gaussianMixtureLaw, Measure.map_apply measurable_const_fun_fin_one MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp.integrable_mixtureDensity (η := η))
      (Filter.Eventually.of_forall fun x => hp.mixtureDensity_nonneg x),
    hp.integral_mixtureDensity, ENNReal.ofReal_one]

/-- **The normal location mixture has a finite sixth moment** when `η` is concentrated on
`[−M, M]`: `E(2 + |X|)⁶ < ∞`. Proof: Tonelli's theorem and, for each `|z| ≤ M`,
`E(2 + |z + e|)⁶ ≤ E(2 + M + |e|)⁶ < ∞` for `e ~ N(0, v)`. -/
theorem integrable_gaussianMixtureLaw_pow (v : ℝ≥0) [hv : Fact (v ≠ 0)] {η : Measure ℝ}
    [IsProbabilityMeasure η] {M : ℝ} (hη : ∀ᵐ z ∂η, |z| ≤ M) :
    Integrable (fun x => (2 + |x 0|) ^ 6) (gaussianMixtureLaw v η) := by
  obtain ⟨z₀, hz₀⟩ := hη.exists
  have hM : 0 ≤ M := (abs_nonneg z₀).trans hz₀
  have hfm : Measurable fun t : ℝ => ENNReal.ofReal ((2 + |t|) ^ 6) := by fun_prop
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop),
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; positivity)).2 ?_⟩
  -- the bound for one Gaussian component
  set B : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal ((2 + M + |s|) ^ 6) ∂gaussianReal 0 v with hB
  have hBt : B < ⊤ := by
    have h6 : MemLp (fun s : ℝ => s) (6 : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal 6
    have h1 : MemLp (fun s : ℝ => 2 + M + ‖s‖) ((6 : ℕ) : ℝ≥0∞) (gaussianReal 0 v) := by
      have := (memLp_const (2 + M)).add h6.norm
      simp only [ENNReal.coe_ofNat] at this
      exact this
    have h2 := h1.integrable_norm_pow (by norm_num)
    refine (h2.congr (Filter.Eventually.of_forall fun s => ?_)).lintegral_lt_top
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hinner : ∀ z, |z| ≤ M → ∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) *
      ENNReal.ofReal ((2 + |t|) ^ 6) ≤ B := by
    intro z hz
    have e1 : ∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) * ENNReal.ofReal ((2 + |t|) ^ 6) =
        ∫⁻ t, ENNReal.ofReal ((2 + |t|) ^ 6) ∂gaussianReal z v := by
      rw [gaussianReal_of_var_ne_zero z hv.out,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF z v) hfm]
      rfl
    have e2 : gaussianReal z v = (gaussianReal 0 v).map (· + z) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [e1, e2, lintegral_map hfm (measurable_add_const z)]
    refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    have := abs_add_le s z
    linarith
  have hD : ∀ t, ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η t) =
      ∫⁻ z, ENNReal.ofReal (gaussianPDFReal z v t) ∂η := fun t =>
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left v t)
      (Filter.Eventually.of_forall fun z => gaussianPDFReal_nonneg z v t)
  have hDm : Measurable fun t =>
      ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η t) :=
    ((isDensityKernel_gaussianPDFReal hv.out).measurable_mixtureDensity (η := η)).ennreal_ofReal
  have hjm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (gaussianPDFReal q.2 v q.1) * ENNReal.ofReal ((2 + |q.1|) ^ 6) := by
    simp only [gaussianPDFReal_def]; fun_prop
  have hfm' : Measurable fun x : Fin 1 → ℝ => ENNReal.ofReal ((2 + |x 0|) ^ 6) :=
    hfm.comp (measurable_pi_apply 0)
  rw [gaussianMixtureLaw, lintegral_map hfm' measurable_const_fun_fin_one]
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul _ hDm hfm]
  simp only [Pi.mul_apply, hD]
  simp_rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  calc ∫⁻ z, (∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) * ENNReal.ofReal ((2 + |t|) ^ 6)) ∂η
      ≤ ∫⁻ _z, B ∂η := by
        refine lintegral_mono_ae ?_
        filter_upwards [hη] with z hz
        exact hinner z hz
    _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]; exact hBt

/-- **(3.3.11), mixture part, in the book's example** (Example 3.3.10, p. 424): for the true law
`P₀` of the normal location mixture with `v₀ = θ₀² ≠ 0` and `η₀` concentrated on `[−M₀, M₀]`, the
mixture scores `B_{θ,η}h`, over all `θ² ≥ v₁ > 0`, all `η` concentrated on `[−M, M]` and all
measurable `h : ℝ → [0, 1]` (in particular all `h ∈ H`), form a `P₀`-Donsker class. -/
theorem isDonskerL2_gaussianMixtureScoreClass_gaussianMixtureLaw (v₀ : ℝ≥0) [Fact (v₀ ≠ 0)]
    {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {M₀ : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M₀) {v₁ M : ℝ}
    (hv₁ : 0 < v₁) (hM : 0 ≤ M) :
    IsDonskerL2 (gaussianMixtureLaw v₀ η₀) (gaussianMixtureScoreClass v₁ M) :=
  isDonskerL2_gaussianMixtureScoreClass_of_integrable _ hv₁ hM
    (integrable_gaussianMixtureLaw_pow v₀ hη₀)

instance : Fact ((1 : ℝ≥0) ≠ 0) := ⟨one_ne_zero⟩

/-- **Non-vacuity** of `isDonskerL2_gaussianMixtureScoreClass` with a law of unbounded support,
`P = ∑ₖ 2^{−k−1} δₖ`, where the tail condition is `summable_intCellWeight`. -/
example : IsDonskerL2 geometricPointMassesLine (gaussianMixtureScoreClass 1 1) :=
  isDonskerL2_gaussianMixtureScoreClass _ one_pos zero_le_one summable_intCellWeight

/-- The mixing law `(δ₋₁ + δ₁)/2`. -/
private noncomputable def twoPointMixing : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure twoPointMixing :=
  ⟨by
    simp only [twoPointMixing, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- **Non-vacuity**: a genuine member of `gaussianMixtureScoreClass 1 1`, the score `Bh` of the
two-point normal mixture `(N(−1, 1) + N(1, 1))/2` with `h = 1_{[0, ∞)}` (not continuous, so not
in the book's `H`). -/
example : (fun x : Fin 1 → ℝ => mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x)
    twoPointMixing ((Ici (0 : ℝ)).indicator 1) (x 0)) ∈ gaussianMixtureScoreClass 1 1 := by
  refine ⟨1, by simp, twoPointMixing, inferInstance, ?_, (Ici (0 : ℝ)).indicator 1,
    measurable_const.indicator measurableSet_Ici, fun z => ?_, rfl⟩
  · rw [ae_iff]
    have hm : MeasurableSet {z : ℝ | ¬ |z| ≤ 1} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    simp only [twoPointMixing, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ hm, smul_eq_mul]
    simp
  · by_cases hz : z ∈ Ici (0 : ℝ) <;> simp [hz]

/-- The mixing law `(δ₋₁ + δ₁)/2` is concentrated on `[−1, 1]`. -/
private theorem ae_abs_le_one_twoPointMixing : ∀ᵐ z ∂twoPointMixing, |z| ≤ 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {z : ℝ | ¬ |z| ≤ 1} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  simp only [twoPointMixing, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ hm, smul_eq_mul]
  simp

/-- **Non-vacuity of `isDonskerL2_gaussianMixtureScoreClass_gaussianMixtureLaw`**: the true law
is the two-point normal mixture `(N(−1, 1) + N(1, 1))/2` (`v₀ = 1`, `M₀ = 1`). -/
example : IsDonskerL2 (gaussianMixtureLaw 1 twoPointMixing) (gaussianMixtureScoreClass 1 1) :=
  isDonskerL2_gaussianMixtureScoreClass_gaussianMixtureLaw 1 ae_abs_le_one_twoPointMixing one_pos
    zero_le_one

end Donsker

section L2Operator

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- **The mixture law** `P = p(· | η) μ` (Example 3.3.10, p. 422). -/
noncomputable def mixtureLaw (μ : Measure 𝒳) (p : 𝒳 → 𝒵 → ℝ) (η : Measure 𝒵) : Measure 𝒳 :=
  μ.withDensity fun x => ENNReal.ofReal (mixtureDensity p η x)

variable {η : Measure 𝒵}

/-- `h q` is integrable when `q ≥ 0`, `q` and `h² q` are, since `|h| ≤ h² + 1`. -/
private theorem integrable_mul_of_integrable_sq_mul {q h : 𝒵 → ℝ} (hq : ∀ z, 0 ≤ q z)
    (hqi : Integrable q η)
    (hh : AEStronglyMeasurable h η) (hh2 : Integrable (fun z => h z ^ 2 * q z) η) :
    Integrable (fun z => h z * q z) η := by
  refine (hh2.add hqi).mono' (hh.mul hqi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq z)]
  have : |h z| ≤ h z ^ 2 + 1 := by nlinarith [abs_nonneg (h z), sq_abs (h z)]
  nlinarith [mul_le_mul_of_nonneg_right this (hq z)]

/-- **Cauchy–Schwarz for a nonnegative weight**: `(∫ h q)² ≤ (∫ h² q)(∫ q)`, from the
nonnegativity of `c ↦ ∫ (h − c)² q` (nonpositive discriminant). -/
private theorem sq_integral_mul_le {q h : 𝒵 → ℝ} (hq : ∀ z, 0 ≤ q z) (hqi : Integrable q η)
    (hhq : Integrable (fun z => h z * q z) η) (hh2 : Integrable (fun z => h z ^ 2 * q z) η) :
    (∫ z, h z * q z ∂η) ^ 2 ≤ (∫ z, h z ^ 2 * q z ∂η) * ∫ z, q z ∂η := by
  have key : ∀ c : ℝ, 0 ≤ (∫ z, q z ∂η) * (c * c) + (-2 * ∫ z, h z * q z ∂η) * c +
      ∫ z, h z ^ 2 * q z ∂η := by
    intro c
    have e : ∫ z, (h z - c) ^ 2 * q z ∂η = (∫ z, q z ∂η) * (c * c) +
        (-2 * ∫ z, h z * q z ∂η) * c + ∫ z, h z ^ 2 * q z ∂η := by
      have hf : (fun z => (h z - c) ^ 2 * q z) =
          fun z => (c * c) * q z + (-2 * c) * (h z * q z) + h z ^ 2 * q z := by
        funext z; ring
      have i1 : Integrable (fun z => c * c * q z) η := hqi.const_mul _
      have i2 : Integrable (fun z => -2 * c * (h z * q z)) η := hhq.const_mul _
      have i12 : Integrable (fun z => c * c * q z + -2 * c * (h z * q z)) η := i1.add i2
      rw [hf, integral_add i12 hh2, integral_add i1 i2, integral_const_mul,
        integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hq z)
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith [this]

variable {μ : Measure 𝒳} [SigmaFinite μ] [IsProbabilityMeasure η] {p : 𝒳 → 𝒵 → ℝ}

omit [SigmaFinite μ] [IsProbabilityMeasure η] in
/-- **Pointwise Cauchy–Schwarz**: `p(x | η) (Bh)²(x) ≤ ∫ h² p(x | ·) dη` in `[0, ∞]`, for every
`x` and every measurable `h` (the right side may be infinite). -/
private theorem ofReal_mixtureDensity_mul_sq_le (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ}
    (hh : Measurable h) (x : 𝒳) :
    ENNReal.ofReal (mixtureDensity p η x) * ENNReal.ofReal (mixtureScoreOperator p η h x ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (h z ^ 2 * p x z) ∂η := by
  by_cases hpi : Integrable (fun z => p x z) η
  · by_cases hfin : ∫⁻ z, ENNReal.ofReal (h z ^ 2 * p x z) ∂η < ⊤
    · have hnn : ∀ z, 0 ≤ h z ^ 2 * p x z := fun z => mul_nonneg (sq_nonneg _) (hp.nonneg x z)
      have hh2 : Integrable (fun z => h z ^ 2 * p x z) η :=
        ⟨((hh.pow_const 2).mul (hp.measurable.comp measurable_prodMk_left)).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 hfin⟩
      have hhq := integrable_mul_of_integrable_sq_mul (fun z => hp.nonneg x z) hpi
        hh.aestronglyMeasurable hh2
      rw [← ofReal_integral_eq_lintegral_ofReal hh2 (Filter.Eventually.of_forall hnn),
        ← ENNReal.ofReal_mul (hp.mixtureDensity_nonneg x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hD0 := hp.mixtureDensity_nonneg (η := η) x
      have hcs := sq_integral_mul_le (fun z => hp.nonneg x z) hpi hhq hh2
      rcases hD0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
        exact integral_nonneg hnn
      · rw [mixtureScoreOperator, div_pow]
        change mixtureDensity p η x * ((∫ z, h z * p x z ∂η) ^ 2 / mixtureDensity p η x ^ 2) ≤ _
        rw [show mixtureDensity p η x * ((∫ z, h z * p x z ∂η) ^ 2 / mixtureDensity p η x ^ 2) =
          (∫ z, h z * p x z ∂η) ^ 2 / mixtureDensity p η x by field_simp, div_le_iff₀ hpos]
        exact hcs
    · rw [not_lt, top_le_iff] at hfin
      rw [hfin]
      exact le_top
  · have h0 : mixtureDensity p η x = 0 := integral_undef hpi
    rw [h0, ENNReal.ofReal_zero, zero_mul]
    exact bot_le

/-- **`B` is an `L₂` contraction for every measurable `h`**, in `[0, ∞]`:
`∫ (Bh)² dP ≤ ∫ h² dη`. Proof: pointwise Cauchy–Schwarz, then Tonelli's theorem and
`∫ p(x | z) dμ(x) = 1`. This extends `IsDensityKernel.integral_sq_mixtureScoreOperator_mul_le`
from bounded to arbitrary measurable `h`. -/
theorem lintegral_sq_mixtureScoreOperator_le (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ}
    (hh : Measurable h) :
    ∫⁻ x, ENNReal.ofReal (mixtureScoreOperator p η h x ^ 2) ∂mixtureLaw μ p η ≤
      ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂η := by
  have hj : Measurable fun q : 𝒳 × 𝒵 => ENNReal.ofReal (h q.2 ^ 2 * p q.1 q.2) :=
    ((hh.comp measurable_snd).pow_const 2 |>.mul hp.measurable).ennreal_ofReal
  rw [mixtureLaw, lintegral_withDensity_eq_lintegral_mul _
    (hp.measurable_mixtureDensity (η := η)).ennreal_ofReal
    ((hp.measurable_mixtureScoreOperator hh).pow_const 2).ennreal_ofReal]
  calc ∫⁻ x, ((fun x => ENNReal.ofReal (mixtureDensity p η x)) *
        fun x => ENNReal.ofReal (mixtureScoreOperator p η h x ^ 2)) x ∂μ
      ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (h z ^ 2 * p x z) ∂η ∂μ :=
        lintegral_mono fun x => ofReal_mixtureDensity_mul_sq_le hp hh x
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (h z ^ 2 * p x z) ∂μ ∂η :=
        lintegral_lintegral_swap hj.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂η := by
        refine lintegral_congr fun z => ?_
        simp_rw [ENNReal.ofReal_mul (sq_nonneg (h z))]
        have hm : Measurable fun x => ENNReal.ofReal (p x z) :=
          (hp.measurable.comp measurable_prodMk_right).ennreal_ofReal
        rw [lintegral_const_mul _ hm,
          ← ofReal_integral_eq_lintegral_ofReal (hp.integrable_left z)
            (Filter.Eventually.of_forall fun x => hp.nonneg x z), hp.integral_eq_one z,
          ENNReal.ofReal_one, mul_one]

/-- `‖Bh‖_{L₂(P)} ≤ ‖h‖_{L₂(η)}` for measurable `h`. -/
theorem eLpNorm_mixtureScoreOperator_le (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ}
    (hh : Measurable h) :
    eLpNorm (mixtureScoreOperator p η h) 2 (mixtureLaw μ p η) ≤ eLpNorm h 2 η := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hp.measurable_mixtureScoreOperator hh).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, enorm_rpow_two_eq_ofReal_sq]
  exact ENNReal.rpow_le_rpow (lintegral_sq_mixtureScoreOperator_le hp hh) (by norm_num)

/-- `Bh ∈ L₂(P)` for measurable `h ∈ L₂(η)`. -/
theorem memLp_mixtureScoreOperator (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ} (hh : Measurable h)
    (h2 : MemLp h 2 η) : MemLp (mixtureScoreOperator p η h) 2 (mixtureLaw μ p η) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_mixtureScoreOperator_le hp hh).trans_lt (h2.eLpNorm_lt_top))

/-- For measurable `h ∈ L₂(η)`, `z ↦ h(z) p(x | z)` is `η`-integrable for `μ`-almost every `x`
(Tonelli's theorem: `∫∫ h² p dη dμ = ∫ h² dη < ∞`). This gives the additivity of `B` on
`L₂(η)`. -/
theorem IsDensityKernel.ae_integrable_mul_of_memLp (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ}
    (hh : Measurable h) (h2 : MemLp h 2 η) : ∀ᵐ x ∂μ, Integrable (fun z => h z * p x z) η := by
  have hj : Measurable fun q : 𝒳 × 𝒵 => ENNReal.ofReal (h q.2 ^ 2 * p q.1 q.2) :=
    ((hh.comp measurable_snd).pow_const 2 |>.mul hp.measurable).ennreal_ofReal
  have htot : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (h z ^ 2 * p x z) ∂η ∂μ < ⊤ := by
    rw [lintegral_lintegral_swap hj.aemeasurable]
    have : ∫⁻ z, ∫⁻ x, ENNReal.ofReal (h z ^ 2 * p x z) ∂μ ∂η =
        ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂η := by
      refine lintegral_congr fun z => ?_
      simp_rw [ENNReal.ofReal_mul (sq_nonneg (h z))]
      have hm : Measurable fun x => ENNReal.ofReal (p x z) :=
        (hp.measurable.comp measurable_prodMk_right).ennreal_ofReal
      rw [lintegral_const_mul _ hm,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrable_left z)
          (Filter.Eventually.of_forall fun x => hp.nonneg x z), hp.integral_eq_one z,
        ENNReal.ofReal_one, mul_one]
    rw [this]
    exact ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 h2).lintegral_lt_top
  have hfin := ae_lt_top (hj.lintegral_prod_right') htot.ne
  filter_upwards [hfin, hp.ae_integrable_right (η := η)] with x hx hpx
  have hnn : ∀ z, 0 ≤ h z ^ 2 * p x z := fun z => mul_nonneg (sq_nonneg _) (hp.nonneg x z)
  have hh2 : Integrable (fun z => h z ^ 2 * p x z) η :=
    ⟨((hh.pow_const 2).mul (hp.measurable.comp measurable_prodMk_left)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 hx⟩
  exact integrable_mul_of_integrable_sq_mul (fun z => hp.nonneg x z) hpx hh.aestronglyMeasurable hh2

/-- The score operator on `L₂(η)` classes, as a linear map: a class `f` is sent to the class of
`B f` (computed from the canonical representative; `B` depends only on the `η`-class). -/
private noncomputable def mixtureScoreLinearMap (hp : IsDensityKernel μ p) :
    Lp ℝ 2 η →ₗ[ℝ] Lp ℝ 2 (mixtureLaw μ p η) where
  toFun f := (memLp_mixtureScoreOperator hp (Lp.stronglyMeasurable f).measurable
    (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    have hac := withDensity_absolutelyContinuous μ
      (fun x => ENNReal.ofReal (mixtureDensity p η x))
    refine hac.ae_le ?_
    filter_upwards [hp.ae_integrable_mul_of_memLp (Lp.stronglyMeasurable f).measurable
        (Lp.memLp f),
      hp.ae_integrable_mul_of_memLp (Lp.stronglyMeasurable g).measurable (Lp.memLp g)]
      with x hf hg
    simp only [Pi.add_apply, mixtureScoreOperator]
    rw [← add_div, ← integral_add hf hg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with z hz
    rw [hz, Pi.add_apply, add_mul]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mixtureScoreOperator]
    rw [mul_div_assoc', ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The score operator as a bounded operator `B : L₂(η) → L₂(P)`** (Example 3.3.10, p. 425,
where the book introduces "the Hilbert-space adjoint `B*` of the operator
`B : L₂(η) → L₂(p(· | η))`"), `P = mixtureLaw μ p η`, with operator norm at most `1`
(`norm_mixtureScoreL2_le`). -/
noncomputable def mixtureScoreL2 (η : Measure 𝒵) [IsProbabilityMeasure η]
    (hp : IsDensityKernel μ p) : Lp ℝ 2 η →L[ℝ] Lp ℝ 2 (mixtureLaw μ p η) :=
  (mixtureScoreLinearMap hp).mkContinuous 1 fun f => by
    simp only [mixtureScoreLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mixtureScoreOperator_le hp (Lp.stronglyMeasurable f).measurable)

/-- `B f` is `P`-a.e. the pointwise score `mixtureScoreOperator p η f`. -/
theorem mixtureScoreL2_ae_eq (hp : IsDensityKernel μ p) (f : Lp ℝ 2 η) :
    mixtureScoreL2 η hp f =ᵐ[mixtureLaw μ p η] mixtureScoreOperator p η f :=
  (memLp_mixtureScoreOperator hp (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

/-- **Agreement with the pointwise operator**: for every `h ∈ L₂(η)` (for instance every bounded
measurable `h`), the operator applied to the class of `h` is `P`-a.e. `Bh`. -/
theorem mixtureScoreL2_toLp_ae_eq (hp : IsDensityKernel μ p) {h : 𝒵 → ℝ} (h2 : MemLp h 2 η) :
    mixtureScoreL2 η hp (h2.toLp h) =ᵐ[mixtureLaw μ p η] mixtureScoreOperator p η h := by
  filter_upwards [mixtureScoreL2_ae_eq hp (h2.toLp h)] with x hx
  rw [hx]
  simp only [mixtureScoreOperator]
  congr 1
  exact integral_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp h2] with z hz
    rw [hz])

/-- **`‖B‖ ≤ 1`** (the conditional expectation is an `L₂` contraction). -/
theorem norm_mixtureScoreL2_le (hp : IsDensityKernel μ p) : ‖mixtureScoreL2 η hp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **The closure step** (Example 3.3.10, p. 426: the efficient information is the squared
length of the projection of `ℓ̇₀` on the orthocomplement of the range of `A₀`, a closed-range
notion). For every `f ∈ L₂(η)` and `ℓ ∈ L₂(P)`, `‖ℓ‖² ≤ 2(‖ℓ − Bf‖² + ‖f‖²)`. So the lower
bound `Pℓ²/2` proved for bounded `h` (`IsDensityKernel.half_integral_sq_le_integral_prod`) holds
for every `f` in `L₂(η)`, hence for the infimum over the closure. -/
theorem norm_sq_le_two_mul_mixtureScoreL2 (hp : IsDensityKernel μ p)
    (ℓ : Lp ℝ 2 (mixtureLaw μ p η)) (f : Lp ℝ 2 η) :
    ‖ℓ‖ ^ 2 ≤ 2 * (‖ℓ - mixtureScoreL2 η hp f‖ ^ 2 + ‖f‖ ^ 2) := by
  have h1 : ‖mixtureScoreL2 η hp f‖ ≤ ‖f‖ :=
    ((mixtureScoreL2 η hp).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_mixtureScoreL2_le hp) (norm_nonneg f))
  have h2 : ‖ℓ‖ ≤ ‖ℓ - mixtureScoreL2 η hp f‖ + ‖f‖ := by
    calc ‖ℓ‖ = ‖(ℓ - mixtureScoreL2 η hp f) + mixtureScoreL2 η hp f‖ := by rw [sub_add_cancel]
      _ ≤ ‖ℓ - mixtureScoreL2 η hp f‖ + ‖mixtureScoreL2 η hp f‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h3 : ‖ℓ‖ ^ 2 ≤ (‖ℓ - mixtureScoreL2 η hp f‖ + ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖ℓ - mixtureScoreL2 η hp f‖ - ‖f‖)]

open ContinuousLinearMap (adjoint) in
/-- **The efficient-information gap with the concrete `B`** (Example 3.3.10, pp. 426–427): if
`u + B*Bu = B*ℓ`, i.e. `u = (I + B*B)⁻¹B*ℓ`, then `‖ℓ‖² − ⟪Bu, ℓ⟫ ≥ ‖ℓ‖²/2` (from
`norm_sq_sub_inner_ge` and `‖B‖ ≤ 1`). -/
theorem half_norm_sq_le_sub_inner_mixtureScoreL2 (hp : IsDensityKernel μ p)
    (ℓ : Lp ℝ 2 (mixtureLaw μ p η)) {u : Lp ℝ 2 η}
    (hu : u + adjoint (mixtureScoreL2 η hp) (mixtureScoreL2 η hp u) =
      adjoint (mixtureScoreL2 η hp) ℓ) :
    ‖ℓ‖ ^ 2 / 2 ≤ ‖ℓ‖ ^ 2 - ⟪mixtureScoreL2 η hp u, ℓ⟫ := by
  refine le_trans ?_ (norm_sq_sub_inner_ge (mixtureScoreL2 η hp) ℓ hu).2
  have hB := norm_mixtureScoreL2_le (η := η) hp
  have hB2 : ‖mixtureScoreL2 η hp‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (mixtureScoreL2 η hp)
    nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

open ContinuousLinearMap (adjoint) in
/-- **(3.3.12) with the concrete `B₀`** (Example 3.3.10, pp. 426–427): a solution
`h ∈ L₂(η)` of `h + B*Bh − (⟪Bh, ℓ⟫/‖ℓ‖²)B*ℓ = 0` is zero in `L₂(η)`, i.e. `η`-almost surely
("whence `h = 0` almost surely under `η₀`"). An instance of `eq_zero_of_one_add_adjoint_sub`. -/
theorem eq_zero_of_mixtureScoreL2_eq (hp : IsDensityKernel μ p)
    (ℓ : Lp ℝ 2 (mixtureLaw μ p η)) {h : Lp ℝ 2 η}
    (hh : h + adjoint (mixtureScoreL2 η hp) (mixtureScoreL2 η hp h) -
      (⟪mixtureScoreL2 η hp h, ℓ⟫ / ‖ℓ‖ ^ 2) • adjoint (mixtureScoreL2 η hp) ℓ = 0) : h = 0 :=
  eq_zero_of_one_add_adjoint_sub (mixtureScoreL2 η hp) ℓ hh

end L2Operator

section L2Examples

open ContinuousLinearMap (adjoint) in
/-- **The efficient-information gap, unconditionally**: `u = (I + B*B)⁻¹B*ℓ` exists
(Lax–Milgram, `exists_continuousLinearEquiv_one_add_adjoint_comp_self`) and
`‖ℓ‖² − ⟪Bu, ℓ⟫ ≥ ‖ℓ‖²/2`. -/
theorem exists_half_norm_sq_le_sub_inner_mixtureScoreL2 {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] {μ : Measure 𝒳} [SigmaFinite μ] {η : Measure 𝒵} [IsProbabilityMeasure η]
    {p : 𝒳 → 𝒵 → ℝ} (hp : IsDensityKernel μ p) (ℓ : Lp ℝ 2 (mixtureLaw μ p η)) :
    ∃ u : Lp ℝ 2 η, u + adjoint (mixtureScoreL2 η hp) (mixtureScoreL2 η hp u) =
      adjoint (mixtureScoreL2 η hp) ℓ ∧ ‖ℓ‖ ^ 2 / 2 ≤ ‖ℓ‖ ^ 2 - ⟪mixtureScoreL2 η hp u, ℓ⟫ := by
  obtain ⟨e, he, -⟩ := exists_continuousLinearEquiv_one_add_adjoint_comp_self
    (mixtureScoreL2 η hp)
  have hu : e.symm (adjoint (mixtureScoreL2 η hp) ℓ) + adjoint (mixtureScoreL2 η hp)
      (mixtureScoreL2 η hp (e.symm (adjoint (mixtureScoreL2 η hp) ℓ))) =
      adjoint (mixtureScoreL2 η hp) ℓ := by
    rw [← he]; exact e.apply_symm_apply _
  exact ⟨_, hu, half_norm_sq_le_sub_inner_mixtureScoreL2 hp ℓ hu⟩

/-- **Non-vacuity of `mixtureScoreL2`** (the operator is not zero): for the two-point normal
mixture, `B` maps the class of the constant `1` to the constant `1`, `P`-almost everywhere. -/
example : mixtureScoreL2 twoPointMixing (isDensityKernel_gaussianPDFReal one_ne_zero)
      ((memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)) =ᵐ[mixtureLaw volume
        (fun x z => gaussianPDFReal z 1 x) twoPointMixing] fun _ => (1 : ℝ) := by
  filter_upwards [mixtureScoreL2_toLp_ae_eq (isDensityKernel_gaussianPDFReal one_ne_zero)
    (memLp_const (1 : ℝ))] with x hx
  rw [hx, mixtureScoreOperator]
  simp only [one_mul]
  exact div_self (mixtureDensity_gaussianPDFReal_pos one_ne_zero x).ne'

end L2Examples

end ZEstimator

end EmpiricalProcess
