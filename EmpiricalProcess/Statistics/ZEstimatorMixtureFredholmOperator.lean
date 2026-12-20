/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm
import EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Fredholm step of Example 3.3.10: the operator `I + K` on `C([−M, M])`

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 426–427, proves that the derivative
`Ψ̇₀` of the score equations of a mixture model is continuously invertible. In the notation of
the book, with `B₀h(x) = E₀[h(Z) | X = x]` the score operator and `B*₀` its adjoint, the
argument is: the operator `Kh = B*₀B₀h − (P₀(B₀h) ℓ̇₀ / I₀) B*₀ℓ̇₀` is compact, `I + K` is
one-to-one, hence (Fredholm alternative) onto with a continuous inverse, and then
`εH ⊆ (I + K)(H)` gives the lower bound `‖Ψ̇₀(θ − θ₀, η − η₀)‖ ≳ ‖(θ − θ₀, η − η₀)‖`
through the Schur complement of the `(θ, η)` block.

This file proves that argument for a general mixture kernel `p(x | z)` with mixing laws
concentrated on a compact interval `[−M, M]`, under the hypotheses collected in
`MixtureInvertibilityHyp`.

## Main results

* `isCompactOperator_of_lipschitz`: on the bounded continuous functions on a compact metric
  space, a continuous linear operator that maps the unit ball to uniformly Lipschitz functions
  is compact (Arzelà–Ascoli).
* `exists_solution_one_add_of_lipschitz`: for such an operator `K` with `I + K` injective,
  `(I + K)h = g` has a solution with `‖h‖ ≤ R‖g‖` and a Lipschitz modulus controlled by that of
  `g` (Fredholm alternative, `exists_continuousLinearEquiv_one_add_of_injective`).
* `mixtureFredholmOp`: the operator `K` of the example as a continuous linear operator on
  `C([−M, M])`.
* `MixtureInvertibilityHyp.injective_one_add_mixtureFredholmOp`: `I + K` is one-to-one
  (p. 427), by a route different from the book's; see the deviations below.
* `MixtureInvertibilityHyp.exists_mem_lipUnitClass_solution`: for some `S > 0` every
  `g ∈ H` has `k ∈ H` with `(I + K)k = S⁻¹g + 1` on `[−M, M]`.
* `MixtureInvertibilityHyp.exists_abs_le_mul_of_mixtureDeriv`: the lower bounds `|t| ≤ C · D`
  and `sup_{g ∈ H} |∫ g d(η − η')| ≤ C · D` whenever both rows of `Ψ̇₀` at `(t, η − η')` are
  bounded by `D` on `H`.

## Deviations from the book

* **Space.** The book applies the Fredholm alternative on `C¹(𝒵)`. Here `K` acts on
  `C([−M, M])` with the uniform norm: `K` maps sup-bounded sets to uniformly Lipschitz
  functions, so it is compact by Arzelà–Ascoli, and the Lipschitz constant of the solution of
  `(I + K)h = g` is recovered from `h = g − Kh`. No smoothness of the kernel in `z` beyond a
  Lipschitz bound `|p(x | z) − p(x | z')| ≤ E(x)|z − z'|` with `E` integrable is used.
* **`H`.** `H` is `lipUnitClass`, the `[0, 1]`-valued functions on `ℝ` with Lipschitz
  constant at most `1`.
* **Positivity.** The book's sufficient condition `εH ⊆ (I + K)(H)` requires the solution of
  `(I + K)h = εg` to be `[0, 1]`-valued, which the Fredholm argument alone does not give. It is
  obtained here from `(I + K)1 = 2` (since `B₀1 = 1`, `B*₀1 = 1` and `P₀ℓ̇₀ = 0`) and the fact
  that constants integrate to zero against `η − η'`: one solves `(I + K)k = S⁻¹g + 1`, which
  differs from `(I + K)(S⁻¹·solution of g)` by the constant function `(I + K)(1/2)`, and
  chooses `S` so that `k ∈ H`.
* **Injectivity.** The book (pp. 426–427) splits the solutions of `h + Kh = 0` according to
  whether `P₀(A₀h ℓ̇₀) = 0` and excludes the second alternative by positivity of the efficient
  information. Here `h + Kh = 0` is integrated against `h dη₀`: with `b = B₀h` this gives
  `∫ h² dη₀ = −(P₀b² − (P₀bℓ̇₀)²/I₀) ≤ 0` by the Cauchy–Schwarz inequality, so `h = 0`
  `η₀`-a.e., then `b = 0`, `Kh = 0` and `h = 0`. Positivity of the efficient information is
  not used.
* **Schur complement.** The passage from `Ψ̇₀` to the Schur complement `V` is carried out
  directly as algebra on the two rows of `Ψ̇₀` (`mixtureDerivFst`, `mixtureDerivSnd`), with
  the function representing `B*₀ℓ̇₀` placed in `H` after an affine change.
* **Directions.** The bound is stated for differences `η − η'` of probability measures
  concentrated on `[−M, M]`, which are the directions used by Theorem 3.3.1 on the parameter
  set; it is not stated for arbitrary elements of their linear span.

## Not formalized

Consistency of the estimators. The final asymptotic normality of Theorem 3.3.1 for the normal
mixture is in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction

open scoped NNReal ENNReal

section Ascoli

variable {α : Type*} [PseudoMetricSpace α] [CompactSpace α]

/-- **Compactness from a uniform Lipschitz bound.** On the bounded continuous functions on a
compact metric space, a continuous linear operator `K` with
`|Kh(x) − Kh(y)| ≤ c‖h‖ d(x, y)` is compact (Arzelà–Ascoli). -/
theorem isCompactOperator_of_lipschitz {K : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)} {c : ℝ}
    (hK : ∀ h x y, |K h x - K h y| ≤ c * ‖h‖ * dist x y) : IsCompactOperator K := by
  refine ⟨closure (K '' Metric.closedBall 0 1), ?_, ?_⟩
  · refine arzela_ascoli (Metric.closedBall (0 : ℝ) ‖K‖) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro f x ⟨h, hh, rfl⟩
      rw [mem_closedBall_zero_iff] at hh ⊢
      exact (norm_coe_le_norm _ x).trans ((K.le_opNorm h).trans
        (mul_le_of_le_one_right (norm_nonneg _) hh))
    · refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal c) fun f => ?_).equicontinuous
      obtain ⟨_, ⟨h, hh, rfl⟩⟩ := f
      rw [mem_closedBall_zero_iff] at hh
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq]
      calc |K h x - K h y| ≤ c * ‖h‖ * dist x y := hK h x y
        _ ≤ Real.toNNReal c * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          calc c * ‖h‖ ≤ max c 0 * ‖h‖ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
            _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left hh (le_max_right _ _)
            _ = Real.toNNReal c := by simp [Real.coe_toNNReal']
  · exact mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos)
      fun h hh => subset_closure ⟨h, hh, rfl⟩

/-- **Solving `(I + K)h = g` with Lipschitz control.** If `K` satisfies the hypothesis of
`isCompactOperator_of_lipschitz` with `c ≥ 0` and `I + K` is injective, then there is `R ≥ 0`
such that every `g` has a solution `h` of `h + Kh = g` with `‖h‖ ≤ R‖g‖` and
`|h(x) − h(y)| ≤ |g(x) − g(y)| + cR‖g‖ d(x, y)`. -/
theorem exists_solution_one_add_of_lipschitz {K : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)} {c : ℝ}
    (hc0 : 0 ≤ c) (hK : ∀ h x y, |K h x - K h y| ≤ c * ‖h‖ * dist x y)
    (hinj : Function.Injective fun h => h + K h) :
    ∃ R, 0 ≤ R ∧ ∀ g : α →ᵇ ℝ, ∃ h : α →ᵇ ℝ, h + K h = g ∧ ‖h‖ ≤ R * ‖g‖ ∧
      ∀ x y, |h x - h y| ≤ |g x - g y| + c * (R * ‖g‖) * dist x y := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_one_add_of_injective
    (isCompactOperator_of_lipschitz hK) hinj
  refine ⟨‖(e.symm : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ))‖, norm_nonneg _, fun g => ?_⟩
  have hsol : e.symm g + K (e.symm g) = g := by rw [← he, e.apply_symm_apply]
  have hn : ‖e.symm g‖ ≤ ‖(e.symm : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ))‖ * ‖g‖ :=
    (e.symm : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)).le_opNorm g
  refine ⟨e.symm g, hsol, hn, fun x y => ?_⟩
  have hx : e.symm g x = g x - K (e.symm g) x := by
    have := congrArg (fun f : α →ᵇ ℝ => f x) hsol; simp only [FunLike.coe_add, Pi.add_apply] at this
    linarith
  have hy : e.symm g y = g y - K (e.symm g) y := by
    have := congrArg (fun f : α →ᵇ ℝ => f y) hsol; simp only [FunLike.coe_add, Pi.add_apply] at this
    linarith
  rw [hx, hy]
  have hc : c * ‖e.symm g‖ * dist x y ≤
      c * (‖(e.symm : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ))‖ * ‖g‖) * dist x y := by
    gcongr
  have := hK (e.symm g) x y
  calc |g x - K (e.symm g) x - (g y - K (e.symm g) y)|
      = |(g x - g y) - (K (e.symm g) x - K (e.symm g) y)| := by ring_nf
    _ ≤ |g x - g y| + |K (e.symm g) x - K (e.symm g) y| := abs_sub _ _
    _ ≤ _ := by linarith

end Ascoli
section Kernel

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The adjoint score operator `B*f(z) = ∫ f(x) p(x | z) dμ(x)` of a mixture model with
kernel `p(x | z)`. -/
noncomputable def mixtureAdjoint (μ : Measure 𝒳) (p : 𝒳 → ℝ → ℝ) (f : 𝒳 → ℝ) (z : ℝ) : ℝ :=
  ∫ x, f x * p x z ∂μ

/-- **Hypotheses for the Fredholm argument of Example 3.3.10.** A density kernel
`p(x | z)` with respect to `μ`, a mixing law `η₀` concentrated on `[−M, M]` with everywhere
positive mixture density `p₀`, an integrable envelope `E` for the Lipschitz constant of
`z ↦ p(x | z)` on `[−M, M]`, and a measurable score `ℓ` for the finite-dimensional parameter
with `P₀ℓ = 0`, `0 < I₀ = P₀ℓ²`, `ℓ²p₀` integrable, and `ℓ E` and `ℓ p(· | z)` integrable. -/
structure MixtureInvertibilityHyp (μ : Measure 𝒳) (p : 𝒳 → ℝ → ℝ) (η₀ : Measure ℝ) (M : ℝ)
    (E ℓ : 𝒳 → ℝ) : Prop where
  kernel : IsDensityKernel μ p
  support : ∀ᵐ z ∂η₀, |z| ≤ M
  pos : ∀ x, 0 < mixtureDensity p η₀ x
  integrable_env : Integrable E μ
  lipschitz : ∀ x z z', |z| ≤ M → |z'| ≤ M → |p x z - p x z'| ≤ E x * |z - z'|
  measurable_score : Measurable ℓ
  integrable_score_sq : Integrable (fun x => ℓ x ^ 2 * mixtureDensity p η₀ x) μ
  integrable_score_env : Integrable (fun x => ℓ x * E x) μ
  integrable_score_kernel : ∀ z, |z| ≤ M → Integrable (fun x => ℓ x * p x z) μ
  mean_zero : ∫ x, ℓ x * mixtureDensity p η₀ x ∂μ = 0
  info_pos : 0 < ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ

/-- The function `Kh(z) = B*₀B₀h(z) − (P₀(B₀h) ℓ / I₀) B*₀ℓ(z)` on `[−M, M]`, where `h` is
extended to `ℝ` by constants outside `[−M, M]`. -/
noncomputable def mixtureFredholmFun (μ : Measure 𝒳) (p : 𝒳 → ℝ → ℝ) (η₀ : Measure ℝ)
    (ℓ : 𝒳 → ℝ) {M : ℝ} (hM : -M ≤ M) (h : Icc (-M) M →ᵇ ℝ) (z : Icc (-M) M) : ℝ :=
  mixtureAdjoint μ p (mixtureScoreOperator p η₀ (IccExtend hM h)) z -
    ((∫ x, mixtureScoreOperator p η₀ (IccExtend hM h) x * (ℓ x * mixtureDensity p η₀ x) ∂μ) /
      ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) * mixtureAdjoint μ p ℓ z

variable {μ : Measure 𝒳} {p : 𝒳 → ℝ → ℝ} {η₀ : Measure ℝ} {M : ℝ}
  {E ℓ : 𝒳 → ℝ}

namespace MixtureInvertibilityHyp

variable (H : MixtureInvertibilityHyp μ p η₀ M E ℓ)
include H

private theorem nonneg_M [IsProbabilityMeasure η₀] : 0 ≤ M := by
  obtain ⟨z, hz⟩ := H.support.exists
  exact (abs_nonneg z).trans hz

/-- Under `MixtureInvertibilityHyp`, the interval `[−M, M]` is nonempty. -/
theorem neg_le [IsProbabilityMeasure η₀] : -M ≤ M := by linarith [H.nonneg_M]

private theorem integrable_right (x : 𝒳) : Integrable (fun z => p x z) η₀ := by
  by_contra hc
  have := H.pos x
  rw [mixtureDensity, integral_undef hc] at this
  exact lt_irrefl _ this

private theorem integrable_score_mul [SigmaFinite μ] [IsProbabilityMeasure η₀] :
    Integrable (fun x => ℓ x * mixtureDensity p η₀ x) μ := by
  refine (H.integrable_score_sq.add (H.kernel.integrable_mixtureDensity (η := η₀))).mono'
    (H.measurable_score.mul H.kernel.measurable_mixtureDensity).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hp := (H.pos x).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have : |ℓ x| ≤ ℓ x ^ 2 + 1 := by nlinarith [sq_abs (ℓ x), sq_nonneg (|ℓ x| - 1)]
  simp only [Pi.add_apply]
  nlinarith

private theorem integrable_bdd_mul_kernel {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (z : ℝ) : Integrable (fun x => f x * p x z) μ :=
  (H.kernel.integrable_left z).bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private theorem abs_mixtureAdjoint_le {f : 𝒳 → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (z : ℝ) : |mixtureAdjoint μ p f z| ≤ C := by
  have h1 : |mixtureAdjoint μ p f z| ≤ ∫ x, C * p x z ∂μ := by
    rw [← Real.norm_eq_abs, mixtureAdjoint]
    refine norm_integral_le_of_norm_le ((H.kernel.integrable_left z).const_mul C)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.kernel.nonneg x z)]
    exact mul_le_mul_of_nonneg_right (hC x) (H.kernel.nonneg x z)
  rwa [integral_const_mul, H.kernel.integral_eq_one, mul_one] at h1

private theorem abs_mixtureAdjoint_sub_le {f G : 𝒳 → ℝ} (hG : Integrable G μ)
    (hfG : ∀ x, |f x| * |E x| ≤ G x) {z z' : ℝ} (hz : |z| ≤ M) (hz' : |z'| ≤ M)
    (hfz : Integrable (fun x => f x * p x z) μ) (hfz' : Integrable (fun x => f x * p x z') μ) :
    |mixtureAdjoint μ p f z - mixtureAdjoint μ p f z'| ≤ (∫ x, G x ∂μ) * |z - z'| := by
  rw [mixtureAdjoint, mixtureAdjoint, ← integral_sub hfz hfz', ← integral_mul_const,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hG.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have h1 := H.lipschitz x z z' hz hz'
  calc |f x| * |p x z - p x z'| ≤ |f x| * (|E x| * |z - z'|) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (abs_nonneg _))) (abs_nonneg _)
    _ = (|f x| * |E x|) * |z - z'| := by ring
    _ ≤ G x * |z - z'| := mul_le_mul_of_nonneg_right (hfG x) (abs_nonneg _)

omit H in
private theorem mixtureAdjoint_add {f g : 𝒳 → ℝ} {z : ℝ} (hf : Integrable (fun x => f x * p x z) μ)
    (hg : Integrable (fun x => g x * p x z) μ) :
    mixtureAdjoint μ p (fun x => f x + g x) z =
      mixtureAdjoint μ p f z + mixtureAdjoint μ p g z := by
  rw [mixtureAdjoint, mixtureAdjoint, mixtureAdjoint, ← integral_add hf hg]
  congr 1; funext x; ring

omit H in
private theorem mixtureAdjoint_const_mul (c : ℝ) (f : 𝒳 → ℝ) (z : ℝ) :
    mixtureAdjoint μ p (fun x => c * f x) z = c * mixtureAdjoint μ p f z := by
  rw [mixtureAdjoint, mixtureAdjoint, ← integral_const_mul]
  congr 1; funext x; ring

private theorem mixtureAdjoint_const (c z : ℝ) : mixtureAdjoint μ p (fun _ => c) z = c := by
  rw [mixtureAdjoint, integral_const_mul, H.kernel.integral_eq_one, mul_one]

private theorem mixtureScoreOperator_add {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ z, |f z| ≤ C) (hD : ∀ z, |g z| ≤ D) (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun z => f z + g z) x =
      mixtureScoreOperator p η₀ f x + mixtureScoreOperator p η₀ g x := by
  have i1 : Integrable (fun z => f z * p x z) η₀ := (H.integrable_right x).bdd_mul
    hf.aestronglyMeasurable (Eventually.of_forall fun z => by simpa using hC z)
  have i2 : Integrable (fun z => g z * p x z) η₀ := (H.integrable_right x).bdd_mul
    hg.aestronglyMeasurable (Eventually.of_forall fun z => by simpa using hD z)
  rw [mixtureScoreOperator, mixtureScoreOperator, mixtureScoreOperator, ← add_div,
    ← integral_add i1 i2]
  congr 2; funext z; ring

omit H [MeasurableSpace 𝒳] in
private theorem mixtureScoreOperator_const_mul (c : ℝ) (f : ℝ → ℝ) (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun z => c * f z) x = c * mixtureScoreOperator p η₀ f x := by
  rw [mixtureScoreOperator, mixtureScoreOperator, mul_div_assoc', ← integral_const_mul]
  congr 2; funext z; ring

private theorem mixtureScoreOperator_const (c : ℝ) (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun _ => c) x = c := by
  rw [mixtureScoreOperator, integral_const_mul]
  exact mul_div_cancel_right₀ c (H.pos x).ne'

variable [IsProbabilityMeasure η₀]

private theorem abs_IccExtend_le (h : Icc (-M) M →ᵇ ℝ) (z : ℝ) :
    |IccExtend H.neg_le h z| ≤ ‖h‖ := by
  rw [← Real.norm_eq_abs]; exact norm_coe_le_norm h _

private theorem measurable_IccExtend (h : Icc (-M) M →ᵇ ℝ) : Measurable (IccExtend H.neg_le h) :=
  (continuous_IccExtend_iff.2 h.continuous).measurable

private theorem measurable_score_IccExtend (h : Icc (-M) M →ᵇ ℝ) :
    Measurable (mixtureScoreOperator p η₀ (IccExtend H.neg_le h)) :=
  H.kernel.measurable_mixtureScoreOperator (H.measurable_IccExtend h)

private theorem abs_score_IccExtend_le (h : Icc (-M) M →ᵇ ℝ) (x : 𝒳) :
    |mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x| ≤ ‖h‖ :=
  H.kernel.abs_mixtureScoreOperator_le (H.abs_IccExtend_le h) x

private theorem IccExtend_add (h₁ h₂ : Icc (-M) M →ᵇ ℝ) :
    IccExtend H.neg_le ⇑(h₁ + h₂) = fun z => IccExtend H.neg_le h₁ z + IccExtend H.neg_le h₂ z :=
  rfl

private theorem IccExtend_smul (c : ℝ) (h : Icc (-M) M →ᵇ ℝ) :
    IccExtend H.neg_le ⇑(c • h) = fun z => c * IccExtend H.neg_le h z := rfl

variable [SigmaFinite μ]

private theorem integrable_score_IccExtend_mul (h : Icc (-M) M →ᵇ ℝ) :
    Integrable (fun x => mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x *
      (ℓ x * mixtureDensity p η₀ x)) μ :=
  H.integrable_score_mul.bdd_mul (H.measurable_score_IccExtend h).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using H.abs_score_IccExtend_le h x)

private theorem abs_integral_score_IccExtend_mul_le (h : Icc (-M) M →ᵇ ℝ) :
    |∫ x, mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x * (ℓ x * mixtureDensity p η₀ x) ∂μ|
      ≤ ‖h‖ * ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (H.integrable_score_mul.abs.const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (H.abs_score_IccExtend_le h x) (abs_nonneg _)

omit [SigmaFinite μ] in
private theorem abs_mixtureAdjoint_score_le {z : ℝ} (hz : |z| ≤ M) :
    |mixtureAdjoint μ p ℓ z| ≤
      |mixtureAdjoint μ p ℓ 0| + (∫ x, |ℓ x * E x| ∂μ) * M := by
  have h0 : |(0 : ℝ)| ≤ M := by simpa using H.nonneg_M
  have := H.abs_mixtureAdjoint_sub_le (f := ℓ) H.integrable_score_env.abs
    (fun x => (abs_mul _ _).symm.le) hz h0 (H.integrable_score_kernel z hz)
    (H.integrable_score_kernel 0 h0)
  have hL : 0 ≤ ∫ x, |ℓ x * E x| ∂μ := integral_nonneg fun x => abs_nonneg _
  rw [sub_zero] at this
  have h1 : (∫ x, |ℓ x * E x| ∂μ) * |z| ≤ (∫ x, |ℓ x * E x| ∂μ) * M :=
    mul_le_mul_of_nonneg_left hz hL
  have h2 := abs_sub_abs_le_abs_sub (mixtureAdjoint μ p ℓ z) (mixtureAdjoint μ p ℓ 0)
  linarith

private theorem mixtureFredholmFun_add (h₁ h₂ : Icc (-M) M →ᵇ ℝ) (z : Icc (-M) M) :
    mixtureFredholmFun μ p η₀ ℓ H.neg_le (h₁ + h₂) z =
      mixtureFredholmFun μ p η₀ ℓ H.neg_le h₁ z + mixtureFredholmFun μ p η₀ ℓ H.neg_le h₂ z := by
  have hb : mixtureScoreOperator p η₀ (IccExtend H.neg_le ⇑(h₁ + h₂)) = fun x =>
      mixtureScoreOperator p η₀ (IccExtend H.neg_le h₁) x +
        mixtureScoreOperator p η₀ (IccExtend H.neg_le h₂) x := by
    funext x
    rw [H.IccExtend_add]
    exact H.mixtureScoreOperator_add (H.measurable_IccExtend h₁) (H.measurable_IccExtend h₂)
      (H.abs_IccExtend_le h₁) (H.abs_IccExtend_le h₂) x
  simp only [mixtureFredholmFun]
  rw [hb, mixtureAdjoint_add (H.integrable_bdd_mul_kernel (H.measurable_score_IccExtend h₁)
      (H.abs_score_IccExtend_le h₁) _) (H.integrable_bdd_mul_kernel
      (H.measurable_score_IccExtend h₂) (H.abs_score_IccExtend_le h₂) _)]
  have hi : ∫ x, (mixtureScoreOperator p η₀ (IccExtend H.neg_le h₁) x +
      mixtureScoreOperator p η₀ (IccExtend H.neg_le h₂) x) * (ℓ x * mixtureDensity p η₀ x) ∂μ =
      (∫ x, mixtureScoreOperator p η₀ (IccExtend H.neg_le h₁) x *
        (ℓ x * mixtureDensity p η₀ x) ∂μ) + ∫ x, mixtureScoreOperator p η₀
          (IccExtend H.neg_le h₂) x * (ℓ x * mixtureDensity p η₀ x) ∂μ := by
    rw [← integral_add (H.integrable_score_IccExtend_mul h₁)
      (H.integrable_score_IccExtend_mul h₂)]
    congr 1; funext x; ring
  rw [hi]
  ring

omit [SigmaFinite μ] in
private theorem mixtureFredholmFun_smul (c : ℝ) (h : Icc (-M) M →ᵇ ℝ) (z : Icc (-M) M) :
    mixtureFredholmFun μ p η₀ ℓ H.neg_le (c • h) z =
      c * mixtureFredholmFun μ p η₀ ℓ H.neg_le h z := by
  have hb : mixtureScoreOperator p η₀ (IccExtend H.neg_le ⇑(c • h)) = fun x =>
      c * mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x := by
    funext x
    rw [H.IccExtend_smul]
    exact mixtureScoreOperator_const_mul c _ x
  simp only [mixtureFredholmFun]
  rw [hb, mixtureAdjoint_const_mul]
  have hi : ∫ x, c * mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x *
      (ℓ x * mixtureDensity p η₀ x) ∂μ = c * ∫ x, mixtureScoreOperator p η₀
        (IccExtend H.neg_le h) x * (ℓ x * mixtureDensity p η₀ x) ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [hi]
  ring

private theorem abs_mixtureFredholmFun_sub_le (h : Icc (-M) M →ᵇ ℝ) (z z' : Icc (-M) M) :
    |mixtureFredholmFun μ p η₀ ℓ H.neg_le h z - mixtureFredholmFun μ p η₀ ℓ H.neg_le h z'| ≤
      ((∫ x, |E x| ∂μ) + (∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ) /
        (∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) * ∫ x, |ℓ x * E x| ∂μ) * ‖h‖ * dist z z' := by
  have hz : |(z : ℝ)| ≤ M := abs_le.2 z.2
  have hz' : |(z' : ℝ)| ≤ M := abs_le.2 z'.2
  rw [Subtype.dist_eq, Real.dist_eq]
  set b := mixtureScoreOperator p η₀ (IccExtend H.neg_le h)
  set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ
  set J := ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ
  set c := (∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ) / I
  have hI := H.info_pos
  have hc : |c| ≤ ‖h‖ * J / I := by
    rw [abs_div, abs_of_pos hI]
    exact div_le_div_of_nonneg_right (H.abs_integral_score_IccExtend_mul_le h) hI.le
  have hb := H.abs_mixtureAdjoint_sub_le (f := b) (H.integrable_env.abs.const_mul ‖h‖)
    (fun x => mul_le_mul_of_nonneg_right (H.abs_score_IccExtend_le h x) (abs_nonneg _)) hz hz'
    (H.integrable_bdd_mul_kernel (H.measurable_score_IccExtend h) (H.abs_score_IccExtend_le h) _)
    (H.integrable_bdd_mul_kernel (H.measurable_score_IccExtend h) (H.abs_score_IccExtend_le h) _)
  have hl := H.abs_mixtureAdjoint_sub_le (f := ℓ) H.integrable_score_env.abs
    (fun x => (abs_mul _ _).symm.le) hz hz' (H.integrable_score_kernel z hz)
    (H.integrable_score_kernel z' hz')
  rw [integral_const_mul] at hb
  have e : mixtureFredholmFun μ p η₀ ℓ H.neg_le h z - mixtureFredholmFun μ p η₀ ℓ H.neg_le h z' =
      (mixtureAdjoint μ p b z - mixtureAdjoint μ p b z') -
        c * (mixtureAdjoint μ p ℓ z - mixtureAdjoint μ p ℓ z') := by
    simp only [mixtureFredholmFun, b, c, I]; ring
  rw [e]
  have hL : 0 ≤ ∫ x, |ℓ x * E x| ∂μ := integral_nonneg fun x => abs_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  calc |(mixtureAdjoint μ p b z - mixtureAdjoint μ p b z') -
        c * (mixtureAdjoint μ p ℓ z - mixtureAdjoint μ p ℓ z')|
      ≤ |mixtureAdjoint μ p b z - mixtureAdjoint μ p b z'| +
          |c| * |mixtureAdjoint μ p ℓ z - mixtureAdjoint μ p ℓ z'| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ‖h‖ * (∫ x, |E x| ∂μ) * |(z : ℝ) - z'| +
          (‖h‖ * J / I) * ((∫ x, |ℓ x * E x| ∂μ) * |(z : ℝ) - z'|) :=
        add_le_add hb (mul_le_mul hc hl (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem abs_mixtureFredholmFun_le (h : Icc (-M) M →ᵇ ℝ) (z : Icc (-M) M) :
    |mixtureFredholmFun μ p η₀ ℓ H.neg_le h z| ≤
      (1 + (∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ) / (∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) *
        (|mixtureAdjoint μ p ℓ 0| + (∫ x, |ℓ x * E x| ∂μ) * M)) * ‖h‖ := by
  have hz : |(z : ℝ)| ≤ M := abs_le.2 z.2
  set b := mixtureScoreOperator p η₀ (IccExtend H.neg_le h)
  set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ
  set J := ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ
  have hI := H.info_pos
  have hc : |(∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ) / I| ≤ ‖h‖ * J / I := by
    rw [abs_div, abs_of_pos hI]
    exact div_le_div_of_nonneg_right (H.abs_integral_score_IccExtend_mul_le h) hI.le
  have hb := H.abs_mixtureAdjoint_le (H.abs_score_IccExtend_le h) (μ := μ) z
  have hl := H.abs_mixtureAdjoint_score_le hz
  have hJ : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  simp only [mixtureFredholmFun]
  calc |mixtureAdjoint μ p b z - (∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ) / I *
        mixtureAdjoint μ p ℓ z|
      ≤ |mixtureAdjoint μ p b z| + |(∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ) / I| *
          |mixtureAdjoint μ p ℓ z| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ‖h‖ + ‖h‖ * J / I * (|mixtureAdjoint μ p ℓ 0| + (∫ x, |ℓ x * E x| ∂μ) * M) :=
        add_le_add hb (mul_le_mul hc hl (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem continuous_mixtureFredholmFun (h : Icc (-M) M →ᵇ ℝ) :
    Continuous (mixtureFredholmFun μ p η₀ ℓ H.neg_le h) := by
  set c := (∫ x, |E x| ∂μ) + (∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ) /
    (∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) * ∫ x, |ℓ x * E x| ∂μ
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (c * ‖h‖)) fun z z' => ?_).continuous
  rw [Real.dist_eq]
  refine (H.abs_mixtureFredholmFun_sub_le h z z').trans ?_
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

end MixtureInvertibilityHyp

/-- **The operator `K` of Example 3.3.10 on `C([−M, M])`**,
`Kh = B*₀B₀h − (P₀(B₀h) ℓ̇₀ / I₀) B*₀ℓ̇₀` (p. 426), as a continuous linear operator. -/
noncomputable def mixtureFredholmOp [IsProbabilityMeasure η₀] [SigmaFinite μ]
    (H : MixtureInvertibilityHyp μ p η₀ M E ℓ) :
    (Icc (-M) M →ᵇ ℝ) →L[ℝ] (Icc (-M) M →ᵇ ℝ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun h => mkOfCompact ⟨mixtureFredholmFun μ p η₀ ℓ H.neg_le h,
        H.continuous_mixtureFredholmFun h⟩
      map_add' := fun h₁ h₂ => by ext z; exact H.mixtureFredholmFun_add h₁ h₂ z
      map_smul' := fun c h => by ext z; exact H.mixtureFredholmFun_smul c h z }
    ⟨_, fun h => (norm_le (by
      have := H.info_pos
      have := H.nonneg_M
      have : 0 ≤ ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ := integral_nonneg fun x => abs_nonneg _
      have : 0 ≤ ∫ x, |ℓ x * E x| ∂μ := integral_nonneg fun x => abs_nonneg _
      positivity)).2 fun z => (H.abs_mixtureFredholmFun_le h z)⟩

/-- `mixtureFredholmOp` evaluates to `mixtureFredholmFun`. -/
theorem mixtureFredholmOp_apply [IsProbabilityMeasure η₀] [SigmaFinite μ]
    (H : MixtureInvertibilityHyp μ p η₀ M E ℓ) (h : Icc (-M) M →ᵇ ℝ) (z : Icc (-M) M) :
    mixtureFredholmOp H h z = mixtureFredholmFun μ p η₀ ℓ H.neg_le h z := rfl

namespace MixtureInvertibilityHyp

variable (H : MixtureInvertibilityHyp μ p η₀ M E ℓ)
include H

variable [IsProbabilityMeasure η₀] [SigmaFinite μ]

omit [IsProbabilityMeasure η₀] in
private theorem measurable_mixtureAdjoint {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (mixtureAdjoint μ p f) := by
  have h1 : Measurable fun q : ℝ × 𝒳 => f q.2 * p q.2 q.1 :=
    (hf.comp measurable_snd).mul (H.kernel.measurable.comp (measurable_snd.prodMk measurable_fst))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [SigmaFinite μ] in
private theorem eq_mixtureFredholmFun_of_mem {h : Icc (-M) M →ᵇ ℝ} {z : ℝ} (hz : |z| ≤ M) :
    mixtureFredholmFun μ p η₀ ℓ H.neg_le h ⟨z, abs_le.1 hz⟩ =
      mixtureAdjoint μ p (mixtureScoreOperator p η₀ (IccExtend H.neg_le h)) z -
        ((∫ x, mixtureScoreOperator p η₀ (IccExtend H.neg_le h) x *
          (ℓ x * mixtureDensity p η₀ x) ∂μ) / ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) *
          mixtureAdjoint μ p ℓ z := rfl

/-- **Injectivity of `I + K`** (p. 427, by a different route from the book's, which uses
positivity of the efficient information). If `h + Kh = 0`, integrating against `h dη₀` gives
`∫ h² dη₀ = −(P₀(B₀h)² − (P₀(B₀h) ℓ̇₀)² / I₀) ≤ 0`, so `h = 0` `η₀`-a.e., hence `B₀h = 0`,
`Kh = 0` and `h = 0`; the inequality is Cauchy–Schwarz for `B₀h` and `ℓ̇₀` in `L²(P₀)`. -/
theorem injective_one_add_mixtureFredholmOp :
    Function.Injective fun h => h + mixtureFredholmOp H h := by
  have key : ∀ h, h + mixtureFredholmOp H h = 0 → h = 0 := by
    intro h hh
    set u := IccExtend H.neg_le ⇑h with hu
    set b := mixtureScoreOperator p η₀ u with hb
    set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ with hI
    set d := ∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ with hd
    have hum : Measurable u := H.measurable_IccExtend h
    have huC : ∀ z, |u z| ≤ ‖h‖ := H.abs_IccExtend_le h
    have hbm : Measurable b := H.measurable_score_IccExtend h
    have hbC : ∀ x, |b x| ≤ ‖h‖ := H.abs_score_IccExtend_le h
    have hpi := H.kernel.integrable_mixtureDensity (η := η₀)
    have hbp : Integrable (fun x => b x * mixtureDensity p η₀ x) μ :=
      hpi.bdd_mul hbm.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using hbC x)
    -- the equation on the support
    have hpt : ∀ z, |z| ≤ M → u z =
        -mixtureAdjoint μ p b z + d / I * mixtureAdjoint μ p ℓ z := by
      intro z hz
      have := congrArg (fun f : Icc (-M) M →ᵇ ℝ => f ⟨z, abs_le.1 hz⟩) hh
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply, mixtureFredholmOp_apply,
        H.eq_mixtureFredholmFun_of_mem hz] at this
      have hu' : u z = h ⟨z, abs_le.1 hz⟩ := IccExtend_of_mem H.neg_le _ (abs_le.1 hz)
      rw [hu']
      linarith
    -- the Fubini identities
    have F1 := H.kernel.integral_mul_mixtureScoreOperator_mul (η := η₀) hbm hbp hum huC
    have F2 := H.kernel.integral_mul_mixtureScoreOperator_mul (η := η₀) H.measurable_score
      H.integrable_score_mul hum huC
    have hadjb : ∀ z, |mixtureAdjoint μ p b z| ≤ ‖h‖ := H.abs_mixtureAdjoint_le hbC
    have hadjl : ∀ᵐ z ∂η₀, |mixtureAdjoint μ p ℓ z| ≤
        |mixtureAdjoint μ p ℓ 0| + (∫ x, |ℓ x * E x| ∂μ) * M := by
      filter_upwards [H.support] with z hz using H.abs_mixtureAdjoint_score_le hz
    have i1 : Integrable (fun z => u z * mixtureAdjoint μ p b z) η₀ :=
      (integrable_const (‖h‖ * ‖h‖)).mono'
        (hum.mul (H.measurable_mixtureAdjoint hbm)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (huC z) (hadjb z) (abs_nonneg _) (norm_nonneg _))
    have i2 : Integrable (fun z => u z * mixtureAdjoint μ p ℓ z) η₀ :=
      (integrable_const (‖h‖ * (|mixtureAdjoint μ p ℓ 0| + (∫ x, |ℓ x * E x| ∂μ) * M))).mono'
        (hum.mul (H.measurable_mixtureAdjoint H.measurable_score)).aestronglyMeasurable
        (by
          filter_upwards [hadjl] with z hz
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (huC z) hz (abs_nonneg _) (norm_nonneg _))
    have ha : ∫ z, u z ^ 2 ∂η₀ =
        -∫ x, b x * b x * mixtureDensity p η₀ x ∂μ +
          d / I * ∫ x, ℓ x * b x * mixtureDensity p η₀ x ∂μ := by
      rw [F1, F2]
      calc ∫ z, u z ^ 2 ∂η₀ = ∫ z, (-(u z * mixtureAdjoint μ p b z) +
            d / I * (u z * mixtureAdjoint μ p ℓ z)) ∂η₀ := by
            refine integral_congr_ae ?_
            filter_upwards [H.support] with z hz
            rw [sq, hpt z hz]
            ring
        _ = _ := by
            have i1' : Integrable (fun z => -(u z * mixtureAdjoint μ p b z)) η₀ := i1.neg
            have i2' : Integrable (fun z => d / I * (u z * mixtureAdjoint μ p ℓ z)) η₀ :=
              i2.const_mul _
            rw [integral_add i1' i2', integral_neg, integral_const_mul]
            rfl
    -- the quadratic form
    have hBi : Integrable (fun x => b x * b x * mixtureDensity p η₀ x) μ :=
      (hbp.bdd_mul hbm.aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa using hbC x)).congr (Eventually.of_forall fun x => by simp only; ring)
    have hlbi : Integrable (fun x => ℓ x * b x * mixtureDensity p η₀ x) μ := by
      refine (H.integrable_score_IccExtend_mul h).congr (Eventually.of_forall fun x => ?_)
      simp only [b, u]; ring
    have hd' : ∫ x, ℓ x * b x * mixtureDensity p η₀ x ∂μ = d := by
      rw [hd]; congr 1; funext x; ring
    have hq : 0 ≤ ∫ x, b x * b x * mixtureDensity p η₀ x ∂μ - d / I * d := by
      have hIpos : 0 < I := H.info_pos
      have e : ∫ x, (b x * b x * mixtureDensity p η₀ x -
          2 * (d / I) * (ℓ x * b x * mixtureDensity p η₀ x) +
          (d / I) ^ 2 * (ℓ x ^ 2 * mixtureDensity p η₀ x)) ∂μ =
          ∫ x, b x * b x * mixtureDensity p η₀ x ∂μ - d / I * d := by
        have i3 : Integrable (fun x => b x * b x * mixtureDensity p η₀ x -
            2 * (d / I) * (ℓ x * b x * mixtureDensity p η₀ x)) μ := hBi.sub (hlbi.const_mul _)
        rw [integral_add i3 (H.integrable_score_sq.const_mul _),
          integral_sub hBi (hlbi.const_mul _), integral_const_mul, integral_const_mul, hd', ← hI]
        field_simp
        ring
      rw [← e]
      refine integral_nonneg fun x => ?_
      have : b x * b x * mixtureDensity p η₀ x - 2 * (d / I) * (ℓ x * b x *
          mixtureDensity p η₀ x) + (d / I) ^ 2 * (ℓ x ^ 2 * mixtureDensity p η₀ x) =
          (b x - d / I * ℓ x) ^ 2 * mixtureDensity p η₀ x := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg _) (H.pos x).le
    have ha0 : ∫ z, u z ^ 2 ∂η₀ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun z => sq_nonneg _)
      rw [ha, hd']
      linarith
    have hu2 : Integrable (fun z => u z ^ 2) η₀ :=
      (integrable_const (‖h‖ ^ 2)).mono' (hum.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (huC z) 2)
    have hu0 : ∀ᵐ z ∂η₀, u z = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (u z)) hu2).1 ha0
      filter_upwards [this] with z hz
      simpa using hz
    have hb0 : ∀ x, b x = 0 := by
      intro x
      simp only [b, mixtureScoreOperator]
      rw [integral_eq_zero_of_ae, zero_div]
      filter_upwards [hu0] with z hz
      simp [hz]
    have hb0' : b = fun _ => 0 := funext hb0
    have hd0 : d = 0 := by simp [hd, hb0]
    ext z
    have hz : |(z : ℝ)| ≤ M := abs_le.2 z.2
    have := hpt z hz
    rw [hb0', hd0, mixtureAdjoint] at this
    simp only [zero_mul, integral_zero, neg_zero, zero_div, zero_add] at this
    have hu' : u z = h z := by
      simp only [u]
      exact (IccExtend_of_mem H.neg_le _ z.2).trans (by rfl)
    rw [← hu', this]
    rfl
  intro h₁ h₂ h12
  have : h₁ - h₂ + mixtureFredholmOp H (h₁ - h₂) = 0 := by
    simp only at h12
    rw [map_sub, sub_add_sub_comm, h12, sub_self]
  exact sub_eq_zero.1 (key _ this)

end MixtureInvertibilityHyp


/-- The first row of `Ψ̇₀` at `(t, η − η')`. -/
noncomputable def mixtureDerivFst (μ : Measure 𝒳) (p : 𝒳 → ℝ → ℝ) (η₀ : Measure ℝ)
    (ℓ : 𝒳 → ℝ) (t : ℝ) (η η' : Measure ℝ) : ℝ :=
  -(t * ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) -
    (∫ z, mixtureAdjoint μ p ℓ z ∂η - ∫ z, mixtureAdjoint μ p ℓ z ∂η')

/-- The second row of `Ψ̇₀` at `(t, η − η')`, evaluated at `h`. -/
noncomputable def mixtureDerivSnd (μ : Measure 𝒳) (p : 𝒳 → ℝ → ℝ) (η₀ : Measure ℝ)
    (ℓ : 𝒳 → ℝ) (t : ℝ) (η η' : Measure ℝ) (h : ℝ → ℝ) : ℝ :=
  -(t * ∫ x, mixtureScoreOperator p η₀ h x * (ℓ x * mixtureDensity p η₀ x) ∂μ) -
    ((∫ z, h z ∂η - ∫ z, h z ∂η') +
      (∫ z, mixtureAdjoint μ p (mixtureScoreOperator p η₀ h) z ∂η -
        ∫ z, mixtureAdjoint μ p (mixtureScoreOperator p η₀ h) z ∂η'))

/-- A measurable function bounded almost everywhere is integrable for a finite measure. -/
private theorem integrable_of_ae_abs_le {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ᵐ z ∂ν, |f z| ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hC)

namespace MixtureInvertibilityHyp

variable (H : MixtureInvertibilityHyp μ p η₀ M E ℓ)
include H

variable [IsProbabilityMeasure η₀] [SigmaFinite μ]

/-- **Solving `(I + K)k = S⁻¹g + 1` inside `H`.** There is `S > 0` such that for every
`g ∈ H` some `k ∈ H` satisfies `(I + K)k = S⁻¹g + 1` on `[−M, M]`. Since `(I + K)1 = 2`, this
is the book's condition `εH ⊆ (I + K)(H)` up to an additive constant, which is enough because
constants integrate to zero against differences of probability measures. -/
theorem exists_mem_lipUnitClass_solution : ∃ S, 0 < S ∧ ∀ g ∈ lipUnitClass, ∃ k ∈ lipUnitClass,
    ∀ z, |z| ≤ M → k z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z -
      ((∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) ∂μ) /
        ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) * mixtureAdjoint μ p ℓ z = S⁻¹ * g z + 1 := by
  set cK := (∫ x, |E x| ∂μ) + (∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ) /
    (∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ) * ∫ x, |ℓ x * E x| ∂μ with hcK
  have hcK0 : 0 ≤ cK := by
    have := H.info_pos
    have : 0 ≤ ∫ x, |E x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have : 0 ≤ ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have : 0 ≤ ∫ x, |ℓ x * E x| ∂μ := integral_nonneg fun x => abs_nonneg _
    positivity
  obtain ⟨R, hR, hsol⟩ := exists_solution_one_add_of_lipschitz hcK0
    (fun h z z' => H.abs_mixtureFredholmFun_sub_le h z z')
    H.injective_one_add_mixtureFredholmOp
  set S := 2 * max R (1 + cK * R) with hS
  have hS1 : 2 ≤ S := by
    have : 1 ≤ max R (1 + cK * R) := le_max_of_le_right (by nlinarith)
    linarith
  have hSpos : 0 < S := by linarith
  refine ⟨S, hSpos, fun g hg => ?_⟩
  have hg1 : ∀ z, |g z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hg
  set gZ : Icc (-M) M →ᵇ ℝ := mkOfCompact ⟨fun z => g z, hg.2.continuous.comp
    continuous_subtypeVal⟩ with hgZ
  have hgZn : ‖gZ‖ ≤ 1 := (norm_le zero_le_one).2 fun z => by
    simpa [Real.norm_eq_abs, hgZ] using hg1 z
  obtain ⟨h, hh, hnorm, hlip⟩ := hsol gZ
  set u := IccExtend H.neg_le ⇑h with hu
  have hhR : ‖h‖ ≤ R := hnorm.trans (mul_le_of_le_one_right hR hgZn)
  have huR : ∀ z, |u z| ≤ R := fun z => (H.abs_IccExtend_le h z).trans hhR
  have hum : Measurable u := H.measurable_IccExtend h
  set k : ℝ → ℝ := fun z => S⁻¹ * u z + 1 / 2 with hk
  have hRS : R ≤ S / 2 := by have := le_max_left R (1 + cK * R); linarith
  have hLS : 1 + cK * R ≤ S / 2 := by have := le_max_right R (1 + cK * R); linarith
  refine ⟨k, ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩, fun z hz => ?_⟩
  · have h1 := abs_le.1 (huR z)
    have h2 : S⁻¹ * R ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hSpos]; linarith
    have h3 : 0 < S⁻¹ := inv_pos.2 hSpos
    constructor <;> simp only [k] <;> nlinarith
  · rw [Real.dist_eq, Real.dist_eq]
    simp only [k, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_inv, abs_of_pos hSpos]
    have hp := Set.abs_projIcc_sub_projIcc (a := -M) (b := M) H.neg_le (c := z) (d := z')
    have hl := hlip (projIcc (-M) M H.neg_le z) (projIcc (-M) M H.neg_le z')
    have hgl : |gZ (projIcc (-M) M H.neg_le z) - gZ (projIcc (-M) M H.neg_le z')| ≤
        dist (projIcc (-M) M H.neg_le z) (projIcc (-M) M H.neg_le z') := by
      simp only [hgZ, mkOfCompact_apply, ContinuousMap.coe_mk]
      rw [Subtype.dist_eq, ← Real.dist_eq]
      exact hg.2.dist_le_mul _ _ |>.trans (by simp)
    rw [Subtype.dist_eq, Real.dist_eq] at hgl
    have hd : |u z - u z'| ≤ (1 + cK * R) * |z - z'| := by
      have e1 : u z = h (projIcc (-M) M H.neg_le z) := rfl
      have e2 : u z' = h (projIcc (-M) M H.neg_le z') := rfl
      rw [e1, e2]
      rw [Subtype.dist_eq, Real.dist_eq] at hl
      have : cK * (R * ‖gZ‖) ≤ cK * R := by
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR hgZn) hcK0
      have h4 : cK * (R * ‖gZ‖) * |(projIcc (-M) M H.neg_le z : ℝ) - projIcc (-M) M H.neg_le z'|
          ≤ cK * R * |(projIcc (-M) M H.neg_le z : ℝ) - projIcc (-M) M H.neg_le z'| :=
        mul_le_mul_of_nonneg_right this (abs_nonneg _)
      have h5 : (1 + cK * R) * |(projIcc (-M) M H.neg_le z : ℝ) - projIcc (-M) M H.neg_le z'|
          ≤ (1 + cK * R) * |z - z'| := mul_le_mul_of_nonneg_left hp (by positivity)
      linarith
    rw [NNReal.coe_one, one_mul]
    calc S⁻¹ * |u z - u z'| ≤ S⁻¹ * ((1 + cK * R) * |z - z'|) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hSpos.le)
      _ ≤ S⁻¹ * ((S / 2) * |z - z'|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLS (abs_nonneg _))
            (inv_nonneg.2 hSpos.le)
      _ = |z - z'| / 2 := by field_simp
      _ ≤ |z - z'| := by linarith [abs_nonneg (z - z')]
  · set b := mixtureScoreOperator p η₀ u with hb
    set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ with hI
    set d := ∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ with hd
    have hbm : Measurable b := H.measurable_score_IccExtend h
    have hbC : ∀ x, |b x| ≤ ‖h‖ := H.abs_score_IccExtend_le h
    have hku : ∀ x, |S⁻¹ * u x| ≤ S⁻¹ * R := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hSpos)]
      exact mul_le_mul_of_nonneg_left (huR x) (inv_nonneg.2 hSpos.le)
    have hBk : mixtureScoreOperator p η₀ k = fun x => S⁻¹ * b x + 1 / 2 := by
      funext x
      rw [hk, H.mixtureScoreOperator_add (hum.const_mul _) measurable_const hku
        (fun _ => le_rfl), mixtureScoreOperator_const_mul, H.mixtureScoreOperator_const]
    have hbS : ∀ x, |S⁻¹ * b x| ≤ S⁻¹ * ‖h‖ := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hSpos)]
      exact mul_le_mul_of_nonneg_left (hbC x) (inv_nonneg.2 hSpos.le)
    have hadj : mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z =
        S⁻¹ * mixtureAdjoint μ p b z + 1 / 2 := by
      rw [hBk, mixtureAdjoint_add (H.integrable_bdd_mul_kernel (hbm.const_mul _) hbS z)
        (H.integrable_bdd_mul_kernel measurable_const (fun _ => le_rfl) z),
        mixtureAdjoint_const_mul, H.mixtureAdjoint_const]
    have hint : ∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) ∂μ =
        S⁻¹ * d := by
      rw [hBk]
      have i1 : Integrable (fun x => S⁻¹ * (b x * (ℓ x * mixtureDensity p η₀ x))) μ :=
        (H.integrable_score_IccExtend_mul h).const_mul _
      have i2 : Integrable (fun x => 1 / 2 * (ℓ x * mixtureDensity p η₀ x)) μ :=
        H.integrable_score_mul.const_mul _
      calc ∫ x, (S⁻¹ * b x + 1 / 2) * (ℓ x * mixtureDensity p η₀ x) ∂μ =
            ∫ x, (S⁻¹ * (b x * (ℓ x * mixtureDensity p η₀ x)) +
              1 / 2 * (ℓ x * mixtureDensity p η₀ x)) ∂μ := by
            congr 1; funext x; ring
        _ = S⁻¹ * d := by
            rw [integral_add i1 i2, integral_const_mul, integral_const_mul, H.mean_zero,
              mul_zero, add_zero]
    have hpt : u z + (mixtureAdjoint μ p b z - d / I * mixtureAdjoint μ p ℓ z) = g z := by
      have := congrArg (fun f : Icc (-M) M →ᵇ ℝ => f ⟨z, abs_le.1 hz⟩) hh
      simp only [FunLike.coe_add, Pi.add_apply, mixtureFredholmOp_apply,
        H.eq_mixtureFredholmFun_of_mem hz] at this
      have hu' : u z = h ⟨z, abs_le.1 hz⟩ := IccExtend_of_mem H.neg_le _ (abs_le.1 hz)
      rw [hu']
      exact this
    rw [hadj, hint]
    simp only [k]
    rw [← hpt]
    field_simp
    ring


/-- **The lower bound for `Ψ̇₀`** (pp. 426–427). There is `C > 0` such that for all `t` and
all probability measures `η, η'` concentrated on `[−M, M]`, if both rows of `Ψ̇₀(t, η − η')`
are bounded by `D` (the second uniformly over `h ∈ H`), then `|t| ≤ CD` and
`|∫ g dη − ∫ g dη'| ≤ CD` for every `g ∈ H`. -/
theorem exists_abs_le_mul_of_mixtureDeriv : ∃ C, 0 < C ∧
    ∀ (t : ℝ) (η η' : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure η'],
      (∀ᵐ z ∂η, |z| ≤ M) → (∀ᵐ z ∂η', |z| ≤ M) → ∀ D : ℝ,
      |mixtureDerivFst μ p η₀ ℓ t η η'| ≤ D →
      (∀ h ∈ lipUnitClass, |mixtureDerivSnd μ p η₀ ℓ t η η' h| ≤ D) →
      |t| ≤ C * D ∧ ∀ g ∈ lipUnitClass, |∫ z, g z ∂η - ∫ z, g z ∂η'| ≤ C * D := by
  obtain ⟨S, hS, hsol⟩ := H.exists_mem_lipUnitClass_solution
  set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ with hI
  set J := ∫ x, |ℓ x * mixtureDensity p η₀ x| ∂μ with hJ
  set Lℓ := ∫ x, |ℓ x * E x| ∂μ with hLℓ
  set Cℓ := |mixtureAdjoint μ p ℓ 0| + Lℓ * M with hCℓ
  have hIpos : 0 < I := H.info_pos
  have hJ0 : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  have hL0 : 0 ≤ Lℓ := integral_nonneg fun x => abs_nonneg _
  have hM0 := H.nonneg_M
  have hC0 : 0 ≤ Cℓ := by positivity
  set C1 := S * (1 + J / I) with hC1
  have hC1pos : 0 < C1 := by positivity
  have hadjm : Measurable (mixtureAdjoint μ p ℓ) := H.measurable_mixtureAdjoint H.measurable_score
  -- integrals of the identity of `exists_mem_lipUnitClass_solution`
  have step1 : ∀ (t : ℝ) (η η' : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure η'],
      (∀ᵐ z ∂η, |z| ≤ M) → (∀ᵐ z ∂η', |z| ≤ M) → ∀ D : ℝ,
      |mixtureDerivFst μ p η₀ ℓ t η η'| ≤ D →
      (∀ h ∈ lipUnitClass, |mixtureDerivSnd μ p η₀ ℓ t η η' h| ≤ D) →
      ∀ g ∈ lipUnitClass, |∫ z, g z ∂η - ∫ z, g z ∂η'| ≤ C1 * D := by
    intro t η η' _ _ hη hη' D hD1 hD2 g hg
    obtain ⟨k, hk, hid⟩ := hsol g hg
    have hk1 : ∀ z, |k z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hk
    have hkm : Measurable k := hk.2.continuous.measurable
    set b := mixtureScoreOperator p η₀ k with hb
    have hbm : Measurable b := H.kernel.measurable_mixtureScoreOperator hkm
    have hb1 : ∀ x, |b x| ≤ 1 := H.kernel.abs_mixtureScoreOperator_le hk1
    set P := ∫ x, b x * (ℓ x * mixtureDensity p η₀ x) ∂μ with hP
    have hPJ : |P| ≤ J := by
      rw [hP, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le H.integrable_score_mul.abs
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb1 x)
    have hint : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ z ∂ν, |z| ≤ M) →
        ∫ z, k z ∂ν + ∫ z, mixtureAdjoint μ p b z ∂ν - P / I * ∫ z, mixtureAdjoint μ p ℓ z ∂ν =
          S⁻¹ * ∫ z, g z ∂ν + 1 := by
      intro ν _ hν
      have ik : Integrable k ν := integrable_of_ae_abs_le hkm (Eventually.of_forall hk1)
      have ib : Integrable (mixtureAdjoint μ p b) ν :=
        integrable_of_ae_abs_le (H.measurable_mixtureAdjoint hbm)
          (Eventually.of_forall (H.abs_mixtureAdjoint_le hb1))
      have il : Integrable (mixtureAdjoint μ p ℓ) ν := integrable_of_ae_abs_le hadjm
        (by filter_upwards [hν] with z hz using H.abs_mixtureAdjoint_score_le hz)
      have ig : Integrable g ν := integrable_of_ae_abs_le (measurable_of_mem_lipUnitClass hg)
        (Eventually.of_forall (abs_le_one_of_mem_lipUnitClass hg))
      have i1 : Integrable (fun z => k z + mixtureAdjoint μ p b z) ν := ik.add ib
      have i2 : Integrable (fun z => P / I * mixtureAdjoint μ p ℓ z) ν := il.const_mul _
      have i3 : Integrable (fun z => S⁻¹ * g z) ν := ig.const_mul _
      have e : ∫ z, (k z + mixtureAdjoint μ p b z - P / I * mixtureAdjoint μ p ℓ z) ∂ν =
          ∫ z, (S⁻¹ * g z + 1) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hν] with z hz using hid z hz
      rw [integral_sub i1 i2, integral_add ik ib, integral_const_mul,
        integral_add i3 (integrable_const 1), integral_const_mul] at e
      simpa using e
    have e1 := hint η hη
    have e2 := hint η' hη'
    have hcI : P / I * I = P := div_mul_cancel₀ P hIpos.ne'
    have hL2 := hD2 k hk
    simp only [mixtureDerivFst, mixtureDerivSnd] at hD1 hL2
    set L1 := -(t * I) - (∫ z, mixtureAdjoint μ p ℓ z ∂η - ∫ z, mixtureAdjoint μ p ℓ z ∂η')
      with hL1
    set L2 := -(t * P) - ((∫ z, k z ∂η - ∫ z, k z ∂η') + (∫ z, mixtureAdjoint μ p b z ∂η -
      ∫ z, mixtureAdjoint μ p b z ∂η')) with hL2d
    have key : ∫ z, g z ∂η - ∫ z, g z ∂η' = S * (-L2 + P / I * L1) := by
      have : S⁻¹ * (∫ z, g z ∂η - ∫ z, g z ∂η') = -L2 + P / I * L1 := by
        rw [hL1, hL2d]
        linear_combination e2 - e1 + t * hcI
      rw [← this, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
    rw [key, abs_mul, abs_of_pos hS, hC1]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD1
    have hcJ : |P / I| ≤ J / I := by
      rw [abs_div, abs_of_pos hIpos]; exact div_le_div_of_nonneg_right hPJ hIpos.le
    have : |-L2 + P / I * L1| ≤ D + J / I * D := by
      calc |-L2 + P / I * L1| ≤ |L2| + |P / I| * |L1| := by
            rw [← abs_mul, ← abs_neg L2]; exact abs_add_le _ _
        _ ≤ D + J / I * D := add_le_add hL2 (mul_le_mul hcJ hD1 (abs_nonneg _) (by positivity))
    nlinarith
  -- the representation of `B*ℓ` through `H`
  set T := 2 * (Cℓ + Lℓ + 1) with hT
  have hTpos : 0 < T := by positivity
  set kℓ : ℝ → ℝ := fun z => T⁻¹ * mixtureAdjoint μ p ℓ (projIcc (-M) M H.neg_le z) + 1 / 2
    with hkℓ
  have hproj : ∀ z, |((projIcc (-M) M H.neg_le z : Icc (-M) M) : ℝ)| ≤ M := fun z =>
    abs_le.2 (projIcc (-M) M H.neg_le z).2
  have hkℓmem : kℓ ∈ lipUnitClass := by
    refine ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    · have h1 := abs_le.1 (H.abs_mixtureAdjoint_score_le (μ := μ) (hproj z))
      have h2 : T⁻¹ * Cℓ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hTpos]; linarith
      have h3 : 0 < T⁻¹ := inv_pos.2 hTpos
      constructor <;> simp only [kℓ] <;> nlinarith
    · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      simp only [kℓ, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_inv, abs_of_pos hTpos]
      have hp := Set.abs_projIcc_sub_projIcc (a := -M) (b := M) H.neg_le (c := z) (d := z')
      have hl := H.abs_mixtureAdjoint_sub_le (f := ℓ) H.integrable_score_env.abs
        (fun x => (abs_mul _ _).symm.le) (hproj z) (hproj z')
        (H.integrable_score_kernel _ (hproj z)) (H.integrable_score_kernel _ (hproj z'))
      have h1 : Lℓ * |((projIcc (-M) M H.neg_le z : Icc (-M) M) : ℝ) -
          projIcc (-M) M H.neg_le z'| ≤ Lℓ * |z - z'| := mul_le_mul_of_nonneg_left hp hL0
      have h2 : T⁻¹ * (Lℓ * |z - z'|) ≤ |z - z'| := by
        rw [inv_mul_le_iff₀ hTpos]
        have : Lℓ ≤ T := by linarith
        nlinarith [abs_nonneg (z - z')]
      calc T⁻¹ * |mixtureAdjoint μ p ℓ (projIcc (-M) M H.neg_le z) -
            mixtureAdjoint μ p ℓ (projIcc (-M) M H.neg_le z')|
          ≤ T⁻¹ * (Lℓ * |z - z'|) :=
            mul_le_mul_of_nonneg_left (hl.trans h1) (inv_nonneg.2 hTpos.le)
        _ ≤ |z - z'| := h2
  have hkℓint : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ z ∂ν, |z| ≤ M) →
      ∫ z, kℓ z ∂ν = T⁻¹ * ∫ z, mixtureAdjoint μ p ℓ z ∂ν + 1 / 2 := by
    intro ν _ hν
    have il : Integrable (mixtureAdjoint μ p ℓ) ν := integrable_of_ae_abs_le hadjm
      (by filter_upwards [hν] with z hz using H.abs_mixtureAdjoint_score_le hz)
    have e : ∫ z, kℓ z ∂ν = ∫ z, (T⁻¹ * mixtureAdjoint μ p ℓ z + 1 / 2) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hν] with z hz
      simp only [kℓ]
      rw [projIcc_of_mem H.neg_le (abs_le.1 hz)]
    rw [e, integral_add (il.const_mul _) (integrable_const _), integral_const_mul]
    simp
  set C := max C1 ((1 + T * C1) / I) with hC
  refine ⟨C, lt_max_of_lt_left hC1pos, fun t η η' _ _ hη hη' D hD1 hD2 => ?_⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD1
  have hg := step1 t η η' hη hη' D hD1 hD2
  refine ⟨?_, fun g hg' => (hg g hg').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0)⟩
  have hY := hg kℓ hkℓmem
  rw [hkℓint η hη, hkℓint η' hη', add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_inv,
    abs_of_pos hTpos, inv_mul_le_iff₀ hTpos] at hY
  have h1 := hD1
  simp only [mixtureDerivFst] at h1
  rw [← hI] at h1
  have htI : |t| * I ≤ D + T * (C1 * D) := by
    have e : t * I = -(-(t * I) - (∫ z, mixtureAdjoint μ p ℓ z ∂η -
        ∫ z, mixtureAdjoint μ p ℓ z ∂η')) -
        (∫ z, mixtureAdjoint μ p ℓ z ∂η - ∫ z, mixtureAdjoint μ p ℓ z ∂η') := by ring
    rw [← abs_of_pos hIpos, ← abs_mul, e]
    refine (abs_sub _ _).trans (add_le_add ?_ hY)
    rwa [abs_neg]
  have ht : |t| ≤ (1 + T * C1) / I * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hIpos]
    linarith
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0)

end MixtureInvertibilityHyp

end Kernel

end ZEstimator

end EmpiricalProcess
