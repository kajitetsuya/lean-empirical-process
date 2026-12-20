/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate central limit theorem for the empirical process

Let `X₀, X₁, …` be i.i.d. with law `P = μ ∘ X₀⁻¹` and let `f₁, …, f_k` be square-integrable
real functions. The vector of empirical-process coordinates
`(𝔾ₙ f₁, …, 𝔾ₙ f_k)`, with `𝔾ₙ f = n^{-1/2} ∑_{i<n} (f(Xᵢ) − Pf)`, converges in distribution to
the centered multivariate Gaussian law with covariance matrix `(Cov(f_j(X₀), f_l(X₀)))_{j,l}`.
These are the finite-dimensional marginals used with Theorem 1.5.4 of van der Vaart and Wellner
(2023), p. 34; the proof uses the Cramér–Wold device (Example 1.3.5, pp. 18–19) and the scalar
central limit theorem.

## Main declarations

* `empiricalVec X f n`: the vector `(𝔾ₙ f_j)_j` in `EuclideanSpace ℝ (Fin k)`.
* `empiricalCovMatrix μ X f`: the covariance matrix `S j l = cov[f j ∘ X 0, f l ∘ X 0; μ]`.
* `posSemidef_empiricalCovMatrix`: `S` is positive semidefinite.
* `tendstoInDistribution_empiricalVec`: `(𝔾ₙ f_j)_j ⇝ N(0, S)` (Mathlib's
  `TendstoInDistribution`, limit the identity under `multivariateGaussian 0 S`).
* `weakConv_empiricalVec`: the same statement as `WeakConv`.

The integrability hypothesis is `MemLp (f j ∘ X 0) 2 μ`, i.e. `f j ∈ L²(P)` with `P = μ ∘ X₀⁻¹`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {k : ℕ} {f : Fin k → 𝒳 → ℝ}

/-- The vector `(𝔾ₙ f_j)_{j < k}` of empirical-process coordinates, with
`𝔾ₙ f = (√n)⁻¹ (∑_{i<n} f(Xᵢ) − n Pf)` and `P = μ ∘ X₀⁻¹`. -/
noncomputable def empiricalVec (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (f : Fin k → 𝒳 → ℝ) (n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => (√n)⁻¹ * (∑ i ∈ Finset.range n, f j (X i ω) - n * μ[f j ∘ X 0])

/-- The covariance matrix `S j l = cov[f j ∘ X 0, f l ∘ X 0; μ]`. -/
noncomputable def empiricalCovMatrix (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (f : Fin k → 𝒳 → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j l => cov[f j ∘ X 0, f l ∘ X 0; μ]

omit [MeasurableSpace 𝒳] in
/-- The quadratic form of the covariance matrix is the variance of the linear combination. -/
theorem dotProduct_empiricalCovMatrix_mulVec (h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ)
    (t : Fin k → ℝ) :
    t ⬝ᵥ empiricalCovMatrix μ X f *ᵥ t = Var[fun ω => ∑ j, t j * f j (X 0 ω); μ] := by
  rw [variance_fun_sum (X := fun j ω => t j * f j (X 0 ω)) fun j => (h2 j).const_mul (t j)]
  simp only [dotProduct, Matrix.mulVec, empiricalCovMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  simp only [Function.comp_def]
  ring

omit [MeasurableSpace 𝒳] in
/-- The covariance matrix of square-integrable coordinates is positive semidefinite. -/
theorem posSemidef_empiricalCovMatrix (h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ) :
    (empiricalCovMatrix μ X f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext j l
    simp [empiricalCovMatrix, covariance_comm]
  · simp [dotProduct_empiricalCovMatrix_mulVec h2]

omit [IsProbabilityMeasure μ] in
/-- The vector `(𝔾ₙ f_j)_j` is measurable. -/
theorem measurable_empiricalVec (hX : ∀ i, Measurable (X i)) (hf : ∀ j, Measurable (f j))
    (n : ℕ) : Measurable (empiricalVec μ X f n) := by
  refine (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp (measurable_pi_iff.2 fun j => ?_)
  exact (Finset.measurable_fun_sum _ fun i _ => (hf j).comp (hX i)).sub_const _ |>.const_mul _

omit [IsProbabilityMeasure μ] in
/-- The vector `(𝔾ₙ f_j)_j` is almost everywhere measurable. -/
theorem aemeasurable_empiricalVec (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hf : ∀ j, Measurable (f j)) (n : ℕ) : AEMeasurable (empiricalVec μ X f n) μ := by
  refine (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun j => ?_)
  exact ((Finset.aemeasurable_fun_sum _ fun i _ =>
    (hf j).comp_aemeasurable (hident i).aemeasurable_fst).sub_const _).const_mul _

omit [MeasurableSpace 𝒳] in
/-- The scalar projection `⟪(𝔾ₙ f_j)_j, t⟫` is `𝔾ₙ` applied to `∑_j t_j f_j`. -/
theorem inner_empiricalVec (h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ) (t : EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) :
    ⟪empiricalVec μ X f n ω, t⟫ = (√n)⁻¹ * (∑ i ∈ Finset.range n, ∑ j, t j * f j (X i ω) -
      n * μ[fun ω => ∑ j, t j * f j (X 0 ω)]) := by
  beta_reduce
  rw [integral_finsetSum (f := fun j ω => t j * f j (X 0 ω)) _
    fun j _ => ((h2 j).integrable one_le_two).const_mul (t j)]
  simp only [empiricalVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    integral_const_mul, Function.comp_apply]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- **Multivariate central limit theorem for the empirical process** (finite-dimensional
marginals, van der Vaart and Wellner 2023, used with Theorem 1.5.4, p. 34; Cramér–Wold device,
Example 1.3.5, pp. 18–19): for i.i.d. `Xᵢ` and `f_j ∘ X₀ ∈ L²(μ)`, the vector `(𝔾ₙ f_j)_j`
converges in distribution to the centered Gaussian law with covariance matrix
`S j l = cov[f j ∘ X 0, f l ∘ X 0; μ]`. The limit is the identity map of `EuclideanSpace ℝ (Fin k)`
under `multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_empiricalVec (hf : ∀ j, Measurable (f j))
    (h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInDistribution (empiricalVec μ X f) atTop id (fun _ => μ)
      (multivariateGaussian 0 (empiricalCovMatrix μ X f)) := by
  have hS := posSemidef_empiricalCovMatrix h2
  refine (MeasureTheory.tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id
    (aemeasurable_empiricalVec hident hf)).2 fun t => ?_
  have hg : Measurable fun x => ∑ j, t j * f j x :=
    Finset.measurable_fun_sum _ fun j _ => (hf j).const_mul _
  have hW2 : MemLp (fun ω => ∑ j, t j * f j (X 0 ω)) 2 μ :=
    memLp_finsetSum _ fun j _ => (h2 j).const_mul (t j)
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (Fin k) => ⟪id x, t⟫)
      (gaussianReal 0 Var[fun ω => ∑ j, t j * f j (X 0 ω); μ].toNNReal)
      (multivariateGaussian 0 (empiricalCovMatrix μ X f)) := by
    refine ⟨by fun_prop, ?_⟩
    have : (fun x : EuclideanSpace ℝ (Fin k) => ⟪id x, t⟫) = innerSL ℝ t := by
      ext x
      simp [real_inner_comm]
    rw [this, IsGaussian.map_eq_gaussianReal,
      ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp only [integral_id_multivariateGaussian, map_zero]
    congr 2
    change Var[fun u => ⟪t, u⟫; _] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      dotProduct_empiricalCovMatrix_mulVec h2]
  have := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i ω => ∑ j, t j * f j (X i ω)) hlaw hW2
    (hindep.comp (fun _ x => ∑ j, t j * f j x) fun _ => hg) fun i => (hident i).comp hg
  have heq : (fun n ω => ⟪empiricalVec μ X f n ω, t⟫) = fun (n : ℕ) ω =>
      (√n)⁻¹ * (∑ i ∈ Finset.range n, ∑ j, t j * f j (X i ω) -
        n * μ[fun ω => ∑ j, t j * f j (X 0 ω)]) := by
    funext n ω
    exact inner_empiricalVec h2 t n ω
  rw [heq]
  exact this

/-- **Multivariate central limit theorem** in the package's weak convergence (Definition 1.3.3):
`(𝔾ₙ f_j)_j ⇝ N(0, S)`, see `tendstoInDistribution_empiricalVec`. -/
theorem weakConv_empiricalVec (hX : ∀ i, Measurable (X i)) (hf : ∀ j, Measurable (f j))
    (h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    WeakConv (fun _ : ℕ => μ) (empiricalVec μ X f) atTop
      (multivariateGaussian 0 (empiricalCovMatrix μ X f)) := by
  have := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ)
    (measurable_empiricalVec hX hf) measurable_id).2
    (tendstoInDistribution_empiricalVec hf h2 hindep hident)
  rwa [Measure.map_id] at this

end EmpiricalProcess
