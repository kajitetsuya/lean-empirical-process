/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# The covariance of the empirical quantile process limit (Example 3.10.25)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.25 (p. 533) and, with one level, Example 3.10.22 (pp. 531–532): the limit of the
empirical quantile process `√n(𝔽ₙ⁻¹ − F⁻¹)` in `ℓ^∞(T)` is a centered Gaussian process with
covariance function `(s ∧ t − s t) / (f(F⁻¹(s)) f(F⁻¹(t)))`.

## Main declarations

* `covariance_negIicDiv` — `cov(−1{X ≤ x}/a, −1{X ≤ y}/b) = (F(x ∧ y) − F(x)F(y))/(ab)`.
* `weakConv_empiricalQuantileProcess_marginals` — under the hypotheses of
  `weakConv_empiricalQuantileProcess` (`Statistics/QuantileMap.lean`), the limit law `L` of the
  empirical quantile process has, for levels `p_1, …, p_k ∈ T`, the centered normal marginal
  `N(0, Σ)` with `Σ_{jl} = (p_j ∧ p_l − p_j p_l) / (a(p_j) a(p_l))`; with `k = 1` this is the
  variance `p(1 − p)/a(p)²` of Example 3.10.22.
* Non-vacuity: the uniform law on `[0, 1]` with levels `T = [1/4, 3/4]`, `ξ_p = p`, `a_p = 1`.

## Deviations

* The book's slope `f(F⁻¹(p))` is the slope `a_p` of the uniform expansion
  `F(x) = p + a_p(x − ξ_p) + o(|x − ξ_p|)` used in `weakConv_empiricalQuantileProcess` (the book:
  `F` with a continuous positive derivative near `[F⁻¹(p), F⁻¹(q)]`). `F(ξ_p) = p` follows from the
  expansion; no continuity of `F` elsewhere is needed, and the covariance holds for every index set
  `T` of levels.
* The finite-dimensional laws are identified through the multivariate central limit theorem for
  the linearized statistics (`map_eq_of_weakConv_of_linearOn`), not through the Brownian bridge
  representation `−𝔾(F(ξ_p))/a_p` of the book; the Gaussian process with this covariance is
  determined by these laws among tight laws (`eq_of_isCenteredGaussianProcess_coord`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set

section Covariance

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The scaled half-line indicator `x ↦ −1{x ≤ t}/c`. -/
noncomputable def negIicDiv (t c : ℝ) (x : ℝ) : ℝ := -(Iic t).indicator (fun _ => (1 : ℝ)) x / c

theorem measurable_negIicDiv (t c : ℝ) : Measurable (negIicDiv t c) :=
  ((measurable_const.indicator measurableSet_Iic).neg).div_const c

theorem memLp_negIicDiv (t c : ℝ) : MemLp (negIicDiv t c) 2 P :=
  MemLp.of_bound (measurable_negIicDiv t c).aestronglyMeasurable (|c⁻¹|) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, negIicDiv, div_eq_mul_inv, abs_mul, abs_neg]
    by_cases hx : x ∈ Iic t <;> simp [hx])

theorem integral_negIicDiv (t c : ℝ) : ∫ x, negIicDiv t c x ∂P = -cdf P t / c := by
  unfold negIicDiv
  rw [integral_div, integral_neg, integral_indicator_const _ measurableSet_Iic, smul_eq_mul,
    mul_one, cdf_eq_real]

/-- `cov(−1{X ≤ s}/a, −1{X ≤ t}/b) = (F(s ∧ t) − F(s) F(t)) / (a b)`. -/
theorem covariance_negIicDiv (s t a b : ℝ) :
    cov[negIicDiv s a, negIicDiv t b; P] = (cdf P (min s t) - cdf P s * cdf P t) / (a * b) := by
  rw [covariance_eq_sub (memLp_negIicDiv P s a) (memLp_negIicDiv P t b), integral_negIicDiv,
    integral_negIicDiv]
  have e : (negIicDiv s a * negIicDiv t b) =
      fun x => (Iic (min s t)).indicator (fun _ => (1 : ℝ)) x / (a * b) := by
    funext x
    simp only [Pi.mul_apply, negIicDiv]
    by_cases hs : x ≤ s <;> by_cases ht : x ≤ t <;>
      simp [hs, ht, div_mul_div_comm]
  rw [e, integral_div, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    ← cdf_eq_real]
  ring

end Covariance

section QuantileMarginals

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Example 3.10.25, the covariance of the limit** (van der Vaart and Wellner (2023), p. 533):
under the uniform expansion `F(x) = p + a_p(x − ξ_p) + o(|x − ξ_p|)` (uniformly in `p ∈ T`) with
`a_p ≥ a₀ > 0`, the empirical quantile process `√n(𝔽ₙ⁻¹ − F⁻¹)` converges in `ℓ^∞(T)` to a law
`L` whose marginal at levels `p_1, …, p_k ∈ T` is the centered normal law with covariance matrix
`Σ_{jl} = (p_j ∧ p_l − p_j p_l) / (a(p_j) a(p_l))` (the book's
`(s ∧ t − s t) / (f(F⁻¹(s)) f(F⁻¹(t)))`). -/
theorem weakConv_empiricalQuantileProcess_marginals {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |cdf P x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|) :
    ∃ L : Measure (LInf T), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n •
        (genInvLInf T (empCdfLInf (fun i : Fin n => canonSample i ω)) -
          genInvLInf T (cdfLInf P))) atTop L ∧
      ∀ k (p : Fin k → T), L.map (coordVec p) = multivariateGaussian 0
        (Matrix.of fun j l => (min (p j : ℝ) (p l) - p j * p l) / (a (p j) * a (p l))) := by
  obtain ⟨ν, hν, -, hw, -, hq⟩ := weakConv_empiricalQuantileProcess P ha₀ ha hexp
  have hcI := continuous_iicEval
  have hcD := continuous_genInvDeriv (T := T) (ξ := ξ) ha₀ ha
  refine ⟨(ν.map iicEval).map (genInvDeriv T ξ a), inferInstance, hq, fun k p => ?_⟩
  -- `F(ξ_p) = p`
  have hfix : ∀ q ∈ T, cdf P (ξ q) = q := by
    intro q hq
    obtain ⟨δ, hδ, hd⟩ := hexp 1 one_pos
    have := hd q hq (ξ q) (by simpa using hδ)
    simp only [sub_self, mul_zero, abs_zero] at this
    linarith [abs_nonpos_iff.1 this]
  set f : Fin k → ℝ → ℝ := fun j => negIicDiv (ξ (p j)) (a (p j)) with hfdef
  set ψ : LInf iicIndicatorClass → EuclideanSpace ℝ (Fin k) :=
    fun z => coordVec p (genInvDeriv T ξ a (iicEval z)) with hψdef
  have hψc : Continuous ψ := (continuous_coordVec p).comp (hcD.comp hcI)
  have hψapply : ∀ z j, ψ z j = -z (iicFn (ξ (p j))) / a (p j) := by
    intro z j
    simp only [hψdef, coordVec, PiLp.toLp_apply, genInvDeriv_apply ha₀ ha, iicEval_apply]
  have hmap : ((ν.map iicEval).map (genInvDeriv T ξ a)).map (coordVec p) = ν.map ψ := by
    rw [Measure.map_map (continuous_coordVec p).measurable hcD.measurable,
      Measure.map_map ((continuous_coordVec p).comp hcD).measurable hcI.measurable]
    rfl
  rw [hmap]
  have hN := weakConv_empiricalVec (μ := canonLaw P) (X := canonSample) (f := f)
    (fun i => measurable_canonSample i) (fun j => measurable_negIicDiv _ _)
    (fun j => memLp_comp_canonSample_zero (memLp_negIicDiv P _ _))
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  have hcov : empiricalCovMatrix (canonLaw P) canonSample f =
      Matrix.of fun j l => (min (p j : ℝ) (p l) - p j * p l) / (a (p j) * a (p l)) := by
    ext j l
    rw [empiricalCovMatrix_canonLaw_apply P (fun j => measurable_negIicDiv _ _),
      covariance_negIicDiv]
    simp only [Matrix.of_apply]
    rw [(monotone_cdf P).map_min, hfix _ (p j).2, hfix _ (p l).2]
  rw [← hcov]
  refine map_eq_of_weakConv_of_linearOn hw ⊤ (ae_of_all _ fun _ => Submodule.mem_top)
    (ψ := ψ) ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩ hψc.continuousOn ?_ hN
  · ext j
    simp only [hψapply, PiLp.add_apply, FunLike.coe_add, Pi.add_apply]
    ring
  · ext j
    simp only [hψapply, PiLp.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · refine Eventually.of_forall fun n ω => ⟨Submodule.mem_top, ?_⟩
    ext j
    rw [hψapply]
    simp only [empiricalVec, PiLp.toLp_apply, empProcLInf_apply]
    have hmean : ∫ ω, (f j ∘ canonSample 0) ω ∂(canonLaw P) = ∫ x, f j x ∂P := by
      have h := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
        (measurable_negIicDiv (ξ (p j)) (a (p j))).aestronglyMeasurable
      rw [map_canonSample] at h
      exact h.symm
    rw [hmean, hfdef, integral_negIicDiv, empProc,
      ← Fin.sum_univ_eq_sum_range (fun i => negIicDiv (ξ (p j)) (a (p j)) (canonSample i ω))]
    show -((Real.sqrt n)⁻¹ * ∑ i : Fin n, ((Iic (ξ (p j))).indicator (fun _ => (1 : ℝ))
      (canonSample i ω) - ∫ z, (Iic (ξ (p j))).indicator (fun _ => (1 : ℝ)) z ∂P)) / a (p j) = _
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, ← cdf_eq_real]
    simp only [negIicDiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring

/-- Non-vacuity of `weakConv_empiricalQuantileProcess_marginals`: for the uniform law on
`[0, 1]` and levels `T = [1/4, 3/4]` (`ξ_p = p`, `a_p = 1`), the empirical quantile process has a
limit whose marginals are `N(0, (p_j ∧ p_l − p_j p_l))`, the Brownian bridge covariance. -/
example : ∃ L : Measure (LInf (Icc (1 / 4 : ℝ) (3 / 4))), IsProbabilityMeasure L ∧
    WeakConv (fun _ : ℕ => canonLaw unifUnitIcc) (fun n ω => Real.sqrt n •
      (genInvLInf (Icc (1 / 4 : ℝ) (3 / 4)) (empCdfLInf (fun i : Fin n => canonSample i ω)) -
        genInvLInf (Icc (1 / 4 : ℝ) (3 / 4)) (cdfLInf unifUnitIcc))) atTop L ∧
    ∀ k (p : Fin k → Icc (1 / 4 : ℝ) (3 / 4)), L.map (coordVec p) = multivariateGaussian 0
      (Matrix.of fun j l => (min (p j : ℝ) (p l) - p j * p l) / (1 * 1)) := by
  refine weakConv_empiricalQuantileProcess_marginals unifUnitIcc (ξ := id) (a := fun _ => 1)
    (a₀ := 1) one_pos (fun _ _ => le_rfl) fun η hη => ⟨1 / 4, by norm_num, fun p hp x hx => ?_⟩
  have hx' := abs_lt.1 hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by simp only [id] at hx'; linarith [hp.1],
    by simp only [id] at hx'; linarith [hp.2]⟩
  rw [cdf_unifUnitIcc hx01]
  simp only [id, one_mul, sub_self, abs_zero]
  positivity

end QuantileMarginals

end EmpiricalProcess
