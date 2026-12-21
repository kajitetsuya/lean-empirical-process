/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionLimitPoints
import EmpiricalProcess.Statistics.ConvolutionGeneral
import EmpiricalProcess.Literature.FangSantosOpen
import EmpiricalProcess.Literature.FangSantosQMD

/-!
# Local asymptotic normality of i.i.d. experiments (Example 3.12.1, Problem 3.12.2)

van der Vaart and Wellner (2023), §3.12, Example 3.12.1 (p. 560) and Problem 3.12.2 (p. 568), in
the set-up of `EmpiricalProcess.Statistics.Convolution`.

Let `X₁, …, Xₙ` be i.i.d. with law `P` on `𝒳`. For every `h` in a set `H` of score functions
there is a path `t ↦ P_{h,t}` of probability measures differentiable in quadratic mean at `0`
with score `h` (`DifferentiableInQuadraticMeanPath`, the display of p. 560), and the local
experiments are `P_{n,h} = (P_{h,1/√n})ⁿ` on `𝒳ⁿ` (`iidLocalExperiment`). The example asserts
that these experiments are asymptotically normal (by Lemma 3.11.11) and that a parameter
`κ(P)` with `(κ(P_{h,t}) − κ(P))/t → κ̇(h)` gives a regular sequence of parameters
`κ(P_{n,h})` for the norming operators `rₙ = √n`.

## Main results

* `asymptoticallyNormal_iidLocalExperiment`: **Example 3.12.1, asymptotic normality**, for any
  real inner product space `H` with a map `h ↦ ġ_h` into measurable scores that preserves inner
  products, `⟨h₁, h₂⟩ = P ġ_{h₁} ġ_{h₂}`.
* `regularParameter_iidLocalExperiment`: **Example 3.12.1, regularity of `κ(Pₙ,ₕ)`**.
* `asymptoticallyNormal_and_regularParameter_of_tangent`: **Example 3.12.1** as stated, with `H`
  a linear subspace of `L₂(P)` each element of which is (a.e. equal to) the score of a path, and
  `κ̇ : L₂(P) → B` continuous and linear.
* `DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio_inv_sqrt`: the local
  asymptotic normality expansion along `t = 1/√n`, without assuming `P_{h,0} = P`.
* `DifferentiableInQuadraticMeanPath.comp_const_mul`, `differentiableInQuadraticMeanPath_const`,
  `gaussShift_eq_gaussianReal`, `differentiableInQuadraticMeanPath_gaussianReal`: tools for the
  non-vacuity example (the normal location model `N(ct, 1)` with score `x ↦ cx`).
* `map_sum_mul_map_ofLp_multivariateGaussian`: the image of `N_k(0, S)` under `y ↦ ∑ aⱼ yⱼ` is
  `N(0, aᵀSa)`.

Problem 3.12.2 (parametric models, `P_θ` differentiable in quadratic mean at `θ₀`; the optimal
variance for `q(θ)`; is `q(θ)` always regular?):

* `DifferentiableInQuadraticMeanAt`, `DifferentiableInQuadraticMeanAt.path`: the condition of the
  problem, and the resulting paths `t ↦ P_{θ₀ + tc}` with scores `ℓ̇(c)`.
* `asymptoticallyNormal_parametric`, `regularParameter_parametric`,
  `regularParameter_parametric_of_hasFDerivAt`: with the information inner product on the
  parameter space, the local experiments `(P_{θ₀ + c/√n})ⁿ` are asymptotically normal and every
  parameter differentiable at `θ₀` is regular.
* `exists_gaussian_add_of_regularEstimator_parametric`: the limit law of every regular estimator
  sequence of a real `q(θ)` is `N(0, ‖q̇‖²) ∗ W`; `norm_sq_eq_dotProduct_inv_gram`:
  `‖q̇‖² = q̇ᵀI⁻¹q̇` for the information matrix `I` (the optimal variance).
* `exists_comp_eq_iff_ker_le`, `not_exists_comp_eq_of_ker`: when the information may be singular,
  a derivative of `q` on the tangent space exists iff `q̇` vanishes on the directions with zero
  score; otherwise the parameter is not regular.

## Generality and deviations

* `H` is any real inner product space together with a score map `ġ : H → (𝒳 → ℝ)` such that
  `⟨h₁, h₂⟩ = ∫ ġ_{h₁} ġ_{h₂} dP`. The book's `H ⊆ L₂(P)` is the case where `ġ_h` is a
  representative of `h` (`asymptoticallyNormal_and_regularParameter_of_tangent`). Linearity of
  `ġ` is not assumed (it follows almost surely from the inner-product identity). The scores must
  be measurable; without measurability the path condition does not force `ġ_h ∈ L₂(P)`
  (`exists_differentiableInQuadraticMeanPath_not_memLp_bot`). Square integrability and `Pġ_h = 0`
  are derived.
* The path for `h = 0` is the constant path `P_{0,t} = P` (`hpath0`), so that `P_{n,0} = Pⁿ` as in
  the book. No other path needs to pass through `P` at `t = 0`.
* For the parameter only the limit `t ↓ 0` is used (the book takes `t → 0`), and `κ̇` is only
  required on `H` (the book takes `κ̇ : L₂(P) → B`; its restriction to `H` is what enters).
  `B` is any real normed space.
* The norming operators are `rₙ = √n · id`, as linear maps `B → B`.
* The remarks of the example on regular estimators (regularity as a uniformity in reaching the
  limit law) and on the adjoint `κ̇*` are explanatory and are not formalized.
* Problem 3.12.2: the parameter space is a real inner product space `E` whose inner product is the
  Fisher information `⟨c, c'⟩ = P_{θ₀} ℓ̇(c) ℓ̇(c')` (for `Θ ⊆ ℝᵏ` with nonsingular information,
  `ℝᵏ` with `⟨c, c'⟩ = cᵀIc'`); the condition `o(‖θ − θ₀‖²)` is taken for this norm, which is
  equivalent to the Euclidean norm when `I` is nonsingular. `P_θ` is defined for all `θ ∈ E`; only
  `θ` near `θ₀` enters, so an open `Θ` is covered by extending the model arbitrarily. The singular
  case is answered by the linear-algebra criterion `exists_comp_eq_iff_ker_le`; a concrete model
  with zero score and a non-regular `q` (such as `N(θ³, 1)` at `0` with `q(θ) = θ`) is not
  formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

section LAN

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}

/-- **Local asymptotic normality along `t = 1/√n`** (Lemma 3.11.11, p. 554, for paths): if
`t ↦ Pₜ` is differentiable in quadratic mean at `0` with measurable score `g`, then under `Pⁿ`
the event that the likelihood ratio `Lₙ = dP_{1/√n}ⁿ/dPⁿ` is positive and
`|log Lₙ − (𝔾ₙ g − ½ Pg²)| ≤ ε` has probability tending to one. Unlike
`DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio`, `P₀ = P` is not
assumed. -/
theorem DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio_inv_sqrt
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P) {y | ¬(0 < likelihoodRatio
      (Measure.pi fun _ : Fin n => Pt (1 / Real.sqrt n)) (Measure.pi fun _ : Fin n => P) y ∧
      |Real.log (likelihoodRatio (Measure.pi fun _ : Fin n => Pt (1 / Real.sqrt n))
        (Measure.pi fun _ : Fin n => P) y) -
        (empProc P g y - (∫ x, g x ^ 2 ∂P) / 2)| ≤ ε)}) atTop (𝓝 0) := by
  have hg0 := hpath.integral_eq_zero hgm
  have hdqm := hpath.differentiableInQuadraticMean_of_ne_zero one_ne_zero
  simp only [one_mul] at hdqm
  have hrem := tendsto_pi_lanRemainderSmall_compl_of_dqm hgm hdqm hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
    (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [likelihoodRatio_pi_ae P (Pt (1 / Real.sqrt n)) (Fin n)] with y hLR hy
  intro hrs
  obtain ⟨hpos, hle⟩ := hrs
  refine hy ⟨by rw [hLR]; exact Finset.prod_pos fun i _ => hpos i, ?_⟩
  rw [hLR, Real.log_prod fun i _ => (hpos i).ne', empProc, hg0]
  convert hle using 2
  simp only [sub_zero]
  ring

end LAN

section Path

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Reparametrization of a path**: if `t ↦ Pₜ` is differentiable in quadratic mean at `0` with
score `g`, then so is `t ↦ P_{ct}`, `c ≠ 0`, with score `cg`. -/
theorem DifferentiableInQuadraticMeanPath.comp_const_mul {P : Measure 𝒳} {Pt : ℝ → Measure 𝒳}
    {g : 𝒳 → ℝ} (hpath : DifferentiableInQuadraticMeanPath P Pt g) {c : ℝ} (hc : c ≠ 0) :
    DifferentiableInQuadraticMeanPath P (fun t => Pt (c * t)) fun x => c * g x := by
  unfold DifferentiableInQuadraticMeanPath at hpath ⊢
  have hct : Tendsto (fun t : ℝ => c * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hc ht
  have hlim := ENNReal.Tendsto.const_mul (hpath.comp hct)
    (Or.inr (ENNReal.ofReal_ne_top (r := c ^ 2)))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  field_simp

/-- The constant path `Pₜ = P` is differentiable in quadratic mean with score `0`. -/
theorem differentiableInQuadraticMeanPath_const (P : Measure 𝒳) :
    DifferentiableInQuadraticMeanPath P (fun _ => P) fun _ => 0 := by
  unfold DifferentiableInQuadraticMeanPath
  simp

/-- The law `gaussShift t` (`N(0, 1)` with density `exp(tx − t²/2)`) is `N(t, 1)`. -/
theorem gaussShift_eq_gaussianReal (t : ℝ) : gaussShift t = gaussianReal t 1 := by
  have hac : gaussianReal t 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous t one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac, gaussShift]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_gaussianReal_shift t] with x hx
  rw [hx]
  rfl

/-- **The normal location model is differentiable in quadratic mean in every direction**: the
path `t ↦ N(ct, 1)` has score `x ↦ cx` at `N(0, 1)`. -/
theorem differentiableInQuadraticMeanPath_gaussianReal (c : ℝ) :
    DifferentiableInQuadraticMeanPath (gaussianReal 0 1) (fun t => gaussianReal (c * t) 1)
      fun x => c * x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using differentiableInQuadraticMeanPath_const (gaussianReal 0 1)
  · have h := differentiableInQuadraticMeanPath_gaussShift.comp_const_mul hc
    simp only [gaussShift_eq_gaussianReal, id_eq] at h
    exact h

end Path

section Gaussian

/-- **Linear images of a multivariate normal law**: the image of `N_k(0, S)` (as a law on
`ℝᵏ`) under `y ↦ ∑ aⱼ yⱼ` is `N(0, ∑ⱼ ∑ₗ aⱼ aₗ Sⱼₗ)`. -/
theorem map_sum_mul_map_ofLp_multivariateGaussian {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (a : Fin k → ℝ) :
    ((multivariateGaussian 0 S).map WithLp.ofLp).map (fun y : Fin k → ℝ => ∑ j, a j * y j) =
      gaussianReal 0 (∑ j, ∑ l, a j * a l * S j l).toNNReal := by
  set M := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S with hMdef
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := ∑ j, a j • EuclideanSpace.proj j with hLdef
  have hL : ∀ x : EuclideanSpace ℝ (Fin k), L x = ∑ j, a j * x j := by
    intro x
    simp [hLdef]
  rw [Measure.map_map (by fun_prop) (PiLp.continuous_ofLp 2 _).measurable]
  have hcomp : ((fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ WithLp.ofLp) = ⇑L := by
    funext x
    simp only [Function.comp_apply, hL]
  rw [hcomp, IsGaussian.map_eq_gaussianReal L]
  have hmean : M[L] = 0 := by
    have := ContinuousLinearMap.integral_comp_comm L (IsGaussian.integrable_id (μ := M))
    simp only [id_eq] at this
    rw [this, hMdef, integral_id_multivariateGaussian, map_zero]
  have hcoord : ∀ j : Fin k, MemLp (fun x : EuclideanSpace ℝ (Fin k) => a j * x j) 2 M :=
    fun j => (IsGaussian.memLp_dual M (EuclideanSpace.proj j) 2 (by simp)).const_mul _
  have hvar : Var[⇑L; M] = ∑ j, ∑ l, a j * a l * S j l := by
    have hLf : (⇑L) = fun x : EuclideanSpace ℝ (Fin k) => ∑ j, a j * x j := funext hL
    rw [hLf, variance_fun_sum hcoord]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hMdef,
      covariance_eval_multivariateGaussian hS]
    ring
  rw [hmean, hvar]

end Gaussian

section Experiment

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **The local i.i.d. experiments of Example 3.12.1** (p. 560): `P_{n,h} = (P_{h,1/√n})ⁿ` on
`𝒳ⁿ`, for a family of paths `t ↦ P_{h,t}`, `h ∈ H`. -/
noncomputable def iidLocalExperiment (path : H → ℝ → Measure 𝒳) (n : ℕ) (h : H) :
    Measure (Fin n → 𝒳) :=
  Measure.pi fun _ : Fin n => path h (1 / Real.sqrt n)

/-- **Example 3.12.1, asymptotic normality** (p. 560, by Lemma 3.11.11). Let `H` be a real inner
product space, `ġ : H → (𝒳 → ℝ)` a map into measurable functions with
`⟨h₁, h₂⟩ = ∫ ġ_{h₁} ġ_{h₂} dP`, and for every `h` let `t ↦ P_{h,t}` be a path of probability
measures differentiable in quadratic mean at `0` with score `ġ_h`, the path for `h = 0` being
constant. Then the experiments `P_{n,h} = (P_{h,1/√n})ⁿ` are asymptotically normal: with
`Δₙ,ₕ = log dPₙ,ₕ/dPₙ,₀ + ½‖h‖²`, the vectors `(Δₙ,ₕⱼ)ⱼ` converge under `Pⁿ` to the centred normal
law with covariance `⟨hᵢ, hⱼ⟩`. -/
theorem asymptoticallyNormal_iidLocalExperiment {P : Measure 𝒳} [IsProbabilityMeasure P]
    {path : H → ℝ → Measure 𝒳} [∀ h t, IsProbabilityMeasure (path h t)]
    {score : H → 𝒳 → ℝ} (hsm : ∀ h, Measurable (score h))
    (hdqm : ∀ h, DifferentiableInQuadraticMeanPath P (path h) (score h))
    (hinner : ∀ h₁ h₂, ⟪h₁, h₂⟫ = ∫ x, score h₁ x * score h₂ x ∂P)
    (hpath0 : path 0 = fun _ => P) :
    AsymptoticallyNormal (iidLocalExperiment path) := by
  set Q := iidLocalExperiment path with hQdef
  have hQ0 : ∀ n, Q n 0 = Measure.pi fun _ : Fin n => P := fun n => by
    simp only [hQdef, iidLocalExperiment, hpath0]
  have hnorm : ∀ h, ‖h‖ ^ 2 = ∫ x, score h x ^ 2 ∂P := fun h => by
    rw [← real_inner_self_eq_norm_sq, hinner]
    simp only [sq]
  have h2 : ∀ h, MemLp (score h) 2 P := fun h => (hdqm h).memLp_two (hsm h)
  have hcent : ∀ h, ∫ x, score h x ∂P = 0 := fun h => (hdqm h).integral_eq_zero (hsm h)
  -- the good event of the expansion
  have hlan : ∀ h (ε : ℝ), 0 < ε → Tendsto (fun n : ℕ => Q n 0 {y | ¬(0 < likelihoodRatio
      (Q n h) (Q n 0) y ∧ |Real.log (likelihoodRatio (Q n h) (Q n 0) y) -
        (empProc P (score h) y - (∫ x, score h x ^ 2 ∂P) / 2)| ≤ ε)}) atTop (𝓝 0) := by
    intro h ε hε
    have := (hdqm h).tendsto_measure_logLikelihoodRatio_inv_sqrt (hsm h) hε
    simp only [hQ0]
    exact this
  set Δ : ∀ n, H → (Fin n → 𝒳) → ℝ := fun n h y =>
    if 0 < likelihoodRatio (Q n h) (Q n 0) y then
      Real.log (likelihoodRatio (Q n h) (Q n 0) y) + ‖h‖ ^ 2 / 2
    else empProc P (score h) y with hΔ
  refine ⟨Δ, fun n h => ae_of_all _ fun y hy => ?_, fun h => ?_, fun k hs => ?_⟩
  · simp only [hΔ, hy, ↓reduceIte, add_sub_cancel_right, Real.exp_log hy]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlan h 1 one_pos)
      (fun _ => zero_le) fun n => measure_mono fun y hy => ?_
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hy]
    simp
  · set f : Fin k → 𝒳 → ℝ := fun j => score (hs j) with hfdef
    have hf : ∀ j, Measurable (f j) := fun j => hsm (hs j)
    have hf2 : ∀ j, MemLp (f j) 2 P := fun j => h2 (hs j)
    have hS := posSemidef_covMatrixOf hf hf2
    set M := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (covMatrixOf P f) with hMdef
    have hν : IsProbabilityMeasure (M.map WithLp.ofLp) :=
      (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).aemeasurable).2 inferInstance
    refine ⟨M.map WithLp.ofLp, hν, ?_, fun a => ?_⟩
    · have hw := (weakConv_pi_empProcVec hf hf2).map (PiLp.continuous_ofLp 2 _)
      have hQfun : (fun n => Q n 0) = fun n => Measure.pi fun _ : Fin n => P := funext hQ0
      rw [hQfun]
      refine hw.of_distTendstoOuterProb fun ε hε => ?_
      have hsum : Tendsto (fun n : ℕ => ∑ j, Q n 0 {y | ¬(0 < likelihoodRatio (Q n (hs j))
          (Q n 0) y ∧ |Real.log (likelihoodRatio (Q n (hs j)) (Q n 0) y) -
            (empProc P (f j) y - (∫ x, f j x ^ 2 ∂P) / 2)| ≤ ε)}) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ => hlan (hs j) ε hε
      simp only [hQ0] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun n => ?_
      refine (measure_mono fun y hy => ?_).trans (measure_iUnion_fintype_le _ _)
      simp only [mem_ofPred_eq] at hy
      simp only [mem_iUnion, mem_ofPred_eq]
      by_contra hall
      push Not at hall
      refine (not_le.2 hy) ((dist_pi_le_iff hε.le).2 fun j => ?_)
      obtain ⟨hpos, hle⟩ := hall j
      have hΔj : Δ n (hs j) y = Real.log (likelihoodRatio (Q n (hs j))
          (Measure.pi fun _ : Fin n => P) y) + (∫ x, f j x ^ 2 ∂P) / 2 := by
        simp only [hΔ, hQ0, hpos, ↓reduceIte, hnorm, hfdef]
      rw [hΔj, Real.dist_eq]
      rw [abs_sub_comm] at hle
      calc |empProc P (f j) y - (Real.log (likelihoodRatio (Q n (hs j))
            (Measure.pi fun _ : Fin n => P) y) + (∫ x, f j x ^ 2 ∂P) / 2)|
          = |empProc P (f j) y - (∫ x, f j x ^ 2 ∂P) / 2 - Real.log (likelihoodRatio
              (Q n (hs j)) (Measure.pi fun _ : Fin n => P) y)| := by ring_nf
        _ ≤ ε := hle
    · rw [map_sum_mul_map_ofLp_multivariateGaussian hS a]
      have hcov : ∀ j l, covMatrixOf P f j l = ⟪hs j, hs l⟫ := by
        intro j l
        simp only [covMatrixOf, Matrix.of_apply]
        rw [covariance_eq_sub (hf2 j) (hf2 l), hinner]
        simp only [hfdef, hcent, mul_zero, sub_zero]
        rfl
      have hq : ∑ j, ∑ l, a j * a l * covMatrixOf P f j l = ‖∑ j, a j • hs j‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hcov]
        ring
      rw [hq]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- The positive numbers `1/√n` tend to `0` from the right. -/
theorem tendsto_one_div_sqrt_natCast_nhdsGT :
    Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact one_div_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))

/-- **Example 3.12.1, regularity of the parameter** (p. 560): if
`(κ(P_{h,t}) − κ(P))/t → κ̇(h)` as `t ↓ 0` for every `h`, with `κ̇ : H → B` continuous and
linear, and the path for `h = 0` is constant, then `κₙ(h) = κ(P_{h,1/√n})` is a regular sequence
of parameters for the norming operators `rₙ = √n`. -/
theorem regularParameter_iidLocalExperiment {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Measure 𝒳} {path : H → ℝ → Measure 𝒳} (hpath0 : path 0 = fun _ => P)
    {κ : Measure 𝒳 → B} {κdot : H →L[ℝ] B}
    (hκ : ∀ h, Tendsto (fun t : ℝ => t⁻¹ • (κ (path h t) - κ P)) (𝓝[>] 0) (𝓝 (κdot h))) :
    RegularParameter (fun n h => κ (path h (1 / Real.sqrt n))) κdot
      (fun n => Real.sqrt n • LinearMap.id) := by
  intro h
  refine ((hκ h).comp tendsto_one_div_sqrt_natCast_nhdsGT).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [hpath0]

/-- **Example 3.12.1** (p. 560) as stated: `H` a linear subspace of `L₂(P)` every element of
which is the score of a path differentiable in quadratic mean (more precisely, almost surely
equal to a measurable score; the path for `0` being constant), `P_{n,h} = (P_{h,1/√n})ⁿ`, and
a parameter with `(κ(P_{h,t}) − κ(P))/t → κ̇(h)` for a continuous linear `κ̇ : L₂(P) → B`.
Then the experiments are asymptotically normal and `κ(Pₙ,ₕ)` is regular for `rₙ = √n`, with
derivative the restriction of `κ̇` to `H`. -/
theorem asymptoticallyNormal_and_regularParameter_of_tangent {P : Measure 𝒳}
    [IsProbabilityMeasure P] (K : Submodule ℝ (Lp ℝ 2 P)) {path : K → ℝ → Measure 𝒳}
    [∀ h t, IsProbabilityMeasure (path h t)]
    (hscore : ∀ h : K, ∃ g : 𝒳 → ℝ, Measurable g ∧ g =ᵐ[P] ((h : Lp ℝ 2 P) : 𝒳 → ℝ) ∧
      DifferentiableInQuadraticMeanPath P (path h) g)
    (hpath0 : path 0 = fun _ => P) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {κ : Measure 𝒳 → B} {κdot : Lp ℝ 2 P →L[ℝ] B}
    (hκ : ∀ h : K, Tendsto (fun t : ℝ => t⁻¹ • (κ (path h t) - κ P)) (𝓝[>] 0)
      (𝓝 (κdot h))) :
    AsymptoticallyNormal (iidLocalExperiment path) ∧
      RegularParameter (fun n h => κ (path h (1 / Real.sqrt n))) (κdot.comp K.subtypeL)
        (fun n => Real.sqrt n • LinearMap.id) := by
  choose g hgm hgae hgdqm using hscore
  refine ⟨asymptoticallyNormal_iidLocalExperiment hgm hgdqm (fun h₁ h₂ => ?_) hpath0,
    regularParameter_iidLocalExperiment hpath0 hκ⟩
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hgae h₁, hgae h₂] with x hx₁ hx₂
  rw [hx₁, hx₂]
  simp [mul_comm]

/-- Non-vacuity of `asymptoticallyNormal_iidLocalExperiment` and
`regularParameter_iidLocalExperiment`: the normal location model at `P = N(0, 1)`, with `H = ℝ`,
paths `t ↦ N(ct, 1)` (score `x ↦ cx`, so that `⟨c₁, c₂⟩ = c₁c₂ = ∫ c₁x c₂x dN(0, 1)`) and the mean
`κ(Q) = ∫ x dQ` (with `κ̇ = id`): the experiments `N(c/√n, 1)ⁿ` are asymptotically normal and
the means `c/√n` are regular for `rₙ = √n`. -/
example : AsymptoticallyNormal (iidLocalExperiment fun (c t : ℝ) => gaussianReal (c * t) 1) ∧
    RegularParameter (fun n c => ∫ x, x ∂gaussianReal (c * (1 / Real.sqrt n)) 1)
      (ContinuousLinearMap.id ℝ ℝ) (fun n => Real.sqrt n • LinearMap.id) := by
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  refine ⟨asymptoticallyNormal_iidLocalExperiment (score := fun c x => c * x)
    (fun c => measurable_const.mul measurable_id) differentiableInQuadraticMeanPath_gaussianReal
    (fun c₁ c₂ => ?_) (by funext t; simp), ?_⟩
  · have : (fun x : ℝ => c₁ * x * (c₂ * x)) = fun x => (c₁ * c₂) * x ^ 2 := by
      funext x; ring
    rw [this, integral_const_mul, hsq, mul_one]
    simp [mul_comm]
  · refine regularParameter_iidLocalExperiment (P := gaussianReal 0 1)
      (path := fun (c t : ℝ) => gaussianReal (c * t) 1) (by funext t; simp)
      (κ := fun Q => ∫ x, x ∂Q) fun c => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [integral_id_gaussianReal, sub_zero, smul_eq_mul, ContinuousLinearMap.id_apply]
    field_simp

end Experiment

section Parametric

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **Differentiability in quadratic mean of a parametric model at `θ₀`** (Problem 3.12.2,
p. 568): with score `ℓ̇ : E → (𝒳 → ℝ)` linear in the direction (`ℓ̇(θ − θ₀) = (θ − θ₀)ᵀℓ̇_{θ₀}`),
`∫ [dP_θ^{1/2} − dP_{θ₀}^{1/2} − ½ ℓ̇(θ − θ₀) dP_{θ₀}^{1/2}]² = o(‖θ − θ₀‖²)` as `θ → θ₀`. As in
`DifferentiableInQuadraticMean`, the square-root densities are taken with respect to
`P_{θ₀} + P_θ` and the integral is a lower Lebesgue integral; the square is divided by
`‖θ − θ₀‖²` inside the integral. -/
def DifferentiableInQuadraticMeanAt [NormedSpace ℝ E] (P : E → Measure 𝒳) (θ₀ : E)
    (score : E →ₗ[ℝ] 𝒳 → ℝ) : Prop :=
  Tendsto (fun θ : E => ∫⁻ x, ENNReal.ofReal (((Real.sqrt ((P θ).rnDeriv (P θ₀ + P θ) x).toReal -
      Real.sqrt ((P θ₀).rnDeriv (P θ₀ + P θ) x).toReal - score (θ - θ₀) x / 2 *
      Real.sqrt ((P θ₀).rnDeriv (P θ₀ + P θ) x).toReal) / ‖θ - θ₀‖) ^ 2) ∂(P θ₀ + P θ))
    (𝓝[≠] θ₀) (𝓝 0)

/-- **Paths through a model differentiable in quadratic mean** (Problem 3.12.2): every line
`t ↦ P_{θ₀ + tc}` is differentiable in quadratic mean at `0` (`DifferentiableInQuadraticMeanPath`)
with score `ℓ̇(c)`. -/
theorem DifferentiableInQuadraticMeanAt.path [NormedSpace ℝ E] {P : E → Measure 𝒳} {θ₀ : E}
    {score : E →ₗ[ℝ] 𝒳 → ℝ} (h : DifferentiableInQuadraticMeanAt P θ₀ score) (c : E) :
    DifferentiableInQuadraticMeanPath (P θ₀) (fun t => P (θ₀ + t • c)) (score c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · unfold DifferentiableInQuadraticMeanPath
    simp
  unfold DifferentiableInQuadraticMeanAt at h
  unfold DifferentiableInQuadraticMeanPath
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hline : Tendsto (fun t : ℝ => θ₀ + t • c) (𝓝[≠] 0) (𝓝[≠] θ₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => θ₀ + t • c := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [smul_eq_zero, hc] using ht
  have hlim := ENNReal.Tendsto.const_mul (h.comp hline)
    (Or.inr (ENNReal.ofReal_ne_top (r := ‖c‖ ^ 2)))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, Pi.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [div_pow, mul_pow, sq_abs]
  field_simp

variable [InnerProductSpace ℝ E]

/-- **Problem 3.12.2, asymptotic normality** (p. 568): for a model `θ ↦ P_θ` differentiable in
quadratic mean at `θ₀` whose parameter space `E` carries the Fisher information inner product
`⟨c, c'⟩ = P_{θ₀} ℓ̇(c) ℓ̇(c')` (for `Θ ⊆ ℝᵏ` with nonsingular information `I`, `E = ℝᵏ` with
`⟨c, c'⟩ = cᵀIc'`), the local experiments `P_{n,c} = (P_{θ₀ + c/√n})ⁿ`, `c ∈ E`, are
asymptotically normal. -/
theorem asymptoticallyNormal_parametric {P : E → Measure 𝒳} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : E} {score : E →ₗ[ℝ] 𝒳 → ℝ} (hsm : ∀ c, Measurable (score c))
    (hdqm : DifferentiableInQuadraticMeanAt P θ₀ score)
    (hinfo : ∀ c c', ⟪c, c'⟫ = ∫ x, score c x * score c' x ∂P θ₀) :
    AsymptoticallyNormal (iidLocalExperiment fun c t => P (θ₀ + t • c)) :=
  asymptoticallyNormal_iidLocalExperiment hsm hdqm.path hinfo (by funext t; simp)

/-- **Problem 3.12.2, regularity** (p. 568): if `q : E → B` has directional derivatives
`(q(θ₀ + tc) − q(θ₀))/t → q̇(c)` as `t ↓ 0` for a continuous linear `q̇`, then
`κₙ(c) = q(θ₀ + c/√n)` is a regular sequence of parameters for `rₙ = √n`, with derivative
`q̇`. In particular (`regularParameter_parametric_of_hasFDerivAt`) every parameter differentiable
at `θ₀` is regular when the information is nonsingular. -/
theorem regularParameter_parametric {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {θ₀ : E} {q : E → B} {qdot : E →L[ℝ] B}
    (hq : ∀ c, Tendsto (fun t : ℝ => t⁻¹ • (q (θ₀ + t • c) - q θ₀)) (𝓝[>] 0) (𝓝 (qdot c))) :
    RegularParameter (fun n c => q (θ₀ + (1 / Real.sqrt n) • c)) qdot
      (fun n => Real.sqrt n • LinearMap.id) := by
  intro c
  refine ((hq c).comp tendsto_one_div_sqrt_natCast_nhdsGT).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp

/-- `regularParameter_parametric` for `q` Fréchet differentiable at `θ₀`. -/
theorem regularParameter_parametric_of_hasFDerivAt {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {θ₀ : E} {q : E → B} {qdot : E →L[ℝ] B} (hq : HasFDerivAt q qdot θ₀) :
    RegularParameter (fun n c => q (θ₀ + (1 / Real.sqrt n) • c)) qdot
      (fun n => Real.sqrt n • LinearMap.id) :=
  regularParameter_parametric fun c => by
    simpa using (hq.hasLineDerivAt c).tendsto_slope_zero_right

/-- **Problem 3.12.2, the optimal limit law** (p. 568): in the setting of
`asymptoticallyNormal_parametric`, for a real parameter `q` differentiable at `θ₀` with
derivative `q̇`, the limit law `L` of every regular estimator sequence of `q(θ₀ + c/√n)` is the
law of `G + W` with `G ~ N(0, ‖q̇‖²)` independent of `W`; `‖q̇‖` is the norm of `q̇` for the
information inner product, `‖q̇‖² = q̇ᵀI⁻¹q̇` (`norm_sq_eq_dotProduct_inv_gram`). -/
theorem exists_gaussian_add_of_regularEstimator_parametric {P : E → Measure 𝒳}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : E} {score : E →ₗ[ℝ] 𝒳 → ℝ}
    (hsm : ∀ c, Measurable (score c)) (hdqm : DifferentiableInQuadraticMeanAt P θ₀ score)
    (hinfo : ∀ c c', ⟪c, c'⟫ = ∫ x, score c x * score c' x ∂P θ₀) {q : E → ℝ}
    {qdot : E →L[ℝ] ℝ} (hq : HasFDerivAt q qdot θ₀) {T : ∀ n, (Fin n → 𝒳) → ℝ}
    {L : Measure ℝ}
    (hRE : RegularEstimator (iidLocalExperiment fun c t => P (θ₀ + t • c))
      (fun n c => q (θ₀ + (1 / Real.sqrt n) • c)) (fun n => Real.sqrt n • LinearMap.id) T L) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G W : Ω' → ℝ),
      IsProbabilityMeasure μ ∧ μ.map G = gaussianReal 0 (‖qdot‖₊ ^ 2) ∧ IndepFun G W μ ∧
      μ.map (fun ω => G ω + W ω) = L := by
  have hP : ∀ n c, IsProbabilityMeasure (iidLocalExperiment (fun c t => P (θ₀ + t • c)) n c) :=
    fun n c => by unfold iidLocalExperiment; infer_instance
  obtain ⟨Ω', mΩ, μ, G, W, hμ, hG, -, -, hind, -, hlaw, -⟩ :=
    convolutionTheoremStatement E ℝ (fun n => Fin n → 𝒳) _ hP _ qdot _ T L
      (asymptoticallyNormal_parametric hsm hdqm hinfo)
      (regularParameter_parametric_of_hasFDerivAt hq) hRE
  refine ⟨Ω', mΩ, μ, G, W, hμ, ?_, hind, hlaw⟩
  have h := hG.2.2 (ContinuousLinearMap.id ℝ ℝ)
  simpa using h

end Parametric

section Gram

open scoped Matrix

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The information bound in coordinates** (Problem 3.12.2): let `v₁, …, vₖ` span an inner
product space `F` and have invertible Gram matrix `Iⱼₗ = ⟨vⱼ, vₗ⟩`. Then every continuous linear
`φ : F → ℝ` has `‖φ‖² = q̇ᵀ I⁻¹ q̇` with `q̇ⱼ = φ(vⱼ)`. With `vⱼ` the coordinate directions of
`ℝᵏ` and the information inner product, `I` is the Fisher information matrix and
`‖q̇‖² = q̇ᵀI⁻¹q̇` is the variance of the optimal limit law in
`exists_gaussian_add_of_regularEstimator_parametric`. -/
theorem norm_sq_eq_dotProduct_inv_gram {k : ℕ} {v : Fin k → F}
    (hv : Submodule.span ℝ (range v) = ⊤)
    (hI : IsUnit (Matrix.of fun j l => ⟪v j, v l⟫).det) (φ : StrongDual ℝ F) :
    ‖φ‖ ^ 2 = (fun j => φ (v j)) ⬝ᵥ ((Matrix.of fun j l => ⟪v j, v l⟫)⁻¹ *ᵥ fun j => φ (v j)) := by
  set I : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l => ⟪v j, v l⟫ with hIdef
  set q : Fin k → ℝ := fun j => φ (v j) with hqdef
  set c : Fin k → ℝ := I⁻¹ *ᵥ q with hcdef
  set w : F := ∑ j, c j • v j with hwdef
  have hIc : I *ᵥ c = q := by
    rw [hcdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hI, Matrix.one_mulVec]
  have hwv : ∀ l, ⟪w, v l⟫ = q l := by
    intro l
    rw [hwdef, sum_inner, ← hIc]
    simp only [real_inner_smul_left, Matrix.mulVec, dotProduct, hIdef, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, mul_comm]
  have hφ : φ = innerSL ℝ w := by
    have := LinearMap.ext_on_range hv (f := (φ : F →ₗ[ℝ] ℝ))
      (g := ((innerSL ℝ w : StrongDual ℝ F) : F →ₗ[ℝ] ℝ)) fun l => by
        simp [hwv l, hqdef]
    exact ContinuousLinearMap.coe_injective this
  rw [hφ, innerSL_apply_norm, ← real_inner_self_eq_norm_sq]
  have hww : ⟪w, w⟫ = c ⬝ᵥ q := by
    calc ⟪w, w⟫ = ⟪w, ∑ l, c l • v l⟫ := by rw [← hwdef]
      _ = ∑ l, c l * ⟪w, v l⟫ := by
          rw [inner_sum]
          simp only [real_inner_smul_right]
      _ = c ⬝ᵥ q := by simp only [hwv, dotProduct]
  rw [hww, dotProduct_comm]

end Gram

section Criterion

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **When is a parameter of a parametric model regular?** (Problem 3.12.2, last question). Let
`L : E → F` be the score map `c ↦ ℓ̇(c)` into `L₂(P_{θ₀})` and `q̇` the derivative of `q` at `θ₀`. A
linear `κ̇` on the tangent space `L(E)` with `κ̇(L c) = q̇(c)` (the derivative required in
Example 3.12.1 along the paths `t ↦ P_{θ₀ + tc}`) exists iff `q̇` vanishes on the kernel of `L`,
the directions with zero score (`q̇` lies in the range of the information). For finite-dimensional
`E`, `κ̇` is automatically continuous. -/
theorem exists_comp_eq_iff_ker_le (L : E →ₗ[ℝ] F) (qdot : E →ₗ[ℝ] ℝ) :
    (∃ κdot : LinearMap.range L →ₗ[ℝ] ℝ, ∀ c, κdot ⟨L c, LinearMap.mem_range_self L c⟩ = qdot c) ↔
      LinearMap.ker L ≤ LinearMap.ker qdot := by
  constructor
  · rintro ⟨κdot, hκ⟩ c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← hκ c]
    have : (⟨L c, LinearMap.mem_range_self L c⟩ : LinearMap.range L) = 0 := Subtype.ext hc
    rw [this, map_zero]
  · intro h
    refine ⟨((LinearMap.ker L).liftQ qdot h).comp L.quotKerEquivRange.symm.toLinearMap,
      fun c => ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    have : L.quotKerEquivRange.symm ⟨L c, LinearMap.mem_range_self L c⟩ =
        Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk L c).symm
    rw [this, Submodule.liftQ_apply]

/-- **The parameter need not be regular** (Problem 3.12.2): if some direction `c` has zero score
(`L c = 0`) but `q̇(c) ≠ 0`, no derivative `κ̇` on the tangent space `L(E)` with `κ̇(L c) = q̇(c)`
exists, so `q(θ)` is not regular relative to the full tangent space spanned by the line paths
`t ↦ P_{θ₀ + tc}`, `c ∈ E`. Relative to a smaller set of local parameters it can be regular (for
`N(θ³, 1)` at `θ₀ = 0`, with `ℓ̇_{θ₀} = 0` and `q(θ) = θ`, trivially so for `H = {0}`). -/
theorem not_exists_comp_eq_of_ker (L : E →ₗ[ℝ] F) (qdot : E →ₗ[ℝ] ℝ) {c : E} (hc : L c = 0)
    (hq : qdot c ≠ 0) :
    ¬ ∃ κdot : LinearMap.range L →ₗ[ℝ] ℝ, ∀ c, κdot ⟨L c, LinearMap.mem_range_self L c⟩ = qdot c :=
  fun h => hq ((exists_comp_eq_iff_ker_le L qdot).1 h hc)

/-- Non-vacuity of `not_exists_comp_eq_of_ker`: for the zero score map on `ℝ` and `q̇ = id`
there is no derivative on the tangent space. -/
example : ¬ ∃ κdot : LinearMap.range (0 : ℝ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ,
    ∀ c, κdot ⟨(0 : ℝ →ₗ[ℝ] ℝ) c, LinearMap.mem_range_self _ c⟩ = (LinearMap.id : ℝ →ₗ[ℝ] ℝ) c :=
  not_exists_comp_eq_of_ker _ _ (c := 1) rfl one_ne_zero

end Criterion

section ParametricExample

/-- The normal location model `θ ↦ N(θ, 1)` on `E = ℝ` (information `1`, so the information inner
product is the usual one) is differentiable in quadratic mean at `0` with score `c ↦ (x ↦ cx)`. -/
theorem differentiableInQuadraticMeanAt_gaussianReal :
    DifferentiableInQuadraticMeanAt (fun θ : ℝ => gaussianReal θ 1) 0
      (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun x : ℝ => x)) := by
  have h := differentiableInQuadraticMeanPath_gaussianReal 1
  unfold DifferentiableInQuadraticMeanPath at h
  unfold DifferentiableInQuadraticMeanAt
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [sub_zero, LinearMap.smulRight_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs]
  refine lintegral_congr fun x => ?_
  congr 1
  field_simp
  rw [sq_abs]
  ring

/-- Non-vacuity of `asymptoticallyNormal_parametric` and
`regularParameter_parametric_of_hasFDerivAt` (the two model hypotheses of
`exists_gaussian_add_of_regularEstimator_parametric`): in the normal location model at `0` with
`q(θ) = θ`, the local experiments `N(c/√n, 1)ⁿ` are asymptotically normal and the parameter is
regular, with `‖q̇‖² = 1`. A regular estimator sequence for this model, the sample mean, is
`regularEstimator_sampleMean` in `EmpiricalProcess.Statistics.ConvolutionParametricEstimator`. -/
example : AsymptoticallyNormal (iidLocalExperiment fun (c t : ℝ) => gaussianReal (0 + t • c) 1) ∧
    RegularParameter (fun n (c : ℝ) => (0 : ℝ) + (1 / Real.sqrt n) • c)
      (ContinuousLinearMap.id ℝ ℝ)
      (fun n => Real.sqrt n • LinearMap.id) ∧
    ‖ContinuousLinearMap.id ℝ ℝ‖ ^ 2 = 1 := by
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  refine ⟨asymptoticallyNormal_parametric (P := fun θ : ℝ => gaussianReal θ 1)
    (fun c => measurable_id'.const_smul c) differentiableInQuadraticMeanAt_gaussianReal
    (fun c c' => ?_), regularParameter_parametric_of_hasFDerivAt
      (q := id) (hasFDerivAt_id (0 : ℝ)), ?_⟩
  · simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    have : (fun x : ℝ => c * x * (c' * x)) = fun x => (c * c') * x ^ 2 := by
      funext x; ring
    rw [this, integral_const_mul, hsq, mul_one]
    simp [mul_comm]
  · rw [ContinuousLinearMap.norm_id]
    norm_num

end ParametricExample

end EmpiricalProcess
