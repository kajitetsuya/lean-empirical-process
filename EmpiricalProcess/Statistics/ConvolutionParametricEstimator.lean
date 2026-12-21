/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionIID
import EmpiricalProcess.Statistics.LocalMinimax

/-!
# A regular estimator in a parametric model (Problem 3.12.2)

van der Vaart and Wellner (2023), §3.12, Problems and Complements 2 (p. 568), with Example 3.12.1
(p. 560). In the normal location model `θ ↦ N(θ, 1)` on `ℝ` at `θ₀ = 0`, with the parameter
`q(θ) = θ`, the local experiments are `P_{n,c} = N(c/√n, 1)ⁿ` and the parameters
`κₙ(c) = c/√n` with norming `rₙ = √n`. The sample mean `Tₙ(x) = n⁻¹ ∑ᵢ xᵢ` is a regular
estimator sequence, so the convolution theorem for parametric models applies to an actual
estimator.

## Main results

* `map_pi_gaussianReal_sum`: under `N(m, 1)ⁿ`, `n^{-1/2} ∑ᵢ (xᵢ − m)` has law `N(0, 1)`.
* `regularEstimator_sampleMean`: the sample mean is regular, with limit law `N(0, 1)` under
  every `P_{n,c}` (for every `n ≥ 1` the law of `√n(Tₙ − κₙ(c))` is exactly `N(0, 1)`).
* `exists_gaussian_add_sampleMean`: the sample mean is regular, and
  `exists_gaussian_add_of_regularEstimator_parametric` applies to it with every hypothesis
  discharged in the model: `N(0, 1)` is the law of `G + W` with `G ~ N(0, ‖q̇‖²) = N(0, 1)` and
  `W` independent of `G`. The existential part alone is trivially satisfiable (`W = 0`); the
  content is the regularity and the discharge of the hypotheses.

## Related results

That `W = 0` almost surely here (the sample mean attains the bound) is
`ae_eq_zero_sampleMean` in `EmpiricalProcess.Statistics.ConvolutionEfficiency`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-- The law of the standardized sample mean in the normal location model. -/
theorem map_pi_gaussianReal_sum (n : ℕ) (hn : n ≠ 0) (m : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal m 1).map
      (fun x => ∑ i, (Real.sqrt n)⁻¹ * (x i - m)) = gaussianReal 0 1 := by
  have hpi : Measure.pi (fun _ : Fin n => gaussianReal m 1) =
      (Minimax.stdNormalPi n).map (fun u i => u i + m) := by
    show _ = (Measure.pi fun _ : Fin n => gaussianReal 0 1).map _
    rw [Measure.pi_map_pi (f := fun _ (x : ℝ) => x + m) (fun i => by fun_prop)]
    congr 1
    funext i
    rw [gaussianReal_map_add_const]
    simp
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hf : ((fun x : Fin n → ℝ => ∑ i, (Real.sqrt n)⁻¹ * (x i - m)) ∘
      fun (u : Fin n → ℝ) i => u i + m) =
      fun u : Fin n → ℝ => ∑ i, (fun _ => (Real.sqrt n)⁻¹) i * u i := by
    funext u
    simp
  rw [hf, Minimax.map_stdNormalPi_sum_mul]
  congr 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [inv_pow, Real.sq_sqrt hn'.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_inv_cancel₀ hn'.ne']
  simp

/-- **The sample mean is regular** (Problem 3.12.2, p. 568): in the normal location model at `0`
with the local experiments `N(c/√n, 1)ⁿ`, parameters `κₙ(c) = c/√n` and norming `rₙ = √n`,
the sample mean `Tₙ(x) = n⁻¹ ∑ᵢ xᵢ` is regular with limit law `N(0, 1)`. -/
theorem regularEstimator_sampleMean :
    RegularEstimator (iidLocalExperiment fun (c t : ℝ) => gaussianReal (0 + t • c) 1)
      (fun n (c : ℝ) => (0 : ℝ) + (1 / Real.sqrt n) • c) (fun n => Real.sqrt n • LinearMap.id)
      (fun n x => (∑ i, x i) / n) (gaussianReal 0 1) := by
  refine ⟨inferInstance, isTightMeasureSet_singleton, fun c f => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  set m : ℝ := 0 + (1 / Real.sqrt n) • c
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have heq : ∀ x : Fin n → ℝ, (Real.sqrt n • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      ((∑ i, x i) / n - m) = ∑ i, (Real.sqrt n)⁻¹ * (x i - m) := by
    intro x
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn'.le
    field_simp
    rw [h2]
  have hmeas : Measurable fun x : Fin n → ℝ => ∑ i, (Real.sqrt n)⁻¹ * (x i - m) := by fun_prop
  show ∫ y, f y ∂gaussianReal 0 1 = outerExp (Measure.pi fun _ : Fin n => gaussianReal m 1)
    fun x => f ((Real.sqrt n • LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((∑ i, x i) / n - m))
  simp only [heq]
  rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hmeas),
    ← integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
    map_pi_gaussianReal_sum n hn m]

/-- **Problem 3.12.2 with a regular estimator** (p. 568): in the normal location model
`θ ↦ N(θ, 1)` at `θ₀ = 0` with `q(θ) = θ`, the sample mean is regular with limit law `N(0, 1)`
(`regularEstimator_sampleMean`), and the convolution theorem for parametric models
(`exists_gaussian_add_of_regularEstimator_parametric`) applies to it, with every hypothesis
(differentiability in quadratic mean, the information inner product, differentiability of `q`,
regularity of the estimator) discharged in the model: `N(0, 1)` is the law of `G + W` with
`G ~ N(0, ‖q̇‖²) = N(0, 1)` and `W` independent of `G`. The existential conclusion alone is
trivially satisfiable (take `W = 0`); the content is the regularity of the sample mean, stated as
the first conjunct, and the discharge of the hypotheses of the convolution theorem. -/
theorem exists_gaussian_add_sampleMean :
    RegularEstimator (iidLocalExperiment fun (c t : ℝ) => gaussianReal (0 + t • c) 1)
      (fun n (c : ℝ) => (0 : ℝ) + (1 / Real.sqrt n) • c) (fun n => Real.sqrt n • LinearMap.id)
      (fun n x => (∑ i, x i) / n) (gaussianReal 0 1) ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G W : Ω' → ℝ),
      IsProbabilityMeasure μ ∧ μ.map G = gaussianReal 0 1 ∧ IndepFun G W μ ∧
      μ.map (fun ω => G ω + W ω) = gaussianReal 0 1 := by
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  obtain ⟨Ω', mΩ, μ, G, W, hμ, hG, hind, hlaw⟩ :=
    exists_gaussian_add_of_regularEstimator_parametric (P := fun θ : ℝ => gaussianReal θ 1)
      (fun c => measurable_id'.const_smul c) differentiableInQuadraticMeanAt_gaussianReal
      (fun c c' => by
        simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
        have : (fun x : ℝ => c * x * (c' * x)) = fun x => (c * c') * x ^ 2 := by
          funext x; ring
        rw [this, integral_const_mul, hsq, mul_one]
        simp [mul_comm])
      (q := id) (hasFDerivAt_id (0 : ℝ)) regularEstimator_sampleMean
  refine ⟨regularEstimator_sampleMean, Ω', mΩ, μ, G, W, hμ, ?_, hind, hlaw⟩
  rw [hG, ContinuousLinearMap.nnNorm_id]
  simp

end EmpiricalProcess
