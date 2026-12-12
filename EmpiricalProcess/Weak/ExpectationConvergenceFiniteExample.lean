/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExpectationConvergenceFinite
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite nonprobability weighted-convergence examples

For van der Vaart and Wellner (2023), Example 1.10.11, p. 62, finite measures of changing
nonunit mass are built from the standard Normal law. The weight 1+x^2 is unbounded, and
proper moments, original weak test convergence and weighted masses are derived before
calling the finite-measure frontend. A second active family has zero limiting measure.
-/

namespace EmpiricalProcess.FiniteWeightedExample

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable def normalLaw : Measure ℝ := gaussianReal 0 1

instance normalLawProbability : IsProbabilityMeasure normalLaw := by
  unfold normalLaw
  infer_instance

noncomputable def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

private theorem tendsto_step : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def varyingMass (n : ℕ) : ℝ≥0 := ⟨2 + step n, by linarith [step_pos n]⟩

noncomputable def smallMass (n : ℕ) : ℝ≥0 := ⟨step n, (step_pos n).le⟩

noncomputable def varyingLaw (n : ℕ) : Measure ℝ := varyingMass n • normalLaw

noncomputable def limitLaw : Measure ℝ := (2 : ℝ≥0) • normalLaw

noncomputable def smallLaw (n : ℕ) : Measure ℝ := smallMass n • normalLaw

instance varyingLawFinite (n : ℕ) : IsFiniteMeasure (varyingLaw n) := by
  unfold varyingLaw
  infer_instance

instance limitLawFinite : IsFiniteMeasure limitLaw := by
  unfold limitLaw
  infer_instance

instance smallLawFinite (n : ℕ) : IsFiniteMeasure (smallLaw n) := by
  unfold smallLaw
  infer_instance

private theorem integral_scaled (a : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, f x ∂a • normalLaw) = (a : ℝ) * ∫ x, f x ∂normalLaw := by
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

theorem varying_total_mass (n : ℕ) : (varyingLaw n).real univ = 2 + step n := by
  calc (varyingLaw n).real univ = ∫ _x : ℝ, (1 : ℝ) ∂varyingLaw n := by simp
    _ = (varyingMass n : ℝ) * ∫ _x : ℝ, (1 : ℝ) ∂normalLaw := integral_scaled _ _
    _ = 2 + step n := by
      simp [varyingMass]
      rfl

theorem limit_total_mass : limitLaw.real univ = 2 := by
  calc limitLaw.real univ = ∫ _x : ℝ, (1 : ℝ) ∂limitLaw := by simp
    _ = ((2 : ℝ≥0) : ℝ) * ∫ _x : ℝ, (1 : ℝ) ∂normalLaw := integral_scaled _ _
    _ = 2 := by simp

theorem small_total_mass (n : ℕ) : (smallLaw n).real univ = step n := by
  calc (smallLaw n).real univ = ∫ _x : ℝ, (1 : ℝ) ∂smallLaw n := by simp
    _ = (smallMass n : ℝ) * ∫ _x : ℝ, (1 : ℝ) ∂normalLaw := integral_scaled _ _
    _ = step n := by
      simp [smallMass]
      rfl

/-- Every varying input AND its limit are finite nonprobability measures. -/
theorem nonprobability_inputs_limit (n : ℕ) :
    ¬ IsProbabilityMeasure (varyingLaw n) ∧ ¬ IsProbabilityMeasure limitLaw := by
  constructor
  · intro h
    let := h
    have h1 : (varyingLaw n).real univ = 1 := by simp
    rw [varying_total_mass] at h1
    linarith [step_pos n]
  · intro h
    let := h
    have h1 : limitLaw.real univ = 1 := by simp
    rw [limit_total_mass] at h1
    norm_num at h1

/-- The masses actually change; the n=0 measure has mass3. -/
theorem initial_varying_masses :
    (varyingLaw 0).real univ = 3 ∧ (varyingLaw 1).real univ = 5 / 2 := by
  norm_num [varying_total_mass, step]

theorem normal_variance : Var[id; normalLaw] = 1 := by
  change Var[id; gaussianReal (0 : ℝ) 1] = 1
  exact variance_id_gaussianReal

private theorem normal_memLp_two : MemLp (id : ℝ → ℝ) 2 normalLaw := by
  unfold normalLaw
  exact memLp_id_gaussianReal' 2 (by norm_num)

private theorem normal_integral_id : (∫ x : ℝ, x ∂normalLaw) = 0 := by
  unfold normalLaw
  exact integral_id_gaussianReal

private theorem normal_integral_sq : (∫ x : ℝ, x ^ 2 ∂normalLaw) = 1 := by
  have h := variance_eq_sub normal_memLp_two
  rw [normal_variance] at h
  simpa only [Pi.pow_apply, id_eq, normal_integral_id, zero_pow (by decide : 2 ≠ 0),
    sub_zero] using h.symm

def weight (x : ℝ) : ℝ := 1 + x ^ 2

private theorem continuous_weight : Continuous weight :=
  continuous_const.add (continuous_id.pow 2)

theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  positivity

theorem weight_unbounded (R : ℝ) : ∃ x : ℝ, R < weight x := by
  refine ⟨R, ?_⟩
  dsimp only [weight]
  nlinarith [sq_nonneg (R - 1 / 2)]

theorem integrable_weight_normal : Integrable weight normalLaw := by
  have hi : Integrable (fun x : ℝ => x ^ 2) normalLaw := by
    simpa only [id_eq] using normal_memLp_two.integrable_sq
  simpa only [weight, Pi.add_apply] using! (integrable_const (1 : ℝ)).add hi

theorem integral_weight_normal : (∫ x, weight x ∂normalLaw) = 2 := by
  have hi : Integrable (fun x : ℝ => x ^ 2) normalLaw := by
    simpa only [id_eq] using normal_memLp_two.integrable_sq
  change (∫ x : ℝ, 1 + x ^ 2 ∂normalLaw) = 2
  calc (∫ x : ℝ, 1 + x ^ 2 ∂normalLaw) =
        (∫ _x : ℝ, (1 : ℝ) ∂normalLaw) + (∫ x : ℝ, x ^ 2 ∂normalLaw) := by
          simpa only [Pi.add_apply] using! integral_add (integrable_const (1 : ℝ)) hi
    _ = 2 := by norm_num [normal_integral_sq]

theorem weak_tests_varying (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂varyingLaw n) atTop (𝓝 (∫ x, h x ∂limitLaw)) := by
  simp only [varyingLaw, limitLaw, integral_scaled]
  change Tendsto (fun n => (2 + step n) * (∫ x, h x ∂normalLaw)) atTop
    (𝓝 (2 * (∫ x, h x ∂normalLaw)))
  simpa only [add_zero] using (tendsto_const_nhds.add tendsto_step).mul_const
    (∫ x, h x ∂normalLaw)

theorem weak_tests_zero (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂smallLaw n) atTop
      (𝓝 (∫ x, h x ∂(0 : Measure ℝ))) := by
  simp only [smallLaw, integral_scaled, integral_zero_measure]
  change Tendsto (fun n => step n * (∫ x, h x ∂normalLaw)) atTop (𝓝 0)
  simpa only [zero_mul] using tendsto_step.mul_const (∫ x, h x ∂normalLaw)

private theorem weight_mass_scaled (a : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂a • normalLaw) = ENNReal.ofReal (2 * a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_weight_normal.smul_measure_nnreal
    (ae_of_all _ fun x => (weight_pos x).le), integral_scaled, integral_weight_normal]
  congr 1
  ring

theorem weight_mass_varying (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂varyingLaw n) =
      ENNReal.ofReal (2 * (2 + step n)) := weight_mass_scaled (varyingMass n)

theorem weight_mass_limit :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂limitLaw) = 4 := by
  have h := weight_mass_scaled (2 : ℝ≥0)
  norm_num at h
  simpa only [limitLaw, lintegral_smul_measure] using h

theorem weight_mass_small (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂smallLaw n) = ENNReal.ofReal (2 * step n) :=
  weight_mass_scaled (smallMass n)

private theorem tendsto_weight_mass_varying :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (weight x) ∂varyingLaw n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (weight x) ∂limitLaw)) := by
  simp_rw [weight_mass_varying, weight_mass_limit]
  have h : Tendsto (fun n => 2 * (2 + step n)) atTop (𝓝 (4 : ℝ)) := by
    have h0 : Tendsto (fun n => 2 * (2 + step n)) atTop (𝓝 (2 * (2 + (0 : ℝ)))) :=
      (tendsto_const_nhds.add tendsto_step).const_mul (2 : ℝ)
    convert h0 using 1; norm_num
  simpa only [Function.comp_def, ENNReal.ofReal_ofNat] using
    (ENNReal.continuous_ofReal.tendsto _).comp h

private theorem tendsto_weight_mass_zero :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (weight x) ∂smallLaw n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (weight x) ∂(0 : Measure ℝ))) := by
  simp_rw [weight_mass_small, lintegral_zero_measure]
  simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_step.const_mul (2 : ℝ))

/-- Example 1.10.11 (p. 62): weighted convergence for the actual nonunit varying-mass family. -/
theorem weighted_tests_varying (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(varyingLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop
      (𝓝 (∫ x, h x ∂limitLaw.withDensity (fun x => ENNReal.ofReal (weight x)))) := by
  exact tendsto_integral_withDensity_of_finite_weak weak_tests_varying continuous_weight
    (fun x => (weight_pos x).le) tendsto_weight_mass_varying (by rw [weight_mass_limit]; norm_num) h

/-- Example 1.10.11 (p. 62): weighted convergence at the zero limiting input measure. -/
theorem weighted_tests_zero (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(smallLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop
      (𝓝 (∫ x, h x ∂(0 : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (weight x)))) := by
  exact tendsto_integral_withDensity_of_finite_weak weak_tests_zero continuous_weight
    (fun x => (weight_pos x).le) tendsto_weight_mass_zero (by simp) h

/-- The bounded test whose product with the unbounded weight is one. -/
noncomputable def reciprocalTest : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => 1 / (1 + x ^ 2))
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by positivity)) 1 (fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2))]
        exact (div_le_one (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr (by nlinarith [sq_nonneg x]))

theorem weight_mul_reciprocalTest (x : ℝ) : weight x * reciprocalTest x = 1 := by
  change (1 + x ^ 2) * (1 / (1 + x ^ 2)) = 1
  rw [one_div, mul_inv_cancel₀ (by positivity)]

private theorem actual_weighted_test_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    (∫ x, reciprocalTest x ∂ρ.withDensity (fun x => ENNReal.ofReal (weight x))) = ρ.real univ := by
  rw [integral_withDensity_eq_integral_toReal_smul continuous_weight.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul, weight_mul_reciprocalTest]
  simp

/-- The active weighted conclusion has the actual nonzero limiting test integral2. -/
theorem weighted_test_nonzero_limit :
    Tendsto (fun n => ∫ x, reciprocalTest x ∂(varyingLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop (𝓝 2) := by
  simpa only [actual_weighted_test_integral, limit_total_mass] using
    weighted_tests_varying reciprocalTest

theorem weighted_test_exact (n : ℕ) :
    (∫ x, reciprocalTest x ∂(varyingLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) = 2 + step n := by
  rw [actual_weighted_test_integral, varying_total_mass]

/-- The reciprocal-test zero limit for the original shrinking finite Normal measures. -/
theorem weighted_test_zero_limit :
    Tendsto (fun n => ∫ x, reciprocalTest x ∂(smallLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop (𝓝 0) := by
  simpa using weighted_tests_zero reciprocalTest

end EmpiricalProcess.FiniteWeightedExample
