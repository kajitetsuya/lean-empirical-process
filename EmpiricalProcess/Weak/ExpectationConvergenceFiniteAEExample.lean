/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExpectationConvergenceFiniteAE
import EmpiricalProcess.Weak.ExpectationConvergenceFiniteExample

/-!
# Finite weighted limits with a discontinuity charged by every input

For van der Vaart and Wellner (2023), Example 1.10.11, p. 62, the same raw weight
1+x^2+indicator{0} is measurable and continuous under the limiting measure almost everywhere,
but discontinuous at zero. Every varying finite nonprobability input charges that point.
Actual weak tests and weighted masses are derived before applying the finite-measure
almost-everywhere continuous weighted frontend. A second client has zero limiting measure.
-/

namespace EmpiricalProcess.FiniteAEExample

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem step_pos (n : ℕ) : 0 < FiniteWeightedExample.step n := by
  unfold FiniteWeightedExample.step
  positivity

private theorem tendsto_step : Tendsto FiniteWeightedExample.step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The original inputs add a shrinking atom to a varying nonunit Normal measure. -/
noncomputable def varyingLaw (n : ℕ) : Measure ℝ :=
  FiniteWeightedExample.varyingLaw n +
    FiniteWeightedExample.smallMass n • Measure.dirac 0

noncomputable def limitLaw : Measure ℝ := FiniteWeightedExample.limitLaw

noncomputable def vanishingLaw (n : ℕ) : Measure ℝ := FiniteWeightedExample.smallLaw n

instance varyingLawFinite (n : ℕ) : IsFiniteMeasure (varyingLaw n) := by
  unfold varyingLaw
  infer_instance

instance limitLawFinite : IsFiniteMeasure limitLaw := by
  unfold limitLaw
  infer_instance

instance vanishingLawFinite (n : ℕ) : IsFiniteMeasure (vanishingLaw n) := by
  unfold vanishingLaw
  infer_instance

/-- The raw discontinuous, positive, unbounded weight. -/
noncomputable def weight (x : ℝ) : ℝ :=
  1 + x ^ 2 + ({0} : Set ℝ).indicator (fun _ => 1) x

theorem weight_zero : weight 0 = 2 := by norm_num [weight]

private theorem weight_apply_ne_zero {x : ℝ} (hx : x ≠ 0) : weight x = 1 + x ^ 2 := by
  simp [weight, hx]

theorem measurable_weight : Measurable weight :=
  (continuous_const.add (continuous_id.pow 2)).measurable.add
    (measurable_const.indicator (measurableSet_singleton 0))

theorem weight_pos (x : ℝ) : 0 < weight x := by
  by_cases hx : x = 0
  · subst x
    norm_num [weight]
  · rw [weight_apply_ne_zero hx]
    positivity

theorem weight_unbounded (R : ℝ) : ∃ x : ℝ, R < weight x := by
  obtain ⟨x, hx⟩ := FiniteWeightedExample.weight_unbounded R
  refine ⟨x, hx.trans_le ?_⟩
  by_cases hx0 : x = 0
  · subst x
    norm_num [weight, FiniteWeightedExample.weight]
  · simp [weight, FiniteWeightedExample.weight, hx0]

private theorem normal_atom_zero : FiniteWeightedExample.normalLaw {0} = 0 := by
  change gaussianReal (0 : ℝ) 1 {0} = 0
  let := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) (by norm_num)
  exact measure_singleton 0

private theorem ae_ne_zero_normal : ∀ᵐ x ∂FiniteWeightedExample.normalLaw, x ≠ 0 := by
  rw [ae_iff]
  have he : {x : ℝ | ¬x ≠ 0} = {0} := by ext x; simp
  rw [he]
  exact normal_atom_zero

private theorem weight_ae_eq_normal :
    weight =ᵐ[FiniteWeightedExample.normalLaw] FiniteWeightedExample.weight := by
  filter_upwards [ae_ne_zero_normal] with x hx
  simp [weight, FiniteWeightedExample.weight, hx]

private theorem continuousAt_weight_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt weight x := by
  have he : weight =ᶠ[𝓝 x] FiniteWeightedExample.weight := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hy
    change weight y = 1 + y ^ 2
    exact weight_apply_ne_zero hy0
  have hc : ContinuousAt FiniteWeightedExample.weight x :=
    (continuous_const.add (continuous_id.pow 2)).continuousAt
  rw [ContinuousAt, weight_apply_ne_zero hx]
  exact hc.tendsto.congr' he.symm

/-- Only the limiting measure ignores the discontinuity; the original weight is unchanged. -/
theorem continuousAt_weight_limit_ae : ∀ᵐ x ∂limitLaw, ContinuousAt weight x := by
  have ha : ∀ᵐ x ∂limitLaw, x ≠ 0 := by
    exact Measure.ae_smul_measure ae_ne_zero_normal (2 : ℝ≥0)
  exact ha.mono fun _ hx => continuousAt_weight_of_ne_zero hx

theorem weight_not_continuousAt_zero : ¬ContinuousAt weight 0 := by
  intro hc
  have htwo : Tendsto (fun n => weight (FiniteWeightedExample.step n)) atTop (𝓝 2) := by
    simpa only [Function.comp_def, weight_zero] using hc.tendsto.comp tendsto_step
  have hi : Tendsto (fun n => 1 + FiniteWeightedExample.step n ^ 2) atTop
      (𝓝 (1 + (0 : ℝ) ^ 2)) := tendsto_const_nhds.add (tendsto_step.pow 2)
  have hone : Tendsto (fun n => weight (FiniteWeightedExample.step n)) atTop (𝓝 1) := by
    have he := hi.congr fun n => (weight_apply_ne_zero (step_pos n).ne').symm
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using he
  have he := tendsto_nhds_unique htwo hone
  norm_num at he

theorem input_atom (n : ℕ) :
    varyingLaw n {0} = (FiniteWeightedExample.smallMass n : ℝ≥0∞) := by
  have hδ : (Measure.dirac (0 : ℝ)) {0} = 1 := Measure.dirac_apply_of_mem (by simp)
  simp only [varyingLaw, FiniteWeightedExample.varyingLaw, Measure.add_apply,
    Measure.coe_nnreal_smul_apply, normal_atom_zero, hδ, mul_zero, mul_one, zero_add]

theorem input_atom_pos (n : ℕ) : 0 < varyingLaw n {0} := by
  rw [input_atom]
  apply ENNReal.coe_pos.mpr
  change (0 : ℝ) < FiniteWeightedExample.step n
  exact step_pos n

theorem limit_atom : limitLaw {0} = 0 := by
  simp [limitLaw, FiniteWeightedExample.limitLaw, Measure.smul_apply, normal_atom_zero]

theorem varying_total_mass (n : ℕ) :
    (varyingLaw n).real univ = 2 + 2 * FiniteWeightedExample.step n := by
  have hm : varyingLaw n univ =
      ((FiniteWeightedExample.varyingMass n + FiniteWeightedExample.smallMass n : ℝ≥0) :
        ℝ≥0∞) := by
    simp only [varyingLaw, FiniteWeightedExample.varyingLaw, Measure.add_apply,
      Measure.coe_nnreal_smul_apply, measure_univ, mul_one, ENNReal.coe_add]
  have hr := congrArg ENNReal.toReal hm
  simp only [ENNReal.coe_toReal, NNReal.coe_add] at hr
  change (varyingLaw n).real univ =
    2 + FiniteWeightedExample.step n + FiniteWeightedExample.step n at hr
  linarith

theorem limit_total_mass : limitLaw.real univ = 2 := FiniteWeightedExample.limit_total_mass

theorem nonprobability_inputs_limit (n : ℕ) :
    ¬IsProbabilityMeasure (varyingLaw n) ∧ ¬IsProbabilityMeasure limitLaw := by
  constructor
  · intro hp
    let := hp
    have hm : (varyingLaw n).real univ = 1 := by simp
    rw [varying_total_mass] at hm
    linarith [step_pos n]
  · exact (FiniteWeightedExample.nonprobability_inputs_limit 0).2

private theorem integral_scaled (a : ℝ≥0) (ρ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂a • ρ) = (a : ℝ) * ∫ x, f x ∂ρ := by
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

private theorem integrable_test (ρ : Measure ℝ) [IsFiniteMeasure ρ] (h : ℝ →ᵇ ℝ) :
    Integrable (fun x => h x) ρ :=
  Integrable.of_bound h.continuous.measurable.aestronglyMeasurable ‖h‖
    (ae_of_all _ fun x => h.norm_coe_le_norm x)

private theorem integral_test_varying (n : ℕ) (h : ℝ →ᵇ ℝ) :
    (∫ x, h x ∂varyingLaw n) = (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) +
      FiniteWeightedExample.step n * h 0 := by
  calc (∫ x, h x ∂varyingLaw n) = (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) +
        ∫ x, h x ∂FiniteWeightedExample.smallMass n • Measure.dirac 0 :=
      integral_add_measure (integrable_test _ h) (integrable_test _ h)
    _ = (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) +
        (FiniteWeightedExample.smallMass n : ℝ) * ∫ x, h x ∂Measure.dirac 0 :=
      congrArg (fun z => (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) + z)
        (integral_scaled (FiniteWeightedExample.smallMass n) (Measure.dirac 0) (fun x => h x))
    _ = (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) +
        FiniteWeightedExample.step n * h 0 := by
      change (∫ x, h x ∂FiniteWeightedExample.varyingLaw n) +
        FiniteWeightedExample.step n * (∫ x, h x ∂Measure.dirac 0) = _
      rw [integral_dirac]

theorem weak_tests_varying (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂varyingLaw n) atTop (𝓝 (∫ x, h x ∂limitLaw)) := by
  simp only [integral_test_varying]
  simpa only [zero_mul, add_zero, limitLaw] using
    (FiniteWeightedExample.weak_tests_varying h).add (tendsto_step.mul_const (h 0))

theorem weak_tests_zero (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂vanishingLaw n) atTop
      (𝓝 (∫ x, h x ∂(0 : Measure ℝ))) := FiniteWeightedExample.weak_tests_zero h

theorem integrable_weight_normal : Integrable weight FiniteWeightedExample.normalLaw :=
  FiniteWeightedExample.integrable_weight_normal.congr weight_ae_eq_normal.symm

theorem integral_weight_normal : (∫ x, weight x ∂FiniteWeightedExample.normalLaw) = 2 := by
  rw [integral_congr_ae weight_ae_eq_normal]
  exact FiniteWeightedExample.integral_weight_normal

private theorem integrable_weight_scaled (a : ℝ≥0) :
    Integrable weight (a • FiniteWeightedExample.normalLaw) :=
  integrable_weight_normal.smul_measure_nnreal

private theorem integrable_weight_atom (a : ℝ≥0) :
    Integrable weight (a • Measure.dirac (0 : ℝ)) :=
  (integrable_dirac (by finiteness)).smul_measure_nnreal

theorem integrable_weight_varying (n : ℕ) : Integrable weight (varyingLaw n) :=
  integrable_add_measure.mpr ⟨integrable_weight_scaled _, integrable_weight_atom _⟩

private theorem integral_weight_varying (n : ℕ) :
    (∫ x, weight x ∂varyingLaw n) = 4 + 4 * FiniteWeightedExample.step n := by
  unfold varyingLaw FiniteWeightedExample.varyingLaw
  rw [integral_add_measure (integrable_weight_scaled _) (integrable_weight_atom _),
    integral_scaled (FiniteWeightedExample.varyingMass n) _ weight,
    integral_scaled (FiniteWeightedExample.smallMass n) _ weight,
    integral_weight_normal, integral_dirac, weight_zero]
  change (2 + FiniteWeightedExample.step n) * 2 +
    FiniteWeightedExample.step n * 2 = 4 + 4 * FiniteWeightedExample.step n
  ring

theorem weight_mass_varying (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂varyingLaw n) =
      ENNReal.ofReal (4 + 4 * FiniteWeightedExample.step n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weight_varying n)
    (ae_of_all _ fun x => (weight_pos x).le), integral_weight_varying]

theorem weight_mass_limit :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂limitLaw) = ENNReal.ofReal 4 := by
  unfold limitLaw FiniteWeightedExample.limitLaw
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weight_scaled (2 : ℝ≥0))
    (ae_of_all _ fun x => (weight_pos x).le)]
  rw [integral_scaled (2 : ℝ≥0) _ weight, integral_weight_normal]
  norm_num

theorem weight_mass_vanishing (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂vanishingLaw n) =
      ENNReal.ofReal (2 * FiniteWeightedExample.step n) := by
  unfold vanishingLaw FiniteWeightedExample.smallLaw
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_weight_scaled (FiniteWeightedExample.smallMass n))
    (ae_of_all _ fun x => (weight_pos x).le)]
  rw [integral_scaled (FiniteWeightedExample.smallMass n) _ weight, integral_weight_normal]
  change ENNReal.ofReal (FiniteWeightedExample.step n * 2) =
    ENNReal.ofReal (2 * FiniteWeightedExample.step n)
  exact congrArg ENNReal.ofReal (mul_comm _ _)

private theorem tendsto_weight_mass_varying :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (weight x) ∂varyingLaw n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (weight x) ∂limitLaw)) := by
  have ht : Tendsto (fun n => 4 + 4 * FiniteWeightedExample.step n) atTop (𝓝 4) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_step.const_mul 4)
  simpa only [weight_mass_varying, weight_mass_limit] using ENNReal.tendsto_ofReal ht

private theorem tendsto_weight_mass_zero :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (weight x) ∂vanishingLaw n) atTop (𝓝 0) := by
  simpa only [weight_mass_vanishing, ENNReal.ofReal_zero, mul_zero] using
    ENNReal.tendsto_ofReal (tendsto_step.const_mul 2)

/-- The finite-AE frontend applied to the actual atom-charging nonprobability inputs. -/
theorem weighted_tests_varying (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(varyingLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop
      (𝓝 (∫ x, h x ∂limitLaw.withDensity (fun x => ENNReal.ofReal (weight x)))) :=
  tendsto_integral_withDensity_of_finite_weak_ae_continuousAt weak_tests_varying
    measurable_weight continuousAt_weight_limit_ae (fun x => (weight_pos x).le)
    tendsto_weight_mass_varying (by rw [weight_mass_limit]; exact ENNReal.ofReal_ne_top) h

/-- The same discontinuous raw weight in the division-free zero-limit branch. -/
theorem weighted_tests_zero (h : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(vanishingLaw n).withDensity
      (fun x => ENNReal.ofReal (weight x))) atTop (𝓝 0) := by
  simpa only [withDensity_zero_left, integral_zero_measure] using
    tendsto_integral_withDensity_of_finite_weak_ae_continuousAt (L := (0 : Measure ℝ))
      weak_tests_zero measurable_weight (by simp) (fun x => (weight_pos x).le)
      (by simpa only [lintegral_zero_measure] using tendsto_weight_mass_zero) (by simp) h

private theorem weight_mul_reciprocalTest (x : ℝ) :
    weight x * FiniteWeightedExample.reciprocalTest x =
      1 + ({0} : Set ℝ).indicator (fun _ => 1) x := by
  by_cases hx : x = 0
  · subst x
    norm_num [weight, FiniteWeightedExample.reciprocalTest]
  · simpa [weight, FiniteWeightedExample.weight, hx] using
      FiniteWeightedExample.weight_mul_reciprocalTest x

private theorem actual_weighted_reciprocal (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    (∫ x, FiniteWeightedExample.reciprocalTest x
      ∂ρ.withDensity (fun x => ENNReal.ofReal (weight x))) = ρ.real univ + ρ.real {0} := by
  rw [integral_withDensity_eq_integral_toReal_smul measurable_weight.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul, weight_mul_reciprocalTest]
  rw [integral_add (integrable_const (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0))]
  have hc : (∫ _x : ℝ, (1 : ℝ) ∂ρ) = ρ.real univ := by simp
  have hs : (∫ x : ℝ, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂ρ) =
      ρ.real {0} := by
    simpa only [smul_eq_mul, mul_one] using!
      (integral_indicator_const (μ := ρ) (1 : ℝ) (measurableSet_singleton 0))
  exact congrArg₂ (fun a b : ℝ => a + b) hc hs

theorem weighted_test_exact (n : ℕ) :
    (∫ x, FiniteWeightedExample.reciprocalTest x
      ∂(varyingLaw n).withDensity (fun x => ENNReal.ofReal (weight x))) =
      2 + 3 * FiniteWeightedExample.step n := by
  rw [actual_weighted_reciprocal, varying_total_mass]
  have ha : (varyingLaw n).real {0} = FiniteWeightedExample.step n := by
    have ht := congrArg ENNReal.toReal (input_atom n)
    rw [ENNReal.coe_toReal] at ht
    change (varyingLaw n).real {0} = FiniteWeightedExample.step n at ht
    exact ht
  rw [ha]
  ring

theorem weighted_test_nonzero_limit :
    Tendsto (fun n => ∫ x, FiniteWeightedExample.reciprocalTest x
      ∂(varyingLaw n).withDensity (fun x => ENNReal.ofReal (weight x))) atTop (𝓝 2) := by
  have hl : (∫ x, FiniteWeightedExample.reciprocalTest x
      ∂limitLaw.withDensity (fun x => ENNReal.ofReal (weight x))) = 2 := by
    rw [actual_weighted_reciprocal, limit_total_mass]
    have h0 : limitLaw.real {0} = 0 := by
      rw [measureReal_def, limit_atom, ENNReal.toReal_zero]
    rw [h0, add_zero]
  simpa only [hl] using weighted_tests_varying FiniteWeightedExample.reciprocalTest

theorem weighted_test_zero_exact (n : ℕ) :
    (∫ x, FiniteWeightedExample.reciprocalTest x
      ∂(vanishingLaw n).withDensity (fun x => ENNReal.ofReal (weight x))) =
      FiniteWeightedExample.step n := by
  rw [actual_weighted_reciprocal]
  have ha : (vanishingLaw n).real {0} = 0 := by
    simp [vanishingLaw, FiniteWeightedExample.smallLaw, Measure.real, Measure.smul_apply,
      normal_atom_zero]
  rw [ha, add_zero]
  exact FiniteWeightedExample.small_total_mass n

theorem weighted_test_zero_limit :
    Tendsto (fun n => ∫ x, FiniteWeightedExample.reciprocalTest x
      ∂(vanishingLaw n).withDensity (fun x => ENNReal.ofReal (weight x))) atTop (𝓝 0) :=
  weighted_tests_zero FiniteWeightedExample.reciprocalTest

theorem initial_values : (varyingLaw 0).real univ = 4 ∧
    (∫⁻ x, ENNReal.ofReal (weight x) ∂varyingLaw 0) = 8 ∧
    (∫ x, FiniteWeightedExample.reciprocalTest x
      ∂(varyingLaw 0).withDensity (fun x => ENNReal.ofReal (weight x))) = 5 := by
  norm_num [varying_total_mass, weight_mass_varying, weighted_test_exact,
    FiniteWeightedExample.step]

end EmpiricalProcess.FiniteAEExample
