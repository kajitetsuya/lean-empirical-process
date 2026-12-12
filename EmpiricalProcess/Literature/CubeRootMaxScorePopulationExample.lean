/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScorePopulation
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveExample
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Actual Cauchy maximum-score population criterion

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212 and
supplement MS/Corollary MS, pp. 14–18. The actual binary law has independent
Cauchy index/error and uniform two-basis features. The original population
score is integrated properly before deriving its arctangent-squared formula.
This client has globally smooth population M and a positive boundary matrix;
no generic SF1 implication of nearby population C2 is asserted. No index/error
moment, oracle estimator, rate/GP/bootstrap, CMS or optimality claim is made.
-/

namespace EmpiricalProcess.CubeRoot.MSPopulation

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric MSPrimitive
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem cdf_standardCauchy (t : ℝ) :
    cdf (cauchyMeasure 0 1) t = 1 / 2 + Real.arctan t / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfm : AEMeasurable (cauchyPDF 0 1) (volume.restrict (Iic t)) :=
    (measurable_cauchyPDF 0 1).aemeasurable
  have hft : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Iic t → cauchyPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top
  rw [withDensity_real_apply_eq_integral (μ := volume) (f := cauchyPDF 0 1) (s := Iic t)
    hfm hft measurableSet_Iic.nullMeasurableSet]
  have he : ∀ x : ℝ, (cauchyPDF 0 1 x).toReal = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 (by norm_num) x).le]
    simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem hasDerivAt_cdf_standardCauchy (t : ℝ) :
    HasDerivAt (cdf (cauchyMeasure 0 1)) (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) t := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext cdf_standardCauchy
  rw [he]
  simpa only [div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_arctan' t).div_const Real.pi).const_add (1 / 2 : ℝ)

private theorem contDiff_cdf_standardCauchy : ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext cdf_standardCauchy
  rw [he]
  exact contDiff_const.add (Real.contDiff_arctan.div_const Real.pi)

private theorem standardCauchy_density_pos_bound (t : ℝ) :
    0 < Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ∧ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ≤ Real.pi⁻¹ := by
  constructor
  · positivity
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
    exact le_mul_of_one_le_right (inv_nonneg.mpr Real.pi_pos.le) (by nlinarith [sq_nonneg t])

private theorem cauchy_index_primitives :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cdf (cauchyIndexKernel v)) ∧
      cauchyIndexKernel v = volume.withDensity
        (fun t ↦ ENNReal.ofReal (deriv (cdf (cauchyIndexKernel v)) t)) ∧
      ∀ t, 0 < deriv (cdf (cauchyIndexKernel v)) t ∧
        deriv (cdf (cauchyIndexKernel v)) t ≤ Real.pi⁻¹ := by
  apply ae_of_all
  intro v
  change ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) ∧
    cauchyMeasure 0 1 = volume.withDensity
      (fun t ↦ ENNReal.ofReal (deriv (cdf (cauchyMeasure 0 1)) t)) ∧ _
  refine ⟨contDiff_cdf_standardCauchy, ?_, ?_⟩
  · calc
      cauchyMeasure 0 1 = volume.withDensity (cauchyPDF 0 1) :=
        cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      _ = _ := by
        congr 1
        funext t
        rw [cauchyPDF, (hasDerivAt_cdf_standardCauchy t).deriv]
        congr 1
        simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  · intro t
    change 0 < deriv (cdf (cauchyMeasure 0 1)) t ∧
      deriv (cdf (cauchyMeasure 0 1)) t ≤ Real.pi⁻¹
    rw [(hasDerivAt_cdf_standardCauchy t).deriv]
    exact standardCauchy_density_pos_bound t

private theorem cauchy_error_regular (v : E2) :
    ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) ∧
      ∀ p : ℝ × ℝ,
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (1, 0) =
          Real.pi⁻¹ * (1 + p.1 ^ 2)⁻¹ ∧
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (0, 1) = 0 := by
  have he : errorCDF cauchyErrorKernel v =
      fun p : ℝ × ℝ ↦ cdf (cauchyMeasure 0 1) p.1 := by funext p; rfl
  have hc : ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) := by
    rw [he]
    exact contDiff_cdf_standardCauchy.comp contDiff_fst
  refine ⟨hc, ?_⟩
  rintro ⟨u, t⟩
  let D := fderiv ℝ (errorCDF cauchyErrorKernel v) (u, t)
  have hD : HasFDerivAt (errorCDF cauchyErrorKernel v) D (u, t) :=
    ((hc.differentiable (by norm_num)) (u, t)).hasFDerivAt
  have hU : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t))
      (D (1, 0)) u :=
    by simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t)))
  have hUeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t)) =
      cdf (cauchyMeasure 0 1) := by funext x; rfl
  rw [hUeq] at hU
  have hu := hU.unique (hasDerivAt_cdf_standardCauchy u)
  have hT : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x))
      (D (0, 1)) t :=
    by simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)))
  have hTeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x)) =
      fun _ : ℝ ↦ cdf (cauchyMeasure 0 1) u := by funext x; rfl
  rw [hTeq] at hT
  exact ⟨hu, hT.unique (hasDerivAt_const t _)⟩

private theorem cauchy_median_zero :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Iic 0) ∧
        (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Ici 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  have hz : μ {(0 : ℝ)} = 0 := by
    rw [show μ = volume.withDensity (cauchyPDF 0 1) from
      cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have h0 : cdf μ 0 = 1 / 2 := by
    simpa only [μ, Real.arctan_zero, zero_div, add_zero] using (cdf_standardCauchy 0)
  have hi : μ.real (Iic 0) = 1 / 2 := (cdf_eq_real μ 0).symm.trans h0
  have ho : μ.real (Iio 0) = 1 / 2 := by
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic' hz)]
    exact hi
  have hsum := probReal_add_probReal_compl (μ := μ) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio] at hsum
  have hc : μ.real (Ici 0) = 1 / 2 := by linarith
  have hIic : μ (Iic 0) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← hi]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hIci : μ (Ici 0) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← hc]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  apply ae_of_all
  intro p
  change (1 / 2 : ℝ≥0∞) ≤ μ (Iic 0) ∧ (1 / 2 : ℝ≥0∞) ≤ μ (Ici 0)
  rw [hIic, hIci, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem ae_cauchyFeature_norm : ∀ᵐ v ∂cauchyFeatureLaw, ‖v‖ = 1 := by
  rw [ae_iff]
  have hd : ∀ j : Fin 2, Measure.dirac (msVecBasis j) {v : E2 | ‖v‖ ≠ 1} = 0 := by
    intro j
    rw [Measure.dirac_apply]
    simp [Set.indicator]
  simp only [cauchyFeatureLaw, unifLaw, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, hd, Finset.sum_const_zero, smul_zero]

private theorem cauchyFeature_moment_two :
    Integrable (fun v : E2 ↦ ‖v‖ ^ 2) cauchyFeatureLaw ∧
      (∫ v : E2, ‖v‖ ^ 2 ∂cauchyFeatureLaw) = 1 := by
  have he : (fun v : E2 ↦ ‖v‖ ^ 2) =ᵐ[cauchyFeatureLaw] (fun _ ↦ (1 : ℝ)) :=
    ae_cauchyFeature_norm.mono fun v hv ↦ by
      change ‖v‖ ^ 2 = (1 : ℝ)
      rw [hv, one_pow]
  refine ⟨(integrable_const 1).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  simp


private noncomputable def cauchyIndexDensity (_v : E2) (t : ℝ) : ℝ :=
  Real.pi⁻¹ * (1 + t ^ 2)⁻¹

private theorem measurable_cauchyIndexDensity :
    Measurable (Function.uncurry cauchyIndexDensity) := by
  change Measurable (fun p : E2 × ℝ ↦ Real.pi⁻¹ * (1 + p.2 ^ 2)⁻¹)
  fun_prop

private theorem cauchy_index_density_identity (v : E2) :
    cauchyIndexKernel v = volume.withDensity
      (fun t ↦ ENNReal.ofReal (cauchyIndexDensity v t)) := by
  change cauchyMeasure 0 1 = volume.withDensity
    (fun t ↦ ENNReal.ofReal (Real.pi⁻¹ * (1 + t ^ 2)⁻¹))
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  congr 1
  funext t
  rw [cauchyPDF]
  congr 1
  simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]

private theorem cauchy_response_formula (v : E2) (t : ℝ) :
    response cauchyErrorKernel (0 : E2) v t = 2 * Real.arctan t / Real.pi := by
  change 1 - 2 * cdf (cauchyMeasure 0 1) (-(t + ⟪v, (0 : E2)⟫)) = _
  rw [inner_zero_right, add_zero, cdf_standardCauchy, Real.arctan_neg]
  ring

private noncomputable def cauchySignedDensity (t : ℝ) : ℝ :=
  (2 * Real.arctan t / Real.pi) * (Real.pi⁻¹ * (1 + t ^ 2)⁻¹)

private theorem measurable_cauchySignedDensity : Measurable cauchySignedDensity := by
  unfold cauchySignedDensity
  fun_prop

private theorem cauchy_response_density_eq (v : E2) :
    (fun t ↦ response cauchyErrorKernel (0 : E2) v t * cauchyIndexDensity v t) =
      cauchySignedDensity := by
  funext t
  rw [cauchy_response_formula]
  rfl

private theorem integrable_cauchySignedDensity : Integrable cauchySignedDensity := by
  have ha := ae_integrable_response_density cauchyFeatureLaw cauchyIndexKernel
    cauchyErrorKernel (0 : E2) measurable_cauchyIndexDensity
    (fun v t ↦ by unfold cauchyIndexDensity; positivity)
    (ae_of_all _ cauchy_index_density_identity)
  obtain ⟨v, hv⟩ := ha.exists
  rw [cauchy_response_density_eq] at hv
  exact hv.1

private theorem hasSigned_cauchyMsLaw :
    HasSignedIndexDensity cauchyMsLaw (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
      (fun z ↦ z.2.2) (fun _ t ↦ cauchySignedDensity t) := by
  have hs := hasSignedIndexDensity_of_errorKernel cauchyFeatureLaw cauchyIndexKernel
    cauchyErrorKernel (0 : E2) measurable_cauchyIndexDensity
    (ae_of_all _ fun v t ↦ by unfold cauchyIndexDensity; positivity)
    (ae_of_all _ cauchy_index_density_identity)
    (ae_of_all _ fun v t ↦ contDiff_cdf_standardCauchy.continuous)
  have he : (fun v t ↦ response cauchyErrorKernel (0 : E2) v t * cauchyIndexDensity v t) =
      fun _ t ↦ cauchySignedDensity t := funext fun v ↦ cauchy_response_density_eq v
  rw [he] at hs
  exact hs

private theorem hasDerivAt_cauchyPrimitive (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.arctan x) ^ 2 / Real.pi ^ 2) (cauchySignedDensity t) t := by
  have h := ((Real.hasDerivAt_arctan' t).pow 2).div_const (Real.pi ^ 2)
  convert h using 1
  dsimp only [cauchySignedDensity]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [Real.pi_ne_zero, ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)]

private theorem tendsto_cauchyPrimitive :
    Tendsto (fun t : ℝ ↦ (Real.arctan t) ^ 2 / Real.pi ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
  have ha := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have h := (ha.pow 2).div_const (Real.pi ^ 2)
  convert h using 1
  field_simp [Real.pi_ne_zero]
  ring

private theorem integral_cauchySignedDensity_tail (a : ℝ) :
    (∫ t in Ioi (-a), cauchySignedDensity t) =
      1 / 4 - (Real.arctan a) ^ 2 / Real.pi ^ 2 := by
  have hc : Continuous (fun t : ℝ ↦ (Real.arctan t) ^ 2 / Real.pi ^ 2) :=
    (Real.continuous_arctan.pow 2).div_const _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := -a) hc.continuousWithinAt
    (fun t _ ↦ hasDerivAt_cauchyPrimitive t) integrable_cauchySignedDensity.integrableOn
    tendsto_cauchyPrimitive
  simpa only [Real.arctan_neg, neg_sq] using h

/-- The ORIGINAL actual population score has the explicit arctangent-squared
formula. The defining actual signed law, proper fibre integrals and tail FTC
precede this evaluation; M is not defined by the reference expression.
CJN (2020), score convention Section 4.1, p. 2212. -/
theorem integral_msCritVec_cauchy (b : E2) :
    (∫ z, msCritVec b z ∂cauchyMsLaw) =
      1 / 4 - ((Real.arctan ⟪msVecBasis 0, b⟫) ^ 2 +
        (Real.arctan ⟪msVecBasis 1, b⟫) ^ 2) / (2 * Real.pi ^ 2) := by
  rw [msCritVec_eq_indexCrit]
  have hm := integral_indexCrit_eq hasSigned_cauchyMsLaw
    (measurable_snd.comp measurable_snd : Measurable (fun z : Bool × ℝ × E2 ↦ z.2.2))
    (measurable_cauchySignedDensity.comp measurable_snd) b
  have hQ : cauchyMsLaw.map (fun z : Bool × ℝ × E2 ↦ z.2.2) = cauchyFeatureLaw :=
    observedLaw_feature_map _ _ _ _
  rw [hQ] at hm
  rw [hm]
  have he : (fun v : E2 ↦ indexTail (fun _ t ↦ cauchySignedDensity t) v ⟪v, b⟫) =
      fun v ↦ 1 / 4 - (Real.arctan ⟪v, b⟫) ^ 2 / Real.pi ^ 2 := by
    funext v
    exact integral_cauchySignedDensity_tail ⟪v, b⟫
  rw [he, cauchyFeatureLaw, integral_unifLaw]
  simp only [Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- The source-given CDF for the actual independent Cauchy error law.
Its actual-measure normalization and formula are proved locally above. -/
noncomputable def cauchyPopulationCDF (_v : E2) (p : ℝ × ℝ) : ℝ :=
  cdf (cauchyMeasure 0 1) p.1

private theorem cauchyPopulationCDF_regular :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cauchyPopulationCDF v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (cauchyPopulationCDF v) p (1, 0)| ≤ Real.pi⁻¹ ∧
        |fderiv ℝ (cauchyPopulationCDF v) p (0, 1)| ≤ 0 := by
  apply ae_of_all
  intro v
  have he : cauchyPopulationCDF v = errorCDF cauchyErrorKernel v := rfl
  rw [he]
  have hr := cauchy_error_regular v
  refine ⟨hr.1, fun p ↦ ?_⟩
  rw [(hr.2 p).1, (hr.2 p).2, abs_of_pos (standardCauchy_density_pos_bound p.1).1]
  exact ⟨(standardCauchy_density_pos_bound p.1).2, by simp⟩

/-- The EXPLICIT source boundary operator for this actual law equals I/pi².
This is a proved model boundary certificate, not an assumed population
Hessian. The new population consumer below derives the Hessian identity. -/
theorem sourceCurvature_cauchy :
    sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF (0 : E2) =
      (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
  obtain ⟨f, d, _, _, _, _, _, hfc, hdc, _, _, _, _, _, _, _, _, _, _, _, hH, _, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hAll : ∀ᵐ v ∂cauchyFeatureLaw, ∀ u t,
      cdf (cauchyErrorKernel (v, t)) u = cauchyPopulationCDF v (u, t) :=
    ae_of_all _ fun _ _ _ ↦ rfl
  have he := populationCurvature_eq_source cauchyFeatureLaw cauchyIndexKernel
    cauchyErrorKernel cauchyPopulationCDF (0 : E2) hfc hdc hAll
  have hH' : populationCurvature cauchyFeatureLaw f d (0 : E2) =
      (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
    simpa only [populationCurvature, inner_zero_right, neg_zero] using hH
  exact he.symm.trans hH'

private theorem cauchy_source_PD (h : E2) (hne : h ≠ 0) :
    0 < sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF (0 : E2) h h := by
  rw [sourceCurvature_cauchy]
  change 0 < (Real.pi ^ 2)⁻¹ * ⟪h, h⟫
  exact mul_pos (by positivity) (real_inner_self_pos.mpr hne)

/-- This ACTUAL population criterion is globally smooth. In particular the
client derives nearby population C2 as requested in source MS(iv); the generic
SF1 population theorem does not assert that implication. -/
theorem contDiff_population_cauchy :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) := by
  have he : (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) = fun b ↦
      1 / 4 - ((Real.arctan ⟪msVecBasis 0, b⟫) ^ 2 +
        (Real.arctan ⟪msVecBasis 1, b⟫) ^ 2) / (2 * Real.pi ^ 2) :=
    funext integral_msCritVec_cauchy
  rw [he]
  have h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ Real.arctan ⟪msVecBasis 0, b⟫) :=
    Real.contDiff_arctan.comp (innerSL ℝ (msVecBasis 0)).contDiff
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ Real.arctan ⟪msVecBasis 1, b⟫) :=
    Real.contDiff_arctan.comp (innerSL ℝ (msVecBasis 1)).contDiff
  exact contDiff_const.sub (((h0.pow 2).add (h1.pow 2)).div_const (2 * Real.pi ^ 2))

private theorem forall_cauchy_basis_of_ae {p : E2 → Prop}
    (h : ∀ᵐ v ∂cauchyFeatureLaw, p v) : ∀ j : Fin 2, p (msVecBasis j) := by
  rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)] at h
  rw [ae_finsetSum_measure_iff] at h
  intro j
  have hj := h j (Finset.mem_univ j)
  simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq] using! hj

private theorem cauchy_singleton_null (a : ℝ) : cauchyMeasure 0 1 {a} = 0 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton a)

/-- The ACTUAL full regressor (index,feature) is not supported on any
nonzero linear-form kernel. This is the source full-rank condition in finite
dimension. It uses atomless positive-support index law and two feature atoms,
not a fictitious finite covariance matrix for the Cauchy index. -/
theorem cauchy_regressor_full_rank (a : ℝ) (b : E2) (hne : (a, b) ≠ (0, 0)) :
    (cauchyFeatureLaw ⊗ₘ cauchyIndexKernel)
      {p : E2 × ℝ | a * p.2 + ⟪p.1, b⟫ ≠ 0} ≠ 0 := by
  intro hz
  have hAE : ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel), a * p.2 + ⟪p.1, b⟫ = 0 := by
    rw [ae_iff]
    exact hz
  have hr := Measure.ae_ae_of_ae_compProd hAE
  by_cases ha : a = 0
  · have hbAE : ∀ᵐ v ∂cauchyFeatureLaw, ⟪v, b⟫ = 0 := by
      filter_upwards [hr] with v hv
      obtain ⟨t, ht⟩ := hv.exists
      simpa only [ha, zero_mul, zero_add] using ht
    have hc := forall_cauchy_basis_of_ae hbAE
    have hb : b = 0 := by
      have hcoef : ∀ j : Fin 2, msVecBasis.repr b j = 0 := fun j ↦
        (msVecBasis.repr_apply_apply b j).trans (hc j)
      apply msVecBasis.repr.injective
      ext j
      simpa using hcoef j
    exact hne (by simp [ha, hb])
  · obtain ⟨v, hv⟩ := hr.exists
    change ∀ᵐ t ∂cauchyMeasure 0 1, a * t + ⟪v, b⟫ = 0 at hv
    have he : ∀ᵐ t ∂cauchyMeasure 0 1, t = -⟪v, b⟫ / a := by
      filter_upwards [hv] with t ht
      apply (eq_div_iff ha).mpr
      nlinarith
    have hn : ∀ᵐ t ∂cauchyMeasure 0 1, t ≠ -⟪v, b⟫ / a := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using cauchy_singleton_null (-⟪v, b⟫ / a)
    obtain ⟨t, ht, hnt⟩ := (he.and hn).exists
    exact hnt ht

/-- The original actual conditional binary response is strictly between0
and1 in this model. This reuses its proved actual-law boundary certificate;
no conditional probability or moment conclusion is supplied as a premise. -/
theorem cauchy_response_strict : ∀ v : E2, ∀ t : ℝ,
    0 < (cauchyErrorKernel (v, t)).real (Ici (-t)) ∧
      (cauchyErrorKernel (v, t)).real (Ici (-t)) < 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩ :=
    exists_cauchy_positive_boundary_operator
  exact hr

/-- Every hypothesis of the NEW given-CDF M2 population consumer is
discharged for the actual Cauchy law. The SAME returned versions have the
proper explicit boundary target I/pi², which is the derivative of the ACTUAL
gradient. No estimator or desired population conclusion is an input. -/
theorem exists_population_geometry_cauchy :
    ∃ (kh : Kernel (E2 × ℝ) ℝ) (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      IsMarkovKernel kh ∧ observedLaw cauchyFeatureLaw cauchyIndexKernel kh (0 : E2) =
        cauchyMsLaw ∧ Measurable (Function.uncurry (response kh (0 : E2))) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      populationCurvature cauchyFeatureLaw f d (0 : E2) =
        (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      HasFDerivAt (fderiv ℝ (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw))
        (-((Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ))) 0 ∧
      (∀ b : E2, b ≠ 0 → (∫ z, msCritVec b z ∂cauchyMsLaw) <
        ∫ z, msCritVec (0 : E2) z ∂cauchyMsLaw) ∧
      ∀ R : ℝ, 0 < R → IsCompact (closedBall (0 : E2) R) ∧
        (0 : E2) ∈ interior (closedBall (0 : E2) R) ∧
        ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ b ∈ closedBall (0 : E2) R, δ ≤ ‖b‖ →
            (∫ z, msCritVec b z ∂cauchyMsLaw) ≤
              (∫ z, msCritVec (0 : E2) z ∂cauchyMsLaw) - gap := by
  obtain ⟨kh, hkh, hLaw, f, d, hmm, hfm, hdm, _, _, hCurve, _, _, _,
      hGrad, _, hSecond, _, hUnique, hGap⟩ := exists_population_geometry_of_givenCDF
    cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
    (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr Real.pi_pos.le) le_rfl
    cauchy_index_primitives cauchyPopulationCDF_regular (fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    cauchy_median_zero cauchyFeature_moment_two.1 cauchy_source_PD
  have hCurve' := hCurve.trans sourceCurvature_cauchy
  have hF : fderiv ℝ (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) =
      indexGrad cauchyFeatureLaw (fun v t ↦ response kh (0 : E2) v t * f v t) := by
    funext b
    exact (hGrad b).fderiv
  rw [← hF, sourceCurvature_cauchy] at hSecond
  refine ⟨kh, f, d, hkh, hLaw, hmm, hfm, hdm, hCurve', hSecond, hUnique, ?_⟩
  intro R hR
  refine ⟨isCompact_closedBall (0 : E2) R, ?_, ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds (0 : E2) hR)
  · intro δ hδ
    simpa only [sub_zero, cauchyMsLaw] using!
      hGap (closedBall (0 : E2) R) (isCompact_closedBall (0 : E2) R) δ hδ

end EmpiricalProcess.CubeRoot.MSPopulation
