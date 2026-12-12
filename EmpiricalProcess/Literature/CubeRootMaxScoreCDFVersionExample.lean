/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreCDFVersions
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveExample
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A dirty boundary kernel and its derived regular source-CDF version

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212 and
supplement Condition MS, pp. 14–18. The actual index is standard Cauchy
and features are uniform on two basis vectors. The conditional error is
standard Cauchy away from index zero and a point mass at zero on that
null boundary. A source-given smooth CDF determines a regular version
with the SAME whole observed law; conditional fields at the dirty null
boundary differ. No source error or full MS identification/rate/GP,
CMS, Honoré–Kyriazidou or optimality claim is made.
-/

namespace EmpiricalProcess.CubeRoot.CDFVersions

open MeasureTheory ProbabilityTheory Set Filter Topology Real MSPrimitive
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

private theorem cauchyFeature_moment_six :
    Integrable (fun v : E2 ↦ ‖v‖ ^ 6) cauchyFeatureLaw ∧
      (∫ v : E2, ‖v‖ ^ 6 ∂cauchyFeatureLaw) = 1 := by
  have he : (fun v : E2 ↦ ‖v‖ ^ 6) =ᵐ[cauchyFeatureLaw] (fun _ ↦ (1 : ℝ)) :=
    ae_cauchyFeature_norm.mono fun v hv ↦ by
      change ‖v‖ ^ 6 = (1 : ℝ)
      rw [hv, one_pow]
  refine ⟨(integrable_const 1).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  simp


/-- An ACTUAL normalized error kernel, deliberately atomic at the null index
boundary. Its CDF is not the smooth source-given version at that boundary. -/
noncomputable def dirtyCauchyKernel : Kernel (E2 × ℝ) ℝ := by
  classical
  exact Kernel.piecewise
    (show MeasurableSet {p : E2 × ℝ | p.2 = 0} from
      measurableSet_eq_fun measurable_snd measurable_const)
    (Kernel.const (E2 × ℝ) (Measure.dirac (0 : ℝ))) cauchyErrorKernel

instance isMarkovKernel_dirtyCauchyKernel : IsMarkovKernel dirtyCauchyKernel := by
  classical
  unfold dirtyCauchyKernel
  infer_instance

private theorem dirtyCauchyKernel_apply (p : E2 × ℝ) :
    dirtyCauchyKernel p = if p.2 = 0 then Measure.dirac (0 : ℝ) else cauchyMeasure 0 1 := by
  classical
  rfl

/-- The smooth source-given CDF, in source order (error u, index t). -/
noncomputable def givenCauchyCDF (_v : E2) (p : ℝ × ℝ) : ℝ :=
  1 / 2 + Real.arctan p.1 / Real.pi

private theorem dirtyCauchyKernel_ae_eq :
    dirtyCauchyKernel =ᵐ[cauchyFeatureLaw ⊗ₘ cauchyIndexKernel] cauchyErrorKernel := by
  have hz : cauchyMeasure 0 1 {(0 : ℝ)} = 0 := by
    rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have ht : ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel), p.2 ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl
    apply ae_of_all
    intro v
    change ∀ᵐ t ∂cauchyMeasure 0 1, t ≠ 0
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hz
  exact ht.mono fun p hp ↦ by
    rw [dirtyCauchyKernel_apply, ite_eq_right hp]
    rfl

private theorem givenCauchyCDF_regular :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (givenCauchyCDF v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (givenCauchyCDF v) p (1, 0)| ≤ Real.pi⁻¹ ∧
        |fderiv ℝ (givenCauchyCDF v) p (0, 1)| ≤ 0 := by
  apply ae_of_all
  intro v
  have he : givenCauchyCDF v = errorCDF cauchyErrorKernel v := by
    funext p
    exact (cdf_standardCauchy p.1).symm
  rw [he]
  have hr := cauchy_error_regular v
  refine ⟨hr.1, fun p ↦ ?_⟩
  rw [(hr.2 p).1, (hr.2 p).2, abs_of_pos (standardCauchy_density_pos_bound p.1).1]
  exact ⟨(standardCauchy_density_pos_bound p.1).2, by simp⟩

private theorem givenCauchyCDF_agreement (q : ℚ) :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      givenCauchyCDF p.1 (q, p.2) = cdf (dirtyCauchyKernel p) q := by
  filter_upwards [dirtyCauchyKernel_ae_eq] with p hp
  rw [hp]
  exact (cdf_standardCauchy q).symm

private theorem dirtyCauchyKernel_median :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      (1 / 2 : ℝ≥0∞) ≤ dirtyCauchyKernel p (Iic 0) ∧
        (1 / 2 : ℝ≥0∞) ≤ dirtyCauchyKernel p (Ici 0) := by
  filter_upwards [dirtyCauchyKernel_ae_eq, cauchy_median_zero] with p hp hm
  simpa only [hp] using hm

private theorem forall_basis_of_ae {p : E2 → Prop} (h : ∀ᵐ v ∂cauchyFeatureLaw, p v) :
    ∀ j : Fin 2, p (msVecBasis j) := by
  rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)] at h
  rw [ae_finsetSum_measure_iff] at h
  intro j
  have hj := h j (Finset.mem_univ j)
  simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq] using! hj

/-- The two feature atoms have positive actual probability. -/
theorem cauchyFeature_basis_mass (j : Fin 2) :
    cauchyFeatureLaw {msVecBasis j} = (1 / 2 : ℝ≥0∞) := by
  classical
  have hinj := msVecBasis.orthonormal.linearIndependent.injective
  simp only [cauchyFeatureLaw, unifLaw, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  have he : ∀ i : Fin 2, Measure.dirac (msVecBasis i) {msVecBasis j} =
      if i = j then 1 else 0 := by
    intro i
    simp only [Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, hinj.eq_iff,
      Pi.one_apply]
  simp_rw [he]
  simp [smul_eq_mul, one_div]

/-- At the dirty null boundary the ACTUAL >=0 conditional sign mean is +1,
whereas the CDF-based response field is -1. No atomless-CDF identity is
applied to the dirty point mass. -/
theorem dirty_boundary_values (v : E2) :
    cdf (dirtyCauchyKernel (v, 0)) 0 = 1 ∧
      (∫ u, boolSign (observed (0 : E2) ((v, 0), u)).1 ∂dirtyCauchyKernel (v, 0)) = 1 ∧
      response dirtyCauchyKernel (0 : E2) v 0 = -1 := by
  have he : dirtyCauchyKernel (v, 0) = Measure.dirac (0 : ℝ) := by
    rw [dirtyCauchyKernel_apply, ite_eq_left rfl]
  have hc : cdf (dirtyCauchyKernel (v, 0)) 0 = 1 := by
    rw [he, cdf_eq_real]
    simp [measureReal_def]
  refine ⟨hc, ?_, ?_⟩
  · rw [he, integral_dirac]
    norm_num [observed, boolSign]
  · simp only [response, inner_zero_right, add_zero, neg_zero, kernelCDF, hc]
    norm_num

private theorem singleton_zero_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) (u : ℝ) : μ {u} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton]
  rw [hc.continuousAt.continuousWithinAt.leftLim_eq]
  simp only [sub_self, ENNReal.ofReal_zero]

/-- A nondegenerate actual dirty-boundary law ACTIVELY invokes the NEW
source-given-CDF reconstruction and the selected-kernel primitive consumer.
The returned regular response retains its own proper integral and boundary
value on BOTH positive-mass feature atoms. Whole observed laws are equal,
while dirty and regular conditional fields differ at the null index zero.
No T/U moments, oracle estimator, full MS/rate/GP or optimality are assumed. -/
theorem exists_dirty_cauchy_regular_primitives :
    ∃ kh : Kernel (E2 × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw cauchyFeatureLaw cauchyIndexKernel kh (0 : E2) =
        observedLaw cauchyFeatureLaw cauchyIndexKernel dirtyCauchyKernel (0 : E2) ∧
      ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
        Measurable (Function.uncurry (response kh (0 : E2))) ∧
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        HasMsCondDensity (observedLaw cauchyFeatureLaw cauchyIndexKernel
          dirtyCauchyKernel (0 : E2)) f ∧
        HasSignedIndexDensity (observedLaw cauchyFeatureLaw cauchyIndexKernel
          dirtyCauchyKernel (0 : E2)) (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
          (fun z ↦ z.2.2) (fun v t ↦ response kh (0 : E2) v t * f v t) ∧
        (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ Real.pi⁻¹) ∧
        (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, 0 < f v t) ∧
        (∀ᵐ v ∂cauchyFeatureLaw,
          d v = 2 * fderiv ℝ (errorCDF kh v) (0, 0) (1, 0)) ∧
        ∀ j : Fin 2, cdf (kh (msVecBasis j, 0)) 0 = 1 / 2 ∧
          kh (msVecBasis j, 0) {0} = 0 ∧
          Integrable (fun u ↦ boolSign (observed (0 : E2) ((msVecBasis j, 0), u)).1)
            (kh (msVecBasis j, 0)) ∧
          (∫ u, boolSign (observed (0 : E2) ((msVecBasis j, 0), u)).1
            ∂kh (msVecBasis j, 0)) = 0 ∧ response kh (0 : E2) (msVecBasis j) 0 = 0 := by
  obtain ⟨kh, hkh, _, hAll, hLaw, hout⟩ := exists_source_primitives_of_givenCDF
    cauchyFeatureLaw cauchyIndexKernel dirtyCauchyKernel givenCauchyCDF (0 : E2)
    (inv_nonneg.mpr Real.pi_pos.le) (inv_nonneg.mpr Real.pi_pos.le) le_rfl
    cauchy_index_primitives givenCauchyCDF_regular givenCauchyCDF_agreement
    dirtyCauchyKernel_median cauchyFeature_moment_six.1
  let : IsMarkovKernel kh := hkh
  obtain ⟨f, d, hmm, hfm, hdm, _, _, _, hd, hMs, hSigned, hfb, hfp, _, _, _, _, _, _⟩ := hout
  refine ⟨kh, hkh, hLaw, f, d, hmm, hfm, hdm, hMs, hSigned, hfb, hfp, ?_, ?_⟩
  · simpa only [inner_zero_right, neg_zero] using hd
  · have hb := forall_basis_of_ae hAll
    intro j
    have hcdf : (cdf (kh (msVecBasis j, 0)) : ℝ → ℝ) = cdf (cauchyMeasure 0 1) := by
      funext u
      exact (hb j u 0).trans (cdf_standardCauchy u).symm
    have hc : Continuous (cdf (kh (msVecBasis j, 0))) := by
      rw [hcdf]
      exact contDiff_cdf_standardCauchy.continuous
    have hc0 : cdf (kh (msVecBasis j, 0)) 0 = 1 / 2 := by
      rw [hcdf, cdf_standardCauchy]
      simp
    have hr : response kh (0 : E2) (msVecBasis j) 0 = 0 := by
      simp only [response, inner_zero_right, add_zero, neg_zero, kernelCDF, hc0]
      norm_num
    have hint := integrable_sign_and_integral_response kh (0 : E2) (msVecBasis j) 0 hc
    exact ⟨hc0, singleton_zero_of_continuous_cdf _ hc 0, hint.1, hint.2.trans hr, hr⟩

end EmpiricalProcess.CubeRoot.CDFVersions
