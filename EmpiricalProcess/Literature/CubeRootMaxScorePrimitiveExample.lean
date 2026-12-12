/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveLaw
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A global Cauchy-index and Cauchy-error primitive law

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212,
and supplement pp. 14–18. Features are uniform on two orthonormal basis
vectors; index and error are independent standard Cauchy variables. The
binary response is the ACTUAL greater-than-or-equal threshold image of the
normalized latent Markov law. The actual CDF formula is derived from the
real Cauchy measure and a proper improper integral, not assumed.
No index/error first moment or oracle estimator is introduced. Source
primitive-law certificates are separate from a full MS identification/rate/
Gaussian/bootstrap theorem, CMS, Honoré–Kyriazidou or optimality.
-/

namespace EmpiricalProcess.CubeRoot.MSPrimitive

open MeasureTheory ProbabilityTheory Set Filter Topology Real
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

/-- The actual nondegenerate feature law, with unit sixth moment. -/
noncomputable def cauchyFeatureLaw : Measure E2 := unifLaw msVecBasis

instance isProbabilityMeasure_cauchyFeatureLaw : IsProbabilityMeasure cauchyFeatureLaw :=
  isProbabilityMeasure_unifLaw msVecBasis

/-- The actual positive-density standard Cauchy index kernel. -/
noncomputable def cauchyIndexKernel : Kernel E2 ℝ := Kernel.const E2 (cauchyMeasure 0 1)

instance isMarkovKernel_cauchyIndexKernel : IsMarkovKernel cauchyIndexKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const E2 (cauchyMeasure 0 1)))

/-- The actual standard Cauchy error kernel, independent of feature and index. -/
noncomputable def cauchyErrorKernel : Kernel (E2 × ℝ) ℝ :=
  Kernel.const (E2 × ℝ) (cauchyMeasure 0 1)

instance isMarkovKernel_cauchyErrorKernel : IsMarkovKernel cauchyErrorKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const (E2 × ℝ) (cauchyMeasure 0 1)))

/-- The actual observed binary law at generating parameter zero. This defines
the LAW and is not a true-point estimator or a claim about an oracle procedure. -/
noncomputable def cauchyMsLaw : Measure (Bool × ℝ × E2) :=
  observedLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel 0

instance isProbabilityMeasure_cauchyMsLaw : IsProbabilityMeasure cauchyMsLaw :=
  inferInstanceAs (IsProbabilityMeasure
    (observedLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel 0))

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

/-- All selected-CDF/median/density/proper feature-moment inputs of the NEW
primitive bridge are discharged for the actual unbounded Cauchy-index/error
law. Its measurable versions are derived by that bridge, not assumed.
This is a primitive-law certificate, not an estimator/rate/GP theorem.
CJN (2020), Section 4.1, pp. 2211–2212 and supplement pp. 14–18. -/
theorem exists_cauchy_source_primitives :
    let P := observedLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel (0 : E2)
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry (response cauchyErrorKernel (0 : E2))) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧ 0 ≤ 2 * ((Real.pi⁻¹) + (0 : ℝ)) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      HasMsCondDensity P f ∧
      HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (fun v t ↦ response cauchyErrorKernel (0 : E2) v t * f v t) ∧
      (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ (Real.pi⁻¹)) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, 0 < f v t) ∧
      (∀ v t, |response cauchyErrorKernel (0 : E2) v t * f v t| ≤ (Real.pi⁻¹)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        response cauchyErrorKernel (0 : E2) v (-⟪v, (0 : E2)⟫) = 0) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        HasDerivAt (response cauchyErrorKernel (0 : E2) v) (d v) (-⟪v, (0 : E2)⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        ContinuousAt (f v) (-⟪v, (0 : E2)⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2), ∀ t,
        |response cauchyErrorKernel (0 : E2) v t -
          response cauchyErrorKernel (0 : E2) v (-⟪v, (0 : E2)⟫)| ≤
          2 * ((Real.pi⁻¹) + (0 : ℝ)) * |t + ⟪v, (0 : E2)⟫|) ∧
      Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖ ^ 6) P := by
  have hError : ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) ∧
      ∀ p : ℝ × ℝ,
        |fderiv ℝ (errorCDF cauchyErrorKernel v) p (1, 0)| ≤ Real.pi⁻¹ ∧
        |fderiv ℝ (errorCDF cauchyErrorKernel v) p (0, 1)| ≤ 0 := by
    apply ae_of_all
    intro v
    refine ⟨(cauchy_error_regular v).1, ?_⟩
    intro p
    rw [((cauchy_error_regular v).2 p).1, ((cauchy_error_regular v).2 p).2,
      abs_of_pos (standardCauchy_density_pos_bound p.1).1, abs_zero]
    exact ⟨(standardCauchy_density_pos_bound p.1).2, le_rfl⟩
  exact exists_source_response_primitives cauchyFeatureLaw cauchyIndexKernel
    cauchyErrorKernel (0 : E2) (inv_nonneg.mpr Real.pi_pos.le)
    (inv_nonneg.mpr Real.pi_pos.le) (by norm_num) cauchy_index_primitives hError
    cauchy_median_zero cauchyFeature_moment_six.1

private theorem cdf_standardCauchy_strict (t : ℝ) :
    0 < cdf (cauchyMeasure 0 1) t ∧ cdf (cauchyMeasure 0 1) t < 1 := by
  rw [cdf_standardCauchy]
  have hl : -(1 / 2 : ℝ) < Real.arctan t / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan t])
  have hu : Real.arctan t / Real.pi < (1 / 2 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two t])
  constructor <;> linarith

private theorem standardCauchy_tail_eq_cdf (t : ℝ) :
    (cauchyMeasure 0 1).real (Ici (-t)) = cdf (cauchyMeasure 0 1) t := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  have hz : μ {(-t)} = 0 := by
    rw [show μ = volume.withDensity (cauchyPDF 0 1) from
      cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton (-t))
  have he : μ.real (Iio (-t)) = cdf μ (-t) := by
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic' hz)]
    exact (cdf_eq_real μ (-t)).symm
  have hs := probReal_add_probReal_compl (μ := μ) (s := Iio (-t)) measurableSet_Iio
  rw [compl_Iio, he] at hs
  have hsym : cdf μ (-t) = 1 - cdf μ t := by
    rw [cdf_standardCauchy, cdf_standardCauchy, Real.arctan_neg]
    ring
  rw [hsym] at hs
  linarith

private theorem cauchy_basis_rank_sum :
    (∑ j : Fin 2, innerRankOne (msVecBasis j)) =
      (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
  ext u w
  simp only [sum_apply, innerRankOne_apply]
  calc
    _ = ∑ j : Fin 2, ⟪u, msVecBasis j⟫ * ⟪msVecBasis j, w⟫ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm (msVecBasis j) u]
    _ = _ := msVecBasis.sum_inner_mul_inner u w

/-- The actual Cauchy-index/error primitive law has the FULL proper boundary
operator H=I/pi² and strict positive curvature in every nonzero direction.
All NEW source primitives and actual conditional response probabilities are
discharged. The matrix is a theoretical boundary operator, not a true-point
estimator. No identification/rate/GP/feasible-bootstrap conclusion is inferred
from this matrix. CJN (2020), Section 4.1, p. 2212 and supplement pp. 14–18. -/
theorem exists_cauchy_positive_boundary_operator :
    let P := observedLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel (0 : E2)
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry (response cauchyErrorKernel (0 : E2))) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧ 0 ≤ 2 * ((Real.pi⁻¹) + (0 : ℝ)) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      HasMsCondDensity P f ∧
      HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (fun v t ↦ response cauchyErrorKernel (0 : E2) v t * f v t) ∧
      (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ (Real.pi⁻¹)) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, 0 < f v t) ∧
      (∀ v t, |response cauchyErrorKernel (0 : E2) v t * f v t| ≤ (Real.pi⁻¹)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        response cauchyErrorKernel (0 : E2) v (-⟪v, (0 : E2)⟫) = 0) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        HasDerivAt (response cauchyErrorKernel (0 : E2) v) (d v) (-⟪v, (0 : E2)⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2),
        ContinuousAt (f v) (-⟪v, (0 : E2)⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E2 ↦ z.2.2), ∀ t,
        |response cauchyErrorKernel (0 : E2) v t -
          response cauchyErrorKernel (0 : E2) v (-⟪v, (0 : E2)⟫)| ≤
          2 * ((Real.pi⁻¹) + (0 : ℝ)) * |t + ⟪v, (0 : E2)⟫|) ∧
      Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖ ^ 6) P ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0 =
        (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ u : E2, u ≠ 0 → 0 <
        (-indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0) u u) ∧
      (∀ v : E2, ∀ t : ℝ,
        0 < (cauchyErrorKernel (v, t)).real (Ici (-t)) ∧
          (cauchyErrorKernel (v, t)).real (Ici (-t)) < 1) := by
  obtain ⟨f, d, hmm, hfm, hdm, hL, hden, hcanon, hslope, hDensity, hSigned,
    hfB, hfpos, hprod, hm0, hderiv, hfcont, hinc, hM6⟩ := exists_cauchy_source_primitives
  have hfvalue : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      f v t = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
    filter_upwards [hcanon] with v hv t
    have hdf : deriv (cdf (cauchyIndexKernel v)) t = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
      change deriv (cdf (cauchyMeasure 0 1)) t = _
      exact (hasDerivAt_cdf_standardCauchy t).deriv
    exact (hv t).trans hdf
  have hdvalue : ∀ᵐ v ∂cauchyFeatureLaw, d v = 2 * Real.pi⁻¹ := by
    filter_upwards [hslope] with v hv
    have hu : fderiv ℝ (errorCDF cauchyErrorKernel v) (0, 0) (1, 0) = Real.pi⁻¹ := by
      simpa using ((cauchy_error_regular v).2 ((0 : ℝ), (0 : ℝ))).1
    simpa only [inner_zero_right, neg_zero, hu] using hv
  let C : ℝ := 2 * (Real.pi ^ 2)⁻¹
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcoef : ∀ᵐ v ∂cauchyFeatureLaw, d v * f v 0 = C := by
    filter_upwards [hfvalue, hdvalue] with v hf hd
    rw [hd, hf 0]
    dsimp only [C]
    norm_num only [zero_pow, zero_add, add_zero, inv_one, mul_one]
    rw [← inv_pow]
    ring
  let G : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    fun v ↦ (-(d v * f v 0)) • innerRankOne v
  have hGm : Measurable G :=
    ((hdm.mul (hfm.comp (measurable_id.prodMk measurable_const))).neg).smul
      continuous_innerRankOne.measurable
  have hGi : Integrable G cauchyFeatureLaw :=
    Integrable.of_bound hGm.aestronglyMeasurable C (by
      filter_upwards [hcoef, ae_cauchyFeature_norm] with v hv hn
      dsimp only [G]
      rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg, hv, hn,
        one_pow, mul_one, abs_of_pos hC])
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  have hHconst : H = ∫ v : E2, (-C) • innerRankOne v ∂cauchyFeatureLaw := by
    change (∫ v : E2, (-(d v * f v 0)) • innerRankOne v ∂cauchyFeatureLaw) = _
    apply integral_congr_ae
    filter_upwards [hcoef] with v hv
    rw [hv]
  have hHeq : -H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
    rw [hHconst, cauchyFeatureLaw, integral_unifLaw]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [← Finset.smul_sum, cauchy_basis_rank_sum, smul_smul, ← neg_smul]
    congr 1
    dsimp only [C]
    ring
  have hHpos : ∀ u : E2, u ≠ 0 → 0 < (-H) u u := by
    intro u hu
    rw [hHeq]
    change (0 : ℝ) < (Real.pi ^ 2)⁻¹ * ⟪u, u⟫
    exact mul_pos (inv_pos.mpr (pow_pos Real.pi_pos 2)) (real_inner_self_pos.mpr hu)
  have hp : ∀ v : E2, ∀ t : ℝ,
      0 < (cauchyErrorKernel (v, t)).real (Ici (-t)) ∧
        (cauchyErrorKernel (v, t)).real (Ici (-t)) < 1 := by
    intro v t
    change 0 < (cauchyMeasure 0 1).real (Ici (-t)) ∧
      (cauchyMeasure 0 1).real (Ici (-t)) < 1
    rw [standardCauchy_tail_eq_cdf]
    exact cdf_standardCauchy_strict t
  exact ⟨f, d, hmm, hfm, hdm, hL, hden, hcanon, hslope, hDensity, hSigned,
    hfB, hfpos, hprod, hm0, hderiv, hfcont, hinc, hM6, hGi, hHeq, hHpos, hp⟩

end EmpiricalProcess.CubeRoot.MSPrimitive
