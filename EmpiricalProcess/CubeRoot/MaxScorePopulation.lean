/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.CubeRoot.MaxScoreCDFVersions
import EmpiricalProcess.CubeRoot.IndexCriterion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Actual population maximum score at a median boundary

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212 and
supplement Condition MS and Corollary MS, pp. 14–18. The actual population
criterion uses the original greater-than-or-equal indicator. A zero
conditional-response boundary permits a derivative of the response-density
product using continuity of the index density, without a derivative of that
density or a neighboring product derivative. Population C2 on a neighborhood
is a separate explicit source MS(iv) assumption. No full MS/CRA, estimator,
rate/GP/bootstrap, CMS, Honoré–Kyriazidou or optimality claim is made.
-/

namespace EmpiricalProcess.CubeRoot.MSPopulation

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric
open scoped ENNReal NNReal RealInnerProductSpace

private theorem proper_density_abs_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f a : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hden : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (ham : Measurable a) (ha : ∀ t, |a t| ≤ 1) :
    Integrable (fun t ↦ a t * f t) ∧ (∫ t, |a t * f t|) ≤ 1 := by
  have hi : Integrable a μ := Integrable.of_bound ham.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using ha t)
  have hi' : Integrable a (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) := hden ▸ hi
  have hp := (integrable_withDensity_iff_integrable_smul' hfm.ennreal_ofReal
    (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)).mp hi'
  have hip : Integrable (fun t ↦ a t * f t) := by
    simpa only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul, mul_comm] using hp
  have he : (∫ t, |a t * f t|) = ∫ t, |a t| ∂μ := by
    rw [hden, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      change |a t * f t| = (ENNReal.ofReal (f t)).toReal * |a t|
      rw [abs_mul, abs_of_nonneg (hf0 t), ENNReal.toReal_ofReal (hf0 t)]
      ring
  refine ⟨hip, ?_⟩
  rw [he]
  calc (∫ t, |a t| ∂μ) ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono hi.abs (integrable_const 1) ha
    _ = 1 := by simp

/-- The zero response removes the need for an index-density derivative.
This boundary product rule is the SF1 step behind the source Hessian
representation in CJN (2020), supplement Corollary MS, p. 15. It makes no
claim of differentiability of the product at neighboring points. -/
theorem hasDerivAt_mul_of_zero_of_continuousAt {m f : ℝ → ℝ} {d c : ℝ}
    (hm : HasDerivAt m d c) (hm0 : m c = 0) (hf : ContinuousAt f c) :
    HasDerivAt (fun t ↦ m t * f t) (d * f c) c := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have he : slope (fun t ↦ m t * f t) c = fun t ↦ slope m c t * f t := by
    funext t
    simp only [slope_def_field, hm0, zero_mul, sub_zero]
    ring
  rw [he]
  exact hm.tendsto_slope.mul (hf.tendsto.mono_left nhdsWithin_le_nhds)

section ActualKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem abs_response_le_one (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 v : E) (t : ℝ) : |MSPrimitive.response k θ0 v t| ≤ 1 := by
  change |1 - 2 * cdf (k (v, t)) (-(t + ⟪v, θ0⟫))| ≤ 1
  rw [abs_le]
  constructor <;> linarith [cdf_nonneg (k (v, t)) (-(t + ⟪v, θ0⟫)),
    cdf_le_one (k (v, t)) (-(t + ⟪v, θ0⟫))]

/-- The ACTUAL-kernel CDF-based response field times the index density has
proper fibre L1 norm at most1, derived from normalization and CDF bounds.
Its conditional-mean interpretation requires the threshold atomlessness
established for the later regular-kernel population consumer.
No integrability conclusion or index/error moment is a premise. CJN (2020),
Section 4.1, p. 2212 and supplement MS, pp. 14–15. -/
theorem ae_integrable_response_density (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ v t, 0 ≤ f v t)
    (hden : ∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) :
    ∀ᵐ v ∂Q, Integrable (fun t ↦ MSPrimitive.response k θ0 v t * f v t) ∧
      (∫ t, |MSPrimitive.response k θ0 v t * f v t|) ≤ 1 := by
  filter_upwards [hden] with v hv
  have hfv : Measurable (f v) := by
    simpa only [Function.comp_def, Function.uncurry_def] using!
      hfm.comp (measurable_const.prodMk measurable_id)
  have hmv : Measurable (MSPrimitive.response k θ0 v) := by
    simpa only [Function.comp_def, Function.uncurry_def] using!
      (MSPrimitive.measurable_response k θ0).comp (measurable_const.prodMk measurable_id)
  exact proper_density_abs_test (eta v) hfv (hf0 v) hv hmv (abs_response_le_one k θ0 v)

/-- Proper feature integrability of the CDF-based response-density L1 norm is derived
before differentiating a population criterion. No feature moment is needed
for this bounded probability-law step. CJN (2020), supplement MS, pp. 14–15. -/
theorem integrable_integral_abs_response_density (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ v t, 0 ≤ f v t)
    (hden : ∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) :
    Integrable (fun v ↦ ∫ t, |MSPrimitive.response k θ0 v t * f v t|) Q := by
  have hp : Measurable (fun p : E × ℝ ↦ MSPrimitive.response k θ0 p.1 p.2 * f p.1 p.2) := by
    simpa only [Function.uncurry_def, Pi.mul_apply] using!
      (MSPrimitive.measurable_response k θ0).mul hfm
  have hm : Measurable (fun p : E × ℝ ↦ |MSPrimitive.response k θ0 p.1 p.2 * f p.1 p.2|) := by
    simpa only [Real.norm_eq_abs] using hp.norm
  have hI : Measurable (fun v ↦ ∫ t, |MSPrimitive.response k θ0 v t * f v t|) :=
    hm.stronglyMeasurable.integral_prod_right.measurable
  refine (integrable_const (1 : ℝ)).mono' hI.aestronglyMeasurable ?_
  filter_upwards [ae_integrable_response_density Q eta k θ0 hfm hf0 hden] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact hv.2

end ActualKernel

section PopulationGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem integrable_indexTail_of_L1 (Q : Measure E) {κ : E → ℝ → ℝ}
    (hκm : Measurable (Function.uncurry κ)) (hi : ∀ᵐ v ∂Q, Integrable (κ v))
    (habs : Integrable (fun v ↦ ∫ t, |κ v t|) Q) (θ : E) :
    Integrable (fun v ↦ indexTail κ v ⟪v, θ⟫) Q := by
  refine habs.mono' (measurable_indexTail_inner hκm θ).aestronglyMeasurable ?_
  filter_upwards [hi] with v hv
  rw [Real.norm_eq_abs]
  exact abs_integral_Ioi_le hv _

/-- The population tail gradient uses continuity and proper L1 only, not a
neighboring derivative of the signed density. The source second feature
moment supplies the first moment needed for domination. CJN (2020),
supplement MS and Corollary MS, pp. 14–16. -/
theorem hasFDerivAt_integral_indexTail_of_continuous (Q : Measure E) [IsProbabilityMeasure Q]
    {κ : E → ℝ → ℝ} (hκm : Measurable (Function.uncurry κ))
    (hi : ∀ᵐ v ∂Q, Integrable (κ v))
    (habs : Integrable (fun v ↦ ∫ t, |κ v t|) Q)
    (hc : ∀ᵐ v ∂Q, Continuous (κ v)) {B : ℝ}
    (hb : ∀ᵐ v ∂Q, ∀ t, |κ v t| ≤ B)
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q) (θ : E) :
    HasFDerivAt (fun b ↦ ∫ v, indexTail κ v ⟪v, b⟫ ∂Q) (indexGrad Q κ θ) θ := by
  have hQ1 := integrable_norm_of_integrable_norm_sq hQ2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (bound := fun v ↦ B * ‖v‖)
    (F' := fun b v ↦ κ v (-⟪v, b⟫) • innerSL ℝ v) (by simp)
    (Eventually.of_forall fun b ↦
      (measurable_indexTail_inner hκm b).aestronglyMeasurable)
    (integrable_indexTail_of_L1 Q hκm hi habs θ)
    ((measurable_inner_neg_comp hκm θ).aestronglyMeasurable.smul
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous.aestronglyMeasurable)
    ?_ (hQ1.const_mul B) ?_
  · filter_upwards [hb] with v hv b _
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hv _) (norm_nonneg _)
  · filter_upwards [hi, hc] with v hv hvcont b _
    have h1 := hasDerivAt_integral_Ioi_neg hv (hvcont.continuousAt (x := -⟪v, b⟫))
    have h2 := h1.comp_hasFDerivAt b (innerSL ℝ v).hasFDerivAt
    simpa only [Function.comp_def, indexTail] using h2

/-- The signed-density gradient has an exact derivative at the median
boundary from a CENTERED domination bound. No product derivative at neighboring
indices is supplied. The resulting bilinear integral is proper under M2.
CJN (2020), supplement Corollary MS, p. 15. -/
theorem hasFDerivAt_indexGrad_of_boundary (Q : Measure E) [IsProbabilityMeasure Q]
    {κ : E → ℝ → ℝ} {ψ : E → ℝ} {θ0 : E} {A : ℝ}
    (hκm : Measurable (Function.uncurry κ)) (hψm : Measurable ψ)
    (hz : ∀ᵐ v ∂Q, κ v (-⟪v, θ0⟫) = 0)
    (hd : ∀ᵐ v ∂Q, HasDerivAt (κ v) (ψ v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂Q, ∀ t, |κ v t - κ v (-⟪v, θ0⟫)| ≤ A * |t + ⟪v, θ0⟫|)
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q) :
    Integrable (fun v ↦ (-ψ v) • innerRankOne v) Q ∧
      HasFDerivAt (indexGrad Q κ)
        (indexHess Q (fun v (_ : ℝ) ↦ ψ v) θ0) θ0 := by
  have hm : ∀ b : E, AEStronglyMeasurable
      (fun v ↦ κ v (-⟪v, b⟫) • innerSL ℝ v) Q := fun b ↦
    (measurable_inner_neg_comp hκm b).aestronglyMeasurable.smul
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous.aestronglyMeasurable
  have hzero : (fun v ↦ κ v (-⟪v, θ0⟫) • innerSL ℝ v) =ᵐ[Q]
      (fun _ ↦ (0 : E →L[ℝ] ℝ)) := hz.mono fun v hv ↦ by
    change κ v (-⟪v, θ0⟫) • innerSL ℝ v = 0
    rw [hv, zero_smul]
  have hF0 : Integrable (fun v ↦ κ v (-⟪v, θ0⟫) • innerSL ℝ v) Q :=
    (integrable_const (0 : E →L[ℝ] ℝ)).congr hzero.symm
  change Integrable (fun v ↦ (-ψ v) • innerRankOne v) Q ∧
    HasFDerivAt (fun b ↦ ∫ v, κ v (-⟪v, b⟫) • innerSL ℝ v ∂Q)
      (∫ v, (-ψ v) • innerRankOne v ∂Q) θ0
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' (s := univ)
    (F := fun b v ↦ κ v (-⟪v, b⟫) • innerSL ℝ v)
    (F' := fun v ↦ (-ψ v) • innerRankOne v)
    (bound := fun v ↦ A * ‖v‖ ^ 2) (by simp) (fun b _ ↦ hm b) hF0
    (hψm.neg.aestronglyMeasurable.smul continuous_innerRankOne.aestronglyMeasurable)
    ?_ (hQ2.const_mul A) ?_
  · filter_upwards [hinc] with v hv b _
    rw [← sub_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    have ha := hv (-⟪v, b⟫)
    have hab : |-⟪v, b⟫ + ⟪v, θ0⟫| ≤ ‖v‖ * ‖b - θ0‖ := by
      rw [show -⟪v, b⟫ + ⟪v, θ0⟫ = -⟪v, b - θ0⟫ by rw [inner_sub_right]; ring,
        abs_neg]
      exact abs_real_inner_le_norm v _
    have hA : 0 ≤ A := by
      have ht := hv (-⟪v, θ0⟫ + 1)
      rw [show (-⟪v, θ0⟫ + 1) + ⟪v, θ0⟫ = 1 by ring, abs_one, mul_one] at ht
      exact (abs_nonneg _).trans ht
    calc
      |κ v (-⟪v, b⟫) - κ v (-⟪v, θ0⟫)| * ‖v‖ ≤
          (A * (‖v‖ * ‖b - θ0‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hab hA))
        (norm_nonneg _)
      _ = (A * ‖v‖ ^ 2) * ‖b - θ0‖ := by ring
  · filter_upwards [hd] with v hv
    have hneg : HasFDerivAt (fun b : E ↦ -⟪v, b⟫) (-innerSL ℝ v) θ0 :=
      (innerSL ℝ v).hasFDerivAt.neg
    have hD := (hv.comp_hasFDerivAt θ0 hneg).smul_const (innerSL ℝ v)
    refine hD.congr_fderiv ?_
    ext u w
    simp [innerRankOne_apply, ContinuousLinearMap.smulRight_apply]
    ring

end PopulationGradient

section SourceData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

open MSPrimitive

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem hasDerivAt_errorCDF_left (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) (u t : ℝ) :
    HasDerivAt (fun x ↦ errorCDF k v (x, t))
      (fderiv ℝ (errorCDF k v) (u, t) (1, 0)) u := by
  have hD := ((hF.differentiable (by norm_num)) (u, t)).hasFDerivAt
  exact hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem abs_errorCDF_u_sub_le (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) {Cu : ℝ}
    (hDu : ∀ p : ℝ × ℝ, |fderiv ℝ (errorCDF k v) p (1, 0)| ≤ Cu) (u t : ℝ) :
    |errorCDF k v (u, t) - errorCDF k v (0, t)| ≤ Cu * |u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun x ↦ errorCDF k v (x, t))
    (f' := fun x ↦ fderiv ℝ (errorCDF k v) (x, t) (1, 0))
    (fun x _ ↦ (hasDerivAt_errorCDF_left k v hF x t).hasDerivWithinAt)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hDu (x, t))
    convex_univ (mem_univ 0) (mem_univ u)
  simpa only [Real.norm_eq_abs, sub_zero] using h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem abs_response_sub_boundary_le (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) {Cu Ct : ℝ} (hCt : 0 ≤ Ct)
    (hDu : ∀ p : ℝ × ℝ, |fderiv ℝ (errorCDF k v) p (1, 0)| ≤ Cu)
    (hmed : ∀ t : ℝ, kernelCDF k (v, t) 0 = 1 / 2) (t : ℝ) :
    |response k θ0 v t - response k θ0 v (-⟪v, θ0⟫)| ≤
      2 * (Cu + Ct) * |t + ⟪v, θ0⟫| := by
  let u := -(t + ⟪v, θ0⟫)
  have hzero : response k θ0 v (-⟪v, θ0⟫) = 0 := by
    rw [response, neg_add_cancel, neg_zero, hmed]
    norm_num
  have he : response k θ0 v t =
      -2 * (errorCDF k v (u, t) - errorCDF k v (0, t)) := by
    change 1 - 2 * kernelCDF k (v, t) u =
      -2 * (kernelCDF k (v, t) u - kernelCDF k (v, t) 0)
    rw [hmed t]
    ring
  calc
    _ = 2 * |errorCDF k v (u, t) - errorCDF k v (0, t)| := by
      rw [he, hzero, sub_zero, abs_mul]
      norm_num
    _ ≤ 2 * (Cu * |u|) :=
      mul_le_mul_of_nonneg_left (abs_errorCDF_u_sub_le k v hF hDu u t) (by norm_num)
    _ ≤ _ := by
      dsimp only [u]
      rw [abs_neg]
      nlinarith [mul_nonneg hCt (abs_nonneg (t + ⟪v, θ0⟫))]


/-- The M2 population block is DERIVED from ACTUAL selected kernels. The
source median is only regressor-AE; properness, measurable versions, signed
law, global gradient and its exact boundary derivative are conclusions.
No neighboring product derivative, density derivative, M6 or desired
population differentiability premise is substituted. CJN (2020), Section
4.1, pp. 2211–2212 and supplement MS/Corollary MS, pp. 14–16. -/
theorem exists_population_data_of_kernels (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hError : ∀ᵐ v ∂Q, ContDiff ℝ 1 (errorCDF k v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (errorCDF k v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (errorCDF k v) p (0, 1)| ≤ Ct)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q) :
    ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
      let P := observedLaw Q eta k θ0
      let κ := fun v t ↦ response k θ0 v t * f v t
      let ψ := fun v ↦ d v * f v (-⟪v, θ0⟫)
      Measurable (Function.uncurry (response k θ0)) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (errorCDF k v) (0, -⟪v, θ0⟫) (1, 0)) ∧
      (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B) ∧ HasMsCondDensity P f ∧
      HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) κ ∧
      Measurable (Function.uncurry κ) ∧ (∀ᵐ v ∂Q, Integrable (κ v)) ∧
      Integrable (fun v ↦ ∫ t, |κ v t|) Q ∧ (∀ᵐ v ∂Q, Continuous (κ v)) ∧
      (∀ᵐ v ∂Q, response k θ0 v (-⟪v, θ0⟫) = 0) ∧
      (∀ᵐ v ∂Q, HasDerivAt (response k θ0 v) (d v) (-⟪v, θ0⟫)) ∧
      (∀ᵐ v ∂Q, Continuous (f v)) ∧
      (∀ᵐ v ∂Q, ∀ t, |response k θ0 v t - response k θ0 v (-⟪v, θ0⟫)| ≤
        2 * (Cu + Ct) * |t + ⟪v, θ0⟫|) ∧ (∀ᵐ v ∂Q, 0 ≤ d v) ∧
      (∀ θ, HasFDerivAt (fun b ↦ ∫ z, msCritVec b z ∂P) (indexGrad Q κ θ) θ) ∧
      indexGrad Q κ θ0 = 0 ∧ Integrable (fun v ↦ (-ψ v) • innerRankOne v) Q ∧
      HasFDerivAt (indexGrad Q κ) (indexHess Q (fun v (_ : ℝ) ↦ ψ v) θ0) θ0 := by
  obtain ⟨A, f, hA, hAQ, hfm, heq, _, hfb, hden, hfpos, _⟩ :=
    exists_measurable_indexDensity Q eta hB hIndex
  obtain ⟨d, hdm, hdeq⟩ :=
    exists_measurable_responseSlope Q k θ0 (hError.mono fun v hv ↦ hv.1)
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  have hcanon : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t :=
    hAae.mono fun v hv ↦ heq v hv
  have hfB : ∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B := by
    intro v t
    exact ⟨(hfb v t).1, by rw [abs_of_nonneg (hfb v t).1]; exact (hfb v t).2⟩
  have hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (k (v, t))) := by
    filter_upwards [hError] with v hv t
    change Continuous (fun u : ℝ ↦ errorCDF k v (u, t))
    exact hv.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ kernelCDF k (v, t) 0) := by
    filter_upwards [hError] with v hv
    change Continuous (fun t : ℝ ↦ errorCDF k v (0, t))
    exact hv.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hline := ae_forall_kernelCDF_median_line Q eta k hfm hden hfpos hcu hct hmed
  have hm0 : ∀ᵐ v ∂Q, response k θ0 v (-⟪v, θ0⟫) = 0 := by
    filter_upwards [hline] with v hv
    rw [response, neg_add_cancel, neg_zero, hv]
    norm_num
  have hderiv : ∀ᵐ v ∂Q, HasDerivAt (response k θ0 v) (d v) (-⟪v, θ0⟫) := by
    filter_upwards [hError, hline, hdeq] with v hv hm hd
    have hD := ((hv.1.differentiable (by norm_num)) (0, -⟪v, θ0⟫)).hasFDerivAt
    have h := hasDerivAt_response_of_joint_cdf_median hD (show ∀ t, errorCDF k v (0, t) =
      1 / 2 from hm)
    rw [hd]
    have he : response k θ0 v =
        fun t : ℝ ↦ 1 - 2 * kernelCDF k (v, t) (-(t + ⟪v, θ0⟫)) := by funext t; rfl
    rw [he]
    simpa only [errorCDF, sub_neg_eq_add] using h
  have hfcont : ∀ᵐ v ∂Q, Continuous (f v) := by
    filter_upwards [hIndex, hcanon] with v hv hc
    rw [show f v = deriv (cdf (eta v)) from funext hc]
    exact hv.1.continuous_deriv_one
  have hmcont : ∀ᵐ v ∂Q, Continuous (response k θ0 v) := by
    filter_upwards [hError] with v hv
    change Continuous (fun t : ℝ ↦ 1 - 2 * errorCDF k v (-(t + ⟪v, θ0⟫), t))
    exact continuous_const.sub (continuous_const.mul (hv.1.continuous.comp
      ((continuous_id.add_const _).neg.prodMk continuous_id)))
  have hinc : ∀ᵐ v ∂Q, ∀ t,
      |response k θ0 v t - response k θ0 v (-⟪v, θ0⟫)| ≤
        2 * (Cu + Ct) * |t + ⟪v, θ0⟫| := by
    filter_upwards [hError, hline] with v hv hm t
    exact abs_response_sub_boundary_le k θ0 v hv.1 hCt (fun p ↦ (hv.2 p).1) hm t
  have hd0 : ∀ᵐ v ∂Q, 0 ≤ d v := by
    filter_upwards [hError, hdeq] with v hv hd
    rw [hd]
    have hD := hasDerivAt_errorCDF_left k v hv.1 0 (-⟪v, θ0⟫)
    have hmono : Monotone (fun u : ℝ ↦ errorCDF k v (u, -⟪v, θ0⟫)) :=
      monotone_cdf (k (v, -⟪v, θ0⟫))
    exact mul_nonneg (by norm_num) (hD.nonneg_of_monotone hmono)
  let κ : E → ℝ → ℝ := fun v t ↦ response k θ0 v t * f v t
  let ψ : E → ℝ := fun v ↦ d v * f v (-⟪v, θ0⟫)
  have hκm : Measurable (Function.uncurry κ) := by
    simpa only [κ, Function.uncurry_def, Pi.mul_apply] using!
      (measurable_response k θ0).mul hfm
  have hκi := ae_integrable_response_density Q eta k θ0 hfm (fun v t ↦ (hfB v t).1) hden
  have habs := integrable_integral_abs_response_density Q eta k θ0 hfm
    (fun v t ↦ (hfB v t).1) hden
  have hκcont : ∀ᵐ v ∂Q, Continuous (κ v) := by
    filter_upwards [hmcont, hfcont] with v hm hf
    exact hm.mul hf
  have hκb : ∀ᵐ v ∂Q, ∀ t, |κ v t| ≤ B := ae_of_all Q fun v t ↦ by
    change |response k θ0 v t * f v t| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (abs_response_le_one k θ0 v t) (hfB v t).2
      (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hψm : Measurable ψ :=
    hdm.mul (hfm.comp (measurable_id.prodMk
      ((continuous_id.inner continuous_const).measurable.neg)))
  have hκz : ∀ᵐ v ∂Q, κ v (-⟪v, θ0⟫) = 0 := hm0.mono fun v hv ↦ by
    change response k θ0 v (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫) = 0
    rw [hv, zero_mul]
  have hκd : ∀ᵐ v ∂Q, HasDerivAt (κ v) (ψ v) (-⟪v, θ0⟫) := by
    filter_upwards [hderiv, hm0, hfcont] with v hd hz hf
    exact hasDerivAt_mul_of_zero_of_continuousAt hd hz hf.continuousAt
  have hκinc : ∀ᵐ v ∂Q, ∀ t, |κ v t - κ v (-⟪v, θ0⟫)| ≤
      (2 * (Cu + Ct) * B) * |t + ⟪v, θ0⟫| := by
    filter_upwards [hinc, hm0] with v hi hz t
    change |response k θ0 v t * f v t - response k θ0 v (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫)| ≤ _
    have hb := hi t
    rw [hz, sub_zero] at hb
    rw [hz, zero_mul, sub_zero, abs_mul]
    exact (mul_le_mul hb (hfB v t).2 (abs_nonneg _)
      (mul_nonneg (by positivity) (abs_nonneg _))).trans_eq (by ring)
  have hsigned := hasSignedIndexDensity_of_errorKernel Q eta k θ0 hfm
    (ae_of_all _ fun v t ↦ (hfB v t).1) hden hcu
  have hMfun : (fun b ↦ ∫ z, msCritVec b z ∂observedLaw Q eta k θ0) =
      fun b ↦ ∫ v, indexTail κ v ⟪v, b⟫ ∂Q := by
    funext b
    rw [msCritVec_eq_indexCrit]
    have hh := integral_indexCrit_eq hsigned
      (measurable_snd.comp measurable_snd : Measurable (fun z : Bool × ℝ × E ↦ z.2.2)) hκm b
    simpa only [observedLaw_feature_map] using hh
  have hgrad : ∀ θ, HasFDerivAt (fun b ↦ ∫ z, msCritVec b z ∂observedLaw Q eta k θ0)
      (indexGrad Q κ θ) θ := by
    intro θ
    rw [hMfun]
    exact hasFDerivAt_integral_indexTail_of_continuous Q hκm
      (hκi.mono fun v hv ↦ hv.1) habs hκcont hκb hQ2 θ
  have hgrad0 : indexGrad Q κ θ0 = 0 := by
    apply integral_eq_zero_of_ae
    exact hκz.mono fun v hv ↦ by
      change κ v (-⟪v, θ0⟫) • innerSL ℝ v = 0
      rw [hv, zero_smul]
  have hSecond := hasFDerivAt_indexGrad_of_boundary Q hκm hψm hκz hκd hκinc hQ2
  refine ⟨f, d, measurable_response k θ0, hfm, hdm, hden, hcanon, hdeq, hfB,
    hasMsCondDensity_observedLaw Q eta k θ0 hfm hden, hsigned, hκm,
    hκi.mono (fun v hv ↦ hv.1), habs, hκcont, hm0, hderiv, hfcont, hinc, hd0,
    hgrad, hgrad0, hSecond.1, hSecond.2⟩

end SourceData

section Peano

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A gradient on a neighborhood and its derivative ONLY at the center
give the second-order Peano remainder. This calculus adapter is applied
below to DERIVED actual population derivatives; nearby population C2 is
not assumed or concluded. CJN (2020), supplement CRA0(ii)/MS(iv), p. 14. -/
theorem isLittleO_quadratic_remainder_of_boundary_derivative
    {M : E → ℝ} {DM : E → E →L[ℝ] ℝ} {A : E →L[ℝ] E →L[ℝ] ℝ} {θ0 : E}
    (hM : ∀ θ, HasFDerivAt M (DM θ) θ) (h0 : DM θ0 = 0)
    (hD : HasFDerivAt DM A θ0) :
    (fun θ ↦ M θ - M θ0 - 1 / 2 * A (θ - θ0) (θ - θ0)) =o[𝓝 θ0]
      (fun θ ↦ ‖θ - θ0‖ ^ 2) := by
  have hsym := second_derivative_symmetric_of_eventually (Eventually.of_forall hM) hD
  let g : E → ℝ := fun θ ↦ M θ - M θ0 - 1 / 2 * A (θ - θ0) (θ - θ0)
  let Dg : E → E →L[ℝ] ℝ := fun θ ↦ DM θ - A (θ - θ0)
  have hg : ∀ θ, HasFDerivAt g (Dg θ) θ := by
    intro θ
    have hsub : HasFDerivAt (fun y : E ↦ y - θ0) (ContinuousLinearMap.id ℝ E) θ :=
      (hasFDerivAt_id θ).sub_const θ0
    have hquad := A.hasFDerivAt_of_bilinear hsub hsub
    have h := ((hM θ).sub_const (M θ0)).sub (hquad.const_mul (1 / 2))
    refine h.congr_fderiv ?_
    ext u
    simp [Dg]
    rw [hsym u θ, hsym u θ0]
    ring
  have hsmall : Dg =o[𝓝 θ0] (fun θ ↦ ‖θ - θ0‖) := by
    simpa only [Dg, h0, sub_zero] using hD.isLittleO.norm_right
  have hrem := (convex_univ : Convex ℝ (univ : Set E)).isLittleO_pow_succ
    (x₀ := θ0) (n := 1) (mem_univ θ0)
    (fun θ _ ↦ (hg θ).hasFDerivWithinAt)
    (by simpa only [nhdsWithin_univ, pow_one] using hsmall)
  simpa only [g, sub_self, map_zero, mul_zero, sub_zero, nhdsWithin_univ,
    Nat.reduceAdd] using hrem

end Peano

section Identification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive integrated boundary curvature gives strict population loss
without requiring a positive slope on EVERY feature. Strict crossing is used
only on the positive-weight subset for the particular parameter displacement.
CJN (2020), supplement MS(iv) and proof of Corollary MS, pp. 14–16. -/
theorem integral_indexTail_lt_of_boundary_curvature (Q : Measure E) [IsProbabilityMeasure Q]
    {κ : E → ℝ → ℝ} {ψ : E → ℝ} {θ0 θ : E}
    (hκm : Measurable (Function.uncurry κ))
    (hi : ∀ᵐ v ∂Q, Integrable (κ v))
    (habs : Integrable (fun v ↦ ∫ t, |κ v t|) Q)
    (hsign : ∀ᵐ v ∂Q, (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧
      (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t))
    (hd : ∀ᵐ v ∂Q, HasDerivAt (κ v) (ψ v) (-⟪v, θ0⟫))
    (hψ : ∀ᵐ v ∂Q, 0 ≤ ψ v)
    (hpos : 0 < ∫ v, ψ v * ⟪v, θ - θ0⟫ ^ 2 ∂Q) :
    (∫ v, indexTail κ v ⟪v, θ⟫ ∂Q) < ∫ v, indexTail κ v ⟪v, θ0⟫ ∂Q := by
  have hit : ∀ b, Integrable (fun v ↦ indexTail κ v ⟪v, b⟫) Q :=
    fun b ↦ integrable_indexTail_of_L1 Q hκm hi habs b
  let D : E → ℝ := fun v ↦ indexTail κ v ⟪v, θ0⟫ - indexTail κ v ⟪v, θ⟫
  have hDeq : ∀ᵐ v ∂Q, D v = -∫ t in (-⟪v, θ⟫)..(-⟪v, θ0⟫), κ v t := by
    filter_upwards [hi] with v hv
    dsimp only [D, indexTail]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hv.integrableOn hv.integrableOn]
    ring
  have hD0 : 0 ≤ᵐ[Q] D := by
    filter_upwards [hDeq, hsign] with v hv hs
    rw [Pi.zero_apply, hv, neg_nonneg]
    exact intervalIntegral_le_zero_of_sign hs.1 hs.2 _
  rw [← sub_pos, ← integral_sub (hit θ0) (hit θ),
    integral_pos_iff_support_of_nonneg_ae hD0 ((hit θ0).sub (hit θ)), pos_iff_ne_zero]
  intro hnull
  have hDAE : ∀ᵐ v ∂Q, D v = 0 := by
    rw [ae_iff]
    exact hnull
  have hw : (fun v ↦ ψ v * ⟪v, θ - θ0⟫ ^ 2) =ᵐ[Q] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hDeq, hDAE, hi, hsign, hd, hψ] with v hv hz hvi hs hdv hψv
    by_cases hψ0 : ψ v = 0
    · rw [hψ0, zero_mul]
    by_cases ha : ⟪v, θ - θ0⟫ = 0
    · simp [ha]
    have hψpos : 0 < ψ v := lt_of_le_of_ne hψv (Ne.symm hψ0)
    obtain ⟨ρ, hρ, hn, hp⟩ := exists_strict_sign_of_hasDerivAt hdv hψpos hs.1 hs.2
    have hne : -⟪v, θ⟫ ≠ -⟪v, θ0⟫ := by
      intro he
      apply ha
      rw [inner_sub_right]
      linarith
    have hlt := intervalIntegral_lt_zero_of_sign hvi hρ hs.1 hs.2 hn hp hne
    rw [hv] at hz
    exfalso
    linarith
  have hzero : (∫ v, ψ v * ⟪v, θ - θ0⟫ ^ 2 ∂Q) = 0 := integral_eq_zero_of_ae hw
  linarith

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Compactness and unique population maximization give a uniform gap
outside EVERY POSITIVE radius. Empty complements, including a zero-dimensional
parameter space, are covered explicitly. Convexity is unnecessary.
CJN (2020), proof of Corollary MS, supplement p. 16. -/
theorem exists_population_gap_of_compact {M : E → ℝ} {Θ : Set E} {θ0 : E}
    (hΘ : IsCompact Θ) (hM : Continuous M)
    (hu : ∀ θ ∈ Θ, θ ≠ θ0 → M θ < M θ0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → M θ ≤ M θ0 - gap := by
  let S := Θ \ ball θ0 δ
  have hS : IsCompact S := hΘ.diff isOpen_ball
  by_cases hn : S.Nonempty
  · obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hn hM.continuousOn
    have hbΘ : b ∈ Θ := hb.1
    have hbne : b ≠ θ0 := by
      intro he
      exact hb.2 (by rw [he]; exact mem_ball_self hδ)
    have hl := hu b hbΘ hbne
    refine ⟨M θ0 - M b, sub_pos.mpr hl, ?_⟩
    intro θ hθ hd
    have hθS : θ ∈ S := ⟨hθ, fun ht ↦ (not_lt_of_ge hd) (mem_ball_iff_norm.mp ht)⟩
    have hle : M θ ≤ M b := by simpa only [Set.mem_ofPred_eq] using! hmax hθS
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro θ hθ hd
    exfalso
    exact hn ⟨θ, hθ, fun ht ↦ (not_lt_of_ge hd) (mem_ball_iff_norm.mp ht)⟩

end Identification

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The boundary sign convention H=-indexHess, with coefficient constant in
the auxiliary index. The Bochner integral is totalized until properness is
proved; positivity is a SEPARATE source hypothesis. CJN (2020),
supplement MS(iv)/Corollary MS, pp. 14–15. -/
noncomputable def populationCurvature (Q : Measure E) (f : E → ℝ → ℝ)
    (d : E → ℝ) (θ0 : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -indexHess Q (fun v (_ : ℝ) ↦ d v * f v (-⟪v, θ0⟫)) θ0

/-- Source H uses the source-given smooth CDF and the ACTUAL selected index
CDF derivative. This is the explicit source operator, not a supplied Hessian
of the population objective. For a merely AE-aligned error kernel the source
F, rather than a dirty boundary representative, is used. CJN supplement p. 14. -/
noncomputable def boundaryCurvature (Q : Measure E) (eta : Kernel E ℝ)
    (F : E → ℝ × ℝ → ℝ) (θ0 : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -indexHess Q (fun v (_ : ℝ) ↦
    2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) * deriv (cdf (eta v)) (-⟪v, θ0⟫)) θ0

/-- Proper entry evaluation of the SAME canonical boundary operator.
CJN (2020), Corollary MS, supplement p. 15. -/
theorem populationCurvature_apply (Q : Measure E) {f : E → ℝ → ℝ} {d : E → ℝ}
    {θ0 : E} (hi : Integrable
      (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q) (u w : E) :
    populationCurvature Q f d θ0 u w =
      ∫ v, (d v * f v (-⟪v, θ0⟫)) * ⟪v, u⟫ * ⟪v, w⟫ ∂Q := by
  have hiu : Integrable
      (fun v ↦ ((-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) u) Q :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).integrable_comp hi
  change -(∫ v, (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v ∂Q) u w = _
  rw [ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hiu,
    ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ by
    simp only [smul_apply, smul_eq_mul, innerRankOne_apply]
    ring

/-- Canonical measurable versions and the source-given CDF determine the
SAME boundary operator through one full-feature ALL(u,t) identity. No
pointwise boundary evaluation of a merely product-AE version is used.
CJN (2020), supplement MS/Corollary MS, pp. 14–15. -/
theorem populationCurvature_eq_boundaryCurvature (Q : Measure E) (eta : Kernel E ℝ)
    (k : Kernel (E × ℝ) ℝ) (F : E → ℝ × ℝ → ℝ) {f : E → ℝ → ℝ} {d : E → ℝ}
    (θ0 : E)
    (hfc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t)
    (hdc : ∀ᵐ v ∂Q, d v =
      2 * fderiv ℝ (MSPrimitive.errorCDF k v) (0, -⟪v, θ0⟫) (1, 0))
    (hF : ∀ᵐ v ∂Q, ∀ u t, cdf (k (v, t)) u = F v (u, t)) :
    populationCurvature Q f d θ0 = boundaryCurvature Q eta F θ0 := by
  unfold populationCurvature boundaryCurvature indexHess
  congr 1
  apply integral_congr_ae
  filter_upwards [hfc, hdc, hF] with v hf hd hFv
  have he : MSPrimitive.errorCDF k v = F v := funext fun p ↦ hFv p.1 p.2
  rw [hd, he, hf]

end Curvature

section Signs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

private theorem ae_response_density_sign (Q : Measure E) (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {f : E → ℝ → ℝ} (hf0 : ∀ v t, 0 ≤ f v t)
    (hline : ∀ᵐ v ∂Q, ∀ t, MSPrimitive.kernelCDF k (v, t) 0 = 1 / 2) :
    ∀ᵐ v ∂Q,
      (∀ t, t < -⟪v, θ0⟫ → MSPrimitive.response k θ0 v t * f v t ≤ 0) ∧
      (∀ t, -⟪v, θ0⟫ < t → 0 ≤ MSPrimitive.response k θ0 v t * f v t) := by
  filter_upwards [hline] with v hv
  constructor
  · intro t ht
    have hmono := monotone_cdf (k (v, t)) (by linarith : 0 ≤ -(t + ⟪v, θ0⟫))
    change MSPrimitive.kernelCDF k (v, t) 0 ≤
      MSPrimitive.kernelCDF k (v, t) (-(t + ⟪v, θ0⟫)) at hmono
    rw [hv t] at hmono
    apply mul_nonpos_of_nonpos_of_nonneg _ (hf0 v t)
    change 1 - 2 * MSPrimitive.kernelCDF k (v, t) (-(t + ⟪v, θ0⟫)) ≤ 0
    linarith
  · intro t ht
    have hmono := monotone_cdf (k (v, t)) (by linarith : -(t + ⟪v, θ0⟫) ≤ 0)
    change MSPrimitive.kernelCDF k (v, t) (-(t + ⟪v, θ0⟫)) ≤
      MSPrimitive.kernelCDF k (v, t) 0 at hmono
    rw [hv t] at hmono
    apply mul_nonneg _ (hf0 v t)
    change 0 ≤ 1 - 2 * MSPrimitive.kernelCDF k (v, t) (-(t + ⟪v, θ0⟫))
    linarith

end Signs

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

open MSPrimitive

/-- Actual-law population geometry from a source-given smooth CDF and
source M2. The positive-definite input is ONLY the EXPLICIT source boundary
operator, not a desired Hessian or identification conclusion. Kernel version
reconstruction, signed law, proper H, derivatives, Peano remainder and strict
identification are DERIVED for the SAME original observed score law.
Nearby population C2 is a separate MS(iv) source assumption, not concluded.
CJN (2020), main pp. 2211–2212 and supplement MS/Corollary MS, pp. 14–16. -/
theorem exists_population_geometry_of_givenCDF (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ h : E, h ≠ 0 → 0 < boundaryCurvature Q eta F θ0 h h) :
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        let P := observedLaw Q eta k θ0
        let κ := fun v t ↦ response kh θ0 v t * f v t
        Measurable (Function.uncurry (response kh θ0)) ∧
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        populationCurvature Q f d θ0 = boundaryCurvature Q eta F θ0 ∧
        Integrable (fun v ↦
          (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
            deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        HasMsCondDensity P f ∧
        HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) κ ∧
        (∀ θ, HasFDerivAt (fun b ↦ ∫ z, msCritVec b z ∂P) (indexGrad Q κ θ) θ) ∧
        indexGrad Q κ θ0 = 0 ∧
        HasFDerivAt (indexGrad Q κ) (-boundaryCurvature Q eta F θ0) θ0 ∧
        ((fun θ ↦ (∫ z, msCritVec θ z ∂P) - (∫ z, msCritVec θ0 z ∂P) +
          boundaryCurvature Q eta F θ0 (θ - θ0) (θ - θ0) / 2) =o[𝓝 θ0]
            (fun θ ↦ ‖θ - θ0‖ ^ 2)) ∧
        (∀ θ, θ ≠ θ0 → (∫ z, msCritVec θ z ∂P) < ∫ z, msCritVec θ0 z ∂P) ∧
        ∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → (∫ z, msCritVec θ z ∂P) ≤
            (∫ z, msCritVec θ0 z ∂P) - gap := by
  obtain ⟨kh, hkh, heq, hAll, hError, hLat⟩ :=
    CDFVersions.exists_regular_errorKernel Q eta k F hCt
      (hIndex.mono fun v hv ↦ ⟨hv.1, hv.2.1, fun t ↦ (hv.2.2 t).1⟩) hReg hAgree
  let : IsMarkovKernel kh := hkh
  have hLaw : observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 :=
    congrArg (fun μ : Measure ((E × ℝ) × ℝ) ↦ μ.map (observed θ0)) hLat
  have hmedh : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ kh p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ kh p (Ici 0) := by
    filter_upwards [heq, hmed] with p hp hm
    simpa only [hp] using hm
  obtain ⟨f, d, hmm, hfm, hdm, hden, hcanon, hdeq, hfB, hMs, hSigned, hκm, hκi,
      hAbs, hκcont, hm0, hderiv, hfcont, hinc, hd0, hgrad, hgrad0, hINeg, hSecond⟩ :=
    exists_population_data_of_kernels Q eta kh θ0 hB hCu hCt hIndex hError hmedh hQ2
  let κ : E → ℝ → ℝ := fun v t ↦ response kh θ0 v t * f v t
  let ψ : E → ℝ := fun v ↦ d v * f v (-⟪v, θ0⟫)
  have hdF : ∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) := by
    filter_upwards [hdeq, hAll] with v hd hv
    have he : errorCDF kh v = F v := funext fun p ↦ hv p.1 p.2
    simpa only [he] using hd
  have hCurve := populationCurvature_eq_boundaryCurvature Q eta kh F θ0 hcanon hdeq hAll
  have hIAE : (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) =ᵐ[Q]
      (fun v ↦ (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
        deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) := by
    filter_upwards [hcanon, hdF] with v hf hd
    rw [hd, hf]
  have hIRaw := hINeg.congr hIAE
  have hop : indexHess Q (fun v (_ : ℝ) ↦ ψ v) θ0 = -boundaryCurvature Q eta F θ0 := by
    simpa only [populationCurvature, neg_neg] using congrArg Neg.neg hCurve
  have hSecondSource : HasFDerivAt (indexGrad Q κ) (-boundaryCurvature Q eta F θ0) θ0 :=
    hSecond.congr_fderiv hop
  rw [hLaw] at hMs hSigned hgrad
  have hPeano := isLittleO_quadratic_remainder_of_boundary_derivative hgrad hgrad0 hSecondSource
  have hPeano' : (fun θ ↦ (∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) -
      (∫ z, msCritVec θ0 z ∂observedLaw Q eta k θ0) +
        boundaryCurvature Q eta F θ0 (θ - θ0) (θ - θ0) / 2) =o[𝓝 θ0]
      (fun θ ↦ ‖θ - θ0‖ ^ 2) := by
    simpa only [neg_apply, mul_neg, sub_neg_eq_add, one_div, div_eq_mul_inv, one_mul,
      mul_comm] using hPeano
  have hfpos : ∀ᵐ v ∂Q, ∀ t, 0 < f v t := by
    filter_upwards [hIndex, hcanon] with v hv hf t
    rw [hf t]
    exact (hv.2.2 t).1
  have hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (kh (v, t))) := by
    filter_upwards [hError] with v hv t
    change Continuous (fun u : ℝ ↦ errorCDF kh v (u, t))
    exact hv.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ kernelCDF kh (v, t) 0) := by
    filter_upwards [hError] with v hv
    change Continuous (fun t : ℝ ↦ errorCDF kh v (0, t))
    exact hv.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hline := ae_forall_kernelCDF_median_line Q eta kh hfm hden hfpos hcu hct hmedh
  have hsign := ae_response_density_sign Q kh θ0 (fun v t ↦ (hfB v t).1) hline
  have hκd : ∀ᵐ v ∂Q, HasDerivAt (κ v) (ψ v) (-⟪v, θ0⟫) := by
    filter_upwards [hderiv, hm0, hfcont] with v hd hz hf
    exact hasDerivAt_mul_of_zero_of_continuousAt hd hz hf.continuousAt
  have hψ0 : ∀ᵐ v ∂Q, 0 ≤ ψ v := by
    filter_upwards [hd0] with v hv
    exact mul_nonneg hv (hfB v (-⟪v, θ0⟫)).1
  have hMrep : ∀ θ, (∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) =
      ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q := by
    intro θ
    rw [msCritVec_eq_indexCrit]
    have hh := integral_indexCrit_eq hSigned
      (measurable_snd.comp measurable_snd : Measurable (fun z : Bool × ℝ × E ↦ z.2.2)) hκm θ
    simpa only [observedLaw_feature_map] using hh
  have huniq : ∀ θ, θ ≠ θ0 → (∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) <
      ∫ z, msCritVec θ0 z ∂observedLaw Q eta k θ0 := by
    intro θ hne
    have hcurve := hPD (θ - θ0) (sub_ne_zero.mpr hne)
    rw [← hCurve, populationCurvature_apply Q hINeg] at hcurve
    have hpos : 0 < ∫ v, ψ v * ⟪v, θ - θ0⟫ ^ 2 ∂Q := by
      simpa only [ψ, pow_two, mul_assoc] using hcurve
    have ht := integral_indexTail_lt_of_boundary_curvature Q hκm hκi hAbs hsign hκd hψ0 hpos
    rw [← hMrep θ, ← hMrep θ0] at ht
    exact ht
  have hMc : Continuous (fun θ ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hgrad θ).continuousAt
  refine ⟨kh, hkh, hLaw, f, d, hmm, hfm, hdm, hcanon, hdF, hCurve, hIRaw, hMs,
    hSigned, hgrad, hgrad0, hSecondSource, hPeano', huniq, ?_⟩
  intro Θ hΘ δ hδ
  exact exists_population_gap_of_compact hΘ hMc (fun θ _ hne ↦ huniq θ hne) hδ

end Geometry

end EmpiricalProcess.CubeRoot.MSPopulation
