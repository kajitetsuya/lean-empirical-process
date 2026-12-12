/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreNonnegativeCDF
import EmpiricalProcess.Literature.CubeRootPopulationC2Bootstrap
import EmpiricalProcess.Literature.CubeRootCauchyPopulationC2Bootstrap

/-!
# Same-law population geometry with a nonnegative canonical index density

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, main p. 2210, and
supplement Condition MS and Corollary MS, pp. 14-18. Actual Markov kernels,
positive-almost-everywhere RN representation, smooth source CDF bounds and
feature M2 derive the canonical response-density population geometry. The
positive-definite operator is the SAME canonical source boundary operator.
Actual local population C2 is the separate MS(iv) premise. RN representatives
are not evaluated on a boundary graph; the canonical version qualification
remains. The stochastic procedure conclusions require their own source and
procedure hypotheses.
-/

namespace EmpiricalProcess.CubeRoot.PopulationC2BootstrapNonnegativeCDF

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric
open MSPrimitive MSPopulation
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem response_abs_le_one (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 v : E) (t : ℝ) : |MSPrimitive.response k θ0 v t| ≤ 1 := by
  change |1 - 2 * cdf (k (v, t)) (-(t + ⟪v, θ0⟫))| ≤ 1
  rw [abs_le]
  constructor <;> linarith [cdf_nonneg (k (v, t)) (-(t + ⟪v, θ0⟫)),
    cdf_le_one (k (v, t)) (-(t + ⟪v, θ0⟫))]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] in
private theorem errorCDF_left_deriv (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) (u t : ℝ) :
    HasDerivAt (fun x ↦ errorCDF k v (x, t))
      (fderiv ℝ (errorCDF k v) (u, t) (1, 0)) u := by
  have hD := ((hF.differentiable (by norm_num)) (u, t)).hasFDerivAt
  exact hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] in
private theorem errorCDF_u_bound (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) {Cu : ℝ}
    (hDu : ∀ p : ℝ × ℝ, |fderiv ℝ (errorCDF k v) p (1, 0)| ≤ Cu) (u t : ℝ) :
    |errorCDF k v (u, t) - errorCDF k v (0, t)| ≤ Cu * |u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun x ↦ errorCDF k v (x, t))
    (f' := fun x ↦ fderiv ℝ (errorCDF k v) (x, t) (1, 0))
    (fun x _ ↦ (errorCDF_left_deriv k v hF x t).hasDerivWithinAt)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hDu (x, t))
    convex_univ (mem_univ 0) (mem_univ u)
  simpa only [Real.norm_eq_abs, sub_zero] using h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem response_boundary_bound (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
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
      mul_le_mul_of_nonneg_left (errorCDF_u_bound k v hF hDu u t) (by norm_num)
    _ ≤ _ := by
      dsimp only [u]
      rw [abs_neg]
      nlinarith [mul_nonneg hCt (abs_nonneg (t + ⟪v, θ0⟫))]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem response_density_weak_sign (Q : Measure E) (k : Kernel (E × ℝ) ℝ)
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

/-- Nonnegative canonical C1 index densities and actual-law domination
derive proper response-density data, signed law, global population gradient
and its derivative at the median boundary from feature M2. A derivative of
the index density is unnecessary because the response vanishes there.
This is a local same-law ingredient for Cattaneo, Jansson and Nagasawa (2020),
supplement MS/Corollary MS, pp. 14-16; no desired gradient is an input. -/
theorem exists_nonnegative_population_data (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B)
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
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
      (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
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
  obtain ⟨A, f, _hA, hAQ, hfm, heq, _, hfb, hproper⟩ :=
    NonnegativeCDF.exists_nonnegative_indexDensity_of_cdf Q eta hB hIndex
  have hden := hproper.mono fun v hv ↦ hv.2.1
  have hnorm : ∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
      (∫⁻ t, ENNReal.ofReal (f v t)) = 1 := hproper.mono fun v hv ↦ hv.2.2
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
  have hline : ∀ᵐ v ∂Q, ∀ t, kernelCDF k (v, t) 0 = 1 / 2 :=
    NonnegativeCDF.ae_median_line_of_domination Q eta k
    hDom hcu hct hmed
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
    exact response_boundary_bound k θ0 v hv.1 hCt (fun p ↦ (hv.2 p).1) hm t
  have hd0 : ∀ᵐ v ∂Q, 0 ≤ d v := by
    filter_upwards [hError, hdeq] with v hv hd
    rw [hd]
    have hD := errorCDF_left_deriv k v hv.1 0 (-⟪v, θ0⟫)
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
    exact (mul_le_mul (response_abs_le_one k θ0 v t) (hfB v t).2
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
  refine ⟨f, d, measurable_response k θ0, hfm, hdm, hden, hcanon, hnorm, hdeq, hfB,
    hasMsCondDensity_observedLaw Q eta k θ0 hfm hden, hsigned, hκm,
    hκi.mono (fun v hv ↦ hv.1), habs, hκcont, hm0, hderiv, hfcont, hinc, hd0,
    hgrad, hgrad0, hSecond.1, hSecond.2⟩

/-- Smooth source CDFs, a positive-AE RN representation and feature M2
derive regular-kernel same-law population geometry. The positive-definite
input is ONLY the actual canonical source boundary operator; properness,
gradient, boundary Hessian, strict global identification and compact gaps
are conclusions. Index canonical zeros are permitted. Local C2 is separate.
Cattaneo, Jansson and Nagasawa (2020), main pp. 2211-2212, supplement MS and
Corollary MS, pp. 14-16, with the canonical boundary-version qualification. -/
theorem exists_nonnegative_population_geometry (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ h : E, h ≠ 0 → 0 < sourceCurvature Q eta F θ0 h h) :
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 ∧
      kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      latentLaw Q eta kh = latentLaw Q eta k ∧
      (∀ᵐ v ∂Q, ∀ t, cdf (kh (v, t)) 0 = 1 / 2) ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        let P := observedLaw Q eta k θ0
        let κ := fun v t ↦ response kh θ0 v t * f v t
        Measurable (Function.uncurry (response kh θ0)) ∧
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
        (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B) ∧
        (∀ᵐ v ∂Q, Continuous (f v)) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        populationCurvature Q f d θ0 = sourceCurvature Q eta F θ0 ∧
        Integrable (fun v ↦
          (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
            deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        HasMsCondDensity P f ∧
        HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) κ ∧
        (∀ θ, HasFDerivAt (fun b ↦ ∫ z, msCritVec b z ∂P) (indexGrad Q κ θ) θ) ∧
        indexGrad Q κ θ0 = 0 ∧
        HasFDerivAt (indexGrad Q κ) (-sourceCurvature Q eta F θ0) θ0 ∧
        ((fun θ ↦ (∫ z, msCritVec θ z ∂P) - (∫ z, msCritVec θ0 z ∂P) +
          sourceCurvature Q eta F θ0 (θ - θ0) (θ - θ0) / 2) =o[𝓝 θ0]
            (fun θ ↦ ‖θ - θ0‖ ^ 2)) ∧
        (∀ θ, θ ≠ θ0 → (∫ z, msCritVec θ z ∂P) < ∫ z, msCritVec θ0 z ∂P) ∧
        ∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → (∫ z, msCritVec θ z ∂P) ≤
            (∫ z, msCritVec θ0 z ∂P) - gap := by
  obtain ⟨kh, hkh, heq, hAll, hError, hLat, hMedian⟩ :=
    NonnegativeCDF.exists_regular_errorKernel_of_positiveRN Q eta k F hCt hRN hReg hAgree hmed
  have hDom := NonnegativeCDF.ae_volume_absolutelyContinuous_of_positiveRN Q eta hRN
  let : IsMarkovKernel kh := hkh
  have hLaw : observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 :=
    congrArg (fun μ : Measure ((E × ℝ) × ℝ) ↦ μ.map (observed θ0)) hLat
  have hmedh : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ kh p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ kh p (Ici 0) := by
    filter_upwards [heq, hmed] with p hp hm
    simpa only [hp] using hm
  obtain ⟨f, d, hmm, hfm, hdm, hden, hcanon, hnorm, hdeq, hfB, hMs, hSigned, hκm, hκi,
      hAbs, hκcont, hm0, hderiv, hfcont, hinc, hd0, hgrad, hgrad0, hINeg, hSecond⟩ :=
    exists_nonnegative_population_data Q eta kh θ0 hB hCu hCt
      hIndex hDom hError hmedh hQ2
  let κ : E → ℝ → ℝ := fun v t ↦ response kh θ0 v t * f v t
  let ψ : E → ℝ := fun v ↦ d v * f v (-⟪v, θ0⟫)
  have hdF : ∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) := by
    filter_upwards [hdeq, hAll] with v hd hv
    have he : errorCDF kh v = F v := funext fun p ↦ hv p.1 p.2
    simpa only [he] using hd
  have hCurve := populationCurvature_eq_source Q eta kh F θ0 hcanon hdeq hAll
  have hIAE : (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) =ᵐ[Q]
      (fun v ↦ (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
        deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) := by
    filter_upwards [hcanon, hdF] with v hf hd
    rw [hd, hf]
  have hIRaw := hINeg.congr hIAE
  have hop : indexHess Q (fun v (_ : ℝ) ↦ ψ v) θ0 = -sourceCurvature Q eta F θ0 := by
    simpa only [populationCurvature, neg_neg] using congrArg Neg.neg hCurve
  have hSecondSource : HasFDerivAt (indexGrad Q κ) (-sourceCurvature Q eta F θ0) θ0 :=
    hSecond.congr_fderiv hop
  rw [hLaw] at hMs hSigned hgrad
  have hPeano := isLittleO_quadratic_remainder_of_boundary_derivative hgrad hgrad0 hSecondSource
  have hPeano' : (fun θ ↦ (∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) -
      (∫ z, msCritVec θ0 z ∂observedLaw Q eta k θ0) +
        sourceCurvature Q eta F θ0 (θ - θ0) (θ - θ0) / 2) =o[𝓝 θ0]
      (fun θ ↦ ‖θ - θ0‖ ^ 2) := by
    simpa only [neg_apply, mul_neg, sub_neg_eq_add, one_div, div_eq_mul_inv, one_mul,
      mul_comm] using hPeano
  have hline : ∀ᵐ v ∂Q, ∀ t, kernelCDF kh (v, t) 0 = 1 / 2 := hMedian
  have hsign := response_density_weak_sign Q kh θ0 (fun v t ↦ (hfB v t).1) hline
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
  refine ⟨kh, hkh, hLaw, heq, hAll, hLat, hMedian, f, d, hmm, hfm, hdm,
    hcanon, hnorm, hden, hfB, hfcont, hdF, hCurve, hIRaw, hMs,
    hSigned, hgrad, hgrad0, hSecondSource, hPeano', huniq, ?_⟩
  intro Θ hΘ δ hδ
  exact exists_population_gap_of_compact hΘ hMc (fun θ _ hne ↦ huniq θ hne) hδ

/-- Actual local population C2 and the SAME canonical positive source HMS
operator yield all canonical first/second derivative callbacks, zero gradient,
strict global identification and every compact gap. Regular-kernel same-law
transport and the SAME density's properness are retained. No desired Hessian,
identification or limit is a premise. Cattaneo, Jansson and Nagasawa (2020),
Theorem 1, main p. 2210, supplement MS(iv)/Corollary MS, pp. 14-17, under the
canonical boundary-version qualification. -/
theorem exists_nonnegative_populationC2_callbacks
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta F θ0 s s)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η)) :
    let P := observedLaw Q eta k θ0
    let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
    let H := sourceCurvature Q eta F θ0
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = P ∧ kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      latentLaw Q eta kh = latentLaw Q eta k ∧
      (∀ᵐ v ∂Q, ∀ t, cdf (kh (v, t)) 0 = 1 / 2) ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
        (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        HasMsCondDensity P f ∧
        (∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) ∧
        Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P ∧
        Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        populationCurvature Q f d θ0 = H ∧
        let DM := fderiv ℝ M
        let D2M := fderiv ℝ DM
        (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
        (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
        ContinuousAt D2M θ0 ∧ -D2M θ0 = H ∧ DM θ0 = 0 ∧
        (∀ s : E, s ≠ 0 → D2M θ0 s s < 0) ∧
        (∀ θ, θ ≠ θ0 → M θ < M θ0) ∧
        (∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → M θ ≤ M θ0 - gap) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta F θ0
  obtain ⟨kh, hkh, hLaw, hkAE, hAll, hLat, hMedian, f, d, _hmm, hfm, hdm,
      hcanon, hnorm, hden, hfB, hfcont, hdF, hCurve, hRaw, hMs, _hSigned,
      hGrad, hGrad0, hBoundary, _hPeano, hUnique, hGap⟩ :=
    exists_nonnegative_population_geometry Q eta k F θ0 hB hCu hCt
      hIndex hRN hReg hAgree hmed hQ2 hPD
  let : IsMarkovKernel kh := hkh
  let G : E → E →L[ℝ] ℝ :=
    indexGrad Q (fun v t ↦ response kh θ0 v t * f v t)
  have hG : ∀ θ : E, HasFDerivAt M (G θ) θ := hGrad
  have hG2 : HasFDerivAt G (-H) θ0 := hBoundary
  obtain ⟨hFirst, hSecond, hSecondCont, hH⟩ :=
    PopulationC2Bootstrap.populationC2_callbacks M G H θ0 hη hC2 hG hG2
  have hZero : fderiv ℝ M θ0 = 0 := (hG θ0).fderiv.trans hGrad0
  have hD2H : fderiv ℝ (fderiv ℝ M) θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hNeg (s : E) (hs : s ≠ 0) : fderiv ℝ (fderiv ℝ M) θ0 s s < 0 := by
    rw [hD2H]
    change -(H s s) < 0
    exact neg_lt_zero.mpr (hPD s hs)
  have hRawEq : (fun v ↦ (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
      deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) =ᵐ[Q]
      (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) := by
    filter_upwards [hdF, hcanon] with v hd hf
    rw [hd, hf]
  have hOp : Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q :=
    hRaw.congr hRawEq
  have hBplain : ∀ v t, 0 ≤ f v t ∧ f v t ≤ B := by
    intro v t
    exact ⟨(hfB v t).1, (le_abs_self (f v t)).trans (hfB v t).2⟩
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2) P Q :=
    ⟨hproj, observedLaw_feature_map Q eta k θ0⟩
  have hfcMap : ∀ᵐ v ∂P.map (fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hfcont.mono fun v hv ↦ hv.continuousAt
  have hboundaryCont : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫) :=
    ae_of_ae_map hproj.aemeasurable hfcMap
  have hQ1 : Integrable (fun v : E ↦ ‖v‖) Q := by
    apply (hQ2.add (integrable_const 1)).mono'
      continuous_norm.measurable.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    change ‖v‖ ≤ ‖v‖ ^ 2 + 1
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P :=
    hmp.integrable_comp_of_integrable hQ1
  exact ⟨kh, hkh, hLaw, hkAE, hAll, hLat, hMedian, f, d, hfm, hdm, hBplain,
    hcanon, hden, hnorm, hdF, hMs, hboundaryCont, hV, hOp, hCurve,
    hFirst, hSecond, hSecondCont, hH, hZero, hNeg, hUnique, hGap⟩


/-- Nonnegative canonical source versions and separate actual MS(iv) C2
feed the GIVEN process and selector, constructing neither. Proper source-HMS
geometry and covariance reconciliation are derived; original sampling and
JOINT conditional bootstrap limits hold for that SAME selected law. Genuine
procedure measurability, near-max and data-only Hn conditions remain explicit.
Cattaneo, Jansson and Nagasawa (2020), main p. 2210, supplement pp. 14-18,
under the canonical boundary-version qualification. -/
theorem sourceNonnegativePopulationC2_provided_bootstrap
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (Fsource : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (Fsource v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (Fsource v) p (1, 0)| ≤ Cu ∧
        |fderiv ℝ (Fsource v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), Fsource p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta Fsource θ0 s s)
    {Θ : Set E} (hΘ : IsCompact Θ) (hint : ball θ0 η ⊆ Θ)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η))
    {ΩG : Type*} [MeasurableSpace ΩG] (μG : Measure ΩG) [IsProbabilityMeasure μG]
    (fOld : E → ℝ → ℝ)
    (hcanonOld : ∀ᵐ v ∂Q, ∀ t, fOld v t = deriv (cdf (eta v)) t)
    (F : ΩG → C(E, ℝ)) (hFm : Measurable F)
    (hGP : IsCenteredGaussianProcess (fun s ω ↦ F ω s)
      (msCov (observedLaw Q eta k θ0) fOld θ0) μG)
    (S : ΩG → E) (hSm : Measurable S)
    (hStrict : ∀ᵐ ω ∂μG, ∀ s : E, s ≠ S ω →
      F ω s - sourceCurvature Q eta Fsource θ0 s s / 2 <
        F ω (S ω) - sourceCurvature Q eta Fsource θ0 (S ω) (S ω) / 2)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E)
    (hhatm : ∀ n, Measurable (hat n)) (hhatΘ : ∀ n x, hat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) {x | ∃ θ ∈ Θ,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
        {x | ε < ‖Hn n x - sourceCurvature Q eta Fsource θ0‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0))
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) :
    WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) ∧
      CondWeakConvOuterProb μ
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (μG.map S) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta Fsource θ0
  obtain ⟨_kh, _hkh, _hLaw, _hkAE, _hAll, _hLat, _hMedian, f, _d, hfm, _hdm, hfB, hcanon,
      _hden, _hnorm, _hdF, hMs, hfc, hV, _hOp, _hCurve, hDM, hD2M, hD2c, hH,
      _hZero, hNeg, hUnique, _hGap⟩ :=
    exists_nonnegative_populationC2_callbacks Q eta k Fsource θ0 hB hCu hCt hη
      hIndex hRN hReg hAgree hmed hQ2 hPD hC2
  let DM := fderiv ℝ M
  let D2M := fderiv ℝ DM
  have hD2H : D2M θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hGPf : IsCenteredGaussianProcess (fun s ω ↦ F ω s) (msCov P f θ0) μG :=
    ⟨hGP.isGaussianProcess, hGP.integral_eq_zero, fun s t ↦
      (hGP.covariance_eq s t).trans
        (PopulationC2Bootstrap.msCov_eq_of_canonical_versions Q eta k θ0 fOld f hcanonOld hcanon s
          t)⟩
  have hStrictD : ∀ᵐ ω ∂μG, ∀ s : E, s ≠ S ω →
      F ω s + D2M θ0 s s / 2 < F ω (S ω) + D2M θ0 (S ω) (S ω) / 2 := by
    simpa only [hD2H, neg_apply, neg_div, sub_eq_add_neg] using hStrict
  have hHnD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ P) {x | ε < ‖Hn n x - (-D2M θ0)‖})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [hD2H, neg_neg] using hHn ε hε
  have hSamplingPair :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) ∧
      (∀ (A0 : Type) [MeasurableSpace A0] (ν0 : Measure A0) [IsProbabilityMeasure ν0]
        (X0 : ℕ → A0 → Bool × ℝ × E) (_hXm0 : ∀ i, Measurable (X0 i))
        (_hInd0 : iIndepFun X0 ν0) (_hXLaw0 : ∀ i, ν0.map (X0 i) = P),
        WeakConv (fun _ : ℕ ↦ ν0)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n (fun i ↦ X0 i x) - θ0))
          atTop (μG.map S)) :=
    GaussianEstimatorCompact.weakConv_msVecEstimator_of_isCompact
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun ω ↦ (F ω).continuous) hGPf hSm hStrictD hhatΘ hnear
  have hSampling : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) :=
    hSamplingPair.1
  have hConditional := GaussianBootstrapCompact.condWeakConvOuterProb_msVecBootstrap_of_isCompact
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun ω ↦ (F ω).continuous) hGPf hSm hStrictD
    hat hhatm hhatΘ hnear Hn hHnm hHnD boot hbootm hbootΘ hnearB μ X hXm hlawn
  exact ⟨hSampling, hConditional⟩


universe uNonnegativeBootstrapIid

open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax

/-- Actual nonnegative canonical source versions, RN law domination and
local population C2 derive callbacks and SAME source HMS before ONE inherited
constructor. EVERY unit/process/FDD/trajectory/ALL-radius/increment/selector
field and canonical plus ANYiid sampling/conditional conclusion is retained.
No desired derivative, identification, limit, unit moment or second process
is supplied. Genuine Theorem 1 procedure conditions and canonical boundary
versions remain qualified. Cattaneo, Jansson and Nagasawa (2020), main p. 2210
and supplement MS/Corollary MS, pp. 14-18. -/
theorem exists_sourceNonnegativePopulationC2_bootstrap
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (J : E → ℝ → ℝ)
    (hIndexGiven : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧
      ∀ t, deriv (J v) t ≤ B)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hIndexAgree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta F θ0 s s)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η))
    {Θ : Set E} (hΘ : IsCompact Θ) (hint : ball θ0 η ⊆ Θ)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      Measure.pi (fun _ : Fin n => (observedLaw Q eta k θ0)) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (hθhatm : ∀ n, Measurable (θhat n))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0))
      {x | ε < ‖Hn n x - sourceCurvature Q eta F θ0‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0)).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0)) :
    let P := observedLaw Q eta k θ0
    let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
    let H := sourceCurvature Q eta F θ0
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = P ∧
      kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
        (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        HasMsCondDensity P f ∧
        (∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) ∧
        Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P ∧
        Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        populationCurvature Q f d θ0 = H ∧
        let DM := fderiv ℝ M
        let D2M := fderiv ℝ DM
        (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
        (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
        ContinuousAt D2M θ0 ∧ -D2M θ0 = H ∧ DM θ0 = 0 ∧
        (∀ s : E, s ≠ 0 → D2M θ0 s s < 0) ∧
        (∀ θ, θ ≠ θ0 → M θ < M θ0) ∧
        (∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → M θ ≤ M θ0 - gap) ∧
        let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
        let w := GaussianSkeleton.sourceBoundaryWeight f θ0
        let Happ := H
        ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
          IsProbabilityMeasure μ ∧
          ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
            Measurable F ∧ (∀ x, F x 0 = 0) ∧
            F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
            μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s)
              (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
            (∀ (K : Set E), IsCompact K →
              Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
            IsTightMeasureSet {μ.map F} ∧
            (∀ (m : ℕ) (c : Fin m → E),
              μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
                EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
                  (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
            (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
            (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
              ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
              (μ.map F).map (amplitudeProfileDilate a)) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
            (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
            (∀ T : C(E, ℝ) → C(E, ℝ),
              μ.map (T ∘ F) = μ.map (T ∘ WeightedGlobal.weightedGlobalGlue)) ∧
            ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
              F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
            (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
              F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
            IsTightMeasureSet {μ.map S} ∧
            WeakConv (fun n => Measure.pi fun _ : Fin n => P)
              (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
                atTop (μ.map S)) ∧
            CondWeakConvOuterProb (canonLaw P)
              (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = P),
              CondWeakConvOuterProb ν
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
            ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
              (hν : IsProbabilityMeasure ν),
              let _ := hν
              ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                  C(Metric.closedBall (0 : E) 1, ℝ),
                Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
                Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
                IsCenteredGaussianProcess (fun s p ↦ U p s)
                  (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
                  (ν.prod (gaussianReal 0 1)) ∧
                μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
                ∀ (r : ℝ) (hr : 0 < r),
                  (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                    WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                  (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                    r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta F θ0
  obtain ⟨_A, _fJ, _hA, _hAQ, _hfmJ, _hcanonJ, _hzeroJ, _hfBJ, _hproperJ, hJF⟩ :=
    NonnegativeCDF.exists_nonnegative_indexDensity_of_givenCDF Q eta J hB
      hIndexGiven hIndexAgree
  have hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B := by
    filter_upwards [hIndexGiven, hJF] with v hv hfield
    have heq : J v = (cdf (eta v) : ℝ → ℝ) := funext hfield.2.1
    rwa [heq] at hv
  obtain ⟨kh, hkh, hLaw, hkAE, hAll, _hLat, _hMedian, f, d, hfm, hdm, hfB, hcanon,
      hden, hnorm, hdF, hMs, hfc, hV, hOp, hCurve, hDM, hD2M, hD2c, hH,
      hZero, hNeg, hUnique, hGap⟩ :=
    exists_nonnegative_populationC2_callbacks Q eta k F θ0 hB hCu hCt hη
      hIndex hRN hReg hAgree hmed hQ2 hPD hC2
  let DM := fderiv ℝ M
  let D2M := fderiv ℝ DM
  have hD2H : D2M θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hHnD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ P) {x | ε < ‖Hn n x - (-D2M θ0)‖})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [hD2H, neg_neg] using hHn ε hε
  have hOld := GaussianBootstrapCompact.exists_gaussianBootstrap_argmax
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne) hθhatΘ hnear hθhatm
    Hn hHnm hHnD boot hbootm hbootΘ hnearB
  have hWitness :
        let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
        let w := GaussianSkeleton.sourceBoundaryWeight f θ0
        let Happ := H
        ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
          IsProbabilityMeasure μ ∧
          ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
            Measurable F ∧ (∀ x, F x 0 = 0) ∧
            F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
            μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s)
              (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
            (∀ (K : Set E), IsCompact K →
              Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
            IsTightMeasureSet {μ.map F} ∧
            (∀ (m : ℕ) (c : Fin m → E),
              μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
                EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
                  (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
            (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
            (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
              ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
              (μ.map F).map (amplitudeProfileDilate a)) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
            (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
            (∀ T : C(E, ℝ) → C(E, ℝ),
              μ.map (T ∘ F) = μ.map (T ∘ WeightedGlobal.weightedGlobalGlue)) ∧
            ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
              F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
            (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
              F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
            IsTightMeasureSet {μ.map S} ∧
            WeakConv (fun n => Measure.pi fun _ : Fin n => P)
              (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
                atTop (μ.map S)) ∧
            CondWeakConvOuterProb (canonLaw P)
              (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = P),
              CondWeakConvOuterProb ν
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
            ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
              (hν : IsProbabilityMeasure ν),
              let _ := hν
              ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                  C(Metric.closedBall (0 : E) 1, ℝ),
                Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
                Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
                IsCenteredGaussianProcess (fun s p ↦ U p s)
                  (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
                  (ν.prod (gaussianReal 0 1)) ∧
                μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
                ∀ (r : ℝ) (hr : 0 < r),
                  (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                    WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                  (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                    r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
    rw [hH] at hOld
    exact hOld
  exact ⟨kh, hkh, hLaw, hkAE, hAll, f, d, hfm, hdm, hfB, hcanon, hden, hnorm,
    hdF, hMs, hfc, hV, hOp, hCurve, hDM, hD2M, hD2c, hH,
    hZero, hNeg, hUnique, hGap, hWitness⟩

namespace CauchyClient

open EmpiricalProcess.CubeRoot.CauchyBootstrapCompact
open EmpiricalProcess.CubeRoot.CauchyEstimatorCompact
open EmpiricalProcess.CubeRoot.CauchySampling
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

universe uNonnegativeCauchyIid

private theorem nn_cauchy_cdf (t : ℝ) :
    cdf (cauchyMeasure 0 1) t = 1 / 2 + Real.arctan t / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfm : AEMeasurable (cauchyPDF 0 1) (volume.restrict (Iic t)) :=
    (measurable_cauchyPDF 0 1).aemeasurable
  have hft : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Iic t → cauchyPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top
  rw [withDensity_real_apply_eq_integral (μ := volume) (f := cauchyPDF 0 1)
    (s := Iic t) hfm hft measurableSet_Iic.nullMeasurableSet]
  have he : ∀ x : ℝ, (cauchyPDF 0 1 x).toReal = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 (by norm_num) x).le]
    simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem nn_cauchy_deriv (t : ℝ) :
    HasDerivAt (cdf (cauchyMeasure 0 1)) (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) t := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext nn_cauchy_cdf
  rw [he]
  simpa only [div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_arctan' t).div_const Real.pi).const_add (1 / 2 : ℝ)

private theorem nn_cauchy_contDiff : ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext nn_cauchy_cdf
  rw [he]
  exact contDiff_const.add (Real.contDiff_arctan.div_const Real.pi)

private theorem nn_cauchy_density_bound (t : ℝ) :
    0 < Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ∧ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ≤ Real.pi⁻¹ := by
  constructor
  · positivity
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
    exact le_mul_of_one_le_right (inv_nonneg.mpr Real.pi_pos.le)
      (by nlinarith [sq_nonneg t])

private theorem nn_cauchy_index_inputs :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cdf (cauchyIndexKernel v)) ∧
      ∀ t, deriv (cdf (cauchyIndexKernel v)) t ≤ Real.pi⁻¹ := by
  apply ae_of_all
  intro v
  change ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) ∧ _
  refine ⟨nn_cauchy_contDiff, fun t ↦ ?_⟩
  change deriv (cdf (cauchyMeasure 0 1)) t ≤ Real.pi⁻¹
  rw [(nn_cauchy_deriv t).deriv]
  exact (nn_cauchy_density_bound t).2

private theorem nn_cauchy_error_derivatives (v : E2) :
    ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) ∧
      ∀ p : ℝ × ℝ,
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (1, 0) =
          Real.pi⁻¹ * (1 + p.1 ^ 2)⁻¹ ∧
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (0, 1) = 0 := by
  have he : errorCDF cauchyErrorKernel v =
      fun p : ℝ × ℝ ↦ cdf (cauchyMeasure 0 1) p.1 := by funext p; rfl
  have hc : ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) := by
    rw [he]
    exact nn_cauchy_contDiff.comp contDiff_fst
  refine ⟨hc, ?_⟩
  rintro ⟨u, t⟩
  let D := fderiv ℝ (errorCDF cauchyErrorKernel v) (u, t)
  have hD : HasFDerivAt (errorCDF cauchyErrorKernel v) D (u, t) :=
    ((hc.differentiable (by norm_num)) (u, t)).hasFDerivAt
  have hU : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t))
      (D (1, 0)) u := by
    simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t)))
  have hUeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t)) =
      cdf (cauchyMeasure 0 1) := by funext x; rfl
  rw [hUeq] at hU
  have hT : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x))
      (D (0, 1)) t := by
    simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)))
  have hTeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x)) =
      fun _ : ℝ ↦ cdf (cauchyMeasure 0 1) u := by funext x; rfl
  rw [hTeq] at hT
  exact ⟨hU.unique (nn_cauchy_deriv u), hT.unique (hasDerivAt_const t _)⟩

private theorem nn_cauchy_source_field (v : E2) :
    cauchyPopulationCDF v = errorCDF cauchyErrorKernel v := by
  rfl

private theorem nn_cauchy_source_inputs :
    (∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cauchyPopulationCDF v) ∧
      ∀ p : ℝ × ℝ,
        |fderiv ℝ (cauchyPopulationCDF v) p (1, 0)| ≤ Real.pi⁻¹ ∧
          |fderiv ℝ (cauchyPopulationCDF v) p (0, 1)| ≤ 0) ∧
    (∀ q : ℚ, ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      cauchyPopulationCDF p.1 (q, p.2) = cdf (cauchyErrorKernel p) q) := by
  constructor
  · apply ae_of_all
    intro v
    rw [nn_cauchy_source_field v]
    refine ⟨(nn_cauchy_error_derivatives v).1, fun p ↦ ?_⟩
    rw [((nn_cauchy_error_derivatives v).2 p).1,
      ((nn_cauchy_error_derivatives v).2 p).2]
    constructor
    · rw [abs_of_pos (nn_cauchy_density_bound p.1).1]
      exact (nn_cauchy_density_bound p.1).2
    · exact le_of_eq (abs_zero : |(0 : ℝ)| = 0)
  · intro q
    exact ae_of_all _ fun p ↦ congrFun (nn_cauchy_source_field p.1) ((q : ℝ), p.2)

private theorem nn_cauchy_median :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Iic 0) ∧
        (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Ici 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  have hz : μ {(0 : ℝ)} = 0 := by
    rw [show μ = volume.withDensity (cauchyPDF 0 1) from
      cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have h0 : cdf μ 0 = 1 / 2 := by
    simpa only [μ, Real.arctan_zero, zero_div, add_zero] using nn_cauchy_cdf 0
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

private theorem nn_cauchy_feature_M2 :
    Integrable (fun v : E2 ↦ ‖v‖ ^ 2) cauchyFeatureLaw := by
  have hn : ∀ᵐ v ∂cauchyFeatureLaw, ‖v‖ = 1 := by
    rw [ae_iff]
    have hd : ∀ j : Fin 2, Measure.dirac (msVecBasis j) {v : E2 | ‖v‖ ≠ 1} = 0 := by
      intro j
      rw [Measure.dirac_apply]
      simp [Set.indicator]
    simp only [cauchyFeatureLaw, unifLaw, Measure.smul_apply, Measure.coe_finsetSum,
      Finset.sum_apply, hd, Finset.sum_const_zero, smul_zero]
  exact (integrable_const (1 : ℝ)).congr (hn.mono fun v hv ↦ by
    change (1 : ℝ) = ‖v‖ ^ 2
    rw [hv, one_pow])

private theorem nn_cauchy_source_PD (s : E2) (hs : s ≠ 0) :
    0 < sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF 0 s s := by
  rw [sourceCurvature_cauchy]
  change 0 < (Real.pi ^ 2)⁻¹ * ⟪s, s⟫
  exact mul_pos (inv_pos.mpr (pow_pos Real.pi_pos 2)) (real_inner_self_pos.mpr hs)

private theorem nn_cauchy_source_quad (s : E2) :
    sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF 0 s s / 2 =
      ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
  rw [sourceCurvature_cauchy]
  change ((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
  rw [real_inner_self_eq_norm_sq]
  field_simp [Real.pi_ne_zero]

private theorem nn_cauchy_population_C2 :
    ContDiffOn ℝ 2 (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) (ball 0 1) :=
  (contDiff_population_cauchy.of_le (by simp)).contDiffOn

private theorem nn_cauchy_RN :
    ∀ᵐ v ∂cauchyFeatureLaw, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      cauchyIndexKernel v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0 := by
  apply ae_of_all
  intro v
  refine ⟨cauchyPDF 0 1, (measurable_cauchyPDF 0 1).aemeasurable, ?_, ?_⟩
  · change cauchyMeasure 0 1 = volume.withDensity (cauchyPDF 0 1)
    exact cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  · exact ae_of_all _ fun t ↦ by
      change ENNReal.ofReal (cauchyPDFReal 0 1 t) ≠ 0
      exact (ENNReal.ofReal_pos.mpr (cauchyPDF_pos 0 (by norm_num) t)).ne'

/-- ONE inherited actual Cauchy tuple supplies the SAME process, selector,
original nonconstant sampler, data-only Hessian and disconnected bootstrap.
The NEW nonnegative-source frontend actively proves original sampling and
conditional limits to THAT selected law; inherited limit/derivative outcomes
are not its model inputs. Every old tuple, procedure, calibration and version
field is retained, including literal n=0 conclusions and arbitrary iid spaces.
Cattaneo, Jansson and Nagasawa (2020), Theorem 1, main pp. 2210-2212 and
supplement MS, pp. 14-18, under the canonical boundary-version qualification. -/
theorem exists_cauchyNonnegativeCDF_bootstrap :
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
      H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
      Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
        cauchyFeatureLaw ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
          (∀ (K : Set E2), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E2), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          (∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
          (μ.map F).map (spatialProfileDilate 4) =
            (μ.map F).map (amplitudeProfileDilate 4) ∧
          (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
          (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
          IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            IsTightMeasureSet {μ.map S} ∧
          ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hatOld n)) ∧
            (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
          let q := (1 / 4 : ℝ) • msVecBasis 0
          let t := (2 : ℝ) • msVecBasis 0
          let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
          let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
            cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
            Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
          (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
            cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
            Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
          IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
          ¬Convex ℝ disconnectedTheta ∧
          ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
            hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
            (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
            (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
              tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto
              (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ∃ θ ∈ disconnectedTheta,
                  (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                    ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
            (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
             0 < (canonLaw cauchyMsLaw)
               {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
            (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
              hatNew 1 (fun i ↦ ω i) = c) ∧
            let Hn := cauchyFiniteKernelHessian hatNew
            (∀ n, Measurable (Hn n)) ∧
            (∀ x : Fin 0 → ZMS, Hn 0 x = 0) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
              (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x) H‖})
              atTop (𝓝 0)) ∧
            ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
              (∀ n, Measurable (Function.uncurry (boot n))) ∧
              (∀ n x w, boot n x w ∈ disconnectedTheta) ∧
              (∀ n x w, ∀ θ ∈ disconnectedTheta,
                disconnectedTiltReshape hatNew Hn n x w θ ≤
                  disconnectedTiltReshape hatNew Hn n x w (boot n x w) + ermBootTol n) ∧
              (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
                {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈ disconnectedTheta,
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1)
                    (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1) θ})
                atTop (𝓝 0)) ∧
              CondWeakConvOuterProb (canonLaw cauchyMsLaw)
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) ∧
              (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
                (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                CondWeakConvOuterProb ν
                  (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                    (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω))))
                  atTop (μ.map S)) ∧
              (∀ (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0),
                (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0) ∧
              let M := fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw
              let DM := fderiv ℝ M
              let D2M := fderiv ℝ DM
              (∀ b ∈ ball (0 : E2) 1, HasFDerivAt M (DM b) b) ∧
              (∀ b ∈ ball (0 : E2) 1, HasFDerivAt DM (D2M b) b) ∧
              ContinuousAt D2M 0 ∧ -D2M 0 = H ∧ DM 0 = 0 ∧
              (∀ s : E2, s ≠ 0 → D2M 0 s s < 0) ∧
              (∀ b : E2, b ≠ 0 → M b < M 0) ∧
              ∃ (fSource : E2 → ℝ → ℝ) (dSource : E2 → ℝ),
                Measurable (Function.uncurry fSource) ∧ Measurable dSource ∧
                (∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
                  fSource v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, dSource v =
                  2 * fderiv ℝ (cauchyPopulationCDF v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = fSource v t) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, d v = dSource v) ∧
                populationCurvature cauchyFeatureLaw fSource dSource (0 : E2) = H
 := by
  have hOld :
      ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
            Measurable (Function.uncurry f) ∧ Measurable d ∧
            (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
            (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
              volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
            (∀ᵐ v ∂cauchyFeatureLaw, d v =
              2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
            Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
            let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
            H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
            (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
            Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
              cauchyFeatureLaw ∧
            ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
              ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
                Measurable F ∧ (∀ x, F x 0 = 0) ∧
                F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
                IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
                IsCenteredGaussianProcess (fun s x ↦ F x s)
                  (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
                (∀ (K : Set E2), IsCompact K →
                  Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
                IsTightMeasureSet {μ.map F} ∧
                (∀ (m : ℕ) (c : Fin m → E2), μ.map
                  (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
                    multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j)))
                      ∧
                (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
                (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
                  (cocompact E2) atBot) ∧
                (∀ x, ∃ s : E2, ∀ t : E2,
                  F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                    F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
                (μ.map F).map (spatialProfileDilate 4) =
                  (μ.map F).map (amplitudeProfileDilate 4) ∧
                (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
                (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
                IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
                  CauchySampling.cauchyGaussianCov μ ∧
                IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
                  CauchySampling.cauchyGaussianCov μ ∧
                (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
                (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
                  ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
                ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
                  (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
                    F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                      F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
                  (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
                    F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                      F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
                  IsTightMeasureSet {μ.map S} ∧
                ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
                  (∀ n, Measurable (hatOld n)) ∧
                  (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
                  (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
                    (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
                  WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                    (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
                  (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
                    (ν : Measure A) [IsProbabilityMeasure ν]
                    (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
                    (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                    WeakConv (fun _ : ℕ ↦ ν)
                      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                      atTop (μ.map S)) ∧
                  (0 < (canonLaw cauchyMsLaw)
                    {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
                   0 < (canonLaw cauchyMsLaw)
                    {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
                let q := (1 / 4 : ℝ) • msVecBasis 0
                let t := (2 : ℝ) • msVecBasis 0
                let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
                let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
                (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
                  EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
                    (Matrix.of fun i j : Fin 2 ↦
                      CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
                (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
                  EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
                    (Matrix.of fun i j : Fin 2 ↦
                      CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
                (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
                  cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
                  Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
                    7 / (64 * Real.pi ^ 2) ∧
                  0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
                (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
                  cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
                  Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
                    7 / (64 * Real.pi ^ 2) ∧
                  0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
                IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
                ¬Convex ℝ disconnectedTheta ∧
                ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
                  hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
                  (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
                  (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
                  (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
                    tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
                  (∀ ε : ℝ, 0 < ε → Tendsto
                    (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                      {x | ∃ θ ∈ disconnectedTheta,
                        (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
                  WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                    (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
                  (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
                    (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                    (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                    (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                    WeakConv (fun _ : ℕ ↦ ν)
                      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                      atTop (μ.map S)) ∧
                  (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
                   0 < (canonLaw cauchyMsLaw)
                     {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
                  (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
                    hatNew 1 (fun i ↦ ω i) = c) ∧
                  let Hn := cauchyFiniteKernelHessian hatNew
                  (∀ n, Measurable (Hn n)) ∧
                  (∀ x : Fin 0 → ZMS, Hn 0 x = 0) ∧
                  (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                    (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                      {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x) H‖})
                    atTop (𝓝 0)) ∧
                  ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
                    (∀ n, Measurable (Function.uncurry (boot n))) ∧
                    (∀ n x w, boot n x w ∈ disconnectedTheta) ∧
                    (∀ n x w, ∀ θ ∈ disconnectedTheta,
                      disconnectedTiltReshape hatNew Hn n x w θ ≤
                        disconnectedTiltReshape hatNew Hn n x w (boot n x w) + ermBootTol n) ∧
                    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                      ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
                      {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈ disconnectedTheta,
                        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1)
                          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1) θ})
                      atTop (𝓝 0)) ∧
                    CondWeakConvOuterProb (canonLaw cauchyMsLaw)
                      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                        (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) ∧
                    (∀ (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
                      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                      (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                      (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                      CondWeakConvOuterProb ν
                        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                          (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω))))
                        atTop (μ.map S)) ∧
                    (∀ (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0),
                      (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0) ∧
                    let M := fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw
                    let DM := fderiv ℝ M
                    let D2M := fderiv ℝ DM
                    (∀ b ∈ ball (0 : E2) 1, HasFDerivAt M (DM b) b) ∧
                    (∀ b ∈ ball (0 : E2) 1, HasFDerivAt DM (D2M b) b) ∧
                    ContinuousAt D2M 0 ∧ -D2M 0 = H ∧ DM 0 = 0 ∧
                    (∀ s : E2, s ≠ 0 → D2M 0 s s < 0) ∧
                    (∀ b : E2, b ≠ 0 → M b < M 0) ∧
                    ∃ (fSource : E2 → ℝ → ℝ) (dSource : E2 → ℝ),
                      Measurable (Function.uncurry fSource) ∧ Measurable dSource ∧
                      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
                        fSource v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
                      (∀ᵐ v ∂cauchyFeatureLaw, dSource v =
                        2 * fderiv ℝ (cauchyPopulationCDF v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
                      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = fSource v t) ∧
                      (∀ᵐ v ∂cauchyFeatureLaw, d v = dSource v) ∧
                      populationCurvature cauchyFeatureLaw fSource dSource (0 : E2) = H :=
    CauchyPopulationC2Bootstrap.exists_cauchyPopulationC2_bootstrap
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μG, hμG, F, hFm, hF0, he, hLaw, hGC, hGD, hMoment, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear,
    _hNewWeakOld, _hNewAnyOld, hNewEvents, hNewNotConstant,
    hHnm, hHn0, hHnCons, boot, hbootm, hbootΘ, hbootMax, hnearB,
    _hConditionalOld, _hAnyConditionalOld, hBoot0,
    _hFirstOld, _hSecondOld, _hSecondContOld, _hSourceHOld, _hZeroOld, _hNegOld,
    _hPopUniqueOld, _fAuxOld, _dAuxOld, _hfmAuxOld, _hdmAuxOld, _hcanonAuxOld,
    _hdFAuxOld, _hDensityAEOld, _hSlopeAEOld, _hAuxCurvatureOld⟩ := hOld
  let : IsProbabilityMeasure μG := hμG
  let H : Bilin := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  let Hn : ∀ n, (Fin n → ZMS) → Bilin := cauchyFiniteKernelHessian hatNew
  have hHsource : sourceCurvature cauchyFeatureLaw cauchyIndexKernel
      cauchyPopulationCDF 0 = H := sourceCurvature_cauchy.trans hH.symm
  have hB : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hη : (0 : ℝ) < 1 := by norm_num
  obtain ⟨hReg, hAgree⟩ := nn_cauchy_source_inputs
  have hHnSource : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x)
          (sourceCurvature cauchyFeatureLaw cauchyIndexKernel
            cauchyPopulationCDF 0)‖}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [hHsource] using hHnCons ε hε
  have hStrictSource : ∀ᵐ ω ∂μG, ∀ s : E2, s ≠ S ω →
      F ω s - sourceCurvature cauchyFeatureLaw cauchyIndexKernel
        cauchyPopulationCDF 0 s s / 2 <
      F ω (S ω) - sourceCurvature cauchyFeatureLaw cauchyIndexKernel
        cauchyPopulationCDF 0 (S ω) (S ω) / 2 := by
    simpa only [nn_cauchy_source_quad] using hStrict
  have hCanonicalRoute := sourceNonnegativePopulationC2_provided_bootstrap
    cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
    hB hB le_rfl hη nn_cauchy_index_inputs nn_cauchy_RN hReg hAgree nn_cauchy_median
    nn_cauchy_feature_M2 nn_cauchy_source_PD hΘcompact hΘinterior
    nn_cauchy_population_C2 μG f hcanon F hFm hGD S hSm hStrictSource
    hatNew hNewm hNewΘ hNewNear Hn hHnm hHnSource boot hbootm hbootΘ hnearB
    (canonLaw cauchyMsLaw) (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
    CauchySampling.cauchy_prefix_law
  have hNewWeak : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μG.map S) := by
    simpa only [cauchyMsLaw, sub_zero] using! hCanonicalRoute.1
  have hCanonical : CondWeakConvOuterProb (canonLaw cauchyMsLaw)
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μG.map S) :=
    hCanonicalRoute.2
  have hNewAny (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
        atTop (μG.map S) :=
    GaussianEstimator.weakConv_iid_prefix ν cauchyMsLaw X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) hNewWeak
  have hAnyConditional (A : Type uNonnegativeCauchyIid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      CondWeakConvOuterProb ν
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω)))) atTop (μG.map S) := by
    have hRoute := sourceNonnegativePopulationC2_provided_bootstrap
      cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
      hB hB le_rfl hη nn_cauchy_index_inputs nn_cauchy_RN hReg hAgree nn_cauchy_median
      nn_cauchy_feature_M2 nn_cauchy_source_PD hΘcompact hΘinterior
      nn_cauchy_population_C2 μG f hcanon F hFm hGD S hSm hStrictSource
      hatNew hNewm hNewΘ hNewNear Hn hHnm hHnSource boot hbootm hbootΘ hnearB
      ν X hXm (fun n ↦ EmpiricalProcess.map_sample_eq_pi hXm hInd hXLaw n)
    exact hRoute.2
  obtain ⟨_kh, _hkh, _hLaw, _hkAE, _hAll, _hLatAux, _hMedianAux,
      fAux, dAux, hfmAux, hdmAux, _hfBAux,
      hcanonAux, _hdenAux, _hnormAux, hdFAux, _hMsAux, _hfcAux, _hVAux,
      _hOpAux, hCurveAux, hFirst, hSecond, hSecondCont, hSourceH,
      hZero, hNeg, hPopUnique, _hGap⟩ :=
    exists_nonnegative_populationC2_callbacks cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel cauchyPopulationCDF (0 : E2) hB hB le_rfl hη
      nn_cauchy_index_inputs nn_cauchy_RN hReg hAgree nn_cauchy_median nn_cauchy_feature_M2
      nn_cauchy_source_PD nn_cauchy_population_C2
  have hCurvature : -(fderiv ℝ (fderiv ℝ
      (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw)) (0 : E2)) = H :=
    hSourceH.trans hHsource
  have hDensityAE : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = fAux v t := by
    filter_upwards [hcanon, hcanonAux] with v hf hg t
    exact (hf t).trans (hg t).symm
  have hSlopeAE : ∀ᵐ v ∂cauchyFeatureLaw, d v = dAux v := by
    filter_upwards [hdcanon, hdFAux] with v hd hg
    rw [nn_cauchy_source_field v] at hg
    exact hd.trans hg.symm
  have hAuxCurvature : populationCurvature cauchyFeatureLaw fAux dAux (0 : E2) = H :=
    hCurveAux.trans hHsource
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μG, hμG, F, hFm, hF0, he, hLaw, hGC, hGD, hMoment, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear,
    hNewWeak, hNewAny, hNewEvents, hNewNotConstant,
    hHnm, hHn0, hHnCons, boot, hbootm, hbootΘ, hbootMax, hnearB,
    hCanonical, hAnyConditional, hBoot0,
    hFirst, hSecond, hSecondCont, hCurvature, hZero, hNeg, hPopUnique,
    fAux, dAux, hfmAux, hdmAux, hcanonAux, hdFAux,
    hDensityAE, hSlopeAE, hAuxCurvature⟩

end CauchyClient


namespace IsolatedZeroClient

open CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2

/-- A smooth index CDF candidate with an isolated zero of its canonical
density. This local version witness for Cattaneo, Jansson and Nagasawa (2020),
supplement MS(ii), p. 14, is normalized through its actual Stieltjes law. -/
noncomputable def isolatedZeroCDF (t : ℝ) : ℝ :=
  1 / 2 + Real.arctan t / Real.pi + 1 / (Real.pi * (1 + t ^ 2))

/-- The canonical derivative of the isolated-zero index CDF. Its zero at one
distinguishes canonical strict positivity from existence of a positive RN
version. Local measure-version witness for Cattaneo, Jansson and Nagasawa
(2020), supplement MS(ii), p. 14. -/
noncomputable def isolatedZeroDensity (t : ℝ) : ℝ :=
  (t - 1) ^ 2 / (Real.pi * (1 + t ^ 2) ^ 2)

private theorem isolated_density_nonneg (t : ℝ) : 0 ≤ isolatedZeroDensity t := by
  unfold isolatedZeroDensity
  positivity

private theorem isolated_density_pos {t : ℝ} (ht : t ≠ 1) :
    0 < isolatedZeroDensity t := by
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (by positivity)

private theorem isolated_density_bound (t : ℝ) : isolatedZeroDensity t ≤ 2 / Real.pi := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hnum : (t - 1) ^ 2 ≤ 2 * (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (t + 1), sq_nonneg t, sq_nonneg (t ^ 2)]
  unfold isolatedZeroDensity
  apply (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hden))).2
  calc
    (t - 1) ^ 2 ≤ 2 * (1 + t ^ 2) ^ 2 := hnum
    _ = (2 / Real.pi) * (Real.pi * (1 + t ^ 2) ^ 2) := by
      field_simp [Real.pi_ne_zero]

private theorem isolated_contDiff_div {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hzero : ∀ t, g t ≠ 0) :
    ContDiff ℝ n (fun t ↦ f t / g t) := by
  have he : f / g = (fun t ↦ f t / g t) := by funext t; rfl
  rw [← he]
  exact hf.div hg hzero

private theorem isolated_tendsto_div {l : Filter ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun t ↦ f t / g t) l (𝓝 (a / b)) := by
  have he : f / g = (fun t ↦ f t / g t) := by funext t; rfl
  rw [← he]
  exact hf.div hg hb

private theorem isolated_cdf_deriv (t : ℝ) :
    HasDerivAt isolatedZeroCDF (isolatedZeroDensity t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.pi * (1 + x ^ 2))
      (Real.pi * (2 * t)) t := by
    convert (((hasDerivAt_id t).pow 2).const_add 1).const_mul Real.pi using 1 <;> norm_num
  have h := ((hasDerivAt_const t (1 / 2 : ℝ)).add
    ((Real.hasDerivAt_arctan' t).div_const Real.pi)).add
      ((hasDerivAt_const t (1 : ℝ)).div hd (by positivity))
  convert h using 1
  · funext x
    simp only [isolatedZeroCDF, Pi.add_apply, Pi.div_apply]
  · unfold isolatedZeroDensity
    field_simp [Real.pi_ne_zero, ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    ring

private theorem isolated_cdf_smooth :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) isolatedZeroCDF := by
  have ha : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) Real.arctan := Real.contDiff_arctan
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ Real.pi * (1 + t ^ 2)) :=
    contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))
  have hr : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ 1 / (Real.pi * (1 + t ^ 2))) :=
    isolated_contDiff_div contDiff_const hd (fun t ↦ ne_of_gt (by positivity))
  unfold isolatedZeroCDF
  exact (contDiff_const.add (ha.div_const Real.pi)).add hr

private theorem isolated_density_smooth :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) isolatedZeroDensity := by
  have hn : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ (t - 1) ^ 2) :=
    (contDiff_id.sub contDiff_const).pow 2
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ Real.pi * (1 + t ^ 2) ^ 2) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
  unfold isolatedZeroDensity
  exact isolated_contDiff_div hn hd (fun t ↦ ne_of_gt (by positivity))

private theorem isolated_cdf_monotone : Monotone isolatedZeroCDF := by
  apply monotone_of_deriv_nonneg (fun t ↦ (isolated_cdf_deriv t).differentiableAt)
  intro t
  rw [(isolated_cdf_deriv t).deriv]
  exact isolated_density_nonneg t

private theorem isolated_rational_limits {l : Filter ℝ}
    (hInv : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hNe : ∀ᶠ t in l, t ≠ 0) :
    Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) l (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t / (1 + t ^ 2)) l (𝓝 0) := by
  have hden : Tendsto (fun t : ℝ ↦ 1 + (t⁻¹) ^ 2) l (𝓝 1) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      tendsto_const_nhds.add (hInv.pow 2)
  have hA : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ 2 / (1 + (t⁻¹) ^ 2)) l (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] using
      isolated_tendsto_div (hInv.pow 2) hden (by norm_num : (1 : ℝ) ≠ 0)
  have hB : Tendsto (fun t : ℝ ↦ t⁻¹ / (1 + (t⁻¹) ^ 2)) l (𝓝 0) := by
    simpa only [zero_div] using isolated_tendsto_div hInv hden (by norm_num : (1 : ℝ) ≠ 0)
  have heA : (fun t : ℝ ↦ (t⁻¹) ^ 2 / (1 + (t⁻¹) ^ 2)) =ᶠ[l]
      (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := by
    filter_upwards [hNe] with t ht
    field_simp [ht, ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    ring
  have heB : (fun t : ℝ ↦ t⁻¹ / (1 + (t⁻¹) ^ 2)) =ᶠ[l]
      (fun t : ℝ ↦ t / (1 + t ^ 2)) := by
    filter_upwards [hNe] with t ht
    field_simp [ht, ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    ring
  exact ⟨hA.congr' heA, hB.congr' heB⟩

private theorem isolated_cdf_atTop : Tendsto isolatedZeroCDF atTop (𝓝 1) := by
  have hNe : ∀ᶠ t : ℝ in atTop, t ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ ne_of_gt h
  have hden := (isolated_rational_limits tendsto_inv_atTop_zero hNe).1
  have hrec : Tendsto (fun t : ℝ ↦ 1 / (Real.pi * (1 + t ^ 2))) atTop (𝓝 0) := by
    simpa only [one_div, mul_inv_rev, mul_comm, mul_zero] using hden.const_mul Real.pi⁻¹
  have ha := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hc : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  have h := (hc.add (ha.div_const Real.pi)).add hrec
  have he : (1 / 2 : ℝ) + (Real.pi / 2) / Real.pi + 0 = 1 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [show isolatedZeroCDF = (fun t : ℝ ↦
    1 / 2 + Real.arctan t / Real.pi + 1 / (Real.pi * (1 + t ^ 2))) from rfl]
  simpa only [he] using h

private theorem isolated_cdf_atBot : Tendsto isolatedZeroCDF atBot (𝓝 0) := by
  have hNe : ∀ᶠ t : ℝ in atBot, t ≠ 0 :=
    (eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ ne_of_lt h
  have hden := (isolated_rational_limits tendsto_inv_atBot_zero hNe).1
  have hrec : Tendsto (fun t : ℝ ↦ 1 / (Real.pi * (1 + t ^ 2))) atBot (𝓝 0) := by
    simpa only [one_div, mul_inv_rev, mul_comm, mul_zero] using hden.const_mul Real.pi⁻¹
  have ha := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  have hc : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) atBot (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  have h := (hc.add (ha.div_const Real.pi)).add hrec
  have he : (1 / 2 : ℝ) + (-(Real.pi / 2)) / Real.pi + 0 = 0 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [show isolatedZeroCDF = (fun t : ℝ ↦
    1 / 2 + Real.arctan t / Real.pi + 1 / (Real.pi * (1 + t ^ 2))) from rfl]
  simpa only [he] using h

private noncomputable def isolated_stieltjes : StieltjesFunction ℝ :=
  { toFun := isolatedZeroCDF
    mono' := isolated_cdf_monotone
    right_continuous' := fun _ ↦
      isolated_cdf_smooth.continuous.continuousAt.continuousWithinAt }

/-- The actual isolated-zero index probability is the measure associated to
its normalized monotone CDF. Its density integral is a consequence, not a
normalization premise. Local MS(ii) version witness for Cattaneo, Jansson
and Nagasawa (2020), supplement p. 14. -/
noncomputable def isolatedZeroIndexLaw : Measure ℝ := isolated_stieltjes.measure

/-- Proper probability of the actual isolated-zero index law follows from
the CDF's two normalization tails. Local measure construction for the
MS(ii) version witness, Cattaneo, Jansson and Nagasawa (2020), supplement p. 14. -/
instance isProbabilityMeasure_isolatedZeroIndexLaw :
    IsProbabilityMeasure isolatedZeroIndexLaw :=
  isolated_stieltjes.isProbabilityMeasure isolated_cdf_atBot isolated_cdf_atTop

/-- The actual law has exactly the proposed smooth CDF at EVERY threshold.
Local normalized-law identity for the MS(ii) version witness in Cattaneo,
Jansson and Nagasawa (2020), supplement p. 14. -/
theorem cdf_isolatedZeroIndexLaw (t : ℝ) :
    cdf isolatedZeroIndexLaw t = isolatedZeroCDF t := by
  change cdf isolated_stieltjes.measure t = isolatedZeroCDF t
  rw [cdf_measure_stieltjesFunction isolated_stieltjes isolated_cdf_atBot isolated_cdf_atTop]
  rfl

private theorem isolated_actual_cdf_C1 : ContDiff ℝ 1 (cdf isolatedZeroIndexLaw) := by
  rw [show (cdf isolatedZeroIndexLaw : ℝ → ℝ) = isolatedZeroCDF from
    funext cdf_isolatedZeroIndexLaw]
  exact isolated_cdf_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private theorem isolated_actual_deriv (t : ℝ) :
    deriv (cdf isolatedZeroIndexLaw) t = isolatedZeroDensity t := by
  rw [show (cdf isolatedZeroIndexLaw : ℝ → ℝ) = isolatedZeroCDF from
    funext cdf_isolatedZeroIndexLaw]
  exact (isolated_cdf_deriv t).deriv

private theorem isolated_density_law :
    isolatedZeroIndexLaw = volume.withDensity (fun t ↦ ENNReal.ofReal (isolatedZeroDensity t)) := by
  calc
    isolatedZeroIndexLaw = volume.withDensity
        (fun t ↦ ENNReal.ofReal (deriv (cdf isolatedZeroIndexLaw) t)) :=
      measure_eq_withDensity_deriv_cdf isolated_actual_cdf_C1
    _ = _ := by simp_rw [isolated_actual_deriv]

private theorem isolated_proper_density : Integrable isolatedZeroDensity ∧
    (∫ t, isolatedZeroDensity t) = 1 ∧
    (∫⁻ t, ENNReal.ofReal (isolatedZeroDensity t)) = 1 := by
  have he : deriv (cdf isolatedZeroIndexLaw) = isolatedZeroDensity :=
    funext isolated_actual_deriv
  simpa only [he] using And.intro (integrable_deriv_cdf isolated_actual_cdf_C1)
    (And.intro (integral_deriv_cdf isolated_actual_cdf_C1)
      (lintegral_ofReal_deriv_cdf isolated_actual_cdf_C1))

private theorem isolated_positive_RN :
    ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      isolatedZeroIndexLaw = volume.withDensity r ∧ ∀ t, 0 < r t := by
  let r : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    (if t ∈ ({1} : Set ℝ) then isolatedZeroDensity t + 1 else isolatedZeroDensity t)
  have hm : Measurable r :=
    (Measurable.ite (measurableSet_singleton (1 : ℝ))
      (isolated_density_smooth.continuous.measurable.add_const 1)
      isolated_density_smooth.continuous.measurable).ennreal_ofReal
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
    apply ae_iff.mpr
    have hs : {t : ℝ | ¬t ≠ 1} = ({1} : Set ℝ) := by ext t; simp
    rw [hs]
    exact measure_singleton 1
  have he : (fun t ↦ ENNReal.ofReal (isolatedZeroDensity t)) =ᵐ[volume] r := by
    filter_upwards [hn] with t ht
    have hmem : t ∉ ({1} : Set ℝ) := by simpa only [Set.mem_singleton_iff] using ht
    simp only [r, ite_eq_right hmem]
  refine ⟨r, hm.aemeasurable, isolated_density_law.trans (withDensity_congr_ae he), ?_⟩
  intro t
  apply ENNReal.ofReal_pos.mpr
  by_cases ht : t ∈ ({1} : Set ℝ)
  · rw [ite_eq_left ht]
    linarith [isolated_density_nonneg t]
  · rw [ite_eq_right ht]
    exact isolated_density_pos (by simpa only [Set.mem_singleton_iff] using ht)

/-- The actual independent index kernel used by the isolated-zero geometry
client. Local actual-law model for Cattaneo, Jansson and Nagasawa (2020),
supplement MS(ii), p. 14. -/
noncomputable def isolatedZeroIndexKernel : Kernel E2 ℝ :=
  Kernel.const E2 isolatedZeroIndexLaw

/-- The isolated-zero index kernel is genuinely Markov because its actual
index law is a normalized probability. Local model-law ingredient for
Cattaneo, Jansson and Nagasawa (2020), supplement MS(ii), p. 14. -/
instance isMarkovKernel_isolatedZeroIndexKernel : IsMarkovKernel isolatedZeroIndexKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const E2 isolatedZeroIndexLaw))

/-- The observed binary law uses the new isolated-zero index probability,
uniform basis features and independent standard Cauchy errors. It is not
defined by a Gaussian covariance or borrowed Cauchy score formula. Local
MS geometry witness for Cattaneo, Jansson and Nagasawa (2020), pp. 2211-2212. -/
noncomputable def isolatedZeroObservedLaw : Measure ZMS :=
  observedLaw cauchyFeatureLaw isolatedZeroIndexKernel cauchyErrorKernel (0 : E2)

/-- Proper probability of the isolated-zero binary model follows from the
actual Markov latent construction and observed map. Local model-law
ingredient for Cattaneo, Jansson and Nagasawa (2020), Section 4.1, p. 2212. -/
instance isProbabilityMeasure_isolatedZeroObservedLaw :
    IsProbabilityMeasure isolatedZeroObservedLaw := by
  unfold isolatedZeroObservedLaw
  infer_instance

private theorem isolated_median :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ isolatedZeroIndexKernel),
      (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Iic 0) ∧
        (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Ici 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  have hz : μ {(0 : ℝ)} = 0 := by
    rw [show μ = volume.withDensity (cauchyPDF 0 1) from
      cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have h0 : cdf μ 0 = 1 / 2 := by
    simpa only [μ, Real.arctan_zero, zero_div, add_zero] using nn_cauchy_cdf 0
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


private noncomputable def isolated_signedDensity (t : ℝ) : ℝ :=
  (2 * Real.arctan t / Real.pi) * isolatedZeroDensity t

private noncomputable def isolated_primitive (t : ℝ) : ℝ :=
  ((Real.arctan t) ^ 2 - Real.arctan t +
    2 * Real.arctan t / (1 + t ^ 2) - t / (1 + t ^ 2)) / Real.pi ^ 2

private theorem isolated_response_formula (v : E2) (t : ℝ) :
    response cauchyErrorKernel (0 : E2) v t = 2 * Real.arctan t / Real.pi := by
  change 1 - 2 * cdf (cauchyMeasure 0 1) (-(t + ⟪v, (0 : E2)⟫)) = _
  rw [inner_zero_right, add_zero, nn_cauchy_cdf, Real.arctan_neg]
  ring

private theorem isolated_primitive_deriv (t : ℝ) :
    HasDerivAt isolated_primitive (isolated_signedDensity t) t := by
  have ha := Real.hasDerivAt_arctan' t
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_add 1 using 1 <;> norm_num
  have h := ((((ha.pow 2).sub ha).add ((ha.const_mul 2).div hd (by positivity))).sub
    ((hasDerivAt_id t).div hd (by positivity))).div_const (Real.pi ^ 2)
  convert h using 1
  · funext x
    simp only [isolated_primitive, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply,
      id_eq]
  · unfold isolated_signedDensity isolatedZeroDensity
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
    field_simp [Real.pi_ne_zero, ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    ring

private theorem isolated_primitive_smooth :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) isolated_primitive := by
  have ha : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) Real.arctan := Real.contDiff_arctan
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ 1 + t ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hm : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ 2 * Real.arctan t) :=
    contDiff_const.mul ha
  have hq : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ 2 * Real.arctan t / (1 + t ^ 2)) :=
    isolated_contDiff_div hm hd (fun t ↦ ne_of_gt (by positivity))
  have ht : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ t / (1 + t ^ 2)) :=
    isolated_contDiff_div contDiff_id hd (fun t ↦ ne_of_gt (by positivity))
  unfold isolated_primitive
  exact ((((ha.pow 2).sub ha).add hq).sub ht).div_const (Real.pi ^ 2)

private theorem isolated_primitive_atTop :
    Tendsto isolated_primitive atTop (𝓝 (1 / 4 - 1 / (2 * Real.pi))) := by
  have hNe : ∀ᶠ t : ℝ in atTop, t ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ ne_of_gt h
  obtain ⟨hden, hfrac⟩ := isolated_rational_limits tendsto_inv_atTop_zero hNe
  have ha := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hproduct : Tendsto (fun t : ℝ ↦ 2 * Real.arctan t / (1 + t ^ 2))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (ha.const_mul 2).mul hden
  have h := ((((ha.pow 2).sub ha).add hproduct).sub hfrac).div_const (Real.pi ^ 2)
  have he : (((Real.pi / 2) ^ 2 - Real.pi / 2 + 0 - 0) / Real.pi ^ 2) =
      (1 / 4 : ℝ) - 1 / (2 * Real.pi) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [show isolated_primitive = (fun t : ℝ ↦
    ((Real.arctan t) ^ 2 - Real.arctan t +
      2 * Real.arctan t / (1 + t ^ 2) - t / (1 + t ^ 2)) / Real.pi ^ 2) from rfl]
  simpa only [he] using h

private theorem isolated_signed_integrable : Integrable isolated_signedDensity := by
  have hfm : Measurable (Function.uncurry (fun _ : E2 ↦ isolatedZeroDensity)) :=
    isolated_density_smooth.continuous.measurable.comp measurable_snd
  have hden : ∀ᵐ v ∂cauchyFeatureLaw, isolatedZeroIndexKernel v =
      volume.withDensity (fun t ↦ ENNReal.ofReal (isolatedZeroDensity t)) :=
    ae_of_all _ fun _ ↦ isolated_density_law
  have hi := ae_integrable_response_density cauchyFeatureLaw isolatedZeroIndexKernel
    cauchyErrorKernel (0 : E2) hfm (fun _ ↦ isolated_density_nonneg) hden
  obtain ⟨v, hv⟩ := hi.exists
  have he : (fun t ↦ response cauchyErrorKernel (0 : E2) v t * isolatedZeroDensity t) =
      isolated_signedDensity := by
    funext t
    rw [isolated_response_formula]
    rfl
  rw [he] at hv
  exact hv.1

private theorem isolated_signed_law :
    HasSignedIndexDensity isolatedZeroObservedLaw (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun _ t ↦ isolated_signedDensity t) := by
  have hfm : Measurable (Function.uncurry (fun _ : E2 ↦ isolatedZeroDensity)) :=
    isolated_density_smooth.continuous.measurable.comp measurable_snd
  have hs := hasSignedIndexDensity_of_errorKernel cauchyFeatureLaw isolatedZeroIndexKernel
    cauchyErrorKernel (0 : E2) hfm (ae_of_all _ fun _ ↦ isolated_density_nonneg)
    (ae_of_all _ fun _ ↦ isolated_density_law)
    (ae_of_all _ fun _ _ ↦ nn_cauchy_contDiff.continuous)
  have he : (fun v t ↦ response cauchyErrorKernel (0 : E2) v t * isolatedZeroDensity t) =
      fun _ t ↦ isolated_signedDensity t := by
    funext v t
    rw [isolated_response_formula]
    rfl
  rw [he] at hs
  exact hs

private theorem isolated_tail_integral (a : ℝ) :
    (∫ t in Ioi (-a), isolated_signedDensity t) =
      1 / 4 - 1 / (2 * Real.pi) - isolated_primitive (-a) := by
  exact integral_Ioi_of_hasDerivAt_of_tendsto (a := -a)
    isolated_primitive_smooth.continuous.continuousWithinAt
    (fun t _ ↦ isolated_primitive_deriv t) isolated_signed_integrable.integrableOn
    isolated_primitive_atTop

private theorem isolated_population_formula (b : E2) :
    (∫ z, msCritVec b z ∂isolatedZeroObservedLaw) = 1 / 4 - 1 / (2 * Real.pi) -
      (isolated_primitive (-⟪msVecBasis 0, b⟫) +
        isolated_primitive (-⟪msVecBasis 1, b⟫)) / 2 := by
  rw [msCritVec_eq_indexCrit]
  have hκm : Measurable (fun p : E2 × ℝ ↦ isolated_signedDensity p.2) := by
    have ha : Continuous (fun t : ℝ ↦ 2 * Real.arctan t / Real.pi) :=
      (continuous_const.mul Real.continuous_arctan).div_const Real.pi
    have hs : Continuous isolated_signedDensity := by
      unfold isolated_signedDensity
      exact ha.mul isolated_density_smooth.continuous
    simpa only [Function.comp_def] using hs.measurable.comp
      (measurable_snd : Measurable (Prod.snd : E2 × ℝ → ℝ))
  have hm := integral_indexCrit_eq isolated_signed_law
    (measurable_snd.comp measurable_snd : Measurable (fun z : ZMS ↦ z.2.2)) hκm b
  have hQ : isolatedZeroObservedLaw.map (fun z : ZMS ↦ z.2.2) = cauchyFeatureLaw :=
    observedLaw_feature_map _ _ _ _
  rw [hQ] at hm
  rw [hm]
  have he : (fun v : E2 ↦ indexTail (fun _ t ↦ isolated_signedDensity t) v ⟪v, b⟫) =
      fun v ↦ 1 / 4 - 1 / (2 * Real.pi) - isolated_primitive (-⟪v, b⟫) := by
    funext v
    exact isolated_tail_integral ⟪v, b⟫
  rw [he, cauchyFeatureLaw, integral_unifLaw]
  simp only [Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
  ring

private theorem isolated_population_smooth :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ ∫ z, msCritVec b z ∂isolatedZeroObservedLaw)
      := by
  rw [show (fun b : E2 ↦ ∫ z, msCritVec b z ∂isolatedZeroObservedLaw) =
      (fun b : E2 ↦ 1 / 4 - 1 / (2 * Real.pi) -
        (isolated_primitive (-⟪msVecBasis 0, b⟫) +
          isolated_primitive (-⟪msVecBasis 1, b⟫)) / 2) from funext isolated_population_formula]
  have h0 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ isolated_primitive (-⟪msVecBasis 0,
    b⟫)) :=
    isolated_primitive_smooth.comp (contDiff_const.inner ℝ contDiff_id).neg
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ isolated_primitive (-⟪msVecBasis 1,
    b⟫)) :=
    isolated_primitive_smooth.comp (contDiff_const.inner ℝ contDiff_id).neg
  exact contDiff_const.sub ((h0.add h1).div_const 2)

private theorem isolated_index_inputs :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cdf (isolatedZeroIndexKernel v)) ∧
      ∀ t, deriv (cdf (isolatedZeroIndexKernel v)) t ≤ 2 / Real.pi := by
  apply ae_of_all
  intro v
  change ContDiff ℝ 1 (cdf isolatedZeroIndexLaw) ∧ _
  refine ⟨isolated_actual_cdf_C1, fun t ↦ ?_⟩
  change deriv (cdf isolatedZeroIndexLaw) t ≤ 2 / Real.pi
  rw [isolated_actual_deriv]
  exact isolated_density_bound t

private theorem isolated_index_RN :
    ∀ᵐ v ∂cauchyFeatureLaw, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      isolatedZeroIndexKernel v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0 := by
  obtain ⟨r, hr, he, hpos⟩ := isolated_positive_RN
  exact ae_of_all _ fun _ ↦ ⟨r, hr, he, ae_of_all _ fun t ↦ (hpos t).ne'⟩

private theorem isolated_source_H :
    sourceCurvature cauchyFeatureLaw isolatedZeroIndexKernel cauchyPopulationCDF (0 : E2) =
      (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
  have he : ∀ v : E2, deriv (cdf (isolatedZeroIndexKernel v)) 0 =
      deriv (cdf (cauchyIndexKernel v)) 0 := by
    intro v
    change deriv (cdf isolatedZeroIndexLaw) 0 = deriv (cdf (cauchyMeasure 0 1)) 0
    rw [isolated_actual_deriv, (nn_cauchy_deriv 0).deriv]
    norm_num [isolatedZeroDensity, Real.pi_ne_zero]
  have hEq : sourceCurvature cauchyFeatureLaw isolatedZeroIndexKernel cauchyPopulationCDF
      (0 : E2) = sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF 0 := by
    unfold sourceCurvature indexHess
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ by
      simp only [inner_zero_right, neg_zero]
      rw [he v]
  exact hEq.trans sourceCurvature_cauchy

private theorem isolated_source_PD (s : E2) (hs : s ≠ 0) :
    0 < sourceCurvature cauchyFeatureLaw isolatedZeroIndexKernel cauchyPopulationCDF 0 s s := by
  rw [isolated_source_H]
  change 0 < (Real.pi ^ 2)⁻¹ * ⟪s, s⟫
  exact mul_pos (inv_pos.mpr (pow_pos Real.pi_pos 2)) (real_inner_self_pos.mpr hs)

private theorem isolated_law_not_standardCauchy : isolatedZeroIndexLaw ≠ cauchyMeasure 0 1 := by
  intro he
  have h0 := cdf_isolatedZeroIndexLaw 0
  rw [he, nn_cauchy_cdf] at h0
  norm_num [isolatedZeroCDF] at h0

/-- A genuine isolated-zero index probability, positive-everywhere RN
repair and actual binary model discharge the NEW same-law geometry frontend.
Canonical normalization, ALL-threshold identities, the SAME positive source
HMS and actual population C2 are derived from that model, not supplied as
outcomes or borrowed from another index law. This local version/geometry
witness concerns Cattaneo, Jansson and Nagasawa (2020), MS(ii)/(iv) and
Corollary MS, supplement pp. 14-17. It supplies no new-model procedure limit. -/
theorem exists_isolatedZero_source_geometry :
    IsProbabilityMeasure isolatedZeroIndexLaw ∧
    IsProbabilityMeasure isolatedZeroObservedLaw ∧
    (∀ t, cdf isolatedZeroIndexLaw t = isolatedZeroCDF t) ∧
    (∀ t, deriv (cdf isolatedZeroIndexLaw) t = isolatedZeroDensity t) ∧
    ContDiff ℝ 1 (cdf isolatedZeroIndexLaw) ∧
    (∀ t, 0 ≤ isolatedZeroDensity t ∧ isolatedZeroDensity t ≤ 2 / Real.pi) ∧
    isolatedZeroDensity 1 = 0 ∧ isolatedZeroDensity 0 = Real.pi⁻¹ ∧
    (¬∀ t, 0 < deriv (cdf isolatedZeroIndexLaw) t) ∧
    Integrable isolatedZeroDensity ∧ (∫ t, isolatedZeroDensity t) = 1 ∧
    (∫⁻ t, ENNReal.ofReal (isolatedZeroDensity t)) = 1 ∧
    (∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      isolatedZeroIndexLaw = volume.withDensity r ∧ ∀ t, 0 < r t) ∧
    isolatedZeroIndexLaw ≠ cauchyMeasure 0 1 ∧
    sourceCurvature cauchyFeatureLaw isolatedZeroIndexKernel cauchyPopulationCDF (0 : E2) =
      (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun b : E2 ↦ ∫ z, msCritVec b z ∂isolatedZeroObservedLaw) ∧
    let P := observedLaw cauchyFeatureLaw isolatedZeroIndexKernel cauchyErrorKernel (0 : E2)
    let M := fun θ : E2 ↦ ∫ z, msCritVec θ z ∂P
    let H := sourceCurvature cauchyFeatureLaw isolatedZeroIndexKernel cauchyPopulationCDF (0 : E2)
    ∃ kh : Kernel (E2 × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw cauchyFeatureLaw isolatedZeroIndexKernel kh (0 : E2) = P ∧ kh =ᵐ[cauchyFeatureLaw
        ⊗ₘ isolatedZeroIndexKernel] cauchyErrorKernel ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ u t, cdf (kh (v, t)) u = cauchyPopulationCDF v (u, t)) ∧
      latentLaw cauchyFeatureLaw isolatedZeroIndexKernel kh = latentLaw cauchyFeatureLaw
        isolatedZeroIndexKernel cauchyErrorKernel ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, cdf (kh (v, t)) 0 = 1 / 2) ∧
      ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ v t, 0 ≤ f v t ∧ f v t ≤ (2 / Real.pi)) ∧
        (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (isolatedZeroIndexKernel v)) t) ∧
        (∀ᵐ v ∂cauchyFeatureLaw, isolatedZeroIndexKernel v = volume.withDensity (fun t ↦
          ENNReal.ofReal (f v t))) ∧
        (∀ᵐ v ∂cauchyFeatureLaw, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂cauchyFeatureLaw, d v = 2 * fderiv ℝ (cauchyPopulationCDF v) (0, -⟪v, (0 : E2)⟫) (1,
          0)) ∧
        HasMsCondDensity P f ∧
        (∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, (0 : E2)⟫)) ∧
        Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖) P ∧
        Integrable (fun v ↦ (-(d v * f v (-⟪v, (0 : E2)⟫))) • innerRankOne v) cauchyFeatureLaw ∧
        populationCurvature cauchyFeatureLaw f d (0 : E2) = H ∧
        let DM := fderiv ℝ M
        let D2M := fderiv ℝ DM
        (∀ θ ∈ ball (0 : E2) (1 : ℝ), HasFDerivAt M (DM θ) θ) ∧
        (∀ θ ∈ ball (0 : E2) (1 : ℝ), HasFDerivAt DM (D2M θ) θ) ∧
        ContinuousAt D2M (0 : E2) ∧ -D2M (0 : E2) = H ∧ DM (0 : E2) = 0 ∧
        (∀ s : E2, s ≠ 0 → D2M (0 : E2) s s < 0) ∧
        (∀ θ, θ ≠ (0 : E2) → M θ < M (0 : E2)) ∧
        (∀ Θ : Set E2, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - (0 : E2)‖ → M θ ≤ M (0 : E2) - gap)  := by
  have hB : 0 ≤ 2 / Real.pi := by positivity
  have hCu : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hη : (0 : ℝ) < 1 := by norm_num
  have hAgree : ∀ q : ℚ,
      ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ isolatedZeroIndexKernel),
        cauchyPopulationCDF p.1 (q, p.2) = cdf (cauchyErrorKernel p) q := by
    intro q
    exact ae_of_all _ fun p ↦ congrFun (nn_cauchy_source_field p.1) ((q : ℝ), p.2)
  have hC2 : ContDiffOn ℝ 2
      (fun b : E2 ↦ ∫ z, msCritVec b z ∂isolatedZeroObservedLaw) (ball (0 : E2) 1) :=
    (isolated_population_smooth.of_le (show (2 : WithTop ℕ∞) ≤
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
  have hGeometry := exists_nonnegative_populationC2_callbacks
    cauchyFeatureLaw isolatedZeroIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
    hB hCu le_rfl hη isolated_index_inputs isolated_index_RN nn_cauchy_source_inputs.1
    hAgree isolated_median nn_cauchy_feature_M2 isolated_source_PD hC2
  have hZero : isolatedZeroDensity 1 = 0 := by norm_num [isolatedZeroDensity]
  have hAt0 : isolatedZeroDensity 0 = Real.pi⁻¹ := by norm_num [isolatedZeroDensity, one_div]
  have hNot : ¬∀ t, 0 < deriv (cdf isolatedZeroIndexLaw) t := by
    intro h
    have h1 := h 1
    rw [isolated_actual_deriv, hZero] at h1
    exact (lt_irrefl (0 : ℝ)) h1
  obtain ⟨hi, hI, hL⟩ := isolated_proper_density
  exact ⟨inferInstance, inferInstance, cdf_isolatedZeroIndexLaw, isolated_actual_deriv,
    isolated_actual_cdf_C1, fun t ↦ ⟨isolated_density_nonneg t, isolated_density_bound t⟩,
    hZero, hAt0, hNot, hi, hI, hL, isolated_positive_RN, isolated_law_not_standardCauchy,
    isolated_source_H, isolated_population_smooth, hGeometry⟩

end IsolatedZeroClient

end EmpiricalProcess.CubeRoot.PopulationC2BootstrapNonnegativeCDF
