/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootKernelSourceMean
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual conditional-error kernels and maximum-score source primitives

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212,
and supplement Condition MS, pp. 14–18. The latent probability law is the
ACTUAL composition of index and error Markov kernels; the binary response
uses the original threshold with greater-than-or-equal comparison. The CDF
is the ACTUAL selected kernel CDF. Smoothness of a separate merely AE-equal
CDF version is not automatically smoothness of an arbitrary conditional kernel.
No signed-law, median-line, derivative measurability or curvature conclusion
is supplied as a new hypothesis. No index/error moment is required for bounded
tests. Full global MS identification, estimator rate, GP, CMS and optimality
are not claimed by these primitive-law bridges.
-/

namespace EmpiricalProcess.CubeRoot.MSPrimitive

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

section CDF

variable {A : Type*} [MeasurableSpace A]

/-- The actual probability-kernel CDF, with the usual CLOSED lower tail.
CJN (2020), supplement Condition MS(i), p. 14. -/
noncomputable def kernelCDF (k : Kernel A ℝ) (a : A) (u : ℝ) : ℝ := cdf (k a) u

/-- Joint variable-threshold measurability is derived from the actual kernel
and a measurable comparison indicator, not assumed as a smooth-version field. -/
theorem measurable_kernelCDF (k : Kernel A ℝ) [IsMarkovKernel k] :
    Measurable (fun p : A × ℝ ↦ kernelCDF k p.1 p.2) := by
  let kp : Kernel (A × ℝ) ℝ := k.comap Prod.fst measurable_fst
  have hI : Measurable (fun q : (A × ℝ) × ℝ ↦
      ({p : (A × ℝ) × ℝ | p.2 ≤ p.1.2}).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) :=
    measurable_const.indicator (measurableSet_le measurable_snd
      (measurable_snd.comp measurable_fst))
  have hm := hI.lintegral_kernel_prod_right' (κ := kp)
  have he : (fun p : A × ℝ ↦ ∫⁻ u,
      ({q : (A × ℝ) × ℝ | q.2 ≤ q.1.2}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, u)
        ∂kp p) = fun p : A × ℝ ↦ k p.1 (Iic p.2) := by
    funext p
    change (∫⁻ u, (Iic p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂k p.1) = _
    exact lintegral_indicator_one measurableSet_Iic
  rw [he] at hm
  simpa only [kernelCDF, cdf_eq_real, measureReal_def] using hm.ennreal_toReal

private theorem singleton_eq_zero_of_continuous_cdf (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hc : Continuous (cdf μ)) (u : ℝ) : μ {u} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton]
  rw [hc.continuousAt.continuousWithinAt.leftLim_eq]
  simp only [sub_self, ENNReal.ofReal_zero]

end CDF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual joint latent law of feature, index and error. -/
noncomputable def latentLaw (Q : Measure E) (eta : Kernel E ℝ)
    (k : Kernel (E × ℝ) ℝ) : Measure ((E × ℝ) × ℝ) := (Q ⊗ₘ eta) ⊗ₘ k

/-- The actual original response map with the greater-than-or-equal threshold. -/
noncomputable def observed (θ0 : E) (p : (E × ℝ) × ℝ) : Bool × ℝ × E :=
  (if 0 ≤ p.1.2 + ⟪p.1.1, θ0⟫ + p.2 then true else false, p.1.2, p.1.1)

/-- Measurability of the actual binary pushforward map. -/
theorem measurable_observed (θ0 : E) : Measurable (observed θ0) := by
  have hi : Measurable fun p : (E × ℝ) × ℝ ↦ p.1.2 + ⟪p.1.1, θ0⟫ + p.2 :=
    ((measurable_snd.comp measurable_fst).add
      ((continuous_fst.comp continuous_fst).inner continuous_const).measurable).add measurable_snd
  exact (Measurable.ite (measurableSet_le measurable_const hi) measurable_const
    measurable_const).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))

/-- The observed maximum-score law is an actual measurable image of the latent law. -/
noncomputable def observedLaw (Q : Measure E) (eta : Kernel E ℝ)
    (k : Kernel (E × ℝ) ℝ) (θ0 : E) : Measure (Bool × ℝ × E) :=
  (latentLaw Q eta k).map (observed θ0)

instance isProbabilityMeasure_latentLaw (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] : IsProbabilityMeasure (latentLaw Q eta k) :=
  inferInstanceAs (IsProbabilityMeasure ((Q ⊗ₘ eta) ⊗ₘ k))

instance isProbabilityMeasure_observedLaw (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) : IsProbabilityMeasure (observedLaw Q eta k θ0) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observed θ0).aemeasurable).2 inferInstance

/-- The feature-index marginal is the actual first compProd, including arbitrary
error kernels. No response probability or moment conclusion is assumed. -/
theorem observedLaw_feature_index_map (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) :
    (observedLaw Q eta k θ0).map (fun z : Bool × ℝ × E ↦ (z.2.2, z.2.1)) = Q ⊗ₘ eta := by
  have hm : Measurable (fun z : Bool × ℝ × E ↦ (z.2.2, z.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  rw [observedLaw, Measure.map_map hm (measurable_observed θ0)]
  change ((Q ⊗ₘ eta) ⊗ₘ k).fst = _
  exact Measure.fst_compProd _ _

/-- The actual observed feature law is exactly Q; this transfers feature moments
without any unneeded index or error moment assumption. -/
theorem observedLaw_feature_map (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) :
    (observedLaw Q eta k θ0).map (fun z : Bool × ℝ × E ↦ z.2.2) = Q := by
  have h := observedLaw_feature_index_map Q eta k θ0
  have h' := congrArg (fun μ : Measure (E × ℝ) ↦ μ.fst) h
  rw [Measure.fst_compProd] at h'
  change ((observedLaw Q eta k θ0).map (fun z : Bool × ℝ × E ↦ (z.2.2, z.2.1))).map
    Prod.fst = Q at h'
  have hm : Measurable (fun z : Bool × ℝ × E ↦ (z.2.2, z.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  rw [Measure.map_map measurable_fst hm] at h'
  simpa only [Function.comp_def] using h'

/-- The CDF-based response field. It equals the actual greater-than-or-equal
threshold response mean on continuous-CDF (hence atomless) fibres, as proved
by `integrable_sign_and_integral_response`. Arbitrary atomic fibres need not
have this equality. -/
noncomputable def response (k : Kernel (E × ℝ) ℝ) (θ0 : E) (v : E) (t : ℝ) : ℝ :=
  1 - 2 * kernelCDF k (v, t) (-(t + ⟪v, θ0⟫))

/-- Joint response measurability follows from the actual variable-threshold CDF. -/
theorem measurable_response (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k] (θ0 : E) :
    Measurable (Function.uncurry (response k θ0)) :=
  measurable_const.sub (measurable_const.mul ((measurable_kernelCDF k).comp
    (measurable_id.prodMk (measurable_snd.add
      (continuous_fst.inner continuous_const).measurable).neg)))

omit [BorelSpace E] in
private theorem abs_response_le_one (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 v : E) (t : ℝ) : |response k θ0 v t| ≤ 1 := by
  have hl := cdf_nonneg (k (v, t)) (-(t + ⟪v, θ0⟫))
  have hu := cdf_le_one (k (v, t)) (-(t + ⟪v, θ0⟫))
  rw [response, kernelCDF, abs_le]
  constructor <;> linarith

private theorem abs_boolSign_eq_one (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Proper response integration comes BEFORE its numerical CDF formula.
CDF continuity removes the threshold atom before strict Iio is replaced by Iic. -/
theorem integrable_sign_and_integral_response (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 v : E) (t : ℝ) (hc : Continuous (cdf (k (v, t)))) :
    Integrable (fun u ↦ boolSign (observed θ0 ((v, t), u)).1) (k (v, t)) ∧
      (∫ u, boolSign (observed θ0 ((v, t), u)).1 ∂k (v, t)) = response k θ0 v t := by
  let μ := k (v, t)
  let c := -(t + ⟪v, θ0⟫)
  have hm : Measurable fun u ↦ boolSign (observed θ0 ((v, t), u)).1 :=
    (measurable_of_countable boolSign).comp
      (measurable_fst.comp ((measurable_observed θ0).comp (measurable_const.prodMk measurable_id)))
  have hi : Integrable (fun u ↦ boolSign (observed θ0 ((v, t), u)).1) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_boolSign_eq_one])
  refine ⟨hi, ?_⟩
  have hz : μ {c} = 0 := singleton_eq_zero_of_continuous_cdf μ hc c
  have hmass : μ.real (Iio c) = cdf μ c := by
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic' hz)]
    exact (cdf_eq_real μ c).symm
  have he : (fun u ↦ boolSign (observed θ0 ((v, t), u)).1) =
      fun u ↦ (1 : ℝ) - 2 * (Iio c).indicator (fun _ ↦ (1 : ℝ)) u := by
    funext u
    by_cases hu : u < c
    · have hn : ¬0 ≤ t + ⟪v, θ0⟫ + u := by dsimp only [c] at hu; linarith
      norm_num [observed, hn, boolSign, Set.indicator, hu]
    · have hp : 0 ≤ t + ⟪v, θ0⟫ + u := by dsimp only [c] at hu; linarith
      norm_num [observed, hp, boolSign, Set.indicator, hu]
  have hJ : Integrable ((Iio c).indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Iio
  rw [he, integral_sub (integrable_const 1) (hJ.const_mul 2), integral_const_mul,
    integral_indicator_const (1 : ℝ) measurableSet_Iio]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hmass]
  rfl

/-- The actual index-kernel density identity yields the observed conditional
index density through its actual marginal, with no desired signed-law input. -/
theorem hasMsCondDensity_observedLaw (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f))
    (hden : ∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) :
    HasMsCondDensity (observedLaw Q eta k θ0) f := by
  intro g hg
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ (z.2.2, z.2.1))
      (observedLaw Q eta k θ0) (Q ⊗ₘ eta) :=
    ⟨(measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd),
      observedLaw_feature_index_map Q eta k θ0⟩
  have hfeat : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q :=
    ⟨measurable_snd.comp measurable_snd, observedLaw_feature_map Q eta k θ0⟩
  have hm : Measurable fun v ↦ ∫⁻ t, g (v, t) * ENNReal.ofReal (f v t) :=
    (hg.mul hfm.ennreal_ofReal).lintegral_prod_right'
  calc
    _ = ∫⁻ p, g p ∂(Q ⊗ₘ eta) := hmp.lintegral_comp hg
    _ = ∫⁻ v, ∫⁻ t, g (v, t) ∂eta v ∂Q := Measure.lintegral_compProd hg
    _ = ∫⁻ v, ∫⁻ t, g (v, t) * ENNReal.ofReal (f v t) ∂volume ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hden] with v hv
      have hfv : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f v t)) :=
        (hfm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      have hgv : Measurable (fun t : ℝ ↦ g (v, t)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      rw [hv, lintegral_withDensity_eq_lintegral_mul₀ hfv.aemeasurable hgv.aemeasurable]
      apply lintegral_congr
      intro t
      exact mul_comm _ _
    _ = _ := (hfeat.lintegral_comp hm).symm

private theorem proper_density_bounded_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f a : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hden : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (ham : Measurable a) (ha : ∀ t, |a t| ≤ 1) :
    Integrable (fun t ↦ a t * f t) ∧
      (∫ t, a t * f t) = ∫ t, a t ∂μ ∧ |∫ t, a t * f t| ≤ 1 := by
  have hi : Integrable a μ := Integrable.of_bound ham.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using ha t)
  have hi' : Integrable a (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) := hden ▸ hi
  have hp := (integrable_withDensity_iff_integrable_smul' hfm.ennreal_ofReal
    (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)).mp hi'
  have hip : Integrable (fun t ↦ a t * f t) := by
    simpa only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul, mul_comm] using hp
  have he : (∫ t, a t ∂μ) = ∫ t, a t * f t := by
    rw [hden, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      change (ENNReal.ofReal (f t)).toReal * a t = a t * f t
      rw [ENNReal.toReal_ofReal (hf0 t), mul_comm]
  refine ⟨hip, he.symm, ?_⟩
  rw [← he]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := a) (C := 1)
      (ae_of_all μ fun t ↦ by simpa only [Real.norm_eq_abs] using ha t))

/-- The ACTUAL signed density is derived from the binary latent law and its
selected continuous error-kernel CDF. Bounded real tests have proper integral
certificates before both real compProd/withDensity equalities. No moments of
index or error and no desired signed-law conclusion are assumed.
CJN (2020), Section 4.1, pp. 2211–2212 and supplement pp. 14–18. -/
theorem hasSignedIndexDensity_of_errorKernel (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ᵐ v ∂Q, ∀ t, 0 ≤ f v t)
    (hden : ∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)))
    (hcont : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (k (v, t)))) :
    HasSignedIndexDensity (observedLaw Q eta k θ0) (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun v t ↦ response k θ0 v t * f v t) := by
  intro g hg hgb
  let ν := Q ⊗ₘ eta
  let W : (E × ℝ) × ℝ → ℝ := fun p ↦
    boolSign (observed θ0 p).1 * g p.1
  have hWm : Measurable W :=
    ((measurable_of_countable boolSign).comp
      (measurable_fst.comp (measurable_observed θ0))).mul (hg.comp measurable_fst)
  have hWb : ∀ p, ‖W p‖ ≤ 1 := by
    intro p
    dsimp only [W]
    rw [Real.norm_eq_abs, abs_mul, abs_boolSign_eq_one, one_mul]
    exact hgb p.1
  have hWi : Integrable W (ν ⊗ₘ k) :=
    Integrable.of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ hWb)
  let Φ : E × ℝ → ℝ := fun p ↦ ∫ u, W (p, u) ∂k p
  have hΦm : Measurable Φ := hWm.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hΦi : Integrable Φ ν := Integrable.of_bound hΦm.aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (ae_of_all (k p) fun u ↦ hWb (p, u))))
  let J : E → ℝ := fun v ↦ ∫ t, g (v, t) * (response k θ0 v t * f v t)
  have hm := measurable_response k θ0
  have hJm : Measurable J :=
    (hg.mul (hm.mul hfm)).stronglyMeasurable.integral_prod_right.measurable
  have hJv : ∀ᵐ v ∂Q, (J v = ∫ t, response k θ0 v t * g (v, t) ∂eta v) ∧ |J v| ≤ 1 := by
    filter_upwards [hden, hf0] with v hv hf
    have ham : Measurable fun t ↦ response k θ0 v t * g (v, t) :=
      (hm.comp (measurable_const.prodMk measurable_id)).mul
        (hg.comp (measurable_const.prodMk measurable_id))
    have hab : ∀ t, |response k θ0 v t * g (v, t)| ≤ 1 := by
      intro t
      rw [abs_mul]
      exact (mul_le_mul (abs_response_le_one k θ0 v t) (hgb (v, t))
        (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    obtain ⟨hip, he, hb⟩ := proper_density_bounded_test (eta v)
      (hfm.comp (measurable_const.prodMk measurable_id)) hf hv ham hab
    have heJ : J v = ∫ t, (response k θ0 v t * g (v, t)) * f v t := by
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by ring
    exact ⟨heJ.trans he, by rw [heJ]; exact hb⟩
  have hJi : Integrable J Q := Integrable.of_bound hJm.aestronglyMeasurable 1
    (hJv.mono fun v hv ↦ by simpa only [Real.norm_eq_abs] using hv.2)
  have hfeat : (observedLaw Q eta k θ0).map (fun z : Bool × ℝ × E ↦ z.2.2) = Q :=
    observedLaw_feature_map Q eta k θ0
  have hJmap : AEStronglyMeasurable J
      ((observedLaw Q eta k θ0).map fun z : Bool × ℝ × E ↦ z.2.2) := by
    rw [hfeat]
    exact hJi.aestronglyMeasurable
  have hfeatm : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hright := integral_map hfeatm.aemeasurable hJmap
  rw [hfeat] at hright
  change (∫ z, boolSign z.1 * g (z.2.2, z.2.1) ∂observedLaw Q eta k θ0) =
    ∫ z, J z.2.2 ∂observedLaw Q eta k θ0
  rw [← hright]
  have hTest : Measurable (fun z : Bool × ℝ × E ↦ boolSign z.1 * g (z.2.2, z.2.1)) :=
    ((measurable_of_countable boolSign).comp measurable_fst).mul
      (hg.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  rw [observedLaw, integral_map (measurable_observed θ0).aemeasurable
    hTest.aestronglyMeasurable]
  change (∫ p, W p ∂(ν ⊗ₘ k)) = ∫ v, J v ∂Q
  rw [Measure.integral_compProd hWi]
  change (∫ p, Φ p ∂ν) = _
  rw [Measure.integral_compProd hΦi]
  apply integral_congr_ae
  filter_upwards [hcont, hJv] with v hv hJ
  rw [hJ.1]
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp only [Φ, W]
  rw [integral_mul_const, (integrable_sign_and_integral_response k θ0 v t (hv t)).2]

private theorem cdf_eq_half_of_median_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) (hl : (1 / 2 : ℝ≥0∞) ≤ μ (Iic 0))
    (hu : (1 / 2 : ℝ≥0∞) ≤ μ (Ici 0)) : cdf μ 0 = 1 / 2 := by
  have hz : μ {(0 : ℝ)} = 0 := singleton_eq_zero_of_continuous_cdf μ hc 0
  have he : μ.real (Iio 0) = μ.real (Iic 0) :=
    congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' hz))
  have hlr : (1 / 2 : ℝ) ≤ μ.real (Iic 0) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hl
    norm_num at h
    exact h
  have hur : (1 / 2 : ℝ) ≤ μ.real (Ici 0) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hu
    norm_num at h
    exact h
  have hs := probReal_add_probReal_compl (μ := μ) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio] at hs
  have hcdf := cdf_eq_real μ 0
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- Conditional median zero is required ONLY under the actual regressor law.
Positive actual index density and continuity upgrade the median line to ALL
index values under ONE full-feature quantifier. No uncountable null union is
used. CJN (2020), Section 4.1, p. 2211 and supplement Condition MS, pp. 14–15. -/
theorem ae_forall_kernelCDF_median_line (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f))
    (hden : ∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)))
    (hfpos : ∀ᵐ v ∂Q, ∀ t, 0 < f v t)
    (hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (k (v, t))))
    (hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ kernelCDF k (v, t) 0))
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0)) :
    ∀ᵐ v ∂Q, ∀ t, kernelCDF k (v, t) 0 = 1 / 2 := by
  have hmf := Measure.ae_ae_of_ae_compProd hmed
  filter_upwards [hden, hfpos, hcu, hct, hmf] with v hv hp hcu' hct' hm
  have hη : ∀ᵐ t ∂eta v, kernelCDF k (v, t) 0 = 1 / 2 :=
    hm.mono fun t ht ↦ cdf_eq_half_of_median_zero (k (v, t)) (hcu' t) ht.1 ht.2
  rw [hv] at hη
  have hvol : ∀ᵐ t ∂volume, kernelCDF k (v, t) 0 = 1 / 2 := by
    have hfv : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f v t)) :=
      (hfm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have h := (ae_withDensity_iff hfv).mp hη
    exact h.mono fun t ht ↦ ht (ENNReal.ofReal_pos.mpr (hp t)).ne'
  have he := Measure.eq_of_ae_eq hvol hct' continuous_const
  intro t
  exact congrFun he t

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem exists_full_measurable_feature_set {Q : Measure E}
    {p : E → Prop} (hp : ∀ᵐ v ∂Q, p v) :
    ∃ A : Set E, MeasurableSet A ∧ Q Aᶜ = 0 ∧ ∀ v ∈ A, p v := by
  have hn : Q {v | ¬p v} = 0 := by simpa only [ae_iff] using hp
  refine ⟨(toMeasurable Q {v | ¬p v})ᶜ,
    (measurableSet_toMeasurable Q _).compl, ?_, ?_⟩
  · simpa only [compl_compl, measure_toMeasurable] using hn
  · intro v hv
    by_contra hn'
    exact hv (subset_toMeasurable Q {v | ¬p v} hn')

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem exists_featurewise_measurable_version {Q : Measure E}
    {p : E → Prop} (hp : ∀ᵐ v ∂Q, p v) (g : E → ℝ → ℝ)
    (q : ℕ → E × ℝ → ℝ) (hqm : ∀ n, Measurable (q n))
    (hlim : ∀ v, p v → ∀ t, Tendsto (fun n ↦ q n (v, t)) atTop (𝓝 (g v t))) :
    ∃ (A : Set E) (gh : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      (∀ v ∈ A, p v) ∧ Measurable (Function.uncurry gh) ∧
      (∀ v ∈ A, ∀ t, gh v t = g v t) ∧ (∀ v ∉ A, ∀ t, gh v t = 0) := by
  classical
  obtain ⟨A, hA, hAQ, hAp⟩ := exists_full_measurable_feature_set hp
  let gh : E → ℝ → ℝ := fun v t ↦ if v ∈ A then g v t else 0
  let qh : ℕ → E × ℝ → ℝ := fun n z ↦ if z.1 ∈ A then q n z else 0
  have hqhm : ∀ n, Measurable (qh n) := fun n ↦
    Measurable.ite (hA.preimage measurable_fst) (hqm n) measurable_const
  have hgh : Measurable (Function.uncurry gh) := by
    apply measurable_of_tendsto_metrizable hqhm
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z.1 ∈ A
    · simpa only [qh, gh, Function.uncurry_def, hz, ite_true] using
        hlim z.1 (hAp z.1 hz) z.2
    · simpa only [qh, gh, Function.uncurry_def, hz, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  refine ⟨A, gh, hA, hAQ, hAp, hgh, ?_, ?_⟩
  · intro v hv t
    change (if v ∈ A then g v t else 0) = g v t
    exact ite_eq_left hv
  · intro v hv t
    change (if v ∈ A then g v t else 0) = 0
    exact ite_eq_right hv

private theorem tendsto_forward_quotient {F : ℝ → ℝ} {D t : ℝ}
    (h : HasDerivAt F D t) :
    Tendsto (fun n : ℕ ↦ (F (t + 1 / ((n : ℝ) + 1)) - F t) /
      (1 / ((n : ℝ) + 1))) atTop (𝓝 D) := by
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity)
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    h.tendsto_slope_zero_right.comp hδ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- A jointly measurable version of the ACTUAL selected index density is
DERIVED from actual-CDF forward quotients on a full measurable FEATURE set.
Equality is retained for ALL t there, including a data-dependent boundary;
only bad features receive the zero density version. The actual density-kernel
identity is a primitive law field, not asserted to follow from C1 alone here.
No product-AE repair or derivative-measurability input is used.
CJN (2020), supplement Condition MS(ii), p. 14. -/
theorem exists_measurable_indexDensity (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ v ∉ A, ∀ t, f v t = 0) ∧ (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, 0 < f v t) ∧ (∀ᵐ v ∂Q, Continuous (f v)) := by
  let q : ℕ → E × ℝ → ℝ := fun n z ↦
    (kernelCDF eta z.1 (z.2 + 1 / ((n : ℝ) + 1)) - kernelCDF eta z.1 z.2) /
      (1 / ((n : ℝ) + 1))
  have hqm : ∀ n, Measurable (q n) := fun n ↦
    (((measurable_kernelCDF eta).comp (measurable_fst.prodMk
      (measurable_snd.add_const (1 / ((n : ℝ) + 1))))).sub
        (measurable_kernelCDF eta)).div_const _
  obtain ⟨A, f, hA, hAQ, hAp, hfm, heq, hzero⟩ :=
    exists_featurewise_measurable_version hreg (fun v t ↦ deriv (cdf (eta v)) t) q hqm
      (fun v hv t ↦ by
        have hd : HasDerivAt (cdf (eta v)) (deriv (cdf (eta v)) t) t :=
          ((hv.1.differentiable (by norm_num)) t).hasDerivAt
        simpa only [q, kernelCDF] using tendsto_forward_quotient hd)
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  refine ⟨A, f, hA, hAQ, hfm, heq, hzero, ?_, ?_, ?_, ?_⟩
  · intro v t
    by_cases hv : v ∈ A
    · rw [heq v hv t]
      exact ⟨((hAp v hv).2.2 t).1.le, ((hAp v hv).2.2 t).2⟩
    · rw [hzero v hv t]
      exact ⟨le_rfl, hB⟩
  · filter_upwards [hAae] with v hv
    have he : f v = fun t ↦ deriv (cdf (eta v)) t := funext (heq v hv)
    simpa only [he] using (hAp v hv).2.1
  · filter_upwards [hAae] with v hv
    intro t
    rw [heq v hv t]
    exact ((hAp v hv).2.2 t).1
  · filter_upwards [hAae] with v hv
    rw [show f v = deriv (cdf (eta v)) from funext (heq v hv)]
    exact (hAp v hv).1.continuous_deriv_one

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- The ACTUAL selected error-kernel CDF, in source (u,t) order. -/
noncomputable def errorCDF (k : Kernel (E × ℝ) ℝ) (v : E) (p : ℝ × ℝ) : ℝ :=
  kernelCDF k (v, p.2) p.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem hasDerivAt_errorCDF_left (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (hF : ContDiff ℝ 1 (errorCDF k v)) (u t : ℝ) :
    HasDerivAt (fun x ↦ errorCDF k v (x, t))
      (fderiv ℝ (errorCDF k v) (u, t) (1, 0)) u := by
  have hD := ((hF.differentiable (by norm_num)) (u, t)).hasFDerivAt
  exact hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

private theorem measurable_boundary_quotient (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) (n : ℕ) :
    Measurable (fun v : E ↦
      2 * (kernelCDF k (v, -⟪v, θ0⟫) (1 / ((n : ℝ) + 1)) -
        kernelCDF k (v, -⟪v, θ0⟫) 0) / (1 / ((n : ℝ) + 1))) := by
  have ha : Measurable (fun v : E ↦ (v, -⟪v, θ0⟫)) :=
    measurable_id.prodMk (continuous_id.inner continuous_const).neg.measurable
  have h1 : Measurable (fun v : E ↦
      kernelCDF k (v, -⟪v, θ0⟫) (1 / ((n : ℝ) + 1))) :=
    (measurable_kernelCDF k).comp (ha.prodMk measurable_const)
  have h0k : Measurable (fun p : E × ℝ ↦ k p (Iic (0 : ℝ))) :=
    Kernel.measurable_coe k measurableSet_Iic
  have h0 : Measurable (fun v : E ↦ kernelCDF k (v, -⟪v, θ0⟫) 0) := by
    simpa only [kernelCDF, cdf_eq_real, measureReal_def, Function.comp_def] using
      h0k.ennreal_toReal.comp ha
  exact (measurable_const.mul (h1.sub h0)).div_const _

/-- A measurable version of the actual error-CDF boundary slope is DERIVED
from forward quotients. Only selected actual CDF C1 is assumed on full feature
fibres; derivative measurability is not an input. CJN supplement pp. 14–18. -/
theorem exists_measurable_responseSlope (Q : Measure E) [IsProbabilityMeasure Q]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k] (θ0 : E)
    (hC1 : ∀ᵐ v ∂Q, ContDiff ℝ 1 (errorCDF k v)) :
    ∃ d : E → ℝ, Measurable d ∧ ∀ᵐ v ∂Q,
      d v = 2 * fderiv ℝ (errorCDF k v) (0, -⟪v, θ0⟫) (1, 0) := by
  let a : E → ℝ := fun v ↦ -⟪v, θ0⟫
  let d0 : E → ℝ := fun v ↦ 2 * fderiv ℝ (errorCDF k v) (0, a v) (1, 0)
  let q : ℕ → E → ℝ := fun n v ↦
    2 * (kernelCDF k (v, a v) (1 / ((n : ℝ) + 1)) - kernelCDF k (v, a v) 0) /
      (1 / ((n : ℝ) + 1))
  have hqm : ∀ n, Measurable (q n) := by
    intro n
    change Measurable (fun v : E ↦
      2 * (kernelCDF k (v, -⟪v, θ0⟫) (1 / ((n : ℝ) + 1)) -
        kernelCDF k (v, -⟪v, θ0⟫) 0) / (1 / ((n : ℝ) + 1)))
    exact measurable_boundary_quotient k θ0 n
  have hlim : ∀ᵐ v ∂Q, Tendsto (fun n ↦ q n v) atTop (𝓝 (d0 v)) := by
    filter_upwards [hC1] with v hv
    have hU := hasDerivAt_errorCDF_left k v hv 0 (a v)
    have h := (tendsto_forward_quotient hU).const_mul (2 : ℝ)
    simpa only [q, d0, errorCDF, zero_add, div_eq_mul_inv, mul_assoc] using h
  have hd : AEMeasurable d0 Q :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hqm n).aemeasurable) hlim
  refine ⟨hd.mk d0, hd.measurable_mk, ?_⟩
  exact hd.ae_eq_mk.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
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

omit [BorelSpace E] in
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

/-- Existing source-rate sufficient primitives are DERIVED from the actual
selected conditional kernels. Median zero is only under the actual regressor
law; measurable f/d versions, ALL-t median and response increment are outputs.
The index density identity is an explicit primitive law field. This is not a
full global MS identification/rate/GP record. CJN supplement pp. 14–18. -/
theorem exists_source_response_primitives (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hError : ∀ᵐ v ∂Q, ContDiff ℝ 1 (errorCDF k v) ∧
      ∀ p : ℝ × ℝ, |fderiv ℝ (errorCDF k v) p (1, 0)| ≤ Cu ∧
        |fderiv ℝ (errorCDF k v) p (0, 1)| ≤ Ct)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hM6 : Integrable (fun v : E ↦ ‖v‖ ^ 6) Q) :
    let P := observedLaw Q eta k θ0
    ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
      Measurable (Function.uncurry (response k θ0)) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧ 0 ≤ 2 * (Cu + Ct) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (errorCDF k v) (0, -⟪v, θ0⟫) (1, 0)) ∧
      HasMsCondDensity P f ∧
      HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (fun v t ↦ response k θ0 v t * f v t) ∧
      (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, 0 < f v t) ∧
      (∀ v t, |response k θ0 v t * f v t| ≤ B) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        response k θ0 v (-⟪v, θ0⟫) = 0) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        HasDerivAt (response k θ0 v) (d v) (-⟪v, θ0⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        ContinuousAt (f v) (-⟪v, θ0⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), ∀ t,
        |response k θ0 v t - response k θ0 v (-⟪v, θ0⟫)| ≤
          2 * (Cu + Ct) * |t + ⟪v, θ0⟫|) ∧
      Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P := by
  dsimp only
  simp only [observedLaw_feature_map]
  obtain ⟨A, f, hA, hAQ, hfm, heq, hzero, hfb, hden, hfpos, hfcont⟩ :=
    exists_measurable_indexDensity Q eta hB hIndex
  obtain ⟨d, hdm, hdeq⟩ :=
    exists_measurable_responseSlope Q k θ0 (hError.mono fun v hv ↦ hv.1)
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  have hfcanon : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t :=
    hAae.mono fun v hv ↦ heq v hv
  have hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (k (v, t))) := by
    filter_upwards [hError] with v hv t
    change Continuous (fun u : ℝ ↦ errorCDF k v (u, t))
    exact hv.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ kernelCDF k (v, t) 0) := by
    filter_upwards [hError] with v hv
    change Continuous (fun t : ℝ ↦ errorCDF k v (0, t))
    exact hv.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hline := ae_forall_kernelCDF_median_line Q eta k hfm hden hfpos hcu hct hmed
  have hsign := hasSignedIndexDensity_of_errorKernel Q eta k θ0 hfm
    (ae_of_all _ fun v t ↦ (hfb v t).1) hden hcu
  have hfB : ∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B := by
    intro v t
    exact ⟨(hfb v t).1, by rw [abs_of_nonneg (hfb v t).1]; exact (hfb v t).2⟩
  have hprod : ∀ v t, |response k θ0 v t * f v t| ≤ B := by
    intro v t
    rw [abs_mul]
    exact (mul_le_mul (abs_response_le_one k θ0 v t) (hfB v t).2
      (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hm0 : ∀ᵐ v ∂Q, response k θ0 v (-⟪v, θ0⟫) = 0 := by
    filter_upwards [hline] with v hv
    rw [response, neg_add_cancel, neg_zero, hv]
    norm_num
  have hderiv : ∀ᵐ v ∂Q, HasDerivAt (response k θ0 v) (d v) (-⟪v, θ0⟫) := by
    filter_upwards [hError, hline, hdeq] with v hv hm hd
    have hD := ((hv.1.differentiable (by norm_num)) (0, -⟪v, θ0⟫)).hasFDerivAt
    have hmed' : ∀ t : ℝ, errorCDF k v (0, t) = 1 / 2 := hm
    have h := hasDerivAt_response_of_joint_cdf_median hD hmed'
    rw [hd]
    have he : response k θ0 v =
        fun t : ℝ ↦ 1 - 2 * kernelCDF k (v, t) (-(t + ⟪v, θ0⟫)) := by
      funext t
      rfl
    rw [he]
    simpa only [errorCDF, sub_neg_eq_add] using h
  have hinc : ∀ᵐ v ∂Q, ∀ t,
      |response k θ0 v t - response k θ0 v (-⟪v, θ0⟫)| ≤
        2 * (Cu + Ct) * |t + ⟪v, θ0⟫| := by
    filter_upwards [hError, hline] with v hv hm t
    exact abs_response_sub_boundary_le k θ0 v hv.1 hCt (fun p ↦ (hv.2 p).1) hm t
  have hxmeas : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hM6map : Integrable (fun v : E ↦ ‖v‖ ^ 6)
      ((observedLaw Q eta k θ0).map fun z : Bool × ℝ × E ↦ z.2.2) := by
    rw [observedLaw_feature_map]
    exact hM6
  have hM6P := (integrable_map_measure (measurable_id.norm.pow_const 6).aestronglyMeasurable
    hxmeas.aemeasurable).mp hM6map
  exact ⟨f, d, measurable_response k θ0, hfm, hdm, by positivity, hden, hfcanon, hdeq,
    hasMsCondDensity_observedLaw Q eta k θ0 hfm hden, hsign, hfB, hfpos, hprod,
    hm0, hderiv, hfcont.mono fun v hv ↦ hv.continuousAt, hinc, hM6P⟩

end EmpiricalProcess.CubeRoot.MSPrimitive
