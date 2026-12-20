/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BrownianContinuous
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.SequentialHalfLinePointwise
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.VC.Hulls
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual weighted feature laws for Gaussian covariance

The weighted two-sided Brownian kernel is the noise covariance in
Cattaneo, Jansson and Nagasawa (2020), Corollary MS, supplement p.15.
Proper integrability of w(v)*norm(v) supplies the normalization; bounded w,
integrability of w itself and weighted square moments are not assumed.
Zero total weight has an explicit Dirac fallback and zero target kernel.
The normalized direction at zero is defined by totalized real inversion.
Only fixed-parameter DATA measurability is needed without finite dimension.
Full uncountable parameter extensions and global argmax results are separate.
-/

namespace EmpiricalProcess.WeightedGaussian

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normalize a feature, with the EXPLICIT value zero at the zero feature. -/
noncomputable def weightedDirection (v : E) : E := ‖v‖⁻¹ • v

omit [MeasurableSpace E] [BorelSpace E] in
theorem weightedDirection_zero : weightedDirection (0 : E) = 0 := by
  simp [weightedDirection]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_weightedDirection_le_one (v : E) : ‖weightedDirection v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv, weightedDirection]
  · rw [weightedDirection, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem measurable_weightedDirection : Measurable (weightedDirection (E := E)) := by
  exact (measurable_id.norm.inv).smul (measurable_id : Measurable (fun v : E ↦ v))

/-- The REAL mass is used only together with proper integrability of its
nonnegative integrand, preventing a totalized-integral normalization. -/
noncomputable def weightedMass (Q : Measure E) (w : E → ℝ) : ℝ :=
  ∫ v, w v * ‖v‖ ∂Q

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem weightedMass_nonneg (Q : Measure E) {w : E → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ weightedMass Q w := integral_nonneg fun v ↦ mul_nonneg (hw v) (norm_nonneg v)

/-- The ACTUAL weighted law. The zero-mass branch is Dirac0, not the
zero measure produced by the raw formula W/0. -/
noncomputable def weightedFeatureLaw (Q : Measure E) (w : E → ℝ) : Measure E :=
  if weightedMass Q w = 0 then Measure.dirac 0
  else Q.withDensity (fun v ↦ ENNReal.ofReal (w v * ‖v‖ / weightedMass Q w))

omit [InnerProductSpace ℝ E] [BorelSpace E] in
/-- Probability is DERIVED from proper W integrability. No candidate
normalization, c>0 or extra feature moment is assumed. -/
theorem isProbabilityMeasure_weightedFeatureLaw (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    IsProbabilityMeasure (weightedFeatureLaw Q w) := by
  unfold weightedFeatureLaw
  split_ifs with hc
  · infer_instance
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi : Integrable (fun v ↦ w v * ‖v‖ / weightedMass Q w) Q := hW.div_const _
    have hn : ∀ᵐ v ∂Q, 0 ≤ w v * ‖v‖ / weightedMass Q w :=
      ae_of_all _ fun v ↦ div_nonneg (mul_nonneg (hw v) (norm_nonneg v))
        (weightedMass_nonneg Q hw)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div]
    change ENNReal.ofReal (weightedMass Q w / weightedMass Q w) = 1
    rw [div_self hc, ENNReal.ofReal_one]

/-- The normalized-feature pushforward of the ACTUAL weighted law. -/
noncomputable def normalizedWeightedFeatureLaw (Q : Measure E) (w : E → ℝ) : Measure E :=
  (weightedFeatureLaw Q w).map weightedDirection

theorem isProbabilityMeasure_normalizedWeightedFeatureLaw (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    IsProbabilityMeasure (normalizedWeightedFeatureLaw Q w) := by
  let : IsProbabilityMeasure (weightedFeatureLaw Q w) :=
    isProbabilityMeasure_weightedFeatureLaw Q hw hW
  exact (Measure.isProbabilityMeasure_map_iff measurable_weightedDirection.aemeasurable).mpr
    inferInstance

theorem ae_norm_le_one_normalizedWeightedFeatureLaw (Q : Measure E) (w : E → ℝ) :
    ∀ᵐ v ∂normalizedWeightedFeatureLaw Q w, ‖v‖ ≤ 1 := by
  change ∀ᵐ v ∂(weightedFeatureLaw Q w).map weightedDirection, ‖v‖ ≤ 1
  have hs : MeasurableSet {v : E | ‖v‖ ≤ (1 : ℝ)} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  exact (ae_map_iff (μ := weightedFeatureLaw Q w) (p := fun v : E ↦ ‖v‖ ≤ (1 : ℝ))
    measurable_weightedDirection.aemeasurable hs).mpr (ae_of_all _ norm_weightedDirection_le_one)

/-- The original-Q weighted kernel. Proper integrability is established
before using it as a covariance; the definition itself is totalized. -/
noncomputable def gaussianWeightedCov (Q : Measure E) (w : E → ℝ) (s t : E) : ℝ :=
  ∫ v, w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫ ∂Q

omit [BorelSpace E] in
/-- ZERO total weight gives one event on which ALL parameter integrands
vanish simultaneously. No uncountable union of null sets is taken. -/
theorem ae_forall_weightedKernel_zero_of_mass_eq_zero (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    (hc : weightedMass Q w = 0) :
    ∀ᵐ v ∂Q, ∀ s t : E,
      w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫ = 0 ∧ w v * |⟪v, s - t⟫| = 0 := by
  have hz : (fun v ↦ w v * ‖v‖) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun v ↦ mul_nonneg (hw v) (norm_nonneg v)) hW).mp hc
  filter_upwards [hz] with v hv s t
  rcases mul_eq_zero.mp hv with h | h
  · simp [h]
  · have hv0 : v = 0 := norm_eq_zero.mp h
    simp [hv0, twoSidedBrownianCov]

omit [BorelSpace E] in
theorem gaussianWeightedCov_eq_zero_of_mass_eq_zero (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    (hc : weightedMass Q w = 0) (s t : E) : gaussianWeightedCov Q w s t = 0 := by
  apply integral_eq_zero_of_ae
  exact (ae_forall_weightedKernel_zero_of_mass_eq_zero Q hw hW hc).mono fun v hv ↦ (hv s t).1

/-- ACTUAL uniform probability on[-1,1], with the factor1/2 coming from
the interval's Lebesgue mass2. This is an auxiliary construction law. -/
noncomputable def skeletonIntervalLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

instance isProbabilityMeasure_skeletonIntervalLaw : IsProbabilityMeasure skeletonIntervalLaw := by
  constructor
  norm_num [skeletonIntervalLaw, Measure.smul_apply, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem skeletonIntervalLaw_real_Iic {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    skeletonIntervalLaw.real (Iic x) = (x + 1) / 2 := by
  have hs : Iic x ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hyx, hylo, _⟩
      exact ⟨hylo, hyx⟩
    · rintro ⟨hylo, hyx⟩
      exact ⟨hyx, hylo, hyx.trans hx.2⟩
  rw [skeletonIntervalLaw, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply measurableSet_Iic, hs, Real.volume_real_Icc_of_le hx.1]
  norm_num
  ring

private theorem cdf_skeletonIntervalLaw {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    cdf skeletonIntervalLaw x = (x + 1) / 2 := by
  rw [cdf_eq_real]
  exact skeletonIntervalLaw_real_Iic hx

private noncomputable def skeletonHalfline (a u : ℝ) : ℝ := if u ≤ a then 1 else 0

private theorem measurable_skeletonHalfline (a : ℝ) : Measurable (skeletonHalfline a) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem abs_skeletonHalfline_le_one (a u : ℝ) : |skeletonHalfline a u| ≤ 1 := by
  unfold skeletonHalfline
  split_ifs <;> norm_num

private theorem memLp_skeletonHalfline (mu : Measure ℝ) [IsFiniteMeasure mu] (a : ℝ) :
    MemLp (skeletonHalfline a) 2 mu :=
  MemLp.of_bound (measurable_skeletonHalfline a).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using abs_skeletonHalfline_le_one a u)

private theorem integral_skeletonHalfline (mu : Measure ℝ) [IsProbabilityMeasure mu] (a : ℝ) :
    (∫ u, skeletonHalfline a u ∂mu) = cdf mu a := by
  have he : skeletonHalfline a = (Iic a).indicator (1 : ℝ → ℝ) := by
    funext u
    simp only [skeletonHalfline, indicator, mem_Iic, Pi.one_apply]
  rw [he, integral_indicator_one measurableSet_Iic, cdf_eq_real]

private theorem skeletonHalfline_mul (a b u : ℝ) :
    skeletonHalfline a u * skeletonHalfline b u = skeletonHalfline (min a b) u := by
  by_cases ha : u ≤ a <;> by_cases hb : u ≤ b <;>
    simp [skeletonHalfline, ha, hb]

private theorem integral_skeletonHalfline_mul (mu : Measure ℝ) [IsProbabilityMeasure mu]
    (a b : ℝ) : (∫ u, skeletonHalfline a u * skeletonHalfline b u ∂mu) = cdf mu (min a b) := by
  simp_rw [skeletonHalfline_mul]
  exact integral_skeletonHalfline mu _

private theorem integral_skeletonIncr_mul (mu : Measure ℝ) [IsProbabilityMeasure mu]
    (a b : ℝ) :
    (∫ u, (skeletonHalfline a u - skeletonHalfline 0 u) *
      (skeletonHalfline b u - skeletonHalfline 0 u) ∂mu) =
        cdf mu (min a b) - cdf mu (min a 0) - cdf mu (min 0 b) + cdf mu 0 := by
  have hi (a b : ℝ) : Integrable (fun u ↦ skeletonHalfline a u * skeletonHalfline b u) mu :=
    (memLp_skeletonHalfline mu a).integrable_mul (memLp_skeletonHalfline mu b)
  calc
    _ = ∫ u, skeletonHalfline a u * skeletonHalfline b u -
        skeletonHalfline a u * skeletonHalfline 0 u -
          skeletonHalfline 0 u * skeletonHalfline b u +
            skeletonHalfline 0 u * skeletonHalfline 0 u ∂mu := by
      apply integral_congr_ae
      exact ae_of_all _ fun u ↦ by ring
    _ = _ := by
      have hadd := integral_add (((hi a b).sub (hi a 0)).sub (hi 0 b)) (hi 0 0)
      simp only [Pi.sub_apply] at hadd
      rw [hadd]
      have hsub := integral_sub ((hi a b).sub (hi a 0)) (hi 0 b)
      simp only [Pi.sub_apply] at hsub
      rw [hsub, integral_sub (hi a b) (hi a 0)]
      simp_rw [integral_skeletonHalfline_mul]
      simp only [min_self]

private theorem interval_gram_identity {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    2 * (∫ u, (skeletonHalfline a u - skeletonHalfline 0 u) *
      (skeletonHalfline b u - skeletonHalfline 0 u) ∂skeletonIntervalLaw) =
        twoSidedBrownianCov 1 a b := by
  rw [integral_skeletonIncr_mul]
  have hab : min a b ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min ha.1 hb.1, (min_le_left a b).trans ha.2⟩
  have ha0 : min a 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min ha.1 (by norm_num), (min_le_left a 0).trans ha.2⟩
  have h0b : min 0 b ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min (by norm_num) hb.1, (min_le_right 0 b).trans hb.2⟩
  rw [cdf_skeletonIntervalLaw hab, cdf_skeletonIntervalLaw ha0,
    cdf_skeletonIntervalLaw h0b, cdf_skeletonIntervalLaw (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)]
  unfold twoSidedBrownianCov
  ring

/-- The bounded DATA class for each FIXED parameter. No joint Borel
measurability in two nonseparable feature arguments is assumed. -/
noncomputable def weightedHalfspaceIncr (s : E) (p : E × ℝ) : ℝ :=
  (if p.2 ≤ ⟪weightedDirection p.1, s⟫ then 1 else 0) - (if p.2 ≤ 0 then 1 else 0)

theorem measurable_weightedHalfspaceIncr (s : E) : Measurable (weightedHalfspaceIncr s) := by
  have ha : Measurable (fun p : E × ℝ ↦ ⟪weightedDirection p.1, s⟫) :=
    (continuous_id.inner continuous_const).measurable.comp
      (measurable_weightedDirection.comp measurable_fst)
  change Measurable (fun p : E × ℝ ↦ (if p.2 ≤ ⟪weightedDirection p.1, s⟫ then 1 else 0) -
    (if p.2 ≤ 0 then 1 else 0 : ℝ))
  exact (Measurable.ite (measurableSet_le measurable_snd ha) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)

omit [MeasurableSpace E] [BorelSpace E] in
theorem abs_weightedHalfspaceIncr_le_one (s : E) (p : E × ℝ) :
    |weightedHalfspaceIncr s p| ≤ 1 := by
  unfold weightedHalfspaceIncr
  split_ifs <;> norm_num

omit [MeasurableSpace E] [BorelSpace E] in
theorem weightedHalfspaceIncr_zero (p : E × ℝ) : weightedHalfspaceIncr (0 : E) p = 0 := by
  simp [weightedHalfspaceIncr, inner_zero_right]

/-- The ACTUAL auxiliary DATA law uses the derived weighted feature law
and actual uniform[-1,1]. It is not an original index/error distribution. -/
noncomputable def skeletonAuxiliaryLaw (Q : Measure E) (w : E → ℝ) : Measure (E × ℝ) :=
  (weightedFeatureLaw Q w).prod skeletonIntervalLaw

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem isProbabilityMeasure_skeletonAuxiliaryLaw (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) := by
  let : IsProbabilityMeasure (weightedFeatureLaw Q w) :=
    isProbabilityMeasure_weightedFeatureLaw Q hw hW
  change IsProbabilityMeasure ((weightedFeatureLaw Q w).prod skeletonIntervalLaw)
  infer_instance

theorem memLp_weightedHalfspaceIncr (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s : E) :
    MemLp (weightedHalfspaceIncr s) 2 (skeletonAuxiliaryLaw Q w) := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  exact MemLp.of_bound (measurable_weightedHalfspaceIncr s).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by
      simpa only [Real.norm_eq_abs] using abs_weightedHalfspaceIncr_le_one s p)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_smul_weightedDirection (v : E) : ‖v‖ • weightedDirection v = v := by
  by_cases hv : v = 0
  · simp [hv, weightedDirection]
  · simp [weightedDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem kernel_one_homogeneous (r a b : ℝ) (hr : 0 ≤ r) :
    twoSidedBrownianCov 1 (r * a) (r * b) = r * twoSidedBrownianCov 1 a b := by
  have hab : min (r * a) (r * b) = r * min a b := (mul_min_of_nonneg a b hr).symm
  have ha : min (r * a) 0 = r * min a 0 := by
    simpa only [mul_zero] using (mul_min_of_nonneg a 0 hr).symm
  have hb : min 0 (r * b) = r * min 0 b := by
    simpa only [mul_zero] using (mul_min_of_nonneg 0 b hr).symm
  simp only [twoSidedBrownianCov, one_mul, hab, ha, hb]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem kernel_weightedDirection (v s t : E) :
    twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫ =
      ‖v‖ * twoSidedBrownianCov 1 ⟪weightedDirection v, s⟫ ⟪weightedDirection v, t⟫ := by
  have he (s : E) : ‖v‖ * ⟪weightedDirection v, s⟫ = ⟪v, s⟫ := by
    rw [← real_inner_smul_left, norm_smul_weightedDirection]
  rw [← he s, ← he t]
  exact kernel_one_homogeneous _ _ _ (norm_nonneg v)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inner_weightedDirection_unit {s : E} (hs : ‖s‖ ≤ 1) (v : E) :
    ⟪weightedDirection v, s⟫ ∈ Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  calc |⟪weightedDirection v, s⟫| ≤ ‖weightedDirection v‖ * ‖s‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (norm_weightedDirection_le_one v) hs
        (norm_nonneg s) zero_le_one

private theorem abs_kernel_one_le_three {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    |twoSidedBrownianCov 1 a b| ≤ 3 := by
  have hab : min a b ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min ha.1 hb.1, (min_le_left a b).trans ha.2⟩
  have ha0 : min a 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min ha.1 (by norm_num), (min_le_left a 0).trans ha.2⟩
  have h0b : min 0 b ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_min (by norm_num) hb.1, (min_le_right 0 b).trans hb.2⟩
  simp only [twoSidedBrownianCov, one_mul, abs_le]
  constructor <;> linarith [hab.1, hab.2, ha0.1, ha0.2, h0b.1, h0b.2]

private theorem measurable_kernel_fixed (s t : E) :
    Measurable (fun v : E ↦ twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) := by
  have hs : Measurable (fun v : E ↦ ⟪v, s⟫) := (continuous_id.inner continuous_const).measurable
  have ht : Measurable (fun v : E ↦ ⟪v, t⟫) := (continuous_id.inner continuous_const).measurable
  unfold twoSidedBrownianCov
  fun_prop

/-- Proper ORIGINAL-Q covariance integrands on the full unit ball follow
from ONLY integrable w*norm(v). No bounded w or weighted square moment. -/
theorem integrable_gaussianWeightedCov (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    Integrable (fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) Q := by
  apply (hW.mul_const 3).mono' (hwm.mul (measurable_kernel_fixed s t)).aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, kernel_weightedDirection, abs_mul, abs_of_nonneg (hw v),
    abs_mul, abs_of_nonneg (norm_nonneg v)]
  have hk := abs_kernel_one_le_three (inner_weightedDirection_unit hs v)
    (inner_weightedDirection_unit ht v)
  have hh := mul_le_mul_of_nonneg_left hk (mul_nonneg (hw v) (norm_nonneg v))
  simpa only [mul_assoc] using hh

/-- Exact weighted Gram identity for ALL unit-ball parameters, with
actual normalized DATA laws and proper original-Q integrands. -/
theorem weighted_gram_identity (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    2 * weightedMass Q w * (∫ p, weightedHalfspaceIncr s p * weightedHalfspaceIncr t p
      ∂skeletonAuxiliaryLaw Q w) = gaussianWeightedCov Q w s t := by
  have hOriginal := integrable_gaussianWeightedCov Q hwm hw hW hs ht
  by_cases hc : weightedMass Q w = 0
  · simp only [hc, mul_zero, zero_mul, gaussianWeightedCov_eq_zero_of_mass_eq_zero Q hw hW hc]
  · let : IsProbabilityMeasure (weightedFeatureLaw Q w) :=
      isProbabilityMeasure_weightedFeatureLaw Q hw hW
    have hi := (memLp_weightedHalfspaceIncr Q hw hW s).integrable_mul
      (memLp_weightedHalfspaceIncr Q hw hW t)
    change Integrable (fun p ↦ weightedHalfspaceIncr s p * weightedHalfspaceIncr t p)
      ((weightedFeatureLaw Q w).prod skeletonIntervalLaw) at hi
    have he (v : E) : (∫ u, weightedHalfspaceIncr s (v, u) *
        weightedHalfspaceIncr t (v, u) ∂skeletonIntervalLaw) =
        twoSidedBrownianCov 1 ⟪weightedDirection v, s⟫ ⟪weightedDirection v, t⟫ / 2 := by
      have hh := interval_gram_identity (inner_weightedDirection_unit hs v)
        (inner_weightedDirection_unit ht v)
      change 2 * (∫ u, weightedHalfspaceIncr s (v, u) *
        weightedHalfspaceIncr t (v, u) ∂skeletonIntervalLaw) = _ at hh
      linarith
    change 2 * weightedMass Q w *
      (∫ p, weightedHalfspaceIncr s p * weightedHalfspaceIncr t p
        ∂(weightedFeatureLaw Q w).prod skeletonIntervalLaw) = _
    rw [integral_prod _ hi, integral_congr_ae (ae_of_all _ he)]
    rw [weightedFeatureLaw, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]
    have hd : Measurable (fun v : E ↦ ENNReal.ofReal (w v * ‖v‖ / weightedMass Q w)) :=
      ((hwm.mul measurable_norm).div_const _).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hw _) (norm_nonneg _))
      (weightedMass_nonneg Q hw)), smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all Q fun v ↦ by
      dsimp only
      rw [kernel_weightedDirection v s t]
      field_simp [hc]

private theorem kernel_one_symmetric (a b : ℝ) :
    twoSidedBrownianCov 1 a b = twoSidedBrownianCov 1 b a := by
  simp only [twoSidedBrownianCov, one_mul, min_comm]
  ring

/-- The weighted absolute-inner increment is proper under the SAME
minimal first weighted norm moment. -/
theorem integrable_weightedIncrement (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (h : E) :
    Integrable (fun v ↦ w v * |⟪v, h⟫|) Q := by
  have hm : Measurable (fun v : E ↦ |⟪v, h⟫|) :=
    (continuous_id.inner continuous_const).abs.measurable
  apply (hW.mul_const ‖h‖).mono' (hwm.mul hm).aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw v) (abs_nonneg _))]
  have hh := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v h) (hw v)
  simpa only [mul_assoc] using hh

/-- The proper ORIGINAL increment integral is bounded by c*norm(h),
without any weighted-square moment. -/
theorem integral_weightedIncrement_le (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (h : E) :
    (∫ v, w v * |⟪v, h⟫| ∂Q) ≤ weightedMass Q w * ‖h‖ := by
  unfold weightedMass
  rw [← integral_mul_const]
  apply integral_mono (integrable_weightedIncrement Q hwm hw hW h) (hW.mul_const ‖h‖)
  intro v
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v h) (hw v)

private theorem weightedCov_increment (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    gaussianWeightedCov Q w s s + gaussianWeightedCov Q w t t -
      2 * gaussianWeightedCov Q w s t = ∫ v, w v * |⟪v, s - t⟫| ∂Q := by
  have hss := integrable_gaussianWeightedCov Q hwm hw hW hs hs
  have htt := integrable_gaussianWeightedCov Q hwm hw hW ht ht
  have hst := integrable_gaussianWeightedCov Q hwm hw hW hs ht
  unfold gaussianWeightedCov
  have hadd := integral_add hss htt
  have hsub := integral_sub (hss.add htt) (hst.const_mul 2)
  simp only [Pi.add_apply] at hadd hsub
  rw [← hadd, ← integral_const_mul, ← hsub]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hh := twoSidedBrownianCov_incr 1 ⟪v, s⟫ ⟪v, t⟫
  rw [one_mul, kernel_one_symmetric ⟪v, t⟫ ⟪v, s⟫] at hh
  dsimp only
  rw [inner_sub_right]
  nlinarith only [congrArg (fun z : ℝ ↦ w v * z) hh]

/-- EXACT L2 increment identity for every pair of unit-ball parameters.
The measure is the ACTUAL normalized auxiliary law; the RHS is proper
under the ORIGINAL feature law. -/
theorem weighted_increment_identity (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    2 * weightedMass Q w * (∫ p, (weightedHalfspaceIncr s p - weightedHalfspaceIncr t p) ^ 2
      ∂skeletonAuxiliaryLaw Q w) = ∫ v, w v * |⟪v, s - t⟫| ∂Q := by
  have hS := memLp_weightedHalfspaceIncr Q hw hW s
  have hT := memLp_weightedHalfspaceIncr Q hw hW t
  have hSS := hS.integrable_mul hS
  have hTT := hT.integrable_mul hT
  have hST := hS.integrable_mul hT
  have he : (∫ p, (weightedHalfspaceIncr s p - weightedHalfspaceIncr t p) ^ 2
      ∂skeletonAuxiliaryLaw Q w) =
      (∫ p, weightedHalfspaceIncr s p * weightedHalfspaceIncr s p ∂skeletonAuxiliaryLaw Q w) +
      (∫ p, weightedHalfspaceIncr t p * weightedHalfspaceIncr t p ∂skeletonAuxiliaryLaw Q w) -
      2 * (∫ p, weightedHalfspaceIncr s p * weightedHalfspaceIncr t p
        ∂skeletonAuxiliaryLaw Q w) := by
    have hadd := integral_add hSS hTT
    have hsub := integral_sub (hSS.add hTT) (hST.const_mul 2)
    simp only [Pi.add_apply, Pi.mul_apply] at hadd hsub
    rw [← hadd, ← integral_const_mul, ← hsub]
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ by ring
  rw [he]
  have hss := weighted_gram_identity Q hwm hw hW hs hs
  have htt := weighted_gram_identity Q hwm hw hW ht ht
  have hst := weighted_gram_identity Q hwm hw hW hs ht
  have hh := weightedCov_increment Q hwm hw hW hs ht
  nlinarith only [hss, htt, hst, hh]


private theorem interval_mean_identity {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    (∫ u, skeletonHalfline a u - skeletonHalfline 0 u ∂skeletonIntervalLaw) = a / 2 := by
  rw [integral_sub ((memLp_skeletonHalfline skeletonIntervalLaw a).integrable one_le_two)
    ((memLp_skeletonHalfline skeletonIntervalLaw 0).integrable one_le_two)]
  rw [integral_skeletonHalfline, integral_skeletonHalfline, cdf_skeletonIntervalLaw ha,
    cdf_skeletonIntervalLaw (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)]
  ring

/-- The ACTUAL auxiliary mean, needed for the ONE shared Normal restoration. -/
theorem integral_weightedHalfspaceIncr (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {s : E} (hs : ‖s‖ ≤ 1) :
    (∫ p, weightedHalfspaceIncr s p ∂skeletonAuxiliaryLaw Q w) =
      ∫ v, ⟪weightedDirection v, s⟫ / 2 ∂weightedFeatureLaw Q w := by
  let : IsProbabilityMeasure (weightedFeatureLaw Q w) :=
    isProbabilityMeasure_weightedFeatureLaw Q hw hW
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  have hi := (memLp_weightedHalfspaceIncr Q hw hW s).integrable one_le_two
  change Integrable (weightedHalfspaceIncr s)
    ((weightedFeatureLaw Q w).prod skeletonIntervalLaw) at hi
  change (∫ p, weightedHalfspaceIncr s p ∂(weightedFeatureLaw Q w).prod skeletonIntervalLaw) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ interval_mean_identity (inner_weightedDirection_unit hs v)

section FiniteDimensional

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
private noncomputable def halfspaceLinearMap : (ℝ × E) →ₗ[ℝ] ((E × ℝ) → ℝ) where
  toFun a p := a.1 * p.2 + ⟪weightedDirection p.1, a.2⟫
  map_add' a b := by
    funext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right]
    ring
  map_smul' a b := by
    funext p
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply,
      real_inner_smul_right, RingHom.id_apply]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isVCClass_weightedHalfspaces :
    IsVCClass (Set.range fun s : E ↦ {p : E × ℝ | p.2 ≤ ⟪weightedDirection p.1, s⟫}) := by
  let V := (halfspaceLinearMap (E := E)).range
  have hV : IsVCSubgraph (V : Set ((E × ℝ) → ℝ)) :=
    isVCSubgraph_of_subset_finiteDimensional V subset_rfl
  have hC := isVCSubgraph_iff_closedSubgraph.mp hV
  apply (hC.preimage fun p : E × ℝ ↦ (p, (0 : ℝ))).mono
  rintro _ ⟨s, rfl⟩
  refine ⟨closedSubgraph (halfspaceLinearMap (E := E) (-1, s)), ?_, ?_⟩
  · exact ⟨_, ⟨(-1, s), rfl⟩, rfl⟩
  · ext p
    change (0 ≤ (-1 : ℝ) * p.2 + ⟪weightedDirection p.1, s⟫) ↔
      p.2 ≤ ⟪weightedDirection p.1, s⟫
    constructor <;> intro h <;> linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The bounded halfspace increments form a VC-subgraph class in finite dimension.
This algebraic statement makes no pointwise-separability assertion on hyperplane ties. -/
theorem isVCSubgraph_weightedHalfspaceIncr :
    IsVCSubgraph (Set.range (weightedHalfspaceIncr (E := E))) := by
  have hi := isVCSubgraph_indicatorClass (isVCClass_weightedHalfspaces (E := E))
  have ha := hi.add_fun (fun p : E × ℝ ↦ -(if p.2 ≤ 0 then 1 else 0 : ℝ))
  apply ha.mono
  rintro _ ⟨s, rfl⟩
  refine ⟨{p : E × ℝ | p.2 ≤ ⟪weightedDirection p.1, s⟫}.indicator (1 : E × ℝ → ℝ),
    ?_, ?_⟩
  · exact ⟨_, ⟨s, rfl⟩, rfl⟩
  · funext p
    simp only [weightedHalfspaceIncr, Pi.add_apply, indicator, mem_ofPred_eq, Pi.one_apply]
    ring

end FiniteDimensional

/-- The ACTUAL bounded DATA functions indexed by the chosen parameter skeleton. -/
noncomputable def skeletonFunctionClass (S : Set E) : Set (E × ℝ → ℝ) :=
  weightedHalfspaceIncr '' S

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Countability supplies pointwise separation for the skeleton itself.
No separability claim is made for the uncountable halfspace class on ties. -/
theorem isDonskerL2_skeletonFunctionClass (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {S : Set E} (hS : S.Countable) :
    let _ := isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
    IsDonskerL2 (skeletonAuxiliaryLaw Q w) (skeletonFunctionClass S) := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  have hm : ∀ f ∈ skeletonFunctionClass S, Measurable f := by
    rintro _ ⟨s, hs, rfl⟩
    exact measurable_weightedHalfspaceIncr s
  have hb : ∀ f ∈ skeletonFunctionClass S, ∀ p, |f p| ≤ 1 := by
    rintro _ ⟨s, hs, rfl⟩ p
    exact abs_weightedHalfspaceIncr_le_one s p
  have hVC : IsVCSubgraph (skeletonFunctionClass S) :=
    isVCSubgraph_weightedHalfspaceIncr.mono (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, rfl⟩)
  have hsep : IsPointwiseSeparable (skeletonAuxiliaryLaw Q w)
      (skeletonFunctionClass S) (skeletonFunctionClass S) :=
    isPointwiseSeparable_of_forall subset_rfl (hS.image _) fun f hf ↦
      ⟨fun _ ↦ f, fun _ ↦ hf, by simp, fun _ ↦ tendsto_const_nhds⟩
  exact isDonskerL2_of_vc hVC hm measurable_const hb (memLp_const 1) hsep

/-- A tight FULL correlated Gaussian bridge and its proper norm second moment
are DERIVED from the actual bounded countable DATA class, not assumed. -/
theorem exists_weightedSkeletonBridge (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    {S : Set E} (hS : S.Countable) (hS0 : (0 : E) ∈ S) :
    ∃ ν : Measure (LInf (skeletonFunctionClass S)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (skeletonFunctionClass S)),
        IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun f (z : LInf (skeletonFunctionClass S)) ↦ z f)
        (fun f g ↦ cov[(f : E × ℝ → ℝ), (g : E × ℝ → ℝ);
          skeletonAuxiliaryLaw Q w]) ν ∧
      (∫⁻ z, ‖z‖ₑ ^ 2 ∂ν) ≠ ⊤ := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  let : Nonempty (skeletonFunctionClass S) :=
    ⟨⟨weightedHalfspaceIncr 0, ⟨0, hS0, rfl⟩⟩⟩
  have hm : ∀ f ∈ skeletonFunctionClass S, Measurable f := by
    rintro _ ⟨s, hs, rfl⟩
    exact measurable_weightedHalfspaceIncr s
  have h2 : ∀ f ∈ skeletonFunctionClass S,
      MemLp f 2 (skeletonAuxiliaryLaw Q w) := by
    rintro _ ⟨s, hs, rfl⟩
    exact memLp_weightedHalfspaceIncr Q hw hW s
  have hb : ∀ f ∈ skeletonFunctionClass S, ∀ p, |f p| ≤ 1 := by
    rintro _ ⟨s, hs, rfl⟩ p
    exact abs_weightedHalfspaceIncr_le_one s p
  obtain ⟨ν, hν, ht, hweak, hmarg⟩ :=
    (isDonskerL2_skeletonFunctionClass Q hw hW hS).exists_weakConv hm (integrable_const 1) hb
  let := hν
  have hgp := isCenteredGaussianProcess_coord_of_marginals hm h2 hmarg
  have hnorm : (∫⁻ z, ‖z‖ₑ ^ 2 ∂ν) ≠ ⊤ :=
    lintegral_enorm_sq_ne_top_of_isGaussian ht
      (fun k c ↦ by rw [map_coordVec_eq (hmarg k c)]; infer_instance)
      (fun k c ↦ by rw [map_coordVec_eq (hmarg k c), integral_id_multivariateGaussian])
  exact ⟨ν, hν, ht, hgp, hnorm⟩

end FiniteDimensional

section SharedNormal

variable {T Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem gaussianProcess_sharedNormal (B : T → Ω → ℝ)
    (hB : IsGaussianProcess B ν) (m : T → ℝ) (a : ℝ) :
    IsGaussianProcess (fun t (p : Ω × ℝ) ↦ a * (B t p.1 + p.2 * m t))
      (ν.prod (gaussianReal 0 1)) := by
  classical
  have hZ : IsGaussianProcess (fun (_ : Unit) (z : ℝ) ↦ z) (gaussianReal 0 1) := by
    constructor
    intro I
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
      IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ) using 1
    rfl
  have hBZ := isGaussianProcess_sumElim_prod hB hZ
  apply hBZ.of_isGaussianProcess
  intro t
  let I : Finset (T ⊕ Unit) := {Sum.inl t, Sum.inr ()}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun x := a * (x ⟨Sum.inl t, by simp [I]⟩ +
        x ⟨Sum.inr (), by simp [I]⟩ * m t)
      map_add' x y := by simp only [Pi.add_apply]; ring
      map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  exact ⟨I, L, fun p ↦ rfl⟩

end SharedNormal


private theorem auxiliary_increment_le (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (hc : 0 < weightedMass Q w)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    (∫ p, (weightedHalfspaceIncr s p - weightedHalfspaceIncr t p) ^ 2
      ∂skeletonAuxiliaryLaw Q w) ≤ ‖s - t‖ / 2 := by
  have hi := weighted_increment_identity Q hwm hw hW hs ht
  have hb := integral_weightedIncrement_le Q hwm hw hW (s - t)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * weightedMass Q w by positivity)).mp
  nlinarith only [hi, hb]

private theorem auxiliary_variance_le (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (hc : 0 < weightedMass Q w)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    Var[(weightedHalfspaceIncr s - weightedHalfspaceIncr t); skeletonAuxiliaryLaw Q w] ≤
      ‖s - t‖ / 2 := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  have hdiff := (memLp_weightedHalfspaceIncr Q hw hW s).sub
    (memLp_weightedHalfspaceIncr Q hw hW t)
  exact (variance_le_expectation_sq hdiff.aestronglyMeasurable).trans
    (auxiliary_increment_le Q hwm hw hW hc hs ht)

omit [BorelSpace E] in
private theorem abs_auxiliaryMean_le_one (Q : Measure E) {w : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s : E) :
    |∫ p, weightedHalfspaceIncr s p ∂skeletonAuxiliaryLaw Q w| ≤ 1 := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  calc |∫ p, weightedHalfspaceIncr s p ∂skeletonAuxiliaryLaw Q w| ≤
      ∫ p, (1 : ℝ) ∂skeletonAuxiliaryLaw Q w := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (integrable_const 1)
          (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using
            abs_weightedHalfspaceIncr_le_one s p)
    _ = 1 := by simp

private theorem auxiliaryMean_uniformContinuous (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (hc : 0 < weightedMass Q w)
    {S : Set E} (hS : S ⊆ Metric.closedBall 0 1) :
    UniformContinuous (fun s : S ↦
      ∫ p, weightedHalfspaceIncr s.1 p ∂skeletonAuxiliaryLaw Q w) := by
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  have hnorm (s : S) : ‖s.1‖ ≤ 1 := by simpa using hS s.2
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε ^ 2, by positivity, fun {s t} hst ↦ ?_⟩
  have hdiff := (memLp_weightedHalfspaceIncr Q hw hW s.1).sub
    (memLp_weightedHalfspaceIncr Q hw hW t.1)
  have hv := variance_eq_sub hdiff
  have hv0 := variance_nonneg (weightedHalfspaceIncr s.1 - weightedHalfspaceIncr t.1)
    (skeletonAuxiliaryLaw Q w)
  have hi := auxiliary_increment_le Q hwm hw hW hc (hnorm s) (hnorm t)
  simp only [Pi.sub_apply, Pi.pow_apply] at hv
  rw [integral_sub ((memLp_weightedHalfspaceIncr Q hw hW s.1).integrable one_le_two)
    ((memLp_weightedHalfspaceIncr Q hw hW t.1).integrable one_le_two)] at hv
  change dist s.1 t.1 < ε ^ 2 at hst
  rw [dist_eq_norm] at hst
  rw [Real.dist_eq]
  nlinarith [sq_abs (∫ p, weightedHalfspaceIncr s.1 p ∂skeletonAuxiliaryLaw Q w -
    ∫ p, weightedHalfspaceIncr t.1 p ∂skeletonAuxiliaryLaw Q w)]

section SharedNormalMoments

variable {T Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private lemma covariance_shared_linear {X Y Z : Ω → ℝ} (hx : MemLp X 2 ν)
    (hy : MemLp Y 2 ν) (hz : MemLp Z 2 ν) (a b c r : ℝ)
    (hxy : cov[X, Y; ν] = r) (hxz : cov[X, Z; ν] = 0)
    (hzy : cov[Z, Y; ν] = 0) (hzz : cov[Z, Z; ν] = 1) :
    cov[fun p => a * (X p + Z p * b), fun p => a * (Y p + Z p * c); ν] =
      a ^ 2 * (r + b * c) := by
  rw [covariance_const_mul_left, covariance_const_mul_right]
  change a * (a * cov[X + (fun p => Z p * b), Y + (fun p => Z p * c); ν]) = _
  rw [covariance_add_left hx (hz.mul_const b) (hy.add (hz.mul_const c)),
    covariance_add_right hx hy (hz.mul_const c),
    covariance_add_right (hz.mul_const b) hy (hz.mul_const c)]
  simp only [covariance_mul_const_left, covariance_mul_const_right, hxy, hxz, hzy, hzz]
  ring

private theorem centeredGaussian_sharedNormal {B : T → Ω → ℝ} {K : T → T → ℝ}
    (hB : IsCenteredGaussianProcess B K ν) (m : T → ℝ) (a : ℝ) :
    IsCenteredGaussianProcess (fun t (p : Ω × ℝ) ↦ a * (B t p.1 + p.2 * m t))
      (fun s t ↦ a ^ 2 * (K s t + m s * m t)) (ν.prod (gaussianReal 0 1)) := by
  have hZ : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
    IsGaussian.hasGaussianLaw_id
  have hZ2 := hZ.memLp_two
  have hB2 (t : T) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hZp : MemLp (fun p : Ω × ℝ ↦ p.2) 2 (ν.prod (gaussianReal 0 1)) :=
    hZ2.comp_snd ν
  have hBp (t : T) : MemLp (fun p : Ω × ℝ ↦ B t p.1) 2
      (ν.prod (gaussianReal 0 1)) := (hB2 t).comp_fst (gaussianReal 0 1)
  refine ⟨gaussianProcess_sharedNormal B hB.isGaussianProcess m a, ?_, ?_⟩
  · intro t
    have hZm : (∫ p : Ω × ℝ, p.2 ∂ν.prod (gaussianReal 0 1)) = 0 := by
      change (∫ p : Ω × ℝ, id p.2 ∂ν.prod (gaussianReal 0 1)) = 0
      rw [integral_fun_snd]
      change ν.real univ • (∫ y : ℝ, y ∂gaussianReal 0 1) = 0
      rw [integral_id_gaussianReal, smul_zero]
    rw [integral_const_mul, integral_add ((hBp t).integrable one_le_two)
      ((hZp.mul_const (m t)).integrable one_le_two), integral_fun_fst, integral_mul_const,
      hZm, hB.integral_eq_zero]
    simp
  · intro s t
    have hBB : cov[fun p : Ω × ℝ ↦ B s p.1, fun p ↦ B t p.1;
        ν.prod (gaussianReal 0 1)] = K s t := by
      have hh := covariance_map (μ := ν.prod (gaussianReal 0 1)) (Z := Prod.fst)
        (X := B s) (Y := B t)
        (by rw [measurePreserving_fst.map_eq]; exact (hB2 s).aestronglyMeasurable)
        (by rw [measurePreserving_fst.map_eq]; exact (hB2 t).aestronglyMeasurable)
        measurable_fst.aemeasurable
      rw [measurePreserving_fst.map_eq, hB.covariance_eq] at hh
      exact hh.symm
    have hBZ (s : T) : cov[fun p : Ω × ℝ ↦ B s p.1, fun p ↦ p.2;
        ν.prod (gaussianReal 0 1)] = 0 := covariance_fst_snd_prod (X := B s)
          (Y := fun x : ℝ => x) (μ := ν) (ν := gaussianReal 0 1) (hB2 s) hZ2
    have hZB (t : T) : cov[fun p : Ω × ℝ ↦ p.2, fun p ↦ B t p.1;
        ν.prod (gaussianReal 0 1)] = 0 := by
      rw [covariance_comm]
      exact hBZ t
    have hZZ : cov[fun p : Ω × ℝ ↦ p.2, fun p ↦ p.2;
        ν.prod (gaussianReal 0 1)] = 1 := by
      have hh := covariance_map (μ := ν.prod (gaussianReal 0 1)) (Z := Prod.snd)
        (X := id) (Y := id)
        (by rw [measurePreserving_snd.map_eq]; exact hZ2.aestronglyMeasurable)
        (by rw [measurePreserving_snd.map_eq]; exact hZ2.aestronglyMeasurable)
        measurable_snd.aemeasurable
      rw [measurePreserving_snd.map_eq, covariance_self measurable_id.aemeasurable,
        variance_id_gaussianReal] at hh
      simpa using hh.symm
    exact covariance_shared_linear (hBp s) (hBp t) hZp a (m s) (m t) (K s t)
      hBB (hBZ s) (hZB t) hZZ

end SharedNormalMoments

private theorem memLp_norm_of_lintegral_sq {T : Type*} {ν : Measure (LInf T)}
    (hn : (∫⁻ z, ‖z‖ₑ ^ 2 ∂ν) ≠ ⊤) : MemLp (fun z : LInf T ↦ ‖z‖) 2 ν := by
  apply (memLp_two_iff_integrable_sq continuous_norm.measurable.aestronglyMeasurable).mpr
  refine ⟨(continuous_norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [eNorm_pow, enorm_norm] using hn.lt_top

section DenseSkeleton

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- An ACTUAL countable skeleton is dense in the full closed unit ball and contains zero.
The process constructor on a chosen skeleton still does not extend it stochastically. -/
theorem exists_countable_unitBall_skeleton :
    ∃ S : Set E, S.Countable ∧ (0 : E) ∈ S ∧ S ⊆ Metric.closedBall 0 1 ∧
      Metric.closedBall (0 : E) 1 ⊆ closure S := by
  obtain ⟨S, hSc, hSs, hSd⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.closedBall (0 : E) 1)
  refine ⟨insert 0 S, hSc.insert 0, mem_insert _ _, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | hs
    · simp
    · exact hSs hs
  · exact hSd.trans (closure_mono (subset_insert 0 S))

end DenseSkeleton


/-- The actual function coordinate associated with a skeleton parameter. -/
noncomputable def skeletonIndex (S : Set E) (s : S) : skeletonFunctionClass S :=
  ⟨weightedHalfspaceIncr s.1, ⟨s.1, s.2, rfl⟩⟩

/-- The mean under the ACTUAL weighted auxiliary probability law. -/
noncomputable def skeletonMean (Q : Measure E) (w : E → ℝ) (s : E) : ℝ :=
  ∫ p, weightedHalfspaceIncr s p ∂skeletonAuxiliaryLaw Q w

/-- One SHARED scalar standard Normal coordinate restores the raw Gram covariance. -/
noncomputable def restoredSkeletonRaw (Q : Measure E) (w : E → ℝ) (S : Set E)
    (s : S) (p : LInf (skeletonFunctionClass S) × ℝ) : ℝ :=
  Real.sqrt (2 * weightedMass Q w) *
    (p.1 (skeletonIndex S s) + p.2 * skeletonMean Q w s.1)

section FullSkeleton

variable [FiniteDimensional ℝ E]

/-- Construct the FULL correlated weighted Gaussian process on any countable unit-ball
skeleton. Every path has the inherited-E uniform continuity, boundedness and value zero at0;
the ACTUAL countable supremum has a proper second moment. The scalar Normal is shared.
This theorem does not stochastically extend the process to the uncountable unit ball. -/
theorem exists_weightedGaussianSkeleton (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) {S : Set E} (hSc : S.Countable)
    (hS0 : (0 : E) ∈ S) (hS : S ⊆ Metric.closedBall 0 1) :
    ∃ ν : Measure (LInf (skeletonFunctionClass S)), IsProbabilityMeasure ν ∧
      IsCenteredGaussianProcess (fun f (z : LInf (skeletonFunctionClass S)) ↦ z f)
        (fun f g ↦ cov[(f : E × ℝ → ℝ), (g : E × ℝ → ℝ); skeletonAuxiliaryLaw Q w]) ν ∧
      ∃ G : S → (LInf (skeletonFunctionClass S) × ℝ) → ℝ,
        (∀ s, Measurable (G s)) ∧ (∀ p, UniformContinuous (fun s ↦ G s p)) ∧
        (∀ p, ∃ M : ℝ, ∀ s, |G s p| ≤ M) ∧ (∀ p, G ⟨0, hS0⟩ p = 0) ∧
        IsCenteredGaussianProcess G (fun s t ↦ gaussianWeightedCov Q w s.1 t.1)
          (ν.prod (gaussianReal 0 1)) ∧
        Integrable (fun p ↦ (⨆ s : S, |G s p|) ^ 2) (ν.prod (gaussianReal 0 1)) ∧
        (∃ X : (LInf (skeletonFunctionClass S) × ℝ) → LInf S,
          Measurable X ∧ ∀ p s, X p s = G s p) ∧
        ∀ s, G s =ᵐ[ν.prod (gaussianReal 0 1)] restoredSkeletonRaw Q w S s := by
  classical
  let : IsProbabilityMeasure (skeletonAuxiliaryLaw Q w) :=
    isProbabilityMeasure_skeletonAuxiliaryLaw Q hw hW
  let : Nonempty (skeletonFunctionClass S) :=
    ⟨⟨weightedHalfspaceIncr 0, ⟨0, hS0, rfl⟩⟩⟩
  let : Countable S := hSc.to_subtype
  let s0 : S := ⟨0, hS0⟩
  let : Nonempty S := ⟨s0⟩
  have hnorm (s : S) : ‖s.1‖ ≤ 1 := by simpa using hS s.2
  have hm : ∀ f ∈ skeletonFunctionClass S, Measurable f := by
    rintro _ ⟨s, hs, rfl⟩
    exact measurable_weightedHalfspaceIncr s
  have h2 : ∀ f ∈ skeletonFunctionClass S,
      MemLp f 2 (skeletonAuxiliaryLaw Q w) := by
    rintro _ ⟨s, hs, rfl⟩
    exact memLp_weightedHalfspaceIncr Q hw hW s
  have hb : ∀ f ∈ skeletonFunctionClass S, ∀ p, |f p| ≤ 1 := by
    rintro _ ⟨s, hs, rfl⟩ p
    exact abs_weightedHalfspaceIncr_le_one s p
  obtain ⟨ν, hν, ht, hweak, hmarg⟩ :=
    (isDonskerL2_skeletonFunctionClass Q hw hW hSc).exists_weakConv hm (integrable_const 1) hb
  let := hν
  have hB := isCenteredGaussianProcess_coord_of_marginals hm h2 hmarg
  have hν2 : (∫⁻ z, ‖z‖ₑ ^ 2 ∂ν) ≠ ⊤ :=
    lintegral_enorm_sq_ne_top_of_isGaussian ht
      (fun k c ↦ by rw [map_coordVec_eq (hmarg k c)]; infer_instance)
      (fun k c ↦ by rw [map_coordVec_eq (hmarg k c), integral_id_multivariateGaussian])
  let a := Real.sqrt (2 * weightedMass Q w)
  let e := skeletonIndex S
  let m : S → ℝ := fun s ↦ skeletonMean Q w s.1
  let Y := restoredSkeletonRaw Q w S
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hYm (s : S) : Measurable (Y s) :=
    measurable_const.mul (((continuous_apply_linf (e s)).measurable.comp measurable_fst).add
      (measurable_snd.mul_const _))
  have hYgp : IsCenteredGaussianProcess Y (fun s t ↦ gaussianWeightedCov Q w s.1 t.1)
      (ν.prod (gaussianReal 0 1)) := by
    have hshared := centeredGaussian_sharedNormal (hB.comp_right e) m a
    refine ⟨hshared.isGaussianProcess, hshared.integral_eq_zero, fun s t ↦ ?_⟩
    change cov[(fun p ↦ a * (p.1 (e s) + p.2 * m s)),
      (fun p ↦ a * (p.1 (e t) + p.2 * m t)); ν.prod (gaussianReal 0 1)] = _
    rw [hshared.covariance_eq]
    dsimp only [a]
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (weightedMass_nonneg Q hw)),
      covariance_eq_sub (h2 _ (e s).2) (h2 _ (e t).2)]
    have hg := weighted_gram_identity Q hwm hw hW (hnorm s) (hnorm t)
    dsimp only [e, skeletonIndex, m, skeletonMean]
    simp only [Pi.mul_apply]
    nlinarith only [hg]
  have hbound (p : LInf (skeletonFunctionClass S) × ℝ) (s : S) :
      |Y s p| ≤ a * (‖p.1‖ + |p.2|) := by
    change |a * (p.1 (e s) + p.2 * m s)| ≤ _
    rw [abs_mul, abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    calc |p.1 (e s) + p.2 * m s| ≤ |p.1 (e s)| + |p.2 * m s| := abs_add_le _ _
      _ = |p.1 (e s)| + |p.2| * |m s| := by rw [abs_mul]
      _ ≤ ‖p.1‖ + |p.2| := add_le_add (abs_apply_le_norm _ _)
        (by
          have hh := mul_le_mul_of_nonneg_left
            (abs_auxiliaryMean_le_one Q hw hW s.1) (abs_nonneg p.2)
          simpa only [m, skeletonMean, mul_one] using hh)
  let meanProfile : LInf S := ⟨m, memℓp_infty ⟨1, by
    rintro _ ⟨s, rfl⟩
    simpa only [Real.norm_eq_abs, m, skeletonMean] using
      abs_auxiliaryMean_le_one Q hw hW s.1⟩⟩
  let rawProfile : (LInf (skeletonFunctionClass S) × ℝ) → LInf S :=
    fun p ↦ a • (pullbackLInf e p.1 + p.2 • meanProfile)
  have hProfileEval (p : LInf (skeletonFunctionClass S) × ℝ) (s : S) :
      rawProfile p s = Y s p := rfl
  have hProfileContinuous : Continuous rawProfile := by
    have hpull : Continuous (fun p : LInf (skeletonFunctionClass S) × ℝ ↦
        pullbackLInf e p.1) := (continuous_pullbackLInf e).comp continuous_fst
    have hscale : Continuous (fun p : LInf (skeletonFunctionClass S) × ℝ ↦
        p.2 • meanProfile) := continuous_snd.smul continuous_const
    exact (continuous_const : Continuous (fun _ : LInf (skeletonFunctionClass S) × ℝ ↦ a)).smul
      (hpull.add hscale)
  have hYuc : ∀ᵐ p ∂ν.prod (gaussianReal 0 1), UniformContinuous (fun s ↦ Y s p) := by
    by_cases hc : weightedMass Q w = 0
    · exact ae_of_all _ fun p ↦ by simpa [Y, restoredSkeletonRaw, hc] using
        (uniformContinuous_const : UniformContinuous (fun _ : S ↦ (0 : ℝ)))
    · have hcp : 0 < weightedMass Q w := lt_of_le_of_ne (weightedMass_nonneg Q hw) (Ne.symm hc)
      have hBuc := ae_uniformContinuous_comp_of_weakConv hm h2 (integrable_const 1) hb
        ht hweak e (by
          intro ε hε
          refine ⟨ε, hε, fun s t hd ↦ ?_⟩
          have hv := auxiliary_variance_le Q hwm hw hW hcp (hnorm s) (hnorm t)
          change dist s.1 t.1 < ε at hd
          rw [dist_eq_norm] at hd
          exact hv.trans_lt (by linarith))
      have hMuc := auxiliaryMean_uniformContinuous Q hwm hw hW hcp hS
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBuc] with p hp
      exact (hp.add (hMuc.const_mul' p.2)).const_mul' a
  have hm0 : m s0 = 0 := by simp [m, s0, skeletonMean, weightedHalfspaceIncr_zero]
  have hB0 : (fun z : LInf (skeletonFunctionClass S) ↦ z (e s0)) =ᵐ[ν] 0 :=
    hB.ae_eq_zero (by simp [e, s0, skeletonIndex, weightedHalfspaceIncr_zero,
      covariance, integral_zero])
  have hY0 : ∀ᵐ p ∂ν.prod (gaussianReal 0 1), Y s0 p = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB0] with p hp
    change p.1 (e s0) = 0 at hp
    change a * (p.1 (e s0) + p.2 * m s0) = 0
    rw [hp, hm0]
    ring
  let good : (S → ℝ) → Prop := fun f ↦ UniformContinuous f ∧
    (∃ M : ℝ, ∀ s, |f s| ≤ M) ∧ f s0 = 0
  have hgood0 : good 0 :=
    ⟨uniformContinuous_const, ⟨0, fun s ↦ by simp⟩, rfl⟩
  have hgood : ∀ᵐ p ∂ν.prod (gaussianReal 0 1), good (fun s ↦ Y s p) := by
    filter_upwards [hYuc, hY0] with p hp h0
    exact ⟨hp, ⟨a * (‖p.1‖ + |p.2|), hbound p⟩, h0⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  let X : (LInf (skeletonFunctionClass S) × ℝ) → LInf S :=
    fun p ↦ if p ∈ N then 0 else rawProfile p
  have hXm : Measurable X := Measurable.ite hNm measurable_const hProfileContinuous.measurable
  let G : S → (LInf (skeletonFunctionClass S) × ℝ) → ℝ := fun s p ↦ X p s
  have hGm (s : S) : Measurable (G s) :=
    (continuous_apply_linf s).measurable.comp hXm
  have hGgood (p : LInf (skeletonFunctionClass S) × ℝ) : good (fun s ↦ G s p) := by
    by_cases hp : p ∈ N
    · have he : (fun s ↦ G s p) = 0 := by funext s; simp [G, X, hp]
      rw [he]
      exact hgood0
    · have hy : good (fun s ↦ Y s p) := not_not.mp (fun hbad ↦ hp (hN hbad))
      have he : (fun s ↦ G s p) = (fun s ↦ Y s p) := by
        funext s
        simp [G, X, hp, hProfileEval]
      rw [he]
      exact hy
  have hGeq (s : S) : G s =ᵐ[ν.prod (gaussianReal 0 1)] Y s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with p hp
    simp [G, X, hp, hProfileEval]
  have hGgp := hYgp.congr (fun s ↦ (hGeq s).symm)
  have hEnv : MemLp (fun p : LInf (skeletonFunctionClass S) × ℝ ↦
      a * (‖p.1‖ + |p.2|)) 2 (ν.prod (gaussianReal 0 1)) := by
    have hZ : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two
    simpa only [Real.norm_eq_abs, id_eq, Pi.add_apply] using
      (((memLp_norm_of_lintegral_sq hν2).comp_fst (gaussianReal 0 1)).add
        (hZ.norm.comp_snd ν)).const_mul a
  have hSupm : Measurable (fun p ↦ ⨆ s : S, |G s p|) := by
    apply Measurable.iSup
    intro s
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (measurable_norm : Measurable (fun x : ℝ ↦ ‖x‖)).comp (hGm s)
  have hSup2 : MemLp (fun p ↦ ⨆ s : S, |G s p|) 2 (ν.prod (gaussianReal 0 1)) := by
    apply hEnv.of_le hSupm.aestronglyMeasurable
    have hall : ∀ᵐ p ∂ν.prod (gaussianReal 0 1), ∀ s, G s p = Y s p := ae_all_iff.mpr hGeq
    filter_upwards [hall] with p hp
    have hbdd : BddAbove (Set.range (fun s : S ↦ |G s p|)) :=
      ⟨a * (‖p.1‖ + |p.2|), by
        rintro _ ⟨s, rfl⟩
        change |G s p| ≤ _
        rw [hp s]
        exact hbound p s⟩
    have hs0 : 0 ≤ ⨆ s : S, |G s p| := (abs_nonneg (G s0 p)).trans (le_ciSup hbdd s0)
    rw [Real.norm_eq_abs, abs_of_nonneg hs0, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ha (add_nonneg (norm_nonneg _) (abs_nonneg _)))]
    exact ciSup_le (fun s ↦ by
      change |G s p| ≤ _
      rw [hp s]
      exact hbound p s)
  refine ⟨ν, hν, hB, G, hGm, fun p ↦ (hGgood p).1,
    fun p ↦ (hGgood p).2.1, fun p ↦ (hGgood p).2.2, hGgp, hSup2.integrable_sq,
    ⟨X, hXm, fun p s ↦ rfl⟩, hGeq⟩

end FullSkeleton

end EmpiricalProcess.WeightedGaussian
