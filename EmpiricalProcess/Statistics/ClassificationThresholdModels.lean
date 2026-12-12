/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationThresholdRates

/-!
# Noisy threshold classification with genuine finite margin

The input law is uniform on `[-1,1]`. The regression function is `1/2-x/4` on
the support, continued by clipping outside the support. Its Bayes classifier is
the strict threshold at zero. The mass within `t` of conditional probability
`1/2` is exactly `4t` for `0<t≤1/4`, giving a genuine margin exponent one.
The empirical risk minimizer ranges over the full uncountable threshold class.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MEstimators SupportVectorMachines
open scoped ENNReal

/-- Regression function for the genuine-margin threshold model. -/
noncomputable def realThresholdRegression (x : ℝ) : ℝ :=
  1 / 2 - max (-1) (min x 1) / 4

private theorem measurable_regression : Measurable realThresholdRegression := by
  unfold realThresholdRegression
  fun_prop

private theorem regression_bounds (x : ℝ) :
    (1 / 4 : ℝ) ≤ realThresholdRegression x ∧ realThresholdRegression x ≤ 3 / 4 := by
  have hlo : (-1 : ℝ) ≤ max (-1) (min x 1) := le_max_left _ _
  have hhi : max (-1 : ℝ) (min x 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  unfold realThresholdRegression
  constructor <;> linarith

private theorem regression_on {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    realThresholdRegression x = 1 / 2 - x / 4 := by
  unfold realThresholdRegression
  rw [min_eq_left hx.2, max_eq_right hx.1]

/-- Uniform input law on `[-1,1]`. -/
noncomputable def realThresholdInputLaw : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Icc (-1 : ℝ) 1)

instance isProbabilityMeasure_realThresholdInputLaw :
    IsProbabilityMeasure realThresholdInputLaw := by
  refine ⟨?_⟩
  calc
    realThresholdInputLaw univ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 := by
      norm_num [realThresholdInputLaw, Measure.smul_apply, Real.volume_Icc]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * 2) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ = 1 := by norm_num

/-- Binary labels whose conditional success probability is the regression function. -/
noncomputable def realThresholdLabelKernel : Kernel ℝ Bool where
  toFun x := ENNReal.ofReal (realThresholdRegression x) • Measure.dirac true +
    ENNReal.ofReal (1 - realThresholdRegression x) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_measure.2 fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_regression.ennreal_ofReal.mul_const _).add
      ((measurable_const.sub measurable_regression).ennreal_ofReal.mul_const _)

instance isMarkovKernel_realThresholdLabelKernel : IsMarkovKernel realThresholdLabelKernel := by
  refine ⟨fun x => ⟨?_⟩⟩
  change (ENNReal.ofReal (realThresholdRegression x) • Measure.dirac true +
    ENNReal.ofReal (1 - realThresholdRegression x) • Measure.dirac false) univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [(regression_bounds x).1])
    (by linarith [(regression_bounds x).2])]
  norm_num

theorem condProb_realThresholdLabelKernel (x : ℝ) :
    condProb realThresholdLabelKernel x = realThresholdRegression x := by
  change ((ENNReal.ofReal (realThresholdRegression x) • Measure.dirac true +
    ENNReal.ofReal (1 - realThresholdRegression x) • Measure.dirac false) {true}).toReal = _
  simp [ENNReal.toReal_ofReal (by linarith [(regression_bounds x).1] :
    0 ≤ realThresholdRegression x)]

theorem realThresholdLabelKernel_bayes :
    realThresholdClassifier 0 = bayesClassifier realThresholdLabelKernel := by
  funext x
  have he : (1 / 2 : ℝ) < realThresholdRegression x ↔ x < 0 := by
    have hclip : max (-1 : ℝ) (min x 1) < 0 ↔ x < 0 := by
      simp [max_lt_iff, min_lt_iff]
    unfold realThresholdRegression
    constructor
    · intro h
      exact hclip.1 (by linarith)
    · intro h
      have hc := hclip.2 h
      linarith
  change decide (x < 0) = decide (1 / 2 < condProb realThresholdLabelKernel x)
  simp only [condProb_realThresholdLabelKernel, he]

private theorem margin_on {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |condProb realThresholdLabelKernel x - 1 / 2| = |x| / 4 := by
  rw [condProb_realThresholdLabelKernel, regression_on hx]
  rw [show (1 / 2 : ℝ) - x / 4 - 1 / 2 = -x / 4 by ring, abs_div, abs_neg]
  norm_num

/-- **Genuine finite margin**: for `0<t≤1/4`, exactly `4t` of the input mass has
conditional label probability within `t` of `1/2`. -/
theorem realThreshold_margin_mass {t : ℝ} (_ht : 0 < t) (ht1 : t ≤ 1 / 4) :
    realThresholdInputLaw {x | |condProb realThresholdLabelKernel x - 1 / 2| < t} =
      ENNReal.ofReal (4 * t) := by
  have hA : MeasurableSet {x | |condProb realThresholdLabelKernel x - 1 / 2| < t} :=
    measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_condProb realThresholdLabelKernel).sub_const (1 / 2))) measurable_const
  have hset : {x | |condProb realThresholdLabelKernel x - 1 / 2| < t} ∩ Icc (-1 : ℝ) 1 =
      Ioo (-4 * t) (4 * t) := by
    ext x
    constructor
    · rintro ⟨ha, hx⟩
      change |condProb realThresholdLabelKernel x - 1 / 2| < t at ha
      rw [margin_on hx] at ha
      have h : |x| < 4 * t := by linarith
      exact ⟨by linarith [(abs_lt.1 h).1], (abs_lt.1 h).2⟩
    · intro hx
      have ha : |x| < 4 * t := abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
      have hb : |x| ≤ 1 := by linarith
      have hx' : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 hb
      refine ⟨?_, hx'⟩
      change |condProb realThresholdLabelKernel x - 1 / 2| < t
      rw [margin_on hx']
      linarith
  rw [realThresholdInputLaw, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul,
    hset, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem measureReal_realThreshold_margin_le (t : ℝ) (ht : 0 < t) :
    realThresholdInputLaw.real {x | |condProb realThresholdLabelKernel x - 1 / 2| < t} ≤
      4 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  rcases le_or_gt t (1 / 4) with h | h
  · rw [Measure.real, realThreshold_margin_mass ht h, ENNReal.toReal_ofReal (by positivity)]
  · exact measureReal_le_one.trans (by linarith)

/-- A separate noisy-label model with a positive gap around the Bayes threshold. -/
noncomputable def realThresholdGapKernel : Kernel ℝ Bool :=
  coinLabelKernel.comap (realThresholdClassifier 0) (measurable_realThresholdClassifier 0)

instance isMarkovKernel_realThresholdGapKernel : IsMarkovKernel realThresholdGapKernel := by
  unfold realThresholdGapKernel
  infer_instance

private theorem gap_model_bayes :
    realThresholdClassifier 0 = bayesClassifier realThresholdGapKernel := by
  funext x
  change decide (x < 0) = decide (1 / 2 < condProb coinLabelKernel (realThresholdClassifier 0 x))
  rw [condProb_coinLabelKernel]
  by_cases hx : x < 0 <;> norm_num [realThresholdClassifier, hx]

private theorem gap_model_gap :
    ∀ᵐ x ∂realThresholdInputLaw, (1 / 2 : ℝ) ≤ |2 * condProb realThresholdGapKernel x - 1| := by
  refine Eventually.of_forall fun x => ?_
  change (1 / 2 : ℝ) ≤ |2 * condProb coinLabelKernel (realThresholdClassifier 0 x) - 1|
  rw [condProb_coinLabelKernel]
  cases realThresholdClassifier 0 x <;> norm_num

/-- **Genuine-margin non-vacuity of the threshold rate**. The input law is
uniform on `[-1,1]`, the regression function is `1/2-x/4` on that interval,
and the data-dependent ERM ranges over every threshold in `[-1,1]`. All
finite-margin hypotheses hold with exponent one, and the excess-risk rate is `n^(-2/3)`. -/
theorem classification_rate_realThreshold_nonvacuous :
    let S := realThresholdClass (-1) 1
    let hs : S.Nonempty := realThresholdClass_nonempty (by norm_num)
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => realThresholdInputLaw ⊗ₘ realThresholdLabelKernel)
      fun n (ω : ℕ → ℝ × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifierOfSet S hs (fun i : Fin n => ω i)) z
            ∂(realThresholdInputLaw ⊗ₘ realThresholdLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier realThresholdLabelKernel) z
            ∂(realThresholdInputLaw ⊗ₘ realThresholdLabelKernel)) /
          powerClassificationRate 1 1 n := by
  let S := realThresholdClass (-1) 1
  have hs : S.Nonempty := realThresholdClass_nonempty (by norm_num)
  let P := realThresholdInputLaw ⊗ₘ realThresholdLabelKernel
  have hθ0 : bayesClassifier realThresholdLabelKernel ∈ S :=
    ⟨0, by norm_num, realThresholdLabelKernel_bayes⟩
  have hZ : ∀ i, Measurable fun ω : ℕ → ℝ × Bool => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → ℝ × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => P).map (fun ω : ℕ → ℝ × Bool => ω i) = P :=
    fun i => Measure.infinitePi_map_eval _ i
  have hnear := boundedOuterProb_ermClassifierOfSet_near
    (Pr := Measure.infinitePi fun _ : ℕ => P) (Z := fun i (ω : ℕ → ℝ × Bool) => ω i)
    S hs hθ0 (fun n => powerClassificationRate 1 1 n ^ 2) (fun _ => sq_nonneg _)
  exact classification_rate_realThreshold realThresholdInputLaw realThresholdLabelKernel
    hZ hind hlaw (a := -1) (b := 1) (t₀ := 0) (by norm_num) realThresholdLabelKernel_bayes
    (fun n ω => ermClassifierOfSet S hs (fun i : Fin n => ω i))
    (fun _ _ => ermClassifierOfSet_mem S hs _) (C := 4) (kap := 1) (by norm_num) one_pos
    measureReal_realThreshold_margin_le hnear

/-- **Bounded-away-margin non-vacuity at the `n⁻¹` excess-risk rate**. The same
uncountable threshold-class ERM is used with noisy step-regression labels whose
conditional error probability is `1/4`. Every endpoint hypothesis is discharged. -/
theorem classification_rate_realThreshold_boundedAway_nonvacuous :
    let S := realThresholdClass (-1) 1
    let hs : S.Nonempty := realThresholdClass_nonempty (by norm_num)
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => realThresholdInputLaw ⊗ₘ realThresholdGapKernel)
      fun n (ω : ℕ → ℝ × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifierOfSet S hs (fun i : Fin n => ω i)) z
            ∂(realThresholdInputLaw ⊗ₘ realThresholdGapKernel) -
          ∫ z, zeroOneLoss (bayesClassifier realThresholdGapKernel) z
            ∂(realThresholdInputLaw ⊗ₘ realThresholdGapKernel)) /
          boundedAwayClassificationRate 1 n := by
  let S := realThresholdClass (-1) 1
  have hs : S.Nonempty := realThresholdClass_nonempty (by norm_num)
  let P := realThresholdInputLaw ⊗ₘ realThresholdGapKernel
  have hθ0 : bayesClassifier realThresholdGapKernel ∈ S := ⟨0, by norm_num, gap_model_bayes⟩
  have hZ : ∀ i, Measurable fun ω : ℕ → ℝ × Bool => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → ℝ × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => P).map (fun ω : ℕ → ℝ × Bool => ω i) = P :=
    fun i => Measure.infinitePi_map_eval _ i
  have hnear := boundedOuterProb_ermClassifierOfSet_near
    (Pr := Measure.infinitePi fun _ : ℕ => P) (Z := fun i (ω : ℕ → ℝ × Bool) => ω i)
    S hs hθ0 (fun n => boundedAwayClassificationRate 1 n ^ 2) (fun _ => sq_nonneg _)
  exact classification_rate_realThreshold_boundedAway realThresholdInputLaw realThresholdGapKernel
    hZ hind hlaw (a := -1) (b := 1) (t₀ := 0) (by norm_num) gap_model_bayes
    (fun n ω => ermClassifierOfSet S hs (fun i : Fin n => ω i))
    (fun _ _ => ermClassifierOfSet_mem S hs _) (c := 1 / 2) (by norm_num) gap_model_gap hnear

end EmpiricalProcess.RateApplications
