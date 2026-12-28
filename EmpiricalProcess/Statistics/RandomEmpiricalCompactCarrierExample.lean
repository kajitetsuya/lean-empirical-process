/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCompactCarriers
import EmpiricalProcess.Probability.KleinRio
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Bootstrap.Inequality

/-!
# A cubic-graph empirical process with separated compact tests

This example distinguishes the neighborhood-only compact-testing relaxation of
Addendum 3.13.10 (van der Vaart and Wellner (2023), pp. 572–573) from the valid
retained-full-mass contract. The original ambient carrier is the whole real
product, whereas the compact testing union avoids the horizontal axis.

The criterion is jointly Borel and bounded on actual fair Boolean data. Its
deterministic normalized estimator approaches the axis along a cubic graph.
No claim against Theorem 3.13.9 with all its compact tests is made.
-/

namespace EmpiricalProcess.CompactCarrierExample

open MeasureTheory ProbabilityTheory Filter Topology Set Metric CompactCarriers
open scoped ENNReal NNReal

/-- The nonconstant actual Boolean observation. -/
def boolObservation (b : Bool) : ℝ := if b then 1 else 0

/-- A Borel positive cubic graph in the actual parameter space. -/
def cubicRegion : Set (ℝ × ℝ) := {η | 0 < η.1 ∧ η.2 = η.1 ^ 3}

/-- The fixed criterion family has no sample-size parameter. -/
noncomputable def criterion (η : ℝ × ℝ) (b : Bool) : ℝ := by
  classical
  exact cubicRegion.indicator (fun _ => (1 : ℝ)) η * boolObservation b

/-- The graph is Borel; no exceptional nonmeasurable parameter set is used. -/
theorem measurableSet_cubicRegion : MeasurableSet cubicRegion :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) (show Continuous (fun p : ℝ × ℝ => p.1) from continuous_fst)).measurableSet.inter
    (isClosed_eq continuous_snd (continuous_fst.pow 3)).measurableSet

/-- Actual JOINT parameter/data measurability of the criterion. -/
theorem measurable_criterion_joint :
    Measurable (fun p : (ℝ × ℝ) × Bool => criterion p.1 p.2) := by
  exact ((measurable_const.indicator measurableSet_cubicRegion).comp measurable_fst).mul
    ((measurable_of_countable boolObservation).comp measurable_snd)

/-- Every actual function is bounded by one. -/
theorem abs_criterion_le_one (η : ℝ × ℝ) (b : Bool) : |criterion η b| ≤ 1 := by
  classical
  by_cases hη : η ∈ cubicRegion
  · simp only [criterion, indicator_of_mem hη, one_mul]
    cases b <;> norm_num [boolObservation]
  · simp [criterion, hη]

/-- All means are proper under the actual fair law. -/
theorem integrable_criterion (η : ℝ × ℝ) : Integrable (criterion η) KleinRio.fairCoin :=
  Integrable.of_finite

/-- The original base function is exactly zero. -/
theorem criterion_zero : criterion (0 : ℝ × ℝ) = (0 : Bool → ℝ) := by
  ext b
  simp [criterion, cubicRegion]

/-- The actual inverse-square-root step, totalized at zero. -/
noncomputable def step (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

/-- The actual estimator, with its finite-prefix convention stated explicitly. -/
noncomputable def estimator (n : ℕ) : ℝ × ℝ :=
  if n = 0 then 0 else (step n, step n ^ 3)

/-- The normalized deterministic local parameter on the SAME sample space. -/
noncomputable def normalizedEstimator (n : ℕ) : ℝ × ℝ := Real.sqrt n • estimator n

private theorem step_sq_mul {n : ℕ} (hn : 0 < n) : step n ^ 2 * (n : ℝ) = 1 := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  calc step n ^ 2 * (n : ℝ) = step n ^ 2 * (Real.sqrt n) ^ 2 := by rw [hsq]
    _ = 1 := by dsimp [step]; field_simp [hs.ne']

private theorem scaled_cubic_iff {n : ℕ} (hn : 0 < n) (h : ℝ × ℝ) :
    step n • h ∈ cubicRegion ↔ 0 < h.1 ∧ h.2 * (n : ℝ) = h.1 ^ 3 := by
  have ht : 0 < step n := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  change (0 < step n * h.1 ∧ step n * h.2 = (step n * h.1) ^ 3) ↔ _
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨(mul_pos_iff_of_pos_left ht).1 hp, ?_⟩
    have he0 : step n * h.2 = step n * (step n ^ 2 * h.1 ^ 3) := by
      calc step n * h.2 = (step n * h.1) ^ 3 := he
        _ = _ := by ring
    have he1 : h.2 = step n ^ 2 * h.1 ^ 3 := mul_left_cancel₀ ht.ne' he0
    calc h.2 * (n : ℝ) = (step n ^ 2 * (n : ℝ)) * h.1 ^ 3 := by rw [he1]; ring
      _ = h.1 ^ 3 := by rw [step_sq_mul hn, one_mul]
  · rintro ⟨hp, he⟩
    refine ⟨mul_pos ht hp, ?_⟩
    have he1 : h.2 = step n ^ 2 * h.1 ^ 3 := by
      calc h.2 = (step n ^ 2 * (n : ℝ)) * h.2 := by rw [step_sq_mul hn, one_mul]
        _ = step n ^ 2 * (h.2 * (n : ℝ)) := by ring
        _ = step n ^ 2 * h.1 ^ 3 := by rw [he]
    calc step n * h.2 = step n * (step n ^ 2 * h.1 ^ 3) := by rw [he1]
      _ = (step n * h.1) ^ 3 := by ring

/-- The normalized estimator is `(1,1/n)` at every positive sample size. -/
theorem normalizedEstimator_pos {n : ℕ} (hn : 0 < n) :
    normalizedEstimator n = (1, (n : ℝ)⁻¹) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hst : Real.sqrt n * step n = 1 := by
    exact mul_inv_cancel₀ hs.ne'
  have ht2 : step n ^ 2 = (n : ℝ)⁻¹ := by
    calc step n ^ 2 = step n ^ 2 * (n : ℝ) * (n : ℝ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), mul_one]
      _ = (n : ℝ)⁻¹ := by rw [step_sq_mul hn, one_mul]
  unfold normalizedEstimator
  rw [estimator, ite_eq_right hn.ne']
  apply Prod.ext
  · change Real.sqrt n * step n = 1
    exact hst
  · change Real.sqrt n * step n ^ 3 = (n : ℝ)⁻¹
    calc Real.sqrt n * step n ^ 3 = (Real.sqrt n * step n) * step n ^ 2 := by ring
      _ = (n : ℝ)⁻¹ := by rw [hst, one_mul, ht2]

/-- The actual normalized local parameter converges to the axis point. -/
theorem tendsto_normalizedEstimator :
    Tendsto normalizedEstimator atTop (𝓝 axisLimitPoint) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => ((1 : ℝ), (n : ℝ)⁻¹)) atTop (𝓝 ((1 : ℝ), 0)) :=
    tendsto_const_nhds.prodMk_nhds ht
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (normalizedEstimator_pos hn).symm

/-- Its weak law is derived on an arbitrary probability space, not assumed. -/
theorem weakConv_normalizedEstimator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    WeakConv (fun _ : ℕ => μ) (fun n (_ : Ω) => normalizedEstimator n) atTop
      (Measure.dirac axisLimitPoint) := by
  apply (weakConv_dirac_iff axisLimitPoint).2
  intro ε hε
  have hc : Tendsto (fun _ : ℕ => axisLimitPoint) atTop (𝓝 axisLimitPoint) :=
    tendsto_const_nhds
  have hd : Tendsto (fun n => dist (normalizedEstimator n) axisLimitPoint) atTop (𝓝 0) :=
    by simpa only [dist_self] using tendsto_normalizedEstimator.dist hc
  have he := (tendsto_order.1 hd).2 ε hε
  refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr' ?_
  filter_upwards [he] with n hn
  simp only [not_lt_of_ge hn.le, ofPred_false, measure_empty]

/-- The criterion is the nonconstant observation at EVERY positive sample size. -/
theorem criterion_estimator {n : ℕ} (hn : 0 < n) : criterion (estimator n) = boolObservation := by
  classical
  have hr : estimator n ∈ cubicRegion := by
    simp only [estimator, ite_eq_right hn.ne', cubicRegion, mem_ofPred_eq]
    exact ⟨inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn)), trivial⟩
  ext b
  simp only [criterion, indicator_of_mem hr, one_mul]

/-- Condition (i) holds for EVERY fixed direction in the whole ambient plane. -/
theorem criterion_fixedRay_eventually_zero (h : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, criterion (step n • h) = (0 : Bool → ℝ) := by
  classical
  obtain ⟨N, hN⟩ := (subsingleton_scaledCubic_hits h.1 h.2).finite.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have hpos : 0 < n := (Nat.zero_le N).trans_lt hn
  have hr : step n • h ∉ cubicRegion := by
    intro hh
    exact (not_le_of_gt hn) (hN ((scaled_cubic_iff hpos h).1 hh))
  ext b
  simp [criterion, hr]

/-- The ORIGINAL base-subtracted process is the ordinary Boolean empirical process. -/
theorem empProc_estimator {n : ℕ} (hn : 0 < n) (y : Fin n → Bool) :
    empProc KleinRio.fairCoin (criterion (estimator n) - criterion 0) y =
      empProc KleinRio.fairCoin boolObservation y := by
  rw [criterion_estimator hn, criterion_zero, sub_zero]

/-- An explicit constant-in-data envelope for the ACTUAL parameter ball.
The zero branch certifies that the entire ball misses the scaled cubic graph;
otherwise the value one bounds every difference. Index zero is explicitly zero. -/
noncomputable def localEnvelope (n : ℕ) (h₀ : ℝ × ℝ) (δ : ℝ) (_b : Bool) : ℝ := by
  classical
  exact if n = 0 then 0 else
    if δ < |h₀.2| ∧ (|h₀.1| + δ) ^ 3 / (n : ℝ) < |h₀.2| - δ then 0 else 1

private theorem abs_criterion_sub_le_one (u v : ℝ × ℝ) (b : Bool) :
    |criterion u b - criterion v b| ≤ 1 := by
  classical
  by_cases hu : u ∈ cubicRegion <;> by_cases hv : v ∈ cubicRegion <;>
    cases b <;> simp [criterion, hu, hv, boolObservation]

private theorem not_mem_scaled_cubic_of_separated {n : ℕ} (hn : 0 < n)
    {h₀ h : ℝ × ℝ} {δ : ℝ}
    (hcut : δ < |h₀.2| ∧ (|h₀.1| + δ) ^ 3 / (n : ℝ) < |h₀.2| - δ)
    (hdist : ‖h - h₀‖ < δ) : step n • h ∉ cubicRegion := by
  intro hr
  have hg := (scaled_cubic_iff hn h).1 hr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1le : |h.1 - h₀.1| ≤ ‖h - h₀‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (h - h₀)
  have hd2le : |h.2 - h₀.2| ≤ ‖h - h₀‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (h - h₀)
  have hd1 : |h.1 - h₀.1| < δ := hd1le.trans_lt hdist
  have hd2 : |h.2 - h₀.2| < δ := hd2le.trans_lt hdist
  have ha : |h.1| ≤ |h₀.1| + δ := by
    calc |h.1| = |h₀.1 + (h.1 - h₀.1)| := congrArg abs (by ring)
      _ ≤ |h₀.1| + |h.1 - h₀.1| := abs_add_le _ _
      _ ≤ |h₀.1| + δ := by linarith
  have hb : |h₀.2| - δ < |h.2| := by
    have he : |h₀.2| ≤ |h.2| + |h.2 - h₀.2| := by
      calc |h₀.2| = |h.2 - (h.2 - h₀.2)| := congrArg abs (by ring)
        _ ≤ |h.2| + |h.2 - h₀.2| := abs_sub _ _
    linarith
  have habs : |h.2| * (n : ℝ) = |h.1| ^ 3 := by
    simpa only [abs_mul, abs_of_pos hnR, abs_pow] using congrArg abs hg.2
  have hdiv : |h.2| = |h.1| ^ 3 / (n : ℝ) := (eq_div_iff hnR.ne').2 habs
  have hupper : |h.2| ≤ (|h₀.1| + δ) ^ 3 / (n : ℝ) := by
    rw [hdiv]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 3) hnR.le
  exact (not_lt_of_ge hupper) (hcut.2.trans hb)

/-- Every actual envelope is nonnegative. -/
theorem localEnvelope_nonneg (n : ℕ) (h₀ : ℝ × ℝ) (δ : ℝ) (b : Bool) :
    0 ≤ localEnvelope n h₀ δ b := by
  classical
  unfold localEnvelope
  split_ifs <;> norm_num

/-- Properness holds at every index and radius, including the finite prefix. -/
theorem integrable_localEnvelope (n : ℕ) (h₀ : ℝ × ℝ) (δ : ℝ) :
    Integrable (localEnvelope n h₀ δ) KleinRio.fairCoin := Integrable.of_finite

/-- The envelope dominates the ACTUAL difference, including its anchor value. -/
theorem localEnvelope_dominate (n : ℕ) (h₀ h : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ‖h - h₀‖ < δ) (b : Bool) :
    |criterion (step n • h) b - criterion (step n • h₀) b| ≤ localEnvelope n h₀ δ b := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [step, localEnvelope]
  by_cases hcut : δ < |h₀.2| ∧ (|h₀.1| + δ) ^ 3 / (n : ℝ) < |h₀.2| - δ
  · have hh := not_mem_scaled_cubic_of_separated (Nat.pos_of_ne_zero hn) hcut hdist
    have hbase := not_mem_scaled_cubic_of_separated (Nat.pos_of_ne_zero hn) hcut
      (show ‖h₀ - h₀‖ < δ by rw [sub_self, norm_zero]; exact hδ)
    simp [criterion, hh, hbase, localEnvelope, hn, hcut]
  · simpa only [localEnvelope, ite_eq_right hn, ite_eq_right hcut] using
      abs_criterion_sub_le_one (step n • h) (step n • h₀) b

/-- Condition (ii) follows from an EXACT zero centered process of constants. -/
theorem empProc_localEnvelope_eq_zero (n : ℕ) (h₀ : ℝ × ℝ) (δ : ℝ) (y : Fin n → Bool) :
    empProc KleinRio.fairCoin (localEnvelope n h₀ δ) y = 0 := by
  classical
  unfold localEnvelope
  split_ifs <;> exact RandomEmpirical.empProc_const_eq_zero (P := KleinRio.fairCoin) _ y

/-- Every listed compact has a uniform zero envelope eventually, for ANY
positive null radius path. No monotonicity of the path is needed for this fact. -/
theorem eventually_localEnvelope_zero_on_box (m : ℕ) {a : ℕ → ℝ}
    (hpos : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ h₀ ∈ offAxisBox m, ∀ b, localEnvelope n h₀ (a n) b = 0 := by
  classical
  let c : ℝ := ((m : ℝ) + 1)⁻¹
  let R : ℝ := (m : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall := (tendsto_order.1 ha).2 (min 1 (c / 2)) (lt_min one_pos (half_pos hc))
  have hdiv : Tendsto (fun n : ℕ => (R + 1) ^ 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlarge := (tendsto_order.1 hdiv).2 (c / 2) (half_pos hc)
  filter_upwards [hsmall, hlarge, eventually_gt_atTop 0] with n hn hnlarge hnpos
  intro h₀ hh b
  have hd1 : a n < 1 := hn.trans_le (min_le_left _ _)
  have hd2 : a n < c / 2 := hn.trans_le (min_le_right _ _)
  have hb : c ≤ |h₀.2| := hh.2.2
  have hδb : a n < |h₀.2| := by linarith
  have hupper : (|h₀.1| + a n) ^ 3 / (n : ℝ) < |h₀.2| - a n := by
    calc (|h₀.1| + a n) ^ 3 / (n : ℝ) ≤ (R + 1) ^ 3 / (n : ℝ) := by
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (hpos n).le)
              (add_le_add hh.1 hd1.le) 3) (Nat.cast_nonneg n)
      _ < c / 2 := hnlarge
      _ < |h₀.2| - a n := by linarith
  have hcut : a n < |h₀.2| ∧ (|h₀.1| + a n) ^ 3 / (n : ℝ) < |h₀.2| - a n :=
    ⟨hδb, hupper⟩
  simp only [localEnvelope, ite_eq_right hnpos.ne', ite_eq_left hcut]

/-- Fixed-direction condition (i) on the WHOLE original ambient carrier,
for the actual criterion and any sample map. -/
theorem tendsto_measure_abs_empProc_direction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (obs : ℕ → Ω → Bool) (h₀ : ℝ × ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | x < |empProc KleinRio.fairCoin
      (criterion (step n • h₀) - criterion 0) (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr' ?_
  filter_upwards [criterion_fixedRay_eventually_zero h₀] with n hn
  simp [hn, criterion_zero, empProc, not_lt_of_ge hx.le]

/-- Condition (ii) for EVERY ambient anchor and EVERY positive radius.
The stronger equality holds at all radii because the data envelope is constant. -/
theorem tendsto_measure_abs_empProc_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (obs : ℕ → Ω → Bool) (h₀ : ℝ × ℝ) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | x < |empProc KleinRio.fairCoin
      (localEnvelope n h₀ δ) (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  simpa only [empProc_localEnvelope_eq_zero, abs_zero, not_lt_of_ge hx.le,
    ofPred_false, measure_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- The exact uniform-epsilon condition (iii) on EACH listed compact,
for the SAME actual envelope and every positive null path. -/
theorem eventually_integral_envelope_le (m : ℕ) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (ha : Tendsto a atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h₀ ∈ offAxisBox m,
      Real.sqrt n * ∫ b, localEnvelope n h₀ (a n) b ∂KleinRio.fairCoin ≤ ε := by
  filter_upwards [eventually_localEnvelope_zero_on_box m hpos ha] with n hn
  intro h₀ hh
  have he : localEnvelope n h₀ (a n) = (0 : Bool → ℝ) := funext (hn h₀ hh)
  simpa only [he, Pi.zero_apply, integral_zero, mul_zero] using hε.le

private theorem boolUniform_eq_fairCoin : boolUniform = KleinRio.fairCoin := by
  refine Measure.ext_of_singleton fun b => ?_
  cases b <;> simp [boolUniform, KleinRio.fairCoin]

private theorem fairPi_eq_rademacher (n : ℕ) :
    (Measure.pi fun _ : Fin n => KleinRio.fairCoin) = rademacherMeasure n := by
  rw [rademacherMeasure_eq_pi, boolUniform_eq_fairCoin]

/-- The actual signed scale is `1/(2 sqrt n)`, including its zero convention. -/
noncomputable def signStatistic (n : ℕ) (y : Fin n → Bool) : ℝ :=
  (step n / 2) * ∑ i, boolSign (y i)

private theorem integral_boolObservation :
    (∫ b, boolObservation b ∂KleinRio.fairCoin) = 1 / 2 := by
  rw [KleinRio.integral_fairCoin]
  norm_num [boolObservation]

private theorem centeredObservation (b : Bool) :
    boolObservation b - 1 / 2 = (1 / 2 : ℝ) * boolSign b := by
  cases b <;> norm_num [boolObservation, boolSign]

/-- The Boolean empirical process has the ACTUAL half-Rademacher normalization. -/
theorem empProc_boolObservation_eq_signStatistic (n : ℕ) (y : Fin n → Bool) :
    empProc KleinRio.fairCoin boolObservation y = signStatistic n y := by
  rw [empProc, integral_boolObservation]
  simp_rw [centeredObservation]
  rw [← Finset.mul_sum]
  simp only [signStatistic, step]
  ring

private theorem integral_signSum_sq (n : ℕ) :
    (∫ y, (∑ i : Fin n, boolSign (y i)) ^ 2 ∂rademacherMeasure n) = n := by
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  simpa [a, EuclideanSpace.real_norm_sq_eq] using integral_sum_boolSign_sq a

private theorem integral_signSum_fourth_le (n : ℕ) :
    (∫ y, (∑ i : Fin n, boolSign (y i)) ^ 4 ∂rademacherMeasure n) ≤ 3 * (n : ℝ) ^ 2 := by
  have hsum : (∑ y : Fin n → Bool, (∑ i : Fin n, boolSign (y i)) ^ 4) ≤
      (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2) := by
    have h := sum_rademacher_pow_four_le (fun _ : Fin n => (1 : ℝ)) (fun _ => zero_le_one)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] using h
  calc
    (∫ y, (∑ i : Fin n, boolSign (y i)) ^ 4 ∂rademacherMeasure n) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, (∑ i : Fin n, boolSign (y i)) ^ 4 := by
      rw [rademacherMeasure, integral_smul_measure, integral_count]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 * (n : ℝ) ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul]

/-- The proper exact second moment at every positive sample size. -/
theorem integral_signStatistic_sq {n : ℕ} (hn : 0 < n) :
    (∫ y, signStatistic n y ^ 2 ∂rademacherMeasure n) = 1 / 4 := by
  calc
    (∫ y, signStatistic n y ^ 2 ∂rademacherMeasure n) =
        (step n / 2) ^ 2 * (n : ℝ) := by
      simp only [signStatistic, mul_pow, integral_const_mul, integral_signSum_sq]
    _ = (step n ^ 2 * (n : ℝ)) / 4 := by ring
    _ = 1 / 4 := by rw [step_sq_mul hn]

/-- The proper sharp fourth-moment bound comes from the PUBLIC finite
Rademacher fourth-moment inequality, not an assumed CLT. -/
theorem integral_signStatistic_pow_four_le {n : ℕ} (hn : 0 < n) :
    (∫ y, signStatistic n y ^ 4 ∂rademacherMeasure n) ≤ 3 / 16 := by
  calc
    (∫ y, signStatistic n y ^ 4 ∂rademacherMeasure n) =
        (step n / 2) ^ 4 * ∫ y, (∑ i : Fin n, boolSign (y i)) ^ 4
          ∂rademacherMeasure n := by
      simp only [signStatistic, mul_pow, integral_const_mul]
    _ ≤ (step n / 2) ^ 4 * (3 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_signSum_fourth_le n) (by positivity)
    _ = 3 * (step n ^ 2 * (n : ℝ)) ^ 2 / 16 := by ring
    _ = 3 / 16 := by rw [step_sq_mul hn]; norm_num

/-- Uniform measurable finite-sample anti-concentration from PROPER moments.
The elementary square inequality is applied before taking expectations. -/
theorem measure_signStatistic_gt {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 12) ≤ rademacherMeasure n
      {y | 1 / (2 * Real.sqrt 2) < |signStatistic n y|} := by
  classical
  let Z := signStatistic n
  let E : Set (Fin n → Bool) := {y | 1 / (2 * Real.sqrt 2) < |Z y|}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_of_countable Z))
  have ha2 : (1 / (2 * Real.sqrt 2)) ^ 2 = (1 / 8 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpoint : ∀ y, Z y ^ 2 ≤ 1 / 8 + (1 / 3) * Z y ^ 4 +
      (3 / 4) * E.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      nlinarith [sq_nonneg (Z y ^ 2 - 3 / 2)]
    · rw [indicator_of_notMem hy]
      have habs : |Z y| ≤ 1 / (2 * Real.sqrt 2) := not_lt.1 hy
      have hsmall : Z y ^ 2 ≤ (1 / 8 : ℝ) := by
        calc Z y ^ 2 = |Z y| ^ 2 := by rw [sq_abs]
          _ ≤ (1 / (2 * Real.sqrt 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 / 8 := ha2
      nlinarith [sq_nonneg (Z y ^ 2)]
  have hint : (∫ y, Z y ^ 2 ∂rademacherMeasure n) ≤
      ∫ y, 1 / 8 + (1 / 3) * Z y ^ 4 +
        (3 / 4) * E.indicator (fun _ => (1 : ℝ)) y ∂rademacherMeasure n :=
    integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hrhs : (∫ y, 1 / 8 + (1 / 3) * Z y ^ 4 +
        (3 / 4) * E.indicator (fun _ => (1 : ℝ)) y ∂rademacherMeasure n) =
      1 / 8 + (1 / 3) * (∫ y, Z y ^ 4 ∂rademacherMeasure n) +
        (3 / 4) * (rademacherMeasure n E).toReal := by
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_indicator_const (1 : ℝ) hEm]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one, one_mul]
  rw [hrhs] at hint
  have htwo : (∫ y, Z y ^ 2 ∂rademacherMeasure n) = 1 / 4 := integral_signStatistic_sq hn
  have hfour : (∫ y, Z y ^ 4 ∂rademacherMeasure n) ≤ 3 / 16 :=
    integral_signStatistic_pow_four_le hn
  have hp : (1 / 12 : ℝ) ≤ (rademacherMeasure n E).toReal := by nlinarith
  calc ENNReal.ofReal (1 / 12) ≤ ENNReal.ofReal (rademacherMeasure n E).toReal :=
        ENNReal.ofReal_le_ofReal hp
    _ = rademacherMeasure n E := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- The lower bound concerns the ORIGINAL Boolean empirical process under
its actual finite iid law, not an auxiliary Gaussian law. -/
theorem measure_empProc_boolObservation_ge {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 12) ≤ (Measure.pi fun _ : Fin n => KleinRio.fairCoin)
      {y | 1 / (2 * Real.sqrt 2) < |empProc KleinRio.fairCoin boolObservation y|} := by
  simpa only [fairPi_eq_rademacher, empProc_boolObservation_eq_signStatistic] using
    measure_signStatistic_gt hn

/-- The ORIGINAL base-subtracted statistic on the actual infinite iid data space. -/
noncomputable def centeredStatistic (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  empProc KleinRio.fairCoin (criterion (estimator n) - criterion 0)
    (fun i : Fin n => canonSample i ω)

/-- The original event is measurable; its probability is also its outer probability. -/
theorem measurable_centeredStatistic (n : ℕ) : Measurable (centeredStatistic n) := by
  have hf : Measurable (fun y : Fin n → Bool =>
      empProc KleinRio.fairCoin (criterion (estimator n) - criterion 0) y) :=
    measurable_of_countable _
  exact hf.comp (measurable_pi_iff.2 fun i => measurable_canonSample i)

/-- The uniform lower bound is on the actual ORIGINAL canonical-sample event.
Only the proved CANONICAL finite-prefix projection equality is used. -/
theorem measure_centeredStatistic_ge {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 12) ≤ canonLaw KleinRio.fairCoin
      {ω | 1 / (2 * Real.sqrt 2) < |centeredStatistic n ω|} := by
  have hfin := measure_empProc_boolObservation_ge hn
  have hproj := canonLaw_preimage_seqTake KleinRio.fairCoin n
    {y | 1 / (2 * Real.sqrt 2) < |empProc KleinRio.fairCoin boolObservation y|}
  rw [← hproj] at hfin
  have hseq (ω : ℕ → Bool) : seqTake n ω = (fun i : Fin n => canonSample i ω) := by
    funext i
    rfl
  simpa only [centeredStatistic, empProc_estimator hn, mem_ofPred_eq, hseq] using hfin

/-- Failure is derived from actual finite-sample probabilities, not a supplied CLT. -/
theorem not_tendsto_centeredStatistic :
    ¬ Tendsto (fun n => canonLaw KleinRio.fairCoin
      {ω | 1 / (2 * Real.sqrt 2) < |centeredStatistic n ω|}) atTop (𝓝 0) := by
  intro ht
  have hp : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 12) :=
    ENNReal.ofReal_pos.2 (by norm_num)
  have he := (tendsto_order.1 ht).2 (ENNReal.ofReal (1 / 12)) hp
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop 0).and he).exists
  exact (not_lt_of_ge (measure_centeredStatistic_ge hn)) hlt

/-- A positive antitone null path that witnesses failure of the ORIGINAL compact test. -/
noncomputable def badRadius (n : ℕ) : ℝ := 3 / ((n : ℝ) + 1)

/-- In particular the radius is positive at index zero. -/
theorem badRadius_pos (n : ℕ) : 0 < badRadius n := by unfold badRadius; positivity

/-- The offending path meets the printed decreasing-path convention. -/
theorem antitone_badRadius : Antitone badRadius := by
  intro m n hmn
  have h : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  simpa only [badRadius, div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)

/-- The exact path tends to zero, without an undefined `2/n` initial convention. -/
theorem tendsto_badRadius : Tendsto badRadius atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun n : ℕ => 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (3 : ℝ)
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  simp only [badRadius, div_eq_mul_inv, one_mul]

private theorem normalizedEstimator_mem_axisBall {n : ℕ} (hn : 0 < n) :
    ‖normalizedEstimator n - axisLimitPoint‖ < badRadius n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hsmall : (n : ℝ)⁻¹ < badRadius n := by
    have h : 1 / (n : ℝ) < 3 / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ hnR (by positivity)).2 (by nlinarith)
    simpa only [badRadius, one_div] using h
  rw [normalizedEstimator_pos hn]
  simpa only [axisLimitPoint, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs,
    sub_self, sub_zero, abs_zero, abs_of_pos (inv_pos.2 hnR),
    max_eq_right (inv_nonneg.2 hnR.le)] using hsmall

private theorem step_normalizedEstimator {n : ℕ} (hn : 0 < n) :
    step n • normalizedEstimator n = estimator n := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [normalizedEstimator, smul_smul, step, inv_mul_cancel₀ hs.ne', one_smul]

private theorem criterion_scaled_axis {n : ℕ} (hn : 0 < n) :
    criterion (step n • axisLimitPoint) = (0 : Bool → ℝ) := by
  have hr : step n • axisLimitPoint ∉ cubicRegion := by
    intro h
    have hh := (scaled_cubic_iff hn axisLimitPoint).1 h
    norm_num [axisLimitPoint] at hh
  ext b
  simp [criterion, hr]

/-- ANY actual ball envelope at the axis has mean at least one half.
This explains why the original Theorem 3.13.9 compact test cannot hold, even
if a better envelope than the displayed one were chosen. -/
theorem half_le_integral_axisEnvelope {n : ℕ} (hn : 0 < n) {F : Bool → ℝ}
    (hF : ∀ h : ℝ × ℝ, ‖h - axisLimitPoint‖ < badRadius n → ∀ b,
      |criterion (step n • h) b - criterion (step n • axisLimitPoint) b| ≤ F b) :
    (1 / 2 : ℝ) ≤ ∫ b, F b ∂KleinRio.fairCoin := by
  have hbound : ∀ b, boolObservation b ≤ F b := by
    intro b
    have h := hF (normalizedEstimator n) (normalizedEstimator_mem_axisBall hn) b
    rw [step_normalizedEstimator hn, criterion_estimator hn, criterion_scaled_axis hn] at h
    have hb : 0 ≤ boolObservation b := by cases b <;> norm_num [boolObservation]
    simpa only [Pi.zero_apply, sub_zero, abs_of_nonneg hb] using h
  rw [← integral_boolObservation]
  exact integral_mono Integrable.of_finite Integrable.of_finite hbound

/-- The actual envelope mean on the missing singleton compact stays bounded below. -/
theorem axis_localEnvelope_mean_lower {n : ℕ} (hn : 0 < n) :
    (1 / 2 : ℝ) ≤ Real.sqrt n *
      ∫ b, localEnvelope n axisLimitPoint (badRadius n) b ∂KleinRio.fairCoin := by
  have hmean : (1 / 2 : ℝ) ≤
      ∫ b, localEnvelope n axisLimitPoint (badRadius n) b ∂KleinRio.fairCoin :=
    half_le_integral_axisEnvelope hn fun h hh b =>
      localEnvelope_dominate n axisLimitPoint h (badRadius_pos n) hh b
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hs hmean (by norm_num) (Real.sqrt_nonneg _)

/-- The ORIGINAL condition (iii) fails at compact `{z}` along the explicitly
positive antitone path. The valid Theorem 3.13.9 hypotheses are NOT refuted. -/
theorem not_eventually_integral_envelope_le_axis :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ h₀ ∈ ({axisLimitPoint} : Set (ℝ × ℝ)), Real.sqrt n *
        ∫ b, localEnvelope n h₀ (badRadius n) b ∂KleinRio.fairCoin ≤ ε) := by
  intro h
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and (h (1 / 4) (by norm_num))).exists
  have hlo := axis_localEnvelope_mean_lower hn
  have hhi := he axisLimitPoint (mem_singleton axisLimitPoint)
  nlinarith

/-- The original estimators also converge to the stated base parameter. -/
theorem tendsto_estimator : Tendsto estimator atTop (𝓝 (0 : ℝ × ℝ)) := by
  have ht : Tendsto step atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hp : Tendsto (fun n => (step n, step n ^ 3)) atTop (𝓝 ((0 : ℝ), 0)) := by
    simpa only [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] using ht.prodMk_nhds (ht.pow 3)
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [estimator, ite_eq_right hn.ne']

/-- An explicit counterexample to the NEIGHBORHOOD-ONLY compact-testing
contract, with singleton theta and original carrier `H₀ = univ`. The actual
testing union has mass ZERO, despite full mass of every open-neighborhood union.
All point conditions hold on the WHOLE ambient space and every listed compact
passes condition (iii), but the ORIGINAL random empirical conclusion fails.

This is an interpretation-dependent Addendum 3.13.10 statement (van der Vaart
and Wellner (2023), pp. 572–573), not a refutation of Theorem 3.13.9. It does
NOT satisfy full mass on the reduced testing union. Under that retained-support
hypothesis the separate full-mass compact-carrier consumer is valid. -/
theorem neighborhoodOnly_counterexample :
    IsSigmaCompact (univ : Set (ℝ × ℝ)) ∧
    MeasurableSet (univ : Set (ℝ × ℝ)) ∧
    Measure.dirac axisLimitPoint (univ : Set (ℝ × ℝ)) = 1 ∧
    ((∀ i : ℕ, Measurable (canonSample i : (ℕ → Bool) → Bool)) ∧
      iIndepFun (canonSample : ℕ → (ℕ → Bool) → Bool) (canonLaw KleinRio.fairCoin) ∧
      ∀ i : ℕ, (canonLaw KleinRio.fairCoin).map (canonSample i) = KleinRio.fairCoin) ∧
    (Measurable (fun p : (ℝ × ℝ) × Bool => criterion p.1 p.2) ∧
      (∀ η b, |criterion η b| ≤ 1) ∧ ∀ η, Integrable (criterion η) KleinRio.fairCoin) ∧
    (∀ n, Measurable (fun _ω : ℕ → Bool => estimator n)) ∧
    Tendsto estimator atTop (𝓝 (0 : ℝ × ℝ)) ∧
    WeakConv (fun _ : ℕ => canonLaw KleinRio.fairCoin)
      (fun n (_ω : ℕ → Bool) => Real.sqrt n • (estimator n - 0)) atTop
      (Measure.dirac axisLimitPoint) ∧
    ((∀ m, IsCompact (offAxisBox m)) ∧ Monotone offAxisBox ∧
      (∀ δ : ℝ, 0 < δ → Measure.dirac axisLimitPoint
        (⋃ m, thickening δ (offAxisBox m)) = 1) ∧
      Measure.dirac axisLimitPoint (⋃ m, offAxisBox m) = 0) ∧
    (∀ n h₀ h, ∀ δ : ℝ, 0 < δ → ‖h - h₀‖ < δ → ∀ b,
      |criterion (step n • h) b - criterion (step n • h₀) b| ≤ localEnvelope n h₀ δ b) ∧
    (∀ n h₀ δ, Integrable (localEnvelope n h₀ δ) KleinRio.fairCoin) ∧
    (∀ h₀ : ℝ × ℝ, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => canonLaw KleinRio.fairCoin
      {ω | ∃ _θ : Unit, x < |empProc KleinRio.fairCoin
        (criterion (step n • h₀) - criterion 0) (fun i : Fin n => canonSample i ω)|})
      atTop (𝓝 0)) ∧
    (∀ h₀ : ℝ × ℝ, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ => canonLaw KleinRio.fairCoin {ω | ∃ _θ : Unit,
        x < |empProc KleinRio.fairCoin (localEnvelope n h₀ δ)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0)) ∧
    (∀ m, ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) →
      Antitone a → Tendsto a atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop,
        ∀ _θ : Unit, ∀ h₀ ∈ offAxisBox m, Real.sqrt n *
          ∫ b, localEnvelope n h₀ (a n) b ∂KleinRio.fairCoin ≤ ε) ∧
    (∀ n, Measurable (centeredStatistic n)) ∧
    (∀ n, 0 < n → ENNReal.ofReal (1 / 12) ≤ canonLaw KleinRio.fairCoin
      {ω | ∃ _θ : Unit, 1 / (2 * Real.sqrt 2) < |centeredStatistic n ω|}) ∧
    (¬ Tendsto (fun n => canonLaw KleinRio.fairCoin
      {ω | ∃ _θ : Unit, 1 / (2 * Real.sqrt 2) < |centeredStatistic n ω|}) atTop (𝓝 0)) ∧
    ((∀ n, 0 < badRadius n) ∧ Antitone badRadius ∧ Tendsto badRadius atTop (𝓝 0)) ∧
    (¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ h₀ ∈ ({axisLimitPoint} : Set (ℝ × ℝ)), Real.sqrt n *
        ∫ b, localEnvelope n h₀ (badRadius n) b ∂KleinRio.fairCoin ≤ ε)) := by
  refine ⟨isSigmaCompact_univ, MeasurableSet.univ, by simp,
    ⟨measurable_canonSample, iIndepFun_canonSample _, map_canonSample _⟩,
    ⟨measurable_criterion_joint, abs_criterion_le_one, integrable_criterion⟩,
    (fun _ => measurable_const), tendsto_estimator, ?_,
    ⟨isCompact_offAxisBox, monotone_offAxisBox, fun _ hδ =>
      dirac_iUnion_thickening_offAxisBox hδ, dirac_iUnion_offAxisBox⟩,
    (fun n h₀ h δ hδ hh b => localEnvelope_dominate n h₀ h hδ hh b),
    integrable_localEnvelope, ?_, ?_, ?_, measurable_centeredStatistic, ?_, ?_,
    ⟨badRadius_pos, antitone_badRadius, tendsto_badRadius⟩,
      not_eventually_integral_envelope_le_axis⟩
  · simpa only [sub_zero, normalizedEstimator] using
      weakConv_normalizedEstimator (canonLaw KleinRio.fairCoin)
  · intro h₀ x hx
    simpa only [exists_const] using
      tendsto_measure_abs_empProc_direction (canonLaw KleinRio.fairCoin) canonSample h₀ hx
  · intro h₀ δ _hδ x hx
    simpa only [exists_const] using
      tendsto_measure_abs_empProc_envelope (canonLaw KleinRio.fairCoin) canonSample h₀ δ hx
  · intro m ε hε a hpos _hanti ha
    filter_upwards [eventually_integral_envelope_le m hpos ha hε] with n hn
    intro _θ h₀ hh
    exact hn h₀ hh
  · intro n hn
    simpa only [exists_const] using measure_centeredStatistic_ge hn
  · simpa only [exists_const] using not_tendsto_centeredStatistic

end EmpiricalProcess.CompactCarrierExample
