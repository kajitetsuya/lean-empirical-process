/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerCenteredEntropy
import EmpiricalProcess.Statistics.MFreeShiftedPairCLT
import EmpiricalProcess.VC.Subgraph
import EmpiricalProcess.Weak.UlamTight
import Mathlib.Order.Interval.Set.Infinite

/-!
# An infinite changing-law example without mean equicontinuity

Corrected Theorem 2.8.9 of van der Vaart and Wellner (2023), p. 265,
is applied to the ORIGINAL class t*clip(x)+1{t!=0}, t in[0,1]. The law
alternates between the fair pairs {0,2} and {2,4}; the reference law is the
fair pair {1,3}. Means have a genuine jump at0, whereas covariance st and
increment standard deviation |s-t| are unchanged. Envelope5 satisfies the
printed scale and Lindeberg conditions. Centering is globally linear in t,
so the actual local signed-sup measurability follows from Lipschitz paths.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

private instance boundedIndex_nonempty : Nonempty shiftedPairIndex := ⟨⟨0, by norm_num⟩⟩

/-- An infinite original class with a mean jump, for the M-free
Theorem 2.8.9 example (van der Vaart and Wellner (2023), p. 265). -/
noncomputable def stepSlopeFunction (t : shiftedPairIndex) (x : ℝ) : ℝ :=
  (t : ℝ) * clampZeroFour x + if (t : ℝ) = 0 then 0 else 1

private theorem measurable_stepSlopeFunction (t : shiftedPairIndex) :
    Measurable (stepSlopeFunction t) := by
  unfold stepSlopeFunction clampZeroFour
  fun_prop

private theorem abs_stepSlopeFunction_le (t : shiftedPairIndex) (x : ℝ) :
    |stepSlopeFunction t x| ≤ 5 := by
  have hc0 : 0 ≤ clampZeroFour x := le_max_left _ _
  have hc4 : clampZeroFour x ≤ 4 := max_le (by norm_num) (min_le_right _ _)
  have ht0 := t.2.1
  by_cases ht : (t : ℝ) = 0
  · simp [stepSlopeFunction, ht]
  · simp only [stepSlopeFunction, ht, ite_false]
    rw [abs_of_nonneg (by positivity)]
    have hmul : (t : ℝ) * clampZeroFour x ≤ clampZeroFour x :=
      mul_le_of_le_one_left hc0 t.2.2
    linarith

private theorem step_atoms {m : ℝ} (hm : |m| ≤ 1) :
    clampZeroFour (1 + m) = 1 + m ∧ clampZeroFour (3 + m) = 3 + m := by
  have h := abs_le.1 hm
  exact ⟨clampZeroFour_of_mem (by linarith) (by linarith),
    clampZeroFour_of_mem (by linarith) (by linarith)⟩

private theorem integral_stepSlope {m : ℝ} (hm : |m| ≤ 1) (t : shiftedPairIndex) :
    (∫ x, stepSlopeFunction t x ∂uniformPairLaw (1 + m) (3 + m)) =
      (t : ℝ) * (2 + m) + if (t : ℝ) = 0 then 0 else 1 := by
  rw [integral_uniformPairLaw]
  simp only [stepSlopeFunction, (step_atoms hm).1, (step_atoms hm).2]
  ring

private theorem centered_stepSlope {m : ℝ} (hm : |m| ≤ 1) (t : shiftedPairIndex) (x : ℝ) :
    stepSlopeFunction t x - ∫ y, stepSlopeFunction t y ∂uniformPairLaw (1 + m) (3 + m) =
      (t : ℝ) * (clampZeroFour x - (2 + m)) := by
  rw [integral_stepSlope hm]
  unfold stepSlopeFunction
  ring

private theorem covariance_stepSlope {m : ℝ} (hm : |m| ≤ 1) (s t : shiftedPairIndex) :
    (∫ x, (stepSlopeFunction s x - ∫ y, stepSlopeFunction s y ∂uniformPairLaw (1 + m) (3 + m)) *
      (stepSlopeFunction t x - ∫ y, stepSlopeFunction t y ∂uniformPairLaw (1 + m) (3 + m))
        ∂uniformPairLaw (1 + m) (3 + m)) = (s : ℝ) * t := by
  simp_rw [centered_stepSlope hm]
  rw [integral_uniformPairLaw]
  simp only [(step_atoms hm).1, (step_atoms hm).2]
  ring

private theorem sqrt_variance_stepSlope {m : ℝ} (hm : |m| ≤ 1) (s t : shiftedPairIndex) :
    Real.sqrt Var[stepSlopeFunction s - stepSlopeFunction t;
      uniformPairLaw (1 + m) (3 + m)] = dist s t := by
  rw [variance_uniformPairLaw _ _ ((measurable_stepSlopeFunction s).sub
    (measurable_stepSlopeFunction t))]
  have he : ((stepSlopeFunction s - stepSlopeFunction t) (1 + m) -
      (stepSlopeFunction s - stepSlopeFunction t) (3 + m)) / 2 = -((s : ℝ) - t) := by
    simp only [Pi.sub_apply, stepSlopeFunction, (step_atoms hm).1, (step_atoms hm).2]
    ring
  rw [he, Real.sqrt_sq_eq_abs, abs_neg]
  rfl

private def coefficientSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = if p.1 = 0 then 0 else 1}

private def coefficientIndex (p : coefficientSet) : shiftedPairIndex := ⟨p.1.1, p.2.1⟩

private noncomputable def coefficientEval (p : coefficientSet) (x : ℝ) : ℝ :=
  p.1.1 * clampZeroFour x + p.1.2

private theorem coefficientEval_eq (p : coefficientSet) :
    coefficientEval p = stepSlopeFunction (coefficientIndex p) := by
  funext x
  by_cases h : p.1.1 = 0 <;>
    simp [coefficientEval, stepSlopeFunction, coefficientIndex, p.2.2, h]

private theorem step_pointwise_separant :
    ∃ A : Set (ℝ → ℝ), A ⊆ range stepSlopeFunction ∧ A.Countable ∧ ∀ t,
      ∃ a : ℕ → ℝ → ℝ, (∀ k, a k ∈ A) ∧ ∀ x,
        Tendsto (fun k => a k x) atTop (𝓝 (stepSlopeFunction t x)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense coefficientSet
  refine ⟨coefficientEval '' D, ?_, hDc.image coefficientEval, fun t => ?_⟩
  · rintro _ ⟨p, _hp, rfl⟩
    exact ⟨coefficientIndex p, (coefficientEval_eq p).symm⟩
  · let p : coefficientSet := ⟨((t : ℝ), if (t : ℝ) = 0 then 0 else 1), t.2, rfl⟩
    obtain ⟨a, haD, ha⟩ := mem_closure_iff_seq_limit.1 (hDd.closure_eq ▸ mem_univ p)
    have hp : coefficientEval p = stepSlopeFunction t := coefficientEval_eq p
    refine ⟨fun k => coefficientEval (a k), fun k => mem_image_of_mem _ (haD k), fun x => ?_⟩
    have hc : Continuous (fun q : coefficientSet => coefficientEval q x) := by
      unfold coefficientEval
      fun_prop
    have h := (hc.tendsto p).comp ha
    change Tendsto (fun k => coefficientEval (a k) x) atTop (𝓝 (coefficientEval p x)) at h
    rwa [hp] at h

private theorem step_isVC : IsVCClass (subgraph '' range stepSlopeFunction) := by
  let h : ℝ → ℝ := clampZeroFour
  let one : ℝ → ℝ := fun _ => 1
  let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {h, one}
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hh : h ∈ V := Submodule.subset_span (by simp)
  have h1 : one ∈ V := Submodule.subset_span (by simp)
  apply isVCSubgraph_of_subset_finiteDimensional V
  rintro _ ⟨t, rfl⟩
  have he : stepSlopeFunction t = (t : ℝ) • h +
      (if (t : ℝ) = 0 then (0 : ℝ) else 1) • one := by
    funext x
    simp only [stepSlopeFunction, h, one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [he]
  exact V.add_mem (V.smul_mem _ hh)
    (V.smul_mem (if (t : ℝ) = 0 then (0 : ℝ) else 1) h1)

private theorem alternating_bound (n : ℕ) : |(-1 : ℝ) ^ n| ≤ 1 := by
  rw [abs_pow]
  norm_num

private noncomputable def boundedCoefficient : LInf shiftedPairIndex :=
  ⟨fun t => (t : ℝ), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨t, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2⟩⟩

/-- The ORIGINAL empirical process of the bounded changing-law M-free
Theorem 2.8.9 example (van der Vaart and Wellner (2023), p. 265).
The deterministic indicator jump cancels globally after population centering. -/
noncomputable def boundedDriftEmpProc (n : ℕ) (x : Fin n → ℝ) : LInf shiftedPairIndex :=
  ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i) - (2 + (-1 : ℝ) ^ n))) • boundedCoefficient

private theorem boundedDriftEmpProc_apply (n : ℕ) (x : Fin n → ℝ) (t : shiftedPairIndex) :
    boundedDriftEmpProc n x t = (Real.sqrt n)⁻¹ * ∑ i,
      (stepSlopeFunction t (x i) - ∫ y, stepSlopeFunction t y
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n)) := by
  simp_rw [centered_stepSlope (alternating_bound n)]
  change ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i) - (2 + (-1 : ℝ) ^ n))) * (t : ℝ) = _
  rw [← Finset.mul_sum]
  ring

private theorem centered_signed_measurable (n : ℕ) (δ : ℝ) (e : Fin n → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr
      (changingClassArray (fun k t x => stepSlopeFunction t x - ∫ y, stepSlopeFunction t y
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ k) (3 + (-1 : ℝ) ^ k)) n) δ) (x, e) := by
  apply measurable_indepSignedSup_of_lipschitz
    (M := fun _ x => |(Real.sqrt n)⁻¹ * (clampZeroFour x - (2 + (-1 : ℝ) ^ n))|)
  · intro i t
    exact ((measurable_stepSlopeFunction t).sub_const _).const_mul _
  · intro i x s t
    simp only [changingClassArray, centered_stepSlope (alternating_bound n)]
    have he : (Real.sqrt n)⁻¹ * ((s : ℝ) * (clampZeroFour x - (2 + (-1 : ℝ) ^ n))) -
        (Real.sqrt n)⁻¹ * ((t : ℝ) * (clampZeroFour x - (2 + (-1 : ℝ) ^ n))) =
        ((Real.sqrt n)⁻¹ * (clampZeroFour x - (2 + (-1 : ℝ) ^ n))) * ((s : ℝ) - t) := by ring
    rw [he, abs_mul]
    rfl
  · exact TopologicalSpace.IsSeparable.of_separableSpace univ

/-- Formal failure of mean equicontinuity in the bounded Theorem 2.8.9
example (van der Vaart and Wellner (2023), p. 265). The original means
have a jump of at least one at0 for every row, despite bounded envelope5. -/
theorem boundedDrift_not_meanEquicontinuous :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ s t : shiftedPairIndex, dist s t < δ →
        |∫ x, stepSlopeFunction s x ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n) -
          ∫ x, stepSlopeFunction t x ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n)|
            ≤ ε) := by
  intro hM
  obtain ⟨δ, hδ, hn⟩ := hM (1 / 2) (by norm_num)
  let t : shiftedPairIndex := ⟨min (δ / 2) 1,
    ⟨le_of_lt (lt_min (by positivity) zero_lt_one), min_le_right _ _⟩⟩
  let z : shiftedPairIndex := ⟨0, by norm_num⟩
  have ht : (0 : ℝ) < t := lt_min (by positivity) zero_lt_one
  have htz : dist t z < δ := by
    change |(t : ℝ) - 0| < δ
    rw [sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨n, hrow⟩ := hn.exists
  have hb := hrow t z htz
  rw [integral_stepSlope (alternating_bound n), integral_stepSlope (alternating_bound n)] at hb
  have ha := abs_le.1 (alternating_bound n)
  have hp : 0 ≤ 2 + (-1 : ℝ) ^ n := by linarith
  simp only [ne_of_gt ht, ite_false, z, zero_mul, ite_true, add_zero, sub_zero] at hb
  have hnonneg : 0 ≤ (t : ℝ) * (2 + (-1 : ℝ) ^ n) + 1 := by positivity
  rw [abs_of_nonneg hnonneg] at hb
  nlinarith [mul_nonneg ht.le hp]

private noncomputable def boundedNormalPath (z : ℝ) : LInf shiftedPairIndex :=
  z • boundedCoefficient

private theorem boundedNormalPath_continuous : Continuous boundedNormalPath :=
  continuous_id.smul continuous_const

private theorem target_normal_law : shiftedPairGaussianLaw =
    (gaussianReal 0 1).map boundedNormalPath := by
  unfold shiftedPairGaussianLaw
  congr 1

private theorem centered_boundedNormal :
    IsCenteredGaussianProcess (fun t : shiftedPairIndex => fun z : ℝ => boundedNormalPath z t)
      (fun s t => (s : ℝ) * t) (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hbase : IsGaussianProcess (fun _ : shiftedPairIndex => fun z : ℝ => z)
        (gaussianReal 0 1) := by
      constructor
      intro J
      let L : ℝ →L[ℝ] (J → ℝ) :=
        ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
      exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1)).map L
    have h := hbase.smul (fun t : shiftedPairIndex => (t : ℝ))
    convert h using 1
    funext t z
    change z * (t : ℝ) = (t : ℝ) * z
    ring
  · intro t
    change (∫ z : ℝ, z * (t : ℝ) ∂gaussianReal 0 1) = 0
    rw [integral_mul_const, integral_id_gaussianReal, zero_mul]
  · intro s t
    change cov[(fun z : ℝ => z * (s : ℝ)), (fun z : ℝ => z * (t : ℝ)); gaussianReal 0 1] = _
    rw [covariance_mul_const_left, covariance_mul_const_right,
      covariance_self (X := fun z : ℝ => z) aemeasurable_id, variance_fun_id_gaussianReal]
    norm_num
    ring

private theorem boundedNormal_marginals (k : ℕ) (c : Fin k → shiftedPairIndex) :
    shiftedPairGaussianLaw.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => (c j : ℝ) * c l) := by
  rw [target_normal_law, Measure.map_map (continuous_coordVec c).measurable
    boundedNormalPath_continuous.measurable]
  exact centered_boundedNormal.map_toLp_eq c

private theorem boundedNormal_compact : ∀ ε : ℝ, 0 < ε →
    ∃ A : Set (LInf shiftedPairIndex), IsCompact A ∧
      shiftedPairGaussianLaw Aᶜ ≤ ENNReal.ofReal ε := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) 1} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  have hmap : IsTightMeasureSet {shiftedPairGaussianLaw} := by
    simpa only [image_singleton, target_normal_law] using ht.map boundedNormalPath_continuous
  intro ε hε
  obtain ⟨A, hA, hνA⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hmap
    _ (ENNReal.ofReal_pos.2 hε)
  exact ⟨A, hA, hνA _ (mem_singleton _)⟩

private theorem compact_compl_of_lower {ν : Measure (LInf shiftedPairIndex)}
    [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ A : Set (LInf shiftedPairIndex), IsCompact A ∧
      ENNReal.ofReal (1 - ε) ≤ ν A) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Set (LInf shiftedPairIndex), IsCompact A ∧
      ν Aᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨A, hA, hνA⟩ := h ε hε
  refine ⟨A, hA, ?_⟩
  rw [measure_compl hA.isClosed.measurableSet (measure_ne_top ν A), measure_univ]
  by_cases he : ε ≤ 1
  · refine (tsub_le_tsub_left hνA 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - ε)]
    congr 1
    ring
  · exact (tsub_le_self.trans (le_refl (1 : ℝ≥0∞))).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_not_ge he))

/-- Fully discharged infinite-class, nonzero application of the M-free
uniform-entropy Theorem 2.8.9 (van der Vaart and Wellner (2023), p. 265).
The original law genuinely alternates and means violate(M); all entropy,
scale, Lindeberg, centered signed-sup and covariance inputs are proved.
The NEW uniform-entropy theorem is applied to the original empirical process,
then its tight limit is pinned as tZ, Z standard normal, with unit variance. -/
theorem weakConv_boundedDriftEmpProc :
    WeakConv (fun n => Measure.pi fun _ : Fin n =>
      uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n))
      boundedDriftEmpProc atTop shiftedPairGaussianLaw ∧
    (range stepSlopeFunction).Infinite ∧
    Var[fun z : LInf shiftedPairIndex => z ⟨1, by norm_num⟩; shiftedPairGaussianLaw] = 1 := by
  have hL : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫ x,
      {y : ℝ | η * Real.sqrt n ≤ y}.indicator (fun y => y ^ 2) ((fun _ : ℝ => 5) x)
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n)) atTop (𝓝 0) := by
    intro η hη
    have ht0 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
    have ht := ht0.eventually (eventually_gt_atTop 5)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    simp only [Function.comp_apply] at hn
    simp [Set.indicator, not_le.2 hn]
  have hJ : Tendsto (uniformEntropyIntegral (range stepSlopeFunction) (fun _ : ℝ => 5))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_uniformEntropyIntegral_of_isVCClass step_isVC
      (fun _ hg => by obtain ⟨t, rfl⟩ := hg; exact measurable_stepSlopeFunction t)
      measurable_const (fun _ hg => by obtain ⟨t, rfl⟩ := hg; exact abs_stepSlopeFunction_le t)
  have hK : ∀ s t, Tendsto (fun n => ∫ x,
      (stepSlopeFunction s x - ∫ y, stepSlopeFunction s y
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n)) *
      (stepSlopeFunction t x - ∫ y, stepSlopeFunction t y
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n))
        ∂uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n))
      atTop (𝓝 ((s : ℝ) * t)) := by
    intro s t
    exact tendsto_const_nhds.congr fun n => (covariance_stepSlope (alternating_bound n) s t).symm
  have href : ∀ s t : shiftedPairIndex,
      Real.sqrt Var[stepSlopeFunction s - stepSlopeFunction t; uniformPairLaw 1 3] =
        dist s t := by
    intro s t
    simpa using sqrt_variance_stepSlope (by norm_num : |(0 : ℝ)| ≤ 1) s t
  obtain ⟨ν, hν, ht, hw, hm, _hc⟩ :=
    exists_weakConv_seqLaws_of_uniformEntropy_sd_centered
      (P := fun n => uniformPairLaw (1 + (-1 : ℝ) ^ n) (3 + (-1 : ℝ) ^ n))
      isCompact_univ.totallyBounded (uniformPairLaw 1 3) measurable_stepSlopeFunction
      (F := fun _ => 5) measurable_const (fun _ => by norm_num) abs_stepSlopeFunction_le
      ⟨5, fun n => by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num⟩
      hL (fun s t => (href s t).le)
      (fun ε hε => Eventually.of_forall fun n s t => by
        rw [sqrt_variance_stepSlope (alternating_bound n), href]
        simpa only [sub_self, abs_zero] using hε)
      hJ step_pointwise_separant (fun n δ _ e => centered_signed_measurable n δ e)
      hK boundedDriftEmpProc_apply
  have : IsProbabilityMeasure ν := hν
  have hmarg : ∀ k (c : Fin k → shiftedPairIndex), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => (c j : ℝ) * c l) :=
    fun k c => map_coordVec_eq (hm k c)
  have he : ν = shiftedPairGaussianLaw := measure_eq_of_map_coordVec_eq
    (compact_compl_of_lower ht) boundedNormal_compact
    (fun k c => (hmarg k c).trans (boundedNormal_marginals k c).symm)
  have hInfinite : (range stepSlopeFunction).Infinite := by
    have hi : Function.Injective stepSlopeFunction := by
      intro s t h
      apply Subtype.ext
      have h0 := congrFun h 0
      have h4 := congrFun h 4
      norm_num [stepSlopeFunction, clampZeroFour] at h0 h4
      nlinarith
    have : Infinite shiftedPairIndex := (Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
    exact infinite_range_of_injective hi
  exact ⟨he ▸ hw, hInfinite, variance_shiftedPairGaussianLaw_unit⟩

end EmpiricalProcess
