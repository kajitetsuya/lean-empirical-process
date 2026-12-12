/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MFreeShiftedPair
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Weak.UlamTight

/-!
# The actual empirical CLT in the divergent-envelope model

This instantiates corrected Theorem 2.8.10 (van der Vaart and Wellner
(2023), p. 265) with the original discontinuous-mean class. The limit is
pinned as t*Z for standard-normal Z. The original empirical path is defined
on arbitrary data tuples with BOTH its slope and jump components; the jump
vanishes on the sample-support event, rather than on arbitrary tuples.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

private instance nonempty_shiftedPairIndex : Nonempty shiftedPairIndex :=
  ⟨⟨0, by norm_num⟩⟩

private noncomputable def shiftedPairSlope : LInf shiftedPairIndex :=
  ⟨fun t => (t : ℝ), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨t, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2⟩⟩

private noncomputable def shiftedPairJump : LInf shiftedPairIndex :=
  ⟨fun t => if (t : ℝ) = 0 then 0 else 1, memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨t, rfl⟩
    change ‖if (t : ℝ) = 0 then (0 : ℝ) else 1‖ ≤ 1
    split_ifs <;> norm_num⟩⟩

/-- The ACTUAL original-class empirical process in the changing-law
Theorem 2.8.10 model (van der Vaart and Wellner (2023), p. 265), defined on
all data tuples. The second component records off-support W fluctuations. -/
noncomputable def shiftedPairProcess (n : ℕ) (x : Fin n → ℝ × ℝ) :
    LInf shiftedPairIndex :=
  ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i).1 - 2)) • shiftedPairSlope +
    ((Real.sqrt n)⁻¹ * ∑ i, ((x i).2 - growingPairShift n)) • shiftedPairJump

private theorem shiftedPairProcess_apply (n : ℕ) (x : Fin n → ℝ × ℝ)
    (t : shiftedPairIndex) : shiftedPairProcess n x t =
      (Real.sqrt n)⁻¹ * ∑ i, (shiftedPairFunction t (x i) -
        ∫ y, shiftedPairFunction t y ∂shiftedPairLaw (growingPairShift n)) := by
  rw [integral_shiftedPairFunction]
  change ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i).1 - 2)) * (t : ℝ) +
    ((Real.sqrt n)⁻¹ * ∑ i, ((x i).2 - growingPairShift n)) *
      (if (t : ℝ) = 0 then 0 else 1) = _
  by_cases ht : (t : ℝ) = 0
  · simp [ht, shiftedPairFunction]
  · simp only [ht, ite_false, mul_one, shiftedPairFunction]
    have he : (∑ i, ((t : ℝ) * (clampZeroFour (x i).1 - 2) + (x i).2 -
        growingPairShift n)) = (t : ℝ) * ∑ i, (clampZeroFour (x i).1 - 2) +
          ∑ i, ((x i).2 - growingPairShift n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [he]
    ring

/-- The actual two-component empirical path is measurable in the data,
in the corrected Theorem 2.8.10 example (van der Vaart and Wellner (2023),
p. 265), despite the discontinuous original index dependence. -/
theorem measurable_shiftedPairProcess (n : ℕ) : Measurable (shiftedPairProcess n) := by
  have hh : Measurable (fun x : Fin n → ℝ × ℝ => ∑ i,
      (clampZeroFour (x i).1 - 2)) := by
    unfold clampZeroFour
    fun_prop
  have hw : Measurable (fun x : Fin n → ℝ × ℝ => ∑ i,
      ((x i).2 - growingPairShift n)) := by fun_prop
  have hC : Continuous (fun p : ℝ × ℝ =>
      p.1 • shiftedPairSlope + p.2 • shiftedPairJump) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  exact hC.measurable.comp ((hh.const_mul _).prodMk (hw.const_mul _))

private theorem ae_shiftedPairLaw_support (a : ℝ) :
    ∀ᵐ x ∂shiftedPairLaw a, x.2 = a ∧ (x.1 = 1 ∨ x.1 = 3) := by
  have hs : MeasurableSet {x : ℝ × ℝ | x.2 = a ∧ (x.1 = 1 ∨ x.1 = 3)} :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      ((measurableSet_eq_fun measurable_fst measurable_const).union
        (measurableSet_eq_fun measurable_fst measurable_const))
  change ∀ᵐ x ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1, a) + Measure.dirac (3, a))), _
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · exact (ae_dirac_iff hs).2 (by norm_num)
  · exact (ae_dirac_iff hs).2 (by norm_num)

/-- On the FULL-MEASURE row sample-support event, and only there, the jump
component vanishes and the original empirical process is t times the
standardized fair-sign sum. This pins the statistical noise in the
Theorem 2.8.10 example (van der Vaart and Wellner (2023), p. 265). -/
theorem ae_shiftedPairProcess_slope (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => shiftedPairLaw (growingPairShift n)),
      (∀ i, (x i).2 = growingPairShift n ∧ ((x i).1 = 1 ∨ (x i).1 = 3)) ∧
      ∀ t : shiftedPairIndex, shiftedPairProcess n x t = (t : ℝ) *
        ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i).1 - 2)) := by
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => shiftedPairLaw (growingPairShift n)),
      ∀ i, (x i).2 = growingPairShift n ∧ ((x i).1 = 1 ∨ (x i).1 = 3) :=
    ae_all_iff.2 fun i => (measurePreserving_eval
      (fun _ : Fin n => shiftedPairLaw (growingPairShift n)) i).quasiMeasurePreserving.ae
        (ae_shiftedPairLaw_support _)
  filter_upwards [hae] with x hx
  refine ⟨hx, fun t => ?_⟩
  have hs : ∑ i, ((x i).2 - growingPairShift n) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [(hx i).1, sub_self]
  change ((Real.sqrt n)⁻¹ * ∑ i, (clampZeroFour (x i).1 - 2)) * (t : ℝ) +
    ((Real.sqrt n)⁻¹ * ∑ i, ((x i).2 - growingPairShift n)) *
      (if (t : ℝ) = 0 then 0 else 1) = _
  rw [hs, mul_zero, zero_mul, add_zero, mul_comm]

private noncomputable def shiftedPairGaussianPath (z : ℝ) : LInf shiftedPairIndex :=
  z • shiftedPairSlope

private theorem continuous_shiftedPairGaussianPath : Continuous shiftedPairGaussianPath :=
  continuous_id.smul continuous_const

/-- The pinned limit t*Z for Z standard normal, in the divergent-envelope
Theorem 2.8.10 model (van der Vaart and Wellner (2023), p. 265). -/
noncomputable def shiftedPairGaussianLaw : Measure (LInf shiftedPairIndex) :=
  (gaussianReal 0 1).map shiftedPairGaussianPath

/-- Probability structure of the pinned model limit for Theorem 2.8.10
(van der Vaart and Wellner (2023), p. 265). -/
instance isProbabilityMeasure_shiftedPairGaussianLaw :
    IsProbabilityMeasure shiftedPairGaussianLaw :=
  (Measure.isProbabilityMeasure_map_iff
    continuous_shiftedPairGaussianPath.measurable.aemeasurable).2 inferInstance

private theorem centered_shiftedPairGaussian :
    IsCenteredGaussianProcess (fun t : shiftedPairIndex => fun z : ℝ =>
      shiftedPairGaussianPath z t) (fun s t => (s : ℝ) * t) (gaussianReal 0 1) := by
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
    change cov[(fun z : ℝ => z * (s : ℝ)), (fun z : ℝ => z * (t : ℝ));
      gaussianReal 0 1] = (s : ℝ) * t
    rw [covariance_mul_const_left, covariance_mul_const_right,
      covariance_self (X := fun z : ℝ => z) aemeasurable_id, variance_fun_id_gaussianReal]
    norm_num
    ring

private theorem shiftedPairGaussian_marginals (k : ℕ) (c : Fin k → shiftedPairIndex) :
    shiftedPairGaussianLaw.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => (c j : ℝ) * c l) := by
  rw [shiftedPairGaussianLaw, Measure.map_map (continuous_coordVec c).measurable
    continuous_shiftedPairGaussianPath.measurable]
  exact centered_shiftedPairGaussian.map_toLp_eq c

private theorem shiftedPair_compact_compl {ν : Measure (LInf shiftedPairIndex)}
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
      (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (le_of_not_ge he))

private theorem shiftedPairGaussian_compact : ∀ ε : ℝ, 0 < ε →
    ∃ A : Set (LInf shiftedPairIndex), IsCompact A ∧
      shiftedPairGaussianLaw Aᶜ ≤ ENNReal.ofReal ε := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) 1} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  have hmap : IsTightMeasureSet {shiftedPairGaussianLaw} := by
    simpa only [image_singleton, shiftedPairGaussianLaw] using
      ht.map continuous_shiftedPairGaussianPath
  intro ε hε
  obtain ⟨A, hA, hνA⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hmap
    _ (ENNReal.ofReal_pos.2 hε)
  exact ⟨A, hA, hνA _ (mem_singleton _)⟩

/-- Full nonvacuity of corrected Theorem 2.8.10 without (M) or a uniform
second-moment bound (van der Vaart and Wellner (2023), p. 265). The NEW
row-centered bracketing theorem is applied with all hypotheses discharged.
The actual original empirical process converges to the pinned nonzero t*Z
law. The limiting population law has W=0; row zero instead has W=1. -/
theorem weakConv_shiftedPairProcess :
    WeakConv (fun n => Measure.pi fun _ : Fin n => shiftedPairLaw (growingPairShift n))
      shiftedPairProcess atTop shiftedPairGaussianLaw := by
  have hT : TotallyBounded (univ : Set shiftedPairIndex) :=
    isCompact_univ.totallyBounded
  have hF2 : ∀ n, MemLp shiftedPairEnvelope 2 (shiftedPairLaw (growingPairShift n)) := by
    intro n
    exact ((memLp_dirac (by simp)).add_measure (memLp_dirac (by simp))).smul_measure
      (by norm_num)
  have hK : ∀ s t, Tendsto (fun n => ∫ x,
      (shiftedPairFunction s x - ∫ y, shiftedPairFunction s y ∂shiftedPairLaw
        (growingPairShift n)) *
      (shiftedPairFunction t x - ∫ y, shiftedPairFunction t y ∂shiftedPairLaw
        (growingPairShift n)) ∂shiftedPairLaw (growingPairShift n))
      atTop (𝓝 ((s : ℝ) * t)) := by
    intro s t
    convert tendsto_const_nhds (x := (s : ℝ) * t) using 1
    funext n
    exact covariance_shiftedPairFunction _ s t
  obtain ⟨ν, hν, ht, hw, hm, _hc⟩ :=
    exists_weakConv_seqLaws_of_bracketing_sd_centered
      (P := fun n => shiftedPairLaw (growingPairShift n)) hT (shiftedPairLaw 0)
      measurable_shiftedPairFunction
      (measurable_const.add (continuous_abs.comp continuous_snd).measurable)
      abs_shiftedPairFunction_le hF2
      lindeberg_shiftedPairEnvelope (fun s t => (sqrt_variance_shiftedPairFunction 0 s t).le)
      (fun ε hε => Eventually.of_forall fun n s t => by
        rw [sqrt_variance_shiftedPairFunction, sqrt_variance_shiftedPairFunction]
        simpa only [sub_self, abs_zero] using hε)
      (fun δ _ha _hp hδ => tendsto_l2BracketingIntegral_shiftedPair δ hδ growingPairShift)
      hK shiftedPairProcess_apply
  have : IsProbabilityMeasure ν := hν
  have hmarg : ∀ k (c : Fin k → shiftedPairIndex), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => (c j : ℝ) * c l) :=
    fun k c => map_coordVec_eq (hm k c)
  have he : ν = shiftedPairGaussianLaw := measure_eq_of_map_coordVec_eq
    (shiftedPair_compact_compl ht) shiftedPairGaussian_compact
    (fun k c => (hmarg k c).trans (shiftedPairGaussian_marginals k c).symm)
  rwa [he] at hw

/-- The unit coordinate of the pinned Theorem 2.8.10 model limit
(van der Vaart and Wellner (2023), p. 265) has variance one. -/
theorem variance_shiftedPairGaussianLaw_unit :
    Var[fun z : LInf shiftedPairIndex => z ⟨1, by norm_num⟩; shiftedPairGaussianLaw] = 1 := by
  rw [shiftedPairGaussianLaw, variance_map
    (continuous_apply_linf ⟨1, by norm_num⟩).measurable.aemeasurable
    continuous_shiftedPairGaussianPath.measurable.aemeasurable]
  change Var[fun z : ℝ => z * 1; gaussianReal 0 1] = 1
  simpa only [mul_one, NNReal.coe_one] using
    variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)

end EmpiricalProcess
