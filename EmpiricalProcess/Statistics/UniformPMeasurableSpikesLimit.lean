/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPMeasurableSpikes
import EmpiricalProcess.Weak.UlamTight
import EmpiricalProcess.Donsker.UniformMore
import EmpiricalProcess.Statistics.UniformEntropyInsideVC

/-!
# A nonzero Gaussian limit without pointwise separability

The new genuine P-measurable uniform-entropy Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262) is applied to the positive
common-component singleton class. Its ACTUAL process is retained, and
the constructed law is pinned as a constant Gaussian path of variance 1/16.
The original class has no countable pointwise approximating subclass.
-/

namespace EmpiricalProcess.UniformPMeasurableSpikes

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes PositiveSpikes
open scoped ENNReal NNReal BoundedContinuousFunction

private instance positiveIndex_nonempty : Nonempty positiveSpikes :=
  ⟨⟨positiveSpike 0, ⟨0, rfl⟩⟩⟩

private theorem positive_bound : ∀ f ∈ positiveSpikes, ∀ x, |f x| ≤ (1 : ℝ) := by
  rintro f ⟨a, rfl⟩ x
  change |((Iic (1 / 2 : ℝ)).indicator (fun _ => 1) x + spike a x) / 2| ≤ 1
  have hc : (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x = 0 ∨
      (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x = 1 := by
    by_cases hx : x ∈ Iic (1 / 2 : ℝ)
    · exact Or.inr (indicator_of_mem hx _)
    · exact Or.inl (indicator_of_notMem hx _)
  have hs : spike a x = 0 ∨ spike a x = 1 := by
    by_cases ha : x = a <;> simp [spike, ha]
  rcases hc with hc | hc <;> rcases hs with hs | hs <;> rw [hc, hs] <;> norm_num

private noncomputable def base : ℝ → ℝ := (Iic (1 / 2 : ℝ)).indicator (fun _ => 1 / 2)

private theorem measurable_base : Measurable base :=
  measurable_const.indicator measurableSet_Iic

private theorem positive_ae_base (a : ℝ) : positiveSpike a =ᵐ[uniformLaw] base := by
  filter_upwards [uniformLaw.ae_ne a] with x ha
  change ((Iic (1 / 2 : ℝ)).indicator (fun _ => 1) x + spike a x) / 2 =
    (Iic (1 / 2 : ℝ)).indicator (fun _ => 1 / 2) x
  rw [show spike a x = 0 by simp [spike, ha], add_zero]
  by_cases hx : x ∈ Iic (1 / 2 : ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    norm_num

private theorem integral_base : ∫ x, base x ∂uniformLaw = (1 / 4 : ℝ) := by
  have hI : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, by linarith [h.2]⟩
  rw [base, integral_indicator_const _ measurableSet_Iic]
  norm_num [uniformLaw, Measure.real, Measure.restrict_apply measurableSet_Iic,
    hI, Real.volume_Icc]

private theorem covariance_positive (a b : ℝ) :
    cov[positiveSpike a, positiveSpike b; uniformLaw] = (1 / 16 : ℝ) := by
  have ha : ∫ x, positiveSpike a x ∂uniformLaw = 1 / 4 :=
    (integral_congr_ae (positive_ae_base a)).trans integral_base
  have hb : ∫ x, positiveSpike b x ∂uniformLaw = 1 / 4 :=
    (integral_congr_ae (positive_ae_base b)).trans integral_base
  unfold covariance
  rw [ha, hb]
  have he : (fun x => (positiveSpike a x - 1 / 4) * (positiveSpike b x - 1 / 4)) =ᵐ[uniformLaw]
      (fun _ => (1 / 16 : ℝ)) := by
    filter_upwards [positive_ae_base a, positive_ae_base b] with x hx hy
    rw [hx, hy]
    by_cases hc : x ≤ 1 / 2 <;> norm_num [base, Set.indicator, hc]
  rw [integral_congr_ae he]
  simp

private theorem uniform_integrability : IsUniformlySqIntegrable
    (fun _ : Unit => uniformLaw) (fun _ : ℝ => (1 : ℝ)) := by
  intro ε hε
  refine ⟨1, fun _ => ?_⟩
  simp

private noncomputable def unitPath : LInf positiveSpikes :=
  ⟨fun _ => 1, memℓp_infty_iff.2 ⟨1, by rintro _ ⟨t, rfl⟩; norm_num⟩⟩

private noncomputable def constPath (z : ℝ) : LInf positiveSpikes := z • unitPath

private theorem constPath_apply (z : ℝ) (f : positiveSpikes) : constPath z f = z := by
  change z * 1 = z
  ring

private theorem continuous_constPath : Continuous constPath :=
  continuous_id.smul continuous_const

/-- The pinned nonzero Brownian-bridge law for the non-pointwise class in
the genuine P-measurable Theorem 2.8.3 example (van der Vaart and Wellner
(2023), p. 262). All coordinates are the SAME normal variable, variance 1/16. -/
noncomputable def positiveSpikesBridgeLaw : Measure (LInf positiveSpikes) :=
  (gaussianReal 0 (1 / 16)).map constPath

/-- The pinned Theorem 2.8.3 example law (p. 262) is a probability measure. -/
instance isProbabilityMeasure_positiveSpikesBridgeLaw :
    IsProbabilityMeasure positiveSpikesBridgeLaw :=
  (Measure.isProbabilityMeasure_map_iff continuous_constPath.measurable.aemeasurable).2
    inferInstance

/-- The ORIGINAL finite-sample process in the genuine P-measurable
Theorem 2.8.3 example (van der Vaart and Wellner (2023), p. 262).
Its coordinates include the actual singleton sample perturbations. -/
noncomputable def positiveSpikesEmpProc (n : ℕ) (y : Fin n → ℝ) : LInf positiveSpikes :=
  empProcLInf uniformLaw (integrable_const (1 : ℝ)) positive_bound y

private theorem bridge_marginals (k : ℕ) (c : Fin k → positiveSpikes) :
    positiveSpikesBridgeLaw.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun _ _ => (1 / 16 : ℝ)) := by
  rw [positiveSpikesBridgeLaw, Measure.map_map (continuous_coordVec c).measurable
    continuous_constPath.measurable]
  have he : (fun z => coordVec c (constPath z)) =
      (fun z : ℝ => (WithLp.toLp 2 fun _ : Fin k => z : EuclideanSpace ℝ (Fin k))) := by
    funext z
    change WithLp.toLp 2 (fun j => constPath z (c j)) = WithLp.toLp 2 (fun _ => z)
    congr 1
    funext j
    exact constPath_apply z (c j)
  change (gaussianReal 0 (1 / 16)).map (fun z => coordVec c (constPath z)) = _
  rw [he]
  have hv : (1 / 16 : ℝ).toNNReal = (1 / 16 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num
  simpa only [hv] using map_gaussianReal_diag (N := k) (V := 1 / 16) (by norm_num)

private theorem bridge_compact : ∀ ε : ℝ, 0 < ε →
    ∃ A : Set (LInf positiveSpikes), IsCompact A ∧
      positiveSpikesBridgeLaw Aᶜ ≤ ENNReal.ofReal ε := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) (1 / 16)} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  have hmap : IsTightMeasureSet {positiveSpikesBridgeLaw} := by
    simpa only [image_singleton, positiveSpikesBridgeLaw] using ht.map continuous_constPath
  intro ε hε
  obtain ⟨A, hA, hνA⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hmap
    _ (ENNReal.ofReal_pos.2 hε)
  exact ⟨A, hA, hνA _ (mem_singleton _)⟩

private theorem compact_compl_of_lower {ν : Measure (LInf positiveSpikes)}
    [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ A : Set (LInf positiveSpikes), IsCompact A ∧
      ENNReal.ofReal (1 - ε) ≤ ν A) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Set (LInf positiveSpikes), IsCompact A ∧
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

/-- Fully discharged non-pointwise measurable, nonzero instance of the NEW
genuine P-measurable Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262).
The original empirical process converges to the pinned constant Gaussian law;
uniform bounded-Lipschitz convergence is retained. Actual localized and
global squared-PAIR P-measurability are verified by finite coefficient masks.
The source INSIDE-sup open-covering entropy follows from VC entropy and a
zero entropy tail, without a supplied pointwise separant or old convergence. -/
theorem uniformDonsker_positiveSpikes :
    ¬ IsPointwiseMeasurable positiveSpikes ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => uniformLaw)
      positiveSpikesEmpProc atTop positiveSpikesBridgeLaw ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      outerBLDist (Measure.pi fun _ : Fin n => uniformLaw)
        (positiveSpikesEmpProc n) positiveSpikesBridgeLaw ≤ ε) := by
  obtain ⟨hGi, ν, hν, ht, hm, hw, _hmod, _hNorm, hBL⟩ :=
    exists_uniformDonsker_of_pMeasurable_sourceEntropy
      (P := fun _ : Unit => uniformLaw) (F := positiveSpikes) ⟨positiveSpike 0, ⟨0, rfl⟩⟩
      (isPMeasurableClass_positiveSpikes uniformLaw).1 measurable_const (fun _ => zero_le_one)
      positive_bound uniform_integrability
      (fun _ _ hδ => isPMeasurableClass_closeDiffs_positiveSpikes hδ)
      (fun _ => isPMeasurableClass_pairSquares_positiveSpikes uniformLaw)
      (sourceInsideCoveringEntropyIntegral_ne_top_of_isVCClass isVCSubgraph_positiveSpikes
        (isPMeasurableClass_positiveSpikes uniformLaw).1 measurable_const
        (fun _ => zero_le_one) positive_bound)
  have : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hcov : ∀ f g : positiveSpikes, cov[(f : ℝ → ℝ), (g : ℝ → ℝ); uniformLaw] = 1 / 16 := by
    intro f g
    obtain ⟨a, ha⟩ := f.2
    obtain ⟨b, hb⟩ := g.2
    simpa only [← ha, ← hb] using covariance_positive a b
  have he : ν () = positiveSpikesBridgeLaw := measure_eq_of_map_coordVec_eq
    (compact_compl_of_lower (ht ())) bridge_compact (fun k c => by
      rw [hm () k c, bridge_marginals]
      congr 1
      funext j l
      exact hcov (c j) (c l))
  have hpath : ∀ n : ℕ, (fun y : Fin n → ℝ =>
      empProcLInf uniformLaw (hGi ()) positive_bound y) = positiveSpikesEmpProc n := by
    intro n
    funext y
    apply lp.ext
    funext f
    rfl
  refine ⟨not_isPointwiseMeasurable_positiveSpikes, ?_, fun ε hε => ?_⟩
  · simpa only [he, hpath] using hw ()
  · filter_upwards [hBL ε hε] with n hn
    simpa only [he, hpath] using hn ()

/-- Every coordinate of the pinned non-pointwise Theorem 2.8.3 example
(van der Vaart and Wellner (2023), p. 262) has the positive variance 1/16. -/
theorem variance_positiveSpikesBridgeLaw (f : positiveSpikes) :
    Var[fun z : LInf positiveSpikes => z f; positiveSpikesBridgeLaw] = (1 / 16 : ℝ) := by
  rw [positiveSpikesBridgeLaw, variance_map (continuous_apply_linf f).measurable.aemeasurable
    continuous_constPath.measurable.aemeasurable]
  change Var[fun z : ℝ => constPath z f; gaussianReal 0 (1 / 16)] = (1 / 16 : ℝ)
  simp_rw [constPath_apply]
  norm_num [variance_fun_id_gaussianReal]

/-- A nonzero literal finite-sample spike in the Theorem 2.8.3 example
(van der Vaart and Wellner (2023), p. 262). With one observation, selecting
its actual label adds exactly one half to the empirical process relative
to the common component. Population nullity of each fixed spike therefore
does not remove its finite-sample supremum. -/
theorem positiveSpikesEmpProc_singleton_residual (y : Fin 1 → ℝ) :
    positiveSpikesEmpProc 1 y ⟨positiveSpike (y 0), ⟨y 0, rfl⟩⟩ -
      empProc uniformLaw ((Iic (1 / 2 : ℝ)).indicator (fun _ => (1 / 2 : ℝ))) y = 1 / 2 := by
  change empProc uniformLaw (positiveSpike (y 0)) y - empProc uniformLaw base y = 1 / 2
  have hi : ∫ x, positiveSpike (y 0) x ∂uniformLaw = 1 / 4 :=
    (integral_congr_ae (positive_ae_base (y 0))).trans integral_base
  have he : positiveSpike (y 0) (y 0) = base (y 0) + 1 / 2 := by
    change ((Iic (1 / 2 : ℝ)).indicator (fun _ => 1) (y 0) + spike (y 0) (y 0)) / 2 = _
    by_cases hx : y 0 ≤ 1 / 2 <;> norm_num [base, spike, Set.indicator, hx]
  simp only [empProc, Nat.cast_one, Real.sqrt_one, inv_one, one_mul, Fin.sum_univ_one]
  rw [hi, integral_base, he]
  ring

end EmpiricalProcess.UniformPMeasurableSpikes
