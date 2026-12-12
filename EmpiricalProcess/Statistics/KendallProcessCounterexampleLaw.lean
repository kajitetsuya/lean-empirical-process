/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessCdfGraph
import EmpiricalProcess.Statistics.GaussianUpperQuantile

/-!
# A conditional Kendall law with a nonproper weakly continuous regular version

The law consists of four line segments, with two different densities on the antichain
segment. Its conditioning CDF has a continuous density near `3/8`. The conditional kernel
constructed here is understood as a measurable Markov kernel satisfying the disintegration
identity. Exact support on the conditioning fiber at every parameter is a separate condition.
-/

namespace EmpiricalProcess.KendallAtomCrossing

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-- The antichain segment. -/
def aCurve (u : ℝ) : Fin 2 → ℝ := ![-u, u]

/-- The left vertical segment. -/
def bCurve (v : ℝ) : Fin 2 → ℝ := ![-4, v]

/-- The lower vertical atomic face. -/
def cCurve (w : ℝ) : Fin 2 → ℝ := ![0, w]

/-- The left horizontal atomic face. -/
def dCurve (w : ℝ) : Fin 2 → ℝ := ![w, 0]

private theorem continuous_aCurve : Continuous aCurve := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [aCurve] <;> fun_prop

private theorem continuous_bCurve : Continuous bCurve := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [bCurve] <;> fun_prop

private theorem continuous_cCurve : Continuous cCurve := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [cCurve] <;> fun_prop

private theorem continuous_dCurve : Continuous dCurve := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [dCurve] <;> fun_prop

/-- The negative antichain branch parametrized by its CDF level. -/
noncomputable def aLow (s : ℝ) := aCurve (4 * (s - 3 / 8))

/-- The positive antichain branch parametrized by its CDF level. -/
noncomputable def aHigh (s : ℝ) := aCurve ((24 / 5) * (s - 3 / 8))

/-- The left vertical branch parametrized by its CDF level. -/
def bLevel (s : ℝ) := bCurve (4 * s - 1)

/-- The lower face parametrized by its CDF level. -/
def cLevel (s : ℝ) := cCurve (8 * s - 3)

/-- The horizontal face parametrized by its CDF level. -/
def dLevel (s : ℝ) := dCurve (24 * s - 9)

private theorem measurable_aLow : Measurable aLow := by
  exact continuous_aCurve.measurable.comp (by fun_prop)

private theorem measurable_aHigh : Measurable aHigh := by
  exact continuous_aCurve.measurable.comp (by fun_prop)

private theorem measurable_bLevel : Measurable bLevel := by
  exact continuous_bCurve.measurable.comp (by fun_prop)

private theorem measurable_cLevel : Measurable cLevel := by
  exact continuous_cCurve.measurable.comp (by fun_prop)

private theorem measurable_dLevel : Measurable dLevel := by
  exact continuous_dCurve.measurable.comp (by fun_prop)

/-- Five restricted-volume pieces on four geometric segments, parametrized by their CDF
levels. Their masses are `7/88`, `15/88`, `1/2`, `1/8` and `1/8`. -/
noncomputable def law : Measure (Fin 2 → ℝ) :=
  (ENNReal.ofReal (7 / 11 : ℝ)) • (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map aLow +
    (ENNReal.ofReal (18 / 11 : ℝ)) • (volume.restrict (Icc (3 / 8 : ℝ) (23 / 48))).map aHigh +
    (volume.restrict (Icc (0 : ℝ) (1 / 2))).map bLevel +
    (volume.restrict (Icc (0 : ℝ) (1 / 8))).map cLevel +
    (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map dLevel

/-- Evaluation of the explicit law on a Borel set. -/
theorem law_apply {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    law S = (ENNReal.ofReal (7 / 11 : ℝ)) * volume (aLow ⁻¹' S ∩ Icc (1 / 4 : ℝ) (3 / 8)) +
      (ENNReal.ofReal (18 / 11 : ℝ)) * volume (aHigh ⁻¹' S ∩ Icc (3 / 8 : ℝ) (23 / 48)) +
      volume (bLevel ⁻¹' S ∩ Icc (0 : ℝ) (1 / 2)) +
      volume (cLevel ⁻¹' S ∩ Icc (0 : ℝ) (1 / 8)) +
      volume (dLevel ⁻¹' S ∩ Icc (1 / 4 : ℝ) (3 / 8)) := by
  simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_aLow hS, Measure.map_apply measurable_aHigh hS,
    Measure.map_apply measurable_bLevel hS, Measure.map_apply measurable_cLevel hS,
    Measure.map_apply measurable_dLevel hS, Measure.restrict_apply (measurable_aLow hS),
    Measure.restrict_apply (measurable_aHigh hS), Measure.restrict_apply (measurable_bLevel hS),
    Measure.restrict_apply (measurable_cLevel hS), Measure.restrict_apply (measurable_dLevel hS)]

instance isProbabilityMeasure_law : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  rw [law_apply MeasurableSet.univ]
  simp only [preimage_univ, univ_inter, Real.volume_Icc]
  repeat rw [← ENNReal.ofReal_mul (by norm_num)]
  repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem le_iff (x y : Fin 2 → ℝ) : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by
  simp [Pi.le_def, Fin.forall_fin_two]

private theorem aLow_orthant_null (u : ℝ) (S : Set ℝ) :
    volume (aLow ⁻¹' Iic (aCurve u) ∩ S) = 0 := by
  apply measure_mono_null (t := {u / 4 + 3 / 8}) _ (measure_singleton _)
  intro v hv
  have h := (le_iff _ _).1 hv.1
  change - (4 * (v - 3 / 8)) ≤ -u ∧ 4 * (v - 3 / 8) ≤ u at h
  simp only [mem_singleton_iff]
  linarith [h.1, h.2]

private theorem aHigh_orthant_null (u : ℝ) (S : Set ℝ) :
    volume (aHigh ⁻¹' Iic (aCurve u) ∩ S) = 0 := by
  apply measure_mono_null (t := {5 * u / 24 + 3 / 8}) _ (measure_singleton _)
  intro v hv
  have h := (le_iff _ _).1 hv.1
  change - ((24 / 5) * (v - 3 / 8)) ≤ -u ∧ (24 / 5) * (v - 3 / 8) ≤ u at h
  simp only [mem_singleton_iff]
  linarith [h.1, h.2]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_aCurve_neg {u : ℝ} (hu : u ∈ Ico (-(1 / 2) : ℝ) 0) :
    law.real (Iic (aCurve u)) = 3 / 8 + u / 4 := by
  have e2 : bLevel ⁻¹' Iic (aCurve u) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) ((u + 1) / 4) := by
    ext v
    simp [le_iff, bLevel, bCurve, aCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (aCurve u) ∩ Icc (0 : ℝ) (1 / 8) = Icc (0 : ℝ) (1 / 8) := by
    ext v
    simp [le_iff, cLevel, cCurve, aCurve] ; grind
  have e4 : dLevel ⁻¹' Iic (aCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, dLevel, dCurve, aCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    aLow_orthant_null u _, aHigh_orthant_null u _, e2, e3, e4]
  simp only [Real.volume_Icc, measure_empty, mul_zero, zero_add, add_zero]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  norm_num
  repeat rw [max_eq_left (by linarith [hu.1, hu.2])]
  all_goals nlinarith [hu.1, hu.2]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_aCurve_pos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    law.real (Iic (aCurve u)) = 3 / 8 + 5 * u / 24 := by
  have e2 : bLevel ⁻¹' Iic (aCurve u) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) ((u + 1) / 4) := by
    ext v
    simp [le_iff, bLevel, bCurve, aCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (aCurve u) ∩ Icc (0 : ℝ) (1 / 8) = ∅ := by
    ext v
    simp [le_iff, cLevel, cCurve, aCurve] ; grind
  have e4 : dLevel ⁻¹' Iic (aCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) =
      Icc (1 / 4 : ℝ) (3 / 8 - u / 24) := by
    ext v
    simp [le_iff, dLevel, dCurve, aCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    aLow_orthant_null u _, aHigh_orthant_null u _, e2, e3, e4]
  simp only [Real.volume_Icc, measure_empty, mul_zero, zero_add, add_zero]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  norm_num
  repeat rw [max_eq_left (by linarith [hu.1, hu.2])]
  all_goals nlinarith [hu.1, hu.2]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_zero :
    law.real (Iic (aCurve 0)) = 1 / 2 := by
  have e2 : bLevel ⁻¹' Iic (aCurve 0) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) (1 / 4) := by
    ext v
    simp [le_iff, bLevel, bCurve, aCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (aCurve 0) ∩ Icc (0 : ℝ) (1 / 8) = Icc (0 : ℝ) (1 / 8) := by
    ext v
    simp [le_iff, cLevel, cCurve, aCurve] ; grind
  have e4 : dLevel ⁻¹' Iic (aCurve 0) ∩ Icc (1 / 4 : ℝ) (3 / 8) = Icc (1 / 4 : ℝ) (3 / 8) := by
    ext v
    simp [le_iff, dLevel, dCurve, aCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    aLow_orthant_null 0 _, aHigh_orthant_null 0 _, e2, e3, e4]
  simp only [Real.volume_Icc, mul_zero, zero_add, add_zero]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_bCurve {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    law.real (Iic (bCurve u)) = (u + 1) / 4 := by
  have e0 : aLow ⁻¹' Iic (bCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, aLow, aCurve, bCurve] ; grind
  have e1 : aHigh ⁻¹' Iic (bCurve u) ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext v
    simp [le_iff, aHigh, aCurve, bCurve] ; grind
  have e2 : bLevel ⁻¹' Iic (bCurve u) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) ((u + 1) / 4) := by
    ext v
    simp [le_iff, bLevel, bCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (bCurve u) ∩ Icc (0 : ℝ) (1 / 8) = ∅ := by
    ext v
    simp [le_iff, cLevel, cCurve, bCurve]
  have e4 : dLevel ⁻¹' Iic (bCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, dLevel, dCurve, bCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    e0, e1, e2, e3, e4]
  simp only [Real.volume_Icc, measure_empty, mul_zero, zero_add, add_zero]

  simp only [ENNReal.toReal_ofReal']
  norm_num

  all_goals nlinarith [hu.1, hu.2]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_cCurve {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) (-2)) :
    law.real (Iic (cCurve u)) = (u + 3) / 8 := by
  have e0 : aLow ⁻¹' Iic (cCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, aLow, aCurve, cCurve] ; grind
  have e1 : aHigh ⁻¹' Iic (cCurve u) ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext v
    simp [le_iff, aHigh, aCurve, cCurve] ; grind
  have e2 : bLevel ⁻¹' Iic (cCurve u) ∩ Icc (0 : ℝ) (1 / 2) = ∅ := by
    ext v
    simp [le_iff, bLevel, bCurve, cCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (cCurve u) ∩ Icc (0 : ℝ) (1 / 8) = Icc (0 : ℝ) ((u + 3) / 8) := by
    ext v
    simp [le_iff, cLevel, cCurve] ; grind
  have e4 : dLevel ⁻¹' Iic (cCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, dLevel, dCurve, cCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    e0, e1, e2, e3, e4]
  simp only [Real.volume_Icc, measure_empty, mul_zero, zero_add, add_zero]

  simp only [ENNReal.toReal_ofReal']
  norm_num

  all_goals nlinarith [hu.1, hu.2]

/-- The joint CDF on the indicated component support. -/
theorem law_real_Iic_dCurve {u : ℝ} (hu : u ∈ Ico (-3 : ℝ) 0) :
    law.real (Iic (dCurve u)) = 1 / 4 + (u + 3) / 24 := by
  have e0 : aLow ⁻¹' Iic (dCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext v
    simp [le_iff, aLow, aCurve, dCurve] ; grind
  have e1 : aHigh ⁻¹' Iic (dCurve u) ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext v
    simp [le_iff, aHigh, aCurve, dCurve] ; grind
  have e2 : bLevel ⁻¹' Iic (dCurve u) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) (1 / 4) := by
    ext v
    simp [le_iff, bLevel, bCurve, dCurve] ; grind
  have e3 : cLevel ⁻¹' Iic (dCurve u) ∩ Icc (0 : ℝ) (1 / 8) = ∅ := by
    ext v
    simp [le_iff, cLevel, cCurve, dCurve] ; grind
  have e4 : dLevel ⁻¹' Iic (dCurve u) ∩ Icc (1 / 4 : ℝ) (3 / 8) =
      Icc (1 / 4 : ℝ) (1 / 4 + (u + 3) / 24) := by
    ext v
    simp [le_iff, dLevel, dCurve] ; grind
  rw [measureReal_def, law_apply measurableSet_Iic,
    e0, e1, e2, e3, e4]
  simp only [Real.volume_Icc, measure_empty, mul_zero, zero_add, add_zero]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  norm_num

  all_goals nlinarith [hu.1, hu.2]

/-- A density of the distribution of the joint CDF value. Endpoint values are immaterial. -/
noncomputable def density (s : ℝ) : ℝ :=
  (Icc (0 : ℝ) (1 / 2)).indicator 1 s + (Icc (0 : ℝ) (1 / 8)).indicator 1 s +
    (Icc (1 / 4 : ℝ) (23 / 48)).indicator (fun _ => 18 / 11) s

/-- The explicit score density is Borel measurable. -/
theorem measurable_density : Measurable density :=
  ((measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)).add
      (measurable_const.indicator measurableSet_Icc)

/-- The explicit score density is nonnegative everywhere. -/
theorem density_nonneg (s : ℝ) : 0 ≤ density s :=
  add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _))
      (indicator_nonneg (fun _ _ => by norm_num) _)

private noncomputable def initialKernel : Kernel ℝ (Fin 2 → ℝ) where
  toFun s := (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac (bLevel s) +
    (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac (cLevel s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    exact (measurable_const.mul ((measurable_one.indicator hS).comp measurable_bLevel)).add
      (measurable_const.mul ((measurable_one.indicator hS).comp measurable_cLevel))

private noncomputable def lowerKernel : Kernel ℝ (Fin 2 → ℝ) where
  toFun s := (ENNReal.ofReal (7 / 29 : ℝ)) • Measure.dirac (aLow s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (bLevel s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (dLevel s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    exact ((measurable_const.mul ((measurable_one.indicator hS).comp measurable_aLow)).add
      (measurable_const.mul ((measurable_one.indicator hS).comp measurable_bLevel))).add
      (measurable_const.mul ((measurable_one.indicator hS).comp measurable_dLevel))

private noncomputable def upperKernel : Kernel ℝ (Fin 2 → ℝ) where
  toFun s := (ENNReal.ofReal (18 / 29 : ℝ)) • Measure.dirac (aHigh s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (bLevel s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    exact (measurable_const.mul ((measurable_one.indicator hS).comp measurable_aHigh)).add
      (measurable_const.mul ((measurable_one.indicator hS).comp measurable_bLevel))

private instance : IsMarkovKernel initialKernel := by
  refine ⟨fun s => ⟨?_⟩⟩
  change (ENNReal.ofReal (1 / 2) • Measure.dirac (bLevel s) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (cLevel s)) univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

private instance : IsMarkovKernel lowerKernel := by
  refine ⟨fun s => ⟨?_⟩⟩
  change (ENNReal.ofReal (7 / 29) • Measure.dirac (aLow s) +
    ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel s) +
    ENNReal.ofReal (11 / 29) • Measure.dirac (dLevel s)) univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p := 7 / 29) (q := 11 / 29) (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (p := 7 / 29 + 11 / 29) (q := 11 / 29)
      (by norm_num) (by norm_num)]
  norm_num

private instance : IsMarkovKernel upperKernel := by
  refine ⟨fun s => ⟨?_⟩⟩
  change (ENNReal.ofReal (18 / 29) • Measure.dirac (aHigh s) +
    ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel s)) univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p := 18 / 29) (q := 11 / 29) (by norm_num) (by norm_num)]
  norm_num

/-- A global ordinary regular conditional version. At the critical level `3/8`, its
antichain atom lies at the origin and is not on the exact conditioning fiber. -/
noncomputable def kernel : Kernel ℝ (Fin 2 → ℝ) := by
  classical
  exact Kernel.piecewise (s := Icc (0 : ℝ) (1 / 8)) measurableSet_Icc initialKernel
    (Kernel.piecewise (s := Ico (1 / 4 : ℝ) (3 / 8)) measurableSet_Ico lowerKernel
      (Kernel.piecewise (s := Icc (3 / 8 : ℝ) (23 / 48)) measurableSet_Icc upperKernel
        (Kernel.piecewise (s := Icc (0 : ℝ) (1 / 2)) measurableSet_Icc
          (Kernel.deterministic bLevel measurable_bLevel)
          (Kernel.deterministic (fun _ => aCurve 0) measurable_const))))

instance isMarkovKernel_kernel : IsMarkovKernel kernel := by
  classical
  unfold kernel
  infer_instance

private theorem kernel_apply_mid {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48)) :
    kernel s = if s < 3 / 8 then lowerKernel s else upperKernel s := by
  classical
  have h0 : s ∉ Icc (0 : ℝ) (1 / 8) := by intro h; linarith [h.2, hs.1]
  simp only [kernel, Kernel.piecewise_apply, ite_eq_right h0]
  by_cases h : s < 3 / 8
  · rw [ite_eq_left (show s ∈ Ico (1 / 4 : ℝ) (3 / 8) from ⟨hs.1.le, h⟩), ite_eq_left h]
  · rw [ite_eq_right (show s ∉ Ico (1 / 4 : ℝ) (3 / 8) from fun hx => h hx.2),
      ite_eq_left (show s ∈ Icc (3 / 8 : ℝ) (23 / 48) from ⟨not_lt.1 h, hs.2.le⟩),
      ite_eq_right h]

private theorem integral_lowerKernel (φ : (Fin 2 → ℝ) →ᵇ ℝ) (s : ℝ) :
    ∫ x, φ x ∂lowerKernel s = (7 / 29 : ℝ) * φ (aLow s) +
      (11 / 29 : ℝ) * φ (bLevel s) + (11 / 29 : ℝ) * φ (dLevel s) := by
  have h1 := (φ.integrable (Measure.dirac (aLow s))).smul_measure
    (c := ENNReal.ofReal (7 / 29)) ENNReal.ofReal_ne_top
  have h2 := (φ.integrable (Measure.dirac (bLevel s))).smul_measure
    (c := ENNReal.ofReal (11 / 29)) ENNReal.ofReal_ne_top
  have h3 := (φ.integrable (Measure.dirac (dLevel s))).smul_measure
    (c := ENNReal.ofReal (11 / 29)) ENNReal.ofReal_ne_top
  change ∫ x, φ x ∂((ENNReal.ofReal (7 / 29 : ℝ)) • Measure.dirac (aLow s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (bLevel s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (dLevel s)) = _
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]
  simp [integral_smul_measure, integral_dirac' _ _ φ.continuous.stronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 29),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 29)]

private theorem integral_upperKernel (φ : (Fin 2 → ℝ) →ᵇ ℝ) (s : ℝ) :
    ∫ x, φ x ∂upperKernel s = (18 / 29 : ℝ) * φ (aHigh s) +
      (11 / 29 : ℝ) * φ (bLevel s) := by
  have h1 := (φ.integrable (Measure.dirac (aHigh s))).smul_measure
    (c := ENNReal.ofReal (18 / 29)) ENNReal.ofReal_ne_top
  have h2 := (φ.integrable (Measure.dirac (bLevel s))).smul_measure
    (c := ENNReal.ofReal (11 / 29)) ENNReal.ofReal_ne_top
  change ∫ x, φ x ∂((ENNReal.ofReal (18 / 29 : ℝ)) • Measure.dirac (aHigh s) +
    (ENNReal.ofReal (11 / 29 : ℝ)) • Measure.dirac (bLevel s)) = _
  rw [integral_add_measure h1 h2]
  simp [integral_smul_measure, integral_dirac' _ _ φ.continuous.stronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 18 / 29),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 29)]

/-- The regular version is weakly continuous on a full neighborhood of the conditioning
interval, including the critical nonproper level. The two left atoms merge there. -/
theorem isWeaklyContinuousAt_kernel {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48)) :
    IsWeaklyContinuousAt kernel s := by
  intro φ
  have haL : Continuous fun r => φ (aLow r) :=
    φ.continuous.comp (continuous_aCurve.comp (by fun_prop))
  have haH : Continuous fun r => φ (aHigh r) :=
    φ.continuous.comp (continuous_aCurve.comp (by fun_prop))
  have hb : Continuous fun r => φ (bLevel r) :=
    φ.continuous.comp (continuous_bCurve.comp (by fun_prop))
  have hd : Continuous fun r => φ (dLevel r) :=
    φ.continuous.comp (continuous_dCurve.comp (by fun_prop))
  have hcont : Continuous fun r : ℝ => if r < 3 / 8 then
      (7 / 29 : ℝ) * φ (aLow r) + (11 / 29 : ℝ) * φ (bLevel r) +
        (11 / 29 : ℝ) * φ (dLevel r) else
      (18 / 29 : ℝ) * φ (aHigh r) + (11 / 29 : ℝ) * φ (bLevel r) := by
    apply Continuous.if _ (((haL.const_mul _).add (hb.const_mul _)).add (hd.const_mul _))
      ((haH.const_mul _).add (hb.const_mul _))
    intro r hr
    have he : r = 3 / 8 := by
      change r ∈ frontier (Iio (3 / 8 : ℝ)) at hr
      simpa only [frontier_Iio, mem_singleton_iff] using hr
    subst r
    norm_num [aLow, aHigh, dLevel, aCurve, dCurve]
    ring
  refine hcont.continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [kernel_apply_mid hr]
  split_ifs <;> simp only [integral_lowerKernel, integral_upperKernel]

private theorem law_real_Iic_aLow {s : ℝ} (hs : s ∈ Ico (1 / 4 : ℝ) (3 / 8)) :
    law.real (Iic (aLow s)) = s := by
  change law.real (Iic (aCurve (4 * (s - 3 / 8)))) = s
  rw [law_real_Iic_aCurve_neg ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

private theorem law_real_Iic_aHigh {s : ℝ} (hs : s ∈ Ioc (3 / 8 : ℝ) (23 / 48)) :
    law.real (Iic (aHigh s)) = s := by
  change law.real (Iic (aCurve ((24 / 5) * (s - 3 / 8)))) = s
  rw [law_real_Iic_aCurve_pos ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

private theorem law_real_Iic_bLevel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    law.real (Iic (bLevel s)) = s := by
  change law.real (Iic (bCurve (4 * s - 1))) = s
  rw [law_real_Iic_bCurve ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

private theorem law_real_Iic_cLevel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 8)) :
    law.real (Iic (cLevel s)) = s := by
  change law.real (Iic (cCurve (8 * s - 3))) = s
  rw [law_real_Iic_cCurve ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

private theorem law_real_Iic_dLevel {s : ℝ} (hs : s ∈ Ico (1 / 4 : ℝ) (3 / 8)) :
    law.real (Iic (dLevel s)) = s := by
  change law.real (Iic (dCurve (24 * s - 9))) = s
  rw [law_real_Iic_dCurve ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring

/-- Below the critical level, the regular conditional version has three atoms. -/
theorem kernel_apply_lower {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (3 / 8)) :
    kernel s = ENNReal.ofReal (7 / 29) • Measure.dirac (aLow s) +
      ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel s) +
      ENNReal.ofReal (11 / 29) • Measure.dirac (dLevel s) := by
  rw [kernel_apply_mid ⟨hs.1, by linarith [hs.2]⟩, ite_eq_left hs.2]
  rfl

/-- Above the critical level, the regular conditional version has two atoms. -/
theorem kernel_apply_upper {s : ℝ} (hs : s ∈ Ioo (3 / 8 : ℝ) (23 / 48)) :
    kernel s = ENNReal.ofReal (18 / 29) • Measure.dirac (aHigh s) +
      ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel s) := by
  rw [kernel_apply_mid ⟨by linarith [hs.1], hs.2⟩, ite_eq_right (not_lt.2 hs.1.le)]
  rfl

/-- The density is constant on the full neighborhood used by the Kendall example. -/
theorem density_eq_mid {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48)) :
    density s = 29 / 11 := by
  have hb : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : s ∉ Icc (0 : ℝ) (1 / 8) := by intro h; linarith [h.2, hs.1]
  simp only [density, indicator_of_mem hb, indicator_of_notMem hc,
    indicator_of_mem (Ioo_subset_Icc_self hs), Pi.one_apply]
  norm_num

/-- The density is continuous at every parameter in the conditioning neighborhood. -/
theorem continuousAt_density {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48)) :
    ContinuousAt density s := by
  refine (continuousAt_const (y := (29 / 11 : ℝ))).congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact (density_eq_mid hr).symm

/-- At the critical level, positive conditional mass lies off the exact CDF fiber. The
kernel remains a legitimate a.e. regular version once its disintegration identity is used. -/
theorem kernel_nonproper_mass :
    kernel (3 / 8) {x | law.real (Iic x) ≠ 3 / 8} = ENNReal.ofReal (18 / 29) := by
  have hS : MeasurableSet {x : Fin 2 → ℝ | law.real (Iic x) ≠ 3 / 8} :=
    (measurableSet_eq_fun (measurable_measureReal_Iic_of_le
      measurableSet_setOf_fst_le_snd_pi law) measurable_const).compl
  have ha : law.real (Iic (aHigh (3 / 8))) = 1 / 2 := by
    simpa only [aHigh, sub_self, mul_zero] using law_real_Iic_zero
  have hb : law.real (Iic (bLevel (3 / 8))) = 3 / 8 :=
    law_real_Iic_bLevel (by norm_num)
  rw [kernel_apply_mid (by norm_num : (3 / 8 : ℝ) ∈ Ioo (1 / 4) (23 / 48)),
    ite_eq_right (lt_irrefl _)]
  change (ENNReal.ofReal (18 / 29) • Measure.dirac (aHigh (3 / 8)) +
    ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel (3 / 8))) _ = _
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  rw [indicator_of_mem (show aHigh (3 / 8) ∈
      {x | law.real (Iic x) ≠ 3 / 8} from by rw [mem_ofPred_eq, ha]; norm_num),
    indicator_of_notMem (show bLevel (3 / 8) ∉
      {x | law.real (Iic x) ≠ 3 / 8} from by rw [mem_ofPred_eq, hb]; simp)]
  simp only [Pi.one_apply, mul_one, mul_zero, add_zero]

private theorem kernel_proper_at {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48))
    (hne : s ≠ 3 / 8) : ∀ᵐ x ∂kernel s, law.real (Iic x) = s := by
  rw [ae_iff]
  have hS : MeasurableSet {x : Fin 2 → ℝ | ¬ law.real (Iic x) = s} :=
    (measurableSet_eq_fun (measurable_measureReal_Iic_of_le
      measurableSet_setOf_fst_le_snd_pi law) measurable_const).compl
  have hb : law.real (Iic (bLevel s)) = s :=
    law_real_Iic_bLevel ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases lt_or_gt_of_ne hne with hl | hr
  · rw [kernel_apply_lower ⟨hs.1, hl⟩]
    have ha := law_real_Iic_aLow ⟨hs.1.le, hl⟩
    have hd := law_real_Iic_dLevel ⟨hs.1.le, hl⟩
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    simp [ha, hb, hd]
  · rw [kernel_apply_upper ⟨hr, hs.2⟩]
    have ha := law_real_Iic_aHigh ⟨hr, hs.2.le⟩
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    simp [ha, hb]

/-- Local exact-level support holds at every off-critical conditioning value. This is the
hypothesis required by the separate proper-version Kendall theorem. -/
theorem kernel_locally_proper {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (23 / 48))
    (hne : s ≠ 3 / 8) : ∀ᶠ r in 𝓝 s, ∀ᵐ x ∂kernel r, law.real (Iic x) = r := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2, eventually_ne_nhds hne] with r hr hne'
  exact kernel_proper_at hr hne'
private theorem ae_level_aLow :
    ∀ᵐ r ∂volume.restrict (Icc (1 / 4 : ℝ) (3 / 8)), law.real (Iic (aLow r)) = r := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).ae_ne (3 / 8)] with r hr hne
  apply law_real_Iic_aLow
  exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩

private theorem ae_level_aHigh :
    ∀ᵐ r ∂volume.restrict (Icc (3 / 8 : ℝ) (23 / 48)), law.real (Iic (aHigh r)) = r := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (volume.restrict (Icc (3 / 8 : ℝ) (23 / 48))).ae_ne (3 / 8)] with r hr hne
  apply law_real_Iic_aHigh
  exact ⟨lt_of_le_of_ne hr.1 (Ne.symm hne), hr.2⟩

private theorem ae_level_bLevel :
    ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), law.real (Iic (bLevel r)) = r := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact law_real_Iic_bLevel hr

private theorem ae_level_cLevel :
    ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) (1 / 8)), law.real (Iic (cLevel r)) = r := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact law_real_Iic_cLevel hr

private theorem ae_level_dLevel :
    ∀ᵐ r ∂volume.restrict (Icc (1 / 4 : ℝ) (3 / 8)), law.real (Iic (dLevel r)) = r := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).ae_ne (3 / 8)] with r hr hne
  apply law_real_Iic_dLevel
  exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩

private theorem map_graph_law :
    law.map (fun x => (law.real (Iic x), x)) =
      ENNReal.ofReal (7 / 11) •
        (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map (fun r => (r, aLow r)) +
      ENNReal.ofReal (18 / 11) •
        (volume.restrict (Icc (3 / 8 : ℝ) (23 / 48))).map (fun r => (r, aHigh r)) +
      (volume.restrict (Icc (0 : ℝ) (1 / 2))).map (fun r => (r, bLevel r)) +
      (volume.restrict (Icc (0 : ℝ) (1 / 8))).map (fun r => (r, cLevel r)) +
      (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map (fun r => (r, dLevel r)) := by
  let g : (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun x => (law.real (Iic x), x)
  have hg : Measurable g :=
    (measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi law).prodMk measurable_id
  have e_aLow : ((volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map aLow).map g =
      (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map (fun r => (r, aLow r)) := by
    rw [Measure.map_map hg measurable_aLow]
    refine Measure.map_congr (ae_level_aLow.mono fun r hr => ?_)
    exact Prod.ext hr rfl
  have e_aHigh : ((volume.restrict (Icc (3 / 8 : ℝ) (23 / 48))).map aHigh).map g =
      (volume.restrict (Icc (3 / 8 : ℝ) (23 / 48))).map (fun r => (r, aHigh r)) := by
    rw [Measure.map_map hg measurable_aHigh]
    refine Measure.map_congr (ae_level_aHigh.mono fun r hr => ?_)
    exact Prod.ext hr rfl
  have e_bLevel : ((volume.restrict (Icc (0 : ℝ) (1 / 2))).map bLevel).map g =
      (volume.restrict (Icc (0 : ℝ) (1 / 2))).map (fun r => (r, bLevel r)) := by
    rw [Measure.map_map hg measurable_bLevel]
    refine Measure.map_congr (ae_level_bLevel.mono fun r hr => ?_)
    exact Prod.ext hr rfl
  have e_cLevel : ((volume.restrict (Icc (0 : ℝ) (1 / 8))).map cLevel).map g =
      (volume.restrict (Icc (0 : ℝ) (1 / 8))).map (fun r => (r, cLevel r)) := by
    rw [Measure.map_map hg measurable_cLevel]
    refine Measure.map_congr (ae_level_cLevel.mono fun r hr => ?_)
    exact Prod.ext hr rfl
  have e_dLevel : ((volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map dLevel).map g =
      (volume.restrict (Icc (1 / 4 : ℝ) (3 / 8))).map (fun r => (r, dLevel r)) := by
    rw [Measure.map_map hg measurable_dLevel]
    refine Measure.map_congr (ae_level_dLevel.mono fun r hr => ?_)
    exact Prod.ext hr rfl
  change law.map g = _
  rw [law]
  simp only [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    e_aLow, e_aHigh, e_bLevel, e_cLevel, e_dLevel]

private theorem density_smul_kernel {r : ℝ} (hne : r ≠ 3 / 8) :
    ENNReal.ofReal (density r) • kernel r =
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator
        (fun s => ENNReal.ofReal (7 / 11) • Measure.dirac (aLow s)) r +
      (Icc (3 / 8 : ℝ) (23 / 48)).indicator
        (fun s => ENNReal.ofReal (18 / 11) • Measure.dirac (aHigh s)) r +
      (Icc (0 : ℝ) (1 / 2)).indicator (fun s => Measure.dirac (bLevel s)) r +
      (Icc (0 : ℝ) (1 / 8)).indicator (fun s => Measure.dirac (cLevel s)) r +
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator (fun s => Measure.dirac (dLevel s)) r := by
  classical
  have hp (p q : ℝ) (hp : 0 ≤ p) :
      ENNReal.ofReal p * ENNReal.ofReal q = ENNReal.ofReal (p * q) :=
    (ENNReal.ofReal_mul hp).symm
  have hhalf : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [hp 2 (1 / 2) (by norm_num)]; norm_num
  have h7 : ENNReal.ofReal (29 / 11) * ENNReal.ofReal (7 / 29) =
      ENNReal.ofReal (7 / 11) := by
    rw [hp (29 / 11) (7 / 29) (by norm_num)]; congr 1; ring
  have h11 : ENNReal.ofReal (29 / 11) * ENNReal.ofReal (11 / 29) = 1 := by
    rw [hp (29 / 11) (11 / 29) (by norm_num)]; norm_num
  have h18 : ENNReal.ofReal (29 / 11) * ENNReal.ofReal (18 / 29) =
      ENNReal.ofReal (18 / 11) := by
    rw [hp (29 / 11) (18 / 29) (by norm_num)]; congr 1; ring
  by_cases hC : r ∈ Icc (0 : ℝ) (1 / 8)
  · have hB : r ∈ Icc (0 : ℝ) (1 / 2) := ⟨hC.1, by linarith [hC.2]⟩
    have hL : r ∉ Icc (1 / 4 : ℝ) (3 / 8) := by intro h; linarith [h.1, hC.2]
    have hH : r ∉ Icc (3 / 8 : ℝ) (23 / 48) := by intro h; linarith [h.1, hC.2]
    have hM : r ∉ Icc (1 / 4 : ℝ) (23 / 48) := by intro h; linarith [h.1, hC.2]
    have hd : density r = 2 := by
      simp only [density, indicator_of_mem hB, indicator_of_mem hC,
        indicator_of_notMem hM, Pi.one_apply]; norm_num
    simp only [hd, kernel, Kernel.piecewise_apply, ite_eq_left hC,
      indicator_of_notMem hL, indicator_of_notMem hH, indicator_of_mem hB,
      indicator_of_mem hC, zero_add, add_zero]
    change ENNReal.ofReal 2 • (ENNReal.ofReal (1 / 2) • Measure.dirac (bLevel r) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (cLevel r)) = _
    simp only [smul_add, smul_smul, hhalf, one_smul]
  · by_cases hL : r ∈ Ico (1 / 4 : ℝ) (3 / 8)
    · have hLc : r ∈ Icc (1 / 4 : ℝ) (3 / 8) := ⟨hL.1, hL.2.le⟩
      have hB : r ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hL.1], by linarith [hL.2]⟩
      have hH : r ∉ Icc (3 / 8 : ℝ) (23 / 48) := by intro h; linarith [h.1, hL.2]
      have hM : r ∈ Icc (1 / 4 : ℝ) (23 / 48) := ⟨hL.1, by linarith [hL.2]⟩
      have hd : density r = 29 / 11 := by
        simp only [density, indicator_of_mem hB, indicator_of_notMem hC,
          indicator_of_mem hM, Pi.one_apply]; norm_num
      simp only [hd, kernel, Kernel.piecewise_apply, ite_eq_right hC, ite_eq_left hL,
        indicator_of_mem hLc, indicator_of_notMem hH, indicator_of_mem hB,
        indicator_of_notMem hC, add_zero]
      change ENNReal.ofReal (29 / 11) •
        (ENNReal.ofReal (7 / 29) • Measure.dirac (aLow r) +
          ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel r) +
          ENNReal.ofReal (11 / 29) • Measure.dirac (dLevel r)) = _
      simp only [smul_add, smul_smul, h7, h11, one_smul]
    · by_cases hH : r ∈ Icc (3 / 8 : ℝ) (23 / 48)
      · have hLc : r ∉ Icc (1 / 4 : ℝ) (3 / 8) := by
          intro h; apply hne; exact le_antisymm h.2 hH.1
        have hB : r ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hH.1], by linarith [hH.2]⟩
        have hM : r ∈ Icc (1 / 4 : ℝ) (23 / 48) := ⟨by linarith [hH.1], hH.2⟩
        have hd : density r = 29 / 11 := by
          simp only [density, indicator_of_mem hB, indicator_of_notMem hC,
            indicator_of_mem hM, Pi.one_apply]; norm_num
        simp only [hd, kernel, Kernel.piecewise_apply, ite_eq_right hC, ite_eq_right hL,
          ite_eq_left hH, indicator_of_notMem hLc, indicator_of_mem hH,
          indicator_of_mem hB, indicator_of_notMem hC, zero_add, add_zero]
        change ENNReal.ofReal (29 / 11) •
          (ENNReal.ofReal (18 / 29) • Measure.dirac (aHigh r) +
            ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel r)) = _
        simp only [smul_add, smul_smul, h18, h11, one_smul]
      · have hLc : r ∉ Icc (1 / 4 : ℝ) (3 / 8) := by
          intro h
          rcases lt_or_ge r (3 / 8) with hl | hr
          · exact hL ⟨h.1, hl⟩
          · exact hne (le_antisymm h.2 hr)
        have hM : r ∉ Icc (1 / 4 : ℝ) (23 / 48) := by
          intro h
          rcases lt_or_ge r (3 / 8) with hl | hr
          · exact hL ⟨h.1, hl⟩
          · exact hH ⟨hr, h.2⟩
        by_cases hB : r ∈ Icc (0 : ℝ) (1 / 2)
        · have hd : density r = 1 := by
            simp only [density, indicator_of_mem hB, indicator_of_notMem hC,
              indicator_of_notMem hM, Pi.one_apply]; norm_num
          simp only [hd, kernel, Kernel.piecewise_apply, ite_eq_right hC, ite_eq_right hL,
            ite_eq_right hH, ite_eq_left hB, Kernel.deterministic_apply,
            indicator_of_notMem hLc, indicator_of_notMem hH, indicator_of_mem hB,
            indicator_of_notMem hC, zero_add, add_zero, ENNReal.ofReal_one, one_smul]
        · have hd : density r = 0 := by
            simp only [density, indicator_of_notMem hB, indicator_of_notMem hC,
              indicator_of_notMem hM]; norm_num
          simp only [hd, ENNReal.ofReal_zero, zero_smul, indicator_of_notMem hLc,
            indicator_of_notMem hH, indicator_of_notMem hB, indicator_of_notMem hC, add_zero]

private theorem map_graph_piece_apply (g : ℝ → Fin 2 → ℝ) (hg : Measurable g)
    (I : Set ℝ) (hI : MeasurableSet I) (S : Set (ℝ × (Fin 2 → ℝ))) (hS : MeasurableSet S) :
    ((volume.restrict I).map (fun r => (r, g r))) S =
      ∫⁻ r, I.indicator (fun s => S.indicator 1 (s, g s)) r ∂volume := by
  have hψ : Measurable fun r : ℝ => (r, g r) := measurable_id.prodMk hg
  rw [lintegral_indicator hI, Measure.map_apply hψ hS]
  change (volume.restrict I) ((fun r => (r, g r)) ⁻¹' S) =
    ∫⁻ r, (((fun r => (r, g r)) ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) r ∂volume.restrict I
  exact (lintegral_indicator_one (hψ hS)).symm

/-- The full joint distribution disintegration. The kernel is an ordinary measurable
Markov regular version; the selected value at `3/8` is deliberately nonproper. -/
theorem law_map_eq_compProd :
    law.map (fun x => (law.real (Iic x), x)) =
      (volume.withDensity fun r => ENNReal.ofReal (density r)) ⊗ₘ kernel := by
  rw [map_graph_law]
  ext S hS
  have hpm : Measurable (S.indicator (1 : (ℝ × (Fin 2 → ℝ)) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  let f_aLow : ℝ → ℝ≥0∞ := fun r => S.indicator 1 (r, aLow r)
  have hm_aLow : Measurable f_aLow :=
    hpm.comp (measurable_id.prodMk measurable_aLow)
  let f_aHigh : ℝ → ℝ≥0∞ := fun r => S.indicator 1 (r, aHigh r)
  have hm_aHigh : Measurable f_aHigh :=
    hpm.comp (measurable_id.prodMk measurable_aHigh)
  let f_bLevel : ℝ → ℝ≥0∞ := fun r => S.indicator 1 (r, bLevel r)
  have hm_bLevel : Measurable f_bLevel :=
    hpm.comp (measurable_id.prodMk measurable_bLevel)
  let f_cLevel : ℝ → ℝ≥0∞ := fun r => S.indicator 1 (r, cLevel r)
  have hm_cLevel : Measurable f_cLevel :=
    hpm.comp (measurable_id.prodMk measurable_cLevel)
  let f_dLevel : ℝ → ℝ≥0∞ := fun r => S.indicator 1 (r, dLevel r)
  have hm_dLevel : Measurable f_dLevel :=
    hpm.comp (measurable_id.prodMk measurable_dLevel)
  have he : ∀ᵐ r ∂volume, ENNReal.ofReal (density r) * kernel r (Prod.mk r ⁻¹' S) =
      ENNReal.ofReal (7 / 11) *
        (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_aLow r +
      ENNReal.ofReal (18 / 11) *
        (Icc (3 / 8 : ℝ) (23 / 48)).indicator f_aHigh r +
      (Icc (0 : ℝ) (1 / 2)).indicator f_bLevel r +
      (Icc (0 : ℝ) (1 / 8)).indicator f_cLevel r +
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_dLevel r := by
    filter_upwards [volume.ae_ne (3 / 8)] with r hr
    have h := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ (Prod.mk r ⁻¹' S))
      (density_smul_kernel hr)
    have hEval (I : Set ℝ) (g : ℝ → Measure (Fin 2 → ℝ)) :
        (I.indicator g r) (Prod.mk r ⁻¹' S) =
          I.indicator (fun s => g s (Prod.mk r ⁻¹' S)) r := by
      classical
      by_cases hi : r ∈ I
      · simp only [indicator_of_mem hi]
      · rw [indicator_of_notMem hi, indicator_of_notMem hi]; rfl
    have hpre (x : Fin 2 → ℝ) :
        (Prod.mk r ⁻¹' S).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) x =
          S.indicator 1 (r, x) := rfl
    simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply, hEval] at h
    simp only [indicator_apply] at h ⊢
    simp only [Measure.dirac_apply' _ (measurable_prodMk_left hS), hpre] at h
    simpa only [f_aLow, f_aHigh, f_bLevel, f_cLevel, f_dLevel, mul_ite, mul_zero] using h
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [map_graph_piece_apply aLow measurable_aLow (Icc (1 / 4 : ℝ) (3 / 8)) measurableSet_Icc S hS]
  rw [map_graph_piece_apply aHigh measurable_aHigh (Icc (3 / 8 : ℝ) (23 / 48))
    measurableSet_Icc S hS]
  rw [map_graph_piece_apply bLevel measurable_bLevel (Icc (0 : ℝ) (1 / 2)) measurableSet_Icc S hS]
  rw [map_graph_piece_apply cLevel measurable_cLevel (Icc (0 : ℝ) (1 / 8)) measurableSet_Icc S hS]
  rw [map_graph_piece_apply dLevel measurable_dLevel (Icc (1 / 4 : ℝ) (3 / 8))
    measurableSet_Icc S hS]
  rw [Measure.compProd_apply hS, lintegral_withDensity_eq_lintegral_mul
    (f := fun r => ENNReal.ofReal (density r)) _
    (ENNReal.measurable_ofReal.comp measurable_density)
      (Kernel.measurable_kernel_prodMk_left hS)]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he]
  have h1 : Measurable fun r => ENNReal.ofReal (7 / 11) *
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_aLow r :=
    measurable_const.mul (hm_aLow.indicator measurableSet_Icc)
  have h2 : Measurable fun r => ENNReal.ofReal (18 / 11) *
      (Icc (3 / 8 : ℝ) (23 / 48)).indicator f_aHigh r :=
    measurable_const.mul (hm_aHigh.indicator measurableSet_Icc)
  have h3 : Measurable ((Icc (0 : ℝ) (1 / 2)).indicator f_bLevel) :=
    hm_bLevel.indicator measurableSet_Icc
  have h4 : Measurable ((Icc (0 : ℝ) (1 / 8)).indicator f_cLevel) :=
    hm_cLevel.indicator measurableSet_Icc
  rw [lintegral_add_left (f := fun r => ENNReal.ofReal (7 / 11) *
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_aLow r + ENNReal.ofReal (18 / 11) *
      (Icc (3 / 8 : ℝ) (23 / 48)).indicator f_aHigh r +
      (Icc (0 : ℝ) (1 / 2)).indicator f_bLevel r +
      (Icc (0 : ℝ) (1 / 8)).indicator f_cLevel r) (((h1.add h2).add h3).add h4),
    lintegral_add_left (f := fun r => ENNReal.ofReal (7 / 11) *
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_aLow r + ENNReal.ofReal (18 / 11) *
      (Icc (3 / 8 : ℝ) (23 / 48)).indicator f_aHigh r +
      (Icc (0 : ℝ) (1 / 2)).indicator f_bLevel r) ((h1.add h2).add h3),
    lintegral_add_left (f := fun r => ENNReal.ofReal (7 / 11) *
      (Icc (1 / 4 : ℝ) (3 / 8)).indicator f_aLow r + ENNReal.ofReal (18 / 11) *
      (Icc (3 / 8 : ℝ) (23 / 48)).indicator f_aHigh r) (h1.add h2),
    lintegral_add_left h1, lintegral_const_mul _ (hm_aLow.indicator measurableSet_Icc),
    lintegral_const_mul _ (hm_aHigh.indicator measurableSet_Icc)]

/-- The score `F(X)` has the displayed Lebesgue density. -/
theorem law_map_cdf :
    law.map (fun x => law.real (Iic x)) =
      volume.withDensity (fun r => ENNReal.ofReal (density r)) := by
  have h := congrArg (fun μ : Measure (ℝ × (Fin 2 → ℝ)) => μ.map Prod.fst)
    law_map_eq_compProd
  have hF : Measurable fun x : Fin 2 → ℝ => law.real (Iic x) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi law
  have hfst : ((volume.withDensity fun r => ENNReal.ofReal (density r)) ⊗ₘ kernel).map
      Prod.fst = volume.withDensity (fun r => ENNReal.ofReal (density r)) :=
    Measure.fst_compProd _ _
  rw [Measure.map_map (f := fun x : Fin 2 → ℝ => (law.real (Iic x), x))
    measurable_fst (hF.prodMk measurable_id), hfst] at h
  exact h

/-- The score distribution has no atoms, including at the critical level. -/
theorem law_cdf_atom (t : ℝ) : law {x | law.real (Iic x) = t} = 0 := by
  have hF : Measurable fun x : Fin 2 → ℝ => law.real (Iic x) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi law
  have h : (law.map (fun x => law.real (Iic x))) {t} = 0 := by
    rw [law_map_cdf]
    exact measure_singleton t
  rw [Measure.map_apply hF (measurableSet_singleton t)] at h
  exact h

/-- The actual population centering of Kendall's process is continuous. -/
theorem continuous_centering : Continuous fun θ : ℝ =>
    ∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (law.real (Iic x)) ∂law := by
  let Q := law.map (fun x => law.real (Iic x))
  have hF : Measurable fun x : Fin 2 → ℝ => law.real (Iic x) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi law
  have hc : Continuous (cdf Q) := continuous_cdf_of_forall_measure_singleton_eq_zero
    (fun t => by change (law.map _) {t} = 0; rw [law_map_cdf]; exact measure_singleton t)
  have he : ∀ θ, (∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (law.real (Iic x)) ∂law) = cdf Q θ := by
    intro θ
    rw [cdf_eq_real, measureReal_def]
    change _ = ((law.map (fun x => law.real (Iic x))) (Iic θ)).toReal
    rw [Measure.map_apply hF measurableSet_Iic]
    change (∫ x, ((fun x => law.real (Iic x)) ⁻¹' Iic θ).indicator
      (1 : (Fin 2 → ℝ) → ℝ) x ∂law) = _
    exact integral_indicator_one (hF measurableSet_Iic)
  simpa only [he] using hc

end EmpiricalProcess.KendallAtomCrossing
