/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessCounterexample

/-!
# The ordinary-regular-version Kendall counterexample on the unit square

A positive affine order embedding transports the four-curve law into `[0,1]^2`. Its score
density and conditional disintegration are preserved. The transported iid sample has exactly
the same empirical Kendall process, so uniform weak convergence still fails.

This matches the unit-square notation in van der Vaart and Wellner (2023), Corollary 3.13.20,
p. 581, under the ordinary almost-everywhere regular-kernel interpretation. The selected
critical conditional value is nonproper; the separate locally proper positive theorem remains
valid.
-/

namespace EmpiricalProcess.KendallAtomCrossing

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The positive affine coordinate transformation into the unit square. -/
noncomputable def unitSquareMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(x 0 + 4) / 5, (x 1 + 3) / 4]

private theorem continuous_unitSquareMap : Continuous unitSquareMap := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [unitSquareMap] <;> fun_prop

private theorem measurable_unitSquareMap : Measurable unitSquareMap :=
  continuous_unitSquareMap.measurable

private theorem unitSquareMap_le_iff (x y : Fin 2 → ℝ) :
    unitSquareMap x ≤ unitSquareMap y ↔ x ≤ y := by
  constructor
  · intro h j
    fin_cases j
    · change x 0 ≤ y 0
      have h0 := h 0
      change (x 0 + 4) / 5 ≤ (y 0 + 4) / 5 at h0
      linarith
    · change x 1 ≤ y 1
      have h1 := h 1
      change (x 1 + 3) / 4 ≤ (y 1 + 3) / 4 at h1
      linarith
  · intro h j
    fin_cases j
    · change (x 0 + 4) / 5 ≤ (y 0 + 4) / 5
      linarith [h 0]
    · change (x 1 + 3) / 4 ≤ (y 1 + 3) / 4
      linarith [h 1]

/-- The counterexample law transported into the unit square. -/
noncomputable def unitSquareLaw : Measure (Fin 2 → ℝ) := law.map unitSquareMap

instance isProbabilityMeasure_unitSquareLaw : IsProbabilityMeasure unitSquareLaw :=
  inferInstanceAs (IsProbabilityMeasure (law.map unitSquareMap))

/-- The transported measurable Markov conditional version. -/
noncomputable def unitSquareKernel : Kernel ℝ (Fin 2 → ℝ) := kernel.map unitSquareMap

instance isMarkovKernel_unitSquareKernel : IsMarkovKernel unitSquareKernel :=
  Kernel.IsMarkovKernel.map kernel measurable_unitSquareMap

private theorem unitSquareLaw_real_Iic (x : Fin 2 → ℝ) :
    unitSquareLaw.real (Iic (unitSquareMap x)) = law.real (Iic x) := by
  rw [measureReal_def, unitSquareLaw,
    Measure.map_apply measurable_unitSquareMap measurableSet_Iic]
  have he : unitSquareMap ⁻¹' Iic (unitSquareMap x) = Iic x := by
    ext y
    exact unitSquareMap_le_iff y x
  rw [he]
  rfl

/-- The joint score/sample law has exactly the same score density after transport. -/
theorem unitSquareLaw_map_eq_compProd :
    unitSquareLaw.map (fun x => (unitSquareLaw.real (Iic x), x)) =
      (volume.withDensity fun r => ENNReal.ofReal (density r)) ⊗ₘ unitSquareKernel := by
  have hF : Measurable fun x : Fin 2 → ℝ => unitSquareLaw.real (Iic x) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _
  change (law.map unitSquareMap).map (fun x => (unitSquareLaw.real (Iic x), x)) = _
  rw [Measure.map_map (g := fun x : Fin 2 → ℝ => (unitSquareLaw.real (Iic x), x))
    (hF.prodMk measurable_id) measurable_unitSquareMap]
  have he : (fun x => (unitSquareLaw.real (Iic (unitSquareMap x)), unitSquareMap x)) =
      Prod.map id unitSquareMap ∘ (fun x => (law.real (Iic x), x)) := by
    funext x
    simp only [unitSquareLaw_real_Iic, Function.comp_apply, Prod.map_apply, id_eq]
  change law.map (fun x =>
    (unitSquareLaw.real (Iic (unitSquareMap x)), unitSquareMap x)) = _
  rw [he, ← Measure.map_map (f := fun x : Fin 2 → ℝ => (law.real (Iic x), x))
    (g := Prod.map id unitSquareMap) (measurable_id.prodMap measurable_unitSquareMap)
    ((measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _).prodMk
      measurable_id), law_map_eq_compProd]
  change _ = (volume.withDensity fun r => ENNReal.ofReal (density r)) ⊗ₘ
    kernel.map unitSquareMap
  exact (Measure.compProd_map measurable_unitSquareMap).symm

/-- The transported joint-CDF score has the same explicit Lebesgue density. -/
theorem unitSquareLaw_map_cdf :
    unitSquareLaw.map (fun x => unitSquareLaw.real (Iic x)) =
      volume.withDensity (fun r => ENNReal.ofReal (density r)) := by
  have hF : Measurable fun x : Fin 2 → ℝ => unitSquareLaw.real (Iic x) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _
  change (law.map unitSquareMap).map (fun x => unitSquareLaw.real (Iic x)) = _
  rw [Measure.map_map (g := fun x : Fin 2 → ℝ => unitSquareLaw.real (Iic x))
    hF measurable_unitSquareMap]
  have he : (fun x => unitSquareLaw.real (Iic (unitSquareMap x))) =
      fun x => law.real (Iic x) := funext unitSquareLaw_real_Iic
  change law.map (fun x => unitSquareLaw.real (Iic (unitSquareMap x))) = _
  rw [he, law_map_cdf]

/-- The transported regular conditional version is ordinarily weakly continuous, including
at the critical conditioning parameter. -/
theorem isWeaklyContinuousAt_unitSquareKernel {r : ℝ}
    (hr : r ∈ Ioo (1 / 4 : ℝ) (23 / 48)) : IsWeaklyContinuousAt unitSquareKernel r :=
  (isWeaklyContinuousAt_kernel hr).map measurable_unitSquareMap continuous_unitSquareMap

private theorem empDistrib_unitSquareMap {n : ℕ} (y : Fin n → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    empDistrib (fun i => unitSquareMap (y i)) (unitSquareMap x) = empDistrib y x := by
  simp only [empDistrib, indicator_apply, mem_Iic, unitSquareMap_le_iff, Pi.one_apply]

private theorem unitSquare_centering (θ : ℝ) :
    (∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (unitSquareLaw.real (Iic x)) ∂unitSquareLaw) =
      ∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (law.real (Iic x)) ∂law := by
  have hm : Measurable fun x : Fin 2 → ℝ =>
      (Iic θ).indicator (1 : ℝ → ℝ) (unitSquareLaw.real (Iic x)) :=
    (measurable_const.indicator measurableSet_Iic).comp
      (measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi unitSquareLaw)
  change (∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (unitSquareLaw.real (Iic x))
    ∂law.map unitSquareMap) = _
  rw [integral_map measurable_unitSquareMap.aemeasurable hm.aestronglyMeasurable]
  simp only [unitSquareLaw_real_Iic]

/-- The actual Kendall process of the transported iid sample. -/
noncomputable def unitSquareProcess (n : ℕ) (ω : ℕ → Fin 2 → ℝ) :
    LInf (Icc (5 / 16 : ℝ) (7 / 16)) :=
  kendallProcess unitSquareLaw (fun x => unitSquareLaw.real (Iic x))
    (empDistrib (fun i : Fin n => unitSquareMap (ω i))) (Icc (5 / 16 : ℝ) (7 / 16))
    (fun i : Fin n => unitSquareMap (ω i))

/-- Every empirical and population term agrees under the order-preserving transport. -/
theorem unitSquareProcess_eq_process (n : ℕ) (ω : ℕ → Fin 2 → ℝ) :
    unitSquareProcess n ω = process n ω := by
  ext θ
  simp only [unitSquareProcess, process, kendallProcess_apply,
    empDistrib_unitSquareMap, unitSquare_centering]

/-- The transformed sample is independent. -/
theorem iIndepFun_unitSquareSample :
    iIndepFun (fun i (ω : ℕ → Fin 2 → ℝ) => unitSquareMap (ω i)) (canonLaw law) :=
  (iIndepFun_canonSample law).comp (fun _ => unitSquareMap)
    (fun _ => measurable_unitSquareMap)

/-- Every transformed observation is Borel measurable. -/
theorem measurable_unitSquareSample (i : ℕ) :
    Measurable (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω i)) :=
  measurable_unitSquareMap.comp (measurable_canonSample i)

/-- Every transformed observation has exactly the transported law. -/
theorem map_unitSquareSample (i : ℕ) :
    (canonLaw law).map (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω i)) = unitSquareLaw := by
  change (canonLaw law).map (unitSquareMap ∘ canonSample i) = law.map unitSquareMap
  rw [← Measure.map_map measurable_unitSquareMap (measurable_canonSample i), map_canonSample]

/-- The transformed observations are identically distributed. -/
theorem identDistrib_unitSquareSample (i : ℕ) :
    IdentDistrib (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω i))
      (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω 0)) (canonLaw law) (canonLaw law) :=
  (identDistrib_canonSample law i).comp measurable_unitSquareMap

/-- The transported actual iid Kendall process has no uniform weak limit. -/
theorem not_weakConv_unitSquareProcess
    (ν : Measure (LInf (Icc (5 / 16 : ℝ) (7 / 16)))) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw law) unitSquareProcess atTop ν := by
  intro h
  exact not_weakConv_process ν (h.congr_eventually
    (Eventually.of_forall fun n ω => unitSquareProcess_eq_process n ω))

/-- The transported law is concentrated on the literal unit square. -/
theorem unitSquareLaw_cube : unitSquareLaw (Icc (0 : Fin 2 → ℝ) 1) = 1 := by
  have hCube : MeasurableSet (Icc (0 : Fin 2 → ℝ) 1) := measurableSet_Icc
  let S : Set (Fin 2 → ℝ) := unitSquareMap ⁻¹' (Icc (0 : Fin 2 → ℝ) 1)ᶜ
  have hS : MeasurableSet S := measurable_unitSquareMap hCube.compl
  have e0 : aLow ⁻¹' S ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [S, unitSquareMap, aLow, aCurve, Pi.le_def, Fin.forall_fin_two] ; grind
  have e1 : aHigh ⁻¹' S ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext r
    simp [S, unitSquareMap, aHigh, aCurve, Pi.le_def, Fin.forall_fin_two] ; grind
  have e2 : bLevel ⁻¹' S ∩ Icc (0 : ℝ) (1 / 2) = ∅ := by
    ext r
    simp [S, unitSquareMap, bLevel, bCurve, Pi.le_def, Fin.forall_fin_two] ; grind
  have e3 : cLevel ⁻¹' S ∩ Icc (0 : ℝ) (1 / 8) = ∅ := by
    ext r
    simp [S, unitSquareMap, cLevel, cCurve, Pi.le_def, Fin.forall_fin_two] ; grind
  have e4 : dLevel ⁻¹' S ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [S, unitSquareMap, dLevel, dCurve, Pi.le_def, Fin.forall_fin_two] ; grind
  have hNull : unitSquareLaw (Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 := by
    rw [unitSquareLaw, Measure.map_apply measurable_unitSquareMap hCube.compl]
    change law S = 0
    rw [law_apply hS, e0, e1, e2, e3, e4]
    simp
  have h := measure_add_measure_compl (μ := unitSquareLaw) hCube
  simpa only [hNull, add_zero, measure_univ] using h

/-- The ordinary conditional version stays nonproper after the positive affine transport. -/
theorem unitSquareKernel_nonproper_mass :
    unitSquareKernel (3 / 8) {x | unitSquareLaw.real (Iic x) ≠ 3 / 8} =
      ENNReal.ofReal (18 / 29) := by
  have hS : MeasurableSet {x : Fin 2 → ℝ | unitSquareLaw.real (Iic x) ≠ 3 / 8} :=
    (measurableSet_eq_fun (measurable_measureReal_Iic_of_le
      measurableSet_setOf_fst_le_snd_pi unitSquareLaw) measurable_const).compl
  rw [unitSquareKernel, Kernel.map_apply _ measurable_unitSquareMap,
    Measure.map_apply measurable_unitSquareMap hS]
  have he : unitSquareMap ⁻¹' {x | unitSquareLaw.real (Iic x) ≠ 3 / 8} =
      {x | law.real (Iic x) ≠ 3 / 8} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, unitSquareLaw_real_Iic]
  rw [he, kernel_nonproper_mass]

/-- All density, ordinary regular-kernel and iid conditions of the unit-square example are
satisfied, yet its actual empirical Kendall process has no uniform weak limit. The regular
version is interpreted through its measurable Markov disintegration identity. -/
theorem unitSquare_counterexample :
    Measurable density ∧ (∀ r, 0 ≤ density r) ∧
      unitSquareLaw (Icc (0 : Fin 2 → ℝ) 1) = 1 ∧
      unitSquareLaw.map (fun x => unitSquareLaw.real (Iic x)) =
        volume.withDensity (fun r => ENNReal.ofReal (density r)) ∧
      unitSquareLaw.map (fun x => (unitSquareLaw.real (Iic x), x)) =
        (volume.withDensity fun r => ENNReal.ofReal (density r)) ⊗ₘ unitSquareKernel ∧
      (IsOpen (Ioo (1 / 4 : ℝ) (23 / 48)) ∧
        Icc (5 / 16 : ℝ) (7 / 16) ⊆ Ioo (1 / 4 : ℝ) (23 / 48) ∧
        ContinuousOn density (Ioo (1 / 4 : ℝ) (23 / 48))) ∧
      (∀ r ∈ Icc (5 / 16 : ℝ) (7 / 16), IsWeaklyContinuousAt unitSquareKernel r) ∧
      (∀ i, Measurable (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω i))) ∧
      iIndepFun (fun i (ω : ℕ → Fin 2 → ℝ) => unitSquareMap (ω i)) (canonLaw law) ∧
      (∀ i, (canonLaw law).map (fun ω : ℕ → Fin 2 → ℝ => unitSquareMap (ω i)) =
        unitSquareLaw) ∧
      ∀ ν : Measure (LInf (Icc (5 / 16 : ℝ) (7 / 16))), IsProbabilityMeasure ν →
        ¬ WeakConv (fun _ : ℕ => canonLaw law) unitSquareProcess atTop ν := by
  refine ⟨measurable_density, density_nonneg, unitSquareLaw_cube, unitSquareLaw_map_cdf,
    unitSquareLaw_map_eq_compProd, ?_, ?_, measurable_unitSquareSample,
    iIndepFun_unitSquareSample, map_unitSquareSample, ?_⟩
  · refine ⟨isOpen_Ioo, ?_, fun r hr => (continuousAt_density hr).continuousWithinAt⟩
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro r hr
    have hm : r ∈ Ioo (1 / 4 : ℝ) (23 / 48) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact isWeaklyContinuousAt_unitSquareKernel hm
  · intro ν hν
    exact @not_weakConv_unitSquareProcess ν hν

end EmpiricalProcess.KendallAtomCrossing
