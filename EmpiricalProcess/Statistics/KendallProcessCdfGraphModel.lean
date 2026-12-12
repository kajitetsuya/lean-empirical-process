/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessCdfGraph

/-!
# A proper conditional Kendall model approaching an atom from below

An order-preserving augmentation of the two-line law adds the coordinate
`min(x₁/2 - 1/4, 0)`. The new coordinate has an atom at zero, and the lower conditional
branch reaches it from below at conditioning level `1/4`. Nevertheless the exact conditioning
level is preserved. The joint-CDF graph theorem applies, with a nonzero Gaussian covariance.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-- An order embedding which adds a coordinate reaching an atom from below. -/
noncomputable def bentTwoLineMap (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, min (x 1 / 2 - 1 / 4) 0, x 1]

private theorem continuous_bentTwoLineMap : Continuous bentTwoLineMap := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> dsimp [bentTwoLineMap] <;> fun_prop

private theorem measurable_bentTwoLineMap : Measurable bentTwoLineMap :=
  continuous_bentTwoLineMap.measurable

private theorem bentTwoLineMap_le_iff (x y : Fin 2 → ℝ) :
    bentTwoLineMap x ≤ bentTwoLineMap y ↔ x ≤ y := by
  constructor
  · intro h j
    fin_cases j
    · exact h 0
    · exact h 2
  · intro h j
    fin_cases j
    · exact h 0
    · exact min_le_min (by dsimp [bentTwoLineMap]; linarith [h 1]) le_rfl
    · exact h 1

/-- The augmented two-line probability law on three coordinates. -/
noncomputable def bentTwoLineLaw : Measure (Fin 3 → ℝ) := twoLineLaw.map bentTwoLineMap

instance : IsProbabilityMeasure bentTwoLineLaw :=
  inferInstanceAs (IsProbabilityMeasure (twoLineLaw.map bentTwoLineMap))

/-- Its conditional kernel is the pushforward of the explicit two-point conditional kernel. -/
noncomputable def bentTwoLineKernel : Kernel ℝ (Fin 3 → ℝ) :=
  twoLineKernel.map bentTwoLineMap

instance : IsMarkovKernel bentTwoLineKernel :=
  Kernel.IsMarkovKernel.map _ measurable_bentTwoLineMap

private theorem bentTwoLineLaw_real_Iic (x : Fin 2 → ℝ) :
    bentTwoLineLaw.real (Iic (bentTwoLineMap x)) = twoLineLaw.real (Iic x) := by
  rw [measureReal_def, bentTwoLineLaw,
    Measure.map_apply measurable_bentTwoLineMap measurableSet_Iic]
  have he : bentTwoLineMap ⁻¹' Iic (bentTwoLineMap x) = Iic x := by
    ext y
    exact bentTwoLineMap_le_iff y x
  rw [he]
  rfl

private theorem bentTwoLineKernel_real_Ici (s : ℝ) (x : Fin 2 → ℝ) :
    (bentTwoLineKernel s).real (Ici (bentTwoLineMap x)) = (twoLineKernel s).real (Ici x) := by
  rw [measureReal_def, bentTwoLineKernel, Kernel.map_apply _ measurable_bentTwoLineMap,
    Measure.map_apply measurable_bentTwoLineMap measurableSet_Ici]
  have he : bentTwoLineMap ⁻¹' Ici (bentTwoLineMap x) = Ici x := by
    ext y
    exact bentTwoLineMap_le_iff x y
  rw [he]
  rfl

private theorem bentTwoLineLaw_map_eq_compProd :
    bentTwoLineLaw.map (fun z => (bentTwoLineLaw.real (Iic z), z)) =
      (volume.withDensity fun s => ENNReal.ofReal (twoLineDensity s)) ⊗ₘ
        bentTwoLineKernel := by
  have hF : Measurable fun z : Fin 3 → ℝ => bentTwoLineLaw.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _
  change (twoLineLaw.map bentTwoLineMap).map
    (fun z => (bentTwoLineLaw.real (Iic z), z)) = _
  rw [Measure.map_map (g := fun z : Fin 3 → ℝ => (bentTwoLineLaw.real (Iic z), z))
    (hF.prodMk measurable_id) measurable_bentTwoLineMap]
  have he : (fun x => (bentTwoLineLaw.real (Iic (bentTwoLineMap x)), bentTwoLineMap x)) =
      Prod.map id bentTwoLineMap ∘ (fun x => (twoLineLaw.real (Iic x), x)) := by
    funext x
    simp only [bentTwoLineLaw_real_Iic, Function.comp_apply, Prod.map_apply, id_eq]
  change twoLineLaw.map (fun x =>
    (bentTwoLineLaw.real (Iic (bentTwoLineMap x)), bentTwoLineMap x)) = _
  rw [he, ← Measure.map_map
    (f := fun x : Fin 2 → ℝ => (twoLineLaw.real (Iic x), x))
    (g := Prod.map id bentTwoLineMap) (measurable_id.prodMap measurable_bentTwoLineMap)
    ((measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _).prodMk
      measurable_id), twoLineLaw_map_eq_compProd]
  change _ = (volume.withDensity fun s => ENNReal.ofReal (twoLineDensity s)) ⊗ₘ
    twoLineKernel.map bentTwoLineMap
  exact (Measure.compProd_map measurable_bentTwoLineMap).symm

private theorem twoLineKernel_proper {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᵐ x ∂twoLineKernel s, twoLineLaw.real (Iic x) = s := by
  rw [ae_iff]
  have hS : MeasurableSet {x : Fin 2 → ℝ | ¬ twoLineLaw.real (Iic x) = s} :=
    (measurableSet_eq_fun
      (measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi _) measurable_const).compl
  rw [twoLineKernel_apply_measurableSet s hS]
  have hh := twoLineLaw_real_Iic_high (u := s) ⟨hs.1, by linarith [hs.2]⟩
  simp only [indicator_of_notMem (show twoLineLow s ∉
    {x | ¬ twoLineLaw.real (Iic x) = s} from fun h => h (twoLineLaw_real_Iic_low hs)),
    indicator_of_notMem (show twoLineHigh s ∉
    {x | ¬ twoLineLaw.real (Iic x) = s} from fun h => h hh), mul_zero, add_zero]

private theorem bentTwoLineKernel_proper {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ r in 𝓝 s, ∀ᵐ x ∂bentTwoLineKernel r, bentTwoLineLaw.real (Iic x) = r := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  rw [bentTwoLineKernel, Kernel.map_apply _ measurable_bentTwoLineMap]
  refine (ae_map_iff measurable_bentTwoLineMap.aemeasurable
    (measurableSet_eq_fun (measurable_measureReal_Iic_of_le
      measurableSet_setOf_fst_le_snd_pi _) measurable_const)).2 ?_
  filter_upwards [twoLineKernel_proper (Ioo_subset_Icc_self hr)] with x hx
  simpa only [bentTwoLineLaw_real_Iic] using hx

private theorem isWeaklyContinuousAt_bentTwoLineKernel {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) : IsWeaklyContinuousAt bentTwoLineKernel s :=
  ((isWeaklyContinuousAt_twoLineKernel_refined hs).of_atomRefinedPi).map
    measurable_bentTwoLineMap continuous_bentTwoLineMap

private theorem bentTwoLineInfluence_map (s : ℝ) (x : Fin 2 → ℝ) :
    kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel s (bentTwoLineMap x) =
      kendallInfluence twoLineLaw twoLineDensity twoLineKernel s x := by
  simp only [kendallInfluence, bentTwoLineLaw_real_Iic, bentTwoLineKernel_real_Ici]

/-- The augmented, atom-crossing model satisfies the proper conditional-law theorem. Its
Gaussian limit is nondegenerate: at least one covariance is nonzero. All density, conditional
disintegration, weak continuity and local properness assumptions are discharged. -/
theorem weakConv_kendall_edf_bentTwoLine_gaussian :
    ∃ ν : Measure (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsProbabilityMeasure ν ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc (1 / 8 : ℝ) (3 / 8))) => z θ)
        (fun s t => cov[kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel s,
          kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel t; bentTwoLineLaw]) ν ∧
      WeakConv (fun _ : ℕ => canonLaw bentTwoLineLaw) (fun n ω => kendallProcess bentTwoLineLaw
        (fun z => bentTwoLineLaw.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω))
        (Icc (1 / 8 : ℝ) (3 / 8)) (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∃ s t : Icc (1 / 8 : ℝ) (3 / 8),
        cov[kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel s,
          kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel t;
          bentTwoLineLaw] ≠ 0 := by
  obtain ⟨ν, hν, -, hGP, -, -, -, -, hK⟩ := weakConv_kendall_edf_pi_gaussian_of_proper
    bentTwoLineLaw (a := 1 / 8) (b := 3 / 8) measurable_twoLineDensity twoLineDensity_nonneg
    (fun s hs => continuousAt_twoLineDensity ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    bentTwoLineKernel bentTwoLineLaw_map_eq_compProd
    (fun s hs => isWeaklyContinuousAt_bentTwoLineKernel ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s hs => bentTwoLineKernel_proper ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨ν, hν, hGP, hK, ?_⟩
  obtain ⟨-, -, -, -, -, ⟨s, t, hst⟩, -⟩ := weakConv_kendall_edf_twoLine_gaussian
  refine ⟨s, t, ?_⟩
  rw [bentTwoLineLaw, covariance_map
    (measurable_kendallInfluence _ _ _ _).aestronglyMeasurable
    (measurable_kendallInfluence _ _ _ _).aestronglyMeasurable
    measurable_bentTwoLineMap.aemeasurable]
  change cov[fun x => kendallInfluence bentTwoLineLaw twoLineDensity bentTwoLineKernel s
    (bentTwoLineMap x), fun x => kendallInfluence bentTwoLineLaw twoLineDensity
      bentTwoLineKernel t (bentTwoLineMap x); twoLineLaw] ≠ 0
  simpa only [bentTwoLineInfluence_map] using hst

private theorem bentTwoLineLaw_coord_atom : 0 < bentTwoLineLaw {y | y 1 = 0} := by
  rw [bentTwoLineLaw, Measure.map_apply measurable_bentTwoLineMap
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)]
  refine twoLineLaw_pos_of_mapsTo
    ((measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).preimage
      measurable_bentTwoLineMap) (c := 1 / 2) (d := 1) (by norm_num) (by norm_num)
      le_rfl ?_
  intro u hu
  change min (u / 2 - 1 / 4) 0 = 0
  exact min_eq_right (by linarith [hu.1])

private theorem bentTwoLineKernel_halfspace {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    (bentTwoLineKernel s).real {y | 0 ≤ y 1} = if 1 / 4 ≤ s then 2 / 3 else 0 := by
  rw [measureReal_def, bentTwoLineKernel, Kernel.map_apply _ measurable_bentTwoLineMap,
    Measure.map_apply measurable_bentTwoLineMap
      (measurableSet_le measurable_const (measurable_pi_apply 1)),
    twoLineKernel_apply_measurableSet _
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).preimage
        measurable_bentTwoLineMap)]
  have hlow : bentTwoLineMap (twoLineLow s) 1 = min (s - 1 / 4) 0 := by
    simp only [bentTwoLineMap, Matrix.cons_val_one, Matrix.cons_val_zero,
      twoLineLow_one]
    congr 1
    ring
  have hhigh : ¬ 0 ≤ bentTwoLineMap (twoLineHigh s) 1 := by
    change ¬ 0 ≤ min (s / 2 - 1 / 4) 0
    have hh : s / 2 - 1 / 4 < 0 := by linarith [hs.2]
    rw [min_eq_left hh.le]
    exact not_le.2 hh
  have hw : twoLineWeight s = 2 / 3 := indicator_of_mem (Ioo_subset_Icc_self hs) _
  by_cases h : 1 / 4 ≤ s
  · have hl : 0 ≤ bentTwoLineMap (twoLineLow s) 1 := by rw [hlow]; exact le_min (by linarith) le_rfl
    rw [ite_eq_left h]
    simp only [mem_preimage, mem_ofPred_eq, hl, hhigh, indicator_of_mem, not_false_eq_true,
      indicator_of_notMem, Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [hw, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  · have hl : ¬ 0 ≤ bentTwoLineMap (twoLineLow s) 1 := by
      rw [hlow, min_eq_left (by linarith : s - 1 / 4 ≤ 0)]
      linarith
    rw [ite_eq_right h]
    simp only [mem_preimage, mem_ofPred_eq, hl, hhigh, not_false_eq_true,
      indicator_of_notMem, mul_zero, add_zero, ENNReal.toReal_zero]

/-- This model is outside refined weak continuity: its conditional lower branch reaches
the atomic hyperplane from below. Proper joint-CDF graph continuity still holds. -/
theorem not_isWeaklyContinuousAt_bentTwoLineKernel_refined :
    ¬ IsWeaklyContinuousAt (AtomRefinedPi.kernel bentTwoLineLaw bentTwoLineKernel) (1 / 4) := by
  classical
  let S : Set (AtomRefinedPi bentTwoLineLaw) :=
    {y | 0 ≤ AtomRefinedPi.toPi bentTwoLineLaw y 1}
  have hSo : IsOpen S := AtomRefinedPi.isOpen_halfSpace _ bentTwoLineLaw_coord_atom
  have hSc : IsClosed S := isClosed_le continuous_const
    ((continuous_apply 1).comp (AtomRefinedPi.continuous_toPi _))
  have hcont : Continuous (S.indicator (1 : AtomRefinedPi bentTwoLineLaw → ℝ)) := by
    change Continuous (S.piecewise (fun _ => (1 : ℝ)) (fun _ => 0))
    exact continuous_const.piecewise
      (by simp [isClopen_iff_frontier_eq_empty.1 ⟨hSc, hSo⟩]) continuous_const
  let φ : AtomRefinedPi bentTwoLineLaw →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨S.indicator 1, hcont⟩ 1 (fun x y => by
      rw [Real.dist_eq]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> norm_num [hx, hy])
  have hφ : ∀ s, ∫ y, φ y ∂AtomRefinedPi.kernel bentTwoLineLaw bentTwoLineKernel s =
      (bentTwoLineKernel s).real {y | 0 ≤ y 1} := by
    intro s
    exact integral_indicator_one hSc.measurableSet
  intro h
  have hc := (h φ).tendsto
  have he : ∀ᶠ s : ℝ in 𝓝[<] (1 / 4 : ℝ),
      ∫ y, φ y ∂AtomRefinedPi.kernel bentTwoLineLaw bentTwoLineKernel s = 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [hφ, bentTwoLineKernel_halfspace ⟨hs.1, by linarith [hs.2]⟩,
      ite_eq_right (not_le.2 hs.2)]
  have hzero : Tendsto (fun s => ∫ y, φ y ∂AtomRefinedPi.kernel
      bentTwoLineLaw bentTwoLineKernel s) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he)
  have hv := tendsto_nhds_unique hzero (hc.mono_left nhdsWithin_le_nhds)
  rw [hφ, bentTwoLineKernel_halfspace (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2))] at hv
  norm_num at hv

end EmpiricalProcess
