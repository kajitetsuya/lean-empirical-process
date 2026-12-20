/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessCounterexampleLaw

/-!
# The influence-function jump in the conditional Kendall model

The two atomic coordinate faces each have probability `1/8`. The limiting influence jump
is `7/11` on the vertical face and `-7/11` on the horizontal face, and has variance `49/484`.
-/

namespace EmpiricalProcess.KendallAtomCrossing

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The negative vertical coordinate face. -/
def verticalFace : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∧ x 1 < 0}

/-- The negative horizontal coordinate face. -/
def horizontalFace : Set (Fin 2 → ℝ) := {x | x 0 < 0 ∧ x 1 = 0}

private theorem measurableSet_verticalFace : MeasurableSet verticalFace :=
  (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_lt (measurable_pi_apply 1) measurable_const)

private theorem measurableSet_horizontalFace : MeasurableSet horizontalFace :=
  (measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)

private theorem faces_disjoint : Disjoint verticalFace horizontalFace := by
  refine disjoint_left.2 fun x hx hy => ?_
  change x 0 = 0 ∧ x 1 < 0 at hx
  change x 0 < 0 ∧ x 1 = 0 at hy
  linarith [hx.1, hy.1]

/-- The vertical coordinate face has mass `1/8`. -/
theorem law_verticalFace : law verticalFace = ENNReal.ofReal (1 / 8) := by
  have e0 : aLow ⁻¹' verticalFace ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [verticalFace, aLow, aCurve] ; grind
  have e1 : aHigh ⁻¹' verticalFace ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext r
    simp [verticalFace, aHigh, aCurve] ; grind
  have e2 : bLevel ⁻¹' verticalFace ∩ Icc (0 : ℝ) (1 / 2) = ∅ := by
    ext r
    simp [verticalFace, bLevel, bCurve]
  have e3 : cLevel ⁻¹' verticalFace ∩ Icc (0 : ℝ) (1 / 8) = Icc (0 : ℝ) (1 / 8) := by
    ext r
    simp [verticalFace, cLevel, cCurve] ; grind
  have e4 : dLevel ⁻¹' verticalFace ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [verticalFace, dLevel, dCurve]
  rw [law_apply measurableSet_verticalFace, e0, e1, e2, e3, e4]
  norm_num [Real.volume_Icc]

/-- The horizontal coordinate face has mass `1/8`; the left vertical branch meets it only
at one null parameter point. -/
theorem law_horizontalFace : law horizontalFace = ENNReal.ofReal (1 / 8) := by
  have e0 : aLow ⁻¹' horizontalFace ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [horizontalFace, aLow, aCurve] ; grind
  have e1 : aHigh ⁻¹' horizontalFace ∩ Icc (3 / 8 : ℝ) (23 / 48) = ∅ := by
    ext r
    simp [horizontalFace, aHigh, aCurve] ; grind
  have e2 : volume (bLevel ⁻¹' horizontalFace ∩ Icc (0 : ℝ) (1 / 2)) = 0 := by
    refine measure_mono_null (t := {(1 / 4 : ℝ)}) ?_ (measure_singleton _)
    intro r hr
    have h : 4 * r - 1 = 0 := hr.1.2
    simp only [mem_singleton_iff]
    linarith
  have e3 : cLevel ⁻¹' horizontalFace ∩ Icc (0 : ℝ) (1 / 8) = ∅ := by
    ext r
    simp [horizontalFace, cLevel, cCurve]
  have e4 : dLevel ⁻¹' horizontalFace ∩ Icc (1 / 4 : ℝ) (3 / 8) =
      Ico (1 / 4 : ℝ) (3 / 8) := by
    ext r
    simp [horizontalFace, dLevel, dCurve] ; grind
  rw [law_apply measurableSet_horizontalFace, e0, e1, e2, e3, e4]
  norm_num [Real.volume_Ico]

/-- The nonzero limiting jump of the centered influence differences. -/
noncomputable def influenceJump (x : Fin 2 → ℝ) : ℝ :=
  (7 / 11) * (verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x -
    horizontalFace.indicator 1 x)

private theorem measurable_influenceJump : Measurable influenceJump :=
  ((measurable_const.indicator measurableSet_verticalFace).sub
    (measurable_const.indicator measurableSet_horizontalFace)).const_mul _

private theorem abs_influenceJump_le (x : Fin 2 → ℝ) : |influenceJump x| ≤ 2 := by
  have hv := abs_indicator_one_le_one verticalFace x
  have hh := abs_indicator_one_le_one horizontalFace x
  rw [influenceJump, abs_mul]
  norm_num
  nlinarith [abs_sub (verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x)
    (horizontalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x)]

private theorem memLp_influenceJump : MemLp influenceJump 2 law :=
  MemLp.of_bound measurable_influenceJump.aestronglyMeasurable 2
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_influenceJump_le x)

/-- The limiting jump has zero mean. -/
theorem integral_influenceJump : ∫ x, influenceJump x ∂law = 0 := by
  change (∫ x, (7 / 11 : ℝ) * (verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x -
    horizontalFace.indicator 1 x) ∂law) = 0
  rw [integral_const_mul,
    integral_sub (f := verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ))
      (g := horizontalFace.indicator (1 : (Fin 2 → ℝ) → ℝ))
      ((integrable_const 1).indicator measurableSet_verticalFace)
      ((integrable_const 1).indicator measurableSet_horizontalFace),
    integral_indicator_one measurableSet_verticalFace,
    integral_indicator_one measurableSet_horizontalFace,
    measureReal_def, measureReal_def, law_verticalFace, law_horizontalFace, sub_self, mul_zero]

/-- Its second moment is strictly positive. -/
theorem integral_sq_influenceJump : ∫ x, influenceJump x ^ 2 ∂law = 49 / 484 := by
  have he : ∀ x, influenceJump x ^ 2 = (7 / 11 : ℝ) ^ 2 *
      (verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x + horizontalFace.indicator 1 x) := by
    intro x
    by_cases hv : x ∈ verticalFace <;> by_cases hh : x ∈ horizontalFace
    · exact False.elim (disjoint_left.1 faces_disjoint hv hh)
    · simp [influenceJump, hv, hh]
    · simp [influenceJump, hv, hh]
    · simp [influenceJump, hv, hh]
  simp_rw [he]
  rw [integral_const_mul,
    integral_add (f := verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ))
      (g := horizontalFace.indicator (1 : (Fin 2 → ℝ) → ℝ))
      ((integrable_const 1).indicator measurableSet_verticalFace)
      ((integrable_const 1).indicator measurableSet_horizontalFace),
    integral_indicator_one measurableSet_verticalFace,
    integral_indicator_one measurableSet_horizontalFace,
    measureReal_def, measureReal_def, law_verticalFace, law_horizontalFace]
  norm_num [ENNReal.toReal_ofReal]

/-- The limiting influence jump has strictly positive variance. -/
theorem variance_influenceJump : Var[influenceJump; law] = 49 / 484 := by
  rw [variance_eq_sub memLp_influenceJump]
  rw [show influenceJump ^ 2 = fun x => influenceJump x ^ 2 from by funext x; rw [Pi.pow_apply]]
  rw [integral_sq_influenceJump, integral_influenceJump]
  norm_num

private theorem law_coord_half : law {x | x 1 = 1 / 2} = 0 := by
  have hS : MeasurableSet {x : Fin 2 → ℝ | x 1 = 1 / 2} :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  have e0 : volume (aLow ⁻¹' {x | x 1 = 1 / 2} ∩
      Icc (1 / 4 : ℝ) (3 / 8)) = 0 := by
    refine measure_mono_null (t := {(1 / 2 : ℝ)}) ?_ (measure_singleton _)
    intro r hr
    have h : 4 * (r - 3 / 8) = 1 / 2 := hr.1
    simp only [mem_singleton_iff]; linarith
  have e1 : volume (aHigh ⁻¹' {x | x 1 = 1 / 2} ∩
      Icc (3 / 8 : ℝ) (23 / 48)) = 0 := by
    refine measure_mono_null (t := {(23 / 48 : ℝ)}) ?_ (measure_singleton _)
    intro r hr
    have h : (24 / 5) * (r - 3 / 8) = 1 / 2 := hr.1
    simp only [mem_singleton_iff]; linarith
  have e2 : volume (bLevel ⁻¹' {x | x 1 = 1 / 2} ∩ Icc (0 : ℝ) (1 / 2)) = 0 := by
    refine measure_mono_null (t := {(3 / 8 : ℝ)}) ?_ (measure_singleton _)
    intro r hr
    have h : 4 * r - 1 = 1 / 2 := hr.1
    simp only [mem_singleton_iff]; linarith
  have e3 : volume (cLevel ⁻¹' {x | x 1 = 1 / 2} ∩ Icc (0 : ℝ) (1 / 8)) = 0 := by
    refine measure_mono_null (t := {(7 / 16 : ℝ)}) ?_ (measure_singleton _)
    intro r hr
    have h : 8 * r - 3 = 1 / 2 := hr.1
    simp only [mem_singleton_iff]; linarith
  have e4 : dLevel ⁻¹' {x | x 1 = 1 / 2} ∩ Icc (1 / 4 : ℝ) (3 / 8) = ∅ := by
    ext r
    simp [dLevel, dCurve]
  rw [law_apply hS, e0, e1, e2, e3, e4]
  simp

private noncomputable def step (j : ℕ) : ℝ := 1 / (32 * ((j : ℝ) + 1))

private theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

private theorem step_le (j : ℕ) : step j ≤ 1 / 32 := by
  unfold step
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private theorem tendsto_step : Tendsto step atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun j : ℕ => 32 * ((j : ℝ) + 1)) atTop atTop :=
    hj.const_mul_atTop (by norm_num : (0 : ℝ) < 32)
  have he : step = fun j : ℕ => (32 * ((j : ℝ) + 1))⁻¹ := by
    funext j
    rw [step, one_div]
  rw [he]
  exact tendsto_inv_atTop_zero.comp h

/-- Off-critical parameters approaching the critical level from above. -/
noncomputable def plusParam (j : ℕ) : Icc (5 / 16 : ℝ) (7 / 16) :=
  ⟨3 / 8 + step j, by constructor <;> linarith [step_pos j, step_le j]⟩

/-- Off-critical parameters approaching the critical level from below. -/
noncomputable def minusParam (j : ℕ) : Icc (5 / 16 : ℝ) (7 / 16) :=
  ⟨3 / 8 - step j, by constructor <;> linarith [step_pos j, step_le j]⟩

/-- Every upper parameter is strictly off critical and in the density neighborhood. -/
theorem plusParam_mem (j : ℕ) :
    (plusParam j : ℝ) ∈ Ioo (3 / 8 : ℝ) (23 / 48) := by
  change 3 / 8 + step j ∈ Ioo (3 / 8 : ℝ) (23 / 48)
  constructor <;> linarith [step_pos j, step_le j]

/-- Every lower parameter is strictly off critical and in the density neighborhood. -/
theorem minusParam_mem (j : ℕ) :
    (minusParam j : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 8) := by
  change 3 / 8 - step j ∈ Ioo (1 / 4 : ℝ) (3 / 8)
  constructor <;> linarith [step_pos j, step_le j]

/-- The upper parameters tend to the interior critical parameter. -/
theorem tendsto_plusParam : Tendsto plusParam atTop
    (𝓝 (⟨3 / 8, by norm_num⟩ : Icc (5 / 16 : ℝ) (7 / 16))) := by
  rw [tendsto_subtype_rng]
  simpa only [plusParam, add_zero] using tendsto_const_nhds.add tendsto_step

/-- The lower parameters tend to the same interior parameter. -/
theorem tendsto_minusParam : Tendsto minusParam atTop
    (𝓝 (⟨3 / 8, by norm_num⟩ : Icc (5 / 16 : ℝ) (7 / 16))) := by
  rw [tendsto_subtype_rng]
  simpa only [minusParam, sub_zero] using tendsto_const_nhds.sub tendsto_step

/-- The pairwise conditional influence difference whose variance stays positive. -/
noncomputable def influenceDifference (j : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  kendallInfluence law density kernel (plusParam j) x -
    kendallInfluence law density kernel (minusParam j) x

private theorem measurable_influenceDifference (j : ℕ) : Measurable (influenceDifference j) :=
  (measurable_kendallInfluence _ _ _ _).sub (measurable_kendallInfluence _ _ _ _)

private theorem memLp_influenceDifference (j : ℕ) : MemLp (influenceDifference j) 2 law :=
  (memLp_kendallInfluence _ _ _ _).sub (memLp_kendallInfluence _ _ _ _)

private theorem tendsto_indicator_scalar {q : ℕ → ℝ} {t x : ℝ}
    (hq : Tendsto q atTop (𝓝 t)) (hx : x ≠ t) :
    Tendsto (fun j => if x ≤ q j then (1 : ℝ) else 0) atTop
      (𝓝 (if x ≤ t then 1 else 0)) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have he : ∀ᶠ j in atTop, (if x ≤ q j then (1 : ℝ) else 0) = 1 := by
      filter_upwards [hq.eventually (lt_mem_nhds hlt)] with j hj
      exact ite_eq_left hj.le
    simpa only [ite_eq_left hlt.le] using
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))
  · have he : ∀ᶠ j in atTop, (if x ≤ q j then (1 : ℝ) else 0) = 0 := by
      filter_upwards [hq.eventually (gt_mem_nhds hgt)] with j hj
      exact ite_eq_right (not_le.2 hj)
    simpa only [ite_eq_right (not_le.2 hgt)] using
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))

private theorem tendsto_indicator_pos (c : ℝ) (hc : 0 < c) (x : ℝ) :
    Tendsto (fun j => if x ≤ c * step j then (1 : ℝ) else 0) atTop
      (𝓝 (if x ≤ 0 then 1 else 0)) := by
  have hq : Tendsto (fun j => c * step j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_step
  by_cases hx : x ≤ 0
  · have he : ∀ j, (if x ≤ c * step j then (1 : ℝ) else 0) = 1 := by
      intro j
      exact ite_eq_left (hx.trans (mul_nonneg hc.le (step_pos j).le))
    simpa only [he, ite_eq_left hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · exact tendsto_indicator_scalar hq (ne_of_gt (not_le.1 hx))

private theorem tendsto_indicator_neg (c : ℝ) (hc : 0 < c) (x : ℝ) :
    Tendsto (fun j => if x ≤ -(c * step j) then (1 : ℝ) else 0) atTop
      (𝓝 (if x < 0 then 1 else 0)) := by
  have hq : Tendsto (fun j => -(c * step j)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using (tendsto_const_nhds.mul tendsto_step).neg
  by_cases hx : x < 0
  · have he : ∀ᶠ j in atTop, (if x ≤ -(c * step j) then (1 : ℝ) else 0) = 1 := by
      filter_upwards [hq.eventually (lt_mem_nhds hx)] with j hj
      exact ite_eq_left hj.le
    simpa only [ite_eq_left hx] using
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))
  · have he : ∀ j, (if x ≤ -(c * step j) then (1 : ℝ) else 0) = 0 := by
      intro j
      have hp := mul_pos hc (step_pos j)
      exact ite_eq_right (not_le.2 (by linarith [not_lt.1 hx]))
    simpa only [he, ite_eq_right hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem indicator_Iic_fin_two (q x : Fin 2 → ℝ) :
    (Iic q).indicator (1 : (Fin 2 → ℝ) → ℝ) x =
      (if x 0 ≤ q 0 then 1 else 0) * (if x 1 ≤ q 1 then 1 else 0) := by
  have h : x ≤ q ↔ x 0 ≤ q 0 ∧ x 1 ≤ q 1 := by simp [Pi.le_def, Fin.forall_fin_two]
  by_cases h0 : x 0 ≤ q 0 <;> by_cases h1 : x 1 ≤ q 1 <;> simp [indicator, h, h0, h1]

private noncomputable def lowerCorner (x : Fin 2 → ℝ) : ℝ :=
  {x : Fin 2 → ℝ | x 0 ≤ 0 ∧ x 1 < 0}.indicator 1 x

private noncomputable def upperCorner (x : Fin 2 → ℝ) : ℝ :=
  {x : Fin 2 → ℝ | x 0 < 0 ∧ x 1 ≤ 0}.indicator 1 x

private noncomputable def bCorner (x : Fin 2 → ℝ) : ℝ :=
  {x : Fin 2 → ℝ | x 0 ≤ -4 ∧ x 1 ≤ 1 / 2}.indicator 1 x

private theorem tendsto_indicator_aLow (x : Fin 2 → ℝ) :
    Tendsto (fun j => (Iic (aLow (minusParam j))).indicator
      (1 : (Fin 2 → ℝ) → ℝ) x) atTop (𝓝 (lowerCorner x)) := by
  have he : ∀ j, (Iic (aLow (minusParam j))).indicator (1 : (Fin 2 → ℝ) → ℝ) x =
      (if x 0 ≤ 4 * step j then 1 else 0) *
        (if x 1 ≤ -(4 * step j) then 1 else 0) := by
    intro j
    rw [indicator_Iic_fin_two]
    have h0 : aLow (minusParam j) 0 = 4 * step j := by
      change -(4 * ((3 / 8 - step j) - 3 / 8)) = _; ring
    have h1 : aLow (minusParam j) 1 = -(4 * step j) := by
      change 4 * ((3 / 8 - step j) - 3 / 8) = _; ring
    rw [h0, h1]
  have ht : lowerCorner x = (if x 0 ≤ 0 then 1 else 0) *
      (if x 1 < 0 then 1 else 0) := by
    by_cases h0 : x 0 ≤ 0 <;> by_cases h1 : x 1 < 0 <;> simp [lowerCorner, h0, h1]
  simp_rw [he]
  rw [ht]
  exact (tendsto_indicator_pos 4 (by norm_num) (x 0)).mul
    (tendsto_indicator_neg 4 (by norm_num) (x 1))

private theorem tendsto_indicator_aHigh (x : Fin 2 → ℝ) :
    Tendsto (fun j => (Iic (aHigh (plusParam j))).indicator
      (1 : (Fin 2 → ℝ) → ℝ) x) atTop (𝓝 (upperCorner x)) := by
  have he : ∀ j, (Iic (aHigh (plusParam j))).indicator (1 : (Fin 2 → ℝ) → ℝ) x =
      (if x 0 ≤ -((24 / 5) * step j) then 1 else 0) *
        (if x 1 ≤ (24 / 5) * step j then 1 else 0) := by
    intro j
    rw [indicator_Iic_fin_two]
    have h0 : aHigh (plusParam j) 0 = -((24 / 5) * step j) := by
      change -((24 / 5) * ((3 / 8 + step j) - 3 / 8)) = _; ring
    have h1 : aHigh (plusParam j) 1 = (24 / 5) * step j := by
      change (24 / 5) * ((3 / 8 + step j) - 3 / 8) = _; ring
    rw [h0, h1]
  have ht : upperCorner x = (if x 0 < 0 then 1 else 0) *
      (if x 1 ≤ 0 then 1 else 0) := by
    by_cases h0 : x 0 < 0 <;> by_cases h1 : x 1 ≤ 0 <;> simp [upperCorner, h0, h1]
  simp_rw [he]
  rw [ht]
  exact (tendsto_indicator_neg (24 / 5) (by norm_num) (x 0)).mul
    (tendsto_indicator_pos (24 / 5) (by norm_num) (x 1))

private theorem tendsto_indicator_dLevel (x : Fin 2 → ℝ) :
    Tendsto (fun j => (Iic (dLevel (minusParam j))).indicator
      (1 : (Fin 2 → ℝ) → ℝ) x) atTop (𝓝 (upperCorner x)) := by
  have he : ∀ j, (Iic (dLevel (minusParam j))).indicator (1 : (Fin 2 → ℝ) → ℝ) x =
      (if x 0 ≤ -(24 * step j) then 1 else 0) * (if x 1 ≤ 0 then 1 else 0) := by
    intro j
    rw [indicator_Iic_fin_two]
    have h0 : dLevel (minusParam j) 0 = -(24 * step j) := by
      change 24 * (3 / 8 - step j) - 9 = _; ring
    change (if x 0 ≤ dLevel (minusParam j) 0 then (1 : ℝ) else 0) *
      (if x 1 ≤ 0 then 1 else 0) = _
    rw [h0]
  have ht : upperCorner x = (if x 0 < 0 then 1 else 0) *
      (if x 1 ≤ 0 then 1 else 0) := by
    by_cases h0 : x 0 < 0 <;> by_cases h1 : x 1 ≤ 0 <;> simp [upperCorner, h0, h1]
  simp_rw [he]
  rw [ht]
  exact (tendsto_indicator_neg 24 (by norm_num) (x 0)).mul tendsto_const_nhds

private theorem tendsto_indicator_bLevel {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 (3 / 8)))
    (x : Fin 2 → ℝ) (hx : x 1 ≠ 1 / 2) :
    Tendsto (fun j => (Iic (bLevel (q j))).indicator
      (1 : (Fin 2 → ℝ) → ℝ) x) atTop (𝓝 (bCorner x)) := by
  have hq' : Tendsto (fun j => 4 * q j - 1) atTop (𝓝 (1 / 2)) := by
    have h' : Tendsto (fun j => 4 * q j - 1) atTop (𝓝 (4 * (3 / 8) - 1)) :=
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4)).mul hq).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simpa only [show (4 : ℝ) * (3 / 8) - 1 = 1 / 2 by norm_num] using
      h'
  have he : ∀ j, (Iic (bLevel (q j))).indicator (1 : (Fin 2 → ℝ) → ℝ) x =
      (if x 0 ≤ -4 then 1 else 0) * (if x 1 ≤ 4 * q j - 1 then 1 else 0) := by
    intro j
    rw [indicator_Iic_fin_two]
    rfl
  have ht : bCorner x = (if x 0 ≤ -4 then 1 else 0) *
      (if x 1 ≤ 1 / 2 then 1 else 0) := by
    simp only [bCorner, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num <;> tauto
  simp_rw [he]
  rw [ht]
  exact tendsto_const_nhds.mul (tendsto_indicator_scalar hq' hx)

private theorem indicator_Ici_eq_Iic (x y : Fin 2 → ℝ) :
    (Ici x).indicator (1 : (Fin 2 → ℝ) → ℝ) y = (Iic y).indicator 1 x := by
  by_cases h : x ≤ y <;> simp [h]

private theorem finite_smul_dirac_apply (c : ℝ) (y : Fin 2 → ℝ) (S : Set (Fin 2 → ℝ)) :
    (ENNReal.ofReal c • Measure.dirac y) S ≠ ∞ := by
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private theorem kernel_real_Ici_lower {r : ℝ} (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 8))
    (x : Fin 2 → ℝ) :
    (kernel r).real (Ici x) = (7 / 29 : ℝ) * (Iic (aLow r)).indicator 1 x +
      (11 / 29 : ℝ) * (Iic (bLevel r)).indicator 1 x +
      (11 / 29 : ℝ) * (Iic (dLevel r)).indicator 1 x := by
  have h12 : (ENNReal.ofReal (7 / 29) • Measure.dirac (aLow r) +
      ENNReal.ofReal (11 / 29) • Measure.dirac (bLevel r)) (Ici x) ≠ ∞ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.mpr ⟨finite_smul_dirac_apply _ _ _, finite_smul_dirac_apply _ _ _⟩
  rw [kernel_apply_lower hr, measureReal_add_apply h12 (finite_smul_dirac_apply _ _ _),
    measureReal_add_apply (finite_smul_dirac_apply _ _ _) (finite_smul_dirac_apply _ _ _)]
  simp only [measureReal_ennreal_smul_apply, Measure.dirac_real_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 29),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 29), indicator_Ici_eq_Iic]

private theorem kernel_real_Ici_upper {r : ℝ} (hr : r ∈ Ioo (3 / 8 : ℝ) (23 / 48))
    (x : Fin 2 → ℝ) :
    (kernel r).real (Ici x) = (18 / 29 : ℝ) * (Iic (aHigh r)).indicator 1 x +
      (11 / 29 : ℝ) * (Iic (bLevel r)).indicator 1 x := by
  rw [kernel_apply_upper hr,
    measureReal_add_apply (finite_smul_dirac_apply _ _ _) (finite_smul_dirac_apply _ _ _)]
  simp only [measureReal_ennreal_smul_apply, Measure.dirac_real_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 18 / 29),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 29), indicator_Ici_eq_Iic]

private theorem influenceDifference_eq (j : ℕ) (x : Fin 2 → ℝ) :
    influenceDifference j x =
      (Iic (plusParam j : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)) -
      (Iic (minusParam j : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)) +
      (7 / 11 : ℝ) * (Iic (aLow (minusParam j))).indicator 1 x +
      (Iic (bLevel (minusParam j))).indicator 1 x +
      (Iic (dLevel (minusParam j))).indicator 1 x -
      (18 / 11 : ℝ) * (Iic (aHigh (plusParam j))).indicator 1 x -
      (Iic (bLevel (plusParam j))).indicator 1 x := by
  dsimp only [influenceDifference, kendallInfluence]
  rw [density_eq_mid ⟨by linarith [(plusParam_mem j).1], (plusParam_mem j).2⟩,
    density_eq_mid ⟨(minusParam_mem j).1, by linarith [(minusParam_mem j).2]⟩,
    kernel_real_Ici_lower (minusParam_mem j), kernel_real_Ici_upper (plusParam_mem j)]
  ring

private theorem corners_sub_eq (x : Fin 2 → ℝ) :
    lowerCorner x - upperCorner x = verticalFace.indicator (1 : (Fin 2 → ℝ) → ℝ) x -
      horizontalFace.indicator 1 x := by
  simp only [lowerCorner, upperCorner, verticalFace, horizontalFace, indicator_apply,
    mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> norm_num <;> grind

/-- The conditional influence differences converge almost everywhere to the nonzero face
jump. The critical score fiber and the common B-threshold both have zero population mass. -/
theorem ae_tendsto_influenceDifference :
    ∀ᵐ x ∂law, Tendsto (fun j => influenceDifference j x) atTop (𝓝 (influenceJump x)) := by
  have hscore : ∀ᵐ x ∂law, law.real (Iic x) ≠ 3 / 8 := by
    simpa only [ae_iff, not_ne_iff] using law_cdf_atom (3 / 8)
  have hhalf : ∀ᵐ x ∂law, x 1 ≠ 1 / 2 := by
    simpa only [ae_iff, not_ne_iff] using law_coord_half
  have hpR : Tendsto (fun j => (plusParam j : ℝ)) atTop (𝓝 (3 / 8)) :=
    tendsto_subtype_rng.1 tendsto_plusParam
  have hmR : Tendsto (fun j => (minusParam j : ℝ)) atTop (𝓝 (3 / 8)) :=
    tendsto_subtype_rng.1 tendsto_minusParam
  filter_upwards [hscore, hhalf] with x hx hx'
  have hlp : Tendsto (fun j => (Iic (plusParam j : ℝ)).indicator
      (1 : ℝ → ℝ) (law.real (Iic x))) atTop
      (𝓝 ((Iic (3 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)))) := by
    simpa only [indicator_apply, mem_Iic, Pi.one_apply] using tendsto_indicator_scalar hpR hx
  have hlm : Tendsto (fun j => (Iic (minusParam j : ℝ)).indicator
      (1 : ℝ → ℝ) (law.real (Iic x))) atTop
      (𝓝 ((Iic (3 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)))) := by
    simpa only [indicator_apply, mem_Iic, Pi.one_apply] using tendsto_indicator_scalar hmR hx
  have h1 := (hlp.sub hlm).add ((tendsto_indicator_aLow x).const_mul (7 / 11))
  have h2 := h1.add (tendsto_indicator_bLevel hmR x hx')
  have h3 := h2.add (tendsto_indicator_dLevel x)
  have h4 := h3.sub ((tendsto_indicator_aHigh x).const_mul (18 / 11))
  have h := h4.sub (tendsto_indicator_bLevel hpR x hx')
  have he : (Iic (3 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)) -
      (Iic (3 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (law.real (Iic x)) +
      (7 / 11 : ℝ) * lowerCorner x + bCorner x + upperCorner x -
      (18 / 11 : ℝ) * upperCorner x - bCorner x = influenceJump x := by
    rw [influenceJump, ← corners_sub_eq]
    ring
  simpa only [influenceDifference_eq, he] using h

private theorem abs_influenceDifference_le (j : ℕ) (x : Fin 2 → ℝ) :
    |influenceDifference j x| ≤ 8 := by
  have hp := abs_kendallInfluence_le law density kernel (plusParam j) x
  have hm := abs_kendallInfluence_le law density kernel (minusParam j) x
  rw [density_eq_mid ⟨by linarith [(plusParam_mem j).1], (plusParam_mem j).2⟩] at hp
  rw [density_eq_mid ⟨(minusParam_mem j).1, by linarith [(minusParam_mem j).2]⟩] at hm
  norm_num at hp hm
  exact (abs_sub _ _).trans (by linarith)

/-- The influence differences converge in squared `L₂(law)` to the explicit face jump. -/
theorem tendsto_integral_sq_influenceDifference_sub :
    Tendsto (fun j => ∫ x, (influenceDifference j x - influenceJump x) ^ 2 ∂law)
      atTop (𝓝 0) := by
  have hpt : ∀ᵐ x ∂law, Tendsto
      (fun j => (influenceDifference j x - influenceJump x) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_tendsto_influenceDifference] with x hx
    have hc : Tendsto (fun _ : ℕ => influenceJump x) atTop (𝓝 (influenceJump x)) :=
      tendsto_const_nhds
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hx.sub hc).pow 2
  have h := tendsto_integral_of_dominated_convergence (μ := law)
    (F := fun j x => (influenceDifference j x - influenceJump x) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => (100 : ℝ))
    (fun j => (((measurable_influenceDifference j).sub measurable_influenceJump).pow_const
      2).aestronglyMeasurable) (integrable_const 100)
    (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hg := abs_influenceDifference_le j x
      have hj := abs_influenceJump_le x
      have hb : |influenceDifference j x - influenceJump x| ≤ 10 :=
        (abs_sub _ _).trans (by linarith)
      have hm := mul_le_mul hb hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)
      nlinarith [sq_abs (influenceDifference j x - influenceJump x)]) hpt
  simpa only [integral_zero] using h

/-- The limiting variances of the off-critical Gaussian increments remain bounded away
from zero; in fact they tend to the exact value `49/484`. -/
theorem tendsto_variance_influenceDifference :
    Tendsto (fun j => Var[influenceDifference j; law]) atTop (𝓝 (49 / 484)) := by
  have h1 : Tendsto (fun j => ∫ x, influenceDifference j x ∂law) atTop (𝓝 0) := by
    simpa only [integral_influenceJump] using
      (tendsto_integral_of_dominated_convergence (μ := law) (fun _ => (8 : ℝ))
        (fun j => (measurable_influenceDifference j).aestronglyMeasurable)
        (integrable_const 8)
        (fun j => Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using abs_influenceDifference_le j x)
        ae_tendsto_influenceDifference)
  have h2 : Tendsto (fun j => ∫ x, influenceDifference j x ^ 2 ∂law) atTop
      (𝓝 (49 / 484)) := by
    have hpt : ∀ᵐ x ∂law, Tendsto (fun j => influenceDifference j x ^ 2) atTop
        (𝓝 (influenceJump x ^ 2)) := ae_tendsto_influenceDifference.mono fun x hx => hx.pow 2
    simpa only [integral_sq_influenceJump] using
      (tendsto_integral_of_dominated_convergence (μ := law) (fun _ => (64 : ℝ))
        (fun j => ((measurable_influenceDifference j).pow_const 2).aestronglyMeasurable)
        (integrable_const 64)
        (fun j => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hmul := mul_le_mul (abs_influenceDifference_le j x)
            (abs_influenceDifference_le j x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
          nlinarith [sq_abs (influenceDifference j x)]) hpt)
  have hv := h2.sub (h1.pow 2)
  simpa only [variance_eq_sub (memLp_influenceDifference _), Pi.pow_apply, zero_pow
    (by norm_num : (2 : ℕ) ≠ 0), sub_zero] using hv

end EmpiricalProcess.KendallAtomCrossing
