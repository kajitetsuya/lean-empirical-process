/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerGeometry

/-!
# Information lost by a constant statistic

Take counting measure on the two outcomes. The two densities have disjoint
supports, so neither probability law dominates the other. Their unhalved
squared Hellinger distance is 2. A statistic reporting the same outcome
on both inputs sends both laws to the same point mass.

This is strict contraction in the setting of Ghosal and van der Vaart
(2017), Lemma B.11, p. 524. The calculation also tests the density bridge
with the normalization on p. 441 of van der Vaart and Wellner (2023).
-/

namespace EmpiricalProcessExamples.Hellinger

open EmpiricalProcess MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

open EmpiricalProcess.MaximumLikelihood

/-- Two mutually singular point masses collapse under a constant statistic. -/
theorem hellingerSq_pointMass_contrast :
    let μ := Measure.dirac true + Measure.dirac false
    let p := fun x : Bool => if x then (1 : ℝ≥0) else 0
    let q := fun x : Bool => if x then (0 : ℝ≥0) else 1
    hellingerSq (law μ p) (law μ q) = 2 ∧
    hellingerSq ((law μ p).map (fun _ : Bool => true)) ((law μ q).map (fun _ : Bool => true)) = 0 := by
  intro μ p q
  have hp : IsProbDensity μ p := ⟨measurable_of_finite _, by simp [μ,p,lintegral_add_measure]⟩
  have hq : IsProbDensity μ q := ⟨measurable_of_finite _, by simp [μ,q,lintegral_add_measure]⟩
  have : IsProbabilityMeasure (law μ p) := isProbabilityMeasure_law hp
  have : IsProbabilityMeasure (law μ q) := isProbabilityMeasure_law hq
  constructor
  · rw [← hellingerFunSq_eq_hellingerSq_law hp.measurable hq.measurable
      (by rw [hp.lintegral_eq_one]; simp) (by rw [hq.lintegral_eq_one]; simp)]
    norm_num [hellingerFunSq, μ, p, q, lintegral_add_measure]
  · simp only [Measure.map_const, measure_univ, one_smul]
    rw [hellingerSq_reference (R := Measure.dirac true) Measure.AbsolutelyContinuous.rfl
      Measure.AbsolutelyContinuous.rfl]
    simp

end EmpiricalProcessExamples.Hellinger
