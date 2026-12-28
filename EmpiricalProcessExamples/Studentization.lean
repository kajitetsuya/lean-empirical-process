/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalMapping

/-!
# Studentization under conditional weak convergence

Let κ be the conditional joint law of a numerator and a scale estimate.
The ratio can be discontinuous at zero. Division in Lean gives zero on
that event, including for finite samples. The proof needs positivity only
under the limiting law. The image is real, so its support is separable.

This uses the conditional form of van der Vaart and Wellner (2023),
Theorem 1.3.6, p. 19, with the convergence criterion on p. 76.
-/

namespace EmpiricalProcessExamples.Studentization

open EmpiricalProcess MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Conditional convergence of the studentized statistic. -/
theorem condWeakConvOuterProb_ratio {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    {κ : ι → Ω → Measure (ℝ × ℝ)} [∀ i ω, IsProbabilityMeasure (κ i ω)]
    {L : Measure (ℝ × ℝ)} [IsProbabilityMeasure L] (h : CondWeakConvOuterProb μ κ l L)
    (hpos : ∀ᵐ x ∂L, 0 < x.2) :
    CondWeakConvOuterProb μ (fun i ω => (κ i ω).map fun x => x.1 / x.2) l
      (L.map fun x => x.1 / x.2) := by
  refine h.map_of_ae_continuousAt (g := fun x => x.1 / x.2) (by fun_prop) ?_
    (S := univ) (TopologicalSpace.isSeparable_univ_iff.2 inferInstance) (by simp)
  filter_upwards [hpos] with x hx
  exact continuousAt_fst.div continuousAt_snd hx.ne'

end EmpiricalProcessExamples.Studentization
