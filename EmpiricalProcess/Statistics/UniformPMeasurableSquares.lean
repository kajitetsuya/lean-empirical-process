/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableULLN
import EmpiricalProcess.Donsker.Uniform

/-!
# Uniform squared-class outer means for P-measurable classes

The quantitative truncation step for Theorem 2.8.3 of van der Vaart and Wellner
(2023), p. 262, is uniform over an arbitrary family of probability laws.
The ACTUAL squared class is P-measurable for each law. Centered deviations
retain outer expectations, and no countable approximating subclass or
essential supremum is substituted. Entropy uses the library outside-sup
packing convention, separately from the printed inside-sup covering integral.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set RandomEmpirical
open scoped ENNReal NNReal

variable {X I : Type*} [MeasurableSpace X] {P : I → Measure X}
  [∀ i, IsProbabilityMeasure (P i)]

/-- Uniform-in-law truncation bound in the proof of Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262), obtained by integrating the
genuine P-measurable single-square bound before taking the supremum of laws.
The squared class is the actual image, and its centered supremum remains
an outer mean. No measurability across the family of laws is required. -/
theorem iSup_outerLIntegral_empiricalSup_sqImage_le
    {A : Set (X → ℝ)} (hm : ∀ f ∈ A, Measurable f)
    (hSq : ∀ i, IsPMeasurableClass (P i) ((fun f x => f x ^ 2) '' A))
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF2 : ∀ i, MemLp F 2 (P i)) (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x)
    {B H : ℝ≥0∞} (hB : uniformEntropyIntegral (insert 0 A) F 1 ≤ B)
    (hH : ∀ i, ∫⁻ x, ENNReal.ofReal ((F x + 1) ^ 2) ∂P i ≤ H)
    {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    (⨆ i, outerLIntegral (Measure.pi fun _ : Fin n => P i)
      (empiricalSup (P i) ((fun f x => f x ^ 2) '' A) n)) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) * B) * (1 + H))) +
        8 * ⨆ i, ∫⁻ x, {x | M < F x}.indicator
          (fun x => ENNReal.ofReal (F x ^ 2)) x ∂P i := by
  refine iSup_le fun i => ?_
  have h := outerLIntegral_empiricalSup_sqImage_le_uniformEntropy (P i) hm (hSq i)
    hFm hF0 (hF2 i) hAF hM hn
  rw [lintegral_sqTail_eq_four_mul] at h
  calc _ ≤ _ := h
    _ = 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) *
          uniformEntropyIntegral (insert 0 A) F 1) +
          rademacherConst * (2 * ENNReal.ofReal (16 * M) *
            uniformEntropyIntegral (insert 0 A) F 1) *
            ∫⁻ x, ENNReal.ofReal ((F x + 1) ^ 2) ∂P i)) +
        8 * ∫⁻ x, {x | M < F x}.indicator (fun x => ENNReal.ofReal (F x ^ 2)) x ∂P i := by
      ring
    _ ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) * B) +
          rademacherConst * (2 * ENNReal.ofReal (16 * M) * B) * H)) +
        8 * ⨆ i, ∫⁻ x, {x | M < F x}.indicator
          (fun x => ENNReal.ofReal (F x ^ 2)) x ∂P i := by
      gcongr
      · exact hH i
      · exact le_iSup (fun i => ∫⁻ x, {x | M < F x}.indicator
          (fun x => ENNReal.ofReal (F x ^ 2)) x ∂P i) i
    _ = _ := by ring

end EmpiricalProcess
