/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Maximal

/-!
# Weighted sums of empirical processes with a shared parameter

Combine van der Vaart and Wellner (2023), Lemma 1.2.2(i), p. 7, and
Theorem 2.14.18′, p. 339. Each group has its own observation space,
number of draws and distribution. Dependence across groups is unrestricted.
-/

namespace EmpiricalProcess
open MeasureTheory Set
open scoped ENNReal NNReal

private theorem outer_sum_le {J Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : J → Ω → ℝ≥0∞) (s : Finset J) :
    outerLIntegral μ (fun ω => ∑ j ∈ s, f j ω) ≤ ∑ j ∈ s, outerLIntegral μ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (outerLIntegral_le_lintegral measurable_const fun _ => le_rfl).trans (by simp)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (outerLIntegral_add_le _ _).trans (add_le_add le_rfl ih)

/-- Multiple-group version of VW (2023), Theorem 2.14.18′, p. 339. The sum
of the single-group bounds applies even to overlapping samples. Each process
has its own inverse square-root normalization before multiplication by w. -/
theorem outerLIntegral_weighted_empProc_le {J T Ω : Type*} [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : J → Type*} [∀ j, MeasurableSpace (D j)] (P : ∀ j, Measure (D j))
    [∀ j, IsProbabilityMeasure (P j)] {m : J → ℕ} (hm : ∀ j, 0 < m j)
    (Y : ∀ j, Ω → Fin (m j) → D j)
    (hy : ∀ j, MeasurePreserving (Y j) μ (Measure.pi fun _ => P j))
    (f : ∀ j, T → D j → ℝ) (A : Set T) (w δ : J → ℝ) (hd : ∀ j, 0 < δ j)
    (hf : ∀ j, ∀ t ∈ A, Measurable (f j t) ∧ bernsteinFun (P j) (f j t) ≤ ENNReal.ofReal (δ j)) :
    outerLIntegral μ (fun ω => ⨆ t ∈ A,
      ENNReal.ofReal |∑ j, w j * empProc (P j) (f j t) (Y j ω)|) ≤
      ∑ j, ENNReal.ofReal |w j| * (((80 : ℝ≥0) : ℝ≥0∞) *
        bBracketingIntegral (P j) (δ j) (f j '' A) *
        (1 + bBracketingIntegral (P j) (δ j) (f j '' A) /
          ENNReal.ofReal ((δ j) ^ 2 * Real.sqrt (m j)))) := by
  let U (j : J) := empProcSup (P j) (f j '' A) ∘ Y j
  refine le_trans (outerLIntegral_mono ?_) ((outer_sum_le μ
    (fun j ω => ENNReal.ofReal |w j| * U j ω) Finset.univ).trans ?_)
  · intro ω
    refine iSup₂_le fun t ht => (ENNReal.ofReal_le_ofReal
      (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine mul_le_mul_right ?_ _
    exact le_iSup₂_of_le (f j t) (show f j t ∈ f j '' A from ⟨t,ht,rfl⟩) le_rfl
  · refine Finset.sum_le_sum fun j _ => (outerLIntegral_const_mul_le _ (U j)).trans
      (mul_le_mul_right ((outerLIntegral_comp_le (hy j).measurable _).trans ?_) _)
    rw [(hy j).map_eq]
    refine outerLIntegral_empProcSup_le_bracketing_of_le (P j) _ (hm j) (hd j) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hf j t ht

end EmpiricalProcess
