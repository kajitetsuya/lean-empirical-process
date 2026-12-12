/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.BoundedDifferenceOuter
import EmpiricalProcess.Statistics.ModelSelection

/-!
# The hypothesis `BoundedDifferenceSupBound` is a theorem

van der Vaart and Wellner (2023), **Theorem 2.15.1** (printed p. 365), one-sided, for arbitrary
classes: the hypothesis `ModelSelection.BoundedDifferenceSupBound P n` of the model-selection
results of §3.5 (stated for every class of measurable functions, with outer probability and
outer expectation) holds for every probability measure `P` and every `n`.

## Main result

* `BoundedDifferenceOuter.boundedDifferenceSupBound`: for every class `F` of measurable functions
  with `f x − f x' ≤ c` (`c ≥ 0`) and every `t ≥ 0`,
  `P*ⁿ(sup_F 𝔾ₙ f > E* sup_F 𝔾ₙ f + ct) ≤ e^{−2t²}`.

The case `c > 0`, `n ≥ 1` is `measure_outerExp_add_le_iSup_empProc_le`; when `c = 0` or `n = 0`
the supremum is constant and the event is empty.
-/

namespace EmpiricalProcess.BoundedDifferenceOuter

open MeasureTheory ProbabilityTheory Real Set Filter
open EmpiricalProcess.BoundedDifference

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Theorem 2.15.1** (p. 365), one-sided, for arbitrary classes: the hypothesis
`ModelSelection.BoundedDifferenceSupBound P n` holds for every `P` and every `n`. -/
theorem boundedDifferenceSupBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    ModelSelection.BoundedDifferenceSupBound P n := by
  intro F c t hFm hc hr ht
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hZdef
  have hprops := hasBoundedDifferences_and_abs_le_iSup_empProc (P := P) (n := n) hFm hc hr
  by_cases hpos : 0 < c ∧ 0 < n
  · have h := measure_outerExp_add_le_iSup_empProc_le (P := P) hFm hpos.1 hr hpos.2
      (mul_nonneg hc ht)
    have hsub : {y | outerExp μ Z + c * t < Z y} ⊆ {y | outerExp μ Z + c * t ≤ Z y} :=
      fun y (hy : outerExp μ Z + c * t < Z y) => (le_of_lt hy : outerExp μ Z + c * t ≤ Z y)
    change μ {y | outerExp μ Z + c * t < Z y} ≤ _
    refine (measure_mono hsub).trans (h.trans (le_of_eq ?_))
    congr 2
    have := hpos.1.ne'
    field_simp
  · have hconst : ∀ x y, Z x = Z y := by
      intro x y
      rcases not_and_or.1 hpos with hc0 | hn0
      · have hc0 : c = 0 := le_antisymm (not_lt.1 hc0) hc
        have h := hprops.1.abs_sub_le_sum x y
        subst hc0
        simp only [zero_div, Finset.sum_const_zero] at h
        exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
      · have : n = 0 := by omega
        subst this
        exact congrArg Z (Subsingleton.elim x y)
    have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure P
    set y₀ : Fin n → 𝒳 := fun _ => Classical.arbitrary 𝒳
    have hZ : Z = fun _ => Z y₀ := funext fun y => hconst y y₀
    have hE : outerExp μ Z = Z y₀ := by rw [hZ]; exact outerExp_const _
    have hempty : {y | outerExp μ Z + c * t < Z y} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hE, hconst y y₀]
      nlinarith [mul_nonneg hc ht]
    change μ {y | outerExp μ Z + c * t < Z y} ≤ _
    rw [hempty, measure_empty]
    exact bot_le

end EmpiricalProcess.BoundedDifferenceOuter
