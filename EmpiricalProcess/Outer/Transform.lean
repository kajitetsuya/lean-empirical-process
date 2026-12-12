/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Product

/-!
# Outer integrals under measure-preserving maps

Tools for §2.3 (van der Vaart and Wellner 2023): outer integrals are invariant under
measure-preserving measurable equivalences and involutions (used on p. 173 in the form "the outer
expectation … remains unchanged under permutations of its 2n arguments"), and they are
subadditive.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Outer integrals are invariant under a measure-preserving measurable equivalence. -/
theorem outerLIntegral_comp_measurableEquiv (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (T : β → ℝ≥0∞) : outerLIntegral μ (T ∘ e) = outerLIntegral ν T := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
    calc outerLIntegral μ (T ∘ e) ≤ ∫⁻ a, U (e a) ∂μ :=
          outerLIntegral_le_lintegral (hU.comp e.measurable) fun a => hTU (e a)
      _ = ∫⁻ b, U b ∂ν := he.lintegral_comp hU
  · refine le_iInf fun V => le_iInf fun hV => le_iInf fun hTV => ?_
    calc outerLIntegral ν T ≤ ∫⁻ b, V (e.symm b) ∂ν :=
          outerLIntegral_le_lintegral (hV.comp e.symm.measurable) fun b => by
            have := hTV (e.symm b)
            simpa using this
      _ = ∫⁻ a, V a ∂μ := he.symm.lintegral_comp hV

/-- Outer integrals are invariant under a measure-preserving measurable involution. -/
theorem outerLIntegral_comp_involutive {f : α → α} (hf : MeasurePreserving f μ μ)
    (hinv : Function.Involutive f) (T : α → ℝ≥0∞) :
    outerLIntegral μ (T ∘ f) = outerLIntegral μ T := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
    calc outerLIntegral μ (T ∘ f) ≤ ∫⁻ a, U (f a) ∂μ :=
          outerLIntegral_le_lintegral (hU.comp hf.measurable) fun a => hTU (f a)
      _ = ∫⁻ a, U a ∂μ := hf.lintegral_comp hU
  · refine le_iInf fun V => le_iInf fun hV => le_iInf fun hTV => ?_
    calc outerLIntegral μ T ≤ ∫⁻ a, V (f a) ∂μ :=
          outerLIntegral_le_lintegral (hV.comp hf.measurable) fun a => by
            have := hTV (f a)
            simpa [hinv a] using this
      _ = ∫⁻ a, V a ∂μ := hf.lintegral_comp hV

/-- Subadditivity of the outer integral (from Lemma 1.2.2 (i)). -/
theorem outerLIntegral_add_le [IsFiniteMeasure μ] (S T : α → ℝ≥0∞) :
    outerLIntegral μ (fun a => S a + T a) ≤ outerLIntegral μ S + outerLIntegral μ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover S, outerLIntegral_eq_lintegral_measurableCover T,
    ← lintegral_add_left (measurable_measurableCover μ S)]
  exact outerLIntegral_le_lintegral
    ((measurable_measurableCover μ S).add (measurable_measurableCover μ T))
    fun a => add_le_add (le_measurableCover μ S a) (le_measurableCover μ T a)

/-- The outer integral of a constant multiple. -/
theorem outerLIntegral_const_mul_le [IsFiniteMeasure μ] (c : ℝ≥0∞) (T : α → ℝ≥0∞) :
    outerLIntegral μ (fun a => c * T a) ≤ c * outerLIntegral μ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover T, ← lintegral_const_mul c
    (measurable_measurableCover μ T)]
  exact outerLIntegral_le_lintegral ((measurable_measurableCover μ T).const_mul c)
    fun a => mul_le_mul_of_nonneg_left (le_measurableCover μ T a) zero_le

/-- Positive homogeneity of the outer integral, `E*(c T) = c E*T` (from Lemma 1.2.2 (iv)). -/
theorem outerLIntegral_const_mul [IsFiniteMeasure μ] (c : NNReal) (T : α → ℝ≥0∞) :
    outerLIntegral μ (fun a => (c : ℝ≥0∞) * T a) = c * outerLIntegral μ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae (measurableCover_mul_ae_eq_of_measurable (S := fun _ => c)
      measurable_const), lintegral_const_mul _ (measurable_measurableCover μ T)]

/-- Composition with a measurable map can only lower the outer expectation:
`E*_Pr[φ ∘ Y] ≤ E*_{Y_* Pr}[φ]`. -/
theorem outerLIntegral_comp_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Pr : Measure Ω} {Y : Ω → Ω'} (hY : Measurable Y) (φ : Ω' → ℝ≥0∞) :
    outerLIntegral Pr (φ ∘ Y) ≤ outerLIntegral (Pr.map Y) φ :=
  le_iInf fun _ => le_iInf fun hg => le_iInf fun hφg =>
    (outerLIntegral_le_lintegral (hg.comp hY) fun ω ↦ hφg (Y ω)).trans_eq
      (lintegral_map hg hY).symm

end EmpiricalProcess
