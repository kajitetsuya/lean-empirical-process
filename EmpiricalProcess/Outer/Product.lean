/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Outer integrals on product spaces

van der Vaart and Wellner (2023), §1.2, pp. 9–11, for maps into `[0, ∞]`.

* `measurableCover_comp_fst_ae_eq`, `outerLIntegral_comp_fst`: **Lemma 1.2.5** (p. 10), a coordinate
  projection on a product probability space is perfect for `[0, ∞]`-valued maps:
  `(T ∘ π₁)* = T* ∘ π₁` almost surely, so `E*(T ∘ π₁) = E*T`. The book states perfectness for
  bounded real `T`; for `[0, ∞]`-valued maps no boundedness is needed. The bounded real case follows
  by adding a constant (Lemma 1.2.2 (i) with measurable `S`); it is not stated here. The first
  factor need only be a finite measure.
* `lintegral_prod_le_lintegral_lintegral`, `lintegral_lintegral_le_outer_outer`,
  `outer_outer_le_outerLIntegral_prod`: **Lemma 1.2.6** (Fubini's theorem as a chain of
  inequalities), `E_*T ≤ E₁_* E₂_* T ≤ E₁* E₂* T ≤ E*T`, where the inner integrals are Mathlib's
  lower integrals.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- **Lemma 1.2.5** (p. 10): a coordinate projection on a product of a finite measure and a
probability measure is perfect, `(T ∘ π₁)* = T* ∘ π₁` almost surely. -/
theorem measurableCover_comp_fst_ae_eq [IsFiniteMeasure μ₁] [IsProbabilityMeasure μ₂]
    (T : Ω₁ → ℝ≥0∞) :
    measurableCover (μ₁.prod μ₂) (T ∘ Prod.fst) =ᵐ[μ₁.prod μ₂]
      (measurableCover μ₁ T) ∘ Prod.fst := by
  have hTm := measurable_measurableCover μ₁ T
  refine (measurableCover_ae_le (hTm.comp measurable_fst)
    (Eventually.of_forall fun p => le_measurableCover μ₁ T p.1)).antisymm ?_
  set W := measurableCover (μ₁.prod μ₂) (T ∘ Prod.fst) with hW
  have hWm : Measurable W := measurable_measurableCover _ _
  have hE : MeasurableSet {p : Ω₁ × Ω₂ | W p < measurableCover μ₁ T p.1} :=
    measurableSet_lt hWm (hTm.comp measurable_fst)
  -- every section in the second coordinate is null
  have h0 : ∀ y : Ω₂, μ₁ ((fun x => (x, y)) ⁻¹'
      {p : Ω₁ × Ω₂ | W p < measurableCover μ₁ T p.1}) = 0 := by
    intro y
    have h := measurableCover_ae_le (μ := μ₁) (T := T) (U := fun x => W (x, y))
      (hWm.comp measurable_prodMk_right)
      (Eventually.of_forall fun x => le_measurableCover (μ₁.prod μ₂) (T ∘ Prod.fst) (x, y))
    rw [Filter.EventuallyLE, ae_iff] at h
    simpa [not_le] using h
  have hnull : (μ₁.prod μ₂) {p : Ω₁ × Ω₂ | W p < measurableCover μ₁ T p.1} = 0 := by
    rw [Measure.prod_apply_symm hE, lintegral_congr h0, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
  exact not_lt.1 hp

/-- **Lemma 1.2.5**, consequence: `E*(T ∘ π₁) = E*T` under the product measure. -/
theorem outerLIntegral_comp_fst [IsFiniteMeasure μ₁] [IsProbabilityMeasure μ₂]
    (T : Ω₁ → ℝ≥0∞) :
    outerLIntegral (μ₁.prod μ₂) (T ∘ Prod.fst) = outerLIntegral μ₁ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae (measurableCover_comp_fst_ae_eq T),
    lintegral_prod _ ((measurable_measurableCover μ₁ T).comp measurable_fst).aemeasurable]
  simp

/-- **Lemma 1.2.6** (p. 10), left inequality: `E_*T ≤ E₁_* E₂_* T` (inner integrals). -/
theorem lintegral_prod_le_lintegral_lintegral [SFinite μ₂] (T : Ω₁ × Ω₂ → ℝ≥0∞) :
    ∫⁻ p, T p ∂(μ₁.prod μ₂) ≤ ∫⁻ x, ∫⁻ y, T (x, y) ∂μ₂ ∂μ₁ := by
  obtain ⟨g, hgm, hgT, hgeq⟩ := exists_measurable_le_lintegral_eq (μ₁.prod μ₂) T
  rw [hgeq, lintegral_prod g hgm.aemeasurable]
  exact lintegral_mono fun x => lintegral_mono fun y => hgT (x, y)

/-- **Lemma 1.2.6** (p. 10), middle inequality: `E₁_* E₂_* T ≤ E₁* E₂* T`. -/
theorem lintegral_lintegral_le_outer_outer (T : Ω₁ × Ω₂ → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, T (x, y) ∂μ₂ ∂μ₁ ≤
      outerLIntegral μ₁ (fun x => outerLIntegral μ₂ fun y => T (x, y)) :=
  (lintegral_mono fun _ => lintegral_le_outerLIntegral μ₂ _).trans
    (lintegral_le_outerLIntegral μ₁ _)

/-- **Lemma 1.2.6** (p. 10), right inequality: `E₁* E₂* T ≤ E*T` (repeated outer integrals are at
most the joint outer integral). -/
theorem outer_outer_le_outerLIntegral_prod [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (T : Ω₁ × Ω₂ → ℝ≥0∞) :
    outerLIntegral μ₁ (fun x => outerLIntegral μ₂ fun y => T (x, y)) ≤
      outerLIntegral (μ₁.prod μ₂) T := by
  set W := measurableCover (μ₁.prod μ₂) T with hW
  have hWm : Measurable W := measurable_measurableCover _ _
  calc outerLIntegral μ₁ (fun x => outerLIntegral μ₂ fun y => T (x, y))
      ≤ ∫⁻ x, ∫⁻ y, W (x, y) ∂μ₂ ∂μ₁ :=
        outerLIntegral_le_lintegral (hWm.lintegral_prod_right') fun x =>
          outerLIntegral_le_lintegral (hWm.comp measurable_prodMk_left) fun y =>
            le_measurableCover (μ₁.prod μ₂) T (x, y)
    _ = ∫⁻ p, W p ∂(μ₁.prod μ₂) := (lintegral_prod W hWm.aemeasurable).symm
    _ = outerLIntegral (μ₁.prod μ₂) T := (outerLIntegral_eq_lintegral_measurableCover T).symm

end EmpiricalProcess
