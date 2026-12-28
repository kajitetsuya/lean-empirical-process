/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.StrongMixing
import LongRunVariance.NearEpoch
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute regularity (`β`-mixing)

`AbsolutelyRegularLE μ m₁ m₂ b` says that the coefficient of absolute regularity of the σ-algebras `m₁` and `m₂` is at
most `b`: the distribution of `ω ↦ (ω, ω)` on `m₁ ⊗ m₂` differs from the product of the two restrictions of `μ` by at
most `b` on every event. This is the total variation form of the definition of Volkonskii and Rozanov (1959), with the
total variation distance `sup_E |P E - Q E|`, so the coefficient lies in `[0, 1]`. The product measure of an event is
written as an iterated integral, which avoids restrictions of measures to σ-algebras.

## Main results

* `AbsolutelyRegularLE.abs_measureReal_map_sub_le`: for `T` and `Y` measurable with respect to `m₁` and `m₂`, the joint
  distribution is within `b` of the product of the marginal distributions.
* `AbsolutelyRegularLE.alphaMixingLE`: Rosenblatt's coefficient is at most `b / 2`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} {b : ℝ}

/-- The coefficient of absolute regularity of `m₁` and `m₂` is at most `b`. -/
def AbsolutelyRegularLE (μ : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (b : ℝ) : Prop :=
  ∀ E : Set (Ω × Ω), MeasurableSet[m₁.prod m₂] E →
    |μ.real {ω | (ω, ω) ∈ E} - ∫ ω, μ.real {ω' | (ω, ω') ∈ E} ∂μ| ≤ b

namespace AbsolutelyRegularLE

theorem nonneg (h : AbsolutelyRegularLE μ m₁ m₂ b) : 0 ≤ b :=
  (abs_nonneg _).trans (h ∅ (@MeasurableSet.empty _ (m₁.prod m₂)))

theorem mono (h : AbsolutelyRegularLE μ m₁ m₂ b) {m₁' m₂' : MeasurableSpace Ω} (h1 : m₁' ≤ m₁) (h2 : m₂' ≤ m₂)
    {b' : ℝ} (hb : b ≤ b') : AbsolutelyRegularLE μ m₁' m₂' b' := fun E hE =>
  (h E (sup_le_sup (MeasurableSpace.comap_mono h1) (MeasurableSpace.comap_mono h2) E hE)).trans hb

variable [IsProbabilityMeasure μ]

/-- **The joint distribution is close to the product of the marginal distributions.** -/
theorem abs_measureReal_map_sub_le (h : AbsolutelyRegularLE μ m₁ m₂ b) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {S E : Type*} {mS : MeasurableSpace S} {mE : MeasurableSpace E} {T : Ω → S} {Y : Ω → E}
    (hT : Measurable[m₁] T) (hY : Measurable[m₂] Y) {D : Set (S × E)} (hD : MeasurableSet D) :
    |(μ.map fun ω => (T ω, Y ω)).real D - ((μ.map T).prod (μ.map Y)).real D| ≤ b := by
  have hT' : Measurable T := hT.mono h1 le_rfl
  have hY' : Measurable Y := hY.mono h2 le_rfl
  have hE : MeasurableSet[m₁.prod m₂] {p : Ω × Ω | (T p.1, Y p.2) ∈ D} := by
    have hm : @Measurable _ _ (m₁.prod m₂) _ fun p : Ω × Ω => (T p.1, Y p.2) :=
      (hT.comp (@measurable_fst _ _ m₁ m₂)).prodMk (hY.comp (@measurable_snd _ _ m₁ m₂))
    exact hm hD
  have key := h _ hE
  have e1 : (μ.map fun ω => (T ω, Y ω)).real D = μ.real {ω | (ω, ω) ∈ {p : Ω × Ω | (T p.1, Y p.2) ∈ D}} := by
    rw [measureReal_def, Measure.map_apply (hT'.prodMk hY') hD]; rfl
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT'.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY'.aemeasurable).2 inferInstance
  have e2 : ((μ.map T).prod (μ.map Y)).real D =
      ∫ ω, μ.real {ω' | (ω, ω') ∈ {p : Ω × Ω | (T p.1, Y p.2) ∈ D}} ∂μ := by
    rw [measureReal_def, Measure.prod_apply hD, lintegral_map (measurable_measure_prodMk_left hD) hT',
      ← integral_toReal]
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only []
      rw [Measure.map_apply hY' (measurable_prodMk_left hD)]; rfl
    · exact ((measurable_measure_prodMk_left hD).comp hT').aemeasurable
    · exact .of_forall fun ω => measure_lt_top _ _
  rw [e1, e2]
  exact key

theorem measure_map_le (h : AbsolutelyRegularLE μ m₁ m₂ b) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {S E : Type*} {mS : MeasurableSpace S} {mE : MeasurableSpace E} {T : Ω → S} {Y : Ω → E}
    (hT : Measurable[m₁] T) (hY : Measurable[m₂] Y) {D : Set (S × E)} (hD : MeasurableSet D) :
    (μ.map fun ω => (T ω, Y ω)) D ≤ ((μ.map T).prod (μ.map Y)) D + ENNReal.ofReal b := by
  have hT' : Measurable T := hT.mono h1 le_rfl
  have hY' : Measurable Y := hY.mono h2 le_rfl
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT'.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY'.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map fun ω => (T ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hT'.prodMk hY').aemeasurable).2 inferInstance
  have h3 := (abs_sub_le_iff.1 (h.abs_measureReal_map_sub_le h1 h2 hT hY hD)).1
  rw [← ofReal_measureReal (μ := μ.map fun ω => (T ω, Y ω)), ← ofReal_measureReal (μ := (μ.map T).prod (μ.map Y)),
    ← ENNReal.ofReal_add measureReal_nonneg h.nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Absolute regularity implies strong mixing, and Rosenblatt's coefficient is at most half as large. -/
theorem alphaMixingLE (h : AbsolutelyRegularLE μ m₁ m₂ b) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) :
    StrongMixing.AlphaMixingLE μ m₁ m₂ (b / 2) := by
  intro A B hA hB
  have hA' := h1 A hA
  have hB' := h2 B hB
  have hE : MeasurableSet[m₁.prod m₂] (A ×ˢ B ∪ Aᶜ ×ˢ Bᶜ) :=
    @MeasurableSet.union _ (m₁.prod m₂) _ _ (@MeasurableSet.prod _ _ m₁ m₂ _ _ hA hB)
      (@MeasurableSet.prod _ _ m₁ m₂ _ _ (@MeasurableSet.compl _ _ m₁ hA) (@MeasurableSet.compl _ _ m₂ hB))
  have key := h _ hE
  have e1 : μ.real {ω | (ω, ω) ∈ A ×ˢ B ∪ Aᶜ ×ˢ Bᶜ} = μ.real (A ∩ B) + (1 - μ.real A - μ.real B + μ.real (A ∩ B)) := by
    have : {ω | (ω, ω) ∈ A ×ˢ B ∪ Aᶜ ×ˢ Bᶜ} = (A ∩ B) ∪ (A ∪ B)ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_inter_iff]; tauto
    rw [this, measureReal_union (by
      rw [Set.disjoint_left]; rintro ω ⟨h, _⟩ h'; exact h' (Or.inl h)) (hA'.union hB').compl,
      probReal_compl_eq_one_sub (hA'.union hB')]
    have := measureReal_union_add_inter (μ := μ) (s := A) hB'
    linarith
  have e2 : ∫ ω, μ.real {ω' | (ω, ω') ∈ A ×ˢ B ∪ Aᶜ ×ˢ Bᶜ} ∂μ =
      μ.real A * μ.real B + (1 - μ.real A) * (1 - μ.real B) := by
    have : ∀ ω, μ.real {ω' | (ω, ω') ∈ A ×ˢ B ∪ Aᶜ ×ˢ Bᶜ} =
        A.indicator (fun _ => μ.real B) ω + Aᶜ.indicator (fun _ => 1 - μ.real B) ω := fun ω => by
      by_cases hω : ω ∈ A
      · simp [hω, ofPred_mem_eq]
      · simp only [mem_union, mem_prod, hω, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or,
          indicator_of_notMem, indicator_of_mem, zero_add]
        exact probReal_compl_eq_one_sub hB'
    simp_rw [this]
    rw [integral_add ((integrable_const _).indicator hA') ((integrable_const _).indicator hA'.compl),
      integral_indicator_const _ hA', integral_indicator_const _ hA'.compl, probReal_compl_eq_one_sub hA']
    simp only [smul_eq_mul]
  rw [e1, e2] at key
  have : μ.real (A ∩ B) + (1 - μ.real A - μ.real B + μ.real (A ∩ B)) -
      (μ.real A * μ.real B + (1 - μ.real A) * (1 - μ.real B)) = 2 * (μ.real (A ∩ B) - μ.real A * μ.real B) := by ring
  rw [this, abs_mul, abs_of_pos (zero_lt_two' ℝ)] at key
  linarith

end AbsolutelyRegularLE

end DependentEmpiricalProcess
