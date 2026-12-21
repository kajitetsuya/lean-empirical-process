/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductCompletion

/-!
# Lemma 1.13.4 (i) and its closing equivalence with separable limits on incomplete spaces

van der Vaart and Wellner (2023), Lemma 1.13.4 (p. 79), with the book's separable limit laws on
arbitrary metric spaces. `Weak.SeparableLimits` has part (i) and the closing "in particular" for
complete spaces, and `Weak.ConditionalCompletion` has part (ii) for arbitrary spaces. Part (i)
concludes weak convergence in `D × E`, so the passage to the completions needs the completion of
the product; `Weak.ProductCompletion` supplies the pull-back along `D × E → D̂ × Ê`.

The random laws, limits and maps move to the completions: `d_BL` is unchanged
(`dBL_map_coe_completion`), a separable law becomes tight, and bounded Lipschitz functions on
`D̂`, `Ê` restrict to bounded Lipschitz functions on `D`, `E`, so the measurability and moment
hypotheses carry over. The complete case gives `(Xₙ, Yₙ) ∘ j ⇝ (L₁ × L₂) ∘ j⁻¹`, and
`weakConv_of_weakConv_comp_isInducing` brings it back.

## Main declarations

* `weakConv_prod_of_condWeakConvOuterProb_of_isSeparable_limit`: **Lemma 1.13.4 (i)** with
  separable limits on arbitrary metric spaces.
* `condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable_limit`: **Lemma 1.13.4**, the closing
  "in particular", with a separable limit on an arbitrary metric space.

## Deviations

* As in `weakConv_prod_of_condWeakConvOuterProb_of_isSeparable`: random laws in place of
  conditional laws, the moment identity in place of conditional independence, measurability of
  `ω ↦ ∫ f dκₙ(ω)` and of `Xₙ`, `Yₙ` assumed, Borel product σ-field on `D × E`.
* As in `Weak.ProductCompletion`, the product σ-field of `D̂ × Ê` is assumed Borel (automatic
  when `D` or `E` is separable).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric UniformSpace TopologicalSpace

section Restrict

variable {T : Type*} [PseudoMetricSpace T]

/-- A bounded Lipschitz function on the completion restricts to a bounded Lipschitz function. -/
private theorem restrict_bdd_lipschitz {f : Completion T → ℝ} (hb : ∃ C, ∀ x, |f x| ≤ C)
    (hl : ∃ K, LipschitzWith K f) :
    (∃ C, ∀ x : T, |f x| ≤ C) ∧ ∃ K, LipschitzWith K fun x : T => f x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨K, hK⟩ := hl
  exact ⟨⟨C, fun x => hC _⟩, ⟨K, by
    simpa [Function.comp_def] using hK.comp (Completion.coe_isometry (α := T)).lipschitzWith⟩⟩

variable [MeasurableSpace T] [OpensMeasurableSpace T] [MeasurableSpace (Completion T)]
  [BorelSpace (Completion T)]

private theorem integral_map_coe (ρ : Measure T) {f : Completion T → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(ρ.map ((↑) : T → Completion T)) = ∫ x, f x ∂ρ :=
  integral_map (measurable_coe_completion (D := T)).aemeasurable hf.aestronglyMeasurable

/-- A law concentrated on `S` has an image concentrated on the closure of the image of `S`. -/
private theorem map_coe_closure_compl_null {L : Measure T} {S : Set T} (hLS : L Sᶜ = 0) :
    L.map ((↑) : T → Completion T) (closure (((↑) : T → Completion T) '' S))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_coe_completion (D := T))
    isClosed_closure.isOpen_compl.measurableSet]
  exact measure_mono_null (by intro x hx hxS; exact hx (subset_closure (mem_image_of_mem _ hxS))) hLS

end Restrict

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Completion D)] [BorelSpace (Completion D)]
  [MeasurableSpace (Completion E)] [BorelSpace (Completion E)]

/-- **Lemma 1.13.4 (i)** (Hoeffding's trick, p. 79) with the book's separable limits on arbitrary
metric spaces: if `κₙ → L₁` and `κ₂ₙ → L₂` conditionally in outer probability, `L₁`, `L₂`
separable, and `Xₙ, Yₙ` satisfy the conditional-independence identity `hXY`, then
`(Xₙ, Yₙ) ⇝ L₁ × L₂`. The proof passes to the completions. -/
theorem weakConv_prod_of_condWeakConvOuterProb_of_isSeparable_limit [BorelSpace (D × E)]
    [BorelSpace (Completion D × Completion E)]
    {κ : ℕ → Ω → Measure D} {κ₂ : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    [∀ n ω, IsProbabilityMeasure (κ₂ n ω)] {L₁ : Measure D} {L₂ : Measure E}
    [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S₁ : Set D} (hS₁ : IsSeparable S₁)
    (hL₁ : L₁ S₁ᶜ = 0) {S₂ : Set E} (hS₂ : IsSeparable S₂) (hL₂ : L₂ S₂ᶜ = 0)
    (hκ : CondWeakConvOuterProb μ κ atTop L₁) (hκ₂ : CondWeakConvOuterProb μ κ₂ atTop L₂)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    (hm₂ : ∀ n (g : E → ℝ), (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      AEStronglyMeasurable (fun ω => ∫ y, g y ∂κ₂ n ω) μ)
    {X : ℕ → Ω → D} {Y : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f : D → ℝ) (g : E → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ y, |g y| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ₂ n ω ∂μ) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂) := by
  have h₁ := measurable_coe_completion (D := D)
  have h₂ := measurable_coe_completion (D := E)
  set j : D × E → Completion D × Completion E := Prod.map (↑) (↑) with hjdef
  have hjm : Measurable j := h₁.prodMap h₂
  have hj : IsInducing j :=
    (Completion.isUniformInducing_coe D).isInducing.prodMap
      (Completion.isUniformInducing_coe E).isInducing
  refine weakConv_of_weakConv_comp_isInducing hj hjm ?_
  rw [hjdef, ← Measure.map_prod_map L₁ L₂ h₁ h₂]
  have : ∀ n ω, IsProbabilityMeasure ((κ n ω).map ((↑) : D → Completion D)) := fun n ω =>
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).2 inferInstance
  have : ∀ n ω, IsProbabilityMeasure ((κ₂ n ω).map ((↑) : E → Completion E)) := fun n ω =>
    (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (L₁.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (L₂.map ((↑) : E → Completion E)) :=
    (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).2 inferInstance
  refine weakConv_prod_of_condWeakConvOuterProb_of_isSeparable
    (κ := fun n ω => (κ n ω).map ((↑) : D → Completion D))
    (κ₂ := fun n ω => (κ₂ n ω).map ((↑) : E → Completion E))
    (X := fun n ω => ((↑) : D → Completion D) (X n ω))
    (Y := fun n ω => ((↑) : E → Completion E) (Y n ω))
    (hS₁.image (Completion.continuous_coe D)).closure (map_coe_closure_compl_null hL₁)
    (hS₂.image (Completion.continuous_coe E)).closure (map_coe_closure_compl_null hL₂) ?_ ?_ ?_ ?_
    (fun n => h₁.comp (hX n)) (fun n => h₂.comp (hY n)) ?_
  · rw [condWeakConvOuterProb_iff] at hκ ⊢
    simpa only [dBL_map_coe_completion] using hκ
  · rw [condWeakConvOuterProb_iff] at hκ₂ ⊢
    simpa only [dBL_map_coe_completion] using hκ₂
  · intro n f hb hl
    obtain ⟨K, hK⟩ := hl
    simp_rw [integral_map_coe _ hK.continuous]
    obtain ⟨hb', hl'⟩ := restrict_bdd_lipschitz hb ⟨K, hK⟩
    exact hm n _ hb' hl'
  · intro n g hb hl
    obtain ⟨K, hK⟩ := hl
    simp_rw [integral_map_coe _ hK.continuous]
    obtain ⟨hb', hl'⟩ := restrict_bdd_lipschitz hb ⟨K, hK⟩
    exact hm₂ n _ hb' hl'
  · intro n f g hfb hfl hgb hgl
    obtain ⟨Kf, hKf⟩ := hfl
    obtain ⟨Kg, hKg⟩ := hgl
    simp_rw [integral_map_coe _ hKf.continuous, integral_map_coe _ hKg.continuous]
    obtain ⟨hfb', hfl'⟩ := restrict_bdd_lipschitz hfb ⟨Kf, hKf⟩
    obtain ⟨hgb', hgl'⟩ := restrict_bdd_lipschitz hgb ⟨Kg, hKg⟩
    exact hXY n _ _ hfb' hfl' hgb' hgl'

/-- **Lemma 1.13.4**, the closing "in particular" (p. 79), with the book's separable limit on an
arbitrary metric space: if `Xₙ, Yₙ` have the common random law `κₙ` and satisfy the
conditional-independence identity `hXY`, then `κₙ → L` conditionally in outer probability if and
only if `(Xₙ, Yₙ) ⇝ L × L`. -/
theorem condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable_limit [BorelSpace (D × D)]
    [BorelSpace (Completion D × Completion D)] {κ : ℕ → Ω → Measure D}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure D} [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ) :
    CondWeakConvOuterProb μ κ atTop L ↔
      WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L.prod L) :=
  ⟨fun h => weakConv_prod_of_condWeakConvOuterProb_of_isSeparable_limit hS hLS hS hLS h h hm hm
      hX hY hXY,
    fun h => (condWeakConvOuterProb_of_weakConv_prod_of_isSeparable_limit hS hLS hm hX hY hXY
      h).2⟩

end EmpiricalProcess
