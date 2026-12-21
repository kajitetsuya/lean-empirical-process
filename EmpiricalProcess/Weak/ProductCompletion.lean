/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductSeparable
import EmpiricalProcess.Weak.ConditionalCompletion
import EmpiricalProcess.Weak.Argmax

/-!
# Corollary 1.4.5 and Example 1.4.6 with separable limits on incomplete spaces

van der Vaart and Wellner (2023), Corollary 1.4.5 (p. 31) and Example 1.4.6 (p. 31) assume the
limit laws only **separable**, on arbitrary metric spaces `D`, `E`. The proof of Corollary 1.4.5
passes to the completions `D̂`, `Ê`, where a separable law is tight. `Weak.ProductSeparable` and
`Weak.SeparableLimits` cover complete `D`, `E`; this file carries out the passage to the
completions.

Let `j : D × E → D̂ × Ê` be the product of the embeddings. A separable law `L` on `D × E` has a
separable, hence (Ulam) tight, image `L ∘ j⁻¹` on the complete space `D̂ × Ê`. The test functions
on `D̂`, `Ê` restrict to test functions on `D`, `E`, so `(Xα, Yα) ∘ j ⇝ L ∘ j⁻¹` by the complete
case. Since `j` is inducing, every closed set of `D × E` is `j⁻¹ F'` with `F'` closed, and the
closed-set form of the portmanteau theorem pulls the convergence back to `D × E`
(`weakConv_of_weakConv_comp_isInducing`).

A Borel probability measure `L` is *separable* if `L(Sᶜ) = 0` for a separable set `S` (outer
measure; `S` need not be measurable).

## Main declarations

* `weakConv_of_weakConv_comp_isInducing`: weak convergence pulls back along a measurable
  inducing map (a consequence of Theorem 1.3.4, (iii) ⇒ (i)).
* `weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable_limit`: **Corollary 1.4.5** in the
  book's form on arbitrary metric spaces `D`, `E`.
* `weakConv_prod_of_tendsto_mul_of_isSeparable_limit`: the same with bounded continuous `f`, `g`.
* `weakConv_prod_of_asymptoticallyIndependent_of_isSeparable_limit`: **Example 1.4.6** with
  separable marginal limits on arbitrary metric spaces.

## Deviations

* The product σ-field of `D̂ × Ê` is assumed to be its Borel σ-field
  (`[BorelSpace (Completion D × Completion E)]`), since the complete case is stated for Borel
  product σ-fields. Mathlib supplies this instance when `D` or `E` is separable (a separable
  space has a second countable completion).
* As in `Weak.ProductSeparable`: `D × E` carries the product σ-field, assumed Borel, and the
  limits are probability measures.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric UniformSpace TopologicalSpace
open scoped BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

section Pullback

variable {D D' : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [PseudoMetricSpace D'] [MeasurableSpace D'] [OpensMeasurableSpace D']

/-- **Weak convergence pulls back along an inducing map**: if `j : D → D'` is measurable and
inducing and `j ∘ Xα ⇝ L ∘ j⁻¹`, then `Xα ⇝ L`. Every closed `F ⊆ D` is `j⁻¹ F'` with `F'`
closed, so `limsup P*(Xα ∈ F) ≤ (L ∘ j⁻¹)(F') = L(F)`, and Theorem 1.3.4, (iii) ⇒ (i) (p. 17),
applies. -/
theorem weakConv_of_weakConv_comp_isInducing {j : D → D'} (hj : IsInducing j)
    (hjm : Measurable j) {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ (fun i ω => j (X i ω)) l (L.map j)) : WeakConv μ X l L := by
  have : IsProbabilityMeasure (L.map j) :=
    (Measure.isProbabilityMeasure_map_iff hjm.aemeasurable).2 inferInstance
  refine weakConv_of_forall_isClosed fun F hF => ?_
  obtain ⟨F', hF', rfl⟩ := hj.isClosed_iff.1 hF
  have := h.limsup_measure_le_of_isClosed hF'
  rw [Measure.map_apply hjm hF'.measurableSet] at this
  exact this

end Pullback

section Completion

variable {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace (D × E)] [MeasurableSpace (Completion D)]
  [BorelSpace (Completion D)] [MeasurableSpace (Completion E)] [BorelSpace (Completion E)]
  [BorelSpace (Completion D × Completion E)] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E}

/-- **Corollary 1.4.5** (p. 31) in the book's form, on arbitrary metric spaces: if
`E* f(Xα) g(Yα) → ∫ f(x) g(y) dL(x, y)` for all bounded, nonnegative, Lipschitz `f` and `g`, with
`L` a separable Borel probability measure on `D × E`, then `(Xα, Yα) ⇝ L`. The proof passes to
the completions, as the book does. -/
theorem weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable_limit {L : Measure (D × E)}
    [IsProbabilityMeasure L] {S : Set (D × E)} (hS : IsSeparable S) (hLS : L Sᶜ = 0)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω) * g (Y i ω)) l
        (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L := by
  set j : D × E → Completion D × Completion E := Prod.map (↑) (↑)
  have hjm : Measurable j :=
    (measurable_coe_completion (D := D)).prodMap (measurable_coe_completion (D := E))
  have hj : IsInducing j :=
    (Completion.isUniformInducing_coe D).isInducing.prodMap
      (Completion.isUniformInducing_coe E).isInducing
  have : IsProbabilityMeasure (L.map j) :=
    (Measure.isProbabilityMeasure_map_iff hjm.aemeasurable).2 inferInstance
  refine weakConv_of_weakConv_comp_isInducing hj hjm ?_
  have hS' : IsSeparable (closure (j '' S)) := (hS.image hj.continuous).closure
  have hLS' : L.map j (closure (j '' S))ᶜ = 0 := by
    rw [Measure.map_apply hjm isClosed_closure.isOpen_compl.measurableSet]
    exact measure_mono_null (by intro x hx hxS; exact hx (subset_closure (mem_image_of_mem _ hxS))) hLS
  refine weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable
    (X := fun i ω => ((↑) : D → Completion D) (X i ω))
    (Y := fun i ω => ((↑) : E → Completion E) (Y i ω)) hS' hLS'
    fun f g ⟨K, hK⟩ ⟨K', hK'⟩ hf hg => ?_
  have hfK : LipschitzWith K
      (f.compContinuous ⟨((↑) : D → Completion D), Completion.continuous_coe D⟩) := by
    simpa using hK.comp (Completion.coe_isometry (α := D)).lipschitzWith
  have hgK : LipschitzWith K'
      (g.compContinuous ⟨((↑) : E → Completion E), Completion.continuous_coe E⟩) := by
    simpa using hK'.comp (Completion.coe_isometry (α := E)).lipschitzWith
  have key := h _ _ ⟨K, hfK⟩ ⟨K', hgK⟩ (fun x => hf _) fun y => hg _
  have hc : Continuous fun p : Completion D × Completion E => f p.1 * g p.2 :=
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  rw [integral_map hjm.aemeasurable hc.aestronglyMeasurable]
  exact key

/-- **Corollary 1.4.5** (p. 31) with bounded continuous `f`, `g`, on arbitrary metric spaces, for
a separable limit `L`. -/
theorem weakConv_prod_of_tendsto_mul_of_isSeparable_limit {L : Measure (D × E)}
    [IsProbabilityMeasure L] {S : Set (D × E)} (hS : IsSeparable S) (hLS : L Sᶜ = 0)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), Tendsto (fun i => outerExp (μ i) fun ω =>
      f (X i ω) * g (Y i ω)) l (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L :=
  weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable_limit hS hLS fun f g _ _ _ _ => h f g

/-- **Example 1.4.6** (p. 31) with the book's separable limits on arbitrary metric spaces: if
`Xα ⇝ L₁` and `Yα ⇝ L₂` with `L₁`, `L₂` separable, and `Xα`, `Yα` are asymptotically independent
(`E* f(Xα) g(Yα) − E* f(Xα) E* g(Yα) → 0` for bounded, nonnegative, Lipschitz `f`, `g`, as in
the book), then
`(Xα, Yα) ⇝ L₁ × L₂`. -/
theorem weakConv_prod_of_asymptoticallyIndependent_of_isSeparable_limit {L₁ : Measure D}
    {L₂ : Measure E} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S₁ : Set D}
    (hS₁ : IsSeparable S₁) (hL₁ : L₁ S₁ᶜ = 0) {S₂ : Set E} (hS₂ : IsSeparable S₂)
    (hL₂ : L₂ S₂ᶜ = 0) (hX : WeakConv μ X l L₁) (hY : WeakConv μ Y l L₂)
    (hind : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → Tendsto (fun i => (outerExp (μ i) fun ω =>
        f (X i ω) * g (Y i ω)) - (outerExp (μ i) fun ω => f (X i ω)) *
          outerExp (μ i) fun ω => g (Y i ω)) l (𝓝 0)) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L₁.prod L₂) := by
  refine weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable_limit (hS₁.prod hS₂) ?_
    fun f g hf hg hf0 hg0 => ?_
  · rw [compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hL₁, zero_mul]
    · rw [Measure.prod_prod, hL₂, mul_zero]
  · rw [integral_prod_mul (f := fun x => f x) (g := fun y => g y)]
    simpa using (hind f g hf hg hf0 hg0).add ((hX f).mul (hY g))

end Completion

end EmpiricalProcess
