/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvergence

/-!
# Ulam's theorem: separable and Polish measures are tight

van der Vaart and Wellner (2023), Lemma 1.3.2 (p. 16): on a complete metric space a Borel
probability measure is separable if and only if it is tight, and any Polish Borel probability
measure (one giving mass one to a Polish subset) is tight. The statements here are in Mathlib's
form of tightness, `IsTightMeasureSet {μ}`, for finite measures.

## Main declarations

* `exists_isCompact_subset_measure_compl_le_of_measure_compl_eq_zero`,
  `isTightMeasureSet_singleton_of_measure_compl_eq_zero`: **Lemma 1.3.2, Polish measures are
  tight**, in general form: a finite measure on a topological space `D` with opens measurable,
  concentrated on a subset `D₀` that is second countable and completely pseudometrizable in the
  subspace topology, is tight. `D` itself need not be metrizable, Hausdorff or complete, and `D₀`
  need not be measurable (`μ D₀ᶜ = 0` for the outer measure).
* `isTightMeasureSet_singleton_of_polishSpace`: the case of a Polish subset (the book's wording).
* `isTightMeasureSet_singleton_of_isSeparable`: **Ulam's theorem** (Lemma 1.3.2, separable ⇒
  tight on a complete space): on a complete (pseudo)metric space a finite measure concentrated on
  a separable set is tight.
* `exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet`: **Lemma 1.3.2, tight ⇒
  separable**, on any (pseudo)metric space and for any measure.
* `isTightMeasureSet_singleton_iff_exists_isSeparable`: the equivalence on a complete
  (pseudo)metric space.
* `isTight_of_polishSpace_subset`: the Polish case in the library's form
  `L(K) ≥ 1 − ε` (the form of `isTight_of_isSeparable` and `isTight_of_polishSpace`).

## Deviations

* The book's measures are Borel probability measures on a metric space. Here they are finite
  measures, the σ-field need only contain the open sets, and in the Polish case the ambient
  space is an arbitrary topological space; the Polish subset may be replaced by any second
  countable, completely pseudometrizable subspace.
* The proof of the Polish case pulls the measure back to the subspace `D₀` (where Mathlib's
  inner regularity of finite measures on complete second countable spaces applies) and pushes
  the compact sets forward. Ulam's theorem is the case `D₀ = closure S`. The book proves the
  separable case through pre-tightness (as `isTight_of_isSeparable` does).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

section Polish

variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Lemma 1.3.2, Polish measures are tight** (p. 16), in general form: let `μ` be a finite
measure on a topological space `D` whose σ-field contains the open sets, and let `D₀ ⊆ D` be
second countable and completely pseudometrizable in the subspace topology (for instance Polish)
with `μ(D₀ᶜ) = 0` (outer measure; `D₀` need not be measurable). Then `μ` is tight: for every
`ε > 0` there is a compact `K ⊆ D₀` with `μ(Kᶜ) ≤ ε`. The book states this for Borel probability
measures on a metric space and a Polish `D₀`. -/
theorem exists_isCompact_subset_measure_compl_le_of_measure_compl_eq_zero {μ : Measure D}
    [IsFiniteMeasure μ] {D₀ : Set D}
    [SecondCountableTopology D₀] [IsCompletelyPseudoMetrizableSpace D₀] (h : μ D₀ᶜ = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : Set D, IsCompact K ∧ K ⊆ D₀ ∧ μ Kᶜ ≤ ε := by
  have hD₀ : NullMeasurableSet D₀ μ := by
    simpa using (NullMeasurableSet.of_null h).compl
  have hf : ∀ s : Set D₀, MeasurableSet s →
      NullMeasurableSet ((Subtype.val : D₀ → D) '' s) μ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Subtype.image_preimage_coe]
    exact hD₀.inter ht.nullMeasurableSet
  set ν : Measure D₀ := μ.comap Subtype.val with hν
  have hνapp : ∀ s : Set D₀, MeasurableSet s → ν s = μ (Subtype.val '' s) := fun s hs =>
    Measure.comap_apply₀ _ μ Subtype.val_injective hf hs.nullMeasurableSet
  have : IsFiniteMeasure ν := ⟨by
    rw [hνapp univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  obtain ⟨K, hK, hKν⟩ := exists_isCompact_closure_measure_compl_lt ν ε hε
  refine ⟨Subtype.val '' closure K, hK.image continuous_subtype_val,
    image_subset_iff.2 fun x _ => x.2, ?_⟩
  have hsub : (Subtype.val '' closure K)ᶜ ⊆ D₀ᶜ ∪ Subtype.val '' (closure K)ᶜ := by
    intro x hx
    by_cases hx0 : x ∈ D₀
    · exact Or.inr ⟨⟨x, hx0⟩, fun h => hx ⟨⟨x, hx0⟩, h, rfl⟩, rfl⟩
    · exact Or.inl hx0
  calc μ (Subtype.val '' closure K)ᶜ ≤ μ (D₀ᶜ ∪ Subtype.val '' (closure K)ᶜ) := measure_mono hsub
    _ ≤ μ D₀ᶜ + μ (Subtype.val '' (closure K)ᶜ) := measure_union_le _ _
    _ = ν (closure K)ᶜ := by rw [h, zero_add, hνapp _ isClosed_closure.measurableSet.compl]
    _ ≤ ν Kᶜ := measure_mono (compl_subset_compl.2 subset_closure)
    _ ≤ ε := hKν.le

/-- **Lemma 1.3.2, Polish measures are tight** (p. 16), in Mathlib's form of tightness: a finite
measure concentrated on a second countable, completely pseudometrizable subspace `D₀` (outer
measure `μ(D₀ᶜ) = 0`) of a topological space with opens measurable is tight. -/
theorem isTightMeasureSet_singleton_of_measure_compl_eq_zero {μ : Measure D} [IsFiniteMeasure μ]
    {D₀ : Set D} [SecondCountableTopology D₀] [IsCompletelyPseudoMetrizableSpace D₀]
    (h : μ D₀ᶜ = 0) : IsTightMeasureSet {μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, -, hKμ⟩ :=
    exists_isCompact_subset_measure_compl_le_of_measure_compl_eq_zero h hε
  exact ⟨K, hK, fun ν hν => by rw [mem_singleton_iff.1 hν]; exact hKμ⟩

/-- **Lemma 1.3.2, Polish measures are tight** (p. 16), in the book's wording: a finite measure
giving full mass to a Polish subset `D₀` (Polish in the subspace topology; `μ(D₀ᶜ) = 0` for the
outer measure) is tight. -/
theorem isTightMeasureSet_singleton_of_polishSpace {μ : Measure D} [IsFiniteMeasure μ]
    {D₀ : Set D} [PolishSpace D₀] (h : μ D₀ᶜ = 0) : IsTightMeasureSet {μ} :=
  isTightMeasureSet_singleton_of_measure_compl_eq_zero h

/-- The integers form a Polish subset of the (non-Polish) rationals. -/
theorem polishSpace_range_intCast_rat : PolishSpace (range ((↑) : ℤ → ℚ)) :=
  (Int.isClosedEmbedding_coe_rat.isEmbedding.toHomeomorph).symm.isClosedEmbedding.polishSpace

/-- Non-vacuity of `isTightMeasureSet_singleton_of_polishSpace`: on the rationals, which are not
Polish (Mathlib's `isTightMeasureSet_singleton` does not apply), a measure concentrated on the
Polish subset `ℤ` is tight. -/
example : IsTightMeasureSet {Measure.dirac (0 : ℚ) + Measure.dirac (1 : ℚ)} := by
  have := polishSpace_range_intCast_rat
  refine isTightMeasureSet_singleton_of_polishSpace (D₀ := range ((↑) : ℤ → ℚ)) ?_
  have h0 : (0 : ℚ) ∈ range ((↑) : ℤ → ℚ) := ⟨0, by simp⟩
  have h1 : (1 : ℚ) ∈ range ((↑) : ℤ → ℚ) := ⟨1, by simp⟩
  simp [h0, h1]

end Polish

section Separable

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]

/-- **Ulam's theorem** (Lemma 1.3.2, separable ⇒ tight on a complete space, p. 16): on a
complete (pseudo)metric space, a finite measure concentrated on a separable set `S`
(`μ(Sᶜ) = 0` for the outer measure; `S` need not be measurable) is tight. The book states it
for Borel probability measures on a complete metric space. -/
theorem isTightMeasureSet_singleton_of_isSeparable [OpensMeasurableSpace D] [CompleteSpace D]
    {μ : Measure D} [IsFiniteMeasure μ] {S : Set D} (hS : TopologicalSpace.IsSeparable S)
    (h : μ Sᶜ = 0) : IsTightMeasureSet {μ} := by
  have : SeparableSpace (closure S) := hS.closure.separableSpace
  have : CompleteSpace (closure S) := isClosed_closure.completeSpace_coe
  exact isTightMeasureSet_singleton_of_measure_compl_eq_zero (D₀ := closure S)
    (measure_mono_null (compl_subset_compl.2 subset_closure) h)

/-- **Lemma 1.3.2, tight ⇒ separable** (p. 16): on any (pseudo)metric space, a tight measure is
concentrated on a separable set, which may be taken σ-compact (a countable union of compact
sets); on a metric space it is then Borel
(`exists_measurableSet_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet`). -/
theorem exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet {μ : Measure D}
    (h : IsTightMeasureSet {μ}) :
    ∃ S : Set D, IsSigmaCompact S ∧ TopologicalSpace.IsSeparable S ∧ μ Sᶜ = 0 := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h
  choose K hK hKμ using fun n : ℕ =>
    h (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨⋃ n, K n, isSigmaCompact_iUnion_of_isCompact K hK,
    TopologicalSpace.IsSeparable.iUnion fun n => (hK n).isSeparable, ?_⟩
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => ?_) zero_le
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K n))).trans (hKμ n μ rfl)

/-- **Lemma 1.3.2, tight ⇒ separable** (p. 16), measurable form: on a metric space whose
σ-field contains the open sets, a tight measure is concentrated on a measurable separable set
(σ-compact, hence Borel). -/
theorem exists_measurableSet_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    (h : IsTightMeasureSet {μ}) :
    ∃ S : Set E, MeasurableSet S ∧ TopologicalSpace.IsSeparable S ∧ μ Sᶜ = 0 := by
  obtain ⟨S, hSc, hS, hμ⟩ := exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet h
  obtain ⟨K, hK, rfl⟩ := hSc
  exact ⟨⋃ n, K n, MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet, hS, hμ⟩

/-- **Lemma 1.3.2, separable ⇔ tight on a complete space** (p. 16): on a complete
(pseudo)metric space a finite measure is tight if and only if it is concentrated on a separable
set. -/
theorem isTightMeasureSet_singleton_iff_exists_isSeparable [OpensMeasurableSpace D]
    [CompleteSpace D] {μ : Measure D} [IsFiniteMeasure μ] :
    IsTightMeasureSet {μ} ↔ ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ μ Sᶜ = 0 :=
  ⟨fun h => let ⟨S, _, hS, hμ⟩ := exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet h
      ⟨S, hS, hμ⟩,
    fun ⟨_, hS, hμ⟩ => isTightMeasureSet_singleton_of_isSeparable hS hμ⟩

/-- **Lemma 1.3.2, Polish measures are tight** (p. 16), in the library's form `L(K) ≥ 1 − ε` used
by `isTight_of_isSeparable` and `isTight_of_polishSpace`: a probability measure giving full mass
to a second countable, completely pseudometrizable (for instance Polish) subset `D₀`
(`L(D₀ᶜ) = 0`) has, for every `ε > 0`, a compact `K ⊆ D₀` with `L(K) ≥ 1 − ε`. This is the case
of Lemma 1.3.2 that `isTight_of_polishSpace` leaves out (a Polish subset of a general space). -/
theorem isTight_of_polishSpace_subset [OpensMeasurableSpace D] (L : Measure D)
    [IsProbabilityMeasure L] {D₀ : Set D} [SecondCountableTopology D₀]
    [IsCompletelyPseudoMetrizableSpace D₀] (h : L D₀ᶜ = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ K ⊆ D₀ ∧ ENNReal.ofReal (1 - ε) ≤ L K := by
  intro ε hε
  obtain ⟨K, hK, hKD, hKL⟩ :=
    exists_isCompact_subset_measure_compl_le_of_measure_compl_eq_zero h
      (ENNReal.ofReal_pos.2 hε)
  refine ⟨K, hK, hKD, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ L K + L Kᶜ := by
    rw [← measure_univ (μ := L), ← union_compl_self K]; exact measure_union_le _ _
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one, tsub_le_iff_right]
  exact h1.trans (add_le_add le_rfl hKL)

/-- Non-vacuity of `isTightMeasureSet_singleton_of_isSeparable` (and of the hypotheses of
`isTightMeasureSet_singleton_iff_exists_isSeparable`): on an arbitrary complete metric space, a
two-point measure is concentrated on the separable set `{a, b}`. -/
example {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (a b : E) : IsTightMeasureSet {Measure.dirac a + Measure.dirac b} :=
  isTightMeasureSet_singleton_of_isSeparable (S := {a, b}) ((countable_singleton b).insert a
    |>.isSeparable) (by simp)

/-- Non-vacuity of `isTight_of_polishSpace_subset`: the Dirac law at `0` on the rationals,
concentrated on the Polish subset `ℤ`. -/
example : ∀ ε : ℝ, 0 < ε → ∃ K : Set ℚ, IsCompact K ∧ K ⊆ range ((↑) : ℤ → ℚ) ∧
    ENNReal.ofReal (1 - ε) ≤ Measure.dirac (0 : ℚ) K := by
  have := polishSpace_range_intCast_rat
  refine isTight_of_polishSpace_subset (Measure.dirac (0 : ℚ)) ?_
  have h0 : (0 : ℚ) ∈ range ((↑) : ℤ → ℚ) := ⟨0, by simp⟩
  simp [h0]

/-- Non-vacuity of `isTightMeasureSet_singleton_of_isSeparable` on a nonseparable complete
space: the Dirac law at `0` in `ℓ^∞(ℕ)` with its Borel σ-field. -/
example : @IsTightMeasureSet (lp (fun _ : ℕ => ℝ) ∞) (borel _) _
    {@Measure.dirac _ (borel _) 0} := by
  let : MeasurableSpace (lp (fun _ : ℕ => ℝ) ∞) := borel _
  have : BorelSpace (lp (fun _ : ℕ => ℝ) ∞) := ⟨rfl⟩
  exact isTightMeasureSet_singleton_of_isSeparable (S := {0})
    (countable_singleton _).isSeparable (by simp)

end Separable

end EmpiricalProcess
