/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic

/-!
# Measurable classes

van der Vaart and Wellner (2023), §2.3.1, Definition 2.3.3 (p. 173) and Example 2.3.4 (p. 174).

* `IsPMeasurableClass P 𝓕`: **Definition 2.3.3**. For every `n` and `e ∈ ℝⁿ` the map
  `(x₁, …, xₙ) ↦ ‖∑ eᵢ f(xᵢ)‖_𝓕` is measurable for the completion of `Pⁿ`, written as
  `AEMeasurable` for `Pⁿ` (the two are equivalent for `[0, ∞]`-valued maps).
* `IsPointwiseMeasurable 𝓕` and `IsPointwiseMeasurable.isPMeasurableClass`: **Example 2.3.4**,
  a class with a countable subclass approximating every member pointwise is `P`-measurable for
  every `P`; the suprema over `𝓕` and over the subclass coincide.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Definition 2.3.3** (p. 173): a class `𝓕` of measurable functions is `P`-measurable if,
for every `n` and every `e ∈ ℝⁿ`, `x ↦ sup_{f ∈ 𝓕} |∑ eᵢ f(xᵢ)|` is measurable for the
completion of `Pⁿ`. -/
def IsPMeasurableClass (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  (∀ f ∈ 𝓕, Measurable f) ∧ ∀ (n : ℕ) (e : Fin n → ℝ),
    AEMeasurable (fun x : Fin n → 𝒳 => ⨆ f ∈ 𝓕, ‖∑ i, e i * f (x i)‖ₑ)
      (Measure.pi fun _ => P)

/-- The condition of **Example 2.3.4** (p. 174): a class of measurable functions containing a
countable subclass `𝓖` such that every `f ∈ 𝓕` is the pointwise limit of a sequence in `𝓖`. -/
def IsPointwiseMeasurable (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  (∀ f ∈ 𝓕, Measurable f) ∧ ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ,
    (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))

omit [MeasurableSpace 𝒳] in
/-- In a pointwise measurable class the supremum of `|∑ eᵢ f(xᵢ)|` over `𝓕` equals that over the
countable subclass. -/
theorem IsPointwiseMeasurable.iSup_eq {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {n : ℕ} (e : Fin n → ℝ) (x : Fin n → 𝒳) :
    (⨆ f ∈ 𝓕, ‖∑ i, e i * f (x i)‖ₑ) = ⨆ g ∈ 𝓖, ‖∑ i, e i * g (x i)‖ₑ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_mono' fun g hg => ⟨g, h𝓖 hg, le_rfl⟩)
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  have hlim : Tendsto (fun m => ‖∑ i, e i * g m (x i)‖ₑ) atTop (𝓝 ‖∑ i, e i * f (x i)‖ₑ) := by
    refine (continuous_eNorm.tendsto _).comp ?_
    exact tendsto_finsetSum _ fun i _ => (hgf (x i)).const_mul (e i)
  exact le_of_tendsto' hlim fun m => le_iSup₂_of_le (g m) (hg𝓖 m) le_rfl

/-- **Example 2.3.4** (p. 174): a pointwise measurable class is `P`-measurable for every `P`; the
suprema are even measurable. -/
theorem IsPointwiseMeasurable.isPMeasurableClass {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) (P : Measure 𝒳) : IsPMeasurableClass P 𝓕 := by
  obtain ⟨h𝓕m, 𝓖, h𝓖, hcount, happrox⟩ := h
  refine ⟨h𝓕m, fun n e => ?_⟩
  refine Measurable.aemeasurable ?_
  have : (fun x : Fin n → 𝒳 => ⨆ f ∈ 𝓕, ‖∑ i, e i * f (x i)‖ₑ) =
      fun x => ⨆ g ∈ 𝓖, ‖∑ i, e i * g (x i)‖ₑ :=
    funext fun x => IsPointwiseMeasurable.iSup_eq h𝓖 happrox e x
  rw [this]
  refine Measurable.biSup _ hcount fun g hg => ?_
  refine (Finset.measurable_sum _ fun i _ => ?_).enorm
  exact measurable_const.mul ((h𝓕m g (h𝓖 hg)).comp (measurable_pi_apply i))

end EmpiricalProcess
