/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn

/-!
# Maximal coupling with a common coordinate

Let `ν` and `π` be probability measures on `S × E` with the same distribution of the first coordinate, and with
`ν D ≤ π D + b` for every event `D`. Then there are `(T, Y, Z)` such that `(T, Y)` has distribution `ν`, `(T, Z)` has
distribution `π`, and `P (Y ≠ Z) ≤ b` (`exists_maximalCoupling`). With `π` the product of the marginal distributions
of `ν`, the variable `Z` is independent of `T`. This is the step from the maximal coupling of two distributions to the
coupling of Berbee (1979).

The part that `ν` and `π` have in common is put on the diagonal. The remaining parts have the same first marginal, and
they are joined independently of each other given the first coordinate.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {S E : Type*} {mS : MeasurableSpace S} [mE : MeasurableSpace E]

/-- Two finite measures on `S × E` with the same first marginal have a common extension to `S × E × E`. -/
theorem exists_gluing [StandardBorelSpace E] [Nonempty E] (ν π : Measure (S × E)) [IsFiniteMeasure ν]
    [IsFiniteMeasure π] (h : ν.fst = π.fst) :
    ∃ ρ : Measure ((S × E) × E), ρ.fst = ν ∧ ρ.map (fun p => (p.1.1, p.2)) = π := by
  set η : Measure (S × (E × E)) := ν.fst ⊗ₘ (ν.condKernel ×ₖ π.condKernel) with hη
  refine ⟨η.map fun p => ((p.1, p.2.1), p.2.2), ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    have h1 : η.map (Prod.map id Prod.fst) = ν.fst ⊗ₘ (ν.condKernel ×ₖ π.condKernel).map Prod.fst :=
      (Measure.compProd_map measurable_fst).symm
    have h2 : (ν.condKernel ×ₖ π.condKernel).map Prod.fst = ν.condKernel := by
      rw [← Kernel.fst_eq, Kernel.fst_prod]
    rw [h2, ν.disintegrate ν.condKernel] at h1
    exact h1
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have h1 : η.map (Prod.map id Prod.snd) = ν.fst ⊗ₘ (ν.condKernel ×ₖ π.condKernel).map Prod.snd :=
      (Measure.compProd_map measurable_snd).symm
    have h2 : (ν.condKernel ×ₖ π.condKernel).map Prod.snd = π.condKernel := by
      rw [← Kernel.snd_eq, Kernel.snd_prod]
    rw [h2, h, π.disintegrate π.condKernel] at h1
    exact h1

/-- **Maximal coupling with a common coordinate.** -/
theorem exists_maximalCoupling [StandardBorelSpace E] [Nonempty E] (ν π : Measure (S × E)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure π] (h : ν.fst = π.fst) {b : ℝ≥0∞} (hb : ∀ D, MeasurableSet D → ν D ≤ π D + b) :
    ∃ ρ : Measure ((S × E) × E), IsProbabilityMeasure ρ ∧ ρ.fst = ν ∧ ρ.map (fun p => (p.1.1, p.2)) = π ∧
      ρ {p | p.1.2 ≠ p.2} ≤ b := by
  obtain ⟨H, hH, h1, h2⟩ := hahn_decomposition (μ := π) (ν := ν)
  -- `ν ≤ π` on `H`, and `π ≤ ν` on the complement
  have h1' : ν.restrict H ≤ π.restrict H := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h1 _ (ht.inter hH) inter_subset_right
  have h2' : π.restrict Hᶜ ≤ ν.restrict Hᶜ := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h2 _ (ht.inter hH.compl) inter_subset_right
  set γ := ν.restrict H + π.restrict Hᶜ with hγ
  set ν' := ν.restrict Hᶜ - π.restrict Hᶜ with hν'
  set π' := π.restrict H - ν.restrict H with hπ'
  have eν : γ + ν' = ν := by
    have := Measure.sub_add_cancel_of_le h2'
    rw [hγ, add_assoc, add_comm (π.restrict Hᶜ), this, Measure.restrict_add_restrict_compl hH]
  have eπ : γ + π' = π := by
    have := Measure.sub_add_cancel_of_le h1'
    rw [hγ, add_comm (ν.restrict H), add_assoc, add_comm (ν.restrict H), this, add_comm,
      Measure.restrict_add_restrict_compl hH]
  have hfst : ν'.fst = π'.fst := by
    ext A hA
    have h3 := congrArg (· A) h
    simp only [Measure.fst_apply hA] at h3 ⊢
    rw [← eν, ← eπ, add_apply γ, add_apply γ] at h3
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 h3
  obtain ⟨ρ', hρ1, hρ2⟩ := exists_gluing ν' π' hfst
  have hd : Measurable fun p : S × E => (p, p.2) := by fun_prop
  have hs : Measurable fun p : (S × E) × E => (p.1.1, p.2) := by fun_prop
  have hfs : (γ.map (fun p => (p, p.2)) + ρ').fst = ν := by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hd]
    have : (Prod.fst ∘ fun p : S × E => (p, p.2)) = id := rfl
    rw [this, Measure.map_id]
    exact (congrArg (γ + ·) hρ1).trans eν
  refine ⟨γ.map (fun p => (p, p.2)) + ρ', ⟨?_⟩, hfs, ?_, ?_⟩
  · rw [← Measure.fst_univ, hfs, measure_univ]
  · rw [Measure.map_add _ _ hs, Measure.map_map hs hd, hρ2]
    have : ((fun p : (S × E) × E => (p.1.1, p.2)) ∘ fun p : S × E => (p, p.2)) = id := rfl
    rw [this, Measure.map_id, eπ]
  · have hne : MeasurableSet {p : (S × E) × E | p.1.2 ≠ p.2} :=
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd).compl
    rw [add_apply, Measure.map_apply hd hne]
    have : (fun p : S × E => (p, p.2)) ⁻¹' {p : (S × E) × E | p.1.2 ≠ p.2} = ∅ := by ext p; simp
    rw [this, measure_empty, zero_add]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [← Measure.fst_univ, hρ1, hν', Measure.sub_apply .univ h2', Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact tsub_le_iff_left.2 (hb _ hH.compl)

end DependentEmpiricalProcess
