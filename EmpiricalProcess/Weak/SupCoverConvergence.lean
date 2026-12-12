/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.OuterConvergence

/-!
# The middle statement of Lemma 1.9.3 (i) for countable index sets

van der Vaart and Wellner (2023), Lemma 1.9.3 (i), p. 53: `Xα →au X` iff
`sup_{β ≥ α} d(Xβ, X)* → 0` in probability iff `sup_{β ≥ α} d(Xβ, X) →P* 0`. The first and third
statements are equivalent for every nonempty directed index set
(`tendstoAlmostUniformly_iff_sup`). The middle one takes the supremum of the covers
`d(Xβ, X)*`; each cover is determined only up to a null set, so for an uncountable index set
this supremum depends on the versions chosen and need not be measurable. It is formalized here
for a **countable** directed index set (which covers sequences). The key fact is that the cover
of a countable supremum is almost surely the supremum of the covers
(`measurableCover_iSup_ae_eq`, a countable extension of Lemma 1.2.2 (viii), p. 7).

## Main declarations

* `measurableCover_iSup_ae_eq`: `(sup_k T_k)* = sup_k T_k*` almost surely, for countably many
  maps `T_k : Ω → [0, ∞]` and a finite measure.
* `tendstoAlmostUniformly_iff_sup_measurableCover`: Lemma 1.9.3 (i), first ⇔ middle statement,
  for a countable nonempty directed index set.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Countable extension of **Lemma 1.2.2 (viii)** (p. 7): for countably many maps `T_k : Ω → [0, ∞]`
and a finite measure, `(sup_k T_k)* = sup_k T_k*` almost surely. -/
theorem measurableCover_iSup_ae_eq [IsFiniteMeasure μ] {κ : Type*} [Countable κ]
    (T : κ → Ω → ℝ≥0∞) :
    measurableCover μ (fun ω => ⨆ k, T k ω) =ᵐ[μ] fun ω => ⨆ k, measurableCover μ (T k) ω := by
  refine measurableCover_ae_eq_of (Measurable.iSup fun k => measurable_measurableCover μ (T k))
    (fun ω => iSup_mono fun k => le_measurableCover μ (T k) ω) ?_
  have h : ∀ k, measurableCover μ (T k) ≤ᵐ[μ] measurableCover μ (fun ω => ⨆ k, T k ω) :=
    fun k => measurableCover_mono_ae (Eventually.of_forall fun ω => le_iSup (fun k => T k ω) k)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact iSup_le hω

variable {D : Type*} [PseudoMetricSpace D] {ι : Type*} [Preorder ι] [Nonempty ι]
  [IsDirected ι (· ≤ ·)] {X : ι → Ω → D} {X₀ : Ω → D}

/-- **Lemma 1.9.3 (i)** (p. 53), equivalence of the first and middle statements, for a countable
nonempty directed index set: `Xα →au X` iff `sup_{β ≥ α} d(Xβ, X)* → 0` in probability, where
`d(Xβ, X)*` is the measurable cover of `edist (Xβ ·) (X ·)`. The maps need not be measurable.
For uncountable index sets the supremum of covers depends on the chosen versions and is not
treated. Compare `tendstoAlmostUniformly_iff_measurableCover_sup` (cover of the supremum). -/
theorem tendstoAlmostUniformly_iff_sup_measurableCover [IsFiniteMeasure μ] [Countable ι] :
    TendstoAlmostUniformly μ X atTop X₀ ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun α =>
      μ {ω | ENNReal.ofReal ε <
        ⨆ β ≥ α, measurableCover μ (fun ω => edist (X β ω) (X₀ ω)) ω}) atTop (𝓝 0) := by
  rw [tendstoAlmostUniformly_iff_measurableCover_sup]
  refine forall₂_congr fun ε _ => ?_
  have heq : ∀ α, μ {ω | ENNReal.ofReal ε <
      measurableCover μ (fun ω => ⨆ β ≥ α, edist (X β ω) (X₀ ω)) ω} =
      μ {ω | ENNReal.ofReal ε <
        ⨆ β ≥ α, measurableCover μ (fun ω => edist (X β ω) (X₀ ω)) ω} := fun α => by
    have h := measurableCover_iSup_ae_eq (μ := μ) (κ := {β // α ≤ β})
      (fun b ω => edist (X b.1 ω) (X₀ ω))
    have h1 : (fun ω => ⨆ β ≥ α, edist (X β ω) (X₀ ω)) =
        fun ω => ⨆ b : {β // α ≤ β}, edist (X b.1 ω) (X₀ ω) := by
      ext ω
      exact iSup_subtype'
    have h2 : ∀ ω, ⨆ β ≥ α, measurableCover μ (fun ω => edist (X β ω) (X₀ ω)) ω =
        ⨆ b : {β // α ≤ β}, measurableCover μ (fun ω => edist (X b.1 ω) (X₀ ω)) ω :=
      fun ω => iSup_subtype'
    rw [h1]
    simp_rw [h2]
    refine measure_congr (h.mono fun ω hω => ?_)
    change (ENNReal.ofReal ε < _) = (ENNReal.ofReal ε < _)
    rw [hω]
  simp only [heq]

end EmpiricalProcess
