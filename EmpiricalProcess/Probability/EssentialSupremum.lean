/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Measurable essential least upper bounds of arbitrary families

The order is almost-sure order, with an upper-bound inequality for each fixed
family member. A real measurable upper envelope guarantees finiteness; no
integrability of the envelope and no countability of the original family is
assumed. Countable measurable-union extraction at rational levels constructs
a countable subfamily, retaining an actual family member as an anchor.

This is a measure-theoretic bridge for a well-defined essential-supremum
extension of Bednorz and Latała (2014), *On the boundedness of Bernoulli
processes*, Ann. Math. 180, pp. 1167 and 1176, Theorem 2.5. The essential
supremum constructed here is not an arbitrary uncountable pointwise supremum.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter

variable {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Essential least upper bound in almost-sure order: every fixed family
member is below `S` almost surely, and `S` is below every real AE upper bound.
This is the order certificate used for a well-defined extension of Bednorz–Latała
(2014), Theorem 2.5, p. 1176; it asserts no uncountable common pointwise event. -/
def IsAEEssSup (μ : Measure Ω) (X : τ → Ω → ℝ) (S : Ω → ℝ) : Prop :=
  (∀ t, X t ≤ᵐ[μ] S) ∧ ∀ V : Ω → ℝ, (∀ t, X t ≤ᵐ[μ] V) → S ≤ᵐ[μ] V

/-- Uniqueness up to AE equality of the essential-supremum representative
used in the essential-order formulation of Bednorz–Latała (2014), p. 1176. -/
theorem IsAEEssSup.ae_eq {X : τ → Ω → ℝ} {S T : Ω → ℝ}
    (hS : IsAEEssSup μ X S) (hT : IsAEEssSup μ X T) : S =ᵐ[μ] T := by
  filter_upwards [hS.2 T hT.1, hT.2 S hS.1] with ω hST hTS
  exact le_antisymm hST hTS

/-- AE changes of the representative preserve the essential-order
certificate used for Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem IsAEEssSup.congr {X : τ → Ω → ℝ} {S T : Ω → ℝ}
    (hS : IsAEEssSup μ X S) (hST : S =ᵐ[μ] T) : IsAEEssSup μ X T := by
  constructor
  · intro t
    filter_upwards [hS.1 t, hST] with ω ht hω
    rwa [← hω]
  · intro V hV
    filter_upwards [hS.2 V hV, hST] with ω ht hω
    rwa [← hω]

private theorem exists_countable_level_cover (μ : Measure Ω) [SFinite μ]
    (X : τ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (t0 : τ) :
    ∃ C : Set τ, C.Countable ∧ t0 ∈ C ∧ ∀ t (q : ℚ),
      ∀ᵐ ω ∂μ, (q : ℝ) < X t ω → ∃ s : C, (q : ℝ) < X s ω := by
  classical
  let A : ℚ → τ → Set Ω := fun q t ↦ {ω | (q : ℝ) < X t ω}
  have hD : ∀ q : ℚ, ∃ D ⊆ Set.range (A q), D.Countable ∧
      ∀ s ∈ Set.range (A q), s ≤ᵐ[μ] (⋃₀ D) := by
    intro q
    apply Measure.exists_ae_subset_biUnion_countable μ
    rintro _ ⟨t, rfl⟩
    exact measurableSet_lt measurable_const (hX t)
  choose D hsub hcount hcov using hD
  have hsel : ∀ (q : ℚ) (s : D q), ∃ t : τ, A q t = s := by
    intro q s
    exact hsub q s.2
  choose sel hsel using hsel
  let C : Set τ := insert t0 (⋃ q : ℚ, Set.range (sel q))
  have hC : C.Countable := by
    apply Set.Countable.insert
    apply Set.countable_iUnion
    intro q
    have : Countable (D q) := (hcount q).to_subtype
    exact Set.countable_range (sel q)
  have hmem : ∀ (q : ℚ) (s : D q), sel q s ∈ C := by
    intro q s
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨q, ⟨s, rfl⟩⟩)
  refine ⟨C, hC, Set.mem_insert _ _, fun t q ↦ ?_⟩
  filter_upwards [hcov q (A q t) ⟨t, rfl⟩] with ω hω
  intro ht
  obtain ⟨s, hs, hωs⟩ := hω ht
  refine ⟨⟨sel q ⟨s, hs⟩, hmem q ⟨s, hs⟩⟩, ?_⟩
  change ω ∈ A q (sel q ⟨s, hs⟩)
  rw [hsel q ⟨s, hs⟩]
  exact hωs

/-- A structural real AE upper envelope yields a measurable essential least
upper bound and a DERIVED countable representing subfamily containing `t0`.
The envelope need not be integrable. The original index has no countability or
joint-measurability premise. This local measure-theoretic construction supplies
the well-defined essential-supremum extension of Bednorz–Latała (2014),
pp. 1167 and 1176, Theorem 2.5; it is not a claim about an uncountable pointwise supremum. -/
theorem exists_measurable_isAEEssSup (μ : Measure Ω) [SFinite μ]
    (X : τ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (t0 : τ)
    (U : Ω → ℝ) (hU : Measurable U) (hbound : ∀ t, X t ≤ᵐ[μ] U) :
    ∃ (C : Set τ) (S : Ω → ℝ), C.Countable ∧ t0 ∈ C ∧ Measurable S ∧
      IsAEEssSup μ X S ∧ S =ᵐ[μ] (fun ω ↦ ⨆ t : C, X t ω) ∧ S ≤ᵐ[μ] U := by
  classical
  obtain ⟨C, hC, ht0, hcover⟩ := exists_countable_level_cover μ X hX t0
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  let R : Ω → ℝ := fun ω ↦ ⨆ t : C, X t ω
  have hRm : Measurable R := Measurable.iSup fun t : C ↦ hX t
  have hgood : ∀ᵐ ω ∂μ, ∀ t : C, X t ω ≤ U ω :=
    ae_all_iff.mpr fun t : C ↦ hbound t
  have hupper : ∀ t, X t ≤ᵐ[μ] R := by
    intro t
    filter_upwards [hgood, ae_all_iff.mpr (hcover t)] with ω hω hq
    have hb : BddAbove (Set.range fun s : C ↦ X s ω) := by
      refine ⟨U ω, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hω s
    by_contra h
    obtain ⟨q, hRq, hqt⟩ := exists_rat_btwn (lt_of_not_ge h)
    obtain ⟨s, hqs⟩ := hq q hqt
    exact (not_lt_of_ge (le_ciSup hb s)) (hRq.trans hqs)
  have hleast : ∀ V : Ω → ℝ, (∀ t, X t ≤ᵐ[μ] V) → R ≤ᵐ[μ] V := by
    intro V hV
    filter_upwards [ae_all_iff.mpr (fun t : C ↦ hV t)] with ω hω
    exact ciSup_le hω
  have hR : IsAEEssSup μ X R := ⟨hupper, hleast⟩
  let G : Set Ω := ⋂ t : C, {ω | X t ω ≤ U ω}
  have hGm : MeasurableSet G :=
    MeasurableSet.iInter fun t : C ↦ measurableSet_le (hX t) hU
  have hGa : ∀ᵐ ω ∂μ, ω ∈ G := by
    simpa only [G, Set.mem_iInter, Set.mem_ofPred_eq] using hgood
  let S : Ω → ℝ := G.piecewise R (X t0)
  have hSm : Measurable S := hRm.piecewise hGm (hX t0)
  have hSR : S =ᵐ[μ] R := by
    filter_upwards [hGa] with ω hω
    simp only [S, Set.piecewise, ite_eq_left hω]
  have hS : IsAEEssSup μ X S := hR.congr hSR.symm
  exact ⟨C, S, hC, ht0, hSm, hS, hSR, hS.2 U hbound⟩

end EmpiricalProcess
