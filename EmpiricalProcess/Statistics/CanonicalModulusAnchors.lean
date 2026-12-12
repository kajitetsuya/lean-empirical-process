/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Uniform

/-!
# Actual finite anchors for canonical moduli

A finite cover in a dominating distance controls a canonical modulus through
pairs chosen from the actual canonical-radius set. This deterministic step
extends the modulus arguments for Theorem 2.8.2 of van der Vaart and Wellner
(2023), pp. 259–261. It is not a comparison of the two pair sets from a
one-sided distance inequality. Choices depend only on the cover and radii.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem exists_close_pair_anchors {T C : Type*} (S : Finset C)
    (cell : C → Set T) (d ρ : T → T → ℝ≥0∞) (ε δ : ℝ≥0∞)
    (hcover : ∀ t, ∃ c ∈ S, t ∈ cell c)
    (hdiam : ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d s t < ε) :
    ∃ A : Finset (T × T), A.card ≤ S.card ^ 2 ∧
      (∀ p ∈ A, ρ p.1 p.2 < δ) ∧
      ∀ s t, ρ s t < δ → ∃ p ∈ A, d s p.1 < ε ∧ d t p.2 < ε := by
  classical
  let W : (C × C) → Set (T × T) := fun c =>
    {p | p.1 ∈ cell c.1 ∧ p.2 ∈ cell c.2 ∧ ρ p.1 p.2 < δ}
  let K : Finset (C × C) := (S.product S).filter fun c => (W c).Nonempty
  have hK : ∀ c : K, (W c.1).Nonempty := fun c => (Finset.mem_filter.1 c.2).2
  let a : K → T × T := fun c => (hK c).some
  have ha : ∀ c : K, a c ∈ W c.1 := fun c => (hK c).some_mem
  let A : Finset (T × T) := K.attach.image a
  refine ⟨A, ?_, ?_, fun s t hst => ?_⟩
  · calc A.card ≤ K.attach.card := Finset.card_image_le
      _ = K.card := by simp
      _ ≤ (S.product S).card := Finset.card_filter_le _ _
      _ = S.card ^ 2 := (Finset.card_product S S).trans (pow_two S.card).symm
  · intro p hp
    obtain ⟨c, _hc, rfl⟩ := Finset.mem_image.1 hp
    exact (ha c).2.2
  · obtain ⟨c, hc, hsc⟩ := hcover s
    obtain ⟨b, hb, htb⟩ := hcover t
    have hcb : (c, b) ∈ K := Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hc, hb⟩, ⟨(s, t), hsc, htb, hst⟩⟩
    let k : K := ⟨(c, b), hcb⟩
    refine ⟨a k, Finset.mem_image.2 ⟨k, Finset.mem_attach _ _, rfl⟩, ?_, ?_⟩
    · exact hdiam c hc s hsc (a k).1 (ha k).1
    · exact hdiam b hb t htb (a k).2 (ha k).2.1

private theorem lInfModulus_le_two_mul_add_anchor {T : Type*} (A : Finset (T × T))
    (d ρ : T → T → ℝ≥0∞) (ε δ : ℝ≥0∞)
    (hanchor : ∀ s t, ρ s t < δ → ∃ p ∈ A, d s p.1 < ε ∧ d t p.2 < ε)
    (z : LInf T) : lInfModulus ρ δ z ≤ 2 * lInfModulus d ε z +
      ⨆ p ∈ A, ENNReal.ofReal |z p.1 - z p.2| := by
  refine iSup₂_le fun s t => iSup_le fun hst => ?_
  obtain ⟨p, hp, hs, ht⟩ := hanchor s t hst
  have h1 : ENNReal.ofReal |z s - z p.1| ≤ lInfModulus d ε z :=
    le_iSup₂_of_le s p.1 (le_iSup_of_le hs le_rfl)
  have h2 : ENNReal.ofReal |z t - z p.2| ≤ lInfModulus d ε z :=
    le_iSup₂_of_le t p.2 (le_iSup_of_le ht le_rfl)
  have h3 : ENNReal.ofReal |z p.1 - z p.2| ≤
      ⨆ q ∈ A, ENNReal.ofReal |z q.1 - z q.2| := le_iSup₂_of_le p hp le_rfl
  have htri : |z s - z t| ≤ |z s - z p.1| + |z p.1 - z p.2| + |z t - z p.2| := by
    have ht1 := abs_sub_le (z s) (z p.1) (z t)
    have ht2 := abs_sub_le (z p.1) (z p.2) (z t)
    rw [abs_sub_comm (z p.2) (z t)] at ht2
    linarith
  calc ENNReal.ofReal |z s - z t| ≤
        ENNReal.ofReal (|z s - z p.1| + |z p.1 - z p.2| + |z t - z p.2|) :=
      ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |z s - z p.1| + ENNReal.ofReal |z p.1 - z p.2| +
        ENNReal.ofReal |z t - z p.2| := by
      rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ ≤ lInfModulus d ε z + (⨆ q ∈ A, ENNReal.ofReal |z q.1 - z q.2|) +
        lInfModulus d ε z := add_le_add (add_le_add h1 h3) h2
    _ = 2 * lInfModulus d ε z + (⨆ q ∈ A, ENNReal.ofReal |z q.1 - z q.2|) := by
      rw [two_mul]
      ac_rfl

/-- A deterministic actual-pair anchor transfer for the canonical-modulus step
in Theorem 2.8.2 (van der Vaart and Wellner (2023), pp. 259–261). A finite cell
cover of d-diameter below epsilon yields at most card(S)^2 anchors, all lying
in the ACTUAL rho<delta set. The literal canonical modulus is bounded by twice
the d-modulus and the finite anchor maximum. This is an additional finite-cover
implication, not the invalid direct modulus comparison from rho≤d. Empty cells,
index sets and pair sets need no artificial anchor or nonemptiness hypothesis.
The anchors are fixed independently of the observed path. -/
theorem exists_finite_anchor_modulus_le {T C : Type*} (S : Finset C)
    (cell : C → Set T) (d ρ : T → T → ℝ≥0∞) (ε δ : ℝ≥0∞)
    (hcover : ∀ t, ∃ c ∈ S, t ∈ cell c)
    (hdiam : ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d s t < ε) :
    ∃ A : Finset (T × T), A.card ≤ S.card ^ 2 ∧
      (∀ p ∈ A, ρ p.1 p.2 < δ) ∧
      (∀ s t, ρ s t < δ → ∃ p ∈ A, d s p.1 < ε ∧ d t p.2 < ε) ∧ ∀ z : LInf T,
        lInfModulus ρ δ z ≤ 2 * lInfModulus d ε z +
          ⨆ p ∈ A, ENNReal.ofReal |z p.1 - z p.2| := by
  obtain ⟨A, hcard, hclose, hA⟩ := exists_close_pair_anchors S cell d ρ ε δ hcover hdiam
  exact ⟨A, hcard, hclose, hA, lInfModulus_le_two_mul_add_anchor A d ρ ε δ hA⟩

end EmpiricalProcess
