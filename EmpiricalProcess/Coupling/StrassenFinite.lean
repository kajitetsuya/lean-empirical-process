/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# A fractional marriage theorem with defect

This file proves the finite, combinatorial step of Strassen's theorem: a real-weighted form of
Hall's marriage theorem with a defect `ε`, in the approximate form needed later.

Let `ι` and `κ` be finite sets, `R ⊆ ι × κ` a relation, `a i ≥ 0` the supplies and
`b j ≥ 0` the capacities. Suppose that for every `I ⊆ ι`,
`∑_{i ∈ I} a i ≤ ∑_{j ∈ R(I)} b j + ε`, where `R(I) = {j : ∃ i ∈ I, R i j}`. Then for every
`η > 0` there is a nonnegative array `g` supported on `R` with row sums at most `a`, column
sums at most `b` and total mass at least `∑ a − ε − η`
(`exists_subflow_of_hall`).

This is the supply–demand theorem of D. Gale (1957), A theorem on flows in networks, *Pacific
J. Math.* 7, 1073–1082, in the approximate form; the approximation `η` costs nothing in its
use below, where a limit is taken anyway. The proof scales the weights by a large integer `N`,
replaces each `i` by `⌊N a i⌋` copies and each `j` by `⌊N b j⌋` copies, adds
`⌈N ε⌉ + |κ|` dummy columns adjacent to every row, and applies Hall's marriage theorem
(`Finset.all_card_le_biUnion_card_iff_exists_injective`) to the resulting bipartite graph.
-/

namespace EmpiricalProcess
namespace StrassenProof

open Finset

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] in
/-- In the sigma type `Σ i, Fin (F i)`, the fibre of `Sigma.fst` over `i` has `F i`
elements. -/
lemma card_filter_sigma_fst_eq {F : ι → ℕ} [Fintype (Σ i, Fin (F i))] (i : ι) :
    #(univ.filter fun x : (Σ i, Fin (F i)) => x.1 = i) = F i := by
  have : (univ.filter fun x : (Σ i, Fin (F i)) => x.1 = i) =
      ({i} : Finset ι).sigma fun _ => univ := by
    ext ⟨i', k⟩; simp
  rw [this, card_sigma]; simp

/-- **Fractional marriage theorem with defect, approximate form** (cf. Gale (1957), the
supply–demand theorem). Let `R` be a relation between the finite sets `ι` and `κ`, let
`a i ≥ 0`, `b j ≥ 0`, and suppose `∑_{i ∈ I} a i ≤ ∑_{j ∈ R(I)} b j + ε` for every `I ⊆ ι`,
with `R(I) = {j : ∃ i ∈ I, R i j}`. Then for every `η > 0` there is `g ≥ 0` vanishing off
`R`, with row sums `∑_j g i j ≤ a i`, column sums `∑_i g i j ≤ b j`, and total mass
`∑_{i, j} g i j ≥ ∑_i a i − ε − η`. -/
theorem exists_subflow_of_hall (R : ι → κ → Prop) [DecidableRel R] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {ε : ℝ}
    (hR : ∀ I : Finset ι, ∑ i ∈ I, a i ≤
      ∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), b j + ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ι → κ → ℝ, (∀ i j, 0 ≤ g i j) ∧ (∀ i j, g i j ≠ 0 → R i j) ∧
      (∀ i, ∑ j, g i j ≤ a i) ∧ (∀ j, ∑ i, g i j ≤ b j) ∧
      ∑ i, a i - ε - η ≤ ∑ i, ∑ j, g i j := by
  classical
  have hε : 0 ≤ ε := by simpa using hR ∅
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card ι + Fintype.card κ + 1 : ℝ) / η)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set A : ι → ℕ := fun i => ⌊(N : ℝ) * a i⌋₊ with hA
  set B : κ → ℕ := fun j => ⌊(N : ℝ) * b j⌋₊ with hB
  set D : ℕ := ⌈(N : ℝ) * ε⌉₊ + Fintype.card κ with hD
  let nbr : ι → Finset κ := fun i => univ.filter (R i)
  have hnbr : ∀ I : Finset ι, I.biUnion nbr = univ.filter (fun j => ∃ i ∈ I, R i j) := by
    intro I; ext j; simp [nbr]
  let inlE : (Σ j, Fin (B j)) ↪ ((Σ j, Fin (B j)) ⊕ Fin D) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : Fin D ↪ ((Σ j, Fin (B j)) ⊕ Fin D) := ⟨Sum.inr, Sum.inr_injective⟩
  let t : (Σ i, Fin (A i)) → Finset ((Σ j, Fin (B j)) ⊕ Fin D) := fun x =>
    ((nbr x.1).sigma fun j => (univ : Finset (Fin (B j)))).map inlE ∪ univ.map inrE
  -- Hall's condition for the replicated graph.
  have hall : ∀ S : Finset (Σ i, Fin (A i)), #S ≤ #(S.biUnion t) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    set I := S.image Sigma.fst with hI
    have h1 : #S ≤ ∑ i ∈ I, A i := by
      calc #S ≤ #(I.sigma fun i => (univ : Finset (Fin (A i)))) := by
            refine card_le_card fun x hx => ?_
            simp only [mem_sigma, mem_univ, and_true, hI, mem_image]
            exact ⟨x, hx, rfl⟩
        _ = ∑ i ∈ I, A i := by simp [card_sigma]
    have hsub : ((I.biUnion nbr).sigma fun j => (univ : Finset (Fin (B j)))).map inlE ∪
        univ.map inrE ⊆ S.biUnion t := by
      intro p hp
      rw [mem_biUnion]
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
        obtain ⟨hq1, -⟩ := mem_sigma.1 hq
        obtain ⟨i, hi, hiq⟩ := mem_biUnion.1 hq1
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        refine ⟨x, hx, mem_union_left _ (mem_map.2 ⟨q, mem_sigma.2 ⟨hiq, mem_univ _⟩, rfl⟩)⟩
      · exact ⟨x0, hx0, mem_union_right _ hp⟩
    have h2 : #(((I.biUnion nbr).sigma fun j => (univ : Finset (Fin (B j)))).map inlE ∪
        univ.map inrE) = ∑ j ∈ I.biUnion nbr, B j + D := by
      rw [card_union_of_disjoint, card_map, card_sigma, card_map]
      · simp
      · rw [disjoint_left]
        intro p hp hp'
        obtain ⟨q, -, rfl⟩ := mem_map.1 hp
        obtain ⟨r, -, hr⟩ := mem_map.1 hp'
        exact Sum.inr_ne_inl hr
    have h3 : ∑ i ∈ I, A i ≤ ∑ j ∈ I.biUnion nbr, B j + D := by
      have key : (∑ i ∈ I, (A i : ℝ)) ≤ ∑ j ∈ I.biUnion nbr, (B j : ℝ) + (D : ℝ) := by
        have e1 : ∑ i ∈ I, (A i : ℝ) ≤ N * ∑ i ∈ I, a i := by
          rw [mul_sum]
          exact sum_le_sum fun i _ => Nat.floor_le (mul_nonneg hNpos.le (ha i))
        have e2 : (N : ℝ) * ∑ j ∈ I.biUnion nbr, b j ≤
            ∑ j ∈ I.biUnion nbr, (B j : ℝ) + Fintype.card κ := by
          rw [mul_sum]
          calc ∑ j ∈ I.biUnion nbr, (N : ℝ) * b j
              ≤ ∑ j ∈ I.biUnion nbr, ((B j : ℝ) + 1) :=
                sum_le_sum fun j _ => (Nat.lt_floor_add_one _).le
            _ = ∑ j ∈ I.biUnion nbr, (B j : ℝ) + #(I.biUnion nbr) := by
                rw [sum_add_distrib]; simp
            _ ≤ ∑ j ∈ I.biUnion nbr, (B j : ℝ) + Fintype.card κ := by
                gcongr; exact_mod_cast card_le_univ _
        have e3 : (N : ℝ) * ε ≤ ⌈(N : ℝ) * ε⌉₊ := Nat.le_ceil _
        have e4 := hR I
        rw [← hnbr] at e4
        have e5 : (N : ℝ) * ∑ i ∈ I, a i ≤ N * (∑ j ∈ I.biUnion nbr, b j + ε) :=
          mul_le_mul_of_nonneg_left e4 hNpos.le
        simp only [hD, Nat.cast_add]
        nlinarith
      exact_mod_cast key
    rw [← h2] at h3
    exact h1.trans (h3.trans (card_le_card hsub))
  obtain ⟨φ, hφinj, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let col : ((Σ j, Fin (B j)) ⊕ Fin D) → Option κ := Sum.elim (fun p => some p.1) fun _ => none
  let h : (Σ i, Fin (A i)) → Option κ := fun x => col (φ x)
  let cnt : ι → κ → ℕ := fun i j => #(univ.filter fun x : (Σ i, Fin (A i)) =>
    x.1 = i ∧ h x = some j)
  refine ⟨fun i j => (cnt i j : ℝ) / N, fun i j => by positivity, ?_, ?_, ?_, ?_⟩
  · -- support
    intro i j hij
    have hne : (univ.filter fun x : (Σ i, Fin (A i)) => x.1 = i ∧ h x = some j).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro he
      apply hij
      simp only [cnt, he, card_empty, Nat.cast_zero, zero_div]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨rfl, hxj⟩ := (mem_filter.1 hx).2
    have hmem := hφt x
    simp only [h, col] at hxj
    rcases hφx : φ x with p | r
    · rw [hφx] at hxj hmem
      simp only [Sum.elim_inl, Option.some.injEq] at hxj
      subst hxj
      rcases mem_union.1 hmem with hm | hm
      · obtain ⟨q, hq, hqp⟩ := mem_map.1 hm
        have : q = p := Sum.inl_injective hqp
        subst this
        exact (mem_filter.1 (mem_sigma.1 hq).1).2
      · obtain ⟨r, -, hr⟩ := mem_map.1 hm
        exact absurd hr Sum.inr_ne_inl
    · rw [hφx] at hxj
      simp at hxj
  · -- row sums
    intro i
    have hfib : #(univ.filter fun x : (Σ i, Fin (A i)) => x.1 = i) =
        ∑ o : Option κ, #((univ.filter fun x : (Σ i, Fin (A i)) => x.1 = i).filter
          fun x => h x = o) :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))
    rw [Fintype.sum_option, card_filter_sigma_fst_eq] at hfib
    have hle : ∑ j, cnt i j ≤ A i := by
      rw [hfib]
      refine le_add_left (le_of_eq (sum_congr rfl fun j _ => ?_))
      simp only [cnt, filter_filter]
    rw [← sum_div, div_le_iff₀ hNpos]
    calc ∑ j, (cnt i j : ℝ) ≤ A i := by exact_mod_cast hle
      _ ≤ a i * N := by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hNpos.le (ha i))
  · -- column sums
    intro j
    have hcol : ∑ i, cnt i j = #(univ.filter fun x : (Σ i, Fin (A i)) => h x = some j) := by
      rw [card_eq_sum_card_fiberwise (f := Sigma.fst) (t := univ)
        (fun _ _ => mem_coe.2 (mem_univ _))]
      refine sum_congr rfl fun i _ => ?_
      simp only [cnt, filter_filter]
      congr 1; ext x; simp [and_comm]
    have hle : ∑ i, cnt i j ≤ B j := by
      rw [hcol]
      have himg : ∀ x ∈ (univ.filter fun x : (Σ i, Fin (A i)) => h x = some j),
          φ x ∈ ((univ.filter fun p : (Σ j, Fin (B j)) => p.1 = j).map inlE) := by
        intro x hx
        have hx' := (mem_filter.1 hx).2
        simp only [h, col] at hx'
        rcases hφx : φ x with p | r
        · rw [hφx] at hx'
          simp only [Sum.elim_inl, Option.some.injEq] at hx'
          exact mem_map.2 ⟨p, mem_filter.2 ⟨mem_univ _, hx'⟩, rfl⟩
        · rw [hφx] at hx'; simp at hx'
      calc #(univ.filter fun x : (Σ i, Fin (A i)) => h x = some j)
          ≤ #((univ.filter fun p : (Σ j, Fin (B j)) => p.1 = j).map inlE) :=
            card_le_card_of_injOn φ (fun x hx => himg x hx) hφinj.injOn
        _ = B j := by rw [card_map, card_filter_sigma_fst_eq]
    rw [← sum_div, div_le_iff₀ hNpos]
    calc ∑ i, (cnt i j : ℝ) ≤ B j := by exact_mod_cast hle
      _ ≤ b j * N := by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hNpos.le (hb j))
  · -- total mass
    have htot : #(univ : Finset (Σ i, Fin (A i))) =
        #(univ.filter fun x : (Σ i, Fin (A i)) => h x = none) + ∑ i, ∑ j, cnt i j := by
      rw [card_eq_sum_card_fiberwise (f := h) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)),
        Fintype.sum_option, sum_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [card_eq_sum_card_fiberwise (f := Sigma.fst) (t := univ)
        (fun _ _ => mem_coe.2 (mem_univ _))]
      refine sum_congr rfl fun i _ => ?_
      simp only [cnt, filter_filter]
      congr 1; ext x; simp [and_comm]
    have hnone : #(univ.filter fun x : (Σ i, Fin (A i)) => h x = none) ≤ D := by
      have himg : ∀ x ∈ (univ.filter fun x : (Σ i, Fin (A i)) => h x = none),
          φ x ∈ (univ : Finset (Fin D)).map inrE := by
        intro x hx
        have hx' := (mem_filter.1 hx).2
        simp only [h, col] at hx'
        rcases hφx : φ x with p | r
        · rw [hφx] at hx'; simp at hx'
        · exact mem_map.2 ⟨r, mem_univ _, rfl⟩
      calc #(univ.filter fun x : (Σ i, Fin (A i)) => h x = none)
          ≤ #((univ : Finset (Fin D)).map inrE) :=
            card_le_card_of_injOn φ (fun x hx => himg x hx) hφinj.injOn
        _ = D := by simp
    have hcardL : #(univ : Finset (Σ i, Fin (A i))) = ∑ i, A i := by
      rw [card_univ, Fintype.card_sigma]; simp
    -- real arithmetic
    have hsumA : (N : ℝ) * ∑ i, a i - Fintype.card ι ≤ ∑ i, (A i : ℝ) := by
      rw [mul_sum]
      have : ∑ i, ((N : ℝ) * a i - 1) ≤ ∑ i, (A i : ℝ) :=
        sum_le_sum fun i _ => by linarith [Nat.lt_floor_add_one ((N : ℝ) * a i)]
      simpa [sum_sub_distrib] using this
    have hDle : (D : ℝ) ≤ N * ε + 1 + Fintype.card κ := by
      simp only [hD, Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (mul_nonneg hNpos.le hε)]
    have hcnt : (∑ i, (A i : ℝ)) ≤ D + ∑ i, ∑ j, (cnt i j : ℝ) := by
      have := htot
      rw [hcardL] at this
      have h' : ∑ i, A i ≤ D + ∑ i, ∑ j, cnt i j := by omega
      exact_mod_cast h'
    have hgoal : (∑ i, ∑ j, (cnt i j : ℝ) / N) = (∑ i, ∑ j, (cnt i j : ℝ)) / N := by
      rw [sum_div]; exact sum_congr rfl fun i _ => (sum_div _ _ _).symm
    rw [hgoal, le_div_iff₀ hNpos]
    have hNη : (Fintype.card ι + Fintype.card κ + 1 : ℝ) < N * η := by
      rwa [div_lt_iff₀ hη] at hN
    nlinarith

end Finite

end StrassenProof
end EmpiricalProcess
