/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Preorder.Chain

/-!
# Vapnik–Chervonenkis classes of sets

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.6.1.

A class `C` of subsets of `α` *picks out* `t ⊆ s` from a finite set `s` if `s ∩ c = t` for some
`c ∈ C`; it *shatters* `s` if it picks out every subset of `s`. The *VC-dimension* of `C` is the
supremum of the cardinalities of the finite sets it shatters (p. 200), and `C` is a *VC-class* if
this dimension is finite. The first edition's VC-*index* is the dimension plus one for a nonempty
class (footnote, p. 200); with the convention `vcDim ∅ = 0` the empty class has index `0`.

The book takes the sets of a VC-class to be measurable (p. 200). The notions here are purely
combinatorial, which is more general; theorems that need measurability (from Theorem 2.6.4 on)
assume it separately.

## Main declarations

* `Shatters C s`, `vcDim C : ℕ∞`, `IsVCClass C`.
* `trace C s`: the subsets of `s` picked out by `C`; its cardinality is `Δ_n(C, x₁, …, xₙ)`.
* `card_trace_le_card_shattered`: Lemma 2.6.2 (the number of subsets picked out is at most the
  number of subsets shattered), from Mathlib's `Finset.card_le_card_shatterer`.
* `card_trace_le_sum_choose`, `card_trace_le_succ_pow`: Corollary 2.6.3 (Sauer's lemma) and the
  polynomial bound `(n + 1) ^ V`.
* `isVCClass_of_card_trace_le`: polynomial growth of the trace forces a VC-class; the tool for the
  permanence properties of §2.6.6.
* `vcDim_le_one_of_isChain`: a class linearly ordered by inclusion has dimension at most one (the
  argument of Example 2.6.1 and Lemma 2.6.17).
-/

namespace EmpiricalProcess

open Finset Filter Topology

variable {α β : Type*}

/-! ### Shattering and the VC-dimension -/

/-- `C` shatters the finite set `s`: every subset of `s` is `s ∩ c` for some `c ∈ C`
(van der Vaart and Wellner 2023, p. 199). -/
def Shatters (C : Set (Set α)) (s : Finset α) : Prop :=
  ∀ t ⊆ s, ∃ c ∈ C, (s : Set α) ∩ c = t

/-- The VC-dimension: the supremum of the cardinalities of the finite sets shattered by `C`
(p. 200). It is `0` for the empty class and `⊤` if `C` shatters arbitrarily large sets. -/
noncomputable def vcDim (C : Set (Set α)) : ℕ∞ :=
  ⨆ (s : Finset α) (_ : Shatters C s), (s.card : ℕ∞)

/-- `C` is a VC-class: its VC-dimension is finite (p. 200; see `isVCClass_iff_vcDim_lt_top`).
Unlike the book, the sets of `C` need not be measurable. -/
def IsVCClass (C : Set (Set α)) : Prop :=
  ∃ n : ℕ, ∀ s : Finset α, Shatters C s → s.card ≤ n

variable {C D : Set (Set α)} {s t : Finset α}

theorem Shatters.mono_left (hCD : C ⊆ D) (h : Shatters C s) : Shatters D s := fun t ht => by
  obtain ⟨c, hc, hsc⟩ := h t ht
  exact ⟨c, hCD hc, hsc⟩

theorem Shatters.mono_right (hts : t ⊆ s) (h : Shatters C s) : Shatters C t := by
  intro u hut
  obtain ⟨c, hc, hsc⟩ := h u (hut.trans hts)
  refine ⟨c, hc, ?_⟩
  have hts' : (t : Set α) ⊆ s := by exact_mod_cast hts
  have hut' : (u : Set α) ⊆ t := by exact_mod_cast hut
  apply Set.Subset.antisymm
  · rintro x ⟨hxt, hxc⟩
    rw [← hsc]
    exact ⟨hts' hxt, hxc⟩
  · intro x hx
    have hx' : x ∈ (s : Set α) ∩ c := hsc ▸ hx
    exact ⟨hut' hx, hx'.2⟩

/-- A shattered set lies in some member of the class. -/
theorem Shatters.exists_superset (h : Shatters C s) : ∃ c ∈ C, (s : Set α) ⊆ c := by
  obtain ⟨c, hc, hsc⟩ := h s Subset.rfl
  exact ⟨c, hc, Set.inter_eq_left.1 hsc⟩

theorem Shatters.nonempty (h : Shatters C s) : C.Nonempty :=
  let ⟨c, hc, _⟩ := h.exists_superset; ⟨c, hc⟩

theorem shatters_empty_iff : Shatters C ∅ ↔ C.Nonempty := by
  refine ⟨Shatters.nonempty, fun ⟨c, hc⟩ t ht => ⟨c, hc, ?_⟩⟩
  rw [Finset.subset_empty.1 ht]
  simp

theorem card_le_vcDim (h : Shatters C s) : (s.card : ℕ∞) ≤ vcDim C :=
  le_iSup₂ (f := fun (s : Finset α) (_ : Shatters C s) => (s.card : ℕ∞)) s h

theorem vcDim_le_iff {n : ℕ∞} : vcDim C ≤ n ↔ ∀ s : Finset α, Shatters C s → (s.card : ℕ∞) ≤ n :=
  iSup₂_le_iff

theorem vcDim_mono (hCD : C ⊆ D) : vcDim C ≤ vcDim D :=
  vcDim_le_iff.2 fun _ hs => card_le_vcDim (hs.mono_left hCD)

theorem IsVCClass.mono (h : IsVCClass D) (hCD : C ⊆ D) : IsVCClass C := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun s hs => hn s (hs.mono_left hCD)⟩

theorem isVCClass_iff_vcDim_lt_top : IsVCClass C ↔ vcDim C < ⊤ := by
  constructor
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (vcDim_le_iff.2 fun s hs => by exact_mod_cast hn s hs)
      (ENat.natCast_lt_top n)
  · intro h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h.ne
    refine ⟨m, fun s hs => ?_⟩
    have := card_le_vcDim hs
    rw [← hm] at this
    exact_mod_cast this

/-- The form of a VC-class used in the first edition: for some `n`, no set of `n` points is
shattered. -/
theorem isVCClass_iff_exists_not_shatters :
    IsVCClass C ↔ ∃ n : ℕ, ∀ s : Finset α, s.card = n → ¬ Shatters C s := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, fun s hs hsh => ?_⟩
    have := hn s hsh
    omega
  · rintro ⟨n, hn⟩
    refine ⟨n, fun s hs => ?_⟩
    by_contra hlt
    obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq (s := s) (n := n) (by omega)
    exact hn u hu (hs.mono_right hus)

theorem IsVCClass.of_vcDim_le {n : ℕ} (h : vcDim C ≤ n) : IsVCClass C :=
  isVCClass_iff_vcDim_lt_top.2 (lt_of_le_of_lt h (ENat.natCast_lt_top n))

/-- To bound the dimension by `n` it suffices that no set of `n + 1` points is shattered. -/
theorem vcDim_le_of_not_shatters {n : ℕ} (h : ∀ s : Finset α, s.card = n + 1 → ¬ Shatters C s) :
    vcDim C ≤ n := by
  refine vcDim_le_iff.2 fun s hs => ?_
  by_contra hlt
  have hlt' : n + 1 ≤ s.card := by
    have : (n : ℕ∞) < s.card := lt_of_not_ge hlt
    exact_mod_cast this
  obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq hlt'
  exact h u hu (hs.mono_right hus)

/-! ### The trace on a finite set (Lemma 2.6.2, Corollary 2.6.3) -/

open Classical in
/-- The subsets of `s` picked out by `C`. Its cardinality is `Δ_n(C, x₁, …, xₙ)` of p. 200. -/
noncomputable def trace (C : Set (Set α)) (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun t => ∃ c ∈ C, (s : Set α) ∩ c = t

theorem mem_trace : t ∈ trace C s ↔ t ⊆ s ∧ ∃ c ∈ C, (s : Set α) ∩ c = t := by
  classical
  simp [trace]

/-- The points of `s` lying in `c ∈ C` form an element of the trace. -/
theorem filter_mem_trace {c : Set α} [DecidablePred (· ∈ c)] (hc : c ∈ C) :
    s.filter (· ∈ c) ∈ trace C s := by
  refine mem_trace.2 ⟨filter_subset _ _, c, hc, ?_⟩
  ext x
  simp

theorem shatters_iff_trace_eq : Shatters C s ↔ trace C s = s.powerset := by
  constructor
  · intro h
    ext t
    rw [mem_trace, mem_powerset]
    exact ⟨And.left, fun ht => ⟨ht, h t ht⟩⟩
  · intro h t ht
    have : t ∈ trace C s := by rw [h]; exact mem_powerset.2 ht
    exact (mem_trace.1 this).2

theorem card_trace_le_two_pow : (trace C s).card ≤ 2 ^ s.card := by
  classical
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

theorem Shatters.card_trace (h : Shatters C s) : (trace C s).card = 2 ^ s.card := by
  rw [shatters_iff_trace_eq.1 h, card_powerset]

/-- The finite family `trace C s` shatters (in Mathlib's sense) only subsets of `s` shattered by
`C`. -/
theorem shatterer_trace_subset [DecidableEq α] [DecidablePred (Shatters C)] :
    (trace C s).shatterer ⊆ s.powerset.filter (Shatters C) := by
  intro u hu
  rw [mem_shatterer] at hu
  have hus : u ⊆ s := by
    obtain ⟨w, hw, huw⟩ := hu.exists_superset
    exact huw.trans (mem_trace.1 hw).1
  refine mem_filter.2 ⟨mem_powerset.2 hus, fun v hvu => ?_⟩
  obtain ⟨w, hw, huw⟩ := hu hvu
  obtain ⟨-, c, hc, hsc⟩ := mem_trace.1 hw
  refine ⟨c, hc, ?_⟩
  have hus' : (u : Set α) ⊆ s := by exact_mod_cast hus
  calc (u : Set α) ∩ c = (u : Set α) ∩ ((s : Set α) ∩ c) := by
        rw [← Set.inter_assoc, Set.inter_eq_left.2 hus']
    _ = ((u ∩ w : Finset α) : Set α) := by rw [hsc, coe_inter]
    _ = v := by rw [huw]

/-- **Lemma 2.6.2.** The number of subsets of `s` picked out by `C` is at most the number of
subsets of `s` shattered by `C`. -/
theorem card_trace_le_card_shattered [DecidablePred (Shatters C)] :
    (trace C s).card ≤ (s.powerset.filter (Shatters C)).card := by
  classical
  exact (card_le_card_shatterer _).trans (card_le_card shatterer_trace_subset)

/-- **Corollary 2.6.3 (Sauer's lemma).** If `C` shatters no set of more than `d` points, it picks
out at most `∑_{k ≤ d} (n choose k)` subsets of a set of `n` points. -/
theorem card_trace_le_sum_choose {d : ℕ} (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d) :
    (trace C s).card ≤ ∑ k ∈ range (d + 1), s.card.choose k := by
  classical
  refine card_trace_le_card_shattered.trans ?_
  calc (s.powerset.filter (Shatters C)).card
      ≤ ((range (d + 1)).biUnion fun k => s.powersetCard k).card := by
        refine card_le_card fun u hu => ?_
        obtain ⟨hus, hsh⟩ := mem_filter.1 hu
        refine mem_biUnion.2 ⟨u.card, mem_range.2 (Nat.lt_succ_of_le (hd u hsh)), ?_⟩
        exact mem_powersetCard.2 ⟨mem_powerset.1 hus, rfl⟩
    _ ≤ ∑ k ∈ range (d + 1), (s.powersetCard k).card := card_biUnion_le
    _ = ∑ k ∈ range (d + 1), s.card.choose k := by simp_rw [card_powersetCard]

/-- `∑_{k ≤ d} (n choose k) ≤ (n + 1) ^ d`. -/
theorem sum_choose_le_succ_pow (n d : ℕ) : ∑ k ∈ range (d + 1), n.choose k ≤ (n + 1) ^ d := by
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
  calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
    _ ≤ n ^ k * 1 ^ (d - k) * d.choose k := by
        rw [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hkd)

/-- Polynomial growth of the trace of a VC-class (Corollary 2.6.3). -/
theorem card_trace_le_succ_pow {d : ℕ} (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d) :
    (trace C s).card ≤ (s.card + 1) ^ d :=
  (card_trace_le_sum_choose hd).trans (sum_choose_le_succ_pow _ _)

theorem IsVCClass.exists_card_trace_le (h : IsVCClass C) :
    ∃ d : ℕ, ∀ s : Finset α, (trace C s).card ≤ (s.card + 1) ^ d := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun s => card_trace_le_succ_pow hd⟩

/-- For every `k` there is `n` with `(n + 1) ^ k < 2 ^ n`. -/
theorem exists_succ_pow_lt_two_pow (k : ℕ) : ∃ n : ℕ, (n + 1) ^ k < 2 ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨n, ?_⟩
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn
  have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [div_lt_iff₀ h2, pow_succ] at hn
  have : ((n + 1 : ℕ) : ℝ) ^ k < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- A class whose trace grows at most polynomially is a VC-class. -/
theorem isVCClass_of_card_trace_le {k : ℕ}
    (h : ∀ s : Finset α, (trace C s).card ≤ (s.card + 1) ^ k) :
    IsVCClass C := by
  obtain ⟨n, hn⟩ := exists_succ_pow_lt_two_pow k
  refine isVCClass_iff_exists_not_shatters.2 ⟨n, fun s hs hsh => ?_⟩
  have := h s
  rw [hsh.card_trace, hs] at this
  omega

/-! ### Classes linearly ordered by inclusion -/

/-- A class linearly ordered by inclusion shatters no two-point set (the argument of Example
2.6.1 and of Lemma 2.6.17). -/
theorem card_le_one_of_isChain (hC : IsChain (· ⊆ ·) C) (hs : Shatters C s) : s.card ≤ 1 := by
  by_contra hlt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (lt_of_not_ge hlt)
  obtain ⟨c₁, hc₁, h₁⟩ := hs {a} (singleton_subset_iff.2 ha)
  obtain ⟨c₂, hc₂, h₂⟩ := hs {b} (singleton_subset_iff.2 hb)
  have ha₁ : a ∈ c₁ := by
    have : a ∈ (s : Set α) ∩ c₁ := by rw [h₁]; simp
    exact this.2
  have hb₂ : b ∈ c₂ := by
    have : b ∈ (s : Set α) ∩ c₂ := by rw [h₂]; simp
    exact this.2
  rcases hC.total hc₁ hc₂ with h | h
  · have : a ∈ (s : Set α) ∩ c₂ := ⟨ha, h ha₁⟩
    rw [h₂] at this
    exact hab (by simpa using this : a = b)
  · have : b ∈ (s : Set α) ∩ c₁ := ⟨hb, h hb₂⟩
    rw [h₁] at this
    exact hab (by simpa using this : b = a).symm

theorem vcDim_le_one_of_isChain (hC : IsChain (· ⊆ ·) C) : vcDim C ≤ 1 :=
  vcDim_le_iff.2 fun _ hs => by exact_mod_cast card_le_one_of_isChain hC hs

theorem isVCClass_of_isChain (hC : IsChain (· ⊆ ·) C) : IsVCClass C :=
  ⟨1, fun _ hs => card_le_one_of_isChain hC hs⟩

end EmpiricalProcess
