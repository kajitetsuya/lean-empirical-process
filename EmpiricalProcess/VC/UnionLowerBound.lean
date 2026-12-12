/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.KFold

/-!
# Lower bounds on the VC-dimension of k-fold unions

The k-fold union `kUnion C k` of a class of VC-dimension at most `d` has VC-dimension at most
`2 d k log₂ (3 k)` (`vcDim_kUnion_le`). This file records how far this can be from the truth from
below.

## Main results

Fully proved:

* `card_le_of_shatters_kUnion_of_le_one`, `vcDim_kUnion_le_of_vcDim_le_one`: if `vcDim C ≤ 1`,
  then `vcDim (kUnion C k) ≤ k` (Eisenstat and Angluin 2006, §6, p. 5).
* `exists_shatters_kUnion_mul`: for all `d` and `k` there is a class shattering no set of more than
  `d` points whose k-fold union shatters a set of `d k` points (Eisenstat and Angluin 2006, §6,
  p. 5); with `d = 1` this shows that the previous bound is attained.
* `kUnion_taggedUnion`, `card_le_of_shatters_taggedUnion`, `Shatters.taggedUnion`: the tagged
  `ℓ`-fold union multiplies both the dimension of a class and that of its k-fold union by `ℓ`
  (Eisenstat and Angluin 2006, Lemma 4, p. 3).
* `card_le_of_shatters_of_inter`: a class in which two distinct members never share more than `m`
  points shatters no set of more than `m + 1` points (Lemma 3, p. 3, with `m = 4`).
* `shatters_kUnion_univ_of_covering`: a class with Properties 1 and 2 of Eisenstat
  and Angluin on `n 2ⁿ` points has a `k`-fold union shattering all of them for `k ≥ 3 · 2ⁿ`
  (Lemma 2, pp. 2–3).

From an explicit hypothesis:

* `exists_shatters_kUnion_ge_mul_log` (Eisenstat and Angluin 2006, Theorem 1, p. 1): there is
  `c > 0` such that for all `d ≥ 5` and `k ≥ 1` some class shattering no set of more than `d`
  points has a k-fold union shattering a set of at least `c d k log₂ k` points. It assumes
  `UnionCoveringDesignsExist`: for all large `n`, some class on `n 2ⁿ` points has Properties 1–3
  of Eisenstat and Angluin (§4, p. 2). The paper proves this by a random construction (§5,
  pp. 4–5), which is carried out by counting in `EmpiricalProcess.Literature.EisenstatAngluinDesign`
  (`unionCoveringDesignsExist`); the unconditional theorem is `exists_shatters_kUnion_ge_mul_logb`
  there. With the upper bound `vcDim_kUnion_le` this shows that the order `d k log k` is
  attained.

## The construction

Let `X` have `n 2ⁿ` points. Eisenstat and Angluin (2006, §4, p. 2) ask for a class `C` on `X` with

1. every set of at most one point is in `C`;
2. for `b = 1, …, ⌈log₂ n⌉`, every `S ⊆ X` with `|S| > n 2^{n-b}` contains some `c ∈ C` with
   `|c| ≥ n / b`;
3. no two distinct members of `C` share `5` or more points.

Property 3 bounds the dimension of `C` by `5` (Lemma 3). Under Properties 1 and 2 the greedy
algorithm writes every `S ⊆ X` as a union of at most `3 · 2ⁿ` members (Lemma 2); here it is run
in phases `b = 1, …, ⌈log₂ n⌉`, phase `b` taking members of size at least `n / b` while more than
`n 2^{n-b}` points remain, and at most `b 2^{n-b}` of them, after which at most
`n 2^{n-⌈log₂ n⌉} ≤ 2ⁿ` points remain, covered by singletons; the count is
`∑_b b 2^{n-b} + 2ⁿ ≤ 3 · 2ⁿ` (`sum_Icc_mul_two_pow_le`), the paper's bound. This phase-by-phase
cover is a different proof of the same Lemma 2: the paper takes a member of maximal cardinality at
each step and counts with a marginal-cost function `f` and its partial sums `F`. Tagging `⌊d/5⌋`
copies (Lemma 4) gives dimension at most `d`.

## References

D. Eisenstat and D. Angluin (2006), *The VC dimension of k-fold union*, Technical Report
YALEU/DCS/TR-1360, Yale University (June 2006, revised October 2006); Inform. Process. Lett.
101(5) (2007), 181–184.

M. Csikós, N. H. Mustafa and A. Kupavskii (2019), *Tight lower bounds on the VC-dimension of
geometric set systems*, J. Mach. Learn. Res. 20, 1–8, Theorem 1, p. 3, give a non-probabilistic
lower bound `Ω(d k log k)` for half-spaces in `ℝ^d` (`d ≥ 4`), resting on a lemma on axis-parallel
boxes of Kupavskii et al. (2016, Lemma 2) used in a stronger form than stated there. It is
proved in `EmpiricalProcess.Literature.CsikosMustafaKupavskii`, conditional on that lemma
(`KupavskiiBoxLemma`).

Elsewhere in the library: the random construction of §5 of Eisenstat and Angluin, which
removes the hypothesis `UnionCoveringDesignsExist`, is in
`EmpiricalProcess.Literature.EisenstatAngluinDesign`;
the bound of van der Vaart and Wellner (2023), Problem 2.6.23, p. 221, with its constants, is in
`EmpiricalProcess.Literature.VCFamilyUnionBound`.
-/

namespace EmpiricalProcess

open Finset

variable {α : Type*} {C : Set (Set α)}

/-! ### Building members of k-fold unions -/

theorem empty_mem_kUnion_zero (C : Set (Set α)) : (∅ : Set α) ∈ kUnion C 0 :=
  ⟨Fin.elim0, fun i => i.elim0, Set.iUnion_of_empty _⟩

theorem empty_mem_kUnion (h : ∅ ∈ C) (k : ℕ) : (∅ : Set α) ∈ kUnion C k :=
  ⟨fun _ => ∅, fun _ => h, Set.iUnion_empty⟩

/-- The union of a member of `kUnion C i` and a member of `kUnion C j` is in `kUnion C (i + j)`. -/
theorem union_mem_kUnion {i j : ℕ} {u v : Set α} (hu : u ∈ kUnion C i) (hv : v ∈ kUnion C j) :
    u ∪ v ∈ kUnion C (i + j) := by
  obtain ⟨A, hA, rfl⟩ := hu
  obtain ⟨B, hB, rfl⟩ := hv
  refine ⟨Fin.append A B, fun m => ?_, ?_⟩
  · induction m using Fin.addCases with
    | left a => simpa using hA a
    | right b => simpa using hB b
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨m, hm⟩
      induction m using Fin.addCases with
      | left a => exact Or.inl ⟨a, by simpa using hm⟩
      | right b => exact Or.inr ⟨b, by simpa using hm⟩
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd j a, by simpa using ha⟩
      · exact ⟨Fin.natAdd i b, by simpa using hb⟩

/-- If `∅ ∈ C`, the k-fold unions increase with `k`. -/
theorem kUnion_mono_of_empty_mem (h : ∅ ∈ C) {j k : ℕ} (hjk : j ≤ k) :
    kUnion C j ⊆ kUnion C k := fun u hu => by
  have := union_mem_kUnion hu (empty_mem_kUnion h (k - j))
  rwa [Set.union_empty, Nat.add_sub_cancel' hjk] at this

/-- If `C` contains every singleton, a finite set of `m` points is in `kUnion C m`. -/
theorem coe_mem_kUnion_card (h : ∀ x : α, {x} ∈ C) (S : Finset α) :
    (S : Set α) ∈ kUnion C S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_kUnion_zero C
  | insert a S ha ih =>
    have h1 : ({a} : Set α) ∈ kUnion C 1 := subset_kUnion le_rfl (h a)
    have := union_mem_kUnion ih h1
    rwa [card_insert_of_notMem ha, coe_insert, Set.insert_eq, Set.union_comm]

/-! ### Classes with small pairwise intersections (Lemma 3) -/

/-- **Eisenstat and Angluin (2006), Lemma 3, p. 3**, with `5` replaced by `m + 1`: if two distinct
members of `C` never share more than `m` points, `C` shatters no set of more than `m + 1`
points. -/
theorem card_le_of_shatters_of_inter {m : ℕ}
    (h : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∀ u : Finset α, (u : Set α) ⊆ c₁ ∩ c₂ → u.card ≤ m)
    {s : Finset α} (hs : Shatters C s) : s.card ≤ m + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  obtain ⟨c₁, hc₁, h₁⟩ := hs s subset_rfl
  obtain ⟨c₂, hc₂, h₂⟩ := hs (s.erase y) (erase_subset y s)
  have hy₁ : y ∈ c₁ := by
    have : y ∈ (s : Set α) ∩ c₁ := by rw [h₁]; exact hy
    exact this.2
  have hy₂ : y ∉ c₂ := fun hy₂ => by
    have : y ∈ (s : Set α) ∩ c₂ := ⟨hy, hy₂⟩
    rw [h₂] at this
    simp at this
  have hne : c₁ ≠ c₂ := fun he => hy₂ (he ▸ hy₁)
  have hsub : ((s.erase y : Finset α) : Set α) ⊆ c₁ ∩ c₂ := by
    intro x hx
    have hxs : x ∈ s := mem_of_mem_erase hx
    refine ⟨?_, ?_⟩
    · have : x ∈ (s : Set α) ∩ c₁ := by rw [h₁]; exact hxs
      exact this.2
    · have : x ∈ (s : Set α) ∩ c₂ := by rw [h₂]; exact hx
      exact this.2
  have := h c₁ hc₁ c₂ hc₂ hne _ hsub
  rw [card_erase_of_mem hy] at this
  omega

/-! ### Classes of VC-dimension at most one -/

/-- **Eisenstat and Angluin (2006), §6, p. 5**: if `C` shatters no two-point set, then
`kUnion C k` shatters no set of more than `k` points. If the k-fold union shatters `s`, then `s`
itself is a union of `k` members traced on `s`; were each to contain at most one point of `s`,
`s` would have at most `k` points; and a member containing two points `y₁, y₂` of `s`, together
with the members that pick out `{y₁}`, `{y₂}` and `∅`, would shatter `{y₁, y₂}`. -/
theorem card_le_of_shatters_kUnion_of_le_one {k : ℕ}
    (hC : ∀ u : Finset α, Shatters C u → u.card ≤ 1) {s : Finset α}
    (hs : Shatters (kUnion C k) s) : s.card ≤ k := by
  classical
  obtain ⟨u, ⟨A, hA, rfl⟩, hu⟩ := hs s subset_rfl
  -- every member of the union traces at most one point of `s`
  by_contra hlt
  push Not at hlt
  have hcover : s = univ.biUnion fun i : Fin k => s.filter fun x => x ∈ A i := by
    ext x
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    constructor
    · intro hx
      have : x ∈ (s : Set α) ∩ ⋃ i, A i := by rw [hu]; exact hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this.2
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, _⟩; exact hx
  obtain ⟨i, hi⟩ : ∃ i : Fin k, 2 ≤ (s.filter fun x => x ∈ A i).card := by
    by_contra hall
    push Not at hall
    have : s.card ≤ k := by
      calc s.card = (univ.biUnion fun i : Fin k => s.filter fun x => x ∈ A i).card := by
            rw [← hcover]
        _ ≤ ∑ i : Fin k, (s.filter fun x => x ∈ A i).card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 1 := sum_le_sum fun i _ => Nat.le_of_lt_succ (hall i)
        _ = k := by simp
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.1 hi
  rw [mem_filter] at hy₁ hy₂
  -- `C` shatters `{y₁, y₂}`
  have key : Shatters C {y₁, y₂} := by
    have hpick : ∀ t ⊆ s, ∀ z ∈ s, z ∉ t → ∀ x ∈ t, ∃ c ∈ C, x ∈ c ∧ z ∉ c := by
      intro t ht z hz hzt x hx
      obtain ⟨v, ⟨B, hB, rfl⟩, hv⟩ := hs t ht
      have hxv : x ∈ (s : Set α) ∩ ⋃ j, B j := by rw [hv]; exact hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxv.2
      refine ⟨B j, hB j, hj, fun hzB => hzt ?_⟩
      have : z ∈ (s : Set α) ∩ ⋃ j, B j := ⟨hz, Set.mem_iUnion.2 ⟨j, hzB⟩⟩
      rw [hv] at this
      exact this
    intro t ht
    have hsub : ({y₁, y₂} : Finset α) ⊆ s := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact hy₁.1
      · rw [mem_singleton.1 hx]; exact hy₂.1
    by_cases h1 : y₁ ∈ t <;> by_cases h2 : y₂ ∈ t
    · refine ⟨A i, hA i, ?_⟩
      ext x
      simp only [coe_insert, coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, mem_coe]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> assumption
      · intro hx
        have := ht hx
        rcases mem_insert.1 this with rfl | hx'
        · exact ⟨Or.inl rfl, hy₁.2⟩
        · rw [mem_singleton.1 hx']; exact ⟨Or.inr rfl, hy₂.2⟩
    · obtain ⟨c, hc, hx, hz⟩ := hpick {y₁} (by simpa using hy₁.1) y₂ hy₂.1
        (by simpa using hne.symm) y₁ (mem_singleton_self _)
      refine ⟨c, hc, ?_⟩
      ext x
      simp only [coe_insert, coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, mem_coe]
      constructor
      · rintro ⟨rfl | rfl, hxc⟩
        · exact h1
        · exact absurd hxc hz
      · intro hx'
        have := ht hx'
        rcases mem_insert.1 this with rfl | hx''
        · exact ⟨Or.inl rfl, hx⟩
        · rw [mem_singleton.1 hx''] at hx'; exact absurd hx' h2
    · obtain ⟨c, hc, hx, hz⟩ := hpick {y₂} (by simpa using hy₂.1) y₁ hy₁.1
        (by simpa using hne) y₂ (mem_singleton_self _)
      refine ⟨c, hc, ?_⟩
      ext x
      simp only [coe_insert, coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, mem_coe]
      constructor
      · rintro ⟨rfl | rfl, hxc⟩
        · exact absurd hxc hz
        · exact h2
      · intro hx'
        have := ht hx'
        rcases mem_insert.1 this with rfl | hx''
        · exact absurd hx' h1
        · rw [mem_singleton.1 hx'']; exact ⟨Or.inr rfl, hx⟩
    · obtain ⟨v, ⟨B, hB, rfl⟩, hv⟩ := hs ∅ (empty_subset _)
      have hk : 0 < k := i.pos
      refine ⟨B ⟨0, hk⟩, hB _, ?_⟩
      have hout : ∀ x ∈ s, x ∉ B ⟨0, hk⟩ := fun x hx hxB => by
        have : x ∈ (s : Set α) ∩ ⋃ j, B j := ⟨hx, Set.mem_iUnion.2 ⟨_, hxB⟩⟩
        rw [hv] at this
        simp at this
      ext x
      simp only [coe_insert, coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, mem_coe]
      constructor
      · rintro ⟨rfl | rfl, hxc⟩
        · exact absurd hxc (hout _ hy₁.1)
        · exact absurd hxc (hout _ hy₂.1)
      · intro hx'
        have := ht hx'
        rcases mem_insert.1 this with rfl | hx''
        · exact absurd hx' h1
        · rw [mem_singleton.1 hx''] at hx'; exact absurd hx' h2
  have := hC _ key
  rw [card_pair hne] at this
  omega

/-- **Eisenstat and Angluin (2006), §6, p. 5**: `vcDim C ≤ 1 → vcDim (kUnion C k) ≤ k`. -/
theorem vcDim_kUnion_le_of_vcDim_le_one (hC : vcDim C ≤ 1) (k : ℕ) :
    vcDim (kUnion C k) ≤ k :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast card_le_of_shatters_kUnion_of_le_one (card_le_of_vcDim_le hC) hs

/-! ### Tagged unions (Lemma 4) -/

/-- The tagged `ℓ`-fold union of `C`: the subsets `{(i, x) : x ∈ A i}` of `Fin ℓ × α` for
`A 0, …, A (ℓ - 1) ∈ C` (Eisenstat and Angluin 2006, proof of Lemma 4, p. 3). -/
def taggedUnion (C : Set (Set α)) (ℓ : ℕ) : Set (Set (Fin ℓ × α)) :=
  {u | ∃ A : Fin ℓ → Set α, (∀ i, A i ∈ C) ∧ {p | p.2 ∈ A p.1} = u}

/-- The k-fold union of a tagged union is the tagged union of the k-fold union. -/
theorem kUnion_taggedUnion (C : Set (Set α)) (ℓ k : ℕ) :
    kUnion (taggedUnion C ℓ) k = taggedUnion (kUnion C k) ℓ := by
  ext u
  constructor
  · rintro ⟨B, hB, rfl⟩
    choose A hA hAB using hB
    refine ⟨fun i => ⋃ j, A j i, fun i => ⟨fun j => A j i, fun j => hA j i, rfl⟩, ?_⟩
    ext p
    simp [← hAB]
  · rintro ⟨A', hA', rfl⟩
    choose A hA hAU using hA'
    refine ⟨fun j => {p | p.2 ∈ A p.1 j}, fun j => ⟨fun i => A i j, fun i => hA i j, rfl⟩, ?_⟩
    ext p
    simp [← hAU]

/-- The fibre `{x : (i, x) ∈ s}` of a finite subset of `Fin ℓ × α`. -/
def tagFibre [DecidableEq α] {ℓ : ℕ} (s : Finset (Fin ℓ × α)) (i : Fin ℓ) : Finset α :=
  (s.filter fun p => p.1 = i).image Prod.snd

theorem mem_tagFibre [DecidableEq α] {ℓ : ℕ} {s : Finset (Fin ℓ × α)} {i : Fin ℓ} {x : α} :
    x ∈ tagFibre s i ↔ (i, x) ∈ s := by
  unfold tagFibre
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨⟨j, y⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(i, x), ⟨h, rfl⟩, rfl⟩

/-- A set shattered by the tagged union has every fibre shattered by `C`. -/
theorem Shatters.of_taggedUnion [DecidableEq α] {ℓ : ℕ} {s : Finset (Fin ℓ × α)}
    (hs : Shatters (taggedUnion C ℓ) s) (i : Fin ℓ) : Shatters C (tagFibre s i) := by
  intro t ht
  obtain ⟨u, ⟨A, hA, rfl⟩, hu⟩ := hs (s.filter fun p => p.1 = i ∧ p.2 ∈ t) (filter_subset _ _)
  refine ⟨A i, hA i, ?_⟩
  ext x
  have hx := Set.ext_iff.1 hu (i, x)
  simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq, coe_filter, true_and] at hx
  simp only [Set.mem_inter_iff, mem_coe, mem_tagFibre]
  constructor
  · rintro ⟨hs', hA'⟩; exact (hx.1 ⟨hs', hA'⟩).2
  · intro hxt
    have hs' : (i, x) ∈ s := mem_tagFibre.1 (ht hxt)
    exact ⟨hs', (hx.2 ⟨hs', hxt⟩).2⟩

theorem card_eq_sum_card_tagFibre [DecidableEq α] {ℓ : ℕ} (s : Finset (Fin ℓ × α)) :
    s.card = ∑ i, (tagFibre s i).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  unfold tagFibre
  rw [card_image_of_injOn]
  intro p hp q hq hpq
  have h1 : p.1 = i := (mem_filter.1 hp).2
  have h2 : q.1 = i := (mem_filter.1 hq).2
  exact Prod.ext (h1.trans h2.symm) hpq

/-- **Eisenstat and Angluin (2006), Lemma 4, p. 3** (upper half): if `C` shatters no set of more
than `d` points, the tagged `ℓ`-fold union shatters no set of more than `ℓ d` points. -/
theorem card_le_of_shatters_taggedUnion {ℓ d : ℕ}
    (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d) {s : Finset (Fin ℓ × α)}
    (hs : Shatters (taggedUnion C ℓ) s) : s.card ≤ ℓ * d := by
  classical
  rw [card_eq_sum_card_tagFibre]
  calc ∑ i, (tagFibre s i).card ≤ ∑ _i : Fin ℓ, d :=
        sum_le_sum fun i _ => hd _ (hs.of_taggedUnion i)
    _ = ℓ * d := by simp

/-- **Eisenstat and Angluin (2006), Lemma 4, p. 3** (lower half): if `C` shatters `s`, the tagged
`ℓ`-fold union shatters the `ℓ |s|` points `Fin ℓ × s`. -/
theorem Shatters.taggedUnion {s : Finset α} (hs : Shatters C s) (ℓ : ℕ) :
    Shatters (taggedUnion C ℓ) (univ ×ˢ s) := by
  classical
  intro t ht
  have hfib : ∀ i, tagFibre t i ⊆ s := fun i x hx =>
    (mem_product.1 (ht (mem_tagFibre.1 hx))).2
  choose c hc hcs using fun i => hs (tagFibre t i) (hfib i)
  refine ⟨{p | p.2 ∈ c p.1}, ⟨c, hc, rfl⟩, ?_⟩
  ext ⟨i, x⟩
  have hx := Set.ext_iff.1 (hcs i) x
  simp only [Set.mem_inter_iff, mem_coe, mem_tagFibre] at hx
  simp only [Set.mem_inter_iff, mem_coe, mem_product, mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxs, hxc⟩; exact hx.1 ⟨hxs, hxc⟩
  · intro hxt
    have hxs : x ∈ s := (mem_product.1 (ht hxt)).2
    exact ⟨hxs, (hx.2 hxt).2⟩

/-- `vcDim C ≤ d → vcDim (taggedUnion C ℓ) ≤ ℓ d`. -/
theorem vcDim_taggedUnion_le {d : ℕ} (hC : vcDim C ≤ d) (ℓ : ℕ) :
    vcDim (taggedUnion C ℓ) ≤ (ℓ * d : ℕ) :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast card_le_of_shatters_taggedUnion (card_le_of_vcDim_le hC) hs

/-! ### The linear lower bound -/

/-- The class of sets with at most one point. -/
def subsingletonClass (α : Type*) : Set (Set α) := {u | u.Subsingleton}

theorem card_le_one_of_shatters_subsingletonClass {s : Finset α}
    (hs : Shatters (subsingletonClass α) s) : s.card ≤ 1 := by
  have := card_le_of_shatters_of_inter (m := 0) (C := subsingletonClass α) ?_ hs
  · simpa using this
  intro c₁ hc₁ c₂ hc₂ hne u hu
  by_contra hpos
  have hu0 : 0 < u.card := by omega
  obtain ⟨x, hx⟩ := card_pos.1 hu0
  have h1 : c₁ = {x} := (hc₁ : c₁.Subsingleton).eq_singleton_of_mem (hu hx).1
  have h2 : c₂ = {x} := (hc₂ : c₂.Subsingleton).eq_singleton_of_mem (hu hx).2
  exact hne (h1.trans h2.symm)

/-- Every finite set of at most `k` points is in the k-fold union of the subsingletons. -/
theorem coe_mem_kUnion_subsingletonClass {k : ℕ} {S : Finset α} (hS : S.card ≤ k) :
    (S : Set α) ∈ kUnion (subsingletonClass α) k :=
  kUnion_mono_of_empty_mem Set.subsingleton_empty hS
    (coe_mem_kUnion_card (fun _ => Set.subsingleton_singleton) S)

theorem shatters_kUnion_subsingletonClass {k : ℕ} {s : Finset α} (hs : s.card ≤ k) :
    Shatters (kUnion (subsingletonClass α) k) s := fun t ht =>
  ⟨t, coe_mem_kUnion_subsingletonClass ((card_le_card ht).trans hs),
    Set.inter_eq_right.2 (coe_subset.2 ht)⟩

/-- **Eisenstat and Angluin (2006), §6, p. 5**: for all `d` and `k`, the tagged `d`-fold union of
the subsingletons of `Fin k` shatters no set of more than `d` points, while its k-fold union
shatters all `d k` points. For `d = 1` this attains `vcDim_kUnion_le_of_vcDim_le_one`. -/
theorem exists_shatters_kUnion_mul (d k : ℕ) :
    ∃ C : Set (Set (Fin d × Fin k)), (∀ s, Shatters C s → s.card ≤ d) ∧
      Shatters (kUnion C k) univ ∧ (univ : Finset (Fin d × Fin k)).card = d * k := by
  refine ⟨taggedUnion (subsingletonClass (Fin k)) d, fun s hs => ?_, ?_, by simp⟩
  · simpa using card_le_of_shatters_taggedUnion
      (fun _ hu => card_le_one_of_shatters_subsingletonClass hu) hs
  · rw [kUnion_taggedUnion, ← univ_product_univ]
    exact (shatters_kUnion_subsingletonClass (by simp)).taggedUnion d

/-! ### Greedy covering (Lemma 2) -/

/-- One phase of the greedy algorithm: if every set of more than `t` points contains a member of
`C` of at least `n / b` points, every finite set `S` is `R ∪ U` with `|R| ≤ t` and `U` a union of
`j` members of `C`, where `j n ≤ b (|S| - t) + n - 1`. -/
theorem exists_kUnion_phase {t n b : ℕ} (hn : 1 ≤ n)
    (h : ∀ S : Finset α, t < S.card →
      ∃ c : Finset α, (c : Set α) ∈ C ∧ c ⊆ S ∧ n ≤ b * c.card)
    (S : Finset α) : ∃ R ⊆ S, R.card ≤ t ∧ ∃ j : ℕ, j * n ≤ b * (S.card - t) + (n - 1) ∧
      ∃ U ∈ kUnion C j, (S : Set α) = (R : Set α) ∪ U := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases hS : S.card ≤ t
  · exact ⟨S, subset_rfl, hS, 0, by simp, ∅, empty_mem_kUnion_zero C, by simp⟩
  push Not at hS
  obtain ⟨c, hcC, hcS, hnc⟩ := h S hS
  have hcpos : 1 ≤ c.card := by
    rcases Nat.eq_zero_or_pos c.card with h0 | h0
    · rw [h0] at hnc; omega
    · exact h0
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hnc; omega
    · exact h0
  have hssub : S \ c ⊂ S := by
    refine sdiff_ssubset hcS ?_
    exact card_pos.1 hcpos
  obtain ⟨R, hRS, hRt, j, hj, U, hU, hSU⟩ := ih (S \ c) hssub
  refine ⟨R, hRS.trans sdiff_subset, hRt, j + 1, ?_, U ∪ c,
    union_mem_kUnion hU (subset_kUnion le_rfl hcC), ?_⟩
  · rw [card_sdiff_of_subset hcS] at hj
    have hcS' : c.card ≤ S.card := card_le_card hcS
    by_cases he : S.card - c.card ≤ t
    · have hj0 : j = 0 := by
        rw [Nat.sub_eq_zero_of_le he, mul_zero, zero_add] at hj
        by_contra hj0
        have : n ≤ j * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hj0)
        omega
      subst hj0
      have : 1 ≤ b * (S.card - t) := Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) (by omega))
      rw [zero_add, one_mul]
      omega
    · push Not at he
      have hsplit : S.card - t = (S.card - c.card - t) + c.card := by omega
      rw [hsplit, mul_add, add_mul, one_mul]
      omega
  · rw [← Set.union_assoc, ← hSU, ← coe_union, sdiff_union_of_subset hcS]

/-- `∑_{b=1}^{L} b 2^{n-b} + (L + 2) 2^{n-L} = 2^{n+1}` for `L ≤ n`. -/
theorem sum_Icc_mul_two_pow_add {n L : ℕ} (hL : L ≤ n) :
    ∑ b ∈ Icc 1 L, b * 2 ^ (n - b) + (L + 2) * 2 ^ (n - L) = 2 * 2 ^ n := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (by omega)
    have hp : 2 ^ (n - L) = 2 * 2 ^ (n - (L + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [sum_Icc_succ_top (by omega)]
    rw [hp] at ih
    rw [← ih]
    ring

theorem sum_Icc_mul_two_pow_le {n L : ℕ} (hL : L ≤ n) :
    ∑ b ∈ Icc 1 L, b * 2 ^ (n - b) ≤ 2 * 2 ^ n := by
  have := sum_Icc_mul_two_pow_add hL
  omega

/-- The phases `b = 1, …, m` of the greedy algorithm under Property 2 of Eisenstat and Angluin:
a set of at most `n 2ⁿ` points is `R ∪ U` with `|R| ≤ n 2^{n-m}` and `U` a union of at most
`∑_{b=1}^{m} b 2^{n-b}` members of `C`. -/
theorem exists_kUnion_phases {n L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n)
    (h : ∀ b, 1 ≤ b → b ≤ L → ∀ S : Finset α, n * 2 ^ (n - b) < S.card →
      ∃ c : Finset α, (c : Set α) ∈ C ∧ c ⊆ S ∧ n ≤ b * c.card) :
    ∀ m ≤ L, ∀ S : Finset α, S.card ≤ n * 2 ^ n → ∃ R ⊆ S, R.card ≤ n * 2 ^ (n - m) ∧
      ∃ j : ℕ, j ≤ ∑ b ∈ Icc 1 m, b * 2 ^ (n - b) ∧
        ∃ U ∈ kUnion C j, (S : Set α) = (R : Set α) ∪ U := by
  intro m
  induction m with
  | zero =>
    intro _ S hS
    exact ⟨S, subset_rfl, by simpa using hS, 0, by simp, ∅, empty_mem_kUnion_zero C, by simp⟩
  | succ m ih =>
    intro hm S hS
    obtain ⟨R, hRS, hR, j, hj, U, hU, hSU⟩ := ih (by omega) S hS
    obtain ⟨R', hR'R, hR', j', hj', U', hU', hRU'⟩ :=
      exists_kUnion_phase hn (h (m + 1) (by omega) hm) R
    set P := 2 ^ (n - (m + 1)) with hP
    have hp : 2 ^ (n - m) = 2 * P := by rw [hP, ← pow_succ']; congr 1; omega
    rw [hp] at hR
    have hdiff : R.card - n * P ≤ n * P := by
      have : n * (2 * P) = n * P + n * P := by ring
      omega
    have hj'' : j' ≤ (m + 1) * P := by
      have h1 : j' * n ≤ (m + 1) * (n * P) + (n - 1) :=
        hj'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdiff) _)
      have h2 : j' * n < ((m + 1) * P + 1) * n := by
        have : ((m + 1) * P + 1) * n = (m + 1) * (n * P) + n := by ring
        omega
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)
    refine ⟨R', hR'R.trans hRS, hR', j' + j, ?_, U' ∪ U, union_mem_kUnion hU' hU, ?_⟩
    · rw [sum_Icc_succ_top (by omega), add_comm j']
      exact Nat.add_le_add hj (by rw [← hP]; exact hj'')
    · rw [hSU, hRU', Set.union_assoc]

/-- The data of the construction of Eisenstat and Angluin (2006, §4, p. 2) on `X = Fin (n 2ⁿ)`:
(1) every set of at most one point is in `C`; (2) for `b = 1, …, ⌈log₂ n⌉`, every `S ⊆ X` of more
than `n 2^{n-b}` points contains a member `c` of `C` with `|c| ≥ n / b`; (3) no two distinct
members of `C` share `5` or more points. The range `b ≤ ⌈log₂ n⌉` is the paper's. -/
def IsUnionCoveringDesign (n : ℕ) (C : Set (Set (Fin (n * 2 ^ n)))) : Prop :=
  (∀ u : Set (Fin (n * 2 ^ n)), u.Subsingleton → u ∈ C) ∧
  (∀ b, 1 ≤ b → b ≤ Nat.clog 2 n → ∀ S : Finset (Fin (n * 2 ^ n)), n * 2 ^ (n - b) < S.card →
    ∃ c : Finset (Fin (n * 2 ^ n)), (c : Set (Fin (n * 2 ^ n))) ∈ C ∧ c ⊆ S ∧ n ≤ b * c.card) ∧
  (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
    ∀ u : Finset (Fin (n * 2 ^ n)), (u : Set (Fin (n * 2 ^ n))) ⊆ c₁ ∩ c₂ → u.card ≤ 4)

/-- **Eisenstat and Angluin (2006), Lemma 3, p. 3**: a class with Property 3 shatters no set of
more than `5` points. -/
theorem card_le_five_of_isUnionCoveringDesign {n : ℕ} {C : Set (Set (Fin (n * 2 ^ n)))}
    (hC : IsUnionCoveringDesign n C) {s : Finset (Fin (n * 2 ^ n))} (hs : Shatters C s) :
    s.card ≤ 5 :=
  card_le_of_shatters_of_inter hC.2.2 hs

/-- **Eisenstat and Angluin (2006), Lemma 2, p. 2**: under Properties 1 (`h1`) and 2 (`h2`) of
`IsUnionCoveringDesign` (Property 3 is not needed), every subset of `X = Fin (n 2ⁿ)` is a union
of `k` members of `C` for every `k ≥ 3 · 2ⁿ`, so `kUnion C k` shatters `X`. The proof runs the
greedy cover phase by phase (`exists_kUnion_phases`); the paper instead takes a member of maximal
cardinality at each step and counts with its functions `f` and `F`. -/
theorem shatters_kUnion_univ_of_covering {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Set (Fin (n * 2 ^ n)))}
    (h1 : ∀ u : Set (Fin (n * 2 ^ n)), u.Subsingleton → u ∈ C)
    (h2 : ∀ b, 1 ≤ b → b ≤ Nat.clog 2 n → ∀ S : Finset (Fin (n * 2 ^ n)),
      n * 2 ^ (n - b) < S.card →
      ∃ c : Finset (Fin (n * 2 ^ n)), (c : Set (Fin (n * 2 ^ n))) ∈ C ∧ c ⊆ S ∧ n ≤ b * c.card)
    {k : ℕ} (hk : 3 * 2 ^ n ≤ k) : Shatters (kUnion C k) univ := by
  intro t _
  set L := Nat.clog 2 n with hLdef
  have hLn : L ≤ n := by
    rw [hLdef]
    exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hnL : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
  have htcard : t.card ≤ n * 2 ^ n := by
    simpa using card_le_univ t
  obtain ⟨R, -, hR, j, hj, U, hU, htU⟩ :=
    exists_kUnion_phases hn hLn (fun b hb hbL => h2 b hb hbL) L le_rfl t htcard
  have hR2 : R.card ≤ 2 ^ n := by
    calc R.card ≤ n * 2 ^ (n - L) := hR
      _ ≤ 2 ^ L * 2 ^ (n - L) := Nat.mul_le_mul_right _ hnL
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hLn]
  have hRmem := coe_mem_kUnion_card (fun x => (h1 {x} Set.subsingleton_singleton)) R
  have hmem := union_mem_kUnion hRmem hU
  have hsum := sum_Icc_mul_two_pow_le (n := n) hLn
  refine ⟨t, kUnion_mono_of_empty_mem (h1 ∅ Set.subsingleton_empty) ?_ (htU ▸ hmem), ?_⟩
  · omega
  · simp

/-- **Eisenstat and Angluin (2006), §§4–5, pp. 2–5**: for all large `n`, some class on `n 2ⁿ`
points has Properties 1–3 (`IsUnionCoveringDesign`). This is proved in the paper (§5, pp. 4–5) by a
random construction: `C` is the union of the subsingletons and, for `b = 1, …, ⌈log₂ n⌉`, of
`t = 2^{(2+o(1))n}` independent uniformly random `⌈n/b⌉`-point sets; Property 2 fails with
probability at most `⌈log₂ n⌉ e^{-n}` and Property 3 with probability `2^{-(1-o(1))n}`. In this
file it enters only as a hypothesis; it is proved, by counting, as `unionCoveringDesignsExist` in
`EmpiricalProcess.Literature.EisenstatAngluinDesign`. -/
def UnionCoveringDesignsExist : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : Set (Set (Fin (n * 2 ^ n))), IsUnionCoveringDesign n C

/-! ### Theorem 1 -/

/-- Tagging (Lemma 4) a base class whose shattered sets have at most `m` points into `ℓ` copies,
with `ℓ m ≤ d`. -/
theorem exists_tagged_of_base {d k ℓ m : ℕ} {β₀ : Type} {C₀ : Set (Set β₀)}
    (hm : ∀ s, Shatters C₀ s → s.card ≤ m) (hmd : ℓ * m ≤ d) {s₀ : Finset β₀}
    (hs₀ : Shatters (kUnion C₀ k) s₀) :
    ∃ (β : Type) (C : Set (Set β)), (∀ s : Finset β, Shatters C s → s.card ≤ d) ∧
      ∃ s : Finset β, Shatters (kUnion C k) s ∧ s.card = ℓ * s₀.card := by
  refine ⟨Fin ℓ × β₀, taggedUnion C₀ ℓ, fun s hs =>
    (card_le_of_shatters_taggedUnion hm hs).trans hmd, univ ×ˢ s₀, ?_, by simp⟩
  rw [kUnion_taggedUnion]
  exact hs₀.taggedUnion ℓ

/-- `log₂ x ≤ 2 x` for `x ≥ 1`. -/
private theorem logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have := Real.log_le_sub_one_of_pos hx
  nlinarith

/-- **Eisenstat and Angluin (2006), Theorem 1, p. 1**, conditional on the existence of the
designs of §4 (`UnionCoveringDesignsExist`): there is `c > 0` such that for all `d ≥ 5` and
`k ≥ 1` some class shattering no set of more than `d` points (VC-dimension at most `d`) has a
k-fold union shattering a set of at least `c d k log₂ k` points.

The proof is the paper's: for `k ≥ K = 3 · 2^{max(n₀, 3)}`, with `n = ⌊log₂ (k / 3)⌋`, a design
on `n 2ⁿ` points (Lemmas 2–3) tagged `⌊d / 5⌋` times (Lemma 4); for smaller `k`, the
subsingletons of a point tagged `⌊d / 5⌋` times. The constant is `c = 1 / (120 K²)`.

Non-vacuity: the hypothesis holds; it is `unionCoveringDesignsExist` in
`EmpiricalProcess.Literature.EisenstatAngluinDesign`, where the unconditional form is
`exists_shatters_kUnion_ge_mul_logb`. The conclusion is nontrivial, since `c d k log₂ k > 0` for
`k ≥ 2`. -/
theorem exists_shatters_kUnion_ge_mul_log (H : UnionCoveringDesignsExist) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 5 ≤ d → ∀ k : ℕ, 1 ≤ k →
      ∃ (β : Type) (C : Set (Set β)), (∀ s : Finset β, Shatters C s → s.card ≤ d) ∧
        ∃ s : Finset β, Shatters (kUnion C k) s ∧ c * d * k * Real.logb 2 k ≤ s.card := by
  obtain ⟨n₀, hn₀⟩ := H
  set n₁ := max n₀ 3 with hn₁
  set K : ℕ := 3 * 2 ^ n₁ with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ K := by rw [hK]; have := Nat.one_le_two_pow (n := n₁); omega
    exact_mod_cast this
  refine ⟨1 / (120 * (K : ℝ) ^ 2), by positivity, fun d hd k hk => ?_⟩
  set c : ℝ := 1 / (120 * (K : ℝ) ^ 2) with hc
  set ℓ := d / 5 with hℓ
  have hℓd : ℓ * 5 ≤ d := by omega
  have hdℓ : (d : ℝ) ≤ 10 * ℓ := by
    have : d ≤ 10 * ℓ := by omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog0 : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk'
  have hc0 : 0 ≤ c := by positivity
  -- reduce to a base class
  suffices hbase : ∃ (β₀ : Type) (C₀ : Set (Set β₀)), (∀ s, Shatters C₀ s → s.card ≤ 5) ∧
      ∃ s₀ : Finset β₀, Shatters (kUnion C₀ k) s₀ ∧ 10 * c * k * Real.logb 2 k ≤ s₀.card by
    obtain ⟨β₀, C₀, h5, s₀, hs₀, hbd⟩ := hbase
    obtain ⟨β, C, hC, s, hs, hcard⟩ := exists_tagged_of_base h5 hℓd hs₀
    refine ⟨β, C, hC, s, hs, ?_⟩
    rw [hcard]
    push_cast
    have h0 : 0 ≤ c * k * Real.logb 2 k := by positivity
    calc c * d * k * Real.logb 2 k = d * (c * k * Real.logb 2 k) := by ring
      _ ≤ (10 * ℓ) * (c * k * Real.logb 2 k) := mul_le_mul_of_nonneg_right hdℓ h0
      _ = ℓ * (10 * c * k * Real.logb 2 k) := by ring
      _ ≤ ℓ * s₀.card := mul_le_mul_of_nonneg_left hbd (by positivity)
  by_cases hkK : k < K
  · -- small `k`: the subsingletons of one point
    refine ⟨Fin 1, subsingletonClass (Fin 1),
      fun s hs => (card_le_one_of_shatters_subsingletonClass hs).trans (by norm_num), univ,
      shatters_kUnion_subsingletonClass (by simpa using hk), ?_⟩
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK.le
    have hlk : Real.logb 2 k ≤ 2 * K := (logb_two_le_two_mul (by linarith)).trans (by linarith)
    have hprod : (k : ℝ) * Real.logb 2 k ≤ K * (2 * K) :=
      mul_le_mul hkK' hlk hlog0 (by linarith)
    simp only [card_univ, Fintype.card_fin, Nat.cast_one]
    rw [hc]
    have hKpos : (0 : ℝ) < K := by linarith
    rw [show 10 * (1 / (120 * (K : ℝ) ^ 2)) * k * Real.logb 2 k =
      (k * Real.logb 2 k) / (12 * (K : ℝ) ^ 2) by field_simp; ring]
    rw [div_le_one (by positivity)]
    nlinarith
  · -- large `k`: a design on `n 2ⁿ` points, `n = ⌊log₂ (k / 3)⌋`
    push Not at hkK
    set n := Nat.log 2 (k / 3) with hn
    have hk3 : k / 3 ≠ 0 := by
      have : 3 ≤ k := le_trans (by have := Nat.one_le_two_pow (n := n₁); omega) hkK
      omega
    have hpow : 2 ^ n ≤ k / 3 := Nat.pow_log_le_self 2 hk3
    have hlt : k / 3 < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hn₁n : n₁ ≤ n := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [hK] at hkK
      linarith
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn₁n
    obtain ⟨C₀, hC₀⟩ := hn₀ n (le_trans (le_max_left _ _) hn₁n)
    refine ⟨Fin (n * 2 ^ n), C₀, fun s hs => card_le_five_of_isUnionCoveringDesign hC₀ hs, univ,
      shatters_kUnion_univ_of_covering (by omega) hC₀.1 hC₀.2.1 ?_, ?_⟩
    · have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).1 hpow
      linarith
    · simp only [card_univ, Fintype.card_fin]
      have hk6 : k < 6 * 2 ^ n := by
        have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).1 hlt
        rw [pow_succ] at this
        linarith
      have hk6' : (k : ℝ) ≤ 6 * 2 ^ n := by exact_mod_cast hk6.le
      have hk8 : (k : ℝ) ≤ 2 ^ (n + 3) := by
        rw [pow_add]; norm_num; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have hlogk : Real.logb 2 k ≤ 2 * n := by
        have h1 : Real.logb 2 k ≤ Real.logb 2 ((2 : ℝ) ^ (n + 3)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hk8
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        push_cast at h1
        linarith
      have hprod : (k : ℝ) * Real.logb 2 k ≤ (6 * 2 ^ n) * (2 * n) :=
        mul_le_mul hk6' hlogk hlog0 (by positivity)
      have hc1 : 120 * c ≤ 1 := by
        rw [hc, mul_one_div, div_le_one (by positivity)]
        nlinarith
      push_cast
      have h2n : (0 : ℝ) ≤ n * 2 ^ n := by positivity
      calc 10 * c * k * Real.logb 2 k = 10 * c * (k * Real.logb 2 k) := by ring
        _ ≤ 10 * c * ((6 * 2 ^ n) * (2 * n)) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (120 * c) * (n * 2 ^ n) := by ring
        _ ≤ 1 * (n * 2 ^ n) := mul_le_mul_of_nonneg_right hc1 h2n
        _ = n * 2 ^ n := one_mul _

/-! ### Non-vacuity -/

/-- The sets of at most two points of `Fin 8` form a design (`IsUnionCoveringDesign`) for
`n = 2`: Property 2 (only `b = 1`) asks for a two-point member inside every set of more than four
points, and two distinct members share at most two points. -/
theorem isUnionCoveringDesign_two :
    IsUnionCoveringDesign 2 {u : Set (Fin (2 * 2 ^ 2)) | u.ncard ≤ 2} := by
  refine ⟨fun u hu => ?_, fun b hb _ S hS => ?_, fun c₁ hc₁ c₂ _ _ u hu => ?_⟩
  · exact (Set.ncard_le_one_iff_subsingleton.2 (hu : u.Subsingleton)).trans (by norm_num)
  · have h1 : 1 ≤ 2 ^ (2 - b) := Nat.one_le_two_pow
    obtain ⟨c, hcS, hc⟩ := exists_subset_card_eq (s := S) (n := 2) (by omega)
    refine ⟨c, ?_, hcS, ?_⟩
    · show (c : Set (Fin (2 * 2 ^ 2))).ncard ≤ 2
      rw [Set.ncard_coe_finset, hc]
    · rw [hc]; omega
  · have h := Set.ncard_le_ncard (hu.trans Set.inter_subset_left) (Set.toFinite c₁)
    rw [Set.ncard_coe_finset] at h
    have : c₁.ncard ≤ 2 := hc₁
    omega

/-- Non-vacuity of Lemma 2 (`shatters_kUnion_univ_of_covering`): the 12-fold unions
of the sets of at most two points of `Fin 8` shatter all eight points. -/
example : Shatters (kUnion {u : Set (Fin (2 * 2 ^ 2)) | u.ncard ≤ 2} 12) univ :=
  shatters_kUnion_univ_of_covering (by norm_num) isUnionCoveringDesign_two.1
    isUnionCoveringDesign_two.2.1 (by norm_num)

/-- Non-vacuity of the linear lower bound and of its sharpness for `d = 1`: a class shattering no
two-point set whose 3-fold union shatters three points. -/
example : ∃ C : Set (Set (Fin 1 × Fin 3)), (∀ s, Shatters C s → s.card ≤ 1) ∧
    Shatters (kUnion C 3) univ ∧ (univ : Finset (Fin 1 × Fin 3)).card = 3 := by
  simpa using exists_shatters_kUnion_mul 1 3

end EmpiricalProcess
