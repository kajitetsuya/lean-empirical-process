/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lattice points in convex position

Jarník's bound (Jarník 1926): a set of points of the grid `{0, …, n}²` in convex position has
`O(n^{2/3})` elements. This is the counting step of the bracketing bound for convex sets in the
plane (`EmpiricalProcess.Bracketing.ConvexSets`), which replaces Lemma 2.7.12 (Bronštein) in
Corollary 2.7.13 of van der Vaart and Wellner (2023, p. 243) for `d = 2`.

## Main results

* `card_mul_le_of_strictConcave`: a strictly concave chain in `{0, …, n}²` has at most
  `1 + (2t + 1)² + 3n/t` points, for every integer `t ≥ 1`. The consecutive difference vectors
  are distinct and their `ℓ₁` norms sum to at most `3n` (`card_mul_le_of_sum_norm_le`).
* `card_mul_le_of_subset_extremePoints`: a finite set of grid points of mesh `h > 0` consisting
  of extreme points of its convex hull has at most `2(1 + (2t + 1)² + 3n/t)` points. It splits
  into the upper and lower points of the hull on vertical lines, each a strictly concave
  (resp. convex) chain.

They are used in `isDonskerL2_closedConvex_uniform` (via `Bracketing/ConvexSets.lean`).
-/

namespace EmpiricalProcess

open Finset

/-- Integer intervals `[lo p, hi p)` inside `[0, n)` that are pairwise disjoint have total
length at most `n`. -/
theorem sum_sub_le_of_disjoint_Ico {α : Type*} (s : Finset α) (lo hi : α → ℤ) (n : ℤ)
    (hn0 : 0 ≤ n) (hle : ∀ p ∈ s, lo p ≤ hi p) (h0 : ∀ p ∈ s, 0 ≤ lo p)
    (hn : ∀ p ∈ s, hi p ≤ n) (hdisj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p) :
    ∑ p ∈ s, (hi p - lo p) ≤ n := by
  classical
  have hcard : ∀ p ∈ s, hi p - lo p = ((Finset.Ico (lo p) (hi p)).card : ℤ) := by
    intro p hp
    rw [Int.card_Ico, Int.toNat_of_nonneg (by linarith [hle p hp])]
  rw [Finset.sum_congr rfl hcard, ← Nat.cast_sum, ← Finset.card_biUnion]
  · have hsub : s.biUnion (fun p => Finset.Ico (lo p) (hi p)) ⊆ Finset.Ico 0 n := by
      intro z hz
      obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.1 hz
      rw [Finset.mem_Ico] at hz ⊢
      exact ⟨(h0 p hp).trans hz.1, hz.2.trans_le (hn p hp)⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Ico, sub_zero] at this
    rw [← Int.toNat_of_nonneg hn0]; exact_mod_cast this
  · intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_Ico] at hz1 hz2
    rcases hdisj p hp q hq hpq with h | h <;> omega

/-- Distinct integer vectors whose `ℓ₁` norms sum to at most `A` number at most
`(2t + 1)² + A / t`, for every `t ≥ 1`; stated multiplied by `t`. -/
theorem card_mul_le_of_sum_norm_le (V : Finset (ℤ × ℤ)) (A : ℤ) (t : ℕ) (ht : 0 < t)
    (hA : ∑ v ∈ V, (|v.1| + |v.2|) ≤ A) :
    (V.card : ℤ) * t ≤ (2 * t + 1) ^ 2 * t + A := by
  classical
  set B := V.filter fun v => |v.1| + |v.2| ≤ (t : ℤ) with hB
  set C := V.filter fun v => ¬ (|v.1| + |v.2| ≤ (t : ℤ)) with hC
  have hsplit : V.card = B.card + C.card := (Finset.card_filter_add_card_filter_not _).symm
  have hBbox : B ⊆ (Finset.Icc (-(t : ℤ)) t) ×ˢ (Finset.Icc (-(t : ℤ)) t) := by
    intro v hv
    rw [hB, Finset.mem_filter] at hv
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h1 := abs_nonneg v.1
    have h2 := abs_nonneg v.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [neg_abs_le v.1]
    · linarith [le_abs_self v.1]
    · linarith [neg_abs_le v.2]
    · linarith [le_abs_self v.2]
  have hBcard : (B.card : ℤ) ≤ (2 * t + 1) ^ 2 := by
    have := Finset.card_le_card hBbox
    rw [Finset.card_product, Int.card_Icc] at this
    have h : (t : ℤ) + 1 - -(t : ℤ) = 2 * t + 1 := by ring
    rw [h] at this
    have h' : ((2 * (t : ℤ) + 1).toNat : ℤ) = 2 * t + 1 := Int.toNat_of_nonneg (by positivity)
    calc (B.card : ℤ) ≤ (((2 * (t : ℤ) + 1).toNat * (2 * (t : ℤ) + 1).toNat : ℕ) : ℤ) := by
          exact_mod_cast this
      _ = (2 * t + 1) ^ 2 := by push_cast [h']; ring
  have hCsum : (C.card : ℤ) * t ≤ A := by
    have h1 : ∑ v ∈ C, (|v.1| + |v.2|) ≤ A := by
      refine le_trans ?_ hA
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun v _ _ => by positivity
    have h2 : ∑ v ∈ C, (t : ℤ) ≤ ∑ v ∈ C, (|v.1| + |v.2|) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [hC, Finset.mem_filter] at hv
      linarith [hv.2]
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  rw [hsplit]
  push_cast
  nlinarith

/-- **Strictly concave lattice chains** (Jarník's bound). Let `S ⊆ {0, …, n}²` be a finite set of
integer points with distinct first coordinates, every three of which (ordered by first
coordinate) are strictly concave: the middle point lies strictly above the chord of the outer
two. Then `#S ≤ 1 + (2t + 1)² + 3n/t` for every integer `t ≥ 1`; stated multiplied by `t`.
With `t ≍ n^{1/3}` this gives `#S = O(n^{2/3})`. -/
theorem card_mul_le_of_strictConcave (n : ℕ) (t : ℕ) (ht : 0 < t) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (hconc : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 →
      (r.2 - p.2) * (q.1 - p.1) < (q.2 - p.2) * (r.1 - p.1)) :
    (S.card : ℤ) * t ≤ t + (2 * t + 1) ^ 2 * t + 3 * n := by
  classical
  set S' := S.filter fun p => ∃ q ∈ S, p.1 < q.1 with hS'
  -- at most one point has no successor
  have hlast : S.card ≤ S'.card + 1 := by
    have hsplit : S.card = S'.card + (S.filter fun p => ¬ ∃ q ∈ S, p.1 < q.1).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hle1 : (S.filter fun p => ¬ ∃ q ∈ S, p.1 < q.1).card ≤ 1 := by
      refine Finset.card_le_one.2 fun p hp q hq => ?_
      rw [Finset.mem_filter] at hp hq
      push Not at hp hq
      exact hinj p hp.1 q hq.1 (le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))
    omega
  -- the successor map
  have hex : ∀ p : ℤ × ℤ, ∃ q : ℤ × ℤ, p ∈ S' →
      q ∈ S ∧ p.1 < q.1 ∧ ∀ r ∈ S, p.1 < r.1 → q.1 ≤ r.1 := by
    intro p
    by_cases hp : p ∈ S'
    · rw [hS', Finset.mem_filter] at hp
      obtain ⟨q, hq, hpq⟩ := hp.2
      have hne : (S.filter fun r => p.1 < r.1).Nonempty := ⟨q, by simp [hq, hpq]⟩
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun r : ℤ × ℤ => r.1) hne
      rw [Finset.mem_filter] at hm
      exact ⟨m, fun _ => ⟨hm.1, hm.2, fun r hr hpr =>
        hmin r (by simp [hr, hpr])⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose nx hnx using hex
  have hS'S : ∀ p ∈ S', p ∈ S := fun p hp => (Finset.mem_filter.1 hp).1
  -- the next point after `p` does not pass any later point
  have hnext : ∀ p ∈ S', ∀ q ∈ S, p.1 < q.1 → (nx p).1 ≤ q.1 := fun p hp q hq hpq =>
    (hnx p hp).2.2 q hq hpq
  set φ : ℤ × ℤ → ℤ × ℤ := fun p => ((nx p).1 - p.1, (nx p).2 - p.2) with hφ
  -- injectivity of the difference map
  have hφinj : Set.InjOn φ S' := by
    have key : ∀ p ∈ S', ∀ q ∈ S', p.1 < q.1 → φ p ≠ φ q := by
      intro p hp q hq hpq he
      have he1 : (nx p).1 - p.1 = (nx q).1 - q.1 := congrArg Prod.fst he
      have he2 : (nx p).2 - p.2 = (nx q).2 - q.2 := congrArg Prod.snd he
      obtain ⟨hbS, hab, -⟩ := hnx p hp
      obtain ⟨hdS, hcd, -⟩ := hnx q hq
      have hbc : (nx p).1 ≤ q.1 := hnext p hp q (hS'S q hq) hpq
      rcases hbc.lt_or_eq with hbc | hbc
      · have h1 := hconc p (hS'S p hp) (nx p) hbS (nx q) hdS hab (by linarith)
        have h2 := hconc p (hS'S p hp) q (hS'S q hq) (nx q) hdS hpq hcd
        have hb1 : (nx p).1 = p.1 + (nx q).1 - q.1 := by linarith
        have hb2 : (nx p).2 = p.2 + (nx q).2 - q.2 := by linarith
        rw [hb1, hb2] at h1
        nlinarith
      · have hbq : nx p = q := hinj _ hbS q (hS'S q hq) hbc
        have h := hconc p (hS'S p hp) q (hS'S q hq) (nx q) hdS hpq hcd
        rw [hbq] at he1 he2
        have hd1 : (nx q).1 = 2 * q.1 - p.1 := by linarith
        have hd2 : (nx q).2 = 2 * q.2 - p.2 := by linarith
        rw [hd1, hd2] at h
        nlinarith
    intro p hp q hq he
    by_contra hpq
    have hne : p.1 ≠ q.1 := fun h => hpq (hinj p (hS'S p hp) q (hS'S q hq) h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key p hp q hq h he
    · exact key q hq p hp h he.symm
  -- disjointness of the `x`-steps
  have hxsum : ∑ p ∈ S', ((nx p).1 - p.1) ≤ n := by
    refine sum_sub_le_of_disjoint_Ico S' (fun p => p.1) (fun p => (nx p).1) n (by positivity)
      (fun p hp => (hnx p hp).2.1.le) (fun p hp => (hS p (hS'S p hp)).1)
      (fun p hp => (hS _ (hnx p hp).1).2.1) ?_
    intro p hp q hq hpq
    have hne : p.1 ≠ q.1 := fun h => hpq (hinj p (hS'S p hp) q (hS'S q hq) h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hnext p hp q (hS'S q hq) h)
    · exact Or.inr (hnext q hq p (hS'S p hp) h)
  -- up-steps
  set Up := S'.filter fun p => p.2 < (nx p).2 with hUp
  set Dn := S'.filter fun p => ¬ p.2 < (nx p).2 with hDn
  have hupsum : ∑ p ∈ Up, ((nx p).2 - p.2) ≤ n := by
    have hdis : ∀ p ∈ Up, ∀ q ∈ Up, p.1 < q.1 → (nx p).2 ≤ q.2 := by
      intro p hp q hq hpq
      rw [hUp, Finset.mem_filter] at hp hq
      obtain ⟨hbS, hab, -⟩ := hnx p hp.1
      obtain ⟨hdS, hcd, -⟩ := hnx q hq.1
      have hbc : (nx p).1 ≤ q.1 := hnext p hp.1 q (hS'S q hq.1) hpq
      rcases hbc.lt_or_eq with hbc | hbc
      · by_contra hlt
        push Not at hlt
        have h := hconc (nx p) hbS q (hS'S q hq.1) (nx q) hdS hbc hcd
        nlinarith [hq.2]
      · rw [hinj _ hbS q (hS'S q hq.1) hbc]
    refine sum_sub_le_of_disjoint_Ico Up (fun p => p.2) (fun p => (nx p).2) n (by positivity)
      (fun p hp => (Finset.mem_filter.1 hp).2.le)
      (fun p hp => (hS p (hS'S p (Finset.mem_filter.1 hp).1)).2.2.1)
      (fun p hp => (hS _ (hnx p (Finset.mem_filter.1 hp).1).1).2.2.2) ?_
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 hp).1
    have hq' := (Finset.mem_filter.1 hq).1
    have hne : p.1 ≠ q.1 := fun h => hpq (hinj p (hS'S p hp') q (hS'S q hq') h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hdis p hp q hq h)
    · exact Or.inr (hdis q hq p hp h)
  have hdnsum : ∑ p ∈ Dn, (p.2 - (nx p).2) ≤ n := by
    have hdis : ∀ p ∈ Dn, ∀ q ∈ Dn, p.1 < q.1 → q.2 ≤ (nx p).2 := by
      intro p hp q hq hpq
      rw [hDn, Finset.mem_filter] at hp hq
      obtain ⟨hbS, hab, -⟩ := hnx p hp.1
      have hbc : (nx p).1 ≤ q.1 := hnext p hp.1 q (hS'S q hq.1) hpq
      rcases hbc.lt_or_eq with hbc | hbc
      · by_contra hlt
        push Not at hlt
        have h := hconc p (hS'S p hp.1) (nx p) hbS q (hS'S q hq.1) hab hbc
        push Not at hp
        nlinarith [hp.2]
      · rw [hinj _ hbS q (hS'S q hq.1) hbc]
    refine sum_sub_le_of_disjoint_Ico Dn (fun p => (nx p).2) (fun p => p.2) n (by positivity)
      (fun p hp => by have := (Finset.mem_filter.1 hp).2; push Not at this; exact this)
      (fun p hp => (hS _ (hnx p (Finset.mem_filter.1 hp).1).1).2.2.1)
      (fun p hp => (hS p (hS'S p (Finset.mem_filter.1 hp).1)).2.2.2) ?_
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 hp).1
    have hq' := (Finset.mem_filter.1 hq).1
    have hne : p.1 ≠ q.1 := fun h => hpq (hinj p (hS'S p hp') q (hS'S q hq') h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (hdis p hp q hq h)
    · exact Or.inl (hdis q hq p hp h)
  -- the `ℓ₁` norms of the difference vectors
  have hnorm : ∑ v ∈ S'.image φ, (|v.1| + |v.2|) ≤ 3 * n := by
    rw [Finset.sum_image hφinj]
    have h1 : ∑ p ∈ S', |(φ p).1| = ∑ p ∈ S', ((nx p).1 - p.1) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact abs_of_nonneg (by simp only [hφ]; linarith [(hnx p hp).2.1])
    have h2 : ∑ p ∈ S', |(φ p).2| =
        ∑ p ∈ Up, ((nx p).2 - p.2) + ∑ p ∈ Dn, (p.2 - (nx p).2) := by
      rw [← Finset.sum_filter_add_sum_filter_not S' (fun p => p.2 < (nx p).2)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        have := (Finset.mem_filter.1 hp).2
        exact abs_of_nonneg (by simp only [hφ]; linarith)
      · refine Finset.sum_congr rfl fun p hp => ?_
        have := (Finset.mem_filter.1 hp).2
        push Not at this
        rw [abs_of_nonpos (by simp only [hφ]; linarith)]
        simp only [hφ]; ring
    rw [Finset.sum_add_distrib, h1, h2]
    linarith
  have hV := card_mul_le_of_sum_norm_le (S'.image φ) (3 * n) t ht hnorm
  rw [Finset.card_image_of_injOn hφinj] at hV
  have : (S.card : ℤ) ≤ S'.card + 1 := by exact_mod_cast hlast
  nlinarith

/-- A strictly concave chain of four lattice points. -/
example : (({(0, 0), (1, 2), (2, 3), (3, 3)} : Finset (ℤ × ℤ)).card : ℤ) * 1 ≤
    1 + (2 * 1 + 1) ^ 2 * 1 + 3 * 3 :=
  card_mul_le_of_strictConcave 3 1 one_pos _ (by decide) (by decide) (by decide)

/-! ### Extreme points of the convex hull of grid points -/

/-- A point of a set `E ⊆ ℝ²` in convex position (`E` consists of extreme points of its convex
hull) that is the `c`-highest point of the hull on its vertical line lies strictly on the
`c`-upper side of every chord of `E` across that line. -/
theorem strict_side_of_top {E : Set (ℝ × ℝ)} (hE : E ⊆ (convexHull ℝ E).extremePoints ℝ)
    {P Q R : ℝ × ℝ} (hP : P ∈ E) (hQ : Q ∈ E) (hR : R ∈ E) (hPQ : P.1 < Q.1) (hQR : Q.1 < R.1)
    {c : ℝ} (hc : c ≠ 0) (htop : ∀ z ∈ convexHull ℝ E, z.1 = Q.1 → c * z.2 ≤ c * Q.2) :
    c * ((R.2 - P.2) * (Q.1 - P.1)) < c * ((Q.2 - P.2) * (R.1 - P.1)) := by
  have hRP : 0 < R.1 - P.1 := by linarith
  set θ := (Q.1 - P.1) / (R.1 - P.1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hRP.le
  have hθ1 : θ ≤ 1 := (div_le_one hRP).2 (by linarith)
  set Z : ℝ × ℝ := (1 - θ) • P + θ • R with hZ
  have hZseg : Z ∈ segment ℝ P R := ⟨1 - θ, θ, by linarith, hθ0, by ring, rfl⟩
  have hZ1 : Z.1 = Q.1 := by
    simp only [hZ, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hθ]
    field_simp
    ring
  have hZ2 : Z.2 = P.2 + θ * (R.2 - P.2) := by
    simp only [hZ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  have hZhull : Z ∈ convexHull ℝ E :=
    (convex_convexHull ℝ E).segment_subset (subset_convexHull ℝ E hP)
      (subset_convexHull ℝ E hR) hZseg
  have hle := htop Z hZhull hZ1
  have hne : Z.2 ≠ Q.2 := by
    intro h2
    have hZQ : Z = Q := Prod.ext hZ1 h2
    have hext := (mem_extremePoints_iff_forall_segment.1 (hE hQ)).2 P
      (subset_convexHull ℝ E hP) R (subset_convexHull ℝ E hR) (hZQ ▸ hZseg)
    rcases hext with h | h
    · rw [h] at hPQ; exact lt_irrefl _ hPQ
    · rw [h] at hQR; exact lt_irrefl _ hQR
  have hlt : c * Z.2 < c * Q.2 :=
    lt_of_le_of_ne hle fun h => hne (mul_left_cancel₀ hc h)
  rw [hZ2, hθ] at hlt
  have key : c * (P.2 + (Q.1 - P.1) / (R.1 - P.1) * (R.2 - P.2)) * (R.1 - P.1) =
      c * (P.2 * (R.1 - P.1) + (Q.1 - P.1) * (R.2 - P.2)) := by
    field_simp
  have h2 := mul_lt_mul_of_pos_right hlt hRP
  rw [key] at h2
  nlinarith

/-- **Jarník's bound for grid points in convex position.** Let `E` be a finite set of points of
the grid `{(a + h i, b + h j) : 0 ≤ i, j ≤ n}` (`h > 0`) consisting of extreme points of its
convex hull. Then `#E ≤ 2 (1 + (2t + 1)² + 3n/t)` for every integer `t ≥ 1`; stated multiplied
by `t`. With `t ≍ n^{1/3}`, `#E = O(n^{2/3})`. -/
theorem card_mul_le_of_subset_extremePoints {a b h : ℝ} (hh : 0 < h) (n t : ℕ) (ht : 0 < t)
    (E : Finset (ℝ × ℝ))
    (hEG : ∀ e ∈ E, ∃ q : ℤ × ℤ, 0 ≤ q.1 ∧ q.1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ n ∧
      e = (a + h * q.1, b + h * q.2))
    (hE : (E : Set (ℝ × ℝ)) ⊆ (convexHull ℝ (E : Set (ℝ × ℝ))).extremePoints ℝ) :
    (E.card : ℤ) * t ≤ 2 * (t + (2 * t + 1) ^ 2 * t + 3 * n) := by
  classical
  set H := convexHull ℝ (E : Set (ℝ × ℝ)) with hH
  set g : ℤ × ℤ → ℝ × ℝ := fun q => (a + h * q.1, b + h * q.2) with hg
  have hginj : Function.Injective g := by
    intro p q hpq
    have h1 : a + h * p.1 = a + h * q.1 := congrArg Prod.fst hpq
    have h2 : b + h * p.2 = b + h * q.2 := congrArg Prod.snd hpq
    have e1 : (p.1 : ℝ) = q.1 := mul_left_cancel₀ hh.ne' (by linarith)
    have e2 : (p.2 : ℝ) = q.2 := mul_left_cancel₀ hh.ne' (by linarith)
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  set B : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) n with hB
  have hEB : ∀ e ∈ E, ∃ q ∈ B, g q = e := by
    intro e he
    obtain ⟨q, h1, h2, h3, h4, rfl⟩ := hEG e he
    exact ⟨q, by simp [hB, Finset.mem_Icc, h1, h2, h3, h4], rfl⟩
  -- top and bottom points of the hull on vertical lines
  set Eup := E.filter fun e => ∀ z ∈ H, z.1 = e.1 → (1 : ℝ) * z.2 ≤ 1 * e.2 with hEup
  set Edn := E.filter fun e => ∀ z ∈ H, z.1 = e.1 → (-1 : ℝ) * z.2 ≤ -1 * e.2 with hEdn
  have hcover : E ⊆ Eup ∪ Edn := by
    intro e he
    by_contra hcon
    rw [Finset.mem_union, hEup, hEdn, Finset.mem_filter, Finset.mem_filter] at hcon
    push Not at hcon
    obtain ⟨z1, hz1, hz11, hz12⟩ := hcon.1 he
    obtain ⟨z2, hz2, hz21, hz22⟩ := hcon.2 he
    have hlt1 : e.2 < z1.2 := by linarith
    have hlt2 : z2.2 < e.2 := by linarith
    have hd : 0 < z1.2 - z2.2 := by linarith
    have hseg : e ∈ segment ℝ z2 z1 := by
      refine ⟨(z1.2 - e.2) / (z1.2 - z2.2), (e.2 - z2.2) / (z1.2 - z2.2),
        div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
      · field_simp; ring
      · refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hz11, hz21]
          field_simp; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp; ring
    rcases (mem_extremePoints_iff_forall_segment.1 (hE he)).2 z2 hz2 z1 hz1 hseg with h | h
    · rw [h] at hlt2; exact lt_irrefl _ hlt2
    · rw [h] at hlt1; exact lt_irrefl _ hlt1
  have hcard : E.card ≤ Eup.card + Edn.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  -- the integer chains
  have hchain : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      ∀ S : Finset (ℤ × ℤ),
      (∀ q ∈ S, g q ∈ E ∧ ∀ z ∈ H, z.1 = (g q).1 → c * z.2 ≤ c * (g q).2) →
      (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 →
        c * (((r.2 - p.2) * (q.1 - p.1) : ℤ) : ℝ) <
          c * (((q.2 - p.2) * (r.1 - p.1) : ℤ) : ℝ) := by
    intro c hc S hS
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq r hr hpq hqr => ?_⟩
    · apply hginj
      have h1 : (g p).1 = (g q).1 := by simp [hg, hpq]
      have hp2 := (hS p hp).2 (g q) (subset_convexHull ℝ _ (hS q hq).1) h1.symm
      have hq2 := (hS q hq).2 (g p) (subset_convexHull ℝ _ (hS p hp).1) h1
      have : (g p).2 = (g q).2 := by
        rcases hc with rfl | rfl
        · linarith
        · linarith
      exact Prod.ext h1 this
    · have hpq' : (g p).1 < (g q).1 := by
        simp only [hg]; have : (p.1 : ℝ) < q.1 := by exact_mod_cast hpq
        nlinarith
      have hqr' : (g q).1 < (g r).1 := by
        simp only [hg]; have : (q.1 : ℝ) < r.1 := by exact_mod_cast hqr
        nlinarith
      have key := strict_side_of_top hE (hS p hp).1 (hS q hq).1 (hS r hr).1 hpq' hqr' hc0
        (hS q hq).2
      simp only [hg] at key
      have hh2 : 0 < h * h := mul_pos hh hh
      push_cast
      have e1 : ((b + h * r.2) - (b + h * p.2)) * ((a + h * q.1) - (a + h * p.1)) =
          (h * h) * ((r.2 - p.2) * (q.1 - p.1)) := by ring
      have e2 : ((b + h * q.2) - (b + h * p.2)) * ((a + h * r.1) - (a + h * p.1)) =
          (h * h) * ((q.2 - p.2) * (r.1 - p.1)) := by ring
      rw [e1, e2] at key
      have : (h * h) * (c * ((r.2 - p.2) * (q.1 - p.1))) <
          (h * h) * (c * ((q.2 - p.2) * (r.1 - p.1))) := by linarith
      exact lt_of_mul_lt_mul_left this hh2.le
  have hBmem : ∀ q ∈ B, 0 ≤ q.1 ∧ q.1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ n := by
    intro q hq
    simp only [hB, Finset.mem_product, Finset.mem_Icc] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
  -- the upper chain
  set Sup := B.filter fun q => g q ∈ Eup with hSup
  have hEupS : Eup.card ≤ Sup.card := by
    have : Eup ⊆ Sup.image g := by
      intro e he
      obtain ⟨q, hqB, rfl⟩ := hEB e (Finset.mem_filter.1 he).1
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hqB, he⟩, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  obtain ⟨hupinj, hupconc⟩ := hchain 1 (Or.inl rfl) Sup
    fun q hq => Finset.mem_filter.1 (Finset.mem_filter.1 hq).2
  have hup := card_mul_le_of_strictConcave n t ht Sup
    (fun q hq => hBmem q (Finset.mem_filter.1 hq).1) hupinj
    fun p hp q hq r hr h1 h2 => by
      have := hupconc p hp q hq r hr h1 h2
      simp only [one_mul] at this
      exact_mod_cast this
  -- the lower chain, reflected
  set Sdn := B.filter fun q => g q ∈ Edn with hSdn
  have hEdnS : Edn.card ≤ Sdn.card := by
    have : Edn ⊆ Sdn.image g := by
      intro e he
      obtain ⟨q, hqB, rfl⟩ := hEB e (Finset.mem_filter.1 he).1
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hqB, he⟩, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  obtain ⟨hdninj, hdnconc⟩ := hchain (-1) (Or.inr rfl) Sdn
    fun q hq => Finset.mem_filter.1 (Finset.mem_filter.1 hq).2
  set ψ : ℤ × ℤ → ℤ × ℤ := fun q => (q.1, n - q.2) with hψ
  have hψinj : Function.Injective ψ := by
    intro p q hpq
    simp only [hψ, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by linarith [hpq.2])
  have hdn := card_mul_le_of_strictConcave n t ht (Sdn.image ψ)
    (by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      have := hBmem q' (Finset.mem_filter.1 hq').1
      simp only [hψ]
      exact ⟨this.1, this.2.1, by linarith [this.2.2.2], by linarith [this.2.2.1]⟩)
    (by
      intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      rw [hdninj p' hp' q' hq' hpq])
    (by
      intro p hp q hq r hr h1 h2
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
      have := hdnconc p' hp' q' hq' r' hr' h1 h2
      simp only [hψ]
      have h' : ((q'.2 - p'.2) * (r'.1 - p'.1) : ℤ) < ((r'.2 - p'.2) * (q'.1 - p'.1)) := by
        have : (((q'.2 - p'.2) * (r'.1 - p'.1) : ℤ) : ℝ) <
            (((r'.2 - p'.2) * (q'.1 - p'.1) : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      nlinarith)
  rw [Finset.card_image_of_injective _ hψinj] at hdn
  have h1 : (Eup.card : ℤ) ≤ Sup.card := by exact_mod_cast hEupS
  have h2 : (Edn.card : ℤ) ≤ Sdn.card := by exact_mod_cast hEdnS
  have h3 : (E.card : ℤ) ≤ Eup.card + Edn.card := by exact_mod_cast hcard
  have ht0 : (0 : ℤ) ≤ t := by positivity
  nlinarith

end EmpiricalProcess
