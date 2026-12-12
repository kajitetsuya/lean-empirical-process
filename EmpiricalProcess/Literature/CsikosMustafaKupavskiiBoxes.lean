/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CsikosMustafaKupavskiiHalfSpaces

/-!
# Half-spaces: Lemma 3 and Theorem 1 of Csikós, Mustafa and Kupavskii without hypotheses

Csikós, Mustafa and Kupavskii (2019, §3, pp. 4–6) derive their Theorem 1 from a family of
axis-parallel boxes (their Lemma 3, p. 4, attributed to Kupavskii et al. 2016, Lemma 2, whose
published statement is weaker; the paper remarks that the stronger form is implicit in that
proof). A family of boxes with the required exact-hitting property is
constructed and proved here, which makes Theorem 1 (a)–(c) hold without hypotheses.

## The construction

Fix `N` and `d' ≥ 1`. Point `j < 2^N` has coordinate `0` in the cell `[2 j, 2 j + 1]` and, in each
coordinate `c + 1` (`c < d' − 1`), a height `h_c(j) < 2^N` whose binary digits are chosen from the
leading digit down: digit `ℓ + 1` is the flag "box `(c, ℓ, b, s)` is in `S`" for
the block `b = ⌊j / 2^{ℓ+1}⌋` and the slot `s` given by the first `ℓ` digits, added mod `2` to
the parity of `⌊j / 2^ℓ⌋`. Within each block of `2^ℓ` consecutive points the first `ℓ` digits are
a bijection onto `[0, 2^ℓ)`. The boxes are

* for each copy `c`, level `ℓ < N`, block `b < 2^{N−ℓ−1}` and slot `s < 2^ℓ`: the points of the
  left half of block `b` in coordinate `0`, times the heights with first `ℓ + 1` digits `2 s` in
  coordinate `c + 1`, times everything in the other coordinates; and
* for each `j`, the column box `{2 j}` in coordinate `0`, times everything in the others.

A level box is met exactly by the point of the left half of its block whose first `ℓ` digits are
`s`, if its flag is off, and by no point otherwise; a column box is met by point `j` exactly when
its flag is off. This gives `(d' − 1) N 2^{N−1} + 2^N` boxes and `2^N` points.

## Main results

* `BoxHittingExact`: the strong form of Lemma 3 used in the paper (exactly `m` points; every box
  outside `S` met exactly once; no box in `S` met), with positive coordinates.
* `boxHittingExact_dyadic`: `BoxHittingExact ((d' − 1) N 2^{N−1} + 2^N) (2^N) d'` for `d' ≥ 1`.
* `boxHittingExact_lemma3_two`, `kupavskiiBoxLemma_two`: **Lemma 3 for `d' = 2`**, with the
  paper's count `(n + 1) 2^{n−2}` and `2^{n−1}` points (`N = n − 1`).
* `exists_large_shatters_kUnion_closedHalfSpaces` (**Theorem 1 (a)**),
  `exists_large_shatters_kInter_closedHalfSpaces` (**(b)**),
  `exists_large_shatters_kSymmDiff_closedHalfSpaces` (**(c)**), and the `openHalfSpaces` forms:
  for all `d ≥ 4` and `k ≥ 1` some finite set of at least `d k log₂ k / 32` points of `ℝ^d` is
  shattered by the k-fold unions (intersections, symmetric differences) of half-spaces. No
  hypothesis is used. With `vcDim_closedHalfSpaces` (dimension `d + 1`) and `vcDim_kUnion_le`,
  `vcDim_kInter_le`, `card_le_of_shatters_kSymmDiff`, the order `d k log k` is attained.
* `RealizesDisjointly` and the exact forms of steps 2 and 3 of the paper (Proposition 5 with its
  part (i); the half-space step (3)–(4)), needed for symmetric differences.

## Deviations from the source

* For `d' ≥ 3` the paper's Lemma 3 claims `(d' − 1)(n + 1) 2^{n−2}` boxes for `2^{n−1}` points;
  the construction here gives `(d' − 1)(n − 1) 2^{n−2} + 2^{n−1}`, which agrees for `d' = 2` and
  is smaller by `(d' − 2) 2^{n−1}` for `d' ≥ 3`. The paper's count for `d' ≥ 3`
  (`KupavskiiBoxLemma` for all `d'`) is neither proved nor refuted here. The smaller count still
  gives Theorem 1 with the constant `1/32` (`le_card_dyadic`), and the order `d k log k`.
* Lemma 3 as used by the paper (Kupavskii et al. 2016, Lemma 2, in the stronger form) has not been
  checked against its original source; the construction above does not rely on it.
* The paper's count `(⌊d/2⌋ − 1) log k 2^{log k − 1}` is realized with `N = ⌊log₂ k⌋`; for odd
  `d` the points of `ℝ^{2 ⌊d/2⌋}` are padded with zero coordinates.

## References

M. Csikós, N. H. Mustafa and A. Kupavskii (2019), *Tight lower bounds on the VC-dimension of
geometric set systems*, J. Mach. Learn. Res. 20, 1–8: Theorem 1 and Remarks 2–3, p. 3; Lemma 3,
p. 4; Propositions 4 and 5, p. 5; the half-space step (3)–(4), pp. 5–6.
-/

namespace EmpiricalProcess

namespace CsikosMustafaKupavskii

open Finset Real

variable {ι ι' J : Type*}

/-! ### Exact box hitting -/

/-- `M` boxes `∏ [lo j, hi j]` of `ℝ^{d'}` with positive lower corners such that for every set `S`
of boxes some `m` points meet every box outside `S` in exactly one point and no box in `S`. -/
def BoxHittingExact (M m d' : ℕ) : Prop :=
  ∃ lo hi : Fin M → Fin d' → ℝ, (∀ j i, 0 < lo j i) ∧
    ∀ S : Finset (Fin M), ∃ Q : Finset (Fin d' → ℝ), Q.card = m ∧
      (∀ j, j ∉ S → ∃! q, q ∈ Q ∧ lo j ≤ q ∧ q ≤ hi j) ∧
      ∀ j ∈ S, ∀ q ∈ Q, ¬ (lo j ≤ q ∧ q ≤ hi j)

theorem BoxHittingExact.boxHitting {M m d' : ℕ} (h : BoxHittingExact M m d') :
    BoxHitting M m d' := by
  obtain ⟨lo, hi, hpos, hS⟩ := h
  refine ⟨lo, hi, hpos, fun S => ?_⟩
  obtain ⟨Q, hQ, hin, hout⟩ := hS S
  exact ⟨Q, hQ.le, fun j hj => (hin j hj).exists, hout⟩

/-- Boxes may be labelled by any finite type. -/
theorem boxHittingExact_of_fintype [Fintype ι] {m d' : ℕ} (lo hi : ι → Fin d' → ℝ)
    (hpos : ∀ x i, 0 < lo x i)
    (h : ∀ S : Finset ι, ∃ Q : Finset (Fin d' → ℝ), Q.card = m ∧
      (∀ x, x ∉ S → ∃! q, q ∈ Q ∧ lo x ≤ q ∧ q ≤ hi x) ∧
      ∀ x ∈ S, ∀ q ∈ Q, ¬ (lo x ≤ q ∧ q ≤ hi x)) :
    BoxHittingExact (Fintype.card ι) m d' := by
  classical
  set e := Fintype.equivFin ι
  refine ⟨fun j => lo (e.symm j), fun j => hi (e.symm j), fun j i => hpos _ i, fun S => ?_⟩
  obtain ⟨Q, hQ, hin, hout⟩ := h (univ.filter fun x => e x ∈ S)
  refine ⟨Q, hQ, fun j hj => hin _ ?_, fun j hj => hout _ ?_⟩
  · simpa using hj
  · simpa using hj

/-! ### The dyadic height sequence -/

/-- The leading `ℓ` binary digits of the height of point `j`, given flags `σ ℓ b s`: digit `ℓ + 1`
is the flag of block `b = ⌊j / 2^{ℓ+1}⌋` and slot `s` (the leading `ℓ` digits), added mod `2` to
the parity of `⌊j / 2^ℓ⌋`. -/
private def heightPrefix (σ : ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => 2 * heightPrefix σ j ℓ +
      ((σ ℓ (j / 2 ^ (ℓ + 1)) (heightPrefix σ j ℓ)).toNat + j / 2 ^ ℓ) % 2

section Height

variable (σ : ℕ → ℕ → ℕ → Bool)

private theorem heightPrefix_succ (j ℓ : ℕ) : heightPrefix σ j (ℓ + 1) = 2 * heightPrefix σ j ℓ +
    ((σ ℓ (j / 2 ^ (ℓ + 1)) (heightPrefix σ j ℓ)).toNat + j / 2 ^ ℓ) % 2 := rfl

private theorem heightPrefix_lt (j : ℕ) : ∀ ℓ, heightPrefix σ j ℓ < 2 ^ ℓ
  | 0 => by simp [heightPrefix]
  | ℓ + 1 => by
    have h := heightPrefix_lt j ℓ
    rw [heightPrefix_succ, pow_succ]
    generalize ((σ ℓ (j / 2 ^ (ℓ + 1)) (heightPrefix σ j ℓ)).toNat + j / 2 ^ ℓ) = a
    have := Nat.mod_lt a two_pos
    omega

private theorem heightPrefix_succ_div_two (j ℓ : ℕ) :
    heightPrefix σ j (ℓ + 1) / 2 = heightPrefix σ j ℓ := by
  rw [heightPrefix_succ]
  generalize ((σ ℓ (j / 2 ^ (ℓ + 1)) (heightPrefix σ j ℓ)).toNat + j / 2 ^ ℓ) = a
  have := Nat.mod_lt a two_pos
  omega

private theorem heightPrefix_add_div (j ℓ : ℕ) :
    ∀ r, heightPrefix σ j (ℓ + r) / 2 ^ r = heightPrefix σ j ℓ
  | 0 => by simp
  | r + 1 => by
    rw [← add_assoc, pow_succ', ← Nat.div_div_eq_div_mul, heightPrefix_succ_div_two,
      heightPrefix_add_div j ℓ r]

/-- Every prefix is attained in every block. -/
private theorem exists_heightPrefix_eq :
    ∀ (ℓ c s : ℕ), s < 2 ^ ℓ → ∃ j, j / 2 ^ ℓ = c ∧ heightPrefix σ j ℓ = s
  | 0, c, s, hs => ⟨c, by simp, by simp [heightPrefix]; omega⟩
  | ℓ + 1, c, s, hs => by
    have hv := Bool.toNat_le (σ ℓ c (s / 2))
    obtain ⟨j, hj, hjs⟩ := exists_heightPrefix_eq ℓ
      (2 * c + ((σ ℓ c (s / 2)).toNat + s % 2) % 2) (s / 2) (by rw [pow_succ] at hs; omega)
    have hj' : j / 2 ^ (ℓ + 1) = c := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hj]
      omega
    refine ⟨j, hj', ?_⟩
    rw [heightPrefix_succ, hj', hjs, hj]
    omega

/-- Within a block, the prefix determines the point. -/
private theorem heightPrefix_inj :
    ∀ (ℓ : ℕ) {j j' : ℕ}, j / 2 ^ ℓ = j' / 2 ^ ℓ →
      heightPrefix σ j ℓ = heightPrefix σ j' ℓ → j = j'
  | 0, j, j', h, _ => by simpa using h
  | ℓ + 1, j, j', h, ht => by
    have hb : j / 2 ^ ℓ / 2 = j' / 2 ^ ℓ / 2 := by
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    rw [heightPrefix_succ, heightPrefix_succ, h] at ht
    have ht0 : heightPrefix σ j ℓ = heightPrefix σ j' ℓ := by
      have h1 := Nat.mod_lt
        ((σ ℓ (j' / 2 ^ (ℓ + 1)) (heightPrefix σ j ℓ)).toNat + j / 2 ^ ℓ) two_pos
      have h2 := Nat.mod_lt
        ((σ ℓ (j' / 2 ^ (ℓ + 1)) (heightPrefix σ j' ℓ)).toNat + j' / 2 ^ ℓ) two_pos
      omega
    rw [ht0] at ht
    have hp : j / 2 ^ ℓ = j' / 2 ^ ℓ := by
      generalize (σ ℓ (j' / 2 ^ (ℓ + 1)) (heightPrefix σ j' ℓ)).toNat = v at ht
      generalize j / 2 ^ ℓ = a at ht hb ⊢
      generalize j' / 2 ^ ℓ = a' at ht hb ⊢
      omega
    exact heightPrefix_inj ℓ hp ht0

/-- The slot `2 s` at level `ℓ + 1` in the left half `2 b` of block `b`: reached exactly when the
prefix is `s` and the flag is off. -/
private theorem heightPrefix_succ_eq_two_mul_iff {ℓ b s j : ℕ} (hj : j / 2 ^ ℓ = 2 * b) :
    heightPrefix σ j (ℓ + 1) = 2 * s ↔ heightPrefix σ j ℓ = s ∧ σ ℓ b s = false := by
  have hj' : j / 2 ^ (ℓ + 1) = b := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hj]
    omega
  rw [heightPrefix_succ, hj', hj]
  constructor
  · intro h
    have hv := Bool.toNat_le (σ ℓ b (heightPrefix σ j ℓ))
    have ht : heightPrefix σ j ℓ = s := by omega
    refine ⟨ht, ?_⟩
    rw [ht] at h
    cases hσ : σ ℓ b s
    · rfl
    · rw [hσ] at h
      simp at h
  · rintro ⟨rfl, hσ⟩
    rw [hσ]
    simp

end Height

/-! ### Grid boxes -/

private theorem div_eq_iff' {n k d : ℕ} (hk : 0 < k) : n / k = d ↔ d * k ≤ n ∧ n < (d + 1) * k := by
  rw [← Nat.le_div_iff_mul_le hk, ← Nat.div_lt_iff_lt_mul hk]
  omega

/-- A box with integer data `(a i, p i)` in each coordinate, `[a p + 1, (a + 1) p]`, contains the
point `v + 1` (`v` integer) iff `⌊v i / p i⌋ = a i` for all `i`. -/
private theorem gridBox_iff {d' : ℕ} (a p v : Fin d' → ℕ) (hp : ∀ i, 0 < p i) :
    ((fun i => ((a i * p i : ℕ) : ℝ) + 1) ≤ (fun i => (v i : ℝ) + 1) ∧
      (fun i => (v i : ℝ) + 1) ≤ fun i => (((a i + 1) * p i : ℕ) : ℝ)) ↔
      ∀ i, v i / p i = a i := by
  simp only [Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [div_eq_iff' (hp i)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast (by linarith : ((a i * p i : ℕ) : ℝ) ≤ v i), ?_⟩
    have : ((v i + 1 : ℕ) : ℝ) ≤ (((a i + 1) * p i : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : ((a i * p i : ℕ) : ℝ) ≤ v i := by exact_mod_cast h1
    have h2' : ((v i + 1 : ℕ) : ℝ) ≤ (((a i + 1) * p i : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'
    exact ⟨by linarith, by push_cast; linarith⟩

/-! ### The dyadic boxes -/

/-- Labels of the boxes: `(c, ℓ, r)` is box `(b, s) = (⌊r / 2^ℓ⌋, r mod 2^ℓ)` of level `ℓ + 1` in
copy `c` (coordinates `0` and `c + 1`); `j` is the column box of point `j` (coordinate `0`). -/
private abbrev DyadicLabel (N d' : ℕ) := (Fin (d' - 1) × Fin N × Fin (2 ^ (N - 1))) ⊕ Fin (2 ^ N)

/-- The integer data `(a, p)` of the box with a given label in coordinate `i`. -/
private def dyadicBoxData {N d' : ℕ} : DyadicLabel N d' → Fin d' → ℕ × ℕ
  | Sum.inl (c, ℓ, r) => fun i =>
      if (i : ℕ) = 0 then (2 * ((r : ℕ) / 2 ^ (ℓ : ℕ)), 2 ^ ((ℓ : ℕ) + 1))
      else if (i : ℕ) = c + 1 then (2 * ((r : ℕ) % 2 ^ (ℓ : ℕ)), 2 ^ (N - ((ℓ : ℕ) + 1)))
      else (0, 2 ^ (N + 1))
  | Sum.inr j => fun i => if (i : ℕ) = 0 then (2 * j, 1) else (0, 2 ^ (N + 1))

private theorem dyadicBoxData_pos {N d' : ℕ} (x : DyadicLabel N d') (i : Fin d') :
    0 < (dyadicBoxData x i).2 := by
  rcases x with ⟨c, ℓ, r⟩ | j
  · simp only [dyadicBoxData]
    split_ifs <;> positivity
  · simp only [dyadicBoxData]
    split_ifs <;> positivity

open Classical in
/-- The flags of copy `c` from a set `S` of labels: `σ ℓ b s` says that box `(c, ℓ, b, s)` is in
`S`. -/
private noncomputable def dyadicFlags {N d' : ℕ} (S : Finset (DyadicLabel N d')) (c : ℕ) :
    ℕ → ℕ → ℕ → Bool := fun ℓ b s =>
  decide (∃ c' : Fin (d' - 1), ∃ ℓ' : Fin N, ∃ r : Fin (2 ^ (N - 1)),
    Sum.inl (c', ℓ', r) ∈ S ∧ (c' : ℕ) = c ∧ (ℓ' : ℕ) = ℓ ∧ (r : ℕ) / 2 ^ ℓ = b ∧
      (r : ℕ) % 2 ^ ℓ = s)

private theorem dyadicFlags_eq_true_iff {N d' : ℕ} (S : Finset (DyadicLabel N d'))
    (c : Fin (d' - 1)) (ℓ : Fin N) (r : Fin (2 ^ (N - 1))) :
    dyadicFlags S c ℓ ((r : ℕ) / 2 ^ (ℓ : ℕ)) ((r : ℕ) % 2 ^ (ℓ : ℕ)) = true ↔
      Sum.inl (c, ℓ, r) ∈ S := by
  classical
  simp only [dyadicFlags, decide_eq_true_eq]
  constructor
  · rintro ⟨c', ℓ', r', hS, hc, hℓ, hb, hs⟩
    have hc' : c' = c := Fin.ext hc
    have hℓ' : ℓ' = ℓ := Fin.ext hℓ
    subst hc' hℓ'
    have : r' = r := by
      apply Fin.ext
      rw [← Nat.div_add_mod (r' : ℕ) (2 ^ (ℓ' : ℕ)), ← Nat.div_add_mod (r : ℕ) (2 ^ (ℓ' : ℕ)),
        hb, hs]
    rwa [this] at hS
  · intro h
    exact ⟨c, ℓ, r, h, rfl, rfl, rfl, rfl⟩

/-- The integer coordinates of point `j`: coordinate `0` is `2 j` plus the flag of the column box
of `j`; coordinate `c + 1` is the height of `j` in copy `c`. -/
private noncomputable def dyadicPoint {N d' : ℕ} (S : Finset (DyadicLabel N d')) (j : Fin (2 ^ N)) :
    Fin d' → ℕ := fun i =>
  if (i : ℕ) = 0 then 2 * j + (if Sum.inr j ∈ S then 1 else 0)
  else heightPrefix (dyadicFlags S ((i : ℕ) - 1)) j N

private theorem dyadicPoint_lt {N d' : ℕ} (S : Finset (DyadicLabel N d')) (j : Fin (2 ^ N))
    (i : Fin d') : dyadicPoint S j i < 2 ^ (N + 1) := by
  have hj := j.2
  rw [pow_succ]
  unfold dyadicPoint
  split_ifs
  · omega
  · omega
  · have := heightPrefix_lt (dyadicFlags S ((i : ℕ) - 1)) j N
    omega

private theorem dyadicPoint_zero_div_two {N d' : ℕ} (S : Finset (DyadicLabel N d'))
    (j : Fin (2 ^ N)) (i : Fin d') (hi : (i : ℕ) = 0) : dyadicPoint S j i / 2 = j := by
  unfold dyadicPoint
  simp only [hi, ite_true]
  split_ifs <;> omega

/-- Membership of point `j` in a level box. -/
private theorem dyadicPoint_mem_inl_iff {N d' : ℕ} (S : Finset (DyadicLabel N d'))
    (c : Fin (d' - 1)) (ℓ : Fin N) (r : Fin (2 ^ (N - 1))) (j : Fin (2 ^ N)) :
    (∀ i, dyadicPoint S j i / (dyadicBoxData (Sum.inl (c, ℓ, r)) i).2 =
      (dyadicBoxData (Sum.inl (c, ℓ, r)) i).1) ↔
      (j : ℕ) / 2 ^ (ℓ : ℕ) = 2 * ((r : ℕ) / 2 ^ (ℓ : ℕ)) ∧
        heightPrefix (dyadicFlags S c) j ((ℓ : ℕ) + 1) = 2 * ((r : ℕ) % 2 ^ (ℓ : ℕ)) := by
  have hc : (c : ℕ) + 1 < d' := by have := c.2; omega
  have hN : (ℓ : ℕ) + 1 + (N - ((ℓ : ℕ) + 1)) = N := by have := ℓ.2; omega
  have h0 : dyadicPoint S j ⟨0, by omega⟩ / 2 ^ ((ℓ : ℕ) + 1) = (j : ℕ) / 2 ^ (ℓ : ℕ) := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, dyadicPoint_zero_div_two S j _ rfl]
  have hy : dyadicPoint S j ⟨(c : ℕ) + 1, hc⟩ / 2 ^ (N - ((ℓ : ℕ) + 1)) =
      heightPrefix (dyadicFlags S c) j ((ℓ : ℕ) + 1) := by
    simp only [dyadicPoint, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    have := heightPrefix_add_div (dyadicFlags S c) j ((ℓ : ℕ) + 1) (N - ((ℓ : ℕ) + 1))
    rwa [hN] at this
  constructor
  · intro h
    have e0 := h ⟨0, by omega⟩
    have e1 := h ⟨(c : ℕ) + 1, hc⟩
    simp only [dyadicBoxData, ite_true, Nat.add_one_ne_zero, ite_false] at e0 e1
    exact ⟨h0 ▸ e0, hy ▸ e1⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi0 : (i : ℕ) = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [this]
      simp only [dyadicBoxData, ite_true]
      rw [h0, h1]
    · by_cases hic : (i : ℕ) = (c : ℕ) + 1
      · have : i = ⟨(c : ℕ) + 1, hc⟩ := Fin.ext hic
        rw [this]
        simp only [dyadicBoxData, Nat.add_one_ne_zero, ite_false, ite_true]
        rw [hy, h2]
      · simp only [dyadicBoxData, hi0, hic, ite_false]
        exact Nat.div_eq_of_lt (dyadicPoint_lt S j i)

/-- Membership of point `j` in a column box. -/
private theorem dyadicPoint_mem_inr_iff {N d' : ℕ} (hd' : 1 ≤ d') (S : Finset (DyadicLabel N d'))
    (j₀ j : Fin (2 ^ N)) :
    (∀ i, dyadicPoint S j i / (dyadicBoxData (Sum.inr j₀ : DyadicLabel N d') i).2 =
      (dyadicBoxData (Sum.inr j₀ : DyadicLabel N d') i).1) ↔ j = j₀ ∧ Sum.inr j₀ ∉ S := by
  constructor
  · intro h
    have e0 := h ⟨0, by omega⟩
    simp only [dyadicBoxData, ite_true, Nat.div_one, dyadicPoint] at e0
    have hjj : j = j₀ := by
      apply Fin.ext
      split_ifs at e0 <;> omega
    subst hjj
    refine ⟨rfl, fun hS => ?_⟩
    simp only [hS, ite_true] at e0
    omega
  · rintro ⟨rfl, hS⟩ i
    by_cases hi0 : (i : ℕ) = 0
    · simp only [dyadicBoxData, hi0, ite_true, Nat.div_one, dyadicPoint, hS, ite_false]
      omega
    · simp only [dyadicBoxData, hi0, ite_false]
      exact Nat.div_eq_of_lt (dyadicPoint_lt S j i)

/-- The real points `v + 1`. -/
private noncomputable def dyadicReal {N d' : ℕ} (S : Finset (DyadicLabel N d')) (j : Fin (2 ^ N)) :
    Fin d' → ℝ := fun i => (dyadicPoint S j i : ℝ) + 1

private theorem dyadicReal_injective {N d' : ℕ} (hd' : 1 ≤ d') (S : Finset (DyadicLabel N d')) :
    Function.Injective (dyadicReal S) := by
  intro j j' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [dyadicReal, add_left_inj, Nat.cast_inj] at h0
  have := dyadicPoint_zero_div_two S j ⟨0, by omega⟩ rfl
  rw [h0, dyadicPoint_zero_div_two S j' ⟨0, by omega⟩ rfl] at this
  exact Fin.ext this.symm

/-- The lower corners of the boxes. -/
private noncomputable def dyadicLo {N d' : ℕ} (x : DyadicLabel N d') : Fin d' → ℝ :=
  fun i => (((dyadicBoxData x i).1 * (dyadicBoxData x i).2 : ℕ) : ℝ) + 1

/-- The upper corners of the boxes. -/
private noncomputable def dyadicHi {N d' : ℕ} (x : DyadicLabel N d') : Fin d' → ℝ :=
  fun i => ((((dyadicBoxData x i).1 + 1) * (dyadicBoxData x i).2 : ℕ) : ℝ)

private theorem dyadicReal_mem_iff {N d' : ℕ} (S : Finset (DyadicLabel N d')) (x : DyadicLabel N d')
    (j : Fin (2 ^ N)) :
    (dyadicLo x ≤ dyadicReal S j ∧ dyadicReal S j ≤ dyadicHi x) ↔
      ∀ i, dyadicPoint S j i / (dyadicBoxData x i).2 = (dyadicBoxData x i).1 :=
  gridBox_iff (fun i => (dyadicBoxData x i).1) (fun i => (dyadicBoxData x i).2) (dyadicPoint S j)
    (dyadicBoxData_pos x)

/-- The block bound: a point in the left half `2 b` of block `b < 2^{N-1-ℓ}` is below `2^N`. -/
private theorem lt_two_pow_of_div_eq {N ℓ r j : ℕ} (hℓ : ℓ < N) (hr : r < 2 ^ (N - 1))
    (hj : j / 2 ^ ℓ = 2 * (r / 2 ^ ℓ)) : j < 2 ^ N := by
  have hp : 0 < 2 ^ ℓ := by positivity
  have h1 : j < (2 * (r / 2 ^ ℓ) + 1) * 2 ^ ℓ := ((div_eq_iff' hp).1 hj).2
  have h2 : r / 2 ^ ℓ < 2 ^ (N - 1 - ℓ) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_add, show N - 1 - ℓ + ℓ = N - 1 by omega]
    exact hr
  have h3 : (r / 2 ^ ℓ + 1) * 2 ^ ℓ ≤ 2 ^ (N - 1) := by
    calc (r / 2 ^ ℓ + 1) * 2 ^ ℓ ≤ 2 ^ (N - 1 - ℓ) * 2 ^ ℓ := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (N - 1) := by rw [← pow_add]; congr 1; omega
  have h4 : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  nlinarith

/-- **Exact box hitting, dyadic construction.** For every `N` and `d' ≥ 1` there are
`(d' − 1) N 2^{N−1} + 2^N` boxes in `ℝ^{d'}` with positive coordinates such that for every set `S`
of them some `2^N` points meet every box outside `S` in exactly one point and no box in `S`. -/
theorem boxHittingExact_dyadic (N : ℕ) {d' : ℕ} (hd' : 1 ≤ d') :
    BoxHittingExact ((d' - 1) * (N * 2 ^ (N - 1)) + 2 ^ N) (2 ^ N) d' := by
  classical
  have hcard : Fintype.card (DyadicLabel N d') = (d' - 1) * (N * 2 ^ (N - 1)) + 2 ^ N := by
    simp [DyadicLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  refine boxHittingExact_of_fintype dyadicLo dyadicHi (fun x i => by unfold dyadicLo; positivity)
    fun S => ⟨univ.image (dyadicReal S), ?_, fun x hx => ?_, fun x hx q hq hbox => ?_⟩
  · rw [card_image_of_injective _ (dyadicReal_injective hd' S), card_univ, Fintype.card_fin]
  · rcases x with ⟨c, ℓ, r⟩ | j₀
    · have hσ : dyadicFlags S c ℓ ((r : ℕ) / 2 ^ (ℓ : ℕ)) ((r : ℕ) % 2 ^ (ℓ : ℕ)) = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hx ((dyadicFlags_eq_true_iff S c ℓ r).1 h)
      have key : ∀ j : Fin (2 ^ N), (dyadicLo (Sum.inl (c, ℓ, r)) ≤ dyadicReal S j ∧
          dyadicReal S j ≤ dyadicHi (Sum.inl (c, ℓ, r))) ↔
          (j : ℕ) / 2 ^ (ℓ : ℕ) = 2 * ((r : ℕ) / 2 ^ (ℓ : ℕ)) ∧
            heightPrefix (dyadicFlags S c) j (ℓ : ℕ) = (r : ℕ) % 2 ^ (ℓ : ℕ) := by
        intro j
        rw [dyadicReal_mem_iff, dyadicPoint_mem_inl_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, ((heightPrefix_succ_eq_two_mul_iff _ h1).1 h2).1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, (heightPrefix_succ_eq_two_mul_iff _ h1).2 ⟨h2, hσ⟩⟩
      obtain ⟨j, hj, hjs⟩ := exists_heightPrefix_eq (dyadicFlags S c) ℓ
        (2 * ((r : ℕ) / 2 ^ (ℓ : ℕ))) ((r : ℕ) % 2 ^ (ℓ : ℕ)) (Nat.mod_lt _ (by positivity))
      have hjN : j < 2 ^ N := lt_two_pow_of_div_eq ℓ.2 r.2 hj
      refine ⟨dyadicReal S ⟨j, hjN⟩, ⟨mem_image_of_mem _ (mem_univ _), (key _).2 ⟨hj, hjs⟩⟩,
        fun q ⟨hq, hbox⟩ => ?_⟩
      obtain ⟨j', -, rfl⟩ := mem_image.1 hq
      obtain ⟨h1, h2⟩ := (key j').1 hbox
      congr 1
      exact Fin.ext (heightPrefix_inj _ _ (h1.trans hj.symm) (h2.trans hjs.symm))
    · refine ⟨dyadicReal S j₀, ⟨mem_image_of_mem _ (mem_univ _), ?_⟩, fun q ⟨hq, hbox⟩ => ?_⟩
      · rw [dyadicReal_mem_iff, dyadicPoint_mem_inr_iff hd']
        exact ⟨rfl, hx⟩
      · obtain ⟨j', -, rfl⟩ := mem_image.1 hq
        rw [dyadicReal_mem_iff, dyadicPoint_mem_inr_iff hd'] at hbox
        rw [hbox.1]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hq
    rw [dyadicReal_mem_iff] at hbox
    rcases x with ⟨c, ℓ, r⟩ | j₀
    · have hσ : dyadicFlags S c ℓ ((r : ℕ) / 2 ^ (ℓ : ℕ)) ((r : ℕ) % 2 ^ (ℓ : ℕ)) = true :=
        (dyadicFlags_eq_true_iff S c ℓ r).2 hx
      obtain ⟨h1, h2⟩ := (dyadicPoint_mem_inl_iff S c ℓ r j).1 hbox
      have := ((heightPrefix_succ_eq_two_mul_iff _ h1).1 h2).2
      rw [hσ] at this
      exact Bool.noConfusion this
    · exact ((dyadicPoint_mem_inr_iff hd' S j₀ j).1 hbox).2 hx

/-- **Csikós, Mustafa and Kupavskii (2019), Lemma 3, p. 4, for `d' = 2`**, in the strong form
used there (exact hitting, exactly `2^{n−1}` points): for `n ≥ 2` there are `(n + 1) 2^{n−2}` boxes
in `ℝ²` with positive coordinates such that for every set `S` of them some `2^{n−1}` points meet
every box outside `S` in exactly one point and no box in `S`. -/
theorem boxHittingExact_lemma3_two {n : ℕ} (hn : 2 ≤ n) :
    BoxHittingExact ((2 - 1) * (n + 1) * 2 ^ (n - 2)) (2 ^ (n - 1)) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := boxHittingExact_dyadic (m + 1) (d' := 2) (by norm_num)
  have hM : (2 - 1) * ((m + 1) * 2 ^ (m + 1 - 1)) + 2 ^ (m + 1) =
      (2 - 1) * (m + 2 + 1) * 2 ^ (m + 2 - 2) := by
    simp only [Nat.add_sub_cancel]
    ring
  rwa [hM, show m + 1 = m + 2 - 1 by omega] at h

/-- `KupavskiiBoxLemma` (the hypothesis of `exists_shatters_kUnion_closedHalfSpaces`) holds for
`d' = 2`. -/
theorem kupavskiiBoxLemma_two {n : ℕ} (hn : 2 ≤ n) :
    BoxHitting ((2 - 1) * (n + 1) * 2 ^ (n - 2)) (2 ^ (n - 1)) 2 :=
  (boxHittingExact_lemma3_two hn).boxHitting

/-! ### Disjoint realization and symmetric differences -/

/-- `C` realizes every pattern on the labelled points `x j` *disjointly* with `k` members: for
every `T` some `A 0, …, A (k − 1) ∈ C` contain each `x j`, `j ∈ T`, exactly once and no `x j`,
`j ∉ T`. -/
def RealizesDisjointly {β : Type*} (C : Set (Set β)) (k : ℕ) (x : J → β) : Prop :=
  ∀ T : Finset J, ∃ A : Fin k → Set β, (∀ l, A l ∈ C) ∧
    ∀ j, (j ∈ T → ∃! l, x j ∈ A l) ∧ (j ∉ T → ∀ l, x j ∉ A l)

theorem RealizesDisjointly.realizes_kUnion {β : Type*} {C : Set (Set β)} {k : ℕ} {x : J → β}
    (h : RealizesDisjointly C k x) : Realizes (kUnion C k) x := by
  intro T
  obtain ⟨A, hA, hT⟩ := h T
  refine ⟨⋃ l, A l, kUnion_iUnion_mem A hA, fun j => ?_⟩
  rw [Set.mem_iUnion]
  by_cases hj : j ∈ T
  · exact ⟨fun _ => hj, fun _ => ((hT j).1 hj).exists⟩
  · exact ⟨fun ⟨l, hl⟩ => absurd hl ((hT j).2 hj l), fun h' => absurd h' hj⟩

theorem RealizesDisjointly.realizes_kSymmDiff {β : Type*} {C : Set (Set β)} {k : ℕ}
    {x : J → β} (h : RealizesDisjointly C k x) : Realizes (kSymmDiff C k) x := by
  intro T
  obtain ⟨A, hA, hT⟩ := h T
  refine ⟨_, ⟨A, hA, rfl⟩, fun j => ?_⟩
  simp only [Set.mem_ofPred_eq]
  by_cases hj : j ∈ T
  · obtain ⟨l, hl, hu⟩ := (hT j).1 hj
    have : {l' | x j ∈ A l'} = {l} :=
      Set.ext fun l' => ⟨fun h' => hu l' h', fun h' => by rw [Set.mem_singleton_iff.1 h']; exact hl⟩
    rw [this, Set.ncard_singleton]
    exact ⟨fun _ => hj, fun _ => odd_one⟩
  · have : {l' | x j ∈ A l'} = ∅ := Set.eq_empty_of_forall_notMem fun l' h' => (hT j).2 hj l' h'
    rw [this, Set.ncard_empty]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' hj⟩

/-- **Step 2, exact form** (Csikós, Mustafa and Kupavskii 2019, Proposition 5, p. 5, with (i)):
`BoxHittingExact M m d'` with `m ≤ k` gives `M` points of `ℝ^{d' × 2}` on which the lower orthants
realize every pattern disjointly with `k` members. -/
theorem realizesDisjointly_lowerOrthants_of_boxHittingExact {M m d' k : ℕ} (hd' : 1 ≤ d')
    (hmk : m ≤ k) (h : BoxHittingExact M m d') :
    ∃ x : Fin M → Fin d' × Bool → ℝ,
      RealizesDisjointly (lowerOrthants (Fin d' × Bool)) k x := by
  classical
  obtain ⟨lo, hi, hpos, hS⟩ := h
  have hlh : ∀ j, lo j ≤ hi j := fun j => by
    obtain ⟨Q, -, hQ, -⟩ := hS ∅
    obtain ⟨q, ⟨-, h1, h2⟩, -⟩ := hQ j (notMem_empty j)
    exact h1.trans h2
  refine ⟨fun j => boxPoint (lo j) (hi j), fun T => ?_⟩
  obtain ⟨Q, hQm, hin, hout⟩ := hS (univ.filter fun j => j ∉ T)
  set e := Q.equivFin
  have hL : Q.card ≤ k := hQm ▸ hmk
  set A : Fin k → Set (Fin d' × Bool → ℝ) := fun l =>
    if h : (l : ℕ) < Q.card then Set.Iic (boxCorner (e.symm ⟨l, h⟩ : Fin d' → ℝ))
    else Set.Iic 0 with hAdef
  have hA : ∀ l, A l ∈ lowerOrthants (Fin d' × Bool) := fun l => by
    by_cases h : (l : ℕ) < Q.card
    · exact ⟨boxCorner (e.symm ⟨l, h⟩ : Fin d' → ℝ), by simp only [hAdef, h, ↓reduceDIte]⟩
    · exact ⟨0, by simp only [hAdef, h, ↓reduceDIte]⟩
  have hmem : ∀ j l, boxPoint (lo j) (hi j) ∈ A l ↔ ∃ h : (l : ℕ) < Q.card,
      lo j ≤ (e.symm ⟨l, h⟩ : Fin d' → ℝ) ∧ (e.symm ⟨l, h⟩ : Fin d' → ℝ) ≤ hi j := by
    intro j l
    by_cases h : (l : ℕ) < Q.card
    · have hAl : A l = Set.Iic (boxCorner (e.symm ⟨l, h⟩ : Fin d' → ℝ)) := by
        simp only [hAdef, h, ↓reduceDIte]
      rw [hAl, Set.mem_Iic, boxPoint_le_boxCorner_iff (hpos j) (hlh j)]
      exact ⟨fun hh => ⟨h, hh⟩, fun ⟨_, hh⟩ => hh⟩
    · have hAl : A l = Set.Iic 0 := by simp only [hAdef, h, ↓reduceDIte]
      rw [hAl, Set.mem_Iic]
      refine ⟨fun hle => absurd (hle (⟨0, hd'⟩, false)) ?_, fun ⟨h', _⟩ => absurd h' h⟩
      simp only [boxPoint, Bool.false_eq_true, ite_false, Pi.zero_apply, not_le]
      exact hpos j _
  refine ⟨A, hA, fun j => ⟨fun hj => ?_, fun hj l hl => ?_⟩⟩
  · obtain ⟨q, ⟨hq, hbox⟩, huniq⟩ := hin j (by simpa using hj)
    refine ⟨Fin.castLE hL (e ⟨q, hq⟩), (hmem j _).2 ⟨(e ⟨q, hq⟩).2, ?_⟩, fun l hl => ?_⟩
    · simpa using hbox
    · obtain ⟨h', hbox'⟩ := (hmem j l).1 hl
      have hq' := huniq _ ⟨(e.symm ⟨l, h'⟩).2, hbox'⟩
      have : e.symm ⟨l, h'⟩ = ⟨q, hq⟩ := Subtype.ext hq'
      apply Fin.ext
      simp only [Fin.val_castLE, ← this, Equiv.apply_symm_apply]
  · obtain ⟨h', hbox'⟩ := (hmem j l).1 hl
    exact hout j (by simpa using hj) _ (e.symm ⟨l, h'⟩).2 hbox'

private theorem extend_le_extend_iff {e : ι → ι'} (he : Function.Injective e) (y b : ι → ℝ) :
    Function.extend e y 0 ≤ Function.extend e b 0 ↔ y ≤ b := by
  constructor
  · intro hle i
    have := hle (e i)
    rwa [he.extend_apply, he.extend_apply] at this
  · intro hle i'
    by_cases hi : ∃ i, e i = i'
    · obtain ⟨i, rfl⟩ := hi
      rw [he.extend_apply, he.extend_apply]
      exact hle i
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]

/-- Padding coordinates with `0` preserves disjoint realization by lower orthants. -/
theorem RealizesDisjointly.lowerOrthants_extend {e : ι → ι'} (he : Function.Injective e)
    {k : ℕ} {x : J → ι → ℝ} (h : RealizesDisjointly (lowerOrthants ι) k x) :
    RealizesDisjointly (lowerOrthants ι') k fun j => Function.extend e (x j) 0 := by
  intro T
  obtain ⟨A, hA, hT⟩ := h T
  choose b hb using hA
  refine ⟨fun l => Set.Iic (Function.extend e (b l) 0), fun l => ⟨_, rfl⟩, fun j => ?_⟩
  have hiff : ∀ l, Function.extend e (x j) 0 ∈ Set.Iic (Function.extend e (b l) 0) ↔
      x j ∈ A l := fun l => by rw [Set.mem_Iic, extend_le_extend_iff he, ← hb l, Set.mem_Iic]
  simp only [hiff]
  exact hT j

/-- **Step 3, exact form**: disjoint realization by lower orthants transfers to closed half-spaces
on the rescaled points. -/
theorem RealizesDisjointly.closedHalfSpaces [Fintype J] [Fintype ι] [Nonempty ι] {k : ℕ}
    {x : J → ι → ℝ} (h : RealizesDisjointly (lowerOrthants ι) k x) :
    RealizesDisjointly (closedHalfSpaces ι) k (rescaled x) := by
  intro T
  obtain ⟨A, hA, hT⟩ := h T
  choose b hb using hA
  choose H hH hHb using fun l => exists_halfSpace_iff x (b l)
  refine ⟨H, hH, fun j => ?_⟩
  have hiff : ∀ l, rescaled x j ∈ H l ↔ x j ∈ A l := fun l => by
    rw [hHb, ← hb, Set.mem_Iic]
  simp only [hiff]
  exact hT j

/-- From `BoxHittingExact` to closed half-spaces in `ℝ^d`, `2 d' ≤ d`: some `M` points are
realized disjointly by `k` closed half-spaces. -/
theorem exists_realizesDisjointly_closedHalfSpaces {M m d' d k : ℕ} (hd' : 1 ≤ d')
    (hdd : 2 * d' ≤ d) (hmk : m ≤ k) (h : BoxHittingExact M m d') :
    ∃ y : Fin M → Fin d → ℝ, RealizesDisjointly (closedHalfSpaces (Fin d)) k y := by
  obtain ⟨x, hx⟩ := realizesDisjointly_lowerOrthants_of_boxHittingExact hd' hmk h
  have hcard : Fintype.card (Fin d' × Bool) ≤ Fintype.card (Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact ⟨_, (hx.lowerOrthants_extend e.injective).closedHalfSpaces⟩

/-! ### Theorem 1 without hypotheses -/

/-- The count of `boxHittingExact_dyadic` with `N = ⌊log₂ k⌋` and `d' = ⌊d / 2⌋` is at least
`d k log₂ k / 32`. -/
theorem le_card_dyadic {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    (d : ℝ) * k * logb 2 k / 32 ≤
      (((d / 2 - 1) * (Nat.log 2 k * 2 ^ (Nat.log 2 k - 1)) + 2 ^ Nat.log 2 k : ℕ) : ℝ) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have : k = 1 := by omega
    subst this
    simp
  set N := Nat.log 2 k with hN
  set D := d / 2 - 1 with hD
  have hN1 : 1 ≤ N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
  have hD1 : 1 ≤ D := by omega
  have hdD : d ≤ 2 * D + 3 := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlt : k < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlog : logb 2 k ≤ (N : ℝ) + 1 := by
    have : logb 2 k < ((N + 1 : ℕ) : ℝ) := by
      rw [logb_lt_iff_lt_rpow one_lt_two hk', rpow_natCast]
      exact_mod_cast hlt
    push_cast at this; linarith
  have hlog0 : 0 ≤ logb 2 k := logb_nonneg one_lt_two (by exact_mod_cast hk)
  set P := 2 ^ (N - 1) with hP
  have hpow1 : 2 ^ (N + 1) = 4 * P := by
    rw [hP, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hpow2 : 2 ^ N = 2 * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  have key : d * (N + 1) ≤ 8 * D * N + 16 := by nlinarith
  have hnat : d * 2 ^ (N + 1) * (N + 1) ≤ 32 * (D * (N * P) + 2 ^ N) := by
    rw [hpow1, hpow2]
    have := Nat.mul_le_mul_right (4 * P) key
    nlinarith
  have hkle : (k : ℝ) ≤ 2 ^ (N + 1) := by exact_mod_cast hlt.le
  calc (d : ℝ) * k * logb 2 k / 32 ≤ (d : ℝ) * 2 ^ (N + 1) * ((N : ℝ) + 1) / 32 := by
        gcongr
    _ ≤ ((D * (N * P) + 2 ^ N : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have : ((d * 2 ^ (N + 1) * (N + 1) : ℕ) : ℝ) ≤ ((32 * (D * (N * P) + 2 ^ N) : ℕ) : ℝ) :=
          by exact_mod_cast hnat
        push_cast at this ⊢
        linarith

/-- **Csikós, Mustafa and Kupavskii (2019), Theorem 1 (a), p. 3**, without hypotheses: for all
`d ≥ 4` and `k ≥ 1` some finite set of at least `d k log₂ k / 32` points of `ℝ^d` is shattered by
the k-fold unions of closed half-spaces. -/
theorem exists_large_shatters_kUnion_closedHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kUnion (closedHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  have hmk : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨P, hP, hPc⟩ := exists_shatters_of_boxHitting (d' := d / 2) (d := d) (by omega)
    (by omega) hk hmk (boxHittingExact_dyadic (Nat.log 2 k) (d' := d / 2) (by omega)).boxHitting
  exact ⟨P, hP, hPc ▸ le_card_dyadic hd hk⟩

/-- Theorem 1 (a) for open half-spaces (Remark 2, p. 3). -/
theorem exists_large_shatters_kUnion_openHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kUnion (openHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  obtain ⟨P, hP, hPc⟩ := exists_large_shatters_kUnion_closedHalfSpaces hd hk
  exact ⟨P, shatters_kUnion_closedHalfSpaces_iff.1 hP, hPc⟩

/-- **Csikós, Mustafa and Kupavskii (2019), Theorem 1 (b), p. 3**: the same for the k-fold
intersections of closed half-spaces (by complementation, Remark 3). -/
theorem exists_large_shatters_kInter_closedHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kInter (closedHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  obtain ⟨P, hP, hPc⟩ := exists_large_shatters_kUnion_closedHalfSpaces hd hk
  exact ⟨P, shatters_kInter_closedHalfSpaces_of_kUnion hP, hPc⟩

/-- Theorem 1 (b) for open half-spaces. -/
theorem exists_large_shatters_kInter_openHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kInter (openHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  obtain ⟨P, hP, hPc⟩ := exists_large_shatters_kInter_closedHalfSpaces hd hk
  exact ⟨P, shatters_kInter_closedHalfSpaces_iff.1 hP, hPc⟩

/-- **Csikós, Mustafa and Kupavskii (2019), Theorem 1 (c), p. 3**: for all `d ≥ 4` and `k ≥ 1`
some finite set of at least `d k log₂ k / 32` points of `ℝ^d` is shattered by the k-fold symmetric
differences of closed half-spaces. -/
theorem exists_large_shatters_kSymmDiff_closedHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kSymmDiff (closedHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  have hmk : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨y, hy⟩ := exists_realizesDisjointly_closedHalfSpaces (d' := d / 2) (d := d) (by omega)
    (by omega) hmk (boxHittingExact_dyadic (Nat.log 2 k) (d' := d / 2) (by omega))
  obtain ⟨P, hP, hPc⟩ := hy.realizes_kSymmDiff.exists_shatters
  refine ⟨P, hP, ?_⟩
  rw [hPc, Fintype.card_fin]
  exact le_card_dyadic hd hk

/-- Theorem 1 (c) for open half-spaces. -/
theorem exists_large_shatters_kSymmDiff_openHalfSpaces {d k : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kSymmDiff (openHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  obtain ⟨P, hP, hPc⟩ := exists_large_shatters_kSymmDiff_closedHalfSpaces hd hk
  exact ⟨P, shatters_kSymmDiff_closedHalfSpaces_iff.1 hP, hPc⟩

/-! ### Non-vacuity -/

/-- Three levels in `ℝ³`: `32` boxes and `8` points. -/
example : BoxHittingExact 32 8 3 := boxHittingExact_dyadic 3 (d' := 3) (by norm_num)

/-- The smallest case of Lemma 3 (`n = 2`, `d' = 2`): three boxes in the plane and two points. -/
example : BoxHitting 3 2 2 := kupavskiiBoxLemma_two (n := 2) le_rfl

end CsikosMustafaKupavskii

end EmpiricalProcess
