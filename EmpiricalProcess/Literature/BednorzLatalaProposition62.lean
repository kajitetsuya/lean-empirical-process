/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSection5
import EmpiricalProcess.Literature.BednorzLatalaProposition62Sequence
import EmpiricalProcess.Literature.BednorzLatalaConstruction
import EmpiricalProcess.Literature.GaussianGammaTwo

/-!
# Proposition 6.2 of Bednorz and Latała and the Bernoulli conjecture

Section 6 ("Partition construction", pp. 1189–1194) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.Literature.BednorzLatala` (index set `I = Fin n`).

Starting from `A₀ = A₁ = {T}` with `u = t₀`, `J = I`, `k = j = j₀`, `p = 0`, each set `B` of
level `m ≥ 1` with data `(u, J, k, j, p)` is treated as in [BL14], p. 1192: if `1 ≤ p ≤ 2κ − 2`
it is kept with `p + 1`, if `p = 2κ − 1` it is kept with `p = 0`, and if `p = 0` it is split
by Corollary 5.3 (`decompFamily`, with `u'` a point of `B`), the pieces of type (C1) keeping the
data, those of type (C2) getting `p = 1`, `k = j = j + 2`, `u = u'`, `J = J'`, and those of type
(C3) getting `j + 1`. The construction is `partState`, the sets are `partSet`, and the labels
of the sets of level `m + 1` are `Nat.pair (label of level m) (index of the piece)`.

## Main declarations

* `exists_cover_decomp`: **Corollary 5.3** in terms of the conditions `DecompFirst` (C1),
  `DecompSecond` (C2) and `DecompThird` (C3), which pass to subsets.
* `partState`, `partSet`, `step_cases`: the construction and its one-step analysis.
* `partState_diam`: (P3) and (P4); `partState_succ_of_cnt_ne_one`,
  `partState_succ_of_cnt_eq_one`, `partState_jj_succ_of_cnt_ne_zero`,
  `partState_cnt_succ_of_ne`, `partState_cnt_of_succ_eq_zero`: (P5)–(P9);
  `partFunctional_succ_le`, `partFunctional_dec_of_cnt_eq_one`, `partFunctional_dec_far`,
  `partFunctional_dec_single`: `Fₙ ≤ F_{n−1}`, (P10) and (P11).
* `constructedPartition`: the construction as a `ChoppedPartition`; `constructedSeq`: the
  conditions `ChopSeq` for each point.
* `choppedPartitionExistence_of_le`: **Proposition 6.2** with display (23) for `r = 2^κ`,
  `κ ≥ 2`, `r ≥ 4 L₁₀²`; `choppedPartitionExistence`: the case `r = 2^92`.
* `bernoulliConjecture`: **Theorem 1.1** of [BL14] (the Bernoulli conjecture) for the index
  sets `Fin n`, with an explicit constant independent of `n`;
  `exists_finset_decomposition_gammaTwo_le`: its `γ₂` form for finite sets.

## Deviations from [BL14]

* `r = 2^κ` with `κ ≥ 2` and `4 L₁₀² ≤ r` (the paper: `κ` large enough that
  `r ≥ max(r₀, 4 L₁₀²)`; here `r₀ = L₁₀ ≤ 4 L₁₀²`); `r = 2^92` is enough
  (`four_mul_decompConstTen_sq_le`). All constants are explicit.
* Only the conditions that the proof of Theorem 1.1 uses are recorded (`ChoppedPartition`
  of `EmpiricalProcess.Literature.BednorzLatalaConstruction`); (P2) for `k`, (P4) and (P8)–(P11)
  are proved along the way for the construction.
* The pieces of Corollary 5.3 cover the set to be split and may overlap; the set of the next
  level containing `t` is the set of points of the current set with the same chosen piece
  index as `t`, a subset of that piece. The conditions (C1)–(C3) pass to subsets.
* (P11) is used with `D = A_{m'}(t)` and with `D = {t}` (the latter gives the bound on
  `sup aₙ`, which the paper states without naming `D`).
* The point `u'` of Corollary 5.3 and the arbitrary point of `B` are chosen by Hilbert's
  choice operator; `t₀` is such a point of `T`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal Pointwise

variable {n : ℕ}

/-! ### The three kinds of pieces of Corollary 5.3 -/

/-- The constant `L₁₀ = L₆ L₈` of Corollary 5.3. -/
noncomputable def decompConstTen : ℝ := coverDiamConst * windowSepConst

/-- The constant `L₁₁ = √2 L₆ L₈ / √(log 2)` of Corollary 5.3. -/
noncomputable def decompConstEleven : ℝ :=
  √2 * (coverDiamConst * windowSepConst) / √(Real.log 2)

/-- The constant `L₁₂ = √2 · 288 · 20000 / √(log 2)` of Corollary 5.3. -/
noncomputable def decompConstTwelve : ℝ := √2 * (288 * 20000) / √(Real.log 2)

theorem decompConstTen_pos : 0 < decompConstTen := by
  unfold decompConstTen
  have := two_le_coverDiamConst
  have := one_le_windowSepConst
  positivity

theorem decompConstEleven_pos : 0 < decompConstEleven := by
  unfold decompConstEleven
  have := two_le_coverDiamConst
  have := one_le_windowSepConst
  have := sqrt_log_two_pos
  positivity

theorem decompConstTwelve_pos : 0 < decompConstTwelve := by
  unfold decompConstTwelve
  have := sqrt_log_two_pos
  positivity

/-- `J' = {i ∈ J : |uᵢ − u'ᵢ| ≤ 2 r^{−k}}` (Corollary 5.3, (P6)). -/
noncomputable def windowCoords (r : ℕ) (J : Finset (Fin n)) (u u' : Fin n → ℝ) (k : ℤ) :
    Finset (Fin n) :=
  J.filter fun i ↦ |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k)

/-- Condition (C1) of Corollary 5.3 for a piece `A` of `B` at level `l + 1`. -/
def DecompFirst (r : ℕ) (B A : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u : Fin n → ℝ)
    (k j : ℤ) (l : ℕ) : Prop :=
  ∀ D ⊆ A, D.Nonempty →
    chopDiam r D J u k (j + 2) ≤
      ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) / decompConstTen) →
    chopFunctional r D J u k (j + 2) +
        ENNReal.ofReal (2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) / decompConstEleven) ≤
      chopFunctional r B J u k (j + 2)

/-- Condition (C2) of Corollary 5.3 for a piece `A` of `B` at level `l + 1` (with (C2a) in the
form `Δ(A, J', u', j + 2, j + 2) ≤ 2^{(l+1)/2} r^{−j−1}`). -/
def DecompSecond (r : ℕ) (B A : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u u' : Fin n → ℝ)
    (k j : ℤ) (l : ℕ) : Prop :=
  chopDiam r A (windowCoords r J u u' k) u' (j + 2) (j + 2) ≤
      ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1))) ∧
    chopFunctional r A (windowCoords r J u u' k) u' (j + 2) (j + 2) +
        ENNReal.ofReal (2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) / decompConstTwelve) ≤
      chopFunctional r B J u k (j + 1)

/-- Condition (C3) of Corollary 5.3 for a piece `A` at level `l + 1`. -/
def DecompThird (r : ℕ) (A : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (l : ℕ) : Prop :=
  chopDiam r A J u k (j + 1) ≤ ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)))

theorem DecompFirst.mono {r : ℕ} {B A A' : Set (Fin n → ℝ)} {J : Finset (Fin n)}
    {u : Fin n → ℝ} {k j : ℤ} {l : ℕ} (h : DecompFirst r B A J u k j l) (hA : A' ⊆ A) :
    DecompFirst r B A' J u k j l :=
  fun D hD ↦ h D (hD.trans hA)

theorem DecompSecond.mono {r : ℕ} {B A A' : Set (Fin n → ℝ)} {J : Finset (Fin n)}
    {u u' : Fin n → ℝ} {k j : ℤ} {l : ℕ} (h : DecompSecond r B A J u u' k j l) (hA : A' ⊆ A) :
    DecompSecond r B A' J u u' k j l :=
  ⟨(chopDiam_mono_set r hA _ _ _ _).trans h.1,
    le_trans (by gcongr; exact chopFunctional_mono_set r hA _ _ _ _) h.2⟩

theorem DecompThird.mono {r : ℕ} {A A' : Set (Fin n → ℝ)} {J : Finset (Fin n)}
    {u : Fin n → ℝ} {k j : ℤ} {l : ℕ} (h : DecompThird r A J u k j l) (hA : A' ⊆ A) :
    DecompThird r A' J u k j l :=
  (chopDiam_mono_set r hA _ _ _ _).trans h

/-- **Corollary 5.3** of [BL14] in terms of `DecompFirst`, `DecompSecond`, `DecompThird`. -/
theorem exists_cover_decomp {r : ℕ} (hr : 2 ≤ r) (hr₀ : decompConstTen ≤ r)
    (B : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u u' : Fin n → ℝ) {k j : ℤ} (hkj : k ≤ j)
    (l : ℕ) :
    ∃ A : Fin (2 ^ 2 ^ (l + 1)) → Set (Fin n → ℝ), (∀ p, A p ⊆ B) ∧ B ⊆ ⋃ p, A p ∧ ∀ p,
      DecompFirst r B (A p) J u k j l ∨ DecompSecond r B (A p) J u u' k j l ∨
        DecompThird r (A p) J u k j l := by
  obtain ⟨A, hAB, hcov, hA⟩ := exists_cover_chopFunctional_decomp hr hr₀ B J u u' hkj l
  refine ⟨A, hAB, hcov, fun p ↦ ?_⟩
  rcases hA p with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1.trans h.2.1, h.2.2⟩)
  · exact Or.inr (Or.inr h)

open scoped Classical in
/-- The decomposition of Corollary 5.3 chosen once for all data (empty pieces when the
hypotheses fail). -/
noncomputable def decompFamily (r : ℕ) (B : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u u' : Fin n → ℝ) (k j : ℤ) (l : ℕ) : Fin (2 ^ 2 ^ (l + 1)) → Set (Fin n → ℝ) :=
  if h : 2 ≤ r ∧ decompConstTen ≤ r ∧ k ≤ j then
    Classical.choose (exists_cover_decomp h.1 h.2.1 B J u u' h.2.2 l)
  else fun _ ↦ ∅

theorem decompFamily_spec {r : ℕ} (hr : 2 ≤ r) (hr₀ : decompConstTen ≤ r)
    (B : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u u' : Fin n → ℝ) {k j : ℤ} (hkj : k ≤ j)
    (l : ℕ) :
    (∀ p, decompFamily r B J u u' k j l p ⊆ B) ∧ B ⊆ ⋃ p, decompFamily r B J u u' k j l p ∧
      ∀ p, DecompFirst r B (decompFamily r B J u u' k j l p) J u k j l ∨
        DecompSecond r B (decompFamily r B J u u' k j l p) J u u' k j l ∨
        DecompThird r (decompFamily r B J u u' k j l p) J u k j l := by
  have h : 2 ≤ r ∧ decompConstTen ≤ r ∧ k ≤ j := ⟨hr, hr₀, hkj⟩
  unfold decompFamily
  simp only [h, and_self, dite_true]
  exact Classical.choose_spec (exists_cover_decomp h.1 h.2.1 B J u u' h.2.2 l)

/-! ### The construction -/

/-- The data attached to a point at some level of the construction: the label of its set, and
`uₙ`, `Jₙ`, `kₙ`, `jₙ`, `pₙ` of that set. -/
structure PartState (n : ℕ) where
  cell : ℕ
  cent : Fin n → ℝ
  coords : Finset (Fin n)
  kk : ℤ
  jj : ℤ
  cnt : ℕ

/-- The point `u'` of the set `B` used in Corollary 5.3. -/
noncomputable def splitPoint (B : Set (Fin n → ℝ)) : Fin n → ℝ := Classical.epsilon (· ∈ B)

/-- The decomposition of the set `B` with data `s` at level `m ≥ 1`. -/
noncomputable def splitFam (r m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ)) :
    Fin (2 ^ 2 ^ (m - 1 + 1)) → Set (Fin n → ℝ) :=
  decompFamily r B s.coords s.cent (splitPoint B) s.kk s.jj (m - 1)

/-- The piece with index `q` (empty for `q` out of range). -/
noncomputable def splitPiece (r m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ)) (q : ℕ) :
    Set (Fin n → ℝ) :=
  if hq : q < 2 ^ 2 ^ (m - 1 + 1) then splitFam r m s B ⟨q, hq⟩ else ∅

open scoped Classical in
/-- The index of a piece containing `t`. -/
noncomputable def splitIdx (r m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ))
    (t : Fin n → ℝ) : ℕ :=
  if h : ∃ q, t ∈ splitFam r m s B q then (Classical.choose h).val else 0

open scoped Classical in
/-- The index of the set of the next level containing `t`: `splitIdx` when `B` is split. -/
noncomputable def stepIdx (r m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ))
    (t : Fin n → ℝ) : ℕ :=
  if m ≠ 0 ∧ s.cnt = 0 then splitIdx r m s B t else 0

open scoped Classical in
/-- One step of the construction of the proof of Proposition 6.2 of [BL14] (p. 1192), for the
set `B` with data `s` at level `m`, and the piece index `q`. -/
noncomputable def nextState (r κ m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ)) (q : ℕ) :
    PartState n :=
  if m = 0 then { s with cell := Nat.pair s.cell 0 }
  else if s.cnt = 0 then
    if DecompFirst r B (splitPiece r m s B q) s.coords s.cent s.kk s.jj (m - 1) then
      { s with cell := Nat.pair s.cell q }
    else if DecompSecond r B (splitPiece r m s B q) s.coords s.cent (splitPoint B) s.kk s.jj
        (m - 1) then
      { cell := Nat.pair s.cell q, cent := splitPoint B,
        coords := windowCoords r s.coords s.cent (splitPoint B) s.kk, kk := s.jj + 2,
        jj := s.jj + 2, cnt := 1 }
    else { s with cell := Nat.pair s.cell q, jj := s.jj + 1 }
  else if s.cnt + 1 < 2 * κ then { s with cell := Nat.pair s.cell 0, cnt := s.cnt + 1 }
  else { s with cell := Nat.pair s.cell 0, cnt := 0 }

/-- The construction of the proof of Proposition 6.2 of [BL14] (pp. 1191–1192): the data of
the point `t` at level `m`. -/
noncomputable def partState (r κ : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ) (t₀ : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → PartState n
  | 0 => fun _ ↦ ⟨0, t₀, univ, j₀, j₀, 0⟩
  | m + 1 => fun t ↦
    nextState r κ m (partState r κ T j₀ t₀ m t)
      {x | x ∈ T ∧ (partState r κ T j₀ t₀ m x).cell = (partState r κ T j₀ t₀ m t).cell}
      (stepIdx r m (partState r κ T j₀ t₀ m t)
        {x | x ∈ T ∧ (partState r κ T j₀ t₀ m x).cell = (partState r κ T j₀ t₀ m t).cell} t)

section Construction

variable (r κ : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ) (t₀ : Fin n → ℝ)

/-- The set `Aₘ(t)` of the construction. -/
def partSet (m : ℕ) (t : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ T ∧ (partState r κ T j₀ t₀ m x).cell = (partState r κ T j₀ t₀ m t).cell}

theorem partState_succ (m : ℕ) (t : Fin n → ℝ) :
    partState r κ T j₀ t₀ (m + 1) t =
      nextState r κ m (partState r κ T j₀ t₀ m t) (partSet r κ T j₀ t₀ m t)
        (stepIdx r m (partState r κ T j₀ t₀ m t) (partSet r κ T j₀ t₀ m t) t) := rfl

theorem nextState_cell (m : ℕ) (s : PartState n) (B : Set (Fin n → ℝ)) (q : ℕ) :
    (nextState r κ m s B q).cell =
      Nat.pair s.cell (if m ≠ 0 ∧ s.cnt = 0 then q else 0) := by
  unfold nextState
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hc : s.cnt = 0
    · simp only [hm, hc, ite_false, ite_true, ne_eq, not_false_eq_true, and_self]
      split_ifs <;> rfl
    · simp only [hm, hc, ite_false, ne_eq, not_false_eq_true, and_false]
      split_ifs <;> rfl

theorem partState_cell_succ (m : ℕ) (t : Fin n → ℝ) :
    (partState r κ T j₀ t₀ (m + 1) t).cell =
      Nat.pair (partState r κ T j₀ t₀ m t).cell
        (stepIdx r m (partState r κ T j₀ t₀ m t) (partSet r κ T j₀ t₀ m t) t) := by
  rw [partState_succ, nextState_cell]
  congr 1
  unfold stepIdx
  split_ifs <;> rfl

/-- Points with the same label have the same data. -/
theorem partState_congr : ∀ m (s t : Fin n → ℝ),
    (partState r κ T j₀ t₀ m s).cell = (partState r κ T j₀ t₀ m t).cell →
      partState r κ T j₀ t₀ m s = partState r κ T j₀ t₀ m t
  | 0, _, _, _ => rfl
  | m + 1, s, t, h => by
    rw [partState_cell_succ, partState_cell_succ, Nat.pair_eq_pair] at h
    obtain ⟨h1, h2⟩ := h
    have ih := partState_congr m s t h1
    have hB : partSet r κ T j₀ t₀ m s = partSet r κ T j₀ t₀ m t := by
      unfold partSet; rw [h1]
    rw [partState_succ, partState_succ, ih, hB]
    rw [ih, hB] at h2
    rw [h2]

theorem partSet_succ_subset (m : ℕ) (t : Fin n → ℝ) :
    partSet r κ T j₀ t₀ (m + 1) t ⊆ partSet r κ T j₀ t₀ m t := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h := hx.2
  rw [partState_cell_succ, partState_cell_succ, Nat.pair_eq_pair] at h
  exact h.1

theorem mem_partSet {m : ℕ} {t : Fin n → ℝ} (ht : t ∈ T) : t ∈ partSet r κ T j₀ t₀ m t :=
  ⟨ht, rfl⟩

theorem partSet_subset (m : ℕ) (t : Fin n → ℝ) : partSet r κ T j₀ t₀ m t ⊆ T :=
  fun _ hx ↦ hx.1

/-- The labels of level `m`. -/
def labelSet : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => (labelSet m ×ˢ range (2 ^ 2 ^ m)).image fun x ↦ Nat.pair x.1 x.2

theorem card_labelSet_le : ∀ m, (labelSet m).card ≤ 2 ^ 2 ^ m
  | 0 => by simp [labelSet]
  | m + 1 => by
    unfold labelSet
    refine card_image_le.trans ?_
    rw [card_product, card_range, pow_succ, pow_mul, sq]
    exact Nat.mul_le_mul_right _ (card_labelSet_le m)

theorem splitIdx_lt {m : ℕ} (s : PartState n) (B : Set (Fin n → ℝ)) (t : Fin n → ℝ) :
    splitIdx r m s B t < 2 ^ 2 ^ (m - 1 + 1) := by
  unfold splitIdx
  split_ifs with h
  · exact (Classical.choose h).2
  · positivity

theorem cell_mem_labelSet : ∀ m (t : Fin n → ℝ),
    (partState r κ T j₀ t₀ m t).cell ∈ labelSet m
  | 0, _ => by simp [partState, labelSet]
  | m + 1, t => by
    rw [partState_cell_succ]
    unfold labelSet
    refine mem_image.2 ⟨((partState r κ T j₀ t₀ m t).cell,
      stepIdx r m (partState r κ T j₀ t₀ m t) (partSet r κ T j₀ t₀ m t) t),
      mem_product.2 ⟨cell_mem_labelSet m t, mem_range.2 ?_⟩, rfl⟩
    unfold stepIdx
    split_ifs with h
    · have := splitIdx_lt r (m := m) (partState r κ T j₀ t₀ m t) (partSet r κ T j₀ t₀ m t) t
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h.1)] at this
    · positivity

theorem encard_cell_le (m : ℕ) :
    ((fun t ↦ (partState r κ T j₀ t₀ m t).cell) '' T).encard ≤ 2 ^ 2 ^ m := by
  calc ((fun t ↦ (partState r κ T j₀ t₀ m t).cell) '' T).encard
      ≤ ((labelSet m : Finset ℕ) : Set ℕ).encard := by
        refine Set.encard_le_encard ?_
        rintro _ ⟨t, _, rfl⟩
        exact cell_mem_labelSet r κ T j₀ t₀ m t
    _ = (labelSet m).card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ 2 ^ 2 ^ m := by exact_mod_cast card_labelSet_le m

end Construction


section Steps

variable (r κ : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ) (t₀ : Fin n → ℝ)

theorem splitPoint_mem {B : Set (Fin n → ℝ)} (hB : B.Nonempty) : splitPoint B ∈ B :=
  Classical.epsilon_spec hB

theorem mem_splitPiece_splitIdx {m : ℕ} {s : PartState n} {B : Set (Fin n → ℝ)}
    (hcov : B ⊆ ⋃ q, splitFam r m s B q) {x : Fin n → ℝ} (hx : x ∈ B) :
    x ∈ splitPiece r m s B (splitIdx r m s B x) := by
  have h : ∃ q, x ∈ splitFam r m s B q := Set.mem_iUnion.1 (hcov hx)
  unfold splitIdx splitPiece
  simp only [h, dite_true, (Classical.choose h).2]
  exact Classical.choose_spec h

theorem splitPiece_subset {m : ℕ} {s : PartState n} {B : Set (Fin n → ℝ)}
    (hsub : ∀ q, splitFam r m s B q ⊆ B) (q : ℕ) : splitPiece r m s B q ⊆ B := by
  unfold splitPiece
  split_ifs
  · exact hsub _
  · exact Set.empty_subset _

variable {r} (hr : 2 ≤ r) (hr₀ : decompConstTen ≤ r)
include hr hr₀

/-- The six ways in which the data of a point change from level `m` to level `m + 1`
(the proof of Proposition 6.2 of [BL14], p. 1192). -/
theorem step_cases (m : ℕ) (t : Fin n → ℝ)
    (hkj : (partState r κ T j₀ t₀ m t).kk ≤ (partState r κ T j₀ t₀ m t).jj) :
    let s := partState r κ T j₀ t₀ m t
    let s' := partState r κ T j₀ t₀ (m + 1) t
    let B := partSet r κ T j₀ t₀ m t
    let B' := partSet r κ T j₀ t₀ (m + 1) t
    (m = 0 ∧ s'.cent = s.cent ∧ s'.coords = s.coords ∧ s'.kk = s.kk ∧ s'.jj = s.jj ∧
        s'.cnt = s.cnt) ∨
      (m ≠ 0 ∧ s.cnt = 0 ∧ (∃ A, B' ⊆ A ∧ A ⊆ B ∧ DecompFirst r B A s.coords s.cent s.kk s.jj
          (m - 1)) ∧
        s'.cent = s.cent ∧ s'.coords = s.coords ∧ s'.kk = s.kk ∧ s'.jj = s.jj ∧ s'.cnt = 0) ∨
      (m ≠ 0 ∧ s.cnt = 0 ∧ (∃ A, B' ⊆ A ∧ A ⊆ B ∧
          DecompSecond r B A s.coords s.cent (splitPoint B) s.kk s.jj (m - 1)) ∧
        s'.cent = splitPoint B ∧ s'.coords = windowCoords r s.coords s.cent (splitPoint B) s.kk ∧
        s'.kk = s.jj + 2 ∧ s'.jj = s.jj + 2 ∧ s'.cnt = 1) ∨
      (m ≠ 0 ∧ s.cnt = 0 ∧ (∃ A, B' ⊆ A ∧ A ⊆ B ∧ DecompThird r A s.coords s.cent s.kk s.jj
          (m - 1)) ∧
        s'.cent = s.cent ∧ s'.coords = s.coords ∧ s'.kk = s.kk ∧ s'.jj = s.jj + 1 ∧
        s'.cnt = 0) ∨
      (m ≠ 0 ∧ s.cnt ≠ 0 ∧ s.cnt + 1 < 2 * κ ∧
        s'.cent = s.cent ∧ s'.coords = s.coords ∧ s'.kk = s.kk ∧ s'.jj = s.jj ∧
        s'.cnt = s.cnt + 1) ∨
      (m ≠ 0 ∧ s.cnt ≠ 0 ∧ ¬ s.cnt + 1 < 2 * κ ∧
        s'.cent = s.cent ∧ s'.coords = s.coords ∧ s'.kk = s.kk ∧ s'.jj = s.jj ∧
        s'.cnt = 0) := by
  intro s s' B B'
  have hs' : s' = nextState r κ m s B (stepIdx r m s B t) := partState_succ r κ T j₀ t₀ m t
  by_cases hm : m = 0
  · left
    rw [hs']
    simp [nextState, hm]
  by_cases hc : s.cnt = 0
  · -- the set is split by Corollary 5.3
    have hstep : stepIdx r m s B t = splitIdx r m s B t := by
      unfold stepIdx; simp [hm, hc]
    obtain ⟨hsub, hcov, hcase⟩ := decompFamily_spec hr hr₀ B s.coords s.cent (splitPoint B) hkj
      (m - 1)
    set q := splitIdx r m s B t with hq
    set A := splitPiece r m s B q with hA
    have hAB : A ⊆ B := splitPiece_subset r hsub q
    have hB'A : B' ⊆ A := by
      intro x hx
      have hxc : (partState r κ T j₀ t₀ m x).cell = s.cell :=
        (Nat.pair_eq_pair.1 (by
          have := hx.2
          rwa [partState_cell_succ, partState_cell_succ] at this)).1
      have hPx : partState r κ T j₀ t₀ m x = s := partState_congr r κ T j₀ t₀ m x t hxc
      have hBx : partSet r κ T j₀ t₀ m x = B := by
        show partSet r κ T j₀ t₀ m x = partSet r κ T j₀ t₀ m t
        unfold partSet; rw [hxc]
      have hidx : stepIdx r m (partState r κ T j₀ t₀ m x) (partSet r κ T j₀ t₀ m x) x =
          stepIdx r m s B t := by
        have := hx.2
        rw [partState_cell_succ, partState_cell_succ] at this
        exact (Nat.pair_eq_pair.1 this).2
      rw [hPx, hBx, hstep] at hidx
      have hxB : x ∈ B := by rw [← hBx]; exact ⟨hx.1, rfl⟩
      have hmem := mem_splitPiece_splitIdx r hcov hxB
      unfold stepIdx at hidx
      simp only [ne_eq, hm, not_false_eq_true, hc, and_self, ite_true] at hidx
      rwa [hidx] at hmem
    have hAcase : DecompFirst r B A s.coords s.cent s.kk s.jj (m - 1) ∨
        DecompSecond r B A s.coords s.cent (splitPoint B) s.kk s.jj (m - 1) ∨
        DecompThird r A s.coords s.cent s.kk s.jj (m - 1) := by
      have hlt := splitIdx_lt r (m := m) s B t
      have : A = splitFam r m s B ⟨q, hlt⟩ := by rw [hA]; unfold splitPiece; rw [dite_eq_left hlt]
      rw [this]
      exact hcase _
    rw [hs', hstep]
    by_cases h1 : DecompFirst r B A s.coords s.cent s.kk s.jj (m - 1)
    · right; left
      refine ⟨hm, hc, ⟨A, hB'A, hAB, h1⟩, ?_⟩
      simp [nextState, hm, hc, ← hA, h1]
    by_cases h2 : DecompSecond r B A s.coords s.cent (splitPoint B) s.kk s.jj (m - 1)
    · right; right; left
      refine ⟨hm, hc, ⟨A, hB'A, hAB, h2⟩, ?_⟩
      simp [nextState, hm, hc, ← hA, h1, h2]
    · right; right; right; left
      have h3 : DecompThird r A s.coords s.cent s.kk s.jj (m - 1) := by
        rcases hAcase with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      refine ⟨hm, hc, ⟨A, hB'A, hAB, h3⟩, ?_⟩
      simp [nextState, hm, hc, ← hA, h1, h2]
  · rw [hs']
    by_cases hw : s.cnt + 1 < 2 * κ
    · right; right; right; right; left
      refine ⟨hm, hc, hw, ?_⟩
      simp [nextState, hm, hc, hw]
    · right; right; right; right; right
      refine ⟨hm, hc, hw, ?_⟩
      simp [nextState, hm, hc, hw]

end Steps


section Invariants

variable {r κ : ℕ} {T : Set (Fin n → ℝ)} {j₀ : ℤ} {t₀ : Fin n → ℝ} (hr : 2 ≤ r)
  (hr₀ : decompConstTen ≤ r)
include hr hr₀

theorem partState_kk_le_jj : ∀ m t,
    (partState r κ T j₀ t₀ m t).kk ≤ (partState r κ T j₀ t₀ m t).jj
  | 0, _ => le_rfl
  | m + 1, t => by
    have ih := partState_kk_le_jj m t
    have h := step_cases κ T j₀ t₀ hr hr₀ m t ih
    dsimp only at h
    rcases h with ⟨_, _, _, h3, h4, _⟩ | ⟨_, _, _, _, _, h3, h4, _⟩ | ⟨_, _, _, _, _, h3, h4, _⟩ |
      ⟨_, _, _, _, _, h3, h4, _⟩ | ⟨_, _, _, _, _, h3, h4, _⟩ | ⟨_, _, _, _, _, h3, h4, _⟩ <;>
      omega

theorem partState_cnt_lt (hκ : 1 ≤ κ) : ∀ m t, (partState r κ T j₀ t₀ m t).cnt < 2 * κ
  | 0, _ => by show 0 < 2 * κ; omega
  | m + 1, t => by
    have ih := partState_cnt_lt hκ m t
    have h := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
    dsimp only at h
    rcases h with ⟨_, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
      ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, h, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ <;>
      omega

theorem partState_cent_mem (ht₀ : t₀ ∈ T) : ∀ m, ∀ t ∈ T, (partState r κ T j₀ t₀ m t).cent ∈ T
  | 0, _, _ => ht₀
  | m + 1, t, ht => by
    have ih := partState_cent_mem ht₀ m t ht
    have h := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
    dsimp only at h
    rcases h with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩
    · rwa [h1]
    · rwa [h1]
    · rw [h1]
      exact partSet_subset r κ T j₀ t₀ m t
        (splitPoint_mem ⟨t, mem_partSet r κ T j₀ t₀ ht⟩)
    · rwa [h1]
    · rwa [h1]
    · rwa [h1]

omit hr hr₀ in
theorem partSet_anti {m m' : ℕ} (h : m ≤ m') (t : Fin n → ℝ) :
    partSet r κ T j₀ t₀ m' t ⊆ partSet r κ T j₀ t₀ m t := by
  induction m', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ m' _ ih => exact (partSet_succ_subset r κ T j₀ t₀ m' t).trans ih

/-- (P3) and (P4) of [BL14] (p. 1190): `pₘ = 0 ⇒ Δ(Aₘ, Jₘ, uₘ, kₘ, jₘ) ≤ 2^{m/2} r^{−jₘ}` and
`pₘ > 0 ⇒ Δ(Aₘ, Jₘ, uₘ, kₘ, jₘ) ≤ 2^{(m − pₘ)/2} r^{−jₘ+1}`. -/
theorem partState_diam (hκ : 1 ≤ κ) (hrk : (r : ℝ) = 2 ^ κ)
    (hT : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀))) : ∀ m t,
    ((partState r κ T j₀ t₀ m t).cnt = 0 →
      chopDiam r (partSet r κ T j₀ t₀ m t) (partState r κ T j₀ t₀ m t).coords
        (partState r κ T j₀ t₀ m t).cent (partState r κ T j₀ t₀ m t).kk
        (partState r κ T j₀ t₀ m t).jj ≤
        ENNReal.ofReal (√2 ^ m * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).jj))) ∧
    ((partState r κ T j₀ t₀ m t).cnt ≠ 0 →
      chopDiam r (partSet r κ T j₀ t₀ m t) (partState r κ T j₀ t₀ m t).coords
        (partState r κ T j₀ t₀ m t).cent (partState r κ T j₀ t₀ m t).kk
        (partState r κ T j₀ t₀ m t).jj ≤
        ENNReal.ofReal (√2 ^ m * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).jj + 1) /
          √2 ^ (partState r κ T j₀ t₀ m t).cnt))
  | 0, t => by
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
    exact chopDiam_le_of_lTwoDiam_le hT (partSet_subset r κ T j₀ t₀ 0 t) _ _ _ _
  | m + 1, t => by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hs2 : (1 : ℝ) ≤ √2 := Real.one_lt_sqrt_two.le
    have hs2p : (0 : ℝ) < √2 := by positivity
    have ih := partState_diam hκ hrk hT m t
    set s := partState r κ T j₀ t₀ m t with hs
    set s' := partState r κ T j₀ t₀ (m + 1) t with hs'
    have hB' : partSet r κ T j₀ t₀ (m + 1) t ⊆ partSet r κ T j₀ t₀ m t :=
      partSet_succ_subset r κ T j₀ t₀ m t
    have hmono : ∀ x : ℝ, 0 ≤ x → √2 ^ m * x ≤ √2 ^ (m + 1) * x := fun x hx ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs2 (Nat.le_succ m)) hx
    have h := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
    dsimp only at h
    rcases h with ⟨hm, h1, h2, h3, h4, h5⟩ | ⟨hm, hc, ⟨A, hBA, _, hA⟩, h1, h2, h3, h4, h5⟩ |
      ⟨hm, hc, ⟨A, hBA, _, hA⟩, h1, h2, h3, h4, h5⟩ |
      ⟨hm, hc, ⟨A, hBA, _, hA⟩, h1, h2, h3, h4, h5⟩ |
      ⟨hm, hc, hw, h1, h2, h3, h4, h5⟩ | ⟨hm, hc, hw, h1, h2, h3, h4, h5⟩
    · -- level `0 → 1`
      subst hm
      have hc : s.cnt = 0 := rfl
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd (h5.trans hc) h⟩
      rw [h1, h2, h3, h4]
      refine (chopDiam_mono_set r hB' _ _ _ _).trans ((ih.1 hc).trans ?_)
      exact ENNReal.ofReal_le_ofReal (hmono _ (zpow_pos hr0 _).le)
    · -- (C1)
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h5 h⟩
      rw [h1, h2, h3, h4]
      refine (chopDiam_mono_set r hB' _ _ _ _).trans ((ih.1 hc).trans ?_)
      exact ENNReal.ofReal_le_ofReal (hmono _ (zpow_pos hr0 _).le)
    · -- (C2)
      refine ⟨fun h ↦ absurd h5 (by rw [h]; omega), fun _ ↦ ?_⟩
      rw [h1, h2, h3, h4, h5]
      refine (chopDiam_mono_set r hBA _ _ _ _).trans (hA.1.trans (le_of_eq ?_))
      congr 1
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm), pow_succ, pow_one,
        show -(s.jj + 2) + 1 = -(s.jj + 1) by ring]
      field_simp
      rfl
    · -- (C3)
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h5 h⟩
      rw [h1, h2, h3, h4]
      refine (chopDiam_mono_set r hBA _ _ _ _).trans (hA.trans ?_)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
      exact ENNReal.ofReal_le_ofReal (hmono _ (zpow_pos hr0 _).le)
    · -- the counter goes on
      refine ⟨fun h ↦ absurd h5 (by rw [h]; omega), fun _ ↦ ?_⟩
      rw [h1, h2, h3, h4, h5]
      refine (chopDiam_mono_set r hB' _ _ _ _).trans ((ih.2 hc).trans (le_of_eq ?_))
      congr 1
      rw [pow_succ, pow_succ]
      field_simp
      simp only [← hs]
      ring
    · -- the counter ends: (P4) gives (P3), since `2^{(2κ)/2} = r`
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h5 h⟩
      have hcnt := partState_cnt_lt (T := T) (j₀ := j₀) (t₀ := t₀) hr hr₀ hκ m t
      have hc2 : s.cnt + 1 = 2 * κ := by
        have : s.cnt < 2 * κ := hcnt
        have hw' : ¬ s.cnt + 1 < 2 * κ := hw
        omega
      rw [h1, h2, h3, h4]
      refine (chopDiam_mono_set r hB' _ _ _ _).trans ((ih.2 hc).trans (le_of_eq ?_))
      congr 1
      have hpow : √2 ^ (s.cnt + 1) = r := by
        rw [hc2, pow_mul, Real.sq_sqrt (by norm_num), hrk]
      rw [zpow_add_one₀ hr0.ne', pow_succ]
      rw [pow_succ] at hpow
      field_simp
      rw [← hpow]
      ring

end Invariants


section Conditions

variable {r κ : ℕ} {T : Set (Fin n → ℝ)} {j₀ : ℤ} {t₀ : Fin n → ℝ} (hr : 2 ≤ r)
  (hr₀ : decompConstTen ≤ r)
include hr hr₀

theorem partState_jj_succ (m : ℕ) (t : Fin n → ℝ) :
    (partState r κ T j₀ t₀ m t).jj ≤ (partState r κ T j₀ t₀ (m + 1) t).jj ∧
      (partState r κ T j₀ t₀ (m + 1) t).jj ≤ (partState r κ T j₀ t₀ m t).jj + 2 := by
  have h := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at h
  rcases h with ⟨_, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, h4, _⟩ |
    ⟨_, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, h4, _⟩ <;>
    omega

/-- (P5) of [BL14]. -/
theorem partState_succ_of_cnt_ne_one (m : ℕ) (t : Fin n → ℝ)
    (h : (partState r κ T j₀ t₀ (m + 1) t).cnt ≠ 1) :
    (partState r κ T j₀ t₀ (m + 1) t).cent = (partState r κ T j₀ t₀ m t).cent ∧
      (partState r κ T j₀ t₀ (m + 1) t).kk = (partState r κ T j₀ t₀ m t).kk ∧
      (partState r κ T j₀ t₀ (m + 1) t).coords = (partState r κ T j₀ t₀ m t).coords := by
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at hs
  rcases hs with ⟨_, h1, h2, h3, _⟩ | ⟨_, _, _, h1, h2, h3, _⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
    ⟨_, _, _, h1, h2, h3, _⟩ | ⟨_, _, _, h1, h2, h3, _⟩ | ⟨_, _, _, h1, h2, h3, _⟩
  · exact ⟨h1, h3, h2⟩
  · exact ⟨h1, h3, h2⟩
  · exact absurd h5 h
  · exact ⟨h1, h3, h2⟩
  · exact ⟨h1, h3, h2⟩
  · exact ⟨h1, h3, h2⟩

/-- (P6) of [BL14]. -/
theorem partState_succ_of_cnt_eq_one (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T)
    (h : (partState r κ T j₀ t₀ (m + 1) t).cnt = 1) :
    (partState r κ T j₀ t₀ m (partState r κ T j₀ t₀ (m + 1) t).cent).cell =
        (partState r κ T j₀ t₀ m t).cell ∧
      (partState r κ T j₀ t₀ (m + 1) t).jj = (partState r κ T j₀ t₀ m t).jj + 2 ∧
      (partState r κ T j₀ t₀ (m + 1) t).coords =
        (partState r κ T j₀ t₀ m t).coords.filter fun i ↦
          |(partState r κ T j₀ t₀ (m + 1) t).cent i - (partState r κ T j₀ t₀ m t).cent i| ≤
            2 * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).kk) := by
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at hs
  rcases hs with ⟨_, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, _, h1, h2, _, h4, _⟩ |
    ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, hc, _, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩
  · have : (partState r κ T j₀ t₀ m t).cnt = 0 := by
      rcases m with _ | m
      · rfl
      · omega
    omega
  · omega
  · refine ⟨?_, h4, ?_⟩
    · rw [h1]
      exact (splitPoint_mem ⟨t, mem_partSet r κ T j₀ t₀ ht⟩).2
    · rw [h2, h1]
      unfold windowCoords
      exact Finset.filter_congr fun i _ ↦ by rw [abs_sub_comm]
  · omega
  · omega
  · omega

/-- (P7) of [BL14]. -/
theorem partState_jj_succ_of_cnt_ne_zero (m : ℕ) (t : Fin n → ℝ)
    (h : (partState r κ T j₀ t₀ m t).cnt ≠ 0) :
    (partState r κ T j₀ t₀ (m + 1) t).jj = (partState r κ T j₀ t₀ m t).jj := by
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at hs
  rcases hs with ⟨hm, _, _, _, h4, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
    ⟨_, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, h4, _⟩
  · exact h4
  · exact absurd hc h
  · exact absurd hc h
  · exact absurd hc h
  · exact h4
  · exact h4

/-- (P8) of [BL14]. -/
theorem partState_cnt_succ_of_ne (m : ℕ) (t : Fin n → ℝ)
    (h : (partState r κ T j₀ t₀ (m + 1) t).cnt ≠ 0) :
    (partState r κ T j₀ t₀ (m + 1) t).cnt = (partState r κ T j₀ t₀ m t).cnt + 1 := by
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at hs
  rcases hs with ⟨hm, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, hc, _, _, _, _, _, h5⟩ |
    ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩
  · subst hm
    exact absurd (h5.trans rfl) h
  · exact absurd h5 h
  · omega
  · exact absurd h5 h
  · exact h5
  · exact absurd h5 h

/-- (P9) of [BL14]. -/
theorem partState_cnt_of_succ_eq_zero (m : ℕ) (t : Fin n → ℝ)
    (h : (partState r κ T j₀ t₀ (m + 1) t).cnt = 0) (hκ : 1 ≤ κ) :
    ((partState r κ T j₀ t₀ m t).cnt = 0 ∨ (partState r κ T j₀ t₀ m t).cnt + 1 = 2 * κ) ∧
      (partState r κ T j₀ t₀ (m + 1) t).jj ≤ (partState r κ T j₀ t₀ m t).jj + 1 := by
  have hlt := partState_cnt_lt (T := T) (j₀ := j₀) (t₀ := t₀) hr hr₀ hκ m t
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t (partState_kk_le_jj hr hr₀ m t)
  dsimp only at hs
  rcases hs with ⟨hm, _, _, _, h4, h5⟩ | ⟨_, hc, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
    ⟨_, hc, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, _, h5⟩ | ⟨_, _, hw, _, _, _, h4, _⟩
  · subst hm; exact ⟨Or.inl rfl, by omega⟩
  · exact ⟨Or.inl hc, by omega⟩
  · omega
  · exact ⟨Or.inl hc, by omega⟩
  · omega
  · exact ⟨Or.inr (by omega), by omega⟩

/-- The parameters `u, k, J` do not change along a run of `p = 0` (P5). -/
theorem partState_params_const {m m' : ℕ} (t : Fin n → ℝ)
    (hzero : ∀ i, m ≤ i → i ≤ m' → (partState r κ T j₀ t₀ i t).cnt = 0) :
    ∀ i, m ≤ i → i ≤ m' →
      (partState r κ T j₀ t₀ i t).cent = (partState r κ T j₀ t₀ m t).cent ∧
      (partState r κ T j₀ t₀ i t).kk = (partState r κ T j₀ t₀ m t).kk ∧
      (partState r κ T j₀ t₀ i t).coords = (partState r κ T j₀ t₀ m t).coords := by
  intro i hi hi'
  induction i, hi using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | succ i hmi ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨g1, g2, g3⟩ := partState_succ_of_cnt_ne_one hr hr₀ i t
      (by rw [hzero (i + 1) (by omega) hi']; omega)
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3⟩

end Conditions

/-! ### The functionals `Fₘ(t)` -/

/-- `Fₘ(t) = F(Aₘ(t), Jₘ(t), uₘ(t), kₘ(t), jₘ(t))` (proof of Proposition 6.2 of [BL14],
p. 1191). -/
noncomputable def partFunctional (r κ : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ) (t₀ : Fin n → ℝ)
    (m : ℕ) (t : Fin n → ℝ) : ℝ≥0∞ :=
  chopFunctional r (partSet r κ T j₀ t₀ m t) (partState r κ T j₀ t₀ m t).coords
    (partState r κ T j₀ t₀ m t).cent (partState r κ T j₀ t₀ m t).kk
    (partState r κ T j₀ t₀ m t).jj

theorem chopDiam_singleton (r : ℕ) (t : Fin n → ℝ) (J : Finset (Fin n)) (u : Fin n → ℝ)
    (k j : ℤ) : chopDiam r {t} J u k j = 0 := by
  unfold chopDiam
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  have : chopDistSq r J u k j t t = 0 := by simp [chopDistSq]
  simp [this]

section Functionals

variable {r κ : ℕ} {T : Set (Fin n → ℝ)} {j₀ : ℤ} {t₀ : Fin n → ℝ} (hr : 2 ≤ r)
  (hr₀ : decompConstTen ≤ r)
include hr hr₀

omit hr hr₀ in
theorem partFunctional_le_bernoulliB (m : ℕ) (t : Fin n → ℝ) :
    partFunctional r κ T j₀ t₀ m t ≤ bernoulliB T :=
  (chopFunctional_le_bernoulliB r _ _ _ _ _).trans
    (bernoulliB_mono (partSet_subset r κ T j₀ t₀ m t))

/-- `Fₘ(t) ≤ F_{m−1}(t)` ([BL14], p. 1192). -/
theorem partFunctional_succ_le (m : ℕ) (t : Fin n → ℝ) :
    partFunctional r κ T j₀ t₀ (m + 1) t ≤ partFunctional r κ T j₀ t₀ m t := by
  have hr1 : 1 ≤ r := by omega
  have hkj := partState_kk_le_jj (T := T) (j₀ := j₀) (t₀ := t₀) (κ := κ) hr hr₀ m t
  have hB' := partSet_succ_subset r κ T j₀ t₀ m t
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t hkj
  dsimp only at hs
  unfold partFunctional
  rcases hs with ⟨_, h1, h2, h3, h4, _⟩ | ⟨_, _, _, h1, h2, h3, h4, _⟩ |
    ⟨_, _, ⟨A, hBA, _, hA⟩, h1, h2, h3, h4, _⟩ | ⟨_, _, _, h1, h2, h3, h4, _⟩ |
    ⟨_, _, _, h1, h2, h3, h4, _⟩ | ⟨_, _, _, h1, h2, h3, h4, _⟩
  · rw [h1, h2, h3, h4]; exact chopFunctional_mono_set r hB' _ _ _ _
  · rw [h1, h2, h3, h4]; exact chopFunctional_mono_set r hB' _ _ _ _
  · rw [h1, h2, h3, h4]
    refine (chopFunctional_mono_set r hBA _ _ _ _).trans (le_trans le_self_add (hA.2.trans ?_))
    exact chopFunctional_anti_right hr1 _ _ _ hkj (by omega)
  · rw [h1, h2, h3, h4]
    exact (chopFunctional_mono_set r hB' _ _ _ _).trans
      (chopFunctional_anti_right hr1 _ _ _ hkj (by omega))
  · rw [h1, h2, h3, h4]; exact chopFunctional_mono_set r hB' _ _ _ _
  · rw [h1, h2, h3, h4]; exact chopFunctional_mono_set r hB' _ _ _ _

/-- (P10) of [BL14] (p. 1191). -/
theorem partFunctional_dec_of_cnt_eq_one (m : ℕ) (t : Fin n → ℝ)
    (h : (partState r κ T j₀ t₀ (m + 1) t).cnt = 1) :
    partFunctional r κ T j₀ t₀ (m + 1) t +
        ENNReal.ofReal (2 ^ m * (r : ℝ) ^ (-(partState r κ T j₀ t₀ (m + 1) t).jj + 1) /
          decompConstTwelve) ≤
      partFunctional r κ T j₀ t₀ m t := by
  have hr1 : 1 ≤ r := by omega
  have hkj := partState_kk_le_jj (T := T) (j₀ := j₀) (t₀ := t₀) (κ := κ) hr hr₀ m t
  have hs := step_cases κ T j₀ t₀ hr hr₀ m t hkj
  dsimp only at hs
  unfold partFunctional
  rcases hs with ⟨hm, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
    ⟨hm, _, ⟨A, hBA, _, hA⟩, h1, h2, h3, h4, _⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
    ⟨_, hc, _, _, _, _, _, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩
  · subst hm
    have h0 : (partState r κ T j₀ t₀ 0 t).cnt = 0 := rfl
    omega
  · omega
  · rw [h1, h2, h3, h4]
    have e : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)
    have hA2 := hA.2
    rw [e, show -((partState r κ T j₀ t₀ m t).jj + 1) =
      -((partState r κ T j₀ t₀ m t).jj + 2) + 1 by ring] at hA2
    calc _ ≤ chopFunctional r A (windowCoords r (partState r κ T j₀ t₀ m t).coords
            (partState r κ T j₀ t₀ m t).cent (splitPoint (partSet r κ T j₀ t₀ m t))
            (partState r κ T j₀ t₀ m t).kk)
            (splitPoint (partSet r κ T j₀ t₀ m t)) ((partState r κ T j₀ t₀ m t).jj + 2)
            ((partState r κ T j₀ t₀ m t).jj + 2) +
          ENNReal.ofReal (2 ^ m * (r : ℝ) ^ (-((partState r κ T j₀ t₀ m t).jj + 2) + 1) /
            decompConstTwelve) := by
          gcongr; exact chopFunctional_mono_set r hBA _ _ _ _
      _ ≤ _ := hA2
      _ ≤ _ := chopFunctional_anti_right hr1 _ _ _ hkj (by omega)
  · omega
  · omega
  · omega

end Functionals


section Eleven

variable {r κ : ℕ} {T : Set (Fin n → ℝ)} {j₀ : ℤ} {t₀ : Fin n → ℝ} (hr : 2 ≤ r)
  (hr₀ : decompConstTen ≤ r)
include hr hr₀

/-- The split at level `m₁ ≥ 1` with `p_{m₁} = p_{m₁+1} = 0` and `j_{m₁+1} = j_{m₁}` gave a
piece of type (C1), whose condition is (P11) of [BL14] (p. 1191). -/
theorem exists_decompFirst {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (t : Fin n → ℝ)
    (hp : (partState r κ T j₀ t₀ m₁ t).cnt = 0)
    (hj : (partState r κ T j₀ t₀ (m₁ + 1) t).jj = (partState r κ T j₀ t₀ m₁ t).jj) :
    (∃ A, partSet r κ T j₀ t₀ (m₁ + 1) t ⊆ A ∧
      DecompFirst r (partSet r κ T j₀ t₀ m₁ t) A (partState r κ T j₀ t₀ m₁ t).coords
        (partState r κ T j₀ t₀ m₁ t).cent (partState r κ T j₀ t₀ m₁ t).kk
        (partState r κ T j₀ t₀ m₁ t).jj (m₁ - 1)) ∧
      (partState r κ T j₀ t₀ (m₁ + 1) t).cent = (partState r κ T j₀ t₀ m₁ t).cent ∧
      (partState r κ T j₀ t₀ (m₁ + 1) t).coords = (partState r κ T j₀ t₀ m₁ t).coords ∧
      (partState r κ T j₀ t₀ (m₁ + 1) t).kk = (partState r κ T j₀ t₀ m₁ t).kk := by
  have hs := step_cases κ T j₀ t₀ hr hr₀ m₁ t (partState_kk_le_jj hr hr₀ m₁ t)
  dsimp only at hs
  rcases hs with ⟨hm, _⟩ | ⟨_, _, ⟨A, hBA, _, hA⟩, h1, h2, h3, _, _⟩ | ⟨_, _, _, _, _, _, _, h5⟩ |
    ⟨_, _, _, _, _, _, h4, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩
  · omega
  · exact ⟨⟨A, hBA, hA⟩, h1, h2, h3⟩
  · omega
  · omega
  · exact absurd hp hc
  · exact absurd hp hc

/-- (P11) of [BL14] (p. 1191) with (P3) and (P5), as used in case 4 of the proof of (23)
(p. 1194): `D = A_{m'}(t)`. -/
theorem partFunctional_dec_far (hκ : 1 ≤ κ) (hrk : (r : ℝ) = 2 ^ κ)
    (hT : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀))) {m : ℕ} (hm : 2 ≤ m) {t : Fin n → ℝ}
    (ht : t ∈ T) (hpm : (partState r κ T j₀ t₀ m t).cnt = 0)
    (hpm' : (partState r κ T j₀ t₀ (m - 1) t).cnt = 0)
    (hjm : (partState r κ T j₀ t₀ m t).jj = (partState r κ T j₀ t₀ (m - 1) t).jj) {m' : ℕ}
    (hmm : m ≤ m') (hzero : ∀ i, m ≤ i → i ≤ m' → (partState r κ T j₀ t₀ i t).cnt = 0)
    (hj' : (partState r κ T j₀ t₀ m' t).jj = (partState r κ T j₀ t₀ m t).jj + 2)
    (hdiam : √2 ^ m' * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m' t).jj) ≤
      √2 ^ (m - 1) * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).jj - 1) / decompConstTen) :
    partFunctional r κ T j₀ t₀ m' t +
        ENNReal.ofReal (2 ^ (m - 1) * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).jj - 1) /
          decompConstEleven) ≤
      partFunctional r κ T j₀ t₀ (m - 1) t := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  obtain ⟨⟨A, hBA, hA⟩, h1, h2, h3⟩ :=
    exists_decompFirst hr hr₀ (by omega) t hpm' hjm
  obtain ⟨g1, g2, g3⟩ := partState_params_const hr hr₀ t hzero m' hmm le_rfl
  have hkj := partState_kk_le_jj (T := T) (j₀ := j₀) (t₀ := t₀) (κ := κ) hr hr₀ m₁ t
  set D := partSet r κ T j₀ t₀ m' t with hD
  have hDA : D ⊆ A := (partSet_anti hmm t).trans hBA
  have hDne : D.Nonempty := ⟨t, mem_partSet r κ T j₀ t₀ ht⟩
  -- the diameter of `D` by (P3) at level `m'`
  have hP3 := (partState_diam hr hr₀ hκ hrk hT m' t).1 (hzero m' hmm le_rfl)
  rw [g1, g2, g3, h1, h2, h3, hj', hjm] at hP3
  rw [hjm] at hdiam hj'
  have hDdiam : chopDiam r D (partState r κ T j₀ t₀ m₁ t).coords (partState r κ T j₀ t₀ m₁ t).cent
      (partState r κ T j₀ t₀ m₁ t).kk ((partState r κ T j₀ t₀ m₁ t).jj + 2) ≤
      ENNReal.ofReal (√2 ^ (m₁ - 1 + 1) * (r : ℝ) ^ (-((partState r κ T j₀ t₀ m₁ t).jj + 1)) /
        decompConstTen) := by
    refine hP3.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m₁), show -((partState r κ T j₀ t₀ m₁ t).jj + 1) =
      -(partState r κ T j₀ t₀ m₁ t).jj - 1 by ring]
    rw [hj'] at hdiam
    exact hdiam
  have hdec := hA D hDA hDne hDdiam
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m₁), show -((partState r κ T j₀ t₀ m₁ t).jj + 1) =
      -(partState r κ T j₀ t₀ m₁ t).jj - 1 by ring] at hdec
  unfold partFunctional
  rw [g1, g2, g3, h1, h2, h3, hj', hjm]
  exact hdec.trans (chopFunctional_anti_right hr1 _ _ _ hkj (by omega))

/-- (P11) of [BL14] for `D = {t}`, used for the bound on `sup aₙ` (p. 1192). -/
theorem partFunctional_dec_single {m : ℕ} (hm : 2 ≤ m) {t : Fin n → ℝ} (ht : t ∈ T)
    (hpm : (partState r κ T j₀ t₀ m t).cnt = 0)
    (hpm' : (partState r κ T j₀ t₀ (m - 1) t).cnt = 0)
    (hjm : (partState r κ T j₀ t₀ m t).jj = (partState r κ T j₀ t₀ (m - 1) t).jj) :
    ENNReal.ofReal (2 ^ (m - 1) * (r : ℝ) ^ (-(partState r κ T j₀ t₀ m t).jj - 1) /
        decompConstEleven) ≤
      partFunctional r κ T j₀ t₀ (m - 1) t := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  obtain ⟨⟨A, hBA, hA⟩, -, -, -⟩ := exists_decompFirst hr hr₀ (by omega) t hpm' hjm
  have hkj := partState_kk_le_jj (T := T) (j₀ := j₀) (t₀ := t₀) (κ := κ) hr hr₀ m₁ t
  have htA : ({t} : Set (Fin n → ℝ)) ⊆ A :=
    Set.singleton_subset_iff.2 (hBA (mem_partSet r κ T j₀ t₀ ht))
  have hdec := hA {t} htA (Set.singleton_nonempty t) (by rw [chopDiam_singleton]; exact zero_le)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m₁),
    show -((partState r κ T j₀ t₀ m₁ t).jj + 1) = -(partState r κ T j₀ t₀ m₁ t).jj - 1 by ring]
    at hdec
  rw [hjm]
  unfold partFunctional
  exact le_trans le_add_self (hdec.trans (chopFunctional_anti_right hr1 _ _ _ hkj (by omega)))

end Eleven

/-! ### Proposition 6.2 -/

/-- The partition of the proof of Proposition 6.2 of [BL14] (pp. 1191–1192) as a
`ChoppedPartition`. -/
noncomputable def constructedPartition {r : ℕ} (κ : ℕ) {T : Set (Fin n → ℝ)} {j₀ : ℤ}
    (t₀ : Fin n → ℝ) (hr : 2 ≤ r) (hr₀ : decompConstTen ≤ r) (hκ : 1 ≤ κ)
    (hrk : (r : ℝ) = 2 ^ κ) (hT : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀)))
    (ht₀ : T.Nonempty → t₀ ∈ T) : ChoppedPartition r T j₀ where
  cell m t := (partState r κ T j₀ t₀ m t).cell
  cent m t := (partState r κ T j₀ t₀ m t).cent
  coords m t := (partState r κ T j₀ t₀ m t).coords
  kk m t := (partState r κ T j₀ t₀ m t).kk
  jj m t := (partState r κ T j₀ t₀ m t).jj
  cnt m t := (partState r κ T j₀ t₀ m t).cnt
  cell_zero _ _ _ _ := rfl
  cell_succ m s _ t _ h := by
    have h' : (partState r κ T j₀ t₀ (m + 1) s).cell = (partState r κ T j₀ t₀ (m + 1) t).cell :=
      h
    rw [partState_cell_succ, partState_cell_succ, Nat.pair_eq_pair] at h'
    exact h'.1
  encard_cell m := encard_cell_le r κ T j₀ t₀ m
  cent_congr m s _ t _ h := by
    show (partState r κ T j₀ t₀ m s).cent = (partState r κ T j₀ t₀ m t).cent
    rw [partState_congr r κ T j₀ t₀ m s t h]
  coords_congr m s _ t _ h := by
    show (partState r κ T j₀ t₀ m s).coords = (partState r κ T j₀ t₀ m t).coords
    rw [partState_congr r κ T j₀ t₀ m s t h]
  kk_congr m s _ t _ h := by
    show (partState r κ T j₀ t₀ m s).kk = (partState r κ T j₀ t₀ m t).kk
    rw [partState_congr r κ T j₀ t₀ m s t h]
  jj_congr m s _ t _ h := by
    show (partState r κ T j₀ t₀ m s).jj = (partState r κ T j₀ t₀ m t).jj
    rw [partState_congr r κ T j₀ t₀ m s t h]
  cnt_congr m s _ t _ h := by
    show (partState r κ T j₀ t₀ m s).cnt = (partState r κ T j₀ t₀ m t).cnt
    rw [partState_congr r κ T j₀ t₀ m s t h]
  cent_mem m t ht := partState_cent_mem hr hr₀ (ht₀ ⟨t, ht⟩) m t ht
  kk_le_jj m t _ := partState_kk_le_jj hr hr₀ m t
  coords_zero _ _ := rfl
  jj_zero _ _ := rfl
  jj_le_succ m t _ := (partState_jj_succ hr hr₀ m t).1
  jj_succ_le m t _ := (partState_jj_succ hr hr₀ m t).2
  chopDiam_le m t _ hc := (partState_diam hr hr₀ hκ hrk hT m t).1 hc
  succ_of_cnt_ne_one m t _ h := by
    obtain ⟨h1, h2, h3⟩ := partState_succ_of_cnt_ne_one hr hr₀ m t h
    exact ⟨h1, h2, h3⟩
  succ_of_cnt_eq_one m t ht h := partState_succ_of_cnt_eq_one hr hr₀ m ht h
  jj_succ_of_cnt_ne_zero m t _ h := partState_jj_succ_of_cnt_ne_zero hr hr₀ m t h

theorem toReal_add_le_of_le {a b : ℝ≥0∞} {x : ℝ} (hb : b ≠ ⊤) (hx : 0 ≤ x)
    (h : a + ENNReal.ofReal x ≤ b) : a.toReal + x ≤ b.toReal := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb (le_trans le_self_add h)
  have := ENNReal.toReal_mono hb h
  rwa [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx] at this

/-- The numbers `(jₘ(t), pₘ(t), Fₘ(t))` of the construction satisfy the conditions `ChopSeq`
used in the proof of (23). -/
noncomputable def constructedSeq {r : ℕ} (κ : ℕ) {T : Set (Fin n → ℝ)} {j₀ : ℤ}
    (t₀ : Fin n → ℝ) (hr : 2 ≤ r) (hr₀ : decompConstTen ≤ r) (hκ : 1 ≤ κ)
    (hrk : (r : ℝ) = 2 ^ κ) (hT : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀)))
    (hb : bernoulliB T ≠ ⊤) {t : Fin n → ℝ} (ht : t ∈ T) :
    ChopSeq r κ decompConstTen decompConstEleven decompConstTwelve where
  j m := (partState r κ T j₀ t₀ m t).jj
  p m := (partState r κ T j₀ t₀ m t).cnt
  F m := (partFunctional r κ T j₀ t₀ m t).toReal
  F_nonneg _ := ENNReal.toReal_nonneg
  F_succ_le m := ENNReal.toReal_mono
    (ne_top_of_le_ne_top hb (partFunctional_le_bernoulliB m t))
    (partFunctional_succ_le hr hr₀ m t)
  j_le_succ m := (partState_jj_succ hr hr₀ m t).1
  j_succ_le m := (partState_jj_succ hr hr₀ m t).2
  j_succ_of_ne m h := partState_jj_succ_of_cnt_ne_zero hr hr₀ m t h
  p_succ_of_ne m h := partState_cnt_succ_of_ne hr hr₀ m t h
  p_of_succ_eq m h := partState_cnt_of_succ_eq_zero hr hr₀ m t h hκ
  p_lt m := partState_cnt_lt hr hr₀ hκ m t
  p_zero := rfl
  p_one := rfl
  j_one := rfl
  dec_of_eq_one m h := by
    refine ⟨(partState_succ_of_cnt_eq_one hr hr₀ m ht h).2.1, ?_⟩
    refine toReal_add_le_of_le (ne_top_of_le_ne_top hb (partFunctional_le_bernoulliB m t))
      (div_nonneg (by positivity) decompConstTwelve_pos.le) ?_
    exact partFunctional_dec_of_cnt_eq_one hr hr₀ m t h
  dec_far m hm hpm hpm' hjm m' hmm hzero hj' hdiam := by
    refine toReal_add_le_of_le (ne_top_of_le_ne_top hb (partFunctional_le_bernoulliB _ t))
      (div_nonneg (by positivity) decompConstEleven_pos.le) ?_
    exact partFunctional_dec_far hr hr₀ hκ hrk hT hm ht hpm hpm' hjm hmm hzero hj' hdiam
  dec_single m hm hpm hpm' hjm := by
    have h := partFunctional_dec_single hr hr₀ hm ht hpm hpm' hjm
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top hb (partFunctional_le_bernoulliB _ t)) h
    rwa [ENNReal.toReal_ofReal (div_nonneg (by positivity) decompConstEleven_pos.le)] at this

/-- **Proposition 6.2** of [BL14] (p. 1191) with display (23), for `r = 2^κ`, `κ ≥ 2`,
`r ≥ 4 L₁₀²` (`L₁₀ = decompConstTen`): `ChoppedPartitionExistence r K` with
`K = 16 (2 + 2 r L₁₁ + 3 (r² L₁₂ + 2 r L₁₁))`. -/
theorem choppedPartitionExistence_of_le {r κ : ℕ} (hκ : 2 ≤ κ) (hrk : (r : ℝ) = 2 ^ κ)
    (hL : 4 * decompConstTen ^ 2 ≤ r) :
    ChoppedPartitionExistence r (16 * (2 + 2 * r * decompConstEleven +
      3 * (r ^ 2 * decompConstTwelve + 2 * r * decompConstEleven))) := by
  have hL10 := decompConstTen_pos
  have hL11 := decompConstEleven_pos
  have hL12 := decompConstTwelve_pos
  have hr4 : (4 : ℝ) ≤ r := by
    rw [hrk]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hr : 2 ≤ r := by exact_mod_cast (show (2 : ℝ) ≤ r by linarith)
  have hr₀ : decompConstTen ≤ r := by
    have h2 : (2 : ℝ) ≤ decompConstTen := by
      unfold decompConstTen
      have := two_le_coverDiamConst
      have := one_le_windowSepConst
      nlinarith
    nlinarith
  intro n T j₀ hT
  classical
  set t₀ := splitPoint T with ht₀def
  have ht₀ : T.Nonempty → t₀ ∈ T := fun h ↦ splitPoint_mem h
  refine ⟨constructedPartition κ t₀ hr hr₀ (by omega) hrk hT ht₀, fun t ht N ↦ ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  set K := 16 * (2 + 2 * r * decompConstEleven +
      3 * (r ^ 2 * decompConstTwelve + 2 * r * decompConstEleven)) with hK
  have hKpos : 0 < K := by positivity
  by_cases hb : bernoulliB T = ⊤
  · rw [hb, add_top, ENNReal.mul_top (by simpa using hKpos)]
    exact le_top
  have hS := (constructedSeq κ t₀ hr hr₀ (by omega) hrk hT hb ht).sum_le (by omega) hrk hκ
    hL10 hL11 hL12 hL N
  have hF0 : (partFunctional r κ T j₀ t₀ 0 t).toReal ≤ (bernoulliB T).toReal :=
    ENNReal.toReal_mono hb (partFunctional_le_bernoulliB 0 t)
  have hz := zpow_pos hr0 (-j₀)
  calc ENNReal.ofReal (∑ m ∈ range N, 2 ^ m * (r : ℝ) ^
        (-(constructedPartition κ t₀ hr hr₀ (by omega) hrk hT ht₀).jj m t))
      ≤ ENNReal.ofReal (K * ((r : ℝ) ^ (-j₀) + (bernoulliB T).toReal)) := by
        refine ENNReal.ofReal_le_ofReal (hS.trans ?_)
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hF0) hKpos.le
    _ = ENNReal.ofReal K * (ENNReal.ofReal ((r : ℝ) ^ (-j₀)) + bernoulliB T) := by
        rw [ENNReal.ofReal_mul hKpos.le, ENNReal.ofReal_add hz.le ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hb]


/-! ### The Bernoulli conjecture -/

theorem coverDiamConst_le : coverDiamConst ≤ 320000 := by
  have h8 : √8 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold coverDiamConst
  exact max_le (by norm_num) (by nlinarith)

theorem windowSepConst_le : windowSepConst ≤ 74880000 := by
  have h8 : √8 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold windowSepConst
  have : max (4 * √8 + 1) (20000 : ℝ)⁻¹ ≤ 13 := max_le (by linarith) (by norm_num)
  nlinarith

/-- `4 L₁₀² ≤ 2^92`. -/
theorem four_mul_decompConstTen_sq_le : 4 * decompConstTen ^ 2 ≤ ((2 ^ 92 : ℕ) : ℝ) := by
  have h1 := coverDiamConst_le
  have h2 := windowSepConst_le
  have h3 : 0 ≤ coverDiamConst := by linarith [two_le_coverDiamConst]
  have h4 : 0 ≤ windowSepConst := by linarith [one_le_windowSepConst]
  have h5 : decompConstTen ≤ 320000 * 74880000 := by
    unfold decompConstTen; exact mul_le_mul h1 h2 h4 (by norm_num)
  have h6 : 0 ≤ decompConstTen := decompConstTen_pos.le
  have h7 : decompConstTen ^ 2 ≤ (320000 * 74880000) ^ 2 := pow_le_pow_left₀ h6 h5 2
  push_cast
  norm_num at h7 ⊢
  linarith

/-- The constant `K` of Proposition 6.2 for `r = 2^92`. -/
noncomputable def partitionConst : ℝ :=
  16 * (2 + 2 * ((2 ^ 92 : ℕ) : ℝ) * decompConstEleven +
    3 * (((2 ^ 92 : ℕ) : ℝ) ^ 2 * decompConstTwelve + 2 * ((2 ^ 92 : ℕ) : ℝ) * decompConstEleven))

theorem partitionConst_pos : 0 < partitionConst := by
  have := decompConstEleven_pos
  have := decompConstTwelve_pos
  unfold partitionConst
  positivity

/-- **Proposition 6.2** of [BL14] (p. 1191), with display (23), for `r = 2^92` and the explicit
constant `K = partitionConst`. -/
theorem choppedPartitionExistence : ChoppedPartitionExistence (2 ^ 92) partitionConst :=
  choppedPartitionExistence_of_le (κ := 92) (by norm_num) (by push_cast; ring)
    four_mul_decompConstTen_sq_le

/-- **Theorem 1.1** of [BL14] (p. 1169; the Bernoulli conjecture), for the index sets `Fin n`
with a constant independent of `n`: every `T ⊆ ℝⁿ` with `b(T) < ∞` has a decomposition
`T ⊆ T₁ + T₂` with `sup_{t ∈ T₁} ‖t‖₁ ≤ L b(T)` and `g(T₂) ≤ L b(T)`, where
`L = 4 (37 r⁴ + 8640 r²) (5/4) K` with `r = 2^92` and `K = partitionConst`. -/
theorem bernoulliConjecture :
    BernoulliConjecture (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 + 8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) *
      (5 / 4 * partitionConst)) :=
  bernoulliConjecture_of_choppedPartitionExistence (by norm_num) partitionConst_pos.le
    choppedPartitionExistence

/-- **Theorem 1.1** of [BL14] (p. 1169) in its `γ₂` form for finite sets: every finite
`T ⊆ ℝⁿ` has a decomposition `T ⊆ T₁ + T₂` into finite sets with `‖t‖₁ ≤ L b(T)` on `T₁` and
`γ₂(T₂) ≤ 21000 L b(T)`, with the constant `L` of `bernoulliConjecture`. -/
theorem exists_finset_decomposition_gammaTwo_le (F : Finset (Fin n → ℝ)) :
    ∃ F₁ F₂ : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ (F₁ : Set _) + (F₂ : Set _) ∧
      (∀ t ∈ F₁, ENNReal.ofReal (lOne t) ≤
        ENNReal.ofReal (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 + 8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) *
          (5 / 4 * partitionConst)) * bernoulliB (F : Set (Fin n → ℝ))) ∧
      gammaTwo (F₂ : Set (Fin n → ℝ)) ≤
        ENNReal.ofReal 21000 * (ENNReal.ofReal (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 +
          8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) * (5 / 4 * partitionConst)) *
          bernoulliB (F : Set (Fin n → ℝ))) :=
  exists_decomposition_gammaTwo_le_of_bernoulliConjecture bernoulliConjecture F

end EmpiricalProcess.BednorzLatala
