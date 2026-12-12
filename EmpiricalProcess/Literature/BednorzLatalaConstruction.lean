/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaPartition
import EmpiricalProcess.Literature.BednorzLatalaChopping

/-!
# From Proposition 6.2 to the Bernoulli conjecture (Section 7 of Bednorz and Latała)

The proof of Theorem 1.1 in Section 7 (pp. 1194–1195) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.Literature.BednorzLatala` (index set `I = Fin n`).

Proposition 6.2 (p. 1191) provides an admissible sequence of partitions with points `uₙ(A)`,
coordinate sets `Jₙ(A)`, integers `kₙ(A) ≤ jₙ(A)` and counters `pₙ(A)` satisfying (P1)–(P9),
with `∑ₙ 2ⁿ r^{−jₙ(t)} ≤ K(r) (r^{−j₀} + b(T))` (display (23)). Section 7 chooses points
`πₙ(A)` and checks the assumptions of Theorem 3.1 with `M = r⁴`.

## Main declarations

* `ChoppedPartition r T j₀`: the data of Proposition 6.2 with the conditions used in
  Section 7; `ChoppedPartitionExistence r K`: **Proposition 6.2** as a `Prop`.
* `chopDiam_le_of_lTwoDiam_le`: (P3) at level `0` from Proposition 4.4.
* `twoPointChoppedPartition`, `twoPointChoppedPartition_sum_le`: non-vacuity of
  `ChoppedPartition` and of (23).
* `ChoppedPartition.piPt`: the points `πₙ(A)` (p. 1194).
* `ChoppedPartition.abs_piPt_succ_sub_cent_le`: display **(24)** (p. 1195), in the stronger
  form `|π_{m+1}(t)ᵢ − u_m(t)ᵢ| + 2 r^{−j_{m+1}(t)} ≤ 2 r^{−k_m(t)}` on `I_{m+1}(t)`, proved by
  induction on `m` (the paper sums along the chain from the last index with `p = 1`).
* `ChoppedPartition.stab_subset_coords`: `Iₙ(t) ⊆ Jₙ(t)` (p. 1195).
* `ChoppedPartition.sum_stab_min_le`: assumption (ii)(b) of Theorem 3.1 with `M = r⁴`, from
  Lemma 4.6, (P2), (P3) and (24) (p. 1195).
* `ChoppedPartition.toChainedPartition`: the data of Theorem 3.1.
* `chainedPartitionExistence_of_choppedPartitionExistence`: Proposition 6.2 implies
  `ChainedPartitionExistence r (r⁴) ((5/4) K)`.
* `bernoulliConjecture_of_choppedPartitionExistence`: **Theorem 1.1** of [BL14] from
  Proposition 6.2, with `L = 4 (37 r⁴ + 8640 r²) (5/4) K`.

## Deviations from [BL14]

* `ChoppedPartition` keeps only the conditions of Proposition 6.2 used in Section 7: the
  admissibility of the partitions, `uₙ(A) ∈ T`, `kₙ(A) ≤ jₙ(A)`, `J₀ = I`, `j₀(T) = j₀`, (P2) for
  `j`, (P3), (P5), (P6) and (P7). (P4), (P8), (P9), `k₀ = j₀`, `p₀ = 0` and the monotonicity
  of `kₙ` are not needed. The field `chopDiam_le` also covers `m = 0`, which the paper's (P3)
  (stated for `n ≥ 1`) does not; this case follows from Proposition 4.4 and
  `Δ₂(T) ≤ r^{−j₀}` (`chopDiam_le_of_lTwoDiam_le`), as in the proof of Proposition 6.2
  (p. 1192). Hence `ChoppedPartitionExistence` is implied by Proposition 6.2.
* `r` is an integer `≥ 2` (the paper: `r = 2^κ` with `κ` large, needed only for the
  construction in Proposition 6.2). Display (23) is used in the form of partial sums, in
  `ℝ≥0∞`.
* The arbitrary point of `A` chosen when `pₙ(A) = 0 < jₙ(A) − j_{n−1}(A')` is the one given by
  `Function.invFunOn` on the label of `A`, so that `πₙ` is constant on the sets of `Aₙ`.
* Proposition 6.2 itself (pp. 1191–1194) is proved in
  `EmpiricalProcess.Literature.BednorzLatalaProposition62` (`choppedPartitionExistence`), from
  Corollary 5.3 and Propositions 5.1–5.2 (`EmpiricalProcess.Literature.BednorzLatalaSection5`).
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal

variable {n : ℕ}

/-- The set `A_m(t) = {s ∈ T : cell m s = cell m t}` of a labelled partition. -/
def cellSet (cell : ℕ → (Fin n → ℝ) → ℕ) (T : Set (Fin n → ℝ)) (m : ℕ) (t : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {s | s ∈ T ∧ cell m s = cell m t}

/-- The case `m = 0` of the field `chopDiam_le` ((P3) of [BL14]). The paper states (P3) for
`n ≥ 1`; at `n = 0` it follows, as in the proof of Proposition 6.2 (p. 1192), from
Proposition 4.4 (`chopDiam_le_lTwoDiam`) and `Δ₂(T) ≤ r^{−j₀}`: every subset `S ⊆ T` has
`Δ(S, J, u, k, j) ≤ 2^{0/2} r^{−j₀}`. -/
theorem chopDiam_le_of_lTwoDiam_le {r : ℕ} {T S : Set (Fin n → ℝ)} {j₀ : ℤ}
    (hT : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀))) (hST : S ⊆ T) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) :
    chopDiam r S J u k j ≤ ENNReal.ofReal (√2 ^ 0 * (r : ℝ) ^ (-j₀)) := by
  rw [pow_zero, one_mul]
  refine (chopDiam_le_lTwoDiam r S J u k j).trans (le_trans ?_ hT)
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T, ENNReal.ofReal (lTwoDist s t)) s
    (hST hs) (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal (lTwoDist s t)) t
      (hST ht) le_rfl)

/-- The data of Proposition 6.2 of [BL14] (p. 1191) used in the proof of Theorem 1.1
(pp. 1194–1195). -/
structure ChoppedPartition (r : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ) where
  /-- `cell m t` labels the set `A_m(t) ∈ A_m` containing `t`. -/
  cell : ℕ → (Fin n → ℝ) → ℕ
  /-- `cent m t = u_m(A_m(t))`. -/
  cent : ℕ → (Fin n → ℝ) → Fin n → ℝ
  /-- `coords m t = J_m(A_m(t))`. -/
  coords : ℕ → (Fin n → ℝ) → Finset (Fin n)
  /-- `kk m t = k_m(A_m(t))`. -/
  kk : ℕ → (Fin n → ℝ) → ℤ
  /-- `jj m t = j_m(A_m(t))`. -/
  jj : ℕ → (Fin n → ℝ) → ℤ
  /-- `cnt m t = p_m(A_m(t))`. -/
  cnt : ℕ → (Fin n → ℝ) → ℕ
  /-- `A₀ = {T}`. -/
  cell_zero : ∀ s ∈ T, ∀ t ∈ T, cell 0 s = cell 0 t
  /-- The partitions are increasing. -/
  cell_succ : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell (m + 1) s = cell (m + 1) t → cell m s = cell m t
  /-- `|A_m| ≤ 2^{2^m}`. -/
  encard_cell : ∀ m, (cell m '' T).encard ≤ 2 ^ 2 ^ m
  /-- The parameters are constant on the sets of `A_m`. -/
  cent_congr : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell m s = cell m t → cent m s = cent m t
  coords_congr : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell m s = cell m t → coords m s = coords m t
  kk_congr : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell m s = cell m t → kk m s = kk m t
  jj_congr : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell m s = cell m t → jj m s = jj m t
  cnt_congr : ∀ m, ∀ s ∈ T, ∀ t ∈ T, cell m s = cell m t → cnt m s = cnt m t
  /-- `u_m(A) ∈ T`. -/
  cent_mem : ∀ m, ∀ t ∈ T, cent m t ∈ T
  /-- `k_m(A) ≤ j_m(A)`. -/
  kk_le_jj : ∀ m, ∀ t ∈ T, kk m t ≤ jj m t
  /-- (P1): `J₀(T) = I`. -/
  coords_zero : ∀ t ∈ T, coords 0 t = univ
  /-- (P1): `j₀(T) = j₀`. -/
  jj_zero : ∀ t ∈ T, jj 0 t = j₀
  /-- (P2): `j_{m}(A') ≤ j_{m+1}(A)`. -/
  jj_le_succ : ∀ m, ∀ t ∈ T, jj m t ≤ jj (m + 1) t
  /-- (P2): `j_{m+1}(A) ≤ j_m(A') + 2`. -/
  jj_succ_le : ∀ m, ∀ t ∈ T, jj (m + 1) t ≤ jj m t + 2
  /-- (P3): `p_m(A) = 0 ⇒ Δ(A, J_m(A), u_m(A), k_m(A), j_m(A)) ≤ 2^{m/2} r^{−j_m(A)}`. -/
  chopDiam_le : ∀ m, ∀ t ∈ T, cnt m t = 0 →
    chopDiam r (cellSet cell T m t) (coords m t) (cent m t) (kk m t) (jj m t) ≤
      ENNReal.ofReal (√2 ^ m * (r : ℝ) ^ (-jj m t))
  /-- (P5): `p_{m+1}(A) ≠ 1 ⇒ u, k, J do not change`. -/
  succ_of_cnt_ne_one : ∀ m, ∀ t ∈ T, cnt (m + 1) t ≠ 1 →
    cent (m + 1) t = cent m t ∧ kk (m + 1) t = kk m t ∧ coords (m + 1) t = coords m t
  /-- (P6): `p_{m+1}(A) = 1 ⇒ u_{m+1}(A) ∈ A'`, `j_{m+1}(A) = j_m(A') + 2` and
  `J_{m+1}(A) = {i ∈ J_m(A') : |u_{m+1}(A)ᵢ − u_m(A')ᵢ| ≤ 2 r^{−k_m(A')}}`. -/
  succ_of_cnt_eq_one : ∀ m, ∀ t ∈ T, cnt (m + 1) t = 1 →
    cell m (cent (m + 1) t) = cell m t ∧ jj (m + 1) t = jj m t + 2 ∧
      coords (m + 1) t =
        (coords m t).filter fun i ↦ |cent (m + 1) t i - cent m t i| ≤ 2 * (r : ℝ) ^ (-kk m t)
  /-- (P7): `p_m(A') ≠ 0 ⇒ j_{m+1}(A) = j_m(A')`. -/
  jj_succ_of_cnt_ne_zero : ∀ m, ∀ t ∈ T, cnt m t ≠ 0 → jj (m + 1) t = jj m t

/-- **Proposition 6.2** of [BL14] (p. 1191) as a `Prop`: for every `T ⊆ ℝⁿ` and integer `j₀`
with `Δ₂(T) ≤ r^{−j₀}` there is a `ChoppedPartition r T j₀` with
`∑ₙ 2ⁿ r^{−jₙ(t)} ≤ K (r^{−j₀} + b(T))` (display (23)). [BL14] proves it for `r = 2^κ`, `κ` a
sufficiently large universal integer, with `K = K(r)`; its proof (pp. 1191–1194) builds the
partitions by iterating Corollary 5.3; it is formalized in
`EmpiricalProcess.Literature.BednorzLatalaProposition62` (`choppedPartitionExistence_of_le`,
`choppedPartitionExistence` for `r = 2^92`). Only the conditions of
Proposition 6.2 used in the proof of Theorem 1.1 enter `ChoppedPartition` ((P4), (P8), (P9),
`k₀ = j₀`, `p₀ = 0` and the monotonicity of `kₙ` are not needed), so this `Prop` is implied by
the paper's proposition. The field `chopDiam_le` at `m = 0` is not part of the paper's (P3),
which is stated for `n ≥ 1`; it follows from Proposition 4.4 and `Δ₂(T) ≤ r^{−j₀}`
(`chopDiam_le_of_lTwoDiam_le`), as in the proof of Proposition 6.2 (p. 1192). The structure is
inhabited, with (23), for a two-point set (`twoPointChoppedPartition`,
`twoPointChoppedPartition_sum_le`). -/
def ChoppedPartitionExistence (r : ℕ) (K : ℝ) : Prop :=
  ∀ (n : ℕ) (T : Set (Fin n → ℝ)) (j₀ : ℤ), lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀)) →
    ∃ D : ChoppedPartition r T j₀, ∀ t ∈ T, ∀ N,
      ENNReal.ofReal (∑ m ∈ range N, 2 ^ m * (r : ℝ) ^ (-D.jj m t)) ≤
        ENNReal.ofReal K * (ENNReal.ofReal ((r : ℝ) ^ (-j₀)) + bernoulliB T)

namespace ChoppedPartition

variable {r : ℕ} {T : Set (Fin n → ℝ)} {j₀ : ℤ} (D : ChoppedPartition r T j₀)

/-- The points `πₙ(A)` of the proof of Theorem 1.1 of [BL14] (p. 1194): `π₀(T) = u₀(T)`,
`πₙ(A) = π_{n−1}(A')` if `jₙ(A) = j_{n−1}(A')`, `πₙ(A) = uₙ(A)` if `pₙ(A) = 1`, and a point
of `A` otherwise. -/
noncomputable def piPt : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, t => D.cent 0 t
  | m + 1, t =>
    if D.jj (m + 1) t = D.jj m t then piPt m t
    else if D.cnt (m + 1) t = 1 then D.cent (m + 1) t
    else Function.invFunOn (D.cell (m + 1)) T (D.cell (m + 1) t)

theorem cell_eq_of_le {k l : ℕ} (hkl : k ≤ l) {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : D.cell l s = D.cell l t) : D.cell k s = D.cell k t := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih (D.cell_succ l s hs t ht h)

theorem piPt_mem (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) : D.piPt m t ∈ T := by
  induction m with
  | zero => exact D.cent_mem 0 t ht
  | succ m ih =>
    simp only [piPt]
    split_ifs
    · exact ih
    · exact D.cent_mem _ t ht
    · exact Function.invFunOn_mem ⟨t, ht, rfl⟩

theorem piPt_congr (m : ℕ) {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : D.cell m s = D.cell m t) : D.piPt m s = D.piPt m t := by
  induction m with
  | zero => exact D.cent_congr 0 s hs t ht h
  | succ m ih =>
    have h' := D.cell_succ m s hs t ht h
    simp only [piPt, D.jj_congr _ s hs t ht h, D.jj_congr _ s hs t ht h',
      D.cnt_congr _ s hs t ht h, D.cent_congr _ s hs t ht h, h, ih h']

theorem piPt_succ_of_jj_eq {m : ℕ} {t : Fin n → ℝ} (h : D.jj (m + 1) t = D.jj m t) :
    D.piPt (m + 1) t = D.piPt m t := by
  simp [piPt, h]

theorem piPt_succ_of_cnt_eq_one {m : ℕ} {t : Fin n → ℝ} (ht : t ∈ T)
    (h : D.cnt (m + 1) t = 1) : D.piPt (m + 1) t = D.cent (m + 1) t := by
  have hj := (D.succ_of_cnt_eq_one m t ht h).2.1
  simp [piPt, hj, h]

theorem piPt_zero (t : Fin n → ℝ) : D.piPt 0 t = D.cent 0 t := rfl

/-- `πₙ(A) ∈ A'` when `jₙ(A) > j_{n−1}(A')`. -/
theorem cell_piPt_succ {m : ℕ} {t : Fin n → ℝ} (ht : t ∈ T) (h : D.jj (m + 1) t ≠ D.jj m t) :
    D.cell m (D.piPt (m + 1) t) = D.cell m t := by
  by_cases hc : D.cnt (m + 1) t = 1
  · rw [D.piPt_succ_of_cnt_eq_one ht hc]
    exact (D.succ_of_cnt_eq_one m t ht hc).1
  · have hex : ∃ s ∈ T, D.cell (m + 1) s = D.cell (m + 1) t := ⟨t, ht, rfl⟩
    have he : D.piPt (m + 1) t = Function.invFunOn (D.cell (m + 1)) T (D.cell (m + 1) t) := by
      simp [piPt, h, hc]
    rw [he]
    exact D.cell_succ m _ (Function.invFunOn_mem hex) t ht (Function.invFunOn_eq hex)

/-- `I_m(t)` for the points `π`. -/
noncomputable abbrev stab (m : ℕ) (t : Fin n → ℝ) : Finset (Fin n) :=
  stableCoords (r : ℝ) D.piPt D.jj m t

theorem mem_stab {m : ℕ} {t : Fin n → ℝ} {i : Fin n} :
    i ∈ D.stab m t ↔ ∀ q < m, |D.piPt (q + 1) t i - D.piPt q t i| ≤ (r : ℝ) ^ (-D.jj q t) := by
  simp [stab, stableCoords]

theorem stab_succ_subset (m : ℕ) (t : Fin n → ℝ) : D.stab (m + 1) t ⊆ D.stab m t := by
  intro i hi
  rw [mem_stab] at hi ⊢
  exact fun q hq ↦ hi q (Nat.lt_succ_of_lt hq)

/-- The increment bound `|π_{m+1}(t)ᵢ − π_m(t)ᵢ| + 2 r^{−j_{m+1}(t)} ≤ 2 r^{−j_m(t)}` for
`i ∈ I_{m+1}(t)`. -/
theorem abs_piPt_succ_sub_add_le (hr : 2 ≤ r) (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T)
    {i : Fin n} (hi : i ∈ D.stab (m + 1) t) :
    |D.piPt (m + 1) t i - D.piPt m t i| + 2 * (r : ℝ) ^ (-D.jj (m + 1) t) ≤
      2 * (r : ℝ) ^ (-D.jj m t) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  by_cases he : D.jj (m + 1) t = D.jj m t
  · rw [D.piPt_succ_of_jj_eq he, he, sub_self, abs_zero]; linarith
  · have hlt : D.jj m t < D.jj (m + 1) t := lt_of_le_of_ne (D.jj_le_succ m t ht) (Ne.symm he)
    have h1 := (D.mem_stab.1 hi) m (Nat.lt_succ_self m)
    have h2 : (r : ℝ) ^ (-D.jj (m + 1) t) ≤ (r : ℝ) ^ (-D.jj m t) / 2 := by
      have a : (r : ℝ) ^ (-D.jj (m + 1) t) ≤ (r : ℝ) ^ (-D.jj m t - 1) :=
        zpow_le_zpow_right₀ (by linarith) (by omega)
      rw [zpow_sub₀ hr0.ne', zpow_one] at a
      exact a.trans (div_le_div_of_nonneg_left (zpow_pos hr0 _).le two_pos hr')
    linarith

/-- Display (24) of [BL14] (p. 1195), in the stronger form
`|π_{m+1}(t)ᵢ − u_m(t)ᵢ| + 2 r^{−j_{m+1}(t)} ≤ 2 r^{−k_m(t)}` for `i ∈ I_{m+1}(t)`. -/
theorem abs_piPt_succ_sub_cent_le (hr : 2 ≤ r) (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T)
    {i : Fin n} (hi : i ∈ D.stab (m + 1) t) :
    |D.piPt (m + 1) t i - D.cent m t i| + 2 * (r : ℝ) ^ (-D.jj (m + 1) t) ≤
      2 * (r : ℝ) ^ (-D.kk m t) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hjk : ∀ m, (r : ℝ) ^ (-D.jj m t) ≤ (r : ℝ) ^ (-D.kk m t) := fun m ↦
    zpow_le_zpow_right₀ hr' (neg_le_neg (D.kk_le_jj m t ht))
  induction m with
  | zero =>
    have := D.abs_piPt_succ_sub_add_le hr 0 ht hi
    rw [D.piPt_zero] at this
    linarith [hjk 0]
  | succ m ih =>
    have hstep := D.abs_piPt_succ_sub_add_le hr (m + 1) ht hi
    by_cases hc : D.cnt (m + 1) t = 1
    · rw [D.piPt_succ_of_cnt_eq_one ht hc] at hstep
      linarith [hjk (m + 1)]
    · obtain ⟨hcent, hkk, -⟩ := D.succ_of_cnt_ne_one m t ht hc
      rw [hcent, hkk]
      have := ih (D.stab_succ_subset (m + 1) t hi)
      calc |D.piPt (m + 1 + 1) t i - D.cent m t i| + 2 * (r : ℝ) ^ (-D.jj (m + 1 + 1) t)
          ≤ |D.piPt (m + 1 + 1) t i - D.piPt (m + 1) t i| +
              |D.piPt (m + 1) t i - D.cent m t i| + 2 * (r : ℝ) ^ (-D.jj (m + 1 + 1) t) := by
            gcongr; exact abs_sub_le _ _ _
        _ ≤ 2 * (r : ℝ) ^ (-D.kk m t) := by linarith

/-- `I_m(t) ⊆ J_m(t)` ([BL14], p. 1195). -/
theorem stab_subset_coords (hr : 2 ≤ r) (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    D.stab m t ⊆ D.coords m t := by
  induction m with
  | zero => rw [D.coords_zero t ht]; exact subset_univ _
  | succ m ih =>
    intro i hi
    by_cases hc : D.cnt (m + 1) t = 1
    · rw [(D.succ_of_cnt_eq_one m t ht hc).2.2, mem_filter]
      refine ⟨ih (D.stab_succ_subset m t hi), ?_⟩
      have := D.abs_piPt_succ_sub_cent_le hr m ht hi
      rw [D.piPt_succ_of_cnt_eq_one ht hc] at this
      have : 0 ≤ 2 * (r : ℝ) ^ (-D.jj (m + 1) t) := by positivity
      linarith
    · rw [(D.succ_of_cnt_ne_one m t ht hc).2.2]
      exact ih (D.stab_succ_subset m t hi)

theorem coords_succ_subset (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    D.coords (m + 1) t ⊆ D.coords m t := by
  by_cases hc : D.cnt (m + 1) t = 1
  · rw [(D.succ_of_cnt_eq_one m t ht hc).2.2]; exact filter_subset _ _
  · rw [(D.succ_of_cnt_ne_one m t ht hc).2.2]

/-- The verification of assumption (ii)(b) of Theorem 3.1 in [BL14], p. 1195, with
`M = r⁴`. -/
theorem sum_stab_min_le (hr : 2 ≤ r) (m : ℕ) {t : Fin n → ℝ} (ht : t ∈ T)
    (hlt : D.jj m t < D.jj (m + 1) t) :
    ∑ i ∈ D.stab (m + 1) t, min ((t i - D.piPt (m + 1) t i) ^ 2)
        (((r : ℝ) ^ (-D.jj (m + 1) t)) ^ 2) ≤
      (r : ℝ) ^ 4 * 2 ^ (m + 1) * ((r : ℝ) ^ (-D.jj (m + 1) t)) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  set s := D.piPt (m + 1) t with hs
  have hne : D.jj (m + 1) t ≠ D.jj m t := hlt.ne'
  have hcnt : D.cnt m t = 0 := by
    by_contra hc; exact hne (D.jj_succ_of_cnt_ne_zero m t ht hc)
  have hsmem : s ∈ cellSet D.cell T m t := ⟨D.piPt_mem _ ht, D.cell_piPt_succ ht hne⟩
  have htmem : t ∈ cellSet D.cell T m t := ⟨ht, rfl⟩
  set w := (r : ℝ) ^ (-D.jj m t) with hw
  set w' := (r : ℝ) ^ (-D.jj (m + 1) t) with hw'
  have hww : w' ≤ w := zpow_le_zpow_right₀ hr' (neg_le_neg (D.jj_le_succ m t ht))
  have hw0 : 0 < w' := zpow_pos hr0 _
  have hwr : w ≤ (r : ℝ) ^ 2 * w' := by
    rw [hw, hw', ← zpow_natCast, ← zpow_add₀ hr0.ne']
    exact zpow_le_zpow_right₀ hr' (by have := D.jj_succ_le m t ht; push_cast; omega)
  -- Lemma 4.6 with `J = J_m(t)`, `u = u_m(t)`, the points `s = π_{m+1}(t)` and `t`
  have h46 := half_sum_min_le_chopDistSq (by omega : 1 ≤ r) (D.kk_le_jj m t ht) (D.coords m t)
    (D.cent m t) s t
  have hdiam := chopDistSq_le_of_chopDiam_le (D.chopDiam_le m t ht hcnt) hsmem htmem
    (by positivity)
  have hsub : D.stab (m + 1) t ⊆ (D.coords m t).filter
      (fun i ↦ |s i - D.cent m t i| ≤ 2 * (r : ℝ) ^ (-D.kk m t)) := by
    intro i hi
    rw [mem_filter]
    refine ⟨(D.coords_succ_subset m ht) (D.stab_subset_coords hr (m + 1) ht hi), ?_⟩
    have := D.abs_piPt_succ_sub_cent_le hr m ht hi
    have : 0 ≤ 2 * (r : ℝ) ^ (-D.jj (m + 1) t) := by positivity
    linarith
  calc ∑ i ∈ D.stab (m + 1) t, min ((t i - s i) ^ 2) (w' ^ 2)
      ≤ ∑ i ∈ (D.coords m t).filter
          (fun i ↦ |s i - D.cent m t i| ≤ 2 * (r : ℝ) ^ (-D.kk m t)),
          min ((s i - t i) ^ 2) (w ^ 2) := by
        refine (sum_le_sum fun i _ ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _))
        rw [show (t i - s i) ^ 2 = (s i - t i) ^ 2 by ring]
        exact min_le_min le_rfl (pow_le_pow_left₀ hw0.le hww 2)
    _ ≤ 2 * (√2 ^ m * w) ^ 2 := by linarith
    _ = 2 ^ (m + 1) * w ^ 2 := by
        rw [mul_pow, ← pow_mul, show m * 2 = 2 * m by ring, pow_mul, Real.sq_sqrt zero_le_two]
        ring
    _ ≤ 2 ^ (m + 1) * ((r : ℝ) ^ 2 * w') ^ 2 := by
        gcongr
    _ = (r : ℝ) ^ 4 * 2 ^ (m + 1) * w' ^ 2 := by ring

/-- The `ChainedPartition` (data of Theorem 3.1 of [BL14] with `M = r⁴`) built from a
`ChoppedPartition` (data of Proposition 6.2), as in the proof of Theorem 1.1 (pp. 1194–1195). -/
noncomputable def toChainedPartition (hr : 2 ≤ r)
    (hdiam : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-j₀))) :
    ChainedPartition T r ((r : ℝ) ^ 4) where
  cell := D.cell
  pt := D.piPt
  lev := D.jj
  cell_zero := D.cell_zero
  cell_succ := D.cell_succ
  encard_cell := D.encard_cell
  pt_congr := fun m s hs t ht h ↦ D.piPt_congr m hs ht h
  lev_congr := D.jj_congr
  pt_zero_mem := fun t ht ↦ D.piPt_mem 0 ht
  sum_sq_le := fun s hs t ht ↦ by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have hr0 : (0 : ℝ) < r := by linarith
    have hj := D.jj_zero t ht
    have hst : lTwoDist s t ≤ (r : ℝ) ^ (-j₀) :=
      (subset_lTwoBall_of_lTwoDiam_le (zpow_pos hr0 _).le hdiam ht) hs
    have hsq : ∑ i, (s i - t i) ^ 2 ≤ ((r : ℝ) ^ (-j₀)) ^ 2 := by
      have h0 : 0 ≤ ∑ i, (s i - t i) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hst 2
    rw [hj]
    have h4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr'
    nlinarith [sq_nonneg ((r : ℝ) ^ (-j₀))]
  step := fun m t ht ↦ by
    by_cases he : D.jj (m + 1) t = D.jj m t
    · exact Or.inl ⟨he, D.piPt_succ_of_jj_eq he⟩
    · have hlt : D.jj m t < D.jj (m + 1) t := lt_of_le_of_ne (D.jj_le_succ m t ht) (Ne.symm he)
      exact Or.inr ⟨hlt, D.piPt_mem _ ht, D.cell_piPt_succ ht he, D.sum_stab_min_le hr m ht hlt⟩

end ChoppedPartition


/-! ### Theorem 1.1 from Proposition 6.2 -/

/-- The proof of Theorem 1.1 in [BL14] (pp. 1194–1195), first part: Proposition 6.2 gives the
data of Theorem 3.1 with `M = r⁴` for every `T` with `b(T) = 1/4`, with sums bounded by
`(5/4) K` (display (23) with `j₀ = 0`, using `Δ₂(T) ≤ 4 b(T) = 1` by Lemma 2.1). -/
theorem chainedPartitionExistence_of_choppedPartitionExistence {r : ℕ} {K : ℝ} (hr : 2 ≤ r)
    (hK : 0 ≤ K) (h : ChoppedPartitionExistence r K) :
    ChainedPartitionExistence r ((r : ℝ) ^ 4) (5 / 4 * K) := by
  intro n T hb
  have hdiam : lTwoDiam T ≤ ENNReal.ofReal ((r : ℝ) ^ (-(0 : ℤ))) := by
    refine (lTwoDiam_le_four_mul_bernoulliB T).trans ?_
    rw [hb, neg_zero, zpow_zero, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  obtain ⟨D, hD⟩ := h n T 0 hdiam
  refine ⟨D.toChainedPartition hr hdiam, fun t ht N ↦ ?_⟩
  have h1 := hD t ht N
  rw [hb, neg_zero, zpow_zero, ENNReal.ofReal_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul hK,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  calc ∑ k ∈ range N, 2 ^ k * (D.toChainedPartition hr hdiam).wt k t
      = ∑ m ∈ range N, 2 ^ m * (r : ℝ) ^ (-D.jj m t) := rfl
    _ ≤ K * (1 + 1 / 4) := h1
    _ = 5 / 4 * K := by ring

/-- **Theorem 1.1** of [BL14] (p. 1169; the Bernoulli conjecture) from **Proposition 6.2**:
if `ChoppedPartitionExistence r K` holds for an integer `r ≥ 2` and `K ≥ 0`, then
`BernoulliConjecture L` holds with `L = 4 (37 r⁴ + 8640 r²) (5/4) K`. Everything after
Proposition 6.2 in the paper (Theorem 3.1, the choice of the points `πₙ(A)`, display (24),
`Iₙ(t) ⊆ Jₙ(t)`, Lemma 4.6 and the homogeneity step) is proved. The hypothesis holds for
`r = 2^92` (`choppedPartitionExistence` in
`EmpiricalProcess.Literature.BednorzLatalaProposition62`), which gives `bernoulliConjecture`
there. -/
theorem bernoulliConjecture_of_choppedPartitionExistence {r : ℕ} {K : ℝ} (hr : 2 ≤ r)
    (hK : 0 ≤ K) (h : ChoppedPartitionExistence r K) :
    BernoulliConjecture (4 * (37 * (r : ℝ) ^ 4 + 8640 * (r : ℝ) ^ 2) * (5 / 4 * K)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hsq : √((r : ℝ) ^ 4) = (r : ℝ) ^ 2 := by
    rw [show (r : ℝ) ^ 4 = ((r : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have := bernoulliConjecture_of_chainedPartitionExistence hr' (by positivity)
    (chainedPartitionExistence_of_choppedPartitionExistence hr hK h)
  rwa [hsq] at this


/-! ### Non-vacuity of `ChoppedPartition` -/

theorem eq_of_mem_twoPointSet {s t : Fin 1 → ℝ} (hs : s ∈ twoPointSet) (ht : t ∈ twoPointSet)
    (h : (s = 0) ↔ (t = 0)) : s = t := by
  have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by simpa using congr_fun h 0
  simp only [twoPointSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all

theorem lTwoDiam_twoPointSet_le :
    lTwoDiam twoPointSet ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(0 : ℤ))) := by
  rw [neg_zero, zpow_zero]
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
  rw [lTwoDist, Real.sqrt_le_one]
  simp only [twoPointSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- A `ChoppedPartition` (the data of Proposition 6.2 of [BL14]) for the two-point set
`{0, 𝟙} ⊆ ℝ¹` with `r = 2` and `j₀ = 0`: `A₀ = {T}`, the two singletons from level `1` on,
`pₘ ≡ 0`, `uₘ ≡ 0`, `kₘ ≡ 0`, `Jₘ ≡ I` and `jₘ = 2m`. -/
noncomputable def twoPointChoppedPartition : ChoppedPartition 2 twoPointSet 0 := by
  classical
  exact
  { cell := fun m t ↦ if m = 0 then 0 else if t = 0 then 0 else 1
    cent := fun _ _ ↦ 0
    coords := fun _ _ ↦ univ
    kk := fun _ _ ↦ 0
    jj := fun m _ ↦ 2 * m
    cnt := fun _ _ ↦ 0
    cell_zero := fun s _ t _ ↦ by simp
    cell_succ := fun m s hs t ht h ↦ by
      by_cases hm : m = 0
      · simp [hm]
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, hm] at h ⊢; exact h
    encard_cell := fun m ↦ by
      have hsub : (fun t ↦ if m = 0 then 0 else if t = 0 then 0 else 1) '' twoPointSet ⊆
          ({0, 1} : Set ℕ) := by
        rintro _ ⟨t, -, rfl⟩
        by_cases hm : m = 0 <;> by_cases ht : t = 0 <;> simp [hm, ht]
      refine (Set.encard_le_encard hsub).trans ?_
      rw [Set.encard_pair zero_ne_one]
      calc (2 : ℕ∞) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ m := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
    cent_congr := fun _ _ _ _ _ _ ↦ rfl
    coords_congr := fun _ _ _ _ _ _ ↦ rfl
    kk_congr := fun _ _ _ _ _ _ ↦ rfl
    jj_congr := fun _ _ _ _ _ _ ↦ rfl
    cnt_congr := fun _ _ _ _ _ _ ↦ rfl
    cent_mem := fun _ _ _ ↦ by simp [twoPointSet]
    kk_le_jj := fun m _ _ ↦ by positivity
    coords_zero := fun _ _ ↦ rfl
    jj_zero := fun _ _ ↦ by simp
    jj_le_succ := fun m _ _ ↦ by push_cast; omega
    jj_succ_le := fun m _ _ ↦ by push_cast; omega
    chopDiam_le := fun m t ht _ ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have := chopDiam_le_of_lTwoDiam_le (r := 2) lTwoDiam_twoPointSet_le
          (S := cellSet (fun m t ↦ if m = 0 then 0 else if t = 0 then 0 else 1)
            twoPointSet 0 t) (fun s hs ↦ hs.1) univ (fun _ ↦ 0) 0 0
        refine this.trans_eq ?_
        simp
      · refine le_trans (iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ ?_) bot_le
        have hab : a = b := by
          refine eq_of_mem_twoPointSet ha.1 hb.1 ?_
          have h1 := ha.2
          have h2 := hb.2
          simp only [hm.ne', ↓reduceIte] at h1 h2
          rw [← h2] at h1
          by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all
        subst hab
        simp [chopDistSq]
    succ_of_cnt_ne_one := fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩
    succ_of_cnt_eq_one := fun _ _ _ h ↦ absurd h zero_ne_one
    jj_succ_of_cnt_ne_zero := fun _ _ _ h ↦ absurd rfl h }

/-- Non-vacuity of `ChoppedPartition` and of display (23): for `T = {0, 𝟙} ⊆ ℝ¹`, `r = 2`,
`j₀ = 0`, the scheme `twoPointChoppedPartition` has `∑ₘ 2ᵐ r^{−jₘ(t)} = ∑ₘ 2^{−m} ≤ 2`, so it
satisfies (23) with `K = 2`. -/
theorem twoPointChoppedPartition_sum_le (t : Fin 1 → ℝ) (N : ℕ) :
    ENNReal.ofReal (∑ m ∈ range N, 2 ^ m * (2 : ℝ) ^ (-twoPointChoppedPartition.jj m t)) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal ((2 : ℝ) ^ (-(0 : ℤ))) + bernoulliB twoPointSet) := by
  have h : ∀ m : ℕ, (2 : ℝ) ^ m * (2 : ℝ) ^ (-twoPointChoppedPartition.jj m t) =
      (1 / 2) ^ m := by
    intro m
    simp only [twoPointChoppedPartition]
    rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul, show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, mul_pow, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, one_div, inv_pow]
  simp only [h]
  have hs : ∑ m ∈ range N, (1 / 2 : ℝ) ^ m ≤ 2 := by
    calc ∑ m ∈ range N, (1 / 2 : ℝ) ^ m ≤ ∑' m, (1 / 2 : ℝ) ^ m :=
          Summable.sum_le_tsum _ (fun m _ ↦ by positivity) (summable_geometric_of_lt_one
            (by norm_num) (by norm_num))
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc ENNReal.ofReal (∑ m ∈ range N, (1 / 2 : ℝ) ^ m) ≤ ENNReal.ofReal 2 * 1 := by
        rw [mul_one]; exact ENNReal.ofReal_le_ofReal hs
    _ ≤ _ := by
        gcongr
        rw [neg_zero, zpow_zero, ENNReal.ofReal_one]
        exact le_self_add

end EmpiricalProcess.BednorzLatala
