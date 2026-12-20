/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaChaining

/-!
# The partition theorem of Bednorz and Latała and the reduction of the Bernoulli conjecture

Section 3 ("Partitions", pp. 1180–1183) and the homogeneity step of Section 7 (p. 1194) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.Literature.BednorzLatala` (index set `I = Fin n`).

## Theorem 3.1

An admissible sequence of partitions `(Aₙ)` of `T` (`A₀ = {T}`, `|Aₙ| ≤ 2^{2ⁿ}`) carries points
`πₙ(A) ∈ T` and integers `jₙ(A)`. Assumption (i) bounds the diameter of `T` by `√M r^{−j₀(T)}`;
assumption (ii) says that at each step either nothing changes ((a)) or `j` increases and the
new point `πₙ(A)`, which lies in the parent set `A' ∈ A_{n−1}`, satisfies
`∑_{i ∈ Iₙ(A)} min((tᵢ − πₙ(A)ᵢ)², r^{−2jₙ(A)}) ≤ M 2ⁿ r^{−2jₙ(A)}` for `t ∈ A` ((b)), where
`Iₙ(t)` is the set of coordinates along which the chain `π_q(t)` has not yet jumped by more than
`r^{−j_q(t)}`. The conclusion is a decomposition `T ⊆ T₁ + T₂` with
`sup_{T₁} ‖t‖₁ ≤ L M S` and `γ₂(T₂) ≤ L √M S`, `S = sup_t ∑ₙ 2ⁿ r^{−jₙ(t)}`.

## Encoding

* `ChainedPartition T r M` holds the data: labels `cell k : (Fin n → ℝ) → ℕ` (the set `A_k(t)` is
  `{s ∈ T : cell k s = cell k t}`), points `pt k t = π_k(t)` and integers `lev k t = j_k(t)`,
  constant on the cells, with the assumptions of Theorem 3.1 as fields. Assumption (ii)(b) is
  required at each `t ∈ T` for its own cell; this is the paper's "for all `t ∈ A`".
* `SumBound P S`: the partial sums of `∑ₖ 2ᵏ r^{−j_k(t)}` are at most `S` for every `t ∈ T`.
* `π(t)` (`limPt`) is `π₀(t) + ∑ₗ (π_{l+1}(t) − π_l(t)) 1_{I_{l+1}(t)}`, which is the paper's
  `π_{m(t,i)}(t)ᵢ` coordinatewise (its limit when `m(t, i) = ∞`).

## Main declarations

* `ChainedPartition.sum_stable_min_le`: assumption (ii)(b) propagated to all levels and to all
  points of a cell; `ChainedPartition.sum_stable_min_pt_succ_le`: the bound used twice in the
  proof of Theorem 3.1 (pp. 1182–1183).
* `ChainedPartition.lOne_sub_limPt_le`: `‖t − π(t)‖₁ ≤ 37 M S` (pp. 1181–1182).
* `ChainedPartition.sum_range_lTwoDist_limPt_netPt_le`: `∑ₖ 2^{k/2} ‖π(t) − uₖ(t)‖₂ ≤ 4 √M S`
  with `uₖ(t)` in nets `Uₖ`, `|U₀| ≤ 1`, `|Uₖ| ≤ 2^{2ᵏ}` (pp. 1182–1183).
* `gaussianG_le_of_nets`: nets as above with `∑ₖ 2^{k/2} ‖s − uₖ(s)‖₂ ≤ B` on `T₂` give
  `g(T₂) ≤ 2160 B` (display (15), with `g ≤ L γ₂`).
* `ChainedPartition.exists_subset_add_nets`, `ChainedPartition.exists_subset_add_gaussianG_le`:
  **Theorem 3.1** (p. 1180): `T ⊆ T₁ + T₂`, `‖t‖₁ ≤ 37 M S` on `T₁`, and nets for `T₂`
  (resp. `g(T₂) ≤ 8640 √M S`).
* `bernoulliB_smul`, `gaussianG_smul`, `lOne_smul`: homogeneity of `b`, `g` and `‖·‖₁`.
* `ChainedPartitionExistence r M K`: the partition construction of Sections 4–7 of [BL14] as a
  `Prop` (sets with `b(T) = 1/4` carry a scheme with sums at most `K`).
* `bernoulliConjecture_of_chainedPartitionExistence`: **Theorem 1.1** of [BL14],
  `BernoulliConjecture (4 (37 M + 8640 √M) K)`, from `ChainedPartitionExistence r M K`.
* `twoPointChainedPartition`, `twoPointSet_exists_subset_add`: non-vacuity of Theorem 3.1.

## Deviations from [BL14]

* The index set is `Fin n` (as everywhere in this development).
* The conclusion on `T₂` is stated through nets (the hypothesis of Talagrand's Theorem 1.3.5,
  which [BL14] invokes in (15)) and through `g(T₂)`, not through `γ₂(T₂)`; the bound
  `g(T₂) ≤ 2160 B` is proved directly by generic chaining along every fourth net.
* Constants are explicit: `37 M` (as in the paper) for the `ℓ¹` part, `4 √M` for the nets and
  `8640 √M` for `g(T₂)`. The paper's `π(t)` is the same point; it is written as a series.
* Assumption (ii)(b) at step `n` is stated for `n = k + 1 ≥ 1` only, as in the paper. The paper
  applies (ii)(b) at the first index `n'` with `j_{n'} = j_{n−1}` (p. 1182) and leaves the case
  `n' = 0` implicit; there assumption (i) gives the required bound (`sum_stable_min_le`,
  case `k = 0`).
* `r ≥ 2` and `M ≥ 0` are the only conditions on the parameters, as in the paper.
* The homogeneity step of Section 7 is carried out with `b(T) = 1/4` exactly; the case
  `b(T) = 0` (at most one point) is treated separately, which the paper leaves implicit.
* `ChainedPartitionExistence` is the content of Proposition 6.2 together with the verification on
  pp. 1194–1195 (with `M = r⁴`, `j₀ = 0`); it is not proved in this file. It holds for
  `r = 2^92` by `choppedPartitionExistence`
  (`EmpiricalProcess.Literature.BednorzLatalaProposition62`) and
  `chainedPartitionExistence_of_choppedPartitionExistence`.
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Pointwise

variable {n : ℕ}

open scoped Classical in
/-- The coordinates `I_k(t) = {i : |π_{q+1}(t)ᵢ − π_q(t)ᵢ| ≤ r^{−j_q(t)} for all q < k}` of
Theorem 3.1 of [BL14] (p. 1180), for given families of points `pt q t = π_q(t)` and integers
`lev q t = j_q(t)`. -/
noncomputable def stableCoords (r : ℝ) (pt : ℕ → (Fin n → ℝ) → Fin n → ℝ)
    (lev : ℕ → (Fin n → ℝ) → ℤ) (k : ℕ) (t : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i ↦ ∀ q < k, |pt (q + 1) t i - pt q t i| ≤ r ^ (-lev q t)

/-- The data of Theorem 3.1 of [BL14] (p. 1180) for `T ⊆ ℝⁿ`: an admissible sequence of
partitions given by labels, points `πₖ(A)` and integers `jₖ(A)`, with assumptions (i) and
(ii). -/
structure ChainedPartition (T : Set (Fin n → ℝ)) (r M : ℝ) where
  /-- `cell k t` labels the set `A_k(t) ∈ A_k` containing `t`. -/
  cell : ℕ → (Fin n → ℝ) → ℕ
  /-- `pt k t = π_k(A_k(t))`. -/
  pt : ℕ → (Fin n → ℝ) → Fin n → ℝ
  /-- `lev k t = j_k(A_k(t))`. -/
  lev : ℕ → (Fin n → ℝ) → ℤ
  /-- `A₀ = {T}`. -/
  cell_zero : ∀ s ∈ T, ∀ t ∈ T, cell 0 s = cell 0 t
  /-- The partitions are increasing. -/
  cell_succ : ∀ k, ∀ s ∈ T, ∀ t ∈ T, cell (k + 1) s = cell (k + 1) t → cell k s = cell k t
  /-- `|A_k| ≤ N_k = 2^{2^k}`. -/
  encard_cell : ∀ k, (cell k '' T).encard ≤ 2 ^ 2 ^ k
  /-- `π_k` is constant on the sets of `A_k`. -/
  pt_congr : ∀ k, ∀ s ∈ T, ∀ t ∈ T, cell k s = cell k t → pt k s = pt k t
  /-- `j_k` is constant on the sets of `A_k`. -/
  lev_congr : ∀ k, ∀ s ∈ T, ∀ t ∈ T, cell k s = cell k t → lev k s = lev k t
  /-- `π₀(T) ∈ T`. -/
  pt_zero_mem : ∀ t ∈ T, pt 0 t ∈ T
  /-- Assumption (i): `‖t − s‖₂ ≤ √M r^{−j₀(T)}`. -/
  sum_sq_le : ∀ s ∈ T, ∀ t ∈ T, ∑ i, (s i - t i) ^ 2 ≤ M * (r ^ (-lev 0 t)) ^ 2
  /-- Assumption (ii): either (a) nothing changes, or (b) `j` increases, `π_{k+1}(A)` lies in
  the parent set `A' ∈ A_k` of `A`, and the weighted bound holds. -/
  step : ∀ k, ∀ t ∈ T, (lev (k + 1) t = lev k t ∧ pt (k + 1) t = pt k t) ∨
    (lev k t < lev (k + 1) t ∧ pt (k + 1) t ∈ T ∧ cell k (pt (k + 1) t) = cell k t ∧
      ∑ i ∈ stableCoords r pt lev (k + 1) t,
        min ((t i - pt (k + 1) t i) ^ 2) ((r ^ (-lev (k + 1) t)) ^ 2) ≤
          M * 2 ^ (k + 1) * (r ^ (-lev (k + 1) t)) ^ 2)

namespace ChainedPartition

variable {T : Set (Fin n → ℝ)} {r M : ℝ} (P : ChainedPartition T r M)

/-- `I_k(t)` for the scheme `P`. -/
noncomputable abbrev stable (k : ℕ) (t : Fin n → ℝ) : Finset (Fin n) :=
  stableCoords r P.pt P.lev k t

theorem mem_stable {k : ℕ} {t : Fin n → ℝ} {i : Fin n} :
    i ∈ P.stable k t ↔ ∀ q < k, |P.pt (q + 1) t i - P.pt q t i| ≤ r ^ (-P.lev q t) := by
  simp [stable, stableCoords]

theorem stable_anti {k l : ℕ} (hkl : k ≤ l) (t : Fin n → ℝ) : P.stable l t ⊆ P.stable k t := by
  intro i hi
  rw [mem_stable] at hi ⊢
  exact fun q hq ↦ hi q (lt_of_lt_of_le hq hkl)

theorem lev_le_succ (k : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) : P.lev k t ≤ P.lev (k + 1) t := by
  rcases P.step k t ht with h | h
  · exact h.1.ge
  · exact h.1.le

theorem pt_succ_of_lev_eq {k : ℕ} {t : Fin n → ℝ} (ht : t ∈ T)
    (h : P.lev (k + 1) t = P.lev k t) : P.pt (k + 1) t = P.pt k t := by
  rcases P.step k t ht with h' | h'
  · exact h'.2
  · exact absurd h h'.1.ne'

theorem lev_mono {t : Fin n → ℝ} (ht : t ∈ T) : Monotone fun k ↦ P.lev k t :=
  monotone_nat_of_le_succ fun k ↦ P.lev_le_succ k ht

theorem cell_eq_of_le {k l : ℕ} (hkl : k ≤ l) {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : P.cell l s = P.cell l t) : P.cell k s = P.cell k t := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih (P.cell_succ l s hs t ht h)

theorem stable_congr {k : ℕ} {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : P.cell k s = P.cell k t) : P.stable k s = P.stable k t := by
  ext i
  rw [mem_stable, mem_stable]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  have h1 := P.cell_eq_of_le (Nat.succ_le_of_lt hq) hs ht h
  have h0 := P.cell_eq_of_le hq.le hs ht h
  rw [P.pt_congr _ s hs t ht h1, P.pt_congr _ s hs t ht h0, P.lev_congr _ s hs t ht h0]

/-- `(ii)(b)` of Theorem 3.1 of [BL14] extended to all levels: for `s ∈ A_k(t)`,
`∑_{i ∈ I_k(t)} min((sᵢ − π_k(t)ᵢ)², r^{−2j_k(t)}) ≤ M 2^k r^{−2j_k(t)}`. At `k = 0` this is
assumption (i); a level of type (a) inherits the bound of the previous level. -/
theorem sum_stable_min_le {k : ℕ} {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : P.cell k s = P.cell k t) :
    ∑ i ∈ P.stable k t, min ((s i - P.pt k t i) ^ 2) ((r ^ (-P.lev k t)) ^ 2) ≤
      M * 2 ^ k * (r ^ (-P.lev k t)) ^ 2 := by
  induction k generalizing s with
  | zero =>
    have hp := P.pt_zero_mem t ht
    have hl : P.lev 0 (P.pt 0 t) = P.lev 0 t := P.lev_congr 0 _ hp t ht (P.cell_zero _ hp t ht)
    calc ∑ i ∈ P.stable 0 t, min ((s i - P.pt 0 t i) ^ 2) ((r ^ (-P.lev 0 t)) ^ 2)
        ≤ ∑ i, (s i - P.pt 0 t i) ^ 2 :=
          (sum_le_sum fun i _ ↦ min_le_left _ _).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ sq_nonneg _)
      _ ≤ M * (r ^ (-P.lev 0 (P.pt 0 t))) ^ 2 := P.sum_sq_le s hs _ hp
      _ = M * 2 ^ 0 * (r ^ (-P.lev 0 t)) ^ 2 := by rw [hl]; ring
  | succ k ih =>
    rcases P.step k t ht with ⟨hlev, hpt⟩ | ⟨hlt, -, -, -⟩
    · have h' := P.cell_succ k s hs t ht h
      have hM : 0 ≤ M * 2 ^ k * (r ^ (-P.lev k t)) ^ 2 :=
        (sum_nonneg fun i _ ↦ le_min (sq_nonneg _) (sq_nonneg _)).trans (ih hs h')
      rw [hlev, hpt]
      calc ∑ i ∈ P.stable (k + 1) t, min ((s i - P.pt k t i) ^ 2) ((r ^ (-P.lev k t)) ^ 2)
          ≤ ∑ i ∈ P.stable k t, min ((s i - P.pt k t i) ^ 2) ((r ^ (-P.lev k t)) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (P.stable_anti (Nat.le_succ k) t)
              fun i _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _)
        _ ≤ M * 2 ^ k * (r ^ (-P.lev k t)) ^ 2 := ih hs h'
        _ ≤ M * 2 ^ (k + 1) * (r ^ (-P.lev k t)) ^ 2 := by
            have e : M * 2 ^ (k + 1) * (r ^ (-P.lev k t)) ^ 2 =
                2 * (M * 2 ^ k * (r ^ (-P.lev k t)) ^ 2) := by ring
            rw [e]; linarith
    · have hk := P.cell_succ k s hs t ht h
      have hls : P.lev k s = P.lev k t := P.lev_congr k s hs t ht hk
      have hls' : P.lev (k + 1) s = P.lev (k + 1) t := P.lev_congr _ s hs t ht h
      rcases P.step k s hs with ⟨hlev, -⟩ | ⟨-, -, -, hsum⟩
      · omega
      · have hst := P.stable_congr hs ht h
        simp only [stable] at hst
        rw [hst, P.pt_congr _ s hs t ht h, hls'] at hsum
        simpa using hsum

/-- The key bound of the proof of Theorem 3.1 of [BL14] (pp. 1182–1183): if `j_{l+1}(t) > j_l(t)`
then `∑_{i ∈ I_l(t)} min((π_{l+1}(t)ᵢ − π_l(t)ᵢ)², r^{−2j_l(t)}) ≤ M 2^l r^{−2j_l(t)}`. -/
theorem sum_stable_min_pt_succ_le {l : ℕ} {t : Fin n → ℝ} (ht : t ∈ T)
    (hlt : P.lev l t < P.lev (l + 1) t) :
    ∑ i ∈ P.stable l t, min ((P.pt (l + 1) t i - P.pt l t i) ^ 2) ((r ^ (-P.lev l t)) ^ 2) ≤
      M * 2 ^ l * (r ^ (-P.lev l t)) ^ 2 := by
  rcases P.step l t ht with ⟨hlev, -⟩ | ⟨-, hmem, hcell, -⟩
  · omega
  · exact P.sum_stable_min_le hmem ht hcell


/-! ### Weights and increments -/

/-- `r^{−j_k(t)}`. -/
noncomputable abbrev wt (k : ℕ) (t : Fin n → ℝ) : ℝ := r ^ (-P.lev k t)

variable {P}

theorem wt_pos (hr : 2 ≤ r) (k : ℕ) (t : Fin n → ℝ) : 0 < P.wt k t :=
  zpow_pos (by linarith) _

theorem wt_succ_le (hr : 2 ≤ r) (k : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    P.wt (k + 1) t ≤ P.wt k t :=
  zpow_le_zpow_right₀ (by linarith) (neg_le_neg (P.lev_le_succ k ht))

theorem wt_anti (hr : 2 ≤ r) {t : Fin n → ℝ} (ht : t ∈ T) {k l : ℕ} (hkl : k ≤ l) :
    P.wt l t ≤ P.wt k t :=
  zpow_le_zpow_right₀ (by linarith) (neg_le_neg (P.lev_mono ht hkl))

theorem wt_succ_le_half (hr : 2 ≤ r) {k : ℕ} {t : Fin n → ℝ}
    (hlt : P.lev k t < P.lev (k + 1) t) : P.wt (k + 1) t ≤ P.wt k t / 2 := by
  have hr0 : 0 < r := by linarith
  have h1 : P.wt (k + 1) t ≤ r ^ (-P.lev k t - 1) :=
    zpow_le_zpow_right₀ (by linarith) (by omega)
  have h2 : r ^ (-P.lev k t - 1) = P.wt k t / r := by
    rw [zpow_sub₀ hr0.ne', zpow_one]
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_left (wt_pos hr k t).le two_pos hr)

/-- The increment bound `r^{−j_q(t)} 1{j_{q+1}(t) > j_q(t)}` of display (14) of [BL14]. -/
noncomputable def incr (q : ℕ) (t : Fin n → ℝ) : ℝ :=
  if P.lev q t < P.lev (q + 1) t then P.wt q t else 0

theorem incr_nonneg (hr : 2 ≤ r) (q : ℕ) (t : Fin n → ℝ) : 0 ≤ incr (P := P) q t := by
  unfold incr; split_ifs
  · exact (wt_pos hr q t).le
  · exact le_rfl

theorem incr_le_wt (hr : 2 ≤ r) (q : ℕ) (t : Fin n → ℝ) : incr (P := P) q t ≤ P.wt q t := by
  unfold incr; split_ifs
  · exact le_rfl
  · exact (wt_pos hr q t).le

/-- The geometric bound `∑_{a ≤ q < b} r^{−j_q} 1{j_{q+1} > j_q} ≤ 2 (r^{−j_a} − r^{−j_b})`
(the sums `∑_{j ≥ j₀(t)} r^{−j} ≤ 2 r^{−j₀(t)}` of [BL14], pp. 1181–1182, need `r ≥ 2`). -/
theorem sum_Ico_incr_le (hr : 2 ≤ r) {t : Fin n → ℝ} (ht : t ∈ T) {a b : ℕ} (hab : a ≤ b) :
    ∑ q ∈ Ico a b, incr (P := P) q t ≤ 2 * (P.wt a t - P.wt b t) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    by_cases hlt : P.lev b t < P.lev (b + 1) t
    · have h1 : incr (P := P) b t = P.wt b t := by simp [incr, hlt]
      have := wt_succ_le_half (P := P) hr hlt
      rw [h1]; linarith
    · have h1 : incr (P := P) b t = 0 := by simp [incr, hlt]
      have he : P.lev (b + 1) t = P.lev b t :=
        le_antisymm (not_lt.1 hlt) (P.lev_le_succ b ht)
      have : P.wt (b + 1) t = P.wt b t := by simp [wt, he]
      rw [h1, this]; linarith

/-- The increments `(π_{l+1}(t) − π_l(t)) 1_{I_{l+1}(t)}` of the proof of Theorem 3.1 of
[BL14] (p. 1182). -/
noncomputable def incVec (l : ℕ) (t : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ P.stable (l + 1) t then P.pt (l + 1) t i - P.pt l t i else 0

theorem abs_incVec_le (hr : 2 ≤ r) (l : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) (i : Fin n) :
    |incVec (P := P) l t i| ≤ incr (P := P) l t := by
  unfold incVec incr
  split_ifs with hi hlt hlt
  · exact (P.mem_stable.1 hi) l (Nat.lt_succ_self l)
  · have he : P.lev (l + 1) t = P.lev l t := le_antisymm (not_lt.1 hlt) (P.lev_le_succ l ht)
    rw [P.pt_succ_of_lev_eq ht he]; simp
  · rw [abs_zero]; exact (wt_pos hr l t).le
  · simp

/-- The partial sums of `∑ₖ 2ᵏ r^{−j_k(t)}` are bounded by `S` for all `t ∈ T`. -/
def SumBound (P : ChainedPartition T r M) (S : ℝ) : Prop :=
  ∀ t ∈ T, ∀ N, ∑ k ∈ range N, 2 ^ k * P.wt k t ≤ S

theorem summable_two_pow_wt (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ}
    (ht : t ∈ T) : Summable fun k ↦ 2 ^ k * P.wt k t :=
  summable_of_sum_range_le (fun k ↦ mul_nonneg (by positivity) (wt_pos hr k t).le) (hS t ht)

theorem summable_wt (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ} (ht : t ∈ T) :
    Summable fun k ↦ P.wt k t :=
  (summable_two_pow_wt hr hS ht).of_nonneg_of_le (fun k ↦ (wt_pos hr k t).le)
    fun k ↦ le_mul_of_one_le_left (wt_pos hr k t).le (one_le_pow₀ (by norm_num))

theorem summable_incVec_apply (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ}
    (ht : t ∈ T) (i : Fin n) : Summable fun l ↦ incVec (P := P) l t i :=
  Summable.of_norm_bounded (summable_wt hr hS ht) fun l ↦
    (abs_incVec_le hr l ht i).trans (incr_le_wt hr l t)

/-- The limit point `π(t) = π₀(t) + ∑ₗ (π_{l+1}(t) − π_l(t)) 1_{I_{l+1}(t)}`; in coordinates
`π(t)ᵢ = π_{m(t,i)}(t)ᵢ` with `m(t, i)` the first jump index, as in [BL14], p. 1181. -/
noncomputable def limPt (t : Fin n → ℝ) : Fin n → ℝ := P.pt 0 t + ∑' l, incVec (P := P) l t

theorem limPt_apply (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ} (ht : t ∈ T)
    (i : Fin n) : limPt (P := P) t i = P.pt 0 t i + ∑' l, incVec (P := P) l t i := by
  rw [limPt, Pi.add_apply, Pi.tsum_apply (Pi.summable.2 (summable_incVec_apply hr hS ht))]

theorem sum_range_incVec_apply {t : Fin n → ℝ} {a : ℕ} {i : Fin n} (hi : i ∈ P.stable a t) :
    ∑ l ∈ range a, incVec (P := P) l t i = P.pt a t i - P.pt 0 t i := by
  rw [← sum_range_sub (fun l ↦ P.pt l t i)]
  refine sum_congr rfl fun l hl ↦ ?_
  have : i ∈ P.stable (l + 1) t := P.stable_anti (Nat.succ_le_of_lt (mem_range.1 hl)) t hi
  simp [incVec, this]

/-- `|π(t)ᵢ − π_a(t)ᵢ| ≤ 2 r^{−j_a(t)}` for `i ∈ I_a(t)` ([BL14], pp. 1181–1182). -/
theorem abs_limPt_sub_pt_le (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ}
    (ht : t ∈ T) {a : ℕ} {i : Fin n} (hi : i ∈ P.stable a t) :
    |limPt (P := P) t i - P.pt a t i| ≤ 2 * P.wt a t := by
  have hsum := summable_incVec_apply hr hS ht i
  rw [limPt_apply hr hS ht, ← hsum.sum_add_tsum_nat_add a, sum_range_incVec_apply hi]
  have habs : Summable fun l ↦ |incVec (P := P) (l + a) t i| :=
    ((summable_nat_add_iff a).2 hsum).abs
  calc |P.pt 0 t i + (P.pt a t i - P.pt 0 t i + ∑' l, incVec (P := P) (l + a) t i) -
        P.pt a t i| = |∑' l, incVec (P := P) (l + a) t i| := by congr 1; ring
    _ ≤ ∑' l, |incVec (P := P) (l + a) t i| := by
        simpa using norm_tsum_le_tsum_norm (f := fun l ↦ incVec (P := P) (l + a) t i) habs
    _ ≤ 2 * P.wt a t := by
        refine Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) fun N ↦ ?_
        calc ∑ l ∈ range N, |incVec (P := P) (l + a) t i|
            ≤ ∑ l ∈ range N, incr (P := P) (l + a) t :=
              sum_le_sum fun l _ ↦ abs_incVec_le hr _ ht i
          _ = ∑ q ∈ Ico a (a + N), incr (P := P) q t := by
              rw [sum_Ico_eq_sum_range]; simp [add_comm]
          _ ≤ 2 * (P.wt a t - P.wt (a + N) t) := sum_Ico_incr_le hr ht (Nat.le_add_right a N)
          _ ≤ 2 * P.wt a t := by linarith [wt_pos (P := P) hr (a + N) t]


/-! ### The `ℓ¹` part -/

/-- `|π_q(t)ᵢ − tᵢ| > r^{−j_q(t)}/2` (the event defining `τ(t, i)` in [BL14], p. 1181). -/
def Far (P : ChainedPartition T r M) (q : ℕ) (t : Fin n → ℝ) (i : Fin n) : Prop :=
  P.wt q t / 2 < |P.pt q t i - t i|

theorem abs_pt_succ_sub_le_of_not_far (hr : 2 ≤ r) {q : ℕ} {t : Fin n → ℝ} (ht : t ∈ T)
    {i : Fin n} (h0 : ¬ Far P q t i) (h1 : ¬ Far P (q + 1) t i) :
    |P.pt (q + 1) t i - P.pt q t i| ≤ P.wt q t := by
  unfold Far at h0 h1
  push Not at h0 h1
  by_cases hlt : P.lev q t < P.lev (q + 1) t
  · have hw := wt_succ_le_half (P := P) hr hlt
    calc |P.pt (q + 1) t i - P.pt q t i|
        = |(P.pt (q + 1) t i - t i) - (P.pt q t i - t i)| := by congr 1; ring
      _ ≤ |P.pt (q + 1) t i - t i| + |P.pt q t i - t i| := abs_sub _ _
      _ ≤ P.wt q t := by linarith [wt_pos (P := P) hr q t]
  · have he : P.lev (q + 1) t = P.lev q t := le_antisymm (not_lt.1 hlt) (P.lev_le_succ q ht)
    rw [P.pt_succ_of_lev_eq ht he, sub_self, abs_zero]
    exact (wt_pos hr q t).le

theorem mem_stable_of_not_far (hr : 2 ≤ r) {a : ℕ} {t : Fin n → ℝ} (ht : t ∈ T) {i : Fin n}
    (h : ∀ q ≤ a, ¬ Far P q t i) : i ∈ P.stable a t :=
  P.mem_stable.2 fun q hq ↦ abs_pt_succ_sub_le_of_not_far hr ht (h q hq.le) (h (q + 1) hq)

theorem abs_sub_limPt_le_of_not_far (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S)
    {t : Fin n → ℝ} (ht : t ∈ T) {a : ℕ} {i : Fin n} (h : ∀ q ≤ a, ¬ Far P q t i) :
    |t i - limPt (P := P) t i| ≤ 3 * P.wt a t := by
  have h1 := abs_limPt_sub_pt_le hr hS ht (mem_stable_of_not_far hr ht h)
  have h2 := h a le_rfl
  unfold Far at h2; push Not at h2
  calc |t i - limPt (P := P) t i|
      = |(P.pt a t i - t i) + (limPt (P := P) t i - P.pt a t i)| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ |P.pt a t i - t i| + |limPt (P := P) t i - P.pt a t i| := abs_add_le _ _
    _ ≤ 3 * P.wt a t := by linarith [wt_pos (P := P) hr a t]

/-- If `τ(t, i) = ∞` then `π(t)ᵢ = tᵢ` ([BL14], p. 1181). -/
theorem limPt_eq_of_forall_not_far (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S)
    {t : Fin n → ℝ} (ht : t ∈ T) {i : Fin n} (h : ∀ q, ¬ Far P q t i) :
    limPt (P := P) t i = t i := by
  have hlim : Filter.Tendsto (fun a ↦ 3 * P.wt a t) Filter.atTop (nhds (3 * 0)) :=
    ((summable_wt hr hS ht).tendsto_atTop_zero).const_mul 3
  have hle : |t i - limPt (P := P) t i| ≤ 3 * 0 :=
    ge_of_tendsto' hlim fun a ↦ abs_sub_limPt_le_of_not_far hr hS ht fun q _ ↦ h q
  have : |t i - limPt (P := P) t i| = 0 := le_antisymm (by simpa using hle) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this.symm

theorem abs_sub_limPt_le_of_far_zero (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S)
    {t : Fin n → ℝ} (ht : t ∈ T) {i : Fin n} (h : Far P 0 t i) :
    |t i - limPt (P := P) t i| ≤ 5 * |t i - P.pt 0 t i| := by
  have h1 := abs_limPt_sub_pt_le (P := P) hr hS ht (a := 0) (i := i) (by simp [mem_stable])
  unfold Far at h
  rw [abs_sub_comm] at h
  calc |t i - limPt (P := P) t i|
      = |(t i - P.pt 0 t i) - (limPt (P := P) t i - P.pt 0 t i)| := by congr 1; ring
    _ ≤ |t i - P.pt 0 t i| + |limPt (P := P) t i - P.pt 0 t i| := abs_sub _ _
    _ ≤ 5 * |t i - P.pt 0 t i| := by linarith

/-- A counting bound: `|s| c ≤ ∑_{s'} f` if `s ⊆ s'`, `f ≥ 0` on `s'` and `f ≥ c` on `s`. -/
theorem card_mul_le_sum {ι : Type*} {s s' : Finset ι} (hss : s ⊆ s') {f : ι → ℝ} {c : ℝ}
    (hf : ∀ i ∈ s', 0 ≤ f i) (hc : ∀ i ∈ s, c ≤ f i) : (s.card : ℝ) * c ≤ ∑ i ∈ s', f i := by
  calc (s.card : ℝ) * c = ∑ _i ∈ s, c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, f i := sum_le_sum hc
    _ ≤ ∑ i ∈ s', f i := sum_le_sum_of_subset_of_nonneg hss fun i hi _ ↦ hf i hi

open scoped Classical in
/-- The bound `|J_{a+1}(t)| ≤ 9 M 2^a` of [BL14], p. 1182, where
`J_{a+1}(t) = {i : τ(t, i) = a + 1}`. -/
theorem card_firstFar_le (hr : 2 ≤ r) (hM : 0 ≤ M) {t : Fin n → ℝ} (ht : t ∈ T) (a : ℕ) :
    ((univ.filter fun i ↦ (∀ q ≤ a, ¬ Far P q t i) ∧ Far P (a + 1) t i).card : ℝ) ≤
      9 * M * 2 ^ a := by
  set A := univ.filter fun i ↦ (∀ q ≤ a, ¬ Far P q t i) ∧ Far P (a + 1) t i with hA
  by_cases hlt : P.lev a t < P.lev (a + 1) t
  swap
  · have he : P.lev (a + 1) t = P.lev a t := le_antisymm (not_lt.1 hlt) (P.lev_le_succ a ht)
    have hempty : A = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi ↦ ?_
      rw [hA, mem_filter] at hi
      obtain ⟨-, h1, h2⟩ := hi
      apply h1 a le_rfl
      unfold Far at h2 ⊢
      rwa [P.pt_succ_of_lev_eq ht he, show P.wt (a + 1) t = P.wt a t by simp [wt, he]] at h2
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  set X := (P.stable (a + 1) t).filter fun i ↦ Far P (a + 1) t i with hX
  set Y := (P.stable a t).filter fun i ↦ P.wt a t < |P.pt (a + 1) t i - P.pt a t i| with hY
  have hsub : A ⊆ X ∪ Y := by
    intro i hi
    rw [hA, mem_filter] at hi
    obtain ⟨-, h1, h2⟩ := hi
    have hia : i ∈ P.stable a t := mem_stable_of_not_far hr ht h1
    rw [mem_union, hX, hY, mem_filter, mem_filter]
    by_cases his : i ∈ P.stable (a + 1) t
    · exact Or.inl ⟨his, h2⟩
    · refine Or.inr ⟨hia, ?_⟩
      by_contra hc
      push Not at hc
      apply his
      refine P.mem_stable.2 fun q hq ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact P.mem_stable.1 hia q hq
      · exact hc
  have hw := wt_pos (P := P) hr (a + 1) t
  have hw' := wt_pos (P := P) hr a t
  have hXc : (X.card : ℝ) ≤ 8 * M * 2 ^ a := by
    have hcX : ∀ i ∈ X, P.wt (a + 1) t ^ 2 / 4 ≤
        min ((t i - P.pt (a + 1) t i) ^ 2) (P.wt (a + 1) t ^ 2) := by
      intro i hi
      rw [hX, mem_filter] at hi
      have hf := hi.2
      unfold Far at hf
      rw [abs_sub_comm] at hf
      refine le_min ?_ (by nlinarith)
      have := sq_lt_sq' (by linarith [abs_nonneg (t i - P.pt (a + 1) t i)]) hf
      rw [sq_abs] at this
      nlinarith
    have h := card_mul_le_sum (filter_subset _ _)
      (fun i _ ↦ le_min (sq_nonneg (t i - P.pt (a + 1) t i)) (sq_nonneg (P.wt (a + 1) t))) hcX
    have h2 := (h.trans (P.sum_stable_min_le ht ht rfl))
    have : (X.card : ℝ) * (P.wt (a + 1) t ^ 2 / 4) ≤
        (8 * M * 2 ^ a) * (P.wt (a + 1) t ^ 2 / 4) := by
      have e : M * 2 ^ (a + 1) * P.wt (a + 1) t ^ 2 =
          (8 * M * 2 ^ a) * (P.wt (a + 1) t ^ 2 / 4) := by ring
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hYc : (Y.card : ℝ) ≤ M * 2 ^ a := by
    have hcY : ∀ i ∈ Y, P.wt a t ^ 2 ≤
        min ((P.pt (a + 1) t i - P.pt a t i) ^ 2) (P.wt a t ^ 2) := by
      intro i hi
      rw [hY, mem_filter] at hi
      refine le_min ?_ le_rfl
      have := sq_lt_sq' (by linarith [abs_nonneg (P.pt (a + 1) t i - P.pt a t i)]) hi.2
      rw [sq_abs] at this
      exact this.le
    have h := card_mul_le_sum (filter_subset _ _)
      (fun i _ ↦ le_min (sq_nonneg (P.pt (a + 1) t i - P.pt a t i)) (sq_nonneg (P.wt a t))) hcY
    have h2 := h.trans (P.sum_stable_min_pt_succ_le ht hlt)
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < P.wt a t ^ 2)
  calc (A.card : ℝ) ≤ ((X ∪ Y).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (X.card : ℝ) + Y.card := by exact_mod_cast card_union_le X Y
    _ ≤ 9 * M * 2 ^ a := by linarith

open scoped Classical in
/-- The coordinates with `τ(t, i) = 0` ([BL14], p. 1181):
`∑_{i : τ(t,i) = 0} |tᵢ − π(t)ᵢ| ≤ 10 M r^{−j₀(t)}`. -/
theorem sum_far_zero_le (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ}
    (ht : t ∈ T) :
    ∑ i ∈ univ.filter (fun i ↦ Far P 0 t i), |t i - limPt (P := P) t i| ≤
      10 * M * P.wt 0 t := by
  have hw := wt_pos (P := P) hr 0 t
  have hp := P.pt_zero_mem t ht
  have hl : P.lev 0 (P.pt 0 t) = P.lev 0 t := P.lev_congr 0 _ hp t ht (P.cell_zero _ hp t ht)
  have hsq : ∑ i, (t i - P.pt 0 t i) ^ 2 ≤ M * P.wt 0 t ^ 2 := by
    have := P.sum_sq_le t ht _ hp; rwa [hl] at this
  calc ∑ i ∈ univ.filter (fun i ↦ Far P 0 t i), |t i - limPt (P := P) t i|
      ≤ ∑ i ∈ univ.filter (fun i ↦ Far P 0 t i), 10 / P.wt 0 t * (t i - P.pt 0 t i) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [mem_filter] at hi
        have h5 := abs_sub_limPt_le_of_far_zero hr hS ht hi.2
        have hf := hi.2
        unfold Far at hf
        rw [abs_sub_comm] at hf
        have : 5 * |t i - P.pt 0 t i| ≤ 10 / P.wt 0 t * (t i - P.pt 0 t i) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hw, ← sq_abs (t i - P.pt 0 t i)]
          nlinarith [abs_nonneg (t i - P.pt 0 t i)]
        linarith
    _ ≤ ∑ i, 10 / P.wt 0 t * (t i - P.pt 0 t i) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ by positivity
    _ = 10 / P.wt 0 t * ∑ i, (t i - P.pt 0 t i) ^ 2 := by rw [mul_sum]
    _ ≤ 10 / P.wt 0 t * (M * P.wt 0 t ^ 2) := by gcongr
    _ = 10 * M * P.wt 0 t := by field_simp


theorem wt_zero_le {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ} (ht : t ∈ T) :
    P.wt 0 t ≤ S := by
  have := hS t ht 1
  simpa using this

open scoped Classical in
/-- The `ℓ¹` estimate of Theorem 3.1 of [BL14] (pp. 1181–1182):
`‖t − π(t)‖₁ ≤ 37 M sup_t ∑ₙ 2ⁿ r^{−jₙ(t)}`. -/
theorem lOne_sub_limPt_le (hr : 2 ≤ r) (hM : 0 ≤ M) {S : ℝ} (hS : SumBound P S)
    {t : Fin n → ℝ} (ht : t ∈ T) : lOne (t - limPt (P := P) t) ≤ 37 * M * S := by
  set τ : Fin n → ℕ := fun i ↦ if h : ∃ q, Far P q t i then Nat.find h else 0 with hτ
  set s := univ.filter fun i ↦ ¬ Far P 0 t i ∧ ∃ q, Far P q t i with hs
  have hτspec : ∀ i ∈ s, 1 ≤ τ i ∧ Far P (τ i) t i ∧ ∀ q < τ i, ¬ Far P q t i := by
    intro i hi
    rw [hs, mem_filter] at hi
    obtain ⟨-, h0, h⟩ := hi
    have he : τ i = Nat.find h := by simp [hτ, h]
    rw [he]
    refine ⟨?_, Nat.find_spec h, fun q hq ↦ Nat.find_min h hq⟩
    rw [Nat.one_le_iff_ne_zero]
    intro hz
    exact h0 (hz ▸ Nat.find_spec h)
  have hS0 : 0 ≤ S := (wt_pos (P := P) hr 0 t).le.trans (wt_zero_le hS ht)
  -- the coordinates with `τ ≥ 1`
  have hrest : ∑ i ∈ univ.filter (fun i ↦ ¬ Far P 0 t i), |t i - limPt (P := P) t i| ≤
      27 * M * S := by
    have h1 : ∑ i ∈ univ.filter (fun i ↦ ¬ Far P 0 t i), |t i - limPt (P := P) t i| ≤
        ∑ i ∈ s, 3 * P.wt (τ i - 1) t := by
      calc ∑ i ∈ univ.filter (fun i ↦ ¬ Far P 0 t i), |t i - limPt (P := P) t i|
          = ∑ i ∈ s, |t i - limPt (P := P) t i| := by
            refine (sum_subset (fun i hi ↦ ?_) fun i hi his ↦ ?_).symm
            · rw [hs, mem_filter] at hi; rw [mem_filter]; exact ⟨mem_univ _, hi.2.1⟩
            · rw [hs, mem_filter] at his
              rw [mem_filter] at hi
              have hall : ∀ q, ¬ Far P q t i := fun q hq ↦ his ⟨mem_univ _, hi.2, q, hq⟩
              rw [limPt_eq_of_forall_not_far hr hS ht hall, sub_self, abs_zero]
        _ ≤ ∑ i ∈ s, 3 * P.wt (τ i - 1) t := by
            refine sum_le_sum fun i hi ↦ ?_
            obtain ⟨h1, -, hmin⟩ := hτspec i hi
            exact abs_sub_limPt_le_of_not_far hr hS ht fun q hq ↦ hmin q (by omega)
    set N := s.sup (fun i ↦ τ i - 1) + 1 with hN
    have hmaps : ∀ i ∈ s, τ i - 1 ∈ range N := fun i hi ↦
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun i ↦ τ i - 1) hi))
    rw [← sum_fiberwise_of_maps_to hmaps] at h1
    refine h1.trans ?_
    calc ∑ a ∈ range N, ∑ i ∈ s with τ i - 1 = a, 3 * P.wt (τ i - 1) t
        ≤ ∑ a ∈ range N, 27 * M * (2 ^ a * P.wt a t) := by
          refine sum_le_sum fun a _ ↦ ?_
          have hsub : (s.filter fun i ↦ τ i - 1 = a) ⊆
              univ.filter fun i ↦ (∀ q ≤ a, ¬ Far P q t i) ∧ Far P (a + 1) t i := by
            intro i hi
            rw [mem_filter] at hi
            obtain ⟨h1, hfar, hmin⟩ := hτspec i hi.1
            have : τ i = a + 1 := by omega
            rw [mem_filter]
            refine ⟨mem_univ _, fun q hq ↦ hmin q (by omega), this ▸ hfar⟩
          calc ∑ i ∈ s with τ i - 1 = a, 3 * P.wt (τ i - 1) t
              = ∑ i ∈ s with τ i - 1 = a, 3 * P.wt a t :=
                sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
            _ = ((s.filter fun i ↦ τ i - 1 = a).card : ℝ) * (3 * P.wt a t) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (9 * M * 2 ^ a) * (3 * P.wt a t) := by
                refine mul_le_mul_of_nonneg_right ?_ (by linarith [wt_pos (P := P) hr a t])
                exact (Nat.cast_le.2 (card_le_card hsub)).trans (card_firstFar_le hr hM ht a)
            _ = 27 * M * (2 ^ a * P.wt a t) := by ring
      _ = 27 * M * ∑ a ∈ range N, 2 ^ a * P.wt a t := by rw [mul_sum]
      _ ≤ 27 * M * S := mul_le_mul_of_nonneg_left (hS t ht N) (by linarith)
  have hfirst := sum_far_zero_le hr hS ht
  have hw0 := wt_zero_le hS ht
  calc lOne (t - limPt (P := P) t) = ∑ i, |t i - limPt (P := P) t i| := by
        simp [lOne]
    _ = ∑ i ∈ univ.filter (fun i ↦ Far P 0 t i), |t i - limPt (P := P) t i| +
          ∑ i ∈ univ.filter (fun i ↦ ¬ Far P 0 t i), |t i - limPt (P := P) t i| :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 10 * M * S + 27 * M * S := by
        have : 10 * M * P.wt 0 t ≤ 10 * M * S := by gcongr
        linarith
    _ = 37 * M * S := by ring


/-! ### The nets for `π(T)` -/

/-- The points `π_{m(t,·) ∧ k}(t)` of [BL14], p. 1182, written as
`π₀(t) + ∑_{l < k} (π_{l+1}(t) − π_l(t)) 1_{I_{l+1}(t)}`. -/
noncomputable def netPt (k : ℕ) (t : Fin n → ℝ) : Fin n → ℝ :=
  P.pt 0 t + ∑ l ∈ range k, incVec (P := P) l t

theorem incVec_congr {l : ℕ} {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : P.cell (l + 1) s = P.cell (l + 1) t) : incVec (P := P) l s = incVec (P := P) l t := by
  have h' := P.cell_succ l s hs t ht h
  funext i
  simp only [incVec, P.stable_congr hs ht h, P.pt_congr _ s hs t ht h, P.pt_congr _ s hs t ht h']

theorem netPt_congr {k : ℕ} {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : P.cell k s = P.cell k t) : netPt (P := P) k s = netPt (P := P) k t := by
  unfold netPt
  rw [P.pt_congr 0 s hs t ht (P.cell_zero s hs t ht)]
  congr 1
  refine sum_congr rfl fun l hl ↦ incVec_congr hs ht ?_
  exact P.cell_eq_of_le (Nat.succ_le_of_lt (mem_range.1 hl)) hs ht h

/-- The nets `Uₖ = {π_{m(t,·) ∧ k}(t) : t ∈ T}` of [BL14], p. 1182. -/
noncomputable def netSet (k : ℕ) : Set (Fin n → ℝ) := netPt (P := P) k '' T

theorem encard_netSet_le (k : ℕ) : (netSet (P := P) k).encard ≤ 2 ^ 2 ^ k := by
  classical
  set g : ℕ → Fin n → ℝ := fun c ↦ netPt (P := P) k (Function.invFunOn (P.cell k) T c)
  have hsub : netSet (P := P) k ⊆ g '' (P.cell k '' T) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨P.cell k t, ⟨t, ht, rfl⟩, ?_⟩
    have hex : ∃ s ∈ T, P.cell k s = P.cell k t := ⟨t, ht, rfl⟩
    exact netPt_congr (Function.invFunOn_mem hex) ht (Function.invFunOn_eq hex)
  exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans (P.encard_cell k))

theorem encard_netSet_zero_le : (netSet (P := P) 0).encard ≤ 1 := by
  rw [Set.encard_le_one_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact netPt_congr hs ht (P.cell_zero s hs t ht)

theorem netPt_mem_netSet (k : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    netPt (P := P) k t ∈ netSet (P := P) k := ⟨t, ht, rfl⟩

theorem sum_incVec_sq_le (hr : 2 ≤ r) (hM : 0 ≤ M) (l : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    ∑ i, incVec (P := P) l t i ^ 2 ≤ M * 2 ^ l * P.wt l t ^ 2 := by
  by_cases hlt : P.lev l t < P.lev (l + 1) t
  · calc ∑ i, incVec (P := P) l t i ^ 2
        = ∑ i ∈ P.stable (l + 1) t, min ((P.pt (l + 1) t i - P.pt l t i) ^ 2) (P.wt l t ^ 2) := by
          rw [← sum_subset (subset_univ (P.stable (l + 1) t)) fun i _ hi ↦ by simp [incVec, hi]]
          refine sum_congr rfl fun i hi ↦ ?_
          have hb := (P.mem_stable.1 hi) l (Nat.lt_succ_self l)
          rw [min_eq_left (sq_le_sq' (by linarith [(abs_le.1 hb).1]) (abs_le.1 hb).2)]
          simp [incVec, hi]
      _ ≤ ∑ i ∈ P.stable l t, min ((P.pt (l + 1) t i - P.pt l t i) ^ 2) (P.wt l t ^ 2) :=
          sum_le_sum_of_subset_of_nonneg (P.stable_anti (Nat.le_succ l) t)
            fun i _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _)
      _ ≤ M * 2 ^ l * P.wt l t ^ 2 := P.sum_stable_min_pt_succ_le ht hlt
  · have he : P.lev (l + 1) t = P.lev l t := le_antisymm (not_lt.1 hlt) (P.lev_le_succ l ht)
    have : ∀ i, incVec (P := P) l t i = 0 := fun i ↦ by
      simp [incVec, P.pt_succ_of_lev_eq ht he]
    simp only [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity

/-- `‖(π_{l+1}(t) − π_l(t)) 1_{I_{l+1}(t)}‖₂ ≤ √M 2^{l/2} r^{−j_l(t)}` ([BL14], p. 1183). -/
theorem norm_incVec_le (hr : 2 ≤ r) (hM : 0 ≤ M) (l : ℕ) {t : Fin n → ℝ} (ht : t ∈ T) :
    ‖WithLp.toLp 2 (incVec (P := P) l t)‖ ≤ √M * √2 ^ l * P.wt l t := by
  rw [EuclideanSpace.norm_eq]
  have hw := wt_pos (P := P) hr l t
  have hp : √((2 : ℝ) ^ l) = √2 ^ l := by
    rw [show (2 : ℝ) ^ l = (√2 ^ l) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two], Real.sqrt_sq (by positivity)]
  have : √M * √2 ^ l * P.wt l t = √(M * 2 ^ l * P.wt l t ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hM, Real.sqrt_sq hw.le, hp]
  rw [this]
  refine Real.sqrt_le_sqrt ?_
  simpa [Real.norm_eq_abs, sq_abs] using sum_incVec_sq_le hr hM l ht

theorem summable_bnd (hr : 2 ≤ r) {S : ℝ} (hS : SumBound P S) {t : Fin n → ℝ} (ht : t ∈ T) :
    Summable fun l ↦ √M * √2 ^ l * P.wt l t := by
  refine ((summable_two_pow_wt hr hS ht).mul_left √M).of_nonneg_of_le
    (fun l ↦ mul_nonneg (by positivity) (wt_pos hr l t).le) fun l ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (wt_pos hr l t).le) (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num) l

/-- `‖π(t) − π_{m(t,·) ∧ k}(t)‖₂ ≤ ∑_{l ≥ k} √M 2^{l/2} r^{−j_l(t)}` ([BL14], pp. 1182–1183). -/
theorem lTwoDist_limPt_netPt_le (hr : 2 ≤ r) (hM : 0 ≤ M) {S : ℝ} (hS : SumBound P S)
    {t : Fin n → ℝ} (ht : t ∈ T) (k : ℕ) :
    lTwoDist (limPt (P := P) t) (netPt (P := P) k t) ≤
      ∑' l, √M * √2 ^ (l + k) * P.wt (l + k) t := by
  have hsumPi : Summable fun l ↦ incVec (P := P) l t :=
    Pi.summable.2 (summable_incVec_apply hr hS ht)
  have hdiff : limPt (P := P) t - netPt (P := P) k t = ∑' l, incVec (P := P) (l + k) t := by
    rw [limPt, netPt, ← hsumPi.sum_add_tsum_nat_add k]
    abel
  have hsumk : Summable fun l ↦ incVec (P := P) (l + k) t := (summable_nat_add_iff k).2 hsumPi
  have hbnd : ∀ l, ‖WithLp.toLp 2 (incVec (P := P) (l + k) t)‖ ≤
      √M * √2 ^ (l + k) * P.wt (l + k) t := fun l ↦ norm_incVec_le hr hM _ ht
  have hsb : Summable fun l ↦ √M * √2 ^ (l + k) * P.wt (l + k) t :=
    (summable_nat_add_iff k).2 (summable_bnd hr hS ht)
  have hnorm : Summable fun l ↦ ‖WithLp.toLp 2 (incVec (P := P) (l + k) t)‖ :=
    hsb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbnd
  have hmap : WithLp.toLp 2 (∑' l, incVec (P := P) (l + k) t) =
      ∑' l, WithLp.toLp 2 (incVec (P := P) (l + k) t) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.map_tsum hsumk)
  calc lTwoDist (limPt (P := P) t) (netPt (P := P) k t)
      = ‖WithLp.toLp 2 (limPt (P := P) t - netPt (P := P) k t)‖ := by
        rw [lTwoDist_eq_dist, dist_eq_norm, ← WithLp.toLp_sub]
    _ = ‖∑' l, WithLp.toLp 2 (incVec (P := P) (l + k) t)‖ := by rw [hdiff, hmap]
    _ ≤ ∑' l, ‖WithLp.toLp 2 (incVec (P := P) (l + k) t)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' l, √M * √2 ^ (l + k) * P.wt (l + k) t := hnorm.tsum_le_tsum hbnd hsb

theorem sum_range_sqrt_two_pow_le_four_mul (m : ℕ) : ∑ k ∈ range (m + 1), √2 ^ k ≤ 4 * √2 ^ m := by
  have h2 : (4 : ℝ) / 3 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ √2 ^ m := by positivity
    nlinarith

/-- The `γ₂` estimate of Theorem 3.1 of [BL14] (pp. 1182–1183), in the form of nets:
`∑ₖ 2^{k/2} ‖π(t) − π_{m(t,·) ∧ k}(t)‖₂ ≤ 4 √M sup_t ∑ₙ 2ⁿ r^{−jₙ(t)}`, with
`π_{m(t,·) ∧ k}(t) ∈ Uₖ`, `|U₀| ≤ 1` and `|Uₖ| ≤ 2^{2^k}`. -/
theorem sum_range_lTwoDist_limPt_netPt_le (hr : 2 ≤ r) (hM : 0 ≤ M) {S : ℝ}
    (hS : SumBound P S) {t : Fin n → ℝ} (ht : t ∈ T) (N : ℕ) :
    ∑ k ∈ range N, √2 ^ k * lTwoDist (limPt (P := P) t) (netPt (P := P) k t) ≤
      4 * √M * S := by
  set b : ℕ → ℝ := fun l ↦ √M * √2 ^ l * P.wt l t with hb
  have hb0 : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (by positivity) (wt_pos hr l t).le
  have hbs : Summable b := summable_bnd hr hS ht
  set g : ℕ → ℕ → ℝ := fun k m ↦ √2 ^ k * if k ≤ m then b m else 0 with hg
  have hgs : ∀ k, Summable (g k) := fun k ↦
    (hbs.mul_left (√2 ^ k)).of_nonneg_of_le (fun m ↦ by
      simp only [hg]; split_ifs <;> simp [hb0]) fun m ↦ by
      simp only [hg]; split_ifs
      · exact le_rfl
      · simp [hb0]
  have htail : ∀ k, ∑' l, b (l + k) = ∑' m, if k ≤ m then b m else 0 := by
    intro k
    have hs : Summable fun m ↦ if k ≤ m then b m else 0 :=
      hbs.of_nonneg_of_le (fun m ↦ by split_ifs <;> simp [hb0]) fun m ↦ by
        split_ifs <;> simp [hb0]
    rw [← hs.sum_add_tsum_nat_add k]
    have h0 : ∑ m ∈ range k, (if k ≤ m then b m else 0) = 0 :=
      sum_eq_zero fun m hm ↦ by simp [not_le.2 (mem_range.1 hm)]
    rw [h0, zero_add]
    exact tsum_congr fun l ↦ by simp
  have hgeom : ∀ m, ∑ k ∈ range N, g k m ≤ 4 * √M * (2 ^ m * P.wt m t) := by
    intro m
    calc ∑ k ∈ range N, g k m = ∑ k ∈ range N with k ≤ m, √2 ^ k * b m := by
          rw [sum_filter]; refine sum_congr rfl fun k _ ↦ ?_; simp only [hg]; split_ifs <;> simp
      _ ≤ ∑ k ∈ range (m + 1), √2 ^ k * b m := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by
            have := hb0 m; positivity
          rw [mem_filter] at hk; exact mem_range.2 (Nat.lt_succ_of_le hk.2)
      _ = (∑ k ∈ range (m + 1), √2 ^ k) * b m := by rw [sum_mul]
      _ ≤ (4 * √2 ^ m) * b m :=
          mul_le_mul_of_nonneg_right (sum_range_sqrt_two_pow_le_four_mul m) (hb0 m)
      _ = 4 * √M * (2 ^ m * P.wt m t) := by
          simp only [hb]
          have : √2 ^ m * √2 ^ m = 2 ^ m := by
            rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
          linear_combination (4 * √M * P.wt m t) * this
  have hsum2 : Summable fun m ↦ 4 * √M * (2 ^ m * P.wt m t) :=
    (summable_two_pow_wt hr hS ht).mul_left _
  calc ∑ k ∈ range N, √2 ^ k * lTwoDist (limPt (P := P) t) (netPt (P := P) k t)
      ≤ ∑ k ∈ range N, ∑' m, g k m := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [hg]
        simp only
        rw [tsum_mul_left, ← htail k]
        exact mul_le_mul_of_nonneg_left (lTwoDist_limPt_netPt_le hr hM hS ht k) (by positivity)
    _ = ∑' m, ∑ k ∈ range N, g k m := (Summable.tsum_finsetSum fun k _ ↦ hgs k).symm
    _ ≤ ∑' m, 4 * √M * (2 ^ m * P.wt m t) :=
        (summable_sum fun k _ ↦ hgs k).tsum_le_tsum hgeom hsum2
    _ = 4 * √M * ∑' m, 2 ^ m * P.wt m t := tsum_mul_left
    _ ≤ 4 * √M * S := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.tsum_le_of_sum_range_le
          (fun m ↦ mul_nonneg (by positivity) (wt_pos hr m t).le) (hS t ht)

end ChainedPartition


/-! ### From nets to the Gaussian functional -/

theorem two_pow_add_one_le_exp {x : ℕ} (hx : 2 ≤ x) : (2 : ℝ) ^ x + 1 ≤ Real.exp x := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (5 / 2 : ℝ) ^ x ≤ Real.exp x := by
    rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) he x
  have h2 : 1 + (x : ℝ) * (1 / 4) ≤ (1 + 1 / 4) ^ x := one_add_mul_le_pow (by norm_num) x
  have h3 : (5 / 2 : ℝ) ^ x = 2 ^ x * (1 + 1 / 4) ^ x := by rw [← mul_pow]; norm_num
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h4 : (4 : ℝ) ≤ 2 ^ x := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hx
  nlinarith

/-- Generic chaining with nets: if every `s ∈ T₂` has points `uₖ(s) ∈ Uₖ` with
`∑ₖ 2^{k/2} ‖s − uₖ(s)‖₂ ≤ B`, where `|U₀| ≤ 1` and `|Uₖ| ≤ 2^{2^k}`, then
`g(T₂) ≤ 2160 B`. This is the bound `γ₂(T₂) ≤ L sup_t ∑ₙ 2^{n/2} dist(t, Uₙ)` of Talagrand's
*The Generic Chaining* (2005), Theorem 1.3.5, used in display (15) of [BL14], combined with
`g ≤ L γ₂`; here it is proved directly from the library's generic chaining bound, using every
fourth net (`|U_{4j}| ≤ 2^{16^j} ≤ e^{16^j} − 1`) projected onto the finite set at hand. -/
theorem gaussianG_le_of_nets {T₂ : Set (Fin n → ℝ)} {U : ℕ → Set (Fin n → ℝ)}
    (hU0 : (U 0).encard ≤ 1) (hU : ∀ k, (U k).encard ≤ 2 ^ 2 ^ k) {B : ℝ}
    (hB : ∀ s ∈ T₂, ∃ u : ℕ → Fin n → ℝ, (∀ k, u k ∈ U k) ∧
      ∀ N, ∑ k ∈ range N, √2 ^ k * lTwoDist s (u k) ≤ B) :
    gaussianG T₂ ≤ ENNReal.ofReal (2160 * B) := by
  classical
  refine iSup₂_le fun F hF ↦ ?_
  by_cases hFne : F.Nonempty
  swap
  · simp [finSupMean, hFne]
  obtain ⟨t₀, ht₀⟩ := hFne
  -- projection onto `F`
  have hproj : ∀ u : Fin n → ℝ, ∃ p ∈ F, ∀ s ∈ F, lTwoDist u p ≤ lTwoDist u s := fun u ↦
    F.exists_min_image (lTwoDist u) ⟨t₀, ht₀⟩
  choose p hpF hpmin using hproj
  set A : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' (F : Set (Fin n → ℝ)) with hA
  have hmemA : ∀ s ∈ F, WithLp.toLp 2 s ∈ A := fun s hs ↦ Set.mem_image_of_mem _ hs
  have : Nonempty A := ⟨⟨_, hmemA t₀ ht₀⟩⟩
  have : Finite A := (F.finite_toSet.image _).to_subtype
  set μ := stdGaussianPi n
  set X := eucGaussProc A
  have hX : ∀ a, AEMeasurable (X a) μ := fun a ↦ (measurable_eucGaussProc A a).aemeasurable
  have hinc : ∀ a b : A, orliczNorm (psiExp 2) (fun ω ↦ X a ω - X b ω) μ ≤
      ((NNReal.sqrt 6 : NNReal) : ℝ≥0∞) * edist a b :=
    fun a b ↦ (isSubGaussianProcess_eucGaussProc A).orliczNorm_sub_le hX a b
  have hsep : (fun ω ↦ ⨆ a : A, ⨆ b : A, ‖X a ω - X b ω‖ₑ) ≤ᵐ[μ]
      fun ω ↦ ⨆ a ∈ (Set.univ : Set A), ⨆ b ∈ (Set.univ : Set A), ‖X a ω - X b ω‖ₑ :=
    Filter.Eventually.of_forall fun ω ↦ le_of_eq (by simp)
  -- the admissible sequence
  set q : (Fin n → ℝ) → A := fun u ↦ ⟨WithLp.toLp 2 (p u), hmemA _ (hpF u)⟩ with hq
  set Sq : ℕ → Set A := fun j ↦ q '' U (4 * j) with hSq
  obtain ⟨u₀, hu₀, -⟩ := hB t₀ (hF ht₀)
  have hUne : ∀ k, (U k).Nonempty := fun k ↦ ⟨u₀ k, hu₀ k⟩
  have hne : ∀ j, (Sq j).Nonempty := fun j ↦ (hUne (4 * j)).image q
  have hadm : IsAdmissibleSeq (psiExp 2) Sq := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · refine le_antisymm ((Set.encard_image_le _ _).trans hU0) ?_
      exact Set.one_le_encard_iff_nonempty.2 (hne 0)
    · have h1 : (Sq j).encard ≤ 2 ^ 2 ^ (4 * j) := (Set.encard_image_le _ _).trans (hU _)
      have hx : 2 ≤ 2 ^ (4 * j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : ((2 : ℝ) ^ 2 ^ (4 * j)) ≤ psiExp 2 (4 ^ j) := by
        have e : ((4 : ℝ) ^ j) ^ (2 : ℝ) = ((2 ^ (4 * j) : ℕ) : ℝ) := by
          rw [Real.rpow_two, ← pow_mul]; push_cast
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
        rw [psiExp, e]
        linarith [two_pow_add_one_le_exp hx]
      calc ((Sq j).encard : ℝ≥0∞) ≤ ((2 ^ 2 ^ (4 * j) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
        _ = ENNReal.ofReal ((2 : ℝ) ^ 2 ^ (4 * j)) := by
          rw [ENNReal.ofReal_pow zero_le_two]; simp
        _ ≤ ENNReal.ofReal (psiExp 2 (4 ^ j)) := ENNReal.ofReal_le_ofReal h2
  have hO := genericChaining_psiExp one_le_two μ X hX (NNReal.sqrt 6) hinc Set.univ
    (Set.to_countable _) hsep Sq hadm hne
  -- the chain sums
  have hchain : ∀ a : A, chainSum Sq a ≤ ENNReal.ofReal (2 * B) := by
    rintro ⟨_, s, hs, rfl⟩
    obtain ⟨u, hu, hsum⟩ := hB s (hF hs)
    have hd : ∀ k, lTwoDist s (p (u k)) ≤ 2 * lTwoDist s (u k) := by
      intro k
      calc lTwoDist s (p (u k)) ≤ lTwoDist s (u k) + lTwoDist (u k) (p (u k)) :=
            lTwoDist_triangle _ _ _
        _ ≤ lTwoDist s (u k) + lTwoDist (u k) s := by gcongr; exact hpmin _ s hs
        _ = 2 * lTwoDist s (u k) := by rw [lTwoDist_comm (u k) s]; ring
    have hdnn : ∀ k, 0 ≤ lTwoDist s (u k) := fun k ↦ Real.sqrt_nonneg _
    have hterm : ∀ j, Metric.infEDist (⟨WithLp.toLp 2 s, hmemA s hs⟩ : A) (Sq j) * 4 ^ j ≤
        ENNReal.ofReal (2 * (√2 ^ (4 * j) * lTwoDist s (u (4 * j)))) := by
      intro j
      have hmem : q (u (4 * j)) ∈ Sq j := Set.mem_image_of_mem _ (hu _)
      have h4 : (4 : ℝ≥0∞) ^ j = ENNReal.ofReal (√2 ^ (4 * j)) := by
        rw [pow_mul, show √2 ^ 4 = (4 : ℝ) by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num,
          ENNReal.ofReal_pow (by norm_num)]
        simp
      calc Metric.infEDist (⟨WithLp.toLp 2 s, hmemA s hs⟩ : A) (Sq j) * 4 ^ j
          ≤ edist (⟨WithLp.toLp 2 s, hmemA s hs⟩ : A) (q (u (4 * j))) * 4 ^ j := by
            gcongr; exact Metric.infEDist_le_edist_of_mem hmem
        _ = ENNReal.ofReal (lTwoDist s (p (u (4 * j)))) * ENNReal.ofReal (√2 ^ (4 * j)) := by
            rw [h4, Subtype.edist_mk_mk, edist_dist, ← lTwoDist_eq_dist]
        _ = ENNReal.ofReal (lTwoDist s (p (u (4 * j))) * √2 ^ (4 * j)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
        _ ≤ ENNReal.ofReal (2 * (√2 ^ (4 * j) * lTwoDist s (u (4 * j)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := hd (4 * j)
            have : 0 ≤ √2 ^ (4 * j) := by positivity
            nlinarith
    calc chainSum Sq ⟨WithLp.toLp 2 s, hmemA s hs⟩
        ≤ ∑' j, ENNReal.ofReal (2 * (√2 ^ (4 * j) * lTwoDist s (u (4 * j)))) :=
          ENNReal.tsum_le_tsum hterm
      _ ≤ ∑' k, ENNReal.ofReal (2 * (√2 ^ k * lTwoDist s (u k))) :=
          ENNReal.tsum_comp_le_tsum_of_injective (fun a b h ↦ by omega)
            (fun k ↦ ENNReal.ofReal (2 * (√2 ^ k * lTwoDist s (u k))))
      _ ≤ ENNReal.ofReal (2 * B) := by
          refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by have := hdnn k; positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_sum]
          linarith [hsum N]
  have hsup : ⨆ a, chainSum Sq a ≤ ENNReal.ofReal (2 * B) := iSup_le hchain
  have hL := lintegral_rpow_le_of_orliczNormENN_psiExp_le two_pos hO one_pos
  simp only [ENNReal.rpow_one] at hL
  -- the pointwise bound `max_F G − G_{t₀} ≤ sup_{a,b} |G_a − G_b|`
  have hint : Integrable (fun g ↦ supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) μ :=
    (integrable_supLin integrable_coord ⟨t₀, ht₀⟩).sub (integrable_gaussProc t₀)
  have hnn : 0 ≤ᵐ[μ] fun g ↦ supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g :=
    Filter.Eventually.of_forall fun g ↦ sub_nonneg.2 (by
      unfold supLin gaussProc
      exact Finset.le_sup' (fun t : Fin n → ℝ ↦ ∑ i, t i * g i) ht₀)
  have hpt : ∀ g, ENNReal.ofReal (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ≤
      ⨆ a : A, ⨆ b : A, ‖X a g - X b g‖ₑ := by
    intro g
    obtain ⟨t₁, ht₁, hmax⟩ := Finset.exists_mem_eq_sup' ⟨t₀, ht₀⟩ (fun t ↦ ∑ i, t i * g i)
    refine le_trans ?_ (le_iSup_of_le ⟨_, hmemA t₁ ht₁⟩ (le_iSup_of_le ⟨_, hmemA t₀ ht₀⟩ le_rfl))
    have hXe : ∀ t (ht : WithLp.toLp 2 t ∈ A), X ⟨_, ht⟩ g = gaussProc t g := fun t ht ↦ by
      simp [X, eucGaussProc, gaussProc]
    rw [hXe, hXe, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
    show F.sup' _ (fun t ↦ ∑ i, t i * g i) - gaussProc t₀ g = gaussProc t₁ g - gaussProc t₀ g
    rw [hmax]
    rfl
  have hmean : finSupMean μ gaussProc F =
      ∫ g, (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ∂μ := by
    rw [integral_sub (integrable_supLin integrable_coord ⟨t₀, ht₀⟩) (integrable_gaussProc t₀),
      integral_gaussProc, sub_zero]
    simp only [finSupMean, show F.Nonempty from ⟨t₀, ht₀⟩, ↓reduceDIte]
    rfl
  have hB0 : 0 ≤ B := by
    obtain ⟨u, -, hsum⟩ := hB t₀ (hF ht₀)
    simpa using hsum 0
  calc ENNReal.ofReal (finSupMean μ gaussProc F)
      = ∫⁻ g, ENNReal.ofReal (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ∂μ := by
        rw [hmean, ofReal_integral_eq_lintegral_ofReal hint hnn]
    _ ≤ ∫⁻ g, ⨆ a : A, ⨆ b : A, ‖X a g - X b g‖ₑ ∂μ := lintegral_mono hpt
    _ ≤ 2 * ENNReal.ofReal ((1 / 2 / Real.exp 1) ^ (1 / 2 : ℝ)) *
          (180 * ((NNReal.sqrt 6 : NNReal) : ℝ≥0∞) * ⨆ a, chainSum Sq a) := hL
    _ ≤ 2 * 1 * (180 * 3 * ENNReal.ofReal (2 * B)) := by
        gcongr
        · rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by positivity) ?_ (by norm_num))
          rw [div_le_one (Real.exp_pos 1)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        · have : NNReal.sqrt 6 ≤ 3 := by
            rw [NNReal.sqrt_le_iff_le_sq]; norm_num
          exact_mod_cast this
    _ = ENNReal.ofReal (2160 * B) := by
        rw [show (2160 : ℝ) * B = 1080 * (2 * B) by ring, ENNReal.ofReal_mul (by norm_num)]
        norm_num
        ring


/-! ### Theorem 3.1 -/

namespace ChainedPartition

variable {T : Set (Fin n → ℝ)} {r M : ℝ}

/-- **Theorem 3.1** of [BL14] (p. 1180), with the `γ₂` bound in the form of nets (display (15)):
given the data of a `ChainedPartition` with `r ≥ 2`, `M ≥ 0` and
`sup_{t ∈ T} ∑ₙ 2ⁿ r^{−jₙ(t)} ≤ S`, there are `T₁, T₂` with `T ⊆ T₁ + T₂`,
`sup_{t ∈ T₁} ‖t‖₁ ≤ 37 M S`, and nets `Uₖ` (`|U₀| ≤ 1`, `|Uₖ| ≤ 2^{2^k}`) such that every
`s ∈ T₂` has `∑ₖ 2^{k/2} dist(s, Uₖ) ≤ 4 √M S`. -/
theorem exists_subset_add_nets (hr : 2 ≤ r) (hM : 0 ≤ M) (P : ChainedPartition T r M) {S : ℝ}
    (hS : SumBound P S) :
    ∃ T₁ T₂ : Set (Fin n → ℝ), T ⊆ T₁ + T₂ ∧ (∀ t ∈ T₁, lOne t ≤ 37 * M * S) ∧
      ∃ U : ℕ → Set (Fin n → ℝ), (U 0).encard ≤ 1 ∧ (∀ k, (U k).encard ≤ 2 ^ 2 ^ k) ∧
        ∀ s ∈ T₂, ∃ u : ℕ → Fin n → ℝ, (∀ k, u k ∈ U k) ∧
          ∀ N, ∑ k ∈ range N, √2 ^ k * lTwoDist s (u k) ≤ 4 * √M * S := by
  refine ⟨(fun t ↦ t - limPt (P := P) t) '' T, limPt (P := P) '' T, fun t ht ↦ ?_, ?_,
    netSet (P := P), encard_netSet_zero_le, encard_netSet_le, ?_⟩
  · exact Set.mem_add.2 ⟨_, ⟨t, ht, rfl⟩, _, ⟨t, ht, rfl⟩, sub_add_cancel _ _⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact lOne_sub_limPt_le hr hM hS ht
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨fun k ↦ netPt (P := P) k t, fun k ↦ netPt_mem_netSet k ht,
      sum_range_lTwoDist_limPt_netPt_le hr hM hS ht⟩

/-- **Theorem 3.1** of [BL14] (p. 1180) with the Gaussian functional: `T ⊆ T₁ + T₂`,
`sup_{t ∈ T₁} ‖t‖₁ ≤ 37 M S` and `g(T₂) ≤ 8640 √M S`, where
`S ≥ sup_{t ∈ T} ∑ₙ 2ⁿ r^{−jₙ(t)}`. The paper states `γ₂(T₂) ≤ L √M S`, which gives this form
by `g ≤ L γ₂` (display (1)). -/
theorem exists_subset_add_gaussianG_le (hr : 2 ≤ r) (hM : 0 ≤ M) (P : ChainedPartition T r M)
    {S : ℝ} (hS : SumBound P S) :
    ∃ T₁ T₂ : Set (Fin n → ℝ), T ⊆ T₁ + T₂ ∧ (∀ t ∈ T₁, lOne t ≤ 37 * M * S) ∧
      gaussianG T₂ ≤ ENNReal.ofReal (8640 * √M * S) := by
  obtain ⟨T₁, T₂, hsub, h₁, U, hU0, hU, hnet⟩ := exists_subset_add_nets hr hM P hS
  refine ⟨T₁, T₂, hsub, h₁, ?_⟩
  have := gaussianG_le_of_nets hU0 hU hnet
  rwa [show 2160 * (4 * √M * S) = 8640 * √M * S by ring] at this

end ChainedPartition

/-! ### Homogeneity -/

theorem finSupMean_image_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (Fin n → ℝ) → Ω → ℝ) (hX : ∀ (c : ℝ) t ω, X (c • t) ω = c * X t ω) {c : ℝ}
    (hc : 0 ≤ c) (F : Finset (Fin n → ℝ)) [DecidableEq (Fin n → ℝ)] :
    finSupMean μ X (F.image (c • ·)) = c * finSupMean μ X F := by
  by_cases hF : F.Nonempty
  · have hF' : (F.image (c • ·)).Nonempty := hF.image _
    simp only [finSupMean, hF, hF', ↓reduceDIte]
    rw [← integral_const_mul]
    congr 1
    funext ω
    rw [Finset.sup'_image]
    simp only [Function.comp_def, hX]
    exact (Finset.apply_sup'_eq_sup'_comp hF (fun x ↦ c * x)
      fun x y ↦ mul_max_of_nonneg x y hc).symm
  · have hF' : ¬ (F.image (c • ·)).Nonempty := by rwa [Finset.image_nonempty]
    simp [finSupMean, hF, hF']

theorem expSup_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (Fin n → ℝ) → Ω → ℝ) (hX : ∀ (c : ℝ) t ω, X (c • t) ω = c * X t ω) {c : ℝ}
    (hc : 0 < c) (T : Set (Fin n → ℝ)) :
    expSup μ X (c • T) = ENNReal.ofReal c * expSup μ X T := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun F hF ↦ ?_
    set G := F.image (c⁻¹ • ·) with hG
    have hGT : (G : Set (Fin n → ℝ)) ⊆ T := by
      intro x hx
      rw [hG, coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := Set.mem_smul_set.1 (hF hy)
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using ht
    have hFG : F = G.image (c • ·) := by
      rw [hG, image_image]
      conv_lhs => rw [← image_id (s := F)]
      refine image_congr fun x _ ↦ ?_
      simp [smul_smul, mul_inv_cancel₀ hc.ne']
    rw [hFG, finSupMean_image_smul μ X hX hc.le, ENNReal.ofReal_mul hc.le]
    gcongr
    exact le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T) ↦
      ENNReal.ofReal (finSupMean μ X G)) G hGT le_rfl
  · rw [expSup, ENNReal.mul_iSup]
    refine iSup_le fun G ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hG ↦ ?_
    have hGT : ((G.image (c • ·) : Finset _) : Set (Fin n → ℝ)) ⊆ c • T := by
      intro x hx
      rw [coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Set.smul_mem_smul_set (hG hy)
    rw [← ENNReal.ofReal_mul hc.le, ← finSupMean_image_smul μ X hX hc.le]
    exact le_iSup₂_of_le (f := fun (F : Finset (Fin n → ℝ)) (_ : (F : Set _) ⊆ c • T) ↦
      ENNReal.ofReal (finSupMean μ X F)) _ hGT le_rfl

theorem bernoulliB_smul {c : ℝ} (hc : 0 < c) (T : Set (Fin n → ℝ)) :
    bernoulliB (c • T) = ENNReal.ofReal c * bernoulliB T :=
  expSup_smul _ _ (fun c t e ↦ by simp [bernoulliProc, mul_sum, mul_assoc]) hc T

theorem gaussianG_smul {c : ℝ} (hc : 0 < c) (T : Set (Fin n → ℝ)) :
    gaussianG (c • T) = ENNReal.ofReal c * gaussianG T :=
  expSup_smul _ _ (fun c t g ↦ by simp [gaussProc, mul_sum, mul_assoc]) hc T

theorem lOne_smul (c : ℝ) (t : Fin n → ℝ) : lOne (c • t) = |c| * lOne t := by
  simp [lOne, mul_sum, abs_mul]

/-- A set with `b(T) = 0` has at most one point (the remark in
`EmpiricalProcess.Literature.BednorzLatala`), by `‖s − t‖₂ ≤ 2√3 b(T)`. -/
theorem eq_of_bernoulliB_eq_zero {T : Set (Fin n → ℝ)} (h : bernoulliB T = 0) {s t : Fin n → ℝ}
    (hs : s ∈ T) (ht : t ∈ T) : s = t := by
  have h1 := ofReal_lTwoDist_le_bernoulliB hs ht
  rw [h, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, lTwoDist_eq_dist] at h1
  have := dist_le_zero.1 h1
  exact WithLp.toLp_injective 2 this

theorem gaussianG_eq_zero_of_subsingleton {T : Set (Fin n → ℝ)}
    (h : ∀ s ∈ T, ∀ t ∈ T, s = t) : gaussianG T = 0 := by
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) bot_le
  by_cases hne : F.Nonempty
  · obtain ⟨t, ht⟩ := hne
    have hsing : F = {t} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨ht, fun s hs ↦ h s (hF hs) t (hF ht)⟩
    subst hsing
    simp [finSupMean, Finset.sup'_singleton, integral_gaussProc]
  · simp [finSupMean, hne]

/-! ### The Bernoulli conjecture from the partition construction -/

/-- The partition construction of [BL14], Sections 4–7 (Proposition 6.2 with the choice of the
points `πₙ(A)` in the proof of Theorem 1.1, pp. 1189–1195), as a `Prop`: every `T ⊆ ℝⁿ` with
`b(T) = 1/4` carries a `ChainedPartition` with parameters `r`, `M` whose sums
`∑ₙ 2ⁿ r^{−jₙ(t)}` are bounded by `K`. [BL14] proves this for `r = 2^κ` with `κ` a sufficiently
large universal integer, `M = r⁴` and `K = (5/4) K(r)` (display (23) with `j₀ = 0`, using
`Δ₂(T) ≤ 4 b(T) = 1` by Lemma 2.1 for assumption (i)). It holds for `r = 2^92`, `M = r⁴` and
`K = (5/4) partitionConst` (`chainedPartitionExistence_of_choppedPartitionExistence` with
`choppedPartitionExistence` of `EmpiricalProcess.Literature.BednorzLatalaProposition62`). -/
def ChainedPartitionExistence (r M K : ℝ) : Prop :=
  ∀ (n : ℕ) (T : Set (Fin n → ℝ)), bernoulliB T = ENNReal.ofReal (1 / 4) →
    ∃ P : ChainedPartition T r M, P.SumBound K

/-- **Theorem 1.1** of [BL14] (p. 1169) from the partition construction: Theorem 3.1 (proved
here as `ChainedPartition.exists_subset_add_gaussianG_le`) and homogeneity reduce the Bernoulli
conjecture to `ChainedPartitionExistence r M K`, with constant
`L = 4 (37 M + 8640 √M) K`. The proof follows Section 7 of [BL14] (p. 1194: "by homogeneity we
may assume that `b(T) = 1/4`"); the case `b(T) = 0` (a set with at most one point) is treated
separately. The hypothesis holds for `r = 2^92` (see `ChainedPartitionExistence`), so the
theorem is not vacuous. -/
theorem bernoulliConjecture_of_chainedPartitionExistence {r M K : ℝ} (hr : 2 ≤ r) (hM : 0 ≤ M)
    (h : ChainedPartitionExistence r M K) :
    BernoulliConjecture (4 * (37 * M + 8640 * √M) * K) := by
  intro n T hfin
  set L := 4 * (37 * M + 8640 * √M) * K with hL
  by_cases h0 : bernoulliB T = 0
  · refine ⟨{0}, T, fun t ht ↦ Set.mem_add.2 ⟨0, rfl, t, ht, zero_add t⟩, ?_, ?_⟩
    · rintro t rfl
      simp [lOne]
    · rw [gaussianG_eq_zero_of_subsingleton fun s hs t ht ↦ eq_of_bernoulliB_eq_zero h0 hs ht]
      exact bot_le
  set β := (bernoulliB T).toReal with hβ
  have hβpos : 0 < β := ENNReal.toReal_pos h0 hfin.ne
  have hbT : bernoulliB T = ENNReal.ofReal β := (ENNReal.ofReal_toReal hfin.ne).symm
  set c := (4 * β)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hbT' : bernoulliB (c • T) = ENNReal.ofReal (1 / 4) := by
    rw [bernoulliB_smul hcpos, hbT, ← ENNReal.ofReal_mul hcpos.le]
    congr 1
    rw [hc]; field_simp
  obtain ⟨P, hS⟩ := h n (c • T) hbT'
  have hTne : (c • T).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : bernoulliB (∅ : Set (Fin n → ℝ)) = 0 := by
      refine le_antisymm (iSup₂_le fun F hF ↦ ?_) bot_le
      have : F = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hF)
      simp [this, finSupMean]
    rw [hne, this] at hbT'
    norm_num at hbT'
  obtain ⟨t₀, ht₀⟩ := hTne
  have hK : 0 ≤ K := (ChainedPartition.wt_pos (P := P) hr 0 t₀).le.trans
    (ChainedPartition.wt_zero_le hS ht₀)
  obtain ⟨T₁, T₂, hsub, h₁, h₂⟩ := ChainedPartition.exists_subset_add_gaussianG_le hr hM P hS
  have hcinv : c⁻¹ = 4 * β := by rw [hc, inv_inv]
  refine ⟨c⁻¹ • T₁, c⁻¹ • T₂, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 (hsub (Set.smul_mem_smul_set ht))
    refine Set.mem_add.2 ⟨c⁻¹ • a, Set.smul_mem_smul_set ha, c⁻¹ • b, Set.smul_mem_smul_set hb,
      ?_⟩
    rw [← smul_add, hab, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
  · rintro _ ⟨a, ha, rfl⟩
    rw [hbT, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L) ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lOne_smul, abs_of_pos (inv_pos.2 hcpos), hcinv]
    have := h₁ a ha
    have h37 : 37 * M * K ≤ (37 * M + 8640 * √M) * K := by
      have : 0 ≤ 8640 * √M * K := by positivity
      nlinarith
    calc 4 * β * lOne a ≤ 4 * β * (37 * M * K) := by gcongr
      _ ≤ 4 * β * ((37 * M + 8640 * √M) * K) := by gcongr
      _ = L * β := by rw [hL]; ring
  · rw [gaussianG_smul (inv_pos.2 hcpos), hbT, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L)]
    calc ENNReal.ofReal c⁻¹ * gaussianG T₂ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (8640 * √M * K) :=
          by gcongr
      _ = ENNReal.ofReal (c⁻¹ * (8640 * √M * K)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (L * β) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hcinv, hL]
          have : 0 ≤ 37 * M * K := by positivity
          nlinarith


/-! ### Non-vacuity -/

/-- The two-point set `{0, 𝟙} ⊆ ℝ¹` used in the non-vacuity example. -/
def twoPointSet : Set (Fin 1 → ℝ) := {0, fun _ ↦ 1}

/-- A `ChainedPartition` for `{0, 𝟙} ⊆ ℝ¹` with `r = 4`, `M = 1`: `A₀ = {T}`, `Aₖ` the two
singletons for `k ≥ 1`, `π₀ = 0`, `πₖ(t) = t` for `k ≥ 1` and `jₖ = k`. -/
noncomputable def twoPointChainedPartition : ChainedPartition twoPointSet 4 1 := by
  classical
  exact
  { cell := fun k t ↦ if k = 0 then 0 else if t = 0 then 0 else 1
    pt := fun k t ↦ if k = 0 then 0 else t
    lev := fun k _ ↦ k
    cell_zero := fun s _ t _ ↦ by simp
    cell_succ := fun k s hs t ht h ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, hk] at h ⊢; exact h
    encard_cell := fun k ↦ by
      have hsub : (fun t ↦ if k = 0 then 0 else if t = 0 then 0 else 1) '' twoPointSet ⊆
          ({0, 1} : Set ℕ) := by
        rintro _ ⟨t, -, rfl⟩
        by_cases hk : k = 0 <;> by_cases ht : t = 0 <;> simp [hk, ht]
      refine (Set.encard_le_encard hsub).trans ?_
      rw [Set.encard_pair zero_ne_one]
      calc (2 : ℕ∞) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
    pt_congr := fun k s hs t ht h ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte] at h ⊢
        simp only [twoPointSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · rfl
        · have : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
            simpa using congr_fun h 0
          simp [this] at h
        · have : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
            simpa using congr_fun h 0
          simp [this] at h
        · rfl
    lev_congr := fun k s _ t _ _ ↦ rfl
    pt_zero_mem := fun t _ ↦ by simp [twoPointSet]
    sum_sq_le := fun s hs t ht ↦ by
      simp only [twoPointSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    step := fun k t ht ↦ by
      refine Or.inr ⟨by push_cast; omega, by simpa using ht, rfl, ?_⟩
      simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_self]
      refine (sum_nonpos fun i _ ↦ ?_).trans (by positivity)
      exact (min_le_left _ _).trans (by norm_num) }

theorem twoPointChainedPartition_sumBound : twoPointChainedPartition.SumBound 2 := by
  intro t _ N
  have h : ∀ k : ℕ, (2 : ℝ) ^ k * twoPointChainedPartition.wt k t = (1 / 2) ^ k := by
    intro k
    simp only [ChainedPartition.wt, twoPointChainedPartition, zpow_neg, zpow_natCast]
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, one_div, inv_pow]
  simp only [h]
  calc ∑ k ∈ range N, (1 / 2 : ℝ) ^ k ≤ ∑' k, (1 / 2 : ℝ) ^ k :=
        Summable.sum_le_tsum _ (fun k _ ↦ by positivity) (summable_geometric_of_lt_one
          (by norm_num) (by norm_num))
    _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity of Theorem 3.1 (`ChainedPartition.exists_subset_add_gaussianG_le`): its
hypotheses hold for `T = {0, 𝟙} ⊆ ℝ¹` with `r = 4`, `M = 1`, `S = 2`, giving a decomposition
with `‖t‖₁ ≤ 74` on `T₁` and `g(T₂) ≤ 17280`. -/
theorem twoPointSet_exists_subset_add :
    ∃ T₁ T₂ : Set (Fin 1 → ℝ), twoPointSet ⊆ T₁ + T₂ ∧ (∀ t ∈ T₁, lOne t ≤ 74) ∧
      gaussianG T₂ ≤ ENNReal.ofReal 17280 := by
  obtain ⟨T₁, T₂, h, h₁, h₂⟩ := ChainedPartition.exists_subset_add_gaussianG_le (by norm_num)
    (by norm_num) twoPointChainedPartition twoPointChainedPartition_sumBound
  refine ⟨T₁, T₂, h, fun t ht ↦ (h₁ t ht).trans (by norm_num), h₂.trans_eq ?_⟩
  norm_num

end EmpiricalProcess.BednorzLatala
