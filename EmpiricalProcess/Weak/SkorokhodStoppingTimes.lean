/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMetric

/-!
# The deterministic step of Theorem 1.14.8

van der Vaart and Wellner (2023), §1.14.1, pp. 87–89: the proof of Theorem 1.14.8 (tightness
in `D[0, 1]` through stopping times) starts from a deterministic bound on the Skorokhod modulus
`w'(z, δ/2)` of a path in terms of the spacings of its forward and backward `ε`-oscillation
times. This file proves that bound, for paths on `[a, b]` with values in a pseudometric space.

## Main declarations

* `skorokhodModulus_le_of_nodes`: a partition `a = g₀ < g₁ < ⋯ < g_m = b` with spacings bigger
  than `δ`, on whose blocks `[gᵢ, gᵢ₊₁)` a function stays within `η` of its value at the left
  end, gives `w'(z, δ) ≤ η`.
* `skorokhodModulus_half_le_of_forward_backward`: the bound of p. 89. If
  `a = τ₀ ≤ σ₁ ≤ τ₁ ≤ ⋯ ≤ σ_k ≤ τ_k < τ_{k+1} = b` (with `σ₀ = a`), the path stays within `ε` of
  `z(τᵢ)` on `[τᵢ, τᵢ₊₁)` and on `[σᵢ, τᵢ]`, and `τᵢ₊₁ − σᵢ > 2δ` for `i < k`, then
  `w'(z, δ/2) ≤ 6ε + d(z(b − δ), z(b−))`.
* Non-vacuity: the jump `1{1/2 ≤ ·}` with `ε = 0`, `δ = 1/5`.

## Conventions and deviations

* The time set is `[a, b]` (the book: `[0, 1]`); values in any pseudometric space (the book:
  `ℝ`). A path `z` on `[a, b]` is evaluated at real times through the projection onto `[a, b]`.
* The forward times `τᵢ` and backward times `σᵢ` are not constructed here: the bound is proved
  for any times with the properties that the book derives from their definitions as hitting
  times (p. 88): `|z(t) − z(τᵢ)| ≤ ε` for `τᵢ ≤ t < τᵢ₊₁` and for `σᵢ ≤ t ≤ τᵢ`, and
  `τᵢ ≤ σᵢ₊₁`. The left limit `z(b−)` is any limit `L` of `z(u)` as `u ↑ b`.
* As in the book, the gaps `τᵢ − σᵢ₋₁` are assumed bigger than `2δ`, so that the midpoints
  `sᵢ = (σᵢ + τᵢ)/2` are more than `δ` apart. The book concludes
  `w'(z, δ/2) ≤ 8ε + |z(1 − δ) − z(1−)|`; here the constant is `6ε` instead of `8ε`: the
  modulus measures the distance to the value at the left end of each block, and the bound is
  counted directly in that form.

## Related files

The construction of the times `τᵢ = inf{t ≥ τᵢ₋₁ : |z(t) − z(τᵢ₋₁)| > ε}` and
`σᵢ = sup{t ≤ τᵢ : |z(t) − z(τᵢ)| ≥ ε}` of p. 87, the verification of the hypotheses of
`skorokhodModulus_half_le_of_forward_backward` for them (including the finiteness of the number
`k` of times before `b`), the passage from `supᵢ` to `minᵢ` through Lemma 1.14.10, and the
tightness criterion of p. 88 are in `EmpiricalProcess.Weak.SkorokhodStoppingTimesTight`.

The derivation, in the proof of Theorem 1.14.8 (pp. 89–91), of the bound on
`P(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < 1)` from conditions (ii) and (iii) through stopping
times relative to the filtration of `Xₙ`, finitely discrete stopping times and their
discretization, and the application of Lemma 1.14.9, together with Theorem 1.14.8 itself, are
in `EmpiricalProcess.Weak.SkorokhodAldous`; Lemma 1.14.9 itself is in
`EmpiricalProcess.Weak.SkorokhodRandomTimes`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function

section Nodes

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- **The Skorokhod modulus from a partition**: if `a = g₀ < g₁ < ⋯ < g_m = b` with
`gᵢ₊₁ − gᵢ > δ ≥ 0` and `d(z(t), z(gᵢ)) ≤ η` for `gᵢ ≤ t < gᵢ₊₁`, then `w'(z, δ) ≤ η`, for
the library's form of `w'` (definition (1.14.4), p. 85). -/
theorem skorokhodModulus_le_of_nodes (hab : a ≤ b) {z : Icc a b → E} {δ η : ℝ} (hδ : 0 ≤ δ)
    {g : ℕ → ℝ} {m : ℕ} (hg0 : g 0 = a) (hgm : g m = b) (hgap : ∀ i < m, g i + δ < g (i + 1))
    (hblock : ∀ i < m, ∀ t : Icc a b, g i ≤ t → (t : ℝ) < g (i + 1) →
      dist (z t) (z (projIcc a b hab (g i))) ≤ η) :
    skorokhodModulus z δ ≤ ENNReal.ofReal η := by
  classical
  have hlt : ∀ i j, i < j → j ≤ m → g i + δ < g j := by
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · have h1 := ih h (by omega)
        have h2 := hgap j (by omega)
        linarith
      · subst h
        exact hgap i (by omega)
  have hmem : ∀ i ≤ m, g i ∈ Icc a b := by
    intro i him
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [hg0]
      · linarith [hlt 0 i hi him]
    · rcases eq_or_lt_of_le him with rfl | hi
      · rw [hgm]
      · linarith [hlt i m hi le_rfl]
  have hproj : ∀ i ≤ m, ((projIcc a b hab (g i) : Icc a b) : ℝ) = g i := fun i hi =>
    congrArg Subtype.val (projIcc_of_mem hab (hmem i hi))
  set P : Finset (Icc a b) := (Finset.range (m + 1)).image fun i => projIcc a b hab (g i)
    with hP
  have hPmem : ∀ p ∈ P, ∃ i ≤ m, p = projIcc a b hab (g i) := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), rfl⟩
  have hgmem : ∀ i ≤ m, projIcc a b hab (g i) ∈ P := fun i hi =>
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩
  -- the order of the nodes follows their indices
  have hidx : ∀ i ≤ m, ∀ j ≤ m, g i < g j → i < j := by
    intro i hi j hj hij
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
    · rw [h'] at hij; exact lt_irrefl _ hij
    · linarith [hlt j i h' hi]
  have h1 : ∀ t : Icc a b, ∃ p ∈ P, p ≤ t := fun t =>
    ⟨_, hgmem 0 (Nat.zero_le _), by
      rw [← Subtype.coe_le_coe, hproj 0 (Nat.zero_le _), hg0]; exact t.2.1⟩
  have h2 : ∀ t : Icc a b, ∃ p ∈ P, t ≤ p := fun t =>
    ⟨_, hgmem m le_rfl, by rw [← Subtype.coe_le_coe, hproj m le_rfl, hgm]; exact t.2.2⟩
  have h3 : ∀ p ∈ P, ∀ q ∈ P, p < q → δ < dist p q := by
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := hPmem p hp
    obtain ⟨j, hj, rfl⟩ := hPmem q hq
    rw [← Subtype.coe_lt_coe, hproj i hi, hproj j hj] at hpq
    rw [Subtype.dist_eq, hproj i hi, hproj j hj, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.2 hpq)]
    linarith [hlt i j (hidx i hi j hj hpq) hj]
  refine (iInf₂_le P ⟨h1, h2, h3⟩).trans (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_)
  obtain ⟨i, hi, rfl⟩ := hPmem p hp
  rcases eq_or_lt_of_le hi with rfl | him
  · have : t = projIcc a b hab (g i) := le_antisymm (by
      rw [← Subtype.coe_le_coe, hproj i le_rfl, hgm]; exact t.2.2) ht.1
    rw [this, edist_self]
    exact zero_le
  · rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (hblock i him t ?_ ?_)
    · rw [← hproj i hi]; exact Subtype.coe_le_coe.2 ht.1
    · have := ht.2 _ (hgmem (i + 1) him) (by
        rw [← Subtype.coe_lt_coe, hproj i hi, hproj (i + 1) him]; linarith [hgap i him])
      rw [← Subtype.coe_lt_coe, hproj (i + 1) him] at this
      exact this

end Nodes

section ForwardBackward

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- **The deterministic step in the proof of Theorem 1.14.8** (pp. 88–89). Let
`a = τ₀ ≤ σ₁ ≤ τ₁ ≤ σ₂ ≤ ⋯ ≤ σ_k ≤ τ_k < τ_{k+1} = b`, with `σ₀ = a`, be times such that a path
`z` on `[a, b]` stays within `ε` of `z(τᵢ)` on `[τᵢ, τᵢ₊₁)` and on `[σᵢ, τᵢ]` (for `i ≤ k`), and
`τᵢ₊₁ − σᵢ > 2δ` for `i < k`, where `0 < δ < b − a`. If `z(u) → L` as `u ↑ b`, then
`w'(z, δ/2) ≤ 6ε + d(z(b − δ), L)`. As in the book, the partition consists of the midpoints
`sᵢ = (σᵢ + τᵢ)/2`, whose blocks `[sᵢ, sᵢ₊₁) ⊆ [σᵢ, τᵢ₊₁)` carry oscillation at most `2ε`;
the last midpoint is dropped if it is within `δ/2` of `b`. Deviation: `6ε` instead of the
book's `8ε`, because of the library's one-sided modulus. The times are not required to be
hitting times. -/
theorem skorokhodModulus_half_le_of_forward_backward (hab : a < b) {z : Icc a b → E}
    {ε δ : ℝ} (hδ : 0 < δ) (hδb : δ < b - a) {k : ℕ} {τ σ : ℕ → ℝ}
    (hτ0 : τ 0 = a) (hσ0 : σ 0 = a) (hτk : τ k < b) (hτk1 : τ (k + 1) = b)
    (hστ : ∀ i ≤ k, σ i ≤ τ i) (hτσ : ∀ i < k, τ i ≤ σ (i + 1))
    (hgap : ∀ i < k, 2 * δ < τ (i + 1) - σ i)
    (hfwd : ∀ i ≤ k, ∀ t : Icc a b, τ i ≤ t → (t : ℝ) < τ (i + 1) →
      dist (z t) (z (projIcc a b hab.le (τ i))) ≤ ε)
    (hbwd : ∀ i ≤ k, ∀ t : Icc a b, σ i ≤ t → (t : ℝ) ≤ τ i →
      dist (z t) (z (projIcc a b hab.le (τ i))) ≤ ε)
    {L : E} (hL : Tendsto (fun u : ℝ => z (projIcc a b hab.le u)) (𝓝[<] b) (𝓝 L)) :
    skorokhodModulus z (δ / 2) ≤
      ENNReal.ofReal (6 * ε + dist (z (projIcc a b hab.le (b - δ))) L) := by
  set zr : ℝ → E := fun u => z (projIcc a b hab.le u) with hzr
  set D := dist (zr (b - δ)) L with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hproj : ∀ u ∈ Icc a b, ((projIcc a b hab.le u : Icc a b) : ℝ) = u := fun u hu =>
    congrArg Subtype.val (projIcc_of_mem hab.le hu)
  -- the order of the times
  have hmono : ∀ i j, i ≤ j → j ≤ k → τ i ≤ τ j := by
    intro i j hij hjk
    induction j with
    | zero => rw [Nat.le_zero.1 hij]
    | succ j ih =>
      rcases Nat.of_le_succ hij with h | h
      · exact (ih h (by omega)).trans ((hτσ j (by omega)).trans (hστ (j + 1) hjk))
      · rw [h]
  have hσa : ∀ i ≤ k, a ≤ σ i := by
    intro i hik
    rcases i with _ | i
    · rw [hσ0]
    · rw [← hτ0]; exact (hmono 0 i (Nat.zero_le _) (by omega)).trans (hτσ i (by omega))
  have hτb : ∀ i ≤ k, τ i < b := fun i hik => (hmono i k hik le_rfl).trans_lt hτk
  have hε : 0 ≤ ε := by
    have := hbwd 0 (Nat.zero_le _) (projIcc a b hab.le a)
      (by rw [hproj a (left_mem_Icc.2 hab.le), hσ0]) (by rw [hproj a (left_mem_Icc.2 hab.le), hτ0])
    rwa [hτ0, dist_self] at this
  -- the midpoints and their blocks
  set s : ℕ → ℝ := fun i => (σ i + τ i) / 2 with hs
  have hsmem : ∀ i ≤ k, σ i ≤ s i ∧ s i ≤ τ i := fun i hik => by
    have := hστ i hik
    constructor <;> simp only [hs] <;> linarith
  have hsIcc : ∀ i ≤ k, s i ∈ Icc a b := fun i hik =>
    ⟨(hσa i hik).trans (hsmem i hik).1, ((hsmem i hik).2.trans_lt (hτb i hik)).le⟩
  have hs0 : s 0 = a := by simp only [hs, hσ0, hτ0]; ring
  have hsgap : ∀ i < k, s i + δ < s (i + 1) := fun i hik => by
    have h1 := hστ i (by omega)
    have h2 := hστ (i + 1) hik
    have h3 := hgap i hik
    have h4 := hτσ i hik
    simp only [hs]
    linarith
  have hblk : ∀ i ≤ k, ∀ t : Icc a b, s i ≤ t → (t : ℝ) < τ (i + 1) →
      dist (z t) (zr (s i)) ≤ 2 * ε := by
    intro i hik t hst htτ
    have ht : dist (z t) (zr (τ i)) ≤ ε := by
      by_cases h : τ i ≤ t
      · exact hfwd i hik t h htτ
      · exact hbwd i hik t ((hsmem i hik).1.trans hst) (not_le.1 h).le
    have hsτ : dist (zr (s i)) (zr (τ i)) ≤ ε :=
      hbwd i hik _ (by rw [hproj _ (hsIcc i hik)]; exact (hsmem i hik).1)
        (by rw [hproj _ (hsIcc i hik)]; exact (hsmem i hik).2)
    calc dist (z t) (zr (s i)) ≤ dist (z t) (zr (τ i)) + dist (zr (s i)) (zr (τ i)) :=
          dist_triangle_right _ _ _
      _ ≤ 2 * ε := by linarith
  have hδ2 : 0 ≤ δ / 2 := by positivity
  by_cases hlast : δ / 2 < b - s k
  · -- keep all midpoints
    refine skorokhodModulus_le_of_nodes hab.le hδ2 (g := fun i => if i ≤ k then s i else b)
      (m := k + 1) (by simp [hs0]) (by simp) (fun i hi => ?_) fun i hi t ht1 ht2 => ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · simp only [hik.le, Nat.succ_le_of_lt hik, ite_true]
        linarith [hsgap i hik]
      · simp only [le_rfl, ite_true, Nat.not_succ_le_self, ite_false]
        linarith
    · have hik : i ≤ k := Nat.lt_succ_iff.1 hi
      simp only [hik, ite_true] at ht1 ⊢
      have ht2' : (t : ℝ) < τ (i + 1) := by
        split_ifs at ht2 with h
        · exact ht2.trans_le (hsmem (i + 1) h).2
        · have : i = k := by omega
          rw [this, hτk1]; exact ht2
      linarith [hblk i hik t ht1 ht2']
  · -- drop the last midpoint, which is within `δ/2` of `b`
    rw [not_lt] at hlast
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k'
      · rw [hs0] at hlast; linarith
      · exact ⟨k', rfl⟩
    have hsk : s (k' + 1) < b := (hsmem _ le_rfl).2.trans_lt hτk
    have hgk' := hsgap k' (Nat.lt_succ_self k')
    -- the jump from the last block to the one before is at most `4ε + D`
    have hjump : dist (zr (s (k' + 1))) (zr (s k')) ≤ 4 * ε + D := by
      have hL' : dist (zr (s (k' + 1))) L ≤ 2 * ε := by
        have hlim : Tendsto (fun u => dist (zr u) (zr (s (k' + 1)))) (𝓝[<] b)
            (𝓝 (dist L (zr (s (k' + 1))))) := hL.dist tendsto_const_nhds
        rw [dist_comm]
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hsk] with u hu
        have hua : u ∈ Icc a b := ⟨((hsIcc _ le_rfl).1.trans hu.1.le), hu.2.le⟩
        exact hblk (k' + 1) le_rfl _ (by rw [hproj u hua]; exact hu.1.le)
          (by rw [hproj u hua, hτk1]; exact hu.2)
      have hbδ : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
      have hmid : dist (zr (b - δ)) (zr (s k')) ≤ 2 * ε :=
        hblk k' (Nat.le_succ k') _ (by rw [hproj _ hbδ]; linarith)
          (by rw [hproj _ hbδ]; linarith [(hsmem (k' + 1) le_rfl).2])
      calc dist (zr (s (k' + 1))) (zr (s k'))
          ≤ dist (zr (s (k' + 1))) L + dist L (zr (b - δ)) + dist (zr (b - δ)) (zr (s k')) :=
            dist_triangle4 _ _ _ _
        _ ≤ 2 * ε + D + 2 * ε := by
            rw [dist_comm L]; exact add_le_add (add_le_add hL' le_rfl) hmid
        _ = 4 * ε + D := by ring
    refine skorokhodModulus_le_of_nodes hab.le hδ2 (g := fun i => if i ≤ k' then s i else b)
      (m := k' + 1) (by simp [hs0]) (by simp) (fun i hi => ?_) fun i hi t ht1 ht2 => ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · simp only [hik.le, Nat.succ_le_of_lt hik, ite_true]
        linarith [hsgap i (by omega)]
      · simp only [le_rfl, ite_true, Nat.not_succ_le_self, ite_false]
        linarith
    · have hik : i ≤ k' := Nat.lt_succ_iff.1 hi
      simp only [hik, ite_true] at ht1 ⊢
      rcases eq_or_lt_of_le hik with rfl | hik'
      · simp only [Nat.not_succ_le_self, ite_false] at ht2
        by_cases hts : (t : ℝ) < s (i + 1)
        · linarith [hblk i (Nat.le_succ i) t ht1 (hts.trans_le (hsmem (i + 1) le_rfl).2)]
        · have h1 := hblk (i + 1) le_rfl t (not_lt.1 hts) (by rw [hτk1]; exact ht2)
          calc dist (z t) (zr (s i)) ≤ dist (z t) (zr (s (i + 1))) +
                dist (zr (s (i + 1))) (zr (s i)) := dist_triangle _ _ _
            _ ≤ 2 * ε + (4 * ε + D) := add_le_add h1 hjump
            _ = 6 * ε + D := by ring
      · simp only [Nat.succ_le_of_lt hik', ite_true] at ht2
        linarith [hblk i (by omega) t ht1 (ht2.trans_le (hsmem (i + 1) (by omega)).2)]

end ForwardBackward

/-! ### Non-vacuity -/

section Examples

private theorem unitJump_half_apply (t : Icc (0 : ℝ) 1) :
    unitJump (1 / 2) t = if (1 / 2 : ℝ) ≤ t then 1 else 0 := by
  simp only [unitJump, indicator_apply, mem_ofPred_eq]

private theorem unitJump_half_projIcc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    unitJump (1 / 2) (projIcc 0 1 zero_le_one u) = if (1 / 2 : ℝ) ≤ u then 1 else 0 := by
  rw [unitJump_half_apply, projIcc_of_mem zero_le_one hu]

/-- **Non-vacuity of `skorokhodModulus_half_le_of_forward_backward`**: for the jump
`1{1/2 ≤ ·}` on `[0, 1]`, the forward times `τ = (0, 1/2, 1)`, the backward times
`σ = (0, 1/2)`, `ε = 0`, `δ = 1/5` and the left limit `1` at `1` satisfy the hypotheses, so
`w'(1{1/2 ≤ ·}, 1/10) = 0`. -/
example : skorokhodModulus (unitJump (1 / 2)) ((1 / 5 : ℝ) / 2) ≤
    ENNReal.ofReal (6 * 0 + dist (unitJump (1 / 2) (projIcc 0 1 zero_le_one (1 - 1 / 5))) 1) := by
  refine skorokhodModulus_half_le_of_forward_backward (a := 0) (b := 1) one_pos (by norm_num)
    (by norm_num) (k := 1) (τ := fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
    (σ := fun i => if i = 0 then 0 else 1 / 2) (by simp) (by simp) (by norm_num) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num
  · intro i hi
    interval_cases i
    norm_num
  · intro i hi
    interval_cases i
    norm_num
  · intro i hi t h1 h2
    interval_cases i
    · norm_num at h1 h2
      show dist _ (unitJump (1 / 2) (projIcc 0 1 zero_le_one 0)) ≤ 0
      rw [unitJump_half_apply, unitJump_half_projIcc (by norm_num), ite_eq_right (not_le.2 h2),
        ite_eq_right (by norm_num), dist_self]
    · norm_num at h1 h2
      show dist _ (unitJump (1 / 2) (projIcc 0 1 zero_le_one (1 / 2))) ≤ 0
      rw [unitJump_half_apply, unitJump_half_projIcc (by norm_num), ite_eq_left h1,
        ite_eq_left le_rfl, dist_self]
  · intro i hi t h1 h2
    interval_cases i
    · norm_num at h1 h2
      have : t = projIcc 0 1 zero_le_one 0 := Subtype.ext (by
        rw [projIcc_of_mem zero_le_one (by norm_num)]; exact le_antisymm h2 h1)
      rw [this]; norm_num
    · norm_num at h1 h2
      have : t = projIcc 0 1 zero_le_one (1 / 2) := Subtype.ext (by
        rw [projIcc_of_mem zero_le_one (by norm_num)]; exact le_antisymm h2 h1)
      rw [this]; norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
    rw [unitJump_half_projIcc ⟨by linarith [hu.1], hu.2.le⟩]
    split_ifs with h
    · rfl
    · exact absurd hu.1.le h

end Examples

end EmpiricalProcess
