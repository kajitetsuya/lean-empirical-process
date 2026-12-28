/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvThroughMaps
import EmpiricalProcess.Weak.SkorokhodHalfLineCounterexamples

/-!
# Counting processes in `D[0, ∞)` (Theorem 1.14.25, corrected)

van der Vaart and Wellner (2023), §1.14.2.3, p. 102, **Theorem 1.14.25**: weak convergence of
counting processes in `D[0, ∞)` through their marginals on a dense set of times, proved as in the
book through Theorem 1.3.14.

## Main declarations

* `SkorokhodHalfLine.tendsto_of_tendsto_apply_of_isCountingPath`: the deterministic claim of the
  proof on p. 102: if `zₙ` are nondecreasing integer-valued paths, `z` is a counting path and
  `zₙ(t) → z(t)` for every `t` of a dense set containing `0`, then `zₙ → z` in `D[0, ∞)`.
* `weakConv_skorokhodHalfLine_of_isCountingPath`: **Theorem 1.14.25**, corrected: the dense
  set of times contains `0`.
* `weakConv_skorokhodHalfLine_of_isCountingPath_of_apply_zero`: **Theorem 1.14.25**, corrected
  the other way: all paths start at `0` (as counting processes usually do), for any dense set.
* Non-vacuity: the moving jumps `1{1 + 1/(n + 1) ≤ ·}` converge weakly to `1{1 ≤ ·}` by the
  theorem, with marginal convergence at the times other than the fixed jump time `1`.

## Conventions and deviations

* Paths are real-valued elements of `D[0, ∞)`. The limit is a Borel probability measure `L`
  concentrated on the counting paths (`IsCountingPath`: nondecreasing, with values in `ℕ`, and
  jumps of size at most `1`). The maps `Xₙ` are arbitrary maps whose paths are nondecreasing
  with values in `ℕ`; the jump condition is needed only for the limit (the book asks it of all
  paths). The book's statement says only "nondecreasing sample paths that increase only by jumps
  of size 1"; the values in `ℕ` are taken from its proof (p. 102: "all functions take their
  values in the discrete set `ℕ₀`").
* The marginal hypothesis is stated for every finite set of times in the dense set `S`, as in the
  book.
* **Book error (Theorem 1.14.25, p. 102).** As printed, the theorem is false: with
  `Xₙ = 1[1/(n + 1), ∞)` and `X ≡ 1` the marginals converge on the dense set `(0, ∞)`, but `Xₙ`
  does not converge weakly to `X` (`counting_marginals_Ioi_and_not_weakConv_halfLineJump_inv`).
  The proof on p. 102 needs `zₙ = z` on `[0, u₁]`, which uses `zₙ(0) = z(0)`. The two corrected
  forms here add `0` to the dense set, or ask that all paths start at `0`. Without either
  correction the theorem fails: the counterexample's dense set `(0, ∞)` misses only `0`, and its
  paths do not start at `0`.
* The deterministic claim is proved with one piecewise-linear time change of `[0, T]` for every
  continuity time `T` of `z`, whose nodes send the jump times of `z` in `[0, T]` to those of `zₙ`,
  and Lemma 1.14.12 (ii) ⇒ (i), as in the book.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Integer-valued nondecreasing paths -/

section Paths

/-- Two natural numbers at real distance less than `1` are equal. -/
private theorem natCast_eq_of_abs_sub_lt_one {m n : ℕ} (h : |(m : ℝ) - n| < 1) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    rw [abs_lt] at h; linarith [h.1]
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_lt] at h; linarith [h.2]

/-- Natural-valued sequences converging to a natural value are eventually equal to it. -/
private theorem eventually_eq_of_tendsto_nat {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, ∃ m : ℕ, a n = m)
    (hb : ∃ m : ℕ, b = m) (h : Tendsto a atTop (𝓝 b)) : ∀ᶠ n in atTop, a n = b := by
  obtain ⟨k, rfl⟩ := hb
  filter_upwards [(Metric.tendsto_nhds.1 h) 1 one_pos] with n hn
  obtain ⟨m, hm⟩ := ha n
  rw [hm, Real.dist_eq] at hn
  rw [hm, natCast_eq_of_abs_sub_lt_one hn]

/-- **The first passage time** `inf {t : y(t) ≥ a}` of a nondecreasing right-continuous path: the
level `a` is reached exactly from that time on. -/
theorem le_apply_iff_sInf_le_of_monotone {y : ℝ≥0 → ℝ} (hym : Monotone y)
    (hyr : IsRightContinuous y)
    {a : ℝ} (hne : ∃ t, a ≤ y t) (t : ℝ≥0) : a ≤ y t ↔ sInf {s | a ≤ y s} ≤ t := by
  have hne' : {s | a ≤ y s}.Nonempty := hne
  constructor
  · exact fun h => csInf_le (OrderBot.bddBelow _) h
  · intro h
    set σ := sInf {s | a ≤ y s} with hσ
    have hmem : ∀ u, σ < u → a ≤ y u := fun u hu => by
      obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hne' hu
      exact le_trans hv (hym hvu.le)
    rcases h.lt_or_eq with hlt | heq
    · exact hmem t hlt
    · rw [← heq]
      exact ge_of_tendsto (hyr σ) (eventually_nhdsWithin_of_forall fun u hu => hmem u hu)

/-- A nondecreasing natural-valued path is constant on some interval `[s, t)` below every
`t > 0`. -/
theorem exists_lt_forall_Ico_apply_eq_of_monotone_nat {y : ℝ≥0 → ℝ} (hym : Monotone y)
    (hyn : ∀ t, ∃ m : ℕ, y t = m) {t : ℝ≥0} (ht : 0 < t) :
    ∃ s < t, ∀ u, s ≤ u → u < t → y u = y s := by
  classical
  obtain ⟨N, hN⟩ := hyn t
  set P : ℕ → Prop := fun n => ∃ u < t, y u = n with hP
  obtain ⟨m₀, hm₀⟩ := hyn 0
  have hm₀N : m₀ ≤ N := by
    have := hym (zero_le : (0 : ℝ≥0) ≤ t)
    rw [hm₀, hN] at this
    exact_mod_cast this
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec hm₀N ⟨0, ht, hm₀⟩
  obtain ⟨s, hst, hs⟩ := hspec
  refine ⟨s, hst, fun u hsu hut => ?_⟩
  obtain ⟨n, hn⟩ := hyn u
  have hnN : n ≤ N := by
    have := hym hut.le
    rw [hn, hN] at this
    exact_mod_cast this
  have hle : n ≤ Nat.findGreatest P N := Nat.le_findGreatest hnN ⟨u, hut, hn⟩
  have hge : y s ≤ y u := hym hsu
  rw [hs, hn] at hge
  rw [hn, hs]
  exact_mod_cast le_antisymm hle (by exact_mod_cast hge)

/-- **The jumps of a counting path are at most `1`**: if `z(u) ≤ b` for every `u < t`, `t > 0`,
then `z(t) ≤ b + 1`. -/
theorem IsCountingPath.apply_le_add_one {z : SkorokhodHalfLine ℝ} (hz : IsCountingPath z)
    {t : ℝ≥0} (ht : 0 < t) {b : ℝ} (hb : ∀ u < t, z u ≤ b) : z t ≤ b + 1 := by
  obtain ⟨s, hst, hs⟩ := exists_lt_forall_Ico_apply_eq_of_monotone_nat hz.1 hz.2.1 ht
  have := hz.2.2 s t hst.le fun u h1 h2 => hs u h1.le h2
  linarith [hb s hst]

/-- The value of a nondecreasing natural-valued path on the blocks between its first passage
times `r k` of the levels `c + k`, `1 ≤ k ≤ m`. -/
private theorem apply_eq_of_mem_block {y : ℝ≥0 → ℝ} (hym : Monotone y)
    (hyn : ∀ t, ∃ n : ℕ, y t = n) {c m : ℕ} {r : ℕ → ℝ≥0} {T : ℝ≥0}
    (hy0 : y 0 = c) (hyT : y T ≤ ((c + m : ℕ) : ℝ))
    (hlev : ∀ k, 1 ≤ k → k ≤ m → ∀ t, ((c + k : ℕ) : ℝ) ≤ y t ↔ r k ≤ t)
    {j : ℕ} (hj : j ≤ m) {x : ℝ≥0} (hjx : r j ≤ x) (hxj : j < m → x < r (j + 1))
    (hxT : x ≤ T) : y x = ((c + j : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := hyn x
  rw [hn]
  congr 1
  refine le_antisymm ?_ ?_
  · rcases lt_or_eq_of_le hj with hjm | rfl
    · have h1 := (hlev (j + 1) (by omega) (by omega) x).not.2 (not_le.2 (hxj hjm))
      rw [hn, not_le] at h1
      have : n < c + (j + 1) := by exact_mod_cast h1
      omega
    · have := (hym hxT).trans hyT
      rw [hn] at this
      exact_mod_cast this
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have := hym (zero_le : (0 : ℝ≥0) ≤ x)
      rw [hy0, hn] at this
      simpa using (show c ≤ n by exact_mod_cast this)
    · have := (hlev j hj1 hj x).2 hjx
      rw [hn] at this
      exact_mod_cast this

private theorem le_of_forall_lt_succ {u : ℕ → ℝ} {k : ℕ} (hu : ∀ i < k, u i < u (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hu j (by omega)).le

end Paths

/-! ### The deterministic claim -/

section Deterministic

/-- The core of the claim on p. 102: for a continuity time `T > 0` of the counting path `w`, the
restrictions of `zₙ` and `w` to `[0, T]` are eventually within Skorokhod distance `r`. -/
theorem eventually_skorokhodEDist_restrictIcc_le_of_isCountingPath
    {z : ℕ → SkorokhodHalfLine ℝ} {w : SkorokhodHalfLine ℝ}
    (hzm : ∀ n, Monotone (z n : ℝ≥0 → ℝ)) (hzn : ∀ n t, ∃ m : ℕ, z n t = m)
    (hw : IsCountingPath w) {S : Set ℝ≥0} (hS : Dense S) (h0 : 0 ∈ S)
    (h : ∀ t ∈ S, Tendsto (fun n => z n t) atTop (𝓝 (w t))) {T : ℝ} (hT : 0 < T)
    (hc : ContinuousAt w (Real.toNNReal T)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, skorokhodEDist (restrictIcc (z n) T) (restrictIcc w T) ≤
      ENNReal.ofReal r := by
  classical
  set T' : ℝ≥0 := Real.toNNReal T with hT'def
  have hT' : (T' : ℝ) = T := Real.coe_toNNReal _ hT.le
  have hT'pos : 0 < T' := Real.toNNReal_pos.2 hT
  obtain ⟨c, hc0⟩ := hw.2.1 0
  obtain ⟨M, hM⟩ := hw.2.1 T'
  have hcM : c ≤ M := by
    have := hw.1 (zero_le : (0 : ℝ≥0) ≤ T')
    rw [hc0, hM] at this
    exact_mod_cast this
  set m := M - c with hm
  have hMm : M = c + m := by omega
  have hwT : w T' = ((c + m : ℕ) : ℝ) := by rw [hM, hMm]
  -- the jump times of `w` in `[0, T]`
  have hwne : ∀ k, k ≤ m → ∃ t, ((c + k : ℕ) : ℝ) ≤ w t := fun k hk =>
    ⟨T', by rw [hwT]; exact_mod_cast (by omega : c + k ≤ c + m)⟩
  set τ : ℕ → ℝ≥0 := fun k =>
    if k = 0 then 0 else if k ≤ m then sInf {t | ((c + k : ℕ) : ℝ) ≤ w t} else T' with hτdef
  have hτ0 : τ 0 = 0 := by simp [hτdef]
  have hτm : τ (m + 1) = T' := by simp [hτdef]
  have hτiff : ∀ k, 1 ≤ k → k ≤ m → ∀ t, ((c + k : ℕ) : ℝ) ≤ w t ↔ τ k ≤ t := by
    intro k hk1 hkm t
    have : τ k = sInf {t | ((c + k : ℕ) : ℝ) ≤ w t} := by
      simp [hτdef, show k ≠ 0 by omega, hkm]
    rw [this]
    exact le_apply_iff_sInf_le_of_monotone hw.1 w.isCadlag.isRightContinuous (hwne k hkm) t
  have hτpos : ∀ k, 1 ≤ k → k ≤ m → 0 < τ k := by
    intro k hk1 hkm
    by_contra hle
    have := (hτiff k hk1 hkm 0).2 (not_lt.1 hle)
    rw [hc0] at this
    have : c + k ≤ c := by exact_mod_cast this
    omega
  have hτlt : ∀ k < m + 1, τ k < τ (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hτ0]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · rw [show τ (0 + 1) = T' by simp [hτdef, hm0]]; exact hT'pos
      · exact hτpos 1 le_rfl hm0
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hkm | hkm
    · -- `w(τ k) ≤ c + k` by the unit jumps
      have hb : ∀ u < τ k, w u ≤ ((c + k : ℕ) : ℝ) - 1 := by
        intro u hu
        have h1 := (hτiff k hk1 hkm.le u).not.2 (not_le.2 hu)
        obtain ⟨n, hn⟩ := hw.2.1 u
        rw [hn] at h1 ⊢
        rw [not_le] at h1
        have : n + 1 ≤ c + k := by exact_mod_cast h1
        have : ((n + 1 : ℕ) : ℝ) ≤ ((c + k : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      have hjump := hw.apply_le_add_one (hτpos k hk1 hkm.le) hb
      by_contra hle
      have := (hτiff (k + 1) (by omega) hkm (τ k)).2 (not_lt.1 hle)
      push_cast at this hjump
      linarith
    · -- `τ m < T` by continuity at `T`
      subst hkm
      rw [hτm]
      have hne : (𝓝[<] T').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT'pos⟩
      have hlim : Tendsto w (𝓝[<] T') (𝓝 (w T')) := hc.tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨u, hu1, hu2⟩ := ((Metric.tendsto_nhds.1 hlim 1 one_pos).and
        self_mem_nhdsWithin).exists
      obtain ⟨n, hn⟩ := hw.2.1 u
      rw [hn, hwT, Real.dist_eq] at hu1
      have hnm := natCast_eq_of_abs_sub_lt_one hu1
      have : τ m ≤ u := (hτiff m hk1 le_rfl u).1 (by rw [hn, hnm])
      exact this.trans_lt hu2
  -- the separation of the jump times
  set gap : ℝ := (Finset.range (m + 1)).inf' ⟨0, by simp⟩ fun k => (τ (k + 1) : ℝ) - τ k
    with hgapdef
  have hgap : 0 < gap := (Finset.lt_inf'_iff _).2 fun k hk =>
    sub_pos.2 (NNReal.coe_lt_coe.2 (hτlt k (Finset.mem_range.1 hk)))
  have hgapk : ∀ k ≤ m, gap ≤ (τ (k + 1) : ℝ) - τ k := fun k hk =>
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  set r' : ℝ := min r (gap / 2) with hr'def
  have hr' : 0 < r' := lt_min hr (half_pos hgap)
  -- points of `S` around the jump times
  have hpts : ∀ k, ∃ u v : ℝ≥0, 1 ≤ k → k ≤ m → u ∈ S ∧ v ∈ S ∧ (τ k : ℝ) - r' < u ∧
      u < τ k ∧ τ k < v ∧ (v : ℝ) < τ k + r' := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · have hτk := hτpos k hk.1 hk.2
      obtain ⟨u, huS, hu1, hu2⟩ := hS.exists_between
        (show Real.toNNReal ((τ k : ℝ) - r') < τ k from NNReal.coe_lt_coe.1 (by
          rw [Real.coe_toNNReal']
          exact max_lt (by linarith) (by exact_mod_cast hτk)))
      obtain ⟨v, hvS, hv1, hv2⟩ := hS.exists_between
        (show τ k < τ k + Real.toNNReal r' from lt_add_of_pos_right _ (Real.toNNReal_pos.2 hr'))
      refine ⟨u, v, fun _ _ => ⟨huS, hvS, ?_, hu2, hv1, ?_⟩⟩
      · exact (Real.le_coe_toNNReal _).trans_lt hu1
      · have : (v : ℝ) < (τ k : ℝ) + (Real.toNNReal r' : ℝ) := by exact_mod_cast hv2
        rwa [Real.coe_toNNReal _ hr'.le] at this
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose u v huv using hpts
  -- a point of `S` beyond `T` where `w` still equals `w(T)`
  obtain ⟨W, hWS, hTW, hwW⟩ : ∃ W ∈ S, T' < W ∧ w W = w T' := by
    have hev := (Metric.tendsto_nhds.1 (w.isCadlag.isRightContinuous T') 1 one_pos)
    obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨W, hWS, hW1, hW2⟩ := hS.exists_between hb
    refine ⟨W, hWS, hW1, ?_⟩
    have hd : dist (w W) (w T') < 1 := hbsub ⟨hW1, hW2⟩
    obtain ⟨n, hn⟩ := hw.2.1 W
    rw [hn, hwT, Real.dist_eq] at hd
    rw [hn, hwT, natCast_eq_of_abs_sub_lt_one hd]
  -- eventually `zₙ = w` at the finitely many chosen points
  have hpt : ∀ t ∈ S, ∀ᶠ n in atTop, z n t = w t := fun t ht =>
    eventually_eq_of_tendsto_nat (fun n => hzn n t) (hw.2.1 t) (h t ht)
  have hevk : ∀ k ∈ Finset.Icc 1 m, ∀ᶠ n in atTop, z n (u k) = w (u k) ∧ z n (v k) = w (v k) := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.1 hk
    exact (hpt _ (huv k hk1 hkm).1).and (hpt _ (huv k hk1 hkm).2.1)
  filter_upwards [hpt 0 h0, hpt W hWS, (Finset.eventually_all _).2 hevk] with n hn0 hnW hnk
  have hnk' : ∀ k, 1 ≤ k → k ≤ m → z n (u k) = w (u k) ∧ z n (v k) = w (v k) := fun k h1 h2 =>
    hnk k (Finset.mem_Icc.2 ⟨h1, h2⟩)
  -- the jump times of `zₙ`
  have hzne : ∀ k, 1 ≤ k → k ≤ m → ∃ t, ((c + k : ℕ) : ℝ) ≤ z n t := fun k h1 h2 =>
    ⟨v k, by rw [(hnk' k h1 h2).2]; exact (hτiff k h1 h2 _).2 (huv k h1 h2).2.2.2.2.1.le⟩
  set σ : ℕ → ℝ≥0 := fun k =>
    if k = 0 then 0 else if k ≤ m then sInf {t | ((c + k : ℕ) : ℝ) ≤ z n t} else T' with hσdef
  have hσ0 : σ 0 = 0 := by simp [hσdef]
  have hσm : σ (m + 1) = T' := by simp [hσdef]
  have hσiff : ∀ k, 1 ≤ k → k ≤ m → ∀ t, ((c + k : ℕ) : ℝ) ≤ z n t ↔ σ k ≤ t := by
    intro k hk1 hkm t
    have : σ k = sInf {t | ((c + k : ℕ) : ℝ) ≤ z n t} := by
      simp [hσdef, show k ≠ 0 by omega, hkm]
    rw [this]
    exact le_apply_iff_sInf_le_of_monotone (hzm n) (z n).isCadlag.isRightContinuous
      (hzne k hk1 hkm) t
  have hσuv : ∀ k, 1 ≤ k → k ≤ m → u k < σ k ∧ σ k ≤ v k := by
    intro k hk1 hkm
    obtain ⟨-, -, -, hu2, hv1, -⟩ := huv k hk1 hkm
    refine ⟨?_, (hσiff k hk1 hkm _).1 ?_⟩
    · by_contra hle
      have := (hσiff k hk1 hkm _).2 (not_lt.1 hle)
      rw [(hnk' k hk1 hkm).1] at this
      exact absurd ((hτiff k hk1 hkm _).1 this) (not_le.2 hu2)
    · rw [(hnk' k hk1 hkm).2]
      exact (hτiff k hk1 hkm _).2 hv1.le
  have hστ : ∀ k ≤ m + 1, |(σ k : ℝ) - τ k| ≤ r := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [hσ0, hτ0, hr.le]
    rcases lt_or_eq_of_le hk with hkm | rfl
    · have hkm' : k ≤ m := by omega
      obtain ⟨-, -, hu1, -, -, hv2⟩ := huv k hk1 hkm'
      obtain ⟨h1, h2⟩ := hσuv k hk1 hkm'
      have h1' : (u k : ℝ) < σ k := h1
      have h2' : (σ k : ℝ) ≤ v k := h2
      rw [abs_le]
      constructor <;> linarith [min_le_left r (gap / 2)]
    · simp [hσm, hτm, hr.le]
  have hσlt : ∀ k < m + 1, σ k < σ (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hσ0]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · rw [show σ (0 + 1) = T' by simp [hσdef, hm0]]; exact hT'pos
      · exact lt_of_le_of_lt zero_le (hσuv 1 le_rfl hm0).1
    have hkm : k ≤ m := by omega
    obtain ⟨-, -, -, -, -, hv2⟩ := huv k hk1 hkm
    have hσv : (σ k : ℝ) ≤ v k := (hσuv k hk1 hkm).2
    have hg := hgapk k hkm
    have hr'g : r' ≤ gap / 2 := min_le_right _ _
    rcases lt_or_eq_of_le hkm with hkm' | hkm'
    · obtain ⟨-, -, hu1, -, -, -⟩ := huv (k + 1) (by omega) hkm'
      have hσu : (u (k + 1) : ℝ) < σ (k + 1) := (hσuv (k + 1) (by omega) hkm').1
      have : (σ k : ℝ) < σ (k + 1) := by linarith
      exact_mod_cast this
    · subst hkm'
      rw [hσm]
      rw [hτm] at hg
      have : (σ m : ℝ) < T' := by linarith
      exact_mod_cast this
  -- the block values of `w` and `zₙ`
  have hzT : z n T' ≤ ((c + m : ℕ) : ℝ) := by
    rw [← hwT, ← hwW, ← hnW]
    exact hzm n hTW.le
  have hblock_w := fun {j : ℕ} (hj : j ≤ m) {x : ℝ≥0} (hjx : τ j ≤ x)
      (hxj : j < m → x < τ (j + 1)) (hxT : x ≤ T') =>
    apply_eq_of_mem_block hw.1 hw.2.1 hc0 hwT.le hτiff hj hjx hxj hxT
  have hblock_z := fun {j : ℕ} (hj : j ≤ m) {x : ℝ≥0} (hjx : σ j ≤ x)
      (hxj : j < m → x < σ (j + 1)) (hxT : x ≤ T') =>
    apply_eq_of_mem_block (hzm n) (hzn n) (by rw [hn0, hc0]) hzT hσiff hj hjx hxj hxT
  -- the time change
  set s : ℕ → ℝ := fun j => (τ j : ℝ) with hsdef
  set t : ℕ → ℝ := fun j => (σ j : ℝ) with htdef
  have hs : ∀ i < m + 1, s i < s (i + 1) := fun i hi => NNReal.coe_lt_coe.2 (hτlt i hi)
  have ht : ∀ i < m + 1, t i < t (i + 1) := fun i hi => NNReal.coe_lt_coe.2 (hσlt i hi)
  have hs0 : s 0 = 0 := by simp [hsdef, hτ0]
  have hsk : s (m + 1) = T := by simp [hsdef, hτm, hT']
  have ht0 : t 0 = 0 := by simp [htdef, hσ0]
  have htk : t (m + 1) = T := by simp [htdef, hσm, hT']
  set φ := piecewiseLinearTimeChange (a := 0) (b := T) s t (m + 1) hs ht hs0 hsk ht0 htk
    with hφdef
  have hφ : timeChangeEDist φ ≤ ENNReal.ofReal r :=
    timeChangeEDist_piecewiseLinearTimeChange_le hστ
  have hfit : ∀ x : Icc (0 : ℝ) T, restrictIcc (z n) T (φ x) = restrictIcc w T x := by
    intro x
    have hx0 : s 0 ≤ x := by rw [hs0]; exact x.2.1
    have hxk : (x : ℝ) ≤ s (m + 1) := by rw [hsk]; exact x.2.2
    -- the block of `x`
    obtain ⟨j, hj, hjx, hxj⟩ : ∃ j ≤ m, s j ≤ x ∧ (j < m → (x : ℝ) < s (j + 1)) := by
      rcases lt_or_eq_of_le hxk with hlt | heq
      · obtain ⟨i, hi, h1, h2⟩ := exists_block_of_mem_Ico hs ⟨hx0, hlt⟩
        exact ⟨i, by omega, h1, fun _ => h2⟩
      · refine ⟨m, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
        rw [heq]; exact (hs m (Nat.lt_succ_self m)).le
    have hmono := (strictMonoOn_piecewiseLinear (t := t) hs ht).monotoneOn
    have hsjmem : s j ∈ Icc (s 0) (s (m + 1)) :=
      ⟨le_of_forall_lt_succ hs (Nat.zero_le j) (by omega),
        le_of_forall_lt_succ hs (by omega) le_rfl⟩
    have hxmem : (x : ℝ) ∈ Icc (s 0) (s (m + 1)) := ⟨hx0, hxk⟩
    have hφx : (φ x : ℝ) = piecewiseLinear s t (m + 1) x := rfl
    have hlo : t j ≤ φ x := by
      rw [hφx, ← piecewiseLinear_node (t := t) hs (show j ≤ m + 1 by omega)]
      exact hmono hsjmem hxmem hjx
    have hhi : j < m → (φ x : ℝ) < t (j + 1) := by
      intro hjm
      rw [hφx, ← piecewiseLinear_node (t := t) hs (show j + 1 ≤ m + 1 by omega)]
      exact strictMonoOn_piecewiseLinear hs ht hxmem
        ⟨le_of_forall_lt_succ hs (Nat.zero_le _) (by omega),
          le_of_forall_lt_succ hs (by omega) le_rfl⟩
        (hxj hjm)
    rw [restrictIcc_apply, restrictIcc_apply]
    have hφT : (φ x : ℝ) ≤ T := (φ x).2.2
    rw [hblock_z hj (x := ⟨φ x, (φ x).2.1⟩) (by exact_mod_cast hlo)
        (fun hjm => by exact_mod_cast hhi hjm)
        (show ((φ x : ℝ)) ≤ (T' : ℝ) by rw [hT']; exact hφT),
      hblock_w hj (x := ⟨x, x.2.1⟩) (by exact_mod_cast hjx)
        (fun hjm => by exact_mod_cast hxj hjm)
        (show ((x : ℝ)) ≤ (T' : ℝ) by rw [hT']; exact x.2.2)]
  refine (skorokhodEDist_le _ _ φ).trans (max_le hφ (iSup_le fun x => ?_))
  rw [hfit x, edist_self]
  exact zero_le

/-- **The claim in the proof of Theorem 1.14.25** (p. 102), corrected: if `zₙ` are nondecreasing
paths with values in `ℕ`, `z` is a counting path, and `zₙ(t) → z(t)` for every `t` in a dense set
`S ⊆ [0, ∞)` that contains `0`, then `zₙ → z` in `D[0, ∞)`. The book asks that the `zₙ` be
counting paths too, and omits `0 ∈ S`, without which the claim is false
(`not_weakConv_halfLineJump_inv`, with `zₙ = 1[1/(n + 1), ∞)` and `z ≡ 1`). As in the book, at
every continuity time `T` of `z` a piecewise-linear time change sends the jump times of `z` in
`[0, T]` to those of `zₙ`, and Lemma 1.14.12 (ii) ⇒ (i) concludes. -/
theorem SkorokhodHalfLine.tendsto_of_tendsto_apply_of_isCountingPath
    {z : ℕ → SkorokhodHalfLine ℝ} {w : SkorokhodHalfLine ℝ}
    (hzm : ∀ n, Monotone (z n : ℝ≥0 → ℝ)) (hzn : ∀ n t, ∃ m : ℕ, z n t = m)
    (hw : IsCountingPath w) {S : Set ℝ≥0} (hS : Dense S) (h0 : 0 ∈ S)
    (h : ∀ t ∈ S, Tendsto (fun n => z n t) atTop (𝓝 (w t))) :
    Tendsto z atTop (𝓝 w) := by
  refine tendsto_of_tendsto_skorokhodEDist_restrictIcc fun T hT hc => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with h' | h'
    · exact ⟨1, one_pos, h' ▸ le_top⟩
    · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h', ?_⟩
      rw [ENNReal.ofReal_toReal h']
  exact (eventually_skorokhodEDist_restrictIcc_le_of_isCountingPath hzm hzn hw hS h0 h hT hc
    hr).mono fun n hn => hn.trans hrε

end Deterministic

/-! ### Theorem 1.14.25 -/

section Theorem

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}
  {L : Measure (SkorokhodHalfLine ℝ)} [IsProbabilityMeasure L]

private theorem measurable_apply_halfLine (t : ℝ≥0) :
    Measurable fun z : SkorokhodHalfLine ℝ => z t := by
  rw [BorelSpace.measurable_eq (α := SkorokhodHalfLine ℝ)]
  exact measurable_skorokhodHalfLine_apply t

/-- **Theorem 1.14.25** (p. 102), corrected: let `Xₙ` be maps into `D[0, ∞)` whose paths are
nondecreasing with values in `ℕ`, and let `L` be a Borel probability measure on `D[0, ∞)`
concentrated on the counting paths (nondecreasing, values in `ℕ`, jumps of size `1`). If
`(Xₙ(t₁), …, Xₙ(t_k)) ⇝ L ∘ (π_{t₁}, …, π_{t_k})⁻¹` for every finite set of times in a dense set
`S ⊆ [0, ∞)` with `0 ∈ S`, then `Xₙ ⇝ L` in `D[0, ∞)`.

The book omits `0 ∈ S`, and then the theorem is false
(`counting_marginals_Ioi_and_not_weakConv_halfLineJump_inv`: the dense set `(0, ∞)` misses only
`0`); it asks that the paths of the `Xₙ` be counting paths, while here only the limit needs
unit jumps. The proof is the book's: Theorem 1.3.14 (`weakConv_of_forall_finset_comp_of_mem`)
with the coordinates at the times of a countable dense subset of `S` containing `0`, the
sequence condition being `SkorokhodHalfLine.tendsto_of_tendsto_apply_of_isCountingPath`. -/
theorem weakConv_skorokhodHalfLine_of_isCountingPath
    (hXm : ∀ n ω, Monotone (X n ω : ℝ≥0 → ℝ)) (hXn : ∀ n ω t, ∃ m : ℕ, X n ω t = m)
    (hL : ∀ᵐ z ∂L, IsCountingPath z) {S : Set ℝ≥0} (hS : Dense S) (h0 : 0 ∈ S)
    (h : ∀ s : Finset ℝ≥0, ↑s ⊆ S →
      WeakConv μ (fun n ω (t : s) => X n ω t) atTop (L.map fun z (t : s) => z t)) :
    WeakConv μ X atTop L := by
  classical
  obtain ⟨S₁, hS₁S, hS₁c, hS₁d⟩ := hS.exists_countable_dense_subset
  set S₀ : Set ℝ≥0 := insert 0 S₁ with hS₀def
  have hS₀S : S₀ ⊆ S := insert_subset h0 hS₁S
  have hS₀d : Dense S₀ := hS₁d.mono (subset_insert _ _)
  have : Countable S₀ := (hS₁c.insert 0).to_subtype
  refine weakConv_of_forall_finset_comp_of_mem (κ := S₀) (E := fun _ => ℝ)
    (D := SkorokhodHalfLine ℝ) (g := fun (t : S₀) (z : SkorokhodHalfLine ℝ) => z t)
    (fun t => measurable_apply_halfLine t)
    (A := {z : SkorokhodHalfLine ℝ | Monotone (z : ℝ≥0 → ℝ) ∧ ∀ t, ∃ m : ℕ, z t = m})
    (D₀ := {z | IsCountingPath z})
    (fun x y hx hy hxy => SkorokhodHalfLine.tendsto_of_tendsto_apply_of_isCountingPath
      (fun n => (hx n).1) (fun n => (hx n).2) hy hS₀d (mem_insert _ _)
      fun t ht => hxy ⟨t, ht⟩)
    (fun n ω => ⟨hXm n ω, hXn n ω⟩) (fun _ _ hB => measure_mono_null
      (by intro z hzB hz0; exact Set.disjoint_left.1 hB hzB hz0) (ae_iff.1 hL)) fun s => ?_
  -- reindex the finite set of times
  set s' : Finset ℝ≥0 := s.map (Embedding.subtype _) with hs'def
  have hs' : ↑s' ⊆ S := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ht
    exact hS₀S j.2
  set ρ : (∀ t : s', ℝ) → ∀ j : s, ℝ := fun y j =>
    y ⟨(j : S₀), Finset.mem_map_of_mem (Embedding.subtype _) j.2⟩ with hρdef
  have hρ : Continuous ρ := continuous_pi fun j => continuous_apply _
  have hR : Measurable fun (z : SkorokhodHalfLine ℝ) (t : s') => z t :=
    measurable_pi_iff.2 fun t => measurable_apply_halfLine t
  have := (h s' hs').map hρ
  rwa [Measure.map_map hρ.measurable hR] at this

/-- **Theorem 1.14.25** (p. 102), corrected the other way: if all paths start at `0`
(`Xₙ(0) = 0` and `z(0) = 0` for `L`-almost every `z`), the marginals may be taken on any dense
set `S ⊆ [0, ∞)`: the marginal at `0` is then the constant `0`. The paths in the counterexample
to the printed theorem (`counting_marginals_Ioi_and_not_weakConv_halfLineJump_inv`) do not all
start at `0`. -/
theorem weakConv_skorokhodHalfLine_of_isCountingPath_of_apply_zero
    (hXm : ∀ n ω, Monotone (X n ω : ℝ≥0 → ℝ)) (hXn : ∀ n ω t, ∃ m : ℕ, X n ω t = m)
    (hX0 : ∀ n ω, X n ω 0 = 0) (hL : ∀ᵐ z ∂L, IsCountingPath z) (hL0 : ∀ᵐ z ∂L, z 0 = 0)
    {S : Set ℝ≥0} (hS : Dense S)
    (h : ∀ s : Finset ℝ≥0, ↑s ⊆ S →
      WeakConv μ (fun n ω (t : s) => X n ω t) atTop (L.map fun z (t : s) => z t)) :
    WeakConv μ X atTop L := by
  classical
  refine weakConv_skorokhodHalfLine_of_isCountingPath hXm hXn hL
    (hS.mono (subset_insert 0 S)) (mem_insert _ _) fun s hs => ?_
  set s' : Finset ℝ≥0 := s.erase 0 with hs'def
  have hs' : ↑s' ⊆ S := fun t ht => by
    obtain ⟨ht0, hts⟩ := Finset.mem_erase.1 ht
    exact (hs hts).resolve_left ht0
  set ρ : (∀ t : s', ℝ) → ∀ t : s, ℝ := fun y t =>
    if ht : (t : ℝ≥0) = 0 then 0 else y ⟨t, Finset.mem_erase.2 ⟨ht, t.2⟩⟩ with hρdef
  have hρ : Continuous ρ := continuous_pi fun t => by
    by_cases ht : (t : ℝ≥0) = 0
    · simp only [hρdef, ht, dite_true]; exact continuous_const
    · simp only [hρdef, ht, dite_false]; exact continuous_apply _
  have hR' : Measurable fun (z : SkorokhodHalfLine ℝ) (t : s') => z t :=
    measurable_pi_iff.2 fun t => measurable_apply_halfLine t
  have hρR : ∀ z : SkorokhodHalfLine ℝ, z 0 = 0 → ρ (fun t : s' => z t) = fun t : s => z t := by
    intro z hz
    funext t
    by_cases ht : (t : ℝ≥0) = 0
    · simp only [hρdef, ht, dite_true, hz]
    · simp only [hρdef, ht, dite_false]
  have := (h s' hs').map hρ
  rw [Measure.map_map hρ.measurable hR'] at this
  have hX : (fun n ω => ρ fun t : s' => X n ω t) = fun n ω (t : s) => X n ω t := by
    funext n ω
    exact hρR _ (hX0 n ω)
  rw [hX, Measure.map_congr (g := fun z (t : s) => z t)
    (by filter_upwards [hL0] with z hz using hρR z hz)] at this
  exact this

end Theorem

/-! ### Non-vacuity -/

section Example

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for the example. -/
private noncomputable abbrev measurableSpaceHalfLineCountingExample :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineCountingExample

private theorem borelSpaceHalfLineCountingExample : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineCountingExample

/-- The jump `1{1 + 1/(n + 1) ≤ ·}` agrees with `1{1 ≤ ·}` at every time `t ≠ 1`, eventually. -/
private theorem eventually_halfLineJump_apply_eq {t : ℝ≥0} (ht : t ≠ 1) :
    ∀ᶠ n : ℕ in atTop, halfLineJump (1 + 1 / ((n : ℝ≥0) + 1)) t = halfLineJump 1 t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine Eventually.of_forall fun n => ?_
    have h1 : ¬ (1 + 1 / ((n : ℝ≥0) + 1) ≤ t) := fun h' =>
      absurd (le_self_add.trans h') (not_le.2 hlt)
    simp only [halfLineJump_apply, h1, not_le.2 hlt, ↓reduceIte]
  · have hlim : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
      rw [← NNReal.tendsto_coe]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      refine this.congr fun n => ?_
      push_cast; rfl
    filter_upwards [hlim.eventually (ge_mem_nhds hgt)] with n hn
    simp only [halfLineJump_apply, hn, hgt.le, ↓reduceIte]

/-- The marginals of the moving jumps `1{1 + 1/(n + 1) ≤ ·}` at finitely many times `t ≠ 1`
converge to those of `1{1 ≤ ·}`. -/
private theorem weakConv_marginals_halfLineJump_one_add (s : Finset ℝ≥0)
    (hs : ↑s ⊆ ({1}ᶜ : Set ℝ≥0)) :
    WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) (t : s) => halfLineJump (1 + 1 / ((n : ℝ≥0) + 1)) t) atTop
      ((Measure.dirac (halfLineJump 1)).map fun z (t : s) => z t) := by
  have hR : Measurable fun (z : SkorokhodHalfLine ℝ) (t : s) => z t :=
    measurable_pi_iff.2 fun t => measurable_apply_halfLine t
  rw [Measure.map_dirac' hR]
  refine (weakConv_dirac_iff _).2 fun ε hε => tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ t : s,
      halfLineJump (1 + 1 / ((n : ℝ≥0) + 1)) t = halfLineJump 1 t :=
    eventually_all.2 fun t => eventually_halfLineJump_apply_eq (hs t.2)
  filter_upwards [hev] with n hn
  refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
  have heq : (fun t : s => halfLineJump (1 + 1 / ((n : ℝ≥0) + 1)) t) =
      fun t : s => halfLineJump 1 t := funext hn
  simp only [mem_ofPred_eq, heq, dist_self] at hω
  exact absurd hω (not_lt.2 hε.le)

/-- **Non-vacuity of Theorem 1.14.25** (`weakConv_skorokhodHalfLine_of_isCountingPath`): the
moving jumps `1{1 + 1/(n + 1) ≤ ·}` (on a one-point probability space) converge weakly in
`D[0, ∞)` to the jump `1{1 ≤ ·}`; the marginals converge on the dense set `{t ≠ 1}`, which
contains `0`, but not at the fixed jump time `1`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) => halfLineJump (1 + 1 / ((n : ℝ≥0) + 1))) atTop
    (Measure.dirac (halfLineJump 1)) :=
  weakConv_skorokhodHalfLine_of_isCountingPath
    (fun n _ => (halfLineJump_isCountingPath _).1) (fun n _ => (halfLineJump_isCountingPath _).2.1)
    (by rw [ae_dirac_eq]; exact halfLineJump_isCountingPath 1) (S := {1}ᶜ)
    (dense_compl_singleton 1) (by simp) weakConv_marginals_halfLineJump_one_add

/-- **Non-vacuity of the second corrected form**
(`weakConv_skorokhodHalfLine_of_isCountingPath_of_apply_zero`): the same moving jumps start at
`0`, so marginal convergence on the dense set `(0, ∞) \ {1}`, which does not contain `0`,
suffices. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) => halfLineJump (1 + 1 / ((n : ℝ≥0) + 1))) atTop
    (Measure.dirac (halfLineJump 1)) :=
  weakConv_skorokhodHalfLine_of_isCountingPath_of_apply_zero
    (fun n _ => (halfLineJump_isCountingPath _).1) (fun n _ => (halfLineJump_isCountingPath _).2.1)
    (fun n _ => by simp [halfLineJump_apply])
    (by rw [ae_dirac_eq]; exact halfLineJump_isCountingPath 1)
    (by rw [ae_dirac_eq]; simp [halfLineJump_apply]) (S := Ioi 0 \ {1})
    (by
      have hI : Dense (Ioi (0 : ℝ≥0)) := by
        rw [dense_iff_closure_eq, closure_Ioi' ⟨1, one_pos⟩]
        exact eq_univ_of_forall fun x => mem_Ici.2 zero_le
      rw [sdiff_eq]
      exact hI.inter_of_isOpen_right (dense_compl_singleton 1) isOpen_compl_singleton)
    fun s hs => weakConv_marginals_halfLineJump_one_add s fun _ ht => (hs ht).2

end Example

end EmpiricalProcess
