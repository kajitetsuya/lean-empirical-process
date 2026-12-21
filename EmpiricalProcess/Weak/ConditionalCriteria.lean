/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# Conditional weak convergence through countably many functionals

van der Vaart and Wellner (2023), Theorem 1.13.1, the reduction in the proof of
(iii), (v), (vi) ⇒ (i) (pp. 77–78).

The book reduces statements (iii), (v) and (vi) of Theorem 1.13.1 to deterministic criteria for
weak convergence: by Lemma 1.9.2 it suffices that every subsequence has a further subsequence
along which `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` almost surely; convergence in probability of countably
many functionals (conditional distribution functions at a countable dense set of continuity
points, conditional moment generating functions at a countable set of arguments) gives a
further subsequence along which all of them converge almost surely; and a deterministic
criterion (Example 1.3.5 (viii), (C), (B)) turns this into weak convergence for almost every
`ω`.

## Main declarations

* `tendstoOuterProb_geomDist`: convergence in outer probability of countably many
  coordinates gives convergence in outer probability of the weighted sum
  `Σₘ 2⁻ᵐ min(d(Tₘ(Xₙ), Tₘ(X)), 1)`.
* `condWeakConvOuterProb_of_tests` gives the reduction along an arbitrary filter.
  Use the predicate P to collect the side conditions of the deterministic
  criterion. Their failure set may have vanishing outer measure.

The Euclidean applications are in `Weak.ConditionalCriteriaEuclidean`.
The proof here uses a deterministic tolerance at the target. This avoids
a measurable subsequence argument for the random bounded Lipschitz distance.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Type*} [PseudoMetricSpace F]

/-- The weighted sum `Σₘ 2⁻ᵐ min(d(xₘ, yₘ), 1)` metrizing coordinatewise convergence of
sequences in `F`. -/
noncomputable def geomDist (x y : ℕ → F) : ℝ :=
  ∑' m, (1 / 2 : ℝ) ^ m * min (dist (x m) (y m)) 1

theorem summable_geomDist_term (x y : ℕ → F) :
    Summable fun m => (1 / 2 : ℝ) ^ m * min (dist (x m) (y m)) 1 :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_nonneg_of_le
    (fun m => mul_nonneg (pow_nonneg (by norm_num) m) (le_min dist_nonneg zero_le_one))
    fun m => mul_le_of_le_one_right (pow_nonneg (by norm_num) m) (min_le_right _ _)

theorem geomDist_nonneg (x y : ℕ → F) : 0 ≤ geomDist x y :=
  tsum_nonneg fun m => mul_nonneg (pow_nonneg (by norm_num) m) (le_min dist_nonneg zero_le_one)

/-- Each coordinate is controlled by `geomDist`. -/
theorem pow_mul_min_dist_le_geomDist (x y : ℕ → F) (m : ℕ) :
    (1 / 2 : ℝ) ^ m * min (dist (x m) (y m)) 1 ≤ geomDist x y :=
  (summable_geomDist_term x y).le_tsum m fun k _ =>
    mul_nonneg (pow_nonneg (by norm_num) k) (le_min dist_nonneg zero_le_one)

/-- `geomDist (xₙ) y → 0` gives coordinatewise convergence. -/
theorem tendsto_of_tendsto_geomDist {ι : Type*} {l : Filter ι} {x : ι → ℕ → F} {y : ℕ → F}
    (h : Tendsto (fun i => geomDist (x i) y) l (𝓝 0)) (m : ℕ) :
    Tendsto (fun i => x i m) l (𝓝 (y m)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hm : Tendsto (fun i => min (dist (x i m) (y m)) 1) l (𝓝 0) := by
    have h2 : Tendsto (fun i => 2 ^ m * geomDist (x i) y) l (𝓝 0) := by
      simpa using h.const_mul ((2 : ℝ) ^ m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun i => le_min dist_nonneg zero_le_one) fun i => ?_
    have := pow_mul_min_dist_le_geomDist (x i) y m
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    calc min (dist (x i m) (y m)) 1 = 2 ^ m * ((1 / 2 : ℝ) ^ m * min (dist (x i m) (y m)) 1) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 ^ m * geomDist (x i) y := mul_le_mul_of_nonneg_left this h2m.le
  have hev : ∀ᶠ i in l, min (dist (x i m) (y m)) 1 < 1 := hm.eventually (gt_mem_nhds one_pos)
  refine hm.congr' ?_
  filter_upwards [hev] with i hi
  rcases min_lt_iff.1 hi with h' | h'
  · exact min_eq_left h'.le
  · exact absurd h' (lt_irrefl 1)

/-- Convergence in outer probability of every coordinate gives convergence in outer probability
of `geomDist`. -/
theorem tendstoOuterProb_geomDist {ι : Type*} {l : Filter ι} {X : ι → Ω → ℕ → F}
    {X₀ : Ω → ℕ → F}
    (h : ∀ m, TendstoOuterProb μ (fun i ω => X i ω m) l fun ω => X₀ ω m) :
    TendstoOuterProb μ (fun i ω => geomDist (X i ω) (X₀ ω)) l fun _ => 0 := by
  intro ε hε
  -- a finite number of coordinates up to a tail below `ε / 2`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (1 / 2 : ℝ) ^ M < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos (half_pos hε))
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨M, by linarith⟩
  have hMpos : (0 : ℝ) < M + 1 := by positivity
  set c : ℝ := ε / (2 * (M + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hsub : ∀ i, {ω | ε < dist (geomDist (X i ω) (X₀ ω)) 0} ⊆
      ⋃ m ∈ Finset.range M, {ω | c < dist (X i ω m) (X₀ ω m)} := by
    intro i ω hω
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_lt] at hnot
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (geomDist_nonneg _ _)] at hω
    have hs := summable_geomDist_term (X i ω) (X₀ ω)
    have hsplit := hs.sum_add_tsum_nat_add M
    have hhead : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (dist (X i ω m) (X₀ ω m)) 1 ≤
        M * c := by
      calc ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (dist (X i ω m) (X₀ ω m)) 1
          ≤ ∑ _m ∈ Finset.range M, c := Finset.sum_le_sum fun m hm =>
            (mul_le_of_le_one_left (le_min dist_nonneg zero_le_one)
              (pow_le_one₀ (by norm_num) (by norm_num))).trans
              ((min_le_left _ _).trans (hnot m (Finset.mem_range.1 hm)))
        _ = M * c := by simp
    have htail : ∑' m, (1 / 2 : ℝ) ^ (m + M) * min (dist (X i ω (m + M)) (X₀ ω (m + M))) 1 ≤
        2 * (1 / 2 : ℝ) ^ M := by
      calc ∑' m, (1 / 2 : ℝ) ^ (m + M) * min (dist (X i ω (m + M)) (X₀ ω (m + M))) 1
          ≤ ∑' m, (1 / 2 : ℝ) ^ (m + M) :=
            ((summable_nat_add_iff M).2 hs).tsum_le_tsum
              (fun m => mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (min_le_right _ _))
              ((summable_nat_add_iff M).2
                (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
        _ = 2 * (1 / 2 : ℝ) ^ M := by
            simp_rw [pow_add]
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    have hMc : (M : ℝ) * c ≤ ε / 2 := by
      rw [hc, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have : geomDist (X i ω) (X₀ ω) < ε := by
      unfold geomDist
      rw [← hsplit]
      linarith
    linarith
  have hlim : Tendsto (fun i => ∑ m ∈ Finset.range M, μ {ω | c < dist (X i ω m) (X₀ ω m)}) l
      (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun m _ => h m c hc0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  exact (measure_mono (hsub i)).trans (measure_biUnion_finset_le _ _)

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]

/-- A determining sequence of tests controls the distance at the target on admissible laws. -/
private theorem test_tolerance (P : Measure D → Prop) (T : ℕ → Measure D → F) (L : Measure D)
    (hdet : ∀ ν : ℕ → Measure D, (∀ n, P (ν n)) →
      (∀ j, Tendsto (fun n => T j (ν n)) atTop (𝓝 (T j L))) →
      Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν, P ν →
      geomDist (fun j => T j ν) (fun j => T j L) ≤ δ → dBL ν L ≤ ε := by
  by_contra! h
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have hpos : ∀ᶠ n in atTop, 0 < u n := hu.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  choose ν hP hsmall hlarge using fun n : ℕ => h (u (n + N)) (hN _ (Nat.le_add_left _ _))
  have hlim : Tendsto (fun n => geomDist (fun j => T j (ν n)) (fun j => T j L))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_nhdsWithin_iff.1 hu).1.comp (tendsto_add_atTop_nat N))
      (fun _ => geomDist_nonneg _ _) hsmall
  have hd := hdet ν hP (tendsto_of_tendsto_geomDist
    (x := fun n j => T j (ν n)) (y := fun j => T j L) hlim)
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hlarge n).le) hn

/-- A filter version of van der Vaart and Wellner (2023), Theorem 1.13.1, pp. 76–78.
The side condition may fail on events of vanishing outer measure.
Use P to record every restriction needed in the deterministic criterion, including mass one. -/
theorem condWeakConvOuterProb_of_tests {Ω ι J : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [Countable J] [Nonempty J] {κ : ι → Ω → Measure D} {L : Measure D}
    (P : Measure D → Prop) (T : J → Measure D → F)
    (hT : ∀ j, TendstoOuterProb μ (fun i ω => T j (κ i ω)) l fun _ => T j L)
    (hP : Tendsto (fun i => μ {ω | ¬ P (κ i ω)}) l (𝓝 0))
    (hdet : ∀ ν : ℕ → Measure D, (∀ n, P (ν n)) →
      (∀ j, Tendsto (fun n => T j (ν n)) atTop (𝓝 (T j L))) →
      Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ κ l L := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  have hG := tendstoOuterProb_geomDist (μ := μ) (X := fun i ω j => T (e j) (κ i ω))
    (X₀ := fun _ j => T (e j) L) fun j => hT (e j)
  rw [condWeakConvOuterProb_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := test_tolerance P (fun j => T (e j)) L (by
    intro ν hν ht
    apply hdet ν hν
    intro j
    obtain ⟨k, rfl⟩ := he j
    exact ht k) hε
  have hsum := hP.add (hG δ hδ)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun i => ?_
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_cases hgood : P (κ i ω)
  · right
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (geomDist_nonneg _ _)]
    exact lt_of_not_ge fun hle => (not_lt_of_ge (h _ hgood hle)) hω
  · exact Or.inl hgood

end EmpiricalProcess
