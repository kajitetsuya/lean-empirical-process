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
* `condWeakConvOuterProb_of_tendstoOuterProb_functionals`: the reduction, for random laws: if
  `Tₘ(κₙ) → Tₘ(L)` in outer probability for countably many functionals `Tₘ` that determine
  weak convergence to `L` in the sense of the deterministic hypothesis `hdet`, then
  `κₙ → L` conditionally in outer probability.

## Related files

The deterministic criteria of Example 1.3.5 (viii), (B), (C) and a countable form of (ix) are
in `EmpiricalProcess.Weak.DeterminingClasses` and
`EmpiricalProcess.Weak.DeterminingClassesTransforms`. Theorem 1.13.1 (iii)–(vi) are in
`EmpiricalProcess.Weak.ConditionalCriteriaEuclidean`, through
`condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae` (a countable index set and an
almost sure side condition), with the measurability hypothesis discharged for Markov kernels.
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

/-- **The reduction in the proof of Theorem 1.13.1, (iii), (v), (vi) ⇒ (i)** (pp. 77–78), for
random laws `κₙ(ω)`. Let `Tₘ`, `m ∈ ℕ`, be functionals on laws with values in a pseudometric
space, such that for deterministic sequences of probability measures `νₙ`, convergence
`Tₘ(νₙ) → Tₘ(L)` for every `m` implies `d_BL(νₙ, L) → 0` (`hdet`). If `Tₘ(κₙ) → Tₘ(L)` in outer
probability for every `m` and each `ω ↦ d_BL(κₙ(ω), L)` is measurable, then `κₙ → L`
conditionally in outer probability. The book's countable families (distribution functions at
a countable dense set of continuity points, moment generating functions at a countable set)
are indexed by `ℕ`. The measurability hypothesis `hm` is the one used for the passage from
almost sure to outer almost sure convergence (p. 55); the book leaves it implicit. -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_functionals [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure D} {L : Measure D} (T : ℕ → Measure D → F)
    (hT : ∀ m, TendstoOuterProb μ (fun n ω => T m (κ n ω)) atTop fun _ => T m L)
    (hdet : ∀ ν : ℕ → Measure D, (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ m, Tendsto (fun n => T m (ν n)) atTop (𝓝 (T m L))) →
      Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0))
    [∀ n ω, IsProbabilityMeasure (κ n ω)]
    (hm : ∀ n, Measurable fun ω => dBL (κ n ω) L) :
    CondWeakConvOuterProb μ κ atTop L := by
  have hG := tendstoOuterProb_geomDist (μ := μ) (X := fun n ω m => T m (κ n ω))
    (X₀ := fun _ m => T m L) hT
  rw [condWeakConvOuterProb_iff_subseq]
  intro φ hφ
  have hGφ : TendstoOuterProb μ (fun n ω => geomDist (fun m => T m (κ (φ n) ω)) fun m => T m L)
      atTop fun _ => 0 := fun ε hε => (hG ε hε).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hψas⟩ := (tendstoOuterProb_iff_subseq.1 hGφ) id strictMono_id
  refine ⟨ψ, hψ, condWeakConvOuterAS_of_ae_tendsto ?_ fun n => hm _⟩
  filter_upwards [hψas.tendstoAS] with ω hω
  exact hdet (fun n => κ (φ (ψ n)) ω) (fun n => inferInstance)
    (tendsto_of_tendsto_geomDist (x := fun n m => T m (κ (φ (ψ n)) ω)) hω)

/-- Non-vacuity of `condWeakConvOuterProb_of_tendstoOuterProb_functionals`: the functionals
`Tₘ(ν) = d_BL(ν, L)` satisfy `hdet` trivially, and a constant random law `κₙ = L` satisfies the
remaining hypotheses. The conclusion is trivial here (`d_BL(L, L) = 0`); nontrivial instances of
the reduction (in its generalization `condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae`)
are the non-vacuity examples of `EmpiricalProcess.Weak.ConditionalCriteriaEuclidean`. -/
example [IsProbabilityMeasure μ] (L : Measure D) [IsProbabilityMeasure L] :
    CondWeakConvOuterProb μ (fun (_ : ℕ) (_ : Ω) => L) atTop L := by
  refine condWeakConvOuterProb_of_tendstoOuterProb_functionals (F := ℝ)
    (fun _ ν => dBL ν L) (fun m ε hε => ?_)
    (fun ν _ h => by simpa [show dBL L L = 0 by simp [dBL]] using h 0) (fun _ => measurable_const)
  simp [dist_self, not_lt.2 hε.le]

end EmpiricalProcess
