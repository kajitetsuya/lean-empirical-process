/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingWithoutReplacementHoeffding

/-!
# Chaining for the mean of a sample without replacement

van der Vaart and Wellner (2023), §2.14.6.1, proof of Theorems 2.14.28, 2.14.29, 2.14.36 and
2.14.37 (printed pp. 352–353), displays (2.14.43) and (2.14.44): for a fixed population
`z₁, …, z_N` (`N = mn`) and a class of functions with values in `[0, 1]`, the number of
permutations for which the mean of the sample without replacement deviates from the population
mean by more than `u` for some function of the class is bounded by chaining over
`L₂(ℙ_N)`-nets, Hoeffding's inequality at the coarsest level and Massart's inequality for the
links.

## Setting

The class enters only through its values at the population, a set `G` of vectors
`g : Fin N → ℝ`. The levels `q = 0, 1, 2, …` carry finite nets `T q` and maps `pr q` into them
with `∑ᵢ (gᵢ − (pr q g)ᵢ)² ≤ N ε_q²` (that is, `ℙ_N(g − π_q g)² ≤ ε_q²` for `π_q = pr q`),
`ε_q → 0`; the nets at level `0` are `[0, 1]`-valued. The weights are `b` (level `0`) and
`η_q` (the link from level `q` to `q + 1`) with `b + ∑_{q < Q} η_q ≤ 1` for all `Q`.

## Main results

* `abs_permSampleMean_sub_popMean_le`: `|Ūₙ − c̄_N| ≤ 2 (∑ᵢ cᵢ²)^{1/2}` (the series converges).
* `popVar_le_sum_sq_div`: `σ_N² ≤ ℙ_N c²`.
* `card_exists_lt_abs_le_chaining`: (2.14.43) with the bounds of (2.14.44): the count is at most
  `N! (2 #T₀ e^{−2nu²b²} + ∑_q 2 #T_{q+1} #T_q e^{−nu²η_q²/(2m(ε_{q+1}² + ε_q²))})`.

## Non-vacuity

The chaining bound is finite only for nets whose link weights `η_q` decay more slowly than the
radii `ε_q`; it is applied with such a choice, with a finite and nontrivial right side, in the
proof of Theorem 2.14.28 (`measure_lt_iSup_abs_empProc_le_polyCovering`, whose non-vacuity
example is in that file).

## Deviations from the book

* Massart's inequality has the factor `2` (`2 e^{−…}`), which the book's (2.14.44) drops for the
  terms of the series; the number of links is bounded by `#T_{q+1} #T_q` (book: `N_q²`); the link
  variance is bounded by `2ε_{q+1}² + 2ε_q²` (book: `4ε²_{q−1}`, the same bound for decreasing
  `ε_q`). The book's limiting argument for the series is replaced by an exact finite telescoping
  with a remainder below the margin of the event.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open Real Finset Filter Topology
open scoped ENNReal

variable {N n m : ℕ}

theorem permSampleMean_sub (g g' : Fin N → ℝ) (ι : Fin n ↪ Fin N) (σ : Equiv.Perm (Fin N)) :
    permSampleMean (fun i => g i - g' i) ι σ = permSampleMean g ι σ - permSampleMean g' ι σ := by
  simp only [permSampleMean, Finset.sum_sub_distrib, sub_div]

theorem popMean_sub (g g' : Fin N → ℝ) :
    popMean (fun i => g i - g' i) = popMean g - popMean g' := by
  simp only [popMean, Finset.sum_sub_distrib, sub_div]

/-- The deviation `Ūₙ − c̄_N` is linear in the population. -/
theorem dev_sub (g g' : Fin N → ℝ) (ι : Fin n ↪ Fin N) (σ : Equiv.Perm (Fin N)) :
    permSampleMean (fun i => g i - g' i) ι σ - popMean (fun i => g i - g' i) =
      (permSampleMean g ι σ - popMean g) - (permSampleMean g' ι σ - popMean g') := by
  rw [permSampleMean_sub, popMean_sub]; ring

theorem abs_le_sqrt_sum_sq (c : Fin N → ℝ) (i : Fin N) : |c i| ≤ √(∑ j, c j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => c j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i))

theorem abs_sum_div_le {ι' : Type*} [Fintype ι'] (x : ι' → ℝ) {M : ℝ}
    (hx : ∀ k, |x k| ≤ M) (hM : 0 ≤ M) :
    |(∑ k, x k) / Fintype.card ι'| ≤ M := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι') with h | h
  · simp [h, hM]
  have hc : (0 : ℝ) < Fintype.card ι' := by exact_mod_cast h
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ k, x k| ≤ ∑ k, |x k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι', M := Finset.sum_le_sum fun k _ => hx k
    _ = M * Fintype.card ι' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- `|Ūₙ − c̄_N| ≤ 2 (∑ᵢ cᵢ²)^{1/2}`. -/
theorem abs_permSampleMean_sub_popMean_le (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    (σ : Equiv.Perm (Fin N)) :
    |permSampleMean c ι σ - popMean c| ≤ 2 * √(∑ j, c j ^ 2) := by
  have h0 : 0 ≤ √(∑ j, c j ^ 2) := Real.sqrt_nonneg _
  have h1 : |permSampleMean c ι σ| ≤ √(∑ j, c j ^ 2) := by
    have := abs_sum_div_le (fun k : Fin n => c (σ (ι k))) (fun k => abs_le_sqrt_sum_sq c _) h0
    simpa [permSampleMean] using this
  have h2 : |popMean c| ≤ √(∑ j, c j ^ 2) := by
    have := abs_sum_div_le c (fun k => abs_le_sqrt_sum_sq c k) h0
    simpa [popMean] using this
  calc |permSampleMean c ι σ - popMean c| ≤ |permSampleMean c ι σ| + |popMean c| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-- `σ_N² ≤ ℙ_N c² = N⁻¹ ∑ᵢ cᵢ²`. -/
theorem popVar_le_sum_sq_div (c : Fin N → ℝ) : popVar c ≤ (∑ i, c i ^ 2) / N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [popVar]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [popVar, div_le_div_iff_of_pos_right hN']
  have hsum : ∑ i, c i = N * popMean c := by rw [popMean]; field_simp
  have : ∑ i, (c i - popMean c) ^ 2 = ∑ i, c i ^ 2 - N * popMean c ^ 2 := by
    have e : ∀ i, (c i - popMean c) ^ 2 = c i ^ 2 - 2 * popMean c * c i + popMean c ^ 2 :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [this]
  nlinarith [sq_nonneg (popMean c)]

/-- `∑ᵢ (aᵢ − bᵢ)² ≤ 2 ∑ᵢ (g − aᵢ)² + 2 ∑ᵢ (g − bᵢ)²` (the link bound). -/
theorem sum_sq_sub_le (g a b : Fin N → ℝ) :
    ∑ i, (a i - b i) ^ 2 ≤ 2 * ∑ i, (g i - a i) ^ 2 + 2 * ∑ i, (g i - b i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (g i - a i + (g i - b i))]

/-! ### The chaining inequality -/

/-- The covering step of (2.14.43): if `u < |Ūₙ(g) − c̄_N(g)|` for some `g ∈ G`, then either the
coarsest approximation deviates by more than `ub`, or some link deviates by more than `uη_q`. -/
theorem exists_level_of_lt_abs (G : Set (Fin N → ℝ)) (pr : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hpr : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ N * ε q ^ 2)
    (b : ℝ) (η : ℕ → ℝ) (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (ι : Fin n ↪ Fin N) (σ : Equiv.Perm (Fin N)) {g : Fin N → ℝ} (hg : g ∈ G)
    (hlt : u < |permSampleMean g ι σ - popMean g|) :
    u * b < |permSampleMean (pr 0 g) ι σ - popMean (pr 0 g)| ∨
      ∃ q, u * η q < |permSampleMean (fun i => pr (q + 1) g i - pr q g i) ι σ -
        popMean (fun i => pr (q + 1) g i - pr q g i)| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hq⟩ := hcon
  set D : (Fin N → ℝ) → ℝ := fun h => permSampleMean h ι σ - popMean h with hD
  set δ := |D g| - u with hδ
  have hδ0 : 0 < δ := by simp only [hδ, hD]; linarith
  -- a level with a small remainder
  have hev : ∀ᶠ Q in atTop, |ε Q| < δ / (2 * (√N + 1)) := by
    have : (0 : ℝ) < δ / (2 * (√N + 1)) := by positivity
    have h := hε.abs
    rw [abs_zero] at h
    exact h.eventually (gt_mem_nhds this)
  obtain ⟨Q, hQ⟩ := hev.exists
  have hrem : |D (fun i => g i - pr Q g i)| < δ := by
    have h1 := abs_permSampleMean_sub_popMean_le (fun i => g i - pr Q g i) ι σ
    have h2 : √(∑ i, (g i - pr Q g i) ^ 2) ≤ √N * |ε Q| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg N)]
      exact Real.sqrt_le_sqrt (hpr Q g hg)
    have h3 : √N * |ε Q| ≤ (√N + 1) * |ε Q| := by
      nlinarith [abs_nonneg (ε Q)]
    have h4 : (√N + 1) * |ε Q| < δ / 2 := by
      have hp : (0 : ℝ) < √N + 1 := by positivity
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [lt_div_iff₀ (by positivity)] at hQ
      linarith
    simp only [hD]
    linarith
  -- telescoping
  have htel : D g = D (pr 0 g) + ∑ q ∈ range Q, D (fun i => pr (q + 1) g i - pr q g i) +
      D (fun i => g i - pr Q g i) := by
    have e1 : ∀ q, D (fun i => pr (q + 1) g i - pr q g i) = D (pr (q + 1) g) - D (pr q g) :=
      fun q => dev_sub _ _ ι σ
    have e2 : D (fun i => g i - pr Q g i) = D g - D (pr Q g) := dev_sub _ _ ι σ
    simp only [e1, e2]
    rw [Finset.sum_range_sub (fun q => D (pr q g))]
    ring
  have hsum : |∑ q ∈ range Q, D (fun i => pr (q + 1) g i - pr q g i)| ≤
      ∑ q ∈ range Q, u * η q :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hq q)
  have hlast : |D g| < u * b + ∑ q ∈ range Q, u * η q + δ := by
    rw [htel]
    calc |D (pr 0 g) + ∑ q ∈ range Q, D (fun i => pr (q + 1) g i - pr q g i) +
          D (fun i => g i - pr Q g i)|
        ≤ |D (pr 0 g)| + |∑ q ∈ range Q, D (fun i => pr (q + 1) g i - pr q g i)| +
          |D (fun i => g i - pr Q g i)| := abs_add_three _ _ _
      _ < _ := by have := h0; linarith
  have hb := hbη Q
  rw [← Finset.mul_sum] at hlast
  have : u * b + u * ∑ q ∈ range Q, η q ≤ u := by
    rw [← mul_add]; exact mul_le_of_le_one_right hu hb
  simp only [hδ] at hlast
  linarith

open Classical in
/-- **(2.14.43) with the bounds (2.14.44)** (pp. 352–353): for a population of size `N = mn`
(`m, n ≥ 1`), a set `G` of vectors (the class at the population), nets `T q` with maps `pr q`,
`ℙ_N(g − pr q g)² ≤ ε_q²`, `ε_q → 0`, `[0, 1]`-valued nets at level `0`, weights `b ≥ 0`,
`η_q ≥ 0` with `b + ∑_{q<Q} η_q ≤ 1`, and `u ≥ 0`, the number of permutations `σ` with
`|Ūₙ(g) − c̄_N(g)| > u` for some `g ∈ G` is at most
`N! (2 #T₀ e^{−2nu²b²} + ∑_q 2 #T_{q+1} #T_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²))))`. -/
theorem card_exists_lt_abs_le_chaining (hm : 0 < m) (hn : 0 < n) (ι : Fin n ↪ Fin (m * n))
    (G : Set (Fin (m * n) → ℝ)) (T : ℕ → Finset (Fin (m * n) → ℝ))
    (pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ) (hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T q)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hpr : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2)
    (hT0 : ∀ g ∈ T 0, ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (η : ℕ → ℝ) (hη : ∀ q, 0 ≤ η q)
    (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    (((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g ι σ - popMean g|).card : ℕ) : ℝ≥0∞) ≤
      (m * n).factorial * (ENNReal.ofReal (2 * (T 0).card * exp (-(2 * n * (u * b) ^ 2))) +
        ∑' q, ENNReal.ofReal (2 * ((T (q + 1)).card * (T q).card) *
          exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))) := by
  set D : Equiv.Perm (Fin (m * n)) → (Fin (m * n) → ℝ) → ℝ :=
    fun σ h => permSampleMean h ι σ - popMean h with hD
  -- the events
  set E0 : (Fin (m * n) → ℝ) → Finset (Equiv.Perm (Fin (m * n))) :=
    fun h => univ.filter fun σ => u * b < |D σ h| with hE0
  set L : ℕ → Finset ((Fin (m * n) → ℝ) × (Fin (m * n) → ℝ)) := fun q =>
    (T (q + 1) ×ˢ T q).filter fun p =>
      ∑ i, (p.1 i - p.2 i) ^ 2 ≤ ((m * n : ℕ) : ℝ) * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)) with hL
  set E : ℕ → ((Fin (m * n) → ℝ) × (Fin (m * n) → ℝ)) → Finset (Equiv.Perm (Fin (m * n))) :=
    fun q p => univ.filter fun σ => u * η q < |D σ (fun i => p.1 i - p.2 i)| with hE
  set ind : Finset (Equiv.Perm (Fin (m * n))) → Equiv.Perm (Fin (m * n)) → ℝ≥0∞ :=
    fun A σ => if σ ∈ A then 1 else 0 with hind
  have hcardA : ∀ A : Finset (Equiv.Perm (Fin (m * n))), ((A.card : ℕ) : ℝ≥0∞) = ∑ σ, ind A σ := by
    intro A
    simp only [hind, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  -- pointwise covering
  have hcover : ∀ σ, ind (univ.filter fun σ => ∃ g ∈ G, u < |D σ g|) σ ≤
      ∑ h ∈ T 0, ind (E0 h) σ + ∑' q, ∑ p ∈ L q, ind (E q p) σ := by
    intro σ
    by_cases hσ : σ ∈ univ.filter fun σ => ∃ g ∈ G, u < |D σ g|
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨g, hg, hlt⟩ := hσ
      have hind1 : ind (univ.filter fun σ => ∃ g ∈ G, u < |D σ g|) σ = 1 := by
        simp only [hind, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [hD] at hlt
        simp only [hD]
        exact ite_eq_left_iff.2 fun h => absurd ⟨g, hg, hlt⟩ h
      rw [hind1]
      have hpr' : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ ((m * n : ℕ) : ℝ) * ε q ^ 2 := hpr
      rcases exists_level_of_lt_abs G pr ε hε hpr' b η hbη hu ι σ hg hlt with h0 | ⟨q, hq⟩
      · refine le_trans ?_ le_self_add
        refine le_trans ?_ (Finset.single_le_sum (f := fun h => ind (E0 h) σ)
          (fun _ _ => by positivity) (hprT 0 g hg))
        simp [hind, hE0, hD, h0]
      · refine le_trans ?_ le_add_self
        refine le_trans ?_ (ENNReal.le_tsum q)
        have hmem : (pr (q + 1) g, pr q g) ∈ L q := by
          simp only [hL, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hprT _ g hg, hprT _ g hg⟩, ?_⟩
          have := sum_sq_sub_le g (pr (q + 1) g) (pr q g)
          have h1 := hpr' (q + 1) g hg
          have h2 := hpr' q g hg
          nlinarith
        refine le_trans ?_ (Finset.single_le_sum (f := fun p => ind (E q p) σ)
          (fun _ _ => by positivity) hmem)
        simp [hind, hE, hD, hq]
    · simp only [hind]; simp [hσ]
  -- summing over the permutations
  have hsum : ((((univ.filter fun σ => ∃ g ∈ G, u < |D σ g|)).card : ℕ) : ℝ≥0∞) ≤
      ∑ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) + ∑' q, ∑ p ∈ L q, (((E q p).card : ℕ) : ℝ≥0∞) := by
    rw [hcardA]
    refine (Finset.sum_le_sum fun σ _ => hcover σ).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun h _ => (hcardA _).symm
    · rw [← tsum_fintype (L := SummationFilter.unconditional _)
        (fun σ => ∑' q, ∑ p ∈ L q, ind (E q p) σ), ENNReal.tsum_comm]
      refine tsum_congr fun q => ?_
      rw [tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (hcardA _).symm
  have hfac : (0 : ℝ) ≤ ((m * n).factorial : ℝ) := by positivity
  -- level `0`: Hoeffding
  have hlev0 : ∑ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) ≤
      ((m * n).factorial : ℝ≥0∞) *
        ENNReal.ofReal (2 * (T 0).card * exp (-(2 * n * (u * b) ^ 2))) := by
    have hterm : ∀ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * (m * n).factorial * exp (-(2 * n * (u * b) ^ 2))) := by
      intro h hh
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have := card_abs_permSampleMean_sub_popMean_gt_le_of_mem_Icc h ι hm hn
        (a := 0) (b := 1) one_pos (hT0 h hh) (mul_nonneg hu hb)
      simpa [hE0, hD] using this
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- links: Massart
  have hlink : ∀ q, ∑ p ∈ L q, (((E q p).card : ℕ) : ℝ≥0∞) ≤
      ((m * n).factorial : ℝ≥0∞) * ENNReal.ofReal (2 * ((T (q + 1)).card * (T q).card) *
          exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) := by
    intro q
    have hterm : ∀ p ∈ L q, (((E q p).card : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * (m * n).factorial *
          exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) := by
      intro p hp
      simp only [hL, Finset.mem_filter] at hp
      have hv : popVar (fun i => p.1 i - p.2 i) ≤ 2 * (ε (q + 1) ^ 2 + ε q ^ 2) := by
        refine (popVar_le_sum_sq_div _).trans ?_
        have hN : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
          have : 0 < m * n := Nat.mul_pos hm hn
          exact_mod_cast this
        rw [div_le_iff₀ hN]; linarith [hp.2]
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have := card_abs_permSampleMean_sub_popMean_gt_le_of_popVar_le
        (fun i => p.1 i - p.2 i) ι hm hn hv (mul_nonneg hu (hη q))
      simpa [hE, hD] using this
    have hLcard : ((L q).card : ℝ) ≤ (T (q + 1)).card * (T q).card := by
      have : (L q).card ≤ (T (q + 1) ×ˢ T q).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at this
      exact_mod_cast this
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 0 ≤ exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))) :=
      (exp_pos _).le
    have := mul_le_mul_of_nonneg_right hLcard
      (mul_nonneg (mul_nonneg zero_le_two hfac) he)
    nlinarith
  refine hsum.trans ?_
  rw [mul_add, ← ENNReal.tsum_mul_left]
  exact add_le_add hlev0 (ENNReal.tsum_le_tsum hlink)

end EmpiricalProcess.SamplingWithoutReplacement
