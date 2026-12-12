/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsHoeffding
import EmpiricalProcess.Maximal.SamplingWithoutReplacementChainingBernstein

/-!
# The Bernstein-type master inequality for `‖𝔾ₙ‖_F`

van der Vaart and Wellner (2023), §2.14.6.1, proof of **Theorems 2.14.36 and 2.14.37** (printed
p. 354): Lemma 2.14.41 combined with the chaining bound (2.14.43), in which the first term is
bounded by the Hoeffding–Bernstein inequality on the event `C` that every population variance
`ℙ_N(f − ℙ_N f)²`, `f ∈ F`, is at most `v₀` (the book's `P(f − Pf)² + s`), display (2.14.46),
and the complement of `C` is added:
`(1 − σ²/((1 − a)²τ²n')) Pⁿ(∃ f ∈ F, |ℙₙ f − P f| > τ)` is at most
`2 N₀ exp(−nu²b²/(2v + 2ub/3)) + ∑_q 2 N_{q+1} N_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²)))
  + P^N(Cᶜ)`, with `u = τ a n'/N` and `v = (√v₀ + ε₀)²`.

## Main results

* `sqrt_popVar_le_add`: `σ_N(h) ≤ σ_N(g) + (ℙ_N(g − h)²)^{1/2}` (Minkowski).
* `one_sub_mul_measure_le_chaining_bernstein`: the master inequality above.
* `measure_exists_popVar_gt_le`: the reduction of `P^N(Cᶜ)` (with `v₀ = σ² + s`) to the
  deviations of `ℙ_N − P` on `F` and on the squares `{f²}` (p. 355, `s 1{C_n} ≤ ‖ℙ_N − P‖_{F²}
  + 2‖ℙ_N − P‖_F`).

## Deviations from the book

* The variance used in the Hoeffding–Bernstein step is that of the coarsest net element
  `π₀ f`, bounded by `v = (√v₀ + ε₀)²` on `C`; the book uses `P(f − Pf)² + s` for it without
  comment. That step is valid as written when the net lies inside `F`; the gap arises only for
  centres outside `F`, which the covering hypothesis allows. The book's term `tb` also uses,
  implicitly, the range bound `|π₀ f − ℙ_N π₀ f| ≤ 1`; the proof secures it by clipping the
  centres to `[0, 1]` (`clipUnit`), which does not increase `ℙ_N(f − g)²`.
* The book's `P*(C_n)` is the outer probability of the complement of the event on which
  `ℙ_N(f − ℙ_N f)² ≤ P(f − Pf)² + s` (the book's notation `C_n` is used for both the event and
  its complement on pp. 354–355); here it is `P^N(Cᶜ)`, Lean's measure of an arbitrary set being
  its outer measure.
* The class is countable (pointwise separable classes reduce to this by
  `measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable`). The denominator `2v + (2/3)ub` is
  smaller than the book's `2(σ² + s) + tb`, and Massart's factor `2` is kept in the series.

## Theorems 2.14.36 and 2.14.37

The theorems themselves are proved in `EmpiricalProcess.Maximal.TailBoundsBernsteinPoly` and
`EmpiricalProcess.Maximal.TailBoundsBernsteinExp`, from a variant of the master inequality in
which the coarsest net lies inside the class (so that the variance in the Hoeffding–Bernstein
step is `v₀` itself), with the covering numbers of the class of squares
(`N(ε, F², L₂(Q)) ≤ N(ε/2, F, L₂(Q))`, p. 355) and the library's own tuning constants.

## Non-vacuity

`one_sub_mul_measure_le_chaining_bernstein_singleton` applies the master inequality to a
single measurable `[0, 1]`-valued function, with one-point nets; the added probability is then
`0`. `measure_exists_popVar_gt_le` is an inclusion of events followed by a union bound and
holds for every class satisfying its hypotheses (e.g. `F = {f}`, `σ² = 1/4`).
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Minkowski's inequality for the population standard deviation:
`σ_N(h) ≤ σ_N(g) + (N⁻¹ ∑ᵢ (gᵢ − hᵢ)²)^{1/2}`. -/
theorem sqrt_popVar_le_add {N : ℕ} (g h : Fin N → ℝ) :
    √(popVar h) ≤ √(popVar g) + √((∑ i, (g i - h i) ^ 2) / N) := by
  set x : Fin N → ℝ := fun i => g i - popMean g with hx
  set y : Fin N → ℝ := fun i => (h i - g i) - popMean (fun i => h i - g i) with hy
  have hxy : ∀ i, h i - popMean h = x i + y i := by
    intro i
    have := popMean_sub h g
    simp only [hx, hy, this]; ring
  have hV : popVar h = (∑ i, (x i + y i) ^ 2) / N := by
    rw [popVar]; simp only [hxy]
  have hVg : popVar g = (∑ i, x i ^ 2) / N := rfl
  have hVy : (∑ i, y i ^ 2) / N ≤ (∑ i, (g i - h i) ^ 2) / N := by
    have h1 : popVar (fun i => h i - g i) = (∑ i, y i ^ 2) / N := rfl
    rw [← h1]
    refine (popVar_le_sum_sq_div _).trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ (∑ i, x i ^ 2) / N := by positivity
  have hB0 : 0 ≤ (∑ i, y i ^ 2) / N := by positivity
  have hCS : ∑ i, x i * y i ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hkey : √(popVar h) ≤ √((∑ i, x i ^ 2) / N) + √((∑ i, y i ^ 2) / N) := by
    rw [hV]
    rw [Real.sqrt_le_left (by positivity)]
    have e1 : (√((∑ i, x i ^ 2) / N) + √((∑ i, y i ^ 2) / N)) ^ 2 =
        (∑ i, x i ^ 2) / N + (∑ i, y i ^ 2) / N +
          2 * (√((∑ i, x i ^ 2) / N) * √((∑ i, y i ^ 2) / N)) := by
      rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
    rw [e1]
    have e2 : (∑ i, (x i + y i) ^ 2) / N =
        (∑ i, x i ^ 2) / N + (∑ i, y i ^ 2) / N + 2 * ((∑ i, x i * y i) / N) := by
      rw [← add_div, mul_div_assoc', ← add_div]
      congr 1
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]
    have e3 : √((∑ i, x i ^ 2) / N) * √((∑ i, y i ^ 2) / N) =
        √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) / N := by
      rcases hN0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      rw [Real.sqrt_div' _ h0.le, Real.sqrt_div' _ h0.le, div_mul_div_comm,
        Real.mul_self_sqrt h0.le]
    rw [e3]
    have : (∑ i, x i * y i) / N ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) / N :=
      div_le_div_of_nonneg_right hCS hN0
    linarith
  rw [hVg]
  exact hkey.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hVy))

/-- If `σ_N²(g) ≤ v₀` and `ℙ_N(g − h)² ≤ ε²` (`ε ≥ 0`), then `σ_N²(h) ≤ (√v₀ + ε)²`. -/
theorem popVar_le_of_sum_sq_sub_le {N : ℕ} (hN : 0 < N) {g h : Fin N → ℝ} {v₀ ε : ℝ}
    (hε : 0 ≤ ε) (hg : popVar g ≤ v₀) (hgh : ∑ i, (g i - h i) ^ 2 ≤ N * ε ^ 2) :
    popVar h ≤ (√v₀ + ε) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := sqrt_popVar_le_add g h
  have h2 : √((∑ i, (g i - h i) ^ 2) / N) ≤ ε := by
    rw [Real.sqrt_le_left hε, div_le_iff₀ hN']; linarith
  have h3 : √(popVar g) ≤ √v₀ := Real.sqrt_le_sqrt hg
  have h4 : √(popVar h) ≤ √v₀ + ε := by linarith
  rw [← Real.sq_sqrt (popVar_nonneg h)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2

open Classical in
/-- The Bernstein-type master inequality of the proof of **Theorems 2.14.36 and 2.14.37**
(p. 354): Lemma 2.14.41 combined with the chaining bound (2.14.43), with the Hoeffding–Bernstein
inequality (2.14.46) for the coarsest level on the event
`C = {z : ∀ f ∈ F, ℙ_N(f − ℙ_N f)² ≤ v₀}`. For a countable class `F` of measurable
`[0, 1]`-valued functions with `Var_P f ≤ σ²`, `n ≥ 1`, `m ≥ 2` (`N = mn`, `n' = (m − 1)n`),
`τ > 0`, `0 ≤ a < 1`, weights `b ≥ 0`, `η_q ≥ 0` with `b + ∑_{q<Q} η_q ≤ 1`, levels `ε_q → 0`
with `ε₀ ≥ 0`, `v₀ > 0`, and at every population `z ∈ 𝒳^N` and level `q` a net of at most `N_q`
vectors with `ℙ_N(f − g)² ≤ ε_q²`: with `u = τ a n'/N` and `v = (√v₀ + ε₀)²`,
`(1 − σ²/((1 − a)²τ²n')) Pⁿ(∃ f ∈ F, |ℙₙ f − P f| > τ)` is at most
`2 N₀ exp(−nu²b²/(2v + 2ub/3)) + ∑_q 2 N_{q+1} N_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²)))
  + P^N(Cᶜ)`. -/
theorem one_sub_mul_measure_le_chaining_bernstein (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {σ2 : ℝ} (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    {n m : ℕ} (hn : 0 < n) (hm : 1 < m)
    {τ a b : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (η : ℕ → ℝ)
    (hη : ∀ q, 0 ≤ η q) (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : 0 ≤ ε 0) {v₀ : ℝ} (hv₀ : 0 < v₀) (Nc : ℕ → ℝ)
    (hnet : ∀ (z : Fin (m * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc q ∧ ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2) :
    (1 - ENNReal.ofReal (σ2 / ((1 - a) ^ 2 * τ ^ 2 * ((m - 1) * n : ℕ)))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (2 * Nc 0 *
          exp (-(n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * b) ^ 2) /
            (2 * (√v₀ + ε 0) ^ 2 + 2 * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * b) * 1 / 3)))
        + ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
          exp (-(n * (τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) * η q) ^ 2) /
            (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))
        + (Measure.pi fun _ : Fin (m * n) => P)
            {z | ∃ f ∈ F, v₀ < popVar (fun i => f (z i))} := by
  have hm0 : 0 < m := by omega
  have hN : 0 < m * n := Nat.mul_pos hm0 hn
  have hn' : 0 < (m - 1) * n := Nat.mul_pos (by omega) hn
  have hsum : n + (m - 1) * n = m * n := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hD := one_sub_mul_measure_le_lintegral_card P hsum hF hFm
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hvar hn hn' hτ ha1
  refine hD.trans ?_
  set u := τ * a * ((m - 1) * n : ℕ) / (m * n : ℕ) with hu
  have hu0 : 0 ≤ u := by positivity
  set v := (√v₀ + ε 0) ^ 2 with hvdef
  have hv0 : 0 < v := by
    have : 0 < √v₀ + ε 0 := by have := Real.sqrt_pos.2 hv₀; linarith
    positivity
  set R := ENNReal.ofReal (2 * Nc 0 * exp (-(n * (u * b) ^ 2) / (2 * v + 2 * (u * b) * 1 / 3)))
    + ∑' q, ENNReal.ofReal (2 * (Nc (q + 1) * Nc q) *
      exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) with hR
  set C : Set (Fin (m * n) → 𝒳) := {z | ∃ f ∈ F, v₀ < popVar (fun i => f (z i))} with hC
  have hfac0 : ((m * n).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfact : ((m * n).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set Φ : (Fin (m * n) → 𝒳) → ℝ≥0∞ := fun z =>
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
        u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
          popMean (fun i => f (z i))|).card : ℝ≥0∞) / ((m * n).factorial : ℝ≥0∞) with hΦ
  -- on the good event
  have hgood : ∀ z, z ∉ C → Φ z ≤ R := by
    intro z hz
    simp only [hC, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hz
    simp only [hΦ]
    rw [ENNReal.div_le_iff hfac0 hfact, mul_comm R]
    choose T hTc hTf using hnet z
    set G : Set (Fin (m * n) → ℝ) := (fun f : 𝒳 → ℝ => fun i => f (z i)) '' F with hG
    set pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ := fun q g =>
      if h : ∃ g' ∈ T q, ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 then
        clipUnit h.choose else g with hpr
    have hGmem : ∀ q, ∀ g ∈ G, ∃ g' ∈ T q,
        ∑ i, (g i - g' i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      rintro q _ ⟨f, hf, rfl⟩
      exact hTf q f hf
    have hG01 : ∀ g ∈ G, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      rintro _ ⟨f, hf, rfl⟩ i
      exact hF01 f hf (z i)
    have hGv : ∀ g ∈ G, popVar g ≤ v₀ := by
      rintro _ ⟨f, hf, rfl⟩
      exact hz f hf
    set T' : ℕ → Finset (Fin (m * n) → ℝ) := fun q =>
      ((T q).image clipUnit).filter fun h => q ≠ 0 ∨ popVar h ≤ v with hT'
    have hprd : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
      intro q g hg
      have h := hGmem q g hg
      simp only [hpr, h, ↓reduceDIte]
      exact (sum_sq_sub_clipUnit_le g _ (hG01 g hg)).trans h.choose_spec.2
    have hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T' q := by
      intro q g hg
      have h := hGmem q g hg
      simp only [hT', Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [hpr, h, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ h.choose_spec.1
      · by_cases hq : q = 0
        · right
          subst hq
          exact popVar_le_of_sum_sq_sub_le hN hε0 (hGv g hg) (hprd 0 g hg)
        · exact Or.inl hq
    have hT'0 : ∀ g ∈ T' 0, ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
      intro g hg i
      simp only [hT', Finset.mem_filter, Finset.mem_image] at hg
      obtain ⟨⟨g', -, rfl⟩, -⟩ := hg
      exact clipUnit_mem g' i
    have hT'0v : ∀ g ∈ T' 0, popVar g ≤ v := by
      intro g hg
      simp only [hT', Finset.mem_filter] at hg
      exact hg.2.resolve_left (by simp)
    have hcard : ∀ q, ((T' q).card : ℝ) ≤ Nc q := fun q =>
      (by
        have h1 : (T' q).card ≤ ((T q).image clipUnit).card := Finset.card_filter_le _ _
        have h2 : ((T q).image clipUnit).card ≤ (T q).card := Finset.card_image_le
        exact_mod_cast h1.trans h2 : ((T' q).card : ℝ) ≤ (T q).card).trans (hTc q)
    have hch := card_exists_lt_abs_le_chaining_bernstein hm0 hn (firstEmb hsum) G T' pr hprT
      ε hε hprd hT'0 hv0 hT'0v hb η hη hbη hu0
    have hset : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g (firstEmb hsum) σ - popMean g|) =
        univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
          u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
            popMean (fun i => f (z i))| := by
      ext σ; simp [hG]
    rw [hset] at hch
    refine hch.trans (mul_le_mul_right ?_ _)
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.tsum_le_tsum fun q =>
      ENNReal.ofReal_le_ofReal ?_)
    · have := hcard 0
      have he := (exp_pos (-(n * (u * b) ^ 2) / (2 * v + 2 * (u * b) * 1 / 3))).le
      nlinarith
    · have he := (exp_pos (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))).le
      have h1 := hcard (q + 1)
      have h2 := hcard q
      have h3 : ((T' (q + 1)).card : ℝ) * (T' q).card ≤ Nc (q + 1) * Nc q :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
      nlinarith [mul_le_mul_of_nonneg_right h3 he]
  -- everywhere
  have hle1 : ∀ z, Φ z ≤ 1 := by
    intro z
    simp only [hΦ]
    rw [ENNReal.div_le_iff hfac0 hfact, one_mul]
    have : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) => ∃ f ∈ F,
        u < |permSampleMean (fun i => f (z i)) (firstEmb hsum) σ -
          popMean (fun i => f (z i))|).card ≤ (m * n).factorial := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast this
  set μN := Measure.pi fun _ : Fin (m * n) => P
  set M := toMeasurable μN C with hM
  have hpt : ∀ z, Φ z ≤ R + M.indicator 1 z := by
    intro z
    by_cases hz : z ∈ C
    · have hzM : z ∈ M := subset_toMeasurable μN C hz
      rw [Set.indicator_of_mem hzM, Pi.one_apply]
      exact (hle1 z).trans le_add_self
    · exact (hgood z hz).trans le_self_add
  calc ∫⁻ z, Φ z ∂μN ≤ ∫⁻ z, (R + M.indicator 1 z) ∂μN := lintegral_mono hpt
    _ = R + μN C := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable μN C), measure_toMeasurable]

/-- `σ_N² = ℙ_N c² − (ℙ_N c)²`. -/
theorem popVar_eq_sub {N : ℕ} (c : Fin N → ℝ) :
    popVar c = (∑ i, c i ^ 2) / N - popMean c ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [popVar, popMean]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ i, c i = N * popMean c := by rw [popMean]; field_simp
  have e : ∀ i, (c i - popMean c) ^ 2 = c i ^ 2 - 2 * popMean c * c i + popMean c ^ 2 :=
    fun i => by ring
  rw [popVar]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The event `Cᶜ` of the proof of Theorems 2.14.36–2.14.37 (p. 355) is controlled by the
deviations of `ℙ_N` from `P` on `F` and on the squares `{f² : f ∈ F}`: for `[0, 1]`-valued
measurable `f` with `Var_P f ≤ σ²` and any real `s`, if `ℙ_N(f − ℙ_N f)² > σ² + s` for some
`f ∈ F`, then `|ℙ_N f² − P f²| > s/2` or `|ℙ_N f − P f| > s/4` for some `f ∈ F`. (The book's
`s 1{C_n} ≤ ‖ℙ_N − P‖_{F²} + 2‖ℙ_N − P‖_F`.) -/
theorem measure_exists_popVar_gt_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {σ2 : ℝ} (hvar : ∀ f ∈ F, variance f P ≤ σ2) {N : ℕ} {s : ℝ} :
    (Measure.pi fun _ : Fin N => P) {z | ∃ f ∈ F, σ2 + s < popVar (fun i => f (z i))} ≤
      (Measure.pi fun _ : Fin N => P)
          {z | ∃ f ∈ (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' F,
            s / 2 < |(∑ i, f (z i)) / N - ∫ x, f x ∂P|} +
        (Measure.pi fun _ : Fin N => P)
          {z | ∃ f ∈ F, s / 4 < |(∑ i, f (z i)) / N - ∫ x, f x ∂P|} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  obtain ⟨f, hf, hlt⟩ := hz
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt,
    Set.mem_image, forall_exists_index, and_imp] at hcon
  obtain ⟨h2, h1⟩ := hcon
  have hsq := h2 _ f hf rfl
  have hlin := h1 f hf
  have hV := variance_eq_sub (memLp_two_of_unit (P := P) (hFm f hf) (hF01 f hf))
  have hV' : variance f P = ∫ x, f x ^ 2 ∂P - (∫ x, f x ∂P) ^ 2 := by
    rw [hV]; rfl
  set m := (∑ i, f (z i)) / N with hm
  set μ := ∫ x, f x ∂P with hμ
  have hpm : popMean (fun i => f (z i)) = m := rfl
  have hpv := popVar_eq_sub (fun i => f (z i))
  rw [hpm] at hpv
  have hm01 : 0 ≤ m ∧ m ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [hm]
    have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
    have h := popMean_mem_Icc_inf'_sup' (fun i => f (z i)) hne
    rw [hpm] at h
    exact ⟨((Finset.le_inf'_iff _ _).2 fun j _ => (hF01 f hf (z j)).1).trans h.1,
      h.2.trans ((Finset.sup'_le_iff _ _).2 fun j _ => (hF01 f hf (z j)).2)⟩
  have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
    constructor
    · exact integral_nonneg fun x => (hF01 f hf x).1
    · have hfi : Integrable f P :=
        (memLp_two_of_unit (P := P) (hFm f hf) (hF01 f hf)).integrable one_le_two
      calc μ ≤ ∫ _x, (1 : ℝ) ∂P :=
            integral_mono hfi (integrable_const 1) fun x => (hF01 f hf x).2
        _ = 1 := by simp
  have hdiff : μ ^ 2 - m ^ 2 ≤ 2 * |m - μ| := by
    have : μ ^ 2 - m ^ 2 = (μ - m) * (μ + m) := by ring
    rw [this]
    have h3 : (μ - m) * (μ + m) ≤ |μ - m| * (μ + m) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    rw [abs_sub_comm] at h3
    nlinarith [abs_nonneg (m - μ)]
  have hsq' := (abs_le.1 hsq).2
  have hlin' := hlin
  have := hvar f hf
  rw [hV'] at this
  linarith

/-- The population variance of `[0, 1]`-valued numbers is at most `1/4`. -/
theorem popVar_le_quarter_of_mem_unit {N : ℕ} (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    popVar c ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [popVar]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set μ := popMean c with hμ
  have hsum : ∑ i, c i = N * μ := by rw [hμ, popMean]; field_simp
  have h1 : ∑ i, (c i - μ) ^ 2 ≤ ∑ i, (c i - 2 * μ * c i + μ ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [hc i]
  have h2 : ∑ i, (c i - 2 * μ * c i + μ ^ 2) = N * μ * (1 - μ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [popVar, div_le_iff₀ hN']
  nlinarith [sq_nonneg (μ - 1 / 2)]

open Classical in
/-- Non-vacuity of `one_sub_mul_measure_le_chaining_bernstein`: it applies to a single measurable
`[0, 1]`-valued function `f` (one-point nets, `N_q = 1`), with `σ² = v₀ = 1/4`, `m = 2`,
`a = b = 1/2`, `η_q = (1/2)^{q+2}` and `ε_q = (1/4)^{q+2}`; the added probability `P^N(Cᶜ)` is
then `0` (a population of `[0, 1]`-valued numbers has variance at most `1/4`), and the series is
finite (its terms are those bounded in `card_exists_lt_abs_le_chaining_bernstein_singleton`). -/
theorem one_sub_mul_measure_le_chaining_bernstein_singleton (P : Measure 𝒳)
    [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    (1 - ENNReal.ofReal ((1 / 4) / ((1 - 1 / 2) ^ 2 * τ ^ 2 * ((2 - 1) * n : ℕ)))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ g ∈ ({f} : Set (𝒳 → ℝ)), τ < |(∑ k, g (x k)) / n - ∫ z, g z ∂P|} ≤
      ENNReal.ofReal (2 * 1 *
          exp (-(n * (τ * (1 / 2) * ((2 - 1) * n : ℕ) / (2 * n : ℕ) * (1 / 2)) ^ 2) /
            (2 * (√(1 / 4) + (1 / 4) ^ (0 + 2)) ^ 2 +
              2 * (τ * (1 / 2) * ((2 - 1) * n : ℕ) / (2 * n : ℕ) * (1 / 2)) * 1 / 3)))
        + ∑' q : ℕ, ENNReal.ofReal (2 * (1 * 1) *
          exp (-(n * (τ * (1 / 2) * ((2 - 1) * n : ℕ) / (2 * n : ℕ) * (1 / 2) ^ (q + 2)) ^ 2) /
            ((2 : ℕ) * (2 * (((1 / 4) ^ (q + 1 + 2)) ^ 2 + ((1 / 4) ^ (q + 2)) ^ 2))))) := by
  have hzero : (Measure.pi fun _ : Fin (2 * n) => P)
      {z | ∃ g ∈ ({f} : Set (𝒳 → ℝ)), 1 / 4 < popVar (fun i => g (z i))} = 0 := by
    have hempty : {z : Fin (2 * n) → 𝒳 | ∃ g ∈ ({f} : Set (𝒳 → ℝ)),
        1 / 4 < popVar (fun i => g (z i))} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
        Set.mem_empty_iff_false, iff_false, not_lt]
      exact popVar_le_quarter_of_mem_unit _ fun i => h01 (z i)
    rw [hempty, measure_empty]
  have hbη : ∀ Q, (1 / 2 : ℝ) + ∑ q ∈ range Q, (1 / 2 : ℝ) ^ (q + 2) ≤ 1 := by
    intro Q
    have hgeo : ∑ q ∈ range Q, (1 / 2 : ℝ) ^ (q + 2) =
        (1 / 4) * ∑ q ∈ range Q, (1 / 2 : ℝ) ^ q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hle : ∑ q ∈ range Q, (1 / 2 : ℝ) ^ q ≤ 2 := by
      have := sum_geometric_two_le Q
      simpa [one_div] using this
    rw [hgeo]; linarith
  have hε : Tendsto (fun q : ℕ => (1 / 4 : ℝ) ^ (q + 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def] using this
  have h := one_sub_mul_measure_le_chaining_bernstein P (F := {f}) (Set.countable_singleton f)
    (fun g hg => by rw [Set.mem_singleton_iff] at hg; subst hg; exact hf)
    (fun g hg => by rw [Set.mem_singleton_iff] at hg; subst hg; exact h01)
    (σ2 := 1 / 4) (fun g hg => by
      rw [Set.mem_singleton_iff] at hg; subst hg; exact variance_le_quarter hf h01)
    hn (by norm_num : 1 < 2) hτ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun q => (1 / 2 : ℝ) ^ (q + 2)) (fun q => by positivity)
    hbη (fun q => (1 / 4 : ℝ) ^ (q + 2)) hε (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun _ => 1) (fun z q => ⟨{fun i => f (z i)}, by simp, fun g hg => by
      rw [Set.mem_singleton_iff] at hg; subst hg
      exact ⟨_, Finset.mem_singleton_self _, by simp only [sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]; positivity⟩⟩)
  rw [hzero, add_zero] at h
  exact h

end EmpiricalProcess.SamplingWithoutReplacement
