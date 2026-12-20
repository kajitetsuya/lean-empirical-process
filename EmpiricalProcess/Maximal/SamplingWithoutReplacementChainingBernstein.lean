/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingWithoutReplacementChaining
import EmpiricalProcess.Maximal.SamplingWithoutReplacementBernstein

/-!
# Chaining for sampling without replacement with a Bernstein bound at the coarsest level

van der Vaart and Wellner (2023), §2.14.6.1, proof of Theorems 2.14.36 and 2.14.37 (printed
p. 354), display (2.14.46): for a fixed population `z₁, …, z_N` (`N = mn`), on the event that the
population variances of the coarsest approximations are bounded by `v` (the book's
`σ² + s`), the first term of the chaining bound (2.14.43) may be bounded by the
Hoeffding–Bernstein inequality instead of Hoeffding's:
`#{σ : ∃ g ∈ G, |Ūₙ(g) − c̄_N(g)| > u}` is at most
`N! (2 #T₀ exp(−nu²b²/(2v + 2ub/3)) + ∑_q 2 #T_{q+1} #T_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²))))`.

## Main results

* `card_exists_lt_abs_le_chaining_of_level0`: (2.14.43) with Massart's inequality for the links
  and an arbitrary bound for the coarsest level.
* `card_exists_lt_abs_le_chaining_bernstein`: (2.14.43) with the bounds of (2.14.46).

## Deviations from the book

* The variance hypothesis is placed on the coarsest net elements themselves (`σ_N²(h) ≤ v` for
  `h ∈ T₀`), which is what the Hoeffding–Bernstein step uses; the book bounds the variance of
  `π_{q₀} f` by `P(f − Pf)² + s` on its event `C_n` without comment. That step is valid as
  written when the net lies inside `F` (then `π_{q₀} f ∈ F` is covered by `C_n`); the gap arises
  only for centres outside `F`. The book's term `tb` also uses, implicitly, the range bound
  `|π_{q₀} f − ℙ_N π_{q₀} f| ≤ 1`, which here comes from the hypothesis that the level-`0` net is
  `[0, 1]`-valued (in the application, centres are clipped to `[0, 1]` by `clipUnit`). The
  denominator `2v + (2/3)ub` is smaller than the book's `2(σ² + s) + tb`. As in
  `card_exists_lt_abs_le_chaining`, Massart's factor `2` is kept and the number of links is
  bounded by `#T_{q+1} #T_q`.

## Non-vacuity

`card_exists_lt_abs_le_chaining_bernstein_singleton` applies the bound to a one-point class with
one-point nets and geometric weights; the right side is
`N! (2 exp(−nu²/(8v + 4u/3)) + 2r/(1 − r))` with `r = e^{−nu²/m}`, below `N!` for large `u`.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open Real Finset Filter Topology
open scoped ENNReal

variable {n m : ℕ}

open Classical in
/-- **(2.14.43)** (pp. 352–353) with Massart's inequality for the links and an arbitrary bound
`B₀` at the coarsest level: under the hypotheses of `card_exists_lt_abs_le_chaining`, if
`#{σ : |Ūₙ(h) − c̄_N(h)| > ub} ≤ N! B₀` for every `h ∈ T₀`, the number of permutations with
`|Ūₙ(g) − c̄_N(g)| > u` for some `g ∈ G` is at most
`N! (#T₀ B₀ + ∑_q 2 #T_{q+1} #T_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²))))`. -/
theorem card_exists_lt_abs_le_chaining_of_level0 (hm : 0 < m) (hn : 0 < n)
    (ι : Fin n ↪ Fin (m * n))
    (G : Set (Fin (m * n) → ℝ)) (T : ℕ → Finset (Fin (m * n) → ℝ))
    (pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ) (hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T q)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hpr : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2)
    {b : ℝ} (η : ℕ → ℝ) (hη : ∀ q, 0 ≤ η q)
    (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) {u : ℝ} (hu : 0 ≤ u) {B₀ : ℝ}
    (h0 : ∀ h ∈ T 0, ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        u * b < |permSampleMean h ι σ - popMean h|).card : ℝ) ≤ (m * n).factorial * B₀) :
    (((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g ι σ - popMean g|).card : ℕ) : ℝ≥0∞) ≤
      (m * n).factorial * (ENNReal.ofReal ((T 0).card * B₀) +
        ∑' q, ENNReal.ofReal (2 * ((T (q + 1)).card * (T q).card) *
          exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))) := by
  set D : Equiv.Perm (Fin (m * n)) → (Fin (m * n) → ℝ) → ℝ :=
    fun σ h => permSampleMean h ι σ - popMean h with hD
  set E0 : (Fin (m * n) → ℝ) → Finset (Equiv.Perm (Fin (m * n))) :=
    fun h => univ.filter fun σ => u * b < |D σ h| with hE0
  set L : ℕ → Finset ((Fin (m * n) → ℝ) × (Fin (m * n) → ℝ)) := fun q =>
    (T (q + 1) ×ˢ T q).filter fun p =>
      ∑ i, (p.1 i - p.2 i) ^ 2 ≤ ((m * n : ℕ) : ℝ) * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)) with hL
  set E : ℕ → ((Fin (m * n) → ℝ) × (Fin (m * n) → ℝ)) → Finset (Equiv.Perm (Fin (m * n))) :=
    fun q p => univ.filter fun σ => u * η q < |D σ (fun i => p.1 i - p.2 i)| with hE
  set ind : Finset (Equiv.Perm (Fin (m * n))) → Equiv.Perm (Fin (m * n)) → ℝ≥0∞ :=
    fun A σ => if σ ∈ A then 1 else 0 with hind
  have hcardA : ∀ A : Finset (Equiv.Perm (Fin (m * n))),
      ((A.card : ℕ) : ℝ≥0∞) = ∑ σ, ind A σ := by
    intro A
    simp only [hind, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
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
  have hsum : ((((univ.filter fun σ => ∃ g ∈ G, u < |D σ g|)).card : ℕ) : ℝ≥0∞) ≤
      ∑ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) +
        ∑' q, ∑ p ∈ L q, (((E q p).card : ℕ) : ℝ≥0∞) := by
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
  -- level `0`: the given bound
  have hlev0 : ∑ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) ≤
      ((m * n).factorial : ℝ≥0∞) * ENNReal.ofReal ((T 0).card * B₀) := by
    rcases (T 0).eq_empty_or_nonempty with hT | ⟨h₁, hh₁⟩
    · simp [hT]
    have hB : 0 ≤ (m * n).factorial * B₀ :=
      (Nat.cast_nonneg _).trans (h0 h₁ hh₁)
    have hterm : ∀ h ∈ T 0, (((E0 h).card : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal ((m * n).factorial * B₀) := by
      intro h hh
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [hE0, hD] using h0 h hh
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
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

open Classical in
/-- **(2.14.43) with the bounds (2.14.46)** (p. 354): for a population of size `N = mn`
(`m, n ≥ 1`), a set `G` of vectors (the class at the population), nets `T q` with maps `pr q`,
`ℙ_N(g − pr q g)² ≤ ε_q²`, `ε_q → 0`, `[0, 1]`-valued nets at level `0` whose population
variances are at most `v > 0`, weights `b ≥ 0`, `η_q ≥ 0` with `b + ∑_{q<Q} η_q ≤ 1`, and
`u ≥ 0`, the number of permutations `σ` with `|Ūₙ(g) − c̄_N(g)| > u` for some `g ∈ G` is at most
`N! (2 #T₀ exp(−nu²b²/(2v + 2ub/3)) + ∑_q 2 #T_{q+1} #T_q exp(−nu²η_q²/(2m(ε_{q+1}² + ε_q²))))`.
-/
theorem card_exists_lt_abs_le_chaining_bernstein (hm : 0 < m) (hn : 0 < n)
    (ι : Fin n ↪ Fin (m * n))
    (G : Set (Fin (m * n) → ℝ)) (T : ℕ → Finset (Fin (m * n) → ℝ))
    (pr : ℕ → (Fin (m * n) → ℝ) → Fin (m * n) → ℝ) (hprT : ∀ q, ∀ g ∈ G, pr q g ∈ T q)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hpr : ∀ q, ∀ g ∈ G, ∑ i, (g i - pr q g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2)
    (hT0 : ∀ g ∈ T 0, ∀ i, 0 ≤ g i ∧ g i ≤ 1) {v : ℝ} (hv0 : 0 < v)
    (hT0v : ∀ g ∈ T 0, popVar g ≤ v)
    {b : ℝ} (hb : 0 ≤ b) (η : ℕ → ℝ) (hη : ∀ q, 0 ≤ η q)
    (hbη : ∀ Q, b + ∑ q ∈ range Q, η q ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    (((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g ∈ G, u < |permSampleMean g ι σ - popMean g|).card : ℕ) : ℝ≥0∞) ≤
      (m * n).factorial * (ENNReal.ofReal (2 * (T 0).card *
          exp (-(n * (u * b) ^ 2) / (2 * v + 2 * (u * b) * 1 / 3))) +
        ∑' q, ENNReal.ofReal (2 * ((T (q + 1)).card * (T q).card) *
          exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))) := by
  have h := card_exists_lt_abs_le_chaining_of_level0 hm hn ι G T pr hprT ε hε hpr η hη hbη hu
    (B₀ := 2 * exp (-(n * (u * b) ^ 2) / (2 * v + 2 * (u * b) * 1 / 3))) (fun h hh => by
      have hD : ∀ i, |h i - popMean h| ≤ 1 := by
        have hN : 0 < m * n := Nat.mul_pos hm hn
        have hmean := popMean_mem_Icc_inf'_sup' h ⟨⟨0, hN⟩, mem_univ _⟩
        intro i
        have h1 := mem_Icc_inf'_sup' h ⟨⟨0, hN⟩, mem_univ _⟩ i
        have hlo : 0 ≤ (univ : Finset (Fin (m * n))).inf' ⟨⟨0, hN⟩, mem_univ _⟩ h :=
          (Finset.le_inf'_iff _ _).2 fun j _ => (hT0 h hh j).1
        have hhi : (univ : Finset (Fin (m * n))).sup' ⟨⟨0, hN⟩, mem_univ _⟩ h ≤ 1 :=
          (Finset.sup'_le_iff _ _).2 fun j _ => (hT0 h hh j).2
        rw [abs_le]
        constructor <;> linarith [hmean.1, hmean.2, h1.1, h1.2]
      have := card_abs_permSampleMean_sub_popMean_gt_le_bernstein h ι hn hD hv0 (hT0v h hh)
        (mul_nonneg hu hb)
      linarith)
  convert h using 4
  ring

/-- The link exponents of the non-vacuity example dominate a linear function of the level:
`(q + 1) a ≤ n (u (1/2)^{q+2})² / (m · 2(((1/4)^{q+3})² + ((1/4)^{q+2})²))` for `a = nu²/m`. -/
theorem link_exponent_ge_example {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (u : ℝ) (q : ℕ) :
    (q + 1) * (n * u ^ 2 / m) ≤
      n * (u * (1 / 2) ^ (q + 2)) ^ 2 /
        (m * (2 * (((1 / 4) ^ (q + 1 + 2)) ^ 2 + ((1 / 4) ^ (q + 2)) ^ 2))) := by
  have h4 : ((q : ℝ) + 1) ≤ 4 ^ q := by
    have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) q
    norm_num at this
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hx : (0 : ℝ) < (1 / 4) ^ q := by positivity
  have e1 : (u * (1 / 2) ^ (q + 2)) ^ 2 = u ^ 2 * ((1 / 4) ^ q / 16) := by
    have h14 : (1 / 4 : ℝ) ^ q = ((1 / 2) ^ q) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h14, pow_add]; ring
  have e2 : ((1 / 4 : ℝ) ^ (q + 1 + 2)) ^ 2 + ((1 / 4) ^ (q + 2)) ^ 2 =
      ((1 / 4) ^ q) ^ 2 * (17 / 4096) := by
    rw [pow_add, pow_add, pow_add]; ring
  rw [e1, e2, le_div_iff₀ (by positivity)]
  have hq4 : (4 : ℝ) ^ q * (1 / 4) ^ q = 1 := by rw [← mul_pow]; norm_num
  have key : ((q : ℝ) + 1) * (1 / 4) ^ q ≤ 1 := by nlinarith
  have : ((q : ℝ) + 1) * (n * u ^ 2 / m) * (m * (2 * (((1 / 4) ^ q) ^ 2 * (17 / 4096)))) =
      (((q : ℝ) + 1) * (1 / 4) ^ q) * ((1 / 4) ^ q * (n * u ^ 2) * (34 / 4096)) := by
    field_simp
    ring
  rw [this]
  have hpos : 0 ≤ (1 / 4 : ℝ) ^ q * (n * u ^ 2) * (34 / 4096) := by positivity
  calc (((q : ℝ) + 1) * (1 / 4) ^ q) * ((1 / 4) ^ q * (n * u ^ 2) * (34 / 4096))
      ≤ 1 * ((1 / 4) ^ q * (n * u ^ 2) * (34 / 4096)) :=
        mul_le_mul_of_nonneg_right key hpos
    _ ≤ n * (u ^ 2 * ((1 / 4) ^ q / 16)) := by
        have : 0 ≤ (1 / 4 : ℝ) ^ q * (n * u ^ 2) := by positivity
        nlinarith

open Classical in
/-- Non-vacuity of `card_exists_lt_abs_le_chaining_bernstein`: for a one-point class `{g}` with
`g` in `[0, 1]` and population variance at most `v > 0`, one-point nets, `b = 1/2`,
`η_q = (1/2)^{q+2}` and `ε_q = (1/4)^{q+2}`, the bound gives, for `u > 0`,
`#{σ : |Ūₙ(g) − c̄_N(g)| > u} ≤ N! (2 exp(−nu²/(8v + 4u/3)) + 2r/(1 − r))`, `r = e^{−nu²/m}`,
which is below `N!` for large `u`. -/
theorem card_exists_lt_abs_le_chaining_bernstein_singleton (hm : 0 < m) (hn : 0 < n)
    (ι : Fin n ↪ Fin (m * n)) (g : Fin (m * n) → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) {v : ℝ}
    (hv0 : 0 < v) (hv : popVar g ≤ v) {u : ℝ} (hu : 0 < u) :
    (((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        ∃ g' ∈ ({g} : Set (Fin (m * n) → ℝ)),
          u < |permSampleMean g' ι σ - popMean g'|).card : ℕ) : ℝ≥0∞) ≤
      (m * n).factorial * ENNReal.ofReal (2 * exp (-(n * u ^ 2) / (8 * v + 4 * u / 3)) +
        2 * exp (-(n * u ^ 2 / m)) / (1 - exp (-(n * u ^ 2 / m)))) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set η : ℕ → ℝ := fun q => (1 / 2) ^ (q + 2) with hηdef
  set ε : ℕ → ℝ := fun q => (1 / 4) ^ (q + 2) with hεdef
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
    simpa [hεdef, Function.comp_def] using this
  have hbη : ∀ Q, 1 / 2 + ∑ q ∈ range Q, η q ≤ 1 := by
    intro Q
    have hgeo : ∑ q ∈ range Q, η q = (1 / 4) * ∑ q ∈ range Q, (1 / 2 : ℝ) ^ q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp only [hηdef]; ring
    have hle : ∑ q ∈ range Q, (1 / 2 : ℝ) ^ q ≤ 2 := by
      have := sum_geometric_two_le Q
      simpa [one_div] using this
    rw [hgeo]; linarith
  have h := card_exists_lt_abs_le_chaining_bernstein hm hn ι {g} (fun _ => {g}) (fun _ _ => g)
    (fun _ _ _ => Finset.mem_singleton_self g) ε hε
    (fun q g' hg' => by
      rw [Set.mem_singleton_iff] at hg'
      subst hg'
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity)
    (fun g' hg' i => by rw [Finset.mem_singleton] at hg'; subst hg'; exact hg i) hv0
    (fun g' hg' => by rw [Finset.mem_singleton] at hg'; subst hg'; exact hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) η (fun q => by positivity) hbη hu.le
  refine h.trans ?_
  gcongr
  set r := exp (-(n * u ^ 2 / m)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hterm : ∀ q, ENNReal.ofReal (2 * ((({g} : Finset (Fin (m * n) → ℝ)).card : ℝ) *
      (({g} : Finset (Fin (m * n) → ℝ)).card : ℝ)) *
        exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2))))) ≤
      ENNReal.ofReal (2 * r * r ^ q) := by
    intro q
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hpow : r * r ^ q = exp (-((q + 1) * (n * u ^ 2 / m))) := by
      rw [← pow_succ', hr, ← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [mul_assoc, hpow]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_le_neg_iff]
    exact link_exponent_ge_example hn' hm' u q
  have hsum : HasSum (fun q : ℕ => 2 * r * r ^ q) (2 * r / (1 - r)) := by
    have := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (2 * r)
    simpa [div_eq_mul_inv] using this
  have he : 2 * (({g} : Finset (Fin (m * n) → ℝ)).card : ℝ) *
      exp (-(n * (u * (1 / 2)) ^ 2) / (2 * v + 2 * (u * (1 / 2)) * 1 / 3)) =
      2 * exp (-(n * u ^ 2) / (8 * v + 4 * u / 3)) := by
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    congr 2
    have : 8 * v + 4 * u / 3 ≠ 0 := by positivity
    have : 2 * v + 2 * (u * (1 / 2)) * 1 / 3 ≠ 0 := by positivity
    field_simp
    ring
  rw [he, ENNReal.ofReal_add (by positivity) (div_nonneg (by positivity) (by linarith))]
  refine add_le_add le_rfl ?_
  calc ∑' q, ENNReal.ofReal (2 * ((({g} : Finset (Fin (m * n) → ℝ)).card : ℝ) *
          (({g} : Finset (Fin (m * n) → ℝ)).card : ℝ)) *
            exp (-(n * (u * η q) ^ 2) / (m * (2 * (ε (q + 1) ^ 2 + ε q ^ 2)))))
      ≤ ∑' q, ENNReal.ofReal (2 * r * r ^ q) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 * r / (1 - r)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsum.summable,
          hsum.tsum_eq]

end EmpiricalProcess.SamplingWithoutReplacement
