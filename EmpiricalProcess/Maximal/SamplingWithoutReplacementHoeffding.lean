/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingWithoutReplacement

/-!
# Hoeffding's inequality for sampling without replacement

van der Vaart and Wellner (2023), §2.14.6.1, **Lemma 2.14.42** (printed p. 351), the first
inequality (Hoeffding), for a population of size `N = mn`: if `U₁, …, Uₙ` is a random sample
without replacement from real numbers `c₁, …, c_N` in an interval `[a, b]`, then for every `t ≥ 0`
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/(b − a)²)`. With `a = minᵢ cᵢ` and `b = maxᵢ cᵢ`, `b − a` is the
book's range `Δ_N`.

## Main results

* `sum_perm_le_of_blocks`: the averaging step of the proof of Lemma 2.14.42 (p. 352) as a
  reusable statement: a bound for each permutation on the average over one position per block
  gives the same bound for the sample in any fixed positions.
* `sum_exp_permSampleMean_le_of_mem_Icc`: `E e^{s(Ūₙ − c̄_N)} ≤ exp(s²(b − a)²/(8n))`.
* `card_abs_permSampleMean_sub_popMean_gt_div_le_of_mem_Icc`: **Lemma 2.14.42** (Hoeffding),
  `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/(b − a)²)`, for `N = mn`.
* `card_abs_permSampleMean_sub_popMean_gt_le_of_popVar_le`: Massart's inequality with the
  population variance replaced by any upper bound `v`, in the count form used for chaining.
* `SerflingInequality`: the second inequality of Lemma 2.14.42 (Serfling), cited, as a `Prop`.

## Deviations from the book

* The Hoeffding inequality is proved here for `N = mn` (the case the book uses, in the proofs of
  Theorems 2.14.28 and 2.14.29), by the block argument of the book's proof of Massart's
  inequality, with Hoeffding's lemma in each block. The book cites the general case to Shorack and
  Wellner (1986); it is proved for every `N`, together with the Hoeffding–Bernstein inequality,
  in `EmpiricalProcess.Maximal.SamplingWithoutReplacementBernstein`. Any interval `[a, b]`
  containing the population may replace `[min, max]`.
* The Serfling inequality is not proved; `SerflingInequality` states it with its citation and is
  not used elsewhere.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open Real Finset

variable {N n m : ℕ}

/-- The averaging step of the proof of **Lemma 2.14.42** (p. 352): if, for every permutation `σ`
of the `N = mn` positions, the sum of `F` over the `mⁿ` choices of one position in each block is
at most `mⁿ B`, then the sum of `F` over all permutations of the sample in the positions `ι` is
at most `N! B`. -/
theorem sum_perm_le_of_blocks (F : (Fin n → Fin (m * n)) → ℝ) (ι : Fin n ↪ Fin (m * n))
    (hm : 0 < m) (B : ℝ)
    (h : ∀ σ : Equiv.Perm (Fin (m * n)),
      ∑ j : Fin n → Fin m, F (fun k => σ (blockEmbedding j k)) ≤ (m : ℝ) ^ n * B) :
    ∑ σ : Equiv.Perm (Fin (m * n)), F (fun k => σ (ι k)) ≤ (m * n).factorial * B := by
  classical
  set S := ∑ σ : Equiv.Perm (Fin (m * n)), F (fun k => σ (ι k)) with hS
  have hinv : ∀ j : Fin n → Fin m, S = ∑ σ : Equiv.Perm (Fin (m * n)),
      F (fun k => σ (blockEmbedding j k)) := fun j =>
    sum_perm_comp_embedding_eq F ι (blockEmbedding j)
  have hmn : (m : ℝ) ^ n * S = ∑ σ : Equiv.Perm (Fin (m * n)), ∑ j : Fin n → Fin m,
      F (fun k => σ (blockEmbedding j k)) := by
    rw [Finset.sum_comm, ← Finset.sum_congr rfl fun j _ => hinv j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card = (m * n).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpow : (0 : ℝ) < (m : ℝ) ^ n := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                          positivity
  have htot : (m : ℝ) ^ n * S ≤ (m : ℝ) ^ n * ((m * n).factorial * B) := by
    rw [hmn]
    calc ∑ σ : Equiv.Perm (Fin (m * n)), ∑ j : Fin n → Fin m,
          F (fun k => σ (blockEmbedding j k))
        ≤ ∑ _σ : Equiv.Perm (Fin (m * n)), (m : ℝ) ^ n * B :=
          Finset.sum_le_sum fun σ _ => h σ
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  exact le_of_mul_le_mul_left htot hpow

/-- One sample from each of `n` blocks of `m` reals in `[a, b]`, independently and uniformly:
`∑_{j} exp(s(n⁻¹ ∑ₖ x_{k, jₖ} − μ₀)) ≤ mⁿ exp(s²(b − a)²/(8n))`, where `μ₀` is the grand
mean. -/
theorem sum_exp_blocks_le_of_mem_Icc (x : Fin n → Fin m → ℝ) (hm : 0 < m) (hn : 0 < n)
    {a b : ℝ} (hx : ∀ k j, a ≤ x k j ∧ x k j ≤ b) (μ₀ : ℝ)
    (hμ : μ₀ = (∑ k, ∑ j, x k j) / (m * n)) (s : ℝ) :
    ∑ j : Fin n → Fin m, exp (s * ((∑ k, x k (j k)) / n - μ₀)) ≤
      (m : ℝ) ^ n * exp (s ^ 2 * (b - a) ^ 2 / (8 * n)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set xb : Fin n → ℝ := fun k => (∑ j, x k j) / m with hxb
  have hμ' : μ₀ = (∑ k, xb k) / n := by
    rw [hμ, hxb, ← Finset.sum_div, div_div]
  have hsplit : ∀ j : Fin n → Fin m, exp (s * ((∑ k, x k (j k)) / n - μ₀)) =
      ∏ k, exp (s / n * (x k (j k) - xb k)) := by
    intro j
    rw [← Real.exp_sum, hμ']
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    field_simp
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun k j => exp (s / n * (x k j - xb k)))]
  calc ∏ k, ∑ j, exp (s / n * (x k j - xb k))
      ≤ ∏ _k : Fin n, ((m : ℝ) * exp ((s / n) ^ 2 * (b - a) ^ 2 / 8)) :=
        Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
          fun k _ => sum_exp_le_of_mem_Icc (x k) hm (hx k) (s / n)
    _ = (m : ℝ) ^ n * exp (s ^ 2 * (b - a) ^ 2 / (8 * n)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_natCast_mul]
        congr 2
        field_simp

/-- The Laplace transform bound for Hoeffding's inequality without replacement (`N = mn`): if
every `cᵢ` lies in `[a, b]`, then `∑_σ exp(s(Ūₙ − c̄_N)) ≤ N! exp(s²(b − a)²/(8n))`. -/
theorem sum_exp_permSampleMean_le_of_mem_Icc (c : Fin (m * n) → ℝ) (ι : Fin n ↪ Fin (m * n))
    (hm : 0 < m) (hn : 0 < n) {a b : ℝ} (hc : ∀ i, a ≤ c i ∧ c i ≤ b) (s : ℝ) :
    ∑ σ : Equiv.Perm (Fin (m * n)), exp (s * (permSampleMean c ι σ - popMean c)) ≤
      (m * n).factorial * exp (s ^ 2 * (b - a) ^ 2 / (8 * n)) := by
  classical
  refine sum_perm_le_of_blocks (fun v => exp (s * ((∑ k, c (v k)) / n - popMean c))) ι hm _
    fun σ => ?_
  set x : Fin n → Fin m → ℝ := fun k j => c (σ (blockPos k j)) with hx
  have hsum : ∑ k, ∑ j, x k j = ∑ i, c i := sum_blockPos c σ
  have hμ : popMean c = (∑ k, ∑ j, x k j) / (m * n) := by
    rw [hsum, popMean]; push_cast; ring
  exact sum_exp_blocks_le_of_mem_Icc x hm hn (fun k j => hc _) (popMean c) hμ s

/-- Chernoff's bound from a Laplace transform bound `∑_σ e^{s X(σ)} ≤ N! e^{s² A}` (for all
`s ≥ 0`, with `A > 0`): `#{σ : X(σ) > t} ≤ N! e^{−t²/(4A)}` for `t ≥ 0`. -/
theorem card_gt_le_of_sum_exp_le {α : Type*} [Fintype α] (X : α → ℝ) {A M : ℝ} (hA : 0 < A)
    (h : ∀ s, 0 ≤ s → ∑ σ, exp (s * X σ) ≤ M * exp (s ^ 2 * A)) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ => t < X σ).card : ℝ) ≤ M * exp (-(t ^ 2) / (4 * A)) := by
  classical
  set s := t / (2 * A) with hs
  have hs0 : 0 ≤ s := by positivity
  set B := univ.filter fun σ => t < X σ
  have hB : (B.card : ℝ) * exp (s * t) ≤ ∑ σ, exp (s * X σ) := by
    calc (B.card : ℝ) * exp (s * t) = ∑ _σ ∈ B, exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B, exp (s * X σ) :=
          Finset.sum_le_sum fun σ hσ => exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (Finset.mem_filter.1 hσ).2.le hs0)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (exp_pos _).le
  have hfin : (B.card : ℝ) ≤ M * exp (s ^ 2 * A - s * t) := by
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (exp_pos _)]
    exact hB.trans (h s hs0)
  refine hfin.trans (le_of_eq ?_)
  congr 2
  rw [hs]; field_simp; ring

/-- **Lemma 2.14.42** (Hoeffding, p. 351), for a population of size `N = mn` (`m, n ≥ 1`) in an
interval `[a, b]` with `a < b`, as a count of permutations: for `t ≥ 0`,
`#{σ : |Ūₙ − c̄_N| > t} ≤ 2 N! exp(−2nt²/(b − a)²)`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_le_of_mem_Icc (c : Fin (m * n) → ℝ)
    (ι : Fin n ↪ Fin (m * n)) (hm : 0 < m) (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (hc : ∀ i, a ≤ c i ∧ c i ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      2 * (m * n).factorial * exp (-(2 * n * t ^ 2) / (b - a) ^ 2) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < (b - a) ^ 2 / (8 * n) := by have := sub_pos.2 hab; positivity
  have hexp : -(t ^ 2) / (4 * ((b - a) ^ 2 / (8 * n))) = -(2 * n * t ^ 2) / (b - a) ^ 2 := by
    have : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
    field_simp; ring
  -- upper tail
  have h1 := card_gt_le_of_sum_exp_le (fun σ => permSampleMean c ι σ - popMean c) hA
    (fun s _ => by
      have := sum_exp_permSampleMean_le_of_mem_Icc c ι hm hn hc s
      convert this using 3; ring) ht
  -- lower tail, from `−c ∈ [−b, −a]`
  have h2 := card_gt_le_of_sum_exp_le (fun σ => popMean c - permSampleMean c ι σ) hA
    (fun s _ => by
      have := sum_exp_permSampleMean_le_of_mem_Icc (fun i => -c i) ι hm hn
        (a := -b) (b := -a) (fun i => ⟨neg_le_neg (hc i).2, neg_le_neg (hc i).1⟩) s
      simp only [permSampleMean_neg, popMean_neg] at this
      convert this using 3
      · ring
      · ring) ht
  rw [hexp] at h1 h2
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
      t < |permSampleMean c ι σ - popMean c|) ⊆
      (univ.filter fun σ => t < permSampleMean c ι σ - popMean c) ∪
        (univ.filter fun σ => t < popMean c - permSampleMean c ι σ) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    rcases lt_abs.1 hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ)
      ≤ (((univ.filter fun σ => t < permSampleMean c ι σ - popMean c) ∪
          (univ.filter fun σ => t < popMean c - permSampleMean c ι σ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
          t < permSampleMean c ι σ - popMean c).card : ℝ) +
        ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
          t < popMean c - permSampleMean c ι σ).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by linarith

/-- **Lemma 2.14.42** (Hoeffding's inequality for sampling without replacement, p. 351), for a
population of size `N = mn` (`m, n ≥ 1`) contained in `[a, b]`, `a < b`: for every `t ≥ 0`,
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/(b − a)²)`, the probability being the proportion of the `N!`
permutations. With `a = minᵢ cᵢ`, `b = maxᵢ cᵢ` this is the book's bound with `Δ_N = b − a`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_div_le_of_mem_Icc (c : Fin (m * n) → ℝ)
    (ι : Fin n ↪ Fin (m * n)) (hm : 0 < m) (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (hc : ∀ i, a ≤ c i ∧ c i ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (m * n))) ≤
      2 * exp (-(2 * n * t ^ 2) / (b - a) ^ 2) := by
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (m * n))) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Equiv.Perm (Fin (m * n))) : ℝ) = (m * n).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [div_le_iff₀ hpos, hcard]
  have := card_abs_permSampleMean_sub_popMean_gt_le_of_mem_Icc c ι hm hn hab hc ht
  linarith

/-! ### A zero-variance population -/

/-- If the population variance vanishes (and `N ≥ 1`), every sample mean equals the population
mean. -/
theorem permSampleMean_eq_popMean_of_popVar_eq_zero (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    (hn : 0 < n) (hV : popVar c = 0) (σ : Equiv.Perm (Fin N)) :
    permSampleMean c ι σ = popMean c := by
  have hN : 0 < N := by
    have := Fintype.card_le_of_embedding ι
    simp only [Fintype.card_fin] at this
    omega
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsum : ∑ i, (c i - popMean c) ^ 2 = 0 := by
    rw [popVar, div_eq_zero_iff] at hV
    exact hV.resolve_right hN'
  have hci : ∀ i, c i = popMean c := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i - popMean c))).1
      hsum i (mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [permSampleMean]
  simp only [hci, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Lemma 2.14.42** (Massart), in the count form used for chaining, with the population
variance replaced by any `v` above it: for `N = mn` (`m, n ≥ 1`) and `t ≥ 0`,
`#{σ : |Ūₙ − c̄_N| > t} ≤ 2 N! exp(−nt²/(m v))`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_le_of_popVar_le (c : Fin (m * n) → ℝ)
    (ι : Fin n ↪ Fin (m * n)) (hm : 0 < m) (hn : 0 < n) {v : ℝ} (hcv : popVar c ≤ v) {t : ℝ}
    (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      2 * (m * n).factorial * exp (-(n * t ^ 2) / (m * v)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (popVar_nonneg c).eq_or_lt with hV0 | hV0
  · have hempty : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun σ _ => ?_
      rw [permSampleMean_eq_popMean_of_popVar_eq_zero c ι hn hV0.symm σ, sub_self, abs_zero]
      exact not_lt.2 ht
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have h := card_abs_permSampleMean_sub_popMean_gt_div_le c ι hm hn ht
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (m * n))) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Equiv.Perm (Fin (m * n))) : ℝ) = (m * n).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [div_le_iff₀ hpos, hcard] at h
  refine h.trans ?_
  have hmono : exp (-(n * t ^ 2) / (m * popVar c)) ≤ exp (-(n * t ^ 2) / (m * v)) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hcv hm'.le)
  have hf : (0 : ℝ) ≤ (m * n).factorial := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono hf]

/-! ### Serfling's inequality (cited) -/

/-- The population range `Δ_N = maxᵢ cᵢ − minᵢ cᵢ` (p. 351); `0` for an empty population. -/
noncomputable def popRange (c : Fin N → ℝ) : ℝ :=
  if h : (univ : Finset (Fin N)).Nonempty then univ.sup' h c - univ.inf' h c else 0

/-- **Lemma 2.14.42**, second inequality (Serfling, p. 351): for every sample of size `n ≥ 1`
without replacement from `c₁, …, c_N` and every `t > 0`,
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/((1 − (n − 1)/N) Δ_N²))`. The book cites Shorack and Wellner
(1986) without proof; the inequality is Serfling (1974), *Probability inequalities for the sum in
sampling without replacement*, Ann. Statist. 2, 39–48, Corollary 1.1 (one-sided, doubled for the
two-sided form). Not proved in the library; stated as a `Prop` for reference. (When `Δ_N = 0`
the right side is `2` by Lean's convention `x/0 = 0`.) -/
def SerflingInequality : Prop :=
  ∀ (N n : ℕ) (c : Fin N → ℝ) (ι : Fin n ↪ Fin N), 0 < n → ∀ t : ℝ, 0 < t →
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin N)) ≤
      2 * exp (-(2 * n * t ^ 2) / ((1 - ((n : ℝ) - 1) / N) * popRange c ^ 2))

/-- Non-vacuity of Hoeffding's inequality without replacement: for the `N = 4` numbers
`c = (0, 0, 1, 1)` in `[0, 1]` (`m = n = 2`) and `t = 1/2`, the bound is `2e^{−1} < 1`. -/
example (ι : Fin 2 ↪ Fin (2 * 2)) :
    ((univ.filter fun σ : Equiv.Perm (Fin (2 * 2)) =>
        (1 / 2 : ℝ) < |permSampleMean (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) ι σ -
          popMean (![0, 0, 1, 1] : Fin (2 * 2) → ℝ)|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (2 * 2))) ≤ 2 * exp (-1) ∧ 2 * exp (-1) < 1 := by
  constructor
  · have h := card_abs_permSampleMean_sub_popMean_gt_div_le_of_mem_Icc
      (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) ι (by norm_num) (by norm_num) (a := 0) (b := 1)
      (by norm_num) (fun i => by fin_cases i <;> simp) (t := 1 / 2) (by norm_num)
    convert h using 3
    norm_num
  · have h := Real.exp_one_gt_d9
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 1)]
    linarith

end EmpiricalProcess.SamplingWithoutReplacement
