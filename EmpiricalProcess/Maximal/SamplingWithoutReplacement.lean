/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Massart's inequality for sampling without replacement

van der Vaart and Wellner (2023), §2.14.6.1, **Lemma 2.14.42** (printed pp. 351–352), the fourth
inequality (Massart), which is the one the book proves: if `U₁, …, Uₙ` is a random sample without
replacement from real numbers `c₁, …, c_N` with `N = mn`, then for every `t > 0`
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−nt²/(m σ_N²))`, where `c̄_N` and `σ_N² = N⁻¹ ∑ (cᵢ − c̄_N)²` are the
population mean and variance.

## Setting

The sample is described by a uniformly distributed permutation `σ` of `{0, …, N − 1}`, as on
p. 351: `Uₖ = c_{σ(ι k)}` for a fixed injection `ι : Fin n ↪ Fin N` (the book: the first `n`
positions; the law of the sample does not depend on `ι`, `sum_perm_comp_embedding_eq`).
Probabilities are proportions of permutations: `P(A) = #A / N!`.

## Main results

* `sum_perm_comp_embedding_eq`: the law of `(σ(ι 1), …, σ(ι n))` does not depend on the
  injection `ι`.
* `sum_exp_le_of_mem_Icc`: Hoeffding's lemma for the uniform distribution on finitely many reals.
* `sum_exp_permSampleMean_le`: the Laplace transform bound
  `E e^{s(Ūₙ − c̄_N)} ≤ exp(s² m σ_N²/(4n))` of the book's proof.
* `card_permSampleMean_sub_popMean_gt_le`, `card_popMean_sub_permSampleMean_gt_le`: the
  one-sided bounds `#{σ : ±(Ūₙ − c̄_N) > t} ≤ N! exp(−nt²/(m σ_N²))`.
* `card_abs_permSampleMean_sub_popMean_gt_div_le`: **Lemma 2.14.42** (Massart's inequality),
  `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−nt²/(m σ_N²))`.

## Proof

The book's two-step description: partition the `N = mn` positions into the `n` blocks
`{(j, k) : j < m}`, `k < n`, and choose one position `j_k` in each block independently and
uniformly; for each choice `j`, the positions `k ↦ (j_k, k)` form an injection, so by
`sum_perm_comp_embedding_eq` the sample `c ∘ σ ∘ ι` has the same law as
`c ∘ σ ∘ (k ↦ (j_k, k))`. Averaging over `j` gives, for each fixed `σ`, a product of
independent bounded variables, and Hoeffding's lemma bounds each factor by
`exp(s² Δₖ²/(8n²))` with `Δₖ` the range of the `k`-th block;
`Δₖ² ≤ 2 ∑_{j} (c_{σ(j,k)} − c̄_N)²` sums to `2N σ_N²`. The Chernoff bound with
`s = 2nt/(mσ_N²)` gives the upper tail; the lower tail is the upper tail for `−c`.

## Elsewhere and not formalized

The first inequality of Lemma 2.14.42 (Hoeffding) for `N = mn` is in
`EmpiricalProcess.Maximal.SamplingWithoutReplacementHoeffding`, which also states the second
(Serfling) as a cited `Prop`; the first for every `N` and the third (Hoeffding–Bernstein) are in
`EmpiricalProcess.Maximal.SamplingWithoutReplacementBernstein`. Lemma 2.14.41 (cited to Devroye
(1982)) is proved in `EmpiricalProcess.Maximal.SamplingSymmetrization`. The Serfling inequality
is not proved.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open Real Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {N n m : ℕ}

/-- The population mean `c̄_N = N⁻¹ ∑ᵢ cᵢ` (p. 351). -/
noncomputable def popMean (c : Fin N → ℝ) : ℝ := (∑ i, c i) / N

/-- The population variance `σ_N² = N⁻¹ ∑ᵢ (cᵢ − c̄_N)²` (p. 351). -/
noncomputable def popVar (c : Fin N → ℝ) : ℝ := (∑ i, (c i - popMean c) ^ 2) / N

/-- The mean `Ūₙ = n⁻¹ ∑ₖ c_{σ(ι k)}` of the sample without replacement determined by the
permutation `σ` and the injection `ι` of sample indices into positions. -/
noncomputable def permSampleMean (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  (∑ k, c (σ (ι k))) / n

theorem popMean_neg (c : Fin N → ℝ) : popMean (fun i => -c i) = -popMean c := by
  simp [popMean, neg_div]

theorem popVar_neg (c : Fin N → ℝ) : popVar (fun i => -c i) = popVar c := by
  simp only [popVar, popMean_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem permSampleMean_neg (c : Fin N → ℝ) (ι : Fin n ↪ Fin N) (σ : Equiv.Perm (Fin N)) :
    permSampleMean (fun i => -c i) ι σ = -permSampleMean c ι σ := by
  simp [permSampleMean, neg_div]

theorem popVar_nonneg (c : Fin N → ℝ) : 0 ≤ popVar c :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-! ### The law of the sample does not depend on the positions -/

/-- Any two injections `Fin n ↪ Fin N` differ by a permutation of `Fin N`. -/
theorem exists_perm_comp_eq (ι ι' : Fin n ↪ Fin N) :
    ∃ p : Equiv.Perm (Fin N), ∀ k, p (ι k) = ι' k := by
  classical
  let e : {x // x ∈ Set.range ι} ≃ {x // x ∈ Set.range ι'} :=
    (Equiv.ofInjective ι ι.injective).symm.trans (Equiv.ofInjective ι' ι'.injective)
  refine ⟨e.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (ι k) ⟨k, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- The law of `(σ(ι 1), …, σ(ι n))` under a uniform permutation `σ` does not depend on the
injection `ι`: sums over all permutations of any function of it agree. -/
theorem sum_perm_comp_embedding_eq {β : Type*} [AddCommMonoid β] (F : (Fin n → Fin N) → β)
    (ι ι' : Fin n ↪ Fin N) :
    ∑ σ : Equiv.Perm (Fin N), F (fun k => σ (ι k)) =
      ∑ σ : Equiv.Perm (Fin N), F (fun k => σ (ι' k)) := by
  obtain ⟨p, hp⟩ := exists_perm_comp_eq ι ι'
  symm
  calc ∑ σ : Equiv.Perm (Fin N), F (fun k => σ (ι' k))
      = ∑ σ : Equiv.Perm (Fin N), F (fun k => (Equiv.mulRight p σ) (ι k)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Equiv.Perm.mul_apply, hp]
    _ = ∑ σ : Equiv.Perm (Fin N), F (fun k => σ (ι k)) :=
        Equiv.sum_comp (Equiv.mulRight p) (fun τ => F (fun k => τ (ι k)))

/-! ### Hoeffding's lemma for a finite uniform distribution -/

/-- Hoeffding's lemma (Problem 2.14.2) for the uniform distribution on `m` reals in `[a, b]`:
`∑ⱼ exp(λ(xⱼ − x̄)) ≤ m exp(λ²(b − a)²/8)`. -/
theorem sum_exp_le_of_mem_Icc (x : Fin m → ℝ) (hm : 0 < m) {a b : ℝ}
    (hx : ∀ j, a ≤ x j ∧ x j ≤ b) (l : ℝ) :
    ∑ j, exp (l * (x j - (∑ i, x i) / m)) ≤ m * exp (l ^ 2 * (b - a) ^ 2 / 8) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set μ : Measure (Fin m) := uniformOn Set.univ with hμ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hreal : ∀ j : Fin m, μ.real {j} = 1 / m := by
    intro j
    rw [measureReal_def, hμ, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div]
    simp
  have hint : ∀ f : Fin m → ℝ, ∫ j, f j ∂μ = (∑ j, f j) / m := by
    intro f
    rw [integral_fintype (Integrable.of_finite)]
    simp only [hreal, smul_eq_mul]
    rw [← Finset.mul_sum]; ring
  have hab : a ≤ b := (hx ⟨0, hm⟩).1.trans (hx ⟨0, hm⟩).2
  have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := x) (a := a) (b := b)
    (measurable_of_finite _).aemeasurable (ae_of_all _ fun j => ⟨(hx j).1, (hx j).2⟩)
  have h := hH.mgf_le l
  simp only [mgf] at h
  rw [hint, hint] at h
  have hpar : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * l ^ 2 / 2 = l ^ 2 * (b - a) ^ 2 / 8 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hab), NNReal.coe_ofNat]
    ring
  rw [hpar, div_le_iff₀ hm'] at h
  linarith

/-- The range of finitely many reals is controlled by their squared deviations from any center:
there are `a ≤ xⱼ ≤ b` with `(b − a)² ≤ 2 ∑ⱼ (xⱼ − μ₀)²`. -/
theorem exists_range_sq_le (x : Fin m → ℝ) (hm : 0 < m) (μ₀ : ℝ) :
    ∃ a b, (∀ j, a ≤ x j ∧ x j ≤ b) ∧ (b - a) ^ 2 ≤ 2 * ∑ j, (x j - μ₀) ^ 2 := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image univ x hne
  obtain ⟨j₂, -, hj₂⟩ := Finset.exists_min_image univ x hne
  refine ⟨x j₂, x j₁, fun j => ⟨hj₂ j (mem_univ _), hj₁ j (mem_univ _)⟩, ?_⟩
  by_cases h : j₁ = j₂
  · rw [h, sub_self]; norm_num
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpair : (x j₁ - μ₀) ^ 2 + (x j₂ - μ₀) ^ 2 ≤ ∑ j, (x j - μ₀) ^ 2 := by
      rw [← Finset.sum_pair (f := fun j => (x j - μ₀) ^ 2) h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sq_nonneg _
    nlinarith [sq_nonneg (x j₁ + x j₂ - 2 * μ₀)]

/-! ### The Laplace transform -/

/-- One sample from each of `n` blocks of `m` reals, independently and uniformly: for every
`s`, `∑_{j} exp(s(n⁻¹ ∑ₖ x_{k, jₖ} − μ₀)) ≤ mⁿ exp(s² (2 ∑ₖⱼ (x_{kj} − μ₀)²)/(8n²))`, where
`μ₀` is the grand mean. -/
theorem sum_exp_blocks_le (x : Fin n → Fin m → ℝ) (hm : 0 < m) (hn : 0 < n) (μ₀ : ℝ)
    (hμ : μ₀ = (∑ k, ∑ j, x k j) / (m * n)) (s : ℝ) :
    ∑ j : Fin n → Fin m, exp (s * ((∑ k, x k (j k)) / n - μ₀)) ≤
      (m : ℝ) ^ n * exp (s ^ 2 * (2 * ∑ k, ∑ j, (x k j - μ₀) ^ 2) / (8 * n ^ 2)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set xb : Fin n → ℝ := fun k => (∑ j, x k j) / m with hxb
  have hμ' : μ₀ = (∑ k, xb k) / n := by
    rw [hμ, hxb, ← Finset.sum_div, div_div]
  -- the exponent splits over the blocks
  have hsplit : ∀ j : Fin n → Fin m, exp (s * ((∑ k, x k (j k)) / n - μ₀)) =
      ∏ k, exp (s / n * (x k (j k) - xb k)) := by
    intro j
    rw [← Real.exp_sum, hμ']
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    field_simp
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun k j => exp (s / n * (x k j - xb k)))]
  -- Hoeffding in each block
  have hblock : ∀ k, ∃ D : ℝ, 0 ≤ D ∧ D ≤ 2 * ∑ j, (x k j - μ₀) ^ 2 ∧
      ∑ j, exp (s / n * (x k j - xb k)) ≤ m * exp ((s / n) ^ 2 * D / 8) := by
    intro k
    obtain ⟨a, b, hab, hD⟩ := exists_range_sq_le (x k) hm μ₀
    exact ⟨(b - a) ^ 2, sq_nonneg _, hD, sum_exp_le_of_mem_Icc (x k) hm hab (s / n)⟩
  choose D hD0 hD hHk using hblock
  calc ∏ k, ∑ j, exp (s / n * (x k j - xb k))
      ≤ ∏ k, ((m : ℝ) * exp ((s / n) ^ 2 * D k / 8)) :=
        Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
          fun k _ => hHk k
    _ = (m : ℝ) ^ n * exp (∑ k, (s / n) ^ 2 * D k / 8) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
    _ ≤ (m : ℝ) ^ n * exp (s ^ 2 * (2 * ∑ k, ∑ j, (x k j - μ₀) ^ 2) / (8 * n ^ 2)) := by
        gcongr
        rw [← Finset.sum_div, ← Finset.mul_sum, div_pow]
        have : ∑ k, D k ≤ 2 * ∑ k, ∑ j, (x k j - μ₀) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hD k
        rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        nlinarith [mul_le_mul_of_nonneg_left this hs2, sq_nonneg (n : ℝ)]

/-- The positions `(j, k)` of block `k`, as elements of `Fin (m * n)`. -/
def blockPos (k : Fin n) (j : Fin m) : Fin (m * n) := finProdFinEquiv (j, k)

/-- Choosing position `jₖ` in block `k` gives an injection of the sample indices. -/
def blockEmbedding (j : Fin n → Fin m) : Fin n ↪ Fin (m * n) :=
  ⟨fun k => blockPos k (j k), fun k k' h => by
    have := finProdFinEquiv.injective h
    exact (Prod.mk.inj this).2⟩

theorem sum_blockPos (g : Fin (m * n) → ℝ) (σ : Equiv.Perm (Fin (m * n))) :
    ∑ k : Fin n, ∑ j : Fin m, g (σ (blockPos k j)) = ∑ i, g i := by
  simp only [blockPos]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type' (f := fun j k => g (σ (finProdFinEquiv (j, k))))]
  rw [Equiv.sum_comp finProdFinEquiv (fun i => g (σ i)), Equiv.sum_comp σ g]

/-- The Laplace transform bound in the proof of **Lemma 2.14.42** (p. 352): for `N = mn`
(`m, n ≥ 1`), every injection `ι` and every real `s`,
`∑_σ exp(s(Ūₙ − c̄_N)) ≤ N! exp(s² m σ_N²/(4n))`, i.e. `E e^{s(Ūₙ − c̄_N)} ≤ e^{s² m σ_N²/(4n)}`. -/
theorem sum_exp_permSampleMean_le (c : Fin (m * n) → ℝ) (ι : Fin n ↪ Fin (m * n)) (hm : 0 < m)
    (hn : 0 < n) (s : ℝ) :
    ∑ σ : Equiv.Perm (Fin (m * n)), exp (s * (permSampleMean c ι σ - popMean c)) ≤
      (m * n).factorial * exp (s ^ 2 * m * popVar c / (4 * n)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ σ : Equiv.Perm (Fin (m * n)), exp (s * (permSampleMean c ι σ - popMean c)) with hS
  set F : (Fin n → Fin (m * n)) → ℝ :=
    fun v => exp (s * ((∑ k, c (v k)) / n - popMean c)) with hF
  have hinv : ∀ j : Fin n → Fin m, S = ∑ σ : Equiv.Perm (Fin (m * n)),
      F (fun k => σ (blockEmbedding j k)) := fun j =>
    sum_perm_comp_embedding_eq F ι (blockEmbedding j)
  have hmn : (m : ℝ) ^ n * S = ∑ σ : Equiv.Perm (Fin (m * n)), ∑ j : Fin n → Fin m,
      F (fun k => σ (blockEmbedding j k)) := by
    rw [Finset.sum_comm, ← Finset.sum_congr rfl fun j _ => hinv j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- the bound for each permutation
  have hσ : ∀ σ : Equiv.Perm (Fin (m * n)), ∑ j : Fin n → Fin m,
      F (fun k => σ (blockEmbedding j k)) ≤
        (m : ℝ) ^ n * exp (s ^ 2 * m * popVar c / (4 * n)) := by
    intro σ
    set x : Fin n → Fin m → ℝ := fun k j => c (σ (blockPos k j)) with hx
    have hsum : ∑ k, ∑ j, x k j = ∑ i, c i := sum_blockPos c σ
    have hsq : ∑ k, ∑ j, (x k j - popMean c) ^ 2 = ∑ i, (c i - popMean c) ^ 2 :=
      sum_blockPos (fun i => (c i - popMean c) ^ 2) σ
    have hμ : popMean c = (∑ k, ∑ j, x k j) / (m * n) := by
      rw [hsum, popMean]; push_cast; ring
    have h := sum_exp_blocks_le x hm hn (popMean c) hμ s
    rw [hsq] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rfl
    · congr 2
      rw [popVar]; push_cast; field_simp; ring
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).card = (m * n).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpow : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have htot : (m : ℝ) ^ n * S ≤
      (m : ℝ) ^ n * ((m * n).factorial * exp (s ^ 2 * m * popVar c / (4 * n))) := by
    rw [hmn]
    calc ∑ σ : Equiv.Perm (Fin (m * n)), ∑ j : Fin n → Fin m,
          F (fun k => σ (blockEmbedding j k))
        ≤ ∑ _σ : Equiv.Perm (Fin (m * n)), (m : ℝ) ^ n * exp (s ^ 2 * m * popVar c / (4 * n)) :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  exact le_of_mul_le_mul_left htot hpow

/-! ### Massart's inequality -/

/-- **Lemma 2.14.42** (Massart), upper tail, as a count of permutations: for `N = mn`
(`m, n ≥ 1`) and `t ≥ 0`, `#{σ : Ūₙ − c̄_N > t} ≤ N! exp(−nt²/(m σ_N²))`. (When `σ_N² = 0` the
right side is `N!` by Lean's convention `x/0 = 0`.) -/
theorem card_permSampleMean_sub_popMean_gt_le (c : Fin (m * n) → ℝ) (ι : Fin n ↪ Fin (m * n))
    (hm : 0 < m) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < permSampleMean c ι σ - popMean c).card : ℝ) ≤
      (m * n).factorial * exp (-(n * t ^ 2) / (m * popVar c)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ((univ : Finset (Equiv.Perm (Fin (m * n)))).card : ℝ) = (m * n).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rcases (popVar_nonneg c).eq_or_lt with hV0 | hV0
  · rw [← hV0, mul_zero, div_zero, Real.exp_zero, mul_one, ← hcard]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  set V := popVar c with hV
  set s := 2 * n * t / (m * V) with hs
  have hs0 : 0 ≤ s := by positivity
  set A := univ.filter fun σ : Equiv.Perm (Fin (m * n)) => t < permSampleMean c ι σ - popMean c
  have hA : (A.card : ℝ) * exp (s * t) ≤
      ∑ σ : Equiv.Perm (Fin (m * n)), exp (s * (permSampleMean c ι σ - popMean c)) := by
    calc (A.card : ℝ) * exp (s * t) = ∑ _σ ∈ A, exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ A, exp (s * (permSampleMean c ι σ - popMean c)) :=
          Finset.sum_le_sum fun σ hσ => exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (Finset.mem_filter.1 hσ).2.le hs0)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (exp_pos _).le
  have hL := (sum_exp_permSampleMean_le c ι hm hn s)
  have hfin : (A.card : ℝ) ≤ (m * n).factorial * exp (s ^ 2 * m * V / (4 * n) - s * t) := by
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (exp_pos _)]
    exact hA.trans hL
  refine hfin.trans (le_of_eq ?_)
  congr 2
  rw [hs]; field_simp; ring

/-- **Lemma 2.14.42** (Massart), lower tail: `#{σ : c̄_N − Ūₙ > t} ≤ N! exp(−nt²/(m σ_N²))`. -/
theorem card_popMean_sub_permSampleMean_gt_le (c : Fin (m * n) → ℝ) (ι : Fin n ↪ Fin (m * n))
    (hm : 0 < m) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < popMean c - permSampleMean c ι σ).card : ℝ) ≤
      (m * n).factorial * exp (-(n * t ^ 2) / (m * popVar c)) := by
  have h := card_permSampleMean_sub_popMean_gt_le (fun i => -c i) ι hm hn ht
  simp only [permSampleMean_neg, popMean_neg, popVar_neg] at h
  have heq : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
      t < popMean c - permSampleMean c ι σ) = univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
      t < -permSampleMean c ι σ - -popMean c := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h' <;> linarith
  rw [heq]; exact h

/-- **Lemma 2.14.42** (Massart's inequality, p. 351): if `U₁, …, Uₙ` is a random sample without
replacement from `c₁, …, c_N` with `N = mn` (`m, n ≥ 1`), then for every `t ≥ 0` (the book:
`t > 0`), `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−nt²/(m σ_N²))`, the probability being the proportion of
the `N!` permutations. -/
theorem card_abs_permSampleMean_sub_popMean_gt_div_le (c : Fin (m * n) → ℝ)
    (ι : Fin n ↪ Fin (m * n)) (hm : 0 < m) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (m * n))) ≤
      2 * exp (-(n * t ^ 2) / (m * popVar c)) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (m * n))) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Equiv.Perm (Fin (m * n))) : ℝ) = (m * n).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [div_le_iff₀ hpos, hcard]
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin (m * n)) =>
      t < |permSampleMean c ι σ - popMean c|) ⊆
      (univ.filter fun σ => t < permSampleMean c ι σ - popMean c) ∪
        (univ.filter fun σ => t < popMean c - permSampleMean c ι σ) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    rcases lt_abs.1 hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have h1 := card_permSampleMean_sub_popMean_gt_le c ι hm hn ht
  have h2 := card_popMean_sub_permSampleMean_gt_le c ι hm hn ht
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

/-- The population variance of `0, 0, 1, 1` is `1/4`. -/
theorem popVar_zero_zero_one_one : popVar (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) = 1 / 4 := by
  have hm : popMean (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) = 1 / 2 := by
    simp only [popMean, Fin.sum_univ_four]; norm_num
  simp only [popVar, hm, Fin.sum_univ_four]; norm_num

/-- Non-vacuity of Lemma 2.14.42: for the `N = 4` numbers `c = (0, 0, 1, 1)` (`m = n = 2`,
`σ_N² = 1/4`, `popVar_zero_zero_one_one`) and `t = 1/2`, the lemma bounds the proportion of
permutations with `|Ū₂ − c̄₄| > 1/2` by `2e^{−1} < 1`. -/
example (ι : Fin 2 ↪ Fin (2 * 2)) :
    ((univ.filter fun σ : Equiv.Perm (Fin (2 * 2)) =>
        (1 / 2 : ℝ) < |permSampleMean (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) ι σ -
          popMean (![0, 0, 1, 1] : Fin (2 * 2) → ℝ)|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (2 * 2))) ≤ 2 * exp (-1) ∧ 2 * exp (-1) < 1 := by
  constructor
  · have h := card_abs_permSampleMean_sub_popMean_gt_div_le (![0, 0, 1, 1] : Fin (2 * 2) → ℝ) ι
      (by norm_num) (by norm_num) (t := 1 / 2) (by norm_num)
    rw [popVar_zero_zero_one_one] at h
    convert h using 3
    norm_num
  · have h := Real.exp_one_gt_d9
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 1)]
    linarith

end EmpiricalProcess.SamplingWithoutReplacement
