/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingWithoutReplacementHoeffding
import EmpiricalProcess.Maximal.Bernstein

/-!
# Hoeffding's comparison, and the Hoeffding and Hoeffding–Bernstein inequalities without
# replacement for every population size

van der Vaart and Wellner (2023), §2.14.6.1, **Lemma 2.14.42** (printed p. 351), the first
(Hoeffding) and third (Hoeffding–Bernstein) inequalities, for every population size `N`: if
`U₁, …, Uₙ` is a random sample without replacement from real numbers `c₁, …, c_N`, then for every
`t > 0`
* `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/Δ_N²)` (Hoeffding),
* `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−nt²/(2σ_N² + tΔ_N))` (Hoeffding–Bernstein),

where `c̄_N`, `σ_N²` and `Δ_N = maxᵢ cᵢ − minᵢ cᵢ` are the population mean, variance and range.
The sample is `(c_{σ(ι 1)}, …, c_{σ(ι n)})` for a uniform permutation `σ` of `{1, …, N}` and an
injection `ι` of the sample indices into positions; probabilities are proportions of the `N!`
permutations.

The book gives no proof and refers to Shorack and Wellner (1986). The proofs here go through
Hoeffding's comparison theorem (Hoeffding (1963), *Probability inequalities for sums of bounded
random variables*, J. Amer. Statist. Assoc. 58, 13–30, Theorem 4), which is proved here in full:
for every convex `f : ℝ → ℝ`, `E f(∑ₖ Uₖ) ≤ E f(∑ₖ Yₖ)`, where `Y₁, …, Yₙ` is a sample with
replacement (i.i.d. uniform on the population). The exponential moments of the i.i.d. sum then
factor, and Hoeffding's lemma (Problem 2.14.2) or the Bernstein bound for `e^x − 1 − x` bound
each factor.

## Main results

* `sum_perm_convex_le_comp`: for each map `J` of the sample indices into positions (a sample with
  replacement), the average of `f` over permutations is smallest for an injective `J`.
* `pow_mul_sum_perm_convex_le_factorial_mul_sum_fun`, `sum_perm_convex_div_le_sum_fun_div`:
  Hoeffding's comparison theorem, `E f(∑ Uₖ) ≤ E f(∑ Yₖ)` for convex `f`.
* `card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffding`: **Lemma 2.14.42** (Hoeffding) for
  every `N`, with any interval `[a, b]` containing the population; and
  `card_abs_permSampleMean_sub_popMean_gt_div_le_popRange` in the book's form with `Δ_N`.
* `card_abs_permSampleMean_sub_popMean_gt_le_bernstein`: the Hoeffding–Bernstein inequality in
  count form, with any variance bound `v ≥ σ_N²` and any bound `D ≥ |cᵢ − c̄_N|`, and with the
  sharper denominator `2v + 2tD/3`.
* `card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffdingBernstein`: **Lemma 2.14.42**
  (Hoeffding–Bernstein) in the book's form.

## Deviations from the book

* The Hoeffding–Bernstein inequality is proved with the denominator `2σ_N² + (2/3)tΔ_N`, which is
  smaller than the book's `2σ_N² + tΔ_N`; the book's form follows. In the general form `Δ_N` may
  be replaced by any `D` with `|cᵢ − c̄_N| ≤ D` for all `i`, and `σ_N²` by any `v ≥ σ_N²`.
* The Hoeffding inequality holds with any interval `[a, b]` containing the population, and for
  `t ≥ 0`. When `Δ_N = 0` the book's right sides are read with Lean's `x/0 = 0`; they are then
  at least `1`, and the statements remain true.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open Real Finset

variable {N n : ℕ}

/-! ### Hoeffding's comparison of sampling with and without replacement -/

/-- Re-weighting the sample: for a convex `f` and weights `w` with `∑ₖ wₖ = n`, the average over
permutations of `f(∑ₖ c_{σ(ι k)})` is at most that of `f(∑ₖ wₖ c_{σ(ι k)})`. (Average the
weighted sum over the cyclic shifts of the weights and apply Jensen's inequality.) -/
theorem sum_perm_convex_le_weighted (c : Fin N → ℝ) (ι : Fin n ↪ Fin N) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (w : Fin n → ℝ) (hw : ∑ k, w k = n) :
    ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k))) ≤
      ∑ σ : Equiv.Perm (Fin N), f (∑ k, w k * c (σ (ι k))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ σ : Equiv.Perm (Fin N), f (∑ k, w k * c (σ (ι k))) with hS
  -- shifting the weights does not change the average over permutations
  have hshift : ∀ r : Fin n,
      ∑ σ : Equiv.Perm (Fin N), f (∑ k, w (k + r) * c (σ (ι k))) = S := by
    intro r
    let e : Fin n ≃ Fin n := Equiv.addRight r
    let ι' : Fin n ↪ Fin N := e.symm.toEmbedding.trans ι
    have h1 : ∀ σ : Equiv.Perm (Fin N), ∑ k, w (k + r) * c (σ (ι k)) =
        ∑ k, w k * c (σ (ι' k)) := by
      intro σ
      rw [← Equiv.sum_comp e (fun k => w k * c (σ (ι' k)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [ι', e]
    rw [Finset.sum_congr rfl fun σ _ => congrArg f (h1 σ), hS]
    exact sum_perm_comp_embedding_eq (fun v => f (∑ k, w k * c (v k))) ι' ι
  -- Jensen's inequality over the shifts
  have hJ : ∀ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k))) ≤
      ∑ r : Fin n, (1 / (n : ℝ)) * f (∑ k, w (k + r) * c (σ (ι k))) := by
    intro σ
    have hmean : ∑ r : Fin n, (1 / (n : ℝ)) • ∑ k, w (k + r) * c (σ (ι k)) =
        ∑ k, c (σ (ι k)) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrow : ∀ k : Fin n, ∑ r : Fin n, w (k + r) * c (σ (ι k)) = n * c (σ (ι k)) := by
        intro k
        have hk := Equiv.sum_comp (Equiv.addLeft k) w
        simp only [Equiv.coe_addLeft] at hk
        rw [← Finset.sum_mul, hk, hw]
      rw [Finset.sum_congr rfl fun k _ => hrow k, ← Finset.mul_sum]
      field_simp
    have h := hf.map_sum_le (t := (univ : Finset (Fin n))) (w := fun _ => 1 / (n : ℝ))
      (p := fun r => ∑ k, w (k + r) * c (σ (ι k))) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp)
      (fun _ _ => Set.mem_univ _)
    rw [hmean] at h
    simpa only [smul_eq_mul] using h
  calc ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k)))
      ≤ ∑ σ : Equiv.Perm (Fin N), ∑ r : Fin n,
          (1 / (n : ℝ)) * f (∑ k, w (k + r) * c (σ (ι k))) :=
        Finset.sum_le_sum fun σ _ => hJ σ
    _ = (1 / (n : ℝ)) * ∑ r : Fin n,
          ∑ σ : Equiv.Perm (Fin N), f (∑ k, w (k + r) * c (σ (ι k))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ = S := by
        rw [Finset.sum_congr rfl fun r _ => hshift r, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Every map `J` of `n` sample indices into `N ≥ n` positions factors through an injection:
`J = ι' ∘ g` for some injection `ι'` and some self-map `g` of the sample indices. -/
theorem exists_embedding_comp_eq (J : Fin n → Fin N) (hnN : n ≤ N) :
    ∃ (ι' : Fin n ↪ Fin N) (g : Fin n → Fin n), ∀ l, ι' (g l) = J l := by
  classical
  have hS : (univ.image J).card ≤ n := (Finset.card_image_le).trans (by simp)
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS (by simpa using hnN)
  let ι' : Fin n ↪ Fin N := (T.orderEmbOfFin hT).toEmbedding
  have hmem : ∀ l, J l ∈ Set.range ι' := by
    intro l
    have : J l ∈ T := hST (Finset.mem_image_of_mem J (mem_univ l))
    change J l ∈ Set.range (T.orderEmbOfFin hT)
    rw [Finset.range_orderEmbOfFin]
    exact this
  exact ⟨ι', fun l => (hmem l).choose, fun l => (hmem l).choose_spec⟩

/-- For a convex `f`, the average over permutations of `f(∑ₖ c_{σ(J k)})` is smallest when the
map `J` of sample indices into positions is injective: a sample without replacement is less
spread out than any sample with repetitions. -/
theorem sum_perm_convex_le_comp (c : Fin N → ℝ) (ι : Fin n ↪ Fin N) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (J : Fin n → Fin N) :
    ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k))) ≤
      ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (J k))) := by
  classical
  have hnN : n ≤ N := by simpa using Fintype.card_le_of_embedding ι
  obtain ⟨ι', g, hg⟩ := exists_embedding_comp_eq J hnN
  set w : Fin n → ℝ := fun k => ∑ l ∈ univ.filter (fun l => g l = k), (1 : ℝ) with hwdef
  have hw : ∑ k, w k = n := by
    rw [hwdef, Finset.sum_fiberwise univ g (fun _ => (1 : ℝ))]
    simp
  have hsum : ∀ σ : Equiv.Perm (Fin N), ∑ k, w k * c (σ (ι' k)) = ∑ l, c (σ (J l)) := by
    intro σ
    simp only [hwdef, Finset.sum_mul, one_mul]
    rw [Finset.sum_fiberwise' univ g (fun k => c (σ (ι' k)))]
    exact Finset.sum_congr rfl fun l _ => by rw [hg]
  rw [sum_perm_comp_embedding_eq (fun v => f (∑ k, c (v k))) ι ι']
  calc ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι' k)))
      ≤ ∑ σ : Equiv.Perm (Fin N), f (∑ k, w k * c (σ (ι' k))) :=
        sum_perm_convex_le_weighted c ι' hf w hw
    _ = _ := Finset.sum_congr rfl fun σ _ => by rw [hsum]

/-- **Hoeffding's comparison theorem** (Hoeffding (1963), Theorem 4), in counting form: for a
convex `f : ℝ → ℝ`, `Nⁿ ∑_σ f(∑ₖ c_{σ(ι k)}) ≤ N! ∑_J f(∑ₖ c_{J k})`, the sum over `J` running
over all maps of the `n` sample indices into the `N` positions. Dividing by `Nⁿ N!`:
`E f(∑ₖ Uₖ) ≤ E f(∑ₖ Yₖ)` for a sample `U` without and a sample `Y` with replacement. -/
theorem pow_mul_sum_perm_convex_le_factorial_mul_sum_fun (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (N : ℝ) ^ n * ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k))) ≤
      N.factorial * ∑ J : Fin n → Fin N, f (∑ k, c (J k)) := by
  classical
  have hcard : ((univ : Finset (Fin n → Fin N)).card : ℝ) = (N : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  have hperm : ((univ : Finset (Equiv.Perm (Fin N))).card : ℝ) = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hre : ∀ σ : Equiv.Perm (Fin N),
      ∑ J : Fin n → Fin N, f (∑ k, c (σ (J k))) = ∑ J : Fin n → Fin N, f (∑ k, c (J k)) := by
    intro σ
    exact Equiv.sum_comp ((Equiv.refl (Fin n)).arrowCongr σ) (fun J => f (∑ k, c (J k)))
  calc (N : ℝ) ^ n * ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k)))
      = ∑ _J : Fin n → Fin N, ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ J : Fin n → Fin N, ∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (J k))) :=
        Finset.sum_le_sum fun J _ => sum_perm_convex_le_comp c ι hf J
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ J : Fin n → Fin N, f (∑ k, c (J k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => hre σ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hperm]

/-- **Hoeffding's comparison theorem** (Hoeffding (1963), Theorem 4): for a convex
`f : ℝ → ℝ`, `E f(∑ₖ Uₖ) ≤ E f(∑ₖ Yₖ)`, where `U` is the sample without replacement in the
positions `ι` (uniform over the `N!` permutations) and `Y` is the sample with replacement
(uniform over the `Nⁿ` maps). -/
theorem sum_perm_convex_div_le_sum_fun_div (c : Fin N → ℝ) (ι : Fin n ↪ Fin N) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    (∑ σ : Equiv.Perm (Fin N), f (∑ k, c (σ (ι k)))) / Fintype.card (Equiv.Perm (Fin N)) ≤
      (∑ J : Fin n → Fin N, f (∑ k, c (J k))) / Fintype.card (Fin n → Fin N) := by
  have h := pow_mul_sum_perm_convex_le_factorial_mul_sum_fun c ι hf
  have hp : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hf' : (Fintype.card (Fin n → Fin N) : ℝ) = (N : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have h1 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h2 : (0 : ℝ) < (N : ℝ) ^ n := by
    have : Nonempty (Fin n → Fin N) := ⟨ι⟩
    rw [← hf']
    exact_mod_cast Fintype.card_pos
  rw [hp, hf', div_le_div_iff₀ h1 h2]
  linarith

/-! ### Exponential moments -/

/-- The exponential moment of a sample mean with replacement factors:
`∑_J exp(s(n⁻¹ ∑ₖ c_{J k} − μ)) = (∑ᵢ exp((s/n)(cᵢ − μ)))ⁿ`. -/
theorem sum_fun_exp_mean_eq_pow (c : Fin N → ℝ) (hn : 0 < n) (μ s : ℝ) :
    ∑ J : Fin n → Fin N, exp (s * ((∑ k, c (J k)) / n - μ)) =
      (∑ i, exp (s / n * (c i - μ))) ^ n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : ∀ J : Fin n → Fin N, exp (s * ((∑ k, c (J k)) / n - μ)) =
      ∏ k, exp (s / n * (c (J k) - μ)) := by
    intro J
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => exp (s / n * (c i - μ))), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The convexity of `x ↦ exp(s(x/n − μ))`. -/
theorem convexOn_exp_mul_div_sub (s μ : ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => exp (s * (x / n - μ))) := by
  let g : ℝ →ᵃ[ℝ] ℝ := ⟨fun x => s * (x / n - μ), (s / n) • LinearMap.id, fun p v => by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring⟩
  exact convexOn_exp.comp_affineMap g

/-- The exponential moment of a sample mean without replacement is at most that with replacement:
`Nⁿ ∑_σ exp(s(Ūₙ − c̄_N)) ≤ N! ∑ᵢ… = N! (∑ᵢ exp((s/n)(cᵢ − c̄_N)))ⁿ`. -/
theorem pow_mul_sum_exp_permSampleMean_le (c : Fin N → ℝ) (ι : Fin n ↪ Fin N) (hn : 0 < n)
    (s : ℝ) :
    (N : ℝ) ^ n * ∑ σ : Equiv.Perm (Fin N), exp (s * (permSampleMean c ι σ - popMean c)) ≤
      N.factorial * (∑ i, exp (s / n * (c i - popMean c))) ^ n := by
  have h := pow_mul_sum_perm_convex_le_factorial_mul_sum_fun c ι
    (convexOn_exp_mul_div_sub s (popMean c) n)
  rw [sum_fun_exp_mean_eq_pow c hn] at h
  simpa only [permSampleMean] using h

/-- The Laplace transform bound for Hoeffding's inequality without replacement, for every
population size: if every `cᵢ` lies in `[a, b]`, then
`∑_σ exp(s(Ūₙ − c̄_N)) ≤ N! exp(s²(b − a)²/(8n))`. -/
theorem sum_exp_permSampleMean_sub_popMean_le_of_mem_Icc (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    (hn : 0 < n) {a b : ℝ} (hc : ∀ i, a ≤ c i ∧ c i ≤ b) (s : ℝ) :
    ∑ σ : Equiv.Perm (Fin N), exp (s * (permSampleMean c ι σ - popMean c)) ≤
      N.factorial * exp (s ^ 2 * (b - a) ^ 2 / (8 * n)) := by
  have hN : 0 < N := lt_of_lt_of_le hn (by simpa using Fintype.card_le_of_embedding ι)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := pow_mul_sum_exp_permSampleMean_le c ι hn s
  have hone := sum_exp_le_of_mem_Icc c hN hc (s / n)
  have hone' : ∑ i, exp (s / n * (c i - popMean c)) ≤
      N * exp ((s / n) ^ 2 * (b - a) ^ 2 / 8) := by simpa only [popMean] using hone
  have hpow : (∑ i, exp (s / n * (c i - popMean c))) ^ n ≤
      (N : ℝ) ^ n * exp (s ^ 2 * (b - a) ^ 2 / (8 * n)) := by
    calc (∑ i, exp (s / n * (c i - popMean c))) ^ n
        ≤ (N * exp ((s / n) ^ 2 * (b - a) ^ 2 / 8)) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (exp_pos _).le) hone' n
      _ = _ := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          congr 2
          field_simp
  have hpos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  have hf : (0 : ℝ) ≤ N.factorial := by positivity
  have := h.trans (mul_le_mul_of_nonneg_left hpow hf)
  rw [show (N.factorial : ℝ) * ((N : ℝ) ^ n * exp (s ^ 2 * (b - a) ^ 2 / (8 * n))) =
    (N : ℝ) ^ n * (N.factorial * exp (s ^ 2 * (b - a) ^ 2 / (8 * n))) by ring] at this
  exact le_of_mul_le_mul_left this hpos

/-! ### Hoeffding's inequality for every population size -/

/-- **Lemma 2.14.42** (Hoeffding, p. 351), for every population size `N` and sample size
`n ≥ 1`, with the population in `[a, b]`, `a < b`, as a count of permutations: for `t ≥ 0`,
`#{σ : |Ūₙ − c̄_N| > t} ≤ 2 N! exp(−2nt²/(b − a)²)`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_le_hoeffding (c : Fin N → ℝ)
    (ι : Fin n ↪ Fin N) (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (hc : ∀ i, a ≤ c i ∧ c i ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      2 * N.factorial * exp (-(2 * n * t ^ 2) / (b - a) ^ 2) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < (b - a) ^ 2 / (8 * n) := by have := sub_pos.2 hab; positivity
  have hexp : -(t ^ 2) / (4 * ((b - a) ^ 2 / (8 * n))) = -(2 * n * t ^ 2) / (b - a) ^ 2 := by
    have : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
    field_simp; ring
  have h1 := card_gt_le_of_sum_exp_le (fun σ => permSampleMean c ι σ - popMean c) hA
    (fun s _ => by
      have := sum_exp_permSampleMean_sub_popMean_le_of_mem_Icc c ι hn hc s
      convert this using 3; ring) ht
  have h2 := card_gt_le_of_sum_exp_le (fun σ => popMean c - permSampleMean c ι σ) hA
    (fun s _ => by
      have := sum_exp_permSampleMean_sub_popMean_le_of_mem_Icc (fun i => -c i) ι hn
        (a := -b) (b := -a) (fun i => ⟨neg_le_neg (hc i).2, neg_le_neg (hc i).1⟩) s
      simp only [permSampleMean_neg, popMean_neg] at this
      convert this using 3
      · ring
      · ring) ht
  rw [hexp] at h1 h2
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin N) =>
      t < |permSampleMean c ι σ - popMean c|) ⊆
      (univ.filter fun σ => t < permSampleMean c ι σ - popMean c) ∪
        (univ.filter fun σ => t < popMean c - permSampleMean c ι σ) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    rcases lt_abs.1 hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (univ.filter fun σ : Equiv.Perm (Fin N) =>
    t < permSampleMean c ι σ - popMean c)
    (univ.filter fun σ => t < popMean c - permSampleMean c ι σ)
  have : ((univ.filter fun σ : Equiv.Perm (Fin N) =>
      t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      ((univ.filter fun σ : Equiv.Perm (Fin N) =>
          t < permSampleMean c ι σ - popMean c).card : ℝ) +
        ((univ.filter fun σ : Equiv.Perm (Fin N) =>
          t < popMean c - permSampleMean c ι σ).card : ℝ) := by
    exact_mod_cast hc1.trans hc2
  linarith

/-- The proportion form of a count bound `#{σ : P σ} ≤ 2 N! B`. -/
theorem card_div_card_perm_le_of_le {p : Equiv.Perm (Fin N) → Prop} [DecidablePred p] {B : ℝ}
    (h : ((univ.filter p).card : ℝ) ≤ 2 * N.factorial * B) :
    ((univ.filter p).card : ℝ) / Fintype.card (Equiv.Perm (Fin N)) ≤ 2 * B := by
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [div_le_iff₀ hpos, hcard]
  linarith

/-- **Lemma 2.14.42** (Hoeffding's inequality for sampling without replacement, p. 351), for
every population size `N` and sample size `n ≥ 1`, with the population in `[a, b]`, `a < b`:
for every `t ≥ 0`, `P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/(b − a)²)`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffding (c : Fin N → ℝ)
    (ι : Fin n ↪ Fin N) (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (hc : ∀ i, a ≤ c i ∧ c i ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin N)) ≤
      2 * exp (-(2 * n * t ^ 2) / (b - a) ^ 2) :=
  card_div_card_perm_le_of_le
    ((card_abs_permSampleMean_sub_popMean_gt_le_hoeffding c ι hn hab hc ht).trans_eq
      (by ring))

/-- The population lies between its minimum and maximum. -/
theorem mem_Icc_inf'_sup' (c : Fin N → ℝ) (h : (univ : Finset (Fin N)).Nonempty) (i : Fin N) :
    univ.inf' h c ≤ c i ∧ c i ≤ univ.sup' h c :=
  ⟨Finset.inf'_le c (mem_univ i), Finset.le_sup' c (mem_univ i)⟩

/-- The population mean lies between the minimum and the maximum. -/
theorem popMean_mem_Icc_inf'_sup' (c : Fin N → ℝ) (h : (univ : Finset (Fin N)).Nonempty) :
    univ.inf' h c ≤ popMean c ∧ popMean c ≤ univ.sup' h c := by
  have hN : 0 < N := by simpa using h.card_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : (N : ℝ) * univ.inf' h c ≤ ∑ i, c i := by
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) => (mem_Icc_inf'_sup' c h i).1
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hs2 : ∑ i, c i ≤ (N : ℝ) * univ.sup' h c := by
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) => (mem_Icc_inf'_sup' c h i).2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  constructor
  · rw [popMean, le_div_iff₀ hN']; linarith
  · rw [popMean, div_le_iff₀ hN']; linarith

/-- Every deviation from the population mean is at most the range `Δ_N`. -/
theorem abs_sub_popMean_le_popRange (c : Fin N → ℝ) (i : Fin N) :
    |c i - popMean c| ≤ popRange c := by
  have h : (univ : Finset (Fin N)).Nonempty := ⟨i, mem_univ i⟩
  rw [popRange]
  simp only [h, ↓reduceDIte]
  rw [abs_le]
  have h1 := mem_Icc_inf'_sup' c h i
  have h2 := popMean_mem_Icc_inf'_sup' c h
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A proportion of permutations is at most `1`. -/
theorem card_filter_div_card_perm_le_one (p : Equiv.Perm (Fin N) → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) / Fintype.card (Equiv.Perm (Fin N)) ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- **Lemma 2.14.42** (Hoeffding, p. 351) in the book's form: for every population
`c₁, …, c_N` with range `Δ_N`, every sample size `n ≥ 1` and every `t ≥ 0`,
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−2nt²/Δ_N²)`. (If `Δ_N = 0` the right side is `2` under Lean's
convention `x/0 = 0`.) -/
theorem card_abs_permSampleMean_sub_popMean_gt_div_le_popRange (c : Fin N → ℝ)
    (ι : Fin n ↪ Fin N) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin N)) ≤
      2 * exp (-(2 * n * t ^ 2) / popRange c ^ 2) := by
  classical
  have hN : 0 < N := lt_of_lt_of_le hn (by simpa using Fintype.card_le_of_embedding ι)
  have h : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  have hR : popRange c = univ.sup' h c - univ.inf' h c := by
    rw [popRange]; simp only [h, ↓reduceDIte]
  rcases (sub_nonneg.2 ((mem_Icc_inf'_sup' c h ⟨0, hN⟩).1.trans
    (mem_Icc_inf'_sup' c h ⟨0, hN⟩).2)).eq_or_lt with h0 | hpos
  · rw [hR, ← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, exp_zero,
      mul_one]
    exact (card_filter_div_card_perm_le_one _).trans (by norm_num)
  · rw [hR]
    exact card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffding c ι hn (sub_pos.1 hpos)
      (mem_Icc_inf'_sup' c h) ht

/-! ### The Hoeffding–Bernstein inequality -/

/-- `2 · 3ᵏ ≤ (k + 2)!`. -/
theorem two_mul_three_pow_le_factorial_add_two (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    nlinarith

/-- The Bernstein bound for the exponential: if `|y| ≤ u < 3`, then
`e^y − 1 − y ≤ y²/(2(1 − u/3))`. -/
theorem exp_sub_one_sub_le_of_abs_le {y u : ℝ} (hy : |y| ≤ u) (hu : u < 3) :
    exp y - 1 - y ≤ y ^ 2 / (2 * (1 - u / 3)) := by
  set x := |y| with hx
  have hx0 : 0 ≤ x := abs_nonneg y
  have hx3 : x / 3 < 1 := by rw [div_lt_one (by norm_num)]; linarith
  have hS := hasSum_exp_sub_one_sub x
  have hG := (hasSum_geometric_of_lt_one (div_nonneg hx0 (by norm_num)) hx3).mul_left
    (x ^ 2 / 2)
  have hle : exp x - 1 - x ≤ x ^ 2 / 2 * (1 - x / 3)⁻¹ := by
    refine hasSum_le (fun k => ?_) hS hG
    have hf : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial_add_two k
    have hpos : (0 : ℝ) < 2 * 3 ^ k := by positivity
    rw [div_pow, pow_add, show x ^ 2 / 2 * (x ^ k / 3 ^ k) = x ^ k * x ^ 2 / (2 * 3 ^ k) by
      field_simp]
    exact div_le_div_of_nonneg_left (by positivity) hpos hf
  have h1 := exp_sub_one_sub_le_abs y
  have hsq : x ^ 2 = y ^ 2 := sq_abs y
  have hden : 0 < 1 - u / 3 := by linarith
  have hden' : 1 - u / 3 ≤ 1 - x / 3 := by linarith
  calc exp y - 1 - y ≤ exp x - 1 - x := h1
    _ ≤ x ^ 2 / 2 * (1 - x / 3)⁻¹ := hle
    _ = y ^ 2 / (2 * (1 - x / 3)) := by rw [hsq]; field_simp
    _ ≤ y ^ 2 / (2 * (1 - u / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)

/-- Bernstein's bound for a finite uniform distribution: if `∑ᵢ dᵢ = 0`, `|dᵢ| ≤ D`,
`∑ᵢ dᵢ² ≤ N v`, `l ≥ 0` and `lD < 3`, then `∑ᵢ e^{l dᵢ} ≤ N exp(l² v/(2(1 − lD/3)))`. -/
theorem sum_exp_le_of_sum_eq_zero (d : Fin N → ℝ) (hd : ∑ i, d i = 0) {D v l : ℝ}
    (hD : ∀ i, |d i| ≤ D) (hv : ∑ i, d i ^ 2 ≤ N * v) (hl : 0 ≤ l) (hlD : l * D < 3) :
    ∑ i, exp (l * d i) ≤ N * exp (l ^ 2 * v / (2 * (1 - l * D / 3))) := by
  have hden : 0 < 2 * (1 - l * D / 3) := by linarith
  have hpt : ∀ i, exp (l * d i) ≤ 1 + l * d i + l ^ 2 * d i ^ 2 / (2 * (1 - l * D / 3)) := by
    intro i
    have h := exp_sub_one_sub_le_of_abs_le (y := l * d i) (u := l * D)
      (by rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (hD i) hl) hlD
    rw [mul_pow] at h
    linarith
  have hsum : ∑ i, exp (l * d i) ≤
      N + l ^ 2 * (∑ i, d i ^ 2) / (2 * (1 - l * D / 3)) := by
    calc ∑ i, exp (l * d i)
        ≤ ∑ i, (1 + l * d i + l ^ 2 * d i ^ 2 / (2 * (1 - l * D / 3))) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = N + l * (∑ i, d i) + l ^ 2 * (∑ i, d i ^ 2) / (2 * (1 - l * D / 3)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.mul_sum]
      _ = _ := by rw [hd]; ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ∑ i, exp (l * d i) ≤ N + l ^ 2 * (∑ i, d i ^ 2) / (2 * (1 - l * D / 3)) := hsum
    _ ≤ N + l ^ 2 * (N * v) / (2 * (1 - l * D / 3)) := by
        gcongr
    _ = N * (1 + l ^ 2 * v / (2 * (1 - l * D / 3))) := by ring
    _ ≤ N * exp (l ^ 2 * v / (2 * (1 - l * D / 3))) := by
        gcongr
        linarith [Real.add_one_le_exp (l ^ 2 * v / (2 * (1 - l * D / 3)))]

/-- Chernoff's bound for a count: for `s ≥ 0`, `#{σ : X(σ) > t} ≤ e^{−st} ∑_σ e^{s X(σ)}`. -/
theorem card_gt_le_exp_mul_sum_exp {α : Type*} [Fintype α] (X : α → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) :
    ((univ.filter fun σ => t < X σ).card : ℝ) ≤ exp (-(s * t)) * ∑ σ, exp (s * X σ) := by
  classical
  set B := univ.filter fun σ => t < X σ
  have hB : (B.card : ℝ) * exp (s * t) ≤ ∑ σ, exp (s * X σ) := by
    calc (B.card : ℝ) * exp (s * t) = ∑ _σ ∈ B, exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B, exp (s * X σ) :=
          Finset.sum_le_sum fun σ hσ => exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (Finset.mem_filter.1 hσ).2.le hs)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (exp_pos _).le
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
  exact hB

/-- The upper tail of the Hoeffding–Bernstein inequality without replacement, as a count: if
`|cᵢ − c̄_N| ≤ D` for all `i`, `σ_N² ≤ v` with `v > 0`, `n ≥ 1` and `t ≥ 0`, then
`#{σ : Ūₙ − c̄_N > t} ≤ N! exp(−nt²/(2v + 2tD/3))`. -/
theorem card_permSampleMean_sub_popMean_gt_le_bernstein (c : Fin N → ℝ) (ι : Fin n ↪ Fin N)
    (hn : 0 < n) {D v : ℝ} (hD : ∀ i, |c i - popMean c| ≤ D) (hv0 : 0 < v)
    (hv : popVar c ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < permSampleMean c ι σ - popMean c).card : ℝ) ≤
      N.factorial * exp (-(n * t ^ 2) / (2 * v + 2 * t * D / 3)) := by
  have hN : 0 < N := lt_of_lt_of_le hn (by simpa using Fintype.card_le_of_embedding ι)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, hN⟩)
  set w := v + t * D / 3 with hw
  have hw0 : 0 < w := by have : 0 ≤ t * D / 3 := by positivity
                         linarith
  set l := t / w with hl
  have hl0 : 0 ≤ l := div_nonneg ht hw0.le
  have hlD : l * D < 3 := by
    rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hw0, hw]; nlinarith
  -- the population deviations
  set d : Fin N → ℝ := fun i => c i - popMean c with hd
  have hd0 : ∑ i, d i = 0 := by
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, popMean]
    field_simp; ring
  have hdv : ∑ i, d i ^ 2 ≤ N * v := by
    have : popVar c = (∑ i, d i ^ 2) / N := rfl
    rw [this, div_le_iff₀ hN'] at hv
    linarith
  have hone := sum_exp_le_of_sum_eq_zero d hd0 hD hdv hl0 hlD
  -- with replacement, then without
  set s := n * l with hs
  have hs0 : 0 ≤ s := by positivity
  have hsn : s / n = l := by rw [hs]; field_simp
  have hcomp := pow_mul_sum_exp_permSampleMean_le c ι hn s
  rw [hsn] at hcomp
  have hpow : (∑ i, exp (l * (c i - popMean c))) ^ n ≤
      (N : ℝ) ^ n * exp (n * (l ^ 2 * v / (2 * (1 - l * D / 3)))) := by
    calc (∑ i, exp (l * (c i - popMean c))) ^ n
        ≤ (N * exp (l ^ 2 * v / (2 * (1 - l * D / 3)))) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (exp_pos _).le) hone n
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]
  have hpos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  have hf : (0 : ℝ) ≤ N.factorial := by positivity
  have hL : ∑ σ : Equiv.Perm (Fin N), exp (s * (permSampleMean c ι σ - popMean c)) ≤
      N.factorial * exp (n * (l ^ 2 * v / (2 * (1 - l * D / 3)))) := by
    have := hcomp.trans (mul_le_mul_of_nonneg_left hpow hf)
    rw [show (N.factorial : ℝ) * ((N : ℝ) ^ n * exp (n * (l ^ 2 * v / (2 * (1 - l * D / 3)))))
      = (N : ℝ) ^ n * (N.factorial * exp (n * (l ^ 2 * v / (2 * (1 - l * D / 3))))) by ring]
      at this
    exact le_of_mul_le_mul_left this hpos
  have hch := card_gt_le_exp_mul_sum_exp (fun σ => permSampleMean c ι σ - popMean c) hs0 t
  refine hch.trans ?_
  calc exp (-(s * t)) * ∑ σ : Equiv.Perm (Fin N), exp (s * (permSampleMean c ι σ - popMean c))
      ≤ exp (-(s * t)) * (N.factorial * exp (n * (l ^ 2 * v / (2 * (1 - l * D / 3))))) :=
        mul_le_mul_of_nonneg_left hL (exp_pos _).le
    _ = N.factorial * exp (-(s * t) + n * (l ^ 2 * v / (2 * (1 - l * D / 3)))) := by
        rw [Real.exp_add]; ring
    _ = _ := by
        congr 2
        have h3 : 1 - l * D / 3 = v / w := by rw [hl, hw]; field_simp; ring
        rw [h3, hs, hl]
        have hv' : v ≠ 0 := hv0.ne'
        have hw' : w ≠ 0 := hw0.ne'
        rw [show 2 * v + 2 * t * D / 3 = 2 * w by rw [hw]; ring]
        field_simp
        ring

/-- The **Hoeffding–Bernstein inequality** without replacement (Lemma 2.14.42, third
inequality, p. 351), as a count, with a variance bound `v ≥ σ_N²`, `v > 0`, and a deviation bound
`D ≥ |cᵢ − c̄_N|`: for `n ≥ 1` and `t ≥ 0`,
`#{σ : |Ūₙ − c̄_N| > t} ≤ 2 N! exp(−nt²/(2v + 2tD/3))`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_le_bernstein (c : Fin N → ℝ)
    (ι : Fin n ↪ Fin N) (hn : 0 < n) {D v : ℝ} (hD : ∀ i, |c i - popMean c| ≤ D)
    (hv0 : 0 < v) (hv : popVar c ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      2 * N.factorial * exp (-(n * t ^ 2) / (2 * v + 2 * t * D / 3)) := by
  classical
  have h1 := card_permSampleMean_sub_popMean_gt_le_bernstein c ι hn hD hv0 hv ht
  have hD' : ∀ i, |(fun i => -c i) i - popMean (fun i => -c i)| ≤ D := by
    intro i
    rw [popMean_neg, show -c i - -popMean c = -(c i - popMean c) by ring, abs_neg]
    exact hD i
  have h2 := card_permSampleMean_sub_popMean_gt_le_bernstein (fun i => -c i) ι hn hD' hv0
    (by rw [popVar_neg]; exact hv) ht
  simp only [permSampleMean_neg, popMean_neg] at h2
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin N) =>
      t < |permSampleMean c ι σ - popMean c|) ⊆
      (univ.filter fun σ => t < permSampleMean c ι σ - popMean c) ∪
        (univ.filter fun σ => t < -permSampleMean c ι σ - -popMean c) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    rcases lt_abs.1 hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (univ.filter fun σ : Equiv.Perm (Fin N) =>
    t < permSampleMean c ι σ - popMean c)
    (univ.filter fun σ => t < -permSampleMean c ι σ - -popMean c)
  have : ((univ.filter fun σ : Equiv.Perm (Fin N) =>
      t < |permSampleMean c ι σ - popMean c|).card : ℝ) ≤
      ((univ.filter fun σ : Equiv.Perm (Fin N) =>
          t < permSampleMean c ι σ - popMean c).card : ℝ) +
        ((univ.filter fun σ : Equiv.Perm (Fin N) =>
          t < -permSampleMean c ι σ - -popMean c).card : ℝ) := by
    exact_mod_cast hc1.trans hc2
  linarith

/-- **Lemma 2.14.42** (Hoeffding–Bernstein, p. 351) in the book's form: for every population
`c₁, …, c_N` with variance `σ_N²` and range `Δ_N`, every sample size `n ≥ 1` and every `t > 0`,
`P(|Ūₙ − c̄_N| > t) ≤ 2 exp(−nt²/(2σ_N² + tΔ_N))`. -/
theorem card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffdingBernstein (c : Fin N → ℝ)
    (ι : Fin n ↪ Fin N) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin N)) ≤
      2 * exp (-(n * t ^ 2) / (2 * popVar c + t * popRange c)) := by
  classical
  rcases (popVar_nonneg c).eq_or_lt with hV0 | hV0
  · have hempty : (univ.filter fun σ : Equiv.Perm (Fin N) =>
        t < |permSampleMean c ι σ - popMean c|) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun σ _ => ?_
      rw [permSampleMean_eq_popMean_of_popVar_eq_zero c ι hn hV0.symm σ, sub_self, abs_zero]
      exact not_lt.2 ht.le
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have h := card_div_card_perm_le_of_le
    (card_abs_permSampleMean_sub_popMean_gt_le_bernstein c ι hn
      (abs_sub_popMean_le_popRange c) hV0 le_rfl ht.le)
  refine h.trans ?_
  have hN : 0 < N := lt_of_lt_of_le hn (by simpa using Fintype.card_le_of_embedding ι)
  have hR0 : 0 ≤ popRange c := (abs_nonneg _).trans (abs_sub_popMean_le_popRange c ⟨0, hN⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [mul_nonneg ht.le hR0]

/-! ### Non-vacuity -/

/-- Non-vacuity of Hoeffding's inequality without replacement for a population size that is not
a multiple of the sample size: `N = 5`, `n = 2`, `c = (0, 0, 0, 1, 1)` in `[0, 1]`, `t = 1/2`;
the bound `2e^{−1}` is below `1`. -/
example (ι : Fin 2 ↪ Fin 5) :
    ((univ.filter fun σ : Equiv.Perm (Fin 5) =>
        (1 / 2 : ℝ) < |permSampleMean (![0, 0, 0, 1, 1] : Fin 5 → ℝ) ι σ -
          popMean (![0, 0, 0, 1, 1] : Fin 5 → ℝ)|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin 5)) ≤ 2 * exp (-1) ∧ 2 * exp (-1) < 1 := by
  constructor
  · have h := card_abs_permSampleMean_sub_popMean_gt_div_le_hoeffding
      (![0, 0, 0, 1, 1] : Fin 5 → ℝ) ι (by norm_num) (a := 0) (b := 1)
      (by norm_num) (fun i => by fin_cases i <;> simp) (t := 1 / 2) (by norm_num)
    convert h using 3
    norm_num
  · have h := Real.exp_one_gt_d9
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 1)]
    linarith

/-- Non-vacuity of the Hoeffding–Bernstein inequality without replacement, with a nonempty
event: `N = 10`, `n = 2`, `c` = eight `0`s and two `1`s (mean `1/5`, variance `4/25`, deviations
at most `4/5`), `t = 7/10`. The event `|Ū₂ − c̄| > 7/10` is the draw of both `1`s, of probability
`1/45`; the bound `2 exp(−147/104) ≈ 0.49` is below `1`. -/
example (ι : Fin 2 ↪ Fin 10) :
    ((univ.filter fun σ : Equiv.Perm (Fin 10) =>
        (7 / 10 : ℝ) < |permSampleMean (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 10 → ℝ) ι σ -
          popMean (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 10 → ℝ)|).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin 10)) ≤ 2 * exp (-(147 / 104)) ∧
      2 * exp (-(147 / 104) : ℝ) < 1 := by
  have hmean : popMean (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 10 → ℝ) = 1 / 5 := by
    simp [popMean, Fin.sum_univ_succ]; norm_num
  have hvar : popVar (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 10 → ℝ) = 4 / 25 := by
    simp [popVar, hmean, Fin.sum_univ_succ]; norm_num
  constructor
  · have h := card_div_card_perm_le_of_le (card_abs_permSampleMean_sub_popMean_gt_le_bernstein
      (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 10 → ℝ) ι (by norm_num) (D := 4 / 5) (v := 4 / 25)
      (fun i => by rw [hmean]; fin_cases i <;> norm_num [abs_le])
      (by norm_num) (by rw [hvar]) (t := 7 / 10) (by norm_num))
    convert h using 4
    norm_num
  · have h := Real.exp_one_gt_d9
    have h2 : exp 1 ≤ exp (147 / 104) := exp_le_exp.2 (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith

end EmpiricalProcess.SamplingWithoutReplacement
