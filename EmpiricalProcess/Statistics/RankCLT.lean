/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrap

/-!
# The rank central limit theorem

van der Vaart and Wellner (2023), Proposition A.5.3 (p. 627), the "if" direction: for score
arrays `a, b ∈ ℝᴺ` and a uniformly distributed permutation `σ` of `{1, …, N}`, the linear rank
statistic `S = ∑ᵢ aᵢ b_{σ i}`, standardized by its standard deviation, is asymptotically
standard normal under a Lindeberg-type condition. The book cites the result from Hájek (1961)
without proof; the library's exchangeable bootstrap results take it as the hypothesis
`RankCLT`, which this file proves (`rankCLT`).

## Setting and notation

The scores are centered, `∑ aᵢ = ∑ bᵢ = 0` (general scores reduce to this case; see the
docstring of `RankCLT`), `A² = ∑ a²`, `B² = ∑ b²`. `rankCharFun a b t = N!⁻¹ ∑_σ e^{i t Sσ}` is
the characteristic function of `S` and `rankLindebergRatio a b ε` is the Lindeberg ratio
`L(ε) = ∑_{(i,j) : √N |aᵢ bⱼ| > ε A B} aᵢ² bⱼ² / (A² B²)` of Proposition A.5.3.

## Main results

* `stein_rankStat`: Stein's identity for the exchangeable pair `(σ, σ ∘ (I J))`, `(I, J)` a
  uniformly chosen pair of positions: `4 N E[S f(S)] = E ∑ᵢ ∑ⱼ Dᵢⱼ (f(S) − f(S − Dᵢⱼ))`, where
  `Dᵢⱼ = (aᵢ − aⱼ)(b_{σ i} − b_{σ j})` is the change of `S` under the transposition (`∑ᵢ ∑ⱼ`
  over all ordered pairs).
* `norm_rankCharFun_sub_exp_le`: **a quantitative rank central limit theorem**: for `N ≥ 2`,
  `A, B > 0`, `η ∈ ℝ` and `δ ≥ 0`,
  `|E e^{i t √(N−1) S/(A B)} − e^{−t²/2}| ≤
  |t| (|t| (L(η) + √(η² + 1/(N − 1))/2 + 2/N) + 2 t² δ + 32 |t| L(δ/4))`.
* `tendsto_rankCharFun_of_lindeberg`: **Proposition A.5.3, "if" direction**, along any filter.
* `rankCLT`: the hypothesis `RankCLT` holds.
* `tendsto_rankCharFun_twoSampleSigns`: non-vacuity, for the two-sample sign scores
  `(1, …, 1, −1, …, −1)`.

## Proof

The proof is Stein's method of exchangeable pairs (Stein (1986), *Approximate Computation of
Expectations*, IMS Lecture Notes 7), applied to characteristic functions and carried out on
finite sums over permutations; it does not follow Hájek's coupling with independent sums.
Normalize `A² B² = N − 1`, so that `E S² = 1`, and let `φ(t) = E e^{itS}`.

1. *Stein's identity* (`stein_rankStat`) with `f(x) = e^{itx}` and
   `1 − e^{−ix} = ix − (e^{−ix} − 1 + ix)` gives
   `4N (φ'(t) + t φ(t)) = E e^{itS} (−t (∑ D² − 4N) − i ∑ D (e^{−itD} − 1 + itD))`
   (`norm_deriv_add_mul_rankCharFun_le`).
2. *Conditional variance*: `∑ᵢ ∑ⱼ D² = 2N Q + 2(N − 1) + 4 S²` with `Q = ∑ᵢ aᵢ² b_{σ i}²`
   (`sum_sum_rankSwapDiff_sq`), and `E|Q − (N−1)/N| ≤ 2 Γ(η)/N + √(η² + 1/(N − 1))` by a weak
   law for combinatorial sums with the Lindeberg truncation at `|aᵢ bₖ| ≤ η`
   (`avg_perm_abs_sum_comp_sub_le`, whose second-moment bound needs only nonnegative entries);
   `Γ(η) = ∑ᵢ ∑ₖ aᵢ² bₖ² 1{|aᵢ bₖ| > η}` (`rankLindSum`).
3. *Remainder*: `|D| |e^{−itD} − 1 + itD| ≤ 2 t² δ D² + 2|t| D² 1{|D| > δ}` and
   `D² 1{|D| > δ}` is bounded by the Lindeberg terms of its four products `aᵢ b_{σ j}`
   (`sq_ite_four_le`), so `E ∑ |D| |…| ≤ 8 N t² δ + 128 |t| Γ(δ/4)`.
4. *Comparison*: `ψ(t) = φ(t) e^{t²/2}` has `ψ' = e^{t²/2} (φ' + t φ)`; the mean value
   inequality gives `|φ(t) − e^{−t²/2}| ≤ |t| sup_{|s| ≤ |t|} |φ'(s) + s φ(s)|`
   (`norm_sub_exp_neg_sq_le_of_deriv`).

## Deviations from the book

* The Noether conditions `maxᵢ aᵢ²/A² → 0` and `maxⱼ bⱼ²/B² → 0` of Proposition A.5.3 are not
  assumed (they are implied by the Lindeberg condition): the Lindeberg condition alone
  suffices, as in Motoo (1957), "On the Hoeffding's
  combinatorial central limit theorem", Ann. Inst. Statist. Math. 8, 145–154. `rankCLT`
  therefore does not use those hypotheses of `RankCLT`.
* The theorem holds along any filter, for arrays that are centered and nondegenerate only
  eventually, and comes with the explicit error bound `norm_rankCharFun_sub_exp_le`.
* Only the "if" direction is proved, for centered scores and in characteristic-function form
  (convergence in distribution follows by Lévy's continuity theorem). The book's form (general
  scores, standardization by `E S` and `σ(S)`, weak convergence of the law) is
  `tendsto_rankStdLaw_of_lindeberg` in `Statistics/RankCLTDistributionFunction.lean`. The "only if"
  direction is `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw` in
  `Statistics/RankCLTConverse.lean`.
-/

namespace EmpiricalProcess

open Filter Topology

section RankAlgebra

variable {N : ℕ}

/-- `∑ᵢ fᵢ (N gᵢ) = N ∑ᵢ fᵢ gᵢ`. -/
theorem sum_mul_natCast_mul (f g : Fin N → ℝ) :
    ∑ i, f i * ((N : ℝ) * g i) = N * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The linear rank statistic `∑ᵢ aᵢ b_{σ i}`. -/
noncomputable def rankStat (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i, a i * b (σ i)

/-- The change `(aᵢ − aⱼ)(b_{σ i} − b_{σ j})` of the rank statistic under the transposition of
`i` and `j`. -/
noncomputable def rankSwapDiff (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i j : Fin N) : ℝ :=
  (a i - a j) * (b (σ i) - b (σ j))

/-- Transposing `i` and `j` changes the rank statistic by `−(aᵢ − aⱼ)(b_{σ i} − b_{σ j})`. -/
theorem rankStat_mul_swap (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    rankStat a b (σ * Equiv.swap i j) = rankStat a b σ - rankSwapDiff a b σ i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
    simp [rankSwapDiff]
  have h : rankStat a b (σ * Equiv.swap i j) - rankStat a b σ =
      ∑ k, a k * (b (σ (Equiv.swap i j k)) - b (σ k)) := by
    simp only [rankStat, Equiv.Perm.mul_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [Fintype.sum_eq_add i j hij] at h
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    simp only [rankSwapDiff]
    linear_combination h
  · rintro k ⟨hki, hkj⟩
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self, mul_zero]

/-- The transposition reverses the sign of `rankSwapDiff`. -/
theorem rankSwapDiff_mul_swap (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    rankSwapDiff a b (σ * Equiv.swap i j) i j = -rankSwapDiff a b σ i j := by
  simp only [rankSwapDiff, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- `∑ᵢ ∑ⱼ (xᵢ − xⱼ)(yᵢ − yⱼ) = 2 N ∑ᵢ xᵢ yᵢ` for centered `x`. -/
theorem sum_sum_sub_mul_sub {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (y : Fin N → ℝ)
    (hy : ∑ i, y i = 0) :
    ∑ i, ∑ j, (x i - x j) * (y i - y j) = 2 * N * ∑ i, x i * y i := by
  have h : ∀ i j, (x i - x j) * (y i - y j) =
      x i * y i + x j * y j - x i * y j - x j * y i := fun i j => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hx, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_mul_natCast_mul]
  ring

/-- `∑ᵢ ∑ⱼ (xᵢ − xⱼ)² (yᵢ − yⱼ)² = 2 N ∑ xᵢ² yᵢ² + 2 ∑ x² ∑ y² + 4 (∑ xᵢ yᵢ)²` for centered
`x` and `y`. -/
theorem sum_sum_sub_mul_sub_sq {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (y : Fin N → ℝ)
    (hy : ∑ i, y i = 0) :
    ∑ i, ∑ j, ((x i - x j) * (y i - y j)) ^ 2 =
      2 * N * ∑ i, x i ^ 2 * y i ^ 2 + 2 * (∑ i, x i ^ 2) * (∑ i, y i ^ 2) +
        4 * (∑ i, x i * y i) ^ 2 := by
  have h : ∀ i j, ((x i - x j) * (y i - y j)) ^ 2 =
      x i ^ 2 * y i ^ 2 + x j ^ 2 * y j ^ 2 + x i ^ 2 * y j ^ 2 + y i ^ 2 * x j ^ 2 +
        4 * (x i * y i) * (x j * y j) - 2 * (x i ^ 2 * y i) * y j - 2 * y i * (x j ^ 2 * y j) -
        2 * (x i * y i ^ 2) * x j - 2 * x i * (x j * y j ^ 2) := fun i j => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hx, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_mul_natCast_mul]
  ring

end RankAlgebra

section PermAverage

variable {N : ℕ}

/-- `∑_τ g(τ i) = (N!/N) ∑ₖ gₖ`: a uniform permutation maps each position to a uniform
position. -/
theorem sum_perm_comp_eq (g : Fin N → ℝ) (i : Fin N) :
    ∑ τ : Equiv.Perm (Fin N), g (τ i) = (N.factorial : ℝ) / N * ∑ k, g k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have hinv : ∀ i' : Fin N, ∑ τ : Equiv.Perm (Fin N), g (τ i') =
      ∑ τ : Equiv.Perm (Fin N), g (τ i) := by
    intro i'
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i' i)) (fun τ => g (τ i'))]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have htot : ∑ i' : Fin N, ∑ τ : Equiv.Perm (Fin N), g (τ i') = N.factorial * ∑ k, g k := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun τ _ => Equiv.sum_comp τ g, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (N : ℝ) * ∑ τ : Equiv.Perm (Fin N), g (τ i) = N.factorial * ∑ k, g k := by
    rw [← htot, Finset.sum_congr rfl fun i' _ => hinv i', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  field_simp
  linarith

/-- `∑_τ ∑ᵢ q(i, τ i) = (N!/N) ∑ᵢ ∑ₖ q(i, k)`. -/
theorem sum_perm_sum_comp_eq (q : Fin N → Fin N → ℝ) :
    ∑ τ : Equiv.Perm (Fin N), ∑ i, q i (τ i) = (N.factorial : ℝ) / N * ∑ i, ∑ k, q i k := by
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => sum_perm_comp_eq (q i) i

/-- For `i ≠ j` and nonnegative `f`, `g`:
`∑_τ f(τ i) g(τ j) ≤ N! (∑ f)(∑ g)/(N (N − 1))`. -/
theorem sum_perm_mul_comp_le_of_ne {f g : Fin N → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    {i j : Fin N} (hij : i ≠ j) :
    ∑ τ : Equiv.Perm (Fin N), f (τ i) * g (τ j) ≤
      (N.factorial : ℝ) / N * (∑ k, f k) * (∑ k, g k) / (N - 1) := by
  have hN2 : 2 ≤ N := by
    have := Fin.pos i
    by_contra h
    have : N = 1 := by omega
    subst this
    exact hij (Subsingleton.elim i j)
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  set M : Fin N → ℝ := fun j' => ∑ τ : Equiv.Perm (Fin N), f (τ i) * g (τ j') with hM
  have hswap : ∀ j' : Fin N, j' ≠ i → M j' = M j := by
    intro j' hj'
    simp only [hM]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j j')) (fun τ => f (τ i) * g (τ j'))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hij hj'.symm]
  have htot : ∑ j', M j' = (N.factorial : ℝ) / N * (∑ k, f k) * (∑ k, g k) := by
    simp only [hM]
    rw [Finset.sum_comm]
    have : ∀ τ : Equiv.Perm (Fin N), ∑ j', f (τ i) * g (τ j') = f (τ i) * ∑ k, g k :=
      fun τ => by rw [← Finset.mul_sum, Equiv.sum_comp τ g]
    rw [Finset.sum_congr rfl fun τ _ => this τ, ← Finset.sum_mul, sum_perm_comp_eq f i]
  have hdiag : 0 ≤ M i := Finset.sum_nonneg fun τ _ => mul_nonneg (hf _) (hg _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j' hj' => hswap j' (Finset.ne_of_mem_erase hj'), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at htot
  change M j ≤ _
  rw [le_div_iff₀ hN1]
  nlinarith

end PermAverage

section Stein

open Complex

variable {N : ℕ}

/-- The exchangeable-pair identity for the transposition `σ ↦ σ (i j)`:
`∑_σ Dσ f(Sσ) = −∑_σ Dσ f(Sσ − Dσ)`, `D = rankSwapDiff`, `S = rankStat`. -/
theorem sum_perm_rankSwapDiff_mul (a b : Fin N → ℝ) (f : ℝ → ℂ) (i j : Fin N) :
    ∑ σ : Equiv.Perm (Fin N), (rankSwapDiff a b σ i j : ℂ) * f (rankStat a b σ) =
      -∑ σ : Equiv.Perm (Fin N), (rankSwapDiff a b σ i j : ℂ) *
        f (rankStat a b σ - rankSwapDiff a b σ i j) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
  simp only [Equiv.coe_mulRight, rankStat_mul_swap, rankSwapDiff_mul_swap, ofReal_neg,
    neg_mul, Finset.sum_neg_distrib]

/-- `∑ᵢ ∑ⱼ Dσ(i, j) = 2 N Sσ` for centered scores. -/
theorem sum_sum_rankSwapDiff {a b : Fin N → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j, rankSwapDiff a b σ i j = 2 * N * rankStat a b σ :=
  sum_sum_sub_mul_sub ha (fun i => b (σ i)) (by rw [Equiv.sum_comp σ b, hb])

/-- **Stein's identity for the rank statistic** (exchangeable pair given by a uniformly chosen
transposition): for centered scores and every `f : ℝ → ℂ`,
`4 N ∑_σ Sσ f(Sσ) = ∑_σ ∑ᵢ ∑ⱼ Dσ(i, j) (f(Sσ) − f(Sσ − Dσ(i, j)))`. -/
theorem stein_rankStat {a b : Fin N → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (f : ℝ → ℂ) :
    4 * (N : ℂ) * ∑ σ : Equiv.Perm (Fin N), (rankStat a b σ : ℂ) * f (rankStat a b σ) =
      ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (rankSwapDiff a b σ i j : ℂ) *
        (f (rankStat a b σ) - f (rankStat a b σ - rankSwapDiff a b σ i j)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (rankSwapDiff a b σ i j : ℂ) *
        f (rankStat a b σ - rankSwapDiff a b σ i j) =
      -∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (rankSwapDiff a b σ i j : ℂ) *
        f (rankStat a b σ) := by
    have swap3 : ∀ F : Equiv.Perm (Fin N) → Fin N → Fin N → ℂ,
        ∑ σ, ∑ i, ∑ j, F σ i j = ∑ i, ∑ j, ∑ σ, F σ i j := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [swap3, swap3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_perm_rankSwapDiff_mul, neg_neg]
  have h1 : ∀ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (rankSwapDiff a b σ i j : ℂ) *
      f (rankStat a b σ) = 2 * N * (rankStat a b σ : ℂ) * f (rankStat a b σ) := by
    intro σ
    simp only [← Finset.sum_mul]
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_sum_rankSwapDiff ha hb σ)
    push_cast at h
    rw [h]
  rw [h2, sub_neg_eq_add, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

end Stein

section CharFunODE

open Complex

variable {N : ℕ}

/-- `‖e^{−ix} − 1 + ix‖ ≤ 2|x|`. -/
theorem norm_cexp_neg_mul_I_sub_one_add_le_abs (x : ℝ) :
    ‖exp (-(x : ℂ) * I) - 1 + x * I‖ ≤ 2 * |x| := by
  have h1 : ‖exp (-(x : ℂ) * I) - 1‖ ≤ |x| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -x)
    rw [Real.norm_eq_abs, abs_neg] at h
    convert h using 3
    push_cast
    ring_nf
  calc ‖exp (-(x : ℂ) * I) - 1 + x * I‖ ≤ ‖exp (-(x : ℂ) * I) - 1‖ + ‖(x : ℂ) * I‖ :=
        norm_add_le _ _
    _ ≤ |x| + |x| := by
        gcongr
        simp
    _ = 2 * |x| := by ring

/-- `‖e^{−ix} − 1 + ix‖ ≤ 2 x²`. -/
theorem norm_cexp_neg_mul_I_sub_one_add_le_sq (x : ℝ) :
    ‖exp (-(x : ℂ) * I) - 1 + x * I‖ ≤ 2 * x ^ 2 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have hz : ‖-(x : ℂ) * I‖ = |x| := by simp
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -(x : ℂ) * I) (by rw [hz]; exact hx)
    rw [hz, sq_abs] at h
    have e : exp (-(x : ℂ) * I) - 1 + x * I = exp (-(x : ℂ) * I) - 1 - -(x : ℂ) * I := by
      ring
    rw [e]
    nlinarith [sq_nonneg x]
  · refine (norm_cexp_neg_mul_I_sub_one_add_le_abs x).trans ?_
    have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

/-- The pointwise Lindeberg split of the Stein remainder: for `δ ≥ 0`,
`|D| ‖e^{−itD} − 1 + itD‖ ≤ 2 t² δ D² + 2 |t| D² 1{|D| > δ}`. -/
theorem abs_mul_norm_cexp_rem_le {δ : ℝ} (hδ : 0 ≤ δ) (t D : ℝ) :
    |D| * ‖exp (-((t * D : ℝ) : ℂ) * I) - 1 + ((t * D : ℝ) : ℂ) * I‖ ≤
      2 * t ^ 2 * δ * D ^ 2 + 2 * |t| * (if δ < |D| then D ^ 2 else 0) := by
  by_cases h : δ < |D|
  · simp only [h, ite_true]
    have h1 := norm_cexp_neg_mul_I_sub_one_add_le_abs (t * D)
    rw [abs_mul] at h1
    have h2 : |D| * ‖exp (-((t * D : ℝ) : ℂ) * I) - 1 + ((t * D : ℝ) : ℂ) * I‖ ≤
        |D| * (2 * (|t| * |D|)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg D)
    have h3 : |D| * (2 * (|t| * |D|)) = 2 * |t| * D ^ 2 := by
      rw [← sq_abs D]; ring
    have h4 : 0 ≤ 2 * t ^ 2 * δ * D ^ 2 := by positivity
    linarith
  · simp only [h, ite_false]
    push Not at h
    have h1 := norm_cexp_neg_mul_I_sub_one_add_le_sq (t * D)
    have h2 : |D| * ‖exp (-((t * D : ℝ) : ℂ) * I) - 1 + ((t * D : ℝ) : ℂ) * I‖ ≤
        δ * (2 * (t * D) ^ 2) :=
      mul_le_mul h h1 (norm_nonneg _) hδ
    nlinarith [h2]

/-- The derivative of the characteristic function of the rank statistic. -/
theorem hasDerivAt_rankCharFun (a b : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (rankCharFun a b)
      ((N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (rankStat a b σ : ℂ) * I * exp (((t * rankStat a b σ : ℝ) : ℂ) * I)) t := by
  unfold rankCharFun
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun σ _ => ?_)
  have h1 : HasDerivAt (fun s : ℝ => ((s * rankStat a b σ : ℝ) : ℂ) * I)
      ((rankStat a b σ : ℂ) * I) t := by
    have := (((hasDerivAt_id t).mul_const (rankStat a b σ)).ofReal_comp).mul_const I
    simpa using this
  exact (h1.cexp).congr_deriv (by ring)

/-- **The Stein bound for the characteristic function**: for centered scores, `φ(t) =
rankCharFun a b t` satisfies
`4 N ‖φ'(t) + t φ(t)‖ ≤ N!⁻¹ ∑_σ (|t| |∑ᵢ ∑ⱼ Dσ(i,j)² − 4N| +
∑ᵢ ∑ⱼ |Dσ(i,j)| ‖e^{−itD} − 1 + itD‖)`, `D = rankSwapDiff`. -/
theorem norm_deriv_add_mul_rankCharFun_le {a b : Fin N → ℝ} (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (t : ℝ) :
    4 * N * ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (rankStat a b σ : ℂ) * I * exp (((t * rankStat a b σ : ℝ) : ℂ) * I) +
        t * rankCharFun a b t‖ ≤
      (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (|t| * |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N| +
          ∑ i, ∑ j, |rankSwapDiff a b σ i j| *
            ‖exp (-((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I) - 1 +
              ((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I‖) := by
  have hst := stein_rankStat ha hb (fun x => exp (((t * x : ℝ) : ℂ) * I))
  set S := rankStat a b with hS
  set D := rankSwapDiff a b with hD
  set r : ℝ → ℂ := fun x => exp (-(x : ℂ) * I) - 1 + x * I with hr
  have hpt : ∀ σ i j, (D σ i j : ℂ) * (exp (((t * S σ : ℝ) : ℂ) * I) -
      exp (((t * (S σ - D σ i j) : ℝ) : ℂ) * I)) =
      exp (((t * S σ : ℝ) : ℂ) * I) *
        ((t : ℂ) * I * ((D σ i j ^ 2 : ℝ) : ℂ) - (D σ i j : ℂ) * r (t * D σ i j)) := by
    intro σ i j
    have he : exp (((t * (S σ - D σ i j) : ℝ) : ℂ) * I) =
        exp (((t * S σ : ℝ) : ℂ) * I) * exp (-((t * D σ i j : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he, hr]
    simp only [ofReal_pow, ofReal_mul]
    ring
  simp only [hpt] at hst
  have hchar : rankCharFun a b t =
      (N.factorial : ℂ)⁻¹ * ∑ σ, exp (((t * S σ : ℝ) : ℂ) * I) := rfl
  have hsum : ∀ (e c : ℂ) (x y : Fin N → Fin N → ℂ),
      ∑ i, ∑ j, e * (c * x i j - y i j) = e * (c * ∑ i, ∑ j, x i j - ∑ i, ∑ j, y i j) := by
    intro e c x y
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have hid : (4 * N : ℂ) * ((N.factorial : ℂ)⁻¹ * ∑ σ, (S σ : ℂ) * I *
        exp (((t * S σ : ℝ) : ℂ) * I) + t * rankCharFun a b t) =
      (N.factorial : ℂ)⁻¹ * ∑ σ, exp (((t * S σ : ℝ) : ℂ) * I) *
        (-(t : ℂ) * ((∑ i, ∑ j, D σ i j ^ 2 - 4 * N : ℝ) : ℂ) -
          I * ∑ i, ∑ j, (D σ i j : ℂ) * r (t * D σ i j)) := by
    have h4 : (4 * N : ℂ) * ∑ σ, (S σ : ℂ) * I * exp (((t * S σ : ℝ) : ℂ) * I) =
        I * ∑ σ, ∑ i, ∑ j, exp (((t * S σ : ℝ) : ℂ) * I) *
          ((t : ℂ) * I * ((D σ i j ^ 2 : ℝ) : ℂ) - (D σ i j : ℂ) * r (t * D σ i j)) := by
      rw [← hst, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    have h5 : (4 * N : ℂ) * ((N.factorial : ℂ)⁻¹ * ∑ σ, (S σ : ℂ) * I *
        exp (((t * S σ : ℝ) : ℂ) * I) + t * rankCharFun a b t) =
        (N.factorial : ℂ)⁻¹ * ((4 * N : ℂ) * ∑ σ, (S σ : ℂ) * I *
          exp (((t * S σ : ℝ) : ℂ) * I) + ∑ σ, 4 * N * t * exp (((t * S σ : ℝ) : ℂ) * I)) := by
      rw [hchar, ← Finset.mul_sum]
      ring
    rw [h5, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsum]
    have hX : ((∑ i, ∑ j, D σ i j ^ 2 - 4 * N : ℝ) : ℂ) =
        ∑ i, ∑ j, ((D σ i j ^ 2 : ℝ) : ℂ) - 4 * N := by
      push_cast
      ring
    rw [hX]
    linear_combination (t * exp (((t * S σ : ℝ) : ℂ) * I) *
      ∑ i, ∑ j, ((D σ i j ^ 2 : ℝ) : ℂ)) * I_mul_I
  have hnorm : ‖(4 * N : ℂ)‖ = 4 * N := by
    rw [show (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← hnorm, ← norm_mul, hid, norm_mul, norm_inv, Complex.norm_natCast, hnorm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun σ _ => ?_)) (by positivity)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

end CharFunODE

section WeakLaw

variable {N : ℕ}

/-- `N!⁻¹ ∑_τ ∑ᵢ q(i, τ i) = N⁻¹ ∑ᵢ ∑ₖ q(i, k)`. -/
theorem avg_perm_sum_comp_eq (q : Fin N → Fin N → ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), ∑ i, q i (τ i) =
      (∑ i, ∑ k, q i k) / N := by
  rw [sum_perm_sum_comp_eq]
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  field_simp

/-- The second moment of a combinatorial sum with bounded nonnegative entries: if
`0 ≤ q ≤ c`, `m = N⁻¹ ∑ᵢ ∑ₖ q(i, k)` and `N ≥ 2`, then
`N!⁻¹ ∑_τ (∑ᵢ q(i, τ i))² ≤ c m + N m²/(N − 1)`. -/
theorem avg_perm_sq_sum_comp_le (hN : 2 ≤ N) {q : Fin N → Fin N → ℝ} {c : ℝ}
    (hq0 : ∀ i k, 0 ≤ q i k) (hqc : ∀ i k, q i k ≤ c) :
    (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), (∑ i, q i (τ i)) ^ 2 ≤
      c * ((∑ i, ∑ k, q i k) / N) + N * ((∑ i, ∑ k, q i k) / N) ^ 2 / (N - 1) := by
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set r : Fin N → ℝ := fun i => ∑ k, q i k with hr
  have hT : ∀ i j, ∑ τ : Equiv.Perm (Fin N), q i (τ i) * q j (τ j) ≤
      (if i = j then c * ∑ τ : Equiv.Perm (Fin N), q i (τ i) else 0) +
        (N.factorial : ℝ) / N * r i * r j / (N - 1) := by
    intro i j
    have h0 : 0 ≤ (N.factorial : ℝ) / N * r i * r j / (N - 1) := by
      have : 0 ≤ r i := Finset.sum_nonneg fun k _ => hq0 i k
      have : 0 ≤ r j := Finset.sum_nonneg fun k _ => hq0 j k
      positivity
    split_ifs with hij
    · subst hij
      refine le_add_of_le_of_nonneg ?_ h0
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun τ _ =>
        by rw [← sq, sq]; exact mul_le_mul_of_nonneg_right (hqc _ _) (hq0 _ _)
    · rw [zero_add]
      exact sum_perm_mul_comp_le_of_ne (hq0 i) (hq0 j) hij
  have hexp : ∑ τ : Equiv.Perm (Fin N), (∑ i, q i (τ i)) ^ 2 =
      ∑ i, ∑ j, ∑ τ : Equiv.Perm (Fin N), q i (τ i) * q j (τ j) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hbound : ∑ τ : Equiv.Perm (Fin N), (∑ i, q i (τ i)) ^ 2 ≤
      c * ((N.factorial : ℝ) / N * ∑ i, r i) +
        (N.factorial : ℝ) / N * (∑ i, r i) ^ 2 / (N - 1) := by
    rw [hexp]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hT i j).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e1 : ∑ i, ∑ τ : Equiv.Perm (Fin N), q i (τ i) = (N.factorial : ℝ) / N * ∑ i, r i := by
      rw [Finset.sum_comm]
      exact sum_perm_sum_comp_eq q
    rw [← Finset.mul_sum, e1]
    congr 1
    have hgen : ∀ (K L : ℝ) (u : Fin N → ℝ),
        ∑ x, ∑ y, K * u x * u y / L = K * (∑ i, u i) ^ 2 / L := by
      intro K L u
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    exact hgen _ _ r
  have hrsum : ∑ i, r i = ∑ i, ∑ k, q i k := rfl
  rw [hrsum] at hbound
  calc (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), (∑ i, q i (τ i)) ^ 2
      ≤ (N.factorial : ℝ)⁻¹ * (c * ((N.factorial : ℝ) / N * ∑ i, ∑ k, q i k) +
        (N.factorial : ℝ) / N * (∑ i, ∑ k, q i k) ^ 2 / (N - 1)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hf.le)
    _ = _ := by
        simp only [hr]
        field_simp

/-- **A weak law for combinatorial sums with a Lindeberg split**: let `q = q₁ + q₂` with
`0 ≤ q₁ ≤ c`, `q₂ ≥ 0`, `mₗ = N⁻¹ ∑ᵢ ∑ₖ qₗ(i, k)` and `N ≥ 2`. Then
`N!⁻¹ ∑_τ |∑ᵢ q(i, τ i) − m₁ − m₂| ≤ 2 m₂ + √(c m₁ + m₁²/(N − 1))`. -/
theorem avg_perm_abs_sum_comp_sub_le (hN : 2 ≤ N) {q₁ q₂ : Fin N → Fin N → ℝ} {c : ℝ}
    (hq0 : ∀ i k, 0 ≤ q₁ i k) (hqc : ∀ i k, q₁ i k ≤ c) (hq2 : ∀ i k, 0 ≤ q₂ i k) :
    (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N),
        |∑ i, (q₁ i (τ i) + q₂ i (τ i)) - ((∑ i, ∑ k, q₁ i k) / N + (∑ i, ∑ k, q₂ i k) / N)| ≤
      2 * ((∑ i, ∑ k, q₂ i k) / N) +
        √(c * ((∑ i, ∑ k, q₁ i k) / N) + ((∑ i, ∑ k, q₁ i k) / N) ^ 2 / (N - 1)) := by
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set m₁ := (∑ i, ∑ k, q₁ i k) / N with hm₁
  set m₂ := (∑ i, ∑ k, q₂ i k) / N with hm₂
  set Q₁ : Equiv.Perm (Fin N) → ℝ := fun τ => ∑ i, q₁ i (τ i) with hQ₁
  set Q₂ : Equiv.Perm (Fin N) → ℝ := fun τ => ∑ i, q₂ i (τ i) with hQ₂
  have hQ₂0 : ∀ τ, 0 ≤ Q₂ τ := fun τ => Finset.sum_nonneg fun i _ => hq2 _ _
  have hpt : ∀ τ : Equiv.Perm (Fin N), |∑ i, (q₁ i (τ i) + q₂ i (τ i)) - (m₁ + m₂)| ≤
      |Q₁ τ - m₁| + Q₂ τ + m₂ := by
    intro τ
    rw [Finset.sum_add_distrib]
    have h1 : |Q₁ τ + Q₂ τ - (m₁ + m₂)| ≤ |Q₁ τ - m₁| + |Q₂ τ - m₂| := by
      rw [show Q₁ τ + Q₂ τ - (m₁ + m₂) = (Q₁ τ - m₁) + (Q₂ τ - m₂) by ring]
      exact abs_add_le _ _
    have hm₂0 : 0 ≤ m₂ := div_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun k _ => hq2 i k) (Nat.cast_nonneg _)
    have h2 : |Q₂ τ - m₂| ≤ Q₂ τ + m₂ := by
      rw [abs_le]; constructor <;> linarith [hQ₂0 τ]
    exact h1.trans (by linarith)
  have hE1 : (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), Q₁ τ = m₁ :=
    avg_perm_sum_comp_eq q₁
  have hE2 : (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), Q₂ τ = m₂ :=
    avg_perm_sum_comp_eq q₂
  have hsq := avg_perm_sq_sum_comp_le hN hq0 hqc
  have hvar : (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), (Q₁ τ - m₁) ^ 2 ≤
      c * m₁ + m₁ ^ 2 / (N - 1) := by
    have he : (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), (Q₁ τ - m₁) ^ 2 =
        (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), Q₁ τ ^ 2 -
          2 * m₁ * ((N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), Q₁ τ) + m₁ ^ 2 := by
      have hc : (N.factorial : ℝ)⁻¹ * ∑ _τ : Equiv.Perm (Fin N), m₁ ^ 2 = m₁ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
      rw [← hc]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
        Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring
    rw [he, hE1]
    have : (N : ℝ) * m₁ ^ 2 / (N - 1) - m₁ ^ 2 = m₁ ^ 2 / (N - 1) := by
      field_simp
      ring
    linarith
  have hcs := sum_mul_abs_le_sqrt_sum_mul_sq (v := fun _ : Equiv.Perm (Fin N) =>
    (N.factorial : ℝ)⁻¹) (f := fun τ => Q₁ τ - m₁) (fun _ => inv_nonneg.2 hf.le) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hf.ne'])
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hcs
  calc (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N),
        |∑ i, (q₁ i (τ i) + q₂ i (τ i)) - (m₁ + m₂)|
      ≤ (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), (|Q₁ τ - m₁| + Q₂ τ + m₂) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hpt τ) (inv_nonneg.2 hf.le)
    _ = (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), |Q₁ τ - m₁| +
        (N.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin N), Q₂ τ + m₂ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ √(c * m₁ + m₁ ^ 2 / (N - 1)) + m₂ + m₂ := by
        rw [hE2]
        gcongr
        exact hcs.trans (Real.sqrt_le_sqrt hvar)
    _ = _ := by ring

end WeakLaw

section Moments

variable {N : ℕ}

/-- The Lindeberg sum `∑ᵢ ∑ₖ aᵢ² bₖ² 1{|aᵢ bₖ| > η}`. -/
noncomputable def rankLindSum (a b : Fin N → ℝ) (η : ℝ) : ℝ :=
  ∑ i, ∑ k, if η < |a i * b k| then a i ^ 2 * b k ^ 2 else 0

/-- The Lindeberg sum is nonnegative. -/
theorem rankLindSum_nonneg (a b : Fin N → ℝ) (η : ℝ) : 0 ≤ rankLindSum a b η :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

/-- The truncated square `x² 1{|x| > η}` is nonnegative. -/
theorem sq_ite_nonneg (η x : ℝ) : 0 ≤ if η < |x| then x ^ 2 else 0 := by
  split_ifs <;> positivity

/-- For four reals, `s² 1{|s| > δ} ≤ 16 ∑ x² 1{|x| > δ/4}`, `s = u − v − w + z`. -/
theorem sq_ite_four_le (δ u v w z : ℝ) :
    (if δ < |u - v - w + z| then (u - v - w + z) ^ 2 else 0) ≤
      16 * ((if δ / 4 < |u| then u ^ 2 else 0) + (if δ / 4 < |v| then v ^ 2 else 0) +
        (if δ / 4 < |w| then w ^ 2 else 0) + (if δ / 4 < |z| then z ^ 2 else 0)) := by
  have hu := sq_ite_nonneg (δ / 4) u
  have hv := sq_ite_nonneg (δ / 4) v
  have hw := sq_ite_nonneg (δ / 4) w
  have hz := sq_ite_nonneg (δ / 4) z
  by_cases h : δ < |u - v - w + z|
  swap
  · simp only [h, ↓reduceIte]
    linarith
  simp only [h, ↓reduceIte]
  set M := max (max |u| |v|) (max |w| |z|) with hM
  have hs : |u - v - w + z| ≤ 4 * M := by
    have h1 : |u - v - w + z| ≤ |u| + |v| + |w| + |z| := by
      have := abs_add_le (u - v - w) z
      have := abs_sub (u - v) w
      have := abs_sub u v
      linarith
    have : |u| ≤ M := le_max_of_le_left (le_max_left _ _)
    have : |v| ≤ M := le_max_of_le_left (le_max_right _ _)
    have : |w| ≤ M := le_max_of_le_right (le_max_left _ _)
    have : |z| ≤ M := le_max_of_le_right (le_max_right _ _)
    linarith
  have hM0 : δ / 4 < M := by linarith
  have hsq : (u - v - w + z) ^ 2 ≤ 16 * M ^ 2 := by
    rw [← sq_abs (u - v - w + z)]
    have : 0 ≤ |u - v - w + z| := abs_nonneg _
    nlinarith
  have key : ∀ x : ℝ, |x| = M → (if δ / 4 < |x| then x ^ 2 else 0) = M ^ 2 := by
    intro x hx
    have hx' : δ / 4 < |x| := hx ▸ hM0
    simp only [hx', ↓reduceIte]
    rw [← sq_abs, hx]
  rcases max_choice (max |u| |v|) (max |w| |z|) with h1 | h1 <;>
    [rcases max_choice |u| |v| with h2 | h2; rcases max_choice |w| |z| with h2 | h2]
  · rw [key u (by rw [hM, h1, h2])]; linarith
  · rw [key v (by rw [hM, h1, h2])]; linarith
  · rw [key w (by rw [hM, h1, h2])]; linarith
  · rw [key z (by rw [hM, h1, h2])]; linarith

/-- `∑_σ ∑ᵢ ∑ⱼ G(i, σ i) = N! ∑ᵢ ∑ₖ G(i, k)`. -/
theorem sum_perm_sum_sum_comp_diag (G : Fin N → Fin N → ℝ) :
    ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ _j : Fin N, G i (σ i) =
      N.factorial * ∑ i, ∑ k, G i k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ σ : Equiv.Perm (Fin N), ∑ i, (N : ℝ) * G i (σ i)
      = N * ∑ σ : Equiv.Perm (Fin N), ∑ i, G i (σ i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
    _ = _ := by
        rw [sum_perm_sum_comp_eq]
        field_simp

/-- `∑_σ ∑ᵢ ∑ⱼ G(i, σ j) = N! ∑ᵢ ∑ₖ G(i, k)`. -/
theorem sum_perm_sum_sum_comp_off (G : Fin N → Fin N → ℝ) :
    ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, G i (σ j) = N.factorial * ∑ i, ∑ k, G i k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => sum_perm_comp_eq (G i) j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `∑ᵢ ∑ⱼ Dσ(i, j)² = 2 N ∑ᵢ aᵢ² b_{σ i}² + 2 ∑ a² ∑ b² + 4 Sσ²` for centered scores. -/
theorem sum_sum_rankSwapDiff_sq {a b : Fin N → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 =
      2 * N * ∑ i, a i ^ 2 * b (σ i) ^ 2 + 2 * (∑ i, a i ^ 2) * (∑ i, b i ^ 2) +
        4 * rankStat a b σ ^ 2 := by
  have h := sum_sum_sub_mul_sub_sq ha (fun i => b (σ i)) (by rw [Equiv.sum_comp σ b, hb])
  rw [Equiv.sum_comp σ (fun k => b k ^ 2)] at h
  exact h

end Moments

section SteinBound

open Complex

variable {N : ℕ}

/-- `N!⁻¹ ∑_σ ∑ᵢ aᵢ² b_{σ i}² = ∑ a² ∑ b² / N`. -/
theorem avg_perm_sum_sq_mul_sq (a b : Fin N → ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, a i ^ 2 * b (σ i) ^ 2 =
      (∑ i, a i ^ 2) * (∑ i, b i ^ 2) / N := by
  rw [avg_perm_sum_comp_eq (fun i k => a i ^ 2 * b k ^ 2), Finset.sum_mul_sum]

/-- `N!⁻¹ ∑_σ Sσ² ≤ ∑ a² ∑ b²/(N − 1)` for `∑ b = 0`. -/
theorem avg_perm_rankStat_sq_le (hN : 2 ≤ N) (a : Fin N → ℝ) {b : Fin N → ℝ}
    (hb : ∑ i, b i = 0) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), rankStat a b σ ^ 2 ≤
      (∑ i, a i ^ 2) * (∑ i, b i ^ 2) / (N - 1) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h := sum_perm_sq_sum_mul_le hN b a hb
  have e : ∀ σ : Equiv.Perm (Fin N), rankStat a b σ ^ 2 = (∑ i, b (σ i) * a i) ^ 2 := by
    intro σ
    simp only [rankStat, mul_comm]
  simp only [e]
  rw [inv_mul_le_iff₀ hf]
  refine h.trans_eq ?_
  ring

variable {a b : Fin N → ℝ}

/-- Under the normalization `∑ a² ∑ b² = N − 1`:
`N!⁻¹ ∑_σ ∑ᵢ ∑ⱼ Dσ(i, j)² ≤ 4 N`. -/
theorem avg_perm_sum_sum_rankSwapDiff_sq_le (hN : 2 ≤ N) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hAB : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = N - 1) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 ≤
      4 * N := by
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hS := avg_perm_rankStat_sq_le hN a hb
  rw [hAB, div_self hN1.ne'] at hS
  have hQ := avg_perm_sum_sq_mul_sq a b
  rw [hAB] at hQ
  have hN0 : (0 : ℝ) < N := by linarith
  have hpt : ∀ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 =
      2 * N * ∑ i, a i ^ 2 * b (σ i) ^ 2 + 2 * (N - 1) + 4 * rankStat a b σ ^ 2 := by
    intro σ
    rw [sum_sum_rankSwapDiff_sq ha hb, mul_assoc (2 : ℝ) (∑ i, a i ^ 2), hAB]
  rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have E : (N.factorial : ℝ)⁻¹ * (2 * N * ∑ σ : Equiv.Perm (Fin N), ∑ i, a i ^ 2 * b (σ i) ^ 2 +
      N.factorial * (2 * (N - 1)) + 4 * ∑ σ : Equiv.Perm (Fin N), rankStat a b σ ^ 2) =
      2 * N * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, a i ^ 2 * b (σ i) ^ 2) +
        2 * (N - 1) + 4 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          rankStat a b σ ^ 2) := by
    field_simp
  rw [E, hQ]
  have : 2 * (N : ℝ) * ((N - 1) / N) = 2 * (N - 1) := by field_simp
  linarith

/-- Under the normalization `∑ a² ∑ b² = N − 1`:
`N!⁻¹ ∑_σ |∑ᵢ ∑ⱼ Dσ(i, j)² − 4N| ≤ 4 Γ(η) + 2 N √(η² + 1/(N − 1)) + 8`, where
`Γ(η) = rankLindSum a b η`. -/
theorem avg_perm_abs_sum_sum_rankSwapDiff_sq_sub_le (hN : 2 ≤ N) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hAB : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = N - 1) (η : ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N| ≤
      4 * rankLindSum a b η + 2 * N * √(η ^ 2 + 1 / (N - 1)) + 8 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set q₁ : Fin N → Fin N → ℝ := fun i k => if η < |a i * b k| then 0 else a i ^ 2 * b k ^ 2
    with hq₁
  set q₂ : Fin N → Fin N → ℝ := fun i k => if η < |a i * b k| then a i ^ 2 * b k ^ 2 else 0
    with hq₂
  have hq0 : ∀ i k, 0 ≤ q₁ i k := fun i k => by simp only [hq₁]; split_ifs <;> positivity
  have hqc : ∀ i k, q₁ i k ≤ η ^ 2 := by
    intro i k
    simp only [hq₁]
    split_ifs with h
    · positivity
    · push Not at h
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hq2 : ∀ i k, 0 ≤ q₂ i k := fun i k => by simp only [hq₂]; split_ifs <;> positivity
  have hadd : ∀ i k, q₁ i k + q₂ i k = a i ^ 2 * b k ^ 2 := fun i k => by
    simp only [hq₁, hq₂]; split_ifs <;> ring
  have hL := avg_perm_abs_sum_comp_sub_le hN hq0 hqc hq2
  have hsum : (∑ i, ∑ k, q₁ i k) / N + (∑ i, ∑ k, q₂ i k) / N = (N - 1) / N := by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hadd]
    rw [← Finset.sum_mul_sum, hAB]
  have hΓ : ∑ i, ∑ k, q₂ i k = rankLindSum a b η := rfl
  rw [hΓ] at hsum
  simp only [hadd, hΓ] at hL
  rw [hsum] at hL
  set m₁ := (∑ i, ∑ k, q₁ i k) / N with hm₁
  have hm₁0 : 0 ≤ m₁ := div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => hq0 i k) hN0.le
  have hm₁1 : m₁ ≤ 1 := by
    have : 0 ≤ rankLindSum a b η / N := div_nonneg (rankLindSum_nonneg _ _ _) hN0.le
    have h1 : (N - 1 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
    linarith
  have hsqrt : √(η ^ 2 * m₁ + m₁ ^ 2 / (N - 1)) ≤ √(η ^ 2 + 1 / (N - 1)) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : η ^ 2 * m₁ ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    have h2 : m₁ ^ 2 / (N - 1) ≤ 1 / (N - 1) := by
      gcongr
      nlinarith
    linarith
  have hQ : (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
      |∑ i, a i ^ 2 * b (σ i) ^ 2 - (N - 1) / N| ≤
      2 * (rankLindSum a b η / N) + √(η ^ 2 + 1 / (N - 1)) := hL.trans (by linarith)
  have hS := avg_perm_rankStat_sq_le hN a hb
  rw [hAB, div_self hN1.ne'] at hS
  have hpt : ∀ σ : Equiv.Perm (Fin N), |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N| ≤
      2 * N * |∑ i, a i ^ 2 * b (σ i) ^ 2 - (N - 1) / N| + 4 * rankStat a b σ ^ 2 + 4 := by
    intro σ
    rw [sum_sum_rankSwapDiff_sq ha hb, mul_assoc (2 : ℝ) (∑ i, a i ^ 2), hAB]
    have e : 2 * N * ∑ i, a i ^ 2 * b (σ i) ^ 2 + 2 * (N - 1) + 4 * rankStat a b σ ^ 2 -
        4 * N = 2 * N * (∑ i, a i ^ 2 * b (σ i) ^ 2 - (N - 1) / N) +
          (4 * rankStat a b σ ^ 2 - 4) := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    have : |4 * rankStat a b σ ^ 2 - 4| ≤ 4 * rankStat a b σ ^ 2 + 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (rankStat a b σ)]
    linarith
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N|
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (2 * N * |∑ i, a i ^ 2 * b (σ i) ^ 2 - (N - 1) / N| + 4 * rankStat a b σ ^ 2 + 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpt σ) (inv_nonneg.2 hf.le)
    _ = 2 * N * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          |∑ i, a i ^ 2 * b (σ i) ^ 2 - (N - 1) / N|) +
        4 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), rankStat a b σ ^ 2) + 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.mul_sum]
        field_simp
    _ ≤ 2 * N * (2 * (rankLindSum a b η / N) + √(η ^ 2 + 1 / (N - 1))) + 4 * 1 + 4 := by
        gcongr
    _ = _ := by
        field_simp
        ring

/-- For `δ ≥ 0`: `N!⁻¹ ∑_σ ∑ᵢ ∑ⱼ Dσ(i, j)² 1{|Dσ(i, j)| > δ} ≤ 64 Γ(δ/4)`. -/
theorem avg_perm_sum_sum_rankSwapDiff_sq_ite_le (a b : Fin N → ℝ) (δ : ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        (if δ < |rankSwapDiff a b σ i j| then rankSwapDiff a b σ i j ^ 2 else 0) ≤
      64 * rankLindSum a b (δ / 4) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set G : Fin N → Fin N → ℝ := fun i k =>
    if δ / 4 < |a i * b k| then (a i * b k) ^ 2 else 0 with hG
  have hGsum : ∑ i, ∑ k, G i k = rankLindSum a b (δ / 4) := by
    simp only [hG, rankLindSum, mul_pow]
  have hpt : ∀ σ i j, (if δ < |rankSwapDiff a b σ i j| then rankSwapDiff a b σ i j ^ 2
      else 0) ≤ 16 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) := by
    intro σ i j
    have e : rankSwapDiff a b σ i j = a i * b (σ i) - a i * b (σ j) - a j * b (σ i) +
        a j * b (σ j) := by
      simp only [rankSwapDiff]; ring
    rw [e]
    exact sq_ite_four_le δ _ _ _ _
  have T1 := sum_perm_sum_sum_comp_diag G
  have T2 := sum_perm_sum_sum_comp_off G
  have T3 : ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, G j (σ i) = N.factorial * ∑ i, ∑ k, G i k := by
    rw [← T2]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  have T4 : ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j, G j (σ j) =
      N.factorial * ∑ i, ∑ k, G i k := by
    rw [← T1]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        (if δ < |rankSwapDiff a b σ i j| then rankSwapDiff a b σ i j ^ 2 else 0)
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        16 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hpt σ i j) (inv_nonneg.2 hf.le)
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, T1, T2, T3, T4, hGsum]
        field_simp
        ring

/-- **The Stein bound**, normalized form: for centered scores with `∑ a² ∑ b² = N − 1`,
`N ≥ 2`, `δ ≥ 0` and `φ = rankCharFun a b`,
`‖φ'(t) + t φ(t)‖ ≤ |t| (Γ(η)/N + √(η² + 1/(N − 1))/2 + 2/N) + 2 t² δ + 32 |t| Γ(δ/4)/N`. -/
theorem norm_deriv_add_mul_rankCharFun_le_lind (hN : 2 ≤ N) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hAB : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = N - 1) {η δ : ℝ}
    (hδ : 0 ≤ δ) (t : ℝ) :
    ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (rankStat a b σ : ℂ) * I * exp (((t * rankStat a b σ : ℝ) : ℂ) * I) +
        t * rankCharFun a b t‖ ≤
      |t| * (rankLindSum a b η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N) + 2 * t ^ 2 * δ +
        32 * |t| * rankLindSum a b (δ / 4) / N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h0 := norm_deriv_add_mul_rankCharFun_le ha hb t
  have h1 := avg_perm_abs_sum_sum_rankSwapDiff_sq_sub_le hN ha hb hAB η
  have h2 := avg_perm_sum_sum_rankSwapDiff_sq_le hN ha hb hAB
  have h3 := avg_perm_sum_sum_rankSwapDiff_sq_ite_le a b δ
  have hrem : ∀ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, |rankSwapDiff a b σ i j| *
      ‖exp (-((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I) - 1 +
        ((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I‖ ≤
      2 * t ^ 2 * δ * ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 +
        2 * |t| * ∑ i, ∑ j, (if δ < |rankSwapDiff a b σ i j| then
          rankSwapDiff a b σ i j ^ 2 else 0) := by
    intro σ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_mul_norm_cexp_rem_le hδ t _
  have hbig : (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (|t| * |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N| +
          ∑ i, ∑ j, |rankSwapDiff a b σ i j| *
            ‖exp (-((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I) - 1 +
              ((t * rankSwapDiff a b σ i j : ℝ) : ℂ) * I‖) ≤
      |t| * (4 * rankLindSum a b η + 2 * N * √(η ^ 2 + 1 / (N - 1)) + 8) +
        2 * t ^ 2 * δ * (4 * N) + 2 * |t| * (64 * rankLindSum a b (δ / 4)) := by
    calc _ ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          (|t| * |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N| +
            (2 * t ^ 2 * δ * ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 +
              2 * |t| * ∑ i, ∑ j, (if δ < |rankSwapDiff a b σ i j| then
                rankSwapDiff a b σ i j ^ 2 else 0))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
            add_le_add le_rfl (hrem σ)) (inv_nonneg.2 hf.le)
      _ = |t| * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
            |∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2 - 4 * N|) +
          2 * t ^ 2 * δ * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
            ∑ i, ∑ j, rankSwapDiff a b σ i j ^ 2) +
          2 * |t| * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
            (if δ < |rankSwapDiff a b σ i j| then rankSwapDiff a b σ i j ^ 2 else 0)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          gcongr
  have key : 4 * N * ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (rankStat a b σ : ℂ) * I * exp (((t * rankStat a b σ : ℝ) : ℂ) * I) +
        t * rankCharFun a b t‖ ≤
      4 * N * (|t| * (rankLindSum a b η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N) +
        2 * t ^ 2 * δ + 32 * |t| * rankLindSum a b (δ / 4) / N) := by
    refine h0.trans (hbig.trans (le_of_eq ?_))
    field_simp
    ring
  exact le_of_mul_le_mul_left key (by positivity)

end SteinBound

section Quantitative

open Complex

variable {N : ℕ}

/-- **Comparison with the Gaussian characteristic function**: if a differentiable
`φ : ℝ → ℂ` with `φ(0) = 1` satisfies `‖φ'(s) + s φ(s)‖ ≤ M` for `s` between `0` and `t`, then
`‖φ(t) − e^{−t²/2}‖ ≤ M |t|`. -/
theorem norm_sub_exp_neg_sq_le_of_deriv {φ φ' : ℝ → ℂ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (h0 : φ 0 = 1) {t M : ℝ} (hM : ∀ s ∈ Set.uIcc 0 t, ‖φ' s + s * φ s‖ ≤ M) :
    ‖φ t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤ M * |t| := by
  set g : ℝ → ℂ := fun s => φ s * exp (((s ^ 2 / 2 : ℝ)) : ℂ) with hg
  have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (((s ^ 2 / 2 : ℝ)) : ℂ))
      (exp (((s ^ 2 / 2 : ℝ)) : ℂ) * s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      convert this using 1
      push_cast
      ring
    exact (h1.ofReal_comp).cexp
  have hg' : ∀ s, HasDerivAt g (exp (((s ^ 2 / 2 : ℝ)) : ℂ) * (φ' s + s * φ s)) s := by
    intro s
    refine ((hφ s).mul (hE s)).congr_deriv ?_
    ring
  have hbound : ∀ s ∈ Set.uIcc 0 t,
      ‖exp (((s ^ 2 / 2 : ℝ)) : ℂ) * (φ' s + s * φ s)‖ ≤ Real.exp (t ^ 2 / 2) * M := by
    intro s hs
    rw [norm_mul, Complex.norm_exp_ofReal]
    have hst : s ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs s, ← sq_abs t]
      have : |s| ≤ |t| := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hM s hs) (norm_nonneg _)
      (Real.exp_pos _).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg' s).hasDerivWithinAt) hbound (convex_uIcc 0 t) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have hg0 : g 0 = 1 := by simp [hg, h0]
  rw [hg0, Real.norm_eq_abs, sub_zero] at hmvt
  have hdecomp : φ t - (Real.exp (-(t ^ 2 / 2)) : ℂ) =
      (Real.exp (-(t ^ 2 / 2)) : ℂ) * (g t - 1) := by
    simp only [hg, ofReal_exp]
    rw [mul_sub, mul_one, mul_comm (φ t), ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(t ^ 2 / 2)) * ‖g t - 1‖
      ≤ Real.exp (-(t ^ 2 / 2)) * (Real.exp (t ^ 2 / 2) * M * |t|) :=
        mul_le_mul_of_nonneg_left hmvt (Real.exp_pos _).le
    _ = M * |t| := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        simp

variable {a b : Fin N → ℝ}

/-- **Quantitative rank central limit theorem**, normalized form: for centered scores with
`∑ a² ∑ b² = N − 1`, `N ≥ 2`, `η ∈ ℝ` and `δ ≥ 0`,
`‖E e^{i t S} − e^{−t²/2}‖ ≤ |t| (|t| (Γ(η)/N + √(η² + 1/(N − 1))/2 + 2/N) + 2 t² δ +
32 |t| Γ(δ/4)/N)`, where `S = ∑ᵢ aᵢ b_{σ i}` for a uniform permutation `σ` and
`Γ(η) = ∑ᵢ ∑ₖ aᵢ² bₖ² 1{|aᵢ bₖ| > η}`. -/
theorem norm_rankCharFun_sub_exp_le_of_normalized (hN : 2 ≤ N) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hAB : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = N - 1) {η δ : ℝ}
    (hδ : 0 ≤ δ) (t : ℝ) :
    ‖rankCharFun a b t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
      |t| * (|t| * (rankLindSum a b η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N) +
        2 * t ^ 2 * δ + 32 * |t| * rankLindSum a b (δ / 4) / N) := by
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hK0 : 0 ≤ rankLindSum a b η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N := by
    have := rankLindSum_nonneg a b η
    positivity
  have hG0 : 0 ≤ rankLindSum a b (δ / 4) := rankLindSum_nonneg a b _
  have h := norm_sub_exp_neg_sq_le_of_deriv (hasDerivAt_rankCharFun a b) (rankCharFun_zero a b)
    (t := t) (M := |t| * (rankLindSum a b η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N) +
      2 * t ^ 2 * δ + 32 * |t| * rankLindSum a b (δ / 4) / N)
    (fun s hs => by
      have hst : |s| ≤ |t| := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hst2 : s ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs s, ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) hst 2
      refine (norm_deriv_add_mul_rankCharFun_le_lind hN ha hb hAB (η := η) hδ s).trans ?_
      gcongr)
  refine h.trans (le_of_eq ?_)
  ring

end Quantitative

section General

open Complex

variable {N : ℕ}

/-- The Lindeberg ratio of Proposition A.5.3 (van der Vaart and Wellner (2023), p. 627):
`∑_{(i,j) : √N |aᵢ bⱼ| > ε A B} aᵢ² bⱼ² / (A² B²)`, `A² = ∑ a²`, `B² = ∑ b²`. -/
noncomputable def rankLindebergRatio (a b : Fin N → ℝ) (ε : ℝ) : ℝ :=
  (∑ i, ∑ j, if ε * √((∑ l, a l ^ 2) * ∑ l, b l ^ 2) < √(N : ℝ) * |a i * b j|
    then a i ^ 2 * b j ^ 2 else 0) / ((∑ l, a l ^ 2) * ∑ l, b l ^ 2)

/-- The Lindeberg ratio is nonnegative. -/
theorem rankLindebergRatio_nonneg (a b : Fin N → ℝ) (ε : ℝ) : 0 ≤ rankLindebergRatio a b ε :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity) (by positivity)

/-- Scaling the first score vector scales the argument of the characteristic function. -/
theorem rankCharFun_const_mul_left (c : ℝ) (a b : Fin N → ℝ) (t : ℝ) :
    rankCharFun (fun i => c * a i) b t = rankCharFun a b (t * c) := by
  have heq : ∀ σ : Equiv.Perm (Fin N), t * ∑ i, c * a i * b (σ i) =
      t * c * ∑ i, a i * b (σ i) := by
    intro σ
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [rankCharFun, heq]

/-- After the normalization `a ↦ c a`, `c = √(N − 1)/(A B)`, the Lindeberg sum is bounded by
the Lindeberg ratio: `Γ(η)/N ≤ L(η)`. -/
theorem rankLindSum_const_mul_div_le {a b : Fin N → ℝ} (hN : 1 ≤ N)
    (hAB : 0 < (∑ l, a l ^ 2) * ∑ l, b l ^ 2) (η : ℝ) :
    rankLindSum (fun i => √((N : ℝ) - 1) / √((∑ l, a l ^ 2) * ∑ l, b l ^ 2) * a i) b η / N ≤
      rankLindebergRatio a b η := by
  set P := (∑ l, a l ^ 2) * ∑ l, b l ^ 2 with hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) ≤ N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsP : 0 < √P := Real.sqrt_pos.2 hAB
  set c := √((N : ℝ) - 1) / √P with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = (N - 1) / P := by
    rw [hc, div_pow, Real.sq_sqrt hN1, Real.sq_sqrt hAB.le]
  have hcP : c * √P = √((N : ℝ) - 1) := by
    rw [hc]; field_simp
  set X := ∑ i, ∑ j, if η * √P < √(N : ℝ) * |a i * b j| then a i ^ 2 * b j ^ 2 else 0
    with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity
  have hpt : ∀ i k, (if η < |c * a i * b k| then (c * a i) ^ 2 * b k ^ 2 else 0) ≤
      c ^ 2 * (if η * √P < √(N : ℝ) * |a i * b k| then a i ^ 2 * b k ^ 2 else 0) := by
    intro i k
    by_cases h : η < |c * a i * b k|
    · have h' : η * √P < √(N : ℝ) * |a i * b k| := by
        rw [mul_assoc, abs_mul, abs_of_nonneg hc0] at h
        have h1 : η * √P < c * |a i * b k| * √P := mul_lt_mul_of_pos_right h hsP
        have h2 : c * |a i * b k| * √P = √((N : ℝ) - 1) * |a i * b k| := by
          rw [← hcP]; ring
        have h3 : √((N : ℝ) - 1) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have h4 : √((N : ℝ) - 1) * |a i * b k| ≤ √(N : ℝ) * |a i * b k| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        linarith
      simp only [h, h', ↓reduceIte]
      ring_nf
      exact le_rfl
    · simp only [h, ↓reduceIte]
      have : 0 ≤ if η * √P < √(N : ℝ) * |a i * b k| then a i ^ 2 * b k ^ 2 else 0 := by
        split_ifs <;> positivity
      positivity
  have hsum : rankLindSum (fun i => c * a i) b η ≤ c ^ 2 * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpt i k
  have hL : rankLindebergRatio a b η = X / P := rfl
  rw [hL, div_le_iff₀ hN0]
  calc rankLindSum (fun i => c * a i) b η ≤ c ^ 2 * X := hsum
    _ = (N - 1) * (X / P) := by rw [hc2]; ring
    _ ≤ X / P * N := by
        have : 0 ≤ X / P := div_nonneg hX0 hAB.le
        nlinarith

/-- **Quantitative rank central limit theorem**: for centered scores `a, b ∈ ℝᴺ`, `N ≥ 2`,
`A² = ∑ a² > 0`, `B² = ∑ b² > 0`, `η ∈ ℝ` and `δ ≥ 0`, the rank statistic `S = ∑ᵢ aᵢ b_{σ i}`
(`σ` a uniform permutation) standardized by `A B/√(N − 1)` satisfies
`‖E e^{i t √(N−1) S/(A B)} − e^{−t²/2}‖ ≤
|t| (|t| (L(η) + √(η² + 1/(N − 1))/2 + 2/N) + 2 t² δ + 32 |t| L(δ/4))`, where
`L = rankLindebergRatio a b` is the Lindeberg ratio of Proposition A.5.3. -/
theorem norm_rankCharFun_sub_exp_le {a b : Fin N → ℝ} (hN : 2 ≤ N) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hAB : 0 < (∑ l, a l ^ 2) * ∑ l, b l ^ 2) (η : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (t : ℝ) :
    ‖rankCharFun a b (t * √((N : ℝ) - 1) / √((∑ l, a l ^ 2) * ∑ l, b l ^ 2)) -
        (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
      |t| * (|t| * (rankLindebergRatio a b η + √(η ^ 2 + 1 / (N - 1)) / 2 + 2 / N) +
        2 * t ^ 2 * δ + 32 * |t| * rankLindebergRatio a b (δ / 4)) := by
  set P := (∑ l, a l ^ 2) * ∑ l, b l ^ 2 with hP
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) ≤ N - 1 := by linarith
  set c := √((N : ℝ) - 1) / √P with hc
  have hc2 : c ^ 2 = (N - 1) / P := by
    rw [hc, div_pow, Real.sq_sqrt hN1, Real.sq_sqrt hAB.le]
  have ha' : ∑ i, c * a i = 0 := by rw [← Finset.mul_sum, ha, mul_zero]
  have hAB' : (∑ i, (c * a i) ^ 2) * (∑ i, b i ^ 2) = N - 1 := by
    simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_assoc, ← hP, hc2]
    field_simp
  have h := norm_rankCharFun_sub_exp_le_of_normalized hN ha' hb hAB' (η := η) hδ t
  rw [rankCharFun_const_mul_left] at h
  have harg : t * c = t * √((N : ℝ) - 1) / √P := by rw [hc]; ring
  rw [harg] at h
  refine h.trans ?_
  have h1 := rankLindSum_const_mul_div_le (a := a) (b := b) (by omega) hAB η
  have h2 := rankLindSum_const_mul_div_le (a := a) (b := b) (by omega) hAB (δ / 4)
  have h2' : 32 * |t| * rankLindSum (fun i => c * a i) b (δ / 4) / N ≤
      32 * |t| * rankLindebergRatio a b (δ / 4) := by
    rw [mul_div_assoc]
    gcongr
  gcongr

/-- **The rank central limit theorem under the Lindeberg condition** (Hájek (1961), Motoo
(1957); van der Vaart and Wellner (2023), Proposition A.5.3, p. 627, the "if" direction, for
centered scores): let `N k → ∞` along a filter and let `a k, b k ∈ ℝ^{N k}` be eventually
centered with `A² = ∑ a² > 0` and `B² = ∑ b² > 0`, and satisfy the Lindeberg condition
`rankLindebergRatio (a k) (b k) ε → 0` for every `ε > 0`. Then
`E exp(i t √(N − 1) Sₖ/(A B)) → exp(−t²/2)` for every `t`, where `Sₖ = ∑ᵢ aₖᵢ b_{k, σ i}`.

Compared with the book: the Noether conditions `maxᵢ aᵢ²/A² → 0`, `maxⱼ bⱼ²/B² → 0` are not
assumed (they are implied by the Lindeberg condition, which alone suffices), the index set
is an arbitrary filter, and the hypotheses need hold only eventually. -/
theorem tendsto_rankCharFun_of_lindeberg {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (a b : ∀ k, Fin (N k) → ℝ) (hN : Tendsto N l atTop)
    (ha : ∀ᶠ k in l, ∑ i, a k i = 0) (hb : ∀ᶠ k in l, ∑ i, b k i = 0)
    (hA : ∀ᶠ k in l, 0 < ∑ i, a k i ^ 2) (hB : ∀ᶠ k in l, 0 < ∑ i, b k i ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun k => rankLindebergRatio (a k) (b k) ε) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun k => rankCharFun (a k) (b k)
        (t * √((N k : ℝ) - 1) / √((∑ l, a k l ^ 2) * ∑ l, b k l ^ 2))) l
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_nhds]
  intro γ hγ
  set C : ℝ := t ^ 2 / 2 + 2 * |t| ^ 3 + 1 with hC
  have hC0 : 0 < C := by positivity
  set ρ : ℝ := γ / (2 * C) with hρ
  have hρ0 : 0 < ρ := by positivity
  set β : ℝ := |t| * (|t| * (0 + √(ρ ^ 2 + 0) / 2 + 0) + 2 * t ^ 2 * ρ + 32 * |t| * 0)
    with hβ
  have hβγ : β < γ := by
    have e : β = ρ * (t ^ 2 / 2 + 2 * |t| ^ 3) := by
      rw [hβ]
      simp only [add_zero, zero_add, mul_zero]
      rw [Real.sqrt_sq hρ0.le, ← sq_abs t]
      ring
    have : ρ * (t ^ 2 / 2 + 2 * |t| ^ 3) < ρ * C := by
      rw [hC]; nlinarith
    have h2 : ρ * C = γ / 2 := by rw [hρ]; field_simp
    linarith
  have hNr : Tendsto (fun k => (N k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hinv1 : Tendsto (fun k => 1 / ((N k : ℝ) - 1)) l (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) hNr |>.congr
      fun k => by ring)
  have hinv2 : Tendsto (fun k => 2 / (N k : ℝ)) l (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hNr).const_mul 2
    simpa [div_eq_mul_inv] using this
  have hbound : Tendsto (fun k => |t| * (|t| * (rankLindebergRatio (a k) (b k) ρ +
      √(ρ ^ 2 + 1 / ((N k : ℝ) - 1)) / 2 + 2 / (N k : ℝ)) + 2 * t ^ 2 * ρ +
      32 * |t| * rankLindebergRatio (a k) (b k) (ρ / 4))) l (𝓝 β) := by
    refine tendsto_const_nhds.mul (((tendsto_const_nhds.mul ((((hL ρ hρ0).add
      (((tendsto_const_nhds.add hinv1).sqrt).div_const 2)).add hinv2))).add
      tendsto_const_nhds).add (tendsto_const_nhds.mul (hL (ρ / 4) (by positivity))))
  filter_upwards [hbound.eventually (gt_mem_nhds hβγ), hN.eventually_ge_atTop 2, ha, hb, hA,
    hB] with k hk hk2 hak hbk hAk hBk
  rw [dist_zero_right, norm_norm]
  exact (norm_rankCharFun_sub_exp_le hk2 hak hbk (mul_pos hAk hBk) ρ hρ0.le t).trans_lt
    hk

/-- **The rank central limit theorem** (Proposition A.5.3, p. 627, the "if" direction):
discharges the hypothesis `RankCLT`. The Noether conditions in `RankCLT` are not used (they
are implied by the Lindeberg condition). -/
theorem rankCLT : RankCLT := by
  intro N a b hN ha hb hA hB _ _ hL t
  refine tendsto_rankCharFun_of_lindeberg a b hN (Eventually.of_forall ha)
    (Eventually.of_forall hb) hA hB (fun ε hε => ?_) t
  exact hL ε hε

end General

section Example

/-- `k + k → ∞`. -/
theorem tendsto_add_self_atTop : Tendsto (fun k : ℕ => k + k) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id

/-- Two-sample sign scores on `k + k` positions: `+1` on the first `k`, `−1` on the last `k`. -/
noncomputable def twoSampleSigns (k : ℕ) : Fin (k + k) → ℝ :=
  fun i => if (i : ℕ) < k then 1 else -1

/-- The two-sample sign scores are centered. -/
theorem sum_twoSampleSigns (k : ℕ) : ∑ i, twoSampleSigns k i = 0 := by
  rw [Fin.sum_univ_add]
  simp [twoSampleSigns]

/-- `∑ᵢ aᵢ² = 2k` for the two-sample sign scores. -/
theorem sum_twoSampleSigns_sq (k : ℕ) : ∑ i, twoSampleSigns k i ^ 2 = k + k := by
  have h : ∀ i, twoSampleSigns k i ^ 2 = 1 := fun i => by
    simp only [twoSampleSigns]; split_ifs <;> norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The Lindeberg ratio of the two-sample sign scores vanishes for large `k`. -/
theorem tendsto_rankLindebergRatio_twoSampleSigns {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => rankLindebergRatio (twoSampleSigns k) (twoSampleSigns k) ε) atTop
      (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ k : ℕ in atTop, (1 / ε) ^ 2 ≤ ((k + k : ℕ) : ℝ) := by
    have h : Tendsto (fun k : ℕ => ((k + k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_add_self_atTop
    exact h.eventually_ge_atTop _
  filter_upwards [hev] with k hk
  symm
  unfold rankLindebergRatio
  have habs : ∀ i j, |twoSampleSigns k i * twoSampleSigns k j| = 1 := fun i j => by
    simp only [twoSampleSigns]; split_ifs <;> norm_num
  rw [sum_twoSampleSigns_sq]
  have hN0 : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : ((k + k : ℕ) : ℝ) = (k : ℝ) + k := by push_cast; ring
  have hfalse : ¬ (ε * √(((k : ℝ) + k) * ((k : ℝ) + k)) < √((k + k : ℕ) : ℝ) * 1) := by
    rw [Real.sqrt_mul_self (by positivity), mul_one, not_lt, ← hcast]
    have hs : 1 / ε ≤ √((k + k : ℕ) : ℝ) := Real.le_sqrt_of_sq_le hk
    have h1 : 1 ≤ ε * √((k + k : ℕ) : ℝ) := by
      rw [div_le_iff₀ hε] at hs; linarith
    have h2 := Real.mul_self_sqrt hN0
    nlinarith [Real.sqrt_nonneg ((k + k : ℕ) : ℝ)]
  simp only [habs, hfalse, ↓reduceIte, Finset.sum_const_zero, zero_div]

/-- **Non-vacuity**: the two-sample sign scores `aₖ = bₖ = (1, …, 1, −1, …, −1) ∈ ℝ^{2k}`
satisfy the hypotheses of `tendsto_rankCharFun_of_lindeberg`, so the standardized rank
statistic `√(2k − 1) ∑ᵢ aᵢ a_{σ i}/(2k)` is asymptotically standard normal. -/
theorem tendsto_rankCharFun_twoSampleSigns (t : ℝ) :
    Tendsto (fun k => rankCharFun (twoSampleSigns k) (twoSampleSigns k)
        (t * √(((k + k : ℕ) : ℝ) - 1) /
          √((∑ l, twoSampleSigns k l ^ 2) * ∑ l, twoSampleSigns k l ^ 2))) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ∑ i, twoSampleSigns k i ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [sum_twoSampleSigns_sq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact tendsto_rankCharFun_of_lindeberg (N := fun k => k + k) twoSampleSigns twoSampleSigns
    tendsto_add_self_atTop (Eventually.of_forall sum_twoSampleSigns)
    (Eventually.of_forall sum_twoSampleSigns) hpos hpos
    (fun ε hε => tendsto_rankLindebergRatio_twoSampleSigns hε) t

end Example

end EmpiricalProcess
