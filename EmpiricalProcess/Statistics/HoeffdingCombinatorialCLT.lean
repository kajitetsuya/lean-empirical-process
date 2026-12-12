/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RankCLTBook

/-!
# Hoeffding's combinatorial central limit theorem

For a square array `c : Fin N → Fin N → ℝ` and a permutation `σ` uniformly distributed on the
`N!` permutations of `{1, …, N}`, Hoeffding's combinatorial statistic is
`S = ∑ᵢ c(i, σ i)` (`combStat`). The linear rank statistic `∑ᵢ aᵢ b_{σ i}` of van der Vaart
and Wellner (2023), Proposition A.5.3 (p. 627), is the case `c(i, k) = aᵢ bₖ` of rank one.
This file proves the central limit theorem for general arrays that are doubly centred (all row
and column sums vanish), under a Lindeberg condition and a condition on the cross term
`V = ∑ᵢ ∑ⱼ c(i, σ j) c(j, σ i)` (`combCross`), which holds for arrays of bounded rank.

The general array is needed for the joint (finite-dimensional) limit of permutation processes
whose index functions are products: by the Cramér–Wold device, a linear combination
`∑ₖ tₖ ∑ᵢ aₖᵢ bₖ_{σ i}` of rank statistics is the combinatorial statistic of the array
`c(i, j) = ∑ₖ tₖ aₖᵢ bₖⱼ`, which in general has rank larger than one.

## Main results

* `stein_combStat`: Stein's identity for the exchangeable pair `(σ, σ ∘ (I J))`.
* `sum_sum_combSwapDiff_sq`: `∑ᵢ ∑ⱼ D(i, j)² = 2 N U + 2 C + 2 S² + 2 V` for a doubly centred
  array, where `D(i, j)` is the change of `S` under the transposition of `i` and `j`,
  `U = ∑ᵢ c(i, σ i)²` and `C = ∑ᵢ ∑ₖ c(i, k)²`.
* `avg_perm_combStat_sq`: `E S² = C/(N − 1)` for a doubly centred array (Hoeffding's variance
  formula).
* `norm_combCharFun_sub_exp_le_of_normalized`: **a quantitative combinatorial central limit
  theorem**: for a doubly centred array with `C = N − 1`, `N ≥ 2`, `η ∈ ℝ`, `δ ≥ 0`,
  `‖E e^{i t S} − e^{−t²/2}‖ ≤
  |t| (|t| (Γ(η)/N + √(η² + 1/(N − 1))/2 + (3 + E|V|)/(2N)) + 8 t² δ + 32 |t| Γ(δ/4)/N)`,
  where `Γ(η) = ∑ᵢ ∑ₖ c(i, k)² 1{|c(i, k)| > η}` (`combLindSum`).
* `tendsto_combCharFun_of_lindeberg`: **Hoeffding's combinatorial central limit theorem** along
  any filter: for doubly centred arrays with `N⁻² ∑ c² → v`, the Lindeberg condition
  `N⁻² Γ(ε √N) → 0` for every `ε > 0` and `N⁻² E|V| → 0`, the statistic `N^{-1/2} S` is
  asymptotically `N(0, v)` (in characteristic-function form). The variance `v = 0` is allowed.
* `avg_perm_abs_combCross_le_of_lowRank`: for an array `c(i, k) = ∑_p a_p(i) b_p(k)` with
  centred `b_p`, `E|V| ≤ (∑_p ∑ a_p²)(∑_p ∑ b_p²)/(N − 1)`; this discharges the condition on
  `V` for arrays of bounded rank.
* Non-vacuity with arrays of rank two and a non-degenerate limit: Problem 3.9.1,
  `ae_tendsto_dBL_permIndepLaw_example_rankTwo` in
  `EmpiricalProcess.Statistics.PermutationIndependence`.

## Proof

The proof is Stein's method of exchangeable pairs for characteristic functions, as in
`EmpiricalProcess.Statistics.RankCLT` for the rank-one case; only the conditional-variance step
changes.
For a general array the sum of squared changes has the extra term `2 V` (for rank one,
`V = S²`). With the normalization `C = N − 1`, `E V = 1`, but `V` need not concentrate for
general arrays; the hypothesis `N⁻² E|V| → 0` (after scaling, `E|V| = o(N)`) suffices, and it
holds for bounded rank because `V = ∑_{p,q} S_{pq} S_{qp}` with rank statistics
`S_{pq} = ∑ᵢ a_p(i) b_q(σ i)` whose second moments are bounded by the rank variance formula.

## Relation to the literature

The theorem is Hoeffding (1951), "A combinatorial central limit theorem", Ann. Math. Statist.
22, 558–566, under the Lindeberg condition of Motoo (1957), "On the Hoeffding's combinatorial
central limit theorem", Ann. Inst. Statist. Math. 8, 145–154, with the additional condition on
`V` (implied, for instance, by bounded rank). Both references are for attribution only: they
were not checked against local copies, and no result of either enters as a hypothesis. Only
the sufficiency direction is proved; the general case without the condition on `V` is not
formalized.
-/

namespace EmpiricalProcess

open Filter Topology Complex

section Algebra

variable {N : ℕ}

/-- Hoeffding's combinatorial statistic `∑ᵢ c(i, σ i)`. -/
noncomputable def combStat (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i, c i (σ i)

/-- The change `c(i, σ i) + c(j, σ j) − c(i, σ j) − c(j, σ i)` of the combinatorial statistic
under the transposition of `i` and `j`. -/
noncomputable def combSwapDiff (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (i j : Fin N) : ℝ :=
  c i (σ i) + c j (σ j) - c i (σ j) - c j (σ i)

/-- The cross term `V = ∑ᵢ ∑ⱼ c(i, σ j) c(j, σ i)`. -/
noncomputable def combCross (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i, ∑ j, c i (σ j) * c j (σ i)

/-- The Lindeberg sum `Γ(η) = ∑ᵢ ∑ₖ c(i, k)² 1{|c(i, k)| > η}`. -/
noncomputable def combLindSum (c : Fin N → Fin N → ℝ) (η : ℝ) : ℝ :=
  ∑ i, ∑ k, if η < |c i k| then c i k ^ 2 else 0

/-- The characteristic function `N!⁻¹ ∑_σ e^{i t S(σ)}` of the combinatorial statistic for a
uniform permutation. -/
noncomputable def combCharFun (c : Fin N → Fin N → ℝ) (t : ℝ) : ℂ :=
  (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), exp (((t * combStat c σ : ℝ) : ℂ) * I)

theorem combLindSum_nonneg (c : Fin N → Fin N → ℝ) (η : ℝ) : 0 ≤ combLindSum c η :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

/-- The Lindeberg sum is antitone in the threshold. -/
theorem combLindSum_anti (c : Fin N → Fin N → ℝ) {η η' : ℝ} (h : η ≤ η') :
    combLindSum c η' ≤ combLindSum c η := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  by_cases h' : η' < |c i k|
  · simp [h', h.trans_lt h']
  · simp only [h', ↓reduceIte]; split_ifs <;> positivity

/-- Transposing `i` and `j` changes the statistic by `−D(i, j)`. -/
theorem combStat_mul_swap (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    combStat c (σ * Equiv.swap i j) = combStat c σ - combSwapDiff c σ i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
    simp [combSwapDiff]
  have h : combStat c (σ * Equiv.swap i j) - combStat c σ =
      ∑ k, (c k (σ (Equiv.swap i j k)) - c k (σ k)) := by
    simp only [combStat, Equiv.Perm.mul_apply, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_add i j hij] at h
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    simp only [combSwapDiff]
    linear_combination h
  · rintro k ⟨hki, hkj⟩
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]

/-- The transposition reverses the sign of `D(i, j)`. -/
theorem combSwapDiff_mul_swap (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    combSwapDiff c (σ * Equiv.swap i j) i j = -combSwapDiff c σ i j := by
  simp only [combSwapDiff, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- `∑ᵢ ∑ⱼ c(i, σ j) = 0` when the rows of `c` are centred. -/
theorem sum_sum_comp_off_eq_zero {c : Fin N → Fin N → ℝ} (hrow : ∀ i, ∑ k, c i k = 0)
    (σ : Equiv.Perm (Fin N)) : ∑ i, ∑ j, c i (σ j) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Equiv.sum_comp σ (c i), hrow i]

/-- `∑ᵢ ∑ⱼ D(i, j) = 2 N S` when the rows of `c` are centred. -/
theorem sum_sum_combSwapDiff {c : Fin N → Fin N → ℝ} (hrow : ∀ i, ∑ k, c i k = 0)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j, combSwapDiff c σ i j = 2 * N * combStat c σ := by
  have h1 := sum_sum_comp_off_eq_zero hrow σ
  have h2 : ∑ i, ∑ j, c j (σ i) = 0 := by rw [Finset.sum_comm]; exact h1
  simp only [combSwapDiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, combStat]
  simp only [← Finset.mul_sum]
  ring

/-- **The sum of squared changes** for a doubly centred array:
`∑ᵢ ∑ⱼ D(i, j)² = 2 N ∑ᵢ c(i, σ i)² + 2 ∑ᵢ ∑ₖ c(i, k)² + 2 S² + 2 V`. -/
theorem sum_sum_combSwapDiff_sq {c : Fin N → Fin N → ℝ} (hrow : ∀ i, ∑ k, c i k = 0)
    (hcol : ∀ k, ∑ i, c i k = 0) (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j, combSwapDiff c σ i j ^ 2 =
      2 * N * ∑ i, c i (σ i) ^ 2 + 2 * ∑ i, ∑ k, c i k ^ 2 + 2 * combStat c σ ^ 2 +
        2 * combCross c σ := by
  have hpt : ∀ i j, combSwapDiff c σ i j ^ 2 =
      c i (σ i) ^ 2 + c j (σ j) ^ 2 + c i (σ j) ^ 2 + c j (σ i) ^ 2 +
        2 * (c i (σ i) * c j (σ j)) - 2 * (c i (σ i) * c i (σ j)) -
        2 * (c i (σ i) * c j (σ i)) - 2 * (c j (σ j) * c i (σ j)) -
        2 * (c j (σ j) * c j (σ i)) + 2 * (c i (σ j) * c j (σ i)) := fun i j => by
    simp only [combSwapDiff]; ring
  have hrowσ : ∀ i, ∑ j, c i (σ j) = 0 := fun i => by rw [Equiv.sum_comp σ (c i), hrow i]
  have hcolσ : ∀ j, ∑ i, c i (σ j) = 0 := fun j => hcol (σ j)
  -- the individual sums
  have e1 : ∑ i, ∑ j : Fin N, c i (σ i) ^ 2 = N * ∑ i, c i (σ i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  have e2 : ∑ i : Fin N, ∑ j, c j (σ j) ^ 2 = N * ∑ i, c i (σ i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : ∑ i, ∑ j, c i (σ j) ^ 2 = ∑ i, ∑ k, c i k ^ 2 :=
    Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => c i k ^ 2)
  have e4 : ∑ i, ∑ j, c j (σ i) ^ 2 = ∑ i, ∑ k, c i k ^ 2 := by
    rw [Finset.sum_comm]; exact e3
  have e5 : ∑ i, ∑ j, 2 * (c i (σ i) * c j (σ j)) = 2 * combStat c σ ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, combStat, sq]
  have e6 : ∑ i, ∑ j, 2 * (c i (σ i) * c i (σ j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hrowσ i, mul_zero, mul_zero]
  have e7 : ∑ i, ∑ j, 2 * (c i (σ i) * c j (σ i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcol (σ i), mul_zero, mul_zero]
  have e8 : ∑ i, ∑ j, 2 * (c j (σ j) * c i (σ j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcolσ j, mul_zero, mul_zero]
  have e9 : ∑ i, ∑ j, 2 * (c j (σ j) * c j (σ i)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hrowσ j, mul_zero, mul_zero]
  have e10 : ∑ i, ∑ j, 2 * (c i (σ j) * c j (σ i)) = 2 * combCross c σ := by
    simp only [← Finset.mul_sum, combCross]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  ring

end Algebra

section Moments

variable {N : ℕ}

/-- For `i ≠ j` and `∑ v = 0`: `∑_σ u(σ i) v(σ j) = −(N!/N) ∑ₖ uₖ vₖ/(N − 1)`. -/
theorem sum_perm_mul_comp_eq_of_ne_of_sum_eq_zero (u v : Fin N → ℝ) (hv : ∑ k, v k = 0)
    {i j : Fin N} (hij : i ≠ j) :
    ∑ τ : Equiv.Perm (Fin N), u (τ i) * v (τ j) =
      -((N.factorial : ℝ) / N * ∑ k, u k * v k) / (N - 1) := by
  have hN2 : 2 ≤ N := by
    have := Fin.pos i
    by_contra h
    have : N = 1 := by omega
    subst this
    exact hij (Subsingleton.elim i j)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  set M : Fin N → ℝ := fun j' => ∑ τ : Equiv.Perm (Fin N), u (τ i) * v (τ j') with hM
  have hswap : ∀ j' : Fin N, j' ≠ i → M j' = M j := by
    intro j' hj'
    simp only [hM]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j j')) (fun τ => u (τ i) * v (τ j'))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hij hj'.symm]
  have hzero : ∑ j', M j' = 0 := by
    simp only [hM]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [← Finset.mul_sum, Equiv.sum_comp τ v, hv, mul_zero]
  have hdiag : M i = (N.factorial : ℝ) / N * ∑ k, u k * v k :=
    sum_perm_comp_eq (fun k => u k * v k) i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j' hj' => hswap j' (Finset.ne_of_mem_erase hj'), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hdiag] at hzero
  change M j = _
  rw [eq_div_iff hN1]
  linarith

/-- **Hoeffding's variance formula**: for a doubly centred array and `N ≥ 2`,
`N!⁻¹ ∑_σ S(σ)² = ∑ᵢ ∑ₖ c(i, k)²/(N − 1)`. -/
theorem avg_perm_combStat_sq (hN : 2 ≤ N) {c : Fin N → Fin N → ℝ}
    (hrow : ∀ i, ∑ k, c i k = 0) (hcol : ∀ k, ∑ i, c i k = 0) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), combStat c σ ^ 2 =
      (∑ i, ∑ k, c i k ^ 2) / (N - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hpair : ∀ i j, ∑ σ : Equiv.Perm (Fin N), c i (σ i) * c j (σ j) =
      (N.factorial : ℝ) / N * ((if i = j then (N : ℝ) / (N - 1) * ∑ k, c i k ^ 2 else 0) -
        1 / (N - 1) * ∑ k, c i k * c j k) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h := sum_perm_comp_eq (fun k => c i k ^ 2) i
      simp only [← sq, ite_true]
      rw [h]
      field_simp
    · rw [sum_perm_mul_comp_eq_of_ne_of_sum_eq_zero (c i) (c j) (hrow j) hij]
      simp only [hij, ↓reduceIte]
      field_simp
      ring
  have hexp : ∑ σ : Equiv.Perm (Fin N), combStat c σ ^ 2 =
      ∑ i, ∑ j, ∑ σ : Equiv.Perm (Fin N), c i (σ i) * c j (σ j) := by
    simp only [combStat, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hcross : ∑ i, ∑ j, ∑ k, c i k * c j k = 0 := by
    have : ∀ i, ∑ j, ∑ k, c i k * c j k = ∑ k, c i k * ∑ j, c j k := fun i => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    simp only [this, hcol, mul_zero, Finset.sum_const_zero]
  rw [hexp]
  simp only [hpair, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [hcross]
  field_simp
  ring

end Moments

section Stein

variable {N : ℕ}

/-- The exchangeable-pair identity for the transposition `σ ↦ σ (i j)`. -/
theorem sum_perm_combSwapDiff_mul (c : Fin N → Fin N → ℝ) (f : ℝ → ℂ) (i j : Fin N) :
    ∑ σ : Equiv.Perm (Fin N), (combSwapDiff c σ i j : ℂ) * f (combStat c σ) =
      -∑ σ : Equiv.Perm (Fin N), (combSwapDiff c σ i j : ℂ) *
        f (combStat c σ - combSwapDiff c σ i j) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
  simp only [Equiv.coe_mulRight, combStat_mul_swap, combSwapDiff_mul_swap, ofReal_neg,
    neg_mul, Finset.sum_neg_distrib]

/-- **Stein's identity for the combinatorial statistic**: for an array with centred rows and
every `f : ℝ → ℂ`,
`4 N ∑_σ S f(S) = ∑_σ ∑ᵢ ∑ⱼ D(i, j) (f(S) − f(S − D(i, j)))`. -/
theorem stein_combStat {c : Fin N → Fin N → ℝ} (hrow : ∀ i, ∑ k, c i k = 0) (f : ℝ → ℂ) :
    4 * (N : ℂ) * ∑ σ : Equiv.Perm (Fin N), (combStat c σ : ℂ) * f (combStat c σ) =
      ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (combSwapDiff c σ i j : ℂ) *
        (f (combStat c σ) - f (combStat c σ - combSwapDiff c σ i j)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (combSwapDiff c σ i j : ℂ) *
        f (combStat c σ - combSwapDiff c σ i j) =
      -∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (combSwapDiff c σ i j : ℂ) *
        f (combStat c σ) := by
    have swap3 : ∀ F : Equiv.Perm (Fin N) → Fin N → Fin N → ℂ,
        ∑ σ, ∑ i, ∑ j, F σ i j = ∑ i, ∑ j, ∑ σ, F σ i j := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [swap3, swap3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_perm_combSwapDiff_mul, neg_neg]
  have h1 : ∀ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, (combSwapDiff c σ i j : ℂ) *
      f (combStat c σ) = 2 * N * (combStat c σ : ℂ) * f (combStat c σ) := by
    intro σ
    simp only [← Finset.sum_mul]
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_sum_combSwapDiff hrow σ)
    push_cast at h
    rw [h]
  rw [h2, sub_neg_eq_add, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- The characteristic function at `0` is `1`. -/
theorem combCharFun_zero (c : Fin N → Fin N → ℝ) : combCharFun c 0 = 1 := by
  simp only [combCharFun, zero_mul, ofReal_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos N).ne')

/-- The derivative of the characteristic function of the combinatorial statistic. -/
theorem hasDerivAt_combCharFun (c : Fin N → Fin N → ℝ) (t : ℝ) :
    HasDerivAt (combCharFun c)
      ((N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (combStat c σ : ℂ) * I * exp (((t * combStat c σ : ℝ) : ℂ) * I)) t := by
  unfold combCharFun
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun σ _ => ?_)
  have h1 : HasDerivAt (fun s : ℝ => ((s * combStat c σ : ℝ) : ℂ) * I)
      ((combStat c σ : ℂ) * I) t := by
    have := (((hasDerivAt_id t).mul_const (combStat c σ)).ofReal_comp).mul_const I
    simpa using this
  exact (h1.cexp).congr_deriv (by ring)

/-- **The Stein bound for the characteristic function**: for an array with centred rows,
`φ = combCharFun c` satisfies
`4 N ‖φ'(t) + t φ(t)‖ ≤ N!⁻¹ ∑_σ (|t| |∑ᵢ ∑ⱼ D² − 4N| + ∑ᵢ ∑ⱼ |D| ‖e^{−itD} − 1 + itD‖)`. -/
theorem norm_deriv_add_mul_combCharFun_le {c : Fin N → Fin N → ℝ}
    (hrow : ∀ i, ∑ k, c i k = 0) (t : ℝ) :
    4 * N * ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (combStat c σ : ℂ) * I * exp (((t * combStat c σ : ℝ) : ℂ) * I) +
        t * combCharFun c t‖ ≤
      (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (|t| * |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N| +
          ∑ i, ∑ j, |combSwapDiff c σ i j| *
            ‖exp (-((t * combSwapDiff c σ i j : ℝ) : ℂ) * I) - 1 +
              ((t * combSwapDiff c σ i j : ℝ) : ℂ) * I‖) := by
  have hst := stein_combStat hrow (fun x => exp (((t * x : ℝ) : ℂ) * I))
  set S := combStat c with hS
  set D := combSwapDiff c with hD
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
  have hchar : combCharFun c t =
      (N.factorial : ℂ)⁻¹ * ∑ σ, exp (((t * S σ : ℝ) : ℂ) * I) := rfl
  have hsum : ∀ (e c : ℂ) (x y : Fin N → Fin N → ℂ),
      ∑ i, ∑ j, e * (c * x i j - y i j) = e * (c * ∑ i, ∑ j, x i j - ∑ i, ∑ j, y i j) := by
    intro e c x y
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have hid : (4 * N : ℂ) * ((N.factorial : ℂ)⁻¹ * ∑ σ, (S σ : ℂ) * I *
        exp (((t * S σ : ℝ) : ℂ) * I) + t * combCharFun c t) =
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
        exp (((t * S σ : ℝ) : ℂ) * I) + t * combCharFun c t) =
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

end Stein

section SteinBound

variable {N : ℕ} {c : Fin N → Fin N → ℝ}

/-- Under the normalization `∑ c² = N − 1`, for a doubly centred array:
`N!⁻¹ ∑_σ |∑ᵢ ∑ⱼ D² − 4N| ≤ 4 Γ(η) + 2 N √(η² + 1/(N − 1)) + 6 + 2 E|V|`. -/
theorem avg_perm_abs_sum_sum_combSwapDiff_sq_sub_le (hN : 2 ≤ N)
    (hrow : ∀ i, ∑ k, c i k = 0) (hcol : ∀ k, ∑ i, c i k = 0)
    (hC : ∑ i, ∑ k, c i k ^ 2 = N - 1) (η : ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N| ≤
      4 * combLindSum c η + 2 * N * √(η ^ 2 + 1 / (N - 1)) + 6 +
        2 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set q₁ : Fin N → Fin N → ℝ := fun i k => if η < |c i k| then 0 else c i k ^ 2 with hq₁
  set q₂ : Fin N → Fin N → ℝ := fun i k => if η < |c i k| then c i k ^ 2 else 0 with hq₂
  have hq0 : ∀ i k, 0 ≤ q₁ i k := fun i k => by simp only [hq₁]; split_ifs <;> positivity
  have hqc : ∀ i k, q₁ i k ≤ η ^ 2 := by
    intro i k
    simp only [hq₁]
    split_ifs with h
    · positivity
    · push Not at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hq2 : ∀ i k, 0 ≤ q₂ i k := fun i k => by simp only [hq₂]; split_ifs <;> positivity
  have hadd : ∀ i k, q₁ i k + q₂ i k = c i k ^ 2 := fun i k => by
    simp only [hq₁, hq₂]; split_ifs <;> ring
  have hL := avg_perm_abs_sum_comp_sub_le hN hq0 hqc hq2
  have hsum : (∑ i, ∑ k, q₁ i k) / N + (∑ i, ∑ k, q₂ i k) / N = (N - 1) / N := by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hadd]
    rw [hC]
  have hΓ : ∑ i, ∑ k, q₂ i k = combLindSum c η := rfl
  rw [hΓ] at hsum
  simp only [hadd, hΓ] at hL
  rw [hsum] at hL
  set m₁ := (∑ i, ∑ k, q₁ i k) / N with hm₁
  have hm₁0 : 0 ≤ m₁ := div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => hq0 i k) hN0.le
  have hm₁1 : m₁ ≤ 1 := by
    have : 0 ≤ combLindSum c η / N := div_nonneg (combLindSum_nonneg _ _) hN0.le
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
      |∑ i, c i (σ i) ^ 2 - (N - 1) / N| ≤
      2 * (combLindSum c η / N) + √(η ^ 2 + 1 / (N - 1)) := hL.trans (by linarith)
  have hS := avg_perm_combStat_sq hN hrow hcol
  rw [hC, div_self hN1.ne'] at hS
  have hpt : ∀ σ : Equiv.Perm (Fin N), |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N| ≤
      2 * N * |∑ i, c i (σ i) ^ 2 - (N - 1) / N| + 2 * combStat c σ ^ 2 +
        2 * |combCross c σ| + 4 := by
    intro σ
    rw [sum_sum_combSwapDiff_sq hrow hcol, hC]
    have e : 2 * N * ∑ i, c i (σ i) ^ 2 + 2 * (N - 1) + 2 * combStat c σ ^ 2 +
        2 * combCross c σ - 4 * N = 2 * N * (∑ i, c i (σ i) ^ 2 - (N - 1) / N) +
          (2 * combStat c σ ^ 2 + 2 * combCross c σ - 4) := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    have : |2 * combStat c σ ^ 2 + 2 * combCross c σ - 4| ≤
        2 * combStat c σ ^ 2 + 2 * |combCross c σ| + 4 := by
      have h1 := abs_le.1 (le_refl |combCross c σ|)
      have h2 := neg_abs_le (combCross c σ)
      have h3 := le_abs_self (combCross c σ)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (combStat c σ)]
    linarith
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N|
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (2 * N * |∑ i, c i (σ i) ^ 2 - (N - 1) / N| + 2 * combStat c σ ^ 2 +
          2 * |combCross c σ| + 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpt σ) (inv_nonneg.2 hf.le)
    _ = 2 * N * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          |∑ i, c i (σ i) ^ 2 - (N - 1) / N|) +
        2 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), combStat c σ ^ 2) +
        2 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) + 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        field_simp
    _ ≤ 2 * N * (2 * (combLindSum c η / N) + √(η ^ 2 + 1 / (N - 1))) + 2 * 1 +
        2 * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) + 4 := by
        rw [hS]
        gcongr
    _ = _ := by
        field_simp
        ring

/-- `N!⁻¹ ∑_σ ∑ᵢ ∑ⱼ D² ≤ 16 ∑ c²`. -/
theorem avg_perm_sum_sum_combSwapDiff_sq_le (c : Fin N → Fin N → ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, combSwapDiff c σ i j ^ 2 ≤
      16 * ∑ i, ∑ k, c i k ^ 2 := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set G : Fin N → Fin N → ℝ := fun i k => c i k ^ 2 with hG
  have hpt : ∀ σ i j, combSwapDiff c σ i j ^ 2 ≤
      4 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) := by
    intro σ i j
    simp only [hG, combSwapDiff]
    nlinarith [sq_nonneg (c i (σ i) - c j (σ j)), sq_nonneg (c i (σ i) + c i (σ j)),
      sq_nonneg (c i (σ i) + c j (σ i)), sq_nonneg (c j (σ j) + c i (σ j)),
      sq_nonneg (c j (σ j) + c j (σ i)), sq_nonneg (c i (σ j) - c j (σ i))]
  have T1 := sum_perm_sum_sum_comp_diag G
  have T2 := sum_perm_sum_sum_comp_off G
  have T3 : ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, G j (σ i) = N.factorial * ∑ i, ∑ k, G i k := by
    rw [← T2]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  have T4 : ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j, G j (σ j) =
      N.factorial * ∑ i, ∑ k, G i k := by
    rw [← T1]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, combSwapDiff c σ i j ^ 2
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        4 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hpt σ i j) (inv_nonneg.2 hf.le)
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, T1, T2, T3, T4]
        field_simp
        ring

/-- For `δ ≥ 0`: `N!⁻¹ ∑_σ ∑ᵢ ∑ⱼ D² 1{|D| > δ} ≤ 64 Γ(δ/4)`. -/
theorem avg_perm_sum_sum_combSwapDiff_sq_ite_le (c : Fin N → Fin N → ℝ) (δ : ℝ) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        (if δ < |combSwapDiff c σ i j| then combSwapDiff c σ i j ^ 2 else 0) ≤
      64 * combLindSum c (δ / 4) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set G : Fin N → Fin N → ℝ := fun i k => if δ / 4 < |c i k| then c i k ^ 2 else 0 with hG
  have hGsum : ∑ i, ∑ k, G i k = combLindSum c (δ / 4) := rfl
  have hpt : ∀ σ i j, (if δ < |combSwapDiff c σ i j| then combSwapDiff c σ i j ^ 2
      else 0) ≤ 16 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) := by
    intro σ i j
    have e : combSwapDiff c σ i j = c i (σ i) - c i (σ j) - c j (σ i) + c j (σ j) := by
      simp only [combSwapDiff]; ring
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
        (if δ < |combSwapDiff c σ i j| then combSwapDiff c σ i j ^ 2 else 0)
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
        16 * (G i (σ i) + G i (σ j) + G j (σ i) + G j (σ j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hpt σ i j) (inv_nonneg.2 hf.le)
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, T1, T2, T3, T4, hGsum]
        field_simp
        ring

open Complex in
/-- **The Stein bound**, normalized form: for a doubly centred array with `∑ c² = N − 1`,
`N ≥ 2`, `δ ≥ 0` and `φ = combCharFun c`,
`‖φ'(t) + t φ(t)‖ ≤ |t| (Γ(η)/N + √(η² + 1/(N − 1))/2 + (3 + E|V|)/(2N)) + 8 t² δ +
32 |t| Γ(δ/4)/N`. -/
theorem norm_deriv_add_mul_combCharFun_le_lind (hN : 2 ≤ N)
    (hrow : ∀ i, ∑ k, c i k = 0) (hcol : ∀ k, ∑ i, c i k = 0)
    (hC : ∑ i, ∑ k, c i k ^ 2 = N - 1) {η δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (combStat c σ : ℂ) * I * exp (((t * combStat c σ : ℝ) : ℂ) * I) +
        t * combCharFun c t‖ ≤
      |t| * (combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 +
        (3 + (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) / (2 * N)) +
        8 * t ^ 2 * δ + 32 * |t| * combLindSum c (δ / 4) / N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set W := (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ| with hW
  have h0 := norm_deriv_add_mul_combCharFun_le hrow t
  have h1 := avg_perm_abs_sum_sum_combSwapDiff_sq_sub_le hN hrow hcol hC η
  have h2 := avg_perm_sum_sum_combSwapDiff_sq_le c
  rw [hC] at h2
  have h3 := avg_perm_sum_sum_combSwapDiff_sq_ite_le c δ
  have hrem : ∀ σ : Equiv.Perm (Fin N), ∑ i, ∑ j, |combSwapDiff c σ i j| *
      ‖exp (-((t * combSwapDiff c σ i j : ℝ) : ℂ) * I) - 1 +
        ((t * combSwapDiff c σ i j : ℝ) : ℂ) * I‖ ≤
      2 * t ^ 2 * δ * ∑ i, ∑ j, combSwapDiff c σ i j ^ 2 +
        2 * |t| * ∑ i, ∑ j, (if δ < |combSwapDiff c σ i j| then
          combSwapDiff c σ i j ^ 2 else 0) := by
    intro σ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_mul_norm_cexp_rem_le hδ t _
  have hbig : (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (|t| * |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N| +
          ∑ i, ∑ j, |combSwapDiff c σ i j| *
            ‖exp (-((t * combSwapDiff c σ i j : ℝ) : ℂ) * I) - 1 +
              ((t * combSwapDiff c σ i j : ℝ) : ℂ) * I‖) ≤
      |t| * (4 * combLindSum c η + 2 * N * √(η ^ 2 + 1 / (N - 1)) + 6 + 2 * W) +
        2 * t ^ 2 * δ * (16 * (N - 1)) + 2 * |t| * (64 * combLindSum c (δ / 4)) := by
    calc _ ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          (|t| * |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N| +
            (2 * t ^ 2 * δ * ∑ i, ∑ j, combSwapDiff c σ i j ^ 2 +
              2 * |t| * ∑ i, ∑ j, (if δ < |combSwapDiff c σ i j| then
                combSwapDiff c σ i j ^ 2 else 0))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
            add_le_add le_rfl (hrem σ)) (inv_nonneg.2 hf.le)
      _ = |t| * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
            |∑ i, ∑ j, combSwapDiff c σ i j ^ 2 - 4 * N|) +
          2 * t ^ 2 * δ * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
            ∑ i, ∑ j, combSwapDiff c σ i j ^ 2) +
          2 * |t| * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ i, ∑ j,
            (if δ < |combSwapDiff c σ i j| then combSwapDiff c σ i j ^ 2 else 0)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          gcongr
  have key : 4 * N * ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (combStat c σ : ℂ) * I * exp (((t * combStat c σ : ℝ) : ℂ) * I) +
        t * combCharFun c t‖ ≤
      4 * N * (|t| * (combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 + (3 + W) / (2 * N)) +
        8 * t ^ 2 * δ + 32 * |t| * combLindSum c (δ / 4) / N) := by
    refine h0.trans (hbig.trans ?_)
    have e : 4 * N * (|t| * (combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 +
        (3 + W) / (2 * N)) + 8 * t ^ 2 * δ + 32 * |t| * combLindSum c (δ / 4) / N) =
        |t| * (4 * combLindSum c η + 2 * N * √(η ^ 2 + 1 / (N - 1)) + 6 + 2 * W) +
          2 * t ^ 2 * δ * (16 * N) + 2 * |t| * (64 * combLindSum c (δ / 4)) := by
      field_simp
      ring
    rw [e]
    have : 2 * t ^ 2 * δ * (16 * (N - 1)) ≤ 2 * t ^ 2 * δ * (16 * N) := by
      have : 0 ≤ 2 * t ^ 2 * δ := by positivity
      nlinarith
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- **Quantitative combinatorial central limit theorem**, normalized form: for a doubly
centred array with `∑ c² = N − 1`, `N ≥ 2`, `η ∈ ℝ` and `δ ≥ 0`,
`‖E e^{i t S} − e^{−t²/2}‖ ≤ |t| (|t| (Γ(η)/N + √(η² + 1/(N − 1))/2 + (3 + E|V|)/(2N)) +
8 t² δ + 32 |t| Γ(δ/4)/N)`. -/
theorem norm_combCharFun_sub_exp_le_of_normalized (hN : 2 ≤ N)
    (hrow : ∀ i, ∑ k, c i k = 0) (hcol : ∀ k, ∑ i, c i k = 0)
    (hC : ∑ i, ∑ k, c i k ^ 2 = N - 1) {η δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    ‖combCharFun c t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
      |t| * (|t| * (combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 +
        (3 + (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) / (2 * N)) +
        8 * t ^ 2 * δ + 32 * |t| * combLindSum c (δ / 4) / N) := by
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hW0 : 0 ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ| :=
    mul_nonneg (inv_nonneg.2 hf.le) (Finset.sum_nonneg fun σ _ => abs_nonneg _)
  have hK0 : 0 ≤ combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 +
      (3 + (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) / (2 * N) := by
    have := combLindSum_nonneg c η
    positivity
  have hG0 : 0 ≤ combLindSum c (δ / 4) := combLindSum_nonneg c _
  have h := norm_sub_exp_neg_sq_le_of_deriv (hasDerivAt_combCharFun c) (combCharFun_zero c)
    (t := t) (M := |t| * (combLindSum c η / N + √(η ^ 2 + 1 / (N - 1)) / 2 +
        (3 + (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combCross c σ|) / (2 * N)) +
      8 * t ^ 2 * δ + 32 * |t| * combLindSum c (δ / 4) / N)
    (fun s hs => by
      have hst : |s| ≤ |t| := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hst2 : s ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs s, ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) hst 2
      refine (norm_deriv_add_mul_combCharFun_le_lind hN hrow hcol hC (η := η) hδ s).trans ?_
      gcongr)
  refine h.trans (le_of_eq ?_)
  ring

end SteinBound

section Scaling

variable {N : ℕ}

theorem combStat_const_mul (κ : ℝ) (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    combStat (fun i k => κ * c i k) σ = κ * combStat c σ := by
  simp only [combStat, Finset.mul_sum]

theorem combCharFun_const_mul (κ : ℝ) (c : Fin N → Fin N → ℝ) (t : ℝ) :
    combCharFun (fun i k => κ * c i k) t = combCharFun c (t * κ) := by
  unfold combCharFun
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [combStat_const_mul, mul_assoc]

theorem combCross_const_mul (κ : ℝ) (c : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    combCross (fun i k => κ * c i k) σ = κ ^ 2 * combCross c σ := by
  simp only [combCross, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `Γ_{κ c}(η) = κ² Γ_c(η/κ)` for `κ > 0`. -/
theorem combLindSum_const_mul {κ : ℝ} (hκ : 0 < κ) (c : Fin N → Fin N → ℝ) (η : ℝ) :
    combLindSum (fun i k => κ * c i k) η = κ ^ 2 * combLindSum c (η / κ) := by
  simp only [combLindSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hiff : η < |κ * c i k| ↔ η / κ < |c i k| := by
    rw [abs_mul, abs_of_pos hκ, div_lt_iff₀ hκ, mul_comm]
  by_cases h : η / κ < |c i k|
  · simp only [hiff.2 h, h, ↓reduceIte]; ring
  · simp only [mt hiff.1 h, h, ↓reduceIte, mul_zero]

/-- `|E e^{i u S} − 1| ≤ |u| √(E S²)`. -/
theorem norm_combCharFun_sub_one_le (c : Fin N → Fin N → ℝ) (u : ℝ) :
    ‖combCharFun c u - 1‖ ≤
      |u| * √((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), combStat c σ ^ 2) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hfC : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have e : combCharFun c u - 1 = (N.factorial : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin N), (exp (((u * combStat c σ : ℝ) : ℂ) * I) - 1) := by
    rw [combCharFun, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_one,
      inv_mul_cancel₀ hfC]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ∀ σ : Equiv.Perm (Fin N), ‖exp (((u * combStat c σ : ℝ) : ℂ) * I) - 1‖ ≤
      |u| * |combStat c σ| := by
    intro σ
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * combStat c σ)
    rw [Real.norm_eq_abs, abs_mul] at this
    convert this using 3
    ring_nf
  have h2 : (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combStat c σ| ≤
      √((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), combStat c σ ^ 2) := by
    have hw : ∑ _σ : Equiv.Perm (Fin N), (N.factorial : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hf.ne']
    have := sum_mul_abs_le_sqrt_sum_mul_sq (v := fun _ : Equiv.Perm (Fin N) =>
      (N.factorial : ℝ)⁻¹) (f := combStat c) (fun _ => by positivity) hw
    simpa [Finset.mul_sum] using this
  calc (N.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin N),
        (exp (((u * combStat c σ : ℝ) : ℂ) * I) - 1)‖
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |u| * |combStat c σ| :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ =>
          h1 σ)) (inv_nonneg.2 hf.le)
    _ = |u| * ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |combStat c σ|) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

end Scaling


section LowRank

variable {N : ℕ}

/-- For an array `c(i, k) = ∑_p a_p(i) b_p(k)`, the cross term is
`V = ∑_{p,q} S_{pq} S_{qp}` with the rank statistics `S_{pq} = ∑ᵢ a_p(i) b_q(σ i)`. -/
theorem combCross_lowRank {d : ℕ} (a b : Fin d → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    combCross (fun i k => ∑ p, a p i * b p k) σ =
      ∑ p, ∑ q, rankStat (a p) (b q) σ * rankStat (a q) (b p) σ := by
  simp only [combCross, rankStat, Finset.sum_mul_sum]
  calc ∑ i, ∑ j, ∑ p, ∑ q, a p i * b p (σ j) * (a q j * b q (σ i))
      = ∑ i, ∑ p, ∑ q, ∑ j, a p i * b p (σ j) * (a q j * b q (σ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ i, ∑ j, a p i * b p (σ j) * (a q j * b q (σ i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The cross term of an array of bounded rank**: for `c(i, k) = ∑_p a_p(i) b_p(k)` with
centred `b_p` and `N ≥ 2`, `E|V| ≤ (∑_p ∑ᵢ a_p(i)²)(∑_p ∑ₖ b_p(k)²)/(N − 1)`. -/
theorem avg_perm_abs_combCross_le_of_lowRank (hN : 2 ≤ N) {d : ℕ} (a b : Fin d → Fin N → ℝ)
    (hb : ∀ p, ∑ k, b p k = 0) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |combCross (fun i k => ∑ p, a p i * b p k) σ| ≤
      (∑ p, ∑ i, a p i ^ 2) * (∑ p, ∑ k, b p k ^ 2) / (N - 1) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set S : Fin d → Fin d → Equiv.Perm (Fin N) → ℝ := fun p q σ => rankStat (a p) (b q) σ
    with hS
  set A : Fin d → ℝ := fun p => ∑ i, a p i ^ 2 with hA
  set B : Fin d → ℝ := fun p => ∑ k, b p k ^ 2 with hB
  have hpt : ∀ σ, |combCross (fun i k => ∑ p, a p i * b p k) σ| ≤
      ∑ p, ∑ q, (S p q σ ^ 2 + S q p σ ^ 2) / 2 := by
    intro σ
    rw [combCross_lowRank]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul]
    nlinarith [sq_nonneg (|S p q σ| - |S q p σ|), sq_abs (S p q σ), sq_abs (S q p σ)]
  have hSq : ∀ p q, (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), S p q σ ^ 2 ≤
      A p * B q / (N - 1) := fun p q => avg_perm_rankStat_sq_le hN (a p) (hb q)
  have e1 : ∑ p, ∑ q, A p * B q = (∑ p, A p) * ∑ q, B q := (Finset.sum_mul_sum _ _ _ _).symm
  have e2 : ∑ p, ∑ q, A q * B p = (∑ p, A p) * ∑ q, B q := by
    rw [Finset.sum_comm]; exact e1
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        |combCross (fun i k => ∑ p, a p i * b p k) σ|
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        ∑ p, ∑ q, (S p q σ ^ 2 + S q p σ ^ 2) / 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpt σ) (inv_nonneg.2 hf.le)
    _ = ∑ p, ∑ q, ((N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), S p q σ ^ 2 +
          (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), S q p σ ^ 2) / 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ ∑ p, ∑ q, (A p * B q / (N - 1) + A q * B p / (N - 1)) / 2 := by
        gcongr with p _ q _
        · exact hSq p q
        · exact hSq q p
    _ = _ := by
        have h : ∀ p q, (A p * B q / (N - 1) + A q * B p / (N - 1)) / 2 =
            (A p * B q + A q * B p) / (2 * (N - 1)) := fun p q => by
          field_simp
        simp only [h, ← Finset.sum_div, Finset.sum_add_distrib, e1, e2]
        field_simp
        ring

end LowRank

section Limit

/-- `N/(N − 1) → 1` as `N → ∞`. -/
theorem tendsto_natCast_div_natCast_sub_one_of_tendsto {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun n => (N n : ℝ) / ((N n : ℝ) - 1)) l (𝓝 1) := by
  have hNr : Tendsto (fun n => (N n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun n => 1 / ((N n : ℝ) - 1)) l (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) hNr |>.congr
      fun k => by ring)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add h1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with n hn
  have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
  have h0 : (N n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

open Complex in
/-- **Hoeffding's combinatorial central limit theorem** (Hoeffding (1951), with Motoo's (1957)
Lindeberg condition), in characteristic-function form, along any filter. Let `N n → ∞` and let
`c n` be arrays whose rows and columns are eventually centred, with
* `N⁻² ∑ᵢ ∑ₖ c(i, k)² → v` (then `N^{-1/2} S` has variance `→ v`, by
  `avg_perm_combStat_sq`),
* the Lindeberg condition `N⁻² ∑ᵢ ∑ₖ c(i, k)² 1{|c(i, k)| > ε √N} → 0` for every `ε > 0`,
* `N⁻² E|V| → 0` for the cross term `V = ∑ᵢ ∑ⱼ c(i, σ j) c(j, σ i)` (for arrays of bounded rank
  this follows from `avg_perm_abs_combCross_le_of_lowRank`).
Then (along a nontrivial filter) `E exp(i t N^{-1/2} ∑ᵢ c(i, σ i)) → exp(−v t²/2)` for every
`t`, `σ` uniform on the
permutations. The case `v = 0` needs neither the Lindeberg condition nor the condition on
`V`. -/
theorem tendsto_combCharFun_of_lindeberg {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ}
    (hN : Tendsto N l atTop) (c : ∀ n, Fin (N n) → Fin (N n) → ℝ)
    (hrow : ∀ᶠ n in l, ∀ i, ∑ k, c n i k = 0) (hcol : ∀ᶠ n in l, ∀ k, ∑ i, c n i k = 0)
    {v : ℝ} (hv : Tendsto (fun n => ((N n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, c n i k ^ 2) l (𝓝 v))
    (hL : ∀ ε > 0, Tendsto (fun n => ((N n : ℝ) ^ 2)⁻¹ *
      combLindSum (c n) (ε * √(N n : ℝ))) l (𝓝 0))
    (hV : Tendsto (fun n => ((N n : ℝ) ^ 2)⁻¹ * (((N n).factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (N n)), |combCross (c n) σ|)) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => combCharFun (c n) (t / √(N n : ℝ))) l
      (𝓝 (Real.exp (-(v * t ^ 2 / 2)) : ℂ)) := by
  have hNr : Tendsto (fun n => (N n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  set C : ι → ℝ := fun n => ∑ i, ∑ k, c n i k ^ 2 with hCdef
  have hC0 : ∀ n, 0 ≤ C n := fun n =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n => mul_nonneg (by positivity) (hC0 n)
  have hNN := tendsto_natCast_div_natCast_sub_one_of_tendsto hN
  have hq : Tendsto (fun n => C n / ((N n : ℝ) * ((N n : ℝ) - 1))) l (𝓝 v) := by
    have := hv.mul hNN
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    have h1 : (N n : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (N n : ℝ) ≠ 0 := by linarith
    field_simp
    rfl
  rcases hv0.eq_or_lt with hv0 | hvpos
  · -- the degenerate case `v = 0`
    subst hv0
    simp only [zero_mul, zero_div, neg_zero, Real.exp_zero, ofReal_one]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => |t| * √(C n / ((N n : ℝ) * ((N n : ℝ) - 1)))) l (𝓝 0) := by
      have := (hq.sqrt).const_mul |t|
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
    filter_upwards [hN.eventually_ge_atTop 2, hrow, hcol] with n hn hr hc
    refine (norm_combCharFun_sub_one_le (c n) _).trans (le_of_eq ?_)
    rw [avg_perm_combStat_sq hn hr hc]
    have h2 : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    have hsN : 0 < √(N n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have e : C n / ((N n : ℝ) * ((N n : ℝ) - 1)) = C n / ((N n : ℝ) - 1) / N n := by
      rw [div_div, mul_comm]
    rw [e, Real.sqrt_div' _ (Nat.cast_nonneg _), abs_div, abs_of_pos hsN]
    ring
  -- the nondegenerate case `v > 0`
  have hq4 : ∀ᶠ n in l, v / 4 < C n / ((N n : ℝ) * ((N n : ℝ) - 1)) :=
    hq.eventually (lt_mem_nhds (by linarith))
  have hCpos : ∀ᶠ n in l, 0 < C n := by
    filter_upwards [hq4, hN.eventually_ge_atTop 2] with n h hn
    have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    have hd : 0 < (N n : ℝ) * ((N n : ℝ) - 1) := by nlinarith
    have h' := (lt_div_iff₀ hd).1 h
    nlinarith
  set κ : ι → ℝ := fun n => √((N n : ℝ) - 1) / √(C n) with hκ
  set T : ℝ := t * √v with hT
  set u : ι → ℝ := fun n => t * √(C n / ((N n : ℝ) * ((N n : ℝ) - 1))) with hu
  have hut : Tendsto u l (𝓝 T) := (hq.sqrt).const_mul t
  set c' : ∀ n, Fin (N n) → Fin (N n) → ℝ := fun n i k => κ n * c n i k with hc'
  set r : ι → ℝ := fun n => (N n : ℝ) * ((N n : ℝ) - 1) / C n with hr
  have hrt : Tendsto r l (𝓝 v⁻¹) := by
    have := hq.inv₀ hvpos.ne'
    refine this.congr' ?_
    filter_upwards with n
    simp only [hr, inv_div]
  have hκpos : ∀ᶠ n in l, 0 < κ n := by
    filter_upwards [hCpos, hN.eventually_ge_atTop 2] with n hC hn
    have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    exact div_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 hC)
  have hκ2 : ∀ᶠ n in l, κ n ^ 2 / N n = r n / (N n : ℝ) ^ 2 := by
    filter_upwards [hCpos, hN.eventually_ge_atTop 2] with n hC hn
    have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    simp only [hκ, hr, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N n - 1),
      Real.sq_sqrt hC.le]
    have h0 : (N n : ℝ) ≠ 0 := by linarith
    field_simp
  have hφ : ∀ᶠ n in l, combCharFun (c n) (t / √(N n : ℝ)) = combCharFun (c' n) (u n) := by
    filter_upwards [hCpos, hN.eventually_ge_atTop 2] with n hC hn
    have h2 : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    show combCharFun (c n) (t / √(N n : ℝ)) = combCharFun (fun i k => κ n * c n i k) (u n)
    rw [combCharFun_const_mul]
    congr 1
    simp only [hu, hκ]
    have hsN : 0 < √(N n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hsN1 : 0 < √((N n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
    have hsC : 0 < √(C n) := Real.sqrt_pos.2 hC
    rw [Real.sqrt_div' _ (mul_nonneg (Nat.cast_nonneg _) (by linarith) :
        (0 : ℝ) ≤ (N n : ℝ) * ((N n : ℝ) - 1)),
      Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hrow' : ∀ᶠ n in l, ∀ i, ∑ k, c' n i k = 0 := by
    filter_upwards [hrow] with n h i
    simp only [hc', ← Finset.mul_sum, h i, mul_zero]
  have hcol' : ∀ᶠ n in l, ∀ k, ∑ i, c' n i k = 0 := by
    filter_upwards [hcol] with n h k
    simp only [hc', ← Finset.mul_sum, h k, mul_zero]
  have hnorm : ∀ᶠ n in l, ∑ i, ∑ k, c' n i k ^ 2 = N n - 1 := by
    filter_upwards [hCpos, hN.eventually_ge_atTop 2] with n hC hn
    have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    simp only [hc', mul_pow, ← Finset.mul_sum]
    change κ n ^ 2 * C n = _
    simp only [hκ, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N n - 1),
      Real.sq_sqrt hC.le]
    field_simp
  -- the Lindeberg terms of the normalized arrays vanish
  have hΓ : ∀ η > 0, Tendsto (fun n => combLindSum (c' n) η / N n) l (𝓝 0) := by
    intro η hη
    set ε : ℝ := η * √v / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hlim := (hrt.mul (hL ε hε0))
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · exact Eventually.of_forall fun n =>
        div_nonneg (combLindSum_nonneg _ _) (Nat.cast_nonneg _)
    filter_upwards [hκpos, hκ2, hq4, hCpos, hN.eventually_ge_atTop 2] with n hκn hκ2n hq4n
      hC hn
    have h2 : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    have hthr : ε * √(N n : ℝ) ≤ η / κ n := by
      simp only [hε, hκ]
      rw [div_div_eq_mul_div]
      have hsN1 : 0 < √((N n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
      rw [le_div_iff₀ hsN1]
      have hd : 0 < (N n : ℝ) * ((N n : ℝ) - 1) := by nlinarith
      have h' := (lt_div_iff₀ hd).1 hq4n
      have hsq : √v * √(N n : ℝ) * √((N n : ℝ) - 1) ≤ 2 * √(C n) := by
        rw [← Real.sqrt_mul hvpos.le, ← Real.sqrt_mul (by positivity)]
        have : (2 : ℝ) * √(C n) = √(4 * C n) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have := mul_le_mul_of_nonneg_left hsq hη.le
      nlinarith [this]
    have hmono := combLindSum_anti (c n) hthr
    have hr0 : 0 ≤ r n := div_nonneg (by nlinarith) hC.le
    calc combLindSum (c' n) η / N n
        = κ n ^ 2 / N n * combLindSum (c n) (η / κ n) := by
          show combLindSum (fun i k => κ n * c n i k) η / N n = _
          rw [combLindSum_const_mul hκn]
          ring
      _ = r n / (N n : ℝ) ^ 2 * combLindSum (c n) (η / κ n) := by rw [hκ2n]
      _ ≤ r n / (N n : ℝ) ^ 2 * combLindSum (c n) (ε * √(N n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = r n * (((N n : ℝ) ^ 2)⁻¹ * combLindSum (c n) (ε * √(N n : ℝ))) := by ring
  -- the cross term of the normalized arrays
  have hW : Tendsto (fun n => (3 + ((N n).factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (N n)), |combCross (c' n) σ|) / (2 * N n)) l (𝓝 0) := by
    have h3 : Tendsto (fun n => (3 / 2 : ℝ) * (N n : ℝ)⁻¹) l (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hNr).const_mul (3 / 2 : ℝ)
      rw [mul_zero] at this
      exact this
    have h4 := (hrt.mul hV).const_mul (1 / 2 : ℝ)
    rw [mul_zero, mul_zero] at h4
    have h5 := h3.add h4
    rw [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hκpos, hκ2, hN.eventually_ge_atTop 2] with n hκn hκ2n hn
    have h2 : (2 : ℝ) ≤ N n := by exact_mod_cast hn
    have hV' : ∑ σ : Equiv.Perm (Fin (N n)), |combCross (c' n) σ| =
        κ n ^ 2 * ∑ σ : Equiv.Perm (Fin (N n)), |combCross (c n) σ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show |combCross (fun i k => κ n * c n i k) σ| = _
      rw [combCross_const_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    rw [hV']
    have h0 : (N n : ℝ) ≠ 0 := by linarith
    have : κ n ^ 2 = r n / (N n : ℝ) ^ 2 * N n := by
      rw [← hκ2n]
      field_simp
    rw [this]
    field_simp
  -- conclusion
  have hinv1 : Tendsto (fun n => 1 / ((N n : ℝ) - 1)) l (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) hNr |>.congr
      fun k => by ring)
  rw [Metric.tendsto_nhds]
  intro γ hγ
  set K : ℝ := T ^ 2 / 2 + 8 * |T| ^ 3 + 1 with hK
  have hK0 : 0 < K := by positivity
  set ρ : ℝ := γ / (4 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  set β : ℝ := |T| * (|T| * (0 + √(ρ ^ 2 + 0) / 2 + 0) + 8 * T ^ 2 * ρ + 32 * |T| * 0)
    with hβ
  have hβγ : β < γ / 2 := by
    have e : β = ρ * (T ^ 2 / 2 + 8 * |T| ^ 3) := by
      rw [hβ]
      simp only [add_zero, zero_add, mul_zero]
      rw [Real.sqrt_sq hρ0.le, ← sq_abs T]
      ring
    have : ρ * (T ^ 2 / 2 + 8 * |T| ^ 3) < ρ * K := by
      rw [hK]; nlinarith
    have h2 : ρ * K = γ / 4 := by rw [hρ]; field_simp
    linarith
  have habs : Tendsto (fun n => |u n|) l (𝓝 |T|) := hut.abs
  have h32 : Tendsto (fun n => 32 * |u n| * combLindSum (c' n) (ρ / 4) / N n) l
      (𝓝 (32 * |T| * 0)) := by
    have := (habs.const_mul 32).mul (hΓ (ρ / 4) (by positivity))
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only
    ring
  have hbound : Tendsto (fun n => |u n| * (|u n| * (combLindSum (c' n) ρ / N n +
      √(ρ ^ 2 + 1 / ((N n : ℝ) - 1)) / 2 + (3 + ((N n).factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (N n)), |combCross (c' n) σ|) / (2 * N n)) +
      8 * u n ^ 2 * ρ + 32 * |u n| * combLindSum (c' n) (ρ / 4) / N n)) l (𝓝 β) :=
    habs.mul (((habs.mul (((hΓ ρ hρ0).add (((tendsto_const_nhds.add hinv1).sqrt).div_const
      2)).add hW)).add (((hut.pow 2).const_mul 8).mul_const ρ)).add h32)
  have hexp : Tendsto (fun n => (Real.exp (-(u n ^ 2 / 2)) : ℂ)) l
      (𝓝 (Real.exp (-(T ^ 2 / 2)) : ℂ)) := by
    have hc : Continuous fun x : ℝ => (Real.exp (-(x ^ 2 / 2)) : ℂ) := by fun_prop
    exact (hc.tendsto T).comp hut
  have hTv : Real.exp (-(T ^ 2 / 2)) = Real.exp (-(v * t ^ 2 / 2)) := by
    rw [hT, mul_pow, Real.sq_sqrt hvpos.le]
    ring_nf
  rw [← hTv]
  filter_upwards [hbound.eventually (gt_mem_nhds hβγ),
    (Metric.tendsto_nhds.1 hexp) (γ / 2) (by positivity), hφ, hN.eventually_ge_atTop 2,
    hrow', hcol', hnorm] with n hb he hφn hn hr hc hnn
  rw [hφn, dist_eq_norm]
  have hqb := norm_combCharFun_sub_exp_le_of_normalized hn hr hc hnn (η := ρ) hρ0.le (u n)
  rw [dist_eq_norm] at he
  calc ‖combCharFun (c' n) (u n) - (Real.exp (-(T ^ 2 / 2)) : ℂ)‖
      ≤ ‖combCharFun (c' n) (u n) - (Real.exp (-(u n ^ 2 / 2)) : ℂ)‖ +
        ‖(Real.exp (-(u n ^ 2 / 2)) : ℂ) - (Real.exp (-(T ^ 2 / 2)) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < γ / 2 + γ / 2 := add_lt_add_of_le_of_lt (hqb.trans hb.le) he
    _ = γ := by ring

end Limit

end EmpiricalProcess
