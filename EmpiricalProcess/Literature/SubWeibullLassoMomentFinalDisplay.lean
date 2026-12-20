/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullLassoMomentPaper

/-!
# The final display of Theorem 4.6 of Kuchibhotla and Chakrabortty (2022) for `α > 1`

Kuchibhotla, A. K. and Chakrabortty, A. (2022). Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression.
*Information and Inference* 11, 1389–1456.

Theorem 4.6 (p. 1420) concerns the Lasso
`β̂ ∈ argmin_β (2n)⁻¹ ∑ᵢ (Yᵢ - Xᵢᵀβ)² + λ ‖β‖₁` (4.29) for independent pairs `(Xᵢ, Yᵢ)` with
`Yᵢ = Xᵢᵀβ₀ + εᵢ`, `∑ᵢ E εᵢ Xᵢ = 0` (4.28), `‖β₀‖₀ ≤ k`, `max_j ‖Xᵢ(j)‖_{ψ_α} ≤ K`
(`0 < α ≤ 2`), `‖εᵢ‖_r = (E |εᵢ| ^ r) ^ (1/r) ≤ K_ε` (`r ≥ 2`), `n ≥ 2`, `k ≥ 1`,
`σ² = max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0`, and the restricted-eigenvalue condition (4.30)
`λ_min(Σₙ) ≥ 54 min_{1 ≤ s ≤ p} (Ξ_{n,s} + 32 k Ξ_{n,s} / s)`, where `Σₙ = n⁻¹ ∑ᵢ E Xᵢ Xᵢᵀ` and
`Ξ_{n,s}` is the level of Theorem 4.4(a) (`rscLevelMarginalPaper`), built from
`Υ_{n,s} = sup_{‖θ‖₀ ≤ s, ‖θ‖₂ ≤ 1} n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²)` (Theorem 4.3). It states that for `L ≥ 1`,
with probability at least `1 - 3 (np)⁻¹ - 3 n⁻¹ - L⁻¹`, the choice
`λₙ = 14√2 σ √(log (np) / n) + C_α K K_ε (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + L) /
n ^ (1 - 1/r)` gives
`‖β̂(λₙ) - β₀‖₂ ≤ (84√2 / λ_min(Σₙ)) σ √(k log (np) / n) +
C_α K K_ε k ^ (1/2) (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + L) / (λ_min(Σₙ) n ^ (1 - 1/r))`.

This file shows that this display is false for every `α > 1`, whatever the constants (with
`c₁ > 0` and `C₁ ≥ 0`), using a moment order `r` that grows with `n`; the theorem allows this,
since `C_α` depends only on `α`. For a fixed `r` the display is not refuted here.

## Main results

* `lassoMomentPenaltyPrinted`, `lassoMomentBoundPrinted`: the penalty and the error bound of the
  display with arbitrary constants `c₁`, `C₁` and `c₂`, `C₂` in place of `14√2`, `C_α` and
  `84√2`, `C_α`.
* `LassoMomentFinalDisplay`: the display with these constants and an arbitrary constant `C'` in
  `Ξ_{n,s}`, under all hypotheses of the theorem. For `0 < α ≤ 2` the paper's statement implies
  it with the paper's constants (all positive).
* `not_lassoMomentFinalDisplay`: for every `α > 1`, `c₁ > 0`, `C₁ ≥ 0` and all `c₂`, `C₂`, `C'`,
  `LassoMomentFinalDisplay α c₁ C₁ c₂ C₂ C'` is false. The counterexample satisfies (4.30) at
  `s = 2` with `k = 1`, and its errors are bounded by `1`.

For `α ≤ 1` the printed display agrees with the corrected form proved in
`EmpiricalProcess.Literature.SubWeibullLassoMomentPaper`
(`meas_exists_lasso_error_gt_le_of_moment_paper_rsc`). In that form the factor
`(log (np)) ^ (1/α)` multiplying `(log (2n)) ^ (1/α)` becomes `(log (np)) ^ (1 / min {α, 1})`,
which for `1 < α ≤ 2` is `log (np)`.

## The counterexample

Fix `N ≥ 16` and put `n = N²`, `p = N`, `w = log N`, `c = w ^ (1/α)`, `η = c / (N - 1)`. The
rows are arranged in `N` blocks of `N` rows; row `i` lies in block `b(i)` and carries an
independent uniform label `uᵢ ∈ {0, …, N - 1}`. A *spike* (`uᵢ = 0`, probability `1/N`) has
`Xᵢ = c e_{b(i)}` and `εᵢ = 1`; otherwise `Xᵢ = e_{b(i)}` and `εᵢ = -η`. Then
`E Xᵢ(j) εᵢ = 0`, `‖Xᵢ(j)‖_{ψ_α} ≤ 2`, `E |εᵢ| ^ r ≤ 2/N` for `r = N` (so `K_ε = (2/N) ^ (1/N)`,
which is at most `1`), `σ² = c² / (N (N - 1))`, attained at every `j`,
`Σₙ = ((c² + N - 1) / N²) I ⪰ (2N)⁻¹ I`, and `Υ_{n,2} ≤ 2/N`; (4.30) holds at `s = 2`, `k = 1`
with `κ = 1/(2N)` once `(log N)⁴ ≤ N / (10¹² (|C'| + 1))`. Take `β₀ = 0`, `K = 2`, `L = 2`.

If block `j` has exactly `m` spikes, then `∑ᵢ Xᵢ(j) εᵢ = m c - (N - m) η ≥ (m - 2) c` while
`∑ᵢ Xᵢ(j) Xᵢ(l) = 0` for `l ≠ j`, and comparing the Lasso objective at a minimizer `β̂` with its
value after a perturbation of `β̂(j)` gives
`(∑ᵢ Xᵢ(j)²) β̂(j) ≥ ∑ᵢ Xᵢ(j) εᵢ - n λₙ`. Here `n λₙ ≤ c₁ c √(6w) + 60 C₁ c²` and the bound is at
most `2N (|c₂| c √(6w) + 60 |C₂| c²) / N²`, with constants not depending on `m`; so every
minimizer violates the bound once `m > √6 (c₁ + 4|c₂|) √w + 60 (C₁ + 4|C₂|) c + 2`. Since
`1/α < 1`, such an `m` with `m ≤ log N` and `13 (4m) ^ m ≤ N` exists for large `N`; this is where
`α > 1` is used. Then a block has exactly `m` spikes with probability at least
`1 - e⁻² > 3/N³ + 3/N² + 1/2`. Thus about `(log n) ^ (1/α)` simultaneous spikes in one block,
an event of probability bounded away from `0`, push the gradient `n⁻¹ ∑ᵢ Xᵢ(j) εᵢ` to order
`(log n) ^ (2/α) / n` times a large constant, beyond the rate `(log n) ^ (2/α) / n` of the
second term of `λₙ`.

## Implementation notes

* `λ_min(Σₙ)` is replaced by any `κ > 0` with `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`, `Υ_{n,s}` by any upper bound
  `Υ`, and the minimum in (4.30) by its value at one `s`; with nonnegative `c₂`, `C₂` each of
  these weakens the hypotheses or the conclusion, so the paper's statement implies
  `LassoMomentFinalDisplay`. The hypothesis `E (Xᵢ(j) εᵢ)² < ∞` is explicit.
* The failure event is that a Lasso minimizer exists and every minimizer violates the bound,
  so the refutation also covers the weaker claim that some minimizer satisfies it.
* `not_lassoMomentFinalDisplay` requires `c₁ > 0` and `C₁ ≥ 0`, so that `λₙ > 0` and a minimizer
  exists; the paper's constants satisfy this.
* The counterexample uses the moment order `r = N = √n`, which grows with `n`; the theorem allows
  any `r ≥ 2` with constants depending only on `α`. For a fixed `r` the factor
  `K_ε / n ^ (1 - 1/r)` is of order `n ^ (1/(2r)) / n` for this design, and the display is not
  refuted here.
* Not formalized here: Theorems 4.5 and 4.6 when the minimum in (4.30) is attained only at
  `s = 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace LassoBlockExample

/-- The Lasso objective with a positive penalty attains its minimum: it is continuous and
exceeds its value at `0` outside the `ℓ^∞` ball of radius `F(0) / λ`. -/
private theorem exists_isMin_lassoObjective {n p : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ β : Fin p → ℝ, ∀ β', lassoObjective X Y lam β ≤ lassoObjective X Y lam β' := by
  set F := lassoObjective X Y lam with hF
  have hF0 : 0 ≤ F 0 := by
    rw [hF]; unfold lassoObjective; positivity
  have hcont : Continuous F := by
    rw [hF]; unfold lassoObjective
    have : ∀ i, Continuous fun β : Fin p → ℝ => X i ⬝ᵥ β := fun i =>
      continuous_const.dotProduct continuous_id
    fun_prop
  set R := F 0 / lam with hR
  have hR0 : 0 ≤ R := div_nonneg hF0 hlam.le
  obtain ⟨β, hβ, hmin⟩ := (isCompact_closedBall (0 : Fin p → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hcont.continuousOn
  refine ⟨β, fun β' => ?_⟩
  by_cases hβ' : β' ∈ Metric.closedBall (0 : Fin p → ℝ) R
  · exact hmin hβ'
  · have h0 : F β ≤ F 0 := hmin (Metric.mem_closedBall_self hR0)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hβ'
    have hnorm : ‖β'‖ ≤ ∑ j, |β' j| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |β' j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h1 : lam * ∑ j, |β' j| ≤ F β' := by
      rw [hF]; unfold lassoObjective
      have : 0 ≤ (∑ i, (Y i - X i ⬝ᵥ β') ^ 2) / (2 * n) := by positivity
      linarith
    have h2 : F 0 < lam * ∑ j, |β' j| := by
      have : F 0 = lam * R := by rw [hR]; field_simp
      rw [this]
      exact mul_lt_mul_of_pos_left (hβ'.trans_le hnorm) hlam
    linarith

/-- A coordinatewise optimality condition for the Lasso. If column `j` of the design is
orthogonal, row by row, to every other column (`Xᵢ(j) Xᵢ(l) = 0` for `l ≠ j`), then every
minimizer `β` of the Lasso objective with penalty `λ ≥ 0` satisfies
`∑ᵢ Xᵢ(j) Yᵢ - n λ ≤ (∑ᵢ Xᵢ(j)²) β(j)`. Proof: compare the objective at `β` and at
`β + t eⱼ` for small `t > 0`. -/
private theorem lasso_coord_le {n p : ℕ} (hn : 0 < n) (X : Fin n → Fin p → ℝ) (Y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (j : Fin p) (horth : ∀ i l, l ≠ j → X i j * X i l = 0)
    {β : Fin p → ℝ} (hmin : ∀ β', lassoObjective X Y lam β ≤ lassoObjective X Y lam β') :
    ∑ i, X i j * Y i - n * lam ≤ (∑ i, X i j ^ 2) * β j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdot : ∀ i, X i j * (X i ⬝ᵥ β) = X i j ^ 2 * β j := by
    intro i
    rw [dotProduct, Finset.mul_sum, Finset.sum_eq_single j]
    · ring
    · intro l _ hl; rw [← mul_assoc, horth i l hl, zero_mul]
    · simp
  set S := ∑ i, X i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set R := ∑ i, X i j * (Y i - X i ⬝ᵥ β) with hRdef
  have hR : R = ∑ i, X i j * Y i - S * β j := by
    rw [hRdef, hS, Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, hdot]
  set Q := ∑ i, (Y i - X i ⬝ᵥ β) ^ 2 with hQ
  set A := ∑ l, |β l| with hA
  have key : ∀ t : ℝ, 0 < t → R ≤ n * lam + t * S / 2 := by
    intro t ht
    have h := hmin (β + Pi.single j t : Fin p → ℝ)
    unfold lassoObjective at h
    have e1 : ∑ i, (Y i - X i ⬝ᵥ (β + Pi.single j t : Fin p → ℝ)) ^ 2 =
        Q - 2 * t * R + t ^ 2 * S := by
      rw [hQ, hRdef, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_add, dotProduct_single]
      ring
    have e2 : ∑ l, |(β + Pi.single j t : Fin p → ℝ) l| ≤ A + t := by
      have hle : ∀ l, |(β + Pi.single j t : Fin p → ℝ) l| ≤ |β l| +
          |(Pi.single j t : Fin p → ℝ) l| := fun l => by
        simp only [Pi.add_apply]; exact abs_add_le _ _
      have hsum : ∑ l, |(Pi.single j t : Fin p → ℝ) l| = t := by
        rw [Finset.sum_eq_single j]
        · simp [abs_of_pos ht]
        · intro l _ hl; simp [hl]
        · simp
      calc ∑ l, |(β + Pi.single j t : Fin p → ℝ) l|
          ≤ ∑ l, (|β l| + |(Pi.single j t : Fin p → ℝ) l|) :=
            Finset.sum_le_sum fun l _ => hle l
        _ = A + t := by rw [Finset.sum_add_distrib, hsum]
    rw [e1] at h
    have h3 : lam * ∑ l, |(β + Pi.single j t : Fin p → ℝ) l| ≤ lam * (A + t) :=
      mul_le_mul_of_nonneg_left e2 hlam
    have h4 : Q / (2 * n) + lam * A ≤ (Q - 2 * t * R + t ^ 2 * S) / (2 * n) + lam * (A + t) :=
      h.trans (by linarith)
    have h5 : 0 ≤ (- 2 * t * R + t ^ 2 * S) / (2 * n) + lam * t := by
      have e : (Q - 2 * t * R + t ^ 2 * S) / (2 * n) =
          Q / (2 * n) + (- 2 * t * R + t ^ 2 * S) / (2 * n) := by ring
      rw [e] at h4
      linarith
    have h6 : 0 ≤ - 2 * t * R + t ^ 2 * S + 2 * n * lam * t := by
      have e : (- 2 * t * R + t ^ 2 * S) / (2 * n) + lam * t =
          (- 2 * t * R + t ^ 2 * S + 2 * n * lam * t) / (2 * n) := by
        field_simp
      have h2n : (0 : ℝ) < 2 * n := by positivity
      have := mul_nonneg h5 h2n.le
      rwa [e, div_mul_cancel₀ _ h2n.ne'] at this
    have h7 : t * (2 * R) ≤ t * (2 * (n * lam + t * S / 2)) := by nlinarith
    linarith [le_of_mul_le_mul_left h7 ht]
  have hRle : R ≤ n * lam := by
    by_contra hcon
    rw [not_le] at hcon
    set t := (R - n * lam) / (S + 1) with ht
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have h := key t ht0
    have : t * (S + 1) = R - n * lam := by rw [ht]; field_simp
    nlinarith
  rw [hR] at hRle
  linarith

/-- `‖β‖₂ ≥ |β(j)|`. -/
private theorem abs_le_sqrt_dotProduct {p : ℕ} (β : Fin p → ℝ) (j : Fin p) :
    |β j| ≤ √(β ⬝ᵥ β) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [dotProduct]
  have := Finset.single_le_sum (f := fun l => β l * β l) (fun l _ => mul_self_nonneg (β l))
    (Finset.mem_univ j)
  simpa [sq] using this

/-- The choice `r ≤ (M + 1) L ^ q` with `L = log (2n) ≥ A ^ (1/δ)` gives
`13 (4r) ^ r ≤ n` and `r ≤ log n`. -/
private theorem block_count_le {q δ M A L : ℝ} {n r : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : δ = (1 - q) / 2) (hM1 : 1 ≤ M)
    (hA : A = (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) + 4) (hn0 : (0 : ℝ) < n)
    (hL : L = Real.log (2 * n)) (hLA : A ^ (1 / δ) ≤ L) (hr1 : (1 : ℝ) ≤ r)
    (hr3 : (r : ℝ) ≤ (M + 1) * L ^ q) :
    13 * (4 * r : ℝ) ^ r ≤ n ∧ (r : ℝ) ≤ Real.log n := by
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hqδ : q + δ + δ = 1 := by rw [hδ]; ring
  have hlogM : 0 ≤ Real.log (4 * (M + 1)) := Real.log_nonneg (by linarith)
  have hA4 : 4 ≤ A := by
    have : 0 ≤ (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) := by positivity
    linarith
  have hAL : A ≤ A ^ (1 / δ) := by
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0, hδ]; linarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ A) h1
  have hL0 : 0 < L := by linarith
  have hLq1 : 1 ≤ L ^ q := Real.one_le_rpow (by linarith) hq0.le
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog4r : Real.log (4 * r) ≤ Real.log (4 * (M + 1)) + L ^ δ / δ := by
    have h1 : Real.log (4 * r) ≤ Real.log (4 * (M + 1) * L ^ q) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by positivity : 4 * (M + 1) ≠ 0) (by positivity : L ^ q ≠ 0),
      Real.log_rpow hL0] at h1
    have h2 : q * Real.log L ≤ Real.log L :=
      mul_le_of_le_one_left (Real.log_nonneg (by linarith)) hq1.le
    have h3 := Real.log_le_rpow_div hL0.le hδ0
    linarith
  have hlog4r0 : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
  have hLqδ : L ^ q ≤ L ^ (q + δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hLqδ1 : 1 ≤ L ^ (q + δ) := le_trans hLq1 hLqδ
  have hsplit : L ^ q * L ^ δ = L ^ (q + δ) := (Real.rpow_add hL0 q δ).symm
  have hsplit2 : L ^ (q + δ) * L ^ δ = L := by
    rw [← Real.rpow_add hL0, hqδ, Real.rpow_one]
  have hrlog : r * Real.log (4 * r) ≤ (A - 4) * L ^ (q + δ) := by
    calc r * Real.log (4 * r) ≤ ((M + 1) * L ^ q) * (Real.log (4 * (M + 1)) + L ^ δ / δ) :=
          mul_le_mul hr3 hlog4r hlog4r0 (by positivity)
      _ = (M + 1) * (Real.log (4 * (M + 1)) * L ^ q + L ^ (q + δ) / δ) := by
          rw [← hsplit]; ring
      _ ≤ (M + 1) * (Real.log (4 * (M + 1)) * L ^ (q + δ) + L ^ (q + δ) / δ) := by gcongr
      _ = (A - 4) * L ^ (q + δ) := by rw [hA]; ring
  have hAδ : A ≤ L ^ δ := by
    calc A = (A ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ L ^ δ := Real.rpow_le_rpow (by positivity) hLA hδ0.le
  have hAL' : A * L ^ (q + δ) ≤ L := by
    calc A * L ^ (q + δ) ≤ L ^ δ * L ^ (q + δ) := by gcongr
      _ = L := by rw [mul_comm, hsplit2]
  have hlog13 : Real.log 13 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h27
    linarith
  have hlogn : L - 1 ≤ Real.log n := by
    have : L = Real.log 2 + Real.log n := by rw [hL, Real.log_mul (by norm_num) hn0.ne']
    have := Real.log_two_lt_d9
    linarith
  have hlogsum : Real.log 13 + r * Real.log (4 * r) ≤ Real.log n := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hn0, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    exact hlogsum
  · have h4 : 1 ≤ Real.log (4 * r) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith
    have : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num)
    nlinarith

/-- For `m ≥ 1` and `N ≥ 13 (4m) ^ m`, the probability `q = C(N, m) N⁻ᵐ (1 - 1/N) ^ (N - m)` that
a block of `N` rows has exactly `m` spikes (each row a spike with probability `1/N`) satisfies
`N q ≥ 2`. -/
private theorem block_prob_lower {N m : ℕ} (hm : 1 ≤ m) (hN : 13 * (4 * m : ℝ) ^ m ≤ N) :
    2 ≤ N * ((N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m : 4 * (m : ℝ) ≤ (4 * m) ^ m := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4 * m) hm
    simpa using this
  have hN52 : 52 * (m : ℝ) ≤ N := by nlinarith
  have hmN : m ≤ N := by exact_mod_cast (show (m : ℝ) ≤ N by linarith)
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hch := Nat.pow_le_choose (α := ℝ) m N
  have hsub : ((N + 1 - m : ℕ) : ℝ) = N + 1 - m := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub] at hch
  have hfact : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hfact0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hhalf : (N : ℝ) / 2 ≤ N + 1 - m := by linarith
  have hc1 : 1 / (2 * (m : ℝ)) ^ m ≤ (N.choose m : ℝ) * (1 / N) ^ m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hch (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hfact0]
    calc 1 / (2 * (m : ℝ)) ^ m * m.factorial ≤ 1 / (2 * (m : ℝ)) ^ m * (m : ℝ) ^ m := by
          gcongr
      _ = (1 / 2 : ℝ) ^ m := by
          rw [div_mul_eq_mul_div, one_mul, ← div_pow]
          congr 1
          field_simp
      _ = ((N : ℝ) / 2 * (1 / N)) ^ m := by
          congr 1
          field_simp
      _ = ((N : ℝ) / 2) ^ m * (1 / N) ^ m := mul_pow _ _ _
      _ ≤ (N + 1 - m) ^ m * (1 / N) ^ m := by gcongr
  have hc2 : Real.exp (-1) ≤ (((N : ℝ) - 1) / N) ^ (N - m) := by
    have hq0 : (0 : ℝ) < ((N : ℝ) - 1) / N := by
      apply div_pos <;> linarith
    have hq1 : ((N : ℝ) - 1) / N ≤ 1 := by rw [div_le_one hN0]; linarith
    have hmono : (((N : ℝ) - 1) / N) ^ (N - 1) ≤ (((N : ℝ) - 1) / N) ^ (N - m) :=
      pow_le_pow_of_le_one hq0.le hq1 (by omega)
    refine le_trans ?_ hmono
    have hk : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk0 : (0 : ℝ) < N - 1 := by linarith
    have hexp : (1 + 1 / ((N : ℝ) - 1)) ^ (N - 1) ≤ Real.exp 1 := by
      calc (1 + 1 / ((N : ℝ) - 1)) ^ (N - 1) ≤ Real.exp (1 / ((N : ℝ) - 1)) ^ (N - 1) := by
            gcongr
            linarith [Real.add_one_le_exp (1 / ((N : ℝ) - 1))]
        _ = Real.exp 1 := by
            rw [← Real.exp_natCast_mul, hk]
            congr 1
            field_simp
    have hrecip : ((N : ℝ) - 1) / N = (1 + 1 / ((N : ℝ) - 1))⁻¹ := by
      field_simp
      ring
    rw [hrecip, inv_pow, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hprod : Real.exp (-1) / (2 * (m : ℝ)) ^ m ≤
      (N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m) := by
    have := mul_le_mul hc1 hc2 (by positivity) (by positivity)
    calc Real.exp (-1) / (2 * (m : ℝ)) ^ m = 1 / (2 * (m : ℝ)) ^ m * Real.exp (-1) := by ring
      _ ≤ _ := this
  have h2m : 2 * (2 * (m : ℝ)) ^ m ≤ (4 * m) ^ m := by
    have e : (4 * (m : ℝ)) ^ m = 2 ^ m * (2 * m) ^ m := by
      rw [← mul_pow]; ring_nf
    rw [e]
    have : (2 : ℝ) ≤ 2 ^ m := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    gcongr
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : (0 : ℝ) < (2 * m) ^ m := by positivity
  have e26 : 26 * (2 * (m : ℝ)) ^ m * (Real.exp (-1) / (2 * (m : ℝ)) ^ m) =
      26 / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp
  calc (2 : ℝ) ≤ 26 * (2 * (m : ℝ)) ^ m * (Real.exp (-1) / (2 * (m : ℝ)) ^ m) := by
        rw [e26, le_div_iff₀ he0]
        linarith
    _ ≤ N * (Real.exp (-1) / (2 * (m : ℝ)) ^ m) := by
        gcongr
        nlinarith
    _ ≤ _ := by gcongr

/-- `(1 - q) ^ N ≤ e⁻²` when `q ≤ 1` and `N q ≥ 2`. -/
private theorem one_sub_pow_le {q : ℝ} {N : ℕ} (hNq : 2 ≤ N * q) (hq1 : q ≤ 1) :
    (1 - q) ^ N ≤ Real.exp (-2) := by
  calc (1 - q) ^ N ≤ Real.exp (-q) ^ N :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) N
    _ = Real.exp (-(N * q)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)

/-- `e⁻² < 7/50`. -/
private theorem exp_neg_two_lt : Real.exp (-2) < 7 / 50 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num), h2]
  nlinarith

/-- Parameters of the counterexample: for `α > 1`, `A₁, A₂ ≥ 0` and `ε₀ > 0` there are `N ≥ 16`
and `m ≥ 1` with `13 (4m) ^ m ≤ N`, `m ≤ log N`, `(log N) ^ 4 ≤ ε₀ N` and
`A₁ √(log N) + A₂ (log N) ^ (1/α) + 2 < m`. -/
private theorem exists_blockParams {α : ℝ} (hα : 1 < α) {A₁ A₂ ε₀ : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hε₀ : 0 < ε₀) :
    ∃ N m : ℕ, 16 ≤ N ∧ 1 ≤ m ∧ 13 * (4 * m : ℝ) ^ m ≤ N ∧ (m : ℝ) ≤ Real.log N ∧
      Real.log N ^ 4 ≤ ε₀ * N ∧
      A₁ * √(Real.log N) + A₂ * Real.log N ^ (1 / α) + 2 < m := by
  set q := max (1 / 2 : ℝ) (1 / α) with hq
  have hq0 : 0 < q := lt_max_of_lt_left (by norm_num)
  have hαq : 1 / α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  have hq1 : q < 1 := max_lt (by norm_num) hαq
  set δ := (1 - q) / 2 with hδ
  set M := A₁ + A₂ + 3 with hM
  have hM1 : 1 ≤ M := by linarith
  set A := (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) + 4 with hA
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hsq : Tendsto (fun n : ℕ => Real.log (2 * n) ^ 4 / (2 * n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    refine h.congr fun n => ?_
    simp
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hLt.eventually_ge_atTop (A ^ (1 / δ))).and
    (hsq.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε₀ / 2)))).and
    (eventually_ge_atTop 16) |>.exists
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log (2 * N) with hL
  have hw1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hwL : Real.log N ≤ L := Real.log_le_log hN0 (by linarith)
  have hL1 : 1 ≤ L := hw1.trans hwL
  have hLq1 : 1 ≤ L ^ q := Real.one_le_rpow hL1 hq0.le
  have hsqrt : √(Real.log N) ≤ L ^ q := by
    rw [Real.sqrt_eq_rpow]
    calc Real.log N ^ (1 / 2 : ℝ) ≤ Real.log N ^ q :=
          Real.rpow_le_rpow_of_exponent_le hw1 (le_max_left _ _)
      _ ≤ L ^ q := Real.rpow_le_rpow (by linarith) hwL hq0.le
  have hpow : Real.log N ^ (1 / α) ≤ L ^ q :=
    calc Real.log N ^ (1 / α) ≤ Real.log N ^ q :=
          Real.rpow_le_rpow_of_exponent_le hw1 (le_max_right _ _)
      _ ≤ L ^ q := Real.rpow_le_rpow (by linarith) hwL hq0.le
  set m := ⌈(A₁ + A₂) * L ^ q⌉₊ + 3 with hm
  have hm1 : (A₁ + A₂) * L ^ q ≤ ⌈(A₁ + A₂) * L ^ q⌉₊ := Nat.le_ceil _
  have hm2 : (⌈(A₁ + A₂) * L ^ q⌉₊ : ℝ) < (A₁ + A₂) * L ^ q + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmr : (m : ℝ) = ⌈(A₁ + A₂) * L ^ q⌉₊ + 3 := by rw [hm]; push_cast; ring
  have hm_one : (1 : ℝ) ≤ m := by
    rw [hmr]; have := Nat.cast_nonneg (α := ℝ) ⌈(A₁ + A₂) * L ^ q⌉₊; linarith
  have hm3 : (m : ℝ) ≤ (M + 1) * L ^ q := by
    rw [hmr, hM]; nlinarith
  obtain ⟨h13, hmw⟩ := block_count_le hq0 hq1 hδ hM1 hA hN0 hL hN1 hm_one hm3
  refine ⟨N, m, hN3, by omega, h13, hmw, ?_, ?_⟩
  · have hL4 : L ^ 4 < ε₀ * N := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).1 hN2
      linarith
    have : Real.log N ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by linarith) hwL 4
    linarith
  · have h1 : A₁ * √(Real.log N) ≤ A₁ * L ^ q := mul_le_mul_of_nonneg_left hsqrt hA₁
    have h2 : A₂ * Real.log N ^ (1 / α) ≤ A₂ * L ^ q := mul_le_mul_of_nonneg_left hpow hA₂
    rw [hmr]
    nlinarith

section Design

variable (N : ℕ) [NeZero N]

/-- The sample space: `ω j k ∈ {0, …, N - 1}` is the label of row `k` of block `j`. -/
abbrev BlockSpace := Fin N → Fin N → Fin N

/-- The uniform law on `{0, …, N - 1}`. -/
noncomputable abbrev labelLaw : Measure (Fin N) := uniformOn univ

/-- `N²` independent uniform labels. -/
noncomputable abbrev blockLaw : Measure (BlockSpace N) :=
  Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => labelLaw N

/-- The block of row `i`. -/
def rowBlock (i : Fin (N * N)) : Fin N := (finProdFinEquiv.symm i).1

/-- The position of row `i` within its block. -/
def rowPos (i : Fin (N * N)) : Fin N := (finProdFinEquiv.symm i).2

/-- The nonzero covariate of a row with label `u`: `c` on a spike (`u = 0`), `1` otherwise. -/
noncomputable def blockCov (c : ℝ) (u : Fin N) : ℝ := if u = 0 then c else 1

/-- The error of a row with label `u`: `1` on a spike, `-c / (N - 1)` otherwise. -/
noncomputable def blockErr (c : ℝ) (u : Fin N) : ℝ := if u = 0 then 1 else -(c / ((N : ℝ) - 1))

/-- The covariate vector of row `i`: `blockCov` in the coordinate of its block, `0` elsewhere. -/
noncomputable def blockX (c : ℝ) (i : Fin (N * N)) (ω : BlockSpace N) : Fin N → ℝ :=
  fun l => if l = rowBlock N i then blockCov N c (ω (rowBlock N i) (rowPos N i)) else 0

/-- The error of row `i`. -/
noncomputable def blockE (c : ℝ) (i : Fin (N * N)) (ω : BlockSpace N) : ℝ :=
  blockErr N c (ω (rowBlock N i) (rowPos N i))

omit [NeZero N] in
/-- Sums over rows are sums over blocks and positions. -/
private theorem sum_rows (g : Fin N → Fin N → ℝ) :
    ∑ i : Fin (N * N), g (rowBlock N i) (rowPos N i) = ∑ j, ∑ k, g j k := by
  rw [← Fintype.sum_prod_type']
  exact finProdFinEquiv.symm.sum_comp (fun x => g x.1 x.2)

/-- Integrals under the uniform label law, split at the spike label `0`. -/
private theorem integral_labelLaw (f : Fin N → ℝ) {B : ℝ} (hB : ∀ u : Fin N, u ≠ 0 → f u = B) :
    ∫ u, f u ∂labelLaw N = (f 0 + (N - 1) * B) / N := by
  have hreal : ∀ u : Fin N, (labelLaw N).real {u} = 1 / N := by
    intro u
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
    simp
  rw [integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)),
    Finset.sum_congr rfl fun u hu => hB u (Finset.ne_of_mem_erase hu), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub NeZero.one_le]
  push_cast
  ring

/-- Integrals of a function of one label. -/
private theorem integral_blockLaw_comp (j k : Fin N) (f : Fin N → ℝ) :
    ∫ ω, f (ω j k) ∂blockLaw N = ∫ u, f u ∂labelLaw N := by
  rw [integral_comp_eval (μ := fun _ : Fin N => Measure.pi fun _ : Fin N => labelLaw N)
    (i := j) (f := fun g : Fin N → Fin N => f (g k))
    (measurable_of_finite _).aestronglyMeasurable]
  exact integral_comp_eval (μ := fun _ : Fin N => labelLaw N) (i := k)
    (measurable_of_finite f).aestronglyMeasurable

/-- Integrals of a function of the label of row `i`. -/
private theorem integral_row (i : Fin (N * N)) {F : BlockSpace N → ℝ} (f : Fin N → ℝ)
    (h : ∀ ω, F ω = f (ω (rowBlock N i) (rowPos N i))) :
    ∫ ω, F ω ∂blockLaw N = ∫ u, f u ∂labelLaw N :=
  (integral_congr_ae (ae_of_all _ h)).trans (integral_blockLaw_comp N _ _ f)

private theorem lintegral_blockLaw_comp (j k : Fin N) (f : Fin N → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∫⁻ ω, ENNReal.ofReal (f (ω j k)) ∂blockLaw N = ENNReal.ofReal (∫ u, f u ∂labelLaw N) := by
  rw [← integral_blockLaw_comp N j k f]
  exact (ofReal_integral_eq_lintegral_ofReal (f := fun ω : BlockSpace N => f (ω j k))
    Integrable.of_finite (ae_of_all _ fun ω => hf (ω j k))).symm

/-- `Var f ≤ E f²` under the label law. -/
private theorem integral_sub_integral_sq_le (f : Fin N → ℝ) :
    ∫ u, (f u - ∫ u', f u' ∂labelLaw N) ^ 2 ∂labelLaw N ≤ ∫ u, f u ^ 2 ∂labelLaw N := by
  set a := ∫ u', f u' ∂labelLaw N with ha
  have e : ∫ u, (f u - a) ^ 2 ∂labelLaw N = ∫ u, f u ^ 2 ∂labelLaw N - a ^ 2 := by
    have h1 : ∀ u, (f u - a) ^ 2 = f u ^ 2 - 2 * a * f u + a ^ 2 := fun u => by ring
    simp only [h1]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, ← ha]
    simp
    ring
  rw [e]
  nlinarith [sq_nonneg a]

/-- The pairs `(Xᵢ, εᵢ)` are independent. -/
private theorem iIndepFun_block (c : ℝ) :
    iIndepFun (fun i ω => (blockX N c i ω, blockE N c i ω)) (blockLaw N) := by
  have h := iIndepFun_uncurry_infinitePi' (fun (_ : Fin N) (_ : Fin N) => labelLaw N)
    (X := fun (j _ : Fin N) (u : Fin N) =>
      ((fun l => if l = j then blockCov N c u else 0 : Fin N → ℝ), blockErr N c u))
    fun _ _ => measurable_of_finite _
  simp only [Measure.infinitePi_eq_pi] at h
  exact h.precomp finProdFinEquiv.symm.injective

/-- `Xᵢᵀθ = blockCov(label) θ(block)`. -/
private theorem blockX_dotProduct (c : ℝ) (i : Fin (N * N)) (ω : BlockSpace N)
    (θ : Fin N → ℝ) :
    blockX N c i ω ⬝ᵥ θ = blockCov N c (ω (rowBlock N i) (rowPos N i)) * θ (rowBlock N i) := by
  simp [blockX, dotProduct, ite_mul]

/-- `Xᵢ(j) Xᵢ(l) = 0` for `l ≠ j`. -/
private theorem blockX_mul_blockX (c : ℝ) (i : Fin (N * N)) (ω : BlockSpace N) {j l : Fin N}
    (hl : l ≠ j) : blockX N c i ω j * blockX N c i ω l = 0 := by
  unfold blockX
  split_ifs with h1 h2
  · exact absurd (h2.trans h1.symm) hl
  · simp
  · simp
  · simp

section Moments

variable {N}

/-- `E X(j) ε = 0` for the row law (with `N ≥ 2`). -/
private theorem integral_cov_mul_err (hN : 2 ≤ N) (c : ℝ) :
    ∫ u, blockCov N c u * blockErr N c u ∂labelLaw N = 0 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [integral_labelLaw N _ (B := -(c / ((N : ℝ) - 1)))]
  · simp only [blockCov, blockErr, ↓reduceIte]
    field_simp
    ring
  · intro u hu; simp [blockCov, blockErr, hu]

private theorem integral_cov_mul_err_sq (hN : 2 ≤ N) (c : ℝ) :
    ∫ u, (blockCov N c u * blockErr N c u) ^ 2 ∂labelLaw N = c ^ 2 / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  rw [integral_labelLaw N _ (B := (c / ((N : ℝ) - 1)) ^ 2)]
  · simp only [blockCov, blockErr, ↓reduceIte]
    field_simp
    ring
  · intro u hu; simp [blockCov, blockErr, hu]

private theorem integral_cov_sq (c : ℝ) :
    ∫ u, blockCov N c u ^ 2 ∂labelLaw N = (c ^ 2 + (N - 1)) / N := by
  rw [integral_labelLaw N _ (B := 1)]
  · simp [blockCov]
  · intro u hu; simp [blockCov, hu]

private theorem integral_cov_pow_four (c : ℝ) :
    ∫ u, (blockCov N c u ^ 2) ^ 2 ∂labelLaw N = (c ^ 4 + (N - 1)) / N := by
  rw [integral_labelLaw N _ (B := 1)]
  · simp [blockCov]; ring
  · intro u hu; simp [blockCov, hu]

end Moments

section Hypotheses

variable {N}

/-- `E Xᵢ(j) εᵢ = 0`. -/
private theorem integral_blockX_mul_blockE (hN : 2 ≤ N) (c : ℝ) (i : Fin (N * N)) (j : Fin N) :
    ∫ ω, blockX N c i ω j * blockE N c i ω ∂blockLaw N = 0 := by
  have h : ∀ ω : BlockSpace N, blockX N c i ω j * blockE N c i ω =
      (fun u => if j = rowBlock N i then blockCov N c u * blockErr N c u else 0)
        (ω (rowBlock N i) (rowPos N i)) := fun ω => by
    simp only [blockX, blockE]; split_ifs <;> simp
  refine (integral_row N i
    (fun u => if j = rowBlock N i then blockCov N c u * blockErr N c u else 0) h).trans ?_
  split_ifs
  · exact integral_cov_mul_err hN c
  · simp

/-- `n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) = c² / (N (N - 1))` for every `j`. -/
private theorem variance_block (hN : 2 ≤ N) (c : ℝ) (j : Fin N) :
    (∑ i, ∫ ω, (blockX N c i ω j * blockE N c i ω -
        ∫ ω', blockX N c i ω' j * blockE N c i ω' ∂blockLaw N) ^ 2 ∂blockLaw N) /
        ((N * N : ℕ) : ℝ) = c ^ 2 / (N * ((N : ℝ) - 1)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have h : ∀ i : Fin (N * N), ∫ ω, (blockX N c i ω j * blockE N c i ω -
      ∫ ω', blockX N c i ω' j * blockE N c i ω' ∂blockLaw N) ^ 2 ∂blockLaw N =
      if j = rowBlock N i then c ^ 2 / ((N : ℝ) - 1) else 0 := by
    intro i
    rw [integral_blockX_mul_blockE hN]
    have h1 : ∀ ω : BlockSpace N, (blockX N c i ω j * blockE N c i ω - 0) ^ 2 =
        (fun u => if j = rowBlock N i then (blockCov N c u * blockErr N c u) ^ 2 else 0)
          (ω (rowBlock N i) (rowPos N i)) := fun ω => by
      simp only [blockX, blockE]; split_ifs <;> simp
    refine (integral_row N i
      (fun u => if j = rowBlock N i then (blockCov N c u * blockErr N c u) ^ 2 else 0)
        h1).trans ?_
    split_ifs
    · exact integral_cov_mul_err_sq hN c
    · simp
  simp only [h]
  rw [sum_rows N (fun b _ => if j = b then c ^ 2 / ((N : ℝ) - 1) else 0)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  push_cast
  field_simp

/-- `Σₙ = ((c² + N - 1) / N²) I`. -/
private theorem averageGramMatrix_block (c : ℝ) :
    averageGramMatrix (blockLaw N) (blockX N c) = fun j l =>
      if j = l then (c ^ 2 + (N - 1)) / ((N : ℝ) * N) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  funext j l
  have h : ∀ i : Fin (N * N), ∫ ω, blockX N c i ω j * blockX N c i ω l ∂blockLaw N =
      if j = l ∧ j = rowBlock N i then (c ^ 2 + (N - 1)) / N else 0 := by
    intro i
    have h1 : ∀ ω : BlockSpace N, blockX N c i ω j * blockX N c i ω l =
        (fun u => if j = l ∧ j = rowBlock N i then blockCov N c u ^ 2 else 0)
          (ω (rowBlock N i) (rowPos N i)) := fun ω => by
      by_cases hj : j = rowBlock N i
      · subst hj
        by_cases hl : l = rowBlock N i
        · subst hl; simp [blockX, sq]
        · simp [blockX, hl, Ne.symm hl]
      · simp [blockX, hj]
    refine (integral_row N i
      (fun u => if j = l ∧ j = rowBlock N i then blockCov N c u ^ 2 else 0) h1).trans ?_
    split_ifs
    · exact integral_cov_sq c
    · simp
  simp only [averageGramMatrix, h]
  rw [sum_rows N (fun b _ => if j = l ∧ j = b then (c ^ 2 + (N - 1)) / (N : ℝ) else 0)]
  by_cases hjl : j = l
  · simp only [hjl, true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast
    field_simp
  · simp [hjl]

/-- `θᵀ Σₙ θ ≥ ‖θ‖₂² / (2N)` for `N ≥ 2`. -/
private theorem le_dotProduct_averageGramMatrix_block (hN : 2 ≤ N) (c : ℝ) (θ : Fin N → ℝ) :
    1 / (2 * N) * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix (blockLaw N) (blockX N c) *ᵥ θ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [averageGramMatrix_block]
  have hd : 1 / (2 * N) ≤ (c ^ 2 + (N - 1)) / ((N : ℝ) * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg c]
  simp only [dotProduct, mulVec, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  nlinarith [mul_self_nonneg (θ j)]

/-- `n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²) ≤ (c⁴ + N - 1) / N²` for `θᵀθ ≤ 1`. -/
private theorem variance_sq_blockX_le (c : ℝ) {θ : Fin N → ℝ} (hθ : θ ⬝ᵥ θ ≤ 1) :
    (∑ i, ∫ ω, ((blockX N c i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (blockX N c i ω' ⬝ᵥ θ) ^ 2 ∂blockLaw N) ^ 2 ∂blockLaw N) / ((N * N : ℕ) : ℝ) ≤
      (c ^ 4 + (N - 1)) / ((N : ℝ) * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hterm : ∀ i : Fin (N * N), ∫ ω, ((blockX N c i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (blockX N c i ω' ⬝ᵥ θ) ^ 2 ∂blockLaw N) ^ 2 ∂blockLaw N ≤
      θ (rowBlock N i) ^ 4 * ((c ^ 4 + (N - 1)) / N) := by
    intro i
    simp only [blockX_dotProduct]
    rw [integral_blockLaw_comp N (rowBlock N i) (rowPos N i)
      (fun u => (blockCov N c u * θ (rowBlock N i)) ^ 2)]
    rw [integral_blockLaw_comp N (rowBlock N i) (rowPos N i)
      (fun u => ((blockCov N c u * θ (rowBlock N i)) ^ 2 -
        ∫ u', (blockCov N c u' * θ (rowBlock N i)) ^ 2 ∂labelLaw N) ^ 2)]
    refine (integral_sub_integral_sq_le N _).trans (le_of_eq ?_)
    have e : ∀ u, ((blockCov N c u * θ (rowBlock N i)) ^ 2) ^ 2 =
        θ (rowBlock N i) ^ 4 * (blockCov N c u ^ 2) ^ 2 := fun u => by ring
    simp only [e]
    rw [integral_const_mul, integral_cov_pow_four]
  have hθj : ∀ j, θ j ^ 4 ≤ θ j ^ 2 := by
    intro j
    have h1 : θ j ^ 2 ≤ θ ⬝ᵥ θ := by
      rw [dotProduct]
      have := Finset.single_le_sum (f := fun l => θ l * θ l) (fun l _ => mul_self_nonneg (θ l))
        (Finset.mem_univ j)
      simpa [sq] using this
    have h2 : θ j ^ 2 ≤ 1 := h1.trans hθ
    nlinarith [sq_nonneg (θ j)]
  have hsum4 : ∑ j, θ j ^ 4 ≤ 1 := by
    calc ∑ j, θ j ^ 4 ≤ ∑ j, θ j ^ 2 := Finset.sum_le_sum fun j _ => hθj j
      _ = θ ⬝ᵥ θ := by simp [dotProduct, sq]
      _ ≤ 1 := hθ
  have hK : 0 ≤ (c ^ 4 + (N - 1)) / (N : ℝ) := by
    apply div_nonneg _ hN0.le; nlinarith [pow_two_nonneg (c ^ 2)]
  have hNN : (0 : ℝ) < ((N * N : ℕ) : ℝ) := by push_cast; positivity
  rw [div_le_div_iff₀ hNN (by positivity)]
  calc (∑ i, ∫ ω, ((blockX N c i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (blockX N c i ω' ⬝ᵥ θ) ^ 2 ∂blockLaw N) ^ 2 ∂blockLaw N) * ((N : ℝ) * N)
      ≤ (∑ i : Fin (N * N), θ (rowBlock N i) ^ 4 * ((c ^ 4 + (N - 1)) / N)) * ((N : ℝ) * N) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
    _ = (∑ j, θ j ^ 4) * (c ^ 4 + (N - 1)) * ((N * N : ℕ) : ℝ) := by
        rw [sum_rows N (fun b _ => θ b ^ 4 * ((c ^ 4 + (N - 1)) / N))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        push_cast
        field_simp
    _ ≤ 1 * (c ^ 4 + (N - 1)) * ((N * N : ℕ) : ℝ) := by
        gcongr
    _ = (c ^ 4 + (N - 1)) * ((N * N : ℕ) : ℝ) := by ring

end Hypotheses

section Tails

variable {N}

/-- `e^{1/2} < 33/20`. -/
private theorem exp_half_lt : Real.exp (1 / 2) < 33 / 20 := by
  have h := Real.exp_one_lt_d9
  have hz : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [sq_nonneg (Real.exp (1 / 2) - 33 / 20)]

/-- `‖Xᵢ(j)‖_{ψ_α} ≤ 2` for `c = (log N) ^ (1/α)`, `α ≥ 1`, `N ≥ 16`. -/
private theorem orliczNorm_blockX_le {α : ℝ} (hα : 1 ≤ α) (hN : 16 ≤ N) (i : Fin (N * N))
    (j : Fin N) :
    orliczNorm (psiExp α) (fun ω => blockX N (Real.log N ^ (1 / α)) i ω j) (blockLaw N) ≤
      ENNReal.ofReal 2 := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  set c := Real.log N ^ (1 / α) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hj : j = rowBlock N i
  · rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by simp]
    refine orliczNorm_le_of_lintegral (by norm_num) ?_
    have hf : ∀ u : Fin N, 0 ≤ psiExp α (|blockCov N c u| / 2) :=
      fun u => psiExp_nonneg (by positivity)
    have h : ∀ ω : BlockSpace N, ENNReal.ofReal (psiExp α (|blockX N c i ω j| / (2 : ℝ≥0))) =
        ENNReal.ofReal ((fun u => psiExp α (|blockCov N c u| / 2))
          (ω (rowBlock N i) (rowPos N i))) := fun ω => by
      simp [blockX, hj]
    rw [lintegral_congr h, lintegral_blockLaw_comp N _ _ _ hf,
      integral_labelLaw N _ (B := psiExp α (1 / 2))]
    · rw [ENNReal.ofReal_le_one, div_le_one hN0]
      -- the spike term
      have hcα : (c / 2) ^ α ≤ Real.log N / 2 := by
        rw [Real.div_rpow hc0 (by norm_num), hc, ← Real.rpow_mul hlog,
          one_div_mul_cancel (by linarith), Real.rpow_one]
        have h2 : (2 : ℝ) ≤ 2 ^ α := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα
        exact div_le_div_of_nonneg_left hlog (by norm_num) h2
      set y := Real.exp (Real.log N / 2) with hy
      have hy2 : y ^ 2 = N := by
        rw [hy, ← Real.exp_natCast_mul]; norm_num
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hN0]
      have hy0 : 0 < y := Real.exp_pos _
      have hy4 : 4 ≤ y := by nlinarith
      have h1 : psiExp α (|blockCov N c 0| / 2) ≤ y - 1 := by
        simp only [blockCov, ↓reduceIte, abs_of_nonneg hc0, psiExp]
        have := Real.exp_le_exp.2 hcα
        linarith
      -- the other rows
      have hhalf : (1 / 2 : ℝ) ^ α ≤ 1 / 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num) hα
      have h2 : psiExp α (1 / 2) ≤ 13 / 20 := by
        simp only [psiExp]
        have := Real.exp_le_exp.2 hhalf
        have := exp_half_lt
        linarith
      have h3 : 0 ≤ psiExp α (1 / 2) := psiExp_nonneg (by norm_num)
      have hN1 : (0 : ℝ) ≤ N - 1 := by linarith
      nlinarith
    · intro u hu
      simp [blockCov, hu]
  · exact LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one hα fun ω => by
      simp [blockX, hj]

/-- `E |εᵢ| ^ r ≤ 2/N = ((2/N) ^ (1/r)) ^ r` for `0 < c`, `c⁴ ≤ N`, `N ≥ 16`, `r ≥ 2`. -/
private theorem lintegral_blockE_rpow_le (hN : 16 ≤ N) {c r : ℝ} (hc : 0 < c)
    (hc4 : c ^ 4 ≤ N) (hr : 2 ≤ r) (i : Fin (N * N)) :
    ∫⁻ ω, ENNReal.ofReal (|blockE N c i ω| ^ r) ∂blockLaw N ≤
      ENNReal.ofReal (((2 / N : ℝ) ^ (1 / r)) ^ r) := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set η := c / ((N : ℝ) - 1) with hη
  have hη0 : 0 < η := div_pos hc hN1
  have hc2 : c ^ 2 * 4 ≤ N := by nlinarith [sq_nonneg (c ^ 2), sq_nonneg c]
  have hη2 : η ^ 2 ≤ 1 / N := by
    rw [hη, div_pow, div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  have hη1 : η ≤ 1 := by
    have : η ^ 2 ≤ 1 := hη2.trans (by rw [div_le_one hN0]; linarith)
    nlinarith
  have hηr : η ^ r ≤ η ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 hr
    rwa [show (η ^ (2 : ℝ)) = η ^ 2 from Real.rpow_two η] at this
  have hf : ∀ u : Fin N, 0 ≤ |blockErr N c u| ^ r := fun u => by positivity
  have h : ∀ ω : BlockSpace N, ENNReal.ofReal (|blockE N c i ω| ^ r) =
      ENNReal.ofReal ((fun u => |blockErr N c u| ^ r) (ω (rowBlock N i) (rowPos N i))) :=
    fun ω => rfl
  rw [lintegral_congr h, lintegral_blockLaw_comp N _ _ _ hf,
    integral_labelLaw N _ (B := η ^ r), one_div r,
    Real.rpow_inv_rpow (by positivity) (by linarith)]
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [blockErr, ↓reduceIte, abs_one, Real.one_rpow]
    rw [div_le_div_iff_of_pos_right hN0]
    have : ((N : ℝ) - 1) * η ^ r ≤ ((N : ℝ) - 1) * (1 / N) :=
      mul_le_mul_of_nonneg_left (hηr.trans hη2) hN1.le
    have : ((N : ℝ) - 1) * (1 / N) ≤ 1 := by
      rw [mul_one_div, div_le_one hN0]; linarith
    linarith
  · intro u hu
    have : |c / ((N : ℝ) - 1)| = c / ((N : ℝ) - 1) := abs_of_pos (div_pos hc hN1)
    simp [blockErr, hu, this, hη]

end Tails

section Event

/-- Exactly `m` of the `N` labels of a block are spikes. -/
def exactSpikes (m : ℕ) : Set (Fin N → Fin N) :=
  {f | (Finset.univ.filter fun k => f k = 0).card = m}

/-- Some block has exactly `m` spikes. -/
def blockEvent (m : ℕ) : Set (BlockSpace N) := {ω | ∃ j, ω j ∈ exactSpikes N m}

/-- The labels of a block are spikes exactly on `S`. -/
def spikeBox (S : Finset (Fin N)) : Set (Fin N → Fin N) :=
  Set.univ.pi fun k => if k ∈ S then ({0} : Set (Fin N)) else {0}ᶜ

private theorem labelLaw_zero : labelLaw N {0} = ENNReal.ofReal (1 / N) := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast]

private theorem labelLaw_compl_zero :
    labelLaw N {0}ᶜ = ENNReal.ofReal (((N : ℝ) - 1) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0), labelLaw_zero, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  field_simp

private theorem exactSpikes_eq (m : ℕ) :
    exactSpikes N m = ⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m, spikeBox N S := by
  ext f
  simp only [exactSpikes, spikeBox, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, exists_prop, Set.mem_pi, Set.mem_univ, forall_const]
  constructor
  · intro hf
    refine ⟨_, hf, fun k => ?_⟩
    by_cases hk : f k = 0 <;> simp [hk]
  · rintro ⟨S, hS, hfS⟩
    have : (Finset.univ.filter fun k => f k = 0) = S := by
      ext k
      have h := hfS k
      by_cases hk : k ∈ S <;> simp_all
    rw [this, hS]

/-- `P(exactly m spikes in a block) = C(N, m) N⁻ᵐ (1 - 1/N) ^ (N - m)`. -/
private theorem labelPi_exactSpikes (m : ℕ) :
    (Measure.pi fun _ : Fin N => labelLaw N) (exactSpikes N m) =
      ENNReal.ofReal ((N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m)) := by
  have hdisj : ((Finset.univ : Finset (Fin N)).powersetCard m :
      Set (Finset (Fin N))).PairwiseDisjoint (spikeBox N) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    obtain ⟨i, hiA, hiB⟩ : ∃ i ∈ A, i ∉ B := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hAB (Finset.eq_of_subset_of_card_le h (by rw [hA.2, hB.2]))
    refine Set.disjoint_left.2 fun f hfA hfB => ?_
    have h1 := hfA i (Set.mem_univ _)
    have h2 := hfB i (Set.mem_univ _)
    simp only [hiA, hiB, ↓reduceIte, Set.mem_singleton_iff, Set.mem_compl_iff] at h1 h2
    exact h2 h1
  rw [exactSpikes_eq, measure_biUnion_finset hdisj fun A _ => (Set.toFinite _).measurableSet]
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      (Measure.pi fun _ : Fin N => labelLaw N) (spikeBox N A) =
        ENNReal.ofReal ((1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m)) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [spikeBox, Measure.pi_pi]
    have hk : ∀ k, labelLaw N (if k ∈ A then ({0} : Set (Fin N)) else {0}ᶜ) =
        ENNReal.ofReal (if k ∈ A then 1 / N else ((N : ℝ) - 1) / N) := by
      intro k
      split_ifs
      · exact labelLaw_zero N
      · exact labelLaw_compl_zero N
    simp only [hk]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      split_ifs
      · positivity
      · exact div_nonneg (by linarith) (by linarith))]
    congr 1
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hA.2]
    · rw [Finset.filter_not, Finset.card_sdiff, Finset.filter_mem_eq_inter]
      simp [hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `P(some block has exactly m spikes) ≥ 1 - (1 - q) ^ N`. -/
private theorem blockLaw_blockEvent (m : ℕ) :
    ENNReal.ofReal (1 - (1 - (N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m)) ^ N)
      ≤ blockLaw N (blockEvent N m) := by
  set q := (N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m) with hq
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hq0 : 0 ≤ q := by
    rw [hq]; exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by linarith)
      (by linarith)) _)
  have hq1 : q ≤ 1 := by
    have h := labelPi_exactSpikes N m
    rw [← hq] at h
    have : ENNReal.ofReal q ≤ 1 := h ▸ prob_le_one
    exact (ENNReal.ofReal_le_one).1 this
  have hcompl : (blockEvent N m)ᶜ = Set.univ.pi fun _ : Fin N => (exactSpikes N m)ᶜ := by
    ext ω
    simp [blockEvent]
  have hmeas : MeasurableSet (blockEvent N m) := (Set.toFinite _).measurableSet
  have hc : blockLaw N (blockEvent N m)ᶜ = ENNReal.ofReal ((1 - q) ^ N) := by
    rw [hcompl, Measure.pi_pi]
    have h1 : (Measure.pi fun _ : Fin N => labelLaw N) (exactSpikes N m)ᶜ =
        ENNReal.ofReal (1 - q) := by
      rw [prob_compl_eq_one_sub (Set.toFinite _).measurableSet, labelPi_exactSpikes, ← hq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by linarith)]
  have hE : blockLaw N (blockEvent N m) = 1 - blockLaw N (blockEvent N m)ᶜ := by
    rw [prob_compl_eq_one_sub hmeas, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [hE, hc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
    exact pow_nonneg (by linarith) _)]

end Event

section Sums

variable {N}

private theorem sum_ite_zero (f : Fin N → Fin N) (a b : ℝ) :
    ∑ k, (if f k = 0 then a else b) =
      (Finset.univ.filter fun k => f k = 0).card * a +
        (N - (Finset.univ.filter fun k => f k = 0).card) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => f k = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have : ((Finset.univ.filter fun k => ¬ f k = 0).card : ℝ) =
      N - (Finset.univ.filter fun k => f k = 0).card := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h
  rw [this]

/-- On the event that block `j` has exactly `m` spikes,
`∑ᵢ Xᵢ(j) εᵢ = m c - (N - m) c / (N - 1)`. -/
private theorem sum_blockX_mul_blockE {m : ℕ} (c : ℝ) {ω : BlockSpace N} {j : Fin N}
    (hω : ω j ∈ exactSpikes N m) :
    ∑ i, blockX N c i ω j * blockE N c i ω = m * c - (N - m) * (c / ((N : ℝ) - 1)) := by
  have h : ∀ i : Fin (N * N), blockX N c i ω j * blockE N c i ω =
      (fun b k => if j = b then blockCov N c (ω b k) * blockErr N c (ω b k) else 0)
        (rowBlock N i) (rowPos N i) := fun i => by
    simp only [blockX, blockE]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun i _ => h i,
    sum_rows N (fun b k => if j = b then blockCov N c (ω b k) * blockErr N c (ω b k) else 0)]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [Ne.symm hb])]
  simp only [↓reduceIte, blockCov, blockErr]
  have e : ∀ k, (if ω j k = 0 then c else 1) * (if ω j k = 0 then 1 else -(c / ((N : ℝ) - 1)))
      = if ω j k = 0 then c else -(c / ((N : ℝ) - 1)) := fun k => by
    split_ifs <;> ring
  simp only [e]
  rw [sum_ite_zero, show (Finset.univ.filter fun k => ω j k = 0).card = m from hω]
  ring

/-- On the same event, `∑ᵢ Xᵢ(j)² = m c² + (N - m)`. -/
private theorem sum_blockX_sq {m : ℕ} (c : ℝ) {ω : BlockSpace N} {j : Fin N}
    (hω : ω j ∈ exactSpikes N m) :
    ∑ i, blockX N c i ω j ^ 2 = m * c ^ 2 + (N - m) := by
  have h : ∀ i : Fin (N * N), blockX N c i ω j ^ 2 =
      (fun b k => if j = b then blockCov N c (ω b k) ^ 2 else 0)
        (rowBlock N i) (rowPos N i) := fun i => by
    simp only [blockX]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun i _ => h i,
    sum_rows N (fun b k => if j = b then blockCov N c (ω b k) ^ 2 else 0)]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [Ne.symm hb])]
  simp only [↓reduceIte, blockCov]
  have e : ∀ k, (if ω j k = 0 then c else 1) ^ 2 = if ω j k = 0 then c ^ 2 else 1 :=
    fun k => by split_ifs <;> ring
  simp only [e]
  rw [sum_ite_zero, show (Finset.univ.filter fun k => ω j k = 0).card = m from hω]
  ring

end Sums

end Design

/-- Condition (4.30) at `s = 2`, `k = 1` for the design (`n = N²`, `p = N`, `Υ = 2/N`, `K = 2`,
`κ = 1/(2N)`) with an arbitrary constant `C'` in `Ξ`, once `(log N)⁴ ≤ ε₀ N`. -/
private theorem block_rsc_condition {α : ℝ} (hα : 1 < α) (C' : ℝ) {N : ℕ} (hN : 16 ≤ N)
    (hw : Real.log N ^ 4 ≤ 1 / (10 ^ 12 * (|C'| + 1)) * N) :
    54 * (rscLevelMarginalPaper α C' (N * N) N (2 / N) 2 2 +
      32 * ((1 : ℕ) : ℝ) * rscLevelMarginalPaper α C' (N * N) N (2 / N) 2 2 / ((2 : ℕ) : ℝ)) ≤
        1 / (2 * N) := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set w := Real.log N with hwdef
  have hw1 : 1 ≤ w := by
    rw [hwdef, Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  set ε₀ := 1 / (10 ^ 12 * (|C'| + 1)) with hε₀
  have hC := abs_nonneg C'
  have hε0 : 0 < ε₀ := by positivity
  have hwN : w ≤ ε₀ * N := by
    have : w ≤ w ^ 4 := by
      calc w = w ^ 1 := (pow_one w).symm
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
    linarith
  -- the logarithms
  have hl1 : Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ)) ≤ 6 * w := by
    rw [hwdef, show (6 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 6) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by push_cast; positivity) ?_
    push_cast
    have h3 : (18 : ℝ) ≤ (N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hN' 3
      norm_num at this; linarith
    have : (36 : ℝ) * (N * N) * N / 2 = 18 * N ^ 3 := by ring
    rw [this]
    calc (18 : ℝ) * N ^ 3 ≤ N ^ 3 * N ^ 3 := by gcongr
      _ = (N : ℝ) ^ 6 := by ring
  have hl0 : 0 ≤ Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by push_cast; nlinarith)
  have hl2 : Real.log (2 * ((N * N : ℕ) : ℝ)) ≤ 3 * w := by
    rw [hwdef, show (3 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by push_cast; positivity) ?_
    push_cast
    nlinarith
  have hl20 : 0 ≤ Real.log (2 * ((N * N : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; nlinarith)
  have hNN : ((N * N : ℕ) : ℝ) = N * N := by push_cast; ring
  set Ξ := rscLevelMarginalPaper α C' (N * N) N (2 / N) 2 2 with hΞ
  have hα0 : 0 < α := by linarith
  have h2α : 2 / α ≤ 2 := by rw [div_le_iff₀ hα0]; linarith
  -- the first term
  have t1 : 14 * √2 * √(2 / N * ((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N /
      ((2 : ℕ) : ℝ)) / ((N * N : ℕ) : ℝ)) ≤ 1 / (8 * 918 * N) := by
    set x := 2 / N * ((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N /
      ((2 : ℕ) : ℝ)) / ((N * N : ℕ) : ℝ) with hx
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxle : x ≤ 24 * w / (N * N * N) := by
      rw [hx, hNN, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : 2 / (N : ℝ) * 2 * Real.log (36 * (N * N) * N / 2) * (N * N * N) =
          4 * Real.log (36 * (N * N) * N / 2) * (N * N) := by field_simp; ring
      rw [this]
      push_cast at hl1
      have : 4 * Real.log (36 * (N * N) * N / 2) * (N * N) ≤ 4 * (6 * w) * (N * N) := by
        gcongr
      nlinarith
    have e : 14 * √2 * √x = √(14 ^ 2 * 2 * x) := by
      rw [Real.sqrt_mul (by positivity) x, Real.sqrt_mul (by positivity) 2,
        Real.sqrt_sq (by norm_num)]
    rw [e, show 1 / (8 * 918 * (N : ℝ)) = √((1 / (8 * 918 * N)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    have hε' : ε₀ * (14 ^ 2 * 2 * 24 * (8 * 918) ^ 2) ≤ 1 := by
      rw [hε₀, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      nlinarith
    calc (14 : ℝ) ^ 2 * 2 * x ≤ 14 ^ 2 * 2 * (24 * w / (N * N * N)) := by gcongr
      _ ≤ 14 ^ 2 * 2 * (24 * (ε₀ * N) / (N * N * N)) := by gcongr
      _ = ε₀ * (14 ^ 2 * 2 * 24 * (8 * 918) ^ 2) * (1 / (8 * 918 * N)) ^ 2 := by
          field_simp
      _ ≤ 1 * (1 / (8 * 918 * N)) ^ 2 := by gcongr
      _ = (1 / (8 * 918 * N)) ^ 2 := one_mul _
  -- the second term
  have t2 : C' * 2 ^ 2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (2 / α) *
      (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ^ (2 / α) /
        ((N * N : ℕ) : ℝ) ≤ 1 / (8 * 918 * N) := by
    have hP : Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (2 / α) *
        (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ^ (2 / α) ≤
          1296 * w ^ 4 := by
      rw [← Real.mul_rpow hl20 (mul_nonneg (by norm_num) hl0)]
      have hle : Real.log (2 * ((N * N : ℕ) : ℝ)) *
          (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ≤
            36 * w ^ 2 := by
        push_cast at hl1 ⊢
        have : 0 ≤ 2 * Real.log (36 * (↑N * ↑N) * ↑N / 2) := by
          push_cast at hl0; linarith
        calc Real.log (2 * (↑N * ↑N)) * (2 * Real.log (36 * (↑N * ↑N) * ↑N / 2))
            ≤ (3 * w) * (2 * (6 * w)) := by
              apply mul_le_mul (by push_cast at hl2; exact hl2) (by linarith) this
                (by linarith)
          _ = 36 * w ^ 2 := by ring
      have h36 : 1 ≤ 36 * w ^ 2 := by nlinarith
      calc (Real.log (2 * ((N * N : ℕ) : ℝ)) *
            (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ)))) ^ (2 / α)
          ≤ (36 * w ^ 2) ^ (2 / α) :=
            Real.rpow_le_rpow (mul_nonneg hl20 (mul_nonneg (by norm_num) hl0)) hle (by positivity)
        _ ≤ (36 * w ^ 2) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h36 h2α
        _ = 1296 * w ^ 4 := by rw [Real.rpow_two]; ring
    have hP0 : 0 ≤ Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (2 / α) *
        (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ^ (2 / α) :=
      mul_nonneg (Real.rpow_nonneg hl20 _)
        (Real.rpow_nonneg (mul_nonneg (by norm_num) hl0) _)
    set P := Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (2 / α) *
        (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ^ (2 / α)
      with hPdef
    have hCP : C' * 8 * P ≤ |C'| * 8 * (1296 * w ^ 4) := by
      calc C' * 8 * P ≤ |C'| * 8 * P :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C']) hP0
        _ ≤ |C'| * 8 * (1296 * w ^ 4) := by gcongr
    have e : C' * 2 ^ 2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (2 / α) *
        (((2 : ℕ) : ℝ) * Real.log (36 * ((N * N : ℕ) : ℝ) * N / ((2 : ℕ) : ℝ))) ^ (2 / α) /
          ((N * N : ℕ) : ℝ) = C' * 8 * P / (N * N) := by
      rw [hPdef, hNN]; push_cast; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hε' : |C'| * ε₀ ≤ 1 / 10 ^ 12 := by
      rw [hε₀, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : C' * 8 * P * (8 * 918 * N) ≤ |C'| * 8 * (1296 * w ^ 4) * (8 * 918 * N) :=
      mul_le_mul_of_nonneg_right hCP (by positivity)
    have h2 : |C'| * 8 * (1296 * w ^ 4) * (8 * 918 * N) ≤
        |C'| * 8 * (1296 * (ε₀ * N)) * (8 * 918 * N) := by gcongr
    nlinarith
  have hΞle : Ξ ≤ 2 / (8 * 918 * N) := by
    rw [hΞ]
    unfold rscLevelMarginalPaper
    have e : (2 : ℝ) / (8 * 918 * N) = 1 / (8 * 918 * N) + 1 / (8 * 918 * N) := by ring
    rw [e]
    exact add_le_add t1 t2
  push_cast at hΞle ⊢
  have : 54 * (Ξ + 32 * 1 * Ξ / 2) = 918 * Ξ := by ring
  rw [this]
  calc 918 * Ξ ≤ 918 * (2 / (8 * 918 * N)) := by gcongr
    _ ≤ 1 / (2 * N) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- The algebra of the counterexample: with `s₁ = σ √(log (np) / n)` and `T` the second part of
the penalty, the gradient `m c - (N - m) c / (N - 1)` exceeds `N²` times the penalty plus `2N`
times the bound `2N (|c₂| s₁ + |C₂| T)`. -/
private theorem block_main_ineq {c w m N s1 T c₁ C₁ c₂ C₂ : ℝ} (hc : 1 ≤ c) (hN : 2 ≤ N)
    (hm0 : 0 ≤ m)
    (hs1b : N ^ 2 * s1 ≤ c * √(6 * w)) (hTb : N ^ 2 * T ≤ 60 * c ^ 2) (hc₁ : 0 < c₁)
    (hC₁ : 0 ≤ C₁)
    (hmain : √6 * (c₁ + 4 * |c₂|) * √w + 60 * (C₁ + 4 * |C₂|) * c + 2 < m) :
    2 * N * (2 * N * (|c₂| * s1 + |C₂| * T)) <
      m * c - (N - m) * (c / (N - 1)) - N ^ 2 * (c₁ * s1 + C₁ * T) := by
  have hN1 : 0 < N - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hη : (N - m) * (c / (N - 1)) ≤ 2 * c := by
    rw [mul_div_assoc', div_le_iff₀ hN1]
    nlinarith
  have h6 : √(6 * w) = √6 * √w := Real.sqrt_mul (by norm_num) w
  have hc2 := abs_nonneg c₂
  have hC2 := abs_nonneg C₂
  have e : 2 * N * (2 * N * (|c₂| * s1 + |C₂| * T)) + N ^ 2 * (c₁ * s1 + C₁ * T) =
      (c₁ + 4 * |c₂|) * (N ^ 2 * s1) + (C₁ + 4 * |C₂|) * (N ^ 2 * T) := by ring
  have h1 : (c₁ + 4 * |c₂|) * (N ^ 2 * s1) ≤ (c₁ + 4 * |c₂|) * (c * √(6 * w)) :=
    mul_le_mul_of_nonneg_left hs1b (by positivity)
  have h2 : (C₁ + 4 * |C₂|) * (N ^ 2 * T) ≤ (C₁ + 4 * |C₂|) * (60 * c ^ 2) :=
    mul_le_mul_of_nonneg_left hTb (by positivity)
  have h3 : (c₁ + 4 * |c₂|) * (c * √(6 * w)) + (C₁ + 4 * |C₂|) * (60 * c ^ 2) =
      c * (√6 * (c₁ + 4 * |c₂|) * √w + 60 * (C₁ + 4 * |C₂|) * c) := by rw [h6]; ring
  have h4 : c * (√6 * (c₁ + 4 * |c₂|) * √w + 60 * (C₁ + 4 * |C₂|) * c) < c * (m - 2) :=
    mul_lt_mul_of_pos_left (by linarith) hc0
  nlinarith

/-- The two parts of the penalty for the design: with `c = (log N) ^ (1/α)`,
`σ² = c² / (N (N - 1))`, `K_ε = (2/N) ^ (1/N)`, `r = N`, `n = N²`, `p = N`, `L = 2`, `K = 2`:
`N² σ √(log (np) / n) ≤ c √(6 log N)` and
`N² · 2 K_ε (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + 2) / n ^ (1 - 1/r) ≤ 60 c²`. -/
private theorem block_penalty_bounds {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 16 ≤ N)
    (hw : 10 ^ 12 * Real.log N ^ 4 ≤ N) :
    0 < √((Real.log N ^ (1 / α)) ^ 2 / (N * ((N : ℝ) - 1))) *
        √(Real.log (((N * N : ℕ) : ℝ) * N) / ((N * N : ℕ) : ℝ)) ∧
      (N : ℝ) ^ 2 * (√((Real.log N ^ (1 / α)) ^ 2 / (N * ((N : ℝ) - 1))) *
        √(Real.log (((N * N : ℕ) : ℝ) * N) / ((N * N : ℕ) : ℝ))) ≤
          Real.log N ^ (1 / α) * √(6 * Real.log N) ∧
      0 ≤ 2 * (2 / N : ℝ) ^ (1 / (N : ℝ)) * Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) *
        (Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) + 2) /
          ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ)) ∧
      (N : ℝ) ^ 2 * (2 * (2 / N : ℝ) ^ (1 / (N : ℝ)) *
        Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) *
          (Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) + 2) /
            ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ))) ≤ 60 * (Real.log N ^ (1 / α)) ^ 2 := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set w := Real.log N with hwdef
  have hw1 : 1 ≤ w := by
    rw [hwdef, Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hα0 : 0 < α := by linarith
  have hα1 : 1 / α ≤ 1 := by rw [div_le_one hα0]; linarith
  set c := w ^ (1 / α) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow hw1 (by positivity)
  have hNN : ((N * N : ℕ) : ℝ) = N * N := by push_cast; ring
  have hℓ : Real.log (((N * N : ℕ) : ℝ) * N) = 3 * w := by
    rw [hNN, hwdef, show (N : ℝ) * N * N = N ^ 3 by ring, Real.log_pow]; norm_num
  have hℓ2 : Real.log (2 * ((N * N : ℕ) : ℝ)) ≤ 3 * w := by
    rw [hNN, hwdef, show (3 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 3) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hℓ20 : 0 ≤ Real.log (2 * ((N * N : ℕ) : ℝ)) :=
    Real.log_nonneg (by rw [hNN]; nlinarith)
  -- the first part
  set s1 := √(c ^ 2 / (N * ((N : ℝ) - 1))) * √(Real.log (((N * N : ℕ) : ℝ) * N) /
    ((N * N : ℕ) : ℝ)) with hs1
  have hs1pos : 0 < s1 := by
    rw [hs1, hℓ, hNN]
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
  have hs1sq : s1 ^ 2 = c ^ 2 / (N * ((N : ℝ) - 1)) * (3 * w / (N * N)) := by
    rw [hs1, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by rw [hℓ, hNN]; positivity),
      hℓ, hNN]
  have hs1b : (N : ℝ) ^ 2 * s1 ≤ c * √(6 * w) := by
    have h0 : 0 ≤ c * √(6 * w) := by positivity
    refine (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).1 ?_
    rw [mul_pow, hs1sq, mul_pow, Real.sq_sqrt (by positivity)]
    rw [show ((N : ℝ) ^ 2) ^ 2 * (c ^ 2 / (N * (N - 1)) * (3 * w / (N * N))) =
      c ^ 2 * (3 * w) * (N / (N - 1)) by field_simp]
    have : (N : ℝ) / (N - 1) ≤ 2 := by rw [div_le_iff₀ hN1]; linarith
    have hcw : 0 ≤ c ^ 2 * (3 * w) := by positivity
    nlinarith
  -- the second part
  set Kε := (2 / N : ℝ) ^ (1 / (N : ℝ)) with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  have hKε1 : Kε ≤ 1 := Real.rpow_le_one (by positivity) (by rw [div_le_one hN0]; linarith)
    (by positivity)
  have hden : (N : ℝ) ^ 2 / 2 ≤ ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ)) := by
    rw [hNN, Real.rpow_sub (by positivity), Real.rpow_one, le_div_iff₀ (by positivity)]
    have hpow : ((N : ℝ) * N) ^ (1 / (N : ℝ)) ≤ 2 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have hlog : Real.log ((N : ℝ) * N) * (1 / N) ≤ Real.log 2 := by
        rw [Real.log_mul hN0.ne' hN0.ne', ← hwdef, mul_one_div, div_le_iff₀ hN0]
        have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have : w ≤ w ^ 4 := by
          calc w = w ^ 1 := (pow_one w).symm
            _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        nlinarith
      calc Real.exp (Real.log ((N : ℝ) * N) * (1 / N)) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.2 hlog
        _ = 2 := Real.exp_log (by norm_num)
    have : 0 < ((N : ℝ) * N) ^ (1 / (N : ℝ)) := by positivity
    nlinarith
  have hcpow : (3 * w) ^ (1 / α) ≤ 3 * c := by
    rw [Real.mul_rpow (by norm_num) (by linarith), hc]
    have : (3 : ℝ) ^ (1 / α) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1
    gcongr
  have hA : Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) ≤ 3 * c := by rw [hℓ]; exact hcpow
  have hA0 : 0 ≤ Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) := by rw [hℓ]; positivity
  have hB : Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) ≤ 3 * c :=
    (Real.rpow_le_rpow hℓ20 hℓ2 (by positivity)).trans hcpow
  have hB0 : 0 ≤ Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) := by positivity
  have hD0 : 0 < ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ)) := by rw [hNN]; positivity
  refine ⟨hs1pos, hs1b, by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hD0]
  calc (N : ℝ) ^ 2 * (2 * Kε * Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) *
        (Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) + 2))
      ≤ (N : ℝ) ^ 2 * (2 * 1 * (3 * c) * (3 * c + 2)) := by gcongr
    _ ≤ (N : ℝ) ^ 2 * (30 * c ^ 2) := by
        have : 2 * 1 * (3 * c) * (3 * c + 2) ≤ 30 * c ^ 2 := by nlinarith
        gcongr
    _ = 60 * c ^ 2 * ((N : ℝ) ^ 2 / 2) := by ring
    _ ≤ 60 * c ^ 2 * ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ)) := by gcongr

end LassoBlockExample

/-- The penalty of Theorem 4.6 (p. 1420) with arbitrary constants `c₁`, `C₁` (the paper's `14√2`,
`C_α`): `c₁ σ √(log (np) / n) + C₁ K K_ε (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + L) /
n ^ (1 - 1/r)`. -/
noncomputable def lassoMomentPenaltyPrinted (α c₁ C₁ σ2 K Kε r L : ℝ) (n p : ℕ) : ℝ :=
  c₁ * √σ2 * √(Real.log (n * p) / n) +
    C₁ * K * Kε * Real.log (n * p) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + L) /
      (n : ℝ) ^ (1 - 1 / r)

/-- The error bound of Theorem 4.6 (p. 1420) with arbitrary constants `c₂`, `C₂` (the paper's
`84√2`, `C_α`): `(c₂ σ √(k log (np) / n) + C₂ K K_ε √k (log (np)) ^ (1/α)
((log (2n)) ^ (1/α) + L) / n ^ (1 - 1/r)) / κ`. -/
noncomputable def lassoMomentBoundPrinted (α c₂ C₂ σ2 K Kε r L κ : ℝ) (n p k : ℕ) : ℝ :=
  (c₂ * √σ2 * √(k * Real.log (n * p) / n) +
    C₂ * K * Kε * √k * Real.log (n * p) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + L) /
      (n : ℝ) ^ (1 - 1 / r)) / κ

private theorem lassoMomentPenaltyPrinted_eq (α c₁ C₁ σ2 K Kε r L : ℝ) (n p : ℕ) :
    lassoMomentPenaltyPrinted α c₁ C₁ σ2 K Kε r L n p =
      c₁ * (√σ2 * √(Real.log (n * p) / n)) +
        C₁ * (K * Kε * Real.log (n * p) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + L) /
          (n : ℝ) ^ (1 - 1 / r)) := by
  unfold lassoMomentPenaltyPrinted; ring

private theorem lassoMomentBoundPrinted_one (α c₂ C₂ σ2 K Kε r L κ : ℝ) (n p : ℕ) :
    lassoMomentBoundPrinted α c₂ C₂ σ2 K Kε r L κ n p 1 =
      (c₂ * (√σ2 * √(Real.log (n * p) / n)) +
        C₂ * (K * Kε * Real.log (n * p) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + L) /
          (n : ℝ) ^ (1 - 1 / r))) / κ := by
  unfold lassoMomentBoundPrinted
  simp only [Nat.cast_one, one_mul, Real.sqrt_one, mul_one]
  ring

/-- **The final display of Theorem 4.6** (p. 1420) with arbitrary constants: `c₁`, `C₁` in the
penalty `λₙ = lassoMomentPenaltyPrinted`, `c₂`, `C₂` in the error bound
`lassoMomentBoundPrinted` and `C'` in `Ξ_{n,s}` of (4.30), under all hypotheses of the theorem.
Let `(X₁, ε₁), …, (Xₙ, εₙ)` be independent pairs in `ℝ^p × ℝ` (`n ≥ 2`, `p ≥ 1`, `r ≥ 2`) with
`‖Xᵢ(j)‖_{ψ_α} ≤ K`, `‖εᵢ‖_r ≤ K_ε`, `E (Xᵢ(j) εᵢ)² < ∞`, `∑ᵢ E Xᵢ(j) εᵢ = 0` (4.28),
`σ² = max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0`, `Υ ≥ Υ_{n,s}`, `θᵀ Σₙ θ ≥ κ ‖θ‖₂²` (`κ > 0`),
`54 (Ξ_s + 32 k Ξ_s / s) ≤ κ` with `Ξ_s = rscLevelMarginalPaper α C' n p Υ K s`, `‖β₀‖₀ ≤ k`
and `L ≥ 1`. Then the probability that a Lasso minimizer with penalty `λₙ` exists and every
such minimizer `β̂` has `‖β̂ - β₀‖₂` above the bound is at most `3 (np)⁻¹ + 3 n⁻¹ + L⁻¹`.
For `0 < α ≤ 2` the paper's statement implies this with `c₁ = 14√2`, `c₂ = 84√2` and its
constants `C_α`; `λ_min(Σₙ)` is replaced by any `κ` as above, `Υ_{n,s}` by any upper bound, and
the minimum in (4.30) by its value at one `s`, each of which weakens the statement. -/
def LassoMomentFinalDisplay (α c₁ C₁ c₂ C₂ C' : ℝ) : Prop :=
  ∀ r : ℝ, 2 ≤ r →
  ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K Kε : ℝ, 0 < K → 0 < Kε →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r)) →
    (∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ, 0 < σ2 →
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) →
    (∃ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n = σ2) →
    ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → s ≤ p → ∀ Υ κ : ℝ, 0 < κ →
    (∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ) →
    (∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) →
    54 * (rscLevelMarginalPaper α C' n p Υ K s +
      32 * k * rscLevelMarginalPaper α C' n p Υ K s / s) ≤ κ →
    ∀ β₀ : Fin p → ℝ, (Finset.univ.filter fun j => β₀ j ≠ 0).card ≤ k →
    ∀ L : ℝ, 1 ≤ L →
    μ {ω | (∃ β : Fin p → ℝ, ∀ β', lassoObjective (fun i => X i ω)
          (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (lassoMomentPenaltyPrinted α c₁ C₁ σ2 K Kε r L n p) β ≤
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (lassoMomentPenaltyPrinted α c₁ C₁ σ2 K Kε r L n p) β') ∧
      ∀ β : Fin p → ℝ, (∀ β', lassoObjective (fun i => X i ω)
          (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (lassoMomentPenaltyPrinted α c₁ C₁ σ2 K Kε r L n p) β ≤
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (lassoMomentPenaltyPrinted α c₁ C₁ σ2 K Kε r L n p) β') →
        lassoMomentBoundPrinted α c₂ C₂ σ2 K Kε r L κ n p k < √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 / (n * p)) + ENNReal.ofReal (3 / n) + ENNReal.ofReal (1 / L)

open LassoBlockExample in
/-- **The final display of Theorem 4.6 is false for every `α > 1`**, whatever the constants,
provided the penalty is positive (`c₁ > 0`, `C₁ ≥ 0`); in particular it is false for
`1 < α ≤ 2`, the range the theorem covers. The counterexample (`n = N²`, `p = N`, `r = N`,
`K = 2`, `K_ε = (2/N) ^ (1/N)`, `k = 1`, `s = 2`, `β₀ = 0`, `Υ = 2/N`, `κ = 1/(2N)`, `L = 2`)
is described in the module documentation. -/
theorem not_lassoMomentFinalDisplay {α : ℝ} (hα : 1 < α) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hC₁ : 0 ≤ C₁) (c₂ C₂ C' : ℝ) : ¬ LassoMomentFinalDisplay α c₁ C₁ c₂ C₂ C' := by
  intro h
  have hC := abs_nonneg C'
  obtain ⟨N, m, hN16, hm1, h13, hmw, hw4, hmain⟩ := exists_blockParams hα
    (A₁ := √6 * (c₁ + 4 * |c₂|)) (A₂ := 60 * (C₁ + 4 * |C₂|))
    (ε₀ := 1 / (10 ^ 12 * (|C'| + 1))) (by positivity) (by positivity) (by positivity)
  have : NeZero N := ⟨by omega⟩
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : 2 ≤ N := by omega
  have hNN : ((N * N : ℕ) : ℝ) = N * N := by push_cast; ring
  set w := Real.log N with hwdef
  have hw1 : 1 ≤ w := by
    rw [hwdef, Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hw' : 10 ^ 12 * w ^ 4 ≤ N := by
    have : 1 / (10 ^ 12 * (|C'| + 1)) * (N : ℝ) ≤ N / 10 ^ 12 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hw4N : w ^ 4 ≤ N := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ w) 4]
  have hα0 : 0 < α := by linarith
  set c := w ^ (1 / α) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow hw1 (by positivity)
  have hcw : c ≤ w := by
    have h := Real.rpow_le_rpow_of_exponent_le hw1
      (show 1 / α ≤ 1 by rw [div_le_one hα0]; linarith)
    rwa [Real.rpow_one] at h
  have hc4 : c ^ 4 ≤ N := (pow_le_pow_left₀ (by linarith) hcw 4).trans hw4N
  have hmN : (m : ℝ) * c ^ 2 ≤ N := by
    have h1 : c ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hcw 2
    have h2 : (m : ℝ) * c ^ 2 ≤ w * w ^ 2 :=
      mul_le_mul hmw h1 (by positivity) (by linarith)
    have h3 : w * w ^ 2 ≤ w ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ w) 3]
    linarith
  have hmN' : (m : ℝ) ≤ N := by
    have : (m : ℝ) ≤ m * c ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg m) (by nlinarith)
    linarith
  obtain ⟨hs1pos, hs1b, hT0, hTb⟩ := block_penalty_bounds hα hN16 hw'
  set σ2 := c ^ 2 / (N * ((N : ℝ) - 1)) with hσ2
  set Kε := (2 / N : ℝ) ^ (1 / (N : ℝ)) with hKε
  have hΥ : ∀ θ : Fin N → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 2 → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((blockX N c i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (blockX N c i ω' ⬝ᵥ θ) ^ 2 ∂blockLaw N) ^ 2 ∂blockLaw N) /
          ((N * N : ℕ) : ℝ) ≤ 2 / N := by
    intro θ _ hθ
    refine (variance_sq_blockX_le c hθ).trans ?_
    rw [div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  have hP := h N (by linarith) (N * N) N (by nlinarith) (by omega) (BlockSpace N) (blockLaw N)
    (blockX N c) (blockE N c) (fun _ => measurable_of_finite _) (fun _ => measurable_of_finite _)
    (iIndepFun_block N c) 2 Kε two_pos (Real.rpow_pos_of_pos (by positivity) _)
    (fun i j => orliczNorm_blockX_le hα.le hN16 i j)
    (fun i => lintegral_blockE_rpow_le hN16 (by linarith) hc4 (by linarith) i)
    (fun _ _ => Integrable.of_finite)
    (fun j => Finset.sum_eq_zero fun i _ => integral_blockX_mul_blockE hN2 c i j)
    σ2 (div_pos (by positivity) (mul_pos hN0 (by linarith)))
    (fun j => (variance_block hN2 c j).le) ⟨0, variance_block hN2 c 0⟩
    1 2 le_rfl one_le_two (by omega) (2 / N) (1 / (2 * N)) (by positivity) hΥ
    (le_dotProduct_averageGramMatrix_block hN2 c) (block_rsc_condition hα C' hN16 hw4) 0
    (by simp) 2 one_le_two
  rw [lassoMomentPenaltyPrinted_eq, lassoMomentBoundPrinted_one] at hP
  set s1 := √σ2 * √(Real.log (((N * N : ℕ) : ℝ) * N) / ((N * N : ℕ) : ℝ)) with hs1
  set T := 2 * Kε * Real.log (((N * N : ℕ) : ℝ) * N) ^ (1 / α) *
    (Real.log (2 * ((N * N : ℕ) : ℝ)) ^ (1 / α) + 2) /
      ((N * N : ℕ) : ℝ) ^ (1 - 1 / (N : ℝ)) with hT
  have hlam0 : 0 < c₁ * s1 + C₁ * T := by
    have := mul_pos hc₁ hs1pos
    have := mul_nonneg hC₁ hT0
    linarith
  set Bp := 2 * N * (|c₂| * s1 + |C₂| * T) with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  have hbd : (c₂ * s1 + C₂ * T) / (1 / (2 * N)) ≤ Bp := by
    rw [div_div_eq_mul_div, div_one, hBp]
    have h1 : c₂ * s1 ≤ |c₂| * s1 := mul_le_mul_of_nonneg_right (le_abs_self _) hs1pos.le
    have h2 : C₂ * T ≤ |C₂| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT0
    have := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity : (0 : ℝ) ≤ 2 * N)
    linarith only [this]
  have hmi := block_main_ineq (c₂ := c₂) (C₂ := C₂) hc1 (by linarith : (2 : ℝ) ≤ N)
    (Nat.cast_nonneg m) hs1b hTb hc₁ hC₁ hmain
  refine absurd ((measure_mono (μ := blockLaw N) (s := blockEvent N m) ?_).trans hP) ?_
  · intro ω hω
    obtain ⟨j, hj⟩ := hω
    simp only [Set.mem_ofPred_eq, dotProduct_zero, zero_add, sub_zero]
    refine ⟨exists_isMin_lassoObjective _ _ hlam0, fun β hβ => hbd.trans_lt ?_⟩
    have hco : ∑ i, blockX N c i ω j * blockE N c i ω -
        ((N * N : ℕ) : ℝ) * (c₁ * s1 + C₁ * T) ≤ (∑ i, blockX N c i ω j ^ 2) * β j :=
      lasso_coord_le (by positivity) _ _ hlam0.le j
        (fun i l hl => blockX_mul_blockX N c i ω hl) hβ
    rw [sum_blockX_mul_blockE c hj, sum_blockX_sq c hj, hNN] at hco
    have hS0 : 0 < (m : ℝ) * c ^ 2 + (N - m) := by
      have : (0 : ℝ) < m * c ^ 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        positivity
      linarith
    have hS2 : (m : ℝ) * c ^ 2 + (N - m) ≤ 2 * N := by linarith
    have hgt : Bp < β j := by
      by_contra hle
      rw [not_lt] at hle
      have h1 : ((m : ℝ) * c ^ 2 + (N - m)) * β j ≤ ((m : ℝ) * c ^ 2 + (N - m)) * Bp :=
        mul_le_mul_of_nonneg_left hle hS0.le
      have h2 : ((m : ℝ) * c ^ 2 + (N - m)) * Bp ≤ 2 * N * Bp :=
        mul_le_mul_of_nonneg_right hS2 hBp0
      have e : (N : ℝ) * N * (c₁ * s1 + C₁ * T) = N ^ 2 * (c₁ * s1 + C₁ * T) := by ring
      rw [hBp] at h1 h2
      linarith only [hco, hmi, h1, h2, e]
    exact hgt.trans_le ((le_abs_self _).trans (abs_le_sqrt_dotProduct β j))
  · intro hle
    have hlow := blockLaw_blockEvent N m
    set q := (N.choose m : ℝ) * (1 / N) ^ m * (((N : ℝ) - 1) / N) ^ (N - m) with hq
    have hq1 : q ≤ 1 := by
      have h := labelPi_exactSpikes N m
      rw [← hq] at h
      have : ENNReal.ofReal q ≤ 1 := h ▸ prob_le_one
      exact (ENNReal.ofReal_le_one).1 this
    have hpow := one_sub_pow_le (block_prob_lower hm1 h13) hq1
    have he := exp_neg_two_lt
    have hsum := hlow.trans hle
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
    have hN2' : (16 : ℝ) * 16 ≤ N * N := mul_le_mul hN' hN' (by norm_num) hN0.le
    have h1 : 3 / (((N * N : ℕ) : ℝ) * N) ≤ 1 / 10 := by
      rw [hNN, div_le_iff₀ (by positivity)]
      have := mul_le_mul hN2' hN' (by norm_num) (by positivity)
      linarith only [this]
    have h2 : 3 / ((N * N : ℕ) : ℝ) ≤ 1 / 10 := by
      rw [hNN, div_le_iff₀ (by positivity)]; linarith only [hN2']
    linarith only [hsum, hpow, he, h1, h2]

end EmpiricalProcess
