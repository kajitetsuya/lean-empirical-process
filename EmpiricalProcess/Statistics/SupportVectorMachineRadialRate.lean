/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachineKernelExamples

/-!
# Support vector machines with the Gaussian kernel: the second case of Example 3.4.36

van der Vaart and Wellner (2023), §3.4.12, Example 3.4.36 (radial basis functions, pp. 470–472).
For the Gaussian kernel with bandwidth `σ` on the unit ball of `ℝᵈ`, the example bounds the
modulus (3.4.31) of a support vector machine by `φₙ(δ) = J(δ)(1 + J(δ)(δ/λₙ)/(γₙ(δ)² √n))`,
with `γₙ(δ) = δ^{3/2}/λₙ^{1/2} + δ + δ^{ϰ/(ϰ+1)}` (the `L₂` radius of the localization) and
`J(δ) = γₙ(δ) σ^{−d/2}` (logarithmic factors ignored), and the bias by
`σ^{αd} + λₙ² σ^{−d}` (`α` the geometric noise exponent, `ϰ` the margin exponent). It then
states the choices of `σₙ` and `λₙ` that solve both the rate equation `φₙ(δₙ) ≲ √n δₙ²` and the
bias equation `δₙ² ≳ σₙ^{αd} + λₙ² σₙ^{−d}`, in two cases (p. 472).

The first case `α ≤ ϰ/2 + 1/2` is `rbf_rate_case_one` (`SupportVectorMachineKernelExamples`).
This file treats the second case.

## Main results

* `rbf_rate_case_two`: **the rate computation of Example 3.4.36, case `α ≥ ϰ/2 + 1/2`**
  (p. 472). With `v = 1/(ϰ + 1 + αϰ + 2α)`, the book's choices
  `σₙ = n^{−(ϰ+1)v/d}`, `λₙ = n^{−(α+1)(ϰ+1)v/2}` and `δₙ = n^{−α(ϰ+1)v/2}` satisfy (i) both
  bias equations `δₙ² = σₙ^{αd}` and `δₙ² = λₙ² σₙ^{−d}`, and (ii) the rate equation
  `φₙ(δₙ) ≤ 4 √n δₙ²` for the modulus with the `L₂` radius `γₙ(δ)` of Theorem 2.14.17;
  (iii) with the book's displayed modulus, which has `δ²` in place of `γₙ(δ)²`, the rate
  equation fails by at least the factor `n^{(ϰ+1)v/2}`.
* `sq_lt_rpow_of_rbf_rate_case_two`: the book's printed `δₙ = n^{−α(ϰ+1)v}` violates the bias
  equation: `δₙ² < σₙ^{αd}` for `n > 1`.
* `rbf_rate_case_two_nonvacuous`: the case `α = 2`, `ϰ = d = 1`, `n = 2`.

## Book issues confirmed in this case

* The misprint of the displayed modulus on p. 471 (`δ²` for `γₙ(δ)²`): in this case too the
  stated choices solve the rate equation only with `γₙ(δ)²` (part (iii) above). The same was
  shown for the first case in `rbf_rate_case_one`. The display with `δ²` is still a valid,
  looser, upper bound on the modulus (`γₙ(δ) ≥ δ`); the error is that the stated `σₙ` and `λₙ`
  do not solve the rate equation for the displayed `φₙ`. Most likely `δ²` is a misprint for
  `γₙ(δ)²`, which Example 3.4.35 uses.
* The rate stated on p. 472 for this case, "`δₙ` equal to `n^{−α(ϰ+1)/(ϰ+1+αϰ+2α)}`", is
  `δₙ² = σₙ^{αd}`, the rate of the excess hinge risk; the rate for `δₙ` is its square root
  `n^{−α(ϰ+1)/(2(ϰ+1+αϰ+2α))}`. Read as a rate for `δₙ`, the printed value violates the bias
  equation (`sq_lt_rpow_of_rbf_rate_case_two`).

## Not formalized

As for the first case: the entropy bound for the Gaussian RKHS ball (Theorem 2.7.16), the
maximal inequality (Theorem 2.14.17) that produces the modulus `φₙ`, the Fourier bound for the
bias, and the logarithmic factors. The optimality of these choices among powers of `n` is not
formalized; the result verifies that the stated choices satisfy both equations.
-/

namespace EmpiricalProcess.SupportVectorMachines

/-- **The rate computation of Example 3.4.36** (pp. 471–472), second case `α ≥ ϰ/2 + 1/2`, with
logarithmic factors ignored. With `v = 1/(ϰ + 1 + αϰ + 2α)`, `σₙ = n^{−(ϰ+1)v/d}`,
`λₙ = n^{−(α+1)(ϰ+1)v/2}` and `δₙ = n^{−α(ϰ+1)v/2}`, put
`γₙ(δ) = δ^{3/2}/λₙ^{1/2} + δ + δ^{ϰ/(ϰ+1)}` and `J(δ) = γₙ(δ) σₙ^{−d/2}`. Then (i) both bias
equations `δₙ² = σₙ^{αd}` and `δₙ² = λₙ² σₙ^{−d}` hold; (ii) with the maximal inequality of
Theorem 2.14.17 in the form `φₙ(δ) = J (1 + J (δ/λₙ)/(γₙ(δ)² √n))` (envelope `δ/λₙ`, `L₂`
radius `γₙ(δ)`) the rate equation `φₙ(δₙ) ≤ 4 √n δₙ²` holds; (iii) with the book's displayed
`φₙ(δ) = J (1 + J (δ/λₙ)/(δ² √n))` it fails by at least the factor `n^{(ϰ+1)v/2}`. The book's rate
`n^{−α(ϰ+1)/(ϰ+1+αϰ+2α)}` is `δₙ² = σₙ^{αd}`, the rate of the excess risk. -/
theorem rbf_rate_case_two {α kap d n v σ lam δ γ J : ℝ} (hα : 0 < α) (hk : 0 < kap)
    (hd : 0 < d) (hcase : kap / 2 + 1 / 2 ≤ α) (hn : 1 ≤ n)
    (hv : v = 1 / (kap + 1 + α * kap + 2 * α)) (hσ : σ = n ^ (-(kap + 1) * v / d))
    (hlam : lam = n ^ (-(α + 1) * (kap + 1) * v / 2)) (hδ : δ = n ^ (-α * (kap + 1) * v / 2))
    (hγ : γ = δ ^ (3 / 2 : ℝ) / √lam + δ + δ ^ (kap / (kap + 1))) (hJ : J = γ * σ ^ (-d / 2)) :
    σ ^ (α * d) = δ ^ 2 ∧ lam ^ 2 * σ ^ (-d) = δ ^ 2 ∧
    J * (1 + J * (δ / lam) / (γ ^ 2 * √n)) ≤ 4 * (√n * δ ^ 2) ∧
    n ^ ((kap + 1) * v / 2) * (√n * δ ^ 2) ≤ J * (1 + J * (δ / lam) / (δ ^ 2 * √n)) := by
  have hn0 : 0 < n := by linarith
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hn
  have hk1 : 0 < kap + 1 := by linarith
  have hv0 : 0 < v := by rw [hv]; positivity
  have hE : ∀ e, n ^ e = Real.exp (L * e) := fun e => by rw [Real.rpow_def_of_pos hn0]
  have hpow : ∀ a r : ℝ, Real.exp a ^ r = Real.exp (a * r) := fun a r => by
    rw [← Real.exp_mul]
  have hsqrt : ∀ a : ℝ, √(Real.exp a) = Real.exp (a / 2) := fun a => by
    rw [Real.sqrt_eq_rpow, hpow]; ring_nf
  have hsq : ∀ a : ℝ, Real.exp a ^ 2 = Real.exp (2 * a) := fun a => by
    rw [← Real.exp_natCast_mul]; norm_num
  have hsn : √n = Real.exp (L / 2) := by rw [← hsqrt, hL, Real.exp_log hn0]
  have hnw : n ^ ((kap + 1) * v / 2) = Real.exp (L * ((kap + 1) * v / 2)) := hE _
  rw [hE] at hσ hlam hδ
  subst hσ hlam hδ
  -- the exponent identity `1 = (ϰ + 1 + αϰ + 2α) v`
  have hone : (1 : ℝ) = (kap + 1 + α * kap + 2 * α) * v := by
    rw [hv]; field_simp
  -- the dominant term of `γₙ(δₙ)` is `δₙ^{ϰ/(ϰ+1)} = n^{−αϰv/2}`
  have hγeq : γ = Real.exp (L * ((1 - 2 * α) * (kap + 1) * v / 4)) +
      Real.exp (L * (-α * (kap + 1) * v / 2)) + Real.exp (L * (-α * kap * v / 2)) := by
    have t1 : Real.exp (L * (-α * (kap + 1) * v / 2)) ^ (3 / 2 : ℝ) /
        √(Real.exp (L * (-(α + 1) * (kap + 1) * v / 2))) =
        Real.exp (L * ((1 - 2 * α) * (kap + 1) * v / 4)) := by
      rw [hpow, hsqrt, ← Real.exp_sub]; congr 1; ring
    have t3 : Real.exp (L * (-α * (kap + 1) * v / 2)) ^ (kap / (kap + 1)) =
        Real.exp (L * (-α * kap * v / 2)) := by
      rw [hpow]; congr 1; field_simp
    rw [hγ, t1, t3]
  have hb1 : Real.exp (L * ((1 - 2 * α) * (kap + 1) * v / 4)) ≤
      Real.exp (L * (-α * kap * v / 2)) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg hL0 hv0.le) (show 0 ≤ 2 * α - kap - 1 by linarith)]
  have hb2 : Real.exp (L * (-α * (kap + 1) * v / 2)) ≤ Real.exp (L * (-α * kap * v / 2)) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg hL0 hv0.le) hα.le]
  have hlo : Real.exp (L * (-α * kap * v / 2)) ≤ γ := by
    rw [hγeq]; linarith [Real.exp_pos (L * ((1 - 2 * α) * (kap + 1) * v / 4)),
      Real.exp_pos (L * (-α * (kap + 1) * v / 2))]
  have hγ0 : 0 < γ := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hup : γ ≤ 3 * Real.exp (L * (-α * kap * v / 2)) := by rw [hγeq]; linarith
  have hσd : Real.exp (L * (-(kap + 1) * v / d)) ^ (-d / 2) =
      Real.exp (L * ((kap + 1) * v / 2)) := by
    rw [hpow]; congr 1; field_simp
  rw [hσd] at hJ
  -- the rate scale `√n δₙ² = n^{(ϰ+1−αϰ)v/2}`
  have hrate : √n * Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2 =
      Real.exp (L * (-α * kap * v / 2) + L * ((kap + 1) * v / 2)) := by
    rw [hsn, hsq, ← Real.exp_add]; congr 1; linear_combination (L / 2) * hone
  have hdl : Real.exp (L * (-α * (kap + 1) * v / 2)) /
      Real.exp (L * (-(α + 1) * (kap + 1) * v / 2)) = Real.exp (L * ((kap + 1) * v / 2)) := by
    rw [← Real.exp_sub]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow, hsq]; congr 1; field_simp
  · rw [hpow, hsq, hsq, ← Real.exp_add]; congr 1; field_simp; ring
  · -- corrected rate equation
    have h2 : J * (Real.exp (L * (-α * (kap + 1) * v / 2)) /
        Real.exp (L * (-(α + 1) * (kap + 1) * v / 2))) / (γ ^ 2 * √n) * J ≤
        √n * Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2 := by
      rw [hdl, hJ, hsn]
      have e1 : γ * Real.exp (L * ((kap + 1) * v / 2)) * Real.exp (L * ((kap + 1) * v / 2)) /
          (γ ^ 2 * Real.exp (L / 2)) * (γ * Real.exp (L * ((kap + 1) * v / 2))) =
          Real.exp (L * ((kap + 1) * v / 2)) ^ 3 / Real.exp (L / 2) := by
        field_simp
      rw [e1, ← Real.exp_natCast_mul, ← Real.exp_sub, hsq, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hL0 hv0.le) (show 0 ≤ 2 * α - kap - 1 by linarith),
        mul_nonneg hL0 hv0.le]
    have h1 : J ≤ 3 * (√n * Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2) := by
      rw [hJ, hrate, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
    have : J * (1 + J * (Real.exp (L * (-α * (kap + 1) * v / 2)) /
        Real.exp (L * (-(α + 1) * (kap + 1) * v / 2))) / (γ ^ 2 * √n)) =
        J + J * (Real.exp (L * (-α * (kap + 1) * v / 2)) /
          Real.exp (L * (-(α + 1) * (kap + 1) * v / 2))) / (γ ^ 2 * √n) * J := by ring
    rw [this]
    linarith
  · -- the book's display fails by at least the factor `n^{(ϰ+1)v/2}`
    have hJlo : Real.exp (L * (-α * kap * v / 2)) * Real.exp (L * ((kap + 1) * v / 2)) ≤ J := by
      rw [hJ]; exact mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
    have hJ0 : 0 ≤ J := le_trans (by positivity) hJlo
    have hden : 0 < Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2 * √n := by positivity
    have key : n ^ ((kap + 1) * v / 2) * (√n * Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2) ≤
        J * (J * (Real.exp (L * (-α * (kap + 1) * v / 2)) /
          Real.exp (L * (-(α + 1) * (kap + 1) * v / 2))) /
          (Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2 * √n)) := by
      rw [hdl, ← mul_div_assoc J, le_div_iff₀ hden]
      have hJ2 : (Real.exp (L * (-α * kap * v / 2)) * Real.exp (L * ((kap + 1) * v / 2))) ^ 2 ≤
          J ^ 2 := pow_le_pow_left₀ (by positivity) hJlo 2
      calc n ^ ((kap + 1) * v / 2) * (√n * Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2) *
            (Real.exp (L * (-α * (kap + 1) * v / 2)) ^ 2 * √n)
          = Real.exp (L * ((kap + 1) * v / 2) +
              (L / 2 + 2 * (L * (-α * (kap + 1) * v / 2))) +
              (2 * (L * (-α * (kap + 1) * v / 2)) + L / 2)) := by
            rw [hnw, hsn, hsq]; simp only [← Real.exp_add]
        _ = Real.exp (2 * (L * (-α * kap * v / 2)) + 2 * (L * ((kap + 1) * v / 2)) +
              L * ((kap + 1) * v / 2)) := by
            congr 1; linear_combination L * hone
        _ = (Real.exp (L * (-α * kap * v / 2)) * Real.exp (L * ((kap + 1) * v / 2))) ^ 2 *
              Real.exp (L * ((kap + 1) * v / 2)) := by
            rw [mul_pow, hsq, hsq, ← Real.exp_add, ← Real.exp_add]
        _ ≤ J ^ 2 * Real.exp (L * ((kap + 1) * v / 2)) :=
            mul_le_mul_of_nonneg_right hJ2 (Real.exp_pos _).le
        _ = J * (J * Real.exp (L * ((kap + 1) * v / 2))) := by ring
    nlinarith [key, hJ0]

/-- **The rate printed on p. 472 is not a rate for `δₙ`** (Example 3.4.36, second case): with
`v = 1/(ϰ + 1 + αϰ + 2α)` and `σₙ = n^{−(ϰ+1)v/d}`, the book's `δₙ = n^{−α(ϰ+1)v}` violates the
bias equation `δₙ² ≥ σₙ^{αd}` for every `n > 1`. -/
theorem sq_lt_rpow_of_rbf_rate_case_two {α kap d n v σ δ : ℝ} (hα : 0 < α) (hk : 0 < kap)
    (hd : 0 < d) (hn : 1 < n) (hv : v = 1 / (kap + 1 + α * kap + 2 * α))
    (hσ : σ = n ^ (-(kap + 1) * v / d)) (hδ : δ = n ^ (-α * (kap + 1) * v)) :
    δ ^ 2 < σ ^ (α * d) := by
  have hn0 : 0 < n := by linarith
  have hv0 : 0 < v := by rw [hv]; positivity
  have h1 : δ ^ 2 = n ^ (2 * (-α * (kap + 1) * v)) := by
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; push_cast; ring_nf
  have h2 : σ ^ (α * d) = n ^ (-α * (kap + 1) * v) := by
    rw [hσ, ← Real.rpow_mul hn0.le]; congr 1; field_simp
  rw [h1, h2]
  apply Real.rpow_lt_rpow_of_exponent_lt hn
  have : 0 < α * (kap + 1) * v := by positivity
  linarith

/-- **Non-vacuity of `sq_lt_rpow_of_rbf_rate_case_two`**: `α = 2`, `ϰ = d = 1`, `n = 2`. -/
theorem sq_lt_rpow_of_rbf_rate_case_two_nonvacuous :
    ((2 : ℝ) ^ (-2 * (1 + 1) * (1 / (1 + 1 + 2 * 1 + 2 * 2) : ℝ))) ^ 2 <
      ((2 : ℝ) ^ (-(1 + 1) * (1 / (1 + 1 + 2 * 1 + 2 * 2) : ℝ) / 1)) ^ ((2 : ℝ) * 1) :=
  sq_lt_rpow_of_rbf_rate_case_two two_pos one_pos one_pos one_lt_two rfl rfl rfl

/-- **Non-vacuity of `rbf_rate_case_two`**: `α = 2`, `ϰ = d = 1` (so `α ≥ ϰ/2 + 1/2`) and
`n = 2`; then `v = 1/8`. -/
theorem rbf_rate_case_two_nonvacuous :
    let v : ℝ := 1 / (1 + 1 + 2 * 1 + 2 * 2)
    let σ : ℝ := 2 ^ (-(1 + 1) * v / 1)
    let lam : ℝ := 2 ^ (-(2 + 1) * (1 + 1) * v / 2)
    let δ : ℝ := 2 ^ (-2 * (1 + 1) * v / 2)
    let γ : ℝ := δ ^ (3 / 2 : ℝ) / √lam + δ + δ ^ ((1 : ℝ) / (1 + 1))
    let J : ℝ := γ * σ ^ (-1 / 2 : ℝ)
    σ ^ ((2 : ℝ) * 1) = δ ^ 2 ∧ lam ^ 2 * σ ^ (-1 : ℝ) = δ ^ 2 ∧
    J * (1 + J * (δ / lam) / (γ ^ 2 * √2)) ≤ 4 * (√2 * δ ^ 2) ∧
    (2 : ℝ) ^ ((1 + 1) * v / 2) * (√2 * δ ^ 2) ≤ J * (1 + J * (δ / lam) / (δ ^ 2 * √2)) := by
  intro v σ lam δ γ J
  have h := rbf_rate_case_two (α := 2) (kap := 1) (d := 1) (n := 2) (v := v) (σ := σ)
    (lam := lam) (δ := δ) (γ := γ) (J := J) two_pos one_pos one_pos (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl rfl
  simpa only [neg_div] using h

end EmpiricalProcess.SupportVectorMachines
