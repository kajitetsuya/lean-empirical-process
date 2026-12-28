/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.SupConcentration

/-!
# Concentration of suprema of Bernoulli processes around a median

The median form of Theorem 2.5 of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203, p. 1176,

for the index sets `Fin n`, derived from the mean-centered tails
`P(S − E S ≥ u) ≤ exp(−u²/(32 σ²))` and `P(S − E S ≤ −u) ≤ exp(−u²/(32 σ²))` of
`EmpiricalProcess.BernoulliProcess.SupConcentration` (`fintypeAvg_ite_shiftedSup_sub_ge_le`,
`fintypeAvg_ite_shiftedSup_sub_le_le`).

The general step (`fintypeAvg_ite_abs_sub_median_le`) is elementary: if a random variable `X`
on a finite uniform probability space satisfies `P(X − μ ≥ v) ≤ exp(−v²/c)` and
`P(X − μ ≤ −v) ≤ exp(−v²/c)` for all `v ≥ 0`, then every median `m` of `X` lies within
`D = √(c log 2)` of `μ` (otherwise one of the two half-probabilities would be `< 1/2`), and
`(u − D)² ≥ u²/2 − D²` gives `P(|X − m| ≥ u) ≤ 4 exp(−u²/(2c))`.

## Main declarations

* `fintypeAvg_ite_le_sub_median_le`: the one-sided bound `P(X − m ≥ u) ≤ 2 exp(−u²/(2c))`.
* `fintypeAvg_ite_abs_sub_median_le`: `P(|X − m| ≥ u) ≤ 4 exp(−u²/(2c))`.
* `fintypeAvg_ite_abs_shiftedSup_sub_median_le`: **Theorem 2.5** of [BL14] (p. 1176), median
  form, with `16` replaced by `64`: for `S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` with
  `‖y_t‖₂ ≤ σ` and a median `m` of `S`, `P(|S − m| ≥ u) ≤ 4 exp(−u²/(64 σ²))`.
* `fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign`: non-vacuity for a non-constant
  `S = ε₀` (`n = 1`), with median `m = 0`, both half-probabilities equal to `1/2`, `σ = 1` and
  `u = 1`, where `P(|S − m| ≥ 1) = 1`.
* `fintypeAvg_ite_abs_shiftedSup_sub_median_le_of_isEmpty`: a degenerate instance (`n = 0`,
  `S` constant, `u = 0`), where the conclusion is trivial.

## Deviations from [BL14]

* The constant in the exponent is `64`, not the paper's `16`. The paper cites the median
  form to Talagrand (reference [15] of [BL14]) and Ledoux (2001, Cor. 4.10), whose proof uses
  Talagrand's convex-distance inequality; here it is derived from the mean-centered tails
  (Maurey's convex property `(τ)`), which costs a factor `4` in the exponent. The factor `4` in
  front is the paper's. The paper's constant `16` is proved, from `(τ)` with the cost
  `|x − y|²/16` applied at two levels, in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationMedianSixteen`.
* A median is any `m` with `P(S ≥ m) ≥ 1/2` and `P(S ≤ m) ≥ 1/2`; the paper writes `Med(S)`.
* The index set of the process is `Fin n` and `F` is finite; the paper allows `T ⊆ ℓ²(I)`
  for countable `I` with `|S| < ∞` almost surely.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real

section General

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Monotonicity of `0/1` indicators under implication. -/
theorem ite_one_zero_le_ite_one_zero {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> norm_num

/-- A uniform average of a `0/1` indicator (a probability) is at most `1`. -/
theorem fintypeAvg_ite_one_zero_le_one (p : Ω → Prop) [DecidablePred p] :
    fintypeAvg (fun ω ↦ if p ω then (1 : ℝ) else 0) ≤ 1 := by
  calc fintypeAvg (fun ω ↦ if p ω then (1 : ℝ) else 0) ≤ fintypeAvg (fun _ : Ω ↦ (1 : ℝ)) :=
        fintypeAvg_mono fun ω ↦ by split_ifs <;> norm_num
    _ = 1 := fintypeAvg_const 1

omit [Nonempty Ω] in
/-- A median is close to the centring: if `P(X − μ ≤ −v) ≤ exp(−v²/c)` for every `v ≥ 0` and
`P(X ≤ m) ≥ 1/2`, then `m − μ ≥ −√(c log 2)`. -/
theorem neg_sqrt_mul_log_two_le_median_sub {X : Ω → ℝ} {μ m c : ℝ} (hc : 0 < c)
    (hlow : ∀ v, 0 ≤ v → fintypeAvg (fun ω ↦ if X ω - μ ≤ -v then (1 : ℝ) else 0) ≤
      exp (-v ^ 2 / c))
    (hmed : 1 / 2 ≤ fintypeAvg (fun ω ↦ if X ω ≤ m then (1 : ℝ) else 0)) :
    -√(c * Real.log 2) ≤ m - μ := by
  set D := √(c * Real.log 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = c * Real.log 2 :=
    Real.sq_sqrt (mul_nonneg hc.le (Real.log_nonneg one_le_two))
  by_contra hcon
  rw [not_le] at hcon
  set v := μ - m with hv
  have hvD : D < v := by linarith
  have hv0 : 0 ≤ v := hD0.trans hvD.le
  have h1 : fintypeAvg (fun ω ↦ if X ω ≤ m then (1 : ℝ) else 0) ≤
      fintypeAvg (fun ω ↦ if X ω - μ ≤ -v then (1 : ℝ) else 0) :=
    fintypeAvg_mono fun ω ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith
  have h2 : exp (-v ^ 2 / c) < exp (-D ^ 2 / c) := by
    refine exp_lt_exp.2 (div_lt_div_of_pos_right ?_ hc)
    have : D ^ 2 < v ^ 2 := by nlinarith
    linarith
  have h3 : exp (-D ^ 2 / c) = 1 / 2 := by
    rw [hDsq, neg_div, mul_div_cancel_left₀ _ hc.ne', exp_neg, exp_log two_pos]
    norm_num
  linarith [hlow v hv0]

/-- One side of the median form of concentration: if `X` has sub-Gaussian tails
`P(X − μ ≥ v) ≤ exp(−v²/c)` and `P(X − μ ≤ −v) ≤ exp(−v²/c)` around some `μ`, and
`P(X ≤ m) ≥ 1/2`, then `P(X − m ≥ u) ≤ 2 exp(−u²/(2c))`. -/
theorem fintypeAvg_ite_le_sub_median_le {X : Ω → ℝ} {μ m c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hup : ∀ v, 0 ≤ v → fintypeAvg (fun ω ↦ if v ≤ X ω - μ then (1 : ℝ) else 0) ≤
      exp (-v ^ 2 / c))
    (hlow : ∀ v, 0 ≤ v → fintypeAvg (fun ω ↦ if X ω - μ ≤ -v then (1 : ℝ) else 0) ≤
      exp (-v ^ 2 / c))
    (hmed : 1 / 2 ≤ fintypeAvg (fun ω ↦ if X ω ≤ m then (1 : ℝ) else 0)) :
    fintypeAvg (fun ω ↦ if u ≤ X ω - m then (1 : ℝ) else 0) ≤ 2 * exp (-u ^ 2 / (2 * c)) := by
  set D := √(c * Real.log 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = c * Real.log 2 :=
    Real.sq_sqrt (mul_nonneg hc.le (Real.log_nonneg one_le_two))
  have hm := neg_sqrt_mul_log_two_le_median_sub hc hlow hmed
  have hexpD : exp (D ^ 2 / c) = 2 := by
    rw [hDsq, mul_div_cancel_left₀ _ hc.ne', exp_log two_pos]
  rcases le_or_gt u D with huD | huD
  · -- small `u`: the bound is at least `1`
    refine (fintypeAvg_ite_one_zero_le_one _).trans ?_
    have : exp (-D ^ 2 / c) ≤ exp (-u ^ 2 / (2 * c)) := by
      refine exp_le_exp.2 ?_
      rw [div_le_div_iff₀ hc (by positivity)]
      have hu2 : u ^ 2 ≤ D ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hu2 hc.le, mul_nonneg hc.le (sq_nonneg D)]
    have h3 : exp (-D ^ 2 / c) = 1 / 2 := by
      rw [neg_div, exp_neg, hexpD]; norm_num
    linarith
  · -- large `u`: shift by `D`
    set v := u - D with hv
    have hv0 : 0 ≤ v := by linarith
    have h1 : fintypeAvg (fun ω ↦ if u ≤ X ω - m then (1 : ℝ) else 0) ≤
        fintypeAvg (fun ω ↦ if v ≤ X ω - μ then (1 : ℝ) else 0) :=
      fintypeAvg_mono fun ω ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith
    have h2 : exp (-v ^ 2 / c) ≤ 2 * exp (-u ^ 2 / (2 * c)) := by
      rw [show (2 : ℝ) * exp (-u ^ 2 / (2 * c)) = exp (D ^ 2 / c + -u ^ 2 / (2 * c)) by
        rw [exp_add, hexpD]]
      refine exp_le_exp.2 ?_
      have hsq : u ^ 2 / 2 - D ^ 2 ≤ v ^ 2 := by nlinarith [sq_nonneg (u - 2 * D)]
      have : -v ^ 2 / c ≤ -(u ^ 2 / 2 - D ^ 2) / c :=
        div_le_div_of_nonneg_right (by linarith) hc.le
      calc -v ^ 2 / c ≤ -(u ^ 2 / 2 - D ^ 2) / c := this
        _ = D ^ 2 / c + -u ^ 2 / (2 * c) := by field_simp; ring
    exact h1.trans ((hup v hv0).trans h2)

/-- The median form of concentration: if `X` has sub-Gaussian tails
`P(X − μ ≥ v) ≤ exp(−v²/c)` and `P(X − μ ≤ −v) ≤ exp(−v²/c)` for all `v ≥ 0`, around some
`μ`, then for every median `m` of `X` (`P(X ≥ m) ≥ 1/2`, `P(X ≤ m) ≥ 1/2`),
`P(|X − m| ≥ u) ≤ 4 exp(−u²/(2c))`. -/
theorem fintypeAvg_ite_abs_sub_median_le {X : Ω → ℝ} {μ m c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hup : ∀ v, 0 ≤ v → fintypeAvg (fun ω ↦ if v ≤ X ω - μ then (1 : ℝ) else 0) ≤
      exp (-v ^ 2 / c))
    (hlow : ∀ v, 0 ≤ v → fintypeAvg (fun ω ↦ if X ω - μ ≤ -v then (1 : ℝ) else 0) ≤
      exp (-v ^ 2 / c))
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun ω ↦ if m ≤ X ω then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun ω ↦ if X ω ≤ m then (1 : ℝ) else 0)) :
    fintypeAvg (fun ω ↦ if u ≤ |X ω - m| then (1 : ℝ) else 0) ≤
      4 * exp (-u ^ 2 / (2 * c)) := by
  have hU := fintypeAvg_ite_le_sub_median_le hc hu hup hlow hmed₂
  -- the lower side: apply the upper side to `−X`, centered at `−μ`, with median `−m`
  have hL := fintypeAvg_ite_le_sub_median_le (X := fun ω ↦ -X ω) (μ := -μ) (m := -m) hc hu
    (fun v hv ↦ (fintypeAvg_mono fun ω ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
      linarith).trans (hlow v hv))
    (fun v hv ↦ (fintypeAvg_mono fun ω ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
      linarith).trans (hup v hv))
    (hmed₁.trans (fintypeAvg_mono fun ω ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith))
  have hsplit : fintypeAvg (fun ω ↦ if u ≤ |X ω - m| then (1 : ℝ) else 0) ≤
      fintypeAvg (fun ω ↦ (if u ≤ X ω - m then (1 : ℝ) else 0) +
        if u ≤ -X ω - -m then (1 : ℝ) else 0) := by
    refine fintypeAvg_mono fun ω ↦ ?_
    have hA : (if u ≤ |X ω - m| then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hB : (0 : ℝ) ≤ if u ≤ X ω - m then 1 else 0 := by split_ifs <;> norm_num
    have hC : (0 : ℝ) ≤ if u ≤ -X ω - -m then 1 else 0 := by split_ifs <;> norm_num
    by_cases h1 : u ≤ X ω - m
    · simp only [h1, ↓reduceIte] at hB ⊢
      linarith
    · by_cases h2 : u ≤ -X ω - -m
      · simp only [h2, ↓reduceIte] at hC ⊢
        linarith
      · have h3 : ¬ u ≤ |X ω - m| := by
          rw [le_abs']
          rintro (h | h) <;> [exact h2 (by linarith); exact h1 h]
        simp only [h1, h2, h3, ↓reduceIte]
        norm_num
  rw [fintypeAvg_add] at hsplit
  linarith

end General

variable {n : ℕ} {τ : Type*}

/-- **Theorem 2.5** of [BL14] (p. 1176), median form, for the index sets `Fin n`: for
`S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` over a finite nonempty `F` with `‖y_t‖₂ ≤ σ` (`σ > 0`), and
every median `m` of `S`, `P(|S − m| ≥ u) ≤ 4 exp(−u²/(64 σ²))` for `u ≥ 0`. The paper has
`16 σ²` in place of `64 σ²`; the paper's constant is proved in
`fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen`. -/
theorem fintypeAvg_ite_abs_shiftedSup_sub_median_le (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ u m : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedSup F hF a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ m
      then (1 : ℝ) else 0)) :
    fintypeAvg (fun e ↦ if u ≤ |bernoulliShiftedSup F hF a y e - m| then (1 : ℝ) else 0) ≤
      4 * exp (-u ^ 2 / (64 * σ ^ 2)) := by
  have h := fintypeAvg_ite_abs_sub_median_le (X := bernoulliShiftedSup F hF a y)
    (μ := fintypeAvg (bernoulliShiftedSup F hF a y)) (c := 32 * σ ^ 2) (by positivity) hu
    (fun v hv ↦ fintypeAvg_ite_shiftedSup_sub_ge_le F hF a y hσ hv hy)
    (fun v hv ↦ fintypeAvg_ite_shiftedSup_sub_le_le F hF a y hσ hv hy) hmed₁ hmed₂
  rwa [show 2 * (32 * σ ^ 2) = 64 * σ ^ 2 by ring] at h

/-- [BL14] Theorem 2.5 (p. 1176), `|E S − Med(S)| ≤ L σ`, with `L = √(32 log 2)`: every median
`m` of `S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` satisfies `|m − E S| ≤ √(32 σ² log 2)` when
`‖y_t‖₂ ≤ σ` on `F` (`σ > 0`). -/
theorem abs_median_sub_fintypeAvg_shiftedSup_le (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ m : ℝ} (hσ : 0 < σ)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedSup F hF a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ m
      then (1 : ℝ) else 0)) :
    |m - fintypeAvg (bernoulliShiftedSup F hF a y)| ≤ √(32 * σ ^ 2 * Real.log 2) := by
  set S := bernoulliShiftedSup F hF a y
  have hc : (0 : ℝ) < 32 * σ ^ 2 := by positivity
  have h1 := neg_sqrt_mul_log_two_le_median_sub (X := S) (μ := fintypeAvg S) hc
    (fun v hv ↦ fintypeAvg_ite_shiftedSup_sub_le_le F hF a y hσ hv hy) hmed₂
  have h2 := neg_sqrt_mul_log_two_le_median_sub (X := fun e ↦ -S e) (μ := -fintypeAvg S)
    (m := -m) hc
    (fun v hv ↦ (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
      linarith).trans (fintypeAvg_ite_shiftedSup_sub_ge_le F hF a y hσ hv hy))
    (hmed₁.trans (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith))
  rw [abs_le]
  constructor <;> linarith

/-- A degenerate instance of `fintypeAvg_ite_abs_shiftedSup_sub_median_le`: for `n = 0` the
supremum is the constant `max_t aₜ`, which is a median, and the bound holds for `F = {0}`,
`a = 0`, `σ = 1` and `u = 0`, where the conclusion `1 ≤ 4` is trivial. See
`fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign` for a non-constant `S`. -/
theorem fintypeAvg_ite_abs_shiftedSup_sub_median_le_of_isEmpty :
    fintypeAvg (fun e : Fin 0 → Bool ↦ if (0 : ℝ) ≤
        |bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0)
          (fun _ ↦ 0) e - 0| then (1 : ℝ) else 0) ≤
      4 * exp (-(0 : ℝ) ^ 2 / (64 * 1 ^ 2)) := by
  refine fintypeAvg_ite_abs_shiftedSup_sub_median_le _ _ _ _ one_pos le_rfl
    (fun _ _ ↦ by simp) ?_ ?_ <;>
  · refine le_of_le_of_eq (by norm_num) (fintypeAvg_const (Ω := Fin 0 → Bool) 1).symm |>.trans
      (fintypeAvg_mono fun e ↦ ?_)
    simp [bernoulliShiftedSup, bernoulliProc]

/-- Non-vacuity of `fintypeAvg_ite_abs_shiftedSup_sub_median_le` for a non-constant supremum:
with `n = 1`, `F = {0}`, `a = 0` and `y₀ = (1)`, `S = ε₀` is a single random sign; `m = 0` is a
median with both half-probabilities `P(S ≥ 0) = P(S ≤ 0) = 1/2`, `σ = 1` bounds `‖y₀‖₂`, and
at `u = 1` the event `|S − m| ≥ 1` has probability `1`, below `4 exp(−1/64)`. -/
theorem fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign :
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (0 : ℝ) ≤ bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e then (1 : ℝ) else 0) = 1 / 2 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ if bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e ≤ 0 then (1 : ℝ) else 0) = 1 / 2 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0| then (1 : ℝ) else 0) = 1 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0| then (1 : ℝ) else 0) ≤
      4 * exp (-(1 : ℝ) ^ 2 / (64 * 1 ^ 2)) := by
  have hS : ∀ e : Fin 1 → Bool, bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0)
      (fun _ ↦ 0) (fun _ _ ↦ 1) e = boolSign (e 0) := by
    intro e
    simp [bernoulliShiftedSup, bernoulliProc]
  simp_rw [hS]
  have havg : ∀ g : Bool → ℝ, fintypeAvg (fun e : Fin 1 → Bool ↦ g (e 0)) =
      (g true + g false) / 2 := by
    intro g
    rw [fintypeAvg_apply 0 g]
    simp [fintypeAvg, Fintype.card_bool]
    ring
  have h1 := havg fun b ↦ if (0 : ℝ) ≤ boolSign b then 1 else 0
  have h2 := havg fun b ↦ if boolSign b ≤ 0 then (1 : ℝ) else 0
  have h3 := havg fun b ↦ if (1 : ℝ) ≤ |boolSign b - 0| then 1 else 0
  simp only [boolSign_true, boolSign_false] at h1 h2 h3
  norm_num at h1 h2 h3
  refine ⟨h1, h2, by simpa using h3, ?_⟩
  have h4 := fintypeAvg_ite_abs_shiftedSup_sub_median_le ({0} : Finset ℕ)
    (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ (1 : ℝ)) (n := 1) (m := 0) one_pos zero_le_one
    (fun _ _ ↦ by simp) (by simp_rw [hS]; rw [h1]) (by simp_rw [hS]; rw [h2])
  simp_rw [hS] at h4
  exact h4

end EmpiricalProcess.BernoulliProcess
