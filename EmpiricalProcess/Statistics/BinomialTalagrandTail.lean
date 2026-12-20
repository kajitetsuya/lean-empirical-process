/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Talagrand's binomial tail inequality (Proposition A.6.4)

van der Vaart and Wellner (2023), Appendix A.6, **Proposition A.6.4** (printed p. 629, proof
pp. 629–630): there are constants `K₁, K₂` depending only on `p₀` such that, for
`p₀ ≤ p ≤ 1 − p₀`, every `n` and `Ȳₙ` the average of `n` independent Bernoulli `p` variables,

* `P(√n (Ȳₙ − p) = λ) ≤ (K₁/√n) e^{−(2λ² + λ⁴/(4n))}` for `λ > 0`;
* `P(√n (Ȳₙ − p) ≥ t) ≤ (K₂/λ) e^{−(2λ² + λ⁴/(4n))} e^{5λ(λ − t)}` for `0 < t < λ`;
* `P(√n (Ȳₙ − p) ≥ λ) ≤ (K₂/λ) e^{−(2λ² + λ⁴/(4n))}` for `λ > 0`.

The law of `n Ȳₙ` is the binomial distribution `Bin(n, p)`, and the statements are made for it.

## Main results

* `binKL_ge`: the relative entropy of Bernoulli laws satisfies
  `binKL p x ≥ 2 (x − p)² + (x − p)⁴/3` for `p ≤ x ≤ 1` (the integration step of the proof).
* `choose_mul_pow_le_sqrt`: the local Stirling bound (A.6.5) (with constant `1`).
* `choose_mul_pow_le`: the point bound, with `K₁ = 20/p₀²`.
* `binomial_measure_eq_le`: **the first display**, with `K₁ = 20/p₀²`.
* `binomial_measure_ge_le`: **the second display on `λ ≤ √n`**, `t ≤ λ`, with `K₂ = 25/p₀²`.
* `binomial_measure_ge_le_self`: **the third display**, for every `λ > 0`, with `K₂ = 25/p₀²`.
* `not_forall_binomial_measure_ge_le_printed`: **the printed second display is false**.
* `binomial_measure_lower_eq`, `binomial_measure_abs_ge_le`: lower deviations by symmetry, and
  the two-sided second display, the form used for an absolute binomial deviation.

## Deviations from the book

* The constants are explicit: `K₁ = 20/p₀²`, `K₂ = 25/p₀²`.
* The second display is proved for `0 < t ≤ λ ≤ √n`. Book error (p. 629): the display is stated
  for `0 < t < λ` without an upper bound on `λ`, and is then false: for `p = 1/2`, `n = 1`,
  `t = 1/4` the left side is `1/2`, while the right side tends to `0` as `λ → ∞` (the factor
  `e^{−λ⁴/(4n)}` dominates `e^{3λ²}`), for every `K₂`. The book's proof uses `λ ≤ √n` (it bounds
  `h′(x) = 4x + x³` by `5x` for `x = λ/√n ≤ 1`). The third display needs no restriction, since
  its left side vanishes for `λ > √n`.
* The proof follows the book's route (Stirling's bounds, a lower bound on the relative entropy
  by two integrations, convexity of `h(x) = 2x² + x⁴/4`), with two simplifications: for `k` near
  `n` the factor `√(n/(k(n − k)))` is bounded by `√2` and the surplus `e^{−n u⁴/12}`, `u ≥ p₀/2`,
  absorbs `√n`, which also covers `k = n` without the book's numerical study of
  `log p + 2(1 − p)² + (1 − p)⁴/4`; Stirling's bounds are used in the form
  `√π ≤ n!/(√(2n)(n/e)ⁿ) ≤ e/√2`.
-/

namespace EmpiricalProcess.BinomialTail

open Real Set MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The relative entropy `x log(x/p) + (1 − x) log((1 − x)/(1 − p))` of a Bernoulli law with
success probability `x` relative to one with success probability `p`, written with
`log (x/p) = log x − log p` (the convention `0 · log 0 = 0` is automatic). -/
noncomputable def binKL (p x : ℝ) : ℝ :=
  x * (log x - log p) + (1 - x) * (log (1 - x) - log (1 - p))

private theorem inv_mul_one_sub_ge {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    4 + 16 * (x - 1 / 2) ^ 2 ≤ 1 / x + 1 / (1 - x) := by
  have h1' : 0 < 1 - x := by linarith
  rw [div_add_div _ _ h0.ne' h1'.ne', le_div_iff₀ (mul_pos h0 h1')]
  nlinarith [sq_nonneg (4 * (x * (1 - x)) - 1)]

/-- The first-derivative comparison function. -/
private noncomputable def klB (p x : ℝ) : ℝ :=
  log x - log p - log (1 - x) + log (1 - p) - 4 * (x - p) -
    16 / 3 * ((x - 1 / 2) ^ 3 + (1 / 2 - p) ^ 3)

private theorem klB_nonneg {p x : ℝ} (hp0 : 0 < p) (hpx : p ≤ x) (hx1 : x < 1) :
    0 ≤ klB p x := by
  have hmono : MonotoneOn (klB p) (Ico p 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico p 1) ?_ ?_ ?_
      (f' := fun x => 1 / x + 1 / (1 - x) - 4 - 16 * (x - 1 / 2) ^ 2)
    · intro y hy
      have hy0 : 0 < y := hp0.trans_le hy.1
      have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
      unfold klB
      fun_prop (disch := first | exact hy0.ne' | exact hy1)
    · intro y hy
      rw [interior_Ico] at hy
      have hy0 : 0 < y := hp0.trans hy.1
      have hy1 : 0 < 1 - y := by linarith [hy.2]
      refine HasDerivAt.hasDerivWithinAt ?_
      have h1 := (hasDerivAt_id y).log hy0.ne'
      have h2 := ((hasDerivAt_id y).const_sub 1).log hy1.ne'
      have h3 := ((hasDerivAt_id y).sub_const (1 / 2)).pow 3
      have := ((((h1.sub_const (log p)).sub h2).add_const (log (1 - p))).sub
        (((hasDerivAt_id y).sub_const p).const_mul 4)).sub
        ((h3.add_const ((1 / 2 - p) ^ 3)).const_mul (16 / 3))
      convert this using 1
      · funext z; simp only [klB, Pi.sub_apply, Pi.pow_apply, id]
      · simp only [id]; field_simp; ring
    · intro y hy
      rw [interior_Ico] at hy
      have hy0 : 0 < y := hp0.trans hy.1
      have := inv_mul_one_sub_ge hy0 hy.2
      linarith
  have h := hmono ⟨le_rfl, hpx.trans_lt hx1⟩ ⟨hpx, hx1⟩ hpx
  have h0 : klB p p = 0 := by unfold klB; ring
  linarith

/-- **Lower bound on the Bernoulli relative entropy** (van der Vaart and Wellner 2023, proof of
Proposition A.6.4, p. 630, upper deviations): for `0 < p < 1` and `p ≤ x ≤ 1`,
`binKL p x ≥ 2 (x − p)² + (x − p)⁴/3`. -/
theorem binKL_ge {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpx : p ≤ x) (hx1 : x ≤ 1) :
    2 * (x - p) ^ 2 + (x - p) ^ 4 / 3 ≤ binKL p x := by
  set A : ℝ → ℝ := fun x => binKL p x - 2 * (x - p) ^ 2 - (x - p) ^ 4 / 3 with hA
  have hmono : MonotoneOn A (Icc p 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p 1) ?_ ?_ ?_
      (f' := fun x => log x - log p - log (1 - x) + log (1 - p) - 4 * (x - p) -
        4 / 3 * (x - p) ^ 3)
    · have hc : Continuous fun x : ℝ => binKL p x := by
        have e : (fun x : ℝ => binKL p x) = fun x => x * log x - x * log p +
            ((1 - x) * log (1 - x) - (1 - x) * log (1 - p)) := by
          funext x; unfold binKL; ring
        rw [e]
        exact (continuous_mul_log.sub (continuous_id.mul continuous_const)).add
          ((continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
            ((continuous_const.sub continuous_id).mul continuous_const))
      exact (hc.sub (by fun_prop)).sub (by fun_prop) |>.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hp0.trans hy.1
      have hy1 : 0 < 1 - y := by linarith [hy.2]
      refine HasDerivAt.hasDerivWithinAt ?_
      have h1 := ((hasDerivAt_id y).log hy0.ne').sub_const (log p)
      have h1' := (hasDerivAt_id y).mul h1
      have h2 := (((hasDerivAt_id y).const_sub 1).log hy1.ne').sub_const (log (1 - p))
      have h2' := ((hasDerivAt_id y).const_sub 1).mul h2
      have h3 := ((hasDerivAt_id y).sub_const p).pow 2
      have h4 := ((hasDerivAt_id y).sub_const p).pow 4
      have := ((h1'.add h2').sub (h3.const_mul 2)).sub (h4.div_const 3)
      convert this using 1
      · funext z
        simp only [hA, binKL, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id]
      · simp only [id]
        field_simp
        ring
    · intro y hy
      rw [interior_Icc] at hy
      have hB := klB_nonneg hp0 hy.1.le hy.2
      unfold klB at hB
      have hu : 0 ≤ y - p := by linarith [hy.1]
      have : (y - p) ^ 3 / 4 ≤ (y - 1 / 2) ^ 3 + (1 / 2 - p) ^ 3 := by
        nlinarith [mul_nonneg hu (sq_nonneg ((y - p) / 2 - (1 / 2 - p)))]
      nlinarith
  have h := hmono ⟨le_rfl, hp1.le⟩ ⟨hpx, hx1⟩ hpx
  have h0 : A p = 0 := by
    simp only [hA, binKL, sub_self]; ring
  simp only [hA] at h h0
  linarith

open Nat in
private theorem factorial_eq_stirling {m : ℕ} (hm : m ≠ 0) :
    (m ! : ℝ) = Stirling.stirlingSeq m * (√(2 * m) * (m / exp 1) ^ m) := by
  have h1 : (0 : ℝ) < √(2 * m) := Real.sqrt_pos.2 (by positivity)
  have h2 : (0 : ℝ) < (m / exp 1) ^ m := by positivity
  unfold Stirling.stirlingSeq
  field_simp

private theorem stirlingSeq_le {m : ℕ} (hm : m ≠ 0) : Stirling.stirlingSeq m ≤ exp 1 / √2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simpa using this

open Nat in
/-- **Local Stirling bound for binomial coefficients** (van der Vaart and Wellner 2023, (A.6.5),
p. 629): for `k, m ≥ 1`, `C(k + m, k) (k/(k + m))^k (m/(k + m))^m ≤ √((k + m)/(k m))`. This is
(A.6.5) in the case `p = k/(k + m)` (where `Ψ = 0`), with the book's constant `1/√(2π)` replaced
by `1`. -/
theorem choose_mul_pow_le_sqrt {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    ((k + m).choose k : ℝ) * ((k : ℝ) / (k + m)) ^ k * ((m : ℝ) / (k + m)) ^ m ≤
      √(((k : ℝ) + m) / (k * m)) := by
  have hkm : k + m ≠ 0 := by omega
  have hk0 : (0 : ℝ) < k := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < k + m := by positivity
  have he : 0 < exp 1 := exp_pos 1
  rw [Nat.cast_choose ℝ (Nat.le_add_right k m), Nat.add_sub_cancel_left,
    factorial_eq_stirling hkm, factorial_eq_stirling hk, factorial_eq_stirling hm]
  set Sn := Stirling.stirlingSeq (k + m)
  set Sk := Stirling.stirlingSeq k
  set Sm := Stirling.stirlingSeq m
  have hSk : √π ≤ Sk := Stirling.sqrt_pi_le_stirlingSeq hk
  have hSm : √π ≤ Sm := Stirling.sqrt_pi_le_stirlingSeq hm
  have hSn : Sn ≤ exp 1 / √2 := stirlingSeq_le hkm
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hSk0 : 0 < Sk := hpi.trans_le hSk
  have hSm0 : 0 < Sm := hpi.trans_le hSm
  have hsk : 0 < √(2 * (k : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsm : 0 < √(2 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hid : ((k : ℝ) / exp 1) ^ k * ((m : ℝ) / exp 1) ^ m =
      (((k + m : ℕ) : ℝ) / exp 1) ^ (k + m) * ((k : ℝ) / (k + m)) ^ k *
        ((m : ℝ) / (k + m)) ^ m := by
    push_cast
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    field_simp
    ring
  have hval : Sn * (√(2 * ((k + m : ℕ) : ℝ)) * (((k + m : ℕ) : ℝ) / exp 1) ^ (k + m)) /
      (Sk * (√(2 * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k) *
        (Sm * (√(2 * (m : ℝ)) * ((m : ℝ) / exp 1) ^ m))) *
      ((k : ℝ) / (k + m)) ^ k * ((m : ℝ) / (k + m)) ^ m =
      Sn * √(2 * ((k + m : ℕ) : ℝ)) / (Sk * Sm * (√(2 * (k : ℝ)) * √(2 * (m : ℝ)))) := by
    have hA : 0 < ((k : ℝ) / exp 1) ^ k := by positivity
    have hB : 0 < ((m : ℝ) / exp 1) ^ m := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    have : Sn * (√(2 * ((k + m : ℕ) : ℝ)) * (((k + m : ℕ) : ℝ) / exp 1) ^ (k + m)) *
        ((k : ℝ) / (k + m)) ^ k * ((m : ℝ) / (k + m)) ^ m =
        Sn * √(2 * ((k + m : ℕ) : ℝ)) * (((k + m : ℕ) : ℝ) / exp 1) ^ (k + m) *
          ((k : ℝ) / (k + m)) ^ k * ((m : ℝ) / (k + m)) ^ m := by ring
    rw [this, mul_assoc (Sn * √(2 * ((k + m : ℕ) : ℝ))), mul_assoc
      (Sn * √(2 * ((k + m : ℕ) : ℝ))), ← hid]
    ring
  rw [hval]
  -- the remaining bound
  have hsq : √(2 * ((k + m : ℕ) : ℝ)) = √2 * √((k : ℝ) + m) := by
    push_cast; rw [Real.sqrt_mul (by norm_num)]
  have hsq' : √(2 * (k : ℝ)) * √(2 * (m : ℝ)) = 2 * (√(k : ℝ) * √(m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (√(k : ℝ) * √(m : ℝ)) * this
  have htarget : √(((k : ℝ) + m) / (k * m)) = √((k : ℝ) + m) / (√(k : ℝ) * √(m : ℝ)) := by
    rw [Real.sqrt_div hn0.le, Real.sqrt_mul hk0.le]
  rw [hsq, hsq', htarget]
  have hskm : 0 < √(k : ℝ) * √(m : ℝ) := by positivity
  have hS2 : π ≤ Sk * Sm := by
    have := mul_le_mul hSk hSm hpi.le hSk0.le
    rwa [Real.mul_self_sqrt pi_pos.le] at this
  have hSn0 : 0 ≤ Sn := by
    unfold Sn Stirling.stirlingSeq; positivity
  rw [div_le_div_iff₀ (by positivity) hskm]
  have hs2 : 0 < √(2 : ℝ) := by positivity
  have he3 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Sn * √2 ≤ exp 1 := by
    have := mul_le_mul_of_nonneg_right hSn hs2.le
    rwa [div_mul_cancel₀ _ hs2.ne'] at this
  have hsn : 0 ≤ √((k : ℝ) + m) := Real.sqrt_nonneg _
  have : Sn * (√2 * √((k : ℝ) + m)) ≤ (Sk * Sm * 2) * √((k : ℝ) + m) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hsn
    nlinarith [Real.pi_gt_three]
  calc Sn * (√2 * √((k : ℝ) + m)) * (√(k : ℝ) * √(m : ℝ))
      ≤ (Sk * Sm * 2) * √((k : ℝ) + m) * (√(k : ℝ) * √(m : ℝ)) :=
        mul_le_mul_of_nonneg_right this hskm.le
    _ = √((k : ℝ) + m) * (Sk * Sm * (2 * (√(k : ℝ) * √(m : ℝ)))) := by ring

/-- The binomial point probability in relative-entropy form: for `0 < p < 1` and `k, m ≥ 1`,
`p^k (1 − p)^m = (k/(k + m))^k (m/(k + m))^m e^{−(k + m) binKL(p, k/(k + m))}`. -/
private theorem pow_mul_pow_eq_exp_binKL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k m : ℕ} (hk : k ≠ 0)
    (hm : m ≠ 0) :
    p ^ k * (1 - p) ^ m = ((k : ℝ) / (k + m)) ^ k * ((m : ℝ) / (k + m)) ^ m *
      exp (-(((k : ℝ) + m) * binKL p ((k : ℝ) / (k + m)))) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < k + m := by positivity
  have hq : 0 < 1 - p := by linarith
  have hx : 0 < (k : ℝ) / (k + m) := by positivity
  have h1x : 1 - (k : ℝ) / (k + m) = (m : ℝ) / (k + m) := by field_simp; ring
  have hy : 0 < (m : ℝ) / (k + m) := by positivity
  have hnx : ((k : ℝ) + m) * binKL p ((k : ℝ) / (k + m)) =
      k * (log ((k : ℝ) / (k + m)) - log p) + m * (log ((m : ℝ) / (k + m)) - log (1 - p)) := by
    unfold binKL
    rw [h1x]
    field_simp
  have e1 : ∀ z : ℝ, 0 < z → ∀ j : ℕ, z ^ j = exp (j * log z) := fun z hz j => by
    rw [Real.exp_natCast_mul, Real.exp_log hz]
  rw [hnx, e1 p hp0, e1 (1 - p) hq, e1 _ hx, e1 _ hy, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- `binKL p 1 = −log p`. -/
private theorem binKL_one (p : ℝ) : binKL p 1 = -log p := by
  simp [binKL]

/-- The three regimes of the point bound, combined. -/
private theorem sqrt_mul_exp_le {n p0 : ℝ} (hn : 0 < n) (hp0 : 0 < p0) :
    √2 * exp (-(n * (p0 ^ 4 / 192))) ≤ 20 / p0 ^ 2 / √n := by
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  rw [le_div_iff₀ hsn]
  set a := p0 ^ 4 / 192 with ha
  have ha0 : 0 < a := by positivity
  have hy0 : 0 ≤ √2 * exp (-(n * a)) * √n := by positivity
  have hsq : (√2 * exp (-(n * a)) * √n) ^ 2 = 2 * n * exp (-(n * a)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn.le]; ring
  have hexp : exp (-(n * a)) ^ 2 * exp (2 * (n * a)) = 1 := by
    rw [← exp_natCast_mul, ← exp_add]; push_cast; ring_nf; exact exp_zero
  have hbig : 2 * (n * a) ≤ exp (2 * (n * a)) := by
    linarith [add_one_le_exp (2 * (n * a))]
  have hle : 2 * n * exp (-(n * a)) ^ 2 ≤ (20 / p0 ^ 2) ^ 2 := by
    have hE : 0 < exp (-(n * a)) ^ 2 := by positivity
    have key : 2 * n * exp (-(n * a)) ^ 2 * (2 * a) ≤ 2 := by
      have : 2 * n * exp (-(n * a)) ^ 2 * (2 * a) =
          2 * (2 * (n * a)) * exp (-(n * a)) ^ 2 := by ring
      rw [this]
      calc 2 * (2 * (n * a)) * exp (-(n * a)) ^ 2
          ≤ 2 * exp (2 * (n * a)) * exp (-(n * a)) ^ 2 := by gcongr
        _ = 2 := by rw [mul_assoc, mul_comm (exp _), hexp, mul_one]
    have h2 : 2 * n * exp (-(n * a)) ^ 2 ≤ 1 / a := by
      rw [le_div_iff₀ ha0]; linarith
    calc 2 * n * exp (-(n * a)) ^ 2 ≤ 1 / a := h2
      _ = 192 / p0 ^ 4 := by rw [ha]; field_simp
      _ ≤ (20 / p0 ^ 2) ^ 2 := by
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [← hsq] at hle
  exact (pow_le_pow_iff_left₀ hy0 (by positivity) two_ne_zero).1 hle

/-- **The point bound of Proposition A.6.4** (van der Vaart and Wellner 2023, p. 629, first
display), in binomial form: for `0 < p₀`, `p₀ ≤ p ≤ 1 − p₀`, `n ≥ 1` and `k ≤ n` with
`k/n > p`, writing `u = k/n − p`,
`C(n, k) p^k (1 − p)^{n−k} ≤ (20/p₀²)/√n · e^{−n (2u² + u⁴/4)}`. -/
theorem choose_mul_pow_le {p0 p : ℝ} (hp0 : 0 < p0) (hp0p : p0 ≤ p) (hp1 : p ≤ 1 - p0)
    {n k : ℕ} (hkn : k ≤ n) (hpk : p < (k : ℝ) / n) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      20 / p0 ^ 2 / √n * exp (-(n * (2 * ((k : ℝ) / n - p) ^ 2 +
        ((k : ℝ) / n - p) ^ 4 / 4))) := by
  have hpos : 0 < p := hp0.trans_le hp0p
  have hp0h : p0 ≤ 1 / 2 := by linarith
  have hplt : p < 1 := by linarith
  have hn : n ≠ 0 := by
    rintro rfl; simp at hpk; linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hk : k ≠ 0 := by
    rintro rfl; simp at hpk; linarith
  have hk0 : (0 : ℝ) < k := by positivity
  set x : ℝ := (k : ℝ) / n with hxdef
  have hx1 : x ≤ 1 := by rw [hxdef, div_le_one hn0]; exact_mod_cast hkn
  set u := x - p with hu
  have hKL := binKL_ge hpos hplt hpk.le hx1
  rw [← hu] at hKL
  set E := exp (-(n * (2 * u ^ 2 + u ^ 4 / 4))) with hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  have hcast : ((k + m : ℕ) : ℝ) = (k : ℝ) + m := by push_cast; ring
  -- regime B: `m = 0` or `m < n p₀/2`, where `u ≥ p₀/2`
  have regimeB : (((k + m).choose k : ℝ) * p ^ k * (1 - p) ^ m ≤
      √2 * exp (-(((k + m : ℕ) : ℝ) * binKL p x))) → u ≥ p0 / 2 →
      ((k + m).choose k : ℝ) * p ^ k * (1 - p) ^ m ≤ 20 / p0 ^ 2 / √((k + m : ℕ) : ℝ) * E := by
    intro hB hu2
    have hu0 : 0 ≤ u := by linarith
    have hKL' : 2 * u ^ 2 + u ^ 4 / 4 + p0 ^ 4 / 192 ≤ binKL p x := by
      have : (p0 / 2) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu2 4
      nlinarith
    have h1 : exp (-(((k + m : ℕ) : ℝ) * binKL p x)) ≤
        E * exp (-(((k + m : ℕ) : ℝ) * (p0 ^ 4 / 192))) := by
      rw [hE, ← exp_add, exp_le_exp]
      nlinarith
    have h2 := sqrt_mul_exp_le hn0 hp0
    calc ((k + m).choose k : ℝ) * p ^ k * (1 - p) ^ m
        ≤ √2 * exp (-(((k + m : ℕ) : ℝ) * binKL p x)) := hB
      _ ≤ √2 * (E * exp (-(((k + m : ℕ) : ℝ) * (p0 ^ 4 / 192)))) := by gcongr
      _ = (√2 * exp (-(((k + m : ℕ) : ℝ) * (p0 ^ 4 / 192)))) * E := by ring
      _ ≤ 20 / p0 ^ 2 / √((k + m : ℕ) : ℝ) * E := by gcongr
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- `k = n`
    subst hm
    have hx' : x = 1 := by rw [hxdef, Nat.add_zero, div_self hk0.ne']
    refine regimeB ?_ ?_
    · rw [hx', binKL_one]
      simp only [Nat.add_zero, Nat.choose_self, pow_zero, Nat.cast_one, one_mul, mul_one]
      have h1 : -((k : ℝ) * -log p) = k * log p := by ring
      rw [h1, Real.exp_natCast_mul, Real.exp_log hpos]
      have : (0 : ℝ) ≤ p ^ k := by positivity
      nlinarith [Real.one_lt_sqrt_two]
    · rw [hu, hx']; linarith
  · have hm' : m ≠ 0 := hm.ne'
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by positivity
    have hxk : x = (k : ℝ) / (k + m) := by rw [hxdef, hcast]
    have hpt := pow_mul_pow_eq_exp_binKL hpos hplt hk hm'
    have hst := choose_mul_pow_le_sqrt hk hm'
    rw [← hxk] at hst hpt
    have hpmf : ((k + m).choose k : ℝ) * p ^ k * (1 - p) ^ m ≤
        √(((k : ℝ) + m) / (k * m)) * exp (-(((k + m : ℕ) : ℝ) * binKL p x)) := by
      rw [mul_assoc, hpt, hcast, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hst (exp_pos _).le
    by_cases hreg : (m : ℝ) < ((k + m : ℕ) : ℝ) * p0 / 2
    · refine regimeB (hpmf.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)) ?_
      · refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ (by positivity)]
        rw [hcast] at hreg
        have h3 : 3 * (m : ℝ) < k := by nlinarith
        nlinarith
      · rw [hcast] at hreg
        have : 1 - p0 / 2 < x := by
          rw [hxk, lt_div_iff₀ (by positivity)]; nlinarith
        rw [hu]; linarith
    · push Not at hreg
      rw [hcast] at hreg
      have hkp : ((k : ℝ) + m) * p0 ≤ k := by
        have : p * ((k : ℝ) + m) < k := by rwa [hxk, lt_div_iff₀ (by positivity)] at hpk
        nlinarith
      refine hpmf.trans ?_
      rw [hcast]
      refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
      · have hn' : (0 : ℝ) < k + m := by positivity
        have hr : 20 / p0 ^ 2 / √((k : ℝ) + m) = √((20 / p0 ^ 2) ^ 2 / ((k : ℝ) + m)) := by
          rw [Real.sqrt_div' _ hn'.le, Real.sqrt_sq (by positivity)]
        rw [hr]
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_div_iff₀ (by positivity) hn']
        set c := (20 / p0 ^ 2) ^ 2 with hc
        have hc2 : 2 ≤ c * p0 ^ 2 := by
          have hp2 : p0 ^ 2 ≤ 1 := by nlinarith
          have hp2' : 0 < p0 ^ 2 := by positivity
          have : c * p0 ^ 2 = 400 / p0 ^ 2 := by rw [hc]; field_simp; norm_num
          rw [this, le_div_iff₀ hp2']
          linarith
        have hkm : ((k : ℝ) + m) * p0 * (((k : ℝ) + m) * p0 / 2) ≤ k * m :=
          mul_le_mul hkp hreg (by positivity) hk0.le
        have hc0 : 0 ≤ c := by positivity
        have h5 := mul_le_mul_of_nonneg_left hkm hc0
        have h6 := mul_le_mul_of_nonneg_right hc2 (mul_self_nonneg ((k : ℝ) + m))
        have h7 : c * (((k : ℝ) + m) * p0 * (((k : ℝ) + m) * p0 / 2)) =
            c * p0 ^ 2 * (((k : ℝ) + m) * ((k : ℝ) + m)) / 2 := by ring
        linarith
      · have hn' : (0 : ℝ) < k + m := by positivity
        have hle : 2 * u ^ 2 + u ^ 4 / 4 ≤ binKL p x := by
          have : 0 ≤ u ^ 4 := by positivity
          linarith
        rw [hE, hcast, exp_le_exp]
        have := mul_le_mul_of_nonneg_left hle hn'.le
        linarith

/-! ### Binomial probabilities as finite sums -/

private theorem binomial_apply_eq_sum (n : ℕ) (p : I) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    Bin(n, p) S = ENNReal.ofReal (∑ k ∈ (Finset.Iic n).filter (· ∈ S),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
  rw [binomial_eq_sum_dirac, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg
    (fun k _ => binomial_nonneg), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
  by_cases hk : k ∈ S <;> simp [hk]

/-- Convexity of `h(y) = 2y² + y⁴/4`: `h(y) ≥ h(u) + (y − u)(4u + u³)`. -/
private theorem h4_ge_tangent (y u : ℝ) :
    2 * u ^ 2 + u ^ 4 / 4 + (y - u) * (4 * u + u ^ 3) ≤ 2 * y ^ 2 + y ^ 4 / 4 := by
  have : 2 * y ^ 2 + y ^ 4 / 4 - (2 * u ^ 2 + u ^ 4 / 4 + (y - u) * (4 * u + u ^ 3)) =
      2 * (y - u) ^ 2 + (y - u) ^ 2 * ((y + u) ^ 2 + 2 * u ^ 2) / 4 := by ring
  have h0 : 0 ≤ 2 * (y - u) ^ 2 + (y - u) ^ 2 * ((y + u) ^ 2 + 2 * u ^ 2) / 4 := by positivity
  linarith

/-- A geometric tail bound over a finite set of naturals `≥ a`. -/
private theorem sum_exp_neg_mul_le {d a : ℝ} (hd : 0 < d) (F : Finset ℕ)
    (hF : ∀ k ∈ F, a ≤ k) :
    ∑ k ∈ F, exp (-(k * d)) ≤ exp (-(a * d)) / (1 - exp (-d)) := by
  set r := exp (-d) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by rw [hr, exp_lt_one_iff]; linarith
  have hpow : ∀ k : ℕ, exp (-(k * d)) = r ^ k := fun k => by
    rw [hr, ← Real.exp_natCast_mul]; ring_nf
  set m0 := ⌈a⌉₊
  set M := F.sup id + 1
  have hsub : F ⊆ Finset.Ico m0 (m0 + M) := by
    intro k hk
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.2 (hF k hk), ?_⟩
    have : k ≤ F.sup id := Finset.le_sup (f := id) hk
    omega
  calc ∑ k ∈ F, exp (-(k * d)) = ∑ k ∈ F, r ^ k := Finset.sum_congr rfl fun k _ => hpow k
    _ ≤ ∑ k ∈ Finset.Ico m0 (m0 + M), r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
    _ ≤ r ^ m0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ ≤ exp (-(a * d)) / (1 - r) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        rw [← hpow, exp_le_exp]
        have : a ≤ m0 := Nat.le_ceil a
        nlinarith

/-! ### Proposition A.6.4 -/

/-- **Proposition A.6.4, first display** (Talagrand's inequality; van der Vaart and Wellner 2023,
p. 629): for `0 < p₀` and `p₀ ≤ p ≤ 1 − p₀`, if `n Ȳₙ` is binomial `(n, p)` (so `Ȳₙ` is the
average of `n` independent Bernoulli `p` variables), then for every `λ > 0`,
`P(√n (Ȳₙ − p) = λ) ≤ (K₁/√n) e^{−(2λ² + λ⁴/(4n))}` with `K₁ = 20/p₀²`. -/
theorem binomial_measure_eq_le {p0 : ℝ} (hp0 : 0 < p0) (n : ℕ) (p : I) (hp0p : p0 ≤ p)
    (hp1 : (p : ℝ) ≤ 1 - p0) {x : ℝ} (hx : 0 < x) :
    Bin(n, p) {k : ℕ | √n * ((k : ℝ) / n - p) = x} ≤
      ENNReal.ofReal (20 / p0 ^ 2 / √n * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n)))) := by
  classical
  rw [binomial_apply_eq_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  set T := (Finset.Iic n).filter (· ∈ {k : ℕ | √n * ((k : ℝ) / n - p) = x})
  have hmem : ∀ k ∈ T, k ≤ n ∧ √n * ((k : ℝ) / n - p) = x := fun k hk => by
    simpa [T] using hk
  have hcard : T.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨-, ha⟩ := hmem a ha
    obtain ⟨-, hb⟩ := hmem b hb
    have hsn : √(n : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at ha; linarith
    have hn : (n : ℝ) ≠ 0 := by intro h; apply hsn; rw [h, Real.sqrt_zero]
    have : (a : ℝ) / n = b / n := by
      have := ha.trans hb.symm
      have := mul_left_cancel₀ hsn this
      linarith
    rw [div_left_inj' hn] at this
    exact_mod_cast this
  have hterm : ∀ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
      20 / p0 ^ 2 / √n * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n))) := by
    intro k hk
    obtain ⟨hkn, hkx⟩ := hmem k hk
    have hsn : 0 < √(n : ℝ) := by
      rcases (Real.sqrt_nonneg (n : ℝ)).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hkx; linarith
    have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hsn
    have hu : (k : ℝ) / n - p = x / √n := by
      rw [eq_div_iff hsn.ne', mul_comm]; exact hkx
    have hpk : (p : ℝ) < (k : ℝ) / n := by
      have : 0 < x / √n := div_pos hx hsn
      linarith
    refine (choose_mul_pow_le hp0 hp0p hp1 hkn hpk).trans (le_of_eq ?_)
    rw [hu]
    congr 2
    have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    field_simp
    rw [show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, hs2]
    ring
  calc ∑ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
      ≤ T.card • (20 / p0 ^ 2 / √n * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n)))) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 1 • (20 / p0 ^ 2 / √n * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n)))) := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := one_nsmul _

/-- **Proposition A.6.4, second display, on the range `λ ≤ √n`** (van der Vaart and Wellner
2023, p. 629): for `0 < p₀`, `p₀ ≤ p ≤ 1 − p₀` and `0 < t ≤ λ ≤ √n`,
`P(√n (Ȳₙ − p) ≥ t) ≤ (K₂/λ) e^{−(2λ² + λ⁴/(4n))} e^{5λ(λ − t)}` with `K₂ = 25/p₀²`.
The book states this for `0 < t < λ` without the restriction `λ ≤ √n`, which its proof uses
(the bound `h′(x) ≤ 5x` for `x = λ/√n ≤ 1`); without it the display is false
(`not_forall_binomial_measure_ge_le_printed`). The case `t = λ` is included. -/
theorem binomial_measure_ge_le {p0 : ℝ} (hp0 : 0 < p0) (n : ℕ) (p : I) (hp0p : p0 ≤ p)
    (hp1 : (p : ℝ) ≤ 1 - p0) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (hxn : x ≤ √n) :
    Bin(n, p) {k : ℕ | t ≤ √n * ((k : ℝ) / n - p)} ≤
      ENNReal.ofReal (25 / p0 ^ 2 / x * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n))) *
        exp (5 * x * (x - t))) := by
  classical
  rw [binomial_apply_eq_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : 0 < x := ht.trans_le htx
  have hsn : 0 < √(n : ℝ) := hx.trans_le hxn
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hsn
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set sn := √(n : ℝ) with hsn_def
  set T := (Finset.Iic n).filter (· ∈ {k : ℕ | t ≤ sn * ((k : ℝ) / n - p)})
  have hmem : ∀ k ∈ T, k ≤ n ∧ t ≤ sn * ((k : ℝ) / n - p) := fun k hk => by
    simpa [T] using hk
  set u := x / sn with hu
  have hu0 : 0 < u := div_pos hx hsn
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hsn]; exact hxn
  set d := 4 * u + u ^ 3 with hd
  have hd0 : 0 < d := by positivity
  have hd5 : d ≤ 5 * u := by
    have : u ^ 3 ≤ u := by
      calc u ^ 3 = u * u ^ 2 := by ring
        _ ≤ u * 1 := by gcongr; nlinarith
        _ = u := mul_one u
    linarith
  set c0 := n * (p : ℝ) + sn * x with hc0
  set E := exp (-(2 * x ^ 2 + x ^ 4 / (4 * n))) with hE
  have hnh : (n : ℝ) * (2 * u ^ 2 + u ^ 4 / 4) = 2 * x ^ 2 + x ^ 4 / (4 * n) := by
    rw [hu]; field_simp
    rw [show sn ^ 4 = (sn ^ 2) ^ 2 by ring, hs2]; ring
  have hnu : (n : ℝ) * u = sn * x := by
    rw [hu]; field_simp; rw [hs2]
  -- the bound for each term
  have hterm : ∀ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
      20 / p0 ^ 2 / sn * E * exp (-((k : ℝ) * d) + c0 * d) := by
    intro k hk
    obtain ⟨hkn, hkt⟩ := hmem k hk
    have hpk : (p : ℝ) < (k : ℝ) / n := by
      have : 0 < sn * ((k : ℝ) / n - p) := ht.trans_le hkt
      have := (pos_iff_pos_of_mul_pos this).1 hsn
      linarith
    refine (choose_mul_pow_le hp0 hp0p hp1 hkn hpk).trans ?_
    rw [mul_assoc, hE, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have htan := h4_ge_tangent ((k : ℝ) / n - p) u
    have h1 := mul_le_mul_of_nonneg_left htan hn0.le
    have h2 : (n : ℝ) * ((k : ℝ) / n - p - u) * d = (k - c0) * d := by
      rw [hc0, ← hnu]; field_simp; ring
    nlinarith
  have hkT : ∀ k ∈ T, n * (p : ℝ) + sn * t ≤ k := by
    intro k hk
    obtain ⟨-, hkt⟩ := hmem k hk
    have : sn * t ≤ sn * (sn * ((k : ℝ) / n - p)) := mul_le_mul_of_nonneg_left hkt hsn.le
    have e : sn * (sn * ((k : ℝ) / n - p)) = k - n * p := by
      rw [← mul_assoc, ← sq, hs2]; field_simp
    linarith
  have hgeo := sum_exp_neg_mul_le hd0 T hkT
  have h1 : 0 < 1 - exp (-d) := by
    have : exp (-d) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have hgeom1 : 1 / (1 - exp (-d)) ≤ 1 + 1 / d := by
    rw [div_le_iff₀ h1]
    have h2 : 1 + d ≤ exp d := by linarith [add_one_le_exp d]
    have h3 : exp (-d) * exp d = 1 := by rw [← exp_add]; simp
    have h4 : (1 + 1 / d) * (1 - exp (-d)) = 1 + 1 / d - (1 + 1 / d) * exp (-d) := by ring
    rw [h4]
    have h5 : (1 + 1 / d) * exp (-d) ≤ 1 / d := by
      have : (1 + 1 / d) = (1 + d) / d := by
        rw [eq_div_iff hd0.ne', add_mul, one_div, inv_mul_cancel₀ hd0.ne']; ring
      rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd0]
      calc (1 + d) * exp (-d) ≤ exp d * exp (-d) := by gcongr
        _ = 1 := by rw [mul_comm, h3]
    linarith
  have hexp5 : exp (c0 * d) * exp (-((n * (p : ℝ) + sn * t) * d)) ≤ exp (5 * x * (x - t)) := by
    rw [← exp_add, exp_le_exp, hc0]
    have : (n * (p : ℝ) + sn * x) * d + -((n * (p : ℝ) + sn * t) * d) = sn * (x - t) * d := by
      ring
    rw [this]
    have hxt : 0 ≤ sn * (x - t) := mul_nonneg hsn.le (by linarith)
    calc sn * (x - t) * d ≤ sn * (x - t) * (5 * u) := mul_le_mul_of_nonneg_left hd5 hxt
      _ = 5 * x * (x - t) := by rw [hu]; field_simp
  calc ∑ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
      ≤ ∑ k ∈ T, 20 / p0 ^ 2 / sn * E * exp (-((k : ℝ) * d) + c0 * d) :=
        Finset.sum_le_sum hterm
    _ = 20 / p0 ^ 2 / sn * E * exp (c0 * d) * ∑ k ∈ T, exp (-((k : ℝ) * d)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [exp_add]; ring
    _ ≤ 20 / p0 ^ 2 / sn * E * exp (c0 * d) *
        (exp (-((n * (p : ℝ) + sn * t) * d)) / (1 - exp (-d))) := by gcongr
    _ = 20 / p0 ^ 2 / sn * E * (exp (c0 * d) * exp (-((n * (p : ℝ) + sn * t) * d))) *
        (1 / (1 - exp (-d))) := by ring
    _ ≤ 20 / p0 ^ 2 / sn * E * exp (5 * x * (x - t)) * (1 + 1 / d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp5 (by positivity)) hgeom1
          (by positivity) (by positivity)
    _ ≤ 20 / p0 ^ 2 / sn * E * exp (5 * x * (x - t)) * (1 + sn / (4 * x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1 / d ≤ sn / (4 * x) := by
          rw [div_le_div_iff₀ hd0 (by positivity), one_mul]
          have : sn * (4 * u) ≤ sn * d := by
            refine mul_le_mul_of_nonneg_left ?_ hsn.le; nlinarith [pow_pos hu0 3]
          have e : sn * (4 * u) = 4 * x := by rw [hu]; field_simp
          linarith
        linarith
    _ = 20 / p0 ^ 2 * (1 / sn + 1 / (4 * x)) * E * exp (5 * x * (x - t)) := by
        field_simp
    _ ≤ 20 / p0 ^ 2 * (1 / x + 1 / (4 * x)) * E * exp (5 * x * (x - t)) := by
        gcongr
    _ = 25 / p0 ^ 2 / x * E * exp (5 * x * (x - t)) := by
        field_simp; ring

/-- **Proposition A.6.4, third display** (van der Vaart and Wellner 2023, p. 629): for `0 < p₀`,
`p₀ ≤ p ≤ 1 − p₀` and every `λ > 0`,
`P(√n (Ȳₙ − p) ≥ λ) ≤ (K₂/λ) e^{−(2λ² + λ⁴/(4n))}` with `K₂ = 25/p₀²`. -/
theorem binomial_measure_ge_le_self {p0 : ℝ} (hp0 : 0 < p0) (n : ℕ) (p : I) (hp0p : p0 ≤ p)
    (hp1 : (p : ℝ) ≤ 1 - p0) {x : ℝ} (hx : 0 < x) :
    Bin(n, p) {k : ℕ | x ≤ √n * ((k : ℝ) / n - p)} ≤
      ENNReal.ofReal (25 / p0 ^ 2 / x * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n)))) := by
  classical
  rcases le_or_gt x (√n) with hxn | hxn
  · have := binomial_measure_ge_le hp0 n p hp0p hp1 hx le_rfl hxn
    rwa [sub_self, mul_zero, exp_zero, mul_one] at this
  · have hlt : ∀ k : ℕ, k ≤ n → √(n : ℝ) * ((k : ℝ) / n - p) < x := by
      intro k hk
      have hp : (0 : ℝ) < p := hp0.trans_le hp0p
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using hx
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hk1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hk
      have : √(n : ℝ) * ((k : ℝ) / n - p) ≤ √n * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    rw [binomial_apply_eq_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (Finset.Iic n).filter (· ∈ {k : ℕ | x ≤ √n * ((k : ℝ) / n - p)}) = ∅ := by
      refine Finset.filter_false_of_mem fun k hk hmem => ?_
      exact absurd (hlt k (Finset.mem_Iic.1 hk)) (not_lt.2 hmem)
    rw [this, Finset.sum_empty]
    positivity

/-- **The printed second display of Proposition A.6.4 is false** (p. 629): it is stated for
`0 < t < λ` with no upper bound on `λ`. For every `p₀ ∈ (0, 1/2]` and every constant `K₂`,
with `p = 1/2` (so `p₀ ≤ p ≤ 1 − p₀`), `n = 1` and `t = 1/4`, there is `λ > t` at which
`(K₂/λ) e^{−(2λ² + λ⁴/(4n))} e^{5λ(λ − t)} < P(√n (Ȳₙ − p) ≥ t) = 1/2`. -/
theorem not_forall_binomial_measure_ge_le_printed (K2 : ℝ) :
    ∃ x : ℝ, 1 / 4 < x ∧
      ENNReal.ofReal (K2 / x * exp (-(2 * x ^ 2 + x ^ 4 / (4 * (1 : ℕ)))) *
        exp (5 * x * (x - 1 / 4))) <
      Bin(1, (⟨1 / 2, by norm_num, by norm_num⟩ : I))
        {k : ℕ | 1 / 4 ≤ √(1 : ℕ) * ((k : ℝ) / (1 : ℕ) - (1 / 2 : ℝ))} := by
  classical
  refine ⟨4 + 2 * |K2|, by linarith [abs_nonneg K2], ?_⟩
  set x := 4 + 2 * |K2| with hx
  have hx4 : 4 ≤ x := by rw [hx]; linarith [abs_nonneg K2]
  have hx0 : 0 < x := by linarith
  rw [binomial_apply_eq_sum]
  have hT : (Finset.Iic 1).filter (· ∈ {k : ℕ | 1 / 4 ≤ √(1 : ℕ) * ((k : ℝ) / (1 : ℕ) -
      (1 / 2 : ℝ))}) = {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_ofPred_eq, Nat.cast_one,
      Real.sqrt_one, one_mul, div_one, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hk2⟩
      interval_cases k
      · norm_num at hk2
      · rfl
    · rintro rfl; norm_num
  rw [hT, Finset.sum_singleton]
  norm_num
  -- the bound is below `1/2`
  have hexp : exp (-(2 * x ^ 2 + x ^ 4 / 4)) * exp (5 * x * (x - 1 / 4)) ≤ exp (-x ^ 2) := by
    rw [← exp_add, exp_le_exp]
    have hx2 : 16 ≤ x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2)]
  have hexp2 : exp (-x ^ 2) ≤ 1 / 17 := by
    have h1 : 1 + x ^ 2 ≤ exp (x ^ 2) := by linarith [add_one_le_exp (x ^ 2)]
    have h2 : exp (-x ^ 2) * exp (x ^ 2) = 1 := by rw [← exp_add]; simp
    have hx2 : 16 ≤ x ^ 2 := by nlinarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [exp_pos (-x ^ 2)]
  have hK : K2 / x ≤ 1 / 2 := by
    rw [div_le_iff₀ hx0]
    have := le_abs_self K2
    linarith
  have hE0 : 0 ≤ exp (-(2 * x ^ 2 + x ^ 4 / 4)) * exp (5 * x * (x - 1 / 4)) := by positivity
  have e : -(x ^ 4 / 4) + -(2 * x ^ 2) = -(2 * x ^ 2 + x ^ 4 / 4) := by ring
  rw [e, mul_assoc]
  calc K2 / x * (exp (-(2 * x ^ 2 + x ^ 4 / 4)) * exp (5 * x * (x - 1 / 4)))
      ≤ 1 / 2 * (exp (-(2 * x ^ 2 + x ^ 4 / 4)) * exp (5 * x * (x - 1 / 4))) :=
        mul_le_mul_of_nonneg_right hK hE0
    _ ≤ 1 / 2 * (1 / 17) := by gcongr; exact hexp.trans hexp2
    _ < 1 / 2 := by norm_num

/-- Lower deviations of `Bin(n, p)` are upper deviations of `Bin(n, 1 − p)` (via `k ↦ n − k`). -/
theorem binomial_measure_lower_eq (n : ℕ) (p : I) (t : ℝ) :
    Bin(n, p) {k : ℕ | t ≤ √n * ((p : ℝ) - k / n)} =
      Bin(n, σ p) {k : ℕ | t ≤ √n * ((k : ℝ) / n - (σ p : I))} := by
  classical
  rw [binomial_apply_eq_sum, binomial_apply_eq_sum, unitInterval.coe_symm_eq]
  congr 1
  have hkey : ∀ k : ℕ, k ≤ n →
      √(n : ℝ) * ((((n - k : ℕ) : ℝ)) / n - (1 - (p : ℝ))) = √n * ((p : ℝ) - k / n) := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hk]
    congr 1
    field_simp
    ring
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨Nat.sub_le n k, ?_⟩
    rw [hkey k hk.1]; exact hk.2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨Nat.sub_le n k, ?_⟩
    rw [← hkey (n - k) (Nat.sub_le n k), Nat.sub_sub_self hk.1]; exact hk.2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk
    exact Nat.sub_sub_self hk.1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk
    exact Nat.sub_sub_self hk.1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk
    rw [Nat.sub_sub_self hk.1, Nat.choose_symm hk.1, sub_sub_cancel]
    ring

/-- **Two-sided form of Proposition A.6.4, second display** (on `λ ≤ √n`), as used for the
absolute deviation of a binomial variable: for `0 < p₀`, `p₀ ≤ p ≤ 1 − p₀` and
`0 < t ≤ λ ≤ √n`,
`P(√n |Ȳₙ − p| ≥ t) ≤ 2 (K₂/λ) e^{−(2λ² + λ⁴/(4n))} e^{5λ(λ − t)}` with `K₂ = 25/p₀²`. -/
theorem binomial_measure_abs_ge_le {p0 : ℝ} (hp0 : 0 < p0) (n : ℕ) (p : I) (hp0p : p0 ≤ p)
    (hp1 : (p : ℝ) ≤ 1 - p0) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (hxn : x ≤ √n) :
    Bin(n, p) {k : ℕ | t ≤ √n * |(k : ℝ) / n - p|} ≤
      ENNReal.ofReal (2 * (25 / p0 ^ 2 / x * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n))) *
        exp (5 * x * (x - t)))) := by
  have hsub : {k : ℕ | t ≤ √n * |(k : ℝ) / n - p|} ⊆
      {k : ℕ | t ≤ √n * ((k : ℝ) / n - p)} ∪ {k : ℕ | t ≤ √n * ((p : ℝ) - k / n)} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hk ⊢
    rcases le_total 0 ((k : ℝ) / n - p) with h | h
    · left; rwa [abs_of_nonneg h] at hk
    · right; rwa [abs_of_nonpos h, neg_sub] at hk
  have hup := binomial_measure_ge_le hp0 n p hp0p hp1 ht htx hxn
  have hlo := binomial_measure_ge_le hp0 n (σ p) (by rw [unitInterval.coe_symm_eq]; linarith)
    (by rw [unitInterval.coe_symm_eq]; linarith) ht htx hxn
  rw [← binomial_measure_lower_eq] at hlo
  have hB : 0 ≤ 25 / p0 ^ 2 / x * exp (-(2 * x ^ 2 + x ^ 4 / (4 * n))) *
      exp (5 * x * (x - t)) := by
    have : 0 < x := ht.trans_le htx
    positivity
  calc Bin(n, p) {k : ℕ | t ≤ √n * |(k : ℝ) / n - p|}
      ≤ Bin(n, p) ({k : ℕ | t ≤ √n * ((k : ℝ) / n - p)} ∪
          {k : ℕ | t ≤ √n * ((p : ℝ) - k / n)}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hup hlo
    _ = _ := by rw [← ENNReal.ofReal_add hB hB]; congr 1; ring

/-- **Non-vacuity** of the second display: with `p₀ = p = 1/2`, `n = 4`, `t = λ = 1 ≤ √4`, the
event `{√n (Ȳₙ − p) ≥ 1}` has positive probability (it contains `n Ȳₙ = 4`), and the bound
applies. -/
example : 0 < Bin(4, (⟨1 / 2, by norm_num, by norm_num⟩ : I))
      {k : ℕ | 1 ≤ √(4 : ℕ) * ((k : ℝ) / (4 : ℕ) - (1 / 2 : ℝ))} ∧
    Bin(4, (⟨1 / 2, by norm_num, by norm_num⟩ : I))
      {k : ℕ | 1 ≤ √(4 : ℕ) * ((k : ℝ) / (4 : ℕ) - (1 / 2 : ℝ))} ≤
      ENNReal.ofReal (25 / (1 / 2) ^ 2 / 1 * exp (-(2 * 1 ^ 2 + 1 ^ 4 / (4 * (4 : ℕ)))) *
        exp (5 * 1 * (1 - 1))) := by
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, binomial_measure_ge_le (by norm_num) 4 _ (by simp) (by norm_num) one_pos le_rfl
    (by rw [h4]; norm_num)⟩
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2
    (show (4 : ℕ) ∈ {k : ℕ | 1 ≤ √(4 : ℕ) * ((k : ℝ) / (4 : ℕ) - (1 / 2 : ℝ))} by
      simp only [Set.mem_ofPred_eq]; rw [h4]; norm_num)))
  rw [binomial_singleton]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
    ENNReal.ofReal_pos]
  norm_num

end EmpiricalProcess.BinomialTail
