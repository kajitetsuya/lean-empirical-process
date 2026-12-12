/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Population centering preserves the changing-row Lindeberg condition

This supplies the envelope step for corrected Theorem 2.8.10 of van der
Vaart and Wellner (2023), p. 265, using the Lindeberg condition (2.8.6),
p. 264. Each row has a proper L2 envelope. No uniform first or second moment
bound is assumed. Strict tails are used; the printed weak tails imply them,
and the converse follows by reducing any positive threshold by a factor two.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {P : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (P n)] {F : ℕ → X → ℝ}

omit [∀ n, IsProbabilityMeasure (P n)] in
private theorem integrable_row_tail (hFm : ∀ n, Measurable (F n))
    (hF2 : ∀ n, MemLp (F n) 2 (P n)) (n : ℕ) (a : ℝ) :
    Integrable (fun x => {y : ℝ | a * Real.sqrt n < y}.indicator
      (fun y => y ^ 2) (F n x)) (P n) := by
  have hi := (hF2 n).integrable_sq.indicator
    (measurableSet_lt (measurable_const (a := a * Real.sqrt n)) (hFm n))
  convert hi using 1
  funext x
  by_cases h : a * Real.sqrt n < F n x <;> simp [Set.indicator, h]

private theorem integral_sq_le_threshold_add_tail (hFm : ∀ n, Measurable (F n))
    (hF0 : ∀ n x, 0 ≤ F n x) (hF2 : ∀ n, MemLp (F n) 2 (P n))
    (n : ℕ) {a : ℝ} (_ha : 0 < a) :
    (∫ x, F n x ^ 2 ∂P n) ≤ a ^ 2 * n +
      ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F n x) ∂P n := by
  have ht := integrable_row_tail hFm hF2 n a
  have h := integral_mono (hF2 n).integrable_sq ((integrable_const (a ^ 2 * n)).add ht)
    (fun x => show F n x ^ 2 ≤ a ^ 2 * n +
      {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F n x) from by
        by_cases hx : a * Real.sqrt n < F n x
        · simp only [Set.indicator, mem_ofPred_eq, ite_eq_left hx]
          nlinarith [sq_nonneg a, Nat.cast_nonneg (α := ℝ) n]
        · simp only [Set.indicator, mem_ofPred_eq, ite_eq_right hx, add_zero]
          have hle : F n x ≤ a * Real.sqrt n := le_of_not_gt hx
          have hs := pow_le_pow_left₀ (hF0 n x) hle 2
          simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hs)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ht] at h
  simpa using h

/-- Lindeberg implies P_n F_n²/n tends to zero, the envelope estimate needed
for population centering in Theorem 2.8.10 (van der Vaart and Wellner (2023),
p. 265; condition (2.8.6), p. 264). Proper all-row L2 integrability is explicit;
no uniform second-moment bound is imposed. -/
theorem tendsto_integral_sq_div_nat_of_lindeberg
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n x, 0 ≤ F n x)
    (hF2 : ∀ n, MemLp (F n) 2 (P n))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
      ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F n x) ∂P n)
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∫ x, F n x ^ 2 ∂P n) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg n)), ?_⟩
  intro ε hε
  let a : ℝ := Real.sqrt (ε / 4)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
  have ht := (hL a ha).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have htail0 : 0 ≤ ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator
      (fun y => y ^ 2) (F n x) ∂P n := integral_nonneg fun x => by
        simp only [Set.indicator]
        split_ifs <;> positivity
  have h := integral_sq_le_threshold_add_tail hFm hF0 hF2 n ha
  have hd := (div_le_div_of_nonneg_right h hn0.le)
  rw [add_div, mul_div_cancel_right₀ _ hn0.ne'] at hd
  have htd := div_le_self htail0 hnR
  linarith

/-- Lindeberg implies P_n F_n=o(sqrt n), the growing-mean control needed to
center envelopes in Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265).
The conclusion allows divergent envelope means and second moments. -/
theorem tendsto_integral_div_sqrt_of_lindeberg
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n x, 0 ≤ F n x)
    (hF2 : ∀ n, MemLp (F n) 2 (P n))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
      ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F n x) ∂P n)
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∫ x, F n x ∂P n) / Real.sqrt n) atTop (𝓝 0) := by
  have hsq := tendsto_integral_sq_div_nat_of_lindeberg hFm hF0 hF2 hL
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
  · intro n
    exact div_nonneg (integral_nonneg (hF0 n)) (Real.sqrt_nonneg _)
  · intro n
    have hcs := variance_nonneg (F n) (P n)
    rw [variance_eq_sub (hF2 n)] at hcs
    simp only [Pi.pow_apply] at hcs
    have h0 : 0 ≤ (∫ x, F n x ^ 2 ∂P n) / n :=
      div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg n)
    apply (Real.le_sqrt (div_nonneg (integral_nonneg (hF0 n)) (Real.sqrt_nonneg _)) h0).2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (by linarith :
      (∫ x, F n x ∂P n) ^ 2 ≤ ∫ x, F n x ^ 2 ∂P n) (Nat.cast_nonneg n)

/-- Adding the row mean preserves Lindeberg, the envelope-centering step for
Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265). The new envelope
F_n+P_n F_n has a proper L2 moment in each row. Its positive-threshold tail
is eventually bounded by four times the original half-threshold tail.
No uniform first or second moment bound is assumed. -/
theorem lindeberg_centeredEnvelope
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n x, 0 ≤ F n x)
    (hF2 : ∀ n, MemLp (F n) 2 (P n))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
      ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F n x) ∂P n)
        atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
      ∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2)
        (F n x + ∫ y, F n y ∂P n) ∂P n) atTop (𝓝 0) := by
  intro a ha
  let M : ℕ → ℝ := fun n => ∫ y, F n y ∂P n
  have hM0 : ∀ n, 0 ≤ M n := fun n => integral_nonneg (hF0 n)
  have hMean := tendsto_integral_div_sqrt_of_lindeberg hFm hF0 hF2 hL
  have hSmall := hMean.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 2))
  have hBound : ∀ᶠ n in atTop,
      (∫ x, {y : ℝ | a * Real.sqrt n < y}.indicator (fun y => y ^ 2)
        (F n x + M n) ∂P n) ≤
      4 * ∫ x, {y : ℝ | (a / 2) * Real.sqrt n < y}.indicator
        (fun y => y ^ 2) (F n x) ∂P n := by
    filter_upwards [hSmall, eventually_gt_atTop 0] with n hn hn0
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have hm : M n < (a / 2) * Real.sqrt n := (div_lt_iff₀ hs).1 hn
    have htNew := integrable_row_tail
      (P := P) (F := fun n x => F n x + M n)
      (fun n => (hFm n).add_const _) (fun n => (hF2 n).add (memLp_const _)) n a
    have htOld := integrable_row_tail hFm hF2 n (a / 2)
    rw [← integral_const_mul 4]
    apply integral_mono htNew (htOld.const_mul 4)
    intro x
    by_cases hx : a * Real.sqrt n < F n x + M n
    · have ho : (a / 2) * Real.sqrt n < F n x := by linarith
      have hMF : M n ≤ F n x := by linarith
      simp only [Set.indicator, mem_ofPred_eq, ite_eq_left hx, ite_eq_left ho]
      have hp := pow_le_pow_left₀ (add_nonneg (hF0 n x) (hM0 n))
        (by linarith : F n x + M n ≤ 2 * F n x) 2
      nlinarith
    · simp only [Set.indicator, mem_ofPred_eq, ite_eq_right hx]
      split_ifs <;> positivity
  have hUpper := (hL (a / 2) (by positivity)).const_mul 4
  simp only [mul_zero] at hUpper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun n => integral_nonneg fun x => by
      simp only [Set.indicator]
      split_ifs <;> positivity) hBound

end EmpiricalProcess
