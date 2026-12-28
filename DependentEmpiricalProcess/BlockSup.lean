/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic

/-!
# Blocks for the uniform deviation of an empirical measure

Deterministic bounds for `empiricalSup P F n x`, the uniform deviation of the empirical measure of `x 0, …, x (n - 1)`
from `P` over a class `F`, by averages of the same quantity over shorter blocks of the sample. The blocks are either
sampled with a gap or slide along the sample. The boundary terms are bounded by an envelope `H` of the centered class.
-/

open MeasureTheory Finset EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {F : Set (𝒳 → ℝ)} {H : 𝒳 → ℝ≥0∞}

/-- Consecutive blocks of length `q`. -/
theorem sum_range_mul_eq_sum_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (q k : ℕ) :
    ∑ i ∈ range (q * k), g i = ∑ j ∈ range k, ∑ s ∈ range q, g (q * j + s) := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- Replacing sample points changes the uniform deviation by at most the envelope at the points that differ. -/
theorem empiricalSup_le_add [DecidableEq 𝒳] (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x) {m : ℕ} (x y : Fin m → 𝒳) :
    empiricalSup P F m x ≤ empiricalSup P F m y +
      ‖(m : ℝ)⁻¹‖ₑ * ∑ i, if x i = y i then 0 else H (x i) + H (y i) := by
  refine iSup₂_le fun f hf => ?_
  have h1 : (m : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P) = (m : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ y, f y ∂P) +
      (m : ℝ)⁻¹ * ∑ i, ((f (x i) - ∫ y, f y ∂P) - (f (y i) - ∫ y, f y ∂P)) := by
    rw [← mul_add, ← sum_add_distrib]
    simp
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add
    (le_iSup₂_of_le (f := fun f (_ : f ∈ F) => ‖(m : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ) f hf le_rfl) ?_)
  rw [eNorm_mul]
  gcongr
  refine (eNorm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  split_ifs with h
  · simp [h]
  · exact (eNorm_sub_le).trans (add_le_add (hH f hf _) (hH f hf _))

/-- A sum over a block in terms of the uniform deviation. -/
theorem eNorm_sum_le_mul_empiricalSup {f : 𝒳 → ℝ} (hf : f ∈ F) (m : ℕ) (x : Fin m → 𝒳) :
    ‖∑ i, (f (x i) - ∫ y, f y ∂P)‖ₑ ≤ m * empiricalSup P F m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : ∑ i, (f (x i) - ∫ y, f y ∂P) = (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P)) := by
    field_simp
  rw [h1, eNorm_mul, Real.eNorm_natCast]
  gcongr
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ F) => ‖(m : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ z, f z ∂P)‖ₑ) f hf le_rfl

/-- **Sampled blocks.** The first `q * (m * N)` points of the sample are divided into `q * N` blocks of `m` points with
gaps of `q`. -/
theorem empiricalSup_le_sum_sampled (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x) {q m N n : ℕ}
    (hn : q * (m * N) ≤ n) (x : ℕ → 𝒳) :
    empiricalSup P F n (fun i => x i) ≤ ‖(n : ℝ)⁻¹‖ₑ *
      (∑ j ∈ range N, ∑ s ∈ range q, m * empiricalSup P F m (fun l => x (q * (m * j + l) + s)) +
        ∑ i ∈ Ico (q * (m * N)) n, H (x i)) := by
  refine iSup₂_le fun f hf => ?_
  rw [eNorm_mul]
  gcongr
  set g : ℕ → ℝ := fun i => f (x i) - ∫ y, f y ∂P with hg
  have h1 : ∑ i : Fin n, (f (x i) - ∫ y, f y ∂P) =
      ∑ j ∈ range N, ∑ s ∈ range q, ∑ l : Fin m, g (q * (m * j + l) + s) + ∑ i ∈ Ico (q * (m * N)) n, g i := by
    rw [← Finset.sum_range g, ← sum_range_add_sum_Ico g hn, sum_range_mul_eq_sum_sum, sum_range_mul_eq_sum_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => Finset.sum_range fun l => g (q * (m * j + l) + s)
  rw [h1]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ((eNorm_sum_le _ _).trans (sum_le_sum fun i _ => hH f hf _)))
  refine (eNorm_sum_le _ _).trans (sum_le_sum fun j _ => (eNorm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
  exact eNorm_sum_le_mul_empiricalSup hf m fun l => x (q * (m * j + l) + s)

/-- **Sliding blocks.** The uniform deviation is at most the average of the uniform deviations over the blocks of `m`
consecutive points, up to boundary terms. -/
theorem empiricalSup_le_sum_sliding (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x) {m : ℕ} (hm : 0 < m) (n : ℕ)
    (x : ℕ → 𝒳) :
    empiricalSup P F n (fun i => x i) ≤ ‖(n : ℝ)⁻¹‖ₑ *
      (∑ j ∈ range n, empiricalSup P F m (fun l => x (j + l)) +
        (∑ j ∈ range m, H (x (n + j)) + ∑ j ∈ range m, H (x j))) := by
  refine iSup₂_le fun f hf => ?_
  rw [eNorm_mul]
  gcongr
  set g : ℕ → ℝ := fun i => f (x i) - ∫ y, f y ∂P with hg
  have hgH : ∀ i, ‖g i‖ₑ ≤ H (x i) := fun i => hH f hf _
  have h0 : ∀ l, ∑ j ∈ range n, g (j + l) = ∑ j ∈ range n, g j + ∑ j ∈ range l, g (n + j) - ∑ j ∈ range l, g j :=
    fun l => by
      have h1 := sum_range_add g n l
      have h2 := sum_range_add g l n
      rw [add_comm l n, h1] at h2
      simp only [add_comm _ l]
      linarith
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : ∑ i : Fin n, (f (x i) - ∫ y, f y ∂P) =
      ∑ j ∈ range n, (m : ℝ)⁻¹ * ∑ l : Fin m, g (j + l) -
        (m : ℝ)⁻¹ * ∑ l ∈ range m, (∑ j ∈ range l, g (n + j) - ∑ j ∈ range l, g j) := by
    rw [← mul_sum, ← mul_sub]
    have h2 : ∑ j ∈ range n, ∑ l : Fin m, g (j + l) = ∑ l ∈ range m, ∑ j ∈ range n, g (j + l) := by
      rw [sum_comm]; exact (Finset.sum_range fun l => ∑ j ∈ range n, g (j + l)).symm
    rw [h2, ← sum_sub_distrib]
    have h3 : ∀ l ∈ range m, ∑ j ∈ range n, g (j + l) - (∑ j ∈ range l, g (n + j) - ∑ j ∈ range l, g j) =
        ∑ j ∈ range n, g j := fun l _ => by rw [h0]; ring
    rw [sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hm0, Finset.sum_range g]
  rw [h1]
  refine (eNorm_sub_le).trans (add_le_add ((eNorm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) ?_)
  · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F) => ‖(m : ℝ)⁻¹ * ∑ i : Fin m, (f (x (j + i)) - ∫ z, f z ∂P)‖ₑ)
      f hf le_rfl
  · set B := ∑ j ∈ range m, H (x (n + j)) + ∑ j ∈ range m, H (x j)
    have h4 : ‖∑ l ∈ range m, (∑ j ∈ range l, g (n + j) - ∑ j ∈ range l, g j)‖ₑ ≤ m * B := by
      refine (eNorm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B fun l hl => ?_).trans_eq (by simp))
      have hlm : range l ⊆ range m := range_subset_range.2 (mem_range.1 hl).le
      exact (eNorm_sub_le).trans (add_le_add
        ((eNorm_sum_le _ _).trans ((sum_le_sum fun j _ => hgH _).trans (sum_le_sum_of_subset hlm)))
        ((eNorm_sum_le _ _).trans ((sum_le_sum fun j _ => hgH _).trans (sum_le_sum_of_subset hlm))))
    rw [eNorm_mul]
    refine (mul_le_mul_right h4 _).trans_eq ?_
    rw [← mul_assoc, Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (by simpa using hm.ne') (ENNReal.natCast_ne_top m), one_mul]

end DependentEmpiricalProcess
