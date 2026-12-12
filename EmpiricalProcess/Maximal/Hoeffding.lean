/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Exponential
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality for Rademacher sums

van der Vaart and Wellner (2023), §2.2.3, Lemma 2.2.8, p. 151. For independent Rademacher
variables `ε₁, …, εₙ` and constants `a₁, …, aₙ`,
`P(|∑ εᵢ aᵢ| > x) ≤ 2 exp (-x² / (2 ‖a‖²))` for `x ≥ 0`, and consequently
`‖∑ εᵢ aᵢ‖_{ψ₂} ≤ √6 ‖a‖`.

A Rademacher variable is encoded by three hypotheses on `ε i`: it is a.e. measurable, takes the
values `1` and `-1` almost surely, and has mean zero. Together they say
`P(ε i = 1) = P(ε i = -1) = 1 / 2`.

## Main declarations

* `measureReal_le_sum_rademacher_le`: the one-sided bound.
* `measure_lt_abs_sum_rademacher_le`: Lemma 2.2.8, tail bound.
* `orliczNorm_psiExp_two_sum_rademacher_le`: Lemma 2.2.8, `ψ₂`-norm bound.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A Rademacher variable times a constant `a` is sub-Gaussian with parameter `a²` (the first
step in the proof of Lemma 2.2.8, p. 151, via Hoeffding's lemma). -/
theorem hasSubgaussianMGF_rademacher_mul [IsProbabilityMeasure μ] {e : Ω → ℝ}
    (hm : AEMeasurable e μ) (hpm : ∀ᵐ ω ∂μ, e ω = 1 ∨ e ω = -1) (hmean : μ[e] = 0) (a : ℝ) :
    HasSubgaussianMGF (fun ω => e ω * a) (a ^ 2).toNNReal μ := by
  have hIcc : ∀ᵐ ω ∂μ, e ω ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [hpm] with ω h
    rcases h with h | h <;> rw [h] <;> norm_num
  have h1 := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hIcc hmean).const_mul a
  have hc : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
    have : ‖(1 : ℝ) - -1‖₊ = 2 := by
      rw [show (1 : ℝ) - -1 = 2 by norm_num]
      ext
      simp
    rw [this]
    norm_num
  rw [hc] at h1
  convert h1 using 2
  · exact mul_comm _ _
  · refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (sq_nonneg a)]
    change a ^ 2 = a ^ 2 * 1
    rw [mul_one]

/-- The one-sided form of Hoeffding's inequality (Lemma 2.2.8, p. 151):
`P(∑ εᵢ aᵢ ≥ x) ≤ exp (-x² / (2 ‖a‖²))` for `x ≥ 0`. The `ε i` are independent Rademacher
variables (a.e. measurable, `±1` almost surely, mean zero). -/
theorem measureReal_le_sum_rademacher_le {ε : ι → Ω → ℝ} (hind : iIndepFun ε μ)
    (hmeas : ∀ i, AEMeasurable (ε i) μ) (hpm : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, μ[ε i] = 0) (a : ι → ℝ) (s : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ ∑ i ∈ s, ε i ω * a i} ≤
      Real.exp (-x ^ 2 / (2 * ∑ i ∈ s, a i ^ 2)) := by
  have := hind.isProbabilityMeasure
  have hind' : iIndepFun (fun i ω => ε i ω * a i) μ :=
    hind.comp (fun i y => y * a i) (fun i => measurable_id.mul_const _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind'
    (c := fun i => (a i ^ 2).toNNReal) (s := s)
    (fun i _ => hasSubgaussianMGF_rademacher_mul (hmeas i) (hpm i) (hmean i) (a i)) hx
  refine h.trans_eq ?_
  congr 3
  rw [NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ => Real.coe_toNNReal _ (sq_nonneg _)

/-- **Hoeffding's inequality**, Lemma 2.2.8 (p. 151), tail bound: for independent Rademacher
variables `ε i` (a.e. measurable, `±1` almost surely, mean zero) and constants `a i`,
`P(|∑ εᵢ aᵢ| > x) ≤ 2 exp (-x² / (2 ‖a‖²))`.

The book leaves `x` unquantified; the bound fails for `x < 0` whenever `2 exp (-x² / (2 ‖a‖²)) < 1`,
so `0 ≤ x` is assumed. For `a = 0` on `s` the right side is `2` (Lean's `y / 0 = 0`). The
probability measure assumption is implied by `iIndepFun`. -/
theorem measure_lt_abs_sum_rademacher_le {ε : ι → Ω → ℝ} (hind : iIndepFun ε μ)
    (hmeas : ∀ i, AEMeasurable (ε i) μ) (hpm : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, μ[ε i] = 0) (a : ι → ℝ) (s : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    μ {ω | x < |∑ i ∈ s, ε i ω * a i|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ∑ i ∈ s, a i ^ 2))) := by
  have := hind.isProbabilityMeasure
  set E := Real.exp (-x ^ 2 / (2 * ∑ i ∈ s, a i ^ 2))
  have hup := measureReal_le_sum_rademacher_le hind hmeas hpm hmean a s hx
  have hlow := measureReal_le_sum_rademacher_le hind hmeas hpm hmean (fun i => -a i) s hx
  simp only [neg_sq] at hlow
  have hsub : {ω | x < |∑ i ∈ s, ε i ω * a i|} ⊆
      {ω | x ≤ ∑ i ∈ s, ε i ω * a i} ∪ {ω | x ≤ ∑ i ∈ s, ε i ω * -a i} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    simp only [mul_neg, Finset.sum_neg_distrib]
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | x < |∑ i ∈ s, ε i ω * a i|}
      ≤ μ {ω | x ≤ ∑ i ∈ s, ε i ω * a i} + μ {ω | x ≤ ∑ i ∈ s, ε i ω * -a i} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (μ.real {ω | x ≤ ∑ i ∈ s, ε i ω * a i}) +
          ENNReal.ofReal (μ.real {ω | x ≤ ∑ i ∈ s, ε i ω * -a i}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal E + ENNReal.ofReal E := by
        gcongr
    _ = ENNReal.ofReal (2 * E) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        congr 1
        ring

/-- **Hoeffding's inequality**, Lemma 2.2.8 (p. 151), Orlicz-norm bound: for independent
Rademacher variables `ε i` (a.e. measurable, `±1` almost surely, mean zero) and constants `a i`,
`‖∑ εᵢ aᵢ‖_{ψ₂} ≤ √6 ‖a‖`. It follows from the tail bound and Lemma 2.2.1 with `K = 2`,
`C = 1 / (2 ‖a‖²)`; the case `a = 0` on `s` is separate (the sum vanishes). The probability
measure assumption is implied by `iIndepFun`. -/
theorem orliczNorm_psiExp_two_sum_rademacher_le {ε : ι → Ω → ℝ} (hind : iIndepFun ε μ)
    (hmeas : ∀ i, AEMeasurable (ε i) μ) (hpm : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, μ[ε i] = 0) (a : ι → ℝ) (s : Finset ι) :
    orliczNorm (psiExp 2) (fun ω => ∑ i ∈ s, ε i ω * a i) μ ≤
      ENNReal.ofReal (Real.sqrt 6 * Real.sqrt (∑ i ∈ s, a i ^ 2)) := by
  have := hind.isProbabilityMeasure
  set σ2 := ∑ i ∈ s, a i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  rcases hσ0.eq_or_lt with h0 | hpos
  · -- `a = 0` on `s`: the sum vanishes identically
    have ha : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h0.symm i hi
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hS : (fun ω => ∑ i ∈ s, ε i ω * a i) = fun _ => (0 : ℝ) := by
      funext ω
      exact Finset.sum_eq_zero fun i hi => by rw [ha i hi, mul_zero]
    rw [hS]
    unfold orliczNorm
    simp only [enorm_zero]
    rw [(isYoung_psiExp one_le_two).orliczNormENN_zero]
    exact zero_le
  -- the general case, from Lemma 2.2.1
  have hC : 0 < 1 / (2 * σ2) := by positivity
  have hX : AEMeasurable (fun ω => ∑ i ∈ s, ε i ω * a i) μ :=
    Finset.aemeasurable_fun_sum s fun i _ => (hmeas i).mul_const _
  have h := orliczNorm_psiExp_le_of_tail (μ := μ) (p := 2) (K := 2) one_le_two zero_le_two hC hX
    (fun x hx => by
      refine (measure_lt_abs_sum_rademacher_le hind hmeas hpm hmean a s hx.le).trans_eq ?_
      congr 3
      rw [Real.rpow_two, ← hσ2]
      field_simp)
  refine h.trans_eq ?_
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hσ0]
  congr 1
  field_simp
  norm_num

end EmpiricalProcess
