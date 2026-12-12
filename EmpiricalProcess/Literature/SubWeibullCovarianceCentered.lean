/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullCovariance
import EmpiricalProcess.Literature.SubWeibullSumsConjugate
import EmpiricalProcess.Donsker.Rademacher

/-!
# Theorem 4.2 for `1 < α ≤ 2`

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Theorem 4.2 (p. 1405) bounds `Δ*ₙ = max_{j,k} |Σ̂*ₙ(j, k) - Σ*ₙ(j, k)|` for the covariance
matrices (4.4). Its proof (Appendix E.1, p. 1445) bounds `Δ*ₙ` by the Gram-matrix deviation of
`Xᵢ - μ̄` plus `‖X̄ - μ̄‖²_∞` and bounds the latter by Theorem 3.4; for `1 < α ≤ 2` the square of
that bound carries `(t + log p)² / n²`, which the final display cannot absorb (see the module
notes of `EmpiricalProcess.Literature.SubWeibullCovariance`). This file closes the gap: for
`1 < α ≤ 2`, Theorem 3.1 (`meas_abs_sum_ge_le_of_one_lt`) bounds `‖X̄ - μ̄‖_∞` by
`K (D₁ √s' + D₂ s' ^ (1 / α)) / √n`, `s' = t + log p`, whose square is of order
`K² (s' + s' ^ (2 / α)) / n`.

## Main results

* `meas_pos_abs_eq_zero_of_orliczNorm_eq_zero`: `‖Z‖_{ψ_α} = 0` implies `Z = 0` a.s.
* `meas_lt_abs_avg_le_of_one_lt`, `meas_exists_lt_abs_avg_le_of_one_lt`: tail bounds for
  averages and their maxima from Theorem 3.1, `1 < α ≤ 2`.
* `meas_exists_abs_sampleCov_sub_ge_le_of_one_lt`: **Theorem 4.2** for `1 < α ≤ 2` with the
  Theorem 3.1 term explicit.
* `meas_exists_abs_sampleCov_sub_ge_le_of_one_lt'`: **Theorem 4.2** for `1 < α ≤ 2` in the form
  of the paper's final display (with this library's constants; `t + log p ≥ 1`).

## Implementation notes

* For `α ≤ 1` the paper's absorption of the Theorem 3.4 term is valid; the corresponding
  statement is `meas_exists_abs_sampleCov_sub_ge_le`, which keeps that term explicit.
* The probability is `1 - (e + 2) e^{-t}`, better than the paper's `1 - 6 e^{-t}`; the variance
  bound `B_{n,p}` of the paper's (E.2) is not needed.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section ZeroNorm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A variable with `‖Z‖_{ψ_α} = 0` vanishes almost surely: `P(|Z| > 0) = 0`. -/
theorem meas_pos_abs_eq_zero_of_orliczNorm_eq_zero {α : ℝ} (hα : 0 < α) {Z : Ω → ℝ}
    (hZ : AEMeasurable Z μ) (h0 : orliczNorm (psiExp α) Z μ = 0) :
    μ {ω | 0 < |Z ω|} = 0 := by
  have hx : ∀ x : ℝ, 0 < x → μ {ω | x ≤ |Z ω|} = 0 := by
    intro x hx
    have hbd : ∀ m : ℕ, μ {ω | x ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((m : ℝ) + 1))) := by
      intro m
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      set C := x / ((m : ℝ) + 1) ^ α⁻¹ with hC
      have hC0 : 0 < C := by positivity
      have h := meas_le_abs_le_of_lt hα hZ (C := C) (by rw [h0]; exact ENNReal.ofReal_pos.2 hC0)
        hx.le
      have e : (x / C) ^ α = (m : ℝ) + 1 := by
        rw [hC, div_div_cancel₀ hx.ne', Real.rpow_inv_rpow hm.le hα.ne']
      rwa [e] at h
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (2 * Real.exp (-((m : ℝ) + 1)))) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
      rw [mul_zero] at h2
      have h3 := ENNReal.tendsto_ofReal h2
      rwa [ENNReal.ofReal_zero] at h3
    exact le_antisymm (ge_of_tendsto' ht hbd) zero_le
  have hsub : {ω | 0 < |Z ω|} ⊆ ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) ≤ |Z ω|} := by
    intro ω hω
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < |Z ω| from hω)
    exact Set.mem_iUnion.2 ⟨m, hm.le⟩
  exact measure_mono_null hsub (measure_iUnion_null fun m => hx _ (by positivity))

end ZeroNorm

section Tail

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The coefficient `2 e C(α)` of `√t` in Theorem 3.1 (`C(α) = subWeibullConjMomentConst α`). -/
noncomputable def conjTailConstS (α : ℝ) : ℝ := 2 * Real.exp 1 * subWeibullConjMomentConst α

/-- The coefficient `e 4 ^ (1 / α) C(α)` of `t ^ (1 / α)` in Theorem 3.1. -/
noncomputable def conjTailConstB (α : ℝ) : ℝ :=
  Real.exp 1 * 4 ^ (1 / α) * subWeibullConjMomentConst α

/-- **Averages for `1 < α ≤ 2`**, from Theorem 3.1 (p. 1397, (3.1)): for independent mean-zero
`Z₁, …, Zₙ` with `‖Zᵢ‖_{ψ_α} ≤ K` (`n ≥ 1`), for all `t ≥ 0`,
`P(|n⁻¹ ∑ᵢ Zᵢ| > K (D₁ √t + D₂ t ^ (1 / α)) / √n) ≤ 2 e^{-t}`, with `D₁ = conjTailConstS α` and
`D₂ = conjTailConstB α`. Here `‖b‖₂ ≤ K / √n` and `‖b‖_{α/(α-1)} ≤ K n ^ (-1 / α) ≤ K / √n` for
`b = (‖Zᵢ‖_{ψ_α} / n)ᵢ`. -/
theorem meas_lt_abs_avg_le_of_one_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKZ : ∀ i, orliczNorm (psiExp α) (Z i) μ ≤ ENNReal.ofReal K) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | K * (conjTailConstS α * √t + conjTailConstB α * t ^ (1 / α)) / √n <
        |(∑ i, Z i ω) / n|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hα0 : 0 < α := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC := subWeibullConjMomentConst_pos hα0
  have hfin : ∀ i, orliczNorm (psiExp α) (Z i) μ < ⊤ := fun i =>
    (hKZ i).trans_lt ENNReal.ofReal_lt_top
  set b : Fin n → ℝ := fun i => 1 / n * (orliczNorm (psiExp α) (Z i) μ).toReal with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by positivity
  have hbK : ∀ i, b i ≤ K / n := by
    intro i
    have : (orliczNorm (psiExp α) (Z i) μ).toReal ≤ K :=
      ENNReal.toReal_le_of_le_ofReal hK.le (hKZ i)
    rw [hb]
    calc 1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal ≤ 1 / n * K := by gcongr
      _ = K / n := by ring
  have havg : ∀ ω, ∑ i, 1 / (n : ℝ) * Z i ω = (∑ i, Z i ω) / n := fun ω => by
    rw [← Finset.mul_sum]
    ring
  have hB0 : 0 ≤ K * (conjTailConstS α * √t + conjTailConstB α * t ^ (1 / α)) / √n := by
    unfold conjTailConstS conjTailConstB
    positivity
  by_cases hpos : 0 < √(∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2)
  · have h := meas_abs_sum_ge_le_of_one_lt hα1 hZm hind hmean hfin (fun _ => 1 / (n : ℝ)) hpos
      ht
    refine (measure_mono fun ω hω => ?_).trans h
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [havg]
    refine le_trans ?_ hω.le
    -- the two norms of `b`
    have h2 : √(∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2) ≤ K / √n := by
      have hs : ∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2 ≤
          n * (K / n) ^ 2 := by
        calc ∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2
            ≤ ∑ _i : Fin n, (K / n) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb0 i) (hbK i) 2
          _ = n * (K / n) ^ 2 := by simp
      have e : √(n * (K / n) ^ 2 : ℝ) = K / √n := by
        rw [Real.sqrt_mul hn0.le, Real.sqrt_sq (by positivity)]
        field_simp
        rw [Real.sq_sqrt hn0.le]
      calc _ ≤ √(n * (K / n) ^ 2 : ℝ) := Real.sqrt_le_sqrt hs
        _ = K / √n := e
    have hβ0 : 0 < α / (α - 1) := div_pos hα0 (by linarith)
    have hβ : ((∑ i, |1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal| ^ (α / (α - 1))) ^
        ((α - 1) / α)) ≤ K / √n := by
      have hs : ∑ i, |1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal| ^ (α / (α - 1)) ≤
          n * (K / n) ^ (α / (α - 1)) := by
        calc ∑ i, |1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal| ^ (α / (α - 1))
            ≤ ∑ _i : Fin n, (K / n) ^ (α / (α - 1)) := Finset.sum_le_sum fun i _ => by
              rw [abs_of_nonneg (hb0 i)]
              exact Real.rpow_le_rpow (hb0 i) (hbK i) hβ0.le
          _ = n * (K / n) ^ (α / (α - 1)) := by simp
      have hexp : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
      calc _ ≤ (n * (K / n) ^ (α / (α - 1)) : ℝ) ^ ((α - 1) / α) :=
            Real.rpow_le_rpow (by positivity) hs hexp
        _ = (n : ℝ) ^ ((α - 1) / α) * (K / n) := by
            rw [Real.mul_rpow hn0.le (by positivity), ← Real.rpow_mul (by positivity),
              show α / (α - 1) * ((α - 1) / α) = 1 by field_simp, Real.rpow_one]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (K / n) := by
            have hexp2 : (α - 1) / α ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hα0 two_pos]
              linarith
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp2) (by positivity)
        _ = K / √n := by
            rw [← Real.sqrt_eq_rpow]
            field_simp
            rw [Real.sq_sqrt hn0.le]
    have hS := subWeibullConjMomentConst_pos hα0
    unfold conjTailConstS conjTailConstB
    have e : K * (2 * Real.exp 1 * subWeibullConjMomentConst α * √t +
        Real.exp 1 * 4 ^ (1 / α) * subWeibullConjMomentConst α * t ^ (1 / α)) / √n =
        2 * Real.exp 1 * subWeibullConjMomentConst α * (K / √n) * √t +
          Real.exp 1 * 4 ^ (1 / α) * subWeibullConjMomentConst α * (K / √n) * t ^ (1 / α) := by
      ring
    rw [e]
    gcongr
  · -- all norms vanish, so every `Zᵢ` vanishes almost surely
    have hsum0 : ∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2 = 0 := by
      have := Real.sqrt_nonneg
        (∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2)
      have h0 : √(∑ i, (1 / (n : ℝ) * (orliczNorm (psiExp α) (Z i) μ).toReal) ^ 2) = 0 := by
        linarith [not_lt.1 hpos]
      rwa [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h0
    have hnorm0 : ∀ i, orliczNorm (psiExp α) (Z i) μ = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hsum0 i
        (Finset.mem_univ i)
      have h2 : (orliczNorm (psiExp α) (Z i) μ).toReal = 0 := by
        have : 1 / (n : ℝ) ≠ 0 := by positivity
        simpa [this, hn.ne'] using h1
      rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h | h
      · exact h
      · exact absurd h (hfin i).ne
    have hnull : μ (⋃ i, {ω | 0 < |Z i ω|}) = 0 := measure_iUnion_null fun i =>
      meas_pos_abs_eq_zero_of_orliczNorm_eq_zero hα0 (hZm i).aemeasurable (hnorm0 i)
    refine (measure_mono_null (fun ω hω => ?_) hnull).trans_le zero_le
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    have : ∀ i, Z i ω = 0 := fun i => abs_nonpos_iff.1 (hcon i)
    have hzero : (∑ i, Z i ω) / n = 0 := by simp [this]
    rw [hzero, abs_zero] at hω
    linarith

/-- **Maxima of averages for `1 < α ≤ 2`**: for independent mean-zero random vectors
`Z₁, …, Zₙ` in `ℝ^p` with `‖Zᵢ(j)‖_{ψ_α} ≤ K`, with `s = t + log p` (`t ≥ 0`, `n, p ≥ 1`),
`P(max_j |n⁻¹ ∑ᵢ Zᵢ(j)| > K (D₁ √s + D₂ s ^ (1 / α)) / √n) ≤ 2 e^{-t}`. -/
theorem meas_exists_lt_abs_avg_le_of_one_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) {Z : Fin n → Ω → Fin p → ℝ} (hZm : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hmean : ∀ i j, ∫ ω, Z i ω j ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKZ : ∀ i j, orliczNorm (psiExp α) (fun ω => Z i ω j) μ ≤ ENNReal.ofReal K) {t : ℝ}
    (ht : 0 ≤ t) :
    μ {ω | ∃ j, K * (conjTailConstS α * √(t + Real.log p) +
        conjTailConstB α * (t + Real.log p) ^ (1 / α)) / √n < |(∑ i, Z i ω j) / n|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : 0 ≤ t + Real.log p := by
    have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    linarith
  have hj : ∀ j, μ {ω | K * (conjTailConstS α * √(t + Real.log p) +
      conjTailConstB α * (t + Real.log p) ^ (1 / α)) / √n < |(∑ i, Z i ω j) / n|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t + Real.log p))) := by
    intro j
    exact meas_lt_abs_avg_le_of_one_lt hα1 hα2 hn (Z := fun i ω => Z i ω j)
      (fun i => (measurable_pi_apply j).comp (hZm i))
      (hind.comp (fun _ (x : Fin p → ℝ) => x j) fun _ => measurable_pi_apply j)
      (fun i => hmean i j) hK (fun i => hKZ i j) hs
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le μ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log p), Real.exp_log hp0]
  field_simp

end Tail

section Theorem42

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.2** (p. 1405) for `1 < α ≤ 2`, through Theorem 3.1. Under the hypotheses of
`meas_exists_abs_sampleCov_sub_ge_le` (without the variance bound `Γ`), with `1 < α ≤ 2`,
`t ≥ 0`, `s = t + log (p²)` and `s' = t + log p`, with probability at least
`1 - (e + 2) e^{-t}`,
`max_{j,k} |Σ̂*(j, k) - Σ*(j, k)| < U₁ + 2 K₂² (D₁² s' + D₂² s' ^ (2 / α)) / n`,
where `U₁` is the bound of Theorem 4.1 for the vectors `Xᵢ - μ̄` (as in
`meas_exists_abs_sampleCov_sub_ge_le`) and `D₁ = conjTailConstS α`, `D₂ = conjTailConstB α`.
The proof is the paper's (Appendix E.1, p. 1445), with Theorem 3.1 in place of Theorem 3.4 for
`‖X̄ - μ̄‖²_∞`: Theorem 3.4 gives the exponent `2 / α* = 2` on `s'` and the divisor `n²`, which
the paper's final display cannot absorb for `α > 1`. -/
theorem meas_exists_abs_sampleCov_sub_ge_le_of_one_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂)
    (hK₁X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - averageMeanVector μ X j) μ ≤
      ENNReal.ofReal K₁)
    (hK₂X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - ∫ ω', X i ω' j ∂μ) μ ≤
      ENNReal.ofReal K₂)
    {A2 : ℝ} (hA : ∀ j k, (∑ i, ∫ ω, ((X i ω j - averageMeanVector μ X j) *
      (X i ω k - averageMeanVector μ X k) - ∫ ω', (X i ω' j - averageMeanVector μ X j) *
        (X i ω' k - averageMeanVector μ X k) ∂μ) ^ 2 ∂μ) / n ≤ A2) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j k,
        Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
          Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K₁ ^ 2 *
            Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n +
        2 * K₂ ^ 2 * (conjTailConstS α ^ 2 * (t + Real.log p) +
          conjTailConstB α ^ 2 * (t + Real.log p) ^ (2 / α)) / n ≤
        |sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k|} ≤
      ENNReal.ofReal ((Real.exp 1 + 2) * Real.exp (-t)) := by
  have hα : 0 < α := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set m := averageMeanVector μ X with hm
  set Y : Fin n → Ω → Fin p → ℝ := fun i ω j => X i ω j - m j with hY
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp (hXm i)).sub_const _
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ (x : Fin p → ℝ) (j : Fin p) => x j - m j)
      fun _ => measurable_pi_iff.2 fun j => (measurable_pi_apply j).sub_const _
  have h41 := meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst hα hα2 hn hp hYm hindY hK₁
    hK₁X hA t
  set Z : Fin n → Ω → Fin p → ℝ := fun i ω j => X i ω j - ∫ ω', X i ω' j ∂μ with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp (hXm i)).sub_const _
  have hindZ : iIndepFun Z μ :=
    hind.comp (fun i (x : Fin p → ℝ) (j : Fin p) => x j - ∫ ω', X i ω' j ∂μ)
      fun _ => measurable_pi_iff.2 fun j => (measurable_pi_apply j).sub_const _
  have hXint : ∀ i j, Integrable (fun ω => X i ω j) μ := by
    intro i j
    have hZi : Integrable (fun ω => X i ω j - ∫ ω', X i ω' j ∂μ) μ :=
      integrable_of_orliczNorm_psiExp_lt hα
        (((measurable_pi_apply j).comp (hXm i)).sub_const _).aemeasurable
        ((hK₂X i j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
          (lt_add_one K₂)))
    exact (hZi.add (integrable_const (∫ ω', X i ω' j ∂μ))).congr
      (ae_of_all _ fun ω => by simp)
  have hZmean : ∀ i j, ∫ ω, Z i ω j ∂μ = 0 := by
    intro i j
    simp only [hZ]
    rw [integral_sub (hXint i j) (integrable_const _), integral_const]
    simp
  have h31 := meas_exists_lt_abs_avg_le_of_one_lt hα1 hα2 hn hp hZm hindZ hZmean hK₂ hK₂X ht
  set U₁ := Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
    Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K₁ ^ 2 *
      Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n with hU₁
  set s' := t + Real.log p with hs'
  have hs'0 : 0 ≤ s' := by
    have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    linarith
  set B := K₂ * (conjTailConstS α * √s' + conjTailConstB α * s' ^ (1 / α)) / √n with hB
  set W := 2 * K₂ ^ 2 * (conjTailConstS α ^ 2 * s' + conjTailConstB α ^ 2 * s' ^ (2 / α)) / n
    with hW
  have hBW : B * B ≤ W := by
    have hsq : √s' ^ 2 = s' := Real.sq_sqrt hs'0
    have hrp : (s' ^ (1 / α)) ^ 2 = s' ^ (2 / α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs'0]
      norm_num
      ring_nf
    have hn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    set a := conjTailConstS α * √s'
    set c := conjTailConstB α * s' ^ (1 / α)
    have e1 : B * B = K₂ ^ 2 * (a + c) ^ 2 / n := by
      have : B * B = (K₂ * (a + c)) ^ 2 / √(n : ℝ) ^ 2 := by
        rw [hB]
        ring
      rw [this, hn2]
      ring
    have e2 : W = K₂ ^ 2 * (2 * (a ^ 2 + c ^ 2)) / n := by
      rw [hW]
      simp only [a, c, mul_pow, hsq, hrp]
      ring
    rw [e1, e2]
    gcongr
    nlinarith [sq_nonneg (a - c)]
  have hsub : {ω | ∃ j k, U₁ + W ≤
      |sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k|} ⊆
      {ω | ∃ j k, U₁ ≤ |(∑ i, (Y i ω j * Y i ω k - ∫ ω', Y i ω' j * Y i ω' k ∂μ)) / n|} ∪
        {ω | ∃ j, B < |(∑ i, Z i ω j) / n|} := by
    intro ω hω
    obtain ⟨j, k, hjk⟩ := hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_le, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hid := sampleCov_sub_averageCov_eq (μ := μ) hn X ω j k
    have hD : |(∑ i, Z i ω j) / n| * |(∑ i, Z i ω k) / n| ≤ B * B :=
      mul_le_mul (h2 j) (h2 k) (abs_nonneg _) ((abs_nonneg _).trans (h2 j))
    have hG := h1 j k
    rw [hid] at hjk
    have : U₁ + W < U₁ + W := by
      calc U₁ + W ≤ _ := hjk
        _ ≤ _ := abs_sub _ _
        _ = |(∑ i, (Y i ω j * Y i ω k - ∫ ω', Y i ω' j * Y i ω' k ∂μ)) / n| +
            |(∑ i, Z i ω j) / n| * |(∑ i, Z i ω k) / n| := by rw [abs_mul]
        _ < U₁ + B * B := add_lt_add_of_lt_of_le hG hD
        _ ≤ U₁ + W := by linarith
    exact lt_irrefl _ this
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h41 h31).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Theorem 4.2** (p. 1405) for `1 < α ≤ 2` in the form of the paper's final display, with
this library's constants: under `‖Xᵢ(j) - μ̄(j)‖_{ψ_α} ≤ K` and `‖Xᵢ(j) - E Xᵢ(j)‖_{ψ_α} ≤ K`,
for `t ≥ 0`, with probability at least `1 - (e + 2) e^{-t}` (the bound is trivial unless
`t > log (e + 2)`),
`max_{j,k} |Σ̂*(j, k) - Σ*(j, k)| < e c₁ √(A² s / n) + C K² (log (n + 1)) ^ (2/α) s ^ (2/α) / n`,
`s = t + log (p²) = t + 2 log p`, `C = e C(α/2) c_{α/2} + 2 (D₁² + D₂²) / (log 2)²`. The paper has
`7` for `e c₁`, `6` for `e + 2` and `log (2n)` for `log (n + 1)`.

Deviation from the paper: the paper assumes the uncentered bound `‖Xᵢ(j)‖_{ψ_α} ≤ K`; the
centered hypotheses here follow from it with `c_α K` in place of `K` (quasi-triangle inequality
and `|E X| ≤ c ‖X‖_{ψ_α}`), a step not formalized here. -/
theorem meas_exists_abs_sampleCov_sub_ge_le_of_one_lt' {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hK₁X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - averageMeanVector μ X j) μ ≤
      ENNReal.ofReal K)
    (hK₂X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - ∫ ω', X i ω' j ∂μ) μ ≤
      ENNReal.ofReal K)
    {A2 : ℝ} (hA : ∀ j k, (∑ i, ∫ ω, ((X i ω j - averageMeanVector μ X j) *
      (X i ω k - averageMeanVector μ X k) - ∫ ω', (X i ω' j - averageMeanVector μ X j) *
        (X i ω' k - averageMeanVector μ X k) ∂μ) ^ 2 ∂μ) / n ≤ A2) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j k,
        Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
          (Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) +
            2 * (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2) * K ^ 2 *
            Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n ≤
        |sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k|} ≤
      ENNReal.ofReal ((Real.exp 1 + 2) * Real.exp (-t)) := by
  have hα : 0 < α := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hts : 1 ≤ t + Real.log p
  swap
  · -- the probability bound exceeds `1`
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have hlp := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    have h1 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-1), Real.exp_pos 1]
  have h := meas_exists_abs_sampleCov_sub_ge_le_of_one_lt hα1 hα2 hn hp hXm hind hK hK hK₁X
    hK₂X hA ht
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨j, k, hjk⟩ := hω
  refine ⟨j, k, le_trans ?_ hjk⟩
  set s' := t + Real.log p with hs'
  set s := t + Real.log (p * p) with hs
  have hss : s' ≤ s := by
    have h1 : Real.log ((p : ℝ) * p) = Real.log p + Real.log p := by
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      exact Real.log_mul hp0 hp0
    have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    rw [hs, hs', h1]
    linarith
  have h2α : 1 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith
  have hs'1 : s' ≤ s' ^ (2 / α) := by
    calc s' = s' ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ s' ^ (2 / α) := Real.rpow_le_rpow_of_exponent_le hts h2α
  have hmono : s' ^ (2 / α) ≤ s ^ (2 / α) :=
    Real.rpow_le_rpow (by linarith) hss (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Real.log 2 ^ 2 ≤ Real.log (n + 1) ^ (2 / α) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log two_pos (by linarith)
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    calc Real.log 2 ^ 2 = Real.log 2 ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ Real.log 2 ^ (2 / α) := Real.rpow_le_rpow_of_exponent_ge hlog2 h3
          (by rw [div_le_iff₀ hα]; linarith)
      _ ≤ Real.log (n + 1) ^ (2 / α) := Real.rpow_le_rpow hlog2.le h1 (by positivity)
  have hS := conjTailConstS α
  have hD : 0 ≤ conjTailConstS α ^ 2 + conjTailConstB α ^ 2 := by positivity
  have hsα : 0 ≤ s ^ (2 / α) := Real.rpow_nonneg (by linarith) _
  -- the Theorem 3.1 term is absorbed
  have hW : 2 * K ^ 2 * (conjTailConstS α ^ 2 * s' + conjTailConstB α ^ 2 * s' ^ (2 / α)) / n ≤
      2 * (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2 * K ^ 2 *
        Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) / n := by
    rw [div_le_div_iff_of_pos_right hn0]
    have h1 : conjTailConstS α ^ 2 * s' + conjTailConstB α ^ 2 * s' ^ (2 / α) ≤
        (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) * s ^ (2 / α) := by
      have := sq_nonneg (conjTailConstS α)
      have := sq_nonneg (conjTailConstB α)
      nlinarith
    have h2 : (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) * s ^ (2 / α) ≤
        (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2 *
          Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) := by
      have e : (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2 *
          Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) =
          (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) * s ^ (2 / α) *
            (Real.log (n + 1) ^ (2 / α) / Real.log 2 ^ 2) := by ring
      rw [e]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hlogn
    have hK2 : 0 ≤ 2 * K ^ 2 := by positivity
    calc 2 * K ^ 2 * (conjTailConstS α ^ 2 * s' + conjTailConstB α ^ 2 * s' ^ (2 / α))
        ≤ 2 * K ^ 2 * ((conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2 *
          Real.log (n + 1) ^ (2 / α) * s ^ (2 / α)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hK2
      _ = _ := by ring
  have e : Real.exp 1 * subWeibullVarSigmaConst * √(A2 * s / n) +
      (Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) +
        2 * (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2) * K ^ 2 *
        Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) / n =
      Real.exp 1 * subWeibullVarSigmaConst * √(A2 * s / n) +
        Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K ^ 2 *
          Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) / n +
        2 * (conjTailConstS α ^ 2 + conjTailConstB α ^ 2) / Real.log 2 ^ 2 * K ^ 2 *
          Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) / n := by ring
  rw [e]
  linarith

end Theorem42

/-! ### Non-vacuity -/

section Rademacher

/-- A variable bounded by `c > 0` has `‖Z‖_{ψ_α} ≤ c / (log 2) ^ (1 / α)`. -/
theorem orliczNorm_psiExp_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {Z : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hZ : ∀ ω, |Z ω| ≤ c) :
    orliczNorm (psiExp α) Z μ ≤ ENNReal.ofReal (c / Real.log 2 ^ (1 / α)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 < Real.log 2 ^ (1 / α) := Real.rpow_pos_of_pos hl2 _
  have hC : 0 < (c / Real.log 2 ^ (1 / α)).toNNReal := Real.toNNReal_pos.2 (div_pos hc hl)
  refine (orliczNorm_le_of_lintegral hC ?_).trans_eq rfl
  rw [Real.coe_toNNReal _ (div_pos hc hl).le]
  calc ∫⁻ ω, ENNReal.ofReal (psiExp α (|Z ω| / (c / Real.log 2 ^ (1 / α)))) ∂μ
      ≤ ∫⁻ _ω, ENNReal.ofReal (psiExp α (c / (c / Real.log 2 ^ (1 / α)))) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (psiExp_le_psiExp hα (by positivity)
          (div_le_div_of_nonneg_right (hZ ω) (by positivity)))
    _ = 1 := by
        rw [lintegral_const, measure_univ, mul_one, div_div_cancel₀ hc.ne', psiExp,
          ← Real.rpow_mul hl2.le, one_div_mul_cancel hα.ne', Real.rpow_one, Real.exp_log two_pos]
        norm_num

/-- `Var Z ≤ 4 c²` for `|Z| ≤ c` on a finite probability space. -/
theorem integral_sub_integral_sq_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {c : ℝ}
    (hZ : ∀ ω, |Z ω| ≤ c) : ∫ ω, (Z ω - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ ≤ 4 * c ^ 2 := by
  have hm : |∫ ω', Z ω' ∂μ| ≤ c := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := Z) (C := c)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hZ ω)
    simpa [Real.norm_eq_abs] using this
  calc ∫ ω, (Z ω - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ ≤ ∫ _ω, 4 * c ^ 2 ∂μ :=
        integral_mono Integrable.of_finite (integrable_const _) fun ω => by
          have h1 := hZ ω
          have h2 : |Z ω - ∫ ω', Z ω' ∂μ| ≤ 2 * c := (abs_sub _ _).trans (by linarith)
          have h3 := abs_nonneg (Z ω - ∫ ω', Z ω' ∂μ)
          nlinarith [sq_abs (Z ω - ∫ ω', Z ω' ∂μ)]
    _ = 4 * c ^ 2 := by simp

theorem boolSign_abs_eq_one (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

/-- On the product of `n` copies of `{±1}^m`, an integral of a function of the `i`-th block is
an integral under `rademacherMeasure m`. -/
theorem integral_pi_rademacherMeasure_comp {n m : ℕ} (i : Fin n) (f : (Fin m → Bool) → ℝ) :
    ∫ ω, f (ω i) ∂(Measure.pi fun _ : Fin n => rademacherMeasure m) =
      ∫ v, f v ∂(rademacherMeasure m) :=
  integral_comp_eval (measurable_of_countable f).aestronglyMeasurable

theorem avg_le_of_forall_le {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {c : ℝ} (ha : ∀ i, a i ≤ c) :
    (∑ i, a i) / n ≤ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  calc ∑ i, a i ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => ha i
    _ = c * n := by simp [mul_comm]

private theorem integral_boolSign_pi {n : ℕ} (i : Fin n) (j : Fin 2) :
    ∫ ω, boolSign (ω i j) ∂(Measure.pi fun _ : Fin n => rademacherMeasure 2) = 0 := by
  rw [integral_pi_rademacherMeasure_comp i (fun v => boolSign (v j)), integral_boolSign]

private theorem averageMeanVector_boolSign {n : ℕ} (j : Fin 2) :
    averageMeanVector (Measure.pi fun _ : Fin n => rademacherMeasure 2)
      (fun i ω j => boolSign (ω i j)) j = 0 := by
  simp [averageMeanVector, integral_boolSign_pi]

/-- Theorem 4.2 for `1 < α ≤ 2` (paper form) for `n` independent Rademacher vectors in `ℝ²`
(`α = 2`, `K = (log 2) ^ (-1/2)`, `A² = 4`): `Σ* = I` and the off-diagonal entry of `Σ̂*` is
random, so the event bounded is not degenerate. -/
example {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :=
  meas_exists_abs_sampleCov_sub_ge_le_of_one_lt'
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 2) (α := 2) one_lt_two le_rfl (p := 2)
    hn two_pos (X := fun i ω j => boolSign (ω i j)) (fun _ => measurable_of_countable _)
    (iIndepFun_pi (X := fun _ (v : Fin 2 → Bool) j => boolSign (v j))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (by positivity)
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => by
      rw [averageMeanVector_boolSign, sub_zero, boolSign_abs_eq_one])
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => by
      rw [integral_boolSign_pi, sub_zero, boolSign_abs_eq_one])
    (A2 := 4) (fun j k => by
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 2) (c := 1)
        (Z := fun ω => (boolSign (ω i j) - averageMeanVector
          (Measure.pi fun _ : Fin n => rademacherMeasure 2) (fun i ω j => boolSign (ω i j)) j) *
          (boolSign (ω i k) - averageMeanVector
          (Measure.pi fun _ : Fin n => rademacherMeasure 2) (fun i ω j => boolSign (ω i j)) k))
        fun ω => by
          rw [averageMeanVector_boolSign, averageMeanVector_boolSign, sub_zero, sub_zero,
            abs_mul, boolSign_abs_eq_one, boolSign_abs_eq_one, one_mul]
      simpa using h) ht

end Rademacher

end EmpiricalProcess
