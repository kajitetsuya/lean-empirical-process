/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullMoments
import EmpiricalProcess.Literature.SubWeibullApplications

/-!
# The variance moment inequality for sums of sub-Weibull variables

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

The proofs of Theorems 3.2 and 3.3 (Appendix D, pp. 1441–1443) rest on the moment inequalities
(D.3) and (D.6): for independent mean-zero `X₁, …, Xₙ` with `‖Xᵢ‖_{ψ_α} < ∞`, every `p ≥ 1` and
`α* = min {α, 1}`,
`‖∑ Xᵢ‖_p ≤ c₁ √p (∑ E Xᵢ²) ^ (1 / 2) + C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)`.
In `EmpiricalProcess.Literature.SubWeibullVariance` this is the hypothesis
`SubWeibullVarianceMomentBound α c₁ C`. This file proves it for every `α > 0`, with explicit
constants `c₁ = subWeibullVarSigmaConst` and `C = subWeibullVarConst α`, and derives
Theorems 3.2–3.4 and 4.1 without it.

## Main results

* `meas_lt_abs_sum_le_of_variance`: with `K > ‖Xᵢ‖_{ψ_α}` for all `i`, `σ² ≥ ∑ E Xᵢ²`,
  `W = e σ² / 2 + c_α K²` (`c_α = subWeibullSqConst α`) and a level `τ ≥ K` with
  `n e^{-(τ / K) ^ α / 4} ≤ 1`, for every `x ≥ max {τ, 2σ}`,
  `P(|∑ Xᵢ| > x) ≤ 4 e^{-x ^ α* / (16 K ^ α*)} + 2 e^{-x / (16 τ)} + 2 e^{-x² / (16 W)}`.
* `lpNorm_sum_le_of_variance`: the moment bound for `p ≥ 2` obtained by integrating the tail,
  `‖∑ Xᵢ‖_p ≤ (2 + 2e√8) √p σ + (65 τ + D(α) K) p ^ (1 / α*)`.
* `subWeibullVarianceMomentBound_const`:
  `SubWeibullVarianceMomentBound α subWeibullVarSigmaConst (subWeibullVarConst α)` for every
  `α`.
* `orliczNorm_psiGBO_sum_le_subWeibullVarConst`, `meas_exists_abs_avg_ge_le_subWeibullVarConst`,
  `meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst`: Theorems 3.2–3.3, 3.4 and 4.1 with
  this library's constants and no further hypotheses.

## Implementation notes

* The argument is not the paper's. The paper truncates at `ρ = 8 E max_i |Xᵢ|` and controls the
  unbounded remainder with the Hoffmann-Jørgensen inequality and Talagrand's inequality for
  `ψ_α` norms of sums (Ledoux and Talagrand 1991, Proposition 6.8 and Theorem 6.21). Here each
  `Xᵢ` is truncated at the tail level `x` itself, the truncated sum is handled by a Chernoff bound
  at `λ = min {1 / (4τ), x ^ (α - 1) / (4 K ^ α), x / (4W)}`, and the event that some `|Xᵢ|`
  exceeds `x` by the union bound. The exponential remainder `E(e^{λ|Yᵢ|} - 1 - λ|Yᵢ|)` is split
  at `|Yᵢ| = τ`: below `τ` it is at most `(e / 2) λ² E Xᵢ²`, and above `τ` it is at most
  `c_α λ² K² e^{-(τ / K) ^ α / 4}`, which the choice `τ = K (4 log (n + 1)) ^ (1 / α)` makes
  summable over `i` to `c_α λ² K²`. This is how the variance, and not `∑ ‖Xᵢ‖²_{ψ_α}`, appears in
  the Gaussian term.
* The Gaussian constant is `c₁ = 2 (2 + 2e√8)`, not the paper's `√6`; the paper's value is
  proved in `EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`. The constant `C`
  is this library's and is not optimized.
* For `1 ≤ p < 2` the bound at `p = 2` is used.
* As in `EmpiricalProcess.Literature.SubWeibullVariance`, the hypothesis includes the factor
  `max_i ‖Xᵢ‖_{ψ_α}` that is missing from the printed (D.6).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section OneVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α K : ℝ} {X : Ω → ℝ}

/-- The pointwise exponential remainder for the truncation `y = trunc_x(z)` (`z` if `|z| ≤ x`,
else `0`), split at the level `τ`: if `λ τ ≤ 1` and `λ |y| ≤ (|y| / K) ^ α / 4` whenever
`τ < |y| ≤ x`, then
`e^{λ|y|} - 1 - λ|y| ≤ (e / 2) λ² z² + (c_α / 2) λ² K² e^{-(τ / K) ^ α / 4} e^{(|z| / K) ^ α}`. -/
theorem exp_truncMul_sub_le_of_split (hα : 0 < α) (hK : 0 < K) {τ x l : ℝ} (hτ : 0 ≤ τ)
    (hl : 0 ≤ l) (hlτ : l * τ ≤ 1)
    (hyp : ∀ y : ℝ, τ < |y| → |y| ≤ x → l * |y| ≤ (|y| / K) ^ α / 4) (z : ℝ) :
    Real.exp (l * |truncMul 1 x z|) - 1 - l * |truncMul 1 x z| ≤
      Real.exp 1 / 2 * l ^ 2 * z ^ 2 + subWeibullSqConst α / 2 * l ^ 2 * K ^ 2 *
        Real.exp (-((τ / K) ^ α / 4)) * Real.exp ((|z| / K) ^ α) := by
  have hc := subWeibullSqConst_pos hα
  have hA : 0 ≤ Real.exp 1 / 2 * l ^ 2 * z ^ 2 := by positivity
  have hB : 0 ≤ subWeibullSqConst α / 2 * l ^ 2 * K ^ 2 * Real.exp (-((τ / K) ^ α / 4)) *
      Real.exp ((|z| / K) ^ α) := by positivity
  unfold truncMul
  rw [one_mul]
  split_ifs with h
  swap
  · simp only [abs_zero, mul_zero, Real.exp_zero, sub_self]
    positivity
  have hw0 : 0 ≤ l * |z| := mul_nonneg hl (abs_nonneg z)
  have h1 := exp_sub_one_sub_le_sq_mul_exp hw0
  by_cases hzτ : |z| ≤ τ
  · have hw1 : l * |z| ≤ 1 := (mul_le_mul_of_nonneg_left hzτ hl).trans hlτ
    have : (l * |z|) ^ 2 * Real.exp (l * |z|) / 2 ≤ Real.exp 1 / 2 * l ^ 2 * z ^ 2 := by
      rw [mul_pow, sq_abs]
      have := Real.exp_le_exp.2 hw1
      have h2 : 0 ≤ l ^ 2 * z ^ 2 := by positivity
      nlinarith
    linarith
  · rw [not_le] at hzτ
    set u := (|z| / K) ^ α with hu
    have hu0 : 0 ≤ u := by positivity
    have hwu : l * |z| ≤ u / 4 := hyp z hzτ h
    have hτu : (τ / K) ^ α ≤ u :=
      Real.rpow_le_rpow (div_nonneg hτ hK.le) (div_le_div_of_nonneg_right hzτ.le hK.le) hα.le
    have hz2 : z ^ 2 ≤ K ^ 2 * (subWeibullSqConst α * Real.exp (u / 2)) := by
      have := sq_le_mul_exp_half_rpow hα (div_nonneg (abs_nonneg z) hK.le)
      have hx : z ^ 2 = K ^ 2 * (|z| / K) ^ 2 := by
        rw [div_pow, sq_abs]
        field_simp
      rw [hx]
      gcongr
    have he : Real.exp (u / 2) * Real.exp (u / 4) ≤
        Real.exp (-((τ / K) ^ α / 4)) * Real.exp u := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have : (l * |z|) ^ 2 * Real.exp (l * |z|) / 2 ≤ subWeibullSqConst α / 2 * l ^ 2 * K ^ 2 *
        Real.exp (-((τ / K) ^ α / 4)) * Real.exp u := by
      rw [mul_pow, sq_abs]
      calc l ^ 2 * z ^ 2 * Real.exp (l * |z|) / 2
          ≤ l ^ 2 * (K ^ 2 * (subWeibullSqConst α * Real.exp (u / 2))) *
              Real.exp (u / 4) / 2 := by
            gcongr
        _ = subWeibullSqConst α / 2 * l ^ 2 * K ^ 2 *
              (Real.exp (u / 2) * Real.exp (u / 4)) := by ring
        _ ≤ _ := by
            rw [mul_assoc (subWeibullSqConst α / 2 * l ^ 2 * K ^ 2)]
            gcongr
    linarith

/-- Integrated form of `exp_truncMul_sub_le_of_split`: for `K > ‖X‖_{ψ_α}`,
`E(e^{λ|y|} - 1 - λ|y|) ≤ (e / 2) λ² E X² + c_α λ² K² e^{-(τ / K) ^ α / 4}`,
`y = trunc_x(X)`. -/
theorem lintegral_exp_truncMul_sub_le_of_split [IsProbabilityMeasure μ] (hα : 0 < α)
    (hX : AEMeasurable X μ) (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal K) {τ x l : ℝ}
    (hτ : 0 ≤ τ) (hl : 0 ≤ l) (hlτ : l * τ ≤ 1)
    (hyp : ∀ y : ℝ, τ < |y| → |y| ≤ x → l * |y| ≤ (|y| / K) ^ α / 4) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |truncMul 1 x (X ω)|) - 1 - l * |truncMul 1 x (X ω)|)
      ∂μ ≤ ENNReal.ofReal (Real.exp 1 / 2 * l ^ 2 * ∫ ω, X ω ^ 2 ∂μ +
        subWeibullSqConst α * l ^ 2 * K ^ 2 * Real.exp (-((τ / K) ^ α / 4))) := by
  have hK : 0 < K := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hc := subWeibullSqConst_pos hα
  have hX2 := integrable_sq_of_orliczNorm_psiExp_lt hα hX hk
  set A := Real.exp 1 / 2 * l ^ 2 with hAdef
  set B := subWeibullSqConst α / 2 * l ^ 2 * K ^ 2 * Real.exp (-((τ / K) ^ α / 4)) with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (A * X ω ^ 2) +
          ENNReal.ofReal B * ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α))) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := exp_truncMul_sub_le_of_split hα hK hτ hl hlτ hyp (X ω)
        rw [hAdef, hBdef]
        linarith
    _ = ∫⁻ ω, ENNReal.ofReal (A * X ω ^ 2) ∂μ +
          ENNReal.ofReal B * ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) ∂μ := by
        rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (A * ∫ ω, X ω ^ 2 ∂μ) + ENNReal.ofReal B * 2 := by
        gcongr
        · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hX2.const_mul A)
            (ae_of_all _ fun ω => by positivity)]
        · exact lintegral_exp_rpow_le_two hα hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hAdef, hBdef]
        ring

/-- The mean of the truncation of a centered `X`: `|E trunc_x(X)| ≤ E X² / x`. -/
theorem abs_integral_truncMul_one_le [IsProbabilityMeasure μ] (hα : 0 < α) (hXm : Measurable X)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal K) (hmean : ∫ ω, X ω ∂μ = 0) {x : ℝ}
    (hx : 0 < x) :
    |∫ ω, truncMul 1 x (X ω) ∂μ| ≤ (∫ ω, X ω ^ 2 ∂μ) / x := by
  have hX1 := integrable_of_orliczNorm_psiExp_lt hα hXm.aemeasurable hk
  have hX2 := integrable_sq_of_orliczNorm_psiExp_lt hα hXm.aemeasurable hk
  have hZ1 : Integrable (fun ω => truncMul 1 x (X ω)) μ :=
    Integrable.of_bound ((measurable_truncMul 1 x).comp hXm).aestronglyMeasurable x
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncMul_le hx.le _)
  have hdiff : ∫ ω, truncMul 1 x (X ω) ∂μ = ∫ ω, (truncMul 1 x (X ω) - X ω) ∂μ := by
    rw [integral_sub hZ1 hX1, hmean, sub_zero]
  have hpt : ∀ ω, |truncMul 1 x (X ω) - X ω| ≤ 1 / x * X ω ^ 2 := by
    intro ω
    unfold truncMul
    rw [one_mul]
    split_ifs with h
    · simp only [sub_self, abs_zero]
      positivity
    · rw [not_le] at h
      rw [zero_sub, abs_neg]
      have hsq : |X ω| * x ≤ X ω ^ 2 := by
        rw [← sq_abs (X ω), sq]
        exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
      calc |X ω| = |X ω| * x / x := by field_simp
        _ ≤ X ω ^ 2 / x := by gcongr
        _ = 1 / x * X ω ^ 2 := by ring
  rw [hdiff]
  calc |∫ ω, (truncMul 1 x (X ω) - X ω) ∂μ|
      ≤ ∫ ω, |truncMul 1 x (X ω) - X ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, 1 / x * X ω ^ 2 ∂μ := integral_mono (hZ1.sub hX1).abs (hX2.const_mul _) hpt
    _ = (∫ ω, X ω ^ 2 ∂μ) / x := by rw [integral_const_mul]; ring

/-- The tail of one variable: `P(|X| > x) ≤ 2 e^{-(x / K) ^ α}` for `K > ‖X‖_{ψ_α}`. -/
theorem meas_lt_abs_le_two_mul_exp [IsProbabilityMeasure μ] (hα : 0 < α)
    (hX : AEMeasurable X μ) (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal K) {x : ℝ}
    (hx : 0 ≤ x) :
    μ {ω | x < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(x / K) ^ α)) := by
  have hK : 0 < K := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  set a := Real.exp ((x / K) ^ α) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α))) μ := by
    fun_prop
  have hsub : {ω | x < |X ω|} ⊆
      {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α))} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact Real.rpow_le_rpow (div_nonneg hx hK.le) (div_le_div_of_nonneg_right hω.le hK.le)
      hα.le
  have key : ENNReal.ofReal a * μ {ω | x < |X ω|} ≤ ENNReal.ofReal a *
      ENNReal.ofReal (2 * Real.exp (-(x / K) ^ α)) := by
    calc ENNReal.ofReal a * μ {ω | x < |X ω|}
        ≤ ENNReal.ofReal a * μ {ω | ENNReal.ofReal a ≤
            ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α))} := by gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) ∂μ :=
          mul_meas_ge_le_lintegral₀ hf _
      _ ≤ 2 := lintegral_exp_rpow_le_two hα hk
      _ = _ := by
          rw [← ENNReal.ofReal_mul ha0.le, ha, mul_left_comm, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one, ENNReal.ofReal_ofNat]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha0).ne'
    ENNReal.ofReal_ne_top).1 key

end OneVariable

section Tail

/-- `x / (16 x ^ (1 - α) K ^ α) = (x / K) ^ α / 16` for `x, K > 0`. -/
theorem one_div_mul_rpow_one_sub_eq {x K α : ℝ} (hx : 0 < x) (hK : 0 < K) :
    1 / (4 * x ^ (1 - α) * K ^ α) * x / 4 = (x / K) ^ α / 16 := by
  have h1 : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  have h2 : 0 < K ^ α := Real.rpow_pos_of_pos hK _
  rw [Real.div_rpow hx.le hK.le, Real.rpow_sub hx, Real.rpow_one]
  field_simp
  ring

/-- `e^{-min {min {a', b'}, c'}} ≤ e^{-a} + e^{-b} + e^{-c}` when `a ≤ a'`, `b ≤ b'`,
`c ≤ c'`. -/
theorem exp_neg_min_min_le {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    Real.exp (-min (min a' b') c') ≤ Real.exp (-a) + Real.exp (-b) + Real.exp (-c) := by
  have p1 := Real.exp_pos (-a)
  have p2 := Real.exp_pos (-b)
  have p3 := Real.exp_pos (-c)
  rcases min_choice (min a' b') c' with h | h <;> rw [h]
  · rcases min_choice a' b' with h' | h' <;> rw [h']
    · have := Real.exp_le_exp.2 (neg_le_neg ha)
      linarith
    · have := Real.exp_le_exp.2 (neg_le_neg hb)
      linarith
  · have := Real.exp_le_exp.2 (neg_le_neg hc)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α K : ℝ}

/-- The truncated sum in `meas_lt_abs_sum_le_of_variance`: with `y_i = trunc_x(Xᵢ)`,
`σ² ≥ ∑ E Xᵢ²`, `W = e σ² / 2 + c_α K²`, `x ≥ τ` and `x² ≥ 4σ²`,
`P(|∑ yᵢ| ≥ x) ≤ 2 e^{-x / (16 τ)} + 2 e^{-(x / K) ^ α / 16} + 2 e^{-x² / (16 W)}`. -/
theorem meas_le_abs_sum_truncMul_le_of_variance (hα : 0 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hK : 0 < K) (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K) {τ σ2 : ℝ}
    (hKτ : K ≤ τ) (hnτ : (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) ≤ 1)
    (hσ2 : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {x : ℝ} (hτx : τ ≤ x) (hσx : 4 * σ2 ≤ x ^ 2) :
    μ {ω | x ≤ |∑ i, truncMul 1 x (X i ω)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(x / (16 * τ))) + 2 * Real.exp (-((x / K) ^ α / 16)) +
        2 * Real.exp (-(x ^ 2 / (16 * (Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2))))) := by
  have hσ0 : 0 ≤ σ2 :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hσ2
  have hc := subWeibullSqConst_pos hα
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2 :=
    ⟨_, rfl⟩
  rw [← hWdef]
  have hW : 0 < W := by rw [hWdef]; positivity
  have hτ0 : 0 < τ := hK.trans_le hKτ
  have hx0 : 0 < x := hτ0.trans_le hτx
  have hZm : ∀ i, Measurable fun ω => truncMul 1 x (X i ω) := fun i =>
    (measurable_truncMul _ _).comp (hXm i)
  have hZ1 : ∀ i, Integrable (fun ω => truncMul 1 x (X i ω)) μ := fun i =>
    Integrable.of_bound (hZm i).aestronglyMeasurable x
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncMul_le hx0.le _)
  have hindZ : iIndepFun (fun i ω => truncMul 1 x (X i ω)) μ :=
    hind.comp (fun i (y : ℝ) => truncMul 1 x y) (fun i => measurable_truncMul _ _)
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℝ, l₁ = 1 / (4 * τ) := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : ℝ, l₂ = 1 / (4 * x ^ (1 - α) * K ^ α) := ⟨_, rfl⟩
  obtain ⟨l₃, hl₃⟩ : ∃ l₃ : ℝ, l₃ = x / (4 * W) := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = min (min l₁ l₂) l₃ := ⟨_, rfl⟩
  have hxα : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx0 _
  have hKα : 0 < K ^ α := Real.rpow_pos_of_pos hK _
  have hl0 : 0 ≤ l := by
    rw [hldef, hl₁, hl₂, hl₃]
    exact le_min (le_min (by positivity) (by positivity)) (by positivity)
  have hll₁ : l ≤ l₁ := hldef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hll₂ : l ≤ l₂ := hldef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hll₃ : l ≤ l₃ := hldef ▸ min_le_right _ _
  have hlτ : l * τ ≤ 1 := by
    calc l * τ ≤ l₁ * τ := mul_le_mul_of_nonneg_right hll₁ hτ0.le
      _ = 1 / 4 := by rw [hl₁]; field_simp
      _ ≤ 1 := by norm_num
  have hyp : ∀ y : ℝ, τ < |y| → |y| ≤ x → l * |y| ≤ (|y| / K) ^ α / 4 := by
    intro y hy hyx
    have hy0 : 0 < |y| := hτ0.trans hy
    rcases le_total α 1 with h1 | h1
    · have hyα : |y| ≤ |y| ^ α * x ^ (1 - α) := by
        calc |y| = |y| ^ α * |y| ^ (1 - α) := by
              rw [← Real.rpow_add hy0]
              simp
          _ ≤ |y| ^ α * x ^ (1 - α) := by gcongr
      calc l * |y| ≤ l₂ * |y| := mul_le_mul_of_nonneg_right hll₂ hy0.le
        _ ≤ l₂ * (|y| ^ α * x ^ (1 - α)) := by
            refine mul_le_mul_of_nonneg_left hyα ?_
            rw [hl₂]
            positivity
        _ = (|y| / K) ^ α / 4 := by
            rw [hl₂, Real.div_rpow hy0.le hK.le]
            field_simp
    · have hyK : 1 ≤ |y| / K := (one_le_div hK).2 (hKτ.trans hy.le)
      calc l * |y| ≤ l₁ * |y| := mul_le_mul_of_nonneg_right hll₁ hy0.le
        _ = |y| / τ / 4 := by rw [hl₁]; field_simp
        _ ≤ |y| / K / 4 := by gcongr
        _ ≤ (|y| / K) ^ α / 4 := by
            gcongr
            exact Real.self_le_rpow_of_one_le hyK h1
  have hV : ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |truncMul 1 x (X i ω)|) - 1 -
      l * |truncMul 1 x (X i ω)|) ∂μ ≤ ENNReal.ofReal (l ^ 2 * W) := by
    calc _ ≤ ∑ i, ENNReal.ofReal (Real.exp 1 / 2 * l ^ 2 * ∫ ω, X i ω ^ 2 ∂μ +
            subWeibullSqConst α * l ^ 2 * K ^ 2 * Real.exp (-((τ / K) ^ α / 4))) :=
          Finset.sum_le_sum fun i _ => lintegral_exp_truncMul_sub_le_of_split hα
            (hXm i).aemeasurable (hk i) hτ0.le hl0 hlτ hyp
      _ = ENNReal.ofReal (∑ i, (Real.exp 1 / 2 * l ^ 2 * ∫ ω, X i ω ^ 2 ∂μ +
            subWeibullSqConst α * l ^ 2 * K ^ 2 * Real.exp (-((τ / K) ^ α / 4)))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by
            have : 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
            positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have h1 : (n : ℝ) * (subWeibullSqConst α * l ^ 2 * K ^ 2 *
              Real.exp (-((τ / K) ^ α / 4))) ≤ subWeibullSqConst α * l ^ 2 * K ^ 2 := by
            have e : (n : ℝ) * (subWeibullSqConst α * l ^ 2 * K ^ 2 *
                Real.exp (-((τ / K) ^ α / 4))) = subWeibullSqConst α * l ^ 2 * K ^ 2 *
                ((n : ℝ) * Real.exp (-((τ / K) ^ α / 4))) := by ring
            rw [e]
            exact mul_le_of_le_one_right (by positivity) hnτ
          have h2 : Real.exp 1 / 2 * l ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤
              Real.exp 1 / 2 * l ^ 2 * σ2 :=
            mul_le_mul_of_nonneg_left hσ2 (by positivity)
          rw [hWdef]
          nlinarith
  have hch := measure_le_abs_sum_sub_integral_le_exp hindZ (fun i => (hZm i).aemeasurable)
    hZ1 hl0 (by positivity) hV (x / 2)
  have hm : |∑ i, ∫ ω, truncMul 1 x (X i ω) ∂μ| ≤ x / 4 := by
    calc |∑ i, ∫ ω, truncMul 1 x (X i ω) ∂μ| ≤ ∑ i, |∫ ω, truncMul 1 x (X i ω) ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (∫ ω, X i ω ^ 2 ∂μ) / x :=
          Finset.sum_le_sum fun i _ =>
            abs_integral_truncMul_one_le hα (hXm i) (hk i) (hmean i) hx0
      _ = (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / x := by rw [← Finset.sum_div]
      _ ≤ σ2 / x := div_le_div_of_nonneg_right hσ2 hx0.le
      _ ≤ x / 4 := by
          rw [div_le_div_iff₀ hx0 (by norm_num)]
          nlinarith
  have hsub2 : {ω | x ≤ |∑ i, truncMul 1 x (X i ω)|} ⊆
      {ω | x / 2 ≤ |∑ i, (truncMul 1 x (X i ω) - ∫ ω', truncMul 1 x (X i ω') ∂μ)|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [Finset.sum_sub_distrib]
    have := abs_sub_abs_le_abs_sub (∑ i, truncMul 1 x (X i ω))
      (∑ i, ∫ ω', truncMul 1 x (X i ω') ∂μ)
    linarith
  have hexp : -l * (x / 2) + l ^ 2 * W ≤ -(l * x / 4) := by
    have : l * W ≤ x / 4 := by
      calc l * W ≤ l₃ * W := mul_le_mul_of_nonneg_right hll₃ hW.le
        _ = x / 4 := by rw [hl₃]; field_simp
    nlinarith
  have hcases : Real.exp (-(l * x / 4)) ≤ Real.exp (-(x / (16 * τ))) +
      Real.exp (-((x / K) ^ α / 16)) + Real.exp (-(x ^ 2 / (16 * W))) := by
    have hlx : l * x / 4 = min (min (l₁ * x / 4) (l₂ * x / 4)) (l₃ * x / 4) := by
      rw [hldef, min_mul_of_nonneg _ _ hx0.le, min_mul_of_nonneg _ _ hx0.le,
        min_div_div_right (by norm_num), min_div_div_right (by norm_num)]
    have e1 : x / (16 * τ) = l₁ * x / 4 := by
      rw [hl₁]
      ring
    have e2 : l₂ * x / 4 = (x / K) ^ α / 16 := by
      rw [hl₂]
      exact one_div_mul_rpow_one_sub_eq hx0 hK
    have e3 : x ^ 2 / (16 * W) = l₃ * x / 4 := by
      rw [hl₃]
      ring
    rw [hlx]
    exact exp_neg_min_min_le (le_of_eq e1) (le_of_eq e2.symm) (le_of_eq e3)
  have h2 : 2 * Real.exp (-l * (x / 2) + l ^ 2 * W) ≤ 2 * Real.exp (-(l * x / 4)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) zero_le_two
  refine (measure_mono hsub2).trans (hch.trans (ENNReal.ofReal_le_ofReal (h2.trans ?_)))
  linarith [hcases]

/-- The union bound in `meas_lt_abs_sum_le_of_variance`: if `K > ‖Xᵢ‖_{ψ_α}`,
`n e^{-(τ / K) ^ α / 4} ≤ 1` and `x ≥ τ ≥ 0`, then
`P(max_i |Xᵢ| > x) ≤ 2 e^{-(x / K) ^ α / 16}`. -/
theorem meas_iUnion_lt_abs_le_of_variance (hα : 0 < α) (hXm : ∀ i, Measurable (X i))
    (hK : 0 < K) (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K) {τ : ℝ}
    (hτ : 0 ≤ τ) (hnτ : (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) ≤ 1) {x : ℝ} (hτx : τ ≤ x) :
    μ (⋃ i, {ω | x < |X i ω|}) ≤ ENNReal.ofReal (2 * Real.exp (-((x / K) ^ α / 16))) := by
  have hx0 : 0 ≤ x := hτ.trans hτx
  have hτv : (τ / K) ^ α ≤ (x / K) ^ α :=
    Real.rpow_le_rpow (div_nonneg hτ hK.le) (div_le_div_of_nonneg_right hτx hK.le) hα.le
  have hv0 : 0 ≤ (x / K) ^ α := by positivity
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc ∑ i, μ {ω | x < |X i ω|}
      ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * Real.exp (-(x / K) ^ α)) :=
        Finset.sum_le_sum fun i _ =>
          meas_lt_abs_le_two_mul_exp hα (hXm i).aemeasurable (hk i) hx0
    _ = ENNReal.ofReal (n * (2 * Real.exp (-(x / K) ^ α))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (n : ℝ) * (2 * Real.exp (-(x / K) ^ α)) =
            2 * ((n * Real.exp (-((τ / K) ^ α / 4))) *
              Real.exp ((τ / K) ^ α / 4 - (x / K) ^ α)) := by
          rw [mul_assoc (n : ℝ) (Real.exp _), ← Real.exp_add]
          ring_nf
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        calc (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) * Real.exp ((τ / K) ^ α / 4 - (x / K) ^ α)
            ≤ 1 * Real.exp ((τ / K) ^ α / 4 - (x / K) ^ α) :=
              mul_le_mul_of_nonneg_right hnτ (Real.exp_pos _).le
          _ ≤ _ := by
              rw [one_mul]
              exact Real.exp_le_exp.2 (by linarith)

/-- **Tail bound for sums of independent centered sub-Weibull variables, variance form.** Let
`K > ‖Xᵢ‖_{ψ_α}` for all `i`, `σ² ≥ ∑ E Xᵢ²`, `W = e σ² / 2 + c_α K²`
(`c_α = subWeibullSqConst α`), `α* = min {α, 1}`, and let `τ ≥ K` with
`n e^{-(τ / K) ^ α / 4} ≤ 1`. Then for every `x ≥ τ` with `x ≥ 2σ`,
`P(|∑ Xᵢ| > x) ≤ 4 e^{-x ^ α* / (16 K ^ α*)} + 2 e^{-x / (16 τ)} + 2 e^{-x² / (16 W)}`.

The proof truncates each `Xᵢ` at level `x`, applies the Chernoff bound to the truncated sum at
`λ = min {1 / (4τ), x ^ (α - 1) / (4 K ^ α), x / (4W)}`, with the exponential remainders split
at `τ` (`lintegral_exp_truncMul_sub_le_of_split`), and controls the event that some `|Xᵢ|`
exceeds `x` by the union bound. -/
theorem meas_lt_abs_sum_le_of_variance (hα : 0 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hK : 0 < K) (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K) {τ σ2 : ℝ}
    (hKτ : K ≤ τ) (hnτ : (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) ≤ 1)
    (hσ2 : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {x : ℝ} (hτx : τ ≤ x) (hσx : 2 * √σ2 ≤ x) :
    μ {ω | x < |∑ i, X i ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-(1 / (16 * K ^ min α 1)) * x ^ min α 1) +
        2 * Real.exp (-(1 / (16 * τ)) * x ^ (1 : ℝ)) +
        2 * Real.exp (-(1 / (16 * (Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2))) *
          x ^ (2 : ℝ))) := by
  have hσ0 : 0 ≤ σ2 :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hσ2
  have hτ0 : 0 < τ := hK.trans_le hKτ
  have hx0 : 0 < x := hτ0.trans_le hτx
  have hxK : 1 ≤ x / K := (one_le_div hK).2 (hKτ.trans hτx)
  have hβα : min α 1 ≤ α := min_le_left _ _
  have hβv : (x / K) ^ min α 1 ≤ (x / K) ^ α := Real.rpow_le_rpow_of_exponent_le hxK hβα
  have hσx2 : 4 * σ2 ≤ x ^ 2 := by
    have hs := Real.sq_sqrt hσ0
    have hs0 := Real.sqrt_nonneg σ2
    nlinarith
  have eb : -(1 / (16 * K ^ min α 1)) * x ^ min α 1 = -((x / K) ^ min α 1 / 16) := by
    rw [Real.div_rpow hx0.le hK.le]
    ring
  have ea : -(1 / (16 * τ)) * x ^ (1 : ℝ) = -(x / (16 * τ)) := by
    rw [Real.rpow_one]
    ring
  have ec : ∀ W : ℝ, -(1 / (16 * W)) * x ^ (2 : ℝ) = -(x ^ 2 / (16 * W)) := by
    intro W
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    ring
  rw [eb, ea, ec]
  have hsub : {ω | x < |∑ i, X i ω|} ⊆
      (⋃ i, {ω | x < |X i ω|}) ∪ {ω | x ≤ |∑ i, truncMul 1 x (X i ω)|} := by
    intro ω hω
    by_cases h : ∃ i, x < |X i ω|
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h
      right
      have : ∑ i, truncMul 1 x (X i ω) = ∑ i, X i ω :=
        Finset.sum_congr rfl fun i _ => by
          unfold truncMul
          rw [one_mul, ite_eq_left_iff.2 fun h' => absurd (h i) h']
      simp only [mem_ofPred_eq] at hω ⊢
      rw [this]
      exact hω.le
  have hU := meas_iUnion_lt_abs_le_of_variance hα hXm hK hk hτ0.le hnτ hτx
  have hT := meas_le_abs_sum_truncMul_le_of_variance hα hXm hind hmean hK hk hKτ hnτ hσ2 hτx
    hσx2
  have hb : Real.exp (-((x / K) ^ α / 16)) ≤ Real.exp (-((x / K) ^ min α 1 / 16)) :=
    Real.exp_le_exp.2 (by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hU hT).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith
end Tail

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α K : ℝ}

/-- The layer-cake integration of `meas_lt_abs_sum_le_of_variance`: for `p ≥ 2`, with
`x₀ = max {τ, 2σ}`, `α* = min {α, 1}` and `W = e σ² / 2 + c_α K²`,
`E|∑ Xᵢ| ^ p ≤ x₀ ^ p + 4 e (32 p K ^ α* / (α* e)) ^ (p / α*) + 2 e (32 p τ / e) ^ p +
2 e (16 p W / e) ^ (p / 2)`, written with the exponential rates of the tail bound. -/
theorem lintegral_abs_sum_rpow_le_of_variance (hα : 0 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hK : 0 < K) (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K) {τ σ2 : ℝ}
    (hKτ : K ≤ τ) (hnτ : (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) ≤ 1)
    (hσ2 : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {p : ℝ} (hp : 2 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ ≤
      ENNReal.ofReal (max τ (2 * √σ2) ^ p) +
        ENNReal.ofReal (4 * (Real.exp 1 * (2 * (p / min α 1) /
          (Real.exp 1 * (1 / (16 * K ^ min α 1)))) ^ (p / min α 1))) +
        ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / 1) /
          (Real.exp 1 * (1 / (16 * τ)))) ^ (p / 1))) +
        ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / 2) / (Real.exp 1 *
          (1 / (16 * (Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2))))) ^ (p / 2))) := by
  have hp0 : 0 < p := by linarith
  have hσ0 : 0 ≤ σ2 :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hσ2
  have hc := subWeibullSqConst_pos hα
  have hτ0 : 0 < τ := hK.trans_le hKτ
  have hβ : 0 < min α 1 := lt_min hα one_pos
  have hβ1 : min α 1 ≤ 1 := min_le_right _ _
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2 :=
    ⟨_, rfl⟩
  rw [← hWdef]
  have hW : 0 < W := by rw [hWdef]; positivity
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = max τ (2 * √σ2) := ⟨_, rfl⟩
  rw [← hx₀]
  have hx₀0 : 0 ≤ x₀ := hx₀ ▸ hτ0.le.trans (le_max_left _ _)
  set b₁ : ℝ := 1 / (16 * K ^ min α 1) with hb₁
  set b₂ : ℝ := 1 / (16 * τ) with hb₂
  set b₃ : ℝ := 1 / (16 * W) with hb₃
  have hb₁0 : 0 < b₁ := by positivity
  have hb₂0 : 0 < b₂ := by positivity
  have hb₃0 : 0 < b₃ := by positivity
  have hSm : Measurable fun ω => |∑ i, X i ω| :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => hXm i)
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) with hw
  have hwm : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1)) * w t +
    ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t +
    ENNReal.ofReal (2 * Real.exp (-b₃ * t ^ (2 : ℝ))) * w t with hg
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1)) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  have hm2 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  have hm3 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-b₃ * t ^ (2 : ℝ))) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  have hanti : Antitone fun t : ℝ => μ {ω : Ω | t < x₀} :=
    fun s t hst => measure_mono fun ω hω => lt_of_le_of_lt hst hω
  have hAm : Measurable fun t : ℝ => μ {ω : Ω | t < x₀} * w t := hanti.measurable.mul hwm
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun ω => abs_nonneg _)
    hSm.aemeasurable hp0]
  have hstep : ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, X i ω|} * w t ≤
      ∫⁻ t in Ioi 0, (μ {ω : Ω | t < x₀} * w t + g t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    by_cases htx : t < x₀
    · have h1 : μ {ω : Ω | t < x₀} = 1 := by
        simp only [htx, ofPred_true, measure_univ]
      rw [h1]
      refine le_add_right ?_
      gcongr
      exact prob_le_one
    · rw [not_lt] at htx
      have hτt : τ ≤ t := (le_max_left _ _).trans (hx₀ ▸ htx)
      have hσt : 2 * √σ2 ≤ t := (le_max_right _ _).trans (hx₀ ▸ htx)
      have h := meas_lt_abs_sum_le_of_variance hα hXm hind hmean hK hk hKτ hnτ hσ2 hτt hσt
      rw [← hWdef, ← hb₁, ← hb₂, ← hb₃] at h
      refine le_add_left ?_
      calc μ {ω | t < |∑ i, X i ω|} * w t
          ≤ ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1) +
              2 * Real.exp (-b₂ * t ^ (1 : ℝ)) + 2 * Real.exp (-b₃ * t ^ (2 : ℝ))) * w t := by
            gcongr
      _ = g t := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
            simp only [hg, add_mul]
  have hconst : ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω : Ω | t < x₀} * w t =
      ENNReal.ofReal (x₀ ^ p) := by
    have := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun _ : Ω => x₀)
      (ae_of_all _ fun _ => hx₀0) aemeasurable_const hp0
    rw [← this, lintegral_const, measure_univ, mul_one]
  have hm12 : Measurable fun t : ℝ => ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1)) * w t +
      ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t := hm1.add hm2
  have hsplit : ∫⁻ t in Ioi 0, (μ {ω : Ω | t < x₀} * w t + g t) =
      (∫⁻ t in Ioi 0, μ {ω : Ω | t < x₀} * w t) +
        (∫⁻ t in Ioi 0, ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1)) * w t) +
        (∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t) +
        (∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-b₃ * t ^ (2 : ℝ))) * w t) := by
    rw [lintegral_add_left hAm, hg, lintegral_add_left hm12, lintegral_add_left hm1]
    simp only [add_assoc]
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, X i ω|} * w t
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, (μ {ω : Ω | t < x₀} * w t + g t) := by gcongr
    _ = ENNReal.ofReal p * (∫⁻ t in Ioi 0, μ {ω : Ω | t < x₀} * w t) +
        ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (4 * Real.exp (-b₁ * t ^ min α 1)) * w t) +
        ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t) +
        ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-b₃ * t ^ (2 : ℝ))) * w t) := by
        rw [hsplit, mul_add, mul_add, mul_add]
    _ ≤ _ := by
        rw [hconst]
        gcongr
        · exact lintegral_const_mul_exp_neg_mul_rpow_le (by norm_num) hb₁0 hβ
            (hβ1.trans (by linarith))
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb₂0 one_pos
            (by linarith)
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb₃0 two_pos hp

end Moments

section Constants

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_of_nonneg_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  calc √(a + b) ≤ √((√a + √b) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    _ = √a + √b := Real.sqrt_sq (by positivity)

/-- The Gaussian constant `c₁ = 2 (2 + 2e√8)` of `subWeibullVarianceMomentBound_const` (this
library's; the paper's value is `√6`). -/
noncomputable def subWeibullVarSigmaConst : ℝ := 2 * (2 + 2 * Real.exp 1 * √8)

/-- The coefficient `4e (32 / (α* e)) ^ (1 / α*) + 2e √(16 c_α / e)` of `p ^ (1 / α*) K` in
`lpNorm_sum_le_of_variance`, `α* = min {α, 1}`. -/
noncomputable def subWeibullVarTailConst (α : ℝ) : ℝ :=
  4 * Real.exp 1 * (32 / min α 1 / Real.exp 1) ^ (1 / min α 1) +
    2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1)

/-- The constant `C(α) = 2 ^ (1 / α*) (65 · 4 ^ (1 / α) + D(α) / (log 2) ^ (1 / α))` of
`subWeibullVarianceMomentBound_const`, with `D(α) = subWeibullVarTailConst α` (this library's;
not optimized). -/
noncomputable def subWeibullVarConst (α : ℝ) : ℝ :=
  2 ^ (1 / min α 1) * (65 * 4 ^ (1 / α) + subWeibullVarTailConst α / Real.log 2 ^ (1 / α))

theorem subWeibullVarSigmaConst_pos : 0 < subWeibullVarSigmaConst := by
  unfold subWeibullVarSigmaConst
  positivity

theorem subWeibullVarTailConst_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullVarTailConst α := by
  have := lt_min hα one_pos
  unfold subWeibullVarTailConst
  positivity

theorem subWeibullVarConst_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullVarConst α := by
  have := subWeibullVarTailConst_pos hα
  have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (1 / α)
  unfold subWeibullVarConst
  positivity

end Constants

section LpNorm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α K : ℝ}

/-- **Moment bound, variance form**, `p ≥ 2`: under the hypotheses of
`meas_lt_abs_sum_le_of_variance`,
`‖∑ Xᵢ‖_p ≤ (2 + 2e√8) √p σ + (65 τ + D(α) K) p ^ (1 / α*)` with
`D(α) = subWeibullVarTailConst α` and `α* = min {α, 1}`. -/
theorem lpNorm_sum_le_of_variance (hα : 0 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hK : 0 < K) (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K) {τ σ2 : ℝ}
    (hKτ : K ≤ τ) (hnτ : (n : ℝ) * Real.exp (-((τ / K) ^ α / 4)) ≤ 1)
    (hσ2 : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((2 + 2 * Real.exp 1 * √8) * √p * √σ2 +
        (65 * τ + subWeibullVarTailConst α * K) * p ^ (1 / min α 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hσ0 : 0 ≤ σ2 :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).trans hσ2
  have hc := subWeibullSqConst_pos hα
  have hτ0 : 0 < τ := hK.trans_le hKτ
  set β := min α 1 with hβdef
  have hβ : 0 < β := lt_min hα one_pos
  have hβ1 : β ≤ 1 := min_le_right _ _
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set W := Real.exp 1 / 2 * σ2 + subWeibullSqConst α * K ^ 2 with hWdef
  have hW : 0 < W := by positivity
  set x₀ := max τ (2 * √σ2) with hx₀
  have hx₀0 : 0 ≤ x₀ := hτ0.le.trans (le_max_left _ _)
  set A₀ := x₀ ^ p with hA₀
  set A₁ := 4 * (Real.exp 1 * (2 * (p / β) / (Real.exp 1 * (1 / (16 * K ^ β)))) ^ (p / β))
    with hA₁
  set A₂ := 2 * (Real.exp 1 * (2 * (p / 1) / (Real.exp 1 * (1 / (16 * τ)))) ^ (p / 1)) with hA₂
  set A₃ := 2 * (Real.exp 1 * (2 * (p / 2) / (Real.exp 1 * (1 / (16 * W)))) ^ (p / 2)) with hA₃
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hmom := lintegral_abs_sum_rpow_le_of_variance hα hXm hind hmean hK hk hKτ hnτ hσ2 hp
  have hq : 1 / p ≤ 1 := (div_le_one hp0).2 hp1
  have hroot : (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (A₀ ^ (1 / p) + A₁ ^ (1 / p) + A₂ ^ (1 / p) + A₃ ^ (1 / p)) := by
    calc _ ≤ (ENNReal.ofReal A₀ + ENNReal.ofReal A₁ + ENNReal.ofReal A₂ +
          ENNReal.ofReal A₃) ^ (1 / p) := ENNReal.rpow_le_rpow hmom (by positivity)
      _ ≤ (ENNReal.ofReal A₀ + ENNReal.ofReal A₁ + ENNReal.ofReal A₂) ^ (1 / p) +
            ENNReal.ofReal A₃ ^ (1 / p) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hq
      _ ≤ (ENNReal.ofReal A₀ + ENNReal.ofReal A₁) ^ (1 / p) + ENNReal.ofReal A₂ ^ (1 / p) +
            ENNReal.ofReal A₃ ^ (1 / p) := by
          gcongr
          exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hq
      _ ≤ ENNReal.ofReal A₀ ^ (1 / p) + ENNReal.ofReal A₁ ^ (1 / p) +
            ENNReal.ofReal A₂ ^ (1 / p) + ENNReal.ofReal A₃ ^ (1 / p) := by
          gcongr
          exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hq
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA₀0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₁0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₂0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₃0 (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine hroot.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4e : 1 ≤ 4 * Real.exp 1 := by linarith
  have h2e : 1 ≤ 2 * Real.exp 1 := by linarith
  have r0 : A₀ ^ (1 / p) ≤ τ + 2 * √σ2 := by
    rw [hA₀, ← Real.rpow_mul hx₀0, mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact max_le (by linarith [Real.sqrt_nonneg σ2]) (by linarith)
  have r1 : A₁ ^ (1 / p) ≤ 4 * Real.exp 1 * (32 / β / Real.exp 1) ^ (1 / β) *
      p ^ (1 / β) * K := by
    have ez : 2 * (p / β) / (Real.exp 1 * (1 / (16 * K ^ β))) =
        32 / β / Real.exp 1 * p * K ^ β := by
      field_simp
      ring
    rw [hA₁, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le h4e (by positivity) hp1).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hp0.le, ← Real.rpow_mul hK.le,
      mul_one_div_cancel hβ.ne', Real.rpow_one]
    ring
  have r2 : A₂ ^ (1 / p) ≤ 64 * p * τ := by
    have ez : 2 * (p / 1) / (Real.exp 1 * (1 / (16 * τ))) = 32 / Real.exp 1 * p * τ := by
      field_simp
      ring
    rw [hA₂, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le h2e (by positivity) hp1).trans_eq ?_
    rw [div_one, Real.rpow_one]
    field_simp
    ring
  have r3 : A₃ ^ (1 / p) ≤ 2 * Real.exp 1 * (√8 * √σ2 +
      √(16 * subWeibullSqConst α / Real.exp 1) * K) * √p := by
    have ez : 2 * (p / 2) / (Real.exp 1 * (1 / (16 * W))) = 16 * W / Real.exp 1 * p := by
      field_simp
    rw [hA₃, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le h2e (by positivity) hp1).trans ?_
    have e1 : 16 * W / Real.exp 1 = 8 * σ2 + 16 * subWeibullSqConst α / Real.exp 1 * K ^ 2 := by
      rw [hWdef]
      field_simp
      ring
    have hsq : √(16 * W / Real.exp 1) ≤
        √8 * √σ2 + √(16 * subWeibullSqConst α / Real.exp 1) * K := by
      rw [e1]
      refine (sqrt_add_le_of_nonneg_aux (by positivity) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le]
    calc 2 * Real.exp 1 * (16 * W / Real.exp 1 * p) ^ (1 / 2 : ℝ)
        = 2 * Real.exp 1 * √(16 * W / Real.exp 1) * √p := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
          ring
      _ ≤ _ := by gcongr
  -- assembling
  have hsp : 1 ≤ √p := Real.one_le_sqrt.2 hp1
  have hpβ : p ≤ p ^ (1 / β) := by
    conv_lhs => rw [← Real.rpow_one p]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by rw [le_div_iff₀ hβ]; linarith)
  have hspβ : √p ≤ p ^ (1 / β) := by
    have h := Real.sq_sqrt hp0.le
    nlinarith
  have h1β : 1 ≤ p ^ (1 / β) := hp1.trans hpβ
  have hs0 := Real.sqrt_nonneg σ2
  have hc0 : 0 ≤ √(16 * subWeibullSqConst α / Real.exp 1) := Real.sqrt_nonneg _
  have hT : subWeibullVarTailConst α = 4 * Real.exp 1 * (32 / β / Real.exp 1) ^ (1 / β) +
      2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) := rfl
  rw [hT]
  have hD0 : 0 ≤ 4 * Real.exp 1 * (32 / β / Real.exp 1) ^ (1 / β) := by positivity
  have k1 : τ ≤ τ * p ^ (1 / β) := le_mul_of_one_le_right hτ0.le h1β
  have k2 : 64 * p * τ ≤ 64 * τ * p ^ (1 / β) := by
    have := mul_le_mul_of_nonneg_left hpβ (by positivity : (0 : ℝ) ≤ 64 * τ)
    linarith
  have k3 : 2 * √σ2 ≤ 2 * √p * √σ2 := by
    have := mul_le_mul_of_nonneg_right hsp (by positivity : (0 : ℝ) ≤ 2 * √σ2)
    linarith
  have k4 : 2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) * K * √p ≤
      2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) * K * p ^ (1 / β) := by
    have : 0 ≤ 2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) * K := by positivity
    exact mul_le_mul_of_nonneg_left hspβ this
  linarith [r0, r1, r2, r3, k1, k2, k3, k4]

end LpNorm

section Main

/-- The truncation level `τ = K (4 log (n + 1)) ^ (1 / α)` is admissible for `n ≥ 1`: `K ≤ τ`
and `n e^{-(τ / K) ^ α / 4} ≤ 1`. -/
theorem truncation_level_admissible {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {n : ℕ} (hn : 0 < n) :
    K ≤ K * (4 * Real.log (n + 1)) ^ (1 / α) ∧
      (n : ℝ) * Real.exp (-((K * (4 * Real.log (n + 1)) ^ (1 / α) / K) ^ α / 4)) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log two_pos (by linarith)
  have hlog : 0 < Real.log (n + 1) := (Real.log_pos one_lt_two).trans_le hlog2
  have h4 : 1 ≤ 4 * Real.log (n + 1) := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨le_mul_of_one_le_right hK.le (Real.one_le_rpow h4 (by positivity)), ?_⟩
  rw [mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hα.ne', Real.rpow_one,
    show -(4 * Real.log (n + 1) / 4) = -Real.log (n + 1) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith

/-- **The variance moment inequality** (displays (D.3) and (D.6) in the proofs of Theorems 3.2
and 3.3 of Kuchibhotla and Chakrabortty 2022, Appendix D, pp. 1441–1443), for every `α > 0`:
`SubWeibullVarianceMomentBound α c₁ C(α)` with `c₁ = subWeibullVarSigmaConst = 2 (2 + 2e√8)` and
`C(α) = subWeibullVarConst α`. That is, for independent mean-zero `X₁, …, Xₙ` with
`‖Xᵢ‖_{ψ_α} < ∞`, every `p ≥ 1` and `α* = min {α, 1}`,
`‖∑ Xᵢ‖_p ≤ c₁ √p (∑ E Xᵢ²) ^ (1 / 2) +
C(α) (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)`.

The proof is not the paper's (which uses the Hoffmann-Jørgensen inequality and Talagrand's
inequality for `ψ_α` norms of sums): it applies `lpNorm_sum_le_of_variance` with
`K = max_i ‖Xᵢ‖_{ψ_α} + ε` and `τ = K (4 log (n + 1)) ^ (1 / α)`, uses
`K ≤ (log (n + 1) / log 2) ^ (1 / α) K` for `n ≥ 1`, the bound at `p = 2` for `1 ≤ p < 2`, and
lets `ε ↓ 0`. The constants are this library's; the paper's `c₁ = √6` is
`subWeibullVarianceMomentBound_sqrt_six`. -/
theorem subWeibullVarianceMomentBound_const (α : ℝ) :
    SubWeibullVarianceMomentBound α subWeibullVarSigmaConst (subWeibullVarConst α) := by
  intro hα Ω _ μ _ n X hXm hind hmean hfin p hp
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ω, ENNReal.ofReal (|∑ i : Fin 0, X i ω| ^ p) = 0 := by
      intro ω
      simp [Real.zero_rpow hp0.ne']
    rw [lintegral_congr h0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set β := min α 1 with hβdef
  have hβ : 0 < β := lt_min hα one_pos
  have hβ1 : β ≤ 1 := min_le_right _ _
  set σ2 := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hσ2def
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  set K₀ := ⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal with hK₀def
  have hK₀ : 0 ≤ K₀ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  set L := Real.log (n + 1) ^ (1 / α) with hLdef
  have hlog2 : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log two_pos (by linarith)
  have hl2 : 0 < Real.log 2 ^ (1 / α) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hL2 : Real.log 2 ^ (1 / α) ≤ L :=
    Real.rpow_le_rpow (Real.log_pos one_lt_two).le hlog2 (by positivity)
  have hL0 : 0 < L := hl2.trans_le hL2
  have hS : AEMeasurable (fun ω => ∑ i, X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => hXm i).aemeasurable
  set c₀ := 2 + 2 * Real.exp 1 * √8 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set D := subWeibullVarTailConst α with hDdef
  have hD : 0 < D := subWeibullVarTailConst_pos hα
  set C₀ := 65 * 4 ^ (1 / α) + D / Real.log 2 ^ (1 / α) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hT : 1 ≤ (2 : ℝ) ^ (1 / β) := Real.one_le_rpow one_le_two (by positivity)
  have hCdef : subWeibullVarConst α = 2 ^ (1 / β) * C₀ := rfl
  have hcdef : subWeibullVarSigmaConst = 2 * c₀ := rfl
  set g : ℝ → ℝ := fun ε => 2 * c₀ * √p * √σ2 + 2 ^ (1 / β) * C₀ * L * (K₀ + ε) * p ^ (1 / β)
    with hg
  have hgc : ContinuousAt g 0 := by
    rw [hg]
    fun_prop
  -- the bound for `p ≥ 2` and admissible `K`
  have hmain : ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 2 ≤ q →
      (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ q) ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (c₀ * √q * √σ2 + C₀ * L * (K₀ + ε) * q ^ (1 / β)) := by
    intro ε hε q hq
    set K := K₀ + ε with hKdef
    have hK : 0 < K := by positivity
    have hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K := by
      intro i
      refine (lt_ofReal_toReal_add (hfin i) hε).trans_le (ENNReal.ofReal_le_ofReal ?_)
      have : (orliczNorm (psiExp α) (X i) μ).toReal ≤ K₀ :=
        le_ciSup (f := fun i => (orliczNorm (psiExp α) (X i) μ).toReal)
          (Finite.bddAbove_range _) i
      linarith
    obtain ⟨hKτ, hnτ⟩ := truncation_level_admissible hα hK hn
    refine (lpNorm_sum_le_of_variance hα hXm hind hmean hK hk hKτ hnτ le_rfl hq).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hτ : K * (4 * Real.log (n + 1)) ^ (1 / α) = 4 ^ (1 / α) * L * K := by
      rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
      ring
    rw [hτ]
    have hKL : D * K ≤ D / Real.log 2 ^ (1 / α) * L * K := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
      have := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ D * K)
      linarith
    have hq1 : 0 ≤ q ^ (1 / β) := by positivity
    have : 65 * (4 ^ (1 / α) * L * K) + D * K ≤ C₀ * L * K := by
      rw [hC₀]
      nlinarith
    nlinarith
  have hε : ∀ ε : ℝ, 0 < ε → (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (g ε) := by
    intro ε hε
    have hKε : 0 ≤ C₀ * L * (K₀ + ε) := by positivity
    by_cases hp2 : 2 ≤ p
    · refine (hmain ε hε p hp2).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [hg]
      have h1 : c₀ * √p * √σ2 ≤ 2 * c₀ * √p * √σ2 := by
        have : 0 ≤ c₀ * √p * √σ2 := by positivity
        linarith
      have h2 : C₀ * L * (K₀ + ε) * p ^ (1 / β) ≤
          2 ^ (1 / β) * C₀ * L * (K₀ + ε) * p ^ (1 / β) := by
        have := mul_le_mul_of_nonneg_right hT
          (by positivity : 0 ≤ C₀ * L * (K₀ + ε) * p ^ (1 / β))
        linarith
      linarith
    · rw [not_le] at hp2
      refine (lintegral_rpow_rpow_inv_mono hS hp0 hp2.le).trans
        ((hmain ε hε 2 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      simp only [hg]
      have hsp : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have hs2 : √(2 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hpβ : 1 ≤ p ^ (1 / β) := Real.one_le_rpow hp (by positivity)
      have h1 : c₀ * √2 * √σ2 ≤ 2 * c₀ * √p * √σ2 := by
        have h3 : √2 ≤ 2 * √p := by linarith
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c₀ * √σ2)
        linarith
      have h2 : C₀ * L * (K₀ + ε) * 2 ^ (1 / β) ≤
          2 ^ (1 / β) * C₀ * L * (K₀ + ε) * p ^ (1 / β) := by
        have := mul_le_mul_of_nonneg_left hpβ
          (by positivity : 0 ≤ 2 ^ (1 / β) * C₀ * L * (K₀ + ε))
        linarith
      linarith
  refine (le_ofReal_of_forall_pos hgc hε).trans_eq ?_
  congr 1
  simp only [hg, add_zero, hCdef, hcdef]

end Main

section Corollaries

/-! The hypotheses of the three corollaries below (other than the discharged moment inequality)
are those of the `_of_varianceMomentBound` versions in
`EmpiricalProcess.Literature.SubWeibullVariance` and
`EmpiricalProcess.Literature.SubWeibullApplications`, whose non-vacuity examples
apply here as well. -/

variable {α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorems 3.2 and 3.3** (p. 1398) without the moment hypothesis, with `α* = min {α, 1}`:
for independent mean-zero `Xᵢ` with `‖Xᵢ‖_{ψ_α} < ∞` and `σ = (∑ E Xᵢ²) ^ (1 / 2) > 0`,
`‖∑ Xᵢ‖_{Ψ_{α*, L}} ≤ 2e c₁ σ` with
`L = 4 ^ (1 / α*) C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} / (2 c₁ σ)`, where
`c₁ = subWeibullVarSigmaConst` and `C = subWeibullVarConst α` are this library's constants (in
place of the paper's `√6` and `C_α`). This is `orliczNorm_psiGBO_sum_le_of_varianceMomentBound`
with the moment inequality discharged by `subWeibullVarianceMomentBound_const`. -/
theorem orliczNorm_psiGBO_sum_le_subWeibullVarConst (hα : 0 < α) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤)
    (hσ : 0 < √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :
    orliczNorm (psiGBO (min α 1) (4 ^ (1 / min α 1) * subWeibullVarConst α *
        Real.log (n + 1) ^ (1 / α) * (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) /
          (2 * subWeibullVarSigmaConst * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ))))
      (fun ω => ∑ i, X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * subWeibullVarSigmaConst *
        √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :=
  orliczNorm_psiGBO_sum_le_of_varianceMomentBound hα subWeibullVarSigmaConst_pos
    (subWeibullVarConst_pos hα).le (subWeibullVarianceMomentBound_const α) hXm hind hmean hfin
    hσ

/-- **Theorem 3.4** (p. 1399) without the moment hypothesis. Let `X₁, …, Xₙ` be independent
mean-zero random vectors in `ℝ^q` (`n, q ≥ 1`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K` and let
`Γ ≥ max_j n⁻¹ ∑ᵢ E Xᵢ(j)²`. For every real `t`, with `s = t + log q` and `α* = min {α, 1}`,
`P(max_j |n⁻¹ ∑ᵢ Xᵢ(j)| ≥ e c₁ √(Γ s / n) + e C K (log (n + 1)) ^ (1 / α) s ^ (1 / α*) / n)`
`≤ e · e^{-t}`, with this library's `c₁ = subWeibullVarSigmaConst` and
`C = subWeibullVarConst α` in place of the paper's `√6` and `C_α`. -/
theorem meas_exists_abs_avg_ge_le_subWeibullVarConst (hα : 0 < α) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) {X : Fin n → Ω → Fin q → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Γ : ℝ} (hΓ : ∀ j, (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / n ≤ Γ) (t : ℝ) :
    μ {ω | ∃ j, Real.exp 1 * subWeibullVarSigmaConst * √(Γ * (t + Real.log q) / n) +
        Real.exp 1 * subWeibullVarConst α * K * Real.log (n + 1) ^ (1 / α) *
          (t + Real.log q) ^ (1 / min α 1) / n ≤
        |(∑ i, X i ω j) / n|} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) :=
  meas_exists_abs_avg_ge_le_of_varianceMomentBound hα subWeibullVarSigmaConst_pos.le
    (subWeibullVarConst_pos hα) (subWeibullVarianceMomentBound_const α) hn hq hXm hind hmean hK
    hKX hΓ t

/-- **Theorem 4.1** (p. 1404) without the moment hypothesis. Let `X₁, …, Xₙ` be independent
random vectors in `ℝ^p` (`n, p ≥ 1`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K` (`0 < α ≤ 2`, `K > 0`) and
`A² ≥ n⁻¹ ∑ᵢ Var(Xᵢ(j) Xᵢ(k))` for all `j, k`. For every real `t`, with `s = t + log (p²)`,
with probability at least `1 - e · e^{-t}`,
`max_{j,k} |n⁻¹ ∑ᵢ (Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k))| <
e c₁ √(A² s / n) + e C c_{α/2} K² (log (n + 1)) ^ (2 / α) s ^ (2 / α) / n`,
with this library's `c₁ = subWeibullVarSigmaConst`, `C = subWeibullVarConst (α / 2)` and
`c_β = psiExpCenterConst β`. -/
theorem meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst (hα : 0 < α) (hα2 : α ≤ 2)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) {A2 : ℝ}
    (hA : ∀ j k, (∑ i, ∫ ω, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ) ^ 2 ∂μ) / n ≤
      A2) (t : ℝ) :
    μ {ω | ∃ j k, Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
        Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K ^ 2 *
          Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n ≤
        |(∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ)) / n|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) :=
  meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound hα hα2 subWeibullVarSigmaConst_pos.le
    (subWeibullVarConst_pos (by positivity)) (subWeibullVarianceMomentBound_const (α / 2)) hn hp
    hXm hind hK hKX hA t

end Corollaries

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`. -/
private noncomputable abbrev coinFair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`. -/
private noncomputable def signFair (b : Bool) : ℝ := if b then 1 else -1

private theorem sq_signFair (b : Bool) : signFair b ^ 2 = 1 := by
  cases b <;> simp [signFair]

private theorem orliczNorm_psiExp_signFair_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) signFair coinFair < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  have h1 : ∀ b : Bool, |signFair b| = 1 := fun b => by cases b <;> simp [signFair]
  simp only [h1, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

/-- Non-vacuity of `subWeibullVarianceMomentBound_const`: for one Rademacher variable
(`n = 1`, variance `1`) and every `α > 0`, `p ≥ 1`, the moment inequality gives
`‖ε‖_p ≤ c₁ √p + C (log 2) ^ (1 / α) ‖ε‖_{ψ_α} p ^ (1 / α*)` (the left side is `1`). -/
example {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ _i : Fin 1, signFair ω| ^ p) ∂coinFair) ^ (1 / p) ≤
      ENNReal.ofReal (subWeibullVarSigmaConst * √p * √(∑ _i : Fin 1,
        ∫ ω, signFair ω ^ 2 ∂coinFair) + subWeibullVarConst α * Real.log ((1 : ℕ) + 1) ^ (1 / α) *
          (⨆ _i : Fin 1, (orliczNorm (psiExp α) signFair coinFair).toReal) *
            p ^ (1 / min α 1)) :=
  subWeibullVarianceMomentBound_const α hα coinFair 1 (fun _ => signFair)
    (fun _ => measurable_of_finite _) iIndepFun.of_subsingleton
    (fun _ => by rw [coinFair, integral_bernoulliMeasure]; norm_num [signFair])
    (fun _ => orliczNorm_psiExp_signFair_lt_top hα) p hp

/-- The variance in the non-vacuity example is `1`, so the Gaussian term there is
`c₁ √p > 0`. -/
example : ∑ _i : Fin 1, ∫ ω, signFair ω ^ 2 ∂coinFair = 1 := by
  simp [sq_signFair]

end Example

end EmpiricalProcess
