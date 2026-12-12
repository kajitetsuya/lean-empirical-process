/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullVarianceMoments
import EmpiricalProcess.Literature.SubWeibullLassoPolynomial

/-!
# The variance moment inequality with the Gaussian constant `√6`, and the paper's constants

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

The explicit constants of Theorems 3.2–3.4 (`2e√6`, `7`), Theorem 4.1 (`7`) and display (E.3)
with Theorem 4.5 (`7√2`, `84√2`) all rest on the Gaussian constant `√6` of the moment
inequalities (D.3) and (D.6) (pp. 1442–1443): for independent mean-zero `X₁, …, Xₙ` with
`‖Xᵢ‖_{ψ_α} < ∞`, `p ≥ 1` and `α* = min {α, 1}`,
`‖∑ Xᵢ‖_p ≤ √(6p) (∑ E Xᵢ²) ^ (1 / 2) + C(α) (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)`,
which in turn comes from Bernstein's moment inequality for bounded summands (Proposition D.1,
p. 1439). This file proves Proposition D.1 as stated, the moment inequality with `√6` for every
`α > 0` (`SubWeibullVarianceMomentBound α √6 C(α)`), and the paper's displays with these
constants.

## Main results

* `meas_le_abs_sum_sub_integral_le_of_abs_le`: Bernstein's tail bound for independent `Zᵢ` with
  `|Zᵢ| ≤ U` and `∑ E Zᵢ² ≤ s²`: `P(|∑ (Zᵢ - E Zᵢ)| ≥ x) ≤ 2 e^{-x² / (3s²)} + 2 e^{-x / (2U)}`.
* `lpNorm_sum_sub_integral_le_of_abs_le`: for `p ≥ 2`,
  `‖∑ (Zᵢ - E Zᵢ)‖_p ≤ √6 √p (∑ E Zᵢ²) ^ (1 / 2) + 4√2 p U`.
* `lpNorm_sum_le_of_abs_le`: **Proposition D.1** as printed, for mean-zero `Zᵢ` and `p ≥ 1`,
  `‖∑ Zᵢ‖_p ≤ √(6p) (∑ E Zᵢ²) ^ (1 / 2) + 10 p U`.
* `subWeibullVarianceMomentBound_sqrt_six`: `SubWeibullVarianceMomentBound α √6 C(α)` for every
  `α`, with `C(α) = subWeibullVarSqrtSixConst α`.
* `orliczNorm_psiGBO_sum_le_two_mul_exp_sqrt_six`: **Theorems 3.2 and 3.3** with `2e√6`.
* `meas_exists_abs_avg_ge_le_seven`: **Theorem 3.4** with `7` and `1 - 3e^{-t}`.
* `meas_exists_abs_avg_mul_sub_ge_le_seven`: **Theorem 4.1** with `7` and `1 - 3e^{-t}`.
* `meas_exists_abs_avg_mul_ge_le_paper`: **display (E.3)** with `7√2` and `1 - 3 (np)⁻¹`, for
  `γ ≤ 1`.
* `meas_exists_lasso_error_gt_le_paper`: **Theorem 4.5** (`γ ≤ 1`) with the gradient level
  (4.31) and the error constant `84√2 = 12 · 7√2`.

## Implementation notes

* Bernstein's tail bound is proved from `e^x ≤ 1 + x + (3/4) x²` for `0 ≤ x ≤ 1` (the remainder
  bound for the exponential series, applied to `x = λ|Zᵢ|`) and a Chernoff bound; the paper cites
  Bernstein's inequality `P(|S| ≥ t) ≤ 2 exp(-t² / (2σ² + 2Ut/3))`. The Gaussian part then has root
  `(2e) ^ (1 / p) √(3p / e) s ≤ √6 √p s` for `p ≥ 2`, with equality of the constants at `p = 2`; for
  `1 ≤ p < 2` the bound `‖∑ Zᵢ‖_p ≤ ‖∑ Zᵢ‖₂ = (∑ E Zᵢ²) ^ (1 / 2)` is used (the paper's proof of
  Proposition D.1 treats `p ≥ 2` only). So the value `√6` of the paper is correct. In the paper's
  proof of Proposition D.1, the bound on `II ^ (1 / p)` (p. 1441) carries the factor `e` in the
  numerator of `2eU(1 + δ) / (3δ)`, where the computation gives `e` in the denominator; the printed
  bound is larger, so the conclusion `10 p U` is unaffected.
* For the moment inequality the truncation level is `ρ = K (4 log (n + 1)) ^ (1 / α)`,
  `K > max_i ‖Xᵢ‖_{ψ_α}`, not the paper's `8 E max_i |Xᵢ|`. The centered remainders
  `(Xᵢ - trunc_ρ Xᵢ) - E(·)` have `ψ_α` norms at most `D_α K` and variances summing to at most
  `2 c_α K²`, so `subWeibullVarianceMomentBound_const` (whose Gaussian constant is not `√6`)
  bounds their sum by a multiple of `K (log (n + 1)) ^ (1 / α) p ^ (1 / α*)`. The paper uses the
  Hoffmann-Jørgensen inequality and Talagrand's inequality for this part; those are not
  formalized. The constant `C(α)` is this library's and is explicit but not optimized.
* Theorem 4.5 here keeps this library's restricted strong convexity condition (the analogue of
  (4.30) via `RIPₙ(min (2s) p)`, see `meas_exists_lasso_error_gt_le`), not the paper's
  `54 min_s (Ξ_s + 32 k Ξ_s / s)`; and `γ ≤ 1` is assumed, as in
  `meas_exists_abs_avg_mul_ge_le`. The constants `14` of Theorem 4.3, `14√2`, `27`, `54` of
  Theorem 4.4 and Theorem 4.5 under the paper's (4.30) (at some `s ≥ 2`) are in
  `EmpiricalProcess.Literature.SubWeibullRSCPaper`.
* Non-vacuity: Rademacher examples for Proposition D.1, the moment inequality and Theorem 3.4,
  and, for the Lasso theorems (the paper form here, `meas_exists_lasso_error_gt_le`,
  `meas_exists_lasso_error_gt_le_of_pos` and `meas_exists_lasso_error_gt_le_of_moment`), examples
  with `t₂ = 3`, for every `n ≥ 2` satisfying the sample-size condition (such `n` exist,
  `exists_rademacherLassoGramBoundAt_le`), in which the probability bound is below `1`; positivity
  of the exceptional event is argued, not proved (see the section note).
* The final display of Theorem 4.5 is false for `1 < γ < 2` under the full hypotheses including
  (4.30) (`LassoSpikeExample.not_lassoFinalDisplay` in
  `EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`). Not settled here: whether the final
  display of Theorem 4.6 holds for `α > 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section Bernstein

/-- `e^x - 1 - x ≤ (3 / 4) x²` for `0 ≤ x ≤ 1`. -/
theorem exp_sub_one_sub_le_three_quarters_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound' h0 h1 (n := 2) two_pos
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι]

/-- The exponential remainder of bounded variables: if `|Zᵢ| ≤ U` and `0 ≤ λ ≤ 1 / U`, then
`∑ᵢ E(e^{λ|Zᵢ|} - 1 - λ|Zᵢ|) ≤ (3 / 4) λ² ∑ᵢ E Zᵢ²`. -/
theorem sum_lintegral_exp_sub_le_of_abs_le {Z : ι → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) μ)
    {U l : ℝ} (hU : ∀ i ω, |Z i ω| ≤ U) (hl : 0 ≤ l) (hlU : l * U ≤ 1) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ ≤
      ENNReal.ofReal (3 / 4 * l ^ 2 * ∑ i, ∫ ω, Z i ω ^ 2 ∂μ) := by
  have hint : ∀ i, Integrable (fun ω => Z i ω ^ 2) μ := fun i =>
    (integrable_const (U ^ 2)).mono' ((hZ i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hU i ω) 2)
  have hterm : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ ≤
      ENNReal.ofReal (3 / 4 * l ^ 2 * ∫ ω, Z i ω ^ 2 ∂μ) := by
    intro i
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (3 / 4 * l ^ 2 * Z i ω ^ 2) ∂μ := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ l * |Z i ω| := mul_nonneg hl (abs_nonneg _)
          have h1 : l * |Z i ω| ≤ 1 := (mul_le_mul_of_nonneg_left (hU i ω) hl).trans hlU
          have := exp_sub_one_sub_le_three_quarters_sq h0 h1
          rw [mul_pow, sq_abs] at this
          linarith
      _ = ENNReal.ofReal (∫ ω, 3 / 4 * l ^ 2 * Z i ω ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((hint i).const_mul _)
            (ae_of_all _ fun ω => by positivity)).symm
      _ = _ := by rw [integral_const_mul]
  calc _ ≤ ∑ i, ENNReal.ofReal (3 / 4 * l ^ 2 * ∫ ω, Z i ω ^ 2 ∂μ) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
          have : 0 ≤ ∫ ω, Z i ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg (Z i ω)
          positivity, Finset.mul_sum]

/-- **Bernstein's tail bound for bounded summands**: for independent `Zᵢ` with `|Zᵢ| ≤ U`,
`U > 0`, `s > 0` and `∑ᵢ E Zᵢ² ≤ s²`, for every `x ≥ 0`,
`P(|∑ᵢ (Zᵢ - E Zᵢ)| ≥ x) ≤ 2 e^{-x² / (3 s²)} + 2 e^{-x / (2U)}`. -/
theorem meas_le_abs_sum_sub_integral_le_of_abs_le {Z : ι → Ω → ℝ} (hind : iIndepFun Z μ)
    (hZ : ∀ i, Measurable (Z i)) {U s : ℝ} (hU0 : 0 < U) (hU : ∀ i ω, |Z i ω| ≤ U)
    (hs : 0 < s) (hs2 : ∑ i, ∫ ω, Z i ω ^ 2 ∂μ ≤ s ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    μ {ω | x ≤ |∑ i, (Z i ω - μ[Z i])|} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (3 * s ^ 2)) * x ^ (2 : ℝ)) +
        2 * Real.exp (-(1 / (2 * U)) * x ^ (1 : ℝ))) := by
  have hZ1 : ∀ i, Integrable (Z i) μ := fun i =>
    (integrable_const U).mono' (hZ i).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hU i ω)
  have hσ0 : 0 ≤ ∑ i, ∫ ω, Z i ω ^ 2 ∂μ :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have key : ∀ l : ℝ, 0 ≤ l → l * U ≤ 1 →
      μ {ω | x ≤ |∑ i, (Z i ω - μ[Z i])|} ≤
        ENNReal.ofReal (2 * Real.exp (-l * x + 3 / 4 * l ^ 2 * s ^ 2)) := by
    intro l hl hlU
    refine (measure_le_abs_sum_sub_integral_le_exp hind (fun i => (hZ i).aemeasurable) hZ1 hl
      (by positivity) ((sum_lintegral_exp_sub_le_of_abs_le (fun i => (hZ i).aemeasurable) hU
        hl hlU).trans (ENNReal.ofReal_le_ofReal ?_)) x)
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  rw [Real.rpow_two, Real.rpow_one]
  have hA : 0 ≤ 2 * Real.exp (-(1 / (3 * s ^ 2)) * x ^ 2) := by positivity
  have hB : 0 ≤ 2 * Real.exp (-(1 / (2 * U)) * x) := by positivity
  by_cases hxs : x ≤ 3 * s ^ 2 / (2 * U)
  · set l := 2 * x / (3 * s ^ 2) with hl
    have hl0 : 0 ≤ l := by positivity
    have hlU : l * U ≤ 1 := by
      rw [hl, div_mul_eq_mul_div, div_le_one (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hxs
      linarith
    refine (key l hl0 hlU).trans (ENNReal.ofReal_le_ofReal ?_)
    have : -l * x + 3 / 4 * l ^ 2 * s ^ 2 = -(1 / (3 * s ^ 2)) * x ^ 2 := by
      rw [hl]
      field_simp
      ring
    rw [this]
    linarith
  · rw [not_le] at hxs
    have hlU : 1 / U * U ≤ 1 := by rw [one_div_mul_cancel hU0.ne']
    refine (key (1 / U) (by positivity) hlU).trans (ENNReal.ofReal_le_ofReal ?_)
    have : -(1 / U) * x + 3 / 4 * (1 / U) ^ 2 * s ^ 2 ≤ -(1 / (2 * U)) * x := by
      rw [div_lt_iff₀ (by positivity)] at hxs
      have e : -(1 / U) * x + 3 / 4 * (1 / U) ^ 2 * s ^ 2 - -(1 / (2 * U)) * x =
          (3 * s ^ 2 - 2 * x * U) / (4 * U ^ 2) := by
        field_simp
        ring
      have : (3 * s ^ 2 - 2 * x * U) / (4 * U ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    have := Real.exp_le_exp.2 this
    linarith

/-- The layer-cake integration of `meas_le_abs_sum_sub_integral_le_of_abs_le`: for `p ≥ 2`,
`E|∑ᵢ (Zᵢ - E Zᵢ)| ^ p ≤ 2e (3 p s² / e) ^ (p / 2) + 2e (4 p U / e) ^ p`. -/
theorem lintegral_abs_sum_sub_integral_rpow_le_of_abs_le {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i)) {U s : ℝ} (hU0 : 0 < U)
    (hU : ∀ i ω, |Z i ω| ≤ U) (hs : 0 < s) (hs2 : ∑ i, ∫ ω, Z i ω ^ 2 ∂μ ≤ s ^ 2) {p : ℝ}
    (hp : 2 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, (Z i ω - μ[Z i])| ^ p) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * (3 * p * s ^ 2 / Real.exp 1) ^ (p / 2)) +
        ENNReal.ofReal (2 * Real.exp 1 * (4 * p * U / Real.exp 1) ^ p) := by
  have hp0 : 0 < p := by linarith
  set b₁ : ℝ := 1 / (3 * s ^ 2) with hb₁
  set b₂ : ℝ := 1 / (2 * U) with hb₂
  have hb₁0 : 0 < b₁ := by positivity
  have hb₂0 : 0 < b₂ := by positivity
  have hSm : Measurable fun ω => |∑ i, (Z i ω - μ[Z i])| :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => (hZ i).sub_const _)
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) with hw
  have hwm : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ))) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ fun ω => abs_nonneg _)
    hSm.aemeasurable hp0]
  have hstep : ∫⁻ t in Ioi 0, μ {ω | t ≤ |∑ i, (Z i ω - μ[Z i])|} * w t ≤
      ∫⁻ t in Ioi 0, (ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ))) * w t +
        ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have h := meas_le_abs_sum_sub_integral_le_of_abs_le hind hZ hU0 hU hs hs2 (le_of_lt ht)
    rw [← hb₁, ← hb₂] at h
    calc μ {ω | t ≤ |∑ i, (Z i ω - μ[Z i])|} * w t
        ≤ ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ)) +
            2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t ≤ |∑ i, (Z i ω - μ[Z i])|} * w t
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, (ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ))) *
          w t + ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t) := by gcongr
    _ = ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ))) * w t) +
        ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) * w t) := by
        rw [lintegral_add_left hm1, mul_add]
    _ ≤ ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / 2) / (Real.exp 1 * b₁)) ^ (p / 2))) +
        ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / 1) / (Real.exp 1 * b₂)) ^ (p / 1))) := by
        gcongr
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb₁0 two_pos hp
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb₂0 one_pos
            (by linarith)
    _ = _ := by
        have e1 : 2 * (p / 2) / (Real.exp 1 * b₁) = 3 * p * s ^ 2 / Real.exp 1 := by
          rw [hb₁]
          field_simp
        have e2 : 2 * (p / 1) / (Real.exp 1 * b₂) = 4 * p * U / Real.exp 1 := by
          rw [hb₂]
          field_simp
          ring
        rw [e1, e2, div_one, ← mul_assoc, ← mul_assoc]

/-- **Bernstein's moment inequality for bounded summands**, `p ≥ 2`, `s, U > 0`:
`‖∑ᵢ (Zᵢ - E Zᵢ)‖_p ≤ √6 √p s + 4√2 p U` when `|Zᵢ| ≤ U` and `∑ᵢ E Zᵢ² ≤ s²`. -/
theorem lpNorm_sum_sub_integral_le_of_abs_le_of_pos {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i)) {U s : ℝ} (hU0 : 0 < U)
    (hU : ∀ i ω, |Z i ω| ≤ U) (hs : 0 < s) (hs2 : ∑ i, ∫ ω, Z i ω ^ 2 ∂μ ≤ s ^ 2) {p : ℝ}
    (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, (Z i ω - μ[Z i])| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (√6 * √p * s + 4 * √2 * p * U) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 / p ≤ 1 := (div_le_one hp0).2 (by linarith)
  have hmom := lintegral_abs_sum_sub_integral_rpow_le_of_abs_le hind hZ hU0 hU hs hs2 hp
  have he := Real.exp_pos 1
  set a := 2 * Real.exp 1 * (3 * p * s ^ 2 / Real.exp 1) ^ (p / 2) with ha
  set b := 2 * Real.exp 1 * (4 * p * U / Real.exp 1) ^ p with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h2e : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 * Real.exp 1) ^ (1 / p) ≤ √(2 * Real.exp 1) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h2e
      ((div_le_div_iff_of_pos_left one_pos hp0 two_pos).2 hp)
  have ra : a ^ (1 / p) ≤ √6 * √p * s := by
    rw [ha, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
    have : 0 ≤ √(3 * p * s ^ 2 / Real.exp 1) := Real.sqrt_nonneg _
    calc (2 * Real.exp 1) ^ (1 / p) * √(3 * p * s ^ 2 / Real.exp 1)
        ≤ √(2 * Real.exp 1) * √(3 * p * s ^ 2 / Real.exp 1) :=
          mul_le_mul_of_nonneg_right h2 this
      _ = √(6 * p * s ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, Real.sqrt_mul (by norm_num)]
  have rb : b ^ (1 / p) ≤ 4 * √2 * p * U := by
    rw [hb, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    have : 0 ≤ 4 * p * U / Real.exp 1 := by positivity
    have hse : √(2 * Real.exp 1) / Real.exp 1 ≤ √2 := by
      rw [div_le_iff₀ he, Real.sqrt_mul zero_le_two]
      have h1 : 1 ≤ √(Real.exp 1) :=
        Real.one_le_sqrt.2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have h3 : √(Real.exp 1) * √(Real.exp 1) = Real.exp 1 := Real.mul_self_sqrt he.le
      have h4 : 0 ≤ √2 := Real.sqrt_nonneg 2
      have h5 : √(Real.exp 1) ≤ Real.exp 1 := by
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (Real.exp 1))
        rw [mul_one, h3] at this
        exact this
      exact mul_le_mul_of_nonneg_left h5 h4
    calc (2 * Real.exp 1) ^ (1 / p) * (4 * p * U / Real.exp 1)
        ≤ √(2 * Real.exp 1) * (4 * p * U / Real.exp 1) :=
          mul_le_mul_of_nonneg_right h2 this
      _ = √(2 * Real.exp 1) / Real.exp 1 * (4 * p * U) := by ring
      _ ≤ √2 * (4 * p * U) := mul_le_mul_of_nonneg_right hse (by positivity)
      _ = _ := by ring
  calc (∫⁻ ω, ENNReal.ofReal (|∑ i, (Z i ω - μ[Z i])| ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal a + ENNReal.ofReal b) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hmom (by positivity)
    _ ≤ ENNReal.ofReal a ^ (1 / p) + ENNReal.ofReal b ^ (1 / p) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hq
    _ = ENNReal.ofReal (a ^ (1 / p) + b ^ (1 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha0 (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hb0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_add ra rb)

/-- **Bernstein's moment inequality for bounded summands**, `p ≥ 2`: for independent `Zᵢ` with
`|Zᵢ| ≤ U`, `‖∑ᵢ (Zᵢ - E Zᵢ)‖_p ≤ √6 √p (∑ᵢ E Zᵢ²) ^ (1 / 2) + 4√2 p U`. -/
theorem lpNorm_sum_sub_integral_le_of_abs_le {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, Measurable (Z i)) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ i ω, |Z i ω| ≤ U) {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, (Z i ω - μ[Z i])| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (√6 * √p * √(∑ i, ∫ ω, Z i ω ^ 2 ∂μ) + 4 * √2 * p * U) := by
  set σ2 := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ with hσ2
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  set g : ℝ → ℝ := fun ε => √6 * √p * √(σ2 + ε) + 4 * √2 * p * (U + ε) with hg
  have hgc : ContinuousAt g 0 := by
    rw [hg]
    fun_prop
  have h := le_ofReal_of_forall_pos hgc fun ε hε => by
    refine lpNorm_sum_sub_integral_le_of_abs_le_of_pos hind hZ (by positivity)
      (fun i ω => (hU i ω).trans (by linarith)) (Real.sqrt_pos.2 (by positivity)) ?_ hp
    rw [Real.sq_sqrt (by positivity)]
    linarith
  simpa [hg] using h

/-- For independent mean-zero square-integrable `Xᵢ`, `‖∑ Xᵢ‖₂ = (∑ E Xᵢ²) ^ (1 / 2)`. -/
theorem lintegral_abs_sum_rpow_two_eq {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (h2 : ∀ i, MemLp (X i) 2 μ) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ (2 : ℝ)) ∂μ) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (√(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have hS2 : MemLp (∑ i, X i) 2 μ := memLp_finsetSum' _ fun i _ => h2 i
  have hSm : AEMeasurable (∑ i, X i) μ :=
    Finset.aemeasurable_sum _ fun i _ => (hXm i).aemeasurable
  have hSmean : μ[∑ i, X i] = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
    simp [hmean]
  have hvar : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => h2 i) fun i _ j _ hij => hind.indepFun hij
  rw [variance_of_integral_eq_zero hSm hSmean] at hvar
  simp_rw [variance_of_integral_eq_zero (hXm _).aemeasurable (hmean _)] at hvar
  have hpt : ∀ ω, ENNReal.ofReal (|∑ i, X i ω| ^ (2 : ℝ)) =
      ENNReal.ofReal ((∑ i, X i) ω ^ 2) := by
    intro ω
    rw [Real.rpow_two, sq_abs, Finset.sum_apply]
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hS2.integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _), hvar,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
      sq_nonneg _) (by norm_num), Real.sqrt_eq_rpow]

/-- **Proposition D.1** (p. 1439), Bernstein's moment inequality for bounded variables: for
independent mean-zero `Z₁, …, Zₙ` with `|Zᵢ| ≤ U` and every `p ≥ 1`,
`‖∑ Zᵢ‖_p ≤ √(6p) (∑ E Zᵢ²) ^ (1 / 2) + 10 p U`. -/
theorem lpNorm_sum_le_of_abs_le {Z : ι → Ω → ℝ} (hind : iIndepFun Z μ)
    (hZ : ∀ i, Measurable (Z i)) (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ i ω, |Z i ω| ≤ U) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, Z i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (√(6 * p) * √(∑ i, ∫ ω, Z i ω ^ 2 ∂μ) + 10 * p * U) := by
  have hp0 : 0 < p := by linarith
  have hσ0 : 0 ≤ √(∑ i, ∫ ω, Z i ω ^ 2 ∂μ) := Real.sqrt_nonneg _
  by_cases hp2 : 2 ≤ p
  · have h := lpNorm_sum_sub_integral_le_of_abs_le hind hZ hU0 hU hp2
    simp only [hmean, sub_zero] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_mul (by norm_num)]
    have : 4 * √2 ≤ 10 := by
      have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith
    have : 4 * √2 * p * U ≤ 10 * p * U := by
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ p * U)
      linarith
    linarith
  · rw [not_le] at hp2
    have h2 : ∀ i, MemLp (Z i) 2 μ := fun i =>
      MemLp.of_bound (hZ i).aestronglyMeasurable U
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hU i ω)
    refine (lintegral_rpow_rpow_inv_mono (Finset.measurable_sum _ fun i _ => hZ i).aemeasurable
      hp0 hp2.le).trans ?_
    rw [lintegral_abs_sum_rpow_two_eq hZ hind hmean h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ √(6 * p) := Real.one_le_sqrt.2 (by linarith)
    have := mul_le_mul_of_nonneg_right this hσ0
    have : 0 ≤ 10 * p * U := by positivity
    linarith

end Bernstein

section Main

/-- Minkowski's inequality for real functions: `‖f + g‖_p ≤ ‖f‖_p + ‖g‖_p`, `p ≥ 1`. -/
theorem lintegral_abs_add_rpow_rpow_inv_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|f ω + g ω| ^ p) ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ) ^ (1 / p) +
        (∫⁻ ω, ENNReal.ofReal (|g ω| ^ p) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal |f ω| with hF
  set G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal |g ω| with hG
  have hFm : AEMeasurable F μ := (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  have hGm : AEMeasurable G μ := (continuous_abs.measurable.comp_aemeasurable hg).ennreal_ofReal
  have e : ∀ (h : Ω → ℝ) ω, ENNReal.ofReal (|h ω| ^ p) = ENNReal.ofReal |h ω| ^ p :=
    fun h ω => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
  calc (∫⁻ ω, ENNReal.ofReal (|f ω + g ω| ^ p) ∂μ) ^ (1 / p)
      ≤ (∫⁻ ω, (F + G) ω ^ p ∂μ) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun ω => ?_) (by positivity)
        rw [e (fun ω => f ω + g ω) ω]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        simp only [Pi.add_apply, hF, hG]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le hFm hGm hp
    _ = _ := by simp only [hF, hG, e]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The tail part of a truncation: for `K > ‖X‖_{ψ_α}` and `ρ ≥ 0`,
`E(X - trunc_ρ X)² ≤ 2 c_α K² e^{-(ρ / K) ^ α / 2}` (`c_α = subWeibullSqConst α`). -/
theorem integral_sub_truncMul_sq_le {α K ρ : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEMeasurable X μ) (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal K)
    (hρ : 0 ≤ ρ) :
    ∫ ω, (X ω - truncMul 1 ρ (X ω)) ^ 2 ∂μ ≤
      2 * subWeibullSqConst α * K ^ 2 * Real.exp (-((ρ / K) ^ α / 2)) := by
  have hK : 0 < K := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hc := subWeibullSqConst_pos hα
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ,
      B = subWeibullSqConst α * K ^ 2 * Real.exp (-((ρ / K) ^ α / 2)) := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hpt : ∀ x : ℝ, (x - truncMul 1 ρ x) ^ 2 ≤ B * Real.exp ((|x| / K) ^ α) := by
    intro x
    unfold truncMul
    rw [one_mul]
    split_ifs with h
    · rw [sub_self, zero_pow two_ne_zero]
      positivity
    · rw [not_le] at h
      rw [sub_zero, hBdef]
      set u := (|x| / K) ^ α with hu
      have hρu : (ρ / K) ^ α ≤ u :=
        Real.rpow_le_rpow (div_nonneg hρ hK.le) (div_le_div_of_nonneg_right h.le hK.le) hα.le
      have h1 := sq_le_mul_exp_half_rpow hα (div_nonneg (abs_nonneg x) hK.le)
      rw [← hu] at h1
      have hx : x ^ 2 = K ^ 2 * (|x| / K) ^ 2 := by
        rw [div_pow, sq_abs]
        field_simp
      have he : Real.exp (u / 2) ≤ Real.exp (-((ρ / K) ^ α / 2)) * Real.exp u := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [hx]
      calc K ^ 2 * (|x| / K) ^ 2 ≤ K ^ 2 * (subWeibullSqConst α * Real.exp (u / 2)) := by
            gcongr
        _ ≤ K ^ 2 * (subWeibullSqConst α *
              (Real.exp (-((ρ / K) ^ α / 2)) * Real.exp u)) := by gcongr
        _ = _ := by ring
  have hint : Integrable (fun ω => (X ω - truncMul 1 ρ (X ω)) ^ 2) μ := by
    refine (integrable_sq_of_orliczNorm_psiExp_lt hα hXm hk).mono'
      ((hXm.sub ((measurable_truncMul 1 ρ).comp_aemeasurable hXm)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold truncMul
    rw [one_mul]
    split_ifs
    · rw [sub_self, zero_pow two_ne_zero]
      positivity
    · rw [sub_zero]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => sq_nonneg _)]
  calc ∫⁻ ω, ENNReal.ofReal ((X ω - truncMul 1 ρ (X ω)) ^ 2) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal B * ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (hpt _)
    _ = ENNReal.ofReal B * ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * 2 := by
        gcongr
        exact lintegral_exp_rpow_le_two hα hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hB, hBdef]
        congr 1
        ring

/-- `E(W - E W)² ≤ E W²`. -/
theorem integral_sub_integral_sq_le_integral_sq {W : Ω → ℝ} (hW : AEMeasurable W μ) :
    ∫ ω, (W ω - ∫ ω', W ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, W ω ^ 2 ∂μ := by
  have h := variance_le_expectation_sq hW.aestronglyMeasurable
  rw [variance_eq_integral hW] at h
  simpa only [Pi.pow_apply] using h

end Main

section SqrtSix

/-- The constant `C(α) = 4√2 · 4 ^ (1 / α) + c₁' √(2 c_α) / (log 2) ^ (1 / α) + C'(α) D_α` of
`subWeibullVarianceMomentBound_sqrt_six`, where `c₁' = subWeibullVarSigmaConst`,
`C'(α) = subWeibullVarConst α`, `c_α = subWeibullSqConst α` and `D_α = psiExpDomConst α`
(this library's constants; not optimized). -/
noncomputable def subWeibullVarSqrtSixConst (α : ℝ) : ℝ :=
  4 * √2 * 4 ^ (1 / α) +
    subWeibullVarSigmaConst * √(2 * subWeibullSqConst α) / Real.log 2 ^ (1 / α) +
    subWeibullVarConst α * psiExpDomConst α

theorem subWeibullVarSqrtSixConst_pos {α : ℝ} (hα : 0 < α) :
    0 < subWeibullVarSqrtSixConst α := by
  have := subWeibullVarConst_pos hα
  have := psiExpDomConst_pos hα
  have := subWeibullVarSigmaConst_pos
  have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (1 / α)
  unfold subWeibullVarSqrtSixConst
  positivity

/-- **The variance moment inequality with the paper's Gaussian constant `√6`** (displays (D.3)
and (D.6) in the proofs of Theorems 3.2 and 3.3 of Kuchibhotla and Chakrabortty 2022,
pp. 1441–1443), for every `α > 0`: `SubWeibullVarianceMomentBound α √6 C(α)` with
`C(α) = subWeibullVarSqrtSixConst α`. That is, for independent mean-zero `X₁, …, Xₙ` with
`‖Xᵢ‖_{ψ_α} < ∞`, every `p ≥ 1` and `α* = min {α, 1}`,
`‖∑ Xᵢ‖_p ≤ √6 √p (∑ E Xᵢ²) ^ (1 / 2) +
C(α) (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)`.

For `1 ≤ p < 2` the bound is `‖∑ Xᵢ‖_p ≤ ‖∑ Xᵢ‖₂ = (∑ E Xᵢ²) ^ (1 / 2)`. For `p ≥ 2`, as in
the paper, each `Xᵢ` is split at a level `ρ` into a bounded part, handled by Bernstein's moment
inequality (`lpNorm_sum_sub_integral_le_of_abs_le`, which gives the `√6`), and a remainder. The
truncation level is `ρ = K (4 log (n + 1)) ^ (1 / α)` with `K > max_i ‖Xᵢ‖_{ψ_α}` (the paper's
is `8 E max_i |Xᵢ|`), and the remainder is bounded by `subWeibullVarianceMomentBound_const`
applied to the centered remainders, whose variances sum to at most `2 c_α K²` (in place of the
paper's Hoffmann-Jørgensen and Talagrand inequalities). The constant `C(α)` is this
library's. -/
theorem subWeibullVarianceMomentBound_sqrt_six (α : ℝ) :
    SubWeibullVarianceMomentBound α √6 (subWeibullVarSqrtSixConst α) := by
  intro hα Ω _ μ _ n X hXm hind hmean hfin p hp
  have hp0 : 0 < p := by linarith
  have hS : AEMeasurable (fun ω => ∑ i, X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => hXm i).aemeasurable
  set σ2 := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hσ2def
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  set K₀ := ⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal with hK₀def
  have hK₀ : 0 ≤ K₀ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  set β := min α 1 with hβdef
  have hβ : 0 < β := lt_min hα one_pos
  have hβ1 : β ≤ 1 := min_le_right _ _
  set C := subWeibullVarSqrtSixConst α with hCdef
  have hC : 0 < C := subWeibullVarSqrtSixConst_pos hα
  set L := Real.log (n + 1) ^ (1 / α) with hLdef
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)) _
  have hpβ1 : 1 ≤ p ^ (1 / β) := Real.one_le_rpow hp (by positivity)
  -- `1 ≤ p < 2`
  by_cases hp2 : p < 2
  · have h2 : ∀ i, MemLp (X i) 2 μ := fun i =>
      (memLp_two_iff_integrable_sq (hXm i).aestronglyMeasurable).2
        (integrable_sq_of_orliczNorm_psiExp_lt hα (hXm i).aemeasurable
          (lt_ofReal_toReal_add (hfin i) one_pos))
    refine (lintegral_rpow_rpow_inv_mono hS hp0 hp2.le).trans ?_
    rw [lintegral_abs_sum_rpow_two_eq hXm hind hmean h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : 1 ≤ √6 * √p := by
      have a : 1 ≤ √6 := Real.one_le_sqrt.2 (by norm_num)
      have b : 1 ≤ √p := Real.one_le_sqrt.2 hp
      nlinarith
    have := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg σ2)
    have : 0 ≤ C * L * K₀ * p ^ (1 / β) := by positivity
    linarith
  rw [not_lt] at hp2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ω, ENNReal.ofReal (|∑ i : Fin 0, X i ω| ^ p) = 0 := by
      intro ω
      simp [Real.zero_rpow hp0.ne']
    rw [lintegral_congr h0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log two_pos (by linarith)
  have hl2 : 0 < Real.log 2 ^ (1 / α) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hL2 : Real.log 2 ^ (1 / α) ≤ L :=
    Real.rpow_le_rpow (Real.log_pos one_lt_two).le hlog2 (by positivity)
  set c₀ := subWeibullVarSigmaConst with hc₀
  have hc₀0 : 0 < c₀ := subWeibullVarSigmaConst_pos
  set C₀ := subWeibullVarConst α with hC₀
  have hC₀0 : 0 < C₀ := subWeibullVarConst_pos hα
  set D := psiExpDomConst α with hD
  have hD0 : 0 < D := psiExpDomConst_pos hα
  set cα := subWeibullSqConst α with hcα
  have hcα0 : 0 < cα := subWeibullSqConst_pos hα
  have hpβ : p ≤ p ^ (1 / β) := by
    conv_lhs => rw [← Real.rpow_one p]
    exact Real.rpow_le_rpow_of_exponent_le hp (by rw [le_div_iff₀ hβ]; linarith)
  have hspβ : √p ≤ p ^ (1 / β) := by
    have h := Real.sq_sqrt hp0.le
    have : 1 ≤ √p := Real.one_le_sqrt.2 hp
    nlinarith
  -- the bound for an admissible `K = K₀ + ε`
  have hmain : ∀ ε : ℝ, 0 < ε →
      (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (√6 * √p * √σ2 + C * L * (K₀ + ε) * p ^ (1 / β)) := by
    intro ε hε
    set K := K₀ + ε with hKdef
    have hK : 0 < K := by positivity
    have hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal K := by
      intro i
      refine (lt_ofReal_toReal_add (hfin i) hε).trans_le (ENNReal.ofReal_le_ofReal ?_)
      have : (orliczNorm (psiExp α) (X i) μ).toReal ≤ K₀ :=
        le_ciSup (f := fun i => (orliczNorm (psiExp α) (X i) μ).toReal)
          (Finite.bddAbove_range _) i
      linarith
    obtain ⟨hKρ, hnρ⟩ := truncation_level_admissible hα hK hn
    set ρ := K * (4 * Real.log (n + 1)) ^ (1 / α) with hρdef
    have hρ0 : 0 ≤ ρ := hK.le.trans hKρ
    have hρ : ρ = 4 ^ (1 / α) * L * K := by
      rw [hρdef, Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
      ring
    have hXi : ∀ i, Integrable (X i) μ := fun i =>
      integrable_of_orliczNorm_psiExp_lt hα (hXm i).aemeasurable (hk i)
    -- the bounded part `Zᵢ = trunc_ρ Xᵢ` and the remainder `Bᵢ`
    set Z : Fin n → Ω → ℝ := fun i ω => truncMul 1 ρ (X i ω) with hZdef
    have hZm : ∀ i, Measurable (Z i) := fun i => (measurable_truncMul 1 ρ).comp (hXm i)
    have hZb : ∀ i ω, |Z i ω| ≤ ρ := fun i ω => abs_truncMul_le hρ0 _
    have hZi : ∀ i, Integrable (Z i) μ := fun i =>
      (integrable_const ρ).mono' (hZm i).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hZb i ω)
    have hZind : iIndepFun Z μ :=
      hind.comp (fun _ x => truncMul 1 ρ x) (fun _ => measurable_truncMul 1 ρ)
    set B : Fin n → Ω → ℝ := fun i ω =>
      (X i ω - Z i ω) - ∫ ω', (X i ω' - Z i ω') ∂μ with hBdef
    have hBm : ∀ i, Measurable (B i) := fun i => ((hXm i).sub (hZm i)).sub_const _
    have hBind : iIndepFun B μ :=
      hind.comp (fun i x => (x - truncMul 1 ρ x) - ∫ ω', (X i ω' - Z i ω') ∂μ)
        (fun _ => (measurable_id.sub (measurable_truncMul 1 ρ)).sub_const _)
    have hBmean : ∀ i, ∫ ω, B i ω ∂μ = 0 := by
      intro i
      simp only [hBdef]
      have hW : Integrable (fun ω => X i ω - Z i ω) μ := (hXi i).sub (hZi i)
      rw [integral_sub hW (integrable_const _), integral_const]
      simp
    have hBnorm : ∀ i, orliczNorm (psiExp α) (B i) μ ≤ ENNReal.ofReal (D * K) := by
      intro i
      have h := orliczNorm_psiExp_sub_integral_le_of_abs_le hα (μ := μ)
        (Y := fun ω => X i ω - Z i ω) ((hXm i).sub (hZm i)).aemeasurable
        (hXm i).aemeasurable hK one_pos le_rfl (hk i).le (fun ω => by
          simp only [hZdef, truncMul, one_mul]
          split_ifs <;> simp)
      simpa only [one_mul, add_zero] using h
    have hBfin : ∀ i, orliczNorm (psiExp α) (B i) μ < ⊤ := fun i =>
      (hBnorm i).trans_lt ENNReal.ofReal_lt_top
    have hKB : (⨆ i, (orliczNorm (psiExp α) (B i) μ).toReal) ≤ D * K :=
      Real.iSup_le (fun i => ENNReal.toReal_le_of_le_ofReal (by positivity) (hBnorm i))
        (by positivity)
    have hσB : ∑ i, ∫ ω, B i ω ^ 2 ∂μ ≤ 2 * cα * K ^ 2 := by
      have h1 : ∀ i, ∫ ω, B i ω ^ 2 ∂μ ≤
          2 * cα * K ^ 2 * Real.exp (-((ρ / K) ^ α / 2)) := fun i =>
        (integral_sub_integral_sq_le_integral_sq ((hXm i).sub (hZm i)).aemeasurable).trans
          (integral_sub_truncMul_sq_le hα (hXm i).aemeasurable (hk i) hρ0)
      have hr : 0 ≤ (ρ / K) ^ α := by positivity
      have h2 : Real.exp (-((ρ / K) ^ α / 2)) ≤ Real.exp (-((ρ / K) ^ α / 4)) :=
        Real.exp_le_exp.2 (by linarith)
      calc ∑ i, ∫ ω, B i ω ^ 2 ∂μ ≤ ∑ _i : Fin n, 2 * cα * K ^ 2 *
            Real.exp (-((ρ / K) ^ α / 4)) :=
            Finset.sum_le_sum fun i _ => (h1 i).trans
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 2 * cα * K ^ 2 * (n * Real.exp (-((ρ / K) ^ α / 4))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ 2 * cα * K ^ 2 * 1 := mul_le_mul_of_nonneg_left hnρ (by positivity)
        _ = _ := mul_one _
    have hσZ : ∑ i, ∫ ω, Z i ω ^ 2 ∂μ ≤ σ2 := by
      refine Finset.sum_le_sum fun i _ => integral_mono ?_ ?_ fun ω => ?_
      · exact (integrable_const (ρ ^ 2)).mono' ((hZm i).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hZb i ω) 2)
      · exact integrable_sq_of_orliczNorm_psiExp_lt hα (hXm i).aemeasurable (hk i)
      · simp only [hZdef, truncMul, one_mul]
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]
          positivity
    -- the decomposition
    have hdec : ∀ ω, ∑ i, X i ω = ∑ i, (Z i ω - μ[Z i]) + ∑ i, B i ω := by
      intro ω
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hBdef]
      rw [integral_sub (hXi i) (hZi i), hmean i]
      ring
    have hA := lpNorm_sum_sub_integral_le_of_abs_le hZind hZm hρ0 hZb hp2
    have hBb := subWeibullVarianceMomentBound_const α hα μ n B hBm hBind hBmean hBfin p hp
    have hAm : AEMeasurable (fun ω => ∑ i, (Z i ω - μ[Z i])) μ :=
      (Finset.measurable_sum _ fun i _ => (hZm i).sub_const _).aemeasurable
    have hBsm : AEMeasurable (fun ω => ∑ i, B i ω) μ :=
      (Finset.measurable_sum _ fun i _ => hBm i).aemeasurable
    have hsplit := lintegral_abs_add_rpow_rpow_inv_le hAm hBsm hp
    simp_rw [← hdec] at hsplit
    have hKB0 : 0 ≤ ⨆ i, (orliczNorm (psiExp α) (B i) μ).toReal :=
      Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    refine hsplit.trans ((add_le_add hA hBb).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the arithmetic
    have t1 : √6 * √p * √(∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ √6 * √p * √σ2 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσZ) (by positivity)
    have hLK : 1 ≤ L / Real.log 2 ^ (1 / α) := (one_le_div hl2).2 hL2
    have t2 : 4 * √2 * p * ρ ≤ 4 * √2 * 4 ^ (1 / α) * L * K * p ^ (1 / β) := by
      rw [hρ]
      have := mul_le_mul_of_nonneg_left hpβ
        (by positivity : 0 ≤ 4 * √2 * 4 ^ (1 / α) * L * K)
      calc 4 * √2 * p * (4 ^ (1 / α) * L * K) = 4 * √2 * 4 ^ (1 / α) * L * K * p := by ring
        _ ≤ _ := this
    have hsB : √(∑ i, ∫ ω, B i ω ^ 2 ∂μ) ≤ √(2 * cα) * K := by
      rw [← Real.sqrt_sq hK.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have t3 : c₀ * √p * √(∑ i, ∫ ω, B i ω ^ 2 ∂μ) ≤
        c₀ * √(2 * cα) / Real.log 2 ^ (1 / α) * L * K * p ^ (1 / β) := by
      calc c₀ * √p * √(∑ i, ∫ ω, B i ω ^ 2 ∂μ) ≤ c₀ * √p * (√(2 * cα) * K) :=
            mul_le_mul_of_nonneg_left hsB (by positivity)
        _ ≤ c₀ * p ^ (1 / β) * (√(2 * cα) * K) := by gcongr
        _ = c₀ * √(2 * cα) * K * p ^ (1 / β) * 1 := by ring
        _ ≤ c₀ * √(2 * cα) * K * p ^ (1 / β) * (L / Real.log 2 ^ (1 / α)) :=
            mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = _ := by ring
    have t4 : C₀ * L * (⨆ i, (orliczNorm (psiExp α) (B i) μ).toReal) * p ^ (1 / β) ≤
        C₀ * D * L * K * p ^ (1 / β) := by
      have := mul_le_mul_of_nonneg_left hKB (by positivity : 0 ≤ C₀ * L * p ^ (1 / β))
      calc C₀ * L * (⨆ i, (orliczNorm (psiExp α) (B i) μ).toReal) * p ^ (1 / β)
          = C₀ * L * p ^ (1 / β) * (⨆ i, (orliczNorm (psiExp α) (B i) μ).toReal) := by ring
        _ ≤ C₀ * L * p ^ (1 / β) * (D * K) := this
        _ = _ := by ring
    have hCe : C * L * K * p ^ (1 / β) = 4 * √2 * 4 ^ (1 / α) * L * K * p ^ (1 / β) +
        c₀ * √(2 * cα) / Real.log 2 ^ (1 / α) * L * K * p ^ (1 / β) +
        C₀ * D * L * K * p ^ (1 / β) := by
      rw [hCdef, subWeibullVarSqrtSixConst]
      ring
    calc _ ≤ √6 * √p * √σ2 + 4 * √2 * 4 ^ (1 / α) * L * K * p ^ (1 / β) +
          (c₀ * √(2 * cα) / Real.log 2 ^ (1 / α) * L * K * p ^ (1 / β) +
            C₀ * D * L * K * p ^ (1 / β)) := add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
      _ = _ := by rw [hCe]; ring
  set g : ℝ → ℝ := fun ε => √6 * √p * √σ2 + C * L * (K₀ + ε) * p ^ (1 / β) with hg
  have hgc : ContinuousAt g 0 := by
    rw [hg]
    fun_prop
  refine (le_ofReal_of_forall_pos hgc hmain).trans_eq ?_
  simp only [hg, add_zero]

end SqrtSix

section PaperConstants

variable {α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorems 3.2 and 3.3** (p. 1398) with the paper's constant `2e√6`, unconditionally: for
independent mean-zero `Xᵢ` with `‖Xᵢ‖_{ψ_α} < ∞` and `σ = (∑ E Xᵢ²) ^ (1 / 2) > 0`,
`‖∑ Xᵢ‖_{Ψ_{α*, L}} ≤ 2e√6 σ` with
`L = 4 ^ (1 / α*) C(α) (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} / (2√6 σ)`,
`C(α) = subWeibullVarSqrtSixConst α` (the paper's `K_α C_α`, resp. `4 ^ (1 / α - 1) C_α`). -/
theorem orliczNorm_psiGBO_sum_le_two_mul_exp_sqrt_six (hα : 0 < α) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤)
    (hσ : 0 < √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :
    orliczNorm (psiGBO (min α 1) (4 ^ (1 / min α 1) * subWeibullVarSqrtSixConst α *
        Real.log (n + 1) ^ (1 / α) * (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) /
          (2 * √6 * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ))))
      (fun ω => ∑ i, X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * √6 * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :=
  orliczNorm_psiGBO_sum_le_of_varianceMomentBound hα (by positivity)
    (subWeibullVarSqrtSixConst_pos hα).le (subWeibullVarianceMomentBound_sqrt_six α) hXm hind
    hmean hfin hσ

/-- **Theorem 3.4** (p. 1399) in the paper's form, unconditionally: for independent mean-zero
random vectors `X₁, …, Xₙ ∈ ℝ^q` with `‖Xᵢ(j)‖_{ψ_α} ≤ K` and
`Γ ≥ max_j n⁻¹ ∑ᵢ E Xᵢ(j)²`, for every `t ≥ 0`, with probability at least `1 - 3e^{-t}`,
`max_j |n⁻¹ ∑ᵢ Xᵢ(j)| < 7 √(Γ (t + log q) / n) +
C_α K (log (2n)) ^ (1 / α) (t + log q) ^ (1 / α*) / n` with `C_α = e C(α)`,
`C(α) = subWeibullVarSqrtSixConst α`. -/
theorem meas_exists_abs_avg_ge_le_seven (hα : 0 < α) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {X : Fin n → Ω → Fin q → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Γ : ℝ} (hΓ : ∀ j, (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / n ≤ Γ) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j, 7 * √(Γ * (t + Real.log q) / n) +
        Real.exp 1 * subWeibullVarSqrtSixConst α * K * Real.log (2 * n) ^ (1 / α) *
          (t + Real.log q) ^ (1 / min α 1) / n ≤ |(∑ i, X i ω j) / n|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) :=
  meas_exists_abs_avg_ge_le_of_varianceMomentBound_sqrt_six hα (subWeibullVarSqrtSixConst_pos hα)
    (subWeibullVarianceMomentBound_sqrt_six α) hn hq hXm hind hmean hK hKX hΓ ht

/-- **Theorem 4.1** (p. 1404) in the paper's form, unconditionally (`0 < α ≤ 2`): for `t ≥ 0`,
with probability at least `1 - 3e^{-t}`,
`max_{j,k} |n⁻¹ ∑ᵢ (Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k))| <
7 A √((t + log (p²)) / n) + C_α K² (log (2n)) ^ (2 / α) (t + log (p²)) ^ (2 / α) / n` with
`C_α = e C(α / 2) c_{α/2}`, `C = subWeibullVarSqrtSixConst`, `c_β = psiExpCenterConst β`. -/
theorem meas_exists_abs_avg_mul_sub_ge_le_seven (hα : 0 < α) (hα2 : α ≤ 2) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) {A2 : ℝ}
    (hA : ∀ j k, (∑ i, ∫ ω, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ) ^ 2 ∂μ) / n ≤
      A2) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j k, 7 * √(A2 * (t + Real.log (p * p)) / n) +
        Real.exp 1 * subWeibullVarSqrtSixConst (α / 2) * psiExpCenterConst (α / 2) * K ^ 2 *
          Real.log (2 * n) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n ≤
        |(∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ)) / n|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) :=
  meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound_sqrt_six hα hα2
    (subWeibullVarSqrtSixConst_pos (by positivity)) (subWeibullVarianceMomentBound_sqrt_six _)
    hn hp hXm hind hK hKX hA ht

end PaperConstants

section Lasso

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The bound of display (E.3) in the paper's form,
`7√2 √(σ² log (np) / n) + C_γ K² (log (2n)) ^ (1 / γ) (2 log (np)) ^ (1 / γ) / n`, with
`C_γ = e C(γ) c_γ` (`C = subWeibullVarSqrtSixConst`, `c_γ = psiExpCenterConst γ`). -/
noncomputable def lassoGradientBoundPaper (γ σ2 K : ℝ) (n p : ℕ) : ℝ :=
  7 * √2 * √(σ2 * Real.log (n * p) / n) +
    Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
      Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n

/-- **Display (E.3)** (proof of Theorem 4.5, p. 1447) in the paper's form, for `γ ≤ 1`: under
the hypotheses of `meas_exists_abs_avg_mul_ge_le`, with probability at least `1 - 3 (np)⁻¹`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < 7√2 √(σ² log (np) / n) +
C_γ K² (log (2n)) ^ (1 / γ) (2 log (np)) ^ (1 / γ) / n` (`lassoGradientBoundPaper`). The proof
is the paper's: Theorem 3.4 in the paper's form (`meas_exists_abs_avg_ge_le_seven`) with
`t = log (np)` and `q = p`, applied to the centered products, and
`log (np) + log p ≤ 2 log (np)`. -/
theorem meas_exists_abs_avg_mul_ge_le_paper {α ϑ γ : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ)
    (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) :
    μ {ω | ∃ j, lassoGradientBoundPaper γ σ2 K n p ≤ |(∑ i, X i ω j * ε i ω) / n|} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hcoord : ∀ i j, Measurable fun ω => X i ω j := fun i j =>
    (measurable_pi_apply j).comp (hXm i)
  have hprod : ∀ i j, orliczNorm (psiExp γ) (fun ω => X i ω j * ε i ω) μ ≤
      ENNReal.ofReal (K ^ 2) := by
    intro i j
    refine (orliczNorm_psiExp_mul_le hα hϑ hγ (hcoord i j).aemeasurable
      ((hKX i j).trans_lt ENNReal.ofReal_lt_top) ((hKε i).trans_lt ENNReal.ofReal_lt_top)).trans ?_
    rw [sq, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (hKX i j) (hKε i)
  have hprodint : ∀ i j, Integrable (fun ω => X i ω j * ε i ω) μ := fun i j =>
    integrable_of_orliczNorm_psiExp_lt hγ0 ((hcoord i j).mul (hεm i)).aemeasurable
      ((hprod i j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (lt_add_one (K ^ 2))))
  set W : Fin n → Ω → Fin p → ℝ := fun i ω j =>
    X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ with hW
  have hWm : ∀ i, Measurable (W i) := fun i =>
    measurable_pi_iff.2 fun j => ((hcoord i j).mul (hεm i)).sub_const _
  have hindW : iIndepFun W μ := by
    refine hind.comp (fun i (z : (Fin p → ℝ) × ℝ) (j : Fin p) =>
      z.1 j * z.2 - ∫ ω', X i ω' j * ε i ω' ∂μ) fun i => ?_
    exact measurable_pi_iff.2 fun j =>
      (((measurable_pi_apply j).comp measurable_fst).mul measurable_snd).sub_const _
  have hmeanW : ∀ i j, ∫ ω, W i ω j ∂μ = 0 := by
    intro i j
    simp only [hW]
    rw [integral_sub (hprodint i j) (integrable_const _)]
    simp
  have hc := psiExpCenterConst_pos hγ0
  have hK0 : 0 < psiExpCenterConst γ * K ^ 2 := by positivity
  have hKW : ∀ i j, orliczNorm (psiExp γ) (fun ω => W i ω j) μ ≤
      ENNReal.ofReal (psiExpCenterConst γ * K ^ 2) := by
    intro i j
    refine (orliczNorm_psiExp_sub_integral_le hγ0 hγ1 ((hcoord i j).mul (hεm i)).aemeasurable
      ((hprod i j).trans_lt ENNReal.ofReal_lt_top)).trans ?_
    rw [ENNReal.ofReal_mul hc.le]
    gcongr
    exact hprod i j
  have hnp : (1 : ℝ) ≤ n * p := by nlinarith
  have hl0 : 0 ≤ Real.log (n * p) := Real.log_nonneg hnp
  have h34 := meas_exists_abs_avg_ge_le_seven hγ0 hn hp hWm hindW hmeanW hK0 hKW hσ hl0
  have hprob : 3 * Real.exp (-Real.log (n * p)) = 3 * ((n : ℝ) * p)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  rw [hprob] at h34
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨j, hj⟩ := hω
  refine ⟨j, ?_⟩
  have hmin : min γ 1 = γ := min_eq_left hγ1
  have havg : (∑ i, W i ω j) / n = (∑ i, X i ω j * ε i ω) / n := by
    simp only [hW, Finset.sum_sub_distrib, hcorr j, sub_zero]
  rw [hmin, havg]
  refine le_trans ?_ hj
  -- comparison of the thresholds
  have hσ0 : 0 ≤ σ2 := by
    refine le_trans ?_ (hσ ⟨0, hp⟩)
    exact div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
      hn0.le
  have hlogp : Real.log p ≤ Real.log (n * p) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hs : Real.log (n * p) + Real.log p ≤ 2 * Real.log (n * p) := by linarith
  have a1 : 7 * √(σ2 * (Real.log (n * p) + Real.log p) / n) ≤
      7 * √2 * √(σ2 * Real.log (n * p) / n) := by
    rw [mul_assoc, ← Real.sqrt_mul zero_le_two]
    gcongr
    calc σ2 * (Real.log (n * p) + Real.log p) / n ≤ σ2 * (2 * Real.log (n * p)) / n := by
          gcongr
      _ = 2 * (σ2 * Real.log (n * p) / n) := by ring
  have a2 : (Real.log (n * p) + Real.log p) ^ (1 / γ) ≤ (2 * Real.log (n * p)) ^ (1 / γ) :=
    Real.rpow_le_rpow (by positivity) hs (by positivity)
  have hC := subWeibullVarSqrtSixConst_pos hγ0
  have hL : 0 ≤ Real.log (2 * n) ^ (1 / γ) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have a3 : Real.exp 1 * subWeibullVarSqrtSixConst γ * (psiExpCenterConst γ * K ^ 2) *
        Real.log (2 * n) ^ (1 / γ) * (Real.log (n * p) + Real.log p) ^ (1 / γ) / n ≤
      Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
        Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n := by
    have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ Real.exp 1 *
      subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 * Real.log (2 * n) ^ (1 / γ))
    rw [div_le_div_iff_of_pos_right hn0]
    calc _ = Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
          Real.log (2 * n) ^ (1 / γ) * (Real.log (n * p) + Real.log p) ^ (1 / γ) := by ring
      _ ≤ _ := this
  unfold lassoGradientBoundPaper
  linarith

end Lasso

section Lasso45

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.5** (p. 1419) for `γ ≤ 1` with the paper's gradient level: under the hypotheses
of `meas_exists_lasso_error_gt_le` and `n ≥ 2`, with `V = lassoGradientBoundPaper γ σ² K n p`
(display (E.3), `λ = 2V`, the paper's (4.31)), with probability at least
`1 - 3 (np)⁻¹ - e · e^{-t₂}` every `β̂` whose Lasso objective is at most that of `β₀` satisfies
`‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ = (84√2 / κ) (√(σ² |S| log (np) / n) +
C_γ K² √|S| (log (2n)) ^ (1 / γ) (2 log (np)) ^ (1 / γ) / (7√2 n))`, the paper's constant
`84√2`. The restricted strong convexity condition is this library's analogue of (4.30)
(see `meas_exists_lasso_error_gt_le`), not the paper's `54 Ξ` form. Accordingly the probability
is `1 - 3 (np)⁻¹ - e · e^{-t₂}` (restricted strong convexity from Theorem 4.4(a) as formalized),
not the paper's `1 - 3 (np)⁻¹ - 3 n⁻¹`. -/
theorem meas_exists_lasso_error_gt_le_paper {α ϑ γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hϑ : 0 < ϑ) (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p s : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (hs : 0 < s) {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ,
      (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p → θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) {t₂ : ℝ} (ht₂ : 0 ≤ t₂)
    (hcond : 4 * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) +
      64 * S.card * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) / s ≤
        κ / 2) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β₀ ∧
        12 * √S.card * lassoGradientBoundPaper γ σ2 K n p / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (Real.exp 1 * Real.exp (-t₂)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hn0 : 0 < n := by omega
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hV0 : 0 < lassoGradientBoundPaper γ σ2 K n p := by
    have hσ0 : 0 ≤ σ2 := le_trans (div_nonneg (Finset.sum_nonneg fun i _ =>
      integral_nonneg fun ω => sq_nonneg _) (by positivity)) (hσ ⟨0, hp⟩)
    have h1 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (n * p) := Real.log_pos (by nlinarith)
    have := subWeibullVarSqrtSixConst_pos hγ0
    have := psiExpCenterConst_pos hγ0
    unfold lassoGradientBoundPaper
    have : 0 < Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
        Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n := by positivity
    have : 0 ≤ 7 * √2 * √(σ2 * Real.log (n * p) / n) := by positivity
    linarith
  exact meas_exists_lasso_error_gt_le_of_gradient hα hα2 hn0 hp hs ε hXm hindX hK hKX hΥ hκ0
    hκ S hβ₀ ht₂ hcond hV0
    (meas_exists_abs_avg_mul_ge_le_paper hα hϑ hγ hγ1 hn0 hp hXm hεm hind hK hKX hKε hcorr hσ)

end Lasso45

/-! ### Non-vacuity -/

section Example

/-- `n` independent Rademacher signs `ω ↦ boolSign (ω i 0)` on `({±1}¹)ⁿ`. -/
private noncomputable abbrev radPi (n : ℕ) : Measure (Fin n → Fin 1 → Bool) :=
  Measure.pi fun _ : Fin n => rademacherMeasure 1

private theorem iIndepFun_radPi (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → Fin 1 → Bool) => boolSign (ω i 0)) (radPi n) :=
  iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 1)
    (X := fun _ (v : Fin 1 → Bool) => boolSign (v 0))
    fun _ => (measurable_of_countable _).aemeasurable

private theorem integral_radPi {n : ℕ} (i : Fin n) :
    ∫ ω, boolSign (ω i 0) ∂(radPi n) = 0 := by
  rw [integral_pi_rademacherMeasure_comp i (fun v => boolSign (v 0)), integral_boolSign]

private theorem sum_integral_sq_radPi (n : ℕ) :
    ∑ i : Fin n, ∫ ω, boolSign (ω i 0) ^ 2 ∂(radPi n) = n := by
  have h : ∀ ω : Fin n → Fin 1 → Bool, ∀ i, boolSign (ω i 0) ^ 2 = 1 := fun ω i => by
    rw [← sq_abs, boolSign_abs_eq_one, one_pow]
  simp [h]

/-- **Proposition D.1** for `n` independent Rademacher signs (`U = 1`, variance sum `n`):
`‖∑ εᵢ‖_p ≤ √(6p) √n + 10p`. -/
example (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i : Fin n, boolSign (ω i 0)| ^ p) ∂(radPi n)) ^ (1 / p) ≤
      ENNReal.ofReal (√(6 * p) * √n + 10 * p * 1) := by
  have h := lpNorm_sum_le_of_abs_le (μ := radPi n) (iIndepFun_radPi n)
    (fun _ => measurable_of_countable _) integral_radPi zero_le_one
    (fun i ω => (boolSign_abs_eq_one _).le) hp
  rwa [sum_integral_sq_radPi] at h

/-- `subWeibullVarianceMomentBound_sqrt_six` for `n` independent Rademacher signs and every
`α > 0`: `‖∑ εᵢ‖_p ≤ √6 √p √n + C(α) (log (n + 1)) ^ (1 / α) max_i ‖εᵢ‖_{ψ_α} p ^ (1 / α*)`. -/
example {α : ℝ} (hα : 0 < α) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i : Fin n, boolSign (ω i 0)| ^ p) ∂(radPi n)) ^ (1 / p) ≤
      ENNReal.ofReal (√6 * √p * √n + subWeibullVarSqrtSixConst α * Real.log (n + 1) ^ (1 / α) *
        (⨆ i : Fin n, (orliczNorm (psiExp α) (fun ω => boolSign (ω i 0)) (radPi n)).toReal) *
          p ^ (1 / min α 1)) := by
  have h := subWeibullVarianceMomentBound_sqrt_six α hα (radPi n) n
    (fun i ω => boolSign (ω i 0)) (fun _ => measurable_of_countable _) (iIndepFun_radPi n)
    integral_radPi (fun i => (orliczNorm_psiExp_le_of_abs_le hα one_pos
      fun ω => (boolSign_abs_eq_one _).le).trans_lt ENNReal.ofReal_lt_top) p hp
  rwa [sum_integral_sq_radPi] at h

/-- **Theorem 3.4** with the paper's constant `7` for `n ≥ 1` independent Rademacher signs
(`q = 1`, `Γ = 1`, `K = (log 2) ^ (-1 / α)`). -/
example {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (radPi n) {ω | ∃ j : Fin 1, 7 * √(1 * (t + Real.log (1 : ℕ)) / n) +
        Real.exp 1 * subWeibullVarSqrtSixConst α * (1 / Real.log 2 ^ (1 / α)) *
          Real.log (2 * n) ^ (1 / α) * (t + Real.log (1 : ℕ)) ^ (1 / min α 1) / n ≤
        |(∑ i : Fin n, (fun (i : Fin n) (ω : Fin n → Fin 1 → Bool) (_ : Fin 1) =>
          boolSign (ω i 0)) i ω j) / n|} ≤ ENNReal.ofReal (3 * Real.exp (-t)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine meas_exists_abs_avg_ge_le_seven hα hn one_pos
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 1)
      (X := fun _ (v : Fin 1 → Bool) (_ : Fin 1) => boolSign (v 0))
      fun _ => (measurable_of_countable _).aemeasurable)
    (fun i _ => integral_radPi i) (by positivity)
    (fun _ _ => orliczNorm_psiExp_le_of_abs_le hα one_pos
      fun ω => (boolSign_abs_eq_one _).le) (fun _ => ?_) ht
  rw [sum_integral_sq_radPi, div_self hn0]

/-! ### Lasso examples with probability bound below `1`

The Rademacher design: `n` independent observations with covariates `Xᵢ = (εᵢ₁, εᵢ₂)` and an
independent error `εᵢ₃` (`p = 2`, `s = 1`, `Υ = 16`, `κ = 1` since `Σₙ = I`, `β₀ = 0`, `S = ∅`).
The examples below take `t₂ = 3` (and `t₁ = t = 3`, `L = 4` where present) and show, for every
`n ≥ 2` satisfying the sample-size condition at `t₂ = 3` (such `n` exist by
`exists_rademacherLassoGramBoundAt_le`; `rademacherLassoGramBound n` of
`EmpiricalProcess.Literature.SubWeibullLassoGeneral` is `rademacherLassoGramBoundAt 0 n`), that
the probability bound of the theorem is strictly below `1`. That the exceptional event itself has
positive probability for some such `n` is argued, not proved: since `|n⁻¹ ∑ᵢ Xᵢ(j) εᵢ| ≤ 1`, the
event is empty when `2V > 1`; when `2V < 1` (large `n`), the outcome `Xᵢ(1) εᵢ = 1` for all `i`
(probability `2^{-2n}` or more) makes `β = t e₁` with small `t > 0` a point of the event. Neither
`2V < 1` for some admissible `n` nor this positivity is formalized. -/

/-- The bound `U` of Theorem 4.4(a) for the Rademacher design (`α = 2`, `s = 1`, `Υ = 16`,
`K = (log 2) ^ (-1/2)`) at the level `t₂`. -/
noncomputable def rademacherLassoGramBoundAt (t₂ : ℝ) (n : ℕ) : ℝ :=
  sparseGramBound 2 n 16
    (psiExpSumConst 2 * √((min (2 * 1) 2 : ℕ) : ℝ) * (1 / Real.log 2 ^ (1 / (2 : ℝ))))
    (t₂ + ((min (2 * 1) 2 : ℕ) : ℝ) * Real.log (36 * ((2 : ℕ) : ℝ) / ((min (2 * 1) 2 : ℕ) : ℝ)))

/-- For every `t₂ ≥ 0` the sample-size condition `4U + 64 |S| U / s ≤ κ / 2` (`S = ∅`, `s = 1`,
`κ = 1`) holds for the Rademacher design for some `n ≥ 2`. -/
theorem exists_rademacherLassoGramBoundAt_le {t₂ : ℝ} (ht₂ : 0 ≤ t₂) :
    ∃ n : ℕ, 2 ≤ n ∧ 4 * rademacherLassoGramBoundAt t₂ n +
      64 * ((∅ : Finset (Fin 2)).card : ℝ) * rademacherLassoGramBoundAt t₂ n / ((1 : ℕ) : ℝ) ≤
        1 / 2 := by
  set L := psiExpSumConst 2 * √((min (2 * 1) 2 : ℕ) : ℝ) * (1 / Real.log 2 ^ (1 / (2 : ℝ)))
    with hL
  set sv := t₂ + ((min (2 * 1) 2 : ℕ) : ℝ) * Real.log (36 * ((2 : ℕ) : ℝ) /
    ((min (2 * 1) 2 : ℕ) : ℝ)) with hsv
  have hsv0 : 0 ≤ sv := by
    have : sv = t₂ + 2 * Real.log 36 := by norm_num [hsv]
    rw [this]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 36)
    linarith
  set A := Real.exp 1 * subWeibullVarSigmaConst * √(16 * sv) with hA
  set Bc := Real.exp 1 * subWeibullVarConst 1 * psiExpCenterConst 1 * L ^ 2 * sv with hBc
  have hA0 : 0 ≤ A := by
    have := subWeibullVarSigmaConst_pos
    positivity
  have hBc0 : 0 ≤ Bc := by
    have h1 := subWeibullVarConst_pos (α := 1) one_pos
    have h2 := psiExpCenterConst_pos (β := 1) one_pos
    positivity
  have hU : ∀ n : ℕ, rademacherLassoGramBoundAt t₂ n =
      A / √(n : ℝ) + Bc * Real.log (n + 1) / n := by
    intro n
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [rademacherLassoGramBoundAt, sparseGramBound, h22, Real.rpow_one]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg n), hA, hBc, hsv, hL]
    ring_nf
  set a := 16 * A + 64 * Bc + 1 with ha
  refine ⟨⌈a ^ 2⌉₊ + 2, by omega, ?_⟩
  set n := ⌈a ^ 2⌉₊ + 2 with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈a ^ 2⌉₊]
  have hn0 : (0 : ℝ) < n := by linarith
  have hna : a ^ 2 ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have ha0 : 0 ≤ a := by positivity
  have hsn : a ≤ √(n : ℝ) := (Real.le_sqrt ha0 hn0.le).2 hna
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hlog : Real.log (n + 1) ≤ 4 * √(n : ℝ) := by
    have h := Real.log_le_rpow_div (x := (n : ℝ) + 1) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have h2 : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [hsq]⟩
    have h3 : √((n : ℝ) + 1) / (1 / 2) = 2 * √((n : ℝ) + 1) := by ring
    linarith
  rw [hU n]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  have t1 : A / √(n : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hsn0]
    linarith
  have t2 : Bc * Real.log (n + 1) / n ≤ 1 / 16 := by
    rw [div_le_iff₀ hn0]
    have h1 : Bc * Real.log (n + 1) ≤ Bc * (4 * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hBc0
    have h2 : 64 * Bc ≤ √(n : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hsn0.le]
  linarith

/-- `e · e^{-3} < 0.14`. -/
theorem exp_one_mul_exp_neg_three_lt : Real.exp 1 * Real.exp (-3) < 0.14 := by
  have h : Real.exp 1 * Real.exp (-3) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [h]
  have h1 := Real.exp_neg_one_lt_d9
  have h0 := Real.exp_pos (-1)
  nlinarith

private theorem lintegral_boolSign_rpow_two_le {n : ℕ} (i : Fin n) (k : Fin 3) :
    ∫⁻ ω, ENNReal.ofReal (|boolSign (ω i k)| ^ (2 : ℝ))
      ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) ≤ ENNReal.ofReal ((1 : ℝ) ^ (2 : ℝ)) := by
  simp [boolSign_abs_eq_one]

/-- **Theorem 4.5 in the paper's form** (`meas_exists_lasso_error_gt_le_paper`, `α = ϑ = 2`,
`γ = 1`, `σ² = 4`, `K = (log 2) ^ (-1/2)`, `t₂ = 3`): for every `n ≥ 2` satisfying the
sample-size condition, the exceptional event has probability at most `3 / (2n) + e · e^{-3} < 1`
(see the section note on positivity of the event). -/
example {n : ℕ} (hn : 2 ≤ n)
    (hcond : 4 * rademacherLassoGramBoundAt 3 n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBoundAt 3 n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n => rademacherMeasure 3)
    {ω | ∃ β : Fin 2 → ℝ,
      lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientBoundPaper 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n 2) β ≤
        lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientBoundPaper 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n 2) 0 ∧
      12 * √((∅ : Finset (Fin 2)).card : ℝ) *
          lassoGradientBoundPaper 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n 2 / 1 <
        √((β - 0) ⬝ᵥ (β - 0))} < 1 := by
  have hn0 : 0 < n := by omega
  refine lt_of_le_of_lt (meas_exists_lasso_error_gt_le_paper
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (ϑ := 2) (γ := 1) two_pos le_rfl two_pos (by norm_num) le_rfl (p := 2) (s := 1) hn
    two_pos one_pos (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (by positivity)
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 2)
        (Z := fun ω => ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2) fun ω => by
          have h1 := abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [abs_pow]
          calc |(fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 2 := h2
      exact h.trans (by norm_num))
    one_pos
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      have hi : ∀ i, ∫ ω, ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) = θ ⬝ᵥ θ := by
        intro i
        rw [integral_pi_rademacherMeasure_comp i
          (fun v => ((fun j => boolSign (v (Fin.castSucc j))) ⬝ᵥ θ) ^ 2)]
        simp only [dotProduct, Fin.sum_univ_two]
        rw [integral_sq_boolSign_add_boolSign (by decide :
          (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1)]
        ring
      simp only [hi]
      have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0', one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) (by norm_num) hcond) ?_
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 3 * ((n : ℝ) * ((2 : ℕ) : ℝ))⁻¹ ≤ 3 / 4 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    nlinarith
  have h2 := exp_one_mul_exp_neg_three_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos]
  linarith

/-- **Theorem 4.5 for `γ > 1`** (`meas_exists_lasso_error_gt_le_of_pos`, `α = 2`, `ϑ = 4`,
`γ = 4 / 3`, `σ² = 4`, `K = (log 2) ^ (-1/2)`, `t₁ = t₂ = 3`): for every `n ≥ 2` satisfying the
sample-size condition, the exceptional event has probability at most `2e · e^{-3} < 1`. -/
example {n : ℕ} (hn : 2 ≤ n)
    (hcond : 4 * rademacherLassoGramBoundAt 3 n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBoundAt 3 n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n => rademacherMeasure 3)
    {ω | ∃ β : Fin 2 → ℝ,
      lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientTailBound (4 / 3) 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ))) β ≤
        lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientTailBound (4 / 3) 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ))) 0 ∧
      12 * √((∅ : Finset (Fin 2)).card : ℝ) *
          lassoGradientTailBound (4 / 3) 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ)) / 1 <
        √((β - 0) ⬝ᵥ (β - 0))} < 1 := by
  have hn0 : 0 < n := by omega
  refine lt_of_le_of_lt (meas_exists_lasso_error_gt_le_of_pos
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (ϑ := 4) (γ := 4 / 3) two_pos le_rfl four_pos (by norm_num) (p := 2) (s := 1) hn0
    two_pos one_pos (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (by positivity)
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => orliczNorm_psiExp_four_le_of_abs_le_one fun ω => (boolSign_abs_eq_one _).le)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 2)
        (Z := fun ω => ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2) fun ω => by
          have h1 := abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [abs_pow]
          calc |(fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 2 := h2
      exact h.trans (by norm_num))
    one_pos
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      have hi : ∀ i, ∫ ω, ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) = θ ⬝ᵥ θ := by
        intro i
        rw [integral_pi_rademacherMeasure_comp i
          (fun v => ((fun j => boolSign (v (Fin.castSucc j))) ⬝ᵥ θ) ^ 2)]
        simp only [dotProduct, Fin.sum_univ_two]
        rw [integral_sq_boolSign_add_boolSign (by decide :
          (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1)]
        ring
      simp only [hi]
      have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0', one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) (by norm_num) (by norm_num) hcond) ?_
  have h2 := exp_one_mul_exp_neg_three_lt
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  linarith

/-- **Theorem 4.5 for `γ ≤ 1`** with this library's constants (`meas_exists_lasso_error_gt_le`,
`α = ϑ = 2`, `γ = 1`, `σ² = 4`, `K = (log 2) ^ (-1/2)`, `t₁ = t₂ = 3`): for every `n ≥ 2`
satisfying the sample-size condition, the exceptional event has probability at most
`2e · e^{-3} < 1`. -/
example {n : ℕ} (hn : 2 ≤ n)
    (hcond : 4 * rademacherLassoGramBoundAt 3 n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBoundAt 3 n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n => rademacherMeasure 3)
    {ω | ∃ β : Fin 2 → ℝ,
      lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientBound 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ))) β ≤
        lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * lassoGradientBound 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ))) 0 ∧
      12 * √((∅ : Finset (Fin 2)).card : ℝ) *
          lassoGradientBound 1 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) n
            (3 + Real.log ((2 : ℕ) : ℝ)) / 1 <
        √((β - 0) ⬝ᵥ (β - 0))} < 1 := by
  have hn0 : 0 < n := by omega
  refine lt_of_le_of_lt (meas_exists_lasso_error_gt_le
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (ϑ := 2) (γ := 1) two_pos le_rfl two_pos (by norm_num) le_rfl (p := 2) (s := 1)
    hn0
    two_pos one_pos (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (by positivity)
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 2)
        (Z := fun ω => ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2) fun ω => by
          have h1 := abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [abs_pow]
          calc |(fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 2 := h2
      exact h.trans (by norm_num))
    one_pos
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      have hi : ∀ i, ∫ ω, ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) = θ ⬝ᵥ θ := by
        intro i
        rw [integral_pi_rademacherMeasure_comp i
          (fun v => ((fun j => boolSign (v (Fin.castSucc j))) ⬝ᵥ θ) ^ 2)]
        simp only [dotProduct, Fin.sum_univ_two]
        rw [integral_sq_boolSign_add_boolSign (by decide :
          (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1)]
        ring
      simp only [hi]
      have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0', one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) (by norm_num) (by norm_num) hcond) ?_
  have h2 := exp_one_mul_exp_neg_three_lt
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  linarith

/-- **Theorem 4.6** (`meas_exists_lasso_error_gt_le_of_moment`, `α = 2`, `r = 2`,
`K = (log 2) ^ (-1/2)`, `K_ε = 1`, `σ² = 4`, `t = t₂ = 3`, `L = 4`): for every `n ≥ 2`
satisfying the sample-size condition, the exceptional event has probability at most
`2e · e^{-3} + 1/4 < 1`. -/
example {n : ℕ} (hn : 2 ≤ n)
    (hcond : 4 * rademacherLassoGramBoundAt 3 n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBoundAt 3 n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n => rademacherMeasure 3)
    {ω | ∃ β : Fin 2 → ℝ,
      lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * (lassoTruncGradientBound 2 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n
              (3 + Real.log ((2 : ℕ) : ℝ)) +
            4 * lassoTailRemainderBound 2 2 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n 2)) β ≤
        lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
          (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ 0 + boolSign (ω i (Fin.last 2)))
          (2 * (lassoTruncGradientBound 2 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n
              (3 + Real.log ((2 : ℕ) : ℝ)) +
            4 * lassoTailRemainderBound 2 2 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n 2)) 0 ∧
      12 * √((∅ : Finset (Fin 2)).card : ℝ) *
          (lassoTruncGradientBound 2 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n
              (3 + Real.log ((2 : ℕ) : ℝ)) +
            4 * lassoTailRemainderBound 2 2 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 n 2) / 1 <
        √((β - 0) ⬝ᵥ (β - 0))} < 1 := by
  have hn0 : 0 < n := by omega
  refine lt_of_le_of_lt (meas_exists_lasso_error_gt_le_of_moment
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (r := 2) two_pos le_rfl one_lt_two (p := 2) (s := 1) hn0 two_pos one_pos
    (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (Kε := 1) (by positivity) one_pos
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => lintegral_boolSign_rpow_two_le i (Fin.last 2))
    (fun _ _ => Integrable.of_finite)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn0 fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 2)
        (Z := fun ω => ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2) fun ω => by
          have h1 := abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [abs_pow]
          calc |(fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 2 := h2
      exact h.trans (by norm_num))
    one_pos
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      have hi : ∀ i, ∫ ω, ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) = θ ⬝ᵥ θ := by
        intro i
        rw [integral_pi_rademacherMeasure_comp i
          (fun v => ((fun j => boolSign (v (Fin.castSucc j))) ⬝ᵥ θ) ^ 2)]
        simp only [dotProduct, Fin.sum_univ_two]
        rw [integral_sq_boolSign_add_boolSign (by decide :
          (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1)]
        ring
      simp only [hi]
      have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0', one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) (by norm_num) (by norm_num) (by norm_num) hcond) ?_
  have h2 := exp_one_mul_exp_neg_three_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos]
  norm_num
  linarith

end Example

end EmpiricalProcess
