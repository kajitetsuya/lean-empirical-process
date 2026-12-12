/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullGBO
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Sums of independent sub-Weibull variables in the GBO norm

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Theorem 3.1 (p. 1397) bounds the generalized Bernstein–Orlicz norm of a weighted sum
`∑ aᵢ Xᵢ` of independent mean-zero sub-Weibull variables, and gives the tail bound (3.1). Its
proof (Appendix D, pp. 1437–1438) has two parts: a moment inequality
`‖∑ aᵢ Xᵢ‖_p ≤ C(α) (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_{β(α)})` for `p ≥ 1`, with
`b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`, obtained from symmetrization, a contraction principle and Latała's
moment bounds for sums of symmetric Weibull variables; and the passage from moments to the GBO
norm (Proposition C.1) and to tails (Proposition A.3). Here the first part enters as the
explicit hypothesis `SubWeibullSumMomentBound`; the second part is proved. For `0 < α ≤ 1` the
hypothesis is proved, with an explicit constant and by a different argument, in
`EmpiricalProcess.Literature.SubWeibullMoments` (`subWeibullSumMomentBound_const`), which also
states Theorem 3.1 without it.

## Main results

* `orliczNorm_psiGBO_le_of_moment_of_le`: Proposition C.1 combined with Proposition A.2 (b):
  moment growth `C₁ √p + C₂ p ^ (1 / α)` gives `‖X‖_{Ψ_{α,L}} ≤ 2 e C₁` for every
  `L ≥ 4 ^ (1 / α) C₂ / (2 C₁)`, and the matching tail bound.
* `SubWeibullSumMomentBound`: the moment inequality of the proof of Theorem 3.1 in the case
  `0 < α ≤ 1` (`β(α) = ∞`), as a hypothesis.
* `orliczNorm_psiGBO_sum_le`, `meas_abs_sum_ge_le_of_momentBound`: Theorem 3.1 (p. 1397) for
  `0 < α < 1`, the norm bound and the tail bound (3.1), from `SubWeibullSumMomentBound α C`.

## Implementation notes

* `SubWeibullSumMomentBound α C` is restricted to `0 < α ≤ 1` (it is vacuous otherwise). For
  `1 < α < 2` the bound with `‖b‖_∞` fails for every `C`: with `aᵢ = 1` and `n` symmetric
  Weibull variables of order `α`, Latała's bounds give
  `‖∑ Xᵢ‖_p ≍ √(p n) + p ^ (1 / α) n ^ (1 / β)`, which for `p ≫ n` is not bounded by
  `C (√(p n) + p ^ (1 / α))` uniformly in `n`.
* The paper's explicit constant `C(α)` for `α < 1` rests on (D.1) (p. 1437): after normalizing
  `‖Xᵢ‖_{ψ_α} = 1`, `Yᵢ = (|Xᵢ| - (log 2) ^ (1 / α))₊` would satisfy `P(Yᵢ ≥ t) ≤ e^{-t^α}`.
  This is false for `α < 1`: with `α = 1 / 2`, `η = (log 2) ^ 2`, `t = 0.01`, and `X = ±(η + t)`
  with probability `q / 2` each (`q = 1 / (e^{(η + t)^α} - 1)`) and `0` otherwise,
  `‖X‖_{ψ_α} = 1` but `P(Y ≥ t) ≈ 0.986 > e^{-t^α} ≈ 0.905`. The moment inequality holds
  for `0 < α ≤ 1` with some constant `C(α)` (proved with an explicit constant in
  `EmpiricalProcess.Literature.SubWeibullMoments`), but the paper's value of `C(α)` is not
  established by its proof; the hypothesis here leaves `C` free.
* For `1 ≤ α < 2` the printed proof of Theorem 3.1, taken literally, yields a parameter larger
  than `L_n(α)` by the factor `2 ^ (1 / α) / √2`; choosing `C₂ = √2 · 4e ‖b‖_β` and using
  `‖b‖_β ≤ ‖b‖₂` (`β ≥ 2`) recovers `L_n(α)`. The moment inequality for `α > 1` and Theorem 3.1
  for `α > 1` (with this library's constant and parameter) are in
  `EmpiricalProcess.Literature.SubWeibullSumsConjugate`.

* For `0 < α < 1` the paper's `L_n(α) = 4 ^ (1 / α) ‖b‖_∞ / (√2 ‖b‖₂)` is larger than the value
  `4 ^ (1 / α) ‖b‖_∞ / (2 ‖b‖₂)` that Proposition C.1 delivers; the paper's statement follows by
  the monotonicity of the GBO norm in `L` (Proposition A.2 (b) in its corrected direction).
* At `α = 1` the paper uses the `α ≥ 1` branch, whose `L_n(1) = 4 · 4e ‖b‖_∞ / (√2 ‖b‖₂ C(1))`
  is smaller than the `α < 1` formula used here; that case is not covered.
* The case `α > 1` (`β(α) = α / (α - 1)`) is in
  `EmpiricalProcess.Literature.SubWeibullSumsConjugate` (`SubWeibullSumMomentBoundConj`,
  `orliczNorm_psiGBO_sum_le_of_one_lt`).
* Theorems 3.2–3.4 (bounds scaling with the variance and tail bounds for maxima) are in
  `EmpiricalProcess.Literature.SubWeibullVariance`, under an explicit moment hypothesis.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α : ℝ} {X : Ω → ℝ}

/-- **Proposition C.1** (p. 1435) combined with **Proposition A.2 (b)** (p. 1427, corrected
direction): if `‖X‖_p ≤ C₁ √p + C₂ p ^ (1 / α)` for all `p ≥ 1` (`C₁ > 0`, `C₂ ≥ 0`), then
`‖X‖_{Ψ_{α,L}} ≤ 2 e C₁` for every `L ≥ 4 ^ (1 / α) C₂ / (2 C₁)`. -/
theorem orliczNorm_psiGBO_le_of_moment_of_le [IsProbabilityMeasure μ] (hα : 0 < α)
    {C₁ C₂ L : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hL : 4 ^ (1 / α) * C₂ / (2 * C₁) ≤ L)
    (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (C₁ * √p + C₂ * p ^ (1 / α))) :
    orliczNorm (psiGBO α L) X μ ≤ ENNReal.ofReal (2 * Real.exp 1 * C₁) :=
  (orliczNorm_psiGBO_anti_L hα (div_nonneg (mul_nonneg (by positivity) hC₂) (by positivity))
    hL X).trans (orliczNorm_psiGBO_le_of_moment hα hC₁ hC₂ hX hmom)

end General

/-- The moment inequality used in the proof of **Theorem 3.1** (pp. 1437–1438) in the case
`0 < α ≤ 1` (`β(α) = ∞`): for independent mean-zero `X₁, …, Xₙ` with `‖Xᵢ‖_{ψ_α} < ∞`, every
`a ∈ ℝⁿ` and every `p ≥ 1`,
`‖∑ aᵢ Xᵢ‖_p ≤ C (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_∞)`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`.
The statement is vacuous unless `0 < α ≤ 1`; for `1 < α < 2` the inequality is false for
every `C`.

For `0 < α ≤ 1` it holds for some constant `C = C(α)`, by a tail comparison, the
symmetrization inequality (Ledoux and Talagrand 1991, Proposition 6.3), the contraction
principle (de la Peña and Giné 1999, Theorem 1.3.1) and the moment bounds of Latała (1997,
Theorem 2 and Example 3.3) and of Hitczenko, Montgomery-Smith and Oleszkiewicz (1997) for sums
of symmetric variables with tails `exp (-t ^ α)`. The paper claims the value
`C(α) = max {√2, 2 ^ (1 / α)} √8 e³ (2π) ^ (1 / 4) e ^ (1 / 24) (e ^ (2 / e) / α) ^ (1 / α)`
for `α < 1`, but its derivation goes through (D.1) (p. 1437), which is false for `α < 1` (see
the module notes). In this file the inequality enters as a hypothesis with `C` free; it is
proved for `0 < α ≤ 1`, with the explicit constant `subWeibullMomentConst α` and by truncation
and a Chernoff bound, in `EmpiricalProcess.Literature.SubWeibullMoments`
(`subWeibullSumMomentBound_const`). (In the paper's `p = 1` display, `‖a‖₁` should
read `‖a‖₂`; the bound for `p ≥ 1` stated here is the one the paper concludes.) Moments are
those of `|∑ aᵢ Xᵢ|`, `(∫⁻ |·| ^ p) ^ (1 / p)`. -/
def SubWeibullSumMomentBound (α C : ℝ) : Prop :=
  0 < α → α ≤ 1 → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) →
    ∀ (a : Fin n → ℝ) (p : ℝ), 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (C * (√p * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) +
          p ^ (1 / α) * ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|))

section Sums

variable {α C : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}

/-- **Theorem 3.1** (p. 1397), norm bound, for `0 < α ≤ 1` (`β(α) = ∞`), with the paper's
`L_n(α)` for `α < 1`: given the moment inequality `SubWeibullSumMomentBound α C` (true for some
`C = C(α)` when `0 < α ≤ 1`; the paper's explicit value rests on its false display (D.1)), for
independent mean-zero `Xᵢ` with `‖Xᵢ‖_{ψ_α} < ∞`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ` and `‖b‖₂ > 0`,
`‖∑ aᵢ Xᵢ‖_{Ψ_{α, L_n(α)}} ≤ 2 e C ‖b‖₂`, `L_n(α) = 4 ^ (1 / α) ‖b‖_∞ / (√2 ‖b‖₂)`.
The paper's proof applies Proposition C.1, which gives the smaller parameter
`4 ^ (1 / α) ‖b‖_∞ / (2 ‖b‖₂)`; Proposition A.2 (b) (corrected direction) gives `L_n(α)`. At
`α = 1` the paper's `L_n(1)` is the smaller `α ≥ 1` formula, which is not covered. -/
theorem orliczNorm_psiGBO_sum_le (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hmb : SubWeibullSumMomentBound α C)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) :
    orliczNorm (psiGBO α (4 ^ (1 / α) /
        (√2 * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) *
        ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|))
      (fun ω => ∑ i, a i * X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * C *
        √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) := by
  set B₂ := √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)
  set B := ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|
  have hB : 0 ≤ B := Real.iSup_nonneg fun _ => abs_nonneg _
  have hS : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  have hL : 4 ^ (1 / α) * (C * B) / (2 * (C * B₂)) ≤ 4 ^ (1 / α) / (√2 * B₂) * B := by
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have h4 : 0 ≤ 4 ^ (1 / α) * B * B₂ * C := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  refine (orliczNorm_psiGBO_le_of_moment_of_le hα (mul_pos hC hb) (mul_nonneg hC.le hB) hL hS
    fun p hp => ?_).trans_eq (by ring_nf)
  refine (hmb hα hα1 μ n X hXm hind hmean hfin a p hp).trans_eq (congrArg ENNReal.ofReal ?_)
  ring

/-- **Theorem 3.1** (p. 1397), the tail bound (3.1), for `0 < α ≤ 1`: under the hypotheses of
`orliczNorm_psiGBO_sum_le`, for all `t ≥ 0`,
`P(|∑ aᵢ Xᵢ| ≥ 2 e C ‖b‖₂ √t + 2 e L_n^*(α) t ^ (1 / α) ‖b‖_∞) ≤ 2 e^{-t}` with
`L_n^*(α) = L_n(α) C ‖b‖₂ / ‖b‖_∞` (read as `0` when `b = 0` in sup norm, by the convention
`x / 0 = 0`). -/
theorem meas_abs_sum_ge_le_of_momentBound (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hmb : SubWeibullSumMomentBound α C)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    μ {ω | 2 * Real.exp 1 * C * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) *
        √t + 2 * Real.exp 1 *
        (4 ^ (1 / α) / (√2 * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) *
          (⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|) * C *
          √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) /
          ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|) * t ^ (1 / α) *
        ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ≤ |∑ i, a i * X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hnorm := orliczNorm_psiGBO_sum_le hα hα1 hC hmb hXm hind hmean hfin a hb
  set B₂ := √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)
  set B := ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|
  have hB : 0 ≤ B := Real.iSup_nonneg fun _ => abs_nonneg _
  have hS : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  have hδ : 0 < 2 * Real.exp 1 * C * B₂ := by positivity
  have h := meas_ge_le_of_orliczNorm_psiGBO_le hα (by positivity) hS hδ hnorm ht
  convert h using 3 with ω
  rcases hB.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · field_simp

end Sums

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`: the Bernoulli law with parameter `1 / 2`. -/
private noncomputable abbrev bernoulliHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`: `1` on `true`, `-1` on `false`. -/
private noncomputable def rademacherBool (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_rademacherBool (b : Bool) : |rademacherBool b| = 1 := by
  cases b <;> simp [rademacherBool]

/-- A Rademacher variable is sub-Weibull of every order `α > 0`. -/
private theorem orliczNorm_psiExp_rademacherBool_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) rademacherBool bernoulliHalf < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  simp only [abs_rademacherBool, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

/-- A Rademacher variable has a positive `ψ_α` norm. -/
private theorem orliczNorm_psiExp_rademacherBool_pos {α : ℝ} (hα : 0 < α) :
    0 < (orliczNorm (psiExp α) rademacherBool
      bernoulliHalf).toReal := by
  have hf := orliczNorm_psiExp_rademacherBool_lt_top hα
  have h := lpNorm_le (μ := bernoulliHalf) hα hf le_rfl
  simp only [abs_rademacherBool, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow] at h
  refine ENNReal.toReal_pos (fun h0 => ?_) hf.ne
  rw [h0, mul_zero] at h
  exact absurd h (by simp)

/-- The hypotheses of Theorem 3.1 (`orliczNorm_psiGBO_sum_le`,
`meas_abs_sum_ge_le_of_momentBound`) other than the moment inequality hold for one Rademacher
variable (`n = 1`, `a = 1`), with `‖b‖₂ > 0`; so the theorem is not vacuous given
`SubWeibullSumMomentBound α C`, which holds for some `C` when `0 < α ≤ 1`. -/
example {α : ℝ} (hα : 0 < α) :
    (∀ i : Fin 1, Measurable ((fun _ => rademacherBool) i)) ∧
      iIndepFun (fun _ : Fin 1 => rademacherBool)
        bernoulliHalf ∧
      (∫ ω, rademacherBool ω ∂bernoulliHalf) = 0 ∧
      orliczNorm (psiExp α) rademacherBool bernoulliHalf < ⊤ ∧
      0 < √(∑ _i : Fin 1, (1 * (orliczNorm (psiExp α) rademacherBool
        bernoulliHalf).toReal) ^ 2) := by
  refine ⟨fun _ => measurable_of_finite _, iIndepFun.of_subsingleton, ?_,
    orliczNorm_psiExp_rademacherBool_lt_top hα, ?_⟩
  · rw [bernoulliHalf, integral_bernoulliMeasure]
    norm_num [rademacherBool]
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact Real.sqrt_pos.2 (pow_pos (orliczNorm_psiExp_rademacherBool_pos hα) 2)

end Example

end EmpiricalProcess
