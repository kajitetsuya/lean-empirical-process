/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullMoments

/-!
# The moment inequality for weighted sums of sub-Weibull variables (`α > 1`)

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Theorem 3.1 (p. 1397) covers every `α > 0`; for `α > 1` the second term of its moment
inequality uses the conjugate exponent `β(α) = α / (α - 1)`:
`‖∑ aᵢ Xᵢ‖_p ≤ C(α) (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_{β(α)})` for `p ≥ 1`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`
(proof of Theorem 3.1, Appendix D, pp. 1437–1438, from Latała 1997, Theorem 2 and Example 3.3).
The case `0 < α ≤ 1` (with `‖b‖_∞`) is `subWeibullSumMomentBound_const` in
`EmpiricalProcess.Literature.SubWeibullMoments`. This file proves the case `α > 1`, with an
explicit constant, and derives Theorem 3.1 for `α > 1`.

## Main results

* `mgf_le_of_one_lt`: for a mean-zero `X` with `‖X‖_{ψ_α} < k`, `α > 1`, every real `t`,
  `E e^{tX} ≤ exp (e c_α t² k² + 2 (4 |t| k) ^ β)`, `β = α / (α - 1)`,
  `c_α = subWeibullSqConst α`.
* `meas_le_abs_sum_le_of_one_lt`: the tail bound
  `P(|∑ aᵢ Xᵢ| ≥ x) ≤ 2 e^{-x² / (8 e c_α s₂)} + 2 e^{-x ^ α / (2 (4B T) ^ (α - 1))}`,
  `s₂ = ∑ aᵢ² kᵢ²`, `T = ∑ |aᵢ kᵢ| ^ β`, `B = 2 · 4 ^ β`.
* `SubWeibullSumMomentBoundConj α C`: the moment inequality for `α > 1`, as a `Prop`;
  `subWeibullSumMomentBoundConj_const` proves it with `C = subWeibullConjMomentConst α`.
* `orliczNorm_psiGBO_sum_le_of_one_lt`, `meas_abs_sum_ge_le_of_one_lt`: Theorem 3.1 for
  `α > 1`, norm and tail bounds, with this library's constant.

## Implementation notes

* The proof is not the paper's (symmetrization, contraction and Latała's moment bounds for
  symmetric Weibull variables). It bounds the moment generating function of each `aᵢ Xᵢ` by
  Young's inequality `s u ≤ (4s) ^ β + u ^ α / 4`, applies the Chernoff bound at
  `λ = min {x / (4 e c_α s₂), (x / (4 B T)) ^ (α - 1)}`, and integrates the tail. The relation
  `(α - 1)(β - 1) = 1` turns `B λ ^ β T ≤ λ x / 4` into the exponent `x ^ α / T ^ (α - 1)`, and
  `T ^ ((α - 1) / α) = ‖b‖_β`.
* The constant is this library's and is not optimized; it is not the paper's
  `max {√2, 2 ^ (1 / α)} (4e + 2 (log 2) ^ (1 / α))`. Accordingly the GBO parameter in
  Theorem 3.1 is `4 ^ (1 / α) ‖b‖_β / (2 ‖b‖₂)` (the value delivered by Proposition C.1),
  not the paper's `L_n(α) = 4 ^ (1 / α) 4e ‖b‖_β / (√2 ‖b‖₂ C(α))`, which depends on the paper's
  `C(α)`.
* For `1 ≤ p < max {2, α}` the bound at `p = max {2, α}` is used.
* The statement holds for every `α > 1`, not only `1 < α < 2`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section Young

/-- `α` and `α / (α - 1)` are Hölder conjugate for `α > 1`. -/
theorem holderConjugate_div_sub_one {α : ℝ} (hα : 1 < α) : α.HolderConjugate (α / (α - 1)) :=
  (Real.holderConjugate_iff_eq_conjExponent hα).2 rfl

/-- Young's inequality in the form used for the moment generating function: for `α > 1`,
`β = α / (α - 1)` and `s, u ≥ 0`, `s u ≤ (4s) ^ β + u ^ α / 4`. -/
theorem mul_le_rpow_conj_add_rpow_div_four {α s u : ℝ} (hα : 1 < α) (hs : 0 ≤ s)
    (hu : 0 ≤ u) : s * u ≤ (4 * s) ^ (α / (α - 1)) + u ^ α / 4 := by
  have hβ : 1 ≤ α / (α - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hy := Real.young_inequality_of_nonneg (a := u / 4) (b := 4 * s) (by positivity)
    (by positivity) (holderConjugate_div_sub_one hα)
  have h4 : (4 : ℝ) ≤ 4 ^ α := by
    conv_lhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.le
  have h1 : (u / 4) ^ α / α ≤ u ^ α / 4 := by
    rw [Real.div_rpow hu (by norm_num), div_div, div_le_div_iff₀ (by positivity) four_pos]
    have : 0 ≤ u ^ α := by positivity
    have : 4 ≤ 4 ^ α * α := by nlinarith
    nlinarith
  have h2 : (4 * s) ^ (α / (α - 1)) / (α / (α - 1)) ≤ (4 * s) ^ (α / (α - 1)) :=
    div_le_self (by positivity) hβ
  have e : s * u = u / 4 * (4 * s) := by ring
  rw [e]
  linarith

end Young

section OneVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α k : ℝ}
  {X : Ω → ℝ}

/-- The exponential moment for `α > 1`: with `k > ‖X‖_{ψ_α}` and `l ≥ 0`,
`E e^{l|X|} ≤ 2 e^{(4 l k) ^ β}`, `β = α / (α - 1)`. -/
theorem lintegral_exp_mul_abs_le_of_one_lt (hα : 1 < α)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |X ω|)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp ((4 * (l * k)) ^ (α / (α - 1)))) := by
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |X ω|)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((4 * (l * k)) ^ (α / (α - 1)))) *
          ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hy := mul_le_rpow_conj_add_rpow_div_four hα (mul_nonneg hl hk0.le)
          (div_nonneg (abs_nonneg (X ω)) hk0.le)
        have e : l * k * (|X ω| / k) = l * |X ω| := by field_simp
        have : 0 ≤ (|X ω| / k) ^ α := by positivity
        rw [e] at hy
        linarith
    _ = ENNReal.ofReal (Real.exp ((4 * (l * k)) ^ (α / (α - 1)))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp ((4 * (l * k)) ^ (α / (α - 1)))) * 2 := by
        gcongr
        exact lintegral_exp_rpow_le_two (by linarith) hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The exponential remainder for `α > 1` at small `λ`: with `k > ‖X‖_{ψ_α}`, `l ≥ 0` and
`(4 l k) ^ β ≤ 1`, `E(e^{l|X|} - 1 - l|X|) ≤ e c_α l² k²`. -/
theorem lintegral_exp_sub_le_of_one_lt (hα : 1 < α)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) {l : ℝ} (hl : 0 ≤ l)
    (hsmall : (4 * (l * k)) ^ (α / (α - 1)) ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |X ω|) - 1 - l * |X ω|) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 * subWeibullSqConst α * l ^ 2 * k ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hc := subWeibullSqConst_pos hα0
  set M := Real.exp 1 * subWeibullSqConst α / 2 * l ^ 2 * k ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal M * ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hM0]
        refine ENNReal.ofReal_le_ofReal ?_
        set u := |X ω| / k with hu
        have hu0 : 0 ≤ u := by positivity
        have hv : 0 ≤ u ^ α := by positivity
        have hw0 : 0 ≤ l * |X ω| := mul_nonneg hl (abs_nonneg _)
        have hy := mul_le_rpow_conj_add_rpow_div_four hα (mul_nonneg hl hk0.le) hu0
        have e : l * k * u = l * |X ω| := by rw [hu]; field_simp
        rw [e] at hy
        have hw1 : l * |X ω| ≤ 1 + u ^ α / 4 := by linarith
        have h1 := exp_sub_one_sub_le_sq_mul_exp hw0
        have hu2 : u ^ 2 ≤ subWeibullSqConst α * Real.exp (u ^ α / 2) :=
          sq_le_mul_exp_half_rpow hα0 hu0
        have hw2 : (l * |X ω|) ^ 2 = l ^ 2 * k ^ 2 * u ^ 2 := by
          rw [hu, div_pow, mul_pow]
          field_simp
        have he : Real.exp (l * |X ω|) ≤ Real.exp 1 * Real.exp (u ^ α / 4) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 hw1
        have he2 : Real.exp (u ^ α / 2) * Real.exp (u ^ α / 4) ≤ Real.exp (u ^ α) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        calc Real.exp (l * |X ω|) - 1 - l * |X ω|
            ≤ (l * |X ω|) ^ 2 * Real.exp (l * |X ω|) / 2 := h1
          _ ≤ l ^ 2 * k ^ 2 * (subWeibullSqConst α * Real.exp (u ^ α / 2)) *
                (Real.exp 1 * Real.exp (u ^ α / 4)) / 2 := by
              rw [hw2]
              gcongr
          _ = M * (Real.exp (u ^ α / 2) * Real.exp (u ^ α / 4)) := by rw [hM]; ring
          _ ≤ M * Real.exp (u ^ α) := mul_le_mul_of_nonneg_left he2 hM0
    _ = ENNReal.ofReal M * ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M * 2 := by
        gcongr
        exact lintegral_exp_rpow_le_two hα0 hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hM0, hM]
        congr 1
        ring

end OneVariable

section Mgf

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α k : ℝ}
  {X : Ω → ℝ}

/-- **The moment generating function of a sub-Weibull variable, `α > 1`.** For a mean-zero `X`
with `‖X‖_{ψ_α} < k` and every real `t`, `e^{tX}` is integrable and
`E e^{tX} ≤ exp (e c_α t² k² + 2 (4 |t| k) ^ β)`, `β = α / (α - 1)`,
`c_α = subWeibullSqConst α`. For `(4 |t| k) ^ β ≤ 1` this is the bound
`E e^{tX} ≤ exp E(e^{|t||X|} - 1 - |t||X|)` with `lintegral_exp_sub_le_of_one_lt`; otherwise
`E e^{tX} ≤ E e^{|t||X|} ≤ 2 e^{(4 |t| k) ^ β}` (`lintegral_exp_mul_abs_le_of_one_lt`). -/
theorem mgf_le_of_one_lt (hα : 1 < α) (hXm : Measurable X) (hmean : ∫ ω, X ω ∂μ = 0)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ Real.exp (Real.exp 1 * subWeibullSqConst α * t ^ 2 * k ^ 2 +
        2 * (4 * (|t| * k)) ^ (α / (α - 1))) := by
  have hα0 : 0 < α := by linarith
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hc := subWeibullSqConst_pos hα0
  set y := (4 * (|t| * k)) ^ (α / (α - 1)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hX1 := integrable_of_orliczNorm_psiExp_lt hα0 hXm.aemeasurable hk
  have hE1 := lintegral_exp_mul_abs_le_of_one_lt hα hk (abs_nonneg t)
  have hgm : Measurable fun ω => Real.exp (|t| * |X ω|) := by fun_prop
  have hgi : Integrable (fun ω => Real.exp (|t| * |X ω|)) μ := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : ∫⁻ ω, ‖Real.exp (|t| * |X ω|)‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (|t| * |X ω|)) ∂μ :=
      lintegral_congr fun ω => Real.eNorm_of_nonneg (Real.exp_pos _).le
    rw [this]
    exact hE1.trans_lt ENNReal.ofReal_lt_top
  have hpt : ∀ ω, Real.exp (t * X ω) ≤ Real.exp (|t| * |X ω|) := fun ω => by
    refine Real.exp_le_exp.2 ?_
    rw [← abs_mul]
    exact le_abs_self _
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    refine hgi.mono' (by fun_prop : Measurable fun ω => Real.exp (t * X ω)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt ω
  refine ⟨hint, ?_⟩
  have hA0 : 0 ≤ Real.exp 1 * subWeibullSqConst α * t ^ 2 * k ^ 2 := by positivity
  by_cases hs : y ≤ 1
  · -- small `|t|`: the exponential remainder
    have hsmall : (4 * (|t| * k)) ^ (α / (α - 1)) ≤ 1 := hs
    have hR := lintegral_exp_sub_le_of_one_lt hα hk (abs_nonneg t) hsmall
    have hRfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (|t| * |X ω|) - 1 - |t| * |X ω|) ∂μ ≠ ⊤ :=
      (hR.trans_lt ENNReal.ofReal_lt_top).ne
    have hRreal : (∫⁻ ω, ENNReal.ofReal (Real.exp (|t| * |X ω|) - 1 - |t| * |X ω|) ∂μ).toReal
        ≤ Real.exp 1 * subWeibullSqConst α * |t| ^ 2 * k ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hR
    rw [sq_abs] at hRreal
    have hgoal : mgf X μ t ≤ Real.exp (Real.exp 1 * subWeibullSqConst α * t ^ 2 * k ^ 2) := by
      rcases le_total 0 t with ht | ht
      · have h := (mgf_sub_integral_le hXm.aemeasurable hX1 ht (by
          rwa [abs_of_nonneg ht] at hRfin)).2
        have e : (fun ω => X ω - ∫ ω', X ω' ∂μ) = X := by
          funext ω
          rw [hmean, sub_zero]
        rw [e] at h
        refine h.trans (Real.exp_le_exp.2 ?_)
        rwa [abs_of_nonneg ht] at hRreal
      · have hneg : mgf X μ t = mgf (-X) μ (-t) := by rw [mgf_neg, neg_neg]
        have hmean' : ∫ ω, (-X) ω ∂μ = 0 := by
          simp only [Pi.neg_apply, integral_neg, hmean, neg_zero]
        have hRfin' : ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * |(-X) ω|) - 1 - -t * |(-X) ω|) ∂μ
            ≠ ⊤ := by
          simp only [Pi.neg_apply, abs_neg]
          rwa [abs_of_nonpos ht] at hRfin
        have h := (mgf_sub_integral_le (Y := -X) hXm.neg.aemeasurable hX1.neg (neg_nonneg.2 ht)
          hRfin').2
        have e : (fun ω => (-X) ω - ∫ ω', (-X) ω' ∂μ) = -X := by
          funext ω
          rw [hmean', sub_zero]
        rw [e] at h
        rw [hneg]
        refine h.trans (Real.exp_le_exp.2 ?_)
        simp only [Pi.neg_apply, abs_neg]
        rwa [abs_of_nonpos ht] at hRreal
    exact hgoal.trans (Real.exp_le_exp.2 (by linarith))
  · -- large `|t|`: the exponential moment
    rw [not_le] at hs
    have h1 : mgf X μ t ≤ ∫ ω, Real.exp (|t| * |X ω|) ∂μ := integral_mono hint hgi hpt
    have h2 : ∫ ω, Real.exp (|t| * |X ω|) ∂μ ≤ 2 * Real.exp y := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
        hgm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE1
    have h3 : 2 * Real.exp y ≤ Real.exp (2 * y) := by
      rw [two_mul y, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have := Real.exp_one_gt_d9
      have := Real.exp_le_exp.2 hs.le
      linarith
    refine h1.trans (h2.trans (h3.trans (Real.exp_le_exp.2 ?_)))
    linarith

end Mgf

section Tail

/-- `(α - 1) (β - 1) = 1` for `β = α / (α - 1)`, `α > 1`. -/
theorem sub_one_mul_div_sub_one_sub_one {α : ℝ} (hα : 1 < α) :
    (α - 1) * (α / (α - 1) - 1) = 1 := by
  have : α - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `(x / c) ^ (α - 1) x / 2 = x ^ α / (2 c ^ (α - 1))` for `α > 0`, `x ≥ 0`, `c > 0`. -/
theorem rpow_sub_one_mul_div_two {α x c : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hc : 0 < c) :
    (x / c) ^ (α - 1) * x / 2 = x ^ α / (2 * c ^ (α - 1)) := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp [Real.zero_rpow hα.ne']
  rw [Real.div_rpow hx (hc.le), Real.rpow_sub_one hx0.ne']
  have : 0 < c ^ (α - 1) := Real.rpow_pos_of_pos hc _
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α : ℝ} {a k : Fin n → ℝ}

/-- One-sided **tail bound for weighted sums**, `α > 1`: with `kᵢ > ‖Xᵢ‖_{ψ_α}`,
`s₂ = ∑ (aᵢ kᵢ)² > 0`, `T = ∑ |aᵢ kᵢ| ^ β > 0`, `β = α / (α - 1)`, `A = e c_α` and
`B = 2 · 4 ^ β`, for every `x ≥ 0`,
`P(∑ aᵢ Xᵢ ≥ x) ≤ e^{-x² / (8 A s₂)} + e^{-x ^ α / (2 (4 B T) ^ (α - 1))}`. -/
theorem measureReal_le_sum_le_of_one_lt (hα : 1 < α) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i))
    (hS : 0 < ∑ i, (a i * k i) ^ 2) (hT : 0 < ∑ i, |a i * k i| ^ (α / (α - 1))) {x : ℝ}
    (hx : 0 ≤ x) :
    μ.real {ω | x ≤ ∑ i, a i * X i ω} ≤
      Real.exp (-(x ^ 2 / (8 * (Real.exp 1 * subWeibullSqConst α) * ∑ i, (a i * k i) ^ 2))) +
      Real.exp (-(x ^ α / (2 * (4 * (2 * 4 ^ (α / (α - 1))) *
        ∑ i, |a i * k i| ^ (α / (α - 1))) ^ (α - 1)))) := by
  have hα0 : 0 < α := by linarith
  have hc := subWeibullSqConst_pos hα0
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = α / (α - 1) := ⟨_, rfl⟩
  rw [← hβdef] at hT ⊢
  have hβ1 : 1 < β := by
    rw [hβdef, lt_div_iff₀ (by linarith)]
    linarith
  have hαβ : (α - 1) * (β - 1) = 1 := hβdef ▸ sub_one_mul_div_sub_one_sub_one hα
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp 1 * subWeibullSqConst α := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 4 ^ β := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : ℝ, S₂ = ∑ i, (a i * k i) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∑ i, |a i * k i| ^ β := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hS₂, ← hTdef]
  rw [← hS₂] at hS
  rw [← hTdef] at hT
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℝ, l₁ = x / (4 * A * S₂) := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : ℝ, l₂ = (x / (4 * B * T)) ^ (α - 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min l₁ l₂ := ⟨_, rfl⟩
  have hl₁0 : 0 ≤ l₁ := by rw [hl₁]; positivity
  have hl₂0 : 0 ≤ l₂ := by rw [hl₂]; positivity
  have hl0 : 0 ≤ l := hl ▸ le_min hl₁0 hl₂0
  have hll₁ : l ≤ l₁ := hl ▸ min_le_left _ _
  have hll₂ : l ≤ l₂ := hl ▸ min_le_right _ _
  -- the moment generating function of the sum
  have hY : ∀ i, Integrable (fun ω => Real.exp (l * (a i * X i ω))) μ ∧
      mgf (fun ω => a i * X i ω) μ l ≤ Real.exp (A * (a i * l) ^ 2 * k i ^ 2 +
        2 * (4 * (|a i * l| * k i)) ^ β) := by
    intro i
    obtain ⟨h1, h2⟩ := mgf_le_of_one_lt hα (hXm i) (hmean i) (hk i) (a i * l)
    refine ⟨?_, ?_⟩
    · convert h1 using 2 with ω
      ring_nf
    · rw [mgf_const_mul, hA, hβdef]
      exact h2
  have hprod : ∏ i, mgf (fun ω => a i * X i ω) μ l ≤
      Real.exp (A * l ^ 2 * S₂ + B * l ^ β * T) := by
    calc ∏ i, mgf (fun ω => a i * X i ω) μ l
        ≤ ∏ i, Real.exp (A * (a i * l) ^ 2 * k i ^ 2 + 2 * (4 * (|a i * l| * k i)) ^ β) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => (hY i).2
      _ = Real.exp (∑ i, (A * (a i * l) ^ 2 * k i ^ 2 +
            2 * (4 * (|a i * l| * k i)) ^ β)) := (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          rw [Finset.sum_add_distrib, hS₂, hTdef, hB, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            have e : 4 * (|a i * l| * k i) = 4 * l * |a i * k i| := by
              have hk0 : 0 < k i := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hk i))
              rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_pos hk0]
              ring
            rw [e, Real.mul_rpow (by positivity) (abs_nonneg _),
              Real.mul_rpow (by norm_num) hl0]
            ring
  have hind' : iIndepFun (fun i ω => a i * X i ω) μ :=
    hind.comp (fun i (y : ℝ) => a i * y) fun i => measurable_const.mul measurable_id
  have hmgf : mgf (∑ i, fun ω => a i * X i ω) μ l = ∏ i, mgf (fun ω => a i * X i ω) μ l :=
    hind'.mgf_sum (fun i => (hXm i).const_mul (a i)) Finset.univ
  have hpos : 0 < ∏ i, mgf (fun ω => a i * X i ω) μ l :=
    Finset.prod_pos fun i _ => mgf_pos (hY i).1
  have hint : Integrable (fun ω => Real.exp (l * (∑ i, fun ω => a i * X i ω) ω)) μ := by
    by_contra h
    rw [← hmgf, mgf_undef h] at hpos
    exact lt_irrefl _ hpos
  have hch := measure_ge_le_exp_mul_mgf x hl0 hint
  have hset : {ω | x ≤ (∑ i, fun ω => a i * X i ω) ω} = {ω | x ≤ ∑ i, a i * X i ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset, hmgf] at hch
  -- the exponent
  have hq1 : A * l ^ 2 * S₂ ≤ l * x / 4 := by
    have : l * (4 * A * S₂) ≤ x := by
      have h := mul_le_mul_of_nonneg_right hll₁ (by positivity : (0 : ℝ) ≤ 4 * A * S₂)
      rw [hl₁, div_mul_cancel₀ _ (by positivity)] at h
      exact h
    nlinarith
  have hq2 : B * l ^ β * T ≤ l * x / 4 := by
    have hsplit : l ^ β = l * l ^ (β - 1) := by
      rw [← Real.rpow_one_add' hl0 (by linarith)]
      ring_nf
    have hpow : l ^ (β - 1) ≤ x / (4 * B * T) := by
      calc l ^ (β - 1) ≤ l₂ ^ (β - 1) := Real.rpow_le_rpow hl0 hll₂ (by linarith)
        _ = x / (4 * B * T) := by
            rw [hl₂, ← Real.rpow_mul (by positivity), hαβ, Real.rpow_one]
    rw [hsplit]
    have : l ^ (β - 1) * (4 * B * T) ≤ x := by
      rwa [le_div_iff₀ (by positivity)] at hpow
    nlinarith [mul_nonneg hl0 (Real.rpow_nonneg hl0 (β - 1))]
  have hexp : Real.exp (-l * x) * ∏ i, mgf (fun ω => a i * X i ω) μ l ≤
      Real.exp (-(l * x / 2)) := by
    calc Real.exp (-l * x) * ∏ i, mgf (fun ω => a i * X i ω) μ l
        ≤ Real.exp (-l * x) * Real.exp (A * l ^ 2 * S₂ + B * l ^ β * T) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = Real.exp (-l * x + (A * l ^ 2 * S₂ + B * l ^ β * T)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine hch.trans (hexp.trans ?_)
  have e1 : l₁ * x / 2 = x ^ 2 / (8 * A * S₂) := by
    rw [hl₁]
    field_simp
    ring
  have e2 : l₂ * x / 2 = x ^ α / (2 * (4 * B * T) ^ (α - 1)) := by
    rw [hl₂]
    exact rpow_sub_one_mul_div_two hα0 hx (by positivity)
  have p1 := Real.exp_pos (-(x ^ 2 / (8 * A * S₂)))
  have p2 := Real.exp_pos (-(x ^ α / (2 * (4 * B * T) ^ (α - 1))))
  rcases min_choice l₁ l₂ with h | h <;> rw [← hl] at h <;> rw [h]
  · rw [show -(l₁ * x / 2) = -(x ^ 2 / (8 * A * S₂)) by rw [e1]]
    linarith
  · rw [show -(l₂ * x / 2) = -(x ^ α / (2 * (4 * B * T) ^ (α - 1))) by rw [e2]]
    linarith

/-- Two-sided **tail bound for weighted sums**, `α > 1`: under the hypotheses of
`measureReal_le_sum_le_of_one_lt`, for every `x ≥ 0`,
`P(|∑ aᵢ Xᵢ| ≥ x) ≤ 2 e^{-x² / (8 A s₂)} + 2 e^{-x ^ α / (2 (4 B T) ^ (α - 1))}`. -/
theorem meas_le_abs_sum_le_of_one_lt (hα : 1 < α) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i))
    (hS : 0 < ∑ i, (a i * k i) ^ 2) (hT : 0 < ∑ i, |a i * k i| ^ (α / (α - 1))) {x : ℝ}
    (hx : 0 ≤ x) :
    μ {ω | x ≤ |∑ i, a i * X i ω|} ≤ ENNReal.ofReal
      (2 * Real.exp (-(x ^ 2 / (8 * (Real.exp 1 * subWeibullSqConst α) *
          ∑ i, (a i * k i) ^ 2))) +
        2 * Real.exp (-(x ^ α / (2 * (4 * (2 * 4 ^ (α / (α - 1))) *
          ∑ i, |a i * k i| ^ (α / (α - 1))) ^ (α - 1))))) := by
  have h1 := measureReal_le_sum_le_of_one_lt hα hXm hind hmean hk hS hT hx
  have hS' : 0 < ∑ i, ((-a) i * k i) ^ 2 := by
    simpa only [Pi.neg_apply, neg_mul, neg_sq] using hS
  have hT' : 0 < ∑ i, |(-a) i * k i| ^ (α / (α - 1)) := by
    simpa only [Pi.neg_apply, neg_mul, abs_neg] using hT
  have h2 := measureReal_le_sum_le_of_one_lt (a := -a) hα hXm hind hmean hk hS' hT' hx
  simp only [Pi.neg_apply, neg_mul, neg_sq, abs_neg] at h2
  have hsub : {ω | x ≤ |∑ i, a i * X i ω|} ⊆
      {ω | x ≤ ∑ i, a i * X i ω} ∪ {ω | x ≤ ∑ i, -(a i * X i ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_abs'.1 hω with h | h
    · right
      rw [Finset.sum_neg_distrib]
      linarith
    · left
      exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end Tail

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α : ℝ} {a k : Fin n → ℝ}

/-- The coefficient `2e √(8 c_α)` of `√p ‖b‖₂` in `lpNorm_sum_le_of_one_lt`. -/
noncomputable def subWeibullConjConstS (α : ℝ) : ℝ := 2 * Real.exp 1 * √(8 * subWeibullSqConst α)

/-- The coefficient `2e (4 / (α e)) ^ (1 / α) (8 · 4 ^ β) ^ ((α - 1) / α)` of
`p ^ (1 / α) ‖b‖_β` in `lpNorm_sum_le_of_one_lt`, `β = α / (α - 1)`. -/
noncomputable def subWeibullConjConstB (α : ℝ) : ℝ :=
  2 * Real.exp 1 * (4 / α / Real.exp 1) ^ (1 / α) *
    (4 * (2 * 4 ^ (α / (α - 1)))) ^ ((α - 1) / α)

/-- The constant `C(α) = max {2, α} (C_σ(α) + C_β(α))` of `subWeibullSumMomentBoundConj_const`
(this library's; not optimized). -/
noncomputable def subWeibullConjMomentConst (α : ℝ) : ℝ :=
  max 2 α * (subWeibullConjConstS α + subWeibullConjConstB α)

theorem subWeibullConjConstS_nonneg (α : ℝ) : 0 ≤ subWeibullConjConstS α := by
  unfold subWeibullConjConstS
  positivity

theorem subWeibullConjConstB_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ subWeibullConjConstB α := by
  unfold subWeibullConjConstB
  positivity

theorem subWeibullConjMomentConst_nonneg {α : ℝ} (hα : 0 < α) :
    0 ≤ subWeibullConjMomentConst α := by
  have := subWeibullConjConstS_nonneg α
  have := subWeibullConjConstB_nonneg hα
  have : (0 : ℝ) ≤ max 2 α := le_max_of_le_left zero_le_two
  unfold subWeibullConjMomentConst
  positivity

/-- The layer-cake integration of `meas_le_abs_sum_le_of_one_lt`: for `p ≥ max {2, α}`,
`E|∑ aᵢ Xᵢ| ^ p ≤ 2e (8 A s₂ p / e) ^ (p / 2) + 2e (4 (4 B T) ^ (α - 1) p / (α e)) ^ (p / α)`,
written with the exponential rates of the tail bound. -/
theorem lintegral_abs_sum_rpow_le_of_one_lt (hα : 1 < α) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i))
    (hS : 0 < ∑ i, (a i * k i) ^ 2) (hT : 0 < ∑ i, |a i * k i| ^ (α / (α - 1))) {p : ℝ}
    (hp2 : 2 ≤ p) (hpα : α ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ ≤
      ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / 2) / (Real.exp 1 *
        (1 / (8 * (Real.exp 1 * subWeibullSqConst α) * ∑ i, (a i * k i) ^ 2)))) ^ (p / 2))) +
      ENNReal.ofReal (2 * (Real.exp 1 * (2 * (p / α) / (Real.exp 1 *
        (1 / (2 * (4 * (2 * 4 ^ (α / (α - 1))) *
          ∑ i, |a i * k i| ^ (α / (α - 1))) ^ (α - 1))))) ^ (p / α))) := by
  have hα0 : 0 < α := by linarith
  have hp0 : 0 < p := by linarith
  have hc := subWeibullSqConst_pos hα0
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℝ,
      b = 1 / (8 * (Real.exp 1 * subWeibullSqConst α) * ∑ i, (a i * k i) ^ 2) := ⟨_, rfl⟩
  obtain ⟨bα, hbα⟩ : ∃ b : ℝ, b = 1 / (2 * (4 * (2 * 4 ^ (α / (α - 1))) *
      ∑ i, |a i * k i| ^ (α / (α - 1))) ^ (α - 1)) := ⟨_, rfl⟩
  rw [← hb₂, ← hbα]
  have hb₂0 : 0 < b₂ := by rw [hb₂]; positivity
  have hbα0 : 0 < bα := by rw [hbα]; positivity
  have hSm : Measurable fun ω => |∑ i, a i * X i ω| :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => (hXm i).const_mul _)
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) with hw
  have hwm : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (2 : ℝ))) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  have hm2 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun ω => abs_nonneg _)
    hSm.aemeasurable hp0]
  have hstep : ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, a i * X i ω|} * w t ≤
      ∫⁻ t in Ioi 0, (ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (2 : ℝ))) * w t +
        ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    have h := meas_le_abs_sum_le_of_one_lt hα hXm hind hmean hk hS hT ht0
    have e1 : -(t ^ 2 / (8 * (Real.exp 1 * subWeibullSqConst α) * ∑ i, (a i * k i) ^ 2)) =
        -b₂ * t ^ (2 : ℝ) := by
      rw [hb₂, show t ^ (2 : ℝ) = t ^ 2 by norm_cast]
      ring
    have e2 : -(t ^ α / (2 * (4 * (2 * 4 ^ (α / (α - 1))) *
        ∑ i, |a i * k i| ^ (α / (α - 1))) ^ (α - 1))) = -bα * t ^ α := by
      rw [hbα]
      ring
    rw [e1, e2] at h
    calc μ {ω | t < |∑ i, a i * X i ω|} * w t
        ≤ μ {ω | t ≤ |∑ i, a i * X i ω|} * w t := by
          gcongr
          exact le_of_lt
      _ ≤ ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (2 : ℝ)) +
            2 * Real.exp (-bα * t ^ α)) * w t := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, a i * X i ω|} * w t
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, (ENNReal.ofReal
          (2 * Real.exp (-b₂ * t ^ (2 : ℝ))) * w t +
          ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t) := by gcongr
    _ = ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (2 : ℝ))) * w t) +
        ENNReal.ofReal p * (∫⁻ t in Ioi 0,
          ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t) := by
        rw [lintegral_add_left hm1, mul_add]
    _ ≤ _ := by
        gcongr
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb₂0 two_pos hp2
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hbα0 hα0 hpα

/-- **Moment bound for weighted sums**, `α > 1`, `p ≥ max {2, α}`: with `kᵢ > ‖Xᵢ‖_{ψ_α}`,
`s₂ = ∑ (aᵢ kᵢ)² > 0` and `T = ∑ |aᵢ kᵢ| ^ β > 0` (`β = α / (α - 1)`),
`‖∑ aᵢ Xᵢ‖_p ≤ C_σ(α) √p √s₂ + C_β(α) p ^ (1 / α) T ^ ((α - 1) / α)`; note
`T ^ ((α - 1) / α) = ‖(aᵢ kᵢ)ᵢ‖_β`. -/
theorem lpNorm_sum_le_of_one_lt (hα : 1 < α) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i))
    (hS : 0 < ∑ i, (a i * k i) ^ 2) (hT : 0 < ∑ i, |a i * k i| ^ (α / (α - 1))) {p : ℝ}
    (hp2 : 2 ≤ p) (hpα : α ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (subWeibullConjConstS α * √p * √(∑ i, (a i * k i) ^ 2) +
        subWeibullConjConstB α * p ^ (1 / α) *
          (∑ i, |a i * k i| ^ (α / (α - 1))) ^ ((α - 1) / α)) := by
  have hα0 : 0 < α := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hc := subWeibullSqConst_pos hα0
  have he : 1 ≤ 2 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
  obtain ⟨S₂, hS₂⟩ : ∃ S : ℝ, S = ∑ i, (a i * k i) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = ∑ i, |a i * k i| ^ (α / (α - 1)) := ⟨_, rfl⟩
  have hmom := lintegral_abs_sum_rpow_le_of_one_lt hα hXm hind hmean hk hS hT hp2 hpα
  rw [← hS₂, ← hTd] at hmom ⊢
  rw [← hS₂] at hS
  rw [← hTd] at hT
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ, A = 2 * (Real.exp 1 * (2 * (p / 2) / (Real.exp 1 *
      (1 / (8 * (Real.exp 1 * subWeibullSqConst α) * S₂)))) ^ (p / 2)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ, A = 2 * (Real.exp 1 * (2 * (p / α) / (Real.exp 1 *
      (1 / (2 * (4 * (2 * 4 ^ (α / (α - 1))) * T) ^ (α - 1))))) ^ (p / α)) := ⟨_, rfl⟩
  rw [← hA₁, ← hA₂] at hmom
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hq : 1 / p ≤ 1 := (div_le_one hp0).2 hp1
  have hroot : (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (A₁ ^ (1 / p) + A₂ ^ (1 / p)) := by
    calc _ ≤ (ENNReal.ofReal A₁ + ENNReal.ofReal A₂) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmom (by positivity)
      _ ≤ ENNReal.ofReal A₁ ^ (1 / p) + ENNReal.ofReal A₂ ^ (1 / p) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hq
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA₁0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₂0 (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine hroot.trans (ENNReal.ofReal_le_ofReal ?_)
  have r1 : A₁ ^ (1 / p) ≤ subWeibullConjConstS α * √p * √S₂ := by
    have ez : 2 * (p / 2) / (Real.exp 1 * (1 / (8 * (Real.exp 1 * subWeibullSqConst α) * S₂))) =
        8 * subWeibullSqConst α * p * S₂ := by
      field_simp
    rw [hA₁, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le he (by positivity) hp1).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      subWeibullConjConstS]
    ring
  have r2 : A₂ ^ (1 / p) ≤ subWeibullConjConstB α * p ^ (1 / α) * T ^ ((α - 1) / α) := by
    have ez : 2 * (p / α) / (Real.exp 1 *
        (1 / (2 * (4 * (2 * 4 ^ (α / (α - 1))) * T) ^ (α - 1)))) =
        4 / α / Real.exp 1 * p * (4 * (2 * 4 ^ (α / (α - 1))) * T) ^ (α - 1) := by
      field_simp
      ring
    rw [hA₂, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le he (by positivity) hp1).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) hT.le, subWeibullConjConstB]
    rw [show (α - 1) * (1 / α) = (α - 1) / α by ring]
    ring
  linarith

end Moments

section Main

theorem subWeibullConjMomentConst_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullConjMomentConst α := by
  have hS : 0 < subWeibullConjConstS α := by
    have := subWeibullSqConst_pos hα
    unfold subWeibullConjConstS
    positivity
  have := subWeibullConjConstB_nonneg hα
  have : (0 : ℝ) < max 2 α := lt_max_of_lt_left two_pos
  unfold subWeibullConjMomentConst
  positivity

/-- The moment inequality used in the proof of **Theorem 3.1** (pp. 1437–1438) in the case
`α > 1`, `β(α) = α / (α - 1)`: for independent mean-zero `X₁, …, Xₙ` with `‖Xᵢ‖_{ψ_α} < ∞`,
every `a ∈ ℝⁿ` and every `p ≥ 1`,
`‖∑ aᵢ Xᵢ‖_p ≤ C (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_{β(α)})`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`, with
`‖b‖_β = (∑ |bᵢ| ^ β) ^ (1 / β)` and `1 / β = (α - 1) / α`. The statement is vacuous unless
`α > 1`; the case `0 < α ≤ 1` is `SubWeibullSumMomentBound`. The paper takes the inequality from
Latała (1997, Theorem 2 and Example 3.3); `subWeibullSumMomentBoundConj_const` proves it. -/
def SubWeibullSumMomentBoundConj (α C : ℝ) : Prop :=
  1 < α → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) →
    ∀ (a : Fin n → ℝ) (p : ℝ), 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (C * (√p * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) +
          p ^ (1 / α) * (∑ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ^ (α / (α - 1))) ^
            ((α - 1) / α)))

/-- **The moment inequality for weighted sums, `α > 1`**:
`SubWeibullSumMomentBoundConj α C(α)` with `C(α) = subWeibullConjMomentConst α`. The proof
bounds the moment generating functions (`mgf_le_of_one_lt`), applies the Chernoff bound
(`meas_le_abs_sum_le_of_one_lt`), integrates the tail for `p ≥ max {2, α}`
(`lpNorm_sum_le_of_one_lt`), uses the bound at `p = max {2, α}` for smaller `p`, and lets
`kᵢ ↓ ‖Xᵢ‖_{ψ_α}`. The constant is this library's, not the paper's. -/
theorem subWeibullSumMomentBoundConj_const (α : ℝ) :
    SubWeibullSumMomentBoundConj α (subWeibullConjMomentConst α) := by
  intro hα Ω _ μ _ n X hXm hind hmean hfin a p hp
  have hα0 : 0 < α := by linarith
  have hp0 : 0 < p := by linarith
  have hβ0 : 0 < α / (α - 1) := div_pos hα0 (by linarith)
  have hγ0 : 0 < (α - 1) / α := div_pos (by linarith) hα0
  set K : Fin n → ℝ := fun i => (orliczNorm (psiExp α) (X i) μ).toReal with hK
  have hK0 : ∀ i, 0 ≤ K i := fun i => ENNReal.toReal_nonneg
  have hSm : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  by_cases ha : ∀ i, a i = 0
  · have h0 : ∀ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) = 0 := by
      intro ω
      simp [ha, Real.zero_rpow hp0.ne']
    rw [lintegral_congr h0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  set C := subWeibullConjMomentConst α with hCdef
  set CS := subWeibullConjConstS α with hCS
  set CB := subWeibullConjConstB α with hCB
  have hCS0 : 0 ≤ CS := subWeibullConjConstS_nonneg α
  have hCB0 : 0 ≤ CB := subWeibullConjConstB_nonneg hα0
  set p₀ := max 2 α with hp₀
  have hp₀1 : 1 ≤ p₀ := le_max_of_le_left one_le_two
  have hC : C = p₀ * (CS + CB) := rfl
  set g : ℝ → ℝ := fun ε => C * (√p * √(∑ i, (a i * (K i + ε)) ^ 2) +
    p ^ (1 / α) * (∑ i, |a i * (K i + ε)| ^ (α / (α - 1))) ^ ((α - 1) / α)) with hg
  have hc1 : Continuous fun y : ℝ => y ^ (α / (α - 1)) := Real.continuous_rpow_const hβ0.le
  have hc2 : Continuous fun y : ℝ => y ^ ((α - 1) / α) := Real.continuous_rpow_const hγ0.le
  have hgc : ContinuousAt g 0 := by
    refine Continuous.continuousAt ?_
    rw [hg]
    refine continuous_const.mul (Continuous.add (continuous_const.mul ?_) (continuous_const.mul
      (hc2.comp (continuous_finsetSum _ fun i _ => hc1.comp ?_))))
    · exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => by fun_prop)
    · fun_prop
  have hε : ∀ ε : ℝ, 0 < ε → (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (g ε) := by
    intro ε hε
    set k : Fin n → ℝ := fun i => K i + ε with hkdef
    have hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i) := fun i =>
      lt_ofReal_toReal_add (hfin i) hε
    have hkj : 0 < k j := by positivity
    have hS : 0 < ∑ i, (a i * k i) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩
    have hT : 0 < ∑ i, |a i * k i| ^ (α / (α - 1)) :=
      Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ j,
        Real.rpow_pos_of_pos (abs_pos.2 (mul_ne_zero hj hkj.ne')) _⟩
    have hgε : g ε = C * (√p * √(∑ i, (a i * k i) ^ 2) +
        p ^ (1 / α) * (∑ i, |a i * k i| ^ (α / (α - 1))) ^ ((α - 1) / α)) := rfl
    rw [hgε]
    set s := √(∑ i, (a i * k i) ^ 2) with hs
    set u := (∑ i, |a i * k i| ^ (α / (α - 1))) ^ ((α - 1) / α) with hu
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hu0 : 0 ≤ u := by positivity
    have hsp : 1 ≤ √p := Real.one_le_sqrt.2 hp
    have hpα : 1 ≤ p ^ (1 / α) := Real.one_le_rpow hp (by positivity)
    by_cases hbig : 2 ≤ p ∧ α ≤ p
    · refine (lpNorm_sum_le_of_one_lt hα hXm hind hmean hk hS hT hbig.1 hbig.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 : CS * √p * s ≤ C * (√p * s) := by
        rw [hC]
        have : CS ≤ p₀ * (CS + CB) := by nlinarith
        have h0 : 0 ≤ √p * s := by positivity
        nlinarith
      have h2 : CB * p ^ (1 / α) * u ≤ C * (p ^ (1 / α) * u) := by
        rw [hC]
        have : CB ≤ p₀ * (CS + CB) := by nlinarith
        have h0 : 0 ≤ p ^ (1 / α) * u := by positivity
        nlinarith
      linarith
    · have hpp₀ : p ≤ p₀ := by
        rw [not_and_or, not_le, not_le] at hbig
        rcases hbig with h | h
        · exact h.le.trans (le_max_left _ _)
        · exact h.le.trans (le_max_right _ _)
      refine (lintegral_rpow_rpow_inv_mono hSm hp0 hpp₀).trans
        ((lpNorm_sum_le_of_one_lt hα hXm hind hmean hk hS hT (le_max_left _ _)
          (le_max_right _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
      have hq1 : √p₀ ≤ p₀ := by
        have h := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ p₀)
        have := Real.one_le_sqrt.2 hp₀1
        nlinarith
      have hq2 : p₀ ^ (1 / α) ≤ p₀ := Real.rpow_le_self_of_one_le hp₀1
        ((div_le_one hα0).2 hα.le)
      have h1 : CS * √p₀ * s ≤ p₀ * CS * (√p * s) := by
        have h3 : √p₀ ≤ p₀ * √p := hq1.trans (le_mul_of_one_le_right (by linarith) hsp)
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ CS * s)
        nlinarith
      have h2 : CB * p₀ ^ (1 / α) * u ≤ p₀ * CB * (p ^ (1 / α) * u) := by
        have h3 : p₀ ^ (1 / α) ≤ p₀ * p ^ (1 / α) :=
          hq2.trans (le_mul_of_one_le_right (by linarith) hpα)
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ CB * u)
        nlinarith
      have h4 : p₀ * CS * (√p * s) + p₀ * CB * (p ^ (1 / α) * u) ≤
          C * (√p * s + p ^ (1 / α) * u) := by
        rw [hC]
        have : 0 ≤ p₀ * CS * (p ^ (1 / α) * u) := by positivity
        have : 0 ≤ p₀ * CB * (√p * s) := by positivity
        nlinarith
      linarith
  refine (le_ofReal_of_forall_pos hgc hε).trans_eq ?_
  simp only [hg, add_zero, hK]

end Main

section Theorem31

variable {α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}

/-- **Theorem 3.1** (p. 1397), norm bound, for `α > 1`: for independent mean-zero `Xᵢ` with
`‖Xᵢ‖_{ψ_α} < ∞`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ` and `‖b‖₂ > 0`,
`‖∑ aᵢ Xᵢ‖_{Ψ_{α, L}} ≤ 2 e C(α) ‖b‖₂` with `L = 4 ^ (1 / α) ‖b‖_{β(α)} / (2 ‖b‖₂)`,
`β(α) = α / (α - 1)` and `C(α) = subWeibullConjMomentConst α` (this library's constant). The
proof is Proposition C.1 applied to `subWeibullSumMomentBoundConj_const`. The paper's parameter
`L_n(α) = 4 ^ (1 / α) 4e ‖b‖_β / (√2 ‖b‖₂ C(α))` is written in terms of the paper's `C(α)` and
is not used here; by the monotonicity of the GBO norm in `L` the bound holds for every
`L' ≥ L`. -/
theorem orliczNorm_psiGBO_sum_le_of_one_lt (hα : 1 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) :
    orliczNorm (psiGBO α (4 ^ (1 / α) *
        (∑ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ^ (α / (α - 1))) ^ ((α - 1) / α) /
        (2 * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2))))
      (fun ω => ∑ i, a i * X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * subWeibullConjMomentConst α *
        √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) := by
  have hα0 : 0 < α := by linarith
  have hC := subWeibullConjMomentConst_pos hα0
  set B₂ := √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)
  set Bβ := (∑ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ^ (α / (α - 1))) ^
    ((α - 1) / α)
  have hBβ : 0 ≤ Bβ := by positivity
  have hS : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  have hL : 4 ^ (1 / α) * (subWeibullConjMomentConst α * Bβ) /
      (2 * (subWeibullConjMomentConst α * B₂)) ≤ 4 ^ (1 / α) * Bβ / (2 * B₂) := by
    rw [mul_comm (subWeibullConjMomentConst α) Bβ, mul_comm (subWeibullConjMomentConst α) B₂,
      ← mul_assoc, ← mul_assoc, mul_div_mul_right _ _ hC.ne']
  refine (orliczNorm_psiGBO_le_of_moment_of_le hα0 (mul_pos hC hb) (mul_nonneg hC.le hBβ) hL hS
    fun p hp => ?_).trans_eq (by ring_nf)
  refine (subWeibullSumMomentBoundConj_const α hα μ n X hXm hind hmean hfin a p hp).trans_eq
    (congrArg ENNReal.ofReal ?_)
  ring

/-- **Theorem 3.1** (p. 1397), the tail bound (3.1), for `α > 1`: under the hypotheses of
`orliczNorm_psiGBO_sum_le_of_one_lt`, for all `t ≥ 0`,
`P(|∑ aᵢ Xᵢ| ≥ 2 e C ‖b‖₂ √t + e 4 ^ (1 / α) C ‖b‖_{β(α)} t ^ (1 / α)) ≤ 2 e^{-t}`, with
`C = subWeibullConjMomentConst α`. In the paper's notation the second term is
`2e L_n^*(α) t ^ (1 / α) ‖b‖_β` with `L_n^* = L C ‖b‖₂ / ‖b‖_β` for the parameter `L` of the
norm bound. -/
theorem meas_abs_sum_ge_le_of_one_lt (hα : 1 < α)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    μ {ω | 2 * Real.exp 1 * subWeibullConjMomentConst α *
        √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) * √t +
        Real.exp 1 * 4 ^ (1 / α) * subWeibullConjMomentConst α *
          (∑ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ^ (α / (α - 1))) ^
            ((α - 1) / α) * t ^ (1 / α) ≤ |∑ i, a i * X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hα0 : 0 < α := by linarith
  have hC := subWeibullConjMomentConst_pos hα0
  have hnorm := orliczNorm_psiGBO_sum_le_of_one_lt hα hXm hind hmean hfin a hb
  set B₂ := √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)
  set Bβ := (∑ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ^ (α / (α - 1))) ^
    ((α - 1) / α)
  have hBβ : 0 ≤ Bβ := by positivity
  have hS : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  have hδ : 0 < 2 * Real.exp 1 * subWeibullConjMomentConst α * B₂ := by positivity
  have h := meas_ge_le_of_orliczNorm_psiGBO_le hα0 (by positivity) hS hδ hnorm ht
  convert h using 3 with ω
  field_simp

end Theorem31

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`. -/
private noncomputable abbrev coinConj : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`. -/
private noncomputable def signConj (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_signConj (b : Bool) : |signConj b| = 1 := by
  cases b <;> simp [signConj]

private theorem orliczNorm_psiExp_signConj_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) signConj coinConj < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  simp only [abs_signConj, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

private theorem orliczNorm_psiExp_signConj_pos {α : ℝ} (hα : 0 < α) :
    0 < (orliczNorm (psiExp α) signConj coinConj).toReal := by
  have hf := orliczNorm_psiExp_signConj_lt_top hα
  have h := lpNorm_le (μ := coinConj) hα hf le_rfl
  simp only [abs_signConj, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow] at h
  refine ENNReal.toReal_pos (fun h0 => ?_) hf.ne
  rw [h0, mul_zero] at h
  exact absurd h (by simp)

/-- Non-vacuity of Theorem 3.1 for `α > 1` (`orliczNorm_psiGBO_sum_le_of_one_lt`): for one
Rademacher variable (`n = 1`, `a = 1`) the hypotheses hold with `‖b‖₂ = ‖ε‖_{ψ_α} > 0`, and the
GBO norm bound follows. -/
example {α : ℝ} (hα : 1 < α) :
    orliczNorm (psiGBO α (4 ^ (1 / α) *
        (∑ _i : Fin 1, |1 * (orliczNorm (psiExp α) signConj coinConj).toReal| ^
          (α / (α - 1))) ^ ((α - 1) / α) /
        (2 * √(∑ _i : Fin 1, (1 * (orliczNorm (psiExp α) signConj coinConj).toReal) ^ 2))))
      (fun ω => ∑ _i : Fin 1, 1 * signConj ω) coinConj ≤
      ENNReal.ofReal (2 * Real.exp 1 * subWeibullConjMomentConst α *
        √(∑ _i : Fin 1, (1 * (orliczNorm (psiExp α) signConj coinConj).toReal) ^ 2)) := by
  have hα0 : 0 < α := by linarith
  refine orliczNorm_psiGBO_sum_le_of_one_lt (X := fun _ => signConj) hα
    (fun _ => measurable_of_finite _) iIndepFun.of_subsingleton ?_
    (fun _ => orliczNorm_psiExp_signConj_lt_top hα0) (fun _ => 1) ?_
  · intro _
    rw [coinConj, integral_bernoulliMeasure]
    norm_num [signConj]
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact Real.sqrt_pos.2 (pow_pos (orliczNorm_psiExp_signConj_pos hα0) 2)

end Example

end EmpiricalProcess
