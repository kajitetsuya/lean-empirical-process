/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullLasso

/-!
# The Lasso with sub-Weibull errors of every order

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Section 4.4 (pp. 1417–1422) and Appendix E.4 (pp. 1447–1450). Theorem 4.5 bounds the Lasso error
when the covariates are marginally sub-Weibull of order `α ≤ 2` and the errors sub-Weibull of
order `ϑ`, with `1 / γ = 1 / α + 1 / ϑ`. Its proof bounds `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞` by Theorem 3.4
(display (E.3)) and then applies Lemma E.1. Theorem 3.4 carries the exponent `1 / min {γ, 1}` on
`t + log p`, so for `γ > 1` it does not give the printed (E.3), whose exponent is `1 / γ`. This
file proves the form of Theorem 4.5 that the argument supports for every `γ > 0`, and shows that
for every `1 < γ < 2` (the range of `γ > 1` allowed by `α ≤ 2`) the printed (E.3) does not follow
from the hypotheses used to derive it (the sub-Weibull bounds and (4.28)): it is false without
(4.30).

## Main results

* `orliczNorm_psiExp_sub_integral_le_of_abs_le`: domination and centering for `ψ_α` norms, for
  every `α > 0`: `|Y| ≤ a |Z| + b` and `‖Z‖_{ψ_α} ≤ K` give `‖Y - E Y‖_{ψ_α} ≤ D_α (a K + b)`.
* `meas_exists_lasso_error_gt_le_of_gradient`: Lemma E.1 with restricted strong convexity
  (Theorem 4.4(a)) for an arbitrary gradient level; shared by Theorems 4.5 and 4.6.
* `meas_exists_abs_avg_mul_ge_le_of_pos`: display (E.3) for every `γ > 0`, with exponent
  `1 / min {γ, 1}`.
* `meas_exists_lasso_error_gt_le_of_pos`: **Theorem 4.5 for every `γ > 0`**, with this library's
  constants and that exponent.
* `LassoGradientDisplay`, `not_lassoGradientDisplay`: the printed (E.3), with arbitrary
  constants, does not follow from the sub-Weibull bounds and (4.28) for any `1 < γ < 2`; it is
  false without (4.30).

## Implementation notes

* For `γ ≤ 1` the statements here agree with `meas_exists_abs_avg_mul_ge_le` and
  `meas_exists_lasso_error_gt_le` up to the centering constant (`psiExpDomConst γ` here,
  `psiExpCenterConst γ` there).
* The counterexample to (E.3) has `n` independent uniform labels `ωᵢ ∈ {0, …, n - 1}`, one
  coordinate `Xᵢ(u) = 1{ωᵢ = u(i)} - 1 / n` for each labelling `u` (`p = nⁿ`), and `εᵢ = 1`. All
  the hypotheses used for (E.3) hold with `α = 2`, `ϑ = 2γ / (2 - γ)`, `K = 2`, `σ² = 2 / n`, but
  the coordinate `u = ω` has average `1 - 1 / n` on every outcome, while the printed bound tends to
  `0`. The example violates the restricted eigenvalue condition (4.30), so it refutes the step
  (E.3) of the proof, not the final display of Theorem 4.5. That display is false for
  `1 < γ < 2` under the full hypotheses, including (4.30)
  (`LassoSpikeExample.not_lassoFinalDisplay` in
  `EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`). A counterexample to (E.3) that
  also satisfies (4.30) is
  `not_lassoGradientDisplayOfRSC` in `EmpiricalProcess.Literature.SubWeibullRSCPaper`.
* The paper's constants are not used here: `7√2` in (E.3) rests on the Gaussian constant `√6`
  of (D.3)/(D.6) (this file uses `subWeibullVarSigmaConst`), and `C_γ` is unspecified in the
  paper. The Gaussian constant `√6` is proved for every `α`, and the `7√2` and `84√2` forms for
  `γ ≤ 1` are in `EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`. The factor `12` of
  the error bound is the paper's `84√2 / (7√2)`: Lemma E.1 with `λ = 2V` and `γₙ = κ / 2`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section Domination

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}

/-- The constant `2 (1 + e) ^ (1 / α) e (1 + 2 (1 / (α e)) ^ (1 / α))` of
`orliczNorm_psiExp_sub_integral_le_of_abs_le`. -/
noncomputable def psiExpDomConst (α : ℝ) : ℝ :=
  2 * (1 + Real.exp 1) ^ (1 / α) * Real.exp 1 * (1 + 2 * (1 / α / Real.exp 1) ^ (1 / α))

theorem psiExpDomConst_pos (hα : 0 < α) : 0 < psiExpDomConst α := by
  unfold psiExpDomConst
  positivity

/-- `‖Z‖_q ≤ 2 (q / (α e)) ^ (1 / α) K` for `q ≥ 1` when `‖Z‖_{ψ_α} ≤ K`. -/
theorem lpNorm_le_of_orliczNorm_psiExp_le (hα : 0 < α) {Z : Ω → ℝ} {K : ℝ}
    (hKZ : orliczNorm (psiExp α) Z μ ≤ ENNReal.ofReal K) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ q) ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (2 * (q / α / Real.exp 1) ^ (1 / α) * K) := by
  refine (lpNorm_le hα (hKZ.trans_lt ENNReal.ofReal_lt_top) hq).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (q / α / Real.exp 1) ^ (1 / α))]
  gcongr

/-- **Domination and centering** for every `α > 0`: if `|Y| ≤ a |Z| + b` pointwise with `a > 0`,
`b ≥ 0` and `‖Z‖_{ψ_α} ≤ K`, then `‖Y - E Y‖_{ψ_α} ≤ D_α (a K + b)` with
`D_α = psiExpDomConst α`. The proof goes through the moment characterization (p. 1395 of the
paper) and Minkowski's inequality; it needs no convexity of `ψ_α`, so it covers `α > 1` as
well as `α ≤ 1`. -/
theorem orliczNorm_psiExp_sub_integral_le_of_abs_le (hα : 0 < α) {Y Z : Ω → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) {K a b : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hb : 0 ≤ b) (hKZ : orliczNorm (psiExp α) Z μ ≤ ENNReal.ofReal K)
    (hdom : ∀ ω, |Y ω| ≤ a * |Z ω| + b) :
    orliczNorm (psiExp α) (fun ω => Y ω - ∫ ω', Y ω' ∂μ) μ ≤
      ENNReal.ofReal (psiExpDomConst α * (a * K + b)) := by
  set c := 2 * (1 / α / Real.exp 1) ^ (1 / α) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcq : ∀ q : ℝ, 0 ≤ q → 2 * (q / α / Real.exp 1) ^ (1 / α) = c * q ^ (1 / α) := by
    intro q hq
    rw [hc, show q / α / Real.exp 1 = q * (1 / α / Real.exp 1) by ring,
      Real.mul_rpow hq (by positivity)]
    ring
  -- `E |Z| ≤ c K`
  have hZ1 : ∫⁻ ω, ENNReal.ofReal |Z ω| ∂μ ≤ ENNReal.ofReal (c * K) := by
    have h := lpNorm_le_of_orliczNorm_psiExp_le hα hKZ le_rfl
    simp only [Real.rpow_one, div_one, ENNReal.rpow_one] at h
    refine h.trans (le_of_eq ?_)
    rw [hc]
  -- `|E Y| ≤ a c K + b`
  set m := ∫ ω', Y ω' ∂μ with hm
  have hmean : |m| ≤ a * (c * K) + b := by
    have h1 : ENNReal.ofReal |m| ≤ ENNReal.ofReal (a * (c * K) + b) := by
      calc ENNReal.ofReal |m| = ‖m‖ₑ := (Real.eNorm_eq_ofReal_abs m).symm
        _ ≤ ∫⁻ ω, ‖Y ω‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ ω, ENNReal.ofReal a * ENNReal.ofReal |Z ω| + ENNReal.ofReal b ∂μ := by
            refine lintegral_mono fun ω => ?_
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul ha.le,
              ← ENNReal.ofReal_add (by positivity) hb]
            exact ENNReal.ofReal_le_ofReal (hdom ω)
        _ = ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal |Z ω| ∂μ + ENNReal.ofReal b := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
              ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal a * ENNReal.ofReal (c * K) + ENNReal.ofReal b := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) hb]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  set D := a * (c * K) + 2 * b with hD
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ ω, |Y ω - m| ≤ a * |Z ω| + D := by
    intro ω
    have := abs_sub (Y ω) m
    have := hdom ω
    rw [hD]
    linarith
  have hK0 : 0 < 2 * (a * c * K + b) + a * K := by positivity
  have hmom : ∀ q : ℝ, 1 ≤ q →
      (∫⁻ ω, ENNReal.ofReal (|Y ω - m| ^ q) ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal ((2 * (a * c * K + b) + a * K) * q ^ (1 / α)) := by
    intro q hq
    have hq0 : 0 < q := by linarith
    have hq1 : 1 ≤ q ^ (1 / α) := Real.one_le_rpow hq (by positivity)
    set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (a * |Z ω|) with hF
    set G : Ω → ℝ≥0∞ := fun _ => ENNReal.ofReal D with hG
    have hZm : AEMeasurable F μ := by rw [hF]; fun_prop
    have hmink := ENNReal.lintegral_Lp_add_le (μ := μ) (p := q) hZm
      (aemeasurable_const : AEMeasurable G μ) hq
    have hlhs : (∫⁻ ω, ENNReal.ofReal (|Y ω - m| ^ q) ∂μ) ≤ ∫⁻ ω, (F + G) ω ^ q ∂μ := by
      refine lintegral_mono fun ω => ?_
      simp only [Pi.add_apply, hF, hG]
      rw [← ENNReal.ofReal_add (by positivity) hD0,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hpt ω) hq0.le)
    have hconst : (∫⁻ ω, G ω ^ q ∂μ) ^ (1 / q) = ENNReal.ofReal D := by
      rw [hG, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne',
        ENNReal.rpow_one]
    have hZq : (∫⁻ ω, F ω ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (a * (c * q ^ (1 / α) * K)) := by
      have e1 : ∀ ω, ENNReal.ofReal (a * |Z ω|) ^ q =
          ENNReal.ofReal (a ^ q) * ENNReal.ofReal (|Z ω| ^ q) := by
        intro ω
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, Real.mul_rpow ha.le
          (abs_nonneg _), ENNReal.ofReal_mul (by positivity)]
      simp only [hF, e1]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.mul_rpow_of_nonneg _ _
        (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul ha.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
        ENNReal.ofReal_mul ha.le]
      gcongr
      have h := lpNorm_le_of_orliczNorm_psiExp_le hα hKZ hq
      rwa [hcq q hq0.le] at h
    calc (∫⁻ ω, ENNReal.ofReal (|Y ω - m| ^ q) ∂μ) ^ (1 / q)
        ≤ (∫⁻ ω, (F + G) ω ^ q ∂μ) ^ (1 / q) := ENNReal.rpow_le_rpow hlhs (by positivity)
      _ ≤ _ := hmink
      _ ≤ ENNReal.ofReal (a * (c * q ^ (1 / α) * K)) + ENNReal.ofReal D := by
          rw [hconst]
          gcongr
      _ = ENNReal.ofReal (a * (c * q ^ (1 / α) * K) + D) :=
          (ENNReal.ofReal_add (by positivity) hD0).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hD]
          have h1 : a * (c * K) ≤ a * (c * K) * q ^ (1 / α) :=
            le_mul_of_one_le_right (by positivity) hq1
          have h2 : b ≤ b * q ^ (1 / α) := le_mul_of_one_le_right hb hq1
          have h3 : a * (c * q ^ (1 / α) * K) = a * c * K * q ^ (1 / α) := by ring
          have h4 : 0 ≤ a * K * q ^ (1 / α) := by positivity
          have h5 : (2 * (a * c * K + b) + a * K) * q ^ (1 / α) =
              2 * (a * c * K * q ^ (1 / α)) + 2 * (b * q ^ (1 / α)) + a * K * q ^ (1 / α) := by
            ring
          have h6 : a * (c * K) * q ^ (1 / α) = a * c * K * q ^ (1 / α) := by ring
          linarith
  have hYm : AEMeasurable (fun ω => Y ω - m) μ := hY.sub_const _
  refine (orliczNorm_psiExp_le_of_moment hα hK0 hYm hmom).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [psiExpDomConst]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hA : 0 < (1 + Real.exp 1) ^ (1 / α) := by positivity
  have hkey : 2 * (a * c * K + b) + a * K ≤ 2 * (1 + c) * (a * K + b) := by
    nlinarith [mul_nonneg hc0 hb, mul_nonneg (mul_nonneg hc0 ha.le) hK.le]
  calc (1 + Real.exp 1) ^ (1 / α) * (Real.exp 1 * (2 * (a * c * K + b) + a * K))
      ≤ (1 + Real.exp 1) ^ (1 / α) * (Real.exp 1 * (2 * (1 + c) * (a * K + b))) := by gcongr
    _ = _ := by rw [hc]; ring

end Domination

section LassoFromGradient

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma E.1 with Theorem 4.4(a)** (the deterministic and restricted-strong-convexity parts of
the proofs of Theorems 4.5 and 4.6, pp. 1447–1450), for an arbitrary gradient level. Let
`X₁, …, Xₙ` be independent random vectors in `ℝ^p` (`n, p, s ≥ 1`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K`
(`0 < α ≤ 2`), `Υ` and `κ` as in `meas_exists_lasso_error_gt_le`, `Yᵢ = Xᵢᵀ β₀ + εᵢ` for any
real `εᵢ`, and `β₀` vanishing outside `S`. If the gradient event
`{max_j |n⁻¹ ∑ᵢ Xᵢ(j) εᵢ| ≥ V}` has probability at most `δ` (`V > 0`) and the sample-size
condition `4U + 64 |S| U / s ≤ κ / 2` holds, then with probability at least
`1 - δ - e · e^{-t₂}`, every `β̂` whose Lasso objective (4.29) with `λ = 2V` is at most that of
`β₀` satisfies `‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ`. -/
theorem meas_exists_lasso_error_gt_le_of_gradient {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    {X : Fin n → Ω → Fin p → ℝ} (ε : Fin n → Ω → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindX : iIndepFun X μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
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
        κ / 2)
    {V : ℝ} (hV0 : 0 < V) {δ : ℝ≥0∞}
    (hgrad : μ {ω | ∃ j, V ≤ |(∑ i, X i ω j * ε i ω) / n|} ≤ δ) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (2 * V) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (2 * V) β₀ ∧
        12 * √S.card * V / κ < √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      δ + ENNReal.ofReal (Real.exp 1 * Real.exp (-t₂)) := by
  set U := sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
    (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) with hU
  have hk : 0 < min (2 * s) p := lt_min (by omega) hp
  have hk0 : (0 : ℝ) < ((min (2 * s) p : ℕ) : ℝ) := by exact_mod_cast hk
  have hU0 : 0 ≤ U := sparseGramBound_nonneg hα n Υ _ (by
    have : 0 ≤ Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)) := Real.log_nonneg (by
      rw [le_div_iff₀ hk0]
      have : ((min (2 * s) p : ℕ) : ℝ) ≤ p := by exact_mod_cast min_le_right (2 * s) p
      linarith)
    positivity)
  have hB := meas_exists_sampleGram_lt_rsc_le_marginal hα hα2 hn hs hp hXm hindX hK hKX hΥ hκ ht₂
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hgrad hB))
  obtain ⟨β, hmin, hlt⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le, not_lt] at hcA hcB
  have hgrad' : ∀ j, 2 * |(∑ i, X i ω j * ((X i ω ⬝ᵥ β₀ + ε i ω) - X i ω ⬝ᵥ β₀)) / n| ≤
      2 * V := by
    intro j
    simp only [add_sub_cancel_left]
    linarith [hcA j]
  have hRSC : ∀ θ : Fin p → ℝ, (κ - 4 * U) * (θ ⬝ᵥ θ) - 4 * U / s * (∑ j, |θ j|) ^ 2 ≤
      (∑ i, (X i ω ⬝ᵥ θ) ^ 2) / n := by
    intro θ
    rw [← dotProduct_sampleGramMatrix_mulVec]
    have := hcB θ
    have e : 4 * U / s * (∑ j, |θ j|) ^ 2 = 4 * U * (∑ j, |θ j|) ^ 2 / s := by ring
    rw [e]
    exact this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hτ : 0 ≤ 4 * U / s := by positivity
  have hγ' : κ / 2 ≤ κ - 4 * U - 16 * S.card * (4 * U / s) := by
    have e : 16 * (S.card : ℝ) * (4 * U / s) = 64 * S.card * U / s := by ring
    rw [e]
    linarith
  have hγpos : 0 < κ - 4 * U - 16 * S.card * (4 * U / s) := by linarith
  have hlasso := lasso_error_le_of_rsc hn (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) S hβ₀
    (by positivity : 0 < 2 * V) hτ hγpos hgrad' hRSC hmin
  have hfin : 3 * √S.card * (2 * V) / (κ - 4 * U - 16 * S.card * (4 * U / s)) ≤
      12 * √S.card * V / κ := by
    calc 3 * √S.card * (2 * V) / (κ - 4 * U - 16 * S.card * (4 * U / s))
        ≤ 3 * √S.card * (2 * V) / (κ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hγ'
      _ = 12 * √S.card * V / κ := by field_simp; ring
  exact absurd (hlasso.trans hfin) (not_le.2 hlt)

end LassoFromGradient

section Theorem45

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The bound `e c₁ √(σ² s / n) + e C(γ) D_γ K² (log (n + 1)) ^ (1 / γ) s ^ (1 / γ*) / n` with
`γ* = min {γ, 1}`, in this library's constants (`c₁ = subWeibullVarSigmaConst`,
`C = subWeibullVarConst`, `D_γ = psiExpDomConst γ`): the bound of Theorem 3.4 for the variables
`Xᵢ(j) εᵢ - E Xᵢ(j) εᵢ`, valid for every `γ > 0`. -/
noncomputable def lassoGradientTailBound (γ σ2 K : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * s / n) +
    Real.exp 1 * subWeibullVarConst γ * psiExpDomConst γ * K ^ 2 *
      Real.log (n + 1) ^ (1 / γ) * s ^ (1 / min γ 1) / n

/-- **Display (E.3)** (proof of Theorem 4.5, p. 1447) **for every `γ > 0`**, in the form the
proof supports. Under the hypotheses of `meas_exists_abs_avg_mul_ge_le` without `γ ≤ 1`, for
every real `t`, with probability at least `1 - e · e^{-t}`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < lassoGradientTailBound γ σ² K n (t + log p)`; the exponent of `t + log p` is
`1 / min {γ, 1}`, as Theorem 3.4 gives. For `γ > 1` this is `1`, not the `1 / γ` of the printed
(E.3), which for every `1 < γ < 2` (the range of `γ > 1` allowed by `α ≤ 2`) does not follow
from the hypotheses used to derive it (the sub-Weibull bounds and (4.28)): it is false without
(4.30) (`not_lassoGradientDisplay`). The centering constant is `psiExpDomConst γ`
(`orliczNorm_psiExp_sub_integral_le_of_abs_le`), valid for all `γ > 0`. -/
theorem meas_exists_abs_avg_mul_ge_le_of_pos {α ϑ γ : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ)
    (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    (t : ℝ) :
    μ {ω | ∃ j, lassoGradientTailBound γ σ2 K n (t + Real.log p) ≤
        |(∑ i, X i ω j * ε i ω) / n|} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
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
  have hK0 : 0 < psiExpDomConst γ * (1 * K ^ 2 + 0) := by
    have := psiExpDomConst_pos hγ0
    positivity
  have hKW : ∀ i j, orliczNorm (psiExp γ) (fun ω => W i ω j) μ ≤
      ENNReal.ofReal (psiExpDomConst γ * (1 * K ^ 2 + 0)) := fun i j =>
    orliczNorm_psiExp_sub_integral_le_of_abs_le hγ0 ((hcoord i j).mul (hεm i)).aemeasurable
      ((hcoord i j).mul (hεm i)).aemeasurable (by positivity) one_pos le_rfl (hprod i j)
      fun ω => by rw [one_mul, add_zero]
  have h34 := meas_exists_abs_avg_ge_le_subWeibullVarConst hγ0 hn hp hWm hindW hmeanW hK0 hKW
    hσ t
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨j, hj⟩ := hω
  refine ⟨j, ?_⟩
  have havg : (∑ i, W i ω j) / n = (∑ i, X i ω j * ε i ω) / n := by
    simp only [hW, Finset.sum_sub_distrib, hcorr j, sub_zero]
  rw [havg]
  refine le_trans (le_of_eq ?_) hj
  unfold lassoGradientTailBound
  ring

/-- **Theorem 4.5** (p. 1419) **for every `γ > 0`**, with this library's constants and the
exponent of `meas_exists_abs_avg_mul_ge_le_of_pos`. Under the hypotheses of
`meas_exists_lasso_error_gt_le` without `γ ≤ 1`, put
`V = lassoGradientTailBound γ σ² K n (t₁ + log p)`. Then for `t₁ > 0` and `t₂ ≥ 0`, with
probability at least `1 - e · e^{-t₁} - e · e^{-t₂}`, every `β̂` whose Lasso objective (4.29) with
`λ = 2V` is at most that of `β₀` satisfies `‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ`.

Comparison with the paper: with `t₁ = log (np)` the error bound is of order
`σ √(|S| log (np) / n) + K² √|S| (log (n + 1)) ^ (1 / γ) (log (np)) ^ (1 / min {γ, 1}) / n`. For
`γ ≤ 1` this is the paper's rate. For `1 < γ < 2` the paper's final display has
`K² √k (log (np)) ^ (2 / γ) / n` and its `λₙ` in (4.31) has `(log (np)) ^ (1 / γ)`; the paper's
proof derives both from (E.3), which in that range does not follow from the hypotheses used to
derive it (the sub-Weibull bounds and (4.28)) and is false without (4.30)
(`not_lassoGradientDisplay`), so here `λ` carries the exponent `1` on `log (np)`. Whether the
paper's final error bound is false for `1 < γ < 2` under the full hypotheses of Theorem 4.5,
including (4.30) (`LassoSpikeExample.not_lassoFinalDisplay` in
`EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`). -/
theorem meas_exists_lasso_error_gt_le_of_pos {α ϑ γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hϑ : 0 < ϑ) (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) {n p s : ℕ} (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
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
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 ≤ t₂)
    (hcond : 4 * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) +
      64 * S.card * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) / s ≤
        κ / 2) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientTailBound γ σ2 K n (t₁ + Real.log p)) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientTailBound γ σ2 K n (t₁ + Real.log p)) β₀ ∧
        12 * √S.card * lassoGradientTailBound γ σ2 K n (t₁ + Real.log p) / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t₁) + Real.exp 1 * Real.exp (-t₂)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hV0 : 0 < lassoGradientTailBound γ σ2 K n (t₁ + Real.log p) := by
    have h1 := subWeibullVarSigmaConst_pos
    have h2 := subWeibullVarConst_pos hγ0
    have h3 := psiExpDomConst_pos hγ0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
    have h5 : 0 < t₁ + Real.log p := by
      have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
      linarith
    rw [lassoGradientTailBound]
    have : 0 ≤ Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * (t₁ + Real.log p) / n) := by
      positivity
    have : 0 < Real.exp 1 * subWeibullVarConst γ * psiExpDomConst γ * K ^ 2 *
        Real.log (n + 1) ^ (1 / γ) * (t₁ + Real.log p) ^ (1 / min γ 1) / n := by positivity
    linarith
  have hA := meas_exists_abs_avg_mul_ge_le_of_pos hα hϑ hγ hn hp hXm hεm hind hK hKX hKε hcorr
    hσ t₁
  refine (meas_exists_lasso_error_gt_le_of_gradient hα hα2 hn hp hs ε hXm hindX hK hKX hΥ hκ0 hκ
    S hβ₀ ht₂ hcond hV0 hA).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end Theorem45

/-! ### Non-vacuity -/

section Example

/-- The bound `U` of Theorem 4.4(a) for `n` independent Rademacher vectors in `ℝ²` (`α = 2`,
`s = 1`, `Υ = 16`, `K = (log 2) ^ (-1/2)`, `t₂ = 0`), the sample-size quantity of the examples
below and of those in `EmpiricalProcess.Literature.SubWeibullLassoPolynomial`. -/
noncomputable def rademacherLassoGramBound (n : ℕ) : ℝ :=
  sparseGramBound 2 n 16
    (psiExpSumConst 2 * √((min (2 * 1) 2 : ℕ) : ℝ) * (1 / Real.log 2 ^ (1 / (2 : ℝ))))
    (0 + ((min (2 * 1) 2 : ℕ) : ℝ) * Real.log (36 * ((2 : ℕ) : ℝ) / ((min (2 * 1) 2 : ℕ) : ℝ)))

/-- The sample-size condition `4U + 64 |S| U / s ≤ κ / 2` with `S = ∅`, `s = 1`, `κ = 1` holds
for the Rademacher design for some `n`. -/
theorem exists_rademacherLassoGramBound_le : ∃ n : ℕ, 0 < n ∧ 4 * rademacherLassoGramBound n +
    64 * ((∅ : Finset (Fin 2)).card : ℝ) * rademacherLassoGramBound n / ((1 : ℕ) : ℝ) ≤ 1 / 2 := by
  set L := psiExpSumConst 2 * √((min (2 * 1) 2 : ℕ) : ℝ) * (1 / Real.log 2 ^ (1 / (2 : ℝ)))
    with hL
  set sv := 0 + ((min (2 * 1) 2 : ℕ) : ℝ) * Real.log (36 * ((2 : ℕ) : ℝ) /
    ((min (2 * 1) 2 : ℕ) : ℝ)) with hsv
  have hsv0 : 0 ≤ sv := by
    have : sv = 2 * Real.log 36 := by norm_num [hsv]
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
  have hU : ∀ n : ℕ, rademacherLassoGramBound n = A / √(n : ℝ) + Bc * Real.log (n + 1) / n := by
    intro n
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [rademacherLassoGramBound, sparseGramBound, h22, Real.rpow_one]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg n), hA, hBc, hsv, hL]
    ring_nf
  set a := 16 * A + 64 * Bc + 1 with ha
  refine ⟨⌈a ^ 2⌉₊ + 1, Nat.succ_pos _, ?_⟩
  set n := ⌈a ^ 2⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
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
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have hn1 : (1 : ℝ) ≤ n := by
          rw [hn]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) ⌈a ^ 2⌉₊]
        nlinarith [hsq]⟩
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

theorem abs_boolSign_mul_boolSign_le_one (b c : Bool) : |boolSign b * boolSign c| ≤ 1 := by
  rw [abs_mul, boolSign_abs_eq_one, boolSign_abs_eq_one, one_mul]

/-- `‖Z‖_{ψ_4} ≤ (log 2) ^ (-1/2)` for `|Z| ≤ 1`. -/
theorem orliczNorm_psiExp_four_le_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : ∀ ω, |Z ω| ≤ 1) :
    orliczNorm (psiExp 4) Z μ ≤ ENNReal.ofReal (1 / Real.log 2 ^ (1 / (2 : ℝ))) := by
  refine (orliczNorm_psiExp_le_of_abs_le four_pos one_pos hZ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hlp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_ge hlp hl1 (by norm_num))

/-- **Theorem 4.5 for `γ > 1`** (`meas_exists_lasso_error_gt_le_of_pos`) for `n` independent
observations with Rademacher covariates `Xᵢ = (εᵢ₁, εᵢ₂)` and an independent Rademacher error
`εᵢ = εᵢ₃`, read as sub-Gaussian covariates (`α = 2`) and errors of order `ϑ = 4`, so that
`γ = 4 / 3 > 1` (`p = 2`, `s = 1`, `K = (log 2) ^ (-1/2)`, `σ² = 4`, `Υ = 16`, `κ = 1` since
`Σₙ = I`, `β₀ = 0`, `S = ∅`), under the sample-size condition, which holds for some `n` by
`exists_rademacherLassoGramBound_le`. With `t₂ = 0` the probability bound exceeds `1`, so this
example only checks that the hypotheses can be discharged; versions with `t₂ = 3`, whose probability
bound is below `1` for every `n ≥ 2` satisfying the sample-size condition, are in
`EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`. -/
example {n : ℕ} (hn : 0 < n) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hcond : 4 * rademacherLassoGramBound n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBound n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :=
  meas_exists_lasso_error_gt_le_of_pos (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (ϑ := 4) (γ := 4 / 3) two_pos le_rfl four_pos (by norm_num) (p := 2) (s := 1) hn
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
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn fun i => ?_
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
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0, one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) ht₁ le_rfl hcond

end Example

/-! ### The printed display (E.3) does not follow from its hypotheses for `γ > 1` -/

section Asymptotics

/-- An elementary growth comparison used by the counterexamples: for `0 < a`, `0 ≤ b`,
`a + b < 1` and `c, D ≥ 0` there is an integer `n ≥ 2` with
`c √(2 (n + 1) log n) / n + D (log (2n)) ^ a ((n + 1) log n) ^ a n ^ b / n < 1 / 2`. -/
theorem exists_nat_threshold_lt {a b c D : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b < 1)
    (hc : 0 ≤ c) (hD : 0 ≤ D) :
    ∃ n : ℕ, 2 ≤ n ∧ c * √(2 * ((n : ℝ) + 1) * Real.log n) / n +
      D * Real.log (2 * n) ^ a * (((n : ℝ) + 1) * Real.log n) ^ a * (n : ℝ) ^ b / n < 1 / 2 := by
  set δ := 1 - a - b with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ε₁ := 1 / (4 * (D * 4 ^ a + 1)) with hε₁
  set ε₂ := 1 / (64 * c ^ 2 + 1) with hε₂
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ (2 * a) / x ^ δ < ε₁ :=
    Filter.Tendsto.eventually_lt_const hε₁0
      (isLittleO_log_rpow_rpow_atTop (2 * a) hδ0).tendsto_div_nhds_zero
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ (1 : ℝ) / x ^ (1 : ℝ) < ε₂ :=
    Filter.Tendsto.eventually_lt_const hε₂0
      (isLittleO_log_rpow_rpow_atTop 1 one_pos).tendsto_div_nhds_zero
  have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((h1.and h2).and
    (eventually_ge_atTop 2))
  obtain ⟨n, ⟨⟨hn1, hn2⟩, hn3⟩, hn⟩ := (h3.and (eventually_ge_atTop 2)).exists
  refine ⟨n, hn, ?_⟩
  set x : ℝ := (n : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := hn3
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Real.rpow_one] at hn2
  -- first term
  have hT1 : c * √(2 * (x + 1) * Real.log x) / x < 1 / 4 := by
    rw [div_lt_iff₀ hx0]
    have hA0 : 0 ≤ 2 * (x + 1) * Real.log x := by positivity
    have hlx : Real.log x * (64 * c ^ 2 + 1) < x := by
      rw [hε₂, div_lt_div_iff₀ hx0 (by positivity)] at hn2
      linarith
    have hsq : c * √(2 * (x + 1) * Real.log x) = √(c ^ 2 * (2 * (x + 1) * Real.log x)) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    rw [hsq, Real.sqrt_lt' (by positivity)]
    have : c ^ 2 * (2 * (x + 1) * Real.log x) ≤ c ^ 2 * (4 * x * Real.log x) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      nlinarith
    nlinarith [sq_nonneg c, mul_pos hx0 hlog0]
  -- second term
  have hlog2 : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul two_ne_zero hx0.ne']
    have : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2
    linarith
  have hlog2' : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hb1 : Real.log (2 * x) ^ a ≤ 2 ^ a * Real.log x ^ a := by
    rw [← Real.mul_rpow two_pos.le hlog0.le]
    exact Real.rpow_le_rpow hlog2' hlog2 ha.le
  have hb2 : ((x + 1) * Real.log x) ^ a ≤ 2 ^ a * x ^ a * Real.log x ^ a := by
    rw [← Real.mul_rpow two_pos.le hx0.le, ← Real.mul_rpow (by positivity) hlog0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ ha.le
    nlinarith
  have hcomb : Real.log x ^ a * Real.log x ^ a = Real.log x ^ (2 * a) := by
    rw [← Real.rpow_add hlog0]
    ring_nf
  have hxp : x ^ a * x ^ b / x = 1 / x ^ δ := by
    calc x ^ a * x ^ b / x = x ^ (a + b) * x ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hx0, Real.rpow_neg_one, div_eq_mul_inv]
      _ = x ^ (a + b + -1) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (-δ) := by rw [hδ]; ring_nf
      _ = 1 / x ^ δ := by rw [Real.rpow_neg hx0.le, one_div]
  have h4 : (4 : ℝ) ^ a = 2 ^ a * 2 ^ a := by
    rw [← Real.mul_rpow two_pos.le two_pos.le]
    norm_num
  have hT2 : D * Real.log (2 * x) ^ a * ((x + 1) * Real.log x) ^ a * x ^ b / x ≤
      D * 4 ^ a * (Real.log x ^ (2 * a) / x ^ δ) := by
    calc D * Real.log (2 * x) ^ a * ((x + 1) * Real.log x) ^ a * x ^ b / x
        ≤ D * (2 ^ a * Real.log x ^ a) * (2 ^ a * x ^ a * Real.log x ^ a) * x ^ b / x := by
          gcongr
      _ = D * (2 ^ a * 2 ^ a) * (Real.log x ^ a * Real.log x ^ a) * (x ^ a * x ^ b / x) := by
          ring
      _ = _ := by rw [hcomb, hxp, ← h4]; ring
  have hT2' : D * 4 ^ a * (Real.log x ^ (2 * a) / x ^ δ) < 1 / 4 := by
    have h4a : 0 ≤ D * 4 ^ a := by positivity
    calc D * 4 ^ a * (Real.log x ^ (2 * a) / x ^ δ) ≤ D * 4 ^ a * ε₁ := by gcongr
      _ < 1 / 4 := by
          rw [hε₁, mul_one_div, div_lt_div_iff₀ (by positivity) four_pos]
          linarith
  linarith

end Asymptotics

namespace LassoCounterexample

section MatchExample

/-! The counterexample: `n` independent uniform labels `ωᵢ ∈ {0, …, n - 1}`, one coordinate for
each labelling `u : {0, …, n - 1} → {0, …, n - 1}` (`p = nⁿ`), `Xᵢ(u) = 1{ωᵢ = u(i)} - 1 / n`
and `εᵢ = 1`. The coordinate `u = ω` has `n⁻¹ ∑ᵢ Xᵢ(u) εᵢ = 1 - 1 / n` for every outcome. -/

variable (n : ℕ) [NeZero n]

/-- The product of `n` uniform laws on `Fin n`. -/
noncomputable abbrev matchMeasure : Measure (Fin n → Fin n) :=
  Measure.pi fun _ : Fin n => (uniformOn Set.univ : Measure (Fin n))

/-- An enumeration of the labellings `Fin n → Fin n` by `Fin (n ^ n)`. -/
noncomputable def matchEquiv : (Fin n → Fin n) ≃ Fin (n ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The covariates `Xᵢ(j) = 1{ωᵢ = uⱼ(i)} - 1 / n`, `uⱼ` the `j`-th labelling. -/
noncomputable def matchCovariate (i : Fin n) (ω : Fin n → Fin n) (j : Fin (n ^ n)) : ℝ :=
  (if ω i = (matchEquiv n).symm j i then 1 else 0) - 1 / n

theorem integral_uniformOn_fin (f : Fin n → ℝ) :
    ∫ v, f v ∂(uniformOn Set.univ : Measure (Fin n)) = (∑ v, f v) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hreal : ∀ v : Fin n, (uniformOn Set.univ : Measure (Fin n)).real {v} = 1 / n := by
    intro v
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div]
    simp
  rw [integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem integral_matchMeasure_comp (i : Fin n) (f : Fin n → ℝ) :
    ∫ ω, f (ω i) ∂matchMeasure n = (∑ v, f v) / n := by
  rw [integral_comp_eval (μ := fun _ : Fin n => (uniformOn Set.univ : Measure (Fin n))) (i := i)
    (measurable_of_finite f).aestronglyMeasurable, integral_uniformOn_fin]

theorem abs_matchCovariate_le (i : Fin n) (ω : Fin n → Fin n) (j : Fin (n ^ n)) :
    |matchCovariate n i ω j| ≤ 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
  unfold matchCovariate
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem integral_matchCovariate (i : Fin n) (j : Fin (n ^ n)) :
    ∫ ω, matchCovariate n i ω j ∂matchMeasure n = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold matchCovariate
  rw [integral_matchMeasure_comp n i
    (fun v => (if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) - 1 / n)]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem integral_matchCovariate_sq_le (i : Fin n) (j : Fin (n ^ n)) :
    ∫ ω, matchCovariate n i ω j ^ 2 ∂matchMeasure n ≤ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  unfold matchCovariate
  rw [integral_matchMeasure_comp n i
    (fun v => ((if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) - 1 / n) ^ 2)]
  rw [div_le_div_iff_of_pos_right hn]
  have hpt : ∀ v : Fin n, ((if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) - 1 / n) ^ 2 ≤
      (if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) + 1 / n := by
    intro v
    have h0 : 0 < 1 / (n : ℝ) := by positivity
    have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact hn1
    split_ifs <;> nlinarith
  calc ∑ v, ((if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) - 1 / n) ^ 2
      ≤ ∑ v : Fin n, ((if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) + 1 / n) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _)),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ 2 := by norm_num

theorem iIndepFun_matchCovariate :
    iIndepFun (fun i ω => (fun j => matchCovariate n i ω j, (1 : ℝ))) (matchMeasure n) :=
  iIndepFun_pi (μ := fun _ : Fin n => (uniformOn Set.univ : Measure (Fin n)))
    (X := fun i (v : Fin n) =>
      ((fun j => (if v = (matchEquiv n).symm j i then (1 : ℝ) else 0) - 1 / n : Fin (n ^ n) → ℝ),
        (1 : ℝ)))
    fun _ => (measurable_of_finite _).aemeasurable

/-- On every outcome the coordinate `u = ω` has average `1 - 1 / n`. -/
theorem avg_matchCovariate_self (ω : Fin n → Fin n) :
    (∑ i, matchCovariate n i ω (matchEquiv n ω) * 1) / n = 1 - 1 / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [matchCovariate, Equiv.symm_apply_apply, ↓reduceIte, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `‖Z‖_{ψ_α} ≤ 2` for `|Z| ≤ 1` and `α ≥ 1`. -/
theorem orliczNorm_psiExp_le_two_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 ≤ α) {Z : Ω → ℝ} (hZ : ∀ ω, |Z ω| ≤ 1) :
    orliczNorm (psiExp α) Z μ ≤ ENNReal.ofReal 2 := by
  refine (orliczNorm_psiExp_le_of_abs_le (by linarith) one_pos hZ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hl := Real.log_two_gt_d9
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : Real.log 2 ≤ Real.log 2 ^ (1 / α) := by
    have := Real.rpow_le_rpow_of_exponent_ge hlp hl1.le
      ((div_le_one (by linarith)).2 hα : 1 / α ≤ 1)
    rwa [Real.rpow_one] at this
  rw [div_le_iff₀ (by positivity)]
  norm_num at hl
  linarith

/-- `√(2 / n) √(log (n · nⁿ) / n) = √(2 (n + 1) log n) / n`. -/
theorem sqrt_two_div_mul_sqrt_log_eq {n : ℕ} (hn : 0 < n) :
    √(2 / (n : ℝ)) * √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) =
      √(2 * ((n : ℝ) + 1) * Real.log n) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (n * ((n ^ n : ℕ) : ℝ)) = ((n : ℝ) + 1) * Real.log n := by
    push_cast
    rw [Real.log_mul hn0.ne' (by positivity), Real.log_pow]
    ring
  rw [hlog, ← Real.sqrt_mul (by positivity)]
  have e : 2 / (n : ℝ) * (((n : ℝ) + 1) * Real.log n / n) =
      2 * ((n : ℝ) + 1) * Real.log n / (n : ℝ) ^ 2 := by
    field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn0.le]

end MatchExample

end LassoCounterexample


/-- **Display (E.3)** of the proof of Theorem 4.5 (p. 1447) with arbitrary constants `c₁` (the
paper's `7√2`) and `C` (the paper's `C_γ`): for all `0 < α ≤ 2`, `ϑ > 0` with
`1 / γ = 1 / α + 1 / ϑ`, `n ≥ 2`, `p ≥ 1` and independent pairs `(Xᵢ, εᵢ)` in `ℝ^p × ℝ` with
`max {‖Xᵢ(j)‖_{ψ_α}, ‖εᵢ‖_{ψ_ϑ}} ≤ K`, `∑ᵢ E Xᵢ(j) εᵢ = 0` (the second condition of (4.28)) and
`σ² ≥ max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)`, with probability at least `1 - 3 (np)⁻¹`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ ≤ c₁ σ √(log (np) / n) + C K² (log (2n)) ^ (1 / γ) (2 log (np)) ^ (1 / γ) / n`.
For `c₁ ≥ 0` the paper's version, with `σ²` the maximum itself, implies this one, since the
bound is increasing in `σ`. -/
def LassoGradientDisplay (γ c₁ C : ℝ) : Prop :=
  ∀ α ϑ : ℝ, 0 < α → α ≤ 2 → 0 < ϑ → γ⁻¹ = α⁻¹ + ϑ⁻¹ →
  ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K : ℝ, 0 < K →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ,
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) →
    μ {ω | ∃ j, c₁ * √σ2 * √(Real.log (n * p) / n) +
        C * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n <
      |(∑ i, X i ω j * ε i ω) / n|} ≤ ENNReal.ofReal (3 / (n * p))

open LassoCounterexample in
/-- **The printed display (E.3) does not follow from the hypotheses used to derive it**, for
every `1 < γ < 2` and whatever the constants: no `c₁`, `C` make `LassoGradientDisplay γ c₁ C`
true, so (E.3) is false without (4.30). The counterexample (namespace `LassoCounterexample`)
has `α = 2`, `ϑ = 2γ / (2 - γ)`, `K = 2`, `σ² = 2 / n`, `p = nⁿ` and `εᵢ = 1`; the coordinate
`u = ω` has average `1 - 1 / n` on every outcome, while the printed bound is of order
`(n log n) ^ (1 / γ) (log n) ^ (1 / γ) / n → 0`. So the proof of Theorem 4.5 does not justify the
choice (4.31) of `λₙ` for `γ > 1` (the range allowed by `α ≤ 2` is `1 < γ < 2`); the correct
exponent of `log (np)` is `1 / min {γ, 1} = 1` (`meas_exists_abs_avg_mul_ge_le_of_pos`). The
example violates the restricted eigenvalue condition (4.30) (its `Σₙ` is singular, which is
unavoidable with `p = nⁿ`), so it does not refute (E.3) under the full hypotheses of Theorem 4.5,
nor the final display of Theorem 4.5. A design satisfying (4.30) that also violates (E.3) is
`not_lassoGradientDisplayOfRSC` in `EmpiricalProcess.Literature.SubWeibullRSCPaper`; the final
display itself is refuted for `1 < γ < 2` by `LassoSpikeExample.not_lassoFinalDisplay` in
`EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`. -/
theorem not_lassoGradientDisplay {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (c₁ C : ℝ) :
    ¬ LassoGradientDisplay γ c₁ C := by
  intro h
  have ha : 0 < 1 / γ := by positivity
  have ha1 : 1 / γ + 0 < 1 := by rw [add_zero, div_lt_one (by linarith)]; exact hγ1
  obtain ⟨n, hn2, hlt⟩ := exists_nat_threshold_lt ha le_rfl ha1 (abs_nonneg c₁)
    (by positivity : (0 : ℝ) ≤ 4 * 2 ^ (1 / γ) * |C|)
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnr0 : (0 : ℝ) < n := by linarith
  set ϑ := 2 * γ / (2 - γ) with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) (by linarith)
  have hϑ1 : 1 ≤ ϑ := by rw [hϑ, le_div_iff₀ (by linarith)]; linarith
  have hγ : γ⁻¹ = (2 : ℝ)⁻¹ + ϑ⁻¹ := by
    rw [hϑ]
    have : 2 - γ ≠ 0 := by linarith
    field_simp
    ring
  have hP := h 2 ϑ two_pos le_rfl hϑ0 hγ n (n ^ n) hn2 (by positivity) (Fin n → Fin n)
    (matchMeasure n) (matchCovariate n) (fun _ _ => (1 : ℝ)) (fun _ => measurable_of_finite _)
    (fun _ => measurable_const) (iIndepFun_matchCovariate n) 2 two_pos
    (fun i j => orliczNorm_psiExp_le_two_of_abs_le_one one_le_two fun ω =>
      abs_matchCovariate_le n i ω j)
    (fun i => orliczNorm_psiExp_le_two_of_abs_le_one hϑ1 fun ω => by simp)
    (fun j => Finset.sum_eq_zero fun i _ => by
      simp only [mul_one]
      exact integral_matchCovariate n i j)
    (2 / n) (fun j => by
      simp only [mul_one, integral_matchCovariate, sub_zero]
      rw [div_le_div_iff_of_pos_right hnr0]
      calc ∑ i, ∫ ω, matchCovariate n i ω j ^ 2 ∂matchMeasure n ≤ ∑ _i : Fin n, 2 / (n : ℝ) :=
            Finset.sum_le_sum fun i _ => integral_matchCovariate_sq_le n i j
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp)
  set a := 1 / γ with ha_def
  have hthr : ∀ ω : Fin n → Fin n, c₁ * √(2 / (n : ℝ)) *
      √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) + C * 2 ^ 2 * Real.log (2 * n) ^ a *
        (2 * Real.log (n * ((n ^ n : ℕ) : ℝ))) ^ a / n <
      |(∑ i, matchCovariate n i ω (matchEquiv n ω) * 1) / n| := by
    intro ω
    rw [avg_matchCovariate_self]
    have hL : Real.log (n * ((n ^ n : ℕ) : ℝ)) = ((n : ℝ) + 1) * Real.log n := by
      push_cast
      rw [Real.log_mul hnr0.ne' (by positivity), Real.log_pow]
      ring
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hlog2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    have h1 : c₁ * √(2 / (n : ℝ)) * √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) ≤
        |c₁| * √(2 * ((n : ℝ) + 1) * Real.log n) / n := by
      rw [mul_assoc, sqrt_two_div_mul_sqrt_log_eq hn0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self c₁) (by positivity)
    have h2 : C * 2 ^ 2 * Real.log (2 * n) ^ a * (2 * Real.log (n * ((n ^ n : ℕ) : ℝ))) ^ a / n
        ≤ 4 * 2 ^ a * |C| * Real.log (2 * n) ^ a * (((n : ℝ) + 1) * Real.log n) ^ a *
          (n : ℝ) ^ (0 : ℝ) / n := by
      rw [hL, Real.mul_rpow two_pos.le (by positivity), Real.rpow_zero, mul_one]
      have e : 4 * 2 ^ a * |C| * Real.log (2 * n) ^ a * (((n : ℝ) + 1) * Real.log n) ^ a / n =
          |C| * (4 * Real.log (2 * n) ^ a * (2 ^ a * (((n : ℝ) + 1) * Real.log n) ^ a) / n) := by
        ring
      have e' : C * 2 ^ 2 * Real.log (2 * n) ^ a * (2 ^ a * (((n : ℝ) + 1) * Real.log n) ^ a) /
          n = C * (4 * Real.log (2 * n) ^ a * (2 ^ a * (((n : ℝ) + 1) * Real.log n) ^ a) / n) := by
        ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h3 : (1 : ℝ) / 2 ≤ |1 - 1 / (n : ℝ)| := by
      rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hnr0]; linarith)]
      have : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hnr0 two_pos]
        linarith
      linarith
    linarith
  have huniv : {ω | ∃ j, c₁ * √(2 / (n : ℝ)) * √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) +
      C * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * ((n ^ n : ℕ) : ℝ))) ^ (1 / γ) /
        n < |(∑ i, matchCovariate n i ω j * 1) / n|} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨matchEquiv n ω, hthr ω⟩
  rw [huniv, measure_univ] at hP
  have hbig : (8 : ℝ) ≤ n * ((n ^ n : ℕ) : ℝ) := by
    push_cast
    have : (4 : ℝ) ≤ (n : ℝ) ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := by gcongr
        _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn2
    nlinarith
  have h3 : 3 / (n * ((n ^ n : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact absurd hP (not_le.2 ((ENNReal.ofReal_lt_one).2 h3))


end EmpiricalProcess
