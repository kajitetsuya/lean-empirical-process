/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullRIP

/-!
# The Lasso with marginally sub-Weibull covariates and sub-Weibull errors

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Section 4.4 (pp. 1417–1422). Let `(X₁, Y₁), …, (Xₙ, Yₙ)` be independent in `ℝ^p × ℝ` and
`Yᵢ = Xᵢᵀ β₀ + εᵢ` with `n⁻¹ ∑ᵢ E εᵢ Xᵢ = 0` (display (4.28)); the Lasso estimator minimizes
`(2n)⁻¹ ∑ᵢ (Yᵢ - Xᵢᵀ β)² + λ ‖β‖₁` (display (4.29)). Theorem 4.5 bounds `‖β̂ - β₀‖₂` when the
covariates are marginally sub-Weibull of order `α` and the errors sub-Weibull of order `ϑ`.

## Main results

* `meas_exists_abs_avg_mul_ge_le`: display (E.3) of the proof of Theorem 4.5 (p. 1447), the
  tail bound for `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞` that makes `λ = 2V` admissible.
* `meas_exists_lasso_error_gt_le`: **Theorem 4.5**, general form: with probability at least
  `1 - e · e^{-t₁} - e · e^{-t₂}`, every Lasso minimizer with `λ = 2V` satisfies
  `‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ`, under the sample-size condition `4U + 64 |S| U / s ≤ κ / 2`.

## Implementation notes

* The deterministic part is `lasso_error_le_of_rsc` (Lemma E.1 with restricted strong
  convexity), the restricted strong convexity is Theorem 4.4(a)
  (`meas_exists_sampleGram_lt_rsc_le_marginal`), and the constants are this library's.
* `1 / γ = 1 / α + 1 / ϑ` with `γ ≤ 1` is assumed. For `γ > 1` (possible when `α = 2` and
  `ϑ > 2`) Theorem 3.4 gives the exponent `1 / min {γ, 1} = 1` on `t + log p`, while the paper's
  (4.31) and (E.3) have `1 / γ`; for every `1 < γ < 2` the printed (E.3) does not follow from
  the hypotheses used to derive it (the sub-Weibull bounds and (4.28)) and is false without
  (4.30) (`not_lassoGradientDisplay`). Theorem 4.5 for every `γ > 0`, with the exponent
  `1 / min {γ, 1}`, is `meas_exists_lasso_error_gt_le_of_pos` in
  `EmpiricalProcess.Literature.SubWeibullLassoGeneral`.
* Theorem 4.6 (polynomial moments of the errors) is in
  `EmpiricalProcess.Literature.SubWeibullLassoPolynomial`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section Theorem45

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The bound `e c₁ √(σ² s / n) + e C(γ) c_γ K² (log (n + 1)) ^ (1 / γ) s ^ (1 / γ) / n` of
display (E.3) in this library's constants (`c₁ = subWeibullVarSigmaConst`,
`C = subWeibullVarConst`, `c_γ = psiExpCenterConst γ`), with `s = t + log p`: the bound of
Theorem 3.4 for the variables `Xᵢ(j) εᵢ - E Xᵢ(j) εᵢ`. -/
noncomputable def lassoGradientBound (γ σ2 K : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * s / n) +
    Real.exp 1 * subWeibullVarConst γ * psiExpCenterConst γ * K ^ 2 *
      Real.log (n + 1) ^ (1 / γ) * s ^ (1 / γ) / n

/-- **Display (E.3)** (proof of Theorem 4.5, p. 1447), with this library's constants. Let
`(X₁, ε₁), …, (Xₙ, εₙ)` be independent pairs in `ℝ^p × ℝ` (`n, p ≥ 1`) with
`‖Xᵢ(j)‖_{ψ_α} ≤ K`, `‖εᵢ‖_{ψ_ϑ} ≤ K`, `1 / γ = 1 / α + 1 / ϑ` with `γ ≤ 1`,
`∑ᵢ E Xᵢ(j) εᵢ = 0` for all `j` (the second condition of (4.28)) and
`σ² ≥ n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)` for all `j`. Then for every real `t`, with probability at least
`1 - e · e^{-t}`, `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < lassoGradientBound γ σ² K n (t + log p)`. The proof is the
paper's: Theorem 3.4 applied to the centered products, whose `ψ_γ` norms are at most `c_γ K²`
by (3.5) and centering.

Deviation from the paper: the paper allows every `γ` (its `0 < α ≤ 2`, `ϑ > 0`); for `γ > 1`
Theorem 3.4 gives the exponent `1 / min {γ, 1} = 1` on `t + log p`, not the paper's `1 / γ`, and
the printed (E.3) then does not follow from the hypotheses used to derive it (the sub-Weibull
bounds and (4.28)) and is false without (4.30) (`not_lassoGradientDisplay`); the form valid for
every `γ > 0` is `meas_exists_abs_avg_mul_ge_le_of_pos`. -/
theorem meas_exists_abs_avg_mul_ge_le {α ϑ γ : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ)
    (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    (t : ℝ) :
    μ {ω | ∃ j, lassoGradientBound γ σ2 K n (t + Real.log p) ≤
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
  have h34 := meas_exists_abs_avg_ge_le_subWeibullVarConst hγ0 hn hp hWm hindW hmeanW hK0 hKW
    hσ t
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨j, hj⟩ := hω
  refine ⟨j, ?_⟩
  have hmin : min γ 1 = γ := min_eq_left hγ1
  have havg : (∑ i, W i ω j) / n = (∑ i, X i ω j * ε i ω) / n := by
    simp only [hW, Finset.sum_sub_distrib, hcorr j, sub_zero]
  rw [hmin, havg]
  refine le_trans (le_of_eq ?_) hj
  unfold lassoGradientBound
  ring

/-- **Theorem 4.5** (p. 1419, Lasso with marginally sub-Weibull covariates and sub-Weibull
errors), general form, with this library's constants. Let `(X₁, ε₁), …, (Xₙ, εₙ)` be independent
pairs in `ℝ^p × ℝ` (`n, p, s ≥ 1`), `Yᵢ = Xᵢᵀ β₀ + εᵢ` with `β₀` vanishing outside `S`, under the
hypotheses of `meas_exists_abs_avg_mul_ge_le` (`0 < α ≤ 2`, `γ ≤ 1`), with `Υ` bounding
`n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²)` for `‖θ‖₀ ≤ k = min (2s) p`, `‖θ‖₂ ≤ 1`, and with `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`
(`κ > 0`; `κ = λ_min(Σₙ)` in the paper). Put `U = sparseGramBound α n Υ (C_α √k K)
(t₂ + k log (36p/k))` (Theorem 4.4(a)) and `V = lassoGradientBound γ σ² K n (t₁ + log p)`
(display (E.3)), and suppose the sample-size condition `4U + 64 |S| U / s ≤ κ / 2` (the
analogue of (4.30)). Then for `t₁ > 0`, `t₂ ≥ 0`, with probability at least
`1 - e · e^{-t₁} - e · e^{-t₂}`, every `β̂` whose Lasso objective (4.29) with `λ = 2V` is at most
that of `β₀` (in particular every Lasso minimizer) satisfies `‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ`.

Comparison with the paper: the paper takes `t₁ = log (np)`, chooses `s` to minimize its
condition (4.30) `λ_min(Σₙ) ≥ 54 min_s (Ξ_s + 32 k Ξ_s / s)`, and obtains
`‖β̂ - β₀‖₂ ≤ (84 √2 / λ_min) (σ √(k log (np) / n) + C K² √k (log (np)) ^ (2/γ) / n)`; here the
constants are this library's, the restricted strong convexity comes from
`meas_exists_sampleGram_lt_rsc_le_marginal` (`RIPₙ(2s)` in place of the paper's `RIPₙ(s)`), and
`γ ≤ 1` is assumed (see `meas_exists_abs_avg_mul_ge_le`). -/
theorem meas_exists_lasso_error_gt_le {α ϑ γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (hϑ : 0 < ϑ)
    (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p s : ℕ} (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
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
            (2 * lassoGradientBound γ σ2 K n (t₁ + Real.log p)) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBound γ σ2 K n (t₁ + Real.log p)) β₀ ∧
        12 * √S.card * lassoGradientBound γ σ2 K n (t₁ + Real.log p) / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t₁) + Real.exp 1 * Real.exp (-t₂)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  set U := sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
    (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) with hU
  set V := lassoGradientBound γ σ2 K n (t₁ + Real.log p) with hV
  have hk : 0 < min (2 * s) p := lt_min (by omega) hp
  have hk0 : (0 : ℝ) < ((min (2 * s) p : ℕ) : ℝ) := by exact_mod_cast hk
  have hU0 : 0 ≤ U := sparseGramBound_nonneg hα n Υ _ (by
    have : 0 ≤ Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)) := Real.log_nonneg (by
      rw [le_div_iff₀ hk0]
      have : ((min (2 * s) p : ℕ) : ℝ) ≤ p := by exact_mod_cast min_le_right (2 * s) p
      linarith)
    positivity)
  have hV0 : 0 < V := by
    have h1 := subWeibullVarSigmaConst_pos
    have h2 := subWeibullVarConst_pos hγ0
    have h3 := psiExpCenterConst_pos hγ0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
    have h5 : 0 < t₁ + Real.log p := by
      have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
      linarith
    rw [hV, lassoGradientBound]
    have : 0 ≤ Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * (t₁ + Real.log p) / n) := by
      positivity
    have : 0 < Real.exp 1 * subWeibullVarConst γ * psiExpCenterConst γ * K ^ 2 *
        Real.log (n + 1) ^ (1 / γ) * (t₁ + Real.log p) ^ (1 / γ) / n := by positivity
    linarith
  have hA := meas_exists_abs_avg_mul_ge_le hα hϑ hγ hγ1 hn hp hXm hεm hind hK hKX hKε hcorr hσ t₁
  have hB := meas_exists_sampleGram_lt_rsc_le_marginal hα hα2 hn hs hp hXm hindX hK hKX hΥ hκ ht₂
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm))
  obtain ⟨β, hmin, hlt⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le, not_lt] at hcA hcB
  have hgrad : ∀ j, 2 * |(∑ i, X i ω j * ((X i ω ⬝ᵥ β₀ + ε i ω) - X i ω ⬝ᵥ β₀)) / n| ≤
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
    (by positivity : 0 < 2 * V) hτ hγpos hgrad hRSC hmin
  have hfin : 3 * √S.card * (2 * V) / (κ - 4 * U - 16 * S.card * (4 * U / s)) ≤
      12 * √S.card * V / κ := by
    calc 3 * √S.card * (2 * V) / (κ - 4 * U - 16 * S.card * (4 * U / s))
        ≤ 3 * √S.card * (2 * V) / (κ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hγ'
      _ = 12 * √S.card * V / κ := by field_simp; ring
  exact absurd (hlasso.trans hfin) (not_le.2 hlt)

end Theorem45

/-! ### Non-vacuity -/

section Example

/-- The bound `U` of Theorem 4.5 in the example below (`α = 2`, `p = 2`, `s = 1`, `Υ = 16`,
`K = (log 2) ^ (-1/2)`, `t₂ = 0`). -/
private noncomputable abbrev lassoExU (n : ℕ) : ℝ :=
  sparseGramBound 2 n 16
    (psiExpSumConst 2 * √((min (2 * 1) 2 : ℕ) : ℝ) * (1 / Real.log 2 ^ (1 / (2 : ℝ))))
    (0 + ((min (2 * 1) 2 : ℕ) : ℝ) * Real.log (36 * ((2 : ℕ) : ℝ) / ((min (2 * 1) 2 : ℕ) : ℝ)))

private theorem abs_boolSign_mul_boolSign_le (b c : Bool) : |boolSign b * boolSign c| ≤ 1 := by
  rw [abs_mul, boolSign_abs_eq_one, boolSign_abs_eq_one, one_mul]

/-- **Theorem 4.5** for `n` independent observations with Rademacher covariates
`Xᵢ = (εᵢ₁, εᵢ₂)` and an independent Rademacher error `εᵢ = εᵢ₃` (`p = 2`, `s = 1`,
`α = ϑ = 2`, `γ = 1`, `K = (log 2) ^ (-1/2)`, `σ² = 4`, `Υ = 16`, `κ = 1` since `Σₙ = I`,
`β₀ = 0`, `S = ∅`), under the sample-size condition, which holds for some `n` by the next example.
With `t₂ = 0` the probability bound exceeds `1`, so this example only checks that the
hypotheses can be discharged; versions with `t₂ = 3`, whose probability
bound is below `1` for every `n ≥ 2` satisfying the sample-size condition, are in
`EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`. -/
example {n : ℕ} (hn : 0 < n) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hcond : 4 * lassoExU n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) * lassoExU n /
      ((1 : ℕ) : ℝ) ≤ 1 / 2) :=
  meas_exists_lasso_error_gt_le (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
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
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le _ _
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

/-- The sample-size condition of the previous example holds for some `n`. -/
example : ∃ n : ℕ, 0 < n ∧ 4 * lassoExU n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
    lassoExU n / ((1 : ℕ) : ℝ) ≤ 1 / 2 := by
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
  have hU : ∀ n : ℕ, lassoExU n = A / √(n : ℝ) + Bc * Real.log (n + 1) / n := by
    intro n
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [lassoExU, sparseGramBound, h22, Real.rpow_one]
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
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈a ^ 2⌉₊]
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

end Example

end EmpiricalProcess
