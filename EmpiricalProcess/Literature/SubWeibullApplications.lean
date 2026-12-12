/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullVariance
import EmpiricalProcess.Maximal.Bernstein

/-!
# Covariance estimation in the maximum elementwise norm

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Section 4.1 (pp. 1403–1404): for independent random vectors `X₁, …, Xₙ ∈ ℝ^p` with
`‖Xᵢ(j)‖_{ψ_α} ≤ K` for all `i, j` (the marginal sub-Weibull assumption (4.3)), `0 < α ≤ 2`,
Theorem 4.1 bounds
`Δₙ = max_{j,k} |n⁻¹ ∑ᵢ (Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k))|`: with probability at least
`1 - 3 e^{-t}`,
`Δₙ ≤ 7 A √((t + 2 log p) / n) + C_α K² (log (2n)) ^ (2 / α) (t + 2 log p) ^ (2 / α) / n`,
`A² = max_{j,k} n⁻¹ ∑ᵢ Var(Xᵢ(j) Xᵢ(k))`. The proof (Appendix E.1, p. 1445) applies Theorem 3.4
with `q = p²` to the products, whose `ψ_{α/2}` norms are at most `K²` by (3.5).

## Main results

* `orliczNorm_psiExp_const_le`: `‖c‖_{ψ_β} ≤ |c| / (log 2) ^ (1 / β)`.
* `orliczNorm_psiExp_sub_integral_le`: centering for `0 < β ≤ 1`,
  `‖W - EW‖_{ψ_β} ≤ c_β ‖W‖_{ψ_β}` with the explicit `c_β = psiExpCenterConst β`.
* `meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound`: **Theorem 4.1** with the Gaussian
  constant `c₁` free, given the moment inequality (displays (D.3)/(D.6) in the proofs of
  Theorems 3.2–3.3), `SubWeibullVarianceMomentBound (α / 2) c₁ C`, an explicit literature
  hypothesis (see its docstring).
* `meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound_sqrt_six`: the paper's form
  (`7`, `1 - 3e^{-t}`), with the paper's value `c₁ = √6` (proved, with the hypothesis
  discharged, in `EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`).

## Implementation notes

* The paper's proof applies Theorem 3.4 to the uncentered products with the bound `K²`;
  Theorem 3.4 needs mean-zero vectors, and centering a `ψ_{α/2}` variable costs the factor
  `c_{α/2}` (`orliczNorm_psiExp_sub_integral_le`), which is absorbed in `C_α`.
* The maximum is over all ordered pairs `(j, k)`, indexed by `Fin (p * p)` through
  `finProdFinEquiv`; `log (p * p) = 2 log p`.
* The moment hypothesis is used only through Theorem 3.4 as formalized in
  `EmpiricalProcess.Literature.SubWeibullVariance`; it is not discharged here. It is proved for
  every `α > 0`, with this library's constants, in
  `EmpiricalProcess.Literature.SubWeibullVarianceMoments`, which also states Theorem 4.1 without
  it (`meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst`).
* Theorem 4.2, the elementwise route to `RIPₙ(k)` of Section 4.2 and the restricted eigenvalue
  transfer of Section 4.3 are in `EmpiricalProcess.Literature.SubWeibullCovariance`; Theorems
  4.3 and 4.4 are in `EmpiricalProcess.Literature.SubWeibullRIP`, Theorem 4.5 in
  `EmpiricalProcess.Literature.SubWeibullLasso` (`γ ≤ 1`) and
  `EmpiricalProcess.Literature.SubWeibullLassoGeneral` (every `γ > 0`), and Theorem 4.6 in
  `EmpiricalProcess.Literature.SubWeibullLassoPolynomial`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section Centering

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ}

/-- A variable with a finite `ψ_β` norm is integrable. This duplicates the public lemma of the
same name in `EmpiricalProcess.Literature.SubWeibullMoments`, which this file does not
import. -/
private theorem integrable_of_orliczNorm_psiExp_lt [IsProbabilityMeasure μ] (hβ : 0 < β)
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {C : ℝ}
    (hC : orliczNorm (psiExp β) Y μ < ENNReal.ofReal C) : Integrable Y μ := by
  refine integrable_of_lintegral_enorm_sq_ne_top hY (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_of_eq (lintegral_congr fun ω => ?_)).trans (lintegral_rpow_le hβ hC two_pos)))
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), Real.rpow_two]

/-- The `ψ_β` norm of a constant: `‖c‖_{ψ_β} ≤ |c| / (log 2) ^ (1 / β)` on a probability
space. -/
theorem orliczNorm_psiExp_const_le [IsProbabilityMeasure μ] (hβ : 0 < β) (c : ℝ) :
    orliczNorm (psiExp β) (fun _ : Ω => c) μ ≤
      ENNReal.ofReal (|c| / Real.log 2 ^ (1 / β)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [orliczNorm_psiExp_zero hβ]
    exact zero_le
  have hl : 0 < Real.log 2 ^ (1 / β) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set C := |c| / Real.log 2 ^ (1 / β) with hC
  have hC0 : 0 < C := div_pos (abs_pos.2 hc) hl
  refine orliczNorm_le_of_lintegral (C := C.toNNReal) (Real.toNNReal_pos.2 hC0) ?_
  rw [Real.coe_toNNReal _ hC0.le, lintegral_const, measure_univ, mul_one]
  have e : |c| / C = Real.log 2 ^ (1 / β) := by
    rw [hC]
    field_simp
  rw [e, psiExp, ← Real.rpow_mul (Real.log_pos one_lt_two).le, one_div_mul_cancel hβ.ne',
    Real.rpow_one, Real.exp_log two_pos]
  norm_num

/-- The centering constant `c_β = 2 ^ (1 / β - 1) (1 + 2 (1 / (β e)) ^ (1 / β) / (log 2) ^ (1 / β))`
of `orliczNorm_psiExp_sub_integral_le`. -/
noncomputable def psiExpCenterConst (β : ℝ) : ℝ :=
  2 ^ (1 / β - 1) * (1 + 2 * (1 / β / Real.exp 1) ^ (1 / β) / Real.log 2 ^ (1 / β))

theorem psiExpCenterConst_pos {β : ℝ} (hβ : 0 < β) : 0 < psiExpCenterConst β := by
  unfold psiExpCenterConst
  positivity

/-- **Centering** for `0 < β ≤ 1`: `‖W - EW‖_{ψ_β} ≤ c_β ‖W‖_{ψ_β}`, from the quasi-triangle
inequality, `‖c‖_{ψ_β} ≤ |c| / (log 2) ^ (1 / β)` and `|EW| ≤ ‖W‖₁ ≤ 2 (1 / (β e)) ^ (1 / β)
‖W‖_{ψ_β}`. -/
theorem orliczNorm_psiExp_sub_integral_le [IsProbabilityMeasure μ] (hβ : 0 < β) (hβ1 : β ≤ 1)
    {W : Ω → ℝ} (hW : AEMeasurable W μ) (hfin : orliczNorm (psiExp β) W μ < ⊤) :
    orliczNorm (psiExp β) (fun ω => W ω - ∫ ω', W ω' ∂μ) μ ≤
      ENNReal.ofReal (psiExpCenterConst β) * orliczNorm (psiExp β) W μ := by
  set N := orliczNorm (psiExp β) W μ with hN
  set m := ∫ ω', W ω' ∂μ with hm
  set c₁ := 2 * (1 / β / Real.exp 1) ^ (1 / β) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hl : 0 < Real.log 2 ^ (1 / β) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  -- `|E W| ≤ c₁ ‖W‖`
  have hmean : ENNReal.ofReal |m| ≤ ENNReal.ofReal c₁ * N := by
    have h1 := lpNorm_le (μ := μ) hβ hfin le_rfl
    simp only [div_one, ENNReal.rpow_one, Real.rpow_one] at h1
    calc ENNReal.ofReal |m| = ‖m‖ₑ := (Real.enorm_eq_ofReal_abs m).symm
      _ ≤ ∫⁻ ω, ‖W ω‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ω, ENNReal.ofReal |W ω| ∂μ :=
          lintegral_congr fun ω => Real.enorm_eq_ofReal_abs _
      _ ≤ _ := h1
  have hconst : orliczNorm (psiExp β) (fun _ : Ω => -m) μ ≤
      ENNReal.ofReal (c₁ / Real.log 2 ^ (1 / β)) * N := by
    refine (orliczNorm_psiExp_const_le hβ (-m)).trans ?_
    set a := Real.log 2 ^ (1 / β) with ha
    calc ENNReal.ofReal (|-m| / a) = ENNReal.ofReal |m| * ENNReal.ofReal a⁻¹ := by
          rw [abs_neg, ← ENNReal.ofReal_mul (abs_nonneg _), ← div_eq_mul_inv]
      _ ≤ ENNReal.ofReal c₁ * N * ENNReal.ofReal a⁻¹ := by gcongr
      _ = ENNReal.ofReal (c₁ / a) * N := by
          rw [div_eq_mul_inv c₁ a, ENNReal.ofReal_mul hc₁0]
          ring
  have hfun : (fun ω => W ω - m) = fun ω => W ω + (fun _ : Ω => -m) ω := by
    funext ω
    ring
  rw [hfun]
  refine (orliczNorm_psiExp_add_le hβ hβ1 hW).trans ?_
  have h2 : (2 : ℝ≥0∞) ^ (1 / β - 1) = ENNReal.ofReal (2 ^ (1 / β - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc (2 : ℝ≥0∞) ^ (1 / β - 1) * (N + orliczNorm (psiExp β) (fun _ : Ω => -m) μ)
      ≤ (2 : ℝ≥0∞) ^ (1 / β - 1) * (N + ENNReal.ofReal (c₁ / Real.log 2 ^ (1 / β)) * N) := by
        gcongr
    _ = ENNReal.ofReal (psiExpCenterConst β) * N := by
        rw [h2, psiExpCenterConst, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ← hc₁]
        ring

end Centering

section Covariance

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The centered products `Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k)`, with the pairs `(j, k)` indexed by
`m ∈ Fin (p * p)` through `finProdFinEquiv`. -/
noncomputable def centeredPairProducts (μ : Measure Ω) {n p : ℕ} (X : Fin n → Ω → Fin p → ℝ) :
    Fin n → Ω → Fin (p * p) → ℝ := fun i ω m =>
  X i ω (finProdFinEquiv.symm m).1 * X i ω (finProdFinEquiv.symm m).2 -
    ∫ ω', X i ω' (finProdFinEquiv.symm m).1 * X i ω' (finProdFinEquiv.symm m).2 ∂μ

/-- The centered products of independent vectors with `‖Xᵢ(j)‖_{ψ_α} ≤ K` (`0 < α ≤ 2`) are
measurable, independent and centered, with `ψ_{α/2}` norms at most `c_{α/2} K²` (by (3.5) and
centering). -/
theorem centeredPairProducts_props {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p : ℕ}
    {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) :
    (∀ i, Measurable (centeredPairProducts μ X i)) ∧ iIndepFun (centeredPairProducts μ X) μ ∧
      (∀ i m, ∫ ω, centeredPairProducts μ X i ω m ∂μ = 0) ∧
      ∀ i m, orliczNorm (psiExp (α / 2)) (fun ω => centeredPairProducts μ X i ω m) μ ≤
        ENNReal.ofReal (psiExpCenterConst (α / 2) * K ^ 2) := by
  have hβ : 0 < α / 2 := by positivity
  have hβ1 : α / 2 ≤ 1 := by linarith
  have hcoord : ∀ i j, Measurable fun ω => X i ω j := fun i j =>
    (measurable_pi_apply j).comp (hXm i)
  have hfinX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ < ⊤ := fun i j =>
    (hKX i j).trans_lt ENNReal.ofReal_lt_top
  have hinv : (α / 2)⁻¹ = α⁻¹ + α⁻¹ := by field_simp; ring
  have hprod : ∀ i j k, orliczNorm (psiExp (α / 2)) (fun ω => X i ω j * X i ω k) μ ≤
      ENNReal.ofReal (K ^ 2) := by
    intro i j k
    refine (orliczNorm_psiExp_mul_le hα hα hinv (hcoord i j).aemeasurable (hfinX i j)
      (hfinX i k)).trans ?_
    rw [sq, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (hKX i j) (hKX i k)
  have hprodint : ∀ i j k, Integrable (fun ω => X i ω j * X i ω k) μ := fun i j k =>
    integrable_of_orliczNorm_psiExp_lt hβ ((hcoord i j).mul (hcoord i k)).aemeasurable
      ((hprod i j k).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (lt_add_one (K ^ 2))))
  have hc := psiExpCenterConst_pos hβ
  refine ⟨fun i => measurable_pi_iff.2 fun m => ((hcoord i _).mul (hcoord i _)).sub_const _,
    ?_, fun i m => ?_, fun i m => ?_⟩
  · refine hind.comp (fun i (x : Fin p → ℝ) (m : Fin (p * p)) =>
      x (finProdFinEquiv.symm m).1 * x (finProdFinEquiv.symm m).2 -
        ∫ ω', X i ω' (finProdFinEquiv.symm m).1 * X i ω' (finProdFinEquiv.symm m).2 ∂μ)
      fun i => ?_
    exact measurable_pi_iff.2 fun m => by fun_prop
  · simp only [centeredPairProducts]
    rw [integral_sub (hprodint i _ _) (integrable_const _)]
    simp
  · have h := orliczNorm_psiExp_sub_integral_le hβ hβ1
      ((hcoord i (finProdFinEquiv.symm m).1).mul
        (hcoord i (finProdFinEquiv.symm m).2)).aemeasurable
      ((hprod i _ _).trans_lt ENNReal.ofReal_lt_top)
    refine h.trans ?_
    rw [ENNReal.ofReal_mul hc.le]
    gcongr
    exact hprod i _ _

/-- **Theorem 4.1** (p. 1404) with the Gaussian constant `c₁` free, given the moment inequality
(displays (D.3) and (D.6) in the proofs of Theorems 3.2 and 3.3, pp. 1441–1443) for the order
`α / 2`, `SubWeibullVarianceMomentBound (α / 2) c₁ C`. Let `X₁, …, Xₙ` be independent random
vectors in `ℝ^p` (`n, p ≥ 1`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K` for all `i, j` (`0 < α ≤ 2`, `K > 0`),
and let `A² ≥ n⁻¹ ∑ᵢ Var(Xᵢ(j) Xᵢ(k))` for all `j, k`. Then for every real `t`, with
`s = t + log (p²)`, with probability at least `1 - e · e^{-t}`,
`max_{j,k} |n⁻¹ ∑ᵢ (Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k))| <
e c₁ √(A² s / n) + e C c_{α/2} K² (log (n + 1)) ^ (2 / α) s ^ (2 / α) / n`
(`c_β = psiExpCenterConst β`). The proof is the paper's (Appendix E.1, p. 1445): Theorem 3.4
with `q = p²` applied to the centered products. -/
theorem meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound {α c₁ C : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2) (hc₁ : 0 ≤ c₁) (hC : 0 < C)
    (hmb : SubWeibullVarianceMomentBound (α / 2) c₁ C) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {A2 : ℝ}
    (hA : ∀ j k, (∑ i, ∫ ω, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ) ^ 2 ∂μ) / n ≤
      A2) (t : ℝ) :
    μ {ω | ∃ j k, Real.exp 1 * c₁ * √(A2 * (t + Real.log (p * p)) / n) +
        Real.exp 1 * C * psiExpCenterConst (α / 2) * K ^ 2 * Real.log (n + 1) ^ (2 / α) *
          (t + Real.log (p * p)) ^ (2 / α) / n ≤
        |(∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ)) / n|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hβ : 0 < α / 2 := by positivity
  obtain ⟨hWm, hindW, hWmean, hWK⟩ := centeredPairProducts_props hα hα2 hXm hind hK hKX
  have hK'0 : 0 < psiExpCenterConst (α / 2) * K ^ 2 := by
    have := psiExpCenterConst_pos hβ
    positivity
  have hΓ : ∀ m, (∑ i, ∫ ω, centeredPairProducts μ X i ω m ^ 2 ∂μ) / n ≤ A2 := fun m =>
    hA (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  have h34 := meas_exists_abs_avg_ge_le_of_varianceMomentBound hβ hc₁ hC hmb hn
    (Nat.mul_pos hp hp) hWm hindW hWmean hK'0 hWK hΓ t
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨j, k, hjk⟩ := hω
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  have hmin : min (α / 2) 1 = α / 2 := min_eq_left (by linarith)
  have h2α : 1 / (α / 2) = 2 / α := by field_simp
  simp only [hmin, h2α, Equiv.symm_apply_apply, centeredPairProducts, Nat.cast_mul] at hjk ⊢
  convert hjk using 2
  ring

/-- **Theorem 4.1** (p. 1404) in the paper's form: given
`SubWeibullVarianceMomentBound (α / 2) √6 C` (`√6` is the paper's value of the Gaussian
constant, proved in the module `SubWeibullVarianceSqrtSix`; see
`meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound`
for `c₁` free), for `t ≥ 0`, with probability at least `1 - 3 e^{-t}`,
`max_{j,k} |n⁻¹ ∑ᵢ (Xᵢ(j) Xᵢ(k) - E Xᵢ(j) Xᵢ(k))| <
7 A √((t + log (p²)) / n) + C_α K² (log (2n)) ^ (2 / α) (t + log (p²)) ^ (2 / α) / n`
with `C_α = e C c_{α/2}` (`c_β = psiExpCenterConst β`). It follows from the paper's form of
Theorem 3.4, `meas_exists_abs_avg_ge_le_of_varianceMomentBound_sqrt_six`. -/
theorem meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound_sqrt_six {α C : ℝ}
    (hα : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C) (hmb : SubWeibullVarianceMomentBound (α / 2) √6 C)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) {A2 : ℝ}
    (hA : ∀ j k, (∑ i, ∫ ω, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ) ^ 2 ∂μ) / n ≤
      A2) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j k, 7 * √(A2 * (t + Real.log (p * p)) / n) +
        Real.exp 1 * C * psiExpCenterConst (α / 2) * K ^ 2 * Real.log (2 * n) ^ (2 / α) *
          (t + Real.log (p * p)) ^ (2 / α) / n ≤
        |(∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ)) / n|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) := by
  have hβ : 0 < α / 2 := by positivity
  obtain ⟨hWm, hindW, hWmean, hWK⟩ := centeredPairProducts_props hα hα2 hXm hind hK hKX
  have hK'0 : 0 < psiExpCenterConst (α / 2) * K ^ 2 := by
    have := psiExpCenterConst_pos hβ
    positivity
  have hΓ : ∀ m, (∑ i, ∫ ω, centeredPairProducts μ X i ω m ^ 2 ∂μ) / n ≤ A2 := fun m =>
    hA (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  have h34 := meas_exists_abs_avg_ge_le_of_varianceMomentBound_sqrt_six hβ hC hmb hn
    (Nat.mul_pos hp hp) hWm hindW hWmean hK'0 hWK hΓ ht
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨j, k, hjk⟩ := hω
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  have hmin : min (α / 2) 1 = α / 2 := min_eq_left (by linarith)
  have h2α : 1 / (α / 2) = 2 / α := by field_simp
  simp only [hmin, h2α, Equiv.symm_apply_apply, centeredPairProducts, Nat.cast_mul] at hjk ⊢
  convert hjk using 2
  ring

end Covariance


/-! ### Non-vacuity -/

/-- Trivial conclusion (the centered products vanish): the example shows only that the
hypotheses of Theorem 4.1 other than the moment inequality hold for one constant vector
(`n = p = 1`, `X = 1`, `K = (log 2) ^ (-1 / α)`, `A² = 0`); so the theorem is not vacuous given
`SubWeibullVarianceMomentBound (α / 2) √6 C`. -/
example {α C : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C)
    (hmb : SubWeibullVarianceMomentBound (α / 2) √6 C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.dirac ()) {ω : Unit | ∃ j k : Fin 1, 7 * √(0 * (t + Real.log (1 * 1)) / 1) +
        Real.exp 1 * C * psiExpCenterConst (α / 2) * (1 / Real.log 2 ^ (1 / α)) ^ 2 *
          Real.log (2 * 1) ^ (2 / α) * (t + Real.log (1 * 1)) ^ (2 / α) / 1 ≤
        |(∑ i : Fin 1, ((fun _ _ _ => (1 : ℝ)) i ω j * (fun _ _ _ => (1 : ℝ)) i ω k -
          ∫ ω', (fun _ _ _ => (1 : ℝ)) i ω' j * (fun _ _ _ => (1 : ℝ)) i ω' k
            ∂(Measure.dirac ()))) / 1|} ≤ ENNReal.ofReal (3 * Real.exp (-t)) := by
  have hl : 0 < Real.log 2 ^ (1 / α) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have h := meas_exists_abs_avg_mul_sub_ge_le_of_varianceMomentBound_sqrt_six
    (μ := Measure.dirac ())
    (X := fun (_ : Fin 1) (_ : Unit) (_ : Fin 1) => (1 : ℝ)) hα hα2 hC hmb one_pos one_pos
    (fun _ => measurable_const) iIndepFun.of_subsingleton (K := 1 / Real.log 2 ^ (1 / α))
    (by positivity) (fun _ _ => by
      have := orliczNorm_psiExp_const_le (μ := Measure.dirac ()) hα (1 : ℝ)
      simpa using this) (A2 := 0) (fun _ _ => by simp) ht
  simpa using h

end EmpiricalProcess
