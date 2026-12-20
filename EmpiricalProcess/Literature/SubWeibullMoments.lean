/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullSums
import EmpiricalProcess.Maximal.Bernstein
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The moment inequality for weighted sums of sub-Weibull variables (`α ≤ 1`)

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

The proof of Theorem 3.1 (Appendix D, pp. 1437–1438) rests on the moment inequality
`‖∑ aᵢ Xᵢ‖_p ≤ C(α) (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_∞)`, `p ≥ 1`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`, for
independent mean-zero `Xᵢ` and `0 < α ≤ 1`, which the paper takes from symmetrization, a
contraction principle and the moment bounds of Latała (1997, Theorem 2 and Example 3.3) and of
Hitczenko, Montgomery-Smith and Oleszkiewicz (1997) for symmetric Weibull variables. In
`EmpiricalProcess.Literature.SubWeibullSums` it is the hypothesis `SubWeibullSumMomentBound α C`.
This file proves it, with an explicit constant, by a direct argument.

## Main results

* `meas_lt_abs_sum_le_of_truncation`: for `k i > ‖Xᵢ‖_{ψ_α}`, `B ≥ |aᵢ| kᵢ`,
  `σ² ≥ ∑ aᵢ² kᵢ²` and `x > 0`,
  `P(|∑ aᵢ Xᵢ| > x) ≤ ∑ᵢ P(|aᵢ Xᵢ| > x) + 2 e^{-x ^ α / (8 B ^ α)} + 2 e^{-x² / (16 c_α σ²)}`,
  `c_α = (4 / (α e)) ^ (2 / α)`: truncation at level `x`, a Chernoff bound for the truncated
  sum (whose exponential moments are controlled at `λ ≤ x ^ (α - 1) / (2 B ^ α)` through
  `λ |aᵢ Xᵢ| ≤ (|Xᵢ| / kᵢ) ^ α / 2`), and the union bound.
* `lpNorm_sum_le_of_truncation`: integrating the tail, for `p ≥ 2`,
  `‖∑ aᵢ Xᵢ‖_p ≤ C_B(α) p ^ (1 / α) B + C_σ(α) √p σ`.
* `subWeibullSumMomentBound_const`: `SubWeibullSumMomentBound α C(α)` with
  `C(α) = subWeibullMomentConst α`, for every `α` (the statement is vacuous unless `0 < α ≤ 1`).
* `orliczNorm_psiGBO_sum_le_subWeibullMomentConst`, `meas_abs_sum_ge_le_subWeibullMomentConst`:
  Theorem 3.1 (p. 1397) for `0 < α ≤ 1`, norm and tail bounds, without the moment hypothesis,
  with this library's `C(α)` in place of the paper's. They have the paper's `L_n(α)` only for
  `α < 1`: at `α = 1` the paper uses its `α ≥ 1` formula for `L_n(1)`, which is smaller, and
  that case is not covered.

## Implementation notes

* The argument differs from the paper's. The union-bound term integrates to
  `∑ᵢ E|aᵢ Xᵢ| ^ p ≤ 2 (p / (α e)) ^ (p / α) ‖b‖_p ^ p`, and
  `p ^ (1 / α) ‖b‖_p ≤ p ^ (1 / α) ‖b‖_∞ ^ (1 - 2 / p) ‖b‖₂ ^ (2 / p)` is split at
  `‖b‖₂ / ‖b‖_∞ = e ^ (p / 2)` into `e p ^ (1 / α) ‖b‖_∞ + e (2 q / e) ^ q √p ‖b‖₂`,
  `q = 1 / α - 1 / 2` (`rpow_mul_rpow_inv_le`); this is the same `ℓ_p` term as in the bound of
  Hitczenko, Montgomery-Smith and Oleszkiewicz. The layer-cake integrals of the two exponential
  tails use `Γ(y) ≤ 2 (2 (y - 1) / e) ^ (y - 1)` for `y ≥ 1`.
* The constant `C(α)` is this library's and is not optimized. The paper's value
  `max {√2, 2 ^ (1 / α)} √8 e³ (2π) ^ (1 / 4) e ^ (1 / 24) (e ^ (2 / e) / α) ^ (1 / α)` rests on
  its display (D.1), which is false for `α < 1` (see `EmpiricalProcess.Literature.SubWeibullSums`);
  it is not established here.
* For `1 ≤ p < 2` the bound at `p = 2` is used, which costs the factor `2 ^ (1 / α)` in `C(α)`.
* The `ψ_α` norms enter through constants `kᵢ > ‖Xᵢ‖_{ψ_α}`; the final statement follows by
  letting `kᵢ ↓ ‖Xᵢ‖_{ψ_α}`. Variables with `‖Xᵢ‖_{ψ_α} = 0` need no separate treatment.
* The case `α > 1` (with `‖b‖_{β(α)}`, `β(α) = α / (α - 1)`) is not covered by this argument: the
  truncation uses `|y| ≤ |y| ^ α x ^ (1 - α)` for `|y| ≤ x`, which needs `α ≤ 1`. It is proved
  by a moment generating function argument in `EmpiricalProcess.Literature.SubWeibullSumsConjugate`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal Nat

section Elementary

/-- `t ^ s ≤ (2 s / e) ^ s e ^ {t / 2}` for `s, t ≥ 0`. -/
theorem rpow_le_two_mul_exp_half {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    t ^ s ≤ (2 * s / Real.exp 1) ^ s * Real.exp (t / 2) := by
  rcases hs.eq_or_lt with rfl | hs0
  · simp only [Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  have h := rpow_le_mul_exp (u := t / 2) (by positivity) hs0
  have e1 : t ^ s = 2 ^ s * (t / 2) ^ s := by
    rw [Real.div_rpow ht zero_le_two]
    field_simp
  have e2 : (2 * s / Real.exp 1) ^ s = 2 ^ s * (s / Real.exp 1) ^ s := by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
  rw [e1, e2, mul_assoc]
  gcongr

/-- `Γ(y) ≤ 2 (2 (y - 1) / e) ^ (y - 1)` for `y ≥ 1`. -/
theorem Gamma_le_two_mul_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.Gamma y ≤ 2 * (2 * (y - 1) / Real.exp 1) ^ (y - 1) := by
  set c := (2 * (y - 1) / Real.exp 1) ^ (y - 1) with hc
  rw [Real.Gamma_eq_integral (by linarith)]
  have hg : IntegrableOn (fun x : ℝ => c * Real.exp ((-1 / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul c
  calc ∫ x in Ioi 0, Real.exp (-x) * x ^ (y - 1)
      ≤ ∫ x in Ioi 0, c * Real.exp ((-1 / 2) * x) := by
        refine setIntegral_mono_on (Real.GammaIntegral_convergent (by linarith)) hg
          measurableSet_Ioi fun x hx => ?_
        have h := rpow_le_two_mul_exp_half (s := y - 1) (by linarith) (le_of_lt hx)
        have e : Real.exp (-x) * Real.exp (x / 2) = Real.exp ((-1 / 2) * x) := by
          rw [← Real.exp_add]
          ring_nf
        calc Real.exp (-x) * x ^ (y - 1) ≤ Real.exp (-x) * (c * Real.exp (x / 2)) :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = c * Real.exp ((-1 / 2) * x) := by rw [← e]; ring
    _ = 2 * c := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
        simp only [mul_zero, Real.exp_zero]
        ring

/-- The layer-cake integral of a stretched-exponential tail:
`p ∫₀^∞ t ^ (p - 1) e^{-b t ^ β} dt ≤ e (2 y / (e b)) ^ y` with `y = p / β ≥ 1`. -/
theorem lintegral_exp_neg_mul_rpow_le {b β p : ℝ} (hb : 0 < b) (hβ : 0 < β) (hβp : β ≤ p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi 0,
        ENNReal.ofReal (Real.exp (-b * t ^ β)) * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (Real.exp 1 * (2 * (p / β) / (Real.exp 1 * b)) ^ (p / β)) := by
  have hp : 0 < p := hβ.trans_le hβp
  set y := p / β with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hβ]; linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-b * t ^ β)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hβ hb
  have hlin : ∫⁻ t in Ioi 0,
      ENNReal.ofReal (Real.exp (-b * t ^ β)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-b * t ^ β)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  rw [hlin, integral_rpow_mul_exp_neg_mul_rpow hβ (by linarith) hb, ← ENNReal.ofReal_mul hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (p - 1 + 1) / β = y := by rw [hy]; ring_nf
  have e2 : -(p - 1 + 1) / β = -y := by rw [hy]; ring
  rw [e1, e2]
  have hG := Gamma_le_two_mul_rpow hy1
  have hbpos : 0 < b ^ (-y) := Real.rpow_pos_of_pos hb _
  have hpy : p * (1 / β) = y := by rw [hy]; ring
  have hmono : (2 * (y - 1) / Real.exp 1) ^ (y - 1) ≤ (2 * y / Real.exp 1) ^ (y - 1) :=
    Real.rpow_le_rpow (by have := Real.exp_pos 1; positivity)
      (by gcongr; linarith) (by linarith)
  have hsplit : (2 * y / Real.exp 1) ^ y =
      (2 * y / Real.exp 1) ^ (y - 1) * (2 * y / Real.exp 1) := by
    rw [← Real.rpow_add_one (by positivity)]
    ring_nf
  have hfin : Real.exp 1 * (2 * y / (Real.exp 1 * b)) ^ y =
      Real.exp 1 * (2 * y / Real.exp 1) ^ y * b ^ (-y) := by
    rw [show 2 * y / (Real.exp 1 * b) = (2 * y / Real.exp 1) * b⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le, Real.rpow_neg hb.le]
    ring
  rw [hfin, hsplit]
  calc p * (b ^ (-y) * (1 / β) * Real.Gamma y) = b ^ (-y) * y * Real.Gamma y := by
        rw [← hpy]; ring
    _ ≤ b ^ (-y) * y * (2 * (2 * y / Real.exp 1) ^ (y - 1)) := by
        gcongr
        exact hG.trans (by gcongr)
    _ = Real.exp 1 * ((2 * y / Real.exp 1) ^ (y - 1) * (2 * y / Real.exp 1)) * b ^ (-y) := by
        field_simp

/-- `e^w - 1 - w ≤ w² e^w / 2` for `w ≥ 0`. -/
theorem exp_sub_one_sub_le_sq_mul_exp {w : ℝ} (hw : 0 ≤ w) :
    Real.exp w - 1 - w ≤ w ^ 2 * Real.exp w / 2 := by
  have h1 := hasSum_exp_sub_one_sub w
  have h2 : HasSum (fun n : ℕ => w ^ n / (n ! : ℝ)) (Real.exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h3 := h2.mul_left (w ^ 2 / 2)
  rw [show w ^ 2 * Real.exp w / 2 = w ^ 2 / 2 * Real.exp w by ring]
  refine hasSum_le (fun k => ?_) h1 h3
  have hf : (2 : ℝ) * (k ! : ℝ) ≤ ((k + 2)! : ℝ) := by
    have : 2 * k ! ≤ (k + 2)! := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast this
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ (by positivity)]
  calc w ^ (k + 2) = w ^ 2 / 2 * (w ^ k / (k ! : ℝ)) * (2 * (k ! : ℝ)) := by
        field_simp
        ring
    _ ≤ w ^ 2 / 2 * (w ^ k / (k ! : ℝ)) * ((k + 2)! : ℝ) := by gcongr

/-- The constant `(4 / (α e)) ^ (2 / α)` of `sq_le_mul_exp_half_rpow`. -/
noncomputable def subWeibullSqConst (α : ℝ) : ℝ := (4 / α / Real.exp 1) ^ (2 / α)

theorem subWeibullSqConst_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullSqConst α := by
  unfold subWeibullSqConst
  positivity

/-- `v² ≤ (4 / (α e)) ^ (2 / α) e^{v ^ α / 2}` for `v ≥ 0` and `α > 0`. -/
theorem sq_le_mul_exp_half_rpow {α v : ℝ} (hα : 0 < α) (hv : 0 ≤ v) :
    v ^ 2 ≤ subWeibullSqConst α * Real.exp (v ^ α / 2) := by
  have h := rpow_le_two_mul_exp_half (s := 2 / α) (t := v ^ α) (by positivity) (by positivity)
  rw [← Real.rpow_mul hv, mul_div_cancel₀ _ hα.ne'] at h
  unfold subWeibullSqConst
  convert h using 3
  · norm_cast
  · ring

end Elementary

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

/-- The Chernoff bound for a sum of independent centered variables with a bound on the
exponential remainder: if `∑ᵢ E(e^{λ|Zᵢ|} - 1 - λ|Zᵢ|) ≤ V` with `λ ≥ 0`, then
`P(∑ᵢ (Zᵢ - EZᵢ) ≥ x) ≤ exp (-λ x + V)`. -/
theorem measureReal_le_sum_sub_integral_le_exp [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEMeasurable (Z i) μ) (hZ1 : ∀ i, Integrable (Z i) μ)
    {l V : ℝ} (hl : 0 ≤ l) (hV0 : 0 ≤ V)
    (hV : ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ ≤
      ENNReal.ofReal V) (x : ℝ) :
    μ.real {ω | x ≤ ∑ i, (Z i ω - μ[Z i])} ≤ Real.exp (-l * x + V) := by
  set E : ι → ℝ≥0∞ := fun i =>
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ with hEdef
  have hEi : ∀ i, E i ≠ ⊤ := fun i =>
    ((Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)).trans hV).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hW := fun i => mgf_sub_integral_le (hZ i) (hZ1 i) hl (hEi i)
  set W : ι → Ω → ℝ := fun i ω => Z i ω - μ[Z i] with hWdef
  have hindW : iIndepFun W μ :=
    hind.comp (fun i (y : ℝ) => y - ∫ ω, Z i ω ∂μ) (fun i => measurable_id.sub_const _)
  have hmgf : mgf (∑ i, W i) μ l = ∏ i, mgf (W i) μ l :=
    hindW.mgf_sum₀ (fun i => (hZ i).sub_const _) Finset.univ
  have hprod_pos : 0 < ∏ i, mgf (W i) μ l :=
    Finset.prod_pos fun i _ => mgf_pos (hW i).1
  have hint : Integrable (fun ω => Real.exp (l * (∑ i, W i) ω)) μ := by
    by_contra h
    rw [← hmgf, mgf_undef h] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hB : ∏ i, mgf (W i) μ l ≤ Real.exp V := by
    calc ∏ i, mgf (W i) μ l ≤ ∏ i, Real.exp (E i).toReal :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => (hW i).2
      _ = Real.exp (∑ i, (E i).toReal) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp V := by
          refine Real.exp_le_exp.2 ?_
          rw [← ENNReal.toReal_sum fun i _ => hEi i]
          exact ENNReal.toReal_le_of_le_ofReal hV0 hV
  have hch := measure_ge_le_exp_mul_mgf x hl hint
  have hset : {ω | x ≤ (∑ i, W i) ω} = {ω | x ≤ ∑ i, (Z i ω - μ[Z i])} := by
    ext ω
    simp [hWdef, Finset.sum_apply]
  rw [hset, hmgf] at hch
  refine hch.trans ?_
  calc Real.exp (-l * x) * ∏ i, mgf (W i) μ l ≤ Real.exp (-l * x) * Real.exp V :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ = Real.exp (-l * x + V) := (Real.exp_add _ _).symm

/-- The two-sided form of `measureReal_le_sum_sub_integral_le_exp`:
`P(|∑ᵢ (Zᵢ - EZᵢ)| ≥ x) ≤ 2 exp (-λ x + V)`. -/
theorem measure_le_abs_sum_sub_integral_le_exp [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEMeasurable (Z i) μ) (hZ1 : ∀ i, Integrable (Z i) μ)
    {l V : ℝ} (hl : 0 ≤ l) (hV0 : 0 ≤ V)
    (hV : ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ ≤
      ENNReal.ofReal V) (x : ℝ) :
    μ {ω | x ≤ |∑ i, (Z i ω - μ[Z i])|} ≤ ENNReal.ofReal (2 * Real.exp (-l * x + V)) := by
  have h1 := measureReal_le_sum_sub_integral_le_exp hind hZ hZ1 hl hV0 hV x
  have hindN : iIndepFun (fun i ω => -Z i ω) μ :=
    hind.comp (fun _ (y : ℝ) => -y) (fun _ => measurable_neg)
  have hVN : ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |-Z i ω|) - 1 - l * |-Z i ω|) ∂μ ≤
      ENNReal.ofReal V := by simpa only [abs_neg] using hV
  have h2 := measureReal_le_sum_sub_integral_le_exp hindN (fun i => (hZ i).neg)
    (fun i => (hZ1 i).neg) hl hV0 hVN x
  have hsub : {ω | x ≤ |∑ i, (Z i ω - μ[Z i])|} ⊆
      {ω | x ≤ ∑ i, (Z i ω - μ[Z i])} ∪
        {ω | x ≤ ∑ i, (-Z i ω - ∫ ω', -Z i ω' ∂μ)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_abs'.1 hω with h | h
    · right
      simp only [integral_neg, sub_neg_eq_add]
      have : ∑ i, (-Z i ω + μ[Z i]) = -∑ i, (Z i ω - μ[Z i]) := by
        rw [← Finset.sum_neg_distrib]
        congr 1
        ext i
        ring
      rw [this]
      linarith
    · left
      exact h
  calc μ {ω | x ≤ |∑ i, (Z i ω - μ[Z i])|}
      ≤ μ {ω | x ≤ ∑ i, (Z i ω - μ[Z i])} +
        μ {ω | x ≤ ∑ i, (-Z i ω - ∫ ω', -Z i ω' ∂μ)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-l * x + V)) + ENNReal.ofReal (Real.exp (-l * x + V)) := by
        gcongr
        · rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal h1
        · rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        ring_nf

end Chernoff

section OneVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α k : ℝ} {X : Ω → ℝ}

/-- With an admissible constant `k > ‖X‖_{ψ_α}`, `E e^{(|X| / k) ^ α} ≤ 2`. -/
theorem lintegral_exp_rpow_le_two [IsProbabilityMeasure μ] (hα : 0 < α)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ ≤ 2 := by
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hadm := lintegral_psiExp_le_one hα (C := k.toNNReal) hk
  simp only [Real.coe_toNNReal _ hk0.le] at hadm
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) =
      ENNReal.ofReal (psiExp α (|X ω| / k)) + 1 := by
    intro ω
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiExp_nonneg (by positivity)) zero_le_one,
      psiExp, sub_add_cancel]
  rw [lintegral_congr hpt, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]
  calc _ ≤ (1 : ℝ≥0∞) + 1 := by gcongr
    _ = 2 := one_add_one_eq_two

/-- `x² ≤ (4 / (α e)) ^ (2 / α) k² e^{(|x| / k) ^ α}` for `k > 0`. -/
theorem sq_le_mul_exp_rpow_div (hα : 0 < α) (hk : 0 < k) (x : ℝ) :
    x ^ 2 ≤ subWeibullSqConst α * k ^ 2 * Real.exp ((|x| / k) ^ α) := by
  have h := sq_le_mul_exp_half_rpow hα (div_nonneg (abs_nonneg x) hk.le)
  have hu : 0 ≤ (|x| / k) ^ α := by positivity
  have h2 : Real.exp ((|x| / k) ^ α / 2) ≤ Real.exp ((|x| / k) ^ α) :=
    Real.exp_le_exp.2 (by linarith)
  have hx : x ^ 2 = k ^ 2 * (|x| / k) ^ 2 := by
    rw [div_pow, sq_abs]
    field_simp
  rw [hx]
  have hc := subWeibullSqConst_pos hα
  calc k ^ 2 * (|x| / k) ^ 2
      ≤ k ^ 2 * (subWeibullSqConst α * Real.exp ((|x| / k) ^ α / 2)) := by gcongr
    _ ≤ k ^ 2 * (subWeibullSqConst α * Real.exp ((|x| / k) ^ α)) := by gcongr
    _ = _ := by ring

/-- With an admissible constant `k > ‖X‖_{ψ_α}`, `E X² ≤ 2 (4 / (α e)) ^ (2 / α) k²`. -/
theorem lintegral_sq_le_of_orliczNorm_lt [IsProbabilityMeasure μ] (hα : 0 < α)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal (2 * subWeibullSqConst α * k ^ 2) := by
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hc := subWeibullSqConst_pos hα
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (subWeibullSqConst α * k ^ 2) *
          ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_le_mul_exp_rpow_div hα hk0 _)
    _ = ENNReal.ofReal (subWeibullSqConst α * k ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (subWeibullSqConst α * k ^ 2) * 2 := by
        gcongr
        exact lintegral_exp_rpow_le_two hα hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- A variable with a finite `ψ_α` norm is square integrable. -/
theorem integrable_sq_of_orliczNorm_psiExp_lt [IsProbabilityMeasure μ] (hα : 0 < α)
    (hX : AEMeasurable X μ) (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) :
    Integrable (fun ω => X ω ^ 2) μ := by
  refine ⟨(hX.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have : ∫⁻ ω, ‖X ω ^ 2‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ :=
    lintegral_congr fun ω => Real.eNorm_of_nonneg (sq_nonneg _)
  rw [this]
  exact (lintegral_sq_le_of_orliczNorm_lt hα hk).trans_lt ENNReal.ofReal_lt_top

/-- A variable with a finite `ψ_α` norm is integrable. -/
theorem integrable_of_orliczNorm_psiExp_lt [IsProbabilityMeasure μ] (hα : 0 < α)
    (hX : AEMeasurable X μ) (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) :
    Integrable X μ :=
  ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2
    (integrable_sq_of_orliczNorm_psiExp_lt hα hX hk)).integrable one_le_two

/-- The truncation of `c x` at level `t`: `c x` if `|c x| ≤ t`, and `0` otherwise. -/
noncomputable def truncMul (c t x : ℝ) : ℝ := if |c * x| ≤ t then c * x else 0

theorem measurable_truncMul (c t : ℝ) : Measurable (truncMul c t) := by
  unfold truncMul
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

theorem abs_truncMul_le {c t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |truncMul c t x| ≤ t := by
  unfold truncMul
  split_ifs with h
  · exact h
  · simpa using ht

/-- The pointwise exponential remainder bound for the truncated variable: if `0 < α ≤ 1`,
`|c| k ≤ B` and `λ t ^ (1 - α) B ^ α ≤ 1 / 2`, then with `y = trunc_t(c x)`,
`e^{λ|y|} - 1 - λ|y| ≤ (λ² c² k² (4 / (α e)) ^ (2 / α) / 2) e^{(|x| / k) ^ α}`. -/
theorem exp_truncMul_sub_le (hα : 0 < α) (hα1 : α ≤ 1) (hk : 0 < k) {c t B l : ℝ}
    (hl : 0 ≤ l) (hcB : |c| * k ≤ B) (hlB : l * t ^ (1 - α) * B ^ α ≤ 1 / 2) (x : ℝ) :
    Real.exp (l * |truncMul c t x|) - 1 - l * |truncMul c t x| ≤
      l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α / 2 * Real.exp ((|x| / k) ^ α) := by
  have hcα := subWeibullSqConst_pos hα
  set u := (|x| / k) ^ α with hu
  have hu0 : 0 ≤ u := by positivity
  unfold truncMul
  split_ifs with h
  swap
  · simp only [abs_zero, mul_zero, Real.exp_zero, sub_self]
    positivity
  set y := |c * x| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hyα : y ≤ y ^ α * t ^ (1 - α) := by
    rcases hy0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hα.ne', zero_mul]
    calc y = y ^ α * y ^ (1 - α) := by
          rw [← Real.rpow_add hpos]
          simp
      _ ≤ y ^ α * t ^ (1 - α) := by gcongr
  have hB0 : 0 ≤ B := le_trans (by positivity) hcB
  have ht0 : 0 ≤ t := hy0.trans h
  have htα : 0 ≤ t ^ (1 - α) := Real.rpow_nonneg ht0 _
  have hyB : y ^ α ≤ B ^ α * u := by
    have e : y = (|c| * k) * (|x| / k) := by
      rw [hy, abs_mul]
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  have hw : l * y ≤ u / 2 := by
    calc l * y ≤ l * (y ^ α * t ^ (1 - α)) := mul_le_mul_of_nonneg_left hyα hl
      _ ≤ l * (B ^ α * u * t ^ (1 - α)) := by gcongr
      _ = (l * t ^ (1 - α) * B ^ α) * u := by ring
      _ ≤ 1 / 2 * u := mul_le_mul_of_nonneg_right hlB hu0
      _ = u / 2 := by ring
  have hw0 : 0 ≤ l * y := mul_nonneg hl hy0
  have h1 := exp_sub_one_sub_le_sq_mul_exp hw0
  have hy2 : y ^ 2 ≤ c ^ 2 * (subWeibullSqConst α * k ^ 2 * Real.exp (u / 2)) := by
    have := sq_le_mul_exp_half_rpow hα (div_nonneg (abs_nonneg x) hk.le)
    have hx : y ^ 2 = c ^ 2 * (k ^ 2 * (|x| / k) ^ 2) := by
      rw [hy, sq_abs, div_pow, sq_abs, mul_pow]
      field_simp
    rw [hx]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    calc k ^ 2 * (|x| / k) ^ 2
        ≤ k ^ 2 * (subWeibullSqConst α * Real.exp ((|x| / k) ^ α / 2)) := by gcongr
      _ = _ := by rw [hu]; ring
  calc Real.exp (l * y) - 1 - l * y ≤ (l * y) ^ 2 * Real.exp (l * y) / 2 := h1
    _ ≤ (l ^ 2 * (c ^ 2 * (subWeibullSqConst α * k ^ 2 * Real.exp (u / 2)))) *
          Real.exp (u / 2) / 2 := by
        rw [mul_pow]
        gcongr
    _ = l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α / 2 *
          (Real.exp (u / 2) * Real.exp (u / 2)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        ring_nf

/-- Integrated form of `exp_truncMul_sub_le`:
`E(e^{λ|y|} - 1 - λ|y|) ≤ λ² c² k² (4 / (α e)) ^ (2 / α)` for `y = trunc_t(c X)`. -/
theorem lintegral_exp_truncMul_sub_le [IsProbabilityMeasure μ] (hα : 0 < α) (hα1 : α ≤ 1)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) {c t B l : ℝ}
    (hl : 0 ≤ l) (hcB : |c| * k ≤ B) (hlB : l * t ^ (1 - α) * B ^ α ≤ 1 / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |truncMul c t (X ω)|) - 1 - l * |truncMul c t (X ω)|)
      ∂μ ≤ ENNReal.ofReal (l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α) := by
  have hk0 : 0 < k := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hk)
  have hcα := subWeibullSqConst_pos hα
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α / 2) *
          ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (exp_truncMul_sub_le hα hα1 hk0 hl hcB hlB _)
    _ = ENNReal.ofReal (l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α / 2) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / k) ^ α)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (l ^ 2 * c ^ 2 * k ^ 2 * subWeibullSqConst α / 2) * 2 := by
        gcongr
        exact lintegral_exp_rpow_le_two hα hk
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- The mean of the truncation of a centered `X`:
`|E trunc_t(c X)| ≤ 2 (4 / (α e)) ^ (2 / α) c² k² / t`. -/
theorem abs_integral_truncMul_le [IsProbabilityMeasure μ] (hα : 0 < α) (hXm : Measurable X)
    (hk : orliczNorm (psiExp α) X μ < ENNReal.ofReal k) (hmean : ∫ ω, X ω ∂μ = 0) {c t : ℝ}
    (ht : 0 < t) :
    |∫ ω, truncMul c t (X ω) ∂μ| ≤ 2 * subWeibullSqConst α * c ^ 2 * k ^ 2 / t := by
  have hX1 := integrable_of_orliczNorm_psiExp_lt hα hXm.aemeasurable hk
  have hX2 := integrable_sq_of_orliczNorm_psiExp_lt hα hXm.aemeasurable hk
  have hZ1 : Integrable (fun ω => truncMul c t (X ω)) μ :=
    Integrable.of_bound ((measurable_truncMul c t).comp hXm).aestronglyMeasurable t
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncMul_le ht.le _)
  have hcX : ∫ ω, c * X ω ∂μ = 0 := by rw [integral_const_mul, hmean, mul_zero]
  have hdiff : ∫ ω, truncMul c t (X ω) ∂μ = ∫ ω, (truncMul c t (X ω) - c * X ω) ∂μ := by
    rw [integral_sub hZ1 (hX1.const_mul c), hcX, sub_zero]
  have hpt : ∀ ω, |truncMul c t (X ω) - c * X ω| ≤ c ^ 2 / t * X ω ^ 2 := by
    intro ω
    unfold truncMul
    split_ifs with h
    · simp only [sub_self, abs_zero]
      positivity
    · rw [not_le] at h
      rw [zero_sub, abs_neg]
      have hsq : |c * X ω| * t ≤ (c * X ω) ^ 2 := by
        rw [← sq_abs (c * X ω), sq]
        exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
      calc |c * X ω| = |c * X ω| * t / t := by field_simp
        _ ≤ (c * X ω) ^ 2 / t := by gcongr
        _ = c ^ 2 / t * X ω ^ 2 := by ring
  have hEX2 : ∫ ω, X ω ^ 2 ∂μ ≤ 2 * subWeibullSqConst α * k ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      hX2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by have := subWeibullSqConst_pos hα; positivity)
      (lintegral_sq_le_of_orliczNorm_lt hα hk)
  rw [hdiff]
  calc |∫ ω, (truncMul c t (X ω) - c * X ω) ∂μ|
      ≤ ∫ ω, |truncMul c t (X ω) - c * X ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, c ^ 2 / t * X ω ^ 2 ∂μ :=
        integral_mono (hZ1.sub (hX1.const_mul c)).abs (hX2.const_mul _) hpt
    _ = c ^ 2 / t * ∫ ω, X ω ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ c ^ 2 / t * (2 * subWeibullSqConst α * k ^ 2) := by gcongr
    _ = _ := by ring

end OneVariable

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α : ℝ} {a k : Fin n → ℝ}

private lemma truncation_exp_bound {α x B cα σ2 : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hcα : 0 < cα) (hσ : 0 < σ2) :
    let l := min (1 / (2 * x ^ (1 - α) * B ^ α)) (x / (4 * cα * σ2))
    2 * Real.exp (-l * (x / 2) + l ^ 2 * cα * σ2) ≤
      2 * Real.exp (-(1 / (8 * B ^ α)) * x ^ α) +
      2 * Real.exp (-(1 / (16 * cα * σ2)) * x ^ (2 : ℝ)) := by
  dsimp only
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  set l₀ : ℝ := 1 / (2 * x ^ (1 - α) * B ^ α) with hl₀
  have hxα : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx _
  have hBα : 0 < B ^ α := Real.rpow_pos_of_pos hB _
  set l : ℝ := min l₀ (x / (4 * cα * σ2)) with hldef
  have hl0 : 0 ≤ l := le_min (by positivity) (by positivity)
  -- the exponent
  have hlx : l ≤ x / (4 * cα * σ2) := min_le_right _ _
  have hexp : -l * (x / 2) + l ^ 2 * cα * σ2 ≤ -(l * x / 4) := by
    have : l ^ 2 * cα * σ2 ≤ l * x / 4 := by
      have h4 : l * (4 * cα * σ2) ≤ x := by
        rw [le_div_iff₀ (by positivity)] at hlx
        exact hlx
      nlinarith
    linarith
  have hmin : l * x / 4 = min (x ^ α / (8 * B ^ α)) (x ^ 2 / (16 * cα * σ2)) := by
    have e1 : l₀ * x / 4 = x ^ α / (8 * B ^ α) := by
      have hxa : x ^ α = x / x ^ (1 - α) := by
        rw [eq_div_iff hxα.ne', ← Real.rpow_add hx]
        simp
      rw [hxa, hl₀]
      field_simp
      norm_num
    have e2 : x / (4 * cα * σ2) * x / 4 = x ^ 2 / (16 * cα * σ2) := by
      field_simp
      ring
    rw [← e1, ← e2, hldef]
    rcases le_total l₀ (x / (4 * cα * σ2)) with h | h
    · rw [min_eq_left h, min_eq_left (by gcongr)]
    · rw [min_eq_right h, min_eq_right (by gcongr)]
  have hA : -(1 / (8 * B ^ α)) * x ^ α = -(x ^ α / (8 * B ^ α)) := by ring
  have hBq : -(1 / (16 * cα * σ2)) * x ^ (2 : ℝ) = -(x ^ 2 / (16 * cα * σ2)) := by
    rw [hx2]
    ring
  rw [hA, hBq]
  calc 2 * Real.exp (-l * (x / 2) + l ^ 2 * cα * σ2) ≤ 2 * Real.exp (-(l * x / 4)) := by
        gcongr
    _ = 2 * Real.exp (-min (x ^ α / (8 * B ^ α)) (x ^ 2 / (16 * cα * σ2))) := by rw [hmin]
    _ ≤ _ := by
        rcases min_choice (x ^ α / (8 * B ^ α)) (x ^ 2 / (16 * cα * σ2)) with h | h <;>
          rw [h] <;> linarith [Real.exp_pos (-(x ^ α / (8 * B ^ α))),
            Real.exp_pos (-(x ^ 2 / (16 * cα * σ2)))]

/-- **Tail bound for weighted sums of independent centered sub-Weibull variables**,
`0 < α ≤ 1`. Let `k i > ‖Xᵢ‖_{ψ_α}`, `B ≥ |aᵢ| kᵢ` for all `i` and `σ² ≥ ∑ aᵢ² kᵢ²`, with
`B, σ² > 0`, and write `c_α = (4 / (α e)) ^ (2 / α)`. Then for every `x > 0`,
`P(|∑ aᵢ Xᵢ| > x) ≤ ∑ᵢ P(|aᵢ Xᵢ| > x) + 2 exp (-x ^ α / (8 B ^ α)) +
2 exp (-x² / (16 c_α σ²))`.

The proof truncates each `aᵢ Xᵢ` at level `x`, bounds the exponential moments of the truncated
variables at `λ ≤ x ^ (α - 1) B ^ (-α) / 2` (where `λ |aᵢ Xᵢ| ≤ (|Xᵢ| / kᵢ) ^ α / 2`), applies
the Chernoff bound, and controls the event that some `|aᵢ Xᵢ|` exceeds `x` by the union
bound. -/
theorem meas_lt_abs_sum_le_of_truncation (hα : 0 < α) (hα1 : α ≤ 1)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i)) {B σ2 : ℝ} (hB : 0 < B)
    (hσ : 0 < σ2) (hBi : ∀ i, |a i| * k i ≤ B) (hσi : ∑ i, a i ^ 2 * k i ^ 2 ≤ σ2)
    {x : ℝ} (hx : 0 < x) :
    μ {ω | x < |∑ i, a i * X i ω|} ≤ ∑ i, μ {ω | x < |a i * X i ω|} +
      ENNReal.ofReal (2 * Real.exp (-(1 / (8 * B ^ α)) * x ^ α) +
        2 * Real.exp (-(1 / (16 * subWeibullSqConst α * σ2)) * x ^ (2 : ℝ))) := by
  set cα := subWeibullSqConst α with hcαdef
  have hcα : 0 < cα := subWeibullSqConst_pos hα
  set Z : Fin n → Ω → ℝ := fun i ω => truncMul (a i) x (X i ω) with hZdef
  have hZm : ∀ i, Measurable (Z i) := fun i => (measurable_truncMul _ _).comp (hXm i)
  have hZ1 : ∀ i, Integrable (Z i) μ := fun i =>
    Integrable.of_bound (hZm i).aestronglyMeasurable x
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncMul_le hx.le _)
  have hindZ : iIndepFun Z μ :=
    hind.comp (fun i (y : ℝ) => truncMul (a i) x y) (fun i => measurable_truncMul _ _)
  -- the union bound
  have hsub : {ω | x < |∑ i, a i * X i ω|} ⊆
      (⋃ i, {ω | x < |a i * X i ω|}) ∪ {ω | x ≤ |∑ i, Z i ω|} := by
    intro ω hω
    by_cases h : ∃ i, x < |a i * X i ω|
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h
      right
      have : ∑ i, Z i ω = ∑ i, a i * X i ω :=
        Finset.sum_congr rfl fun i _ => by
          show truncMul (a i) x (X i ω) = a i * X i ω
          unfold truncMul
          rw [ite_eq_left_iff.2 fun h' => absurd (h i) h']
      simp only [mem_ofPred_eq] at hω ⊢
      rw [this]
      exact hω.le
  -- the truncated sum
  set G : ℝ := 2 * Real.exp (-(1 / (8 * B ^ α)) * x ^ α) +
    2 * Real.exp (-(1 / (16 * cα * σ2)) * x ^ (2 : ℝ)) with hGdef
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  have hT : μ {ω | x ≤ |∑ i, Z i ω|} ≤ ENNReal.ofReal G := by
    by_cases hsmall : x ^ 2 < 4 * cα * σ2
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have h1 : -(1 / 4 : ℝ) ≤ -(1 / (16 * cα * σ2)) * x ^ (2 : ℝ) := by
        rw [hx2, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity)]
        linarith
      have h2 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / (16 * cα * σ2)) * x ^ (2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ))
        have := Real.exp_le_exp.2 h1
        linarith
      have h3 : 0 ≤ 2 * Real.exp (-(1 / (8 * B ^ α)) * x ^ α) := by positivity
      rw [hGdef]
      linarith
    rw [not_lt] at hsmall
    -- the mean of the truncated sum is at most `x / 2`
    have hm : |∑ i, μ[Z i]| ≤ x / 2 := by
      calc |∑ i, μ[Z i]| ≤ ∑ i, |μ[Z i]| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, 2 * cα * a i ^ 2 * k i ^ 2 / x :=
            Finset.sum_le_sum fun i _ => abs_integral_truncMul_le hα (hXm i) (hk i) (hmean i) hx
        _ = 2 * cα / x * ∑ i, a i ^ 2 * k i ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * cα / x * σ2 := by gcongr
        _ ≤ x / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hx two_pos]
            nlinarith
    have hsub2 : {ω | x ≤ |∑ i, Z i ω|} ⊆ {ω | x / 2 ≤ |∑ i, (Z i ω - μ[Z i])|} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      rw [Finset.sum_sub_distrib]
      have := abs_sub_abs_le_abs_sub (∑ i, Z i ω) (∑ i, μ[Z i])
      linarith
    set l₀ : ℝ := 1 / (2 * x ^ (1 - α) * B ^ α) with hl₀
    have hxα : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx _
    have hBα : 0 < B ^ α := Real.rpow_pos_of_pos hB _
    set l : ℝ := min l₀ (x / (4 * cα * σ2)) with hldef
    have hl0 : 0 ≤ l := le_min (by positivity) (by positivity)
    have hlB : l * x ^ (1 - α) * B ^ α ≤ 1 / 2 := by
      calc l * x ^ (1 - α) * B ^ α ≤ l₀ * x ^ (1 - α) * B ^ α := by
            gcongr
            exact min_le_left _ _
        _ = 1 / 2 := by rw [hl₀]; field_simp
    have hV : ∑ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * |Z i ω|) - 1 - l * |Z i ω|) ∂μ ≤
        ENNReal.ofReal (l ^ 2 * cα * σ2) := by
      calc _ ≤ ∑ i, ENNReal.ofReal (l ^ 2 * a i ^ 2 * k i ^ 2 * cα) :=
            Finset.sum_le_sum fun i _ =>
              lintegral_exp_truncMul_sub_le hα hα1 (hk i) hl0 (hBi i) hlB
        _ = ENNReal.ofReal (∑ i, l ^ 2 * a i ^ 2 * k i ^ 2 * cα) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∑ i, l ^ 2 * a i ^ 2 * k i ^ 2 * cα = l ^ 2 * cα * ∑ i, a i ^ 2 * k i ^ 2 := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ l ^ 2 * cα * σ2 := by gcongr
    have hch := measure_le_abs_sum_sub_integral_le_exp hindZ (fun i => (hZm i).aemeasurable)
      hZ1 hl0 (by positivity) hV (x / 2)
    refine (measure_mono hsub2).trans (hch.trans (ENNReal.ofReal_le_ofReal ?_))
    exact truncation_exp_bound (α := α) hx hB hcα hσ
  calc μ {ω | x < |∑ i, a i * X i ω|}
      ≤ μ (⋃ i, {ω | x < |a i * X i ω|}) + μ {ω | x ≤ |∑ i, Z i ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ i, μ {ω | x < |a i * X i ω|} + ENNReal.ofReal G := by
        gcongr
        exact measure_iUnion_fintype_le μ _

end Tail

section Moments

/-- `lintegral_exp_neg_mul_rpow_le` with a constant factor `c ≥ 0`. -/
theorem lintegral_const_mul_exp_neg_mul_rpow_le {c b β p : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hβ : 0 < β) (hβp : β ≤ p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi 0,
        ENNReal.ofReal (c * Real.exp (-b * t ^ β)) * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (c * (Real.exp 1 * (2 * (p / β) / (Real.exp 1 * b)) ^ (p / β))) := by
  have h := lintegral_exp_neg_mul_rpow_le hb hβ hβp
  simp_rw [ENNReal.ofReal_mul hc, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α : ℝ} {a k : Fin n → ℝ}

/-- The layer-cake integration of `meas_lt_abs_sum_le_of_truncation`: for `p ≥ 2`,
`E|∑ aᵢ Xᵢ| ^ p ≤ ∑ᵢ E|aᵢ Xᵢ| ^ p + 2 e (16 p B ^ α / (α e)) ^ (p / α) +
2 e (16 c_α σ² p / e) ^ (p / 2)`. -/
theorem lintegral_abs_sum_rpow_le_of_truncation (hα : 0 < α) (hα1 : α ≤ 1)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i)) {B σ2 : ℝ} (hB : 0 < B)
    (hσ : 0 < σ2) (hBi : ∀ i, |a i| * k i ≤ B) (hσi : ∑ i, a i ^ 2 * k i ^ 2 ≤ σ2)
    {p : ℝ} (hp : 2 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ ≤
      ∑ i, ∫⁻ ω, ENNReal.ofReal (|a i * X i ω| ^ p) ∂μ +
        ENNReal.ofReal (2 * (Real.exp 1 *
          (2 * (p / α) / (Real.exp 1 * (1 / (8 * B ^ α)))) ^ (p / α))) +
        ENNReal.ofReal (2 * (Real.exp 1 *
          (2 * (p / 2) / (Real.exp 1 * (1 / (16 * subWeibullSqConst α * σ2)))) ^ (p / 2))) := by
  have hp0 : 0 < p := by linarith
  have hcα := subWeibullSqConst_pos hα
  set bα : ℝ := 1 / (8 * B ^ α) with hbα
  set b2 : ℝ := 1 / (16 * subWeibullSqConst α * σ2) with hb2
  have hbα0 : 0 < bα := by positivity
  have hb20 : 0 < b2 := by positivity
  have hSm : Measurable fun ω => |∑ i, a i * X i ω| := by
    have : ∀ i, Measurable fun ω => a i * X i ω := fun i => (hXm i).const_mul (a i)
    exact continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => this i)
  have hYm : ∀ i, Measurable fun ω => |a i * X i ω| := fun i =>
    continuous_abs.measurable.comp ((hXm i).const_mul (a i))
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) with hw
  have hwm : Measurable w := by
    rw [hw]
    exact (measurable_id.pow_const _).ennreal_ofReal
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t +
    ENNReal.ofReal (2 * Real.exp (-b2 * t ^ (2 : ℝ))) * w t with hg
  have hgm : Measurable g := by
    rw [hg]
    refine Measurable.add (Measurable.mul ?_ hwm) (Measurable.mul ?_ hwm) <;>
      exact Measurable.ennreal_ofReal (by fun_prop)
  have hanti : ∀ i, Antitone fun t : ℝ => μ {ω | t < |a i * X i ω|} :=
    fun i s t hst => measure_mono fun ω hω => lt_of_le_of_lt hst hω
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun ω => abs_nonneg _)
    hSm.aemeasurable hp0]
  have hstep : ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, a i * X i ω|} * w t ≤
      ∫⁻ t in Ioi 0, ((∑ i, μ {ω | t < |a i * X i ω|} * w t) + g t) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have h := meas_lt_abs_sum_le_of_truncation hα hα1 hXm hind hmean hk hB hσ hBi hσi
      (mem_Ioi.1 ht)
    calc μ {ω | t < |∑ i, a i * X i ω|} * w t
        ≤ (∑ i, μ {ω | t < |a i * X i ω|} +
            ENNReal.ofReal (2 * Real.exp (-bα * t ^ α) +
              2 * Real.exp (-b2 * t ^ (2 : ℝ)))) * w t := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          simp only [hg, add_mul, Finset.sum_mul]
  have hsum : ∫⁻ t in Ioi 0, ((∑ i, μ {ω | t < |a i * X i ω|} * w t) + g t) =
      ∑ i, (∫⁻ t in Ioi 0, μ {ω | t < |a i * X i ω|} * w t) +
        ((∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t) +
          ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-b2 * t ^ (2 : ℝ))) * w t) := by
    rw [lintegral_add_right _ hgm,
      lintegral_finsetSum' (f := fun i t => μ {ω | t < |a i * X i ω|} * w t) _
        fun i _ => ((hanti i).measurable.mul hwm).aemeasurable, hg]
    have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t :=
      (Measurable.ennreal_ofReal (by fun_prop)).mul hwm
    exact congrArg _ (lintegral_add_left hm1 _)
  have hlay : ∀ i, ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < |a i * X i ω|} * w t =
      ∫⁻ ω, ENNReal.ofReal (|a i * X i ω| ^ p) ∂μ := fun i =>
    (lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun ω => abs_nonneg _)
      (hYm i).aemeasurable hp0).symm
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < |∑ i, a i * X i ω|} * w t
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, ((∑ i, μ {ω | t < |a i * X i ω|} * w t) + g t) :=
        by gcongr
    _ = ∑ i, (ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < |a i * X i ω|} * w t) +
          (ENNReal.ofReal p *
            ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-bα * t ^ α)) * w t) +
          (ENNReal.ofReal p *
            ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-b2 * t ^ (2 : ℝ))) * w t) := by
        rw [hsum, mul_add, mul_add, Finset.mul_sum, add_assoc]
    _ ≤ _ := by
        simp_rw [hlay]
        gcongr
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hbα0 hα (by linarith)
        · exact lintegral_const_mul_exp_neg_mul_rpow_le zero_le_two hb20 two_pos hp

end Moments

section Constants

/-- `e (2 q / e) ^ q` with `q = 1 / α - 1 / 2`. -/
noncomputable def subWeibullKeyConst (α : ℝ) : ℝ :=
  Real.exp 1 * (2 * (1 / α - 1 / 2) / Real.exp 1) ^ (1 / α - 1 / 2)

/-- The coefficient of `p ^ (1 / α) B` in `lpNorm_sum_le_of_truncation`. -/
noncomputable def subWeibullMomentConstB (α : ℝ) : ℝ :=
  2 * (1 / α / Real.exp 1) ^ (1 / α) * Real.exp 1 +
    2 * Real.exp 1 * (16 / α / Real.exp 1) ^ (1 / α)

/-- The coefficient of `√p σ` in `lpNorm_sum_le_of_truncation`. -/
noncomputable def subWeibullMomentConstS (α : ℝ) : ℝ :=
  2 * (1 / α / Real.exp 1) ^ (1 / α) * subWeibullKeyConst α +
    2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1)

/-- The constant `C(α) = 2 ^ (1 / α) (C_B(α) + C_σ(α))` of the moment inequality
`subWeibullSumMomentBound_const` (this library's; the paper's value is not used). -/
noncomputable def subWeibullMomentConst (α : ℝ) : ℝ :=
  2 ^ (1 / α) * (subWeibullMomentConstB α + subWeibullMomentConstS α)

theorem subWeibullKeyConst_nonneg {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    0 ≤ subWeibullKeyConst α := by
  have hq : 0 ≤ 1 / α - 1 / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ two_pos hα]
    linarith
  unfold subWeibullKeyConst
  positivity

theorem subWeibullMomentConstB_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullMomentConstB α := by
  unfold subWeibullMomentConstB
  positivity

theorem subWeibullMomentConstS_nonneg {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    0 ≤ subWeibullMomentConstS α := by
  have := subWeibullKeyConst_nonneg hα hα2
  unfold subWeibullMomentConstS
  positivity

theorem subWeibullMomentConst_pos {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    0 < subWeibullMomentConst α := by
  have := subWeibullMomentConstB_pos hα
  have := subWeibullMomentConstS_nonneg hα hα2
  unfold subWeibullMomentConst
  positivity

/-- The interpolation step: for `p ≥ 2`, `B, s > 0` and `0 < α ≤ 2`,
`p ^ (1 / α) (B ^ (p - 2) s²) ^ (1 / p) ≤ e p ^ (1 / α) B + e (2 q / e) ^ q √p s`,
`q = 1 / α - 1 / 2`. -/
theorem rpow_mul_rpow_inv_le {α p B s : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (hp : 2 ≤ p)
    (hB : 0 < B) (hs : 0 < s) :
    p ^ (1 / α) * (B ^ (p - 2) * s ^ 2) ^ (1 / p) ≤
      Real.exp 1 * p ^ (1 / α) * B + subWeibullKeyConst α * √p * s := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / α - 1 / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ two_pos hα]
    linarith
  have hK := subWeibullKeyConst_nonneg hα hα2
  set r := s / B with hr
  have hr0 : 0 < r := div_pos hs hB
  have e1 : B ^ (p - 2) * s ^ 2 = B ^ p * r ^ 2 := by
    have : s = B * r := by rw [hr]; field_simp
    rw [this, mul_pow, ← mul_assoc, show B ^ 2 = B ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hB]
    ring_nf
  have e2 : (B ^ p * r ^ 2) ^ (1 / p) = B * r ^ (2 / p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one, show r ^ 2 = r ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hr0.le]
    ring_nf
  rw [e1, e2]
  have hpα : 0 < p ^ (1 / α) := by positivity
  by_cases hcase : r ≤ Real.exp (p / 2)
  · have h1 : r ^ (2 / p) ≤ Real.exp 1 := by
      calc r ^ (2 / p) ≤ Real.exp (p / 2) ^ (2 / p) :=
            Real.rpow_le_rpow hr0.le hcase (by positivity)
        _ = Real.exp 1 := by
            rw [← Real.exp_mul]
            congr 1
            field_simp
    have h2 : 0 ≤ subWeibullKeyConst α * √p * s := by positivity
    calc p ^ (1 / α) * (B * r ^ (2 / p)) ≤ p ^ (1 / α) * (B * Real.exp 1) := by gcongr
      _ ≤ _ := by nlinarith
  · rw [not_le] at hcase
    have h1 : r ^ (2 / p) ≤ r * Real.exp (1 - p / 2) := by
      have hsplit : r ^ (2 / p) = r * r ^ (2 / p - 1) := by
        rw [← Real.rpow_one_add' hr0.le (by ring_nf; positivity)]
        ring_nf
      have hneg : 2 / p - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hp0]
        exact hp
      have h3 : r ^ (2 / p - 1) ≤ Real.exp (p / 2) ^ (2 / p - 1) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hcase.le hneg
      rw [← Real.exp_mul] at h3
      rw [hsplit]
      calc r * r ^ (2 / p - 1) ≤ r * Real.exp (p / 2 * (2 / p - 1)) := by gcongr
        _ = r * Real.exp (1 - p / 2) := by
            congr 2
            field_simp
    have hpq : p ^ (1 / α) = √p * p ^ (1 / α - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
      ring_nf
    have hpow := rpow_le_two_mul_exp_half hq hp0.le
    have hBr : B * r = s := by rw [hr]; field_simp
    calc p ^ (1 / α) * (B * r ^ (2 / p)) ≤ p ^ (1 / α) * (B * (r * Real.exp (1 - p / 2))) := by
          gcongr
      _ = √p * s * (p ^ (1 / α - 1 / 2) * Real.exp (1 - p / 2)) := by
          rw [hpq, ← hBr]
          ring
      _ ≤ √p * s * ((2 * (1 / α - 1 / 2) / Real.exp 1) ^ (1 / α - 1 / 2) *
            Real.exp (p / 2) * Real.exp (1 - p / 2)) := by gcongr
      _ = subWeibullKeyConst α * √p * s := by
          rw [mul_assoc _ (Real.exp (p / 2)), ← Real.exp_add, subWeibullKeyConst]
          ring_nf
      _ ≤ _ := by
          have : 0 ≤ Real.exp 1 * p ^ (1 / α) * B := by positivity
          linarith

/-- `(c z ^ (p / β)) ^ (1 / p) ≤ c z ^ (1 / β)` for `c ≥ 1`, `z ≥ 0`, `p ≥ 1`. -/
theorem const_mul_rpow_rpow_inv_le {c z β p : ℝ} (hc : 1 ≤ c) (hz : 0 ≤ z) (hp : 1 ≤ p) :
    (c * z ^ (p / β)) ^ (1 / p) ≤ c * z ^ (1 / β) := by
  have hp0 : 0 < p := by linarith
  rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hz]
  have : p / β * (1 / p) = 1 / β := by field_simp
  rw [this]
  gcongr
  exact Real.rpow_le_self_of_one_le hc ((div_le_one hp0).2 hp)

end Constants

section MomentBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {X : Fin n → Ω → ℝ} {α : ℝ} {a k : Fin n → ℝ}

/-- `∑ᵢ E|aᵢ Xᵢ| ^ p ≤ 2 (p / (α e)) ^ (p / α) B ^ (p - 2) σ²` for `p ≥ 2`, when
`k i > ‖Xᵢ‖_{ψ_α}`, `|aᵢ| kᵢ ≤ B` and `∑ aᵢ² kᵢ² ≤ σ²`. -/
theorem sum_lintegral_abs_mul_rpow_le (hα : 0 < α)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i)) {B σ2 : ℝ} (hB : 0 < B)
    (hBi : ∀ i, |a i| * k i ≤ B) (hσi : ∑ i, a i ^ 2 * k i ^ 2 ≤ σ2) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (|a i * X i ω| ^ p) ∂μ ≤
      ENNReal.ofReal (2 * (p / α / Real.exp 1) ^ (p / α) * (B ^ (p - 2) * σ2)) := by
  have hp0 : 0 < p := by linarith
  have hk0 : ∀ i, 0 < k i := fun i => ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hk i))
  set M := 2 * (p / α / Real.exp 1) ^ (p / α) with hM
  have hM0 : 0 ≤ M := by positivity
  have hi : ∀ i, ∫⁻ ω, ENNReal.ofReal (|a i * X i ω| ^ p) ∂μ ≤
      ENNReal.ofReal (M * (B ^ (p - 2) * (a i ^ 2 * k i ^ 2))) := by
    intro i
    have hpt : ∀ ω, ENNReal.ofReal (|a i * X i ω| ^ p) =
        ENNReal.ofReal (|a i| ^ p) * ENNReal.ofReal (|X i ω| ^ p) := by
      intro ω
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_mul (by positivity)]
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (|a i| ^ p) * ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ p) ∂μ
        ≤ ENNReal.ofReal (|a i| ^ p) * ENNReal.ofReal (M * k i ^ p) := by
          gcongr
          exact lintegral_rpow_le hα (hk i) hp0
      _ = ENNReal.ofReal (M * (|a i| * k i) ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (abs_nonneg _) (hk0 i).le]
          ring_nf
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM0)
          set y := |a i| * k i with hy
          have hy0 : 0 ≤ y := mul_nonneg (abs_nonneg _) (hk0 i).le
          have hsplit : y ^ p = y ^ (p - 2) * y ^ (2 : ℝ) := by
            rw [← Real.rpow_add' hy0 (by linarith)]
            ring_nf
          have hy2 : y ^ (2 : ℝ) = a i ^ 2 * k i ^ 2 := by
            rw [hy]
            norm_cast
            rw [mul_pow, sq_abs]
          rw [hsplit, hy2]
          gcongr
          · exact hBi i
  calc ∑ i, ∫⁻ ω, ENNReal.ofReal (|a i * X i ω| ^ p) ∂μ
      ≤ ∑ i, ENNReal.ofReal (M * (B ^ (p - 2) * (a i ^ 2 * k i ^ 2))) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = ENNReal.ofReal (∑ i, M * (B ^ (p - 2) * (a i ^ 2 * k i ^ 2))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        gcongr

/-- **Moment bound for weighted sums**, `p ≥ 2`, `0 < α ≤ 1`: with `k i > ‖Xᵢ‖_{ψ_α}`,
`|aᵢ| kᵢ ≤ B` and `∑ aᵢ² kᵢ² ≤ σ²` (`B, σ² > 0`),
`‖∑ aᵢ Xᵢ‖_p ≤ C_B(α) p ^ (1 / α) B + C_σ(α) √p σ`. -/
theorem lpNorm_sum_le_of_truncation (hα : 0 < α) (hα1 : α ≤ 1)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i)) {B σ2 : ℝ} (hB : 0 < B)
    (hσ : 0 < σ2) (hBi : ∀ i, |a i| * k i ≤ B) (hσi : ∑ i, a i ^ 2 * k i ^ 2 ≤ σ2)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (subWeibullMomentConstB α * p ^ (1 / α) * B +
        subWeibullMomentConstS α * √p * √σ2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hcα := subWeibullSqConst_pos hα
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2e : 1 ≤ 2 * Real.exp 1 := by linarith
  set A₁ := 2 * (p / α / Real.exp 1) ^ (p / α) * (B ^ (p - 2) * σ2) with hA₁
  set A₂ := 2 * (Real.exp 1 * (2 * (p / α) / (Real.exp 1 * (1 / (8 * B ^ α)))) ^ (p / α))
    with hA₂
  set A₃ := 2 * (Real.exp 1 *
    (2 * (p / 2) / (Real.exp 1 * (1 / (16 * subWeibullSqConst α * σ2)))) ^ (p / 2)) with hA₃
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hmom : ∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ ≤
      ENNReal.ofReal A₁ + ENNReal.ofReal A₂ + ENNReal.ofReal A₃ := by
    refine (lintegral_abs_sum_rpow_le_of_truncation hα hα1 hXm hind hmean hk hB hσ hBi hσi
      hp).trans ?_
    gcongr
    exact sum_lintegral_abs_mul_rpow_le hα hk hB hBi hσi hp
  have hroot : (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (A₁ ^ (1 / p) + A₂ ^ (1 / p) + A₃ ^ (1 / p)) := by
    calc _ ≤ (ENNReal.ofReal A₁ + ENNReal.ofReal A₂ + ENNReal.ofReal A₃) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmom (by positivity)
      _ ≤ (ENNReal.ofReal A₁ + ENNReal.ofReal A₂) ^ (1 / p) + ENNReal.ofReal A₃ ^ (1 / p) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp0).2 hp1)
      _ ≤ ENNReal.ofReal A₁ ^ (1 / p) + ENNReal.ofReal A₂ ^ (1 / p) +
            ENNReal.ofReal A₃ ^ (1 / p) := by
          gcongr
          exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp0).2 hp1)
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA₁0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₂0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA₃0 (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine hroot.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the three roots
  have hσs : σ2 = √σ2 ^ 2 := (Real.sq_sqrt hσ.le).symm
  have hsq : 0 < √σ2 := Real.sqrt_pos.2 hσ
  have hpα : p ^ (1 / α) = p ^ (1 / α) := rfl
  have r1 : A₁ ^ (1 / p) ≤ 2 * (1 / α / Real.exp 1) ^ (1 / α) *
      (Real.exp 1 * p ^ (1 / α) * B + subWeibullKeyConst α * √p * √σ2) := by
    have hkey := rpow_mul_rpow_inv_le hα (by linarith) hp hB hsq
    rw [← hσs] at hkey
    have e1 : (p / α / Real.exp 1) ^ (p / α) = ((1 / α / Real.exp 1) ^ (1 / α) *
        p ^ (1 / α)) ^ p := by
      rw [show p / α / Real.exp 1 = (1 / α / Real.exp 1) * p by ring,
        Real.mul_rpow (by positivity) hp0.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [hA₁, e1, mul_assoc, Real.mul_rpow zero_le_two (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 :=
      Real.rpow_le_self_of_one_le one_le_two ((div_le_one hp0).2 hp1)
    have hc0 : 0 ≤ (1 / α / Real.exp 1) ^ (1 / α) := by positivity
    calc 2 ^ (1 / p) * ((1 / α / Real.exp 1) ^ (1 / α) * p ^ (1 / α) *
          (B ^ (p - 2) * σ2) ^ (1 / p))
        ≤ 2 * ((1 / α / Real.exp 1) ^ (1 / α) * p ^ (1 / α) *
          (B ^ (p - 2) * σ2) ^ (1 / p)) := by gcongr
      _ = 2 * (1 / α / Real.exp 1) ^ (1 / α) *
          (p ^ (1 / α) * (B ^ (p - 2) * σ2) ^ (1 / p)) := by ring
      _ ≤ _ := by gcongr
  have r2 : A₂ ^ (1 / p) ≤ 2 * Real.exp 1 * (16 / α / Real.exp 1) ^ (1 / α) *
      p ^ (1 / α) * B := by
    have ez : 2 * (p / α) / (Real.exp 1 * (1 / (8 * B ^ α))) =
        16 / α / Real.exp 1 * p * B ^ α := by
      field_simp
      ring
    rw [hA₂, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le h2e (by positivity) hp1).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hp0.le, ← Real.rpow_mul hB.le,
      mul_one_div_cancel hα.ne', Real.rpow_one]
    ring
  have r3 : A₃ ^ (1 / p) ≤ 2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) *
      √p * √σ2 := by
    have ez : 2 * (p / 2) / (Real.exp 1 * (1 / (16 * subWeibullSqConst α * σ2))) =
        16 * subWeibullSqConst α / Real.exp 1 * p * σ2 := by
      field_simp
    rw [hA₃, ez, ← mul_assoc]
    refine (const_mul_rpow_rpow_inv_le h2e (by positivity) hp1).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have hB' := subWeibullMomentConstB_pos hα
  calc A₁ ^ (1 / p) + A₂ ^ (1 / p) + A₃ ^ (1 / p)
      ≤ 2 * (1 / α / Real.exp 1) ^ (1 / α) *
          (Real.exp 1 * p ^ (1 / α) * B + subWeibullKeyConst α * √p * √σ2) +
        2 * Real.exp 1 * (16 / α / Real.exp 1) ^ (1 / α) * p ^ (1 / α) * B +
        2 * Real.exp 1 * √(16 * subWeibullSqConst α / Real.exp 1) * √p * √σ2 := by
        gcongr
    _ = _ := by
        unfold subWeibullMomentConstB subWeibullMomentConstS
        ring

end MomentBound

section Main

/-- Monotonicity of `p ↦ (E|f| ^ p) ^ (1 / p)` on a probability space. -/
theorem lintegral_rpow_rpow_inv_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, ENNReal.ofReal (|f ω| ^ q) ∂μ) ^ (1 / q) := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq μ hf.aestronglyMeasurable
  have e : ∀ r : ℝ, 0 < r → eLpNorm' f r μ = (∫⁻ ω, ENNReal.ofReal (|f ω| ^ r) ∂μ) ^ (1 / r) := by
    intro r hr
    rw [eLpNorm']
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rwa [e p hp, e q (hp.trans_le hpq)] at h

/-- **The moment inequality for weighted sums of independent centered sub-Weibull variables**,
`0 < α ≤ 1`, used in the proof of Theorem 3.1 of Kuchibhotla and Chakrabortty (2022, Appendix D,
pp. 1437–1438): `SubWeibullSumMomentBound α C(α)` holds with the explicit constant
`C(α) = subWeibullMomentConst α`, i.e. for independent mean-zero `X₁, …, Xₙ` with
`‖Xᵢ‖_{ψ_α} < ∞`, every `a ∈ ℝⁿ` and every `p ≥ 1`,
`‖∑ aᵢ Xᵢ‖_p ≤ C(α) (√p ‖b‖₂ + p ^ (1 / α) ‖b‖_∞)`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ`.

The paper derives this from symmetrization, a contraction principle and the moment bounds of
Latała (1997) and Hitczenko, Montgomery-Smith and Oleszkiewicz (1997) for symmetric Weibull
variables, through its display (D.1), which is false for `α < 1`. The proof here is different and
self-contained: truncation of each `aᵢ Xᵢ` at the tail level, a Chernoff bound for the truncated
sum with `λ = min (x ^ (α - 1) / (2 B ^ α), x / (4 c_α σ²))` (`meas_lt_abs_sum_le_of_truncation`),
the union bound for the untruncated parts, and integration of the tail
(`lpNorm_sum_le_of_truncation`); the `ℓ_p` norm of `b` produced by the union bound is
interpolated between `‖b‖_∞` and `‖b‖₂` (`rpow_mul_rpow_inv_le`). For `1 ≤ p < 2` the bound
at `p = 2` is used. The constant is this library's and is not optimized; the paper's value of
`C(α)` is not established. The statement is vacuous unless `0 < α ≤ 1` (see
`SubWeibullSumMomentBound`). -/
theorem subWeibullSumMomentBound_const (α : ℝ) :
    SubWeibullSumMomentBound α (subWeibullMomentConst α) := by
  intro hα hα1 Ω _ μ _ n X hXm hind hmean hfin a p hp
  have hp0 : 0 < p := by linarith
  set C := subWeibullMomentConst α with hCdef
  have hC := subWeibullMomentConst_pos hα (by linarith)
  have hCB := subWeibullMomentConstB_pos hα
  have hCS := subWeibullMomentConstS_nonneg hα (by linarith)
  set K : Fin n → ℝ := fun i => (orliczNorm (psiExp α) (X i) μ).toReal with hK
  have hK0 : ∀ i, 0 ≤ K i := fun i => ENNReal.toReal_nonneg
  have hS : AEMeasurable (fun ω => ∑ i, a i * X i ω) μ :=
    (Finset.measurable_sum _ fun i _ => (hXm i).const_mul (a i)).aemeasurable
  by_cases ha : ∀ i, a i = 0
  · have h0 : ∀ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) = 0 := by
      intro ω
      simp [ha, Real.zero_rpow hp0.ne']
    rw [lintegral_congr h0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  set A := ⨆ i, |a i| with hAdef
  set B₀ := ⨆ i, |a i * K i| with hB₀def
  have hA : |a j| ≤ A := le_ciSup (f := fun i => |a i|) (Finite.bddAbove_range _) j
  have hB₀ : 0 ≤ B₀ := Real.iSup_nonneg fun _ => abs_nonneg _
  have hT : 1 ≤ (2 : ℝ) ^ (1 / α) := Real.one_le_rpow one_le_two (by positivity)
  set g : ℝ → ℝ := fun ε => C * (√p * √(∑ i, (a i * (K i + ε)) ^ 2) + p ^ (1 / α) * (B₀ + ε * A))
    with hg
  have hgc : ContinuousAt g 0 := by
    rw [hg]
    fun_prop
  have hε : ∀ ε : ℝ, 0 < ε → (∫⁻ ω, ENNReal.ofReal (|∑ i, a i * X i ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (g ε) := by
    intro ε hε
    set k : Fin n → ℝ := fun i => K i + ε with hkdef
    have hk : ∀ i, orliczNorm (psiExp α) (X i) μ < ENNReal.ofReal (k i) := fun i =>
      lt_ofReal_toReal_add (hfin i) hε
    set B := B₀ + ε * A with hBdef
    have hB : 0 < B := by
      have : 0 < ε * A := mul_pos hε ((abs_pos.2 hj).trans_le hA)
      linarith
    have hBi : ∀ i, |a i| * k i ≤ B := by
      intro i
      have e : |a i| * k i = |a i * K i| + ε * |a i| := by
        rw [hkdef, abs_mul, abs_of_nonneg (hK0 i)]
        ring
      rw [e]
      have h1 : |a i * K i| ≤ B₀ :=
        le_ciSup (f := fun i => |a i * K i|) (Finite.bddAbove_range _) i
      have h2 : |a i| ≤ A := le_ciSup (f := fun i => |a i|) (Finite.bddAbove_range _) i
      nlinarith
    set σ2 := ∑ i, (a i * k i) ^ 2 with hσdef
    have hσi : ∑ i, a i ^ 2 * k i ^ 2 ≤ σ2 := le_of_eq (by simp only [hσdef, mul_pow])
    have hσ : 0 < σ2 := by
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
      have : 0 < k j := by positivity
      positivity
    have hs : 0 ≤ √σ2 := Real.sqrt_nonneg _
    have hgε : g ε = C * (√p * √σ2 + p ^ (1 / α) * B) := rfl
    rw [hgε]
    by_cases hp2 : 2 ≤ p
    · refine (lpNorm_sum_le_of_truncation hα hα1 hXm hind hmean hk hB hσ hBi hσi
        hp2).trans (ENNReal.ofReal_le_ofReal ?_)
      set T := (2 : ℝ) ^ (1 / α)
      set P := p ^ (1 / α)
      have hP : 0 ≤ P := by positivity
      have e : C * (√p * √σ2 + P * B) = T * (subWeibullMomentConstB α * P * B) +
          T * (subWeibullMomentConstS α * √p * √σ2) +
          (T * subWeibullMomentConstB α * (√p * √σ2) + T * subWeibullMomentConstS α * (P * B)) := by
        rw [hCdef, subWeibullMomentConst]
        ring
      rw [e]
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
      · exact le_mul_of_one_le_left (by positivity) hT
      · exact le_mul_of_one_le_left (by positivity) hT
    · rw [not_le] at hp2
      refine (lintegral_rpow_rpow_inv_mono hS hp0 hp2.le).trans
        ((lpNorm_sum_le_of_truncation hα hα1 hXm hind hmean hk hB hσ hBi hσi le_rfl).trans
          (ENNReal.ofReal_le_ofReal ?_))
      set T := (2 : ℝ) ^ (1 / α)
      set P := p ^ (1 / α)
      have hP : 1 ≤ P := Real.one_le_rpow hp (by positivity)
      have hsqp : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have hsq2 : √2 ≤ T := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
          rw [div_le_div_iff₀ two_pos hα]
          linarith)
      have e : C * (√p * √σ2 + P * B) = T * subWeibullMomentConstB α * P * B +
          T * subWeibullMomentConstS α * √p * √σ2 +
          (T * subWeibullMomentConstB α * (√p * √σ2) + T * subWeibullMomentConstS α * (P * B)) := by
        rw [hCdef, subWeibullMomentConst]
        ring
      rw [e]
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
      · have : subWeibullMomentConstB α * T * B ≤ subWeibullMomentConstB α * T * (P * B) := by
          gcongr
          exact le_mul_of_one_le_left hB.le hP
        linarith
      · have h1 : √2 * √σ2 ≤ T * (√p * √σ2) := by
          calc √2 * √σ2 ≤ T * √σ2 := by gcongr
            _ ≤ T * (√p * √σ2) := by
                gcongr
                exact le_mul_of_one_le_left hs hsqp
        have := mul_le_mul_of_nonneg_left h1 hCS
        linarith
  refine (le_ofReal_of_forall_pos hgc hε).trans_eq ?_
  congr 1
  simp only [hg, add_zero, zero_mul]
  ring

end Main

section Theorem31

variable {α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}

/-- **Theorem 3.1** (p. 1397), norm bound, for `0 < α ≤ 1`, without hypotheses beyond the
paper's: for independent mean-zero `Xᵢ` with `‖Xᵢ‖_{ψ_α} < ∞`, `b = (aᵢ ‖Xᵢ‖_{ψ_α})ᵢ` and
`‖b‖₂ > 0`, `‖∑ aᵢ Xᵢ‖_{Ψ_{α, L_n(α)}} ≤ 2 e C(α) ‖b‖₂` with
`L_n(α) = 4 ^ (1 / α) ‖b‖_∞ / (√2 ‖b‖₂)` and `C(α) = subWeibullMomentConst α` (this library's
constant in place of the paper's). This is `orliczNorm_psiGBO_sum_le` with the moment
inequality discharged by `subWeibullSumMomentBound_const`. The parameter is the paper's `L_n(α)`
only for `α < 1`; at `α = 1` the paper's `L_n(1)` is its smaller `α ≥ 1` formula, which is not
covered. -/
theorem orliczNorm_psiGBO_sum_le_subWeibullMomentConst (hα : 0 < α) (hα1 : α ≤ 1)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) :
    orliczNorm (psiGBO α (4 ^ (1 / α) /
        (√2 * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) *
        ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|))
      (fun ω => ∑ i, a i * X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * subWeibullMomentConst α *
        √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) :=
  orliczNorm_psiGBO_sum_le hα hα1 (subWeibullMomentConst_pos hα (by linarith))
    (subWeibullSumMomentBound_const α) hXm hind hmean hfin a hb

/-- **Theorem 3.1** (p. 1397), the tail bound (3.1), for `0 < α ≤ 1`, without hypotheses
beyond the paper's: for all `t ≥ 0`,
`P(|∑ aᵢ Xᵢ| ≥ 2 e C ‖b‖₂ √t + 2 e L_n^*(α) t ^ (1 / α) ‖b‖_∞) ≤ 2 e^{-t}` with
`C = subWeibullMomentConst α` (this library's constant) and
`L_n^*(α) = L_n(α) C ‖b‖₂ / ‖b‖_∞`. As in the norm bound, `L_n(α)` is the paper's only for
`α < 1`; the paper's `α = 1` case (with its `α ≥ 1` formula) is not covered. -/
theorem meas_abs_sum_ge_le_subWeibullMomentConst (hα : 0 < α) (hα1 : α ≤ 1)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) (a : Fin n → ℝ)
    (hb : 0 < √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    μ {ω | 2 * Real.exp 1 * subWeibullMomentConst α *
        √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) * √t + 2 * Real.exp 1 *
        (4 ^ (1 / α) / (√2 * √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2)) *
          (⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|) * subWeibullMomentConst α *
          √(∑ i, (a i * (orliczNorm (psiExp α) (X i) μ).toReal) ^ 2) /
          ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal|) * t ^ (1 / α) *
        ⨆ i, |a i * (orliczNorm (psiExp α) (X i) μ).toReal| ≤ |∑ i, a i * X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) :=
  meas_abs_sum_ge_le_of_momentBound hα hα1 (subWeibullMomentConst_pos hα (by linarith))
    (subWeibullSumMomentBound_const α) hXm hind hmean hfin a hb ht

end Theorem31

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`. This and `signBool` duplicate private definitions in
`EmpiricalProcess.Literature.SubWeibullSums`, which are not accessible here. -/
private noncomputable abbrev coinHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`. -/
private noncomputable def signBool (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> simp [signBool]

private theorem orliczNorm_psiExp_signBool_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) signBool coinHalf < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  simp only [abs_signBool, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

private theorem orliczNorm_psiExp_signBool_pos {α : ℝ} (hα : 0 < α) :
    0 < (orliczNorm (psiExp α) signBool coinHalf).toReal := by
  have hf := orliczNorm_psiExp_signBool_lt_top hα
  have h := lpNorm_le (μ := coinHalf) hα hf le_rfl
  simp only [abs_signBool, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow] at h
  refine ENNReal.toReal_pos (fun h0 => ?_) hf.ne
  rw [h0, mul_zero] at h
  exact absurd h (by simp)

/-- Non-vacuity of `subWeibullSumMomentBound_const` and of Theorem 3.1: for one Rademacher
variable (`n = 1`, `a = 1`), every `0 < α ≤ 1`, the GBO norm bound holds with
`‖b‖₂ = ‖ε‖_{ψ_α} > 0`. -/
example {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    orliczNorm (psiGBO α (4 ^ (1 / α) /
        (√2 * √(∑ _i : Fin 1, (1 * (orliczNorm (psiExp α) signBool coinHalf).toReal) ^ 2)) *
        ⨆ _i : Fin 1, |1 * (orliczNorm (psiExp α) signBool coinHalf).toReal|))
      (fun ω => ∑ _i : Fin 1, 1 * signBool ω) coinHalf ≤
      ENNReal.ofReal (2 * Real.exp 1 * subWeibullMomentConst α *
        √(∑ _i : Fin 1, (1 * (orliczNorm (psiExp α) signBool coinHalf).toReal) ^ 2)) := by
  refine orliczNorm_psiGBO_sum_le_subWeibullMomentConst (X := fun _ => signBool) hα hα1
    (fun _ => measurable_of_finite _) iIndepFun.of_subsingleton ?_
    (fun _ => orliczNorm_psiExp_signBool_lt_top hα) (fun _ => 1) ?_
  · intro _
    rw [coinHalf, integral_bernoulliMeasure]
    norm_num [signBool]
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact Real.sqrt_pos.2 (pow_pos (orliczNorm_psiExp_signBool_pos hα) 2)

end Example

end EmpiricalProcess
