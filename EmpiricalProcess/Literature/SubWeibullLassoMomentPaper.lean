/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullRSCPaper
import EmpiricalProcess.Literature.SubWeibullLassoPolynomial

/-!
# Sub-Weibull Lasso with the paper's constants: joint RSC and polynomial-moment errors

Kuchibhotla and Chakrabortty (2022), *Moving beyond sub-Gaussianity in high-dimensional
statistics: applications in covariance estimation and linear regression*, Information and
Inference 11, 1389–1456, Section 4.

For independent `X₁, …, Xₙ ∈ ℝ^p` and errors `ε₁, …, εₙ`, this file proves the paper's
statements with its numerical constants (`14`, `14√2`, `27`, `54`, `7√2`, `84√2`) in the
following cases, with `C_α` an explicit function of `α`.

* `meas_exists_rip_gt_le_joint_fourteen`: **Theorem 4.3(b)** (p. 1408, display (4.8)) under the
  joint assumption `‖Xᵢᵀθ‖_{ψ_α} ≤ K` for `‖θ‖₂ ≤ 1`, with constant `14` and probability
  `1 - 3e^{-t}`.
* `meas_exists_sampleGram_lt_rsc_le_joint_paper`: **Theorem 4.4(b)** (p. 1413, display (4.18)):
  `θᵀ Σ̂ₙ θ ≥ (κ - 27 Ξ^{(J)}_{n,s}) ‖θ‖₂² - 54 Ξ^{(J)}_{n,s} ‖θ‖₁² / s` for all `θ`, with
  probability `1 - 3s(np)⁻¹`, where `Ξ^{(J)}_{n,s} = rscLevelJointPaper`.
* `meas_exists_abs_avg_mul_ge_le_of_moment_seven` and
  `meas_exists_abs_avg_mul_ge_le_of_moment_paper`: display (E.7) of the proof of
  **Theorem 4.6** (pp. 1448–1450) with constant `7` (resp. `7√2` at `t = log (np)`).
* `meas_exists_lasso_error_gt_le_of_moment_paper_rsc`: **Theorem 4.6** (p. 1420) with the
  constant `84√2`, under the marginal assumption and (4.30) with `Ξ^{(M)}`;
  `meas_exists_lasso_error_gt_le_of_moment_paper_rsc_joint`: the same under the joint
  assumption with `Ξ^{(J)}` in (4.30) (Remark 4.14, p. 1419).
* `meas_exists_lasso_error_gt_le_paper_rsc_joint`: **Theorem 4.5** under the joint assumption
  (Remark 4.14) with the paper's constants, for `γ ≤ 1`.
* `exists_lasso_error_rademacher_moment_paper`: a non-degenerate instance of Theorem 4.6 with
  Rademacher covariates and errors, every hypothesis discharged.

## Deviations from the paper

* Condition (4.30) and Theorem 4.4(b) are used at some `s ≥ 2`; the proof of Theorem 4.4
  as written needs `s ≥ 2`. Since `s ≤ p`, this forces `p ≥ 2`: no theorem here covers `p = 1`.
* In Theorem 4.6, `E (Xᵢ(j) εᵢ)² < ∞` is an explicit hypothesis (`r ≥ 2` as in the paper;
  (E.7) with constant `7` holds for every `r > 1`).
* For `1 < α ≤ 2`, the exponent of `log (np)` in the first part of the second term of the
  gradient level and of the error bound of Theorem 4.6 is `1 = 1 / min {α, 1}` rather than
  the printed `1 / α`: the printed form rests on display (E.5), which does not follow from its
  stated hypotheses in that range. For `α ≤ 1` the statements are the paper's
  (`lassoMomentGradientBoundPaper_of_le_one`).
* The variance proxies `Υ_{n,s}`, `σ²` and the eigenvalue `λ_min(Σₙ)` enter through upper
  (resp. lower) bounds `Υ`, `σ²`, `κ`.
* The truncation in the proof of Theorem 4.6 is the one of `meas_exists_abs_avg_mul_ge_le_of_moment`
  with its stated deviations; the constants `C_α` are explicit (`ripJointConst`,
  `lassoMomentConstPaper`) rather than unspecified.

## Not formalized here

* Theorems 4.5 and 4.6 when (4.30) holds only at `s = 1` (in particular for `p = 1`).
* The final display of Theorem 4.6 for `1 < α ≤ 2` as printed (with exponent `1 / α`) is
  refuted, with moment order `r` growing with `n`, in
  `EmpiricalProcess.Literature.SubWeibullLassoMomentFinalDisplay` (`not_lassoMomentFinalDisplay`);
  for a fixed `r` it is neither proved nor refuted.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section JointBounds

/-- The constant `2 e C(α/2) c_{α/2}` of Theorem 4.3(b) in the form proved here
(`C = subWeibullVarSqrtSixConst`, `c_β = psiExpCenterConst β`). -/
noncomputable def ripJointConst (α : ℝ) : ℝ :=
  2 * Real.exp 1 * subWeibullVarSqrtSixConst (α / 2) * psiExpCenterConst (α / 2)

theorem ripJointConst_pos {α : ℝ} (hα : 0 < α) : 0 < ripJointConst α := by
  have h2 := subWeibullVarSqrtSixConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  unfold ripJointConst
  positivity

/-- The level `Ξ^{(J)}_{n,s}` of Theorem 4.4(b) (p. 1413), with a variance proxy `Υ` in place of
`Υ_{n,s}` and an arbitrary constant `C` in place of the paper's `C_α`:
`14 √2 √(Υ s log (36np/s) / n) + C K² (log (2n)) ^ (2/α) (s log (36np/s)) ^ (2/α) / n`. -/
noncomputable def rscLevelJointPaper (α C : ℝ) (n p : ℕ) (Υ K : ℝ) (s : ℕ) : ℝ :=
  14 * √2 * √(Υ * s * Real.log (36 * n * p / s) / n) +
    C * K ^ 2 * Real.log (2 * n) ^ (2 / α) * (s * Real.log (36 * n * p / s)) ^ (2 / α) / n

theorem rscLevelJointPaper_nonneg {α C : ℝ} (hC : 0 ≤ C) {n p s : ℕ} (hn : 0 < n)
    (hs : 0 < s) (hsp : s ≤ p) (Υ K : ℝ) :
    0 ≤ rscLevelJointPaper α C n p Υ K s := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have h1 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
    rw [le_div_iff₀ hsr]; nlinarith)
  have h2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  unfold rscLevelJointPaper
  positivity

theorem rscLevelMarginalPaper_nonneg {α C : ℝ} (hC : 0 ≤ C) {n p s : ℕ} (hn : 0 < n)
    (hs : 0 < s) (hsp : s ≤ p) (Υ K : ℝ) :
    0 ≤ rscLevelMarginalPaper α C n p Υ K s := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have h1 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
    rw [le_div_iff₀ hsr]; nlinarith)
  have h2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  unfold rscLevelMarginalPaper
  positivity

end JointBounds

section Theorem43JointPaper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.3(b)** (p. 1408, display (4.8)) with the paper's constants: for independent
`X₁, …, Xₙ ∈ ℝ^p` with `‖Xᵢᵀθ‖_{ψ_α} ≤ K` for every `‖θ‖₂ ≤ 1` (the joint assumption,
`0 < α ≤ 2`, `K > 0`, `n ≥ 1`, `1 ≤ k ≤ p`) and `Υ ≥ Υ_{n,k}`, for every `t ≥ 0`, with
probability at least `1 - 3e^{-t}`, for every `θ` with `‖θ‖₀ ≤ k`,
`|θᵀ (Σ̂ₙ - Σₙ) θ| ≤ (14 √(Υ (t + k log (36p/k)) / n) +
C_α K² (log (2n)) ^ (2/α) (t + k log (36p/k)) ^ (2/α) / n) ‖θ‖₂²` with
`C_α = ripJointConst α` explicit; in particular `RIPₙ(k)` is at most the bound in brackets.
The proof is that of `meas_exists_rip_gt_le_marginal_fourteen` with `L = K`. -/
theorem meas_exists_rip_gt_le_joint_fourteen {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧
        (14 * √(Υ * (t + k * Real.log (36 * p / k)) / n) +
          ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) *
            (t + k * Real.log (36 * p / k)) ^ (2 / α) / n) * (θ ⬝ᵥ θ) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) := by
  have h := meas_exists_sparse_gramDeviation_gt_le_fourteen hα hα2 hn hk hkp hXm hind hK
    (fun i θ _ hθ1 => hKX i θ hθ1) hΥ ht
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθk, hlt⟩ := hω
  refine ⟨θ, hθk, lt_of_le_of_lt (le_of_eq ?_) hlt⟩
  unfold sparseGramBoundSeven ripJointConst
  ring

end Theorem43JointPaper

section Theorem44JointPaper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `t + s log (36p/s) ≤ 2 s log (36np/s)` for `t = log (np/s)`, `1 ≤ s ≤ p`, `n ≥ 1`. -/
private theorem log_add_mul_log_le_two_mul_joint {n p s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsp : s ≤ p) :
    Real.log (n * p / s) + s * Real.log (36 * p / s) ≤ 2 * (s * Real.log (36 * n * p / s)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : Real.log (n * p / s) ≤ Real.log (36 * n * p / s) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hs0]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < n) hp0]
  have h0 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
    rw [le_div_iff₀ hs0]
    nlinarith)
  have h2 : Real.log (36 * p / s) ≤ Real.log (36 * n * p / s) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hs0]
    nlinarith
  have h3 : Real.log (36 * n * p / s) ≤ s * Real.log (36 * n * p / s) :=
    le_mul_of_one_le_left h0 hs1
  have h4 : s * Real.log (36 * p / s) ≤ s * Real.log (36 * n * p / s) :=
    mul_le_mul_of_nonneg_left h2 hs0.le
  linarith

/-- The Theorem 4.3(b) bound at `t = log (np/s)` is at most `Ξ^{(J)}_{n,s}` with the constant
`2 ^ (2/α) C_α`, `C_α = ripJointConst α`. -/
theorem rip_bound_le_rscLevelJointPaper {α : ℝ} (hα : 0 < α) {n p s : ℕ} (hn : 0 < n)
    (hs : 0 < s) (hsp : s ≤ p) {Υ : ℝ} (hΥ : 0 ≤ Υ) (K : ℝ) :
    14 * √(Υ * (Real.log (n * p / s) + s * Real.log (36 * p / s)) / n) +
        ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) *
          (Real.log (n * p / s) + s * Real.log (36 * p / s)) ^ (2 / α) / n ≤
      rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hT := log_add_mul_log_le_two_mul_joint hn hs hsp
  set T := Real.log (n * p / s) + s * Real.log (36 * p / s) with hTdef
  set S := s * Real.log (36 * n * p / s) with hS
  have hT0 : 0 ≤ T := by
    have h1 : 0 ≤ Real.log (n * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hs0]
      nlinarith)
    have h2 : 0 ≤ Real.log (36 * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hs0]
      nlinarith)
    positivity
  have hS0 : 0 ≤ S := by linarith
  have hC := ripJointConst_pos hα
  have hL0 : 0 ≤ Real.log (2 * n) ^ (2 / α) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have a1 : 14 * √(Υ * T / n) ≤ 14 * √2 * √(Υ * s * Real.log (36 * n * p / s) / n) := by
    rw [mul_assoc, ← Real.sqrt_mul zero_le_two]
    gcongr
    calc Υ * T / n ≤ Υ * (2 * S) / n := by gcongr
      _ = 2 * (Υ * s * Real.log (36 * n * p / s) / n) := by rw [hS]; ring
  have a2 : T ^ (2 / α) ≤ 2 ^ (2 / α) * S ^ (2 / α) := by
    rw [← Real.mul_rpow zero_le_two hS0]
    exact Real.rpow_le_rpow hT0 hT (by positivity)
  have a3 : ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) * T ^ (2 / α) / n ≤
      2 ^ (2 / α) * ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) *
        S ^ (2 / α) / n := by
    rw [div_le_div_iff_of_pos_right hn0]
    have := mul_le_mul_of_nonneg_left a2
      (by positivity : 0 ≤ ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α))
    calc _ = ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) * T ^ (2 / α) := rfl
      _ ≤ _ := this
      _ = _ := by ring
  unfold rscLevelJointPaper
  linarith

/-- **Theorem 4.4(b)** (p. 1413, display (4.18)) with the paper's level `Ξ^{(J)}_{n,s}`
(constant `14√2`) and probability `1 - 3s(np)⁻¹`, for `2 ≤ s ≤ p`, with the sharper constants
`2` and `6` in place of `27` and `54`: for independent `X₁, …, Xₙ ∈ ℝ^p` with
`‖Xᵢᵀθ‖_{ψ_α} ≤ K` for every `‖θ‖₂ ≤ 1` (`0 < α ≤ 2`), `Υ ≥ Υ_{n,s}` and `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`
for all `θ`, with probability at least `1 - 3s(np)⁻¹`, simultaneously for all `θ ∈ ℝ^p`,
`θᵀ Σ̂ₙ θ ≥ (κ - 2Ξ) ‖θ‖₂² - 6Ξ ‖θ‖₁² / s`, `Ξ = rscLevelJointPaper α C_α n p Υ K s`,
`C_α = 2 ^ (2/α) ripJointConst α`. The proof is that of
`meas_exists_sampleGram_lt_rsc_le_marginal_two_six` (Theorem 4.3(b) at `t = log (np/s)` and the
peeling bound `dotProduct_mulVec_ge_of_sparse` with `r = ⌊s/2⌋`); as there, the step fails
for `s = 1`. -/
theorem meas_exists_sampleGram_lt_rsc_le_joint_two_six {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 2 * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s) *
            (θ ⬝ᵥ θ) -
        6 * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (3 * s / (n * p)) := by
  have hs0 : 0 < s := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hp0 : (0 : ℝ) < p := by linarith
  have hΥ0 : 0 ≤ Υ := by
    have h := hΥ 0 (by simp) (by simp)
    simpa using h
  set t := Real.log (n * p / s) with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ hsr]; nlinarith)
  have h := meas_exists_rip_gt_le_joint_fourteen hα hα2 hn hs0 hsp hXm hind hK hKX hΥ ht0
  have hprob : 3 * Real.exp (-t) = 3 * s / (n * p) := by
    rw [ht, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    ring
  rw [hprob] at h
  set Ξ := rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s with hΞ
  have hB := rip_bound_le_rscLevelJointPaper hα hn hs0 hsp hΥ0 K
  rw [← hΞ] at hB
  set B := 14 * √(Υ * (t + s * Real.log (36 * p / s)) / n) +
    ripJointConst α * K ^ 2 * Real.log (2 * n) ^ (2 / α) *
      (t + s * Real.log (36 * p / s)) ^ (2 / α) / n with hBdef
  have hB0 : 0 ≤ B := by
    have hC := ripJointConst_pos hα
    have h2 : 0 ≤ Real.log (36 * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hsr]
      nlinarith)
    have hL0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    positivity
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθ⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  set r := s / 2 with hr
  have hr0 : 0 < r := Nat.div_pos hs two_pos
  have h2r : 2 * r ≤ s := Nat.mul_div_le s 2
  have hr3 : (s : ℝ) ≤ 3 * r := by
    have : s ≤ 3 * r := by omega
    exact_mod_cast this
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hδ : ∀ w : Fin p → ℝ, (Finset.univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ w| ≤ Ξ * (w ⬝ᵥ w) := by
    intro w hw
    refine (hcon w (hw.trans h2r)).trans ?_
    exact mul_le_mul_of_nonneg_right hB (dotProduct_self_nonneg_real w)
  have hΞ0 : 0 ≤ Ξ := hB0.trans hB
  have h1 := dotProduct_mulVec_ge_of_sparse hr0 (isSymm_sampleGramMatrix_sub μ X ω) hΞ0 hδ θ
  have h2 := hκ θ
  have hl0 : 0 ≤ (∑ j, |θ j|) ^ 2 := sq_nonneg _
  have h3 : 2 * Ξ * (∑ j, |θ j|) ^ 2 / r ≤ 6 * Ξ * (∑ j, |θ j|) ^ 2 / s := by
    rw [div_le_div_iff₀ hrr hsr]
    have : 0 ≤ Ξ * (∑ j, |θ j|) ^ 2 := mul_nonneg hΞ0 hl0
    nlinarith
  have e3 : (κ - 2 * Ξ) * (θ ⬝ᵥ θ) = κ * (θ ⬝ᵥ θ) - 2 * Ξ * (θ ⬝ᵥ θ) := by ring
  rw [e3] at hθ
  linarith

/-- **Theorem 4.4(b)** (p. 1413, display (4.18)) exactly as printed, for `2 ≤ s ≤ p`: with
probability at least `1 - 3s(np)⁻¹`, simultaneously for all `θ ∈ ℝ^p`,
`θᵀ Σ̂ₙ θ ≥ (κ - 27Ξ) ‖θ‖₂² - 54Ξ ‖θ‖₁² / s` with `Ξ = Ξ^{(J)}_{n,s}`
(`rscLevelJointPaper α C_α n p Υ K s`, `C_α = 2 ^ (2/α) ripJointConst α`), `Υ ≥ Υ_{n,s}` and
`κ ≤ λ_min(Σₙ)`. A consequence of `meas_exists_sampleGram_lt_rsc_le_joint_two_six`. -/
theorem meas_exists_sampleGram_lt_rsc_le_joint_paper {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 27 * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s) *
            (θ ⬝ᵥ θ) -
        54 * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (3 * s / (n * p)) := by
  have hs0 : 0 < s := by omega
  set Ξ := rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s with hΞ
  have hΞ0 : 0 ≤ Ξ := rscLevelJointPaper_nonneg
    (by have := ripJointConst_pos hα; positivity) hn hs0 hsp Υ K
  refine (measure_mono fun ω hω => ?_).trans
    (meas_exists_sampleGram_lt_rsc_le_joint_two_six hα hα2 hn hs hsp hXm hind hK hKX hΥ hκ)
  obtain ⟨θ, hθ⟩ := hω
  refine ⟨θ, lt_of_lt_of_le hθ ?_⟩
  have hθθ := dotProduct_self_nonneg_real θ
  have hl0 : 0 ≤ (∑ j, |θ j|) ^ 2 := sq_nonneg _
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 : 6 * Ξ * (∑ j, |θ j|) ^ 2 / s ≤ 54 * Ξ * (∑ j, |θ j|) ^ 2 / s := by
    gcongr
    linarith
  nlinarith

end Theorem44JointPaper

section Theorem46Bounds

/-- The bound of Theorem 3.4 in the paper's form (`meas_exists_abs_avg_ge_le_seven`) for the
truncated, centered products in the proof of Theorem 4.6:
`7 √(σ² s / n) + e C(α) D_α (C K + B) (log (2n)) ^ (1 / α) s ^ (1 / α*) / n`, with the
truncation level `C = lassoTruncLevel r K_ε n = 8 n ^ (1 / r) K_ε`,
`B = lassoCrossMomentBound α r K K_ε`, `α* = min {α, 1}`, `C(α) = subWeibullVarSqrtSixConst α`
and `D_α = psiExpDomConst α`. -/
noncomputable def lassoTruncGradientBoundSeven (α r σ2 K Kε : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  7 * √(σ2 * s / n) +
    Real.exp 1 * subWeibullVarSqrtSixConst α * psiExpDomConst α *
      (lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε) *
      Real.log (2 * n) ^ (1 / α) * s ^ (1 / min α 1) / n

/-- The constant `C_α` of the paper's form of (E.7) and Theorem 4.6 as proved here:
`e C(α) D_α (8 + 2 (2 / (α e)) ^ (1 / α)) 2 ^ (1 / α*) + 4 (8e + 1) (4 / (α e)) ^ (1 / α)`,
`α* = min {α, 1}`, `C(α) = subWeibullVarSqrtSixConst α`, `D_α = psiExpDomConst α`. -/
noncomputable def lassoMomentConstPaper (α : ℝ) : ℝ :=
  Real.exp 1 * subWeibullVarSqrtSixConst α * psiExpDomConst α *
      (8 + 2 * (2 / α / Real.exp 1) ^ (1 / α)) * 2 ^ (1 / min α 1) +
    4 * (8 * Real.exp 1 + 1) * (4 / α / Real.exp 1) ^ (1 / α)

theorem lassoMomentConstPaper_pos {α : ℝ} (hα : 0 < α) : 0 < lassoMomentConstPaper α := by
  have h1 := subWeibullVarSqrtSixConst_pos hα
  have h2 := psiExpDomConst_pos hα
  unfold lassoMomentConstPaper
  positivity

/-- The gradient level of display (E.7) (p. 1450) in the form proved here,
`7√2 √(σ² log (np) / n) + C_α K K_ε ((log (2n)) ^ (1/α) (log (np)) ^ (1/α*) +
L (log (np)) ^ (1/α)) / n ^ (1 - 1/r)` with `α* = min {α, 1}` and
`C_α = lassoMomentConstPaper α`. For `α ≤ 1` it is the paper's
`7√2 σ √(log (np) / n) + C_α K K_ε (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + L) / n ^ (1 - 1/r)`
(`lassoMomentGradientBoundPaper_of_le_one`); for `α > 1` the exponent of `log (np)` in the first
part is `1`, as Theorem 3.4 gives. -/
noncomputable def lassoMomentGradientBoundPaper (α σ2 K Kε r : ℝ) (n p : ℕ) (L : ℝ) : ℝ :=
  7 * √2 * √(σ2 * Real.log (n * p) / n) +
    lassoMomentConstPaper α * K * Kε *
      (Real.log (2 * n) ^ (1 / α) * Real.log (n * p) ^ (1 / min α 1) +
        L * Real.log (n * p) ^ (1 / α)) / (n : ℝ) ^ (1 - 1 / r)

/-- For `α ≤ 1` the level `lassoMomentGradientBoundPaper` is the paper's
`7√2 σ √(log (np) / n) + C_α K K_ε (log (np)) ^ (1/α) ((log (2n)) ^ (1/α) + L) / n ^ (1 - 1/r)`. -/
theorem lassoMomentGradientBoundPaper_of_le_one {α : ℝ} (hα1 : α ≤ 1) (σ2 K Kε r : ℝ)
    (n p : ℕ) (L : ℝ) :
    lassoMomentGradientBoundPaper α σ2 K Kε r n p L =
      7 * √2 * √(σ2 * Real.log (n * p) / n) +
        lassoMomentConstPaper α * K * Kε * Real.log (n * p) ^ (1 / α) *
          (Real.log (2 * n) ^ (1 / α) + L) / (n : ℝ) ^ (1 - 1 / r) := by
  rw [lassoMomentGradientBoundPaper, min_eq_left hα1]
  ring

/-- The bound of the corrected (E.7) at `t = log (np)` (`lassoTruncGradientBoundSeven` plus `L`
times `lassoTailRemainderBound`) is at most `lassoMomentGradientBoundPaper` when `r ≥ 2` and
`n ≥ 2`. -/
theorem lassoTrunc_add_tail_le_paper {α r : ℝ} (hα : 0 < α) (hr : 2 ≤ r) {n p : ℕ}
    (hn : 2 ≤ n) (hp : 0 < p) {σ2 K Kε L : ℝ} (hσ : 0 ≤ σ2) (hK : 0 ≤ K) (hKε : 0 ≤ Kε)
    (hL : 0 ≤ L) :
    lassoTruncGradientBoundSeven α r σ2 K Kε n (Real.log (n * p) + Real.log p) +
        L * lassoTailRemainderBound α r K Kε n p ≤
      lassoMomentGradientBoundPaper α σ2 K Kε r n p L := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr0 : 0 < r := by linarith
  set x := Real.log (n * p) with hx
  set y := Real.log p with hy
  have hlog2 := Real.log_two_gt_d9
  have hx2 : Real.log 2 ≤ x := Real.log_le_log (by norm_num) (by nlinarith)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := Real.log_nonneg hp1
  have hyx : y ≤ x := Real.log_le_log (by positivity) (by nlinarith)
  -- the conjugate exponent
  set r' := r.conjExponent with hr'
  have hr'0 : 0 < r' := (Real.HolderConjugate.conjExponent (by linarith : 1 < r)).symm.pos
  have hr'2 : r' ≤ 2 := by
    rw [hr', Real.conjExponent, div_le_iff₀ (by linarith)]
    linarith
  -- the factor `n ^ (1 / r)`
  set N := (n : ℝ) ^ (1 / r) with hN
  have hN1 : 1 ≤ N := Real.one_le_rpow (by linarith) (by positivity)
  have hNn : N / n = 1 / (n : ℝ) ^ (1 - 1 / r) := by
    rw [Real.rpow_sub hn0, Real.rpow_one, hN]
    field_simp
  -- constants
  have hC6 := subWeibullVarSqrtSixConst_pos hα
  have hD := psiExpDomConst_pos hα
  set A₀ := Real.exp 1 * subWeibullVarSqrtSixConst α * psiExpDomConst α with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  set c := (2 / α / Real.exp 1) ^ (1 / α) with hc
  have hc0 : 0 ≤ c := by positivity
  set m := min α 1 with hm
  have hm0 : 0 < m := lt_min hα one_pos
  set A := A₀ * (8 + 2 * c) * 2 ^ (1 / m) with hA
  set B := 4 * (8 * Real.exp 1 + 1) * (4 / α / Real.exp 1) ^ (1 / α) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hCAB : lassoMomentConstPaper α = A + B := by
    rw [lassoMomentConstPaper, hA, hB, hA₀, hc, hm]
  have hl2n : 0 ≤ Real.log (2 * n) ^ (1 / α) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  set T1 := Real.log (2 * n) ^ (1 / α) * x ^ (1 / m) with hT1
  set T2 := x ^ (1 / α) with hT2
  have hT10 : 0 ≤ T1 := by positivity
  have hT20 : 0 ≤ T2 := by positivity
  -- (a) the Gaussian part
  have ha : 7 * √(σ2 * (x + y) / n) ≤ 7 * √2 * √(σ2 * x / n) := by
    rw [mul_assoc, ← Real.sqrt_mul zero_le_two]
    gcongr
    calc σ2 * (x + y) / n ≤ σ2 * (2 * x) / n := by gcongr; linarith
      _ = 2 * (σ2 * x / n) := by ring
  -- (b) the truncated part
  have hBm : lassoCrossMomentBound α r K Kε ≤ 2 * c * N * K * Kε := by
    rw [lassoCrossMomentBound]
    have h1 : (r' / α / Real.exp 1) ^ (1 / α) ≤ c :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    have h2 : c ≤ c * N := le_mul_of_one_le_right hc0 hN1
    have h3 : (0 : ℝ) ≤ K * Kε := mul_nonneg hK hKε
    calc 2 * (r' / α / Real.exp 1) ^ (1 / α) * K * Kε
        = 2 * (r' / α / Real.exp 1) ^ (1 / α) * (K * Kε) := by ring
      _ ≤ 2 * (c * N) * (K * Kε) := by gcongr; linarith
      _ = 2 * c * N * K * Kε := by ring
  have hCK : lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε ≤
      (8 + 2 * c) * N * K * Kε := by
    rw [lassoTruncLevel]
    have : 8 * (n : ℝ) ^ (1 / r) * Kε * K = 8 * N * K * Kε := by rw [hN]; ring
    rw [this]
    nlinarith
  have hxy : (x + y) ^ (1 / m) ≤ 2 ^ (1 / m) * x ^ (1 / m) := by
    rw [← Real.mul_rpow zero_le_two hx0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hb : A₀ * (lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε) *
      Real.log (2 * n) ^ (1 / α) * (x + y) ^ (1 / m) / n ≤ A * K * Kε * T1 * (N / n) := by
    have hCK0 : 0 ≤ lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε := by
      rw [lassoTruncLevel, lassoCrossMomentBound]; positivity
    have hxy0 : 0 ≤ (x + y) ^ (1 / m) := by positivity
    calc A₀ * (lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε) *
          Real.log (2 * n) ^ (1 / α) * (x + y) ^ (1 / m) / n
        ≤ A₀ * ((8 + 2 * c) * N * K * Kε) * Real.log (2 * n) ^ (1 / α) *
            (2 ^ (1 / m) * x ^ (1 / m)) / n := by gcongr
      _ = A * K * Kε * T1 * (N / n) := by rw [hA, hT1]; ring
  -- (c) the remainder
  have hc4 : lassoTailRemainderBound α r K Kε n p ≤ B * K * Kε * T2 * (N / n) := by
    rw [lassoTailRemainderBound]
    have h1 : (r' + x) / α / Real.exp 1 ≤ 4 / α / Real.exp 1 * x := by
      have : r' + x ≤ 4 * x := by linarith
      calc (r' + x) / α / Real.exp 1 ≤ 4 * x / α / Real.exp 1 := by gcongr
        _ = 4 / α / Real.exp 1 * x := by ring
    have h2 : ((r' + x) / α / Real.exp 1) ^ (1 / α) ≤
        (4 / α / Real.exp 1) ^ (1 / α) * x ^ (1 / α) := by
      rw [← Real.mul_rpow (by positivity) hx0.le]
      exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : (0 : ℝ) ≤ K * Kε * N / n := by positivity
    calc 2 * (8 * Real.exp 1 + 1) * (2 * ((r' + x) / α / Real.exp 1) ^ (1 / α) * K) * Kε *
          (n : ℝ) ^ (1 / r) / n
        = 4 * (8 * Real.exp 1 + 1) * ((r' + x) / α / Real.exp 1) ^ (1 / α) *
            (K * Kε * N / n) := by rw [hN]; ring
      _ ≤ 4 * (8 * Real.exp 1 + 1) * ((4 / α / Real.exp 1) ^ (1 / α) * x ^ (1 / α)) *
            (K * Kε * N / n) := by gcongr
      _ = B * K * Kε * T2 * (N / n) := by rw [hB, hT2]; ring
  -- combination
  have hKK : 0 ≤ K * Kε * (N / n) := by positivity
  have hsum : A * K * Kε * T1 * (N / n) + L * (B * K * Kε * T2 * (N / n)) ≤
      (A + B) * K * Kε * (T1 + L * T2) * (N / n) := by
    have e1 : (A + B) * K * Kε * (T1 + L * T2) * (N / n) =
        A * K * Kε * T1 * (N / n) + L * (B * K * Kε * T2 * (N / n)) +
          (A * L * T2 + B * T1) * (K * Kε * (N / n)) := by ring
    rw [e1]
    have : 0 ≤ (A * L * T2 + B * T1) * (K * Kε * (N / n)) := by positivity
    linarith
  have hfin : (A + B) * K * Kε * (T1 + L * T2) * (N / n) =
      lassoMomentConstPaper α * K * Kε *
        (Real.log (2 * n) ^ (1 / α) * x ^ (1 / m) + L * x ^ (1 / α)) /
          (n : ℝ) ^ (1 - 1 / r) := by
    rw [hNn, hCAB, hT1, hT2]
    ring
  have hV1 : lassoTruncGradientBoundSeven α r σ2 K Kε n (x + y) =
      7 * √(σ2 * (x + y) / n) + A₀ *
        (lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε) *
          Real.log (2 * n) ^ (1 / α) * (x + y) ^ (1 / m) / n := by
    rw [lassoTruncGradientBoundSeven, hA₀, hm]
  rw [hV1, lassoMomentGradientBoundPaper, ← hx, ← hm, ← hfin]
  have hLc := mul_le_mul_of_nonneg_left hc4 hL
  linarith

end Theorem46Bounds

section Theorem46Paper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `lassoMomentGradientBoundPaper` is positive for `n ≥ 2`, `K, K_ε, L > 0`. -/
theorem lassoMomentGradientBoundPaper_pos {α : ℝ} (hα : 0 < α) {n p : ℕ} (hn : 2 ≤ n)
    (hp : 0 < p) {σ2 K Kε r L : ℝ} (hK : 0 < K) (hKε : 0 < Kε) (hL : 0 < L) :
    0 < lassoMomentGradientBoundPaper α σ2 K Kε r n p L := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have h2 : 0 < Real.log (n * p) := Real.log_pos (by nlinarith)
  have hC := lassoMomentConstPaper_pos hα
  have h3 : 0 < lassoMomentConstPaper α * K * Kε *
      (Real.log (2 * n) ^ (1 / α) * Real.log (n * p) ^ (1 / min α 1) +
        L * Real.log (n * p) ^ (1 / α)) / (n : ℝ) ^ (1 - 1 / r) := by positivity
  have h4 : 0 ≤ 7 * √2 * √(σ2 * Real.log (n * p) / n) := by positivity
  unfold lassoMomentGradientBoundPaper
  linarith

omit [IsProbabilityMeasure μ] in
/-- The joint assumption gives the marginal one: `‖Xᵢ(j)‖_{ψ_α} ≤ K` when
`‖Xᵢᵀθ‖_{ψ_α} ≤ K` for every `‖θ‖₂ ≤ 1`. -/
private theorem coord_le_of_joint {n p : ℕ} {X : Fin n → Ω → Fin p → ℝ} {α K : ℝ}
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K) (i : Fin n)
    (j : Fin p) : orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K := by
  have h := hKX i (Pi.single j 1) (by simp)
  simpa using h

/-- **Display (E.7)** (proof of Theorem 4.6, pp. 1448–1450) with the paper's Gaussian constant
`7`, in the form the proof supports, for every `α > 0` and `r > 1`. Under the hypotheses of
`meas_exists_abs_avg_mul_ge_le_of_moment`, for every `t ≥ 0` and `L > 0`, with probability at
least `1 - 3e^{-t} - 1 / L`, `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < V₁ + L V₂`, where
`V₁ = lassoTruncGradientBoundSeven α r σ² K K_ε n (t + log p)` (of order
`7 σ √((t + log p) / n) + K K_ε n ^ (1 / r) (log (2n)) ^ (1 / α) (t + log p) ^ (1 / α*) / n`,
`α* = min {α, 1}`) and `V₂ = lassoTailRemainderBound α r K K_ε n p`. The proof is that of
`meas_exists_abs_avg_mul_ge_le_of_moment`, with Theorem 3.4 in the paper's form
(`meas_exists_abs_avg_ge_le_seven`, constant `7`, probability `1 - 3e^{-t}`, factor `log (2n)`)
for the truncated part; the deviations from the paper listed there apply. -/
theorem meas_exists_abs_avg_mul_ge_le_of_moment_seven {α r : ℝ} (hα : 0 < α) (hr : 1 < r)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {t : ℝ} (ht : 0 ≤ t) {L : ℝ} (hL : 0 < L) :
    μ {ω | ∃ j, lassoTruncGradientBoundSeven α r σ2 K Kε n (t + Real.log p) +
        L * lassoTailRemainderBound α r K Kε n p ≤ |(∑ i, X i ω j * ε i ω) / n|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) + ENNReal.ofReal (1 / L) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  set C := lassoTruncLevel r Kε n with hC
  have hC0 : 0 < C := by rw [hC, lassoTruncLevel]; positivity
  have hs0' : 0 < r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.pos
  set Bm := lassoCrossMomentBound α r K Kε with hBm
  have hBm0 : 0 ≤ Bm := by rw [hBm, lassoCrossMomentBound]; positivity
  have hcoord : ∀ i j, Measurable fun ω => X i ω j := fun i j =>
    (measurable_pi_apply j).comp (hXm i)
  have hεa : ∀ i, Measurable fun ω => |ε i ω| := fun i => continuous_abs.measurable.comp (hεm i)
  have hprodm : ∀ i j, Measurable fun ω => X i ω j * ε i ω := fun i j =>
    (hcoord i j).mul (hεm i)
  have hprodL2 : ∀ i j, MemLp (fun ω => X i ω j * ε i ω) 2 μ := fun i j =>
    (memLp_two_iff_integrable_sq (hprodm i j).aestronglyMeasurable).2 (hsq i j)
  have hprodint : ∀ i j, Integrable (fun ω => X i ω j * ε i ω) μ := fun i j =>
    (hprodL2 i j).integrable one_le_two
  set m : Fin n → Fin p → ℝ := fun i j => ∫ ω, X i ω j * ε i ω ∂μ with hm
  have hmB : ∀ i j, |m i j| ≤ Bm := by
    intro i j
    have h := lintegral_abs_mul_le_of_moment hα hr (hεm i).aemeasurable
      (hcoord i j).aemeasurable hKε0.le (hKX i j) (hKε i)
    have h1 : ENNReal.ofReal |m i j| ≤ ENNReal.ofReal Bm := by
      calc ENNReal.ofReal |m i j| = ‖m i j‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
        _ ≤ ∫⁻ ω, ‖X i ω j * ε i ω‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ ω, ENNReal.ofReal (|ε i ω| * |X i ω j|) ∂μ := by
            refine lintegral_congr fun ω => ?_
            rw [Real.enorm_eq_ofReal_abs, abs_mul, mul_comm]
        _ ≤ _ := h
    exact (ENNReal.ofReal_le_ofReal_iff hBm0).1 h1
  -- the split at `|εᵢ| ≤ C`
  set T1 : Fin n → Ω → Fin p → ℝ := fun i ω j =>
    if |ε i ω| ≤ C then X i ω j * ε i ω - m i j else 0 with hT1
  set T2 : Fin n → Ω → Fin p → ℝ := fun i ω j =>
    if |ε i ω| ≤ C then 0 else X i ω j * ε i ω - m i j with hT2
  have hsetm : ∀ i, MeasurableSet {ω | |ε i ω| ≤ C} := fun i =>
    measurableSet_le (by fun_prop) measurable_const
  have hT1m : ∀ i j, Measurable fun ω => T1 i ω j := fun i j =>
    Measurable.ite (hsetm i) ((hprodm i j).sub_const _) measurable_const
  have hT2m : ∀ i j, Measurable fun ω => T2 i ω j := fun i j =>
    Measurable.ite (hsetm i) measurable_const ((hprodm i j).sub_const _)
  have hT1dom : ∀ i j ω, |T1 i ω j| ≤ C * |X i ω j| + Bm := by
    intro i j ω
    simp only [hT1]
    split_ifs with h
    · calc |X i ω j * ε i ω - m i j| ≤ |X i ω j * ε i ω| + |m i j| := abs_sub _ _
        _ ≤ C * |X i ω j| + Bm := by
            rw [abs_mul, mul_comm]
            exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (hmB i j)
    · rw [abs_zero]
      positivity
  have hSL2 : ∀ i j, MemLp (fun ω => X i ω j * ε i ω - m i j) 2 μ := fun i j =>
    (hprodL2 i j).sub (memLp_const _)
  have hSint : ∀ i j, Integrable (fun ω => X i ω j * ε i ω - m i j) μ := fun i j =>
    (hSL2 i j).integrable one_le_two
  have hXint : ∀ i j, Integrable (fun ω => X i ω j) μ := fun i j =>
    integrable_of_orliczNorm_psiExp_lt hα (hcoord i j).aemeasurable
      ((hKX i j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_one K)))
  have hT1int : ∀ i j, Integrable (fun ω => T1 i ω j) μ := fun i j =>
    Integrable.mono' (((hXint i j).abs.const_mul C).add (integrable_const Bm))
      (hT1m i j).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hT1dom i j ω)
  have hT2le : ∀ i j ω, |T2 i ω j| ≤ |X i ω j * ε i ω - m i j| := by
    intro i j ω
    simp only [hT2]
    split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hT2int : ∀ i j, Integrable (fun ω => T2 i ω j) μ := fun i j =>
    Integrable.mono' (hSint i j).abs (hT2m i j).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hT2le i j ω)
  have hT12 : ∀ i ω j, T1 i ω j + T2 i ω j = X i ω j * ε i ω - m i j := by
    intro i ω j
    simp only [hT1, hT2]
    split_ifs <;> ring
  have hint12 : ∀ i j, ∫ ω, T1 i ω j ∂μ + ∫ ω, T2 i ω j ∂μ = 0 := by
    intro i j
    rw [← integral_add (hT1int i j) (hT2int i j)]
    simp only [hT12]
    rw [integral_sub (hprodint i j) (integrable_const _)]
    simp [hm]
  set S1 : Fin n → Ω → Fin p → ℝ := fun i ω j => T1 i ω j - ∫ ω', T1 i ω' j ∂μ with hS1
  set S2 : Fin n → Ω → Fin p → ℝ := fun i ω j => T2 i ω j - ∫ ω', T2 i ω' j ∂μ with hS2
  have havg : ∀ ω j, (∑ i, X i ω j * ε i ω) / n =
      (∑ i, S1 i ω j) / n + (∑ i, S2 i ω j) / n := by
    intro ω j
    rw [← add_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    have e : ∀ i, S1 i ω j + S2 i ω j = X i ω j * ε i ω - m i j := by
      intro i
      simp only [hS1, hS2]
      have := hint12 i j
      have := hT12 i ω j
      linarith
    simp only [e, Finset.sum_sub_distrib]
    have : ∑ i, m i j = 0 := hcorr j
    rw [this, sub_zero]
  -- the truncated part: Theorem 3.4
  have hS1m : ∀ i, Measurable (S1 i) := fun i =>
    measurable_pi_iff.2 fun j => (hT1m i j).sub_const _
  have hindS1 : iIndepFun S1 μ := by
    refine hind.comp (fun i (z : (Fin p → ℝ) × ℝ) (j : Fin p) =>
      (if |z.2| ≤ C then z.1 j * z.2 - m i j else 0) - ∫ ω', T1 i ω' j ∂μ) fun i => ?_
    refine measurable_pi_iff.2 fun j => Measurable.sub_const ?_ _
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      ((((measurable_pi_apply j).comp measurable_fst).mul measurable_snd).sub_const _)
      measurable_const
  have hmeanS1 : ∀ i j, ∫ ω, S1 i ω j ∂μ = 0 := by
    intro i j
    simp only [hS1]
    rw [integral_sub (hT1int i j) (integrable_const _)]
    simp
  set K1 := psiExpDomConst α * (C * K + Bm) with hK1
  have hK10 : 0 < K1 := by
    have := psiExpDomConst_pos hα
    positivity
  have hKS1 : ∀ i j, orliczNorm (psiExp α) (fun ω => S1 i ω j) μ ≤ ENNReal.ofReal K1 :=
    fun i j => orliczNorm_psiExp_sub_integral_le_of_abs_le hα (hT1m i j).aemeasurable
      (hcoord i j).aemeasurable hK hC0 hBm0 (hKX i j) (hT1dom i j)
  have hvar : ∀ j, (∑ i, ∫ ω, S1 i ω j ^ 2 ∂μ) / n ≤ σ2 := by
    intro j
    refine le_trans ?_ (hσ j)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hn0.le
    have hv1 : ∫ ω, S1 i ω j ^ 2 ∂μ = Var[fun ω => T1 i ω j; μ] :=
      (variance_eq_integral (hT1m i j).aemeasurable).symm
    have hv2 := variance_le_expectation_sq (μ := μ) (hT1m i j).aestronglyMeasurable
    have hSsq : Integrable (fun ω => (X i ω j * ε i ω - m i j) ^ 2) μ := (hSL2 i j).integrable_sq
    have hT1sq : Integrable (fun ω => T1 i ω j ^ 2) μ :=
      Integrable.mono' hSsq ((hT1m i j).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [hT1]
          split_ifs
          · exact le_rfl
          · rw [sq, zero_mul]; exact sq_nonneg _)
    have hv2' : Var[fun ω => T1 i ω j; μ] ≤ ∫ ω, T1 i ω j ^ 2 ∂μ :=
      le_of_le_of_eq hv2 (by simp only [Pi.pow_apply])
    have hv3 : ∫ ω, T1 i ω j ^ 2 ∂μ ≤ ∫ ω, (X i ω j * ε i ω - m i j) ^ 2 ∂μ := by
      refine integral_mono hT1sq hSsq fun ω => ?_
      simp only [hT1]
      split_ifs
      · exact le_rfl
      · rw [sq, zero_mul]; exact sq_nonneg _
    rw [hv1]
    exact hv2'.trans hv3
  have h34 := meas_exists_abs_avg_ge_le_seven hα hn hp hS1m hindS1 hmeanS1 hK10 hKS1 hvar ht
  -- the remainder: an integrable envelope
  set M : Fin n → Ω → ℝ := fun i ω => ⨆ j, |X i ω j| with hM
  have hMm : ∀ i, Measurable (M i) := fun i => Measurable.iSup fun j => by
    have := hcoord i j
    fun_prop
  have hMle : ∀ i ω j, |X i ω j| ≤ M i ω := fun i ω j =>
    le_ciSup (f := fun j => |X i ω j|) (Set.finite_range _).bddAbove j
  have hM0 : ∀ i ω, 0 ≤ M i ω := fun i ω => (abs_nonneg _).trans (hMle i ω ⟨0, hp⟩)
  set R : Fin n → Ω → ℝ := fun i ω =>
    (if C < |ε i ω| then |ε i ω| else 0) * M i ω + (if C < |ε i ω| then Bm else 0) with hR
  have hR0 : ∀ i ω, 0 ≤ R i ω := by
    intro i ω
    simp only [hR]
    split_ifs
    · have := hM0 i ω; positivity
    · simp
  have hRm : ∀ i, Measurable (R i) := by
    intro i
    have hs : MeasurableSet {ω | C < |ε i ω|} := measurableSet_lt measurable_const (hεa i)
    exact ((Measurable.ite hs (hεa i) measurable_const).mul (hMm i)).add
      (Measurable.ite hs measurable_const measurable_const)
  have hT2R : ∀ i ω j, |T2 i ω j| ≤ R i ω := by
    intro i ω j
    by_cases h : |ε i ω| ≤ C
    · simp only [hT2, h, ↓reduceIte, abs_zero]
      exact hR0 i ω
    · have h' : C < |ε i ω| := lt_of_not_ge h
      simp only [hT2, hR, h, h', ↓reduceIte]
      calc |X i ω j * ε i ω - m i j| ≤ |X i ω j * ε i ω| + |m i j| := abs_sub _ _
        _ ≤ |ε i ω| * M i ω + Bm := by
            rw [abs_mul, mul_comm]
            exact add_le_add (mul_le_mul_of_nonneg_left (hMle i ω j) (abs_nonneg _)) (hmB i j)
  -- the expected envelope
  set s := r.conjExponent with hs
  set ℓ := s + Real.log (n * p) with hℓ
  set a := ℓ.conjExponent with ha
  have hrs := Real.HolderConjugate.conjExponent hr
  have hs1 : 1 < s := hrs.symm.lt
  have hnp : (1 : ℝ) ≤ n * p := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (by exact_mod_cast hp)
  have hℓ1 : 1 < ℓ := by
    have := Real.log_nonneg hnp
    rw [hℓ]
    linarith
  have hℓa := Real.HolderConjugate.conjExponent hℓ1
  rw [← ha] at hℓa
  have ha0 : 0 < a := hℓa.symm.pos
  have har : a ≤ r := by
    have h1 : s⁻¹ ≥ ℓ⁻¹ := inv_anti₀ (by linarith) (by
      have := Real.log_nonneg hnp
      rw [hℓ]
      linarith)
    have h2 : r⁻¹ ≤ a⁻¹ := by
      have := hℓa.inv_add_inv_eq_one
      have := hrs.inv_add_inv_eq_one
      linarith
    exact (inv_le_inv₀ hr0 ha0).1 h2
  set G := 2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K with hG
  set J := (C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G) +
    Bm * (Kε ^ r / C ^ r) with hJ
  have hRint : ∀ i, ∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ ≤ ENNReal.ofReal J := by
    intro i
    have hf : AEMeasurable (fun ω => ENNReal.ofReal (if C < |ε i ω| then |ε i ω| else 0)) μ :=
      (Measurable.ite (measurableSet_lt measurable_const (hεa i)) (hεa i)
        measurable_const).ennreal_ofReal.aemeasurable
    have hg : AEMeasurable (fun ω => ENNReal.ofReal (M i ω)) μ :=
      (hMm i).ennreal_ofReal.aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hℓa.symm hf hg
    have h1 := ENNReal.rpow_le_rpow (lintegral_trunc_rpow_le (μ := μ) (U := ε i) hC0 ha0 har
      (hKε i)) (by positivity : (0 : ℝ) ≤ 1 / a)
    have h2 : (∫⁻ ω, ENNReal.ofReal (M i ω) ^ ℓ ∂μ) ^ (1 / ℓ) ≤
        ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * G) :=
      lpNorm_iSup_abs_le hp hα hK.le (fun j => hKX i j) (fun j => hcoord i j) hℓ1.le
    have hP : ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ ≤
        ENNReal.ofReal ((C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G)) := by
      calc ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ
          = ∫⁻ ω, ((fun ω => ENNReal.ofReal (if C < |ε i ω| then |ε i ω| else 0)) *
              fun ω => ENNReal.ofReal (M i ω)) ω ∂μ := by
            refine lintegral_congr fun ω => ?_
            simp only [Pi.mul_apply]
            rw [ENNReal.ofReal_mul (by split_ifs <;> simp)]
        _ ≤ _ := hH
        _ ≤ ENNReal.ofReal (C ^ (a - r) * Kε ^ r) ^ (1 / a) *
              ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * G) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    have hQ : ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ ≤
        ENNReal.ofReal (Bm * (Kε ^ r / C ^ r)) := by
      have hsm : MeasurableSet {ω | C < |ε i ω|} := measurableSet_lt measurable_const (hεa i)
      calc ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ
          = ∫⁻ ω, {ω | C < |ε i ω|}.indicator (fun _ => ENNReal.ofReal Bm) ω ∂μ := by
            refine lintegral_congr fun ω => ?_
            by_cases h : C < |ε i ω|
            · simp [h]
            · simp [h]
        _ = ENNReal.ofReal Bm * μ {ω | C < |ε i ω|} := lintegral_indicator_const hsm _
        _ ≤ ENNReal.ofReal Bm * ENNReal.ofReal (Kε ^ r / C ^ r) := by
            gcongr
            exact meas_lt_abs_le_of_moment (hεm i).aemeasurable hC0 hr0 (hKε i)
        _ = _ := (ENNReal.ofReal_mul hBm0).symm
    calc ∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ
        = ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) +
            ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ := by
          refine lintegral_congr fun ω => ?_
          simp only [hR]
          rw [ENNReal.ofReal_add (by have := hM0 i ω; split_ifs <;> positivity)
            (by split_ifs <;> simp [hBm0])]
      _ = ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ +
            ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ :=
          lintegral_add_left' ((Measurable.ite (measurableSet_lt measurable_const
            (hεa i)) (by fun_prop : Measurable fun ω =>
              |ε i ω|) measurable_const).mul (hMm i)).ennreal_ofReal.aemeasurable _
      _ ≤ _ := add_le_add hP hQ
      _ = ENNReal.ofReal J := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hnJ : (n : ℝ) * J ≤ (8 * Real.exp 1 + 1) * G * Kε * (n : ℝ) ^ (1 / r) :=
    lassoTail_arith hα hr hn hp hK hKε0 hℓ ha
  -- the envelope variable and Markov's inequality
  set Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (1 / n) *
    ∑ i, (ENNReal.ofReal (R i ω) + ∫⁻ ω', ENNReal.ofReal (R i ω') ∂μ) with hZ
  have hZm : AEMeasurable Z μ := by
    refine (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      ((hRm i).ennreal_ofReal.add_const _)) _).aemeasurable
  have hZbound : ∀ ω j, ENNReal.ofReal |(∑ i, S2 i ω j) / n| ≤ Z ω := by
    intro ω j
    have h1 : |(∑ i, S2 i ω j) / n| ≤ 1 / n * ∑ i, (R i ω + |∫ ω', T2 i ω' j ∂μ|) := by
      rw [abs_div, abs_of_pos hn0, div_eq_mul_inv, mul_comm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simp only [hS2]
      exact (abs_sub _ _).trans (add_le_add_left (hT2R i ω j) _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have := hR0 i ω; positivity]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [ENNReal.ofReal_add (hR0 i ω) (abs_nonneg _)]
    refine add_le_add le_rfl ?_
    calc ENNReal.ofReal |∫ ω', T2 i ω' j ∂μ| = ‖∫ ω', T2 i ω' j ∂μ‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ ω', ‖T2 i ω' j‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ _ := lintegral_mono fun ω' => by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hT2R i ω' j)
  set V2 := lassoTailRemainderBound α r K Kε n p with hV2
  have hV2e : V2 = 2 * ((8 * Real.exp 1 + 1) * G * Kε * (n : ℝ) ^ (1 / r)) / n := by
    rw [hV2, lassoTailRemainderBound, hG, hℓ, hs]
    ring
  have hV20 : 0 < V2 := by rw [hV2e]; positivity
  have hEZ : ∫⁻ ω, Z ω ∂μ ≤ ENNReal.ofReal V2 := by
    have hJ0 : 0 ≤ J := by rw [hJ]; positivity
    calc ∫⁻ ω, Z ω ∂μ = ENNReal.ofReal (1 / n) *
          ∑ i, (∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ + ∫⁻ ω', ENNReal.ofReal (R i ω') ∂μ) := by
          rw [hZ, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            ((hRm i).ennreal_ofReal.add_const _)), lintegral_finsetSum _ fun i _ =>
            ((hRm i).ennreal_ofReal.add_const _)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 / n) * ∑ _i : Fin n, (ENNReal.ofReal J + ENNReal.ofReal J) := by
          gcongr with i
          · exact hRint i
          · exact hRint i
      _ = ENNReal.ofReal (2 * (n * J) / n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_add hJ0 hJ0, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal V2 := by
          rw [hV2e]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hn0.le)
          linarith
  have hMarkov : μ {ω | ENNReal.ofReal (L * V2) ≤ Z ω} ≤ ENNReal.ofReal (1 / L) := by
    refine (meas_ge_le_lintegral_div hZm (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ ω, Z ω ∂μ) / ENNReal.ofReal (L * V2) ≤ ENNReal.ofReal V2 / ENNReal.ofReal (L * V2) :=
          by gcongr
      _ = ENNReal.ofReal (V2 / (L * V2)) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
      _ = ENNReal.ofReal (1 / L) := by
          congr 1
          field_simp
  -- combination
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add h34
    hMarkov))
  obtain ⟨j, hj⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcA hcB
  have hA := hcA j
  have hB : |(∑ i, S2 i ω j) / n| < L * V2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ((hZbound ω j).trans_lt hcB)
  have hV1 : lassoTruncGradientBoundSeven α r σ2 K Kε n (t + Real.log p) =
      7 * √(σ2 * (t + Real.log p) / n) +
        Real.exp 1 * subWeibullVarSqrtSixConst α * K1 * Real.log (2 * n) ^ (1 / α) *
          (t + Real.log p) ^ (1 / min α 1) / n := by
    rw [lassoTruncGradientBoundSeven, hK1]
    ring
  rw [havg ω j] at hj
  have := abs_add_le ((∑ i, S1 i ω j) / n) ((∑ i, S2 i ω j) / n)
  rw [hV1] at hj
  linarith

/-- **Display (E.7)** (p. 1450) with the paper's constants `7√2` and probability
`1 - 3(np)⁻¹ - L⁻¹`, for `r ≥ 2`, `n ≥ 2`: under the hypotheses of
`meas_exists_abs_avg_mul_ge_le_of_moment`, with probability at least `1 - 3(np)⁻¹ - 1 / L`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < 7√2 σ √(log (np) / n) +
C_α K K_ε ((log (2n)) ^ (1/α) (log (np)) ^ (1/α*) + L (log (np)) ^ (1/α)) / n ^ (1 - 1/r)`
(`lassoMomentGradientBoundPaper`, `C_α = lassoMomentConstPaper α`, `α* = min {α, 1}`). For
`α ≤ 1` this is the printed (E.7) (`lassoMomentGradientBoundPaper_of_le_one`); for `α > 1` the
exponent of `log (np)` in the first part is `1`, as Theorem 3.4 gives. -/
theorem meas_exists_abs_avg_mul_ge_le_of_moment_paper {α r : ℝ} (hα : 0 < α) (hr : 2 ≤ r)
    {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {L : ℝ} (hL : 0 < L) :
    μ {ω | ∃ j, lassoMomentGradientBoundPaper α σ2 K Kε r n p L ≤
        |(∑ i, X i ω j * ε i ω) / n|} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (1 / L) := by
  have hn0 : 0 < n := by omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnp : (1 : ℝ) ≤ n * p := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn0)
    (by exact_mod_cast hp)
  have hσ0 : 0 ≤ σ2 := le_trans (div_nonneg (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun ω => sq_nonneg _) hn0'.le) (hσ ⟨0, hp⟩)
  have h := meas_exists_abs_avg_mul_ge_le_of_moment_seven hα (by linarith : 1 < r) hn0 hp hXm
    hεm hind hK hKε0 hKX hKε hsq hcorr hσ (Real.log_nonneg hnp) hL
  have hprob : 3 * Real.exp (-Real.log (n * p)) = 3 * ((n : ℝ) * p)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  rw [hprob] at h
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨j, hj⟩ := hω
  exact ⟨j, (lassoTrunc_add_tail_le_paper hα hr hn hp hσ0 hK.le hKε0.le hL.le).trans hj⟩

/-- The deterministic step of Theorem 4.5 in the paper's form (Lemma E.1 with the restricted
strong convexity of Theorem 4.4): if `‖n⁻¹ ∑ᵢ Xᵢ eᵢ‖_∞ < V`, `θᵀ Σ̂ θ ≥ (κ - 27Ξ) ‖θ‖₂² -
54Ξ ‖θ‖₁² / s` for all `θ`, `54 (Ξ + 32 k Ξ / s) ≤ κ`, and `β₀` vanishes outside `S` with
`|S| ≤ k`, then every `β` whose Lasso objective with penalty `2V` is at most that of `β₀` has
`‖β - β₀‖₂ ≤ 12 √k V / κ`. -/
private theorem lasso_error_le_of_paper_rsc_aux {n p s k : ℕ} (hn : 0 < n) (hs : 0 < s)
    (Xω : Fin n → Fin p → ℝ) (e : Fin n → ℝ) {β₀ β : Fin p → ℝ} (S : Finset (Fin p))
    (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k) {V κ Ξ : ℝ} (hV : 0 < V) (hκ0 : 0 < κ)
    (hΞ0 : 0 ≤ Ξ) (h430 : 54 * (Ξ + 32 * k * Ξ / s) ≤ κ)
    (hgrad : ∀ j, |(∑ i, Xω i j * e i) / n| < V)
    (hRSC : ∀ θ : Fin p → ℝ, (κ - 27 * Ξ) * (θ ⬝ᵥ θ) - 54 * Ξ * (∑ j, |θ j|) ^ 2 / s ≤
      (∑ i, (Xω i ⬝ᵥ θ) ^ 2) / n)
    (hmin : lassoObjective Xω (fun i => Xω i ⬝ᵥ β₀ + e i) (2 * V) β ≤
      lassoObjective Xω (fun i => Xω i ⬝ᵥ β₀ + e i) (2 * V) β₀) :
    √((β - β₀) ⬝ᵥ (β - β₀)) ≤ 12 * √k * V / κ := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hgrad' : ∀ j, 2 * |(∑ i, Xω i j * ((Xω i ⬝ᵥ β₀ + e i) - Xω i ⬝ᵥ β₀)) / n| ≤
      2 * V := by
    intro j
    simp only [add_sub_cancel_left]
    linarith [hgrad j]
  have hRSC' : ∀ θ : Fin p → ℝ, (κ - 27 * Ξ) * (θ ⬝ᵥ θ) - 54 * Ξ / s * (∑ j, |θ j|) ^ 2 ≤
      (∑ i, (Xω i ⬝ᵥ θ) ^ 2) / n := by
    intro θ
    have e : 54 * Ξ / s * (∑ j, |θ j|) ^ 2 = 54 * Ξ * (∑ j, |θ j|) ^ 2 / s := by ring
    rw [e]
    exact hRSC θ
  have hτ : 0 ≤ 54 * Ξ / s := by positivity
  have hSk' : (S.card : ℝ) ≤ k := by exact_mod_cast hSk
  have hγ' : κ / 2 ≤ κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s) := by
    have e : 16 * (S.card : ℝ) * (54 * Ξ / s) = 864 * (S.card * Ξ / s) := by ring
    have e2 : 54 * (Ξ + 32 * k * Ξ / s) = 54 * Ξ + 1728 * (k * Ξ / s) := by ring
    have hkS : (S.card : ℝ) * Ξ / s ≤ k * Ξ / s := by gcongr
    rw [e]
    rw [e2] at h430
    linarith
  have hγpos : 0 < κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s) := by linarith
  have hlasso := lasso_error_le_of_rsc hn Xω (fun i => Xω i ⬝ᵥ β₀ + e i) S hβ₀
    (by positivity : 0 < 2 * V) hτ hγpos hgrad' hRSC' hmin
  have hsq : √(S.card : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt hSk'
  calc √((β - β₀) ⬝ᵥ (β - β₀))
      ≤ 3 * √S.card * (2 * V) / (κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s)) := hlasso
    _ ≤ 3 * √S.card * (2 * V) / (κ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hγ'
    _ = 12 * √S.card * V / κ := by field_simp; ring
    _ ≤ 12 * √k * V / κ := by gcongr

omit [IsProbabilityMeasure μ] in
/-- The event of the Lasso bound in the paper's form is contained in the union of the gradient
event and the restricted strong convexity event. -/
private theorem meas_lasso_le_of_paper_rsc {n p s k : ℕ} (hn : 0 < n) (hs : 0 < s)
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ) {β₀ : Fin p → ℝ} (S : Finset (Fin p))
    (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k) {V κ Ξ : ℝ} (hV : 0 < V) (hκ0 : 0 < κ)
    (hΞ0 : 0 ≤ Ξ) (h430 : 54 * (Ξ + 32 * k * Ξ / s) ≤ κ) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (2 * V) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) (2 * V) β₀ ∧
        12 * √k * V / κ < √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      μ {ω | ∃ j, V ≤ |(∑ i, X i ω j * ε i ω) / n|} +
        μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
          (κ - 27 * Ξ) * (θ ⬝ᵥ θ) - 54 * Ξ * (∑ j, |θ j|) ^ 2 / s} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨β, hmin, hlt⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le, not_lt] at hcA hcB
  refine absurd (lasso_error_le_of_paper_rsc_aux hn hs (fun i => X i ω) (fun i => ε i ω) S
    hβ₀ hSk hV hκ0 hΞ0 h430 hcA (fun θ => ?_) hmin) (not_le.2 hlt)
  rw [← dotProduct_sampleGramMatrix_mulVec]
  exact hcB θ

/-- **Theorem 4.6** (p. 1420) with the paper's constants, in the corrected general form: the
regularization level `λ = 2V`, `V = lassoMomentGradientBoundPaper α σ² K K_ε r n p L`, i.e.
`λ = 14√2 σ √(log (np) / n) + 2 C_α K K_ε ((log (2n)) ^ (1/α) (log (np)) ^ (1/α*) +
L (log (np)) ^ (1/α)) / n ^ (1 - 1/r)`, the paper's condition (4.30) at some `s ≥ 2`, the
constant `84√2` and the probability `1 - 3(np)⁻¹ - 3s(np)⁻¹ - L⁻¹ ≥ 1 - 3(np)⁻¹ - 3n⁻¹ - L⁻¹`.
Let `(X₁, ε₁), …, (Xₙ, εₙ)` be independent pairs in `ℝ^p × ℝ` (`n ≥ 2`, `2 ≤ s ≤ p`,
`0 < α ≤ 2`, `r ≥ 2`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K`, `‖εᵢ‖_r ≤ K_ε`, `E (Xᵢ(j) εᵢ)² < ∞`,
`∑ᵢ E Xᵢ(j) εᵢ = 0` (4.28), `σ² ≥ max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)`, `Υ ≥ Υ_{n,s}`,
`θᵀ Σₙ θ ≥ κ ‖θ‖₂²` (`κ > 0`), `β₀` vanishing outside `S` with `|S| ≤ k`, and
`54 (Ξ_s + 32 k Ξ_s / s) ≤ κ` with `Ξ_s = rscLevelMarginalPaper α C_α n p Υ K s`,
`C_α = 2 ^ (2/α) ripMarginalConst α`. Then with that probability every `β̂` whose Lasso
objective (4.29) with penalty `λ` is at most that of `β₀` satisfies
`‖β̂ - β₀‖₂ ≤ 12 √k V / κ = (84√2 / κ) σ √(k log (np) / n) +
12 C_α K K_ε √k ((log (2n)) ^ (1/α) (log (np)) ^ (1/α*) + L (log (np)) ^ (1/α)) /
(κ n ^ (1 - 1/r))`. For `α ≤ 1` this is the paper's final display, with the paper's
`84√2`; for `1 < α ≤ 2` the exponent of `log (np)` in the first part of the second term is `1`
(the printed `1/α` rests on (E.5), which does not follow from its hypotheses in that range).
Deviations: (4.30) is assumed at some `s ≥ 2` (the proof of Theorem 4.4 as written needs
`s ≥ 2`), and `E (Xᵢ(j) εᵢ)² < ∞` is explicit. -/
theorem meas_exists_lasso_error_gt_le_of_moment_paper_rsc {α r : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2) (hr : 2 ≤ r) {n p s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hsp : s ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k)
    (h430 : 54 * (rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s +
      32 * k * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s / s) ≤
        κ) {L : ℝ} (hL : 0 < L) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoMomentGradientBoundPaper α σ2 K Kε r n p L) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoMomentGradientBoundPaper α σ2 K Kε r n p L) β₀ ∧
        12 * √k * lassoMomentGradientBoundPaper α σ2 K Kε r n p L / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (1 / L) +
        ENNReal.ofReal (3 * s / (n * p)) := by
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hp : 0 < p := by omega
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hV0 := lassoMomentGradientBoundPaper_pos hα hn hp hK hKε0 hL
    (σ2 := σ2) (r := r)
  have hΞ0 := rscLevelMarginalPaper_nonneg (α := α) (C := 2 ^ (2 / α) * ripMarginalConst α)
    (by have := ripMarginalConst_pos hα; positivity) hn0 hs0 hsp Υ K
  refine (meas_lasso_le_of_paper_rsc hn0 hs0 X ε S hβ₀ hSk hV0 hκ0 hΞ0 h430).trans
    (add_le_add (meas_exists_abs_avg_mul_ge_le_of_moment_paper hα hr hn hp hXm hεm hind hK hKε0
      hKX hKε hsq hcorr hσ hL)
      (meas_exists_sampleGram_lt_rsc_le_marginal_paper hα hα2 hn0 hs hsp hXm hindX hK hKX hΥ hκ))

/-- **Theorem 4.6 under the joint assumption** (Remark 4.14, p. 1419): the conclusion of
`meas_exists_lasso_error_gt_le_of_moment_paper_rsc` with `‖Xᵢᵀθ‖_{ψ_α} ≤ K` for every
`‖θ‖₂ ≤ 1` and `Ξ^{(M)}` in (4.30) replaced by `Ξ^{(J)}_s = rscLevelJointPaper α C_α n p Υ K s`,
`C_α = 2 ^ (2/α) ripJointConst α`. -/
theorem meas_exists_lasso_error_gt_le_of_moment_paper_rsc_joint {α r : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2) (hr : 2 ≤ r) {n p s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hsp : s ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k)
    (h430 : 54 * (rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s +
      32 * k * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s / s) ≤
        κ) {L : ℝ} (hL : 0 < L) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoMomentGradientBoundPaper α σ2 K Kε r n p L) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoMomentGradientBoundPaper α σ2 K Kε r n p L) β₀ ∧
        12 * √k * lassoMomentGradientBoundPaper α σ2 K Kε r n p L / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (1 / L) +
        ENNReal.ofReal (3 * s / (n * p)) := by
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hp : 0 < p := by omega
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hV0 := lassoMomentGradientBoundPaper_pos hα hn hp hK hKε0 hL
    (σ2 := σ2) (r := r)
  have hΞ0 := rscLevelJointPaper_nonneg (α := α) (C := 2 ^ (2 / α) * ripJointConst α)
    (by have := ripJointConst_pos hα; positivity) hn0 hs0 hsp Υ K
  refine (meas_lasso_le_of_paper_rsc hn0 hs0 X ε S hβ₀ hSk hV0 hκ0 hΞ0 h430).trans
    (add_le_add (meas_exists_abs_avg_mul_ge_le_of_moment_paper hα hr hn hp hXm hεm hind hK hKε0
      (fun i j => coord_le_of_joint hKX i j) hKε hsq hcorr hσ hL)
      (meas_exists_sampleGram_lt_rsc_le_joint_paper hα hα2 hn0 hs hsp hXm hindX hK hKX hΥ hκ))

/-- **Theorem 4.5 under the joint assumption** (Remark 4.14, p. 1419) for `γ ≤ 1`, with the
paper's constants: the conclusion of `meas_exists_lasso_error_gt_le_paper_rsc` with
`‖Xᵢᵀθ‖_{ψ_α} ≤ K` for every `‖θ‖₂ ≤ 1` and `Ξ^{(M)}` in (4.30) replaced by
`Ξ^{(J)}_s = rscLevelJointPaper α C_α n p Υ K s`, `C_α = 2 ^ (2/α) ripJointConst α`. -/
theorem meas_exists_lasso_error_gt_le_paper_rsc_joint {α ϑ γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hϑ : 0 < ϑ) (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k)
    (h430 : 54 * (rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s +
      32 * k * rscLevelJointPaper α (2 ^ (2 / α) * ripJointConst α) n p Υ K s / s) ≤
        κ) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β₀ ∧
        12 * √k * lassoGradientBoundPaper γ σ2 K n p / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (3 * s / (n * p)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hp : 0 < p := by omega
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hV0 : 0 < lassoGradientBoundPaper γ σ2 K n p := by
    have h1 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (n * p) := Real.log_pos (by nlinarith)
    have := subWeibullVarSqrtSixConst_pos hγ0
    have := psiExpCenterConst_pos hγ0
    unfold lassoGradientBoundPaper
    have : 0 < Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
        Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n := by positivity
    have : 0 ≤ 7 * √2 * √(σ2 * Real.log (n * p) / n) := by positivity
    linarith
  have hΞ0 := rscLevelJointPaper_nonneg (α := α) (C := 2 ^ (2 / α) * ripJointConst α)
    (by have := ripJointConst_pos hα; positivity) hn0 hs0 hsp Υ K
  refine (meas_lasso_le_of_paper_rsc hn0 hs0 X ε S hβ₀ hSk hV0 hκ0 hΞ0 h430).trans
    (add_le_add (meas_exists_abs_avg_mul_ge_le_paper hα hϑ hγ hγ1 hn0 hp hXm hεm hind hK
      (fun i j => coord_le_of_joint hKX i j) hKε hcorr hσ)
      (meas_exists_sampleGram_lt_rsc_le_joint_paper hα hα2 hn0 hs hsp hXm hindX hK hKX hΥ hκ))

end Theorem46Paper

/-! ### Non-vacuity -/

section Examples

private theorem lintegral_boolSign_rpow_le_three {n : ℕ} (i : Fin n) (k : Fin 3) :
    ∫⁻ ω, ENNReal.ofReal (|boolSign (ω i k)| ^ (2 : ℝ))
      ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) ≤ ENNReal.ofReal ((1 : ℝ) ^ (2 : ℝ)) := by
  simp [boolSign_abs_eq_one]

/-- `Υ = 16` for Rademacher covariates `Xᵢ = (εᵢ₁, εᵢ₂)`. -/
private theorem varianceProxy_rademacher_three {n : ℕ} (hn : 0 < n) {θ : Fin 2 → ℝ}
    (hθ : θ ⬝ᵥ θ ≤ 1) :
    (∑ i, ∫ ω, (((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2 -
      ∫ ω', ((fun j => boolSign (ω' i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3)) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3)) / n ≤ 16 := by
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
  exact h.trans (by norm_num)

/-- `Σₙ = I` for Rademacher covariates `Xᵢ = (εᵢ₁, εᵢ₂)`. -/
private theorem kappa_rademacher_three {n : ℕ} (hn : 0 < n) (θ : Fin 2 → ℝ) :
    1 * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix (Measure.pi fun _ : Fin n => rademacherMeasure 3)
      (fun i ω j => boolSign (ω i (Fin.castSucc j))) *ᵥ θ := by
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
    mul_div_cancel_left₀ _ hn0, one_mul]

/-- **Theorem 4.4(b)** with the paper's constants (`meas_exists_sampleGram_lt_rsc_le_joint_paper`)
for `n` independent Rademacher vectors `Xᵢ = (εᵢ₁, εᵢ₂)` (`s = p = 2`,
`K = √2 (log 2) ^ (-1/α)`, `Υ = 16`, `κ = 1` since `Σₙ = I`). The probability bound is
`3 · 2 / (2n) = 3 / n`, below `1` for `n ≥ 4`; `Σ̂ₙ` is random. -/
example {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :=
  meas_exists_sampleGram_lt_rsc_le_joint_paper
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) hα hα2 (p := 2) (s := 2) hn le_rfl
    le_rfl (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) => ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ)))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := √2 / Real.log 2 ^ (1 / α)) (by positivity)
    (fun i θ hθ => orliczNorm_psiExp_le_of_abs_le hα (by positivity) fun ω =>
      abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ)
    (Υ := 16) (fun θ _ hθ => varianceProxy_rademacher_three hn hθ) (κ := 1)
    (kappa_rademacher_three hn)

/-- Condition (4.30) at `s = 2` for the Rademacher design with `p = 2`, `α = 2`, `Υ = 16`,
`K² ≤ 2`, `k = 1` and `κ = 1`, when `(log (2n))² / n` is small. -/
private theorem rademacher_rsc_condition {n : ℕ} {K L η : ℝ} (C' : ℝ) (hC' : 0 ≤ C')
    (hn : (16 : ℝ) ≤ n) (hK : K ^ 2 ≤ 2) (hL : L = Real.log (2 * n))
    (hη : η = 1 / (10 ^ 12 * (C' + 1))) (hLsq : L ^ 2 / n < η) :
    54 * (rscLevelMarginalPaper 2 C' n 2 16 K 2 +
      32 * ((1 : ℕ) : ℝ) * rscLevelMarginalPaper 2 C' n 2 16 K 2 / ((2 : ℕ) : ℝ)) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have h36 : Real.log (36 * n * 2 / 2) ≤ 2 * L := by
    rw [hL, ← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_num; nlinarith)
  have h360 : 0 ≤ Real.log (36 * n * 2 / 2) := Real.log_nonneg (by nlinarith)
  have hLn' : L / n ≤ η := by
    have : L / n ≤ L ^ 2 / n := by gcongr; nlinarith
    linarith
  have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
  unfold rscLevelMarginalPaper
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.cast_ofNat, Nat.cast_one]
  rw [← hL]
  have t1 : 14 * √2 * √(16 * 2 * Real.log (36 * n * 2 / 2) / n) ≤ √(25088 * η) := by
    have e : 14 * √2 * √(16 * 2 * Real.log (36 * n * 2 / 2) / n) =
        √(14 ^ 2 * (2 * (16 * 2 * Real.log (36 * n * 2 / 2) / n))) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by norm_num)]
      ring
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : Real.log (36 * n * 2 / 2) / n ≤ 2 * (L / n) := by
      rw [mul_div_assoc']; gcongr
    calc (14 : ℝ) ^ 2 * (2 * (16 * 2 * Real.log (36 * n * 2 / 2) / n))
        = 12544 * (Real.log (36 * n * 2 / 2) / n) := by ring
      _ ≤ 12544 * (2 * (L / n)) := by gcongr
      _ ≤ 25088 * η := by linarith
  have t2 : 918 * √(25088 * η) ≤ 1 / 2 := by
    have : √(25088 * η) ≤ 1 / 1836 := by
      rw [show (1 : ℝ) / 1836 = √((1 / 1836) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [hη, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have t3 : C' * K ^ 2 * 2 * L * (2 * Real.log (36 * n * 2 / 2)) / n ≤ 16 * C' * η := by
    calc C' * K ^ 2 * 2 * L * (2 * Real.log (36 * n * 2 / 2)) / n
        ≤ C' * 2 * 2 * L * (2 * (2 * L)) / n := by gcongr
      _ = 16 * C' * (L ^ 2 / n) := by ring
      _ ≤ 16 * C' * η := by gcongr
  have t4 : 918 * (16 * C' * η) ≤ 1 / 2 := by
    rw [hη, mul_one_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **Theorem 4.6 with the paper's constants, instantiated**
(`meas_exists_lasso_error_gt_le_of_moment_paper_rsc`): `n` independent observations with
Rademacher covariates `Xᵢ = (εᵢ₁, εᵢ₂)` and an independent Rademacher error `εᵢ = εᵢ₃`
(`α = 2`, `r = 2`, `p = s = 2`, `k = 1`, `K = (log 2) ^ (-1/2)`, `K_ε = 1`,
`σ² = 4` (an upper bound; the variance is `1`), `Υ = 16`, `κ = 1`, `β₀ = (1, 0)`, `L = 2`).
Condition (4.30) at `s = 2` holds for all `n ≥ N`, with an `N` that depends on the explicit but
unevaluated constant `2 ripMarginalConst 2` and is not computed. For such `n`, with probability
at least `1 - 3(2n)⁻¹ - 1/2 - 6(2n)⁻¹ > 0`, every
`β` whose Lasso objective with penalty `2V`, `V = lassoMomentGradientBoundPaper 2 4 K 1 2 n 2 2`,
is at most that of `β₀` satisfies `‖β - β₀‖₂ ≤ 12 V`. -/
theorem exists_lasso_error_rademacher_moment_paper :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Measure.pi fun _ : Fin n => rademacherMeasure 3) {ω | ∃ β : Fin 2 → ℝ,
        lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
            (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ ![1, 0] +
              boolSign (ω i (Fin.last 2)))
            (2 * lassoMomentGradientBoundPaper 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 2 n 2 2)
            β ≤
          lassoObjective (fun i j => boolSign (ω i (Fin.castSucc j)))
            (fun i => (fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ ![1, 0] +
              boolSign (ω i (Fin.last 2)))
            (2 * lassoMomentGradientBoundPaper 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 2 n 2 2)
            ![1, 0] ∧
        12 * √((1 : ℕ) : ℝ) *
            lassoMomentGradientBoundPaper 2 4 (1 / Real.log 2 ^ (1 / (2 : ℝ))) 1 2 n 2 2 / 1 <
          √((β - ![1, 0]) ⬝ᵥ (β - ![1, 0]))} ≤
        ENNReal.ofReal (3 * ((n : ℝ) * ((2 : ℕ) : ℝ))⁻¹) + ENNReal.ofReal (1 / 2) +
          ENNReal.ofReal (3 * ((2 : ℕ) : ℝ) / (n * ((2 : ℕ) : ℝ))) ∧
      3 * ((n : ℝ) * 2)⁻¹ + 1 / 2 + 3 * 2 / (n * 2) < 1 := by
  set C' : ℝ := 2 ^ ((2 : ℝ) / 2) * ripMarginalConst 2 with hC'
  have hC'0 : 0 ≤ C' := by have := ripMarginalConst_pos two_pos; positivity
  set η := 1 / (10 ^ 12 * (C' + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hsq : Tendsto (fun n : ℕ => Real.log (2 * n) ^ 2 / (2 * n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    refine h.congr fun n => ?_
    simp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hsq.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < η / 2))).and (eventually_ge_atTop 16))
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn1, hn16⟩ := hN n hNn
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by omega
  have hLsq : Real.log (2 * n) ^ 2 / n < η := by
    have : Real.log (2 * n) ^ 2 / n = 2 * (Real.log (2 * n) ^ 2 / (2 * n)) := by field_simp
    rw [this]; linarith
  set K := 1 / Real.log 2 ^ (1 / (2 : ℝ)) with hK
  have hK2 : K ^ 2 ≤ 2 := by
    have hl := Real.log_two_gt_d9
    have hl0 : 0 < Real.log 2 := by linarith
    have e : K ^ 2 = 1 / Real.log 2 := by
      rw [hK, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
      norm_num
    rw [e, div_le_iff₀ hl0]
    linarith
  have hrsc := rademacher_rsc_condition C' hC'0 hnr hK2 rfl hη hLsq
  refine ⟨meas_exists_lasso_error_gt_le_of_moment_paper_rsc
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (r := 2) two_pos le_rfl le_rfl (p := 2) (s := 2) (k := 1) (by omega) le_rfl le_rfl
    (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := K) (Kε := 1) (by positivity) one_pos
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => lintegral_boolSign_rpow_le_three i (Fin.last 2))
    (fun _ _ => Integrable.of_finite)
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
    (Υ := 16) (fun θ _ hθ => varianceProxy_rademacher_three hn hθ) one_pos
    (kappa_rademacher_three hn) {0} (fun j hj => by fin_cases j <;> simp_all) le_rfl
    (by rw [hC'] at hrsc; exact hrsc) two_pos, ?_⟩
  have e : 3 * ((n : ℝ) * 2)⁻¹ + 1 / 2 + 3 * 2 / (n * 2) = 9 / (2 * n) + 1 / 2 := by
    field_simp
    ring
  rw [e]
  have : 9 / (2 * (n : ℝ)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end Examples

end EmpiricalProcess
