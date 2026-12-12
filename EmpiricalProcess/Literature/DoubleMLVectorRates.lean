/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVonBahrEsseen
import EmpiricalProcess.Literature.DoubleMLVectorVariance

/-!
# Double/debiased machine learning, vector parameter: the `O_P(ρ_N)` remainder of Theorem 3.1

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves the rate form of Theorem 3.1 (p. C26, displays (3.10)–(3.11)) for a vector
parameter `θ ∈ ℝ^d` and a linear score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)` (display (3.6),
p. C24), for the DML2 estimator (Definition 3.2, p. C23) and the DML1 estimator
(Definition 3.1, p. C23), along an arbitrary sequence of laws:
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) = O_P(ρ_N)` coordinatewise, with
`ψ̄ = −σ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)` and `ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N` (`dmlRate`).
Here `r_N` bounds the entries of `Pₙ ψᵃ(·; η) − J₀`, `r′_N` the `L²` distance of each score
coordinate from its value at `η₀`, and `b_N` the scaled bias `√n |Pₙ ψᵢ(·; θ₀, η)|`, uniformly
over the realization set `T_N`; `ε_N` is the optimization error. The setting (`CrossFitSample`,
`VecLinearScoreAssumptions`, `VecCLTAssumptions`) is that of the vector Theorem 3.1 in `o_P(1)`
form.

## Main statements

* `isBigOInProbability_dmlJacobianVec_sub`, `isBigOInProbability_dml2ScoreVec_sub`: the bounds
  (A.5) and (A.6) (Steps 2–3, pp. C55–C56) entry by entry, in rate form.
* `isBigOInProbability_vecJacobian_mulVec_dml2_add`: **Theorem 3.1, DML2, vector case**, in
  Jacobian form: `(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρ_N)`.
* `isBigOInProbability_sqrt_mul_dml2Vec_sub`: the same for
  `√N (θ̃ᵢ − θ₀ᵢ) + (J₀⁻¹ N^{-1/2} ∑ⱼ ψ(Wⱼ; θ₀, η₀))ᵢ`.
* `isBigOInProbability_studentized_of_vecJacobian_rate`, `isBigOInProbability_dml2Vec`,
  `isBigOInProbability_dml1Vec`: **Theorem 3.1** (3.10)–(3.11), vector case, in the paper's
  normalization `√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ⱼ ψ̄(Wⱼ) = O_P(ρ_N)`, for any `σ` with
  `σ σ′ = σ²`, for DML2 and DML1.
* `isBigOInProbability_vecJacobian_mulVec_dml1_add`: the DML1 expansion (proof p. C57,
  (A.18)–(A.22)) in rate form.
* `isBigOInProbability_dmlVarianceEstVec_sub`, `isBigOInProbability_dmlVarianceEstVec_sub_varrho`
  (and `_dml2`, `_dml1`): **Theorem 3.2**, first assertion, vector case:
  `σ̂² = σ² + O_P(ϱ_N)` entrywise, `ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N`, for any `θ̃` with
  `√N (θ̃ − θ₀) = O_P(1)`; more generally `O_P(N^{1/p − 1} + r_N + r′_N)` for every
  `1 ≤ p ≤ min(q/2, 2)`. The steps are (A.25) (`isBigOInProbability_foldMean_score_mul_sub`,
  von Bahr–Esseen), (A.26)–(A.27) (`isBigOInProbability_foldMean_estScore_diff_sq_vec`,
  `isBigOInProbability_foldMean_estScore_mul_sub`) and the inversion of `Ĵ₀`
  (`isBigOInProbability_inv_dmlJacobianVec_sub`).
* `isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate` (and `_dml2`, `_dml1`):
  **Theorem 3.2**, second assertion, rate form, for `ℓ′θ`:
  `√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} − N^{-1/2} ∑ⱼ ψ̄_ℓ(Wⱼ) = O_P(ρ_N + ϱ_N)`.
* Non-vacuity: `isBigOInProbability_dml2Vec_signLawPi`, `isBigOInProbability_dml1Vec_signLawPi`,
  `isBigOInProbability_dmlVarianceEstVec_sub_signLawPi` and
  `isBigOInProbability_studentized_dotProduct_signLawPi` (independent two-point coordinates,
  `E ψψ′ = I_d`, `σ = I`).

## Deviations from the paper

* The rate contains `√N ε_N`, as in the scalar case (`isBigOInProbability_sqrt_mul_dml2_sub`):
  the paper's `ρ_N` omits the optimization error, and its assumption `ε_N = o(δ_N N^{-1/2})`
  does not make `√N ε_N = O(ρ_N)`. For exact solutions (`ε_N = 0`) the rate is the paper's.
* `b_N` is any bound on `√n |Pₙ ψᵢ(·; θ₀, η)|` on `T_N` (`n = N/K`); the paper bounds it by
  `√n (λ_N + λ′_N)` via the Taylor argument for `I_{4,k}` (p. C56).
* Norms on `ℝ^d` are sup norms and the conditions of Assumptions 3.1–3.2 are imposed coordinate
  by coordinate (implied by the paper's norm bounds, with `c₀/√d` in place of `c₀` for the
  lower singular-value bound), as in `VecLinearScoreAssumptions`. The `o_P(1)` conditions of
  `VecLinearScoreAssumptions` (with `δₙ → 0`) are used only to place `Ĵ₀` near `J₀` and the
  pooled score near its influence term with probability tending to one; the rates themselves
  need only be nonnegative. The paper's `δ_N ≥ N^{-1/2}` is not used.
* The paper's upper bound `c₁` on the singular values of `J₀` is not used: the normalized form
  is derived from the Jacobian form with `σ⁻¹ = −A J₀`, `A = −σ⁻¹ J₀⁻¹`, `|Aᵢₗ| ≤ c₀^{-1/2}`
  (Assumption 3.2(d)), as in `tendstoInDistribution_of_vecJacobian_expansion`.
* The DML2 estimate enters, as in the `o_P(1)` form, through
  `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})‖ ≤ ε_N` whenever `Ĵ₀` is invertible (implied by (3.5)).
* Theorem 3.2: the rates are in terms of the fold size `n` internally and stated with
  `N = K n`; the paper's condition `δ_N ≥ N^{-[(1 − 2/q) ∧ 1/2]}` and Assumption 3.2(d) are not
  used for the first assertion, which needs `q > 2` and `√N (θ̃ − θ₀) = O_P(1)` (implied by
  Theorem 3.1 when `√N ε_N → 0`). The second assertion is stated for the scalar statistics
  `ℓ′θ̃` (the form used by Corollary 3.1); its remainder is `ρ_N + ϱ_N`, which up to constants is
  the paper's updated `ρ_N` (`N^{-1/2} ≤ N^{-[(1 − 2/q) ∧ 1/2]}`), plus `√N ε_N`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

/-! ### Rates -/

section RateArith

/-- The one-fold rate is at most `√K` times the pooled rate: `ρ_n(1) ≤ √K ρ_N(K)`, `N = K n`. -/
theorem dmlRate_one_le {K : ℕ} (hK : 0 < K) {r r' b ε : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hr' : ∀ n, 0 ≤ r' n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    dmlRate 1 r r' b ε n ≤ Real.sqrt K * dmlRate K r r' b ε n := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have hsK : 1 ≤ Real.sqrt K := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hK1
  have hs : (Real.sqrt n)⁻¹ = Real.sqrt K * (Real.sqrt (K * n))⁻¹ := by
    rw [Real.sqrt_mul hK'.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsn : Real.sqrt n ≤ Real.sqrt (K * n) :=
    Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold dmlRate
  simp only [Nat.cast_one, one_mul]
  rw [hs]
  have h1 := hr n; have h2 := hr' n; have h3 := hb n; have h4 := hε n
  have e1 : Real.sqrt n * ε n ≤ Real.sqrt (K * n) * ε n := mul_le_mul_of_nonneg_right hsn h4
  have e2 : 0 ≤ Real.sqrt (K * n) * ε n := mul_nonneg (Real.sqrt_nonneg _) h4
  nlinarith [mul_le_mul_of_nonneg_right hsK h1, mul_le_mul_of_nonneg_right hsK h2,
    mul_le_mul_of_nonneg_right hsK h3, mul_le_mul_of_nonneg_right hsK e2]

end RateArith

/-! ### Steps 2–3 in rate form, vector case -/

section VecFoldRates

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **The bound (A.5)**, vector case, entry `(i, l)` (Step 2 of the proof of Theorem 3.1,
p. C55): `Ĵ₀ᵢₗ − J₀ᵢₗ = O_P(n^{-1/2} + r_N)` when `|Pₙ ψᵃᵢₗ(·; η) − J₀ᵢₗ| ≤ r_N` on `T_N`. -/
theorem isBigOInProbability_dmlJacobianVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (i l : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) i l - vecJacobian P ψa η₀ n i l)
      (fun n => (Real.sqrt n)⁻¹ + r n) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have ha0 : ∀ n : ℕ, 0 ≤ (Real.sqrt n)⁻¹ + r n := fun n =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hr0 n)
  have hfold : ∀ k : Fin K, IsBigOInProbability μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w i l) - vecJacobian P ψa η₀ n i l)
      (fun n => (Real.sqrt n)⁻¹ + r n) := fun k =>
    isBigOInProbability_foldMean_sub (g := fun _ z w => ψa z w i l)
      (J := fun n => vecJacobian P ψa η₀ n i l) hS.measurable_sample hS.iIndepFun_sample
      hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
      hA.measurableSet_T (hZT k) (fun _ => hA.measurable_ψa i l)
      (fun n z hz => hA.memLp_ψa n i l z hz) (fun n z hz => hA.integral_ψa_sq_le n i l z hz)
      hr0 (fun n z hz => hr n i l z hz)
  have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall ha0) fun k _ =>
      hfold k).const_mul (Eventually.of_forall ha0) (c := fun _ => (K : ℝ)⁻¹)
      (C := |(K : ℝ)⁻¹|) fun _ => le_rfl
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  simp only [dmlJacobianVec]
  exact inv_mul_sum_sub_const hK0 _ _

/-- **The bound (A.6)**, vector case, coordinate `i` (Step 3 of the proof of Theorem 3.1,
pp. C55–C56), scaled by `√N`:
`√N K⁻¹ ∑ₖ E_{n,k} ψᵢ(W; θ₀, η̂_{0,k}) − K^{-1/2} ∑ₖ 𝔾_{n,k} ψᵢ(·; θ₀, η₀)
  = O_P(r′_N + n^{-1/2} + b_N)`
when `Pₙ (ψᵢ(·; θ₀, η) − ψᵢ(·; θ₀, η₀))² ≤ r′_N²` and `√n |Pₙ ψᵢ(·; θ₀, η)| ≤ b_N` on `T_N`. -/
theorem isBigOInProbability_dml2ScoreVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r' b : ℕ → ℝ}
    (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θ₀ n) i -
      (Real.sqrt K)⁻¹ * ∑ k, empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
        (foldSample (fun j => X n j ω) k)) (fun n => (r' n + (Real.sqrt n)⁻¹) + b n) := by
  have hs0 : ∀ n : ℕ, 0 ≤ (r' n + (Real.sqrt n)⁻¹) + b n := fun n =>
    add_nonneg (add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _))) (hb0 n)
  have hfold : ∀ k : Fin K, IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n *
      foldMean (fun j => X n j ω) k (fun w => vecScore ψa ψb (θ₀ n) (Z n k ω) w i) -
      empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
        (foldSample (fun j => X n j ω) k)) (fun n => (r' n + (Real.sqrt n)⁻¹) + b n) :=
    fun k => isBigOInProbability_sqrt_mul_foldMean_sub_empProc
      (g := fun n z w => vecScore ψa ψb (θ₀ n) z w i) hS.measurable_sample hS.iIndepFun_sample
      hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
      hA.measurableSet_T (hZT k) (fun n => hA.measurable_score_uncurry (θ₀ n) i) hA.mem_T
      (fun n z hz => hA.memLp_score n i z hz) (fun n => hA.integral_score n i)
      (v := fun n => r' n + (Real.sqrt n)⁻¹)
      (fun n => add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _)))
      (by
        filter_upwards [eventually_ne_atTop 0] with n hn
        have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        have := hr'0 n
        positivity)
      (fun n z hz => (hr' n i z hz).trans (pow_le_pow_left₀ (hr'0 n)
        (le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))) 2)) hb0
      (fun n z hz => hb n i z hz)
  have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall hs0) fun k _ =>
      hfold k).const_mul (Eventually.of_forall hs0) (c := fun _ => (Real.sqrt K)⁻¹)
      (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  simp only [dml2ScoreVec]
  rw [sqrt_mul_mul_inv_mul hK, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]

end VecFoldRates

/-! ### Theorem 3.1 with the `O_P(ρ_N)` remainder, vector case -/

section Theorem31VecRate

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Theorem 3.1, DML2 case, vector parameter, with the `O_P(ρ_N)` remainder** (p. C26,
(3.10)–(3.11); proof pp. C53–C56), Jacobian form, coordinate `i`: along an arbitrary sequence
of laws, under the cross-fitting scheme, `VecLinearScoreAssumptions`,
`Pr(η̂_{0,k} ∉ T_N) → 0` and the rate bounds on `T_N`
`|Pₙ ψᵃᵢₗ(·; η) − J₀ᵢₗ| ≤ r_N`, `Pₙ (ψᵢ(·; θ₀, η) − ψᵢ(·; θ₀, η₀))² ≤ r′_N²`,
`√n |Pₙ ψᵢ(·; θ₀, η)| ≤ b_N`, every `θ̃` with `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})‖ ≤ ε_N`
whenever `Ĵ₀` is invertible (implied by the DML2 definition (3.5)) satisfies
`(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρ_N)`,
`ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N` (`dmlRate`). Writing `Ĵ₀ = J₀ + E`, the proof
uses `J₀ D + L = U − (S − L) − E D` with `D = √N (θ̃ − θ₀)`, `U`, `S` the scaled pooled score at
`θ̃` and `θ₀`, and `(c₀/2) ‖D‖ ≤ ‖U‖ + ‖S‖` on an event of probability tending to one; the
term `E D` is `O_P(√N ε_N + n^{-1/2} + r_N)` because `E → 0` and `S = O_P(1)`. -/
theorem isBigOInProbability_vecJacobian_mulVec_dml2_add (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsUnit (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω)) →
      ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤ ε n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i)
      (dmlRate K r r' b ε) := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Jh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) with hJh
  set Sv : ℕ → Ω → Fin d → ℝ := fun n ω =>
    Real.sqrt (K * n) • dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θ₀ n) with hSv
  set Uv : ℕ → Ω → Fin d → ℝ := fun n ω =>
    Real.sqrt (K * n) • dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hUv
  set Lv : ℕ → Ω → Fin d → ℝ := fun n ω i => (Real.sqrt K)⁻¹ * ∑ k,
    empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
      (foldSample (fun j => X n j ω) k) with hLv
  set Dv : ℕ → Ω → Fin d → ℝ := fun n ω => Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
  set a : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹ + r n with hadef
  set s : ℕ → ℝ := fun n => (r' n + (Real.sqrt n)⁻¹) + b n with hsdef
  set u : ℕ → ℝ := fun n => Real.sqrt (K * n) * ε n with hudef
  have ha0 : ∀ n, 0 ≤ a n := fun n => add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hr0 n)
  have hs0 : ∀ n, 0 ≤ s n := fun n =>
    add_nonneg (add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _))) (hb0 n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => mul_nonneg (Real.sqrt_nonneg _) (hε0 n)
  have hJconv : ∀ i l, TendstoInMeasure μ (fun n ω => Jh n ω i l - J n i l) atTop 0 :=
    tendstoInMeasure_dmlJacobianVec_sub hK hS hA hZT
  have hJO : ∀ i l, IsBigOInProbability μ (fun n ω => Jh n ω i l - J n i l) a :=
    isBigOInProbability_dmlJacobianVec_sub hK hS hA hZT hr0 hr
  have hSLO : ∀ i, IsBigOInProbability μ (fun n ω => Sv n ω i - Lv n ω i) s :=
    isBigOInProbability_dml2ScoreVec_sub hK hS hA hZT hr'0 hb0 hr' hb
  have hSL : ∀ i, TendstoInMeasure μ (fun n ω => Sv n ω i - Lv n ω i) atTop 0 :=
    tendstoInMeasure_dml2ScoreVec_sub hK hS hA hZT
  have hL : ∀ i, IsBoundedInProbability μ (fun n ω => Lv n ω i) := fun i =>
    (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_empProc_fold hS.measurable_sample hS.iIndepFun_sample
        hS.map_sample k (fun n => hA.memLp_score n i _ (hA.mem_T n))
        (fun n => hA.integral_score_sq_le n i)).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have hSb : ∀ i, IsBoundedInProbability μ (fun n ω => Sv n ω i) := fun i => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure (hSL i)).add (hL i)
    simpa using h
  have hid : ∀ n ω, Jh n ω *ᵥ Dv n ω = Uv n ω - Sv n ω := fun n ω => by
    simp only [hDv, hUv, hSv, hJh]
    rw [mulVec_smul, ← smul_sub, dml2ScoreVec_sub]
  set a₀ : ℝ := c₀ / (2 * (d + 1)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set G : ℕ → Set Ω := fun n => {ω | ∀ i l, |Jh n ω i l - J n i l| < a₀} with hG
  have hGc : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ p : Fin d × Fin d,
        μ {ω | a₀ ≤ |Jh n ω p.1 p.2 - J n p.1 p.2|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (p : Fin d × Fin d) _ =>
        (tendstoInMeasure_zero_iff_abs.1 (hJconv p.1 p.2)) a₀ ha₀0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le μ _)
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, l, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨(i, l), h⟩
  have hlow : ∀ n, ∀ ω ∈ G n, ∀ v, c₀ / 2 * ‖v‖ ≤ ‖Jh n ω *ᵥ v‖ := fun n ω hω v =>
    le_norm_mulVec_of_abs_sub_le hc₀ (hA.jacobian_lower n) (fun i l => (hω i l).le) v
  have hU : ∀ i, IsBigOInProbability μ (fun n ω => Uv n ω i) u := fun i => by
    refine IsBigOInProbability.of_abs_le_mul_on hGc (C := 1)
      (Eventually.of_forall fun n ω hω => ?_)
    have hunit := isUnit_of_le_norm_mulVec (half_pos hc₀) (hlow n ω hω)
    have hle := hθ n ω hunit
    have hi : |dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) i| ≤
        ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        (dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)) i
    simp only [hUv, Pi.smul_apply, smul_eq_mul, hudef, one_mul]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hi.trans hle) (Real.sqrt_nonneg _)
  -- the dominating variable
  set Y : ℕ → Ω → ℝ := fun n ω => (|Uv n ω i| + |Sv n ω i - Lv n ω i|) +
    2 * d / c₀ * ∑ p : Fin d × Fin d, ∑ j : Fin d,
      (|Jh n ω p.1 p.2 - J n p.1 p.2| * |Uv n ω j| +
        |Sv n ω j| * |Jh n ω p.1 p.2 - J n p.1 p.2|) with hYdef
  have hY : IsBigOInProbability μ Y (fun n => (u n + s n) + (u n + a n)) := by
    have hua0 : ∀ n, 0 ≤ u n + a n := fun n => add_nonneg (hu0 n) (ha0 n)
    refine IsBigOInProbability.add (Eventually.of_forall fun n => add_nonneg (hu0 n) (hs0 n))
      (Eventually.of_forall hua0) ((hU i).abs.add (Eventually.of_forall hu0)
        (Eventually.of_forall hs0) (hSLO i).abs) ?_
    refine IsBigOInProbability.const_mul ?_ (Eventually.of_forall hua0)
      (c := fun _ => 2 * d / c₀) (C := |2 * d / c₀|) fun _ => le_rfl
    refine IsBigOInProbability.sum _ (Eventually.of_forall hua0) fun p _ => ?_
    refine IsBigOInProbability.sum _ (Eventually.of_forall hua0) fun j _ => ?_
    refine IsBigOInProbability.add (Eventually.of_forall hu0) (Eventually.of_forall ha0) ?_ ?_
    · exact IsBigOInProbability.mul_of_isBoundedInProbability
        (IsBoundedInProbability.abs (IsBoundedInProbability.of_tendstoInMeasure
          (hJconv p.1 p.2))) (hU j).abs (Eventually.of_forall hu0)
    · exact IsBigOInProbability.mul_of_isBoundedInProbability
        (IsBoundedInProbability.abs (hSb j)) (hJO p.1 p.2).abs (Eventually.of_forall ha0)
  have hfin : IsBigOInProbability μ (fun (n : ℕ) ω =>
      (J n *ᵥ Dv n ω) i + (Real.sqrt (K * n))⁻¹ *
        ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i)
      (fun n => (u n + s n) + (u n + a n)) := by
    refine hY.of_abs_le_on hGc (Eventually.of_forall fun n ω hω => ?_)
    have hLeq : Lv n ω i = (Real.sqrt (K * n))⁻¹ *
        ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i :=
      sum_empProc_foldSample_eq (P n) (hA.integral_score n i) (fun j => X n j ω)
    rw [← hLeq]
    obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) (Fin d) ℝ, E = Jh n ω - J n := ⟨_, rfl⟩
    have hEij : ∀ i l, E i l = Jh n ω i l - J n i l := fun i l => by rw [hE]; rfl
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ p : Fin d × Fin d, |E p.1 p.2| := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun p _ => abs_nonneg _
    have hEM : ∀ i l, |E i l| ≤ M := fun i l => hM ▸
      Finset.single_le_sum (f := fun p : Fin d × Fin d => |E p.1 p.2|)
        (fun p _ => abs_nonneg _) (Finset.mem_univ (i, l))
    have hED := norm_mulVec_le_of_abs_le hM0 hEM (Dv n ω)
    have h1 := hlow n ω hω (Dv n ω)
    rw [hid] at h1
    have h2 : ‖Uv n ω - Sv n ω‖ ≤ ‖Uv n ω‖ + ‖Sv n ω‖ := norm_sub_le _ _
    have hU1 := norm_le_sum_abs (Uv n ω)
    have hS1 := norm_le_sum_abs (Sv n ω)
    have hD : ‖Dv n ω‖ ≤ 2 / c₀ * (∑ j, |Uv n ω j| + ∑ j, |Sv n ω j|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      nlinarith
    have hEDi : |(E *ᵥ Dv n ω) i| ≤ ‖E *ᵥ Dv n ω‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (E *ᵥ Dv n ω) i
    have hexp : (J n *ᵥ Dv n ω) i + Lv n ω i =
        Uv n ω i - (Sv n ω i - Lv n ω i) - (E *ᵥ Dv n ω) i := by
      have h4 := congrFun (hid n ω) i
      have h5 : E *ᵥ Dv n ω = Jh n ω *ᵥ Dv n ω - J n *ᵥ Dv n ω := by
        rw [hE, sub_mulVec]
      rw [h5, Pi.sub_apply, h4, Pi.sub_apply]
      ring
    have hprod : M * (∑ j, |Uv n ω j| + ∑ j, |Sv n ω j|) = ∑ p : Fin d × Fin d, ∑ j : Fin d,
        (|Jh n ω p.1 p.2 - J n p.1 p.2| * |Uv n ω j| +
          |Sv n ω j| * |Jh n ω p.1 p.2 - J n p.1 p.2|) := by
      rw [mul_add, hM, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hEij]; ring
    have hY0 : 0 ≤ Y n ω := by
      simp only [hYdef]
      have : 0 ≤ ∑ p : Fin d × Fin d, ∑ j : Fin d,
          (|Jh n ω p.1 p.2 - J n p.1 p.2| * |Uv n ω j| +
            |Sv n ω j| * |Jh n ω p.1 p.2 - J n p.1 p.2|) :=
        Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => by positivity
      positivity
    rw [abs_of_nonneg hY0, hexp]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hkey : ‖E *ᵥ Dv n ω‖ ≤ 2 * d / c₀ * (M * (∑ j, |Uv n ω j| + ∑ j, |Sv n ω j|)) := by
      calc ‖E *ᵥ Dv n ω‖ ≤ d * M * ‖Dv n ω‖ := hED
        _ ≤ d * M * (2 / c₀ * (∑ j, |Uv n ω j| + ∑ j, |Sv n ω j|)) :=
            mul_le_mul_of_nonneg_left hD (mul_nonneg hd0 hM0)
        _ = 2 * d / c₀ * (M * (∑ j, |Uv n ω j| + ∑ j, |Sv n ω j|)) := by ring
    rw [hprod] at hkey
    show |Uv n ω i - (Sv n ω i - Lv n ω i) - (E *ᵥ Dv n ω) i| ≤
      (|Uv n ω i| + |Sv n ω i - Lv n ω i|) + 2 * d / c₀ * ∑ p : Fin d × Fin d, ∑ j : Fin d,
        (|Jh n ω p.1 p.2 - J n p.1 p.2| * |Uv n ω j| +
          |Sv n ω j| * |Jh n ω p.1 p.2 - J n p.1 p.2|)
    calc |Uv n ω i - (Sv n ω i - Lv n ω i) - (E *ᵥ Dv n ω) i|
        ≤ |Uv n ω i| + |Sv n ω i - Lv n ω i| + |(E *ᵥ Dv n ω) i| := by
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by linarith
  have hρ : ∀ n, 0 ≤ u n + s n + a n := fun n => add_nonneg (add_nonneg (hu0 n) (hs0 n)) (ha0 n)
  refine (hfin.mono (Eventually.of_forall fun n => add_nonneg (add_nonneg (hu0 n) (hs0 n))
      (add_nonneg (hu0 n) (ha0 n))) (C := 2)
      (Eventually.of_forall fun n => by linarith [hu0 n, hs0 n, ha0 n])).mono
    (Eventually.of_forall hρ) (C := 2 * Real.sqrt K + 1)
    (Eventually.of_forall fun n => rate_le_dmlRate hK hr0 hr'0 hb0 hε0 n)

/-- **Theorem 3.1, DML2 case, vector parameter, with the `O_P(ρ_N)` remainder**, in the form
`√N (θ̃ᵢ − θ₀ᵢ) + (J₀⁻¹ N^{-1/2} ∑ⱼ ψ(Wⱼ; θ₀, η₀))ᵢ = O_P(ρ_N)`, under the hypotheses of
`isBigOInProbability_vecJacobian_mulVec_dml2_add`. -/
theorem isBigOInProbability_sqrt_mul_dml2Vec_sub (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsUnit (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω)) →
      ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤ ε n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω i - θ₀ n i) +
      ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ fun l =>
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) i)
      (dmlRate K r r' b ε) := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Dv : ℕ → Ω → Fin d → ℝ := fun n ω => Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
  set Lv : ℕ → Ω → Fin d → ℝ := fun n ω l =>
    (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l with hLv
  set w : ℕ → Ω → Fin d → ℝ := fun n ω => J n *ᵥ Dv n ω + Lv n ω with hw
  have hρ0 := dmlRate_nonneg (K := K) hr0 hr'0 hb0 hε0
  have hwc : ∀ i, IsBigOInProbability μ (fun n ω => w n ω i) (dmlRate K r r' b ε) :=
    isBigOInProbability_vecJacobian_mulVec_dml2_add hK hS hA hZT hr0 hr'0 hb0 hr hr' hb hε0 hθ
  have hY : IsBigOInProbability μ (fun n ω => c₀⁻¹ * ∑ i, |w n ω i|) (dmlRate K r r' b ε) :=
    (IsBigOInProbability.sum _ (Eventually.of_forall hρ0) fun i _ => (hwc i).abs).const_mul
      (Eventually.of_forall hρ0) (c := fun _ => c₀⁻¹) (C := |c₀⁻¹|) fun _ => le_rfl
  refine hY.of_abs_le_on (A := fun _ => Set.univ) (by simp)
    (Eventually.of_forall fun n ω _ => ?_)
  have hdet : IsUnit (J n).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc₀ (hA.jacobian_lower n))
  have heq : (J n)⁻¹ *ᵥ w n ω = Dv n ω + (J n)⁻¹ *ᵥ Lv n ω := by
    rw [hw, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have htgt : Real.sqrt (K * n) * (θh n ω i - θ₀ n i) + ((J n)⁻¹ *ᵥ Lv n ω) i =
      ((J n)⁻¹ *ᵥ w n ω) i := by
    rw [heq]; rfl
  have hnorm : c₀ * ‖(J n)⁻¹ *ᵥ w n ω‖ ≤ ‖w n ω‖ := by
    have h := hA.jacobian_lower n ((J n)⁻¹ *ᵥ w n ω)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h
  have hi : |((J n)⁻¹ *ᵥ w n ω) i| ≤ ‖(J n)⁻¹ *ᵥ w n ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ((J n)⁻¹ *ᵥ w n ω) i
  show |Real.sqrt (K * n) * (θh n ω i - θ₀ n i) + ((J n)⁻¹ *ᵥ Lv n ω) i| ≤ _
  rw [htgt]
  refine le_trans ?_ (le_abs_self _)
  refine hi.trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
  exact hnorm.trans (norm_le_sum_abs _)

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)] in
/-- **From the Jacobian form to the paper's normalization, rate form** (Theorem 3.1, (3.10),
p. C26): under `VecCLTAssumptions`, if `(J₀ √N (θ̃ − θ₀))ₗ + N^{-1/2} ∑ⱼ ψₗ(Wⱼ; θ₀, η₀) = O_P(ρₙ)`
for every `l`, then for any `σₙ` with `σₙ σₙ′ = σ²ₙ`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρₙ)` with `ψ̄ = −σₙ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`, the
paper's influence function. The bound `|(σ⁻¹ J₀⁻¹)ᵢₗ| ≤ c₀^{-1/2}` comes from Assumption 3.2(d)
alone. -/
theorem isBigOInProbability_studentized_of_vecJacobian_rate
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) {θh : ℕ → Ω → Fin d → ℝ} {ρ : ℕ → ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n)
    (hw : ∀ l, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) ρ)
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (vecJacobian P ψa η₀ n)⁻¹)) *ᵥ
          vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) i) ρ := by
  set J := vecJacobian P ψa η₀ with hJ
  set A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => -((σ n)⁻¹ * (J n)⁻¹) with hAdef
  have hAΩ : ∀ n, A n * vecScoreCov P ψa ψb θ₀ η₀ n * (A n)ᵀ = 1 := fun n =>
    hA.mul_vecScoreCov_mul_transpose_eq_one (hσ n)
  have hAb : ∀ n i l, |A n i l| ≤ (Real.sqrt c₀)⁻¹ := fun n i l =>
    abs_apply_le_of_mul_mul_transpose_eq_one hA.c₀_pos (hAΩ n) (hA.variance_lower n) i l
  have hAJ : ∀ n, A n * J n = -(σ n)⁻¹ := fun n => by
    have hdet : IsUnit (J n).det := (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    rw [hAdef, neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hsum : IsBigOInProbability μ (fun (n : ℕ) ω => ∑ l, -A n i l *
      ((J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l)) ρ :=
    IsBigOInProbability.sum _ (Eventually.of_forall hρ0) fun l _ =>
      (hw l).const_mul (Eventually.of_forall hρ0) (c := fun n => -A n i l)
        (C := (Real.sqrt c₀)⁻¹) fun n => by rw [abs_neg]; exact hAb n i l
  refine hsum.congr_left (Eventually.of_forall fun n ω => ?_)
  set D : Fin d → ℝ := Real.sqrt (K * n) • (θh n ω - θ₀ n) with hD
  set L : Fin d → ℝ := (Real.sqrt (K * n))⁻¹ •
    ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) with hL
  have hvec : (σ n)⁻¹ *ᵥ D - A n *ᵥ L = -(A n *ᵥ (J n *ᵥ D + L)) := by
    rw [mulVec_add, mulVec_mulVec, hAJ n]
    simp only [hAdef, neg_mulVec, neg_neg, neg_add_rev, sub_eq_add_neg]
    abel
  have hlhs : ∑ l, -A n i l * ((J n *ᵥ D) l +
      (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
      (-(A n *ᵥ (J n *ᵥ D + L))) i := by
    simp only [Pi.neg_apply, mulVec, dotProduct, Pi.add_apply, hL, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hlhs, ← hvec]
  have e1 : ((σ n)⁻¹ *ᵥ D) i = Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i := by
    rw [hD, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have e2 : (A n *ᵥ L) i = (Real.sqrt (K * n))⁻¹ *
      ∑ j, (A n *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) i := by
    rw [hL, mulVec_smul, mulVec_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Pi.sub_apply, e1, e2]

/-- **Theorem 3.1, DML2 case, vector parameter, with the `O_P(ρ_N)` remainder** (p. C26,
(3.10)–(3.11)), in the paper's normalization: under the cross-fitting scheme,
`VecCLTAssumptions`, `Pr(η̂_{0,k} ∉ T_N) → 0` and the rate bounds of
`isBigOInProbability_vecJacobian_mulVec_dml2_add`, every vector DML2 estimate `θ̃`
(Definition 3.2, (3.5), sup norm) satisfies, for any `σₙ` with `σₙ σₙ′ = σ²ₙ`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρ_N)`, `ψ̄ = −σₙ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`,
`ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N`. -/
theorem isBigOInProbability_dml2Vec (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (vecJacobian P ψa η₀ n)⁻¹)) *ᵥ
          vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) i) (dmlRate K r r' b ε) :=
  isBigOInProbability_studentized_of_vecJacobian_rate hA (dmlRate_nonneg hr0 hr'0 hb0 hε0)
    (fun l => isBigOInProbability_vecJacobian_mulVec_dml2_add hK hS hA.toVecLinearScoreAssumptions
      hZT hr0 hr'0 hb0 hr hr' hb hε0 (fun n ω hu => (hθ n ω).norm_le hu) l) hσ i

/-- **Theorem 3.1, DML1 case, vector parameter, with the `O_P(ρ_N)` remainder** (p. C26,
(3.10)–(3.11); proof p. C57, (A.18)–(A.22)), Jacobian form, coordinate `i`: under the
hypotheses of `isBigOInProbability_vecJacobian_mulVec_dml2_add`, if `θ̌ₖ` are vector DML1 fold
estimates and `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, then
`(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρ_N)`. The proof applies the DML2 rate to
each fold (a one-fold cross-fitting sample, with rate `ρ_n(1) ≤ √K ρ_N`) and averages. -/
theorem isBigOInProbability_vecJacobian_mulVec_dml1_add (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i)
      (dmlRate K r r' b ε) := by
  have h10 := dmlRate_nonneg (K := 1) hr0 hr'0 hb0 hε0
  have hfold : ∀ k : Fin K, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt ((1 : ℕ) * n) • (θc n ω k - θ₀ n))) i +
        (Real.sqrt ((1 : ℕ) * n))⁻¹ *
          ∑ j : Fin 1 × Fin n, vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, j.2) ω) i)
      (dmlRate 1 r r' b ε) :=
    fun k => isBigOInProbability_vecJacobian_mulVec_dml2_add one_pos (hS.restrictFold k) hA
      (fun _ => hZT k) hr0 hr'0 hb0 hr hr' hb hε0 (fun n ω hu =>
        ((hθ n ω).isDML2EstimateVec_restrictFold k).norm_le hu) i
  have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall h10) fun k _ =>
    hfold k).const_mul (Eventually.of_forall h10) (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  refine (h.congr_left (Eventually.of_forall fun n ω => ?_)).mono (Eventually.of_forall h10)
    (C := Real.sqrt K) (Eventually.of_forall fun n => dmlRate_one_le hK hr0 hr'0 hb0 hε0 n)
  have hone : ∀ (k : Fin K), ∑ j : Fin 1 × Fin n,
      vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, j.2) ω) i =
      ∑ i' : Fin n, vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, i') ω) i := fun k => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_mul, hone]
  exact inv_sqrt_mul_sum_fold_eq hK n _ (θc n ω) (θ₀ n)
    (fun j => vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) i

/-- **Theorem 3.1, DML1 case, vector parameter, with the `O_P(ρ_N)` remainder** (p. C26,
(3.10)–(3.11)), in the paper's normalization: under the hypotheses of
`isBigOInProbability_dml2Vec` with vector DML1 fold estimates `θ̌ₖ` and `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρ_N)`. -/
theorem isBigOInProbability_dml1Vec (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (vecJacobian P ψa η₀ n)⁻¹)) *ᵥ
          vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) i) (dmlRate K r r' b ε) :=
  isBigOInProbability_studentized_of_vecJacobian_rate hA (dmlRate_nonneg hr0 hr'0 hb0 hε0)
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (fun l => isBigOInProbability_vecJacobian_mulVec_dml1_add hK hS hA.toVecLinearScoreAssumptions
      hZT hr0 hr'0 hb0 hr hr' hb hε0 hθ l) hσ i

end Theorem31VecRate

/-! ### Rules for rates -/

section RateRules

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Square roots of nonnegative rates: `Xₙ = O_P(vₙ)` gives `√Xₙ = O_P(√vₙ)`. -/
theorem IsBigOInProbability.sqrt {X : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hX : IsBigOInProbability μ X v) (hv : ∀ᶠ n in atTop, 0 ≤ v n) :
    IsBigOInProbability μ (fun n ω => Real.sqrt (X n ω)) (fun n => Real.sqrt (v n)) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨Real.sqrt (max M 0), ?_⟩
  filter_upwards [hM, hv] with n hn hvn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (le_max_right _ _)] at hω
  have h1 : max M 0 * v n < X n ω :=
    (Real.sqrt_lt_sqrt_iff (mul_nonneg (le_max_right _ _) hvn)).1 hω
  calc M * v n ≤ max M 0 * v n := mul_le_mul_of_nonneg_right (le_max_left _ _) hvn
    _ < X n ω := h1
    _ ≤ |X n ω| := le_abs_self _

/-- **The plug-in step for products of three factors, rate form**: if `Aₙ − aₙ = O_P(αₙ)`,
`Bₙ − bₙ = O_P(βₙ)`, `Cₙ − cₙ = O_P(γₙ)`, the deterministic `aₙ, bₙ` are bounded and `Bₙ, Cₙ`
are bounded in probability, then `Aₙ Bₙ Cₙ − aₙ bₙ cₙ = O_P(αₙ + βₙ + γₙ)`. -/
theorem isBigOInProbability_mul_mul_sub {A B C : ℕ → Ω → ℝ} {a b c : ℕ → ℝ} {Ma Mb : ℝ}
    (ha : ∀ n, |a n| ≤ Ma) (hb : ∀ n, |b n| ≤ Mb)
    (hBb : IsBoundedInProbability μ B) (hCb : IsBoundedInProbability μ C)
    {α β γ : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hγ : ∀ n, 0 ≤ γ n)
    (hA : IsBigOInProbability μ (fun n ω => A n ω - a n) α)
    (hB : IsBigOInProbability μ (fun n ω => B n ω - b n) β)
    (hC : IsBigOInProbability μ (fun n ω => C n ω - c n) γ) :
    IsBigOInProbability μ (fun n ω => A n ω * B n ω * C n ω - a n * b n * c n)
      (fun n => α n + β n + γ n) := by
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans (ha 0)
  have t1 : IsBigOInProbability μ (fun n ω => C n ω * (B n ω * (A n ω - a n))) α :=
    IsBigOInProbability.mul_of_isBoundedInProbability hCb
      (IsBigOInProbability.mul_of_isBoundedInProbability hBb hA (Eventually.of_forall hα))
      (Eventually.of_forall hα)
  have t2 : IsBigOInProbability μ (fun n ω => a n * (C n ω * (B n ω - b n))) β :=
    (IsBigOInProbability.mul_of_isBoundedInProbability hCb hB
      (Eventually.of_forall hβ)).const_mul (Eventually.of_forall hβ) ha
  have t3 : IsBigOInProbability μ (fun n ω => (a n * b n) * (C n ω - c n)) γ :=
    hC.const_mul (Eventually.of_forall hγ) (C := Ma * Mb) fun n => by
      rw [abs_mul]; exact mul_le_mul (ha n) (hb n) (abs_nonneg _) hMa
  refine ((t1.add (Eventually.of_forall hα) (Eventually.of_forall hβ) t2).add
    (Eventually.of_forall fun n => add_nonneg (hα n) (hβ n)) (Eventually.of_forall hγ)
    t3).congr_left (Eventually.of_forall fun n ω => ?_)
  ring

omit [MeasurableSpace Ω] in
/-- `|x − c|^p ≤ 4 (1 + |x|^s + |c|^s)` for `1 ≤ p ≤ 2`, `p ≤ s`. -/
theorem abs_sub_rpow_le_four_mul {p s : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hps : p ≤ s)
    (x c : ℝ) : |x - c| ^ p ≤ 4 * (1 + |x| ^ s + |c| ^ s) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = max |x| |c| := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_max_of_le_left (abs_nonneg _)
  have h1 : |x - c| ≤ 2 * m := by
    have := abs_sub x c
    have := hm ▸ le_max_left |x| |c|
    have := hm ▸ le_max_right |x| |c|
    linarith
  have h2 : |x - c| ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0
  have h3 : (2 * m) ^ p = 2 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm0
  have h4 : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by norm_num
  have h5 : m ^ p ≤ 1 + m ^ s := by
    rcases le_or_gt m 1 with hm1 | hm1
    · have := Real.rpow_le_one hm0 hm1 hp0
      have := Real.rpow_nonneg hm0 s
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hm1.le hps
      linarith
  have h6 : m ^ s ≤ |x| ^ s + |c| ^ s := by
    rcases le_total |x| |c| with h | h
    · rw [hm, max_eq_right h]; have := Real.rpow_nonneg (abs_nonneg x) s; linarith
    · rw [hm, max_eq_left h]; have := Real.rpow_nonneg (abs_nonneg c) s; linarith
  have h7 : 0 ≤ m ^ p := Real.rpow_nonneg hm0 _
  calc |x - c| ^ p ≤ 2 ^ p * m ^ p := h3 ▸ h2
    _ ≤ 4 * m ^ p := mul_le_mul_of_nonneg_right h4 h7
    _ ≤ 4 * (1 + |x| ^ s + |c| ^ s) := by linarith

omit [MeasurableSpace Ω] in
/-- `|x|^p ≤ 1 + |x|^s` for `0 ≤ p ≤ s`. -/
theorem abs_rpow_le_one_add_abs_rpow {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s) (x : ℝ) :
    |x| ^ p ≤ 1 + |x| ^ s := by
  rcases le_or_gt |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hp
    have := Real.rpow_nonneg (abs_nonneg x) s
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hps
    linarith

omit [MeasurableSpace Ω] in
/-- `(√n)⁻¹ ≤ n^{1/p − 1}` for `n ≥ 1` and `0 < p ≤ 2`. -/
theorem inv_sqrt_natCast_le_rpow {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) {n : ℕ} (hn : n ≠ 0) :
    (Real.sqrt n)⁻¹ ≤ (n : ℝ) ^ (1 / p - 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp hp2
  linarith

/-- **Studentization, rate form**: if `Dₙ = O_P(1)`, `Dₙ − Gₙ = O_P(ρₙ)`, `vₙ ≥ c > 0` and
`Vₙ − vₙ` tends to `0` in probability with `Vₙ − vₙ = O_P(ϱₙ)`, then
`Dₙ / Vₙ^{1/2} − Gₙ / vₙ^{1/2} = O_P(ρₙ + ϱₙ)`. -/
theorem isBigOInProbability_div_sqrt_sub_div_sqrt {D G V : ℕ → Ω → ℝ} {v ρ ϱ : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : ∀ n, c ≤ v n) (hρ : ∀ n, 0 ≤ ρ n) (hϱ : ∀ n, 0 ≤ ϱ n)
    (hD : IsBoundedInProbability μ D)
    (hDG : IsBigOInProbability μ (fun n ω => D n ω - G n ω) ρ)
    (hV0 : TendstoInMeasure μ (fun n ω => V n ω - v n) atTop 0)
    (hV : IsBigOInProbability μ (fun n ω => V n ω - v n) ϱ) :
    IsBigOInProbability μ (fun n ω => D n ω / Real.sqrt (V n ω) - G n ω / Real.sqrt (v n))
      (fun n => ρ n + ϱ n) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (c / 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.sqrt_pos.2 hc
  have hw0 : 0 < w := hw ▸ Real.sqrt_pos.2 (half_pos hc)
  have huu : u * u = c := hu ▸ Real.mul_self_sqrt hc.le
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (c * w)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hY : IsBigOInProbability μ (fun n ω => u⁻¹ * |D n ω - G n ω| +
      κ * (|D n ω| * |V n ω - v n|)) (fun n => ρ n + ϱ n) :=
    (hDG.abs.const_mul (Eventually.of_forall hρ) (c := fun _ => u⁻¹)
      (C := |u⁻¹|) fun _ => le_rfl).add (Eventually.of_forall hρ)
      (Eventually.of_forall hϱ)
      ((IsBigOInProbability.mul_of_isBoundedInProbability (IsBoundedInProbability.abs hD)
        hV.abs (Eventually.of_forall hϱ)).const_mul (Eventually.of_forall hϱ)
        (c := fun _ => κ) (C := |κ|) fun _ => le_rfl)
  refine hY.of_abs_le_on (A := fun n => {ω | |V n ω - v n| < c / 2})
    (tendsto_measure_compl_abs_lt hV0 (half_pos hc)) (Eventually.of_forall fun n ω hω => ?_)
  have hω' : |V n ω - v n| < c / 2 := hω
  have hvn := hv n
  have hVlow : c / 2 ≤ V n ω := by have := (abs_lt.1 hω').1; linarith
  have ht : u ≤ Real.sqrt (v n) := hu ▸ Real.sqrt_le_sqrt hvn
  have hs : w ≤ Real.sqrt (V n ω) := hw ▸ Real.sqrt_le_sqrt hVlow
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.sqrt (V n ω) := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = Real.sqrt (v n) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = V n ω := by rw [hs']; exact Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = v n := by rw [ht']; exact Real.sq_sqrt (by linarith)
  rw [← hs'] at hs ⊢
  rw [← ht'] at ht ⊢
  have hs0 : 0 < s := hw0.trans_le hs
  have ht0 : 0 < t := hu0.trans_le ht
  have h1 : |t - s| * (t + s) = |V n ω - v n| := by
    have e : |t - s| * (t + s) = |(t - s) * (t + s)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < t + s)]
    rw [e, show (t - s) * (t + s) = t ^ 2 - s ^ 2 by ring, ht2, hs2, abs_sub_comm]
  have h2 : |t - s| ≤ |V n ω - v n| / u := by
    rw [le_div_iff₀ hu0, ← h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |1 / s - 1 / t| = |t - s| / (s * t) := by
    rw [div_sub_div _ _ hs0.ne' ht0.ne', abs_div, abs_of_pos (by positivity : 0 < s * t)]
    congr 1
    ring_nf
  have h4 : w * u ≤ s * t := mul_le_mul hs ht hu0.le hs0.le
  have h5 : |1 / s - 1 / t| ≤ κ * |V n ω - v n| := by
    rw [h3, div_le_iff₀ (by positivity)]
    have e : κ * |V n ω - v n| * (s * t) ≥ κ * |V n ω - v n| * (w * u) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e2 : κ * |V n ω - v n| * (w * u) = |V n ω - v n| / u := by
      rw [hκ, ← huu]
      field_simp
    linarith
  have hsplit : D n ω / s - G n ω / t = (D n ω - G n ω) * (1 / t) + D n ω * (1 / s - 1 / t) := by
    ring
  have hY0 : 0 ≤ u⁻¹ * |D n ω - G n ω| + κ * (|D n ω| * |V n ω - v n|) := by
    positivity
  rw [abs_of_nonneg hY0, hsplit]
  calc |(D n ω - G n ω) * (1 / t) + D n ω * (1 / s - 1 / t)|
      ≤ |D n ω - G n ω| * (1 / t) + |D n ω| * |1 / s - 1 / t| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / t)]
    _ ≤ |D n ω - G n ω| * u⁻¹ + |D n ω| * (κ * |V n ω - v n|) := by
        gcongr
        rw [one_div]
        exact inv_anti₀ hu0 ht
    _ = _ := by ring

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- **Cross-fitting, rate form of the conditional Markov bound** (the bound on `R_N`,
pp. C59–C60): along a sequence, if `Pr(Zₙ ∉ Tₙ) → 0`, `hₙ ≥ 0` and `Pₙ hₙ(z, ·) ≤ vₙ` for
`z ∈ Tₙ` with `vₙ > 0` for large `n`, then `n⁻¹ ∑ᵢ hₙ(Zₙ, Sₙᵢ) = O_P(vₙ)`. -/
theorem isBigOInProbability_mean_crossFit [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (h0 : ∀ n z x, 0 ≤ h n z x) (hint : ∀ n, ∀ z ∈ T n, Integrable (h n z) (P n))
    {v : ℕ → ℝ} (hv : ∀ᶠ n in atTop, 0 < v n)
    (hV : ∀ n, ∀ z ∈ T n, ∫ x, h n z x ∂(P n) ≤ v n) :
    IsBigOInProbability μ
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)) v := by
  intro δ hδ
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal M⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨M, hM, hMpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim (δ / 2) (ENNReal.half_pos hδ.ne')).and
      (eventually_gt_atTop 0)).exists
  refine ⟨M, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hZT) (δ / 2) (ENNReal.half_pos hδ.ne'), hv]
    with n hn hvn
  have h1 := measure_le_mean_crossFit_le (P n) (hS n) (hlaw n) (hZ n) (hind n) (hT n) (hh n)
    (h0 n) (hint n) (hV n) (mul_pos hMpos hvn)
  have hval : v n / (M * v n) = M⁻¹ := by field_simp
  calc μ {ω | M * v n < |(n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)|}
      ≤ μ {ω | M * v n ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ => h0 n _ _))] at hω
        exact hω.le
    _ ≤ μ {ω | Z n ω ∉ T n} + ENNReal.ofReal (v n / (M * v n)) := h1
    _ ≤ δ / 2 + δ / 2 := by rw [hval]; exact add_le_add hn hM
    _ = δ := ENNReal.add_halves δ

end RateRules

/-! ### Theorem 3.2 with the `O_P(ϱ_N)` remainder, vector case -/

section Theorem32VecRate

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **The bound (A.25)** on `I_{kab,2}` (proof of Theorem 3.2, p. C58), rate form, for any
exponent `1 ≤ p ≤ min(q/2, 2)`:
`E_{n,k}[ψₐ ψ_b(W; θ₀, η₀)] − Pₙ[ψₐ ψ_b] = O_P(n^{1/p − 1})`, from the von Bahr–Esseen
inequality (`isBigOInProbability_mean_sub_integral_of_rpow`). With `p = q/2` for `q ∈ (2, 4]`
and `p = 2` for `q ≥ 4` this is the paper's `O_P(N^{-[(1 − 2/q) ∧ 1/2]})`. -/
theorem isBigOInProbability_foldMean_score_mul_sub (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) {p : ℝ} (hp : 1 ≤ p)
    (hp2 : p ≤ 2) (hpq : p ≤ q / 2) (k : Fin K) (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k
      (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w a * vecScore ψa ψb (θ₀ n) (η₀ n) w b) -
        vecScoreCov P ψa ψb θ₀ η₀ n a b) (fun n => (n : ℝ) ^ (1 / p - 1)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ℕ → 𝒲 → ℝ, f = fun n w =>
      vecScore ψa ψb (θ₀ n) (η₀ n) w a * vecScore ψa ψb (θ₀ n) (η₀ n) w b := ⟨_, rfl⟩
  have hia : ∀ n, Integrable (fun w => |vecScore ψa ψb (θ₀ n) (η₀ n) w a| ^ q) (P n) :=
    fun n => hA.integrable_score n a _ (hA.mem_T n)
  have hib : ∀ n, Integrable (fun w => |vecScore ψa ψb (θ₀ n) (η₀ n) w b| ^ q) (P n) :=
    fun n => hA.integrable_score n b _ (hA.mem_T n)
  have hm : ∀ n, Measurable (f n) := fun n => by
    rw [hf]
    exact (hA.measurable_score (θ₀ n) a (η₀ n)).mul (hA.measurable_score (θ₀ n) b (η₀ n))
  have hs : ∀ n, Integrable (fun w => |f n w| ^ (q / 2)) (P n) := fun n =>
    (((hia n).add (hib n)).div_const 2).mono'
      ((continuous_abs.measurable.comp (hm n)).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hf]
        exact abs_mul_rpow_half_le _ _)
  have hsle : ∀ n, ∫ w, |f n w| ^ (q / 2) ∂(P n) ≤ c₁ ^ q := fun n => by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) (((hia n).add (hib n)).div_const 2)
      (Eventually.of_forall fun w => by rw [hf]; exact abs_mul_rpow_half_le _ _)).trans ?_
    rw [integral_div]
    simp only [Pi.add_apply]
    rw [integral_add (hia n) (hib n)]
    have := hA.moment_score n a _ (hA.mem_T n)
    have := hA.moment_score n b _ (hA.mem_T n)
    linarith
  have hpow : ∀ n, Integrable (fun w => |f n w| ^ p) (P n) := fun n =>
    ((integrable_const 1).add (hs n)).mono'
      ((continuous_abs.measurable.comp (hm n)).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_rpow_le_one_add_abs_rpow hp0.le hpq _)
  have hmem : ∀ n, MemLp (f n) (ENNReal.ofReal p) (P n) := fun n => by
    rw [← integrable_norm_rpow_iff (hm n).aestronglyMeasurable
      (by simp [hp0]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    simpa [Real.norm_eq_abs] using hpow n
  have hcb : ∀ n, |∫ w, f n w ∂(P n)| ≤ 1 + c₁ ^ q := fun n => by
    rw [hf]; exact hA.abs_vecScoreCov_le n a b
  have hBn : ∀ n, ∫ w, |f n w - ∫ y, f n y ∂(P n)| ^ p ∂(P n) ≤
      4 * (1 + c₁ ^ q + (1 + c₁ ^ q) ^ (q / 2)) := fun n => by
    set c := ∫ y, f n y ∂(P n) with hc
    have hcs : |c| ^ (q / 2) ≤ (1 + c₁ ^ q) ^ (q / 2) :=
      Real.rpow_le_rpow (abs_nonneg _) (hcb n) (by linarith)
    have hint : Integrable (fun w => 4 * (1 + |f n w| ^ (q / 2) + |c| ^ (q / 2))) (P n) :=
      (((integrable_const 1).add (hs n)).add (integrable_const _)).const_mul 4
    calc ∫ w, |f n w - c| ^ p ∂(P n)
        ≤ ∫ w, 4 * (1 + |f n w| ^ (q / 2) + |c| ^ (q / 2)) ∂(P n) :=
          integral_mono_of_nonneg (Eventually.of_forall fun w =>
            Real.rpow_nonneg (abs_nonneg _) _) hint
            (Eventually.of_forall fun w => abs_sub_rpow_le_four_mul hp hp2 hpq _ _)
      _ = 4 * (1 + ∫ w, |f n w| ^ (q / 2) ∂(P n) + |c| ^ (q / 2)) := by
          rw [integral_const_mul,
            integral_add (f := fun w => 1 + |f n w| ^ (q / 2)) (g := fun _ => |c| ^ (q / 2))
              ((integrable_const 1).add (hs n)) (integrable_const _),
            integral_add (f := fun _ => (1 : ℝ)) (g := fun w => |f n w| ^ (q / 2))
              (integrable_const 1) (hs n)]
          simp
      _ ≤ 4 * (1 + c₁ ^ q + (1 + c₁ ^ q) ^ (q / 2)) := by
          have := hsle n
          linarith
  have h := isBigOInProbability_mean_sub_integral_of_rpow P
    (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k) hm hp hp2 hmem hBn
  subst hf
  exact h

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)] in
/-- If `√N Yₙ = O_P(1)`, `N = K n`, `K ≥ 1`, then `Yₙ → 0` in probability. -/
theorem tendstoInMeasure_of_isBoundedInProbability_sqrt_mul (hK : 0 < K) {Y : ℕ → Ω → ℝ}
    (hY : IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) * Y n ω)) :
    TendstoInMeasure μ Y atTop 0 := by
  have h := tendstoInMeasure_zero_mul_of_isBoundedInProbability hY
    (tendstoInMeasure_const_zero (μ := μ) (tendsto_inv_sqrt_natCast_mul hK))
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl h
  filter_upwards [eventually_ne_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hKn : (0 : ℝ) < K * n := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have : (0 : ℝ) < K := Nat.cast_pos.2 hK
    positivity
  have hs : Real.sqrt (K * n) ≠ 0 := (Real.sqrt_pos.2 hKn).ne'
  simp only
  field_simp

/-- **The bound on `R_N`** (pp. C59–C60, (A.26)–(A.27)), rate form: if `√N (θ̃ − θ₀) = O_P(1)`
coordinatewise and `Pₙ (ψₐ(·; θ₀, η) − ψₐ(·; θ₀, η₀))² ≤ r′_N²` on `T_N`, then
`E_{n,k}(ψₐ(W; θ̃, η̂_{0,k}) − ψₐ(W; θ₀, η₀))² = O_P(n⁻¹ + r′_N²)`. -/
theorem isBigOInProbability_foldMean_estScore_diff_sq_vec (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r' : ℕ → ℝ}
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l))) (k : Fin K) (a : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k (fun w =>
      (vecScore ψa ψb (θh n ω) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2))
      (fun n => (n : ℝ)⁻¹ + r' n ^ 2) := by
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have hv0 : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ + r' n ^ 2 := fun n => by positivity
  set F2 : Fin d → ℕ → Ω → ℝ := fun l n ω =>
    foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w a l ^ 2) with hF2
  set F3 : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k (fun w =>
    (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2) with hF3
  have hF3O : IsBigOInProbability μ F3 (fun n => (n : ℝ)⁻¹ + r' n ^ 2) :=
    isBigOInProbability_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hS.measurable_sample n) k)
      (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
        (hS.map_sample n) k)
      (Z := fun n => Z n k) (fun n => hS.measurable_nuisance n k)
      (fun n => hS.indepFun_nuisance n k) hA.measurableSet_T (hZT k)
      (h := fun n z w => (vecScore ψa ψb (θ₀ n) z w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2)
      (fun n => ((hA.measurable_score_uncurry (θ₀ n) a).sub
        ((hA.measurable_score (θ₀ n) a (η₀ n)).comp measurable_snd)).pow_const 2)
      (fun _ _ _ => sq_nonneg _)
      (fun n z hz => ((hA.memLp_score n a z hz).sub
        (hA.memLp_score n a _ (hA.mem_T n))).integrable_sq)
      (by
        filter_upwards [eventually_ne_atTop 0] with n hn
        have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        positivity)
      (fun n z hz => (hr' n a z hz).trans (by
        have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
        linarith))
  have hG : ∀ l, IsBigOInProbability μ (fun n ω => (θh n ω l - θ₀ n l) ^ 2 * F2 l n ω)
      (fun n => (n : ℝ)⁻¹) := fun l => by
    have hb2 : IsBoundedInProbability μ (fun (n : ℕ) ω =>
        Real.sqrt (K * n) * (θh n ω l - θ₀ n l) *
          (Real.sqrt (K * n) * (θh n ω l - θ₀ n l) * F2 l n ω)) := by
      have h1 := IsBigOInProbability.mul_of_isBoundedInProbability (hθ l)
        (isBigOInProbability_one_iff.2 (isBoundedInProbability_foldMean_ψa_sq_vec hS hA hZT k a l))
        (Eventually.of_forall fun _ => zero_le_one)
      have h2 := IsBigOInProbability.mul_of_isBoundedInProbability (hθ l) h1
        (Eventually.of_forall fun _ => zero_le_one)
      exact isBigOInProbability_one_iff.1 h2
    have h3 := (isBigOInProbability_one_iff.2 hb2).mul_left (fun n => ((K : ℝ) * n)⁻¹)
    refine (h3.mono (Eventually.of_forall fun n => by positivity) (C := 1)
      (Eventually.of_forall fun n => ?_)).congr_left ?_
    · rw [mul_one, one_mul, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have : (0 : ℝ) < n := Nat.cast_pos.2 hn
        rw [mul_inv]
        exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hK1)
    · filter_upwards [eventually_ne_atTop 0] with n hn ω
      have hKn : (0 : ℝ) < K * n := by
        have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        positivity
      have hs := Real.mul_self_sqrt hKn.le
      have hKn0 : (K : ℝ) * n ≠ 0 := hKn.ne'
      calc ((K : ℝ) * n)⁻¹ * (Real.sqrt (K * n) * (θh n ω l - θ₀ n l) *
            (Real.sqrt (K * n) * (θh n ω l - θ₀ n l) * F2 l n ω))
          = ((K : ℝ) * n)⁻¹ * (Real.sqrt (K * n) * Real.sqrt (K * n)) *
            ((θh n ω l - θ₀ n l) ^ 2 * F2 l n ω) := by ring
        _ = _ := by rw [hs, inv_mul_cancel₀ hKn0, one_mul]
  have hY : IsBigOInProbability μ (fun n ω => 2 * d * ∑ l, (θh n ω l - θ₀ n l) ^ 2 * F2 l n ω +
      2 * F3 n ω) (fun n => (n : ℝ)⁻¹ + r' n ^ 2) := by
    have h1 := (IsBigOInProbability.sum Finset.univ
      (Eventually.of_forall fun n => inv_nonneg.2 (Nat.cast_nonneg n)) fun l _ =>
        hG l).const_mul (Eventually.of_forall fun n => inv_nonneg.2 (Nat.cast_nonneg n))
      (c := fun _ => 2 * (d : ℝ)) (C := |2 * (d : ℝ)|) fun _ => le_rfl
    have h2 := hF3O.const_mul (Eventually.of_forall hv0) (c := fun _ => (2 : ℝ)) (C := 2)
      fun _ => by norm_num
    refine (h1.add (Eventually.of_forall fun n => inv_nonneg.2 (Nat.cast_nonneg n))
      (Eventually.of_forall hv0) h2).mono
      (Eventually.of_forall fun n => add_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hv0 n))
      (C := 2) (Eventually.of_forall fun n => ?_)
    have := sq_nonneg (r' n)
    linarith
  refine hY.of_abs_le_on (A := fun _ => Set.univ) (by simp)
    (Eventually.of_forall fun n ω _ => ?_)
  have hR0 : 0 ≤ foldMean (fun j => X n j ω) k (fun w =>
      (vecScore ψa ψb (θh n ω) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2) :=
    foldMean_nonneg _ _ fun w => sq_nonneg _
  rw [abs_of_nonneg hR0]
  refine le_trans ?_ (le_abs_self _)
  have hle := foldMean_le_foldMean (fun j => X n j ω) k
    (f := fun w => (vecScore ψa ψb (θh n ω) (Z n k ω) w a -
      vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2)
    (g := fun w => 2 * d * ∑ l, (θh n ω l - θ₀ n l) ^ 2 * ψa (Z n k ω) w a l ^ 2 +
      2 * (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2)
    fun w => by
      have he : vecScore ψa ψb (θh n ω) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a =
          ∑ l, (θh n ω l - θ₀ n l) * ψa (Z n k ω) w a l +
            (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) := by
        rw [← vecScore_sub_vecScore]; ring
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun l => (θh n ω l - θ₀ n l) * ψa (Z n k ω) w a l)
      simp only [Finset.card_univ, Fintype.card_fin, mul_pow] at hcs
      rw [he]
      nlinarith [sq_nonneg (∑ l, (θh n ω l - θ₀ n l) * ψa (Z n k ω) w a l -
        (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a))]
  refine hle.trans (le_of_eq ?_)
  rw [foldMean_const_mul_sum_add (fun j => X n j ω) k (2 * d) 2
    (fun l => (θh n ω l - θ₀ n l) ^ 2) (fun l w => ψa (Z n k ω) w a l ^ 2)]

/-- **The bound (A.23)** (proof of Theorem 3.2, pp. C58–C60), rate form, fold `k`, entry
`(a, b)`: if `√N (θ̃ − θ₀) = O_P(1)`, `q > 2` and `1 ≤ p ≤ min(q/2, 2)`, then
`E_{n,k}[ψₐ(W; θ̃, η̂_{0,k}) ψ_b(W; θ̃, η̂_{0,k})] − Pₙ[ψₐ ψ_b]
  = O_P(n^{-1/2} + r′_N + n^{1/p − 1})`:
`I_{kab,1} = O_P(n^{-1/2} + r′_N)` ((A.27), by Cauchy–Schwarz and the bound on `R_N`) and
`I_{kab,2} = O_P(n^{1/p − 1})` ((A.25)). -/
theorem isBigOInProbability_foldMean_estScore_mul_sub (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r' : ℕ → ℝ}
    (hr'0 : ∀ n, 0 ≤ r' n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l))) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q / 2)
    (k : Fin K) (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k
      (fun w => vecScore ψa ψb (θh n ω) (Z n k ω) w a * vecScore ψa ψb (θh n ω) (Z n k ω) w b) -
        vecScoreCov P ψa ψb θ₀ η₀ n a b)
      (fun n => ((Real.sqrt n)⁻¹ + r' n) + (n : ℝ) ^ (1 / p - 1)) := by
  set ψ₀ : ℕ → 𝒲 → Fin d → ℝ := fun n => vecScore ψa ψb (θ₀ n) (η₀ n) with hψ₀
  set ψh : ℕ → Ω → 𝒲 → Fin d → ℝ := fun n ω => vecScore ψa ψb (θh n ω) (Z n k ω) with hψh
  set R : Fin d → ℕ → Ω → ℝ := fun c n ω => foldMean (fun j => X n j ω) k
    (fun w => (ψh n ω w c - ψ₀ n w c) ^ 2) with hRdef
  set S : Fin d → ℕ → Ω → ℝ := fun c n ω => foldMean (fun j => X n j ω) k
    (fun w => ψ₀ n w c ^ 2) with hSdef
  set t : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹ + r' n with htdef
  have ht0 : ∀ n, 0 ≤ t n := fun n => add_nonneg (by positivity) (hr'0 n)
  have hθo : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0 := fun l =>
    tendstoInMeasure_of_isBoundedInProbability_sqrt_mul hK (hθ l)
  have hRo : ∀ c, TendstoInMeasure μ (R c) atTop 0 := fun c =>
    tendstoInMeasure_foldMean_estScore_diff_sq_vec hS hA hZT hθo k c
  have hRO : ∀ c, IsBigOInProbability μ (fun n ω => Real.sqrt (R c n ω)) t := fun c => by
    refine ((isBigOInProbability_foldMean_estScore_diff_sq_vec hK hS hA hZT hr' hθ k
      c).sqrt (Eventually.of_forall fun n => by positivity)).mono
      (Eventually.of_forall fun n => Real.sqrt_nonneg _) (C := 1)
      (Eventually.of_forall fun n => ?_)
    rw [one_mul, htdef]
    have h1 : (n : ℝ)⁻¹ + r' n ^ 2 ≤ ((Real.sqrt n)⁻¹ + r' n) ^ 2 := by
      have h2 : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (n : ℝ))) (hr'0 n)]
    calc Real.sqrt ((n : ℝ)⁻¹ + r' n ^ 2) ≤ Real.sqrt (((Real.sqrt n)⁻¹ + r' n) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = (Real.sqrt n)⁻¹ + r' n := Real.sqrt_sq (add_nonneg (by positivity) (hr'0 n))
  have hRb : ∀ c, IsBoundedInProbability μ (fun n ω => Real.sqrt (R c n ω)) := fun c =>
    IsBoundedInProbability.of_tendstoInMeasure (tendstoInMeasure_zero_sqrt (hRo c))
  have hSb : ∀ c, IsBoundedInProbability μ (S c) := fun c =>
    isBoundedInProbability_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hS.measurable_sample n) k)
      (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
        (hS.map_sample n) k)
      (Z := fun n => Z n k) (fun n => hS.measurable_nuisance n k)
      (fun n => hS.indepFun_nuisance n k) hA.measurableSet_T (hZT k)
      (h := fun n _ w => ψ₀ n w c ^ 2)
      (fun n => ((hA.measurable_score (θ₀ n) c (η₀ n)).comp measurable_snd).pow_const 2)
      (fun _ _ _ => sq_nonneg _)
      (fun n _ _ => (hA.memLp_score n c _ (hA.mem_T n)).integrable_sq)
      (C := 1 + c₁ ^ q) (fun n _ _ => hA.integral_score_sq_le n c)
  have hY : IsBigOInProbability μ (fun n ω => Real.sqrt (R a n ω) * Real.sqrt (R b n ω) +
      Real.sqrt (S b n ω) * Real.sqrt (R a n ω) + Real.sqrt (S a n ω) * Real.sqrt (R b n ω))
      (fun n => t n + t n + t n) :=
    ((IsBigOInProbability.mul_of_isBoundedInProbability (hRb a) (hRO b)
      (Eventually.of_forall ht0)).add (Eventually.of_forall ht0) (Eventually.of_forall ht0)
      (IsBigOInProbability.mul_of_isBoundedInProbability (hSb b).sqrt (hRO a)
        (Eventually.of_forall ht0))).add
      (Eventually.of_forall fun n => add_nonneg (ht0 n) (ht0 n)) (Eventually.of_forall ht0)
      (IsBigOInProbability.mul_of_isBoundedInProbability (hSb a).sqrt (hRO b)
        (Eventually.of_forall ht0))
  have hΔ : IsBigOInProbability μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψh n ω w a * ψh n ω w b) -
        foldMean (fun j => X n j ω) k (fun w => ψ₀ n w a * ψ₀ n w b)) t := by
    refine (hY.of_abs_le_on (A := fun _ => Set.univ) (by simp)
      (Eventually.of_forall fun n ω _ => ?_)).mono
      (Eventually.of_forall fun n => by have := ht0 n; positivity) (C := 3)
      (Eventually.of_forall fun n => by linarith)
    set e : Fin d → Fin n → ℝ := fun c i => ψh n ω (X n (k, i) ω) c - ψ₀ n (X n (k, i) ω) c
    set f : Fin d → Fin n → ℝ := fun c i => ψ₀ n (X n (k, i) ω) c
    have hsplit : foldMean (fun j => X n j ω) k (fun w => ψh n ω w a * ψh n ω w b) -
        foldMean (fun j => X n j ω) k (fun w => ψ₀ n w a * ψ₀ n w b) =
        (n : ℝ)⁻¹ * ∑ i, e a i * e b i + (n : ℝ)⁻¹ * ∑ i, e a i * f b i +
          (n : ℝ)⁻¹ * ∑ i, f a i * e b i := by
      simp only [foldMean, e, f, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 := abs_mean_mul_le (e a) (e b)
    have h2 := abs_mean_mul_le (e a) (f b)
    have h3 := abs_mean_mul_le (f a) (e b)
    have hRe : ∀ c, (n : ℝ)⁻¹ * ∑ i, e c i ^ 2 = R c n ω := fun c => rfl
    have hSe : ∀ c, (n : ℝ)⁻¹ * ∑ i, f c i ^ 2 = S c n ω := fun c => rfl
    rw [hRe, hRe] at h1
    rw [hRe, hSe] at h2
    rw [hSe, hRe] at h3
    rw [hsplit]
    have hYnn : 0 ≤ Real.sqrt (R a n ω) * Real.sqrt (R b n ω) +
        Real.sqrt (S b n ω) * Real.sqrt (R a n ω) + Real.sqrt (S a n ω) * Real.sqrt (R b n ω) :=
      by positivity
    rw [abs_of_nonneg hYnn]
    calc |(n : ℝ)⁻¹ * ∑ i, e a i * e b i + (n : ℝ)⁻¹ * ∑ i, e a i * f b i +
          (n : ℝ)⁻¹ * ∑ i, f a i * e b i|
        ≤ |(n : ℝ)⁻¹ * ∑ i, e a i * e b i| + |(n : ℝ)⁻¹ * ∑ i, e a i * f b i| +
          |(n : ℝ)⁻¹ * ∑ i, f a i * e b i| := abs_add_three _ _ _
      _ ≤ _ := by nlinarith [h1, h2, h3]
  refine (hΔ.add (Eventually.of_forall ht0)
    (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (isBigOInProbability_foldMean_score_mul_sub hS hA hp hp2 hpq k a b)).congr_left
    (Eventually.of_forall fun n ω => ?_)
  simp only [hψh, hψ₀]
  ring

/-- **The bound (A.23)**, rate form, averaged over the folds:
`Ω̂ₐ_b − Ωₙ,ₐ_b = O_P(n^{-1/2} + r′_N + n^{1/p − 1})`. -/
theorem isBigOInProbability_dmlScoreCovEstVec_sub (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r' : ℕ → ℝ}
    (hr'0 : ∀ n, 0 ≤ r' n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l))) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q / 2)
    (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlScoreCovEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        vecScoreCov P ψa ψb θ₀ η₀ n a b)
      (fun n => ((Real.sqrt n)⁻¹ + r' n) + (n : ℝ) ^ (1 / p - 1)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h0 : ∀ n : ℕ, 0 ≤ ((Real.sqrt n)⁻¹ + r' n) + (n : ℝ) ^ (1 / p - 1) := fun n =>
    add_nonneg (add_nonneg (by positivity) (hr'0 n)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall h0) fun k _ =>
    isBigOInProbability_foldMean_estScore_mul_sub hK hS hA hZT hr'0 hr' hθ hp hp2 hpq k
      a b).const_mul (Eventually.of_forall h0) (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
    fun _ => le_rfl
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  simp only [dmlScoreCovEstVec]
  exact inv_mul_sum_sub_const hK0 _ _

/-- `Ĵ₀⁻¹ − J₀⁻¹ = O_P(n^{-1/2} + r_N)` entrywise ((A.10), p. C54, vector case): the entries of
`Ĵ₀⁻¹` are bounded by `2/c₀` on an event of probability tending to one, and
`Ĵ₀⁻¹ − J₀⁻¹ = Ĵ₀⁻¹ (J₀ − Ĵ₀) J₀⁻¹`. -/
theorem isBigOInProbability_inv_dmlJacobianVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (i l : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω))⁻¹ i l -
        (vecJacobian P ψa η₀ n)⁻¹ i l) (fun n => (Real.sqrt n)⁻¹ + r n) := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Jh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) with hJh
  have ha0 : ∀ n : ℕ, 0 ≤ (Real.sqrt n)⁻¹ + r n := fun n =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hr0 n)
  have hJconv : ∀ i l, TendstoInMeasure μ (fun n ω => Jh n ω i l - J n i l) atTop 0 :=
    tendstoInMeasure_dmlJacobianVec_sub hK hS hA hZT
  have hJO : ∀ i l, IsBigOInProbability μ (fun n ω => Jh n ω i l - J n i l)
      (fun n => (Real.sqrt n)⁻¹ + r n) :=
    isBigOInProbability_dmlJacobianVec_sub hK hS hA hZT hr0 hr
  set a : ℝ := c₀ / (2 * (d + 1)) with ha
  have ha0' : 0 < a := by positivity
  set G : ℕ → Set Ω := fun n => {ω | ∀ i l, |Jh n ω i l - J n i l| < a} with hG
  have hGc : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ p : Fin d × Fin d,
        μ {ω | a ≤ |Jh n ω p.1 p.2 - J n p.1 p.2|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (p : Fin d × Fin d) _ =>
        (tendstoInMeasure_zero_iff_abs.1 (hJconv p.1 p.2)) a ha0'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le μ _)
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, l, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨(i, l), h⟩
  have hlow : ∀ n, ∀ ω ∈ G n, ∀ v, c₀ / 2 * ‖v‖ ≤ ‖Jh n ω *ᵥ v‖ := fun n ω hω v =>
    le_norm_mulVec_of_abs_sub_le hc₀ (hA.jacobian_lower n) (fun i l => (hω i l).le) v
  have hY : IsBigOInProbability μ (fun n ω => (c₀ / 2)⁻¹ * c₀⁻¹ *
      ∑ m, ∑ p, |Jh n ω m p - J n m p|) (fun n => (Real.sqrt n)⁻¹ + r n) :=
    (IsBigOInProbability.sum _ (Eventually.of_forall ha0) fun m _ =>
      IsBigOInProbability.sum _ (Eventually.of_forall ha0) fun p _ => (hJO m p).abs).const_mul
      (Eventually.of_forall ha0) (c := fun _ => (c₀ / 2)⁻¹ * c₀⁻¹)
      (C := |(c₀ / 2)⁻¹ * c₀⁻¹|) fun _ => le_rfl
  refine hY.of_abs_le_on hGc (Eventually.of_forall fun n ω hω => ?_)
  have hJu : IsUnit (J n).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc₀ (hA.jacobian_lower n))
  have hJhu : IsUnit (Jh n ω).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec (half_pos hc₀) (hlow n ω hω))
  have hid : (Jh n ω)⁻¹ - (J n)⁻¹ = (Jh n ω)⁻¹ * (J n - Jh n ω) * (J n)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hJu,
      Matrix.mul_one, nonsing_inv_mul _ hJhu, Matrix.one_mul]
  have hb1 : ∀ i m, |(Jh n ω)⁻¹ i m| ≤ (c₀ / 2)⁻¹ := fun i m =>
    abs_inv_apply_le_of_le_norm_mulVec (half_pos hc₀) (hlow n ω hω) i m
  have hb2 : ∀ p l, |(J n)⁻¹ p l| ≤ c₀⁻¹ := fun p l =>
    abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) p l
  have hentry : (Jh n ω)⁻¹ i l - (J n)⁻¹ i l =
      ∑ p, ∑ m, (Jh n ω)⁻¹ i m * (J n - Jh n ω) m p * (J n)⁻¹ p l := by
    rw [← Matrix.sub_apply, hid]
    simp only [Matrix.mul_apply, Finset.sum_mul]
  show |(Jh n ω)⁻¹ i l - (J n)⁻¹ i l| ≤ _
  rw [hentry]
  refine le_trans ?_ (le_abs_self _)
  calc |∑ p, ∑ m, (Jh n ω)⁻¹ i m * (J n - Jh n ω) m p * (J n)⁻¹ p l|
      ≤ ∑ p, ∑ m, |(Jh n ω)⁻¹ i m * (J n - Jh n ω) m p * (J n)⁻¹ p l| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ p, ∑ m, (c₀ / 2)⁻¹ * c₀⁻¹ * |Jh n ω m p - J n m p| := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_mul, Matrix.sub_apply, abs_sub_comm]
        have h0 : 0 ≤ |Jh n ω m p - J n m p| := abs_nonneg _
        calc |(Jh n ω)⁻¹ i m| * |Jh n ω m p - J n m p| * |(J n)⁻¹ p l|
            ≤ (c₀ / 2)⁻¹ * |Jh n ω m p - J n m p| * c₀⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hb1 i m) h0) (hb2 p l) (abs_nonneg _)
                (mul_nonneg (by positivity) h0)
          _ = (c₀ / 2)⁻¹ * c₀⁻¹ * |Jh n ω m p - J n m p| := by ring
    _ = (c₀ / 2)⁻¹ * c₀⁻¹ * ∑ m, ∑ p, |Jh n ω m p - J n m p| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

/-- The fold-size rate `n^{-1/2} + n^{1/p − 1}` is at most `2K` times `N^{1/p − 1}`,
`N = K n`, `n ≥ 1`, `1 ≤ p ≤ 2`. -/
theorem inv_sqrt_add_rpow_le_mul_rpow {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 < K) {n : ℕ}
    (hn : n ≠ 0) :
    (Real.sqrt n)⁻¹ + (n : ℝ) ^ (1 / p - 1) ≤ 2 * K * ((K : ℝ) * n) ^ (1 / p - 1) := by
  have hp0 : 0 < p := by linarith
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  set x := 1 / p - 1 with hx
  have hx1 : -x ≤ 1 := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    have : 0 < 1 / p := by positivity
    linarith
  have h1 := inv_sqrt_natCast_le_rpow hp0 hp2 hn
  have h2 : (n : ℝ) ^ x = (K : ℝ) ^ (-x) * ((K : ℝ) * n) ^ x := by
    rw [Real.mul_rpow hK'.le hn'.le, ← mul_assoc, ← Real.rpow_add hK', neg_add_cancel,
      Real.rpow_zero, one_mul]
  have h3 : (K : ℝ) ^ (-x) ≤ K := by
    calc (K : ℝ) ^ (-x) ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hx1
      _ = K := Real.rpow_one _
  have h4 : 0 ≤ ((K : ℝ) * n) ^ x := Real.rpow_nonneg (by positivity) _
  have h5 : (n : ℝ) ^ x ≤ K * ((K : ℝ) * n) ^ x := by
    rw [h2]; exact mul_le_mul_of_nonneg_right h3 h4
  linarith

/-- **Theorem 3.2** (p. C27; proof pp. C57–C60), vector case, with the `O_P(ϱ_N)` remainder,
along an arbitrary sequence of laws: under the cross-fitting scheme, `VecLinearScoreAssumptions`
with `q > 2`, `Pr(η̂_{0,k} ∉ T_N) → 0`, the rate bounds on `T_N`
`|Pₙ ψᵃᵢₗ(·; η) − J₀ᵢₗ| ≤ r_N`, `Pₙ (ψᵢ(·; θ₀, η) − ψᵢ(·; θ₀, η₀))² ≤ r′_N²`, and any `θ̃` with
`√N (θ̃ − θ₀) = O_P(1)` coordinatewise, every entry of `σ̂² − σ²` is
`O_P(N^{1/p − 1} + r_N + r′_N)` for every exponent `1 ≤ p ≤ min(q/2, 2)`, where
`σ̂² = Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃, η̂_{0,k}) ψ(W; θ̃, η̂_{0,k})′] (Ĵ₀⁻¹)′`. With
`p = min(q/2, 2)` this is the paper's `ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N`
(`isBigOInProbability_dmlVarianceEstVec_sub_varrho`). Assumption 3.2(d) and the paper's
condition `δ_N ≥ N^{-[(1 − 2/q) ∧ 1/2]}` are not used. -/
theorem isBigOInProbability_dmlVarianceEstVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (hq : 2 < q)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l))) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q / 2)
    (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b)
      (fun n => ((K : ℝ) * n) ^ (1 / p - 1) + r n + r' n) := by
  have hc₀ := hA.c₀_pos
  set Ji : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => (vecJacobian P ψa η₀ n)⁻¹ with hJi
  set Jhi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω))⁻¹ with hJhi
  set Om : ℕ → Matrix (Fin d) (Fin d) ℝ := vecScoreCov P ψa ψb θ₀ η₀ with hOm
  set Omh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlScoreCovEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hOmh
  set α : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹ + r n with hα
  set β : ℕ → ℝ := fun n => ((Real.sqrt n)⁻¹ + r' n) + (n : ℝ) ^ (1 / p - 1) with hβ
  have hα0 : ∀ n, 0 ≤ α n := fun n => add_nonneg (by positivity) (hr0 n)
  have hβ0 : ∀ n, 0 ≤ β n := fun n =>
    add_nonneg (add_nonneg (by positivity) (hr'0 n)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hθo : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0 := fun l =>
    tendstoInMeasure_of_isBoundedInProbability_sqrt_mul hK (hθ l)
  have hbJ : ∀ n i l, |Ji n i l| ≤ c₀⁻¹ := fun n i l =>
    abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l
  have hJhb : ∀ i l, IsBoundedInProbability μ (fun n ω => Jhi n ω i l) := fun i l => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure
      (tendstoInMeasure_inv_dmlJacobianVec_sub hK hS hA hZT i l)).add
      (isBoundedInProbability_const (μ := μ) (fun n => hbJ n i l))
    convert h using 3 with n ω
    simp only [hJhi, hJi]
    ring
  have hOmb : ∀ i l, IsBoundedInProbability μ (fun n ω => Omh n ω i l) := fun i l => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure
      (tendstoInMeasure_dmlScoreCovEstVec_sub hK hS hA hq hZT hθo i l)).add
      (isBoundedInProbability_const (μ := μ) (fun n => hA.abs_vecScoreCov_le n i l))
    convert h using 3 with n ω
    simp only [hOmh]
    ring
  have hsum : IsBigOInProbability μ (fun n ω => ∑ p', ∑ m,
      (Jhi n ω a m * Omh n ω m p' * Jhi n ω b p' - Ji n a m * Om n m p' * Ji n b p'))
      (fun n => α n + β n + α n) :=
    IsBigOInProbability.sum _ (Eventually.of_forall fun n => by
      have := hα0 n; have := hβ0 n; positivity) fun p' _ =>
      IsBigOInProbability.sum _ (Eventually.of_forall fun n => by
        have := hα0 n; have := hβ0 n; positivity) fun m _ =>
        isBigOInProbability_mul_mul_sub (fun n => hbJ n a m)
          (fun n => hA.abs_vecScoreCov_le n m p') (hOmb m p') (hJhb b p') hα0 hβ0 hα0
          (isBigOInProbability_inv_dmlJacobianVec_sub hK hS hA hZT hr0 hr a m)
          (isBigOInProbability_dmlScoreCovEstVec_sub hK hS hA hZT hr'0 hr' hθ hp hp2 hpq m p')
          (isBigOInProbability_inv_dmlJacobianVec_sub hK hS hA hZT hr0 hr b p')
  have hfin : IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b) (fun n => α n + β n + α n) := by
    refine hsum.congr_left (Eventually.of_forall fun n ω => ?_)
    simp only [dmlVarianceEstVec, dmlVarianceVec, mul_mul_transpose_apply,
      ← Finset.sum_sub_distrib]
    rfl
  refine hfin.mono (Eventually.of_forall fun n => by
      have := hα0 n; have := hβ0 n; positivity) (C := 4 * K + 2) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have h1 := inv_sqrt_add_rpow_le_mul_rpow hp hp2 hK hn
  have h2 := inv_sqrt_natCast_le_rpow (by linarith) hp2 hn
  have h3 : 0 ≤ ((K : ℝ) * n) ^ (1 / p - 1) := Real.rpow_nonneg (by positivity) _
  have := hr0 n; have := hr'0 n
  simp only [hα, hβ]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ K by positivity) h3]

/-- **Theorem 3.2** (p. C27), vector case, in the paper's form: under the hypotheses of
`isBigOInProbability_dmlVarianceEstVec_sub`, every entry of `σ̂² − σ²` is `O_P(ϱ_N)`,
`ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N`. -/
theorem isBigOInProbability_dmlVarianceEstVec_sub_varrho (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hq : 2 < q) (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l))) (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b)
      (fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n) := by
  have hq0 : 0 < q := by linarith
  have h := isBigOInProbability_dmlVarianceEstVec_sub hK hS hA hq hZT hr0 hr'0 hr hr' hθ
    (p := min (q / 2) 2) (le_min (by linarith) (by norm_num)) (min_le_right _ _)
    (min_le_left _ _) a b
  have hexp : 1 / min (q / 2) 2 - 1 = -min (1 - 2 / q) (1 / 2) := by
    rcases le_total (q / 2) 2 with h1 | h1
    · rw [min_eq_left h1]
      have : 1 - 2 / q ≤ 1 / 2 := by
        have : 1 / 2 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
        linarith
      rw [min_eq_left this]
      field_simp
      ring
    · rw [min_eq_right h1]
      have : 1 / 2 ≤ 1 - 2 / q := by
        have : 2 / q ≤ 1 / 2 := by rw [div_le_iff₀ hq0]; linarith
        linarith
      rw [min_eq_right this]
      norm_num
  rw [hexp] at h
  exact h

/-- **Theorem 3.2**, vector case, rate form, for the DML2 estimator: under the hypotheses of
Theorem 3.1 for DML2 (`tendstoInMeasure_vecJacobian_mulVec_dml2_add`, `√N ε_N → 0`), `q > 2`
and the rate bounds on `T_N`, every entry of `σ̂² − σ²` is `O_P(ϱ_N)`. -/
theorem isBigOInProbability_dmlVarianceEstVec_sub_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hq : 2 < q) (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b)
      (fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n) :=
  isBigOInProbability_dmlVarianceEstVec_sub_varrho hK hS hA hq hZT hr0 hr'0 hr hr'
    (isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA
      (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA hZT hε fun n ω hu =>
        (hθ n ω).norm_le hu)) a b

/-- **Theorem 3.2**, vector case, rate form, for the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`. -/
theorem isBigOInProbability_dmlVarianceEstVec_sub_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hq : 2 < q) (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ • ∑ k, θc n ω k) a b - dmlVarianceVec P ψa ψb θ₀ η₀ n a b)
      (fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n) :=
  isBigOInProbability_dmlVarianceEstVec_sub_varrho hK hS hA hq hZT hr0 hr'0 hr hr'
    (isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA
      (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA hZT hε hθ)) a b

/-- **Theorem 3.2, second assertion, rate form, for `ℓ′θ`** (p. C27: "`σ̂²` can replace `σ²` in
the statement of Theorem 3.1 with the size of the remainder term updated"): under
`VecCLTAssumptions`, `q > 2` being part of it, the rate bounds of Theorem 3.2 on `T_N`, and an
estimator `θ̃` whose Jacobian-form remainder
`(J₀ √N (θ̃ − θ₀))ₗ + N^{-1/2} ∑ⱼ ψₗ(Wⱼ; θ₀, η₀)` tends to `0` in probability and is `O_P(ρₙ)`,
for every `ℓ ≠ 0`,
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} − N^{-1/2} ∑ⱼ ψ̄_ℓ(Wⱼ) = O_P(ρₙ + ϱ_N)`, with
`ψ̄_ℓ = −ℓ′J₀⁻¹ ψ(·; θ₀, η₀) / (ℓ′σ²ℓ)^{1/2}` and `ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N`.
The statement is for the scalar statistics `ℓ′θ̃` (which is what Corollary 3.1 uses); the lower
bound on `ℓ′σ²ℓ` is `VecCLTAssumptions.mul_dotProduct_le_dmlVarianceVec`. -/
theorem isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hwo : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n)
    (hw : ∀ i, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) ρ)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (ℓ ⬝ᵥ
        (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j, -(ℓ ⬝ᵥ ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ
        vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)))
      (fun n => ρ n + (((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n)) := by
  have hc₀ := hA.c₀_pos
  have hq := hA.two_lt_q
  set J := vecJacobian P ψa η₀ with hJ
  set ϱ : ℕ → ℝ := fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n with hϱ
  have hϱ0 : ∀ n, 0 ≤ ϱ n := fun n =>
    add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) (hr0 n)) (hr'0 n)
  -- the lower bound on `ℓ′σ²ℓ`
  set B : ℝ := (d : ℝ) ^ 2 * (1 + c₁ ^ q) with hB
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    have h0 : 0 ≤ ℓ ⬝ᵥ ℓ := by simpa using dotProduct_self_star_nonneg ℓ
    exact lt_of_le_of_ne h0 (fun h => hℓ (dotProduct_self_eq_zero.1 h.symm))
  have hv0 : ∀ n, 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) := fun n => by
    rw [dotProduct_dmlVarianceVec_mulVec]
    have h1 := hA.variance_lower n (ℓ ᵥ* (J n)⁻¹)
    have h2 : 0 ≤ (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ (ℓ ᵥ* (J n)⁻¹) := by
      simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (J n)⁻¹)
    nlinarith
  have hBpos : 0 < B := by
    by_contra hneg
    push Not at hneg
    have h1 := hA.mul_dotProduct_le_dmlVarianceVec 0 ℓ
    have h2 : B * (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (hv0 0)
    nlinarith [mul_pos hc₀ hℓℓ]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / B with hcℓ
  have hcℓ0 : 0 < cℓ := by positivity
  have hvlow : ∀ n, cℓ ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) := fun n => by
    have h := hA.mul_dotProduct_le_dmlVarianceVec n ℓ
    rw [← hB] at h
    rw [hcℓ, div_le_iff₀ hBpos]
    linarith
  -- `√N ℓ′(θ̃ − θ₀)` is bounded in probability
  have hθb : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l)) := fun l =>
    isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA.toVecLinearScoreAssumptions
      hwo l
  have hD : IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n))) := by
    have h := IsBoundedInProbability.sum Finset.univ fun l _ =>
      (hθb l).const_mul (c := fun _ => ℓ l) (C := |ℓ l|) fun _ => le_rfl
    convert h using 2 with n
    funext ω
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  -- `D − G` is a bounded combination of the Jacobian-form remainders
  set Cℓ : ℝ := ∑ i, |ℓ i| * c₀⁻¹ with hCℓ
  have hu : ∀ n l, |(ℓ ᵥ* (J n)⁻¹) l| ≤ Cℓ := fun n l => by
    simp only [vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l) (abs_nonneg _)
  have hDG : IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) - (Real.sqrt (K * n))⁻¹ *
        ∑ j, -(ℓ ⬝ᵥ ((J n)⁻¹ *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) ρ := by
    have h := IsBigOInProbability.sum Finset.univ (Eventually.of_forall hρ0) fun l _ =>
      (hw l).const_mul (Eventually.of_forall hρ0) (c := fun n => (ℓ ᵥ* (J n)⁻¹) l)
        (C := Cℓ) fun n => hu n l
    refine h.congr_left (Eventually.of_forall fun n ω => ?_)
    have hdet : IsUnit (J n).det :=
      (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    have hl : (ℓ ᵥ* (J n)⁻¹) ᵥ* J n = ℓ := by
      rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    set s := Real.sqrt (K * n)
    have hvec : (fun l => (J n *ᵥ (s • (θh n ω - θ₀ n))) l +
        s⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        J n *ᵥ (s • (θh n ω - θ₀ n)) + s⁻¹ • ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) := by
      funext l
      simp [Finset.sum_apply]
    have e1 : ∑ l, (ℓ ᵥ* (J n)⁻¹) l * ((J n *ᵥ (s • (θh n ω - θ₀ n))) l +
        s⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ (J n *ᵥ (s • (θh n ω - θ₀ n)) +
          s⁻¹ • ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) := by
      rw [← hvec]; rfl
    rw [e1, dotProduct_add, dotProduct_mulVec, hl, dotProduct_smul, dotProduct_smul,
      dotProduct_sum, smul_eq_mul, smul_eq_mul]
    have e2 : ∀ j, (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) =
        ℓ ⬝ᵥ ((J n)⁻¹ *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) := fun j =>
      (dotProduct_mulVec _ _ _).symm
    simp only [e2, Finset.sum_neg_distrib]
    ring
  -- the variance estimate
  have hθo : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0 := fun l =>
    tendstoInMeasure_of_isBoundedInProbability_sqrt_mul hK (hθb l)
  have hquad : ∀ (M M' : Matrix (Fin d) (Fin d) ℝ), ℓ ⬝ᵥ (M *ᵥ ℓ) - ℓ ⬝ᵥ (M' *ᵥ ℓ) =
      ∑ a, ∑ b, (ℓ a * ℓ b) * (M a b - M' a b) := fun M M' => by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hV0 : TendstoInMeasure μ (fun (n : ℕ) ω => ℓ ⬝ᵥ
      (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) -
        ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA.toVecLinearScoreAssumptions hq hZT
            hθo a b) fun _ => le_rfl
    exact h.congr_left fun n => Eventually.of_forall fun ω => (hquad _ _).symm
  have hV : IsBigOInProbability μ (fun (n : ℕ) ω => ℓ ⬝ᵥ
      (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) -
        ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)) ϱ := by
    have h := IsBigOInProbability.sum Finset.univ (Eventually.of_forall hϱ0) fun a _ =>
      IsBigOInProbability.sum Finset.univ (Eventually.of_forall hϱ0) fun b _ =>
        (isBigOInProbability_dmlVarianceEstVec_sub_varrho hK hS hA.toVecLinearScoreAssumptions
          hq hZT hr0 hr'0 hr hr' hθb a b).const_mul (Eventually.of_forall hϱ0)
          (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|) fun _ => le_rfl
    exact h.congr_left (Eventually.of_forall fun n ω => (hquad _ _).symm)
  exact isBigOInProbability_div_sqrt_sub_div_sqrt hcℓ0 hvlow hρ0 hϱ0 hD hDG hV0 hV

/-- **Theorem 3.2, second assertion, rate form, DML2** (p. C27): under the hypotheses of
`isBigOInProbability_dml2Vec`, `√N ε_N → 0` and the rate bounds of Theorem 3.2, for every
`ℓ ≠ 0`, `√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} − N^{-1/2} ∑ⱼ ψ̄_ℓ(Wⱼ) = O_P(ρ_N + ϱ_N)`; the sum
`ρ_N + ϱ_N` is, up to constants, the paper's updated remainder
`N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N + b_N` (plus `√N ε_N`). -/
theorem isBigOInProbability_studentized_dotProduct_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (ℓ ⬝ᵥ
        (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j, -(ℓ ⬝ᵥ ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ
        vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)))
      (fun n => dmlRate K r r' b ε n +
        (((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n)) :=
  isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate hK hS hA hZT hr0 hr'0 hr hr'
    (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      fun n ω hu => (hθ n ω).norm_le hu) (dmlRate_nonneg hr0 hr'0 hb0 hε0)
    (fun i => isBigOInProbability_vecJacobian_mulVec_dml2_add hK hS
      hA.toVecLinearScoreAssumptions hZT hr0 hr'0 hb0 hr hr' hb hε0
      (fun n ω hu => (hθ n ω).norm_le hu) i) hℓ

/-- **Theorem 3.2, second assertion, rate form, DML1**: as
`isBigOInProbability_studentized_dotProduct_dml2`, for vector DML1 fold estimates `θ̌ₖ` and
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`. -/
theorem isBigOInProbability_studentized_dotProduct_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n i l, ∀ z ∈ T n, |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ r n)
    (hr' : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
      vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n i, ∀ z ∈ T n, Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ b n)
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n)) / Real.sqrt (ℓ ⬝ᵥ
        (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
          ((K : ℝ)⁻¹ • ∑ k, θc n ω k) *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j, -(ℓ ⬝ᵥ ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ
        vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)))
      (fun n => dmlRate K r r' b ε n +
        (((K : ℝ) * n) ^ (-min (1 - 2 / q) (1 / 2)) + r n + r' n)) :=
  isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate hK hS hA hZT hr0 hr'0 hr hr'
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA.toVecLinearScoreAssumptions hZT hε hθ)
    (dmlRate_nonneg hr0 hr'0 hb0 hε0)
    (fun i => isBigOInProbability_vecJacobian_mulVec_dml1_add hK hS
      hA.toVecLinearScoreAssumptions hZT hr0 hr'0 hb0 hr hr' hb hε0 hθ i) hℓ

end Theorem32VecRate

/-! ### Non-vacuity -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of the vector rate form of Theorem 3.1, DML2** (`isBigOInProbability_dml2Vec`):
for an i.i.d. array with `d` independent two-point coordinates, the score `−θ + w`, the trivial
nuisance and `σ = I`, all hypotheses hold with `r = r′ = b = ε = 0` and the remainder of the
DML2 estimator (the sample mean) is `O_P(N^{-1/2})`. The nuisance is trivial (the remainder is
in fact zero), so the example does not exercise the estimation of a nuisance. -/
theorem isBigOInProbability_dml2Vec_signLawPi {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi d)
    {K : ℕ} (hK : 0 < K) (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *ᵥ
        ((fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) - 0)) i -
      (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
        ((-((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * (vecJacobian (fun _ => signLawPi d)
          (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n)⁻¹)) *ᵥ
          vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) 0 ()
            (Y (n, j.1, j.2) ω)) i)
      (fun n => (Real.sqrt (K * n))⁻¹) := by
  have hJ : ∀ n, vecJacobian (fun _ => signLawPi d)
      (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n = -1 := fun n => by
    funext i l; simp [vecJacobian]
  have hσ : ∀ n, (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      dmlVarianceVec (fun _ => signLawPi d)
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) (fun _ => 0)
        (fun _ => ()) n := fun n => by
    rw [dmlVarianceVec, hJ, vecScoreCov_signLawPi,
      Matrix.inv_eq_left_inv (B := -1) (by simp)]
    simp
  have h := isBigOInProbability_dml2Vec hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d) (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0)
    (b := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n i l z _ => by simp) (fun n i z _ => by simp)
    (fun n i z _ => by
      have h0 := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
      simp only [id] at h0
      simp [vecScore, h0])
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (ε := fun _ => 0) (fun _ => le_rfl) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω)
    (σ := fun _ => 1) hσ i
  exact h.congr_rate (Eventually.of_forall fun n => by simp [dmlRate])

/-- **Non-vacuity of the vector rate form of Theorem 3.1, DML1** (`isBigOInProbability_dml1Vec`):
in the example of `isBigOInProbability_dml2Vec_signLawPi`, the DML1 estimator built from the fold
means has remainder `O_P(N^{-1/2})`. The nuisance is trivial. -/
theorem isBigOInProbability_dml1Vec_signLawPi {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi d)
    {K : ℕ} (hK : 0 < K) (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *ᵥ ((K : ℝ)⁻¹ •
        ∑ k : Fin K, (fun r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) - 0)) i -
      (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
        ((-((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * (vecJacobian (fun _ => signLawPi d)
          (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n)⁻¹)) *ᵥ
          vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) 0 ()
            (Y (n, j.1, j.2) ω)) i)
      (fun n => (Real.sqrt (K * n))⁻¹) := by
  have hJ : ∀ n, vecJacobian (fun _ => signLawPi d)
      (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n = -1 := fun n => by
    funext i l; simp [vecJacobian]
  have hσ : ∀ n, (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      dmlVarianceVec (fun _ => signLawPi d)
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) (fun _ => 0)
        (fun _ => ()) n := fun n => by
    rw [dmlVarianceVec, hJ, vecScoreCov_signLawPi,
      Matrix.inv_eq_left_inv (B := -1) (by simp)]
    simp
  have h := isBigOInProbability_dml1Vec hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d) (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0)
    (b := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n i l z _ => by simp) (fun n i z _ => by simp)
    (fun n i z _ => by
      have h0 := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
      simp only [id] at h0
      simp [vecScore, h0])
    (θc := fun n ω k r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (ε := fun _ => 0) (fun _ => le_rfl) (fun n ω => isDML1EstimateVec_signLawPi_foldMean n ω)
    (σ := fun _ => 1) hσ i
  exact h.congr_rate (Eventually.of_forall fun n => by simp [dmlRate])

/-- **Non-vacuity of the rate form of Theorem 3.2**
(`isBigOInProbability_dmlVarianceEstVec_sub_dml2`):
in the example of `isBigOInProbability_dml2Vec_signLawPi` (`q = 3`, `r = r′ = ε = 0`), every entry
of `σ̂² − σ²` is `O_P(N^{-1/3})` (`σ² = I` here, and `σ̂²` is the empirical second-moment matrix
of the centred observations, which is random). The nuisance is trivial. -/
theorem isBigOInProbability_dmlVarianceEstVec_sub_signLawPi {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) (a b : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) a b -
      dmlVarianceVec (fun _ => signLawPi d) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ w => w) (fun _ => 0) (fun _ => ()) n a b)
      (fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / (3 : ℝ)) (1 / 2)) + 0 + 0) :=
  isBigOInProbability_dmlVarianceEstVec_sub_dml2 hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d).toVecLinearScoreAssumptions (by norm_num) (fun k => by simp)
    (r := fun _ => 0) (r' := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n i l z _ => by simp) (fun n i z _ => by simp)
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω) a b

/-- **Non-vacuity of the rate form of the second assertion of Theorem 3.2**
(`isBigOInProbability_studentized_dotProduct_dml2`): in the example of
`isBigOInProbability_dml2Vec_signLawPi`, for every `ℓ ≠ 0` the statistic
`√N ℓ′θ̃ / (ℓ′σ̂²ℓ)^{1/2}` differs from its linear approximation by
`O_P(ρ_N + ϱ_N) = O_P(N^{-1/2} + N^{-1/3})`. The nuisance is trivial. -/
theorem isBigOInProbability_studentized_dotProduct_signLawPi {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ ((fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ *
        ∑ i : Fin n, Y (n, k, i) ω r) - 0)) / Real.sqrt (ℓ ⬝ᵥ
        (dmlVarianceEstVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
          (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n, -(ℓ ⬝ᵥ ((vecJacobian (fun _ => signLawPi d)
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n)⁻¹ *ᵥ
        vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) 0 ()
          (Y (n, j.1, j.2) ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceVec (fun _ => signLawPi d)
          (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) (fun _ => 0)
          (fun _ => ()) n *ᵥ ℓ)))
      (fun n => dmlRate K (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) n +
        (((K : ℝ) * n) ^ (-min (1 - 2 / (3 : ℝ)) (1 / 2)) + 0 + 0)) :=
  isBigOInProbability_studentized_dotProduct_dml2 hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d) (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0)
    (b := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n i l z _ => by simp) (fun n i z _ => by simp)
    (fun n i z _ => by
      have h0 := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
      simp only [id] at h0
      simp [vecScore, h0])
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (ε := fun _ => 0) (fun _ => le_rfl) (by simp)
    (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω) hℓ

end Example

end EmpiricalProcess.DoubleML
