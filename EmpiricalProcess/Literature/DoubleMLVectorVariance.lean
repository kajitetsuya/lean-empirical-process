/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVectorCLT
import EmpiricalProcess.Literature.DoubleMLVariance
import Mathlib.Algebra.Order.Chebyshev

/-!
# Double/debiased machine learning with a vector parameter: the variance estimator

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves Theorem 3.2 (p. C27) for a vector parameter `θ ∈ ℝ^d` and a linear score,
in the setting of Theorem 3.1 (`CrossFitSample`, `VecLinearScoreAssumptions`): the matrix
variance estimator
`σ̂² = Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃, η̂_{0,k}) ψ(W; θ̃, η̂_{0,k})′] (Ĵ₀⁻¹)′`,
`Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})`, is consistent for
`σ² = J₀⁻¹ Pₙ[ψ(·; θ₀, η₀) ψ(·; θ₀, η₀)′] (J₀⁻¹)′`, entry by entry. It then proves
Corollary 3.1 (p. C27) for a linear combination `ℓ′θ₀`: the interval
`ℓ′θ̃ ± z (ℓ′σ̂²ℓ / N)^{1/2}` covers `ℓ′θ₀` with probability tending to `Pr(|G| ≤ z)`,
`G ~ N(0, 1)`.

## Main statements

* `tendstoInMeasure_dmlVarianceEstVec_sub`: **Theorem 3.2**, first assertion, vector case,
  `o_P(1)` form: `σ̂²ₐ_b − σ²ₐ_b → 0` in probability for every `a, b`, for any `θ̃` with
  `θ̃ − θ₀ → 0` in probability; `tendstoInMeasure_dmlVarianceEstVec_sub_dml2` and `_dml1`.
* `tendstoInMeasure_dmlScoreCovEstVec_sub`: the bound (A.23) (pp. C58–C60) in `o_P(1)` form:
  `K⁻¹ ∑ₖ E_{n,k}[ψ̂ψ̂′] − Pₙ[ψψ′] → 0` entrywise.
* `tendstoInMeasure_inv_dmlJacobianVec_sub`: `Ĵ₀⁻¹ − J₀⁻¹ → 0` entrywise.
* `tendstoInMeasure_sub_of_vecJacobian_expansion`: consistency `θ̃ − θ₀ → 0` from the
  Jacobian-form expansion of Theorem 3.1.
* `tendsto_measure_abs_dotProduct_sub_le_of_expansion` (and `_dml2`, `_dml1`):
  **Corollary 3.1** for `ℓ′θ₀`, `ℓ ≠ 0`, with a general critical value `z ≥ 0`.
* `tendstoInDistribution_studentized_dotProduct_of_expansion`: **Theorem 3.2**, second
  assertion, for `ℓ′θ`: `√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} ⇝ N(0, 1)`.
* Non-vacuity: `tendstoInMeasure_dmlVarianceEstVec_signLawPi` and
  `tendsto_measure_abs_dotProduct_mean_le_signLawPi` (independent two-point coordinates).

## Deviations from the paper

* The remainder is `o_P(1)`, not `O_P(ϱ_N)`; the paper's condition
  `δ_N ≥ N^{-[(1−2/q) ∧ 1/2]}` is not used. The step (A.25) uses the weak law under a
  `q/2`-th moment bound (truncation) instead of the von Bahr–Esseen inequality. Statements are
  along an arbitrary sequence of laws.
* Consistency of `σ̂²` uses only `VecLinearScoreAssumptions` and `q > 2`; Assumption 3.2(d) is
  not needed for it. Corollary 3.1 uses `VecCLTAssumptions` only: the paper's upper bound
  `c₁` on the singular values of `J₀` (Assumption 3.1(e)) is replaced by the bound
  `(J₀v)′(J₀v) ≤ d² (1 + c₁^q) v′v` implied by the moment bound on `ψᵃ` (Assumption 3.2(b)),
  so the lower bound reads `ℓ′σ²ℓ ≥ c₀ ℓ′ℓ / (d² (1 + c₁^q))` instead of `c₀ ℓ′ℓ / c₁²`.
* The second assertion of Theorem 3.2 is stated for the scalar statistics `ℓ′θ̃`
  (studentized by `(ℓ′σ̂²ℓ)^{1/2}`), which is what Corollary 3.1 uses. The matrix-normalized form
  `√N σ̂⁻¹ (θ̃ − θ₀)`, with the positive semidefinite square root `σ̂ = (σ̂²)^{1/2}`, is in
  `EmpiricalProcess.Literature.DoubleMLStudentized`.
* Corollary 3.1 is stated with a general critical value `z ≥ 0` and limit `Pr(|G| ≤ z)`.

## Not formalized

The uniformity over `P ∈ 𝒫_N` (the paper's own reduction to sequences of laws). The rate
`O_P(ϱ_N)` of both assertions of Theorem 3.2 (the second for `ℓ′θ`) is in
`EmpiricalProcess.Literature.DoubleMLVectorRates`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

/-! ### Elementary rules -/

section Rules

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The plug-in step for products of three factors**: if `Aₙ − aₙ`, `Bₙ − bₙ`, `Cₙ − cₙ → 0`
in probability and the deterministic `aₙ, bₙ, cₙ` are bounded, then
`Aₙ Bₙ Cₙ − aₙ bₙ cₙ → 0` in probability. -/
theorem tendstoInMeasure_mul_mul_sub {A B C : ℕ → Ω → ℝ} {a b c : ℕ → ℝ} {Ma Mb Mc : ℝ}
    (ha : ∀ n, |a n| ≤ Ma) (hb : ∀ n, |b n| ≤ Mb) (hc : ∀ n, |c n| ≤ Mc)
    (hA : TendstoInMeasure μ (fun n ω => A n ω - a n) atTop 0)
    (hB : TendstoInMeasure μ (fun n ω => B n ω - b n) atTop 0)
    (hC : TendstoInMeasure μ (fun n ω => C n ω - c n) atTop 0) :
    TendstoInMeasure μ (fun n ω => A n ω * B n ω * C n ω - a n * b n * c n) atTop 0 := by
  have hBb : IsBoundedInProbability μ B := by
    have h := (IsBoundedInProbability.of_tendstoInMeasure hB).add
      (isBoundedInProbability_const (μ := μ) hb)
    simpa using h
  have hCb : IsBoundedInProbability μ C := by
    have h := (IsBoundedInProbability.of_tendstoInMeasure hC).add
      (isBoundedInProbability_const (μ := μ) hc)
    simpa using h
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans (ha 0)
  have t1 : TendstoInMeasure μ (fun n ω => C n ω * (B n ω * (A n ω - a n))) atTop 0 :=
    tendstoInMeasure_zero_mul_of_isBoundedInProbability hCb
      (tendstoInMeasure_zero_mul_of_isBoundedInProbability hBb hA)
  have t2 : TendstoInMeasure μ (fun n ω => a n * (C n ω * (B n ω - b n))) atTop 0 :=
    tendstoInMeasure_zero_const_mul (tendstoInMeasure_zero_mul_of_isBoundedInProbability hCb hB)
      ha
  have t3 : TendstoInMeasure μ (fun n ω => (a n * b n) * (C n ω - c n)) atTop 0 :=
    tendstoInMeasure_zero_const_mul hC (C := Ma * Mb) fun n => by
      rw [abs_mul]; exact mul_le_mul (ha n) (hb n) (abs_nonneg _) hMa
  refine (tendstoInMeasure_zero_add (tendstoInMeasure_zero_add t1 t2) t3).congr_left
    fun n => Eventually.of_forall fun ω => ?_
  simp only
  ring

/-- `|xy|^{q/2} ≤ (|x|^q + |y|^q)/2`. -/
theorem abs_mul_rpow_half_le (x y : ℝ) {q : ℝ} :
    |x * y| ^ (q / 2) ≤ (|x| ^ q + |y| ^ q) / 2 := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hx : (|x| ^ (q / 2)) ^ 2 = |x| ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hy : (|y| ^ (q / 2)) ^ 2 = |y| ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  nlinarith [sq_nonneg (|x| ^ (q / 2) - |y| ^ (q / 2))]

/-- The entries of `M⁻¹` are bounded by `c⁻¹` when `c ‖v‖ ≤ ‖M v‖` (sup norms), `c > 0`. -/
theorem abs_inv_apply_le_of_le_norm_mulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hM : ∀ v, c * ‖v‖ ≤ ‖M *ᵥ v‖) (i l : Fin d) : |M⁻¹ i l| ≤ c⁻¹ := by
  classical
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc hM)
  set e : Fin d → ℝ := Pi.single l 1 with he
  have h1 := hM (M⁻¹ *ᵥ e)
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1
  have hen : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [he, Pi.single_apply, Real.norm_eq_abs]
    split_ifs <;> simp
  have hcoord : |M⁻¹ i l| ≤ ‖M⁻¹ *ᵥ e‖ := by
    have : (M⁻¹ *ᵥ e) i = M⁻¹ i l := by simp [he, mulVec, dotProduct, Pi.single_apply]
    rw [← this]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (M⁻¹ *ᵥ e) i
  have h2 : c * |M⁻¹ i l| ≤ 1 := (mul_le_mul_of_nonneg_left hcoord hc.le).trans (h1.trans hen)
  calc |M⁻¹ i l| = c⁻¹ * (c * |M⁻¹ i l|) := by field_simp
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
    _ = c⁻¹ := mul_one _

end Rules

/-! ### The matrix variance estimator -/

section Estimator

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- The pooled score covariance estimate `Ω̂ = K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ, η̂_{0,k}) ψ(W; θ, η̂_{0,k})′]`
of Theorem 3.2, p. C27. -/
noncomputable def dmlScoreCovEstVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b => (K : ℝ)⁻¹ * ∑ k, foldMean y k
    (fun w => vecScore ψa ψb θ (z k) w a * vecScore ψa ψb θ (z k) w b)

/-- **The variance estimator of Theorem 3.2** (p. C27), vector case:
`σ̂² = Ĵ₀⁻¹ Ω̂ (Ĵ₀⁻¹)′`, with `Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})` (`dmlJacobianVec`) and Mathlib's
matrix inverse (`0` for a singular matrix). Evaluated at `θ = θ̃` (DML1 or DML2). -/
noncomputable def dmlVarianceEstVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (dmlJacobianVec ψa y z)⁻¹ * dmlScoreCovEstVec ψa ψb y z θ * ((dmlJacobianVec ψa y z)⁻¹)ᵀ

/-- `(A B C′)ₐ_b = ∑ₚ ∑ₘ Aₐₘ Bₘₚ C_bₚ`. -/
theorem mul_mul_transpose_apply (A B C : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    (A * B * Cᵀ) a b = ∑ p, ∑ m, A a m * B m p * C b p := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]

/-- A linear combination of fold means. -/
theorem foldMean_const_mul_sum_add {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) (α β : ℝ)
    (c : Fin d → ℝ) (g : Fin d → 𝒲 → ℝ) (h : 𝒲 → ℝ) :
    foldMean y k (fun w => α * ∑ l, c l * g l w + β * h w) =
      α * ∑ l, c l * foldMean y k (g l) + β * foldMean y k h := by
  unfold foldMean
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
  · refine Finset.sum_congr rfl fun _ _ => ?_; ring
  · ring

end Estimator


/-! ### Theorem 3.2, vector case -/

section Theorem32Vec

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- `|Ωₙ,ₐ_b| ≤ 1 + c₁^q` under `VecLinearScoreAssumptions`. -/
theorem VecLinearScoreAssumptions.abs_vecScoreCov_le
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) (a b : Fin d) :
    |vecScoreCov P ψa ψb θ₀ η₀ n a b| ≤ 1 + c₁ ^ q := by
  set ψ := vecScore ψa ψb (θ₀ n) (η₀ n)
  have ha := hA.memLp_score n a _ (hA.mem_T n)
  have hb := hA.memLp_score n b _ (hA.mem_T n)
  calc |∫ w, ψ w a * ψ w b ∂(P n)| ≤ ∫ w, |ψ w a * ψ w b| ∂(P n) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, (ψ w a ^ 2 + ψ w b ^ 2) / 2 ∂(P n) := by
        refine integral_mono (ha.integrable_mul hb).abs
          ((ha.integrable_sq.add hb.integrable_sq).div_const 2) fun w => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|ψ w a| - |ψ w b|), sq_abs (ψ w a), sq_abs (ψ w b)]
    _ = ((∫ w, ψ w a ^ 2 ∂(P n)) + ∫ w, ψ w b ^ 2 ∂(P n)) / 2 := by
        rw [integral_div, integral_add ha.integrable_sq hb.integrable_sq]
    _ ≤ 1 + c₁ ^ q := by
        have := hA.integral_score_sq_le n a
        have := hA.integral_score_sq_le n b
        linarith

/-- **The bound (A.25)** on `I_{kab,2}` (proof of Theorem 3.2, p. C58), `o_P(1)` form:
`E_{n,k}[ψₐ(W; θ₀, η₀) ψ_b(W; θ₀, η₀)] − Pₙ[ψₐ ψ_b] → 0` in probability, from the weak law
with `p = q/2 > 1` and `|ψₐψ_b|^{q/2} ≤ (|ψₐ|^q + |ψ_b|^q)/2`. -/
theorem tendstoInMeasure_foldMean_score_mul_sub (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (hq : 2 < q) (k : Fin K)
    (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k
      (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w a * vecScore ψa ψb (θ₀ n) (η₀ n) w b) -
        vecScoreCov P ψa ψb θ₀ η₀ n a b) atTop 0 := by
  have hia : ∀ n, Integrable (fun w => |vecScore ψa ψb (θ₀ n) (η₀ n) w a| ^ q) (P n) :=
    fun n => hA.integrable_score n a _ (hA.mem_T n)
  have hib : ∀ n, Integrable (fun w => |vecScore ψa ψb (θ₀ n) (η₀ n) w b| ^ q) (P n) :=
    fun n => hA.integrable_score n b _ (hA.mem_T n)
  have hm : ∀ n, Measurable fun w =>
      vecScore ψa ψb (θ₀ n) (η₀ n) w a * vecScore ψa ψb (θ₀ n) (η₀ n) w b := fun n =>
    (hA.measurable_score (θ₀ n) a (η₀ n)).mul (hA.measurable_score (θ₀ n) b (η₀ n))
  exact tendstoInMeasure_mean_sub_integral_of_rpow P
    (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (f := fun n w => vecScore ψa ψb (θ₀ n) (η₀ n) w a * vecScore ψa ψb (θ₀ n) (η₀ n) w b)
    hm (p := q / 2) (C := c₁ ^ q) (by linarith)
    (fun n => (((hia n).add (hib n)).div_const 2).mono'
      ((continuous_abs.measurable.comp (hm n)).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_mul_rpow_half_le _ _))
    (fun n => by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun w =>
        Real.rpow_nonneg (abs_nonneg _) _) (((hia n).add (hib n)).div_const 2)
        (Eventually.of_forall fun w => abs_mul_rpow_half_le _ _)).trans ?_
      rw [integral_div]
      simp only [Pi.add_apply]
      rw [integral_add (hia n) (hib n)]
      have := hA.moment_score n a _ (hA.mem_T n)
      have := hA.moment_score n b _ (hA.mem_T n)
      linarith)

/-- `E_{n,k} ψᵃₐₗ(W; η̂_{0,k})² = O_P(1)` (the first term of (A.26), p. C59). -/
theorem isBoundedInProbability_foldMean_ψa_sq_vec (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K)
    (a l : Fin d) :
    IsBoundedInProbability μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w a l ^ 2)) :=
  isBoundedInProbability_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (Z := fun n => Z n k) (fun n => hS.measurable_nuisance n k)
    (fun n => hS.indepFun_nuisance n k) hA.measurableSet_T (hZT k)
    (h := fun _ z w => ψa z w a l ^ 2) (fun _ => (hA.measurable_ψa a l).pow_const 2)
    (fun _ _ _ => sq_nonneg _) (fun n z hz => (hA.memLp_ψa n a l z hz).integrable_sq)
    (C := 1 + c₁ ^ q) (fun n z hz => hA.integral_ψa_sq_le n a l z hz)

/-- `E_{n,k}(ψₐ(W; θ₀, η̂_{0,k}) − ψₐ(W; θ₀, η₀))² → 0` in probability (the second term of
(A.26), p. C59). -/
theorem tendstoInMeasure_foldMean_score_diff_sq_vec (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K)
    (a : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k (fun w =>
      (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2))
      atTop 0 :=
  tendstoInMeasure_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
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
    (v := fun n => δ n ^ 2) (by simpa using hA.tendsto_δ.pow 2)
    (fun n z hz => hA.rate_score n a z hz)

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] in
theorem vecScore_sub_vecScore (θ θ' : Fin d → ℝ) (z : 𝒵) (w : 𝒲) (a : Fin d) :
    vecScore ψa ψb θ z w a - vecScore ψa ψb θ' z w a = ∑ l, (θ l - θ' l) * ψa z w a l := by
  simp only [vecScore, Pi.add_apply, mulVec, dotProduct]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The bound on `R_N`** (pp. C59–C60, (A.26)–(A.27)), `o_P(1)` form: for any `θ̃` with
`θ̃ − θ₀ → 0` in probability, `E_{n,k}(ψₐ(W; θ̃, η̂_{0,k}) − ψₐ(W; θ₀, η₀))² → 0`. -/
theorem tendstoInMeasure_foldMean_estScore_diff_sq_vec (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0) (k : Fin K)
    (a : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k (fun w =>
      (vecScore ψa ψb (θh n ω) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2))
      atTop 0 := by
  set F2 : Fin d → ℕ → Ω → ℝ := fun l n ω =>
    foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w a l ^ 2) with hF2
  set F3 : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k (fun w =>
    (vecScore ψa ψb (θ₀ n) (Z n k ω) w a - vecScore ψa ψb (θ₀ n) (η₀ n) w a) ^ 2) with hF3
  have hY : TendstoInMeasure μ (fun n ω => 2 * d * ∑ l, (θh n ω l - θ₀ n l) ^ 2 * F2 l n ω +
      2 * F3 n ω) atTop 0 := by
    refine tendstoInMeasure_zero_add ?_ (tendstoInMeasure_zero_const_mul (c := fun _ => 2)
      (C := 2) (tendstoInMeasure_foldMean_score_diff_sq_vec hS hA hZT k a) fun _ => by
        norm_num)
    refine tendstoInMeasure_zero_const_mul (c := fun _ => 2 * (d : ℝ)) (C := |2 * (d : ℝ)|)
      (tendstoInMeasure_zero_sum _ fun l _ => ?_) fun _ => le_rfl
    have h2 : TendstoInMeasure μ (fun n ω => (θh n ω l - θ₀ n l) * (θh n ω l - θ₀ n l))
        atTop 0 := tendstoInMeasure_zero_mul_of_isBoundedInProbability
      (IsBoundedInProbability.of_tendstoInMeasure (hθ l)) (hθ l)
    have h3 := tendstoInMeasure_zero_mul_of_isBoundedInProbability
      (isBoundedInProbability_foldMean_ψa_sq_vec hS hA hZT k a l) h2
    refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hF2]; ring
  refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => Set.univ) (by simp) hY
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

/-- **The bound (A.23)** (proof of Theorem 3.2, pp. C58–C60), vector case, `o_P(1)` form, fold
`k`, entry `(a, b)`: for any `θ̃` with `θ̃ − θ₀ → 0` in probability,
`E_{n,k}[ψₐ(W; θ̃, η̂_{0,k}) ψ_b(W; θ̃, η̂_{0,k})] − Pₙ[ψₐ ψ_b] → 0`. The proof follows the
paper: `I_{kab,2}` by the weak law, and `I_{kab,1}` by Cauchy–Schwarz with `R_N → 0`. -/
theorem tendstoInMeasure_foldMean_estScore_mul_sub (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (hq : 2 < q)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0) (k : Fin K)
    (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k
      (fun w => vecScore ψa ψb (θh n ω) (Z n k ω) w a * vecScore ψa ψb (θh n ω) (Z n k ω) w b) -
        vecScoreCov P ψa ψb θ₀ η₀ n a b) atTop 0 := by
  set ψ₀ : ℕ → 𝒲 → Fin d → ℝ := fun n => vecScore ψa ψb (θ₀ n) (η₀ n) with hψ₀
  set ψh : ℕ → Ω → 𝒲 → Fin d → ℝ := fun n ω => vecScore ψa ψb (θh n ω) (Z n k ω) with hψh
  set R : Fin d → ℕ → Ω → ℝ := fun c n ω => foldMean (fun j => X n j ω) k
    (fun w => (ψh n ω w c - ψ₀ n w c) ^ 2) with hRdef
  set S : Fin d → ℕ → Ω → ℝ := fun c n ω => foldMean (fun j => X n j ω) k
    (fun w => ψ₀ n w c ^ 2) with hSdef
  have hR : ∀ c, TendstoInMeasure μ (R c) atTop 0 := fun c =>
    tendstoInMeasure_foldMean_estScore_diff_sq_vec hS hA hZT hθ k c
  have hS0 : ∀ c, IsBoundedInProbability μ (S c) := fun c => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure
      (tendstoInMeasure_foldMean_score_mul_sub hS hA hq k c c)).add
      (isBoundedInProbability_const (μ := μ) (a := fun n => vecScoreCov P ψa ψb θ₀ η₀ n c c)
        (C := 1 + c₁ ^ q) fun n => hA.abs_vecScoreCov_le n c c)
    have heq : (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k
        (fun w => ψ₀ n w c * ψ₀ n w c) - vecScoreCov P ψa ψb θ₀ η₀ n c c +
          vecScoreCov P ψa ψb θ₀ η₀ n c c) = S c := by
      funext n ω; simp only [hSdef, sq, sub_add_cancel]
    rw [← heq]; exact h
  have hsR : ∀ c, TendstoInMeasure μ (fun n ω => Real.sqrt (R c n ω)) atTop 0 := fun c =>
    tendstoInMeasure_zero_sqrt (hR c)
  have hY : TendstoInMeasure μ (fun n ω => Real.sqrt (R a n ω) * Real.sqrt (R b n ω) +
      Real.sqrt (S b n ω) * Real.sqrt (R a n ω) + Real.sqrt (S a n ω) * Real.sqrt (R b n ω))
      atTop 0 :=
    tendstoInMeasure_zero_add (tendstoInMeasure_zero_add
      (tendstoInMeasure_zero_mul_of_isBoundedInProbability
        (IsBoundedInProbability.of_tendstoInMeasure (hsR a)) (hsR b))
      (tendstoInMeasure_zero_mul_of_isBoundedInProbability (hS0 b).sqrt (hsR a)))
      (tendstoInMeasure_zero_mul_of_isBoundedInProbability (hS0 a).sqrt (hsR b))
  have hΔ : TendstoInMeasure μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψh n ω w a * ψh n ω w b) -
        foldMean (fun j => X n j ω) k (fun w => ψ₀ n w a * ψ₀ n w b)) atTop 0 := by
    refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => Set.univ) (by simp) hY
      (Eventually.of_forall fun n ω _ => ?_)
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
  refine (tendstoInMeasure_zero_add hΔ
    (tendstoInMeasure_foldMean_score_mul_sub hS hA hq k a b)).congr_left fun n =>
      Eventually.of_forall fun ω => ?_
  simp only [hψh, hψ₀]
  ring


/-- **The bound (A.23)** (pp. C58–C60), vector case, averaged over the folds:
`Ω̂ₐ_b − Ωₙ,ₐ_b → 0` in probability for any `θ̃` with `θ̃ − θ₀ → 0` in probability. -/
theorem tendstoInMeasure_dmlScoreCovEstVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (hq : 2 < q)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0) (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlScoreCovEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        vecScoreCov P ψa ψb θ₀ η₀ n a b) atTop 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
    (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
      tendstoInMeasure_foldMean_estScore_mul_sub hS hA hq hZT hθ k a b) fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dmlScoreCovEstVec]
  exact inv_mul_sum_sub_const hK0 _ _

/-- `Ĵ₀⁻¹ − J₀⁻¹ → 0` in probability entrywise (Step 1 of the proof of Theorem 3.1, (A.10),
p. C54, in `o_P(1)` form). The proof bounds the entries of `Ĵ₀⁻¹` by `2/c₀` on an event of
probability tending to one. -/
theorem tendstoInMeasure_inv_dmlJacobianVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (i l : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω))⁻¹ i l -
        (vecJacobian P ψa η₀ n)⁻¹ i l) atTop 0 := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Jh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) with hJh
  have hJconv : ∀ i l, TendstoInMeasure μ (fun n ω => Jh n ω i l - J n i l) atTop 0 :=
    tendstoInMeasure_dmlJacobianVec_sub hK hS hA hZT
  set a : ℝ := c₀ / (2 * (d + 1)) with ha
  have ha0 : 0 < a := by positivity
  set G : ℕ → Set Ω := fun n => {ω | ∀ i l, |Jh n ω i l - J n i l| < a} with hG
  have hGc : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ p : Fin d × Fin d,
        μ {ω | a ≤ |Jh n ω p.1 p.2 - J n p.1 p.2|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (p : Fin d × Fin d) _ =>
        (tendstoInMeasure_zero_iff_abs.1 (hJconv p.1 p.2)) a ha0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le μ _)
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, l, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨(i, l), h⟩
  have hlow : ∀ n, ∀ ω ∈ G n, ∀ v, c₀ / 2 * ‖v‖ ≤ ‖Jh n ω *ᵥ v‖ := fun n ω hω v =>
    le_norm_mulVec_of_abs_sub_le hc₀ (hA.jacobian_lower n) (fun i l => (hω i l).le) v
  have hY : TendstoInMeasure μ (fun n ω => (c₀ / 2)⁻¹ * c₀⁻¹ *
      ∑ m, ∑ p, |Jh n ω m p - J n m p|) atTop 0 :=
    tendstoInMeasure_zero_const_mul (c := fun _ => (c₀ / 2)⁻¹ * c₀⁻¹)
      (C := |(c₀ / 2)⁻¹ * c₀⁻¹|) (tendstoInMeasure_zero_sum _ fun m _ =>
        tendstoInMeasure_zero_sum _ fun p _ => tendstoInMeasure_zero_abs (hJconv m p))
      fun _ => le_rfl
  refine tendstoInMeasure_zero_of_abs_le_on hGc hY (Eventually.of_forall fun n ω hω => ?_)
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

/-- **Theorem 3.2** (p. C27; proof pp. C57–C60), vector case, consistency form, along an
arbitrary sequence of laws: under the cross-fitting scheme, `VecLinearScoreAssumptions` with
`q > 2` and `Pr(η̂_{0,k} ∉ T_N) → 0`, for any `θ̃` with `θ̃ − θ₀ → 0` in probability,
every entry of `σ̂² − σ²` tends to `0` in probability, where
`σ̂² = Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃, η̂_{0,k}) ψ(W; θ̃, η̂_{0,k})′] (Ĵ₀⁻¹)′`. The paper states
the rate `O_P(ϱ_N)`; here the remainder is `o_P(1)`. Assumption 3.2(d) is not used. -/
theorem tendstoInMeasure_dmlVarianceEstVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (hq : 2 < q)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hθ : ∀ l, TendstoInMeasure μ (fun n ω => θh n ω l - θ₀ n l) atTop 0) (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0 := by
  have hc₀ := hA.c₀_pos
  set Ji : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => (vecJacobian P ψa η₀ n)⁻¹ with hJi
  set Jhi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω))⁻¹ with hJhi
  set Om : ℕ → Matrix (Fin d) (Fin d) ℝ := vecScoreCov P ψa ψb θ₀ η₀ with hOm
  set Omh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlScoreCovEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hOmh
  have hbJ : ∀ n i l, |Ji n i l| ≤ c₀⁻¹ := fun n i l =>
    abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l
  have hsum : TendstoInMeasure μ (fun n ω => ∑ p, ∑ m,
      (Jhi n ω a m * Omh n ω m p * Jhi n ω b p - Ji n a m * Om n m p * Ji n b p)) atTop 0 :=
    tendstoInMeasure_zero_sum _ fun p _ => tendstoInMeasure_zero_sum _ fun m _ =>
      tendstoInMeasure_mul_mul_sub (fun n => hbJ n a m) (fun n => hA.abs_vecScoreCov_le n m p)
        (fun n => hbJ n b p) (tendstoInMeasure_inv_dmlJacobianVec_sub hK hS hA hZT a m)
        (tendstoInMeasure_dmlScoreCovEstVec_sub hK hS hA hq hZT hθ m p)
        (tendstoInMeasure_inv_dmlJacobianVec_sub hK hS hA hZT b p)
  refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dmlVarianceEstVec, dmlVarianceVec, mul_mul_transpose_apply,
    ← Finset.sum_sub_distrib]
  rfl

/-- Under the Jacobian-form expansion of Theorem 3.1 and `VecLinearScoreAssumptions`, every
coordinate of `√N (θ̃ − θ₀)` is bounded in probability. -/
theorem isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    (i : Fin d) :
    IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω i - θ₀ n i)) := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set L : ℕ → Ω → Fin d → ℝ := fun n ω l =>
    (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l with hL
  set w : ℕ → Ω → Fin d → ℝ := fun n ω l =>
    (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) l + L n ω l with hw'
  have hLb : ∀ l, IsBoundedInProbability μ (fun n ω => L n ω l) := fun l => by
    have h := (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_empProc_fold hS.measurable_sample hS.iIndepFun_sample
        hS.map_sample k (fun n => hA.memLp_score n l _ (hA.mem_T n))
        (fun n => hA.integral_score_sq_le n l)).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
    have heq : (fun (n : ℕ) ω => (Real.sqrt K)⁻¹ * ∑ k, empProc (P n)
        (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w l) (foldSample (fun j => X n j ω) k)) =
        fun n ω => L n ω l := by
      funext n ω
      exact sum_empProc_foldSample_eq (P n) (hA.integral_score n l) (fun j => X n j ω)
    rw [← heq]; exact h
  have hwb : ∀ l, IsBoundedInProbability μ (fun n ω => w n ω l - L n ω l) := fun l => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure (hw l)).add
      ((hLb l).const_mul (c := fun _ => -1) (C := 1) fun _ => by simp)
    refine (show IsBoundedInProbability μ _ from h) |> fun h' => ?_
    have heq : (fun (n : ℕ) ω => w n ω l + -1 * L n ω l) = fun n ω => w n ω l - L n ω l := by
      funext n ω; ring
    exact heq ▸ h'
  have hsum := IsBoundedInProbability.sum Finset.univ fun l _ =>
    (hwb l).const_mul (c := fun n => (J n)⁻¹ i l) (C := c₀⁻¹) fun n =>
      abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l
  have heq : (fun (n : ℕ) ω => ∑ l, (J n)⁻¹ i l * (w n ω l - L n ω l)) =
      fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω i - θ₀ n i) := by
    funext n ω
    have hdet : IsUnit (J n).det :=
      (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc₀ (hA.jacobian_lower n))
    have hwL : (fun l => w n ω l - L n ω l) = J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n)) := by
      funext l; simp only [hw']; ring
    have h1 : ∑ l, (J n)⁻¹ i l * (w n ω l - L n ω l) =
        ((J n)⁻¹ *ᵥ fun l => w n ω l - L n ω l) i := rfl
    rw [h1, hwL, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    simp
  rw [← heq]; exact hsum

/-- **Consistency of the DML estimator, vector case** (from Theorem 3.1): under the
Jacobian-form expansion, `θ̃ − θ₀ → 0` in probability, coordinatewise. -/
theorem tendstoInMeasure_sub_of_vecJacobian_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    (i : Fin d) :
    TendstoInMeasure μ (fun n ω => θh n ω i - θ₀ n i) atTop 0 := by
  have h := tendstoInMeasure_zero_mul_of_isBoundedInProbability
    (isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA hw i)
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

/-- **Theorem 3.2** (p. C27), vector case, for the DML2 estimator: every entry of `σ̂² − σ²`
tends to `0` in probability, under the hypotheses of Theorem 3.1 for DML2
(`tendstoInMeasure_vecJacobian_mulVec_dml2_add`) and `q > 2`. -/
theorem tendstoInMeasure_dmlVarianceEstVec_sub_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hq : 2 < q) (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) a b -
        dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0 :=
  tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA hq hZT
    (tendstoInMeasure_sub_of_vecJacobian_expansion hK hS hA
      (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA hZT hε fun n ω hu =>
        (hθ n ω).norm_le hu)) a b

/-- **Theorem 3.2** (p. C27), vector case, for the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`. -/
theorem tendstoInMeasure_dmlVarianceEstVec_sub_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hq : 2 < q) (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ • ∑ k, θc n ω k) a b - dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0 :=
  tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA hq hZT
    (tendstoInMeasure_sub_of_vecJacobian_expansion hK hS hA
      (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA hZT hε hθ)) a b

end Theorem32Vec


/-! ### Measurability of the variance estimator -/

section Measurability

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_det_of_forall {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i l, Measurable fun ω => M ω i l) : Measurable fun ω => (M ω).det := by
  simp only [det_apply]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_smul _

theorem measurable_inv_apply_of_forall {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i l, Measurable fun ω => M ω i l) (i l : Fin d) :
    Measurable fun ω => (M ω)⁻¹ i l := by
  classical
  have heq : (fun ω => (M ω)⁻¹ i l) =
      fun ω => ((M ω).det)⁻¹ * ((M ω).updateRow l (Pi.single i 1)).det := by
    funext ω
    rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  rw [heq]
  refine (measurable_det_of_forall hM).inv.mul (measurable_det_of_forall fun r c => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hM r c

variable {𝒲 𝒵 : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] {K : ℕ}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ}

theorem measurable_dmlVarianceEstVec_apply {n : ℕ}
    (ha : ∀ i l, Measurable (Function.uncurry fun z w => ψa z w i l))
    (hb : ∀ i, Measurable (Function.uncurry fun z w => ψb z w i))
    {X : Fin K × Fin n → Ω → 𝒲} (hX : ∀ j, Measurable (X j)) {Z : Fin K → Ω → 𝒵}
    (hZ : ∀ k, Measurable (Z k)) {θh : Ω → Fin d → ℝ} (hθ : Measurable θh) (a b : Fin d) :
    Measurable fun ω =>
      dmlVarianceEstVec ψa ψb (fun j => X j ω) (fun k => Z k ω) (θh ω) a b := by
  have hψa : ∀ k i' i l, Measurable fun ω => ψa (Z k ω) (X (k, i') ω) i l := fun k i' i l =>
    (ha i l).comp ((hZ k).prodMk (hX (k, i')))
  have hJ : ∀ i l, Measurable fun ω => dmlJacobianVec ψa (fun j => X j ω) (fun k => Z k ω) i l :=
    fun i l => by
      simp only [dmlJacobianVec, foldMean]
      exact (Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i' _ =>
        hψa k i' i l).const_mul _).const_mul _
  have hs : ∀ k i' c, Measurable fun ω => vecScore ψa ψb (θh ω) (Z k ω) (X (k, i') ω) c :=
    fun k i' c => by
      simp only [vecScore, Pi.add_apply, mulVec, dotProduct]
      exact (Finset.measurable_sum _ fun l _ => (hψa k i' c l).mul
        ((measurable_pi_apply l).comp hθ)).add ((hb c).comp ((hZ k).prodMk (hX (k, i'))))
  have hO : ∀ m p, Measurable fun ω =>
      dmlScoreCovEstVec ψa ψb (fun j => X j ω) (fun k => Z k ω) (θh ω) m p := fun m p => by
    simp only [dmlScoreCovEstVec, foldMean]
    exact (Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i' _ =>
      (hs k i' m).mul (hs k i' p)).const_mul _).const_mul _
  simp only [dmlVarianceEstVec, mul_mul_transpose_apply]
  exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun m _ =>
    ((measurable_inv_apply_of_forall hJ a m).mul (hO m p)).mul
      (measurable_inv_apply_of_forall hJ b p)

end Measurability

/-! ### Corollary 3.1 for a linear combination `ℓ′θ₀` -/

section Corollary31Vec

variable {d : ℕ}

/-- If `‖J v‖₂² ≤ B ‖v‖₂²` for all `v` (`B ≥ 0`), then also `‖J′ u‖₂² ≤ B ‖u‖₂²`. -/
theorem vecMul_dotProduct_vecMul_le {J : Matrix (Fin d) (Fin d) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ v, (J *ᵥ v) ⬝ᵥ (J *ᵥ v) ≤ B * (v ⬝ᵥ v)) (u : Fin d → ℝ) :
    (u ᵥ* J) ⬝ᵥ (u ᵥ* J) ≤ B * (u ⬝ᵥ u) := by
  set w := u ᵥ* J
  have hX0 : 0 ≤ w ⬝ᵥ w := by simpa using dotProduct_self_star_nonneg w
  have hu0 : 0 ≤ u ⬝ᵥ u := by simpa using dotProduct_self_star_nonneg u
  have hXe : w ⬝ᵥ w = u ⬝ᵥ (J *ᵥ w) := by rw [dotProduct_mulVec]
  have h1 := sq_dotProduct_le_mul u (J *ᵥ w)
  rw [← hXe] at h1
  have h2 : (w ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (B * (w ⬝ᵥ w)) :=
    h1.trans (mul_le_mul_of_nonneg_left (hJ w) hu0)
  rcases hX0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- **The upper bound on `J₀`** implied by the moment bound of Assumption 3.2(b): since
`J₀,ᵢₗ² ≤ Pₙ (ψᵃᵢₗ)² ≤ 1 + c₁^q`, Cauchy–Schwarz gives
`(J₀ v)′(J₀ v) ≤ d² (1 + c₁^q) v′v`. This replaces the upper bound on the singular values of
`J₀` in Assumption 3.1(e) (up to the constant). -/
theorem VecLinearScoreAssumptions.dotProduct_vecJacobian_mulVec_le
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) (v : Fin d → ℝ) :
    (vecJacobian P ψa η₀ n *ᵥ v) ⬝ᵥ (vecJacobian P ψa η₀ n *ᵥ v) ≤
      ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) * (v ⬝ᵥ v) := by
  set J := vecJacobian P ψa η₀ n
  have hent : ∀ i l, J i l ^ 2 ≤ 1 + c₁ ^ q := fun i l => by
    have hL := hA.memLp_ψa n i l _ (hA.mem_T n)
    have hv := variance_eq_sub hL
    have h0 := variance_nonneg (fun w => ψa (η₀ n) w i l) (P n)
    have hsq := hA.integral_ψa_sq_le n i l _ (hA.mem_T n)
    show (∫ w, ψa (η₀ n) w i l ∂(P n)) ^ 2 ≤ _
    simp only [Pi.pow_apply] at hv
    linarith
  have hrow : ∀ i, (fun l => J i l) ⬝ᵥ (fun l => J i l) ≤ d * (1 + c₁ ^ q) := fun i => by
    simp only [dotProduct, ← sq]
    calc ∑ l, J i l ^ 2 ≤ ∑ _l : Fin d, (1 + c₁ ^ q) := Finset.sum_le_sum fun l _ => hent i l
      _ = d * (1 + c₁ ^ q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv0 : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_self_star_nonneg v
  have hi : ∀ i, (J *ᵥ v) i ^ 2 ≤ d * (1 + c₁ ^ q) * (v ⬝ᵥ v) := fun i =>
    (sq_dotProduct_le_mul (fun l => J i l) v).trans (mul_le_mul_of_nonneg_right (hrow i) hv0)
  calc (J *ᵥ v) ⬝ᵥ (J *ᵥ v) = ∑ i, (J *ᵥ v) i ^ 2 := by simp only [dotProduct, sq]
    _ ≤ ∑ _i : Fin d, d * (1 + c₁ ^ q) * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ => hi i
    _ = ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) * (v ⬝ᵥ v) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [MeasurableSpace Ω] [MeasurableSpace 𝒵] [IsProbabilityMeasure μ]
  [∀ n, IsProbabilityMeasure (P n)] in
/-- `ℓ′σ²ℓ = u′ Ωₙ u` with `u = (J₀⁻¹)′ ℓ`. -/
theorem dotProduct_dmlVarianceVec_mulVec (n : ℕ) (ℓ : Fin d → ℝ) :
    ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) =
      (ℓ ᵥ* (vecJacobian P ψa η₀ n)⁻¹) ⬝ᵥ
        (vecScoreCov P ψa ψb θ₀ η₀ n *ᵥ (ℓ ᵥ* (vecJacobian P ψa η₀ n)⁻¹)) := by
  rw [vecMul_dotProduct_mulVec_vecMul]; rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- **The lower bound on `ℓ′σ²ℓ`** (Step 5 of the proof of Theorem 3.1, p. C56): under
Assumption 3.2(d) and the moment bound on `ψᵃ`, `c₀ ℓ′ℓ ≤ d² (1 + c₁^q) ℓ′σ²ℓ`. The paper
uses the upper bound `c₁` on the singular values of `J₀` (Assumption 3.1(e)), which gives the
constant `c₁²`; here the bound on `J₀` comes from `dotProduct_vecJacobian_mulVec_le`. -/
theorem VecCLTAssumptions.mul_dotProduct_le_dmlVarianceVec
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) (ℓ : Fin d → ℝ) :
    c₀ * (ℓ ⬝ᵥ ℓ) ≤ ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) *
      (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)) := by
  set J := vecJacobian P ψa η₀ n
  set u := ℓ ᵥ* J⁻¹
  have hc1 : 0 ≤ (d : ℝ) ^ 2 * (1 + c₁ ^ q) := by
    have := hA.integral_ψa_sq_le
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    · refine mul_nonneg (sq_nonneg _) (le_trans (integral_nonneg fun w => sq_nonneg _)
        (hA.integral_ψa_sq_le n ⟨0, hd⟩ ⟨0, hd⟩ _ (hA.mem_T n)))
  have hdet : IsUnit J.det := (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
  have hl : u ᵥ* J = ℓ := by rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
  have h1 := vecMul_dotProduct_vecMul_le hc1
    (hA.toVecLinearScoreAssumptions.dotProduct_vecJacobian_mulVec_le n) u
  rw [hl] at h1
  have h2 := hA.variance_lower n u
  rw [dotProduct_dmlVarianceVec_mulVec]
  nlinarith [hA.c₀_pos]

/-- **Coverage from a studentized limit** (the last step of Corollary 3.1, p. C27): if
`√N Eₙ / Vₙ^{1/2} ⇝ N(0, 1)`, the studentized statistics are measurable and
`Pr(Vₙ ≤ 0) → 0`, then `Pr(|Eₙ| ≤ z (Vₙ/N)^{1/2}) → Pr(|G| ≤ z)` for every `z ≥ 0`,
`N = K n`. -/
theorem tendsto_measure_abs_le_of_studentized (hK : 0 < K) {E V : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * E n ω /
      Real.sqrt (V n ω)) atTop id (fun _ => μ) (gaussianReal 0 1))
    (hTm : ∀ n : ℕ, Measurable fun ω => Real.sqrt (K * n) * E n ω / Real.sqrt (V n ω))
    (hE : Tendsto (fun n => μ {ω | V n ω ≤ 0}) atTop (𝓝 0)) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |E n ω| ≤ z * Real.sqrt (V n ω / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  set tS : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) * E n ω / Real.sqrt (V n ω) with htS
  have hport : Tendsto (fun n => μ (tS n ⁻¹' Set.Icc (-z) z)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
      (E := Set.Icc (-z) z) (by
        simp only [Measure.coe_toProbabilityMeasure, Measure.map_id]
        rw [frontier_Icc (by linarith)]
        exact (Set.toFinite _).measure_zero _)
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h
    refine h.congr fun n => ?_
    rw [Measure.map_apply (hTm n) measurableSet_Icc]
  set Ev : ℕ → Set Ω := fun n => {ω | V n ω ≤ 0} with hEdef
  have hequiv : ∀ n : ℕ, n ≠ 0 → ∀ ω, ω ∉ Ev n →
      (|E n ω| ≤ z * Real.sqrt (V n ω / (K * n)) ↔ ω ∈ tS n ⁻¹' Set.Icc (-z) z) := by
    intro n hn ω hω
    have hV0 : 0 < V n ω := by
      simp only [hEdef, Set.mem_ofPred_eq, not_le] at hω; exact hω
    have hs : 0 < Real.sqrt (V n ω) := Real.sqrt_pos.2 hV0
    have hr : 0 < Real.sqrt (K * n) := Real.sqrt_pos.2 (by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < K := Nat.cast_pos.2 hK
      positivity)
    rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, Real.sqrt_div hV0.le, htS]
    simp only
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hs, div_le_iff₀ hs, ← mul_div_assoc,
      le_div_iff₀ hr, mul_comm |E n ω|]
  set A : ℕ → Set Ω := fun n => {ω | |E n ω| ≤ z * Real.sqrt (V n ω / (K * n))} with hAdef
  set B : ℕ → Set Ω := fun n => tS n ⁻¹' Set.Icc (-z) z with hBdef
  have hAB : ∀ᶠ n : ℕ in atTop, μ (A n) ≤ μ (B n) + μ (Ev n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hωE : ω ∈ Ev n
    · exact Or.inr hωE
    · exact Or.inl ((hequiv n hn ω hωE).1 hω)
  have hBA : ∀ᶠ n : ℕ in atTop, μ (B n) - μ (Ev n) ≤ μ (A n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine tsub_le_iff_right.2 ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    by_cases hωE : ω ∈ Ev n
    · exact Or.inr hωE
    · exact Or.inl ((hequiv n hn ω hωE).2 hω)
  have hup : Tendsto (fun n => μ (B n) + μ (Ev n)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    simpa using hport.add hE
  have hlow : Tendsto (fun n => μ (B n) - μ (Ev n)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    simpa using ENNReal.Tendsto.sub hport hE (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hBA hAB


/-- **Theorem 3.2, second assertion, for `ℓ′θ`** (p. C27), `ℓ ≠ 0`: under the cross-fitting
scheme, `VecCLTAssumptions` and `Pr(η̂_{0,k} ∉ T_N) → 0` (the paper's upper bound on the
singular values of `J₀` is not needed; see `mul_dotProduct_le_dmlVarianceVec`), every
measurable `θ̃` with the Jacobian-form expansion of Theorem 3.1 satisfies
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} ⇝ N(0, 1)` along an arbitrary sequence of laws
(the statistic is `0` where `ℓ′σ̂²ℓ ≤ 0`). -/
theorem tendstoInDistribution_studentized_dotProduct_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) /
      Real.sqrt (ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        (θh n ω) *ᵥ ℓ))) atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hc₀ := hA.c₀_pos
  have hA' := hA.toVecLinearScoreAssumptions
  set J := vecJacobian P ψa η₀ with hJ
  set s2 : ℕ → ℝ := fun n => ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) with hs2def
  set S2 : ℕ → Ω → ℝ := fun n ω => ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω)
    (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) with hS2def
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    refine lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg ℓ) fun h => hℓ ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hlow := hA.mul_dotProduct_le_dmlVarianceVec
  have hc₁ : 0 < ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) := by
    have hs0 : 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ) := by
      rw [dotProduct_dmlVarianceVec_mulVec]
      have h1 := hA.variance_lower 0 (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      have h2 : 0 ≤ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) ⬝ᵥ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) := by
        simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      nlinarith [hA.c₀_pos]
    by_contra hB
    push Not at hB
    nlinarith [hlow 0 ℓ, hA.c₀_pos]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) with hcℓ
  have hcℓ0 : 0 < cℓ := by positivity
  have hs2 : ∀ n, cℓ ≤ s2 n := fun n => by
    rw [hcℓ, div_le_iff₀ hc₁]; linarith [hlow n ℓ]
  have hs2pos : ∀ n, 0 < s2 n := fun n => hcℓ0.trans_le (hs2 n)
  set s : ℕ → ℝ := fun n => Real.sqrt (s2 n) with hsdef
  have hspos : ∀ n, 0 < s n := fun n => Real.sqrt_pos.2 (hs2pos n)
  have hsinv : ∀ n, |(s n)⁻¹| ≤ (Real.sqrt cℓ)⁻¹ := fun n => by
    rw [abs_of_pos (inv_pos.2 (hspos n))]
    exact inv_anti₀ (Real.sqrt_pos.2 hcℓ0) (Real.sqrt_le_sqrt (hs2 n))
  -- consistency of `θ̃` and of `ℓ′σ̂²ℓ`
  have hθc := tendstoInMeasure_sub_of_vecJacobian_expansion hK hS hA' hw
  have hV : TendstoInMeasure μ (fun n ω => S2 n ω - s2 n) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA' hA.two_lt_q hZT hθc a b)
          fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hS2def, hs2def, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- the influence term in direction `ℓ`
  set u : ℕ → Fin d → ℝ := fun n => ℓ ᵥ* (J n)⁻¹ with hudef
  set Cu : ℝ := ∑ a, |ℓ a| * c₀⁻¹ with hCu
  have hub : ∀ n l, |u n l| ≤ Cu := fun n l => by
    simp only [hudef, vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) a l) (abs_nonneg _)
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun a _ => by positivity
  set cv : ℕ → Fin d → ℝ := fun n => (-(s n)⁻¹) • u n with hcv
  have hcvb : ∀ n l, |cv n l| ≤ (Real.sqrt cℓ)⁻¹ * Cu := fun n l => by
    simp only [hcv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg]
    exact mul_le_mul (hsinv n) (hub n l) (abs_nonneg _) (by positivity)
  set g : ℕ → 𝒲 → ℝ := fun n w => cv n ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w with hgdef
  have hmom := fun n => hA.integrable_and_integral_abs_dotProduct_score_rpow_le n
    (by positivity : 0 ≤ (Real.sqrt cℓ)⁻¹ * Cu) (hcvb n)
  have hVin : TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, g n (X n j ω)) atTop id (fun _ => μ) (gaussianReal 0 1) := by
    have h := tendstoInDistribution_inv_sqrt_mul_sum_of_rpow hK hS.measurable_sample
      hS.iIndepFun_sample hS.map_sample (g := g)
      (fun n => VecCLTAssumptions.measurable_dotProduct_score hA' n _) hA.two_lt_q
      (fun n => (hmom n).1) (fun n => (hmom n).2)
      (fun n => hA.integral_dotProduct_score n _) (v := 1) (fun n => by
        simp only [hgdef]
        rw [hA.integral_dotProduct_score_sq, hcv, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, hudef, ← dotProduct_dmlVarianceVec_mulVec]
        show -(s n)⁻¹ * (-(s n)⁻¹ * s2 n) = 1
        rw [hsdef]
        have h1 : Real.sqrt (s2 n) * Real.sqrt (s2 n) = s2 n := Real.mul_self_sqrt (hs2pos n).le
        have h2 : Real.sqrt (s2 n) ≠ 0 := (hspos n).ne'
        field_simp
        linarith)
    simpa using h
  -- `U = √N ℓ′(θ̃ − θ₀)/s` has the same limit
  set U : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / s n with hU
  have hUV : TendstoInMeasure μ (fun n ω => U n ω -
      (Real.sqrt (K * n))⁻¹ * ∑ j, g n (X n j ω)) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun l _ =>
      tendstoInMeasure_zero_const_mul (c := fun n => (s n)⁻¹ * u n l)
        (C := (Real.sqrt cℓ)⁻¹ * Cu) (hw l) fun n => by
          rw [abs_mul]; exact mul_le_mul (hsinv n) (hub n l) (abs_nonneg _) (by positivity)
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    have hdet : IsUnit (J n).det := (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    have hl : u n ᵥ* J n = ℓ := by
      rw [hudef]; simp only; rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    set Dv : Fin d → ℝ := Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
    set Sv : Fin d → ℝ := ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) with hSv
    have e1 : ℓ ⬝ᵥ Dv = u n ⬝ᵥ (J n *ᵥ Dv) := by rw [dotProduct_mulVec, hl]
    have e1' : ℓ ⬝ᵥ Dv = Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) := by
      rw [hDv, dotProduct_smul, smul_eq_mul]
    have e2 : ∑ j, g n (X n j ω) = -(s n)⁻¹ * (u n ⬝ᵥ Sv) := by
      simp only [hgdef, hSv, dotProduct_sum, hcv, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    have e3 : ∑ l, (s n)⁻¹ * u n l * ((J n *ᵥ Dv) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        (s n)⁻¹ * (u n ⬝ᵥ (J n *ᵥ Dv)) + (s n)⁻¹ * (Real.sqrt (K * n))⁻¹ * (u n ⬝ᵥ Sv) := by
      simp only [dotProduct, hSv, Finset.sum_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring_nf
    show ∑ l, (s n)⁻¹ * u n l * ((J n *ᵥ Dv) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) = _
    rw [e3, hU]
    simp only
    rw [e2, ← e1', e1, div_eq_inv_mul]
    ring
  have hUin : TendstoInDistribution U atTop id (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendstoInMeasure_sub _ id hVin hUV fun n =>
      ((measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
        (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div_const _).aemeasurable
  -- studentization
  have hUb : IsBoundedInProbability μ U := by
    have h := IsBoundedInProbability.sum Finset.univ fun a _ =>
      (isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA' hw a).const_mul
        (c := fun n => (s n)⁻¹ * ℓ a) (C := (Real.sqrt cℓ)⁻¹ * |ℓ a|) fun n => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hsinv n) (abs_nonneg _)
    have heq : (fun (n : ℕ) ω => ∑ a, (s n)⁻¹ * ℓ a *
        (Real.sqrt (K * n) * (θh n ω a - θ₀ n a))) = U := by
      funext n ω
      simp only [hU, dotProduct, Pi.sub_apply, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [← heq]; exact h
  have hr := tendstoInMeasure_sqrt_div_sqrt_sub_one hcℓ0 hs2 hV
  have hTU := tendstoInMeasure_zero_mul_of_isBoundedInProbability hUb hr
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hUin
    (hTU.congr_left fun n => Eventually.of_forall fun ω => ?_) fun n => ?_
  · simp only [Pi.sub_apply, hU]
    rw [mul_sub, mul_one, div_mul_div_comm, mul_comm (s n), mul_div_mul_right _ _ (hspos n).ne']
  · refine ((measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
      (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div
      (Real.continuous_sqrt.measurable.comp ?_)).aemeasurable
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun b _ => (measurable_dmlVarianceEstVec_apply hA'.measurable_ψa
        hA'.measurable_ψb (hS.measurable_sample n) (hS.measurable_nuisance n) (hθm n) a b).mul
          measurable_const)


/-- **Corollary 3.1** (p. C27) for `ℓ′θ₀`, `ℓ ≠ 0`, along an arbitrary sequence of laws: under
the hypotheses of `tendstoInDistribution_studentized_dotProduct_of_expansion`, for every
`z ≥ 0` the interval `ℓ′θ̃ ± z (ℓ′σ̂²ℓ / N)^{1/2}` covers `ℓ′θ₀` with probability tending to
`Pr(|G| ≤ z)`, `G ~ N(0, 1)`. With `z = Φ⁻¹(1 − α/2)` the limit is `1 − α`, the paper's
statement; see `tendsto_measure_abs_dotProduct_sub_le_dml2` and `_dml1`. The paper's
uniformity over `P ∈ 𝒫_N` is its own reduction to sequences and is not restated. -/
theorem tendsto_measure_abs_dotProduct_sub_le_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ θh n ω - ℓ ⬝ᵥ θ₀ n| ≤ z * Real.sqrt
      (ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) /
        (K * n))}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hc₀ := hA.c₀_pos
  have hA' := hA.toVecLinearScoreAssumptions
  set s2 : ℕ → ℝ := fun n => ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) with hs2def
  set S2 : ℕ → Ω → ℝ := fun n ω => ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω)
    (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) with hS2def
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    refine lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg ℓ) fun h => hℓ ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hlow := hA.mul_dotProduct_le_dmlVarianceVec
  have hc₁ : 0 < ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) := by
    have hs0 : 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ) := by
      rw [dotProduct_dmlVarianceVec_mulVec]
      have h1 := hA.variance_lower 0 (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      have h2 : 0 ≤ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) ⬝ᵥ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) := by
        simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      nlinarith [hA.c₀_pos]
    by_contra hB
    push Not at hB
    nlinarith [hlow 0 ℓ, hA.c₀_pos]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) with hcℓ
  have hcℓ0 : 0 < cℓ := by positivity
  have hs2 : ∀ n, cℓ ≤ s2 n := fun n => by
    rw [hcℓ, div_le_iff₀ hc₁]; linarith [hlow n ℓ]
  have hθc := tendstoInMeasure_sub_of_vecJacobian_expansion hK hS hA' hw
  have hV : TendstoInMeasure μ (fun n ω => S2 n ω - s2 n) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA' hA.two_lt_q hZT hθc a b)
          fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hS2def, hs2def, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hE : Tendsto (fun n => μ {ω | S2 n ω ≤ 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_zero_iff_abs.1 hV) _ hcℓ0) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have hω' : S2 n ω ≤ 0 := hω
    simp only [Set.mem_ofPred_eq]
    rw [abs_sub_comm]
    exact ((hs2 n).trans (by linarith)).trans (le_abs_self _)
  have hTm : ∀ n : ℕ, Measurable fun ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (S2 n ω) := fun n => by
    refine (measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
      (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div
      (Real.continuous_sqrt.measurable.comp ?_)
    simp only [hS2def, dotProduct, mulVec]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun b _ => (measurable_dmlVarianceEstVec_apply hA'.measurable_ψa
        hA'.measurable_ψb (hS.measurable_sample n) (hS.measurable_nuisance n) (hθm n) a b).mul
          measurable_const)
  have h := tendsto_measure_abs_le_of_studentized hK (E := fun n ω => ℓ ⬝ᵥ (θh n ω - θ₀ n))
    (V := S2) (tendstoInDistribution_studentized_dotProduct_of_expansion hK hS hA hZT hθm
      hw hℓ) hTm hE hz
  simpa only [dotProduct_sub] using h

/-- **Corollary 3.1** (p. C27) for `ℓ′θ₀` and the vector DML2 estimator. -/
theorem tendsto_measure_abs_dotProduct_sub_le_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ θh n ω - ℓ ⬝ᵥ θ₀ n| ≤ z * Real.sqrt
      (ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) *ᵥ ℓ) /
        (K * n))}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_dotProduct_sub_le_of_expansion hK hS hA hZT hθm
    (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      fun n ω hu => (hθ n ω).norm_le hu) hℓ hz

/-- **Corollary 3.1** (p. C27) for `ℓ′θ₀` and the vector DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`. -/
theorem tendsto_measure_abs_dotProduct_sub_le_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    {ε : ℕ → ℝ} (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k) - ℓ ⬝ᵥ θ₀ n| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ • ∑ k, θc n ω k) *ᵥ ℓ) / (K * n))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_dotProduct_sub_le_of_expansion hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (fun n => by
      have h := (Finset.measurable_sum (f := fun k ω => θc n ω k) Finset.univ
        fun k _ => hθm n k).const_smul ((K : ℝ)⁻¹)
      exact h)
    (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      hθ) hℓ hz

end Corollary31Vec

/-! ### Non-vacuity: independent two-point coordinates -/

section Example

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem dmlVarianceVec_signLawPi (n : ℕ) :
    dmlVarianceVec (fun _ => signLawPi d) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ w => w) (fun _ => 0) (fun _ => ()) n = 1 := by
  have hJ : vecJacobian (fun _ => signLawPi d)
      (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n = -1 := by
    funext i l; simp [vecJacobian]
  rw [dmlVarianceVec, hJ, vecScoreCov_signLawPi, Matrix.inv_eq_left_inv (B := -1) (by simp)]
  simp

/-- **Non-vacuity of the vector Theorem 3.2** (`tendstoInMeasure_dmlVarianceEstVec_sub_dml2`):
for an i.i.d. array with independent two-point coordinates, the score `−θ + w` and the trivial
nuisance, the DML2 estimator is the sample mean and every entry of the matrix variance
estimator converges in probability to that of `σ² = I_d`. -/
theorem tendstoInMeasure_dmlVarianceEstVec_signLawPi {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi d)
    {K : ℕ} (hK : 0 < K) (a b : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) a b -
        (1 : Matrix (Fin d) (Fin d) ℝ) a b) atTop 0 := by
  have h := tendstoInMeasure_dmlVarianceEstVec_sub_dml2 hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d).toVecLinearScoreAssumptions (by norm_num) (fun k => by simp)
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω) a b
  simpa only [dmlVarianceVec_signLawPi] using h

/-- **Non-vacuity of the vector Corollary 3.1** (`tendsto_measure_abs_dotProduct_sub_le_dml2`):
in the example with independent two-point coordinates, for every `ℓ ≠ 0` and `z ≥ 0` the
interval `ℓ′θ̃ ± z (ℓ′σ̂²ℓ/N)^{1/2}` covers `ℓ′θ₀ = 0` with probability tending to
`Pr(|G| ≤ z)`, `G ~ N(0, 1)`. It exercises
`tendstoInDistribution_studentized_dotProduct_of_expansion`. The nuisance is trivial, so the
example does not exercise nuisance estimation. -/
theorem tendsto_measure_abs_dotProduct_mean_le_signLawPi {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi d)
    {K : ℕ} (hK : 0 < K) {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω |
      |ℓ ⬝ᵥ (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)| ≤
        z * Real.sqrt (ℓ ⬝ᵥ (dmlVarianceEstVec
          (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
          (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) *ᵥ ℓ) /
            (K * n))}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have h := tendsto_measure_abs_dotProduct_sub_le_dml2 hK
    (crossFitSample_of_iid hY hind hlaw K) (vecCLTAssumptions_signLawPi d)
    (fun k => by simp)
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (fun n => measurable_pi_iff.2 fun r => measurable_const.mul (Finset.measurable_sum Finset.univ
      fun k : Fin K => fun _ => measurable_const.mul (Finset.measurable_sum Finset.univ
        fun i : Fin n => fun _ => (measurable_pi_apply r).comp (hY (n, k, i)))))
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω) hℓ hz
  simpa only [dotProduct_zero, sub_zero] using h

end Example

end EmpiricalProcess.DoubleML
