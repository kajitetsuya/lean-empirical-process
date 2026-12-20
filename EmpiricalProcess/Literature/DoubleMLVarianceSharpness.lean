/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVectorRates

/-!
# Double/debiased machine learning: the variance estimator is not `o_P(ϱ_N)`

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.2 (p. C27) shows that the variance estimator
`σ̂² = Ĵ₀⁻² K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})²` satisfies `σ̂² = σ² + O_P(ϱ_N)`,
`ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} + r_N + r′_N` (in the library:
`isBigOInProbability_dmlVarianceEstVec_sub_varrho`). The variance clause of Theorem 3.3
(p. C29) asks for an estimator with the smaller error `σ̂² = σ² + o_P(ϱ_N)`. This file shows
that the stronger form fails for the estimator of Theorem 3.2 itself, under all assumptions
of Theorem 3.2: the rate `O_P(ϱ_N)` is attained.

## The example

* Data: i.i.d. observations with the two-point law `(δ₁ + δ₋₁)/2` (`signLaw`), `K` folds of
  size `n`, `N = K n`; the nuisance is trivial (`𝒵 = Unit`).
* Linear score `ψ(w; θ) = ψᵃ(w) θ + ψᵇ(w)` with `ψᵃ(w) = −(2 + w)`, `ψᵇ(w) = w`
  (`signJacobianScoreA`, `signJacobianScoreB`): `θ₀ = 0`, `J₀ = −2`, `E ψ(W; θ₀)² = 1`,
  `σ² = 1/4`. Assumptions 3.1 and 3.2 hold with `c₀ = 1`, `c₁ = 3`, `q = 4`, `δ_N = 0`
  (`linearScoreAssumptions_signJacobian`), and `r_N = r′_N = 0`, so `ϱ_N = N^{-1/2}`. The
  paper requires `δ_N > 0` with `δ_N ≥ N^{-1/2}` (p. C24, Theorem 3.2); every bound holds for
  `δ = 0` and hence for `δ_N = N^{-1/2}`, `Δ_N` may be any positive null sequence (the
  nuisance estimate is exact), and `ϱ_N` does not depend on `δ_N`.
* With `m = N⁻¹ ∑ᵢ Wᵢ`, the DML2 estimate is `θ̃ = m / (2 + m)` and
  `σ̂² = 4 (1 − m²) / (2 + m)⁴` (`dmlVarianceEst_signJacobian_eq`), so
  `√N (σ̂² − σ²) = −√N m · (32 + 40m + 8m² + m³) / (4 (2 + m)⁴)`, which converges in
  distribution to `N(0, 1/4)` because `√N m ⇝ N(0, 1)`.

## Main statements

* `isDML2Estimate_neg_div_dmlJacobian`: for any linear score, `θ̃ = −Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k} ψᵇ`
  is an exact DML2 estimate (with the convention `x / 0 = 0`; when `Ĵ₀ = 0` every `θ` is one).
* `linearScoreAssumptions_signJacobian`: Assumptions 3.1–3.2 for the example.
* `not_tendstoInMeasure_dmlVarianceEst_sub_div_varrho`: for every exact DML2 estimate `θ̃`,
  `(σ̂² − σ²) / ϱ_N` does **not** tend to `0` in probability.

## Paper finding (checked)

Theorem 3.3 (p. C29) is not false: its variance clause assumes an estimator with
`σ̂² = σ² + o_P(ϱ_N)`. That condition is not met by the estimator of Theorem 3.2, even for
linear scores, and the continuation of Corollary 3.1 under Theorem 3.3 relies on such an
estimator. Generically `Ĵ₀ − J₀` and `E_n ψ² − E ψ²` are of exact order `N^{-1/2}`, which is
the order of `ϱ_N` when `q ≥ 4` and `r_N + r′_N = O(N^{-1/2})`; in the example of this file
`ψ(W; θ₀)² ≡ 1` is degenerate and the error comes from `Ĵ₀`. Presumably `O_P(ϱ_N)` was
intended; it yields the same updated remainder `ρ_N + ϱ_N`
(`isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate` in the linear case and
`isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate` for non-linear scores).
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### DML2 estimates of a linear score -/

section Estimate

variable {𝒲 𝒵 : Type*}

/-- The pooled DML2 criterion of a linear score is affine in `θ`:
`K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k}) = Ĵ₀ θ + K⁻¹ ∑ₖ E_{n,k} ψᵇ(W; η̂_{0,k})`. -/
theorem dml2Score_eq_dmlJacobian_mul_add {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ)
    (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : ℝ) :
    dml2Score ψa ψb y z θ =
      dmlJacobian ψa y z * θ + (K : ℝ)⁻¹ * ∑ k, foldMean y k (ψb (z k)) := by
  simp only [dml2Score, dmlJacobian, foldMean_linearScore, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

/-- **An exact DML2 estimate** (Definition 3.2, p. C23) of a linear score:
`θ̃ = −Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k} ψᵇ(W; η̂_{0,k})` solves (3.4) exactly when `Ĵ₀ ≠ 0`; when `Ĵ₀ = 0`
the criterion does not depend on `θ` and every `θ` (in particular this one, which is `0` by
the convention `x / 0 = 0`) minimizes it. -/
theorem isDML2Estimate_neg_div_dmlJacobian {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ)
    (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) :
    IsDML2Estimate ψa ψb y z 0
      (-((K : ℝ)⁻¹ * ∑ k, foldMean y k (ψb (z k))) / dmlJacobian ψa y z) := by
  intro θ'
  rw [dml2Score_eq_dmlJacobian_mul_add, dml2Score_eq_dmlJacobian_mul_add, add_zero]
  by_cases hJ : dmlJacobian ψa y z = 0
  · rw [hJ]; simp
  · rw [mul_div_cancel₀ _ hJ, neg_add_cancel, abs_zero]
    exact abs_nonneg _

/-- An exact DML2 estimate with `Ĵ₀ ≠ 0` is `−Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k} ψᵇ(W; η̂_{0,k})`. -/
theorem IsDML2Estimate.eq_neg_div_dmlJacobian {K n : ℕ} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {θ : ℝ} (h : IsDML2Estimate ψa ψb y z 0 θ)
    (hJ : dmlJacobian ψa y z ≠ 0) :
    θ = -((K : ℝ)⁻¹ * ∑ k, foldMean y k (ψb (z k))) / dmlJacobian ψa y z := by
  have h0 := h.abs_dml2Score_le hJ
  rw [dml2Score_eq_dmlJacobian_mul_add] at h0
  have h1 : dmlJacobian ψa y z * θ + (K : ℝ)⁻¹ * ∑ k, foldMean y k (ψb (z k)) = 0 :=
    abs_nonpos_iff.1 h0
  rw [eq_div_iff hJ]
  linarith

end Estimate

/-! ### The example -/

section Example

/-- `ψᵃ(w) = −(2 + w)` (random Jacobian) in the example of this file. -/
def signJacobianScoreA : Unit → ℝ → ℝ := fun _ w => -(2 + w)

/-- `ψᵇ(w) = w` in the example of this file. -/
def signJacobianScoreB : Unit → ℝ → ℝ := fun _ w => w

private lemma rpow_four_eq (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Assumptions 3.1–3.2 in the example**: the two-point law with `ψᵃ(w) = −(2 + w)`,
`ψᵇ(w) = w` satisfies `LinearScoreAssumptions` with `θ₀ = 0`, `c₀ = 1`, `c₁ = 3`, `q = 4`,
`δ = 0` (trivial nuisance, `T = univ`). Here `J₀ = −2` and `E ψ(W; θ₀)² = 1`. The paper
requires `δ_N > 0` with `δ_N ≥ N^{-1/2}`; every field holds for `δ = 0` and hence for
`δ_N = N^{-1/2}`, and `Δ_N` may be any positive null sequence. -/
theorem linearScoreAssumptions_signJacobian :
    LinearScoreAssumptions (fun _ => signLaw) signJacobianScoreA signJacobianScoreB
      (fun _ => 0) (fun _ => ()) (fun _ => Set.univ) 1 3 4 (fun _ => 0) where
  c₀_pos := one_pos
  two_lt_q := by norm_num
  tendsto_δ := tendsto_const_nhds
  measurable_ψa := (measurable_const.add measurable_snd).neg
  measurable_ψb := measurable_snd
  integral_score n := by
    simp [linearScore, signJacobianScoreA, signJacobianScoreB, integral_signLaw]
  jacobian_bounds n := by
    simp only [signJacobianScoreA, integral_signLaw]
    norm_num
  bias n z _ := by
    simp [linearScore, signJacobianScoreA, signJacobianScoreB, integral_signLaw]
  measurableSet_T n := MeasurableSet.univ
  mem_T n := Set.mem_univ _
  integrable_score n z _ := integrable_signLaw _
  moment_score n z _ := by
    simp only [linearScore, signJacobianScoreA, signJacobianScoreB, integral_signLaw,
      rpow_four_eq]
    norm_num
  integrable_ψa n z _ := integrable_signLaw _
  moment_ψa n z _ := by
    simp only [signJacobianScoreA, integral_signLaw, rpow_four_eq]
    norm_num
  rate_jacobian n z _ := by simp
  rate_score n z _ := by simp
  variance_lower n := by
    simp only [linearScore, signJacobianScoreA, signJacobianScoreB, integral_signLaw]
    norm_num

/-- `σ² = J₀⁻² E ψ(W; θ₀)² = 1/4` in the example. -/
lemma dmlSigma_sq_signJacobian (n : ℕ) :
    dmlSigma (fun _ => signLaw) signJacobianScoreA signJacobianScoreB (fun _ => 0)
      (fun _ => ()) n ^ 2 = 1 / 4 := by
  rw [dmlSigma_sq_eq]
  simp only [trueJacobian, linearScore, signJacobianScoreA, signJacobianScoreB,
    integral_signLaw]
  norm_num

/-- A fold average of a function that is affine on the sample. -/
lemma inv_mul_sum_foldMean_of_affine {K n : ℕ} (hK : 0 < K) (hn : n ≠ 0)
    (y : Fin K × Fin n → ℝ) {f : ℝ → ℝ} (α β : ℝ) (hf : ∀ j, f (y j) = α + β * y j) :
    (K : ℝ)⁻¹ * ∑ k, foldMean y k f =
      α + β * ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hk : ∀ k : Fin K, foldMean y k f = α + β * ((n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) :=
    fun k => by
      unfold foldMean
      simp only [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
  simp only [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- The pooled Jacobian in the example: `Ĵ₀ = −(2 + m)`, `m` the overall sample mean. -/
lemma dmlJacobian_signJacobian {K n : ℕ} (hK : 0 < K) (hn : n ≠ 0)
    (y : Fin K × Fin n → ℝ) (z : Fin K → Unit) :
    dmlJacobian signJacobianScoreA y z =
      -(2 + (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) := by
  have h := inv_mul_sum_foldMean_of_affine hK hn y (f := fun w => -(2 + w)) (-2) (-1)
    (fun j => by ring)
  show (K : ℝ)⁻¹ * ∑ k, foldMean y k (fun w => -(2 + w)) = _
  rw [h]
  ring

/-- The pooled mean of `ψᵇ` in the example is the sample mean. -/
lemma inv_mul_sum_foldMean_signJacobianScoreB {K n : ℕ} (hK : 0 < K) (hn : n ≠ 0)
    (y : Fin K × Fin n → ℝ) (z : Fin K → Unit) :
    (K : ℝ)⁻¹ * ∑ k, foldMean y k (signJacobianScoreB (z k)) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i) := by
  have h := inv_mul_sum_foldMean_of_affine hK hn y (f := fun w => w) 0 1 (fun j => by ring)
  show (K : ℝ)⁻¹ * ∑ k, foldMean y k (fun w => w) = _
  rw [h]
  ring

/-- **The variance estimator in the example**: on samples with values in `{−1, 1}`, at
`θ = m / (2 + m)` (the DML2 estimate), `σ̂² = 4 (1 − m²) / (2 + m)⁴`. -/
lemma dmlVarianceEst_signJacobian_eq {K n : ℕ} (hK : 0 < K) (hn : n ≠ 0)
    (y : Fin K × Fin n → ℝ) (hy : ∀ j, y j = 1 ∨ y j = -1) (z : Fin K → Unit)
    (hm : 2 + (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i) ≠ 0) :
    dmlVarianceEst signJacobianScoreA signJacobianScoreB y z
        (((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) /
          (2 + (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i))) =
      4 * (1 - ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) ^ 2) /
        (2 + (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i)) ^ 4 := by
  set m := (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, y (k, i) with hmdef
  set θ := m / (2 + m) with hθ
  have hsq : ∀ j, (fun w => linearScore signJacobianScoreA signJacobianScoreB θ () w ^ 2)
      (y j) = (5 * θ ^ 2 - 2 * θ + 1) + (4 * θ ^ 2 - 4 * θ) * y j := fun j => by
    simp only [linearScore, signJacobianScoreA, signJacobianScoreB]
    rcases hy j with h | h <;> rw [h] <;> ring
  have h2 := inv_mul_sum_foldMean_of_affine hK hn y
    (f := fun w => linearScore signJacobianScoreA signJacobianScoreB θ () w ^ 2) _ _ hsq
  have hz : z = fun _ => () := funext fun _ => rfl
  subst hz
  unfold dmlVarianceEst
  rw [dmlJacobian_signJacobian hK hn, h2, ← hmdef]
  rw [hθ]
  field_simp
  ring

end Example

/-! ### The variance estimator is not `o_P(ϱ_N)` -/

section Sharpness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Under the two-point law, almost surely every observation of an i.i.d. array is `±1`. -/
lemma ae_forall_eq_one_or_eq_neg_one {Y : ℕ × ℕ × ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, μ.map (Y i) = signLaw) :
    ∀ᵐ ω ∂μ, ∀ i, Y i ω = 1 ∨ Y i ω = -1 := by
  rw [ae_all_iff]
  intro i
  set S : Set ℝ := {x | x = 1 ∨ x = -1}ᶜ with hS
  have hSm : MeasurableSet S :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  have h0 : signLaw S = 0 := by
    simp only [signLaw, Measure.smul_apply, Measure.add_apply, hS, smul_eq_mul]
    simp
  have h1 : μ (Y i ⁻¹' S) = 0 := by
    rw [← Measure.map_apply (hY i) hSm, hlaw i, h0]
  rw [ae_iff]
  convert h1 using 2
  ext ω
  simp [hS]

/-- The key inequality of the example: for `|m| ≤ 1/4`,
`|m| ≤ 5 |4 (1 − m²) / (2 + m)⁴ − 1/4|`. -/
lemma abs_le_five_mul_abs_signJacobian {m : ℝ} (hm : |m| ≤ 1 / 4) :
    |m| ≤ 5 * |4 * (1 - m ^ 2) / (2 + m) ^ 4 - 1 / 4| := by
  have hm1 := (abs_le.1 hm).1
  have hm2 := (abs_le.1 hm).2
  have h2m : 2 + m ≠ 0 := by intro h; linarith
  have hp : 0 < (2 + m) ^ 4 := by positivity
  have hD : 0 < 4 * (2 + m) ^ 4 := by linarith
  have heq : 4 * (1 - m ^ 2) / (2 + m) ^ 4 - 1 / 4 =
      -(m * (32 + 40 * m + 8 * m ^ 2 + m ^ 3)) / (4 * (2 + m) ^ 4) := by
    field_simp
    ring
  have hg : 4 * (2 + m) ^ 4 ≤ 5 * (32 + 40 * m + 8 * m ^ 2 + m ^ 3) := by
    nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) (sq_nonneg m),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - m) (by linarith : (0 : ℝ) ≤ m + 1 / 4),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - m)
        (by linarith : (0 : ℝ) ≤ m + 1 / 4)) (sq_nonneg m)]
  have hnum : 0 ≤ 32 + 40 * m + 8 * m ^ 2 + m ^ 3 := by nlinarith [sq_nonneg m]
  rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg hnum, abs_of_pos hD,
    mul_div_assoc', le_div_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_left hg (abs_nonneg m)]

/-- **Theorem 3.2's variance estimator is not `o_P(ϱ_N)`** (pp. C27, C29): in the example of
this file (i.i.d. two-point data, `ψ(w; θ) = −(2 + w) θ + w`, which satisfies Assumptions
3.1–3.2 with `q = 4` and `r_N = r′_N = 0`, so that `ϱ_N = N^{-[(1 − 2/q) ∧ 1/2]} = N^{-1/2}`),
for every exact DML2 estimate `θ̃`, `(σ̂² − σ²) / ϱ_N` does not tend to `0` in probability.
Hence the estimator of Theorem 3.2 does not in general satisfy the condition
`σ̂² = σ² + o_P(ϱ_N)` assumed in the variance clause of Theorem 3.3, p. C29 (on which the
continuation of Corollary 3.1 relies); its error is exactly of the order `O_P(ϱ_N)` given by
Theorem 3.2. Here the error comes from `Ĵ₀`, since `ψ(W; θ₀)² ≡ 1`. Exact DML2 estimates exist:
`isDML2Estimate_neg_div_dmlJacobian`. -/
theorem not_tendstoInMeasure_dmlVarianceEst_sub_div_varrho {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) {θh : ℕ → Ω → ℝ}
    (hθ : ∀ n ω, IsDML2Estimate signJacobianScoreA signJacobianScoreB
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0 (θh n ω)) :
    ¬ TendstoInMeasure μ (fun (n : ℕ) ω =>
      (dmlVarianceEst signJacobianScoreA signJacobianScoreB
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) (θh n ω) -
        dmlSigma (fun _ => signLaw) signJacobianScoreA signJacobianScoreB (fun _ => 0)
          (fun _ => ()) n ^ 2) /
        ((K : ℝ) * n) ^ (-min (1 - 2 / (4 : ℝ)) (1 / 2))) atTop 0 := by
  intro hcontra
  set m : ℕ → Ω → ℝ := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ *
    ∑ i : Fin n, Y (n, k, i) ω with hmdef
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  -- the normalized sample mean is asymptotically standard normal
  have hX := tendstoInDistribution_sqrt_mul_mean_signLaw hY hind hlaw hK
  -- the sample mean tends to `0` in probability
  have hmeas : ∀ n, Measurable (m n) := fun n =>
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k : Fin K => fun _ =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i : Fin n => fun _ => hY (n, k, i)))
  have hm0 : TendstoInMeasure μ m atTop 0 := by
    refine tendstoInMeasure_of_isBoundedInProbability_sqrt_mul hK ?_
    have hS := crossFitSample_of_iid hY hind hlaw K
    have hb := isBoundedInProbability_sum_dmlInfluence hS linearScoreAssumptions_signLaw
    have hinf : ∀ n w, dmlInfluence (fun _ => signLaw) (fun (_ : Unit) _ => -1)
        (fun _ w => w) (fun _ => 0) (fun _ => ()) n w = w := fun n w => by
      simp [dmlInfluence, dmlSigma, trueJacobian, linearScore, integral_signLaw]
    convert hb using 2 with n
    funext ω
    simp only [hinf]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hs : Real.sqrt (K * n) * Real.sqrt (K * n) = K * n :=
        Real.mul_self_sqrt (by positivity)
      have hs0 : Real.sqrt (K * n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      rw [hmdef, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      field_simp
      rw [Real.sq_sqrt (by positivity)]
  -- the a.s. event of `±1` values
  have hgood := ae_forall_eq_one_or_eq_neg_one hY hlaw
  set G : Set Ω := {ω | ∀ i, Y i ω = 1 ∨ Y i ω = -1} with hG
  have hGc : μ Gᶜ = 0 := ae_iff.1 hgood
  -- the normalized variance error tends to `0`
  set V : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) *
    (dmlVarianceEst signJacobianScoreA signJacobianScoreB
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) (θh n ω) - 1 / 4) with hV
  have hV0 : TendstoInMeasure μ V atTop 0 := by
    refine hcontra.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hV, dmlSigma_sq_signJacobian]
    have hmin : min (1 - 2 / (4 : ℝ)) (1 / 2) = 1 / 2 := by norm_num
    rw [hmin, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]
  -- hence the normalized mean tends to `0`
  have hXm : TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) * m n ω) atTop 0 := by
    refine tendstoInMeasure_zero_of_abs_le_on (A := fun n => {ω | |m n ω| < 1 / 4} ∩ G) ?_
      (tendstoInMeasure_zero_const_mul hV0 (c := fun _ => 5) (C := 5) fun _ => by norm_num)
      ?_
    · have h := (tendstoInMeasure_zero_iff_abs.1 hm0) (1 / 4) (by norm_num)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => zero_le) fun n => ?_
      refine (measure_mono (t := {ω | 1 / 4 ≤ |m n ω|} ∪ Gᶜ) fun ω hω => ?_).trans
        ((measure_union_le _ _).trans (by rw [hGc, add_zero]))
      simp only [Set.compl_inter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
        not_lt] at hω ⊢
      rcases hω with h1 | h1
      · exact Or.inl (by simpa using h1)
      · exact Or.inr h1
    · filter_upwards [eventually_ne_atTop 0] with n hn ω hω
      obtain ⟨hω1, hω2⟩ := hω
      simp only [Set.mem_ofPred_eq] at hω1
      have hy : ∀ j : Fin K × Fin n, Y (n, j.1, j.2) ω = 1 ∨ Y (n, j.1, j.2) ω = -1 :=
        fun j => hω2 _
      have hm2 : 2 + m n ω ≠ 0 := by
        have := (abs_lt.1 hω1).1; linarith
      have hJ := dmlJacobian_signJacobian hK hn (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω)
        (fun _ => ())
      have hθeq := (hθ n ω).eq_neg_div_dmlJacobian (by rw [hJ]; exact neg_ne_zero.2 hm2)
      rw [hJ, inv_mul_sum_foldMean_signJacobianScoreB hK hn, neg_div_neg_eq] at hθeq
      have hσ := dmlVarianceEst_signJacobian_eq hK hn
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) hy (fun _ => ()) hm2
      simp only [hV]
      rw [hθeq]
      erw [hσ]
      have hkey := abs_le_five_mul_abs_signJacobian (m := m n ω) hω1.le
      have hsq : 0 ≤ Real.sqrt (K * n) := Real.sqrt_nonneg _
      show |Real.sqrt (K * n) * m n ω| ≤ |5 * (Real.sqrt (K * n) *
        (4 * (1 - m n ω ^ 2) / (2 + m n ω) ^ 4 - 1 / 4))|
      rw [abs_mul (Real.sqrt _) (m n ω), abs_mul 5, abs_mul (Real.sqrt _), abs_of_nonneg hsq,
        abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      calc Real.sqrt (K * n) * |m n ω|
          ≤ Real.sqrt (K * n) * (5 * |4 * (1 - m n ω ^ 2) / (2 + m n ω) ^ 4 - 1 / 4|) :=
            mul_le_mul_of_nonneg_left hkey hsq
        _ = 5 * (Real.sqrt (K * n) * |4 * (1 - m n ω ^ 2) / (2 + m n ω) ^ 4 - 1 / 4|) := by
            ring
  -- contradiction with the normal limit
  have hXd := hXm.tendstoInDistribution (fun n =>
    (measurable_const.mul (hmeas n)).aemeasurable)
  have huniq := tendstoInDistribution_unique _ hX hXd
  have h1 : (gaussianReal 0 1).map id {0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.map_id]
    exact measure_singleton 0
  have h2 : μ.map (0 : Ω → ℝ) {0} = 1 := by
    rw [show (0 : Ω → ℝ) = fun _ => (0 : ℝ) from rfl, Measure.map_const, measure_univ,
      one_smul, Measure.dirac_apply_of_mem (Set.mem_singleton 0)]
  rw [huniq, h2] at h1
  exact one_ne_zero h1

end Sharpness

end EmpiricalProcess.DoubleML
