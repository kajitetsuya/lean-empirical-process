/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVector
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Double/debiased machine learning with a vector parameter: the central limit theorem

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves the asymptotic normality part of Theorem 3.1 (p. C26, display (3.10)) for a
vector parameter `θ ∈ ℝ^d` and a linear score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)`
(display (3.6), p. C24), for the DML2 estimator (Definition 3.2, p. C23) and the DML1
estimator (Definition 3.1, p. C23) with cross-fitting, along an arbitrary sequence of laws:
`√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`, where `σ² = J₀⁻¹ E[ψψ′] (J₀⁻¹)′` and `σ` is any matrix with
`σ σ′ = σ²`.

## Main statements

* `tendstoInDistribution_dml2Vec`, `tendstoInDistribution_dml1Vec`: **Theorem 3.1, vector
  case**, `√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for DML2 and DML1, with the limit Mathlib's
  `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin d)`.
* `tendstoInDistribution_of_vecJacobian_expansion`: the same conclusion for any estimator with
  the Jacobian-form expansion `J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` (Step 1 of the
  proof, pp. C53–C54, combined with the Lindeberg–Feller theorem as on p. C57).
* `tendstoInMeasure_vecJacobian_mulVec_dml1_add`: the linear expansion (3.10) for the vector
  DML1 estimator (proof p. C57, (A.18)–(A.22)), from the DML2 expansion applied to each fold.
* `tendstoInDistribution_inv_sqrt_mul_sum_of_rpow`, `tendsto_sum_lindeberg_inv_sqrt_of_rpow`:
  the central limit theorem for triangular arrays `N^{-1/2} ∑ᵢ gₙ(Wᵢ)` with a uniform bound on
  `Pₙ |gₙ|^q`, `q > 2`.
* Non-vacuity: `vecCLTAssumptions_signLawPi` and `tendstoInDistribution_sqrt_mul_mean_signLawPi`
  (independent two-point coordinates, `E ψψ′ = I_d`, `σ = 1`).

## Hypotheses

`VecCLTAssumptions` adds to `VecLinearScoreAssumptions` (Assumptions 3.1–3.2(c), coordinatewise,
with the lower bound of Assumption 3.1(e) in the sup norm) the condition `q > 2` of
Assumption 3.2 and Assumption 3.2(d): `c₀ v′v ≤ v′ E[ψψ′] v` for all `v` (all eigenvalues of
`E[ψψ′]` at least `c₀`). The paper's constants give all fields with `c₀/√d` in place of `c₀`.

## Deviations from the paper

* The upper bound `c₁` on the singular values of `J₀` (Assumption 3.1(e)) is not used: the
  paper uses it to bound `σ⁻¹` (Step 5, p. C56), whereas here `A = −σ⁻¹ J₀⁻¹` satisfies
  `A E[ψψ′] A′ = I`, so `|Aᵢₗ| ≤ c₀^{-1/2}` by Assumption 3.2(d) alone, `σ⁻¹ = −A J₀`, and
  the remainder `√N σ⁻¹ (θ̃ − θ₀) − A N^{-1/2} ∑ ψ` equals `−A` applied to the
  Jacobian-form remainder.
* `σ` is any matrix with `σ σ′ = σ²` (the paper does not fix the square root; the limit
  `N(0, I_d)` does not depend on the choice).
* The remainder is `o_P(1)`, not `O_P(ρ_N)`; the statements are along an arbitrary sequence of
  laws, the paper's reduction of its uniform statement (p. C53).
* The vector DML1 fold estimates enter through `IsDML1EstimateVec`: each `θ̌ₖ` minimizes
  `‖E_{n,k} ψ(W; θ, η̂_{0,k})‖` (sup norm) up to `εₙ`, the paper's (3.2) with `Θ = ℝ^d`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal RealInnerProductSpace

/-! ### Linear algebra with dot products -/

section DotLinalg

variable {d : ℕ}

/-- Cauchy–Schwarz for dot products: `(u′v)² ≤ (u′u)(v′v)`. -/
theorem sq_dotProduct_le_mul (u v : Fin d → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp only [dotProduct, ← sq]
  exact h

/-- A coordinate squared is at most `u′u`. -/
theorem sq_apply_le_dotProduct_self (u : Fin d → ℝ) (i : Fin d) : u i ^ 2 ≤ u ⬝ᵥ u := by
  simp only [dotProduct, ← sq]
  exact Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The quadratic form of `A Ω A′` at `t` is that of `Ω` at `A′ t`. -/
theorem vecMul_dotProduct_mulVec_vecMul (A Ω : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) :
    (t ᵥ* A) ⬝ᵥ (Ω *ᵥ (t ᵥ* A)) = t ⬝ᵥ ((A * Ω * Aᵀ) *ᵥ t) := by
  symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- If `A Ω A′ = I` and `c₀ v′v ≤ v′ Ω v` (`c₀ > 0`), then `c₀ ‖A′ t‖² ≤ t′t`. -/
theorem mul_dotProduct_vecMul_le {A Ω : Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    (hAΩ : A * Ω * Aᵀ = 1) (hΩ : ∀ v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Ω *ᵥ v)) (t : Fin d → ℝ) :
    c₀ * ((t ᵥ* A) ⬝ᵥ (t ᵥ* A)) ≤ t ⬝ᵥ t := by
  have h := hΩ (t ᵥ* A)
  rwa [vecMul_dotProduct_mulVec_vecMul, hAΩ, one_mulVec] at h

/-- If `A Ω A′ = I` and `c₀ v′v ≤ v′ Ω v` (`c₀ > 0`), then every entry satisfies
`|Aᵢₗ| ≤ c₀^{-1/2}`. -/
theorem abs_apply_le_of_mul_mul_transpose_eq_one {A Ω : Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hAΩ : A * Ω * Aᵀ = 1) (hΩ : ∀ v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Ω *ᵥ v))
    (i l : Fin d) : |A i l| ≤ (Real.sqrt c₀)⁻¹ := by
  classical
  set e : Fin d → ℝ := Pi.single i 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hrow : (e ᵥ* A) l = A i l := by simp [he, vecMul, dotProduct, Pi.single_apply]
  have h1 := mul_dotProduct_vecMul_le hAΩ hΩ e
  rw [hee] at h1
  have h2 := sq_apply_le_dotProduct_self (e ᵥ* A) l
  rw [hrow] at h2
  have h4 : c₀ * A i l ^ 2 ≤ 1 := by nlinarith
  have h3 : A i l ^ 2 ≤ c₀⁻¹ := by
    calc A i l ^ 2 = c₀ * A i l ^ 2 / c₀ := by field_simp
      _ ≤ 1 / c₀ := div_le_div_of_nonneg_right h4 hc₀.le
      _ = c₀⁻¹ := one_div _
  rw [← Real.sqrt_inv, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h3

/-- A matrix with `c₀ v′v ≤ v′ Ω v`, `c₀ > 0`, is invertible. -/
theorem isUnit_of_mul_dotProduct_le {Ω : Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hΩ : ∀ v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Ω *ᵥ v)) : IsUnit Ω := by
  refine mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
  have h := hΩ (v - w)
  rw [mulVec_sub, hvw, sub_self, dotProduct_zero] at h
  have h0 : (v - w) ⬝ᵥ (v - w) = 0 :=
    le_antisymm (by nlinarith [dotProduct_self_star_nonneg (v - w)])
      (by simpa using dotProduct_self_star_nonneg (v - w))
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)

/-- `|a′x|^q ≤ C^q d^{q−1} ∑ᵢ |xᵢ|^q` when `|aᵢ| ≤ C` and `q ≥ 1`. -/
theorem abs_dotProduct_rpow_le {a x : Fin d → ℝ} {C q : ℝ} (hC : ∀ i, |a i| ≤ C)
    (hq : 1 ≤ q) :
    |a ⬝ᵥ x| ^ q ≤ C ^ q * ((d : ℝ) ^ (q - 1) * ∑ i, |x i| ^ q) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [dotProduct, Real.zero_rpow (by linarith : q ≠ 0)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ⟨0, hd⟩)
  have h1 : |a ⬝ᵥ x| ≤ C * ∑ i, |x i| := by
    simp only [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC i) (abs_nonneg _)
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith : (0 : ℝ) ≤ q)
  rw [Real.mul_rpow hC0 (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC0 _))
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i => |x i|) hq fun i _ => abs_nonneg _
  simpa [Finset.card_univ, Fintype.card_fin] using h3

end DotLinalg

/-! ### Lindeberg's condition and the central limit theorem under a `q`-th moment bound -/

section ArrayCLT

variable {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]

/-- `(K n)^{-1/2} → 0`. -/
theorem tendsto_inv_sqrt_natCast_mul (hK : 0 < K) :
    Tendsto (fun n : ℕ => (Real.sqrt (K * n))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (K : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.2 hK)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

/-- `(K n) ((K n)^{-1/2})² = 1` for `n ≥ 1`. -/
theorem natCast_mul_inv_sqrt_sq (hK : 0 < K) {n : ℕ} (hn : n ≠ 0) :
    ((K : ℝ) * n) * (Real.sqrt (K * n))⁻¹ ^ 2 = 1 := by
  have hKn : (0 : ℝ) < K * n := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have : (0 : ℝ) < K := Nat.cast_pos.2 hK
    positivity
  rw [inv_pow, Real.sq_sqrt hKn.le, mul_inv_cancel₀ hKn.ne']

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)] in
/-- **Lindeberg's condition under a `q`-th moment bound** (as in Step 5 of the proof of
Theorem 3.1, p. C56, and p. C57): if the observations `X n j`, `j ∈ [K] × [n]`, have law `Pₙ`
and `Pₙ |gₙ|^q ≤ M` with `q > 2`, then for every `ε > 0`,
`∑ⱼ E[(N^{-1/2} gₙ(Xⱼ))² 1{|N^{-1/2} gₙ(Xⱼ)| > ε}] → 0`, `N = K n`. -/
theorem tendsto_sum_lindeberg_inv_sqrt_of_rpow (hK : 0 < K) (hX : ∀ n j, Measurable (X n j))
    (hlaw : ∀ n j, μ.map (X n j) = P n) {g : ℕ → 𝒲 → ℝ} (hg : ∀ n, Measurable (g n))
    {q M : ℝ} (hq : 2 < q) (hint : ∀ n, Integrable (fun w => |g n w| ^ q) (P n))
    (hM : ∀ n, ∫ w, |g n w| ^ q ∂(P n) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ j, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      ((Real.sqrt (K * n))⁻¹ * g n (X n j ω)) ∂μ) atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun n => (Real.sqrt (K * n))⁻¹ with hsdef
  have hεq : 0 < ε ^ (q - 2) := Real.rpow_pos_of_pos hε _
  have hsabs : Tendsto (fun n => |s n|) atTop (𝓝 0) := by
    have := (tendsto_inv_sqrt_natCast_mul hK).abs
    rwa [abs_zero] at this
  have hpow : Tendsto (fun n => |s n| ^ (q - 2)) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (q - 2) (Or.inr (by linarith))).tendsto.comp
      hsabs
    simpa [Function.comp_def, Real.zero_rpow (show q - 2 ≠ 0 by linarith)] using this
  have hB : Tendsto (fun n => |s n| ^ (q - 2) * M / ε ^ (q - 2)) atTop (𝓝 0) := by
    simpa using (hpow.mul_const M).div_const (ε ^ (q - 2))
  have hmp : ∀ n j, MeasurePreserving (X n j) μ (P n) := fun n j => ⟨hX n j, hlaw n j⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ => integral_nonneg fun ω =>
      Set.indicator_nonneg (fun y _ => sq_nonneg y) _) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hterm : ∀ j, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      (s n * g n (X n j ω)) ∂μ ≤ |s n| ^ q / ε ^ (q - 2) * M := fun j => by
    have hint' : Integrable (fun ω => |s n| ^ q / ε ^ (q - 2) * |g n (X n j ω)| ^ q) μ :=
      ((hmp n j).integrable_comp_of_integrable (hint n)).const_mul _
    calc ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (s n * g n (X n j ω)) ∂μ
        ≤ ∫ ω, |s n| ^ q / ε ^ (q - 2) * |g n (X n j ω)| ^ q ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
            Set.indicator_nonneg (fun y _ => sq_nonneg y) _) hint'
            (Eventually.of_forall fun ω => ?_)
          refine (indicator_sq_le_abs_rpow_div hε hq.le _).trans (le_of_eq ?_)
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          ring
      _ = |s n| ^ q / ε ^ (q - 2) * ∫ w, |g n w| ^ q ∂(P n) := by
          rw [integral_const_mul, integral_comp_of_map_eq (f := fun w => |g n w| ^ q)
            (hX n j) (hlaw n j) ((continuous_abs.measurable.comp (hg n)).pow_const q)]
      _ ≤ |s n| ^ q / ε ^ (q - 2) * M :=
          mul_le_mul_of_nonneg_left (hM n)
            (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hεq.le)
  calc ∑ j, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (s n * g n (X n j ω)) ∂μ
      ≤ ∑ _j : Fin K × Fin n, |s n| ^ q / ε ^ (q - 2) * M :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((K * n : ℝ) * s n ^ 2) * |s n| ^ (q - 2) * M / ε ^ (q - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          abs_rpow_eq_sq_mul (by linarith) (s n)]
        ring
    _ = |s n| ^ (q - 2) * M / ε ^ (q - 2) := by
        rw [hsdef, natCast_mul_inv_sqrt_sq hK hn, one_mul]

/-- **The central limit theorem for triangular arrays under a `q`-th moment bound** (the
Lindeberg–Feller step of the proof of Theorem 3.1, pp. C55–C57): if, for each `n`, the
observations `X n j`, `j ∈ [K] × [n]`, are independent with law `Pₙ`, and `gₙ` satisfies
`Pₙ gₙ = 0`, `Pₙ gₙ² = v` and `Pₙ |gₙ|^q ≤ M` with `q > 2`, then
`N^{-1/2} ∑ⱼ gₙ(X n j) ⇝ N(0, v)`, `N = K n`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_of_rpow (hK : 0 < K)
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) μ)
    (hlaw : ∀ n j, μ.map (X n j) = P n) {g : ℕ → 𝒲 → ℝ} (hg : ∀ n, Measurable (g n))
    {q M v : ℝ} (hq : 2 < q) (hint : ∀ n, Integrable (fun w => |g n w| ^ q) (P n))
    (hM : ∀ n, ∫ w, |g n w| ^ q ∂(P n) ≤ M) (h0 : ∀ n, ∫ w, g n w ∂(P n) = 0)
    (hv : ∀ n, ∫ w, g n w ^ 2 ∂(P n) = v) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt (K * n))⁻¹ * ∑ j, g n (X n j ω))
      atTop id (fun _ => μ) (gaussianReal 0 v.toNNReal) := by
  set s : ℕ → ℝ := fun n => (Real.sqrt (K * n))⁻¹ with hsdef
  have hmp : ∀ n j, MeasurePreserving (X n j) μ (P n) := fun n j => ⟨hX n j, hlaw n j⟩
  have hL2 : ∀ n, MemLp (g n) 2 (P n) := fun n =>
    memLp_two_of_integrable_abs_rpow (hg n).aestronglyMeasurable hq.le (hint n)
  have hfun : (fun (n : ℕ) ω => s n * ∑ j, g n (X n j ω)) =
      fun n ω => ∑ j, s n * g n (X n j ω) := by
    funext n ω; rw [Finset.mul_sum]
  rw [hfun]
  refine tendstoInDistribution_sum_gaussianReal_of_lindeberg (Ω := fun _ => Ω)
    (P := fun _ => μ) (κ := fun n => Fin K × Fin n) (Y := fun n j ω => s n * g n (X n j ω))
    (fun n => (hind n).comp (fun _ w => s n * g n w) fun _ => measurable_const.mul (hg n))
    (fun n j => ((hL2 n).const_mul (s n)).comp_measurePreserving (hmp n j))
    (fun n j => by
      show ∫ ω, s n * g n (X n j ω) ∂μ = 0
      rw [integral_const_mul, integral_comp_of_map_eq (hX n j) (hlaw n j) (hg n), h0 n,
        mul_zero])
    ?_ (fun ε hε => tendsto_sum_lindeberg_inv_sqrt_of_rpow hK hX hlaw hg hq hint hM hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hterm : ∀ j, ∫ ω, (s n * g n (X n j ω)) ^ 2 ∂μ = s n ^ 2 * v := fun j => by
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_comp_of_map_eq (f := fun w => g n w ^ 2)
      (hX n j) (hlaw n j) ((hg n).pow_const 2), hv n]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    ← mul_assoc, hsdef, natCast_mul_inv_sqrt_sq hK hn, one_mul]

end ArrayCLT

/-! ### Convergence in probability of vectors -/

section VecInProbability

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
theorem euclidean_norm_le_sum_abs (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have hs : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨hs, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
    fun i _ => abs_nonneg _
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- A sequence of random vectors in `ℝ^d` (Euclidean norm) tends to `0` in probability if every
coordinate does. -/
theorem tendstoInMeasure_euclidean_of_forall {F : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, TendstoInMeasure μ (fun n ω => F n ω i) atTop 0) :
    TendstoInMeasure μ F atTop 0 := by
  have hY : TendstoInMeasure μ (fun n ω => ∑ i, |F n ω i|) atTop 0 :=
    tendstoInMeasure_zero_sum _ fun i _ => tendstoInMeasure_zero_abs (h i)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_zero_iff_abs.1 hY) ε hε) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  exact (hω.trans (euclidean_norm_le_sum_abs _)).trans (le_abs_self _)

end VecInProbability

/-! ### The asymptotic variance and the assumptions for the central limit theorem -/

section VecAssumptions

variable {d : ℕ} {𝒲 𝒵 : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

/-- The score covariance `Ωₙ = Pₙ[ψ(·; θ₀, η₀) ψ(·; θ₀, η₀)′]`, the matrix of Assumption 3.2(d),
p. C25. -/
noncomputable def vecScoreCov (P : ℕ → Measure 𝒲) (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i l => ∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i * vecScore ψa ψb (θ₀ n) (η₀ n) w l ∂(P n)

/-- The asymptotic variance `σ² = J₀⁻¹ Pₙ[ψ ψ′] (J₀⁻¹)′` of Theorem 3.1, p. C26. -/
noncomputable def dmlVarianceVec (P : ℕ → Measure 𝒲) (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (vecJacobian P ψa η₀ n)⁻¹ * vecScoreCov P ψa ψb θ₀ η₀ n * ((vecJacobian P ψa η₀ n)⁻¹)ᵀ

/-- **Assumptions 3.1–3.2 for the vector central limit theorem** (pp. C24–C25):
`VecLinearScoreAssumptions` together with `q > 2` (Assumption 3.2) and Assumption 3.2(d), all
eigenvalues of `Ωₙ = Pₙ[ψψ′]` at least `c₀`, in the form `c₀ v′v ≤ v′ Ωₙ v`. The paper's
assumptions give all fields with `c₀/√d` in place of `c₀` (the sup-norm form of the lower bound
on the singular values of `J₀` loses the factor `√d`). The upper bound on the singular values of
`J₀` in Assumption 3.1(e) is not needed for the central limit theorem. -/
structure VecCLTAssumptions (P : ℕ → Measure 𝒲) (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵) (T : ℕ → Set 𝒵)
    (c₀ c₁ q : ℝ) (δ : ℕ → ℝ) : Prop
    extends VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ where
  two_lt_q : 2 < q
  variance_lower : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (vecScoreCov P ψa ψb θ₀ η₀ n *ᵥ v)

namespace VecCLTAssumptions

variable {P : ℕ → Measure 𝒲} {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ}
  {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵}
  {c₀ c₁ q : ℝ} {δ : ℕ → ℝ} (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
include hA

theorem isUnit_vecJacobian (n : ℕ) : IsUnit (vecJacobian P ψa η₀ n) :=
  isUnit_of_le_norm_mulVec hA.c₀_pos (hA.jacobian_lower n)

theorem isUnit_vecScoreCov (n : ℕ) : IsUnit (vecScoreCov P ψa ψb θ₀ η₀ n) :=
  isUnit_of_mul_dotProduct_le hA.c₀_pos (hA.variance_lower n)

/-- If `σ σ′ = σ²`, then `A = −σ⁻¹ J₀⁻¹` satisfies `A Ωₙ A′ = I`; in particular `σ` is
invertible. -/
theorem mul_vecScoreCov_mul_transpose_eq_one {σ : Matrix (Fin d) (Fin d) ℝ} {n : ℕ}
    (hσ : σ * σᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n) :
    (-(σ⁻¹ * (vecJacobian P ψa η₀ n)⁻¹)) * vecScoreCov P ψa ψb θ₀ η₀ n *
      (-(σ⁻¹ * (vecJacobian P ψa η₀ n)⁻¹))ᵀ = 1 := by
  set J := vecJacobian P ψa η₀ n
  set Ωm := vecScoreCov P ψa ψb θ₀ η₀ n
  have hJi : IsUnit J⁻¹ := (isUnit_nonsing_inv_iff).2 (hA.isUnit_vecJacobian n)
  have hu : IsUnit (σ * σᵀ) := by
    rw [hσ]; exact (hJi.mul (hA.isUnit_vecScoreCov n)).mul (isUnit_transpose _ |>.2 hJi)
  have hdet : IsUnit σ.det := by
    have h := (isUnit_iff_isUnit_det _).1 hu
    rw [det_mul, det_transpose] at h
    exact isUnit_of_mul_isUnit_left h
  have hdetT : IsUnit σᵀ.det := by rwa [det_transpose]
  calc (-(σ⁻¹ * J⁻¹)) * Ωm * (-(σ⁻¹ * J⁻¹))ᵀ = σ⁻¹ * (J⁻¹ * Ωm * J⁻¹ᵀ) * σ⁻¹ᵀ := by
        simp only [transpose_neg, transpose_mul, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
    _ = σ⁻¹ * (σ * σᵀ) * σ⁻¹ᵀ := by rw [hσ]; rfl
    _ = 1 := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul, transpose_nonsing_inv,
          mul_nonsing_inv _ hdetT]

omit hA in
theorem measurable_dotProduct_score (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (n : ℕ) (c : Fin d → ℝ) :
    Measurable fun w => c ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hA.measurable_score (θ₀ n) i (η₀ n))

variable [∀ n, IsProbabilityMeasure (P n)]

theorem integral_dotProduct_score (n : ℕ) (c : Fin d → ℝ) :
    ∫ w, c ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w ∂(P n) = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ =>
    ((hA.memLp_score n i _ (hA.mem_T n)).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_const_mul, hA.integral_score n i, mul_zero]

theorem integral_dotProduct_score_sq (n : ℕ) (c : Fin d → ℝ) :
    ∫ w, (c ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2 ∂(P n) =
      c ⬝ᵥ (vecScoreCov P ψa ψb θ₀ η₀ n *ᵥ c) := by
  set ψ := vecScore ψa ψb (θ₀ n) (η₀ n)
  have hint : ∀ i l, Integrable (fun w => ψ w i * ψ w l) (P n) := fun i l =>
    (hA.memLp_score n i _ (hA.mem_T n)).integrable_mul (hA.memLp_score n l _ (hA.mem_T n))
  have hpt : ∀ w, (c ⬝ᵥ ψ w) ^ 2 = ∑ i, ∑ l, c i * c l * (ψ w i * ψ w l) := fun w => by
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hint i l).const_mul _]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  simp only [vecScoreCov, ψ]
  ring

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- The `q`-th moment of a bounded linear combination of the score: `|c′ψ|^q` is integrable
and `Pₙ |c′ψ|^q ≤ C^q d^{q−1} d c₁^q` when `|cᵢ| ≤ C`. -/
theorem integrable_and_integral_abs_dotProduct_score_rpow_le (n : ℕ) {c : Fin d → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i, |c i| ≤ C) :
    Integrable (fun w => |c ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w| ^ q) (P n) ∧
      ∫ w, |c ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w| ^ q ∂(P n) ≤
        C ^ q * ((d : ℝ) ^ (q - 1) * (d * c₁ ^ q)) := by
  have hq1 : 1 ≤ q := by linarith [hA.two_lt_q]
  set ψ := vecScore ψa ψb (θ₀ n) (η₀ n)
  have hsum : Integrable (fun w => C ^ q * ((d : ℝ) ^ (q - 1) * ∑ i, |ψ w i| ^ q)) (P n) :=
    ((integrable_finsetSum _ fun i _ => hA.integrable_score n i _ (hA.mem_T n)).const_mul
      _).const_mul _
  have hmeas : AEStronglyMeasurable (fun w => |c ⬝ᵥ ψ w| ^ q) (P n) :=
    ((continuous_abs.measurable.comp
      (measurable_dotProduct_score hA.toVecLinearScoreAssumptions n c)).pow_const
      q).aestronglyMeasurable
  have hle : ∀ w, |c ⬝ᵥ ψ w| ^ q ≤ C ^ q * ((d : ℝ) ^ (q - 1) * ∑ i, |ψ w i| ^ q) :=
    fun w => abs_dotProduct_rpow_le hC hq1
  have hint : Integrable (fun w => |c ⬝ᵥ ψ w| ^ q) (P n) :=
    hsum.mono' hmeas (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hle w)
  refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
  have hd : ∀ i, ∫ w, |ψ w i| ^ q ∂(P n) ≤ c₁ ^ q := fun i =>
    hA.moment_score n i _ (hA.mem_T n)
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => hA.integrable_score n i _ (hA.mem_T n)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.rpow_nonneg hC0 _)
  calc ∑ i, ∫ w, |ψ w i| ^ q ∂(P n) ≤ ∑ _i : Fin d, c₁ ^ q := Finset.sum_le_sum fun i _ => hd i
    _ = d * c₁ ^ q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end VecCLTAssumptions

end VecAssumptions

/-! ### Theorem 3.1, vector case: the central limit theorem -/

section Theorem31VecCLT

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] in
theorem inner_toLp_smul_mulVec (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (c • (M *ᵥ x)), t⟫ = c * ((WithLp.ofLp t ᵥ* M) ⬝ᵥ x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_smul, dotProduct_mulVec]

/-- **The central limit theorem for the influence term, vector case** (Theorem 3.1, p. C26, via
the Lindeberg–Feller theorem and the Cramér–Wold device as on p. C57): if `A Ωₙ A′ = I` for
every `n`, then `N^{-1/2} ∑ᵢ A ψ(Wᵢ; θ₀, η₀) ⇝ N(0, I_d)` along the sequence `Pₙ`. The
Lindeberg condition follows from the coordinatewise bound `Pₙ |ψᵢ|^q ≤ c₁^q`, `q > 2`, and
the bound `|Aᵢₗ| ≤ c₀^{-1/2}` implied by Assumption 3.2(d). -/
theorem tendstoInDistribution_sum_vecInfluence (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hAΩ : ∀ n, A n * vecScoreCov P ψa ψb θ₀ η₀ n * (A n)ᵀ = 1) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ j, WithLp.toLp 2
      ((Real.sqrt (K * n))⁻¹ • (A n *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  set s : ℕ → ℝ := fun n => (Real.sqrt (K * n))⁻¹ with hsdef
  set ψ₀ : ℕ → 𝒲 → Fin d → ℝ := fun n => vecScore ψa ψb (θ₀ n) (η₀ n) with hψ₀
  have hc₀ := hA.c₀_pos
  have hmp : ∀ n j, MeasurePreserving (X n j) μ (P n) := fun n j =>
    ⟨hS.measurable_sample n j, hS.map_sample n j⟩
  -- the projection in direction `t` is `s n * g t n (X n j ω)`
  set g : EuclideanSpace ℝ (Fin d) → ℕ → 𝒲 → ℝ := fun t n w =>
    (WithLp.ofLp t ᵥ* A n) ⬝ᵥ ψ₀ n w with hgdef
  set Ct : EuclideanSpace ℝ (Fin d) → ℝ := fun t =>
    Real.sqrt ((WithLp.ofLp t ⬝ᵥ WithLp.ofLp t) / c₀) with hCt
  have hcoef : ∀ t n l, |(WithLp.ofLp t ᵥ* A n) l| ≤ Ct t := fun t n l => by
    refine Real.abs_le_sqrt ?_
    have h1 := mul_dotProduct_vecMul_le (hAΩ n) (hA.variance_lower n) (WithLp.ofLp t)
    have h2 := sq_apply_le_dotProduct_self (WithLp.ofLp t ᵥ* A n) l
    rw [le_div_iff₀ hc₀]
    nlinarith
  have hmom : ∀ t n, Integrable (fun w => |g t n w| ^ q) (P n) ∧
      ∫ w, |g t n w| ^ q ∂(P n) ≤ Ct t ^ q * ((d : ℝ) ^ (q - 1) * (d * c₁ ^ q)) :=
    fun t n => hA.integrable_and_integral_abs_dotProduct_score_rpow_le n
      (Real.sqrt_nonneg _) (hcoef t n)
  have hgm : ∀ t n, Measurable (g t n) := fun t n =>
    VecCLTAssumptions.measurable_dotProduct_score hA.toVecLinearScoreAssumptions n _
  have hgL2 : ∀ t n, MemLp (g t n) 2 (P n) := fun t n =>
    memLp_two_of_integrable_abs_rpow (hgm t n).aestronglyMeasurable hA.two_lt_q.le
      (hmom t n).1
  have hproj : ∀ t n j ω, ⟪WithLp.toLp 2 (s n • (A n *ᵥ ψ₀ n (X n j ω))), t⟫ =
      s n * g t n (X n j ω) := fun t n j ω => inner_toLp_smul_mulVec _ _ _ _
  have hYm : ∀ n, Measurable fun w : 𝒲 => WithLp.toLp 2 (s n • (A n *ᵥ ψ₀ n w)) := fun n => by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ =>
      measurable_const.mul (hA.measurable_score (θ₀ n) l (η₀ n)))
  refine tendstoInDistribution_sum_of_lindeberg (E := EuclideanSpace ℝ (Fin d))
    (Ω := fun _ => Ω) (P := fun _ => μ) (κ := fun n => Fin K × Fin n)
    (Y := fun n j ω => WithLp.toLp 2 (s n • (A n *ᵥ ψ₀ n (X n j ω))))
    (fun n => (hS.iIndepFun_sample n).comp _ fun _ => hYm n)
    (fun n j => ((hYm n).comp (hS.measurable_sample n j)).aemeasurable)
    (fun n j t => ?_) (fun n j t => ?_) (q := fun t => WithLp.ofLp t ⬝ᵥ WithLp.ofLp t)
    (fun t => ?_) (fun t ε hε => ?_) (fun t => ?_)
  · simp_rw [hproj]
    exact ((hgL2 t n).const_mul (s n)).comp_measurePreserving (hmp n j)
  · simp_rw [hproj]
    rw [integral_const_mul, integral_comp_of_map_eq (hS.measurable_sample n j)
      (hS.map_sample n j) (hgm t n)]
    simp only [hgdef, hψ₀, hA.integral_dotProduct_score, mul_zero]
  · simp_rw [hproj]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hterm : ∀ j, ∫ ω, (s n * g t n (X n j ω)) ^ 2 ∂μ =
        s n ^ 2 * (WithLp.ofLp t ⬝ᵥ WithLp.ofLp t) := fun j => by
      simp_rw [mul_pow]
      rw [integral_const_mul, integral_comp_of_map_eq (f := fun w => g t n w ^ 2)
        (hS.measurable_sample n j) (hS.map_sample n j) ((hgm t n).pow_const 2)]
      simp only [hgdef, hψ₀]
      rw [hA.integral_dotProduct_score_sq n, vecMul_dotProduct_mulVec_vecMul, hAΩ n,
        one_mulVec]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ← mul_assoc, hsdef, natCast_mul_inv_sqrt_sq hK hn, one_mul]
  · simp_rw [hproj]
    exact tendsto_sum_lindeberg_inv_sqrt_of_rpow hK hS.measurable_sample hS.map_sample
      (hgm t) hA.two_lt_q (fun n => (hmom t n).1) (fun n => (hmom t n).2) hε
  · rw [charFun_multivariateGaussian PosSemidef.one]
    simp [neg_div]

/-- **Theorem 3.1, vector case, from the Jacobian-form expansion** (p. C26, display (3.10);
proof pp. C53–C57): under `VecCLTAssumptions`, if `θ̃` is measurable and satisfies
`J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability coordinatewise, then for any
matrices `σₙ` with `σₙ σₙ′ = σ²ₙ = J₀⁻¹ Pₙ[ψψ′] (J₀⁻¹)′`, `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`.
The upper bound on the singular values of `J₀` is not needed (`σ⁻¹ = −A J₀` with
`A = −σ⁻¹ J₀⁻¹`, `A Ωₙ A′ = I`, so the remainder is `−A` applied to the Jacobian-form
remainder and `|Aᵢₗ| ≤ c₀^{-1/2}`). -/
theorem tendstoInDistribution_of_vecJacobian_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  set J := vecJacobian P ψa η₀ with hJ
  set A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => -((σ n)⁻¹ * (J n)⁻¹) with hAdef
  have hAΩ : ∀ n, A n * vecScoreCov P ψa ψb θ₀ η₀ n * (A n)ᵀ = 1 := fun n =>
    hA.mul_vecScoreCov_mul_transpose_eq_one (hσ n)
  have hAb : ∀ n i l, |A n i l| ≤ (Real.sqrt c₀)⁻¹ := fun n i l =>
    abs_apply_le_of_mul_mul_transpose_eq_one hA.c₀_pos (hAΩ n) (hA.variance_lower n) i l
  have hAJ : ∀ n, A n * J n = -(σ n)⁻¹ := fun n => by
    have hdet : IsUnit (J n).det := (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    rw [hAdef, neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hbase := tendstoInDistribution_sum_vecInfluence hK hS hA hAΩ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hbase ?_ fun n => ?_
  · refine tendstoInMeasure_euclidean_of_forall fun i => ?_
    have hsum : TendstoInMeasure μ (fun (n : ℕ) ω => ∑ l, -A n i l *
        ((J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) l +
          (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l)) atTop 0 :=
      tendstoInMeasure_zero_sum _ fun l _ => tendstoInMeasure_zero_const_mul
        (c := fun n => -A n i l) (C := (Real.sqrt c₀)⁻¹) (hw l)
        fun n => by rw [abs_neg]; exact hAb n i l
    refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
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
    simp only [Pi.sub_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      hD, hL, mulVec_smul, mulVec_sum, Finset.smul_sum]
  · refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)).aemeasurable
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.sub_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ => measurable_const.mul
      (((measurable_pi_apply l).comp (hθm n)).sub measurable_const))

/-- **Theorem 3.1, DML2 case, vector parameter** (p. C26, display (3.10)): under the
cross-fitting scheme, `VecCLTAssumptions`, `Pr(η̂_{0,k} ∉ T_N) → 0` and `√N εₙ → 0`, every
measurable vector DML2 estimate `θ̃` (Definition 3.2, (3.5), sup norm) satisfies
`√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for any matrices `σₙ` with `σₙ σₙ′ = σ²ₙ`, along an arbitrary
sequence of laws. -/
theorem tendstoInDistribution_dml2Vec (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_of_vecJacobian_expansion hK hS hA hθm
    (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      fun n ω hu => (hθ n ω).norm_le hu) hσ

end Theorem31VecCLT


/-! ### The DML1 estimator for a vector parameter -/

section DML1Vec

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- **The DML1 estimator, vector case** (Definition 3.1, p. C23): the fold estimates
`θ̌ₖ` solve the fold equations `E_{n,k} ψ(W; θ, η̂_{0,k}) = 0` approximately, in the sense of
(3.2) with the sup norm on `ℝ^d` and `Θ = ℝ^d`: `‖E_{n,k} ψ(W; θ̌ₖ, η̂_{0,k})‖ ≤
‖E_{n,k} ψ(W; θ, η̂_{0,k})‖ + ε` for every `k` and `θ`. The DML1 estimate is
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`. -/
def IsDML1EstimateVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (ε : ℝ)
    (θc : Fin K → Fin d → ℝ) : Prop :=
  ∀ k θ', ‖fun i => foldMean y k (fun w => vecScore ψa ψb (θc k) (z k) w i)‖ ≤
    ‖fun i => foldMean y k (fun w => vecScore ψa ψb θ' (z k) w i)‖ + ε

/-- The pooled estimating function of the one-fold sample consisting of fold `k` is the fold
estimating function `E_{n,k} ψ(W; θ, η̂_{0,k})`. -/
theorem dml2ScoreVec_restrictFold {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (k : Fin K)
    (θ : Fin d → ℝ) :
    dml2ScoreVec ψa ψb (fun j : Fin 1 × Fin n => y (k, j.2)) (fun _ => z k) θ =
      fun i => foldMean y k (fun w => vecScore ψa ψb θ (z k) w i) := by
  funext i
  simp [dml2ScoreVec, foldMean]

/-- A vector DML1 fold estimate is the vector DML2 estimate of the one-fold sample. -/
theorem IsDML1EstimateVec.isDML2EstimateVec_restrictFold {K n : ℕ}
    {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ}
    {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {ε : ℝ} {θc : Fin K → Fin d → ℝ}
    (h : IsDML1EstimateVec ψa ψb y z ε θc) (k : Fin K) :
    IsDML2EstimateVec ψa ψb (fun j : Fin 1 × Fin n => y (k, j.2)) (fun _ => z k) ε (θc k) :=
  fun θ' => by
    rw [dml2ScoreVec_restrictFold, dml2ScoreVec_restrictFold]
    exact h k θ'

variable [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲} {P : ℕ → Measure 𝒲}
  {Z : ℕ → Fin K → Ω → 𝒵}

/-- A single fold of a cross-fitting sample, with its nuisance estimate, is a one-fold
cross-fitting sample. -/
theorem CrossFitSample.restrictFold (hS : CrossFitSample μ K X P Z) (k : Fin K) :
    CrossFitSample μ 1 (fun n (j : Fin 1 × Fin n) => X n (k, j.2)) P (fun n _ => Z n k) where
  measurable_sample n _ := hS.measurable_sample n _
  iIndepFun_sample n := (hS.iIndepFun_sample n).precomp
    (g := fun j : Fin 1 × Fin n => (k, j.2)) fun _ _ hab =>
      Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj hab).2
  map_sample n _ := hS.map_sample n _
  measurable_nuisance n _ := hS.measurable_nuisance n k
  indepFun_nuisance n _ := hS.indepFun_nuisance n k

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] in
/-- The algebra of the DML1 average (p. C57, (A.22)):
`K^{-1/2} ∑ₖ [J √n (θ̌ₖ − θ₀) + n^{-1/2} ∑_{i ∈ I_k} fᵢ] = J √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ fᵢ`
with `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, `N = K n`. -/
theorem inv_sqrt_mul_sum_fold_eq (hK : 0 < K) (n : ℕ) (J : Matrix (Fin d) (Fin d) ℝ)
    (θc : Fin K → Fin d → ℝ) (θ₀ : Fin d → ℝ) (f : Fin K × Fin n → ℝ) (i : Fin d) :
    (Real.sqrt K)⁻¹ * ∑ k, ((J *ᵥ (Real.sqrt n • (θc k - θ₀))) i +
      (Real.sqrt n)⁻¹ * ∑ i' : Fin n, f (k, i')) =
      (J *ᵥ (Real.sqrt (K * n) • ((K : ℝ)⁻¹ • ∑ k, θc k - θ₀))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, f j := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hs0 : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  have hk : (Real.sqrt K)⁻¹ * Real.sqrt K = 1 := inv_mul_cancel₀ hs0
  have hKs : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK'.le).symm
  have hsum : ∑ k, (θc k - θ₀) = (K : ℝ) • ((K : ℝ)⁻¹ • ∑ k, θc k - θ₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hK'.ne', one_smul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have h1 : ∑ k, (J *ᵥ (Real.sqrt n • (θc k - θ₀))) i =
      Real.sqrt n * (K * (J *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc k - θ₀)) i) := by
    simp_rw [mulVec_smul]
    rw [← Finset.sum_apply, ← Finset.smul_sum, ← mulVec_sum, hsum, mulVec_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h2 : ∑ j, f j = ∑ k, ∑ i' : Fin n, f (k, i') := Fintype.sum_prod_type _
  rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum, ← h2, mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Real.sqrt_mul hK'.le, mul_inv]
  set a := (J *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc k - θ₀)) i
  linear_combination (Real.sqrt n * a * (Real.sqrt K)⁻¹) * hKs +
    (Real.sqrt n * a * Real.sqrt K) * hk

variable [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)]
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Theorem 3.1, DML1 case, vector parameter** (p. C26, display (3.10) with an `o_P(1)`
remainder; proof p. C57, (A.18)–(A.22)), Jacobian form, coordinate `i`: along an arbitrary
sequence of laws, under the cross-fitting scheme, `VecLinearScoreAssumptions`,
`Pr(η̂_{0,k} ∉ T_N) → 0` and `√N εₙ → 0`, if `θ̌ₖ` are vector DML1 fold estimates and
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, then `J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability.
The proof applies the DML2 expansion to each fold (a one-fold cross-fitting sample) and
averages, as in the paper. -/
theorem tendstoInMeasure_vecJacobian_mulVec_dml1_add (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0 := by
  have hε1 : Tendsto (fun n : ℕ => Real.sqrt ((1 : ℕ) * n) * ε n) atTop (𝓝 0) := by
    have hεa := hε.abs
    rw [abs_zero] at hεa
    refine squeeze_zero_norm (fun n => ?_) hεa
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfold : ∀ k : Fin K, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt ((1 : ℕ) * n) • (θc n ω k - θ₀ n))) i +
        (Real.sqrt ((1 : ℕ) * n))⁻¹ *
          ∑ j : Fin 1 × Fin n, vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, j.2) ω) i) atTop 0 :=
    fun k => tendstoInMeasure_vecJacobian_mulVec_dml2_add one_pos (hS.restrictFold k) hA
      (fun _ => hZT k) hε1 (fun n ω hu =>
        ((hθ n ω).isDML2EstimateVec_restrictFold k).norm_le hu) i
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) (tendstoInMeasure_zero_sum Finset.univ fun k _ => hfold k)
    fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  have hone : ∀ (k : Fin K), ∑ j : Fin 1 × Fin n,
      vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, j.2) ω) i =
      ∑ i' : Fin n, vecScore ψa ψb (θ₀ n) (η₀ n) (X n (k, i') ω) i := fun k => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_mul, hone]
  exact inv_sqrt_mul_sum_fold_eq hK n _ (θc n ω) (θ₀ n)
    (fun j => vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) i

/-- **Theorem 3.1, DML1 case, vector parameter** (p. C26): under the hypotheses of
`tendstoInMeasure_vecJacobian_mulVec_dml1_add`, `VecCLTAssumptions` and measurability of the
fold estimates, `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` and any matrices `σₙ`
with `σₙ σₙ′ = σ²ₙ`. -/
theorem tendstoInDistribution_dml1Vec (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    {ε : ℕ → ℝ} (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt (K * n) • ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_of_vecJacobian_expansion hK hS hA
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (fun n => by
      have h := (Finset.measurable_sum (f := fun k ω => θc n ω k) Finset.univ
        fun k _ => hθm n k).const_smul ((K : ℝ)⁻¹)
      exact h)
    (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      hθ) hσ

end DML1Vec


/-! ### Non-vacuity: independent two-point coordinates -/

section Example

/-- The law of `d` independent coordinates, each with the two-point law `(δ₁ + δ₋₁)/2`. -/
noncomputable def signLawPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => signLaw

instance (d : ℕ) : IsProbabilityMeasure (signLawPi d) := by
  unfold signLawPi; infer_instance

theorem integral_comp_eval_signLawPi {d : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (i : Fin d) :
    ∫ w, f (w i) ∂(signLawPi d) = (f 1 + f (-1)) / 2 := by
  rw [signLawPi, integral_comp_of_map_eq (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin d => signLaw) i).map_eq hf, integral_signLaw]

theorem integrable_comp_eval_signLawPi {d : ℕ} (f : ℝ → ℝ) (i : Fin d) :
    Integrable (fun w => f (w i)) (signLawPi d) :=
  (measurePreserving_eval (fun _ : Fin d => signLaw) i).integrable_comp_of_integrable
    (integrable_signLaw f)

/-- Under `signLawPi d` the coordinates are uncorrelated with unit variance. -/
theorem integral_mul_eval_signLawPi {d : ℕ} (i l : Fin d) :
    ∫ w, w i * w l ∂(signLawPi d) = if i = l then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [integral_comp_eval_signLawPi (f := fun x => x * x) (measurable_id.mul measurable_id)]
    norm_num
  · have hind : iIndepFun (fun i (w : Fin d → ℝ) => w i) (signLawPi d) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    rw [(hind.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable]
    have h0 := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
    simp only [id] at h0
    simp [h0]

/-- The score `ψ(w; θ) = −θ + w` on `ℝ^d` with independent two-point coordinates. -/
theorem vecScoreCov_signLawPi (d : ℕ) (n : ℕ) :
    vecScoreCov (fun _ => signLawPi d) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ w => w) (fun _ => 0) (fun _ => ()) n = 1 := by
  funext i l
  simp only [vecScoreCov, vecScore, mulVec_zero, zero_add]
  rw [integral_mul_eval_signLawPi, Matrix.one_apply]

/-- **Non-vacuity of `VecCLTAssumptions`**, with a nonsingular score covariance, in every
dimension `d`: the score `ψ(w; θ) = −θ + w` (`ψᵃ = −I`, `ψᵇ(w) = w`) under the law of `d`
independent two-point coordinates, with `θ₀ = 0`, `c₀ = c₁ = 1`, `q = 3`, the trivial
nuisance, `T = univ` and `δ = 0`. Here `J₀ = −I` and `E ψψ′ = I`. The nuisance is trivial,
so the cross-fitting, rate and orthogonality conditions hold trivially. -/
theorem vecCLTAssumptions_signLawPi (d : ℕ) :
    VecCLTAssumptions (fun _ => signLawPi d)
      (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w) (fun _ => 0)
      (fun _ => ()) (fun _ => Set.univ) 1 1 3 (fun _ => 0) where
  c₀_pos := one_pos
  two_le_q := by norm_num
  tendsto_δ := tendsto_const_nhds
  measurable_ψa i l := measurable_const
  measurable_ψb i := (measurable_pi_apply i).comp measurable_snd
  integral_score n i := by
    simp only [vecScore, mulVec_zero, zero_add]
    have h := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
    simpa using h
  jacobian_lower n v := by
    have : vecJacobian (fun _ => signLawPi d)
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n = -1 := by
      funext i l; simp [vecJacobian]
    rw [this, neg_mulVec, one_mulVec, norm_neg, one_mul]
  bias n i z _ := by
    simp only [vecScore, mulVec_zero, zero_add]
    have h := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
    simp only [id] at h
    simp [h]
  measurableSet_T n := MeasurableSet.univ
  mem_T n := Set.mem_univ _
  integrable_score n i z _ := by
    simp only [vecScore, mulVec_zero, zero_add]
    exact integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i
  moment_score n i z _ := by
    simp only [vecScore, mulVec_zero, zero_add]
    rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
      ((continuous_abs.measurable).pow_const _)]
    norm_num
  integrable_ψa n i l z _ := integrable_const _
  moment_ψa n i l z _ := by
    by_cases h : i = l <;> simp [Matrix.neg_apply, h]
  rate_jacobian n i l z _ := by simp
  rate_score n i z _ := by simp
  two_lt_q := by norm_num
  variance_lower n v := by
    rw [vecScoreCov_signLawPi, one_mulVec, one_mul]

/-- I.i.d. arrays with law `signLawPi d` exist (`exists_iid`). -/
theorem exists_iid_signLawPi (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ),
      (∀ i, Measurable (Y i)) ∧ (∀ i, HasLaw (Y i) (signLawPi d) μ) ∧ iIndepFun Y μ ∧
        IsProbabilityMeasure μ :=
  exists_iid _ (signLawPi d)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- In the example, the fold-averaged sample mean solves the vector DML2 equation exactly. -/
theorem isDML2EstimateVec_signLawPi_mean {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} {K : ℕ}
    (hK : 0 < K) (n : ℕ) (ω : Ω) :
    IsDML2EstimateVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0
      (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) := by
  refine isDML2EstimateVec_of_eq_zero (funext fun r => ?_)
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  set θ : Fin d → ℝ := fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n,
    Y (n, k, i) ω r with hθdef
  have hs : ∀ (k : Fin K) (i : Fin n),
      vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
        θ () (Y (n, k, i) ω) r = -θ r + Y (n, k, i) ω r := fun k i => by
    simp [vecScore, neg_mulVec, one_mulVec]
  show (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n,
    vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
      θ () (Y (n, k, i) ω) r = 0
  simp only [hs]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hk : ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-θ r + Y (n, k, i) ω r) =
        -θ r + (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r := fun k => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      field_simp
    have hθr : θ r = (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r := rfl
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← hθr]
    field_simp
    ring

/-- **Non-vacuity of the vector Theorem 3.1** (`tendstoInDistribution_dml2Vec`) with a
nonsingular covariance: for an i.i.d. array with independent two-point coordinates, the DML2
estimator with the score `−θ + w` is the sample mean, `σ = I`, and
`√N θ̃ ⇝ N(0, I_d)`. The nuisance is trivial, so the example does not exercise the
estimation of a nuisance. -/
theorem tendstoInDistribution_sqrt_mul_mean_signLawPi {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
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
  have h := tendstoInDistribution_dml2Vec hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d) (fun k => by simp)
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (fun n => measurable_pi_iff.2 fun r => measurable_const.mul (Finset.measurable_sum Finset.univ
      fun k : Fin K => fun _ => measurable_const.mul (Finset.measurable_sum Finset.univ fun i : Fin n => fun _ =>
        (measurable_pi_apply r).comp (hY (n, k, i)))))
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω)
    (σ := fun _ => 1) hσ
  simpa using h

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- In the example, the fold means `n⁻¹ ∑ᵢ Y(n, k, i)` solve the fold equations exactly, so they
are vector DML1 fold estimates with `ε = 0`. -/
theorem isDML1EstimateVec_signLawPi_foldMean {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} {K : ℕ}
    (n : ℕ) (ω : Ω) :
    IsDML1EstimateVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0
      (fun k r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) := by
  intro k θ'
  have h0 : (fun r => foldMean (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) k
      (fun w => vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
        (fun r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) () w r)) = 0 := by
    funext r
    simp only [foldMean, vecScore, neg_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      field_simp
      ring
  rw [h0, norm_zero, add_zero]
  exact norm_nonneg _

/-- **Non-vacuity of the vector Theorem 3.1 for DML1** (`tendstoInDistribution_dml1Vec`): in the
example with independent two-point coordinates, the DML1 estimator built from the fold means
satisfies `√N θ̃ ⇝ N(0, I_d)` with `σ = I`. The nuisance is trivial, so the example does not
exercise the estimation of a nuisance. -/
theorem tendstoInDistribution_dml1Vec_signLawPi {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((K : ℝ)⁻¹ • ∑ k : Fin K, fun r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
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
  have h := tendstoInDistribution_dml1Vec hK (crossFitSample_of_iid hY hind hlaw K)
    (vecCLTAssumptions_signLawPi d) (fun k => by simp)
    (θc := fun n ω k r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (fun n k => measurable_pi_iff.2 fun r => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i : Fin n => fun _ => (measurable_pi_apply r).comp (hY (n, k, i))))
    (ε := fun _ => 0) (by simp) (fun n ω => isDML1EstimateVec_signLawPi_foldMean n ω)
    (σ := fun _ => 1) hσ
  simpa using h

end Example

end EmpiricalProcess.DoubleML
