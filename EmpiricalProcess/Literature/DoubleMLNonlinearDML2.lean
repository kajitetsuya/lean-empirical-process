/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearCLT
import EmpiricalProcess.Literature.DoubleMLVectorRates

/-!
# Double/debiased machine learning with a non-linear score: Theorem 3.3 for DML2 and rates

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.3 (p. C29) states that the DML1 and DML2 estimators for a non-linear score
`ψ(w; θ, η)` satisfy `√N σ⁻¹ (θ̃ − θ₀) = N^{-1/2} ∑ᵢ ψ̄(Wᵢ) + O_P(ρ_N)` and are asymptotically
`N(0, I_d)`. The proof (p. C60) treats DML1 only ("the DML2 estimator can be treated
similarly"). This file supplies the DML2 case, where `θ̃` is an approximate minimizer over `Θ`
of the norm of the pooled criterion (Definition 3.2, (3.4)–(3.5), p. C23)
`θ ↦ K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})` (`pooledEmpMoment`), and the `O_P` rate form of the
remainder for both estimators.

## Main statements

* `sqrt_mul_norm_pooled_add_mulVec_le`: the deterministic core of Lemma 6.3 for the pooled
  criterion, obtained from the one-fold core `sqrt_mul_norm_add_mulVec_le_of_linearization`
  applied to the vector of nuisance values `(η̂_{0,1}, …, η̂_{0,K})` and the averaged population
  map `K⁻¹ ∑ₖ m(θ, ηₖ)`.
* `tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt`: **Lemma 6.3 for DML2**, with
  the fold-wise empirical-process bounds `I₂`, `I₅` as hypotheses: with probability tending to
  one, `√n ‖E_N ψ(W; θ₀, η₀) + J₀(θ̃ − θ₀)‖ ≤ 2Δ_N + √n (2(λ_N + λ′_N) + ε_N)`.
* `tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal`: the same with the
  bounds derived from the maximal inequality (Lemma 6.2) under `ScoreClassConditions`.
* `isBigOInProbability_mulVec_dml2_add_of_pooled_bound`,
  `isBigOInProbability_mulVec_dml1_add_of_fold_bound`: from these high-probability bounds, the
  Jacobian-form expansion `(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρₙ)`.
* `isBigOInProbability_studentized_nonlinear_of_expansion`: the same rate in the paper's
  normalization, `(√N σ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρₙ)`,
  `ψ̄ = −σ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`.
* `tendstoInDistribution_dml2_of_pooled_bound`, `tendstoInDistribution_dml2_nonlinear`:
  **Theorem 3.3, DML2**: `√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`.
* `isBigOInProbability_dml2_nonlinear`, `isBigOInProbability_dml1_nonlinear`: **Theorem 3.3
  with the `O_P` remainder**, DML2 and DML1, with the rate
  `Δ_N + √n (λ_N + λ′_N + ε_N)`, where `Δ_N` is any level bounding the deviation level
  `vcMaximalDevBound` of the maximal inequality for the difference class.
* Non-vacuity: `EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example` (two-point data,
  infinite score classes, explicit levels, nontrivial `N(0, 1)` limit for DML2).

## The rate

The paper's rate is `ρ_N = N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N) + N^{1/2} λ_N +
N^{1/2} λ′_N`. The rate formalized here is `Δ_N + √n (λ_N + λ′_N + ε_N)`, `n = N/K`, with
`Δ_N ≥ vcMaximalDevBound A₂ v₂ a₂ₙ σ₂ₙ m₂ q₂ n tₙ γₙ` for sequences `tₙ → ∞`, `γₙ → 0`. Two
differences, both as in `EmpiricalProcess.Literature.DoubleMLNonlinear` and
`EmpiricalProcess.Literature.DoubleMLMaximal`:

* the optimization error `√n ε_N` of (3.5) is not `O(ρ_N)` under the paper's
  `ε_N = o(δ_N N^{-1/2})` (the finding recorded for Theorem 3.1 and for (A.28) in
  `EmpiricalProcess.Literature.DoubleMLNonlinear`); it vanishes for exact solutions;
* the deviation level is, up to constants (with `a = a₂ₙ`, `σ = σ₂ₙ`, `q = q₂`), of order
  `σ √(log (a/σ)) + log (a/σ) n^{-1/2+1/q} + σ √(2tₙ) + tₙ γₙ^{-1/q} n^{-1/2+1/q}`; it matches
  the paper's `r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n` only with `σ₂ₙ = max(C r′_N, n^{-1/2})`
  and up to the slowly growing factors `√tₙ` (on `σ₂ₙ`) and `tₙ γₙ^{-1/q}` (on
  `n^{-1/2+1/q}`). The display (A.1) of the paper carries `σ √(v log n)`, so it does not give
  (A.37) as stated (the gap recorded in `EmpiricalProcess.Literature.DoubleMLMaximal`). Since
  the theorem holds for every `tₙ → ∞` with `γₙ → 0`, and `X = O_P(ρ)` iff
  `Pr(X > ℓₙ ρ) → 0` for all `ℓₙ → ∞` (`isBigOInProbability_iff_forall_tendsto`), letting
  `tₙ → ∞` and `γₙ → 0` arbitrarily slowly removes both factors: the paper's rate is
  `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate` and
  `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate`).

## Deviations from the paper

* As for DML1 (`EmpiricalProcess.Literature.DoubleMLNonlinearCLT`): sup norms on `ℝ^d`
  (`c₀/√d` for the paper's singular-value bounds), the bound `c₁` on the singular values of
  `J₀` used only as `|J₀,ᵢₗ| ≤ c₁`, Assumption 3.4(b) in the form of `ScoreClassConditions`
  for the score class and for the difference class, explicit levels.
* The pooled version of Lemma 6.3 needs the bounds `I₂ ≤ ι_N` and `I₅ ≤ Δ_N` for every fold
  (each fold's nuisance estimate is independent of that fold); `I₅` is then bounded for the
  pooled criterion by the average of the fold bounds, so the level `Δ_N` is not multiplied
  by `√K` (the normalization is `√n`, the fold size).
* The estimators are assumed measurable for the convergence in distribution only.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

/-! ### The pooled criterion and its deterministic linearization -/

section Pooled

variable {d K : ℕ} {𝒲 𝒵 : Type*}

/-- The pooled DML2 criterion `K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, ηₖ)` of (3.4), p. C23, for a sample
`y` indexed by `[K] × [n]` and nuisance values `z = (η₁, …, η_K)`. With `z` constant equal to
`η₀` it is the full-sample moment `E_N ψ(W; θ, η₀)`, `N = K n`. -/
noncomputable def pooledEmpMoment {n : ℕ} (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : Fin d → ℝ) : Fin d → ℝ :=
  (K : ℝ)⁻¹ • ∑ k, empMoment ψ (foldSample y k) θ (z k)

/-- The average of `K` copies of a vector is the vector. -/
lemma inv_smul_sum_const {E : Type*} [AddCommGroup E] [Module ℝ E] (hK : 0 < K) (v : E) :
    (K : ℝ)⁻¹ • ∑ _k : Fin K, v = v := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hK', one_smul]

/-- An average of vectors of norm at most `b` has norm at most `b`. -/
lemma norm_inv_smul_sum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hK : 0 < K) {v : Fin K → E} {b : ℝ} (hv : ∀ k, ‖v k‖ ≤ b) :
    ‖(K : ℝ)⁻¹ • ∑ k, v k‖ ≤ b := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK')]
  calc (K : ℝ)⁻¹ * ‖∑ k, v k‖ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, b :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hv k))
          (inv_nonneg.2 hK'.le)
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hK'.ne', one_mul]

/-- **The deterministic core of Lemma 6.3 for the pooled DML2 criterion** (Steps 1, 2 and 4 of
the proof, pp. C60–C62, for the criterion (3.5)): `Ψ̂ₖ(θ) = E_{n,k} ψ(W; θ, η̂ₖ)`,
`Ψ₀ₖ = E_{n,k} ψ(W; θ₀, η₀)`, `m(θ, η)` the population map, `s = √n > 0`. If `θ̃ ∈ Θ` is an
`ε`-minimizer of `‖K⁻¹ ∑ₖ Ψ̂ₖ‖` over `Θ`, every `η̂ₖ ∈ T`, the `I₂` and `I₅` bounds hold for every
fold, `Θ` contains the `R`-ball around `θ₀`, `∑ᵢ |s Ψ̄₀ᵢ| ≤ c₀ s min(τ, R)` for the average
`Ψ̄₀ = K⁻¹ ∑ₖ Ψ₀ₖ`, and `2(ε + 2r + 2ι) ≤ c₀ τ < c₀`, then
`s ‖Ψ̄₀ + J₀(θ̃ − θ₀)‖ ≤ 2Δ + s (2(λ + λ′) + ε)`.

The proof applies the one-fold core `sqrt_mul_norm_add_mulVec_le_of_linearization` with the
nuisance space `𝒵^K`, the nuisance value `(η̂₁, …, η̂_K)` and the averaged population map
`(θ, (ηₖ)ₖ) ↦ K⁻¹ ∑ₖ m(θ, ηₖ)`, which inherits identification, the `I₁` bound and the
linearization from `m` by averaging. Non-vacuity: through
`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`). -/
theorem sqrt_mul_norm_pooled_add_mulVec_le (hK : 0 < K) {Ψh : Fin K → (Fin d → ℝ) → Fin d → ℝ}
    {Ψ0 : Fin K → Fin d → ℝ} {m : (Fin d → ℝ) → 𝒵 → Fin d → ℝ} {θ₀ θc : Fin d → ℝ}
    {η₀ : 𝒵} {z : Fin K → 𝒵} {Θ : Set (Fin d → ℝ)} {T : Set 𝒵}
    {J : Matrix (Fin d) (Fin d) ℝ} {c₀ ε r ι τ lam lam' Δ R s : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s)
    (hJ : ∀ v, c₀ * ‖v‖ ≤ ‖J *ᵥ v‖) (hm0 : m θ₀ η₀ = 0)
    (hΘ : ∀ θ, ‖θ - θ₀‖ ≤ R → θ ∈ Θ)
    (hident : ∀ θ ∈ Θ, min ‖J *ᵥ (θ - θ₀)‖ c₀ ≤ 2 * ‖m θ η₀‖)
    (hI1 : ∀ θ ∈ Θ, ∀ y ∈ T, ‖m θ y - m θ η₀‖ ≤ r)
    (hlin : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ τ → ∀ y ∈ T, ‖m θ y - J *ᵥ (θ - θ₀)‖ ≤ lam + lam')
    (hθc : θc ∈ Θ)
    (hopt : ∀ θ ∈ Θ, ‖(K : ℝ)⁻¹ • ∑ k, Ψh k θc‖ ≤ ‖(K : ℝ)⁻¹ • ∑ k, Ψh k θ‖ + ε)
    (hz : ∀ k, z k ∈ T) (h2 : ∀ k, ∀ θ ∈ Θ, ‖Ψh k θ - m θ (z k)‖ ≤ ι)
    (h5 : ∀ k, ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ τ → s * ‖Ψh k θ - Ψ0 k - m θ (z k)‖ ≤ Δ)
    (hb : ∑ i, |s * ((K : ℝ)⁻¹ • ∑ k, Ψ0 k) i| ≤ c₀ * (s * min τ R))
    (hsmall : 2 * (ε + 2 * r + 2 * ι) ≤ c₀ * τ) (hτ1 : τ < 1) :
    s * ‖(K : ℝ)⁻¹ • ∑ k, Ψ0 k + J *ᵥ (θc - θ₀)‖ ≤ 2 * Δ + s * (2 * (lam + lam') + ε) := by
  set mbar : (Fin d → ℝ) → (Fin K → 𝒵) → Fin d → ℝ :=
    fun θ w => (K : ℝ)⁻¹ • ∑ k, m θ (w k) with hmbar
  have hconst : ∀ θ, mbar θ (fun _ => η₀) = m θ η₀ := fun θ => inv_smul_sum_const hK _
  refine sqrt_mul_norm_add_mulVec_le_of_linearization (Ψh := fun θ => (K : ℝ)⁻¹ • ∑ k, Ψh k θ)
    (m := mbar) (η₀ := fun _ => η₀) (z := z) (T := {w | ∀ k, w k ∈ T}) hc₀ hs hJ ?_ hΘ ?_ ?_ ?_
    hθc hopt hz ?_ ?_ hb hsmall hτ1
  · simp only [hmbar, hm0, Finset.sum_const_zero, smul_zero]
  · intro θ hθ
    rw [hconst]
    exact hident θ hθ
  · intro θ hθ w hw
    rw [hconst, ← inv_smul_sum_const hK (m θ η₀), hmbar]
    simp only
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact norm_inv_smul_sum_le hK fun k => hI1 θ hθ (w k) (hw k)
  · intro θ hθ hτ w hw
    rw [← inv_smul_sum_const hK (J *ᵥ (θ - θ₀)), hmbar]
    simp only
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact norm_inv_smul_sum_le hK fun k => hlin θ hθ hτ (w k) (hw k)
  · intro θ hθ
    simp only [hmbar]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact norm_inv_smul_sum_le hK fun k => h2 k θ hθ
  · intro θ hθ hτ
    simp only [hmbar]
    rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have h : ‖(K : ℝ)⁻¹ • ∑ k, (Ψh k θ - Ψ0 k - m θ (z k))‖ ≤ Δ / s :=
      norm_inv_smul_sum_le hK fun k => (le_div_iff₀' hs).2 (h5 k θ hθ hτ)
    exact (le_div_iff₀' hs).1 h

end Pooled

/-! ### Lemma 6.3 for the pooled criterion -/

section PooledLemma63

variable {d K : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite union of events with probabilities tending to `0` has probability tending to
`0`. -/
lemma tendsto_measure_iUnion_fin_of_tendsto {A : Fin K → ℕ → Set Ω}
    (h : ∀ k, Tendsto (fun n => μ (A k n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (⋃ k, A k n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ k, μ (A k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ => h k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => measure_iUnion_fintype_le μ _

variable [MeasurableSpace 𝒲]

/-- **Lemma 6.3 for the DML2 estimator** (p. C60; the paper's "the DML2 estimator can be
treated similarly", p. C60), high-probability form, along an arbitrary sequence of laws `Pₙ`:
for a sample `X` indexed by `[K] × [n]`, nuisance estimates `η̂ₖ = Zₖ`, and `θ̃` an
`ε_N`-minimizer over `Θ_N` of `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂ₖ)‖` (Definition 3.2, (3.5)), under the
population-level conditions of `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt`
(identification, `I₁`, linearization (A.35)) and, for every fold `k`, `Pr(η̂ₖ ∉ T_N) → 0`, the
bounds `I₂ ≤ ι_N` and `I₅ ≤ Δ_N` with probability tending to one, and
`√n E_{n,k} ψ(W; θ₀, η₀) = O_P(1)`, with `√n min(τ_N, R_N) → ∞` and eventually
`2(ε_N + 2r_N + 2ι_N) ≤ c₀ τ_N`, `τ_N < 1`: with probability tending to one,
`√n ‖E_N ψ(W; θ₀, η₀) + J₀(θ̃ − θ₀)‖ ≤ 2Δ_N + √n (2(λ_N + λ′_N) + ε_N)`, where
`E_N ψ(W; θ₀, η₀) = K⁻¹ ∑ₖ E_{n,k} ψ(W; θ₀, η₀)` is the full-sample moment.

Non-vacuity: through
`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`), via the maximal form. -/
theorem tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt (hK : 0 < K)
    {P : ℕ → Measure 𝒲} (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲} {Z : ℕ → Fin K → Ω → 𝒵}
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hI2 : ∀ k, Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n, ι n <
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω) -
        popMoment (P n) ψ θ (Z n k ω)‖}) atTop (𝓝 0))
    (hI5 : ∀ k, Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧
      Δ n < Real.sqrt n * ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω) -
        empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) -
          popMoment (P n) ψ θ (Z n k ω)‖}) atTop (𝓝 0))
    (hΨ0 : ∀ k i, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) i))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0) := by
  set B : ℕ → Set Ω := fun n => {ω | c₀ * (Real.sqrt n * min (τ n) (R n)) <
    ∑ i, |Real.sqrt n * pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) i|}
    with hBdef
  have hΨ0' : ∀ i, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) i) := by
    intro i
    have h := (IsBoundedInProbability.sum Finset.univ fun k _ => hΨ0 k i).const_mul
      (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|) fun _ => le_rfl
    have heq : (fun (n : ℕ) ω => (K : ℝ)⁻¹ * ∑ k, Real.sqrt n *
        empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) i) =
        fun (n : ℕ) ω => Real.sqrt n *
          pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) i := by
      funext n ω
      simp only [pooledEmpMoment, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [← heq]
    exact h
  have hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0) :=
    tendsto_measure_lt_of_isBoundedInProbability
      (IsBoundedInProbability.sum Finset.univ fun i _ => IsBoundedInProbability.abs (hΨ0' i))
      (hτR.const_mul_atTop hc₀)
  have hsum := (((tendsto_measure_iUnion_fin_of_tendsto hZT).add
    (tendsto_measure_iUnion_fin_of_tendsto hI2)).add
    (tendsto_measure_iUnion_fin_of_tendsto hI5)).add hB
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall, hτ1, eventually_ne_atTop 0] with n hsn hτn hn
  refine (measure_mono (t := (⋃ k, {ω | Z n k ω ∉ T n}) ∪
      (⋃ k, {ω | ∃ θ ∈ Θ n, ι n <
        ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω) -
          popMoment (P n) ψ θ (Z n k ω)‖}) ∪
      (⋃ k, {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧
        Δ n < Real.sqrt n * ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω) -
          empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) -
            popMoment (P n) ψ θ (Z n k ω)‖}) ∪ B n)
      fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, hBdef, not_or, not_exists,
    not_and, not_lt, not_not] at hnot
  obtain ⟨⟨⟨hz, h2⟩, h5⟩, hb⟩ := hnot
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have := sqrt_mul_norm_pooled_add_mulVec_le hK
    (Ψh := fun k θ => empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω))
    (Ψ0 := fun k => empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n))
    (m := popMoment (P n) ψ) (z := fun k => Z n k ω) hc₀ hs (hJ n) (hm0 n) (hΘ n)
    (hident n) (hI1 n) (hlin n) (hθh n ω) (hopt n ω) hz h2 h5 hb hsn hτn
  exact absurd hω (not_lt.2 this)

end PooledLemma63

/-! ### Lemma 6.3 for the pooled criterion from the maximal inequality -/

section PooledMaximal

variable {d K : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma 6.3 for the DML2 estimator with the maximal inequality**: the conclusion of
`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt` under the cross-fitting scheme
(`CrossFitSample`), with the fold-wise bounds `I₂`, `I₅` derived from Lemma 6.2 applied
conditionally on each fold's nuisance estimate
(`tendsto_measure_exists_lt_norm_empMoment_sub_popMoment`,
`tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub`) and `√n E_{n,k} ψ(W; θ₀, η₀) =
O_P(1)` from Chebyshev's inequality. The score class and the difference class satisfy
`ScoreClassConditions` (Assumption 3.4(b); for the difference class the paper derives the
entropy from (3.12), which is assumed here), `Pₙ ψⱼ(·; θ₀, η₀)² ≤ C`, and the levels satisfy
`vcMaximalDevBound … ≤ √n ι_N` and `vcMaximalDevBound … ≤ Δ_N` eventually, with `tₙ → ∞`,
`γₙ → 0`, exactly as in the one-fold version
`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`.

Non-vacuity: `tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`), with every hypothesis
discharged. -/
theorem tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal (hK : 0 < K)
    {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲} {Z : ℕ → Fin K → Ω → 𝒵}
    (hS : CrossFitSample μ K X P Z) (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0) := by
  have hmeas : ∀ n θ z j, Measurable fun w => ψ θ z w j := fun n θ z j =>
    (hC₁.measurable_score n θ j).comp (measurable_const.prodMk measurable_id)
  have hL2 : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, MemLp (fun w => ψ θ z w j) 2 (P n) :=
    fun n z hz θ hθ j => (hC₁.memLp_envelope n z hz).of_le (hmeas n θ z j).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hC₁.envelope n z hz θ hθ w j).trans (le_abs_self _))
  have hint : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, Integrable (fun w => ψ θ z w j) (P n) :=
    fun n z hz θ hθ j => (hL2 n z hz θ hθ j).integrable one_le_two
  have hSk : ∀ k n, Measurable fun ω => foldSample (fun j => X n j ω) k := fun k n =>
    measurable_foldSample (hS.measurable_sample n) k
  have hlawk : ∀ k n, μ.map (fun ω => foldSample (fun j => X n j ω) k) =
      Measure.pi fun _ => P n := fun k n =>
    map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n) (hS.map_sample n) k
  refine tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt hK ψ hc₀ hJ hm0 hΘ hident
    hI1 hlin hθh hopt hZT (fun k => ?_) (fun k => ?_) (fun k i => ?_) hτR hsmall hτ1
  · exact tendsto_measure_exists_lt_norm_empMoment_sub_popMoment
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Z := fun n ω => Z n k ω) (hSk k)
      (hlawk k) (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm
      (hZT k) hC₁ ht0 ht hγ0 hγ hι
  · exact tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Z := fun n ω => Z n k ω) (hSk k)
      (hlawk k) (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm
      (hZT k) hm0 hint (fun n j => hint n _ (hη₀T n) _ (hθ₀Θ n) j) hC₂ ht0 ht hγ0 hγ hΔ
  · have h := isBoundedInProbability_empProc_of_map_eq (hSk k) (hlawk k)
      (fun n => hL2 n _ (hη₀T n) _ (hθ₀Θ n) i) (fun n => hψ0 n i)
    simpa only [sqrt_mul_empMoment_apply_of_popMoment_eq_zero _ ψ (hm0 _)] using h

end PooledMaximal

/-! ### The Jacobian-form expansion and its rate -/

section Expansion

variable {d K : ℕ} {𝒲 𝒵 : Type*}

/-- The Jacobian-form expansion of the DML2 estimate in terms of the pooled moment:
`(J √N (θ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = √K · √n (E_N ψ(W; θ₀, η₀) + J (θ − θ₀))ᵢ`,
`N = K n`. -/
lemma mulVec_sqrt_smul_add_eq_pooled (hK : 0 < K) {n : ℕ}
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : Fin d → ℝ) (η₀ : 𝒵)
    (J : Matrix (Fin d) (Fin d) ℝ) (y : Fin K × Fin n → 𝒲) (θ : Fin d → ℝ) (i : Fin d) :
    (J *ᵥ (Real.sqrt (K * n) • (θ - θ₀))) i + (Real.sqrt (K * n))⁻¹ * ∑ j, ψ θ₀ η₀ (y j) i =
      Real.sqrt K *
        (Real.sqrt n * (pooledEmpMoment ψ y (fun _ => η₀) θ₀ + J *ᵥ (θ - θ₀)) i) := by
  have e := inv_sqrt_mul_sum_fold_eq hK n J (fun _ => θ) θ₀ (fun j => ψ θ₀ η₀ (y j) i) i
  rw [inv_smul_sum_const hK θ] at e
  rw [← e]
  have e2 : ∑ k, ((J *ᵥ (Real.sqrt n • (θ - θ₀))) i +
      (Real.sqrt n)⁻¹ * ∑ i' : Fin n, ψ θ₀ η₀ (y (k, i')) i) =
      ∑ k, Real.sqrt n * (empMoment ψ (foldSample y k) θ₀ η₀ + J *ᵥ (θ - θ₀)) i :=
    Finset.sum_congr rfl fun k _ => fold_term_eq_sqrt_mul_empMoment ψ θ₀ η₀ J y k θ i
  rw [e2]
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hs0 : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  have hKs : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK'.le).symm
  simp only [pooledEmpMoment, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  set a := ∑ k, empMoment ψ (foldSample y k) θ₀ η₀ i
  set b := (J *ᵥ (θ - θ₀)) i
  generalize Real.sqrt (K : ℝ) = s at hs0 hKs ⊢
  rw [hKs]
  field_simp

end Expansion

section Rates

variable {d K : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A high-probability bound `Pr(ρₙ < sₙ ‖Vₙ‖) → 0` (`sₙ ≥ 0`, sup norm) gives
`sₙ (Vₙ)ᵢ = O_P(ρₙ)` for every coordinate. -/
theorem isBigOInProbability_mul_apply_of_tendsto_measure {V : ℕ → Ω → Fin d → ℝ}
    {s ρ : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (h : Tendsto (fun n => μ {ω | ρ n < s n * ‖V n ω‖}) atTop (𝓝 0)) (i : Fin d) :
    IsBigOInProbability μ (fun n ω => s n * V n ω i) ρ := by
  refine IsBigOInProbability.of_abs_le_mul_on (A := fun n => {ω | s n * ‖V n ω‖ ≤ ρ n})
    (C := 1) (by simpa [Set.compl_ofPred, not_le] using h)
    (Eventually.of_forall fun n ω hω => ?_)
  have hω' : s n * ‖V n ω‖ ≤ ρ n := hω
  have hi : |V n ω i| ≤ ‖V n ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (V n ω) i
  rw [one_mul, abs_mul, abs_of_nonneg (hs n)]
  exact (mul_le_mul_of_nonneg_left hi (hs n)).trans hω'

/-- **The DML2 expansion with a rate, from the pooled bound of Lemma 6.3**: if
`Pr(ρₙ < √n ‖E_N ψ(W; θ₀, η₀) + J₀(θ̃ − θ₀)‖) → 0` with `ρₙ ≥ 0` eventually, then
`(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρₙ)` for every coordinate, `N = K n`.
Non-vacuity: through `isBigOInProbability_dml2_nonlinear_example`. -/
theorem isBigOInProbability_mulVec_dml2_add_of_pooled_bound (hK : 0 < K)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {θh : ℕ → Ω → Fin d → ℝ} {ρ : ℕ → ℝ}
    (hpool : Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0))
    (hρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n) (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) ρ := by
  have h := (isBigOInProbability_mul_apply_of_tendsto_measure
    (fun n => Real.sqrt_nonneg (n : ℝ)) hpool i).const_mul hρ0
    (c := fun _ => Real.sqrt K) (C := Real.sqrt K)
    fun _ => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _))
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  exact (mulVec_sqrt_smul_add_eq_pooled hK ψ (θ₀ n) (η₀ n) (J n) (fun j => X n j ω)
    (θh n ω) i).symm

/-- **The DML1 expansion with a rate, from the fold bounds of Lemma 6.3**: if for every fold
`Pr(ρₙ < √n ‖E_{n,k} ψ(W; θ₀, η₀) + J₀(θ̌ₖ − θ₀)‖) → 0` with `ρₙ ≥ 0` eventually, then for
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, `(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) = O_P(ρₙ)` (the step from
(A.28) to (3.10), p. C60, with the rate kept). Non-vacuity: through
`isBigOInProbability_dml1_nonlinear_example`. -/
theorem isBigOInProbability_mulVec_dml1_add_of_fold_bound (hK : 0 < K)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ρ : ℕ → ℝ}
    (hfold : ∀ k, Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)‖}) atTop (𝓝 0))
    (hρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n) (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) ρ := by
  have hk : ∀ k : Fin K, IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n *
      (empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)) i) ρ := fun k =>
    isBigOInProbability_mul_apply_of_tendsto_measure (fun n => Real.sqrt_nonneg (n : ℝ))
      (hfold k) i
  have h := (IsBigOInProbability.sum Finset.univ hρ0 fun k _ => hk k).const_mul hρ0
    (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  have e := inv_sqrt_mul_sum_fold_eq hK n (J n) (θc n ω) (θ₀ n)
    (fun j => ψ (θ₀ n) (η₀ n) (X n j ω) i) i
  rw [← e]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (fold_term_eq_sqrt_mul_empMoment ψ (θ₀ n) (η₀ n) (J n) (fun j => X n j ω) k
    (θc n ω k) i).symm

variable [MeasurableSpace 𝒲]

/-- **Theorem 3.3 in the paper's normalization, rate form** (p. C29): if the Jacobian-form
expansion holds with rate `ρₙ ≥ 0`, `Pₙ ψ(·; θ₀, η₀) = 0`, `c₀ ‖v‖ ≤ ‖J₀ v‖`, `|J₀,ᵢₗ| ≤ c₁`,
`Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q` (`q > 2`) and all eigenvalues of `Ωₙ = Pₙ[ψψ′]` are at least
`c₀`, then for any `σₙ` with `σₙ σₙ′ = J₀⁻¹ Ωₙ (J₀⁻¹)′`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρₙ)` with the influence function
`ψ̄ = −σₙ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)` of Theorem 3.3. The proof is that of the linear case
(`isBigOInProbability_studentized_of_vecJacobian_rate`) for the encoding of the influence
term as a linear score (`vecCLTAssumptions_encoded`). Non-vacuity: through
`isBigOInProbability_dml2_nonlinear_example`. -/
theorem isBigOInProbability_studentized_nonlinear_of_expansion {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n)
    (hw : ∀ l, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) l) ρ)
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i) ρ := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  have h := isBigOInProbability_studentized_of_vecJacobian_rate (X := X) hA hρ0 (θh := θh)
    (fun l => (hw l).congr_left (Eventually.of_forall fun n ω => by
      simp only [vecJacobian_encoded, vecScore_encoded, id])) (σ := σ)
    (fun n => by
      rw [hσ n]
      simp only [dmlVarianceVec, vecJacobian_encoded, vecScoreCov_encoded]) i
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  simp only [vecJacobian_encoded, vecScore_encoded, id]

end Rates

/-! ### Theorem 3.3 for the DML2 estimator -/

section Theorem33DML2

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

/-- **Theorem 3.3, DML2, from the pooled bound of Lemma 6.3** (p. C29): under the cross-fitting
scheme, if the DML2 estimate `θ̃` is measurable and satisfies the high-probability bound of
`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt` with a level `ρₙ → 0`,
`Pₙ ψ(·; θ₀, η₀) = 0`, `c₀ ‖v‖ ≤ ‖Jₙ v‖`, `|Jₙ,ᵢₗ| ≤ c₁`, `Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q`
(`q > 2`) and all eigenvalues of `Ωₙ = Pₙ[ψψ′]` are at least `c₀` (Assumption 3.4(d)), then
for any `σₙ` with `σₙ σₙ′ = Jₙ⁻¹ Ωₙ (Jₙ⁻¹)′`, `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`, `N = K n`.

The central limit theorem is that of Theorem 3.1
(`tendstoInDistribution_of_vecJacobian_expansion`) for the encoding of the influence term as a
linear score (`vecCLTAssumptions_encoded`), as for DML1
(`tendstoInDistribution_dml1_of_fold_bound`). Non-vacuity:
`tendstoInDistribution_dml2_nonlinear_example`. -/
theorem tendstoInDistribution_dml2_of_pooled_bound (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hpool : Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)))) atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  have hS' : CrossFitSample μ K X P (fun n _ _ => n) :=
    { measurable_sample := hS.measurable_sample
      iIndepFun_sample := hS.iIndepFun_sample
      map_sample := hS.map_sample
      measurable_nuisance := fun _ _ => measurable_const
      indepFun_nuisance := fun n _ => indepFun_const_left n _ }
  have hpool' : Tendsto (fun n => μ {ω | max (ρ n) 0 < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpool (fun _ => zero_le)
      fun n => measure_mono fun ω (hω : max (ρ n) 0 < _) => show ρ n < _ from
        lt_of_le_of_lt (le_max_left _ _) hω
  have hρ' : Tendsto (fun n => max (ρ n) 0) atTop (𝓝 0) := by
    simpa using hρ.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h0 : ∀ᶠ n in atTop, 0 ≤ max (ρ n) 0 := Eventually.of_forall fun _ => le_max_right _ _
  refine tendstoInDistribution_of_vecJacobian_expansion hK hS' hA hθm (fun i => ?_) fun n => ?_
  · have h := (isBigOInProbability_mulVec_dml2_add_of_pooled_bound hK hpool' h0 i).tendstoInMeasure
      h0 hρ'
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [vecJacobian_encoded, vecScore_encoded, id]
  · rw [hσ n]
    simp only [dmlVarianceVec, vecJacobian_encoded, vecScoreCov_encoded]

/-- **Theorem 3.3, DML2** (p. C29; the paper proves only DML1, p. C60): the DML2 estimator for
a non-linear score, an `ε_N`-minimizer over `Θ_N` of `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})‖`
(Definition 3.2, (3.5)), satisfies `√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` along an arbitrary sequence of
laws `Pₙ`, with `σ² = J₀⁻¹ E[ψψ′] (J₀⁻¹)′` and any `σ` with `σσ′ = σ²`, under the hypotheses of
the DML1 version `tendstoInDistribution_dml1_nonlinear` (the conditions of Lemma 6.3 with the
maximal inequality for every fold, `ρₙ = 2Δₙ + √n (2(λₙ + λ′ₙ) + εₙ) → 0`, the moment and
eigenvalue conditions) with the fold minimizations replaced by the pooled one, and with `θ̃`
measurable.

Deviations: as for `tendstoInDistribution_dml1_nonlinear` (sup norms, `ScoreClassConditions`
for the score class and the difference class, explicit levels). Non-vacuity:
`tendstoInDistribution_dml2_nonlinear_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`). -/
theorem tendstoInDistribution_dml2_nonlinear (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n) (hθm : ∀ n, Measurable (θh n))
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n)
    (hρ : Tendsto (fun n : ℕ => 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n)) atTop
      (𝓝 0))
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)))) atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  exact tendstoInDistribution_dml2_of_pooled_bound hK hS hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hθm
    hρ (tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal hK hS ψ hc₀ hJ
      hm0 hΘ hident hI1 hlin hθh hopt hZT hτR hsmall hτ1 hTm hη₀T hθ₀Θ hC₁ hC₂ hψ0 ht0 ht hγ0
      hγ hι hΔ) hσ

/-! ### Theorem 3.3 with the `O_P` remainder -/

/-- The level `2Δ + √n (2(λ + λ′) + ε)` of Lemma 6.3 is at most twice the rate
`Δ + √n (λ + λ′ + ε)` when `ε ≥ 0`. -/
lemma two_mul_add_sqrt_mul_le (n : ℕ) {Δ l ε : ℝ} (hε : 0 ≤ ε) :
    2 * Δ + Real.sqrt n * (2 * l + ε) ≤ 2 * (Δ + Real.sqrt n * (l + ε)) := by
  have := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hε
  nlinarith

/-- **Theorem 3.3, DML2, with the `O_P` remainder** (p. C29, the display
`√N σ⁻¹ (θ̃ − θ₀) = N^{-1/2} ∑ᵢ ψ̄(Wᵢ) + O_P(ρ_N)`), in the paper's normalization, coordinate
`i`: under the hypotheses of `tendstoInDistribution_dml2_nonlinear` without `ρₙ → 0` and the
measurability of `θ̃`, and with `Δₙ ≥ 0`, `λₙ + λ′ₙ ≥ 0`, `εₙ ≥ 0`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(Δₙ + √n (λₙ + λ′ₙ + εₙ))`,
`ψ̄ = −σₙ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`. Here `Δₙ` is any level with
`Δₙ ≥ vcMaximalDevBound A₂ v₂ a₂ₙ σ₂ₙ m₂ q₂ n tₙ γₙ` eventually for some `tₙ → ∞`, `γₙ → 0`;
with `σ₂ₙ = max(C r′_N, n^{-1/2})` this is the paper's
`r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n` up to the slowly growing factors `√tₙ` on `σ₂ₙ`
and `tₙ γₙ^{-1/q}` on `n^{-1/2+1/q}` (the gap in (A.1)/(A.37) recorded in
`EmpiricalProcess.Literature.DoubleMLMaximal`; both factors are removed, giving the paper's
rate, in `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`), and
`√n εₙ` is the optimization error, which the paper's `ρ_N` omits. Non-vacuity:
`isBigOInProbability_dml2_nonlinear_example`. -/
theorem isBigOInProbability_dml2_nonlinear (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n)
    (hΔ0 : ∀ n, 0 ≤ Δ n) (hlam0 : ∀ n, 0 ≤ lam n + lam' n) (hε0 : ∀ n, 0 ≤ ε n)
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i)
      (fun n => Δ n + Real.sqrt n * (lam n + lam' n + ε n)) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  have hpool := tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal hK hS ψ
    hc₀ hJ hm0 hΘ hident hI1 hlin hθh hopt hZT hτR hsmall hτ1 hTm hη₀T hθ₀Θ hC₁ hC₂ hψ0 ht0 ht
    hγ0 hγ hι hΔ
  have hρ0 : ∀ n, 0 ≤ 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  have hr0 : ∀ n, 0 ≤ Δ n + Real.sqrt n * (lam n + lam' n + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  refine isBigOInProbability_studentized_nonlinear_of_expansion hc₀ hJ hJ1 hψm hm0 hq hψq hψqC
    hΩ hr0 (fun l => ?_) hσ i
  exact (isBigOInProbability_mulVec_dml2_add_of_pooled_bound hK hpool
    (Eventually.of_forall hρ0) l).mono (Eventually.of_forall hρ0) (C := 2)
    (Eventually.of_forall fun n => two_mul_add_sqrt_mul_le n (hε0 n))

/-- **Theorem 3.3, DML1, with the `O_P` remainder** (p. C29), in the paper's normalization,
coordinate `i`: under the hypotheses of `tendstoInDistribution_dml1_nonlinear` without
`ρₙ → 0` and the measurability of the fold estimates, and with `Δₙ ≥ 0`, `λₙ + λ′ₙ ≥ 0`,
`εₙ ≥ 0`, the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` satisfies
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(Δₙ + √n (λₙ + λ′ₙ + εₙ))`; see
`isBigOInProbability_dml2_nonlinear` for the comparison with the paper's `ρ_N`. Non-vacuity:
`isBigOInProbability_dml1_nonlinear_example`. -/
theorem isBigOInProbability_dml1_nonlinear (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin K → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω k, θc n ω k ∈ Θ n)
    (hopt : ∀ n ω k, ∀ θ ∈ Θ n,
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θc n ω k) (Z n k ω)‖ ≤
        ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω)‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n)
    (hΔ0 : ∀ n, 0 ≤ Δ n) (hlam0 : ∀ n, 0 ≤ lam n + lam' n) (hε0 : ∀ n, 0 ≤ ε n)
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i)
      (fun n => Δ n + Real.sqrt n * (lam n + lam' n + ε n)) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  have hfold : ∀ k, Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) +
      ε n) < Real.sqrt n * ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)‖}) atTop (𝓝 0) := fun k =>
    tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal ψ
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Zh := fun n ω => Z n k ω)
      (θc := fun n ω => θc n ω k) hc₀ hJ hm0 hΘ hident hI1 hlin (fun n ω => hθc n ω k)
      (fun n ω => hopt n ω k) (hZT k) hτR hsmall hτ1
      (fun n => measurable_foldSample (hS.measurable_sample n) k)
      (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
        (hS.map_sample n) k)
      (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm hη₀T hθ₀Θ
      hC₁ hC₂ hψ0 ht0 ht hγ0 hγ hι hΔ
  have hρ0 : ∀ n, 0 ≤ 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  have hr0 : ∀ n, 0 ≤ Δ n + Real.sqrt n * (lam n + lam' n + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  refine isBigOInProbability_studentized_nonlinear_of_expansion
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hr0
    (fun l => ?_) hσ i
  exact (isBigOInProbability_mulVec_dml1_add_of_fold_bound hK hfold
    (Eventually.of_forall hρ0) l).mono (Eventually.of_forall hρ0) (C := 2)
    (Eventually.of_forall fun n => two_mul_add_sqrt_mul_le n (hε0 n))

end Theorem33DML2

end EmpiricalProcess.DoubleML
