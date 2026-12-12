/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLRates
import EmpiricalProcess.Literature.DoubleMLVector

/-!
# Double/debiased machine learning with a non-linear score: Lemma 6.3

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Lemma 6.3 (p. C60; proof pp. C60–C62) linearizes the subsample DML estimator `θ̌₀` of (3.2)
for a non-linear score `ψ(w; θ, η)`, `θ ∈ Θ ⊂ ℝ^d`, under Assumptions 3.3–3.4. This file
proves the lemma along an arbitrary sequence of laws `Pₙ` (the paper's reduction, p. C60) for
one subsample of size `n` with an independent nuisance estimate `η̂`, from the following inputs:

* the population map `m(θ, η) = Pₙ ψ(·; θ, η)` (`popMoment`) with `m(θ₀, η₀) = 0` (2.1), the
  identification condition `‖J₀(θ − θ₀)‖ ∧ c₀ ≤ 2 ‖m(θ, η₀)‖` on `Θ` and `c₀ ‖v‖ ≤ ‖J₀ v‖`
  (Assumption 3.3(c)), and `‖m(θ, η) − m(θ, η₀)‖ ≤ r_N` on `Θ × T_N` (the `I₁` bound of Step 1,
  from the definition of `r_N` in Assumption 3.4(c));
* the linearization `‖m(θ, η) − J₀(θ − θ₀)‖ ≤ λ_N + λ′_N` for `‖θ − θ₀‖ ≤ τ_N`, `η ∈ T_N`
  ((A.35) with Neyman near-orthogonality and the definition of `λ′_N`), derived from Gateaux
  derivatives in `norm_popMoment_sub_mulVec_le_of_gateaux`;
* the two empirical-process bounds that the paper obtains from its Lemma 6.2 (the maximal
  inequality the paper attributes to Chernozhukov, Chetverikov and Kato, 2014, applied
  conditionally on the auxiliary sample) and the entropy condition (3.12): with
  probability tending to one, `sup_{θ ∈ Θ} ‖E_n ψ(W; θ, η̂) − m(θ, η̂)‖ ≤ ι_N` with
  `ι_N = o(τ_N)` (the `I₂` bound of Step 1), and
  `sup_{‖θ − θ₀‖ ≤ τ_N} √n ‖E_n ψ(W; θ, η̂) − E_n ψ(W; θ₀, η₀) − m(θ, η̂)‖ ≤ Δ_N` (the `I₅`
  bound (A.36)–(A.37) of Step 3, `Δ_N ≍ r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n`).

Here the two consequences of Lemma 6.2 enter as the explicit hypotheses `hI2` and `hI5`.
Lemma 6.2 itself, and the derivation of `hI2`, `hI5` and `hΨ0` from it, are in
`EmpiricalProcess.Literature.DoubleMLMaximal`
(`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`). That derivation assumes
the entropy, envelope and variance conditions for the difference class
`{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀)}` (its hypothesis `hC₂`), and it requires explicit level
sequences `tₙ → ∞`, `γₙ → 0` with the levels `ι_N`, `Δ_N` bounding `vcMaximalDevBound`. The
conditions on the difference class are derived from those on the score class, (3.12) and the
definition of `r′_N` in `ScoreClassConditions.diffClass`
(`EmpiricalProcess.Literature.DoubleMLDifferenceClass`) and
`ScoreClassConditions.diffClass_of_rate`
(`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate`); the explicit levels are replaced by
the paper's rate in `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate` and
`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`.

## Main statements

* `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt`: **Lemma 6.3** (Steps 1, 2, 4),
  high-probability form: with probability tending to one,
  `√n ‖E_n ψ(W; θ₀, η₀) + J₀(θ̌ − θ₀)‖ ≤ 2Δ_N + √n (2(λ_N + λ′_N) + ε_N)`.
* `isBigOInProbability_sqrt_mul_empMoment_add_mulVec`: the same in `O_P` form, coordinatewise,
  `√n (E_n ψ(W; θ₀, η₀) + J₀(θ̌ − θ₀))ᵢ = O_P(Δ_N + √n (λ_N + λ′_N + ε_N))`, the
  Jacobian form of (A.28) with the rate obtained in the proof.
* `norm_popMoment_sub_mulVec_le_of_gateaux`: the linearization (A.35) from second-order Gateaux
  differentiability along `r ↦ (θ₀ + r(θ − θ₀), η₀ + r(η − η₀))`.
* Non-vacuity: `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_example` (hypotheses
  only; its conclusion is trivial, and no example with a nontrivial conclusion is given).

## Paper finding

(A.28) states the remainder `O_P(ρ′_n)`,
`ρ′_n = n^{-1/2} + r_N + r′_N + n^{1/2} λ_N + n^{1/2} λ′_N`, but the proof (the last display of
Step 2, p. C61, with (A.33) and (A.36)) establishes only
`O_P(n^{-1/2+1/q} log n + r′_N log^{1/2}(1/r′_N) + (ε_N + λ_N + λ′_N) √n)`: the log factors and
`n^{-1/2+1/q}` come from the maximal inequality, and `√n ε_N` is the optimization error of
(3.2), which (as in Theorem 3.1) need not be `O(ρ′_n)` under `ε_N = o(δ_N N^{-1/2})`. This is
the rate `ρ_N` of Theorem 3.3 (p. C29) plus `√N ε_N`; the formal statement here has the rate of
the proof. The paper's final step multiplies by "`Σ₀^{-1/2}`", a matrix not defined in the
lemma (presumably `σ₀⁻¹` is meant); the normalization by `σ₀⁻¹` is not formalized here (the
Jacobian form is equivalent since `c₀ ‖v‖ ≤ ‖J₀ v‖`).

## Deviations from the paper

* Norms on `ℝ^d` are sup norms; Assumption 3.3(c) is used in the form above.
* The bound `‖θ̌ − θ₀‖ ≤ τ_N` of Step 1 uses `I₂` only at `η̂` (the paper takes a maximum over
  `{η₀, η̂}`), and requires `2(ε_N + 2r_N + 2ι_N) ≤ c₀ τ_N` and `τ_N < 1` eventually (the
  paper's `ε_N, r_N, I₂ = o(τ_N)` with `τ_N → 0`).
* Step 4 needs `θ̄ = θ₀ − J₀⁻¹ E_n ψ(W; θ₀, η₀)` in `Θ` and in the `τ_N`-ball: this is derived
  from `√n E_n ψ(W; θ₀, η₀) = O_P(1)` and `√n min(τ_N, R_N) → ∞`, where `Θ` contains the ball of
  radius `R_N` around `θ₀` (Assumption 3.3(a) has `R_N = c₁ N^{-1/2} log N`).
* No measurability of the estimator or of the events is needed (outer measure).
* No law, i.i.d. structure of the sample `S`, or independence between `S` and the nuisance
  estimate `Zh` is assumed: all probabilistic content enters through the hypotheses `hZT`,
  `hI2`, `hI5` and `hΨ0` (in the paper these follow from the i.i.d. sampling, cross-fitting
  independence and Lemma 6.2). The measures `Pₙ` enter only through `m`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

section Moments

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- The empirical moment `E_n ψ(W; θ, η) = n⁻¹ ∑ᵢ ψ(Wᵢ; θ, η) ∈ ℝ^d` of a sample `y`. -/
noncomputable def empMoment {n : ℕ} (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin n → 𝒲)
    (θ : Fin d → ℝ) (z : 𝒵) : Fin d → ℝ :=
  fun i => (n : ℝ)⁻¹ * ∑ j, ψ θ z (y j) i

/-- The population moment `m(θ, η) = Q ψ(·; θ, η) ∈ ℝ^d`. -/
noncomputable def popMoment [MeasurableSpace 𝒲] (Q : Measure 𝒲)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ : Fin d → ℝ) (z : 𝒵) : Fin d → ℝ :=
  fun i => ∫ w, ψ θ z w i ∂Q

end Moments

/-! ### The linearization (A.35) -/

section Linearization

variable {d : ℕ} {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵]

/-- **The linearization (A.35)** (Step 2 of the proof of Lemma 6.3, p. C61): let
`m : ℝ^d × 𝒵 → ℝ^d` with `m(θ₀, η₀) = 0` and, for each coordinate `i`, let
`fᵢ(r) = mᵢ(θ₀ + r(θ − θ₀), η₀ + r(η − η₀))` and its derivative `f′ᵢ` be continuous on `[0, 1]`
and differentiable on `[0, 1)` with derivatives `f′ᵢ`, `f″ᵢ`. If
`|f′ᵢ(0) − (J₀(θ − θ₀))ᵢ| ≤ λ` (the derivative at `0` is `J₀(θ − θ₀) + ∂_η m(θ₀, η₀)[η − η₀]`,
and Neyman `λ`-near-orthogonality bounds the second term, Assumption 3.3(d)) and
`|f″ᵢ| ≤ λ′` on `(0, 1)` (the definition of `λ′_N`, Assumption 3.4(c)), then
`‖m(θ, η) − J₀(θ − θ₀)‖ ≤ λ + λ′`. -/
theorem norm_popMoment_sub_mulVec_le_of_gateaux {m : (Fin d → ℝ) → 𝒵 → Fin d → ℝ}
    {θ₀ θ : Fin d → ℝ} {η₀ η : 𝒵} (h0 : m θ₀ η₀ = 0) {J : Matrix (Fin d) (Fin d) ℝ}
    {f' f'' : Fin d → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (fun r : ℝ => m (θ₀ + r • (θ - θ₀)) (η₀ + r • (η - η₀)) i)
      (Set.Icc 0 1))
    (hc' : ∀ i, ContinuousOn (f' i) (Set.Icc 0 1))
    (hd : ∀ i, ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
      (fun r : ℝ => m (θ₀ + r • (θ - θ₀)) (η₀ + r • (η - η₀)) i) (f' i r) (Set.Icc 0 1) r)
    (hd' : ∀ i, ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt (f' i) (f'' i r) (Set.Icc 0 1) r)
    {lam lam' : ℝ} (hlam0 : 0 ≤ lam) (hlam'0 : 0 ≤ lam')
    (hlam : ∀ i, |f' i 0 - (J *ᵥ (θ - θ₀)) i| ≤ lam)
    (hlam' : ∀ i, ∀ r ∈ Set.Ioo (0 : ℝ) 1, |f'' i r| ≤ lam') :
    ‖m θ η - J *ᵥ (θ - θ₀)‖ ≤ lam + lam' := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hlam0 hlam'0)).2 fun i => ?_
  have h := abs_sub_sub_deriv_le_of_hasDerivWithinAt (hc i) (hc' i) (hd i) (hd' i) (hlam' i)
  have e1 : θ₀ + (1 : ℝ) • (θ - θ₀) = θ := by rw [one_smul, add_sub_cancel]
  have e2 : η₀ + (1 : ℝ) • (η - η₀) = η := by rw [one_smul, add_sub_cancel]
  have e3 : θ₀ + (0 : ℝ) • (θ - θ₀) = θ₀ := by rw [zero_smul, add_zero]
  have e4 : η₀ + (0 : ℝ) • (η - η₀) = η₀ := by rw [zero_smul, add_zero]
  beta_reduce at h
  rw [e1, e2, e3, e4, h0, Pi.zero_apply, sub_zero] at h
  rw [Real.norm_eq_abs, Pi.sub_apply]
  calc |m θ η i - (J *ᵥ (θ - θ₀)) i|
      = |(m θ η i - f' i 0) + (f' i 0 - (J *ᵥ (θ - θ₀)) i)| := by ring_nf
    _ ≤ |m θ η i - f' i 0| + |f' i 0 - (J *ᵥ (θ - θ₀)) i| := abs_add_le _ _
    _ ≤ lam' + lam := add_le_add h (hlam i)
    _ = lam + lam' := add_comm _ _

end Linearization

/-! ### Lemma 6.3 -/

section Lemma63

variable {d : ℕ} {𝒵 : Type*}

/-- **The deterministic core of Lemma 6.3** (Steps 1, 2 and 4 of the proof, pp. C60–C62), for
one realization: `Ψ̂(θ) = E_n ψ(W; θ, η̂)`, `Ψ₀ = E_n ψ(W; θ₀, η₀)`, `m(θ, η)` the population map,
`s = √n > 0`. If `θ̌ ∈ Θ` is an `ε`-minimizer of `‖Ψ̂‖` over `Θ`, `η̂ ∈ T`, the `I₂` and `I₅`
bounds hold, `Θ` contains the `R`-ball around `θ₀`, `∑ᵢ |s Ψ₀ᵢ| ≤ c₀ s min(τ, R)`, and
`2(ε + 2r + 2ι) ≤ c₀ τ < c₀`, then `s ‖Ψ₀ + J₀(θ̌ − θ₀)‖ ≤ 2Δ + s (2(λ + λ′) + ε)`. -/
theorem sqrt_mul_norm_add_mulVec_le_of_linearization {Ψh : (Fin d → ℝ) → Fin d → ℝ}
    {Ψ0 : Fin d → ℝ} {m : (Fin d → ℝ) → 𝒵 → Fin d → ℝ} {θ₀ θc : Fin d → ℝ} {η₀ z : 𝒵}
    {Θ : Set (Fin d → ℝ)} {T : Set 𝒵} {J : Matrix (Fin d) (Fin d) ℝ}
    {c₀ ε r ι τ lam lam' Δ R s : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s)
    (hJ : ∀ v, c₀ * ‖v‖ ≤ ‖J *ᵥ v‖) (hm0 : m θ₀ η₀ = 0)
    (hΘ : ∀ θ, ‖θ - θ₀‖ ≤ R → θ ∈ Θ)
    (hident : ∀ θ ∈ Θ, min ‖J *ᵥ (θ - θ₀)‖ c₀ ≤ 2 * ‖m θ η₀‖)
    (hI1 : ∀ θ ∈ Θ, ∀ y ∈ T, ‖m θ y - m θ η₀‖ ≤ r)
    (hlin : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ τ → ∀ y ∈ T, ‖m θ y - J *ᵥ (θ - θ₀)‖ ≤ lam + lam')
    (hθc : θc ∈ Θ) (hopt : ∀ θ ∈ Θ, ‖Ψh θc‖ ≤ ‖Ψh θ‖ + ε) (hz : z ∈ T)
    (h2 : ∀ θ ∈ Θ, ‖Ψh θ - m θ z‖ ≤ ι)
    (h5 : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ τ → s * ‖Ψh θ - Ψ0 - m θ z‖ ≤ Δ)
    (hb : ∑ i, |s * Ψ0 i| ≤ c₀ * (s * min τ R))
    (hsmall : 2 * (ε + 2 * r + 2 * ι) ≤ c₀ * τ) (hτ1 : τ < 1) :
    s * ‖Ψ0 + J *ᵥ (θc - θ₀)‖ ≤ 2 * Δ + s * (2 * (lam + lam') + ε) := by
  have hθ₀ : θ₀ ∈ Θ := hΘ θ₀ (by
    rw [sub_self, norm_zero]
    have h0 : 0 ≤ c₀ * (s * min τ R) :=
      (Finset.sum_nonneg fun i _ => abs_nonneg (s * Ψ0 i)).trans hb
    have h1 : 0 ≤ s * min τ R := (mul_nonneg_iff_of_pos_left hc₀).1 h0
    have h2 : 0 ≤ min τ R := (mul_nonneg_iff_of_pos_left hs).1 h1
    exact h2.trans (min_le_right _ _))
  have hdet : IsUnit J.det := (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc₀ hJ)
  -- Step 1: `‖θ̌ − θ₀‖ ≤ τ`
  have hm : ‖m θc η₀‖ ≤ ε + 2 * r + 2 * ι := by
    have a1 : ‖m θc η₀‖ ≤ ‖m θc z‖ + r := by
      have := norm_sub_norm_le (m θc η₀) (m θc z)
      rw [norm_sub_rev] at this
      linarith [hI1 θc hθc z hz]
    have a2 : ‖m θc z‖ ≤ ‖Ψh θc‖ + ι := by
      have := norm_sub_norm_le (m θc z) (Ψh θc)
      rw [norm_sub_rev] at this
      linarith [h2 θc hθc]
    have a3 := hopt θ₀ hθ₀
    have a4 : ‖Ψh θ₀‖ ≤ ‖m θ₀ z‖ + ι := by
      have := norm_sub_norm_le (Ψh θ₀) (m θ₀ z)
      linarith [h2 θ₀ hθ₀]
    have a5 : ‖m θ₀ z‖ ≤ r := by
      have := hI1 θ₀ hθ₀ z hz
      rwa [hm0, sub_zero] at this
    linarith
  have hJc : ‖J *ᵥ (θc - θ₀)‖ ≤ c₀ * τ := by
    have h := hident θc hθc
    by_cases hle : ‖J *ᵥ (θc - θ₀)‖ ≤ c₀
    · rw [min_eq_left hle] at h; linarith
    · push Not at hle
      rw [min_eq_right hle.le] at h
      nlinarith
  have hθcτ : ‖θc - θ₀‖ ≤ τ :=
    le_of_mul_le_mul_left ((hJ (θc - θ₀)).trans hJc) hc₀
  -- Step 4: `θ̄ = θ₀ − J₀⁻¹ Ψ₀`
  set θb : Fin d → ℝ := θ₀ - J⁻¹ *ᵥ Ψ0 with hθb
  have hJθb : J *ᵥ (θb - θ₀) = -Ψ0 := by
    rw [hθb, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hΨ0 : ‖Ψ0‖ ≤ c₀ * min τ R := by
    have h1 := norm_le_sum_abs Ψ0
    have h2' : ∑ i, |s * Ψ0 i| = s * ∑ i, |Ψ0 i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos hs]
    rw [h2'] at hb
    have : ∑ i, |Ψ0 i| ≤ c₀ * min τ R := by
      have h3 : s * ∑ i, |Ψ0 i| ≤ s * (c₀ * min τ R) := by linarith
      exact le_of_mul_le_mul_left h3 hs
    linarith
  have hθbn : ‖θb - θ₀‖ ≤ min τ R := by
    have h1 := hJ (θb - θ₀)
    rw [hJθb, norm_neg] at h1
    have h3 : c₀ * ‖θb - θ₀‖ ≤ c₀ * min τ R := h1.trans hΨ0
    exact le_of_mul_le_mul_left h3 hc₀
  have hθbΘ : θb ∈ Θ := hΘ θb (hθbn.trans (min_le_right _ _))
  have hθbτ : ‖θb - θ₀‖ ≤ τ := hθbn.trans (min_le_left _ _)
  have hb4 : s * ‖Ψh θb‖ ≤ Δ + s * (lam + lam') := by
    have e : Ψh θb = (Ψh θb - Ψ0 - m θb z) + (m θb z - J *ᵥ (θb - θ₀)) := by
      rw [hJθb]; abel
    have h1 := norm_add_le (Ψh θb - Ψ0 - m θb z) (m θb z - J *ᵥ (θb - θ₀))
    rw [← e] at h1
    have h5' := h5 θb hθbΘ hθbτ
    have hl := mul_le_mul_of_nonneg_left (hlin θb hθbΘ hθbτ z hz) hs.le
    have h1' := mul_le_mul_of_nonneg_left h1 hs.le
    rw [mul_add] at h1'
    linarith
  -- Step 2
  have e : Ψ0 + J *ᵥ (θc - θ₀) =
      Ψh θc - (Ψh θc - Ψ0 - m θc z) - (m θc z - J *ᵥ (θc - θ₀)) := by abel
  have h1 : ‖Ψ0 + J *ᵥ (θc - θ₀)‖ ≤
      ‖Ψh θc‖ + ‖Ψh θc - Ψ0 - m θc z‖ + ‖m θc z - J *ᵥ (θc - θ₀)‖ := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h5c := h5 θc hθc hθcτ
  have hlc := mul_le_mul_of_nonneg_left (hlin θc hθc hθcτ z hz) hs.le
  have hoc := mul_le_mul_of_nonneg_left (hopt θb hθbΘ) hs.le
  have h1' := mul_le_mul_of_nonneg_left h1 hs.le
  rw [mul_add, mul_add] at h1'
  rw [mul_add] at hoc
  linarith

/-- If `Yₙ = O_P(1)` and `aₙ → ∞`, then `Pr(Yₙ > aₙ) → 0`. -/
theorem tendsto_measure_lt_of_isBoundedInProbability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hY : IsBoundedInProbability μ Y) {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) : Tendsto (fun n => μ {ω | a n < Y n ω}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨M, hM⟩ := hY δ hδ
  filter_upwards [hM, ha.eventually_ge_atTop M] with n hn han
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact han.trans (hω.le.trans (le_abs_self _))

variable {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] {μ : Measure Ω}

/-- **Lemma 6.3** (p. C60; proof pp. C60–C62), high-probability form, along an arbitrary
sequence of laws `Pₙ`, for one subsample `Sₙ` of size `n` with nuisance estimate `η̂ₙ = Zₙ`:
under the identification and linearization conditions on the population map
`m(θ, η) = Pₙ ψ(·; θ, η)` described in the module docstring, the `ε_N`-minimization (3.2) over
`Θ_N`, `Pr(η̂ ∉ T_N) → 0`, the two empirical-process bounds `I₂ ≤ ι_N` and `I₅ ≤ Δ_N` with
probability tending to one (the consequences of Lemma 6.2 in the paper),
`√n E_n ψ(W; θ₀, η₀) = O_P(1)`, `√n min(τ_N, R_N) → ∞` and eventually
`2(ε_N + 2r_N + 2ι_N) ≤ c₀ τ_N`, `τ_N < 1`, with probability tending to one
`√n ‖E_n ψ(W; θ₀, η₀) + J₀(θ̌ − θ₀)‖ ≤ 2Δ_N + √n (2(λ_N + λ′_N) + ε_N)`. -/
theorem tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt {P : ℕ → Measure 𝒲}
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {S : (n : ℕ) → Ω → Fin n → 𝒲}
    {Zh : ℕ → Ω → 𝒵} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω, θc n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n, ‖empMoment ψ (S n ω) (θc n ω) (Zh n ω)‖ ≤
      ‖empMoment ψ (S n ω) θ (Zh n ω)‖ + ε n)
    (hZT : Tendsto (fun n => μ {ω | Zh n ω ∉ T n}) atTop (𝓝 0))
    (hI2 : Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n,
      ι n < ‖empMoment ψ (S n ω) θ (Zh n ω) - popMoment (P n) ψ θ (Zh n ω)‖}) atTop (𝓝 0))
    (hI5 : Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧
      Δ n < Real.sqrt n * ‖empMoment ψ (S n ω) θ (Zh n ω) -
        empMoment ψ (S n ω) (θ₀ n) (η₀ n) - popMoment (P n) ψ θ (Zh n ω)‖}) atTop (𝓝 0))
    (hΨ0 : ∀ i, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * empMoment ψ (S n ω) (θ₀ n) (η₀ n) i))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖})
      atTop (𝓝 0) := by
  set B : ℕ → Set Ω := fun n => {ω | c₀ * (Real.sqrt n * min (τ n) (R n)) <
    ∑ i, |Real.sqrt n * empMoment ψ (S n ω) (θ₀ n) (η₀ n) i|} with hBdef
  have hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0) :=
    tendsto_measure_lt_of_isBoundedInProbability
      (IsBoundedInProbability.sum Finset.univ fun i _ => IsBoundedInProbability.abs (hΨ0 i))
      (hτR.const_mul_atTop hc₀)
  have hsum := ((hZT.add hI2).add hI5).add hB
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall, hτ1, eventually_ne_atTop 0] with n hsn hτn hn
  refine (measure_mono (t := {ω | Zh n ω ∉ T n} ∪ {ω | ∃ θ ∈ Θ n,
      ι n < ‖empMoment ψ (S n ω) θ (Zh n ω) - popMoment (P n) ψ θ (Zh n ω)‖} ∪
      {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧ Δ n < Real.sqrt n * ‖empMoment ψ (S n ω) θ (Zh n ω) -
        empMoment ψ (S n ω) (θ₀ n) (η₀ n) - popMoment (P n) ψ θ (Zh n ω)‖} ∪ B n)
      fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, hBdef, not_or, not_exists, not_and, not_lt,
    not_not] at hnot
  obtain ⟨⟨⟨hz, h2⟩, h5⟩, hb⟩ := hnot
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have := sqrt_mul_norm_add_mulVec_le_of_linearization (Ψh := fun θ =>
      empMoment ψ (S n ω) θ (Zh n ω)) (m := popMoment (P n) ψ) hc₀ hs (hJ n) (hm0 n) (hΘ n)
    (hident n) (hI1 n) (hlin n) (hθc n ω) (hopt n ω) hz h2 h5 hb hsn hτn
  exact absurd hω (not_lt.2 this)

/-- **Lemma 6.3** (p. C60), `O_P` form, coordinatewise: under the hypotheses of
`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt` with `ε ≥ 0`,
`√n (E_n ψ(W; θ₀, η₀) + J₀(θ̌ − θ₀))ᵢ = O_P(Δ_N + √n (λ_N + λ′_N + ε_N))`. With
`Δ_N ≍ r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n` this is the Jacobian form of (A.28) with the
rate established in the paper's proof (the rate `ρ_N` of Theorem 3.3 plus `√n ε_N`). -/
theorem isBigOInProbability_sqrt_mul_empMoment_add_mulVec {P : ℕ → Measure 𝒲}
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {S : (n : ℕ) → Ω → Fin n → 𝒲}
    {Zh : ℕ → Ω → 𝒵} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω, θc n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n, ‖empMoment ψ (S n ω) (θc n ω) (Zh n ω)‖ ≤
      ‖empMoment ψ (S n ω) θ (Zh n ω)‖ + ε n)
    (hZT : Tendsto (fun n => μ {ω | Zh n ω ∉ T n}) atTop (𝓝 0))
    (hI2 : Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n,
      ι n < ‖empMoment ψ (S n ω) θ (Zh n ω) - popMoment (P n) ψ θ (Zh n ω)‖}) atTop (𝓝 0))
    (hI5 : Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧
      Δ n < Real.sqrt n * ‖empMoment ψ (S n ω) θ (Zh n ω) -
        empMoment ψ (S n ω) (θ₀ n) (η₀ n) - popMoment (P n) ψ θ (Zh n ω)‖}) atTop (𝓝 0))
    (hΨ0 : ∀ i, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * empMoment ψ (S n ω) (θ₀ n) (η₀ n) i))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1) (hε0 : ∀ n, 0 ≤ ε n) (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n *
      (empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)) i)
      (fun n => Δ n + Real.sqrt n * (lam n + lam' n + ε n)) := by
  have h := tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt ψ hc₀ hJ hm0 hΘ hident hI1
    hlin hθc hopt hZT hI2 hI5 hΨ0 hτR hsmall hτ1
  refine IsBigOInProbability.of_abs_le_mul_on (A := fun n => {ω | Real.sqrt n *
      ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖ ≤
        2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n)}) (C := 2)
    (by simpa [Set.compl_ofPred, not_le] using h) (Eventually.of_forall fun n ω hω => ?_)
  have hω' : Real.sqrt n * ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖ ≤
      2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) := hω
  have hi : |(empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)) i| ≤
      ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)) i
  have hs := Real.sqrt_nonneg (n : ℝ)
  rw [abs_mul, abs_of_nonneg hs]
  have := mul_le_mul_of_nonneg_left hi hs
  have := hε0 n
  have := mul_nonneg hs (hε0 n)
  nlinarith

end Lemma63

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of Lemma 6.3** (`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt`):
all hypotheses hold for the score `ψ(w; θ, η) = w − θ` on `ℝ` (`d = 1`) with a deterministic
sample `Wᵢ = 0` (a law `Pₙ = δ₀`), the trivial nuisance, `θ₀ = 0`, `Θ = ℝ`, `J₀ = −1`, `c₀ = 1`,
`τ_N = 1/2`, `R_N = 1`, `θ̌ = 0` and all rates `0`. It shows only that the hypotheses are
jointly satisfiable: the conclusion is trivial (the event is empty, both sides vanish) and the
empirical-process bounds are not exercised. No example with a nontrivial conclusion (random
sample, `ι_N → 0`, an `ε`-minimizer other than the mean) is given. -/
theorem tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_example {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) :
    Tendsto (fun (n : ℕ) => μ (Set.ofPred fun (_ : Ω) =>
      2 * (0 : ℝ) + Real.sqrt n * (2 * (0 + 0) + 0) <
      Real.sqrt n * ‖empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
        (fun (_ : Fin n) => (0 : ℝ)) 0 () + (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (0 - 0)‖))
      atTop (𝓝 0) := by
  refine tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt (P := fun _ => Measure.dirac 0)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
    (S := fun n _ _ => (0 : ℝ)) (Zh := fun _ _ => ()) (θ₀ := fun _ => 0) (η₀ := fun _ => ())
    (Θ := fun _ => Set.univ) (T := fun _ => Set.univ) (J := fun _ => -1) (c₀ := 1)
    (ε := fun _ => 0) (r := fun _ => 0) (ι := fun _ => 0) (τ := fun _ => 1 / 2)
    (lam := fun _ => 0) (lam' := fun _ => 0) (Δ := fun _ => 0) (R := fun _ => 1)
    (θc := fun _ _ => 0) one_pos ?_ ?_ (fun _ _ _ => Set.mem_univ _) ?_ ?_ ?_
    (fun _ _ => Set.mem_univ _) ?_ (by simp) ?_ ?_ ?_ ?_
    (Eventually.of_forall fun _ => by norm_num) (Eventually.of_forall fun _ => by norm_num)
  · intro n v
    rw [neg_mulVec, one_mulVec, norm_neg, one_mul]
  · intro n; funext i; simp [popMoment]
  · intro n θ _
    have : popMoment (Measure.dirac (0 : ℝ))
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ () = -θ := by
      funext i; simp [popMoment, Subsingleton.elim i 0]
    rw [this, neg_mulVec, one_mulVec, sub_zero, norm_neg]
    exact (min_le_left _ _).trans (by linarith [norm_nonneg θ])
  · intro n θ _ z _; simp
  · intro n θ _ _ z _
    have : popMoment (Measure.dirac (0 : ℝ))
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ z = -θ := by
      funext i; simp [popMoment, Subsingleton.elim i 0]
    rw [this, neg_mulVec, one_mulVec, sub_zero]
    simp
  · intro n ω θ _
    have : empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
        (fun (_ : Fin n) => (0 : ℝ)) 0 () = 0 := by
      funext i; simp [empMoment]
    rw [this, norm_zero, add_zero]
    exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hz : ∀ θ : Fin 1 → ℝ, empMoment
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
        (fun (_ : Fin n) => (0 : ℝ)) θ () - popMoment (Measure.dirac (0 : ℝ))
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ () = 0 := fun θ => by
      funext i
      simp [empMoment, popMoment, Subsingleton.elim i 0]
      field_simp
      ring
    have : {ω : Ω | ∃ θ ∈ (Set.univ : Set (Fin 1 → ℝ)), (0 : ℝ) <
        ‖empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
          (fun (_ : Fin n) => (0 : ℝ)) θ () - popMoment (Measure.dirac (0 : ℝ))
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ ()‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro θ _
      rw [hz θ, norm_zero]
    rw [this, measure_empty]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hz : ∀ θ : Fin 1 → ℝ, empMoment
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
        (fun (_ : Fin n) => (0 : ℝ)) θ () -
        empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
        (fun (_ : Fin n) => (0 : ℝ)) 0 () - popMoment (Measure.dirac (0 : ℝ))
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ () = 0 := fun θ => by
      funext i
      simp [empMoment, popMoment, Subsingleton.elim i 0]
      field_simp
      ring
    have : {ω : Ω | ∃ θ ∈ (Set.univ : Set (Fin 1 → ℝ)), ‖θ - 0‖ ≤ 1 / 2 ∧ (0 : ℝ) <
        Real.sqrt n * ‖empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
          (fun (_ : Fin n) => (0 : ℝ)) θ () -
          empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
          (fun (_ : Fin n) => (0 : ℝ)) 0 () - popMoment (Measure.dirac (0 : ℝ))
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0) θ ()‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro θ _ _
      rw [hz θ, norm_zero, mul_zero]
    rw [this, measure_empty]
  · intro i
    have h : (fun (n : ℕ) (ω : Ω) => Real.sqrt n *
        empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) => fun _ => w - θ 0)
          (fun (_ : Fin n) => (0 : ℝ)) 0 () i) = fun _ _ => 0 := by
      funext n ω; simp [empMoment]
    rw [h]
    exact isBoundedInProbability_const (C := 0) fun _ => by simp
  · have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hm : min (1 / 2 : ℝ) 1 = 1 / 2 := by norm_num
    simp only [hm]
    exact h

end Example

end EmpiricalProcess.DoubleML
