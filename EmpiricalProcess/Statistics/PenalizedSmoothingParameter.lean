/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The smoothing parameter of penalized estimators: entropy of penalty balls

van der Vaart and Wellner (2023), §3.4.3.1 "Smoothing Parameter" (pp. 436–437). For a penalty
`𝒥` on a linear parameter space that is positively homogeneous, `𝒥(cθ) = c𝒥(θ)` for `c > 0`, the
penalty balls are dilates of the unit penalty ball,
`{θ : 𝒥(θ) < δ/λ} = (δ/λ) {θ : 𝒥(θ) < 1}`, and therefore (p. 436–437) "the `ε`-covering numbers
of the set `{θ : 𝒥(θ) < δ/λ}` are the `(λ/δ)ε`-covering numbers of the set `{θ : 𝒥(θ) < 1}`,
relative to any norm". This is the identity behind the entropy-integral scaling
`J(δ, {𝒥 < δ/λ}) = (δ/λ) J(λ, {𝒥 < 1})` and the rate equation `J(λₙ, {𝒥 < 1}) ≲ √n λₙ²` of
§3.4.3.1.

## Main results

* `coveringNumber_image_le_of_lipschitzWith`: the covering number of a `K`-Lipschitz image at
  radius `Kε` is at most the covering number at radius `ε`.
* `coveringNumber_smul`: `N(cε, cA) = N(ε, A)` for `c > 0` in a normed space.
* `setOf_lt_eq_smul`: `{θ : 𝒥(θ) < r} = r {θ : 𝒥(θ) < 1}` for positively homogeneous `𝒥`, `r > 0`.
* `coveringNumber_penaltyBall`: `N(ε, {𝒥 < δ/λ}) = N((λ/δ)ε, {𝒥 < 1})` (p. 437).

## Generality and what is not formalized

* The norm is any norm on any real normed space and `𝒥` is any positively homogeneous function
  (not necessarily a seminorm). The covering numbers are Mathlib's internal covering numbers
  (centres in the set); the same proof applies to external ones.
* The resulting change of variables in the entropy integral, the balancing of the two terms of
  the rate (`λₙ` versus `J(λₙ, {𝒥 < 1})/(√n λₙ)`) and the discussion of the case `𝒥(θ₀) = ∞`
  are calculus and heuristics in the book and are not formalized.
-/

namespace EmpiricalProcess.PenalizedSmoothingParameter

open Metric Set
open scoped NNReal Pointwise

/-- The covering number of a `K`-Lipschitz image at radius `Kε` is at most the covering number
at radius `ε`. -/
theorem coveringNumber_image_le_of_lipschitzWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (ε : ℝ≥0)
    (A : Set X) : coveringNumber (K * ε) (f '' A) ≤ coveringNumber ε A := by
  simp only [coveringNumber, le_iInf_iff]
  intro C hCA hC
  refine (iInf_le _ (f '' C)).trans ?_
  refine (iInf_le _ (image_mono hCA)).trans ?_
  refine (iInf_le _ (hC.image_lipschitz hf)).trans ?_
  exact encard_image_le f C

/-- **Covering numbers of dilates**: `N(cε, cA) = N(ε, A)` for `c > 0`, in any real normed
space. -/
theorem coveringNumber_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ≥0}
    (hc : 0 < c) (ε : ℝ≥0) (A : Set E) :
    coveringNumber (c * ε) ((c : ℝ) • A) = coveringNumber ε A := by
  have hf : LipschitzWith c (fun x : E => (c : ℝ) • x) := by
    have := lipschitzWith_smul (β := E) (c : ℝ)
    simpa [Real.nnnorm_of_nonneg c.2] using this
  have hg : LipschitzWith c⁻¹ (fun x : E => ((c : ℝ))⁻¹ • x) := by
    have := lipschitzWith_smul (β := E) ((c : ℝ))⁻¹
    simpa [nnnorm_inv, Real.nnnorm_of_nonneg c.2] using this
  have himg : (c : ℝ) • A = (fun x : E => (c : ℝ) • x) '' A := (image_smul).symm
  apply le_antisymm
  · rw [himg]; exact coveringNumber_image_le_of_lipschitzWith hf ε A
  · have h := coveringNumber_image_le_of_lipschitzWith hg (c * ε) ((c : ℝ) • A)
    have hA : (fun x : E => ((c : ℝ))⁻¹ • x) '' ((c : ℝ) • A) = A := by
      rw [himg, image_image]
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      simp [smul_smul, inv_mul_cancel₀ hc']
    rwa [hA, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h

/-- For a positively homogeneous `𝒥` (`𝒥(cθ) = c𝒥(θ)`, `c > 0`), the penalty ball of radius
`r > 0` is the dilate `r {𝒥 < 1}` (p. 436). -/
theorem setOf_lt_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E → ℝ}
    (hJ : ∀ c : ℝ, 0 < c → ∀ θ, J (c • θ) = c * J θ) {r : ℝ} (hr : 0 < r) :
    {θ | J θ < r} = r • {θ | J θ < 1} := by
  ext θ
  constructor
  · intro h
    refine ⟨r⁻¹ • θ, ?_, ?_⟩
    swap
    · show r • (r⁻¹ • θ) = θ
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    show J (r⁻¹ • θ) < 1
    rw [hJ _ (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one]
    exact h
  · rintro ⟨θ', h', rfl⟩
    show J (r • θ') < r
    rw [hJ _ hr]
    have : J θ' < 1 := h'
    nlinarith

/-- **§3.4.3.1** (p. 437): for a positively homogeneous penalty, "the `ε`-covering numbers of
the set `{θ : 𝒥(θ) < δ/λ}` are the `(λ/δ)ε`-covering numbers of the set `{θ : 𝒥(θ) < 1}`",
relative to any norm. -/
theorem coveringNumber_penaltyBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} (hJ : ∀ c : ℝ, 0 < c → ∀ θ, J (c • θ) = c * J θ) {δ lam : ℝ≥0} (hδ : 0 < δ)
    (hlam : 0 < lam) (ε : ℝ≥0) :
    coveringNumber ε {θ | J θ < δ / lam} = coveringNumber (lam / δ * ε) {θ | J θ < 1} := by
  have hr : (0 : ℝ) < (δ / lam : ℝ≥0) := by
    rw [NNReal.coe_pos]; exact div_pos hδ hlam
  have hset : {θ | J θ < (δ : ℝ) / lam} = ((δ / lam : ℝ≥0) : ℝ) • {θ | J θ < 1} := by
    rw [← setOf_lt_eq_smul hJ hr, NNReal.coe_div]
  rw [hset, ← coveringNumber_smul (div_pos hδ hlam) (lam / δ * ε) {θ | J θ < 1},
    ← mul_assoc, div_mul_div_cancel₀ hlam.ne', div_self hδ.ne', one_mul]

/-- **Non-vacuity of `coveringNumber_penaltyBall`**: the norm of `ℝ` is positively homogeneous,
so the hypothesis holds, and the covering numbers in the conclusion are positive (the penalty
balls contain `0`). -/
theorem coveringNumber_penaltyBall_nonvacuous :
    (∀ c : ℝ, 0 < c → ∀ θ : ℝ, ‖c • θ‖ = c * ‖θ‖) ∧
    ∀ δ lam ε : ℝ≥0, 0 < δ → 0 < lam → 0 < coveringNumber ε {θ : ℝ | ‖θ‖ < δ / lam} := by
  refine ⟨fun c hc θ => by rw [norm_smul, Real.norm_of_nonneg hc.le], fun δ lam ε hδ hlam => ?_⟩
  refine coveringNumber_pos_iff.2 ⟨0, ?_⟩
  show ‖(0 : ℝ)‖ < δ / lam
  rw [norm_zero]
  exact div_pos (by exact_mod_cast hδ) (by exact_mod_cast hlam)

end EmpiricalProcess.PenalizedSmoothingParameter
