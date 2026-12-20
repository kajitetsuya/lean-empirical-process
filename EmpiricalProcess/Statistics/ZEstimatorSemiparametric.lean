/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Z-estimators: the operator algebra of Example 3.3.10 (semiparametric likelihood)

van der Vaart and Wellner (2023), §3.3.1, Example 3.3.10 (pp. 422–427). The example applies
Theorem 3.3.1 to the maximum likelihood estimator `(θ̂, η̂)` in a mixture model with an additional
direct sample from the mixing distribution. This file formalizes the two algebraic steps of the
book's verification that the derivative `Ψ̇₀` is continuously invertible (pp. 426–427).

## Main results

* `blockInverse`, `blockMap_blockInverse`, `blockInverse_blockMap`: the inverse of a `2 × 2`
  block operator `Ψ̇ = [[Ψ̇₁₁, Ψ̇₁₂], [Ψ̇₂₁, Ψ̇₂₂]]` through the Schur complement
  `V = Ψ̇₂₂ − Ψ̇₂₁Ψ̇₁₁⁻¹Ψ̇₁₂` (the display at the top of p. 426), for continuous linear maps between
  arbitrary normed spaces with continuous linear inverses of `Ψ̇₁₁` and `V`.
* `eq_zero_of_inner_add_inner_sub` : the injectivity step for (3.3.12) (pp. 426–427), in weak
  form in a real inner product space: if `⟪h, g⟫ + ⟪Bh, Bg⟫ − (⟪Bh, ℓ⟫/‖ℓ‖²)⟪ℓ, Bg⟫ = 0` for every
  `g`, then `h = 0`. With `B = B_{θ₀,η₀}`, `ℓ = ℓ̇_{θ₀,η₀}` and `‖ℓ‖² = I₀` this is
  `h + B*Bh − (P₀[A₀h ℓ̇₀]/I₀)B*ℓ̇₀ = 0 ⇒ h = 0` (the `y`-part of `A₀h` is orthogonal to `ℓ̇₀`).

## Deviation from the book

The book splits (3.3.12) into the cases `P₀A₀hℓ̇₀ = 0` and
`P₀ℓ̇₀A₀(I + B₀*B₀)⁻¹B₀*ℓ̇₀ = I₀` and excludes the second by positivity of the efficient Fisher
information. The proof here tests the equation with `g = h` and gets
`‖cℓ − Bh‖² + ‖h‖² = 0` with `c = ⟪Bh, ℓ⟫/‖ℓ‖²`, so neither the inverse of `I + B*B` (hence no
completeness or adjoint) nor the efficient information is needed. (In the book's model the
efficient information is in fact automatically positive when `I₀ > 0`: `(ℓ̇₀, 0)` lies in the
closed range of `h ↦ (B₀h, h)` only if `ℓ̇₀ = 0`.)

## Not formalized

Consistency in Example 3.3.10 (its discussion is omitted in the book). For the normal kernel
the asymptotic normality of `θ̂ₙ` with variance `1/P₀(ℓ̇₀ − A₀(A₀*A₀)⁻¹A₀*ℓ̇₀)²` is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`, given consistency and an
approximate zero. The derivative `Ψ̇₀`
(the book omits "the somewhat tedious verification") is `mixtureDerivCLM` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`, and the Fréchet differentiability for the
normal kernel is `frechetDirDiff_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`. The Fredholm step (an operator `I + K`
with `K` compact is continuously invertible iff it is one-to-one; Rudin (1973), pp. 99–103), its
combination with the injectivity step, and the bound `0 ≤ Bh ≤ 1` are in
`EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm`; the mixture model, its score
operators, the identities `A*ℓ = B*ℓ` and `A*A = I + B*B`, positivity of the efficient information,
and the book's dichotomy route for (3.3.12) are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureModel`; the `x`-derivative of `Bh`, the Donsker
property of the mixture scores `x ↦ B_{θ,η}h(x)` in the normal model (the `x`-part of (3.3.11)) and
`B₀` as a bounded operator `L₂(η₀) → L₂(P₀)` with the closure step are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureScore`; the full condition (3.3.11) (the lift to
`(x, y)`, the `θ`-scores and the `L₂`-continuity condition) is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`.
-/

namespace EmpiricalProcess

namespace ZEstimator

section Block

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The block operator `(x, y) ↦ (Ax + By, Cx + Dy)`. -/
def blockMap (A : E₁ →L[ℝ] F₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂) (D : E₂ →L[ℝ] F₂) :
    E₁ × E₂ →L[ℝ] F₁ × F₂ :=
  (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + B.comp (ContinuousLinearMap.snd ℝ E₁ E₂)).prod
    (C.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + D.comp (ContinuousLinearMap.snd ℝ E₁ E₂))

@[simp] theorem blockMap_apply (A : E₁ →L[ℝ] F₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂)
    (D : E₂ →L[ℝ] F₂) (p : E₁ × E₂) :
    blockMap A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := rfl

/-- The book's inverse (p. 426), with `A⁻¹ = Ai` and `V⁻¹ = Vi`:
`(u, v) ↦ (A⁻¹u + A⁻¹BV⁻¹CA⁻¹u − A⁻¹BV⁻¹v, −V⁻¹CA⁻¹u + V⁻¹v)`. -/
def blockInverse (Ai : F₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂) (Vi : F₂ →L[ℝ] E₂) :
    F₁ × F₂ →L[ℝ] E₁ × E₂ :=
  ((Ai + Ai.comp (B.comp (Vi.comp (C.comp Ai)))).comp (ContinuousLinearMap.fst ℝ F₁ F₂) -
      (Ai.comp (B.comp Vi)).comp (ContinuousLinearMap.snd ℝ F₁ F₂)).prod
    (-(Vi.comp (C.comp Ai)).comp (ContinuousLinearMap.fst ℝ F₁ F₂) +
      Vi.comp (ContinuousLinearMap.snd ℝ F₁ F₂))

@[simp] theorem blockInverse_apply (Ai : F₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] F₁) (C : E₁ →L[ℝ] F₂)
    (Vi : F₂ →L[ℝ] E₂) (q : F₁ × F₂) :
    blockInverse Ai B C Vi q = (Ai q.1 + Ai (B (Vi (C (Ai q.1)))) - Ai (B (Vi q.2)),
      -Vi (C (Ai q.1)) + Vi q.2) := by
  simp [blockInverse, sub_eq_add_neg]

/-- **The block inverse is a right inverse** (Example 3.3.10, p. 426): if `A⁻¹` inverts `Ψ̇₁₁ = A`
and `V⁻¹` inverts the Schur complement `V = D − CA⁻¹B` (both sides), then
`Ψ̇ ∘ blockInverse = id`. -/
theorem blockMap_blockInverse {A : E₁ →L[ℝ] F₁} {Ai : F₁ →L[ℝ] E₁} (hA : ∀ u, A (Ai u) = u)
    {B : E₂ →L[ℝ] F₁} {C : E₁ →L[ℝ] F₂} {D : E₂ →L[ℝ] F₂} {Vi : F₂ →L[ℝ] E₂}
    (hV : ∀ v, D (Vi v) - C (Ai (B (Vi v))) = v) (q : F₁ × F₂) :
    blockMap A B C D (blockInverse Ai B C Vi q) = q := by
  obtain ⟨u, v⟩ := q
  simp only [blockMap_apply, blockInverse_apply, map_add, map_sub, map_neg, hA]
  refine Prod.ext ?_ ?_
  · simp only
    abel
  · simp only
    have h1 := hV (C (Ai u))
    have h2 := hV v
    rw [← sub_eq_zero] at h1 h2 ⊢
    have : C (Ai u) + C (Ai (B (Vi (C (Ai u))))) - C (Ai (B (Vi v))) +
        (-D (Vi (C (Ai u))) + D (Vi v)) - v =
        -(D (Vi (C (Ai u))) - C (Ai (B (Vi (C (Ai u))))) - C (Ai u)) +
          (D (Vi v) - C (Ai (B (Vi v))) - v) := by abel
    rw [this, h1, h2, neg_zero, add_zero]

/-- **The block inverse is a left inverse** (Example 3.3.10, p. 426): if `A⁻¹A = id` and
`V⁻¹V = id` for `V = D − CA⁻¹B`, then `blockInverse ∘ Ψ̇ = id`; with
`blockMap_blockInverse`, `Ψ̇` is continuously invertible. -/
theorem blockInverse_blockMap {A : E₁ →L[ℝ] F₁} {Ai : F₁ →L[ℝ] E₁} (hA : ∀ x, Ai (A x) = x)
    {B : E₂ →L[ℝ] F₁} {C : E₁ →L[ℝ] F₂} {D : E₂ →L[ℝ] F₂} {Vi : F₂ →L[ℝ] E₂}
    (hV : ∀ y, Vi (D y - C (Ai (B y))) = y) (p : E₁ × E₂) :
    blockInverse Ai B C Vi (blockMap A B C D p) = p := by
  obtain ⟨x, y⟩ := p
  have hVi : ∀ y, Vi (D y) = y + Vi (C (Ai (B y))) := fun y => by
    have := hV y; rw [map_sub, sub_eq_iff_eq_add] at this; exact this
  simp only [blockMap_apply, blockInverse_apply, map_add, hA]
  refine Prod.ext ?_ ?_
  · simp only [hVi]
    simp only [map_add]
    abel
  · simp only [hVi]
    abel

/-- The block operator is a continuous linear equivalence under the hypotheses of
`blockMap_blockInverse` and `blockInverse_blockMap`. -/
def blockEquiv {A : E₁ →L[ℝ] F₁} {Ai : F₁ →L[ℝ] E₁} (hA : ∀ u, A (Ai u) = u)
    (hA' : ∀ x, Ai (A x) = x) {B : E₂ →L[ℝ] F₁} {C : E₁ →L[ℝ] F₂} {D : E₂ →L[ℝ] F₂}
    {Vi : F₂ →L[ℝ] E₂} (hV : ∀ v, D (Vi v) - C (Ai (B (Vi v))) = v)
    (hV' : ∀ y, Vi (D y - C (Ai (B y))) = y) : (E₁ × E₂) ≃L[ℝ] (F₁ × F₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (blockMap A B C D) (blockInverse Ai B C Vi)
    (ContinuousLinearMap.ext (blockMap_blockInverse hA hV))
    (ContinuousLinearMap.ext (blockInverse_blockMap hA' hV'))

/-- Non-vacuity of `blockEquiv`: the shear `(x, y) ↦ (x + y, x + 2y)` on `ℝ × ℝ` (`A = B = C = 1`,
`D = 2`, Schur complement `V = 2 − 1 = 1`) is inverted by `blockInverse`. -/
example (q : ℝ × ℝ) :
    blockMap (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (blockInverse (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) q) = q :=
  blockMap_blockInverse (fun _ => rfl) (fun v => by simp; ring) q

end Block

section Injective

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

open scoped RealInnerProductSpace

/-- **The injectivity step for (3.3.12)** (Example 3.3.10, pp. 426–427), in weak form: for a
linear map `B : H → G` between real inner product spaces and `ℓ ∈ G`, a solution `h` of
`⟪h, g⟫ + ⟪Bh, Bg⟫ − (⟪Bh, ℓ⟫/‖ℓ‖²)⟪ℓ, Bg⟫ = 0` for all `g` (the weak form of
`h + B*Bh − (⟪Bh, ℓ⟫/I₀)B*ℓ = 0`, `I₀ = ‖ℓ‖²`) is `0`. No completeness, adjoint or efficient
information is needed (see the module docstring). -/
theorem eq_zero_of_inner_add_inner_sub (B : H →ₗ[ℝ] G) (ℓ : G) {h : H}
    (hh : ∀ g, ⟪h, g⟫ + ⟪B h, B g⟫ - ⟪B h, ℓ⟫ / ‖ℓ‖ ^ 2 * ⟪ℓ, B g⟫ = 0) : h = 0 := by
  set c := ⟪B h, ℓ⟫ / ‖ℓ‖ ^ 2 with hc
  have h1 := hh h
  have hcℓ : c * ‖ℓ‖ ^ 2 = ⟪B h, ℓ⟫ := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp
    · rw [hc, div_mul_cancel₀ _ (by positivity)]
  have hcℓ' : c * ‖ℓ‖ ^ 2 = ⟪ℓ, B h⟫ := by rw [hcℓ, real_inner_comm]
  have h1' : ‖h‖ ^ 2 + ‖B h‖ ^ 2 - c * ⟪ℓ, B h⟫ = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact h1
  have e : ‖c • ℓ - B h‖ ^ 2 = c ^ 2 * ‖ℓ‖ ^ 2 - 2 * (c * ⟪ℓ, B h⟫) + ‖B h‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  have hsq : ‖c • ℓ - B h‖ ^ 2 + ‖h‖ ^ 2 = 0 := by
    rw [e]
    linear_combination c * hcℓ' + h1'
  have : ‖h‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖c • ℓ - B h‖]) (sq_nonneg _)
  simpa using this

/-- Non-vacuity of `eq_zero_of_inner_add_inner_sub`: its hypothesis holds for `h = 0` (for any
`B` and `ℓ`), and it applies with `B = id` on `ℝ` and `ℓ = 1`. -/
example (B : H →ₗ[ℝ] G) (ℓ : G) :
    ∀ g, ⟪(0 : H), g⟫ + ⟪B 0, B g⟫ - ⟪B 0, ℓ⟫ / ‖ℓ‖ ^ 2 * ⟪ℓ, B g⟫ = 0 := fun g => by simp

example {h : ℝ} (hh : ∀ g : ℝ, ⟪h, g⟫ + ⟪LinearMap.id (R := ℝ) h, LinearMap.id (R := ℝ) g⟫ -
    ⟪LinearMap.id (R := ℝ) h, (1 : ℝ)⟫ / ‖(1 : ℝ)‖ ^ 2 * ⟪(1 : ℝ), LinearMap.id (R := ℝ) g⟫ = 0) :
    h = 0 :=
  eq_zero_of_inner_add_inner_sub LinearMap.id 1 hh

end Injective

end ZEstimator

end EmpiricalProcess
