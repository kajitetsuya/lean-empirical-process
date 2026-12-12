/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Z-estimators: the Hilbert-space steps of Example 3.3.10

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.10 (pp. 422–427), semiparametric likelihood in a mixture model. The verification
of the invertibility of the derivative uses two Hilbert-space facts (pp. 426–427):

1. "The spectrum of the self-adjoint operator `I + B₀*B₀ : L₂(η₀) → L₂(η₀)` is contained in
   `[1, ∞)`. Hence this operator is continuously invertible in the Hilbert-space sense."
2. "The function `A₀(I + B₀*B₀)⁻¹B₀*ℓ̇₀ = A₀(A₀*A₀)⁻¹A₀*ℓ̇₀` is the projection of `ℓ̇₀` onto the
   range of `A₀`. Hence the difference of the right and left sides of the second equation"
   (`P₀(A₀(I + B₀*B₀)⁻¹B₀*ℓ̇₀ ℓ̇₀) = I₀`) "is the efficient Fisher information".

Both are proved here for bounded operators between real Hilbert spaces.

## Main results

* `inner_one_add_adjoint_comp_self_apply`: `⟪(I + T*T)v, v⟫ = ‖v‖² + ‖Tv‖²`.
* `exists_continuousLinearEquiv_one_add_adjoint_comp_self`: **fact 1**: `I + T*T` is a continuous
  linear equivalence whose inverse has norm at most `1` (Lax–Milgram).
* `inner_sub_normalProj_eq_zero`, `norm_sub_normalProj_le`: **fact 2**: if `N` is a right
  inverse of `A*A`, then `Πℓ = A N A*ℓ` satisfies `ℓ − Πℓ ⊥ range A`, and `Πℓ` is a nearest
  point of `range A` to `ℓ`, i.e. the orthogonal projection of `ℓ` onto the closure of the range.
* `norm_sub_normalProj_sq`: **the efficient information identity**,
  `‖ℓ − Πℓ‖² = ‖ℓ‖² − ⟪ℓ, Πℓ⟫`: the difference `I₀ − P₀(Πℓ̇₀ ℓ̇₀)` is the squared length of the
  projection of `ℓ̇₀` on the orthocomplement of the range, the efficient information `Ĩ₀`.
* `inner_normalProj_lt_of_ne`: if `Ĩ₀ > 0` then `⟪ℓ, Πℓ⟫ < ‖ℓ‖²`; once (3.3.12) is solved into
  its two alternatives (done in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`), this
  rules out the second one (p. 427).
* `exists_normalInverse_of_adjoint_comp_eq`: with the book's identity `A*A = I + B*B`
  (on zero-mean functions, p. 425) the inverse `N = (I + B*B)⁻¹` exists, is two-sided and has
  norm at most `1`.

## Deviations from the book

The statements are abstract: `A`, `B` are bounded operators between real Hilbert spaces and
`A*A = I + B*B` is a hypothesis here. The concrete score operators of the mixture model and the
identities `A₀*ℓ̇₀ = B₀*ℓ̇₀` and `A*A = I + B*B` (in weak form, for bounded functions) are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureModel`; the identification of the concrete
operators with bounded operators between `L₂` classes is not formalized. In fact 2 the operator
`N` need only be a right inverse of `A*A`, and need not be linear or continuous.

## Not formalized

Consistency in Example 3.3.10. The Donsker condition (3.3.11) is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`, the derivative `Ψ̇₀` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet` and
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`, the compactness of `K` (on
`C([−M, M])`) and the Schur-complement passage in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`, and, for the normal kernel, the
asymptotic normality with variance `1/Ĩ₀` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`. The
dichotomy for (3.3.12), the exclusion of its second alternative, the resulting injectivity, and
the positivity of the efficient information in the concrete model are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureModel`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open scoped RealInnerProductSpace

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-! ### Fact 1: `I + T*T` is continuously invertible -/

section OneAddAdjoint

/-- `⟪(I + T*T)v, v⟫ = ‖v‖² + ‖Tv‖²`. -/
theorem inner_one_add_adjoint_comp_self_apply (T : H →L[ℝ] G) (v : H) :
    ⟪v + adjoint T (T v), v⟫ = ‖v‖ ^ 2 + ‖T v‖ ^ 2 := by
  rw [inner_add_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- **`I + T*T` is continuously invertible** (Example 3.3.10, p. 426: "the spectrum of the
self-adjoint operator `I + B₀*B₀` is contained in `[1, ∞)`; hence this operator is continuously
invertible"): for a bounded operator `T` between real Hilbert spaces, `v ↦ v + T*Tv` is a
continuous linear equivalence and its inverse has norm at most `1`. The proof is the
Lax–Milgram theorem for the coercive form `⟪(I + T*T)u, v⟫`. -/
theorem exists_continuousLinearEquiv_one_add_adjoint_comp_self (T : H →L[ℝ] G) :
    ∃ e : H ≃L[ℝ] H, (∀ v, e v = v + adjoint T (T v)) ∧ ∀ w, ‖e.symm w‖ ≤ ‖w‖ := by
  set S : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + (adjoint T).comp T with hS
  have hSv : ∀ v, S v = v + adjoint T (T v) := fun v => rfl
  have hcoer : IsCoercive ((innerSL ℝ).comp S) := by
    refine ⟨1, one_pos, fun u => ?_⟩
    have : ((innerSL ℝ).comp S) u u = ‖u‖ ^ 2 + ‖T u‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hSv,
        inner_one_add_adjoint_comp_self_apply]
    rw [this]
    nlinarith [sq_nonneg ‖T u‖]
  set e := hcoer.continuousLinearEquivOfBilin with he
  have heS : ∀ v, e v = S v := fun v => ext_inner_right ℝ fun w => by
    rw [he, IsCoercive.continuousLinearEquivOfBilin_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  refine ⟨e, fun v => (heS v).trans (hSv v), fun w => ?_⟩
  set v := e.symm w with hv
  have hw : S v = w := by rw [← heS, hv, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ‖v‖ ^ 2 ≤ ⟪S v, v⟫ := by
    rw [hSv, inner_one_add_adjoint_comp_self_apply]
    nlinarith [sq_nonneg ‖T v‖]
  rw [hw] at h1
  have h2 := real_inner_le_norm w v
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg w
  · nlinarith

end OneAddAdjoint

/-! ### Fact 2: the projection onto the range and the efficient information -/

section Projection

/-- **`ℓ − A N A*ℓ` is orthogonal to the range of `A`** when `N` is a right inverse of `A*A`
(Example 3.3.10, p. 426: `A₀(A₀*A₀)⁻¹A₀*ℓ̇₀` "is the projection of `ℓ̇₀` onto the range of
`A₀`"). -/
theorem inner_sub_normalProj_eq_zero (A : H →L[ℝ] G) {N : H → H}
    (hN : ∀ v, adjoint A (A (N v)) = v) (ℓ : G) (h : H) :
    ⟪ℓ - A (N (adjoint A ℓ)), A h⟫ = 0 := by
  rw [inner_sub_left, ← adjoint_inner_left A h ℓ, ← adjoint_inner_left A h (A _), hN, sub_self]

/-- **`A N A*ℓ` is a nearest point of the range of `A` to `ℓ`**: `‖ℓ − A N A*ℓ‖ ≤ ‖ℓ − Ah‖` for
every `h`, so `A N A*ℓ` is the orthogonal projection of `ℓ` onto the closure of the range. -/
theorem norm_sub_normalProj_le (A : H →L[ℝ] G) {N : H → H}
    (hN : ∀ v, adjoint A (A (N v)) = v) (ℓ : G) (h : H) :
    ‖ℓ - A (N (adjoint A ℓ))‖ ≤ ‖ℓ - A h‖ := by
  have hdec : ℓ - A h = (ℓ - A (N (adjoint A ℓ))) + A (N (adjoint A ℓ) - h) := by
    rw [map_sub]
    abel
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (inner_sub_normalProj_eq_zero A hN ℓ (N (adjoint A ℓ) - h))
  rw [← hdec] at hpy
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [hpy]
  nlinarith [mul_self_nonneg ‖A (N (adjoint A ℓ) - h)‖]

/-- **The efficient information identity** (Example 3.3.10, pp. 426–427): with
`Πℓ = A N A*ℓ` for a right inverse `N` of `A*A`, `‖ℓ − Πℓ‖² = ‖ℓ‖² − ⟪ℓ, Πℓ⟫`. With
`ℓ = ℓ̇₀`, `‖ℓ̇₀‖² = I₀` and `A*A = I + B*B`, the right side is
`I₀ − P₀(A₀(I + B₀*B₀)⁻¹A₀*ℓ̇₀ ℓ̇₀)`, which is `I₀ − P₀(A₀(I + B₀*B₀)⁻¹B₀*ℓ̇₀ ℓ̇₀)` using
`A₀*ℓ̇₀ = B₀*ℓ̇₀`, and the left side is the efficient information `Ĩ₀`. -/
theorem norm_sub_normalProj_sq (A : H →L[ℝ] G) {N : H → H}
    (hN : ∀ v, adjoint A (A (N v)) = v) (ℓ : G) :
    ‖ℓ - A (N (adjoint A ℓ))‖ ^ 2 = ‖ℓ‖ ^ 2 - ⟪ℓ, A (N (adjoint A ℓ))⟫ := by
  set p := A (N (adjoint A ℓ)) with hp
  have h0 : ⟪ℓ - p, p⟫ = 0 := inner_sub_normalProj_eq_zero A hN ℓ _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_right, h0,
    sub_zero, inner_sub_left, real_inner_comm p ℓ]

/-- **The efficient information separates `⟪ℓ, Πℓ⟫` from `‖ℓ‖²`** (p. 427): if `ℓ ≠ Πℓ`
(`Ĩ₀ > 0`) then `⟪ℓ, Πℓ⟫ < ‖ℓ‖²`, i.e. `P₀(A₀(I + B₀*B₀)⁻¹A₀*ℓ̇₀ ℓ̇₀) < I₀`. Once (3.3.12) has
been solved into its two alternatives (`one_add_adjoint_dichotomy`), this rules out the second
one. -/
theorem inner_normalProj_lt_of_ne (A : H →L[ℝ] G) {N : H → H}
    (hN : ∀ v, adjoint A (A (N v)) = v) {ℓ : G} (hℓ : ℓ - A (N (adjoint A ℓ)) ≠ 0) :
    ⟪ℓ, A (N (adjoint A ℓ))⟫ < ‖ℓ‖ ^ 2 := by
  have h := norm_sub_normalProj_sq A hN ℓ
  have hpos : 0 < ‖ℓ - A (N (adjoint A ℓ))‖ ^ 2 := by positivity
  linarith

/-- **The inverse in the projection formula** (Example 3.3.10, pp. 425–426): if `A*A = I + B*B`
(the book's identity `A_{θ,η}*A_{θ,η} = I + B_{θ,η}*B_{θ,η}` on zero-mean functions), then
`A*A` has a two-sided continuous linear inverse `N = (I + B*B)⁻¹` of norm at most `1`, so the
projection `A(I + B*B)⁻¹A*ℓ` of `inner_sub_normalProj_eq_zero` is defined. -/
theorem exists_normalInverse_of_adjoint_comp_eq (A : H →L[ℝ] G) (B : H →L[ℝ] K)
    (hAB : ∀ v, adjoint A (A v) = v + adjoint B (B v)) :
    ∃ N : H →L[ℝ] H, (∀ v, adjoint A (A (N v)) = v) ∧ (∀ v, N (adjoint A (A v)) = v) ∧
      ‖N‖ ≤ 1 := by
  obtain ⟨e, he, hnorm⟩ := exists_continuousLinearEquiv_one_add_adjoint_comp_self B
  refine ⟨(e.symm : H →L[ℝ] H), fun v => ?_, fun v => ?_, ?_⟩
  · rw [hAB, ← he]
    exact e.apply_symm_apply v
  · rw [hAB, ← he]
    exact e.symm_apply_apply v
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]
      exact hnorm w

end Projection

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of the projection results with positive efficient information**: `H = ℝ`,
`G = ℝ²`, `A x = x(1, 1)` and `B = id`, so that `A*A = 2 = I + B*B`, `N = 1/2`, and for
`ℓ = (1, 0)` the projection is `(1/2, 1/2) ≠ ℓ`: the efficient information is `1/2 > 0`. -/
example :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ℓ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.toSpanSingleton ℝ u
    (∀ v, adjoint A (A v) = v + adjoint (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ v)) ∧
    (∀ v, adjoint A (A ((1 / 2 : ℝ) * v)) = v) ∧
    ℓ - A ((1 / 2 : ℝ) * adjoint A ℓ) ≠ 0 ∧
    ‖ℓ - A ((1 / 2 : ℝ) * adjoint A ℓ)‖ ^ 2 = 1 / 2 := by
  intro u ℓ A
  have hAA : ∀ v, adjoint A (A v) = 2 * v := fun v => by
    simp only [A, ContinuousLinearMap.adjoint_toSpanSingleton, innerSL_apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, inner_smul_right, u,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hAℓ : adjoint A ℓ = 1 := by
    simp only [A, ContinuousLinearMap.adjoint_toSpanSingleton, innerSL_apply_apply, u, ℓ,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  have hdiff : ℓ - A ((1 / 2 : ℝ) * adjoint A ℓ) = WithLp.toLp 2 ![1 / 2, -1 / 2] := by
    rw [hAℓ]
    ext i
    fin_cases i <;> simp [A, u, ℓ] <;> norm_num
  refine ⟨fun v => ?_, fun v => ?_, ?_, ?_⟩
  · rw [hAA, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply]
    ring
  · rw [hAA]
    ring
  · rw [hdiff]
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp at this
  · rw [hdiff, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_two]
    norm_num

end Examples

end ZEstimator

end EmpiricalProcess
