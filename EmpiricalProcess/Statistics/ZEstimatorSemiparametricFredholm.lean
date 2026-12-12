/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorSemiparametric
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Probability.Moments.Covariance

/-!
# Z-estimators: the invertibility argument and the score operators of Example 3.3.10

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.10 (pp. 422–427), semiparametric likelihood in a mixture model
`p_θ(x | η) = ∫ p_θ(x | z) dη(z)` with an additional direct sample from `η`. This file adds to
the operator algebra of `EmpiricalProcess.Statistics.ZEstimatorSemiparametric` the two
remaining abstract steps of the book's verification and one bound used on p. 423.

## Main results

* `exists_continuousLinearEquiv_one_add_of_injective`: **the Fredholm alternative as used on
  p. 426**: on a real Banach space, `I + K` with `K` compact is continuously invertible as soon as
  it is one-to-one (Rudin (1973), pp. 99–103; here from Mathlib's Fredholm alternative for
  compact operators).
* `injective_one_add_of_inner`: **the injectivity of `I + K` for (3.3.12)** (pp. 426–427):
  if `K` maps into a space `X` of functions (the book's `C¹(𝒵)`), `j : X → L` is the passage to
  `L₂(η₀)`-classes, `jK = B*B − (⟪B·, ℓ⟫/‖ℓ‖²)B*ℓ` weakly and `Kx` depends only on `jx`, then
  `I + K` is one-to-one ("`h = 0` almost surely under `η₀`; reinsert into (3.3.12) to find that
  `h` is zero pointwise"). The book's coefficient `P₀(A₀h ℓ̇₀)` is `⟪B₀h, ℓ̇₀⟫` in `L₂(p₀)`,
  since `A₀h(x, y) = B₀h(x) + h(y)`, the `y`-coordinate is independent of `x` under `P₀` and
  `P₀ℓ̇₀ = 0`; and `I₀ = ‖ℓ̇₀‖²`.
* `exists_continuousLinearEquiv_one_add_of_inner`: the combination, the book's conclusion
  "continuous invertibility of the operator `I + K`" (p. 427).
* `mixtureScoreOperator`, `mixtureScoreOperator_mem_Icc`: the score operator
  `B h(x) = ∫ h(z) p(x | z) dη(z) / ∫ p(x | z) dη(z)` retains `0 ≤ h ≤ 1` (p. 423: "`0 ≤ Bh ≤ 1`
  for every `h ∈ H`"), with no integrability or positivity hypothesis.
* Book error (p. 424): the bound `|∂ₓB h(x)| ≤ ‖h‖_∞ ∫|∂ₓ log p(x | z)| p(x | z) dη / p(x | η)`,
  drawn from `∂ₓB h(x) = cov_x(h(Z), ∂ₓ log p(x | Z))` "for a given bounded function `h`", fails
  for functions of both signs: the `example` at the end has `|cov(h, S)| = 3/8 > 1/4 = ‖h‖_∞ E|S|`.
  For `0 ≤ h ≤ M` (all `h ∈ H` of the example) the bound holds with `M`, and in general with
  `2‖h‖_∞`, so the book's application is unaffected.

## Deviations from the book

The Fredholm step is stated for an abstract compact `K` and an abstract embedding `j`, and `j`
need not be continuous or injective. For the mixture model, `K` is realized on `C([−M, M])`
instead of `C¹(𝒵)`, and its compactness is proved by Arzelà–Ascoli, in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`. The adjoint `B*` enters only
through the weak identity
`⟪j(Kx), g⟫ = ⟪B jx, Bg⟫ − (⟪B jx, ℓ⟫/‖ℓ‖²)⟪ℓ, Bg⟫`, so neither completeness of `L` nor the
inverse of `I + B*B` nor the efficient information is used (as in
`eq_zero_of_inner_add_inner_sub`).

## Not formalized

Consistency (its discussion is omitted in the book). The Donsker condition (3.3.11) is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureScore` and
`EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`, and for the normal kernel the asymptotic
normality of `θ̂ₙ` with variance `1/P₀(ℓ̇₀ − A₀(A₀*A₀)⁻¹A₀*ℓ̇₀)²` is in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`. The mixture model and its score
operators (including the identity
`P₀(A₀h ℓ̇₀) = ⟪B₀h, ℓ̇₀⟫` used above) are in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`.
The derivative `Ψ̇₀` is `mixtureDerivCLM` in `EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`,
and the Fréchet differentiability for the normal kernel is `frechetDirDiff_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`. The compactness of `K`, the
injectivity of `I + K`, and the passage to the Schur complement on differences of mixing laws
(with the book's condition `εH ⊆ {(I + B₀*B₀)h − ⋯ : h ∈ H}` obtained up to an additive constant)
are in `EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`, and the resulting
continuous invertibility of `Ψ̇₀` for the normal kernel is
`exists_invertibility_bound_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory Set

open scoped RealInnerProductSpace ENNReal

/-! ### The Fredholm step -/

section Fredholm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The Fredholm alternative as used in Example 3.3.10** (p. 426: "an operator of the form
`I + K` from a Banach space in itself, where `K` is compact, is continuously invertible if and
only if it is one-to-one"; Rudin (1973), pp. 99–103): on a real Banach space, if `K` is compact
and `I + K` is injective, then `I + K` is a continuous linear equivalence. The converse is
trivial. -/
theorem exists_continuousLinearEquiv_one_add_of_injective [CompleteSpace X] {K : X →L[ℝ] X}
    (hK : IsCompactOperator K) (hinj : Function.Injective fun x => x + K x) :
    ∃ e : X ≃L[ℝ] X, ∀ x, e x = x + K x := by
  have hne : ¬ Module.End.HasEigenvalue (K : Module.End ℝ X) (-1) := by
    intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hKx : K x = -x := by
      have := hx.apply_eq_smul
      simpa using this
    apply hx.2
    apply hinj
    simp [hKx]
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hK (by norm_num : (-1 : ℝ) ≠ 0)
    with h | h
  · exact absurd h hne
  · rw [spectrum.mem_resolventSet_iff] at h
    have h1 : (1 + K : X →L[ℝ] X) = -(algebraMap ℝ (X →L[ℝ] X) (-1) - K) := by
      rw [map_neg, map_one]
      abel
    obtain ⟨u, hu⟩ := (h1 ▸ h.neg : IsUnit (1 + K : X →L[ℝ] X))
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ X u, fun x => ?_⟩
    rw [ContinuousLinearEquiv.unitsEquiv_apply, hu]
    simp

end Fredholm

/-! ### Injectivity of `I + K` for (3.3.12) -/

section Injective

variable {X L G : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **The injectivity of `I + K` in Example 3.3.10** (pp. 426–427). Let `X` be a real vector
space (the book's `C¹(𝒵)`), `j : X → L` linear into a real inner product space (the passage to
`L₂(η₀)`), `B : L → G` linear (`B₀ : L₂(η₀) → L₂(p₀)`), `ℓ ∈ G` (the score `ℓ̇₀`), and
`K : X → X` linear with `jK = B*B − (⟪B·, ℓ⟫/‖ℓ‖²)B*ℓ` in the weak form `hK`. This is the
book's `K` because `P₀(A₀h ℓ̇₀) = ⟪B₀h, ℓ̇₀⟫` in `L₂(p₀)` (the `y`-coordinate of
`A₀h(x, y) = B₀h(x) + h(y)` is independent of `x` under `P₀`, and `P₀ℓ̇₀ = 0`) and
`I₀ = ‖ℓ̇₀‖²`.
If `Kx` depends only on `jx` (`hKj`; in the book `Kh` is computed from the `η₀`-class of `h`),
then `x ↦ x + Kx` is one-to-one: a solution of (3.3.12) has `jx = 0`
(`eq_zero_of_inner_add_inner_sub`), hence `Kx = 0` and `x = −Kx = 0`. -/
theorem injective_one_add_of_inner (j : X →ₗ[ℝ] L) (B : L →ₗ[ℝ] G) (ℓ : G) (K : X →ₗ[ℝ] X)
    (hK : ∀ x g, ⟪j (K x), g⟫ = ⟪B (j x), B g⟫ - ⟪B (j x), ℓ⟫ / ‖ℓ‖ ^ 2 * ⟪ℓ, B g⟫)
    (hKj : ∀ x, j x = 0 → K x = 0) : Function.Injective fun x => x + K x := by
  have hlin : (fun x => x + K x) = ⇑(LinearMap.id + K : X →ₗ[ℝ] X) := by
    funext x
    simp
  rw [hlin]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : x + K x = 0 := by simpa using hx
  have hjx : j x = 0 := by
    refine eq_zero_of_inner_add_inner_sub B ℓ fun g => ?_
    have := congrArg (fun v => ⟪j v, g⟫) hx'
    simp only [map_add, inner_add_left, map_zero, inner_zero_left] at this
    rw [hK] at this
    linarith
  rw [hKj x hjx, add_zero] at hx'
  exact hx'

/-- **Continuous invertibility of `I + K` in Example 3.3.10** (p. 427, "this concludes the proof
of the continuous invertibility of the operator `I + K`"): under the hypotheses of
`injective_one_add_of_inner` with `X` a real Banach space and `K` a compact operator on `X`,
`I + K` is a continuous linear equivalence of `X`. -/
theorem exists_continuousLinearEquiv_one_add_of_inner {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (j : X →ₗ[ℝ] L) (B : L →ₗ[ℝ] G) (ℓ : G)
    {K : X →L[ℝ] X} (hKc : IsCompactOperator K)
    (hK : ∀ x g, ⟪j (K x), g⟫ = ⟪B (j x), B g⟫ - ⟪B (j x), ℓ⟫ / ‖ℓ‖ ^ 2 * ⟪ℓ, B g⟫)
    (hKj : ∀ x, j x = 0 → K x = 0) : ∃ e : X ≃L[ℝ] X, ∀ x, e x = x + K x :=
  exists_continuousLinearEquiv_one_add_of_injective hKc
    (injective_one_add_of_inner j B ℓ (K : X →ₗ[ℝ] X) hK hKj)

/-- **Non-vacuity of `exists_continuousLinearEquiv_one_add_of_inner`**, with both terms of `K`
nonzero: `X = L = ℝ`, `G = ℝ²`, `j = id`, `Bx = x(1, 1)` and `ℓ = e₀` (`‖ℓ‖ = 1`). Then
`⟪Bx, Bg⟫ = 2xg` and `⟪Bx, ℓ⟫⟪ℓ, Bg⟫ = xg`, so `K = id` satisfies `hK`; it is compact (every
operator on `ℝ` is), and `I + K = 2` is invertible. -/
example : ∃ e : ℝ ≃L[ℝ] ℝ, ∀ x, e x = x + ContinuousLinearMap.id ℝ ℝ x := by
  refine exists_continuousLinearEquiv_one_add_of_inner (L := ℝ)
    (G := EuclideanSpace ℝ (Fin 2)) LinearMap.id
    (LinearMap.toSpanSingleton ℝ _ (WithLp.toLp 2 ![1, 1])) (EuclideanSpace.single 0 1)
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).2 inferInstance)
    (fun x g => ?_) fun x hx => by simpa using hx
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Injective

/-! ### The score operator retains `[0, 1]` -/

section ScoreOperator

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The score operator of the mixture part in Example 3.3.10 (p. 423), at the parameter
`(θ, η)`: `B h(x) = ∫ h(z) p(x | z) dη(z) / ∫ p(x | z) dη(z)`, the conditional expectation of
`h(Z)` given `X = x` (with `0/0 = 0`). -/
noncomputable def mixtureScoreOperator (p : 𝒳 → 𝒵 → ℝ) (η : Measure 𝒵) (h : 𝒵 → ℝ) (x : 𝒳) :
    ℝ :=
  (∫ z, h z * p x z ∂η) / ∫ z, p x z ∂η

/-- **The score operator retains boundedness** (Example 3.3.10, p. 423: "the conditional
expectation operator `B_{θ,η}` retains boundedness: `0 ≤ B_{θ,η}h ≤ 1` for every `h ∈ H`"):
for a nonnegative kernel and `0 ≤ h ≤ 1`, `0 ≤ Bh(x) ≤ 1` at every `x`. No integrability,
measurability or positivity of `p(x | η)` is assumed (non-integrable integrals vanish, and
`0/0 = 0`). -/
theorem mixtureScoreOperator_mem_Icc {p : 𝒳 → 𝒵 → ℝ} (hp : ∀ x z, 0 ≤ p x z) (η : Measure 𝒵)
    {h : 𝒵 → ℝ} (hh : ∀ z, h z ∈ Icc (0 : ℝ) 1) (x : 𝒳) :
    mixtureScoreOperator p η h x ∈ Icc (0 : ℝ) 1 := by
  have hb : 0 ≤ ∫ z, p x z ∂η := integral_nonneg fun z => hp x z
  have ha : 0 ≤ ∫ z, h z * p x z ∂η := integral_nonneg fun z => mul_nonneg (hh z).1 (hp x z)
  refine ⟨div_nonneg ha hb, ?_⟩
  by_cases hi : Integrable (fun z => p x z) η
  · refine div_le_one_of_le₀ ?_ hb
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      mul_nonneg (hh z).1 (hp x z)) hi (Filter.Eventually.of_forall fun z => ?_)
    simpa using mul_le_of_le_one_left (hp x z) (hh z).2
  · rw [mixtureScoreOperator, integral_undef hi, div_zero]
    exact zero_le_one

/-- **Non-vacuity of `mixtureScoreOperator_mem_Icc`**: the normal location kernel
`p(x | z) = exp(−(x − z)²/2)` with `η` the uniform law on `[0, 1]` and `h(z) = z`. -/
example (x : ℝ) : mixtureScoreOperator (fun x z : ℝ => Real.exp (-(x - z) ^ 2 / 2))
    (volume.restrict (Icc (0 : ℝ) 1)) (fun z => max 0 (min z 1)) x ∈ Icc (0 : ℝ) 1 :=
  mixtureScoreOperator_mem_Icc (fun _ _ => (Real.exp_pos _).le) _
    (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩) x

end ScoreOperator

/-! ### The covariance bound on p. 424 -/

section CovarianceBound

/-- **Book error, Example 3.3.10, p. 424.** From `∂ₓB h(x) = cov_x(h(Z), ∂ₓ log p(x | Z))` the
book concludes `|∂ₓB h(x)| ≤ ‖h‖_∞ E_x|∂ₓ log p(x | Z)|` "for a given bounded function `h`".
The step `|cov(h(Z), S(Z))| ≤ ‖h‖_∞ E|S(Z)|` fails for `h` of both signs: for `Z` with
`P(Z = 1) = 1/4 = 1 − P(Z = 0)`, `h(z) = 2z − 1` (`‖h‖_∞ = 1`) and `S(z) = z`,
`cov(h(Z), S(Z)) = 3/8 > 1/4 = ‖h‖_∞ E|S(Z)|`. (For `0 ≤ h ≤ M` the bound holds with `M`, which
covers the class `H` of the example; in general it holds with `2‖h‖_∞`.) -/
example :
    let ν : Measure ℝ := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    (∫ z, (2 * z - 1) * z ∂ν) - (∫ z, (2 * z - 1) ∂ν) * (∫ z, z ∂ν) = 3 / 8 ∧
      (1 : ℝ) * ∫ z, |z| ∂ν = 1 / 4 := by
  intro ν
  have hint : ∀ f : ℝ → ℝ, Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) ∧
      Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := fun f =>
    ⟨(integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by simp) (by simp)),
      (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by simp) (by simp))⟩
  have hI : ∀ f : ℝ → ℝ, ∫ z, f z ∂ν = 3 / 4 * f 0 + 1 / 4 * f 1 := fun f => by
    simp only [ν]
    rw [integral_add_measure (hint f).1 (hint f).2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_div]
  rw [hI, hI, hI, hI]
  norm_num

end CovarianceBound

end ZEstimator

end EmpiricalProcess
