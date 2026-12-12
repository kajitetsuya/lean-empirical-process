/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment

/-!
# del Barrio and Loubes (2019): Theorems 3.2 and 4.1 without measurability of `φ₀`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorems 3.2 (p. 940) and 4.1 (p. 944) for `W₂²(Pₙ, Q)` with unbounded supports are formalized
in `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment` under the hypothesis that the
Brenier potential `φ₀` (from `P`, the law of `X₀`, to `Q`) is measurable. This file removes
that hypothesis.

A convex function on a convex set `C` of a finite-dimensional space is continuous on the
interior of `C` (Mathlib's `ConvexOn.continuousOn_interior`). Under condition (3) for `P`
relative to `S_P`, the interior of `S_P` carries `P`. Hence `φ₀` agrees on the interior of
`S_P` with the Borel function `φ₁ = 1_{int S_P} φ₀`, which is convex on the interior of `S_P`
and has the same gradient there (the interior is open). All objects in the conclusions
(`a₀(Xⱼ)` for the observations, the variance of `a₀(X₀)`) agree almost surely for `φ₀` and
`φ₁`, and the plan hypothesis `y = ∇φ₀(x)` transfers because the first marginal of the plan
is `P`.

## Main declarations

* `measurable_indicator_interior_of_convexOn`, `convexOn_indicator_interior`,
  `gradient_indicator_interior` — the Borel modification `1_{int C} φ` of a function `φ`
  convex on `C`, and its convexity and gradient on the interior of `C`.
* `ae_forall_mem_interior_of_posDensityOnConvex`, `ae_eq_gradient_indicator_interior`,
  `variance_sq_sub_two_mul_indicator_interior_eq` — the transfer of the observations, the plan
  hypothesis and the variance of `a₀(X₀)` to the modification.
* `tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex`,
  `tendsto_mul_variance_empiricalTransportCost_of_brenier_convex`,
  `tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex` —
  **Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` with unbounded supports** under moments of order
  `2p > 4` of `P` and `Q`, condition (3) for `P`, and the Brenier facts for a potential `φ₀`
  that is only assumed convex on the interior of `S_P` (no measurability hypothesis).
* `tendstoInDistribution_empiricalTransportCost_shift_gaussian_of_brenier_convex` —
  non-vacuity: `P = N(1, 1)`, `Q` its translate by `v`, limit `N(0, 4v²)`.

## Deviations and what is not formalized

* Brenier's theorem (existence of `φ₀`, the optimality and uniqueness of the plan `(Id, ∇φ₀)_# P`)
  is a hypothesis here; relative to `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`
  only measurability is dropped. Brenier's theorem under (3) is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`, and the theorems are restated with it
  discharged in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT`.
* The paper's condition (3) for `Q` is not assumed; only (3) for `P` is used. The hypothesis
  `hS : Q Sᶜ = 0` is vacuous with `S = Set.univ`.
* Values of `φ₀` outside the interior of `S_P` are irrelevant: they never enter the
  conclusions except on a null set.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

section Modification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A convex function agrees on the interior with a Borel function**: if `φ` is convex on the
interior of `C` in a finite-dimensional real inner product space, then `1_{int C} φ` is Borel
measurable (`φ` is continuous on `int C`). -/
theorem measurable_indicator_interior_of_convexOn [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ (interior C) φ) :
    Measurable ((interior C).indicator φ) := by
  classical
  have hc := hφ.continuousOn_interior
  rw [interior_interior] at hc
  rw [← Set.piecewise_eq_indicator]
  exact hc.measurable_piecewise continuousOn_const isOpen_interior.measurableSet

/-- The modification `1_{int C} φ` is convex on `int C` whenever `φ` is. -/
theorem convexOn_indicator_interior {C : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ (interior C) φ) : ConvexOn ℝ (interior C) ((interior C).indicator φ) :=
  hφ.congr fun _ hx => (Set.indicator_of_mem hx φ).symm

/-- On the (open) interior of `C`, `1_{int C} φ` has the gradient of `φ`. -/
theorem gradient_indicator_interior [CompleteSpace E] {C : Set E} (φ : E → ℝ) {x : E}
    (hx : x ∈ interior C) :
    gradient ((interior C).indicator φ) x = gradient φ x := by
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy using Set.indicator_of_mem hy φ

end Modification

section Remainder

variable {E : Type*} [NormedAddCommGroup E]

/-- On the event that every observation lies in the interior of `S_P`, the remainders built
from `φ₀` and from its modification coincide. -/
private theorem remainder_indicator_eq {SP : Set E} (T : ℕ → (ℕ → E) → ℝ) (φ₀ : E → ℝ)
    (n : ℕ) {x : ℕ → E} (hx : ∀ j, x j ∈ interior SP) :
    remainder T (fun y => ‖y‖ ^ 2 - 2 * (interior SP).indicator φ₀ y) n x =
      remainder T (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n x := by
  unfold remainder
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Set.indicator_of_mem (hx j)]

end Remainder

section Brenier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → E}

/-- Under (3) for the common law `P` of the `Xⱼ`, almost surely every `Xⱼ` lies in the interior
of `S_P`. -/
theorem ae_forall_mem_interior_of_posDensityOnConvex (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (μH : Measure E) [μH.IsAddHaarMeasure]
    {SP : Set E} (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) :
    ∀ᵐ ω ∂μ, ∀ j, X j ω ∈ interior SP := by
  refine ae_all_iff.2 fun j => ?_
  have h0 : ∀ᵐ ω ∂μ, X 0 ω ∈ interior SP :=
    ae_of_ae_map (hXm 0).aemeasurable (ae_iff.2 hP.measure_compl_interior)
  exact (hident j).symm.ae_mem_snd isOpen_interior.measurableSet h0

/-- The plan hypothesis transfers to the modification, since the plan's first marginal is
`P`, which charges only the interior of `S_P`. -/
theorem ae_eq_gradient_indicator_interior (μH : Measure E)
    [μH.IsAddHaarMeasure] {SP : Set E} (hP : PosDensityOnConvex μH (μ.map (X 0)) SP)
    {Q : Measure E} {φ₀ : E → ℝ}
    {π : Measure (E × E)} (hπ : IsCoupling π (μ.map (X 0)) Q)
    (hgrad : ∀ᵐ z ∂π, z.2 = gradient φ₀ z.1) :
    ∀ᵐ z ∂π, z.2 = gradient ((interior SP).indicator φ₀) z.1 := by
  have h1 : ∀ᵐ x ∂(π.map Prod.fst), x ∈ interior SP := by
    rw [hπ.map_fst]; exact ae_iff.2 hP.measure_compl_interior
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, hgrad] with z hz hz2
  rw [gradient_indicator_interior φ₀ hz, hz2]

/-- The variance of `a₀(X₀)` is unchanged by the modification. -/
theorem variance_sq_sub_two_mul_indicator_interior_eq (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (μH : Measure E) [μH.IsAddHaarMeasure]
    {SP : Set E} (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (φ₀ : E → ℝ) :
    Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * (interior SP).indicator φ₀ (X 0 ω); μ] =
      Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] := by
  refine variance_congr ?_
  filter_upwards [ae_forall_mem_interior_of_posDensityOnConvex hXm hident μH hP] with ω hω
  rw [Set.indicator_of_mem (hω 0)]

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports, without measurability
of the potential**: for i.i.d. `X₀, X₁, …` in a finite-dimensional real inner product space,
`Q` with a set `S` carrying it, moments of order `2p > 4` of `P` (the law of `X₀`) and `Q`, `P`
satisfying (3) relative to a convex `S_P` (`PosDensityOnConvex`), and a Brenier potential `φ₀`
convex on the interior of `S_P` (with `π = (Id, ∇φ₀)_# P` the unique optimal plan from `P` to
`Q`), `n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0` with `a₀ = ‖·‖² − 2φ₀`. No measurability of
`φ₀` is assumed. -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
        (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
          ∂μ) atTop (𝓝 0) := by
  have h := tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_moments hXm hX
    hident hp hQq hPq hS μH hP (convexOn_indicator_interior hφ₀)
    (measurable_indicator_interior_of_convexOn hφ₀) hπ huniq
    (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad)
  refine h.congr fun n => ?_
  have hae : (fun ω => remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * (interior SP).indicator φ₀ y) n (fun j => X j ω)) =ᵐ[μ]
      fun ω => remainder (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n
        (fun j => X j ω) := by
    filter_upwards [ae_forall_mem_interior_of_posDensityOnConvex hXm hident μH hP] with ω hω
    exact remainder_indicator_eq _ φ₀ n hω
  rw [integral_congr_ae hae]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω]

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports,
without measurability of the potential**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex`,
`n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀)) = σ²(P, Q)`. -/
theorem tendsto_mul_variance_empiricalTransportCost_of_brenier_convex
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) := by
  rw [← variance_sq_sub_two_mul_indicator_interior_eq hXm hident μH hP φ₀]
  exact tendsto_mul_variance_empiricalTransportCost_of_brenier_moments hXm hX hident hp hQq hPq
    hS μH hP (convexOn_indicator_interior hφ₀) (measurable_indicator_interior_of_convexOn hφ₀)
    hπ huniq (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad)

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports, without
measurability of the potential**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' := by
  rw [← variance_sq_sub_two_mul_indicator_interior_eq hXm hident μH hP φ₀] at hY
  exact tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_moments hXm hX
    hident hp hQq hPq hS μH hP (convexOn_indicator_interior hφ₀)
    (measurable_indicator_interior_of_convexOn hφ₀) hπ huniq
    (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad) hY

end Brenier

/-! ### Non-vacuity: a translated Gaussian target -/

section ShiftExample

/-- **Non-vacuity**: for i.i.d. `N(1, 1)` observations, the target `Q = N(1, 1)` translated by
`v`, and the Brenier potential `φ₀(x) = x²/2 + v x` (optimal map `x ↦ x + v`, the unique
optimal plan by `eq_map_add_of_isQuadOptimalPlan`),
`tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex` gives
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, 4v²)`, with no measurability hypothesis on `φ₀`
(here `φ₀` happens to be continuous). -/
theorem tendstoInDistribution_empiricalTransportCost_shift_gaussian_of_brenier_convex (v : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (4 * v ^ 2).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n (fun j => ω j) -
        ∫ ω', empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n
          (fun j => ω' j) ∂iidGaussianLaw)) atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, hmap⟩ := iidGaussianLaw_hyps
  obtain ⟨-, -, hvar⟩ := iidGaussianLaw_moments
  set P := gaussianReal 1 1 with hP
  have hmv : Measurable fun x : ℝ => x + v := by fun_prop
  have : IsProbabilityMeasure (P.map fun x => x + v) :=
    ⟨by rw [Measure.map_apply hmv MeasurableSet.univ]; simp⟩
  have hinner : ∀ y : ℝ, ⟪v, y⟫ = v * y := fun y => by simp [mul_comm]
  have ha₀ : ∀ y : ℝ, ‖y‖ ^ 2 - 2 * (‖y‖ ^ 2 / 2 + ⟪v, y⟫) = -2 * v * y := fun y => by
    rw [hinner]; ring
  have hP2 : Integrable (fun x : ℝ => x ^ 2) P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)
  have hP1 : Integrable id P :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hP2).integrable one_le_two
  have hopt := isQuadOptimalPlan_shiftPlan P hP1 0 v
  rw [map_add_zero] at hopt
  have hplan : ((shiftPlan P 0 v : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
      P.map fun x => (x, x + v) := by
    simp [shiftPlan]
  have hVar : Var[fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2 + ⟪v, ω 0⟫);
      iidGaussianLaw] = 4 * v ^ 2 := by
    simp_rw [ha₀]
    rw [variance_const_mul, hvar]
    ring
  have hY' : HasLaw Y (gaussianReal 0 (Var[fun ω : ℕ → ℝ =>
      ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2 + ⟪v, ω 0⟫); iidGaussianLaw]).toNNReal) P' := by
    rw [hVar]; exact hY
  refine tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex
    (X := fun i (ω : ℕ → ℝ) => ω i) (o := 0) (p := 3) (S := Set.univ)
    (φ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) (π := shiftPlan P 0 v)
    hXm hX hident (by norm_num) ?_ iidGaussianLaw_sixth_moment (by simp) volume
    (by rw [hmap]; exact posDensityOnConvex_gaussianReal_one)
    ((convexOn_halfSqNorm _ convex_univ.interior).add
      ((innerSL ℝ v).toLinearMap.convexOn convex_univ.interior))
    (by rw [hmap]; exact hopt) ?_ ?_ hY'
  · rw [hP, gaussianReal_map_add_const]
    exact integrable_dist_rpow_six_gaussianReal _
  · intro π' hπ'
    rw [hmap] at hπ'
    rw [eq_map_add_of_isQuadOptimalPlan hP2 v hπ', hplan]
  · rw [hplan]
    have hm : Measurable fun x : ℝ => (x, x + v) := measurable_id.prodMk hmv
    simp_rw [gradient_halfSqNorm_add_inner]
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_fst.add_const v))]
    exact Eventually.of_forall fun x => rfl

end ShiftExample

end EmpiricalProcess.DelBarrioLoubes
