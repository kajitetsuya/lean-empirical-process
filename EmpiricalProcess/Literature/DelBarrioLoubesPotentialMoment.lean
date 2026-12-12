/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw

/-!
# del Barrio and Loubes (2019): moments of `a₀ = ‖·‖² − 2φ₀` from moments of `P` and `Q`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorems 3.2 (p. 940) and 4.1 (p. 944) for `W₂²(Pₙ, Q)` with unbounded supports, as formalized
in `EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw`, assume `E|a₀(X₀)|^p < ∞` for
`a₀ = ‖·‖² − 2φ₀`, where `φ₀` is a Brenier potential from `P` (the law of `X₀`) to `Q`. The paper
obtains the case `p = 2` from fourth moments of `P` and `Q` in Theorem 2.10 (p. 937), by the
bounds (4)–(6) in its proof. This file proves the bound for every `p > 0` from moments of order
`2p`, and restates the theorems without the hypothesis on `a₀`.

## Main declarations

* `abs_sq_sub_two_mul_le_of_convexOn` — **the deterministic bound (4)–(6)**: if `φ` is convex
  on a set `A` and differentiable at `x₀, x ∈ A`, then
  `|‖x‖² − 2φ(x)| ≤ K (1 + d(x, o)² + d(∇φ(x), o)²)` with a constant `K` depending only on
  `o`, `x₀`, `∇φ(x₀)` and `φ(x₀)`. The two sides of `|φ(x) − φ(x₀)|` are the subgradient
  inequalities at `x₀` (the paper's (4)) and at `x` (the paper's (6)).
* `memLp_sq_sub_two_mul_of_isCoupling`, `integrable_abs_sq_sub_two_mul_rpow_of_isCoupling` —
  **`a₀ ∈ Lᵖ(P)`**: for a finite measure `P`, a coupling `π` of `P` and `Q` carried by the
  graph of `∇φ`, `φ` convex on `A`, measurable, and differentiable at `P`-almost every point,
  which lies in `A`, and moments of order `2p` of `P` and `Q`, `∫ |‖x‖² − 2φ(x)|^p dP < ∞`
  for every `p > 0`.
* `integrable_abs_sq_sub_two_mul_rpow_of_brenier` — the same for `P = law(X₀)` satisfying
  condition (3) relative to a convex `S_P` and `φ₀` convex on the interior of `S_P`
  (Rademacher's theorem gives the differentiability almost everywhere).
* `tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_moments`,
  `tendsto_mul_variance_empiricalTransportCost_of_brenier_moments`,
  `tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_moments` —
  **Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` with unbounded supports** under moments of order
  `2p > 4` of `P` and `Q`, (3) for `P`, and a measurable Brenier potential `φ₀`, with no
  hypothesis on `a₀`, no stability hypothesis and no strong-law hypothesis.
* `tendstoInDistribution_empiricalTransportCost_shift_gaussian_of_brenier_moments` —
  non-vacuity: `P = N(1, 1)`, `Q` its translate by `v`, limit `N(0, 4v²)`, obtained from the
  theorem above; here `a₀(x) = −2vx` is unbounded.

## Deviations and what is not formalized

* **Route.** The paper bounds `φ` from above at `Q`-almost every point through the convex
  conjugate and the optimality identity `φ(x) + φ*(∇φ(x)) = ⟪x, ∇φ(x)⟫` ((5)–(6)). Here the
  same upper bound `φ(x) ≤ φ(x₀) + ⟪∇φ(x), x − x₀⟫` is the subgradient inequality at a point
  `x` of differentiability, which holds at almost every point of the reference measure (`Q` in
  Theorem 2.10, whose roles of `P` and `Q` are exchanged relative to Theorem 3.2) by
  Rademacher's theorem. Neither
  optimality nor uniqueness of the plan is used: a coupling carried by the graph of `∇φ`
  suffices.
* **No normalization.** `φ₀` is determined only up to an additive constant, which changes
  `a₀` by a constant; `Lᵖ` membership under a finite measure is unaffected, so no
  normalization of `φ₀` is needed.
* **Generality.** The bound holds for every `p > 0`, a finite measure `P`, any measure `Q`, and
  any complete, second-countable real inner product space with its Borel σ-algebra; finite
  dimension enters only through Rademacher's theorem in
  `integrable_abs_sq_sub_two_mul_rpow_of_brenier`.
* **Brenier's theorem** (the existence of `φ₀`) is a hypothesis here; it is proved under (3) in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`. The measurability of `φ₀` is assumed here;
  `EmpiricalProcess.Literature.DelBarrioLoubesBorelPotential` removes it (`φ₀` is continuous on the
  interior of `S_P`, which carries `P`, so it can be modified off that set to be measurable).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

section Bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem poly_bound_aux {d₁ d₂ M : ℝ} (hM : 1 ≤ M) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    (d₁ + M) ^ 2 + 2 * M + 2 * ((2 * M + d₂) * (d₁ + M)) ≤
      12 * M ^ 2 * (1 + d₁ ^ 2 + d₂ ^ 2) := by
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have e1 : M * d₁ ≤ M ^ 2 * (1 + d₁ ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hM2) h₁, mul_nonneg (sq_nonneg M) (sq_nonneg (d₁ - 1))]
  have e2 : M * d₂ ≤ M ^ 2 * (1 + d₂ ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hM2) h₂, mul_nonneg (sq_nonneg M) (sq_nonneg (d₂ - 1))]
  have e3 : 2 * d₁ * d₂ ≤ M ^ 2 * (d₁ ^ 2 + d₂ ^ 2) := by
    have : 1 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg (d₁ - d₂), mul_nonneg (sub_nonneg.2 this) (add_nonneg (sq_nonneg d₁)
      (sq_nonneg d₂))]
  have e4 : d₁ ^ 2 ≤ M ^ 2 * d₁ ^ 2 := by
    have : 1 ≤ M ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 this) (sq_nonneg d₁)]
  nlinarith [sq_nonneg d₂, sq_nonneg M]

/-- **The bounds (4)–(6) of del Barrio and Loubes (proof of Theorem 2.10, p. 937)**, at a point
of differentiability: if `φ` is convex on a set `A` and differentiable at `x₀ ∈ A` and at
`x ∈ A`, then for every `o`,
`|‖x‖² − 2φ(x)| ≤ 12 M² (1 + d(x, o)² + d(∇φ(x), o)²)` with
`M = 1 + ‖o‖ + ‖x₀ − o‖ + ‖∇φ(x₀)‖ + |φ(x₀)|`. -/
theorem abs_sq_sub_two_mul_le_of_convexOn {A : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ A φ)
    {x₀ x : E} (hx₀ : x₀ ∈ A) (hd₀ : DifferentiableAt ℝ φ x₀) (hx : x ∈ A)
    (hd : DifferentiableAt ℝ φ x) (o : E) :
    |‖x‖ ^ 2 - 2 * φ x| ≤ 12 * (1 + ‖o‖ + ‖x₀ - o‖ + ‖gradient φ x₀‖ + |φ x₀|) ^ 2 *
      (1 + dist x o ^ 2 + dist (gradient φ x) o ^ 2) := by
  have h₁ := isSubgradientOn_fderiv_of_convexOn hφ hx₀ hd₀ x hx
  have h₂ := isSubgradientOn_fderiv_of_convexOn hφ hx hd x₀ hx₀
  simp only [ContinuousLinearMap.coe_coe] at h₁ h₂
  rw [← inner_gradient_eq_fderiv] at h₁ h₂
  set g₀ := gradient φ x₀
  set y := gradient φ x
  set M := 1 + ‖o‖ + ‖x₀ - o‖ + ‖g₀‖ + |φ x₀| with hMdef
  have hi₁ : |⟪g₀, x - x₀⟫| ≤ ‖g₀‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
  have hi₂ : |⟪y, x₀ - x⟫| ≤ ‖y‖ * ‖x - x₀‖ := by
    rw [norm_sub_rev x x₀]; exact abs_real_inner_le_norm _ _
  have hlo := neg_abs_le ⟪g₀, x - x₀⟫
  have hup := neg_le_abs ⟪y, x₀ - x⟫
  have hφx : |φ x| ≤ |φ x₀| + (‖g₀‖ + ‖y‖) * ‖x - x₀‖ := by
    have := neg_abs_le (φ x₀)
    have := le_abs_self (φ x₀)
    have := mul_nonneg (norm_nonneg g₀) (norm_nonneg (x - x₀))
    have := mul_nonneg (norm_nonneg y) (norm_nonneg (x - x₀))
    rw [abs_le]
    constructor <;> nlinarith
  set d₁ := dist x o
  set d₂ := dist y o
  have hd₁ : 0 ≤ d₁ := dist_nonneg
  have hd₂ : 0 ≤ d₂ := dist_nonneg
  have hM1 : 1 ≤ M := by
    have := norm_nonneg o; have := norm_nonneg (x₀ - o); have := norm_nonneg g₀
    have := abs_nonneg (φ x₀); linarith
  have hoM : ‖o‖ ≤ M := by
    have := norm_nonneg (x₀ - o); have := norm_nonneg g₀; have := abs_nonneg (φ x₀); linarith
  have hx₀M : ‖x₀ - o‖ ≤ M := by
    have := norm_nonneg o; have := norm_nonneg g₀; have := abs_nonneg (φ x₀); linarith
  have hgM : ‖g₀‖ ≤ M := by
    have := norm_nonneg o; have := norm_nonneg (x₀ - o); have := abs_nonneg (φ x₀); linarith
  have hfM : |φ x₀| ≤ M := by
    have := norm_nonneg o; have := norm_nonneg (x₀ - o); have := norm_nonneg g₀; linarith
  have hu : ‖x‖ ≤ d₁ + M := by
    have := norm_sub_norm_le x o
    show ‖x‖ ≤ dist x o + M
    rw [dist_eq_norm]
    linarith
  have hw : ‖y‖ ≤ d₂ + M := by
    have := norm_sub_norm_le y o
    show ‖y‖ ≤ dist y o + M
    rw [dist_eq_norm]
    linarith
  have hs : ‖x - x₀‖ ≤ d₁ + M := by
    have := norm_sub_le_norm_sub_add_norm_sub x o x₀
    rw [norm_sub_rev o x₀] at this
    show ‖x - x₀‖ ≤ dist x o + M
    rw [dist_eq_norm]
    linarith
  have hu2 : ‖x‖ ^ 2 ≤ (d₁ + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hprod : (‖g₀‖ + ‖y‖) * ‖x - x₀‖ ≤ (2 * M + d₂) * (d₁ + M) :=
    mul_le_mul (by linarith) hs (norm_nonneg _) (by linarith)
  have habs : |‖x‖ ^ 2 - 2 * φ x| ≤ ‖x‖ ^ 2 + 2 * |φ x| := by
    rw [abs_le]
    have := neg_abs_le (φ x)
    have := le_abs_self (φ x)
    have := sq_nonneg ‖x‖
    constructor <;> linarith
  have := poly_bound_aux hM1 hd₁ hd₂
  linarith

end Bound

section Moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A `2p`-th moment of a nonnegative function puts its square in `Lᵖ`. -/
private theorem memLp_sq_of_integrable_rpow_two_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hfm : AEStronglyMeasurable f ν) (hf0 : ∀ a, 0 ≤ f a) {p : ℝ}
    (hp : 0 < p) (h : Integrable (fun a => f a ^ (2 * p)) ν) :
    MemLp (fun a => f a ^ 2) (ENNReal.ofReal p) ν := by
  refine (integrable_norm_rpow_iff (f := fun a => f a ^ 2) (hfm.pow 2)
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 ?_
  refine h.congr (Eventually.of_forall fun a => ?_)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le]
  rw [abs_of_nonneg (sq_nonneg (f a)), Real.rpow_mul (hf0 a), Real.rpow_two]

/-- **`a₀ = ‖·‖² − 2φ ∈ Lᵖ(P)` from moments of order `2p`** (the bounds (4)–(6) in the proof
of Theorem 2.10 of del Barrio and Loubes, p. 937, for general `p`): let `P` be a finite measure,
`π` a coupling of `P` and `Q` with `y = ∇φ(x)` for `π`-almost every `(x, y)`, `φ` measurable and
convex on a set `A`, with `P`-almost every point in `A` and a point of differentiability of `φ`,
and `∫ d(x, o)^{2p} dP`, `∫ d(y, o)^{2p} dQ` finite. Then `‖·‖² − 2φ ∈ Lᵖ(P)` for every `p > 0`.
Optimality of `π` is not needed, and no normalization of `φ` is needed. -/
theorem memLp_sq_sub_two_mul_of_isCoupling {P Q : Measure E} [IsFiniteMeasure P] {o : E}
    {p : ℝ} (hp : 0 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun x => dist x o ^ (2 * p)) P) {A : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ A φ) (hφm : Measurable φ)
    (hd : ∀ᵐ x ∂P, x ∈ A ∧ DifferentiableAt ℝ φ x) {π : Measure (E × E)}
    (hπ : IsCoupling π P Q) (hgrad : ∀ᵐ z ∂π, z.2 = gradient φ z.1) :
    MemLp (fun x => ‖x‖ ^ 2 - 2 * φ x) (ENNReal.ofReal p) P := by
  rcases eq_or_ne P 0 with hP0 | hP0
  · rw [hP0]; exact memLp_measure_zero
  have : (ae P).NeBot := ae_neBot.2 hP0
  obtain ⟨x₀, hx₀A, hx₀d⟩ := hd.exists
  have hπfin : IsFiniteMeasure π := by
    constructor
    have h := congrArg (fun ν : Measure E => ν Set.univ) hπ.map_fst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    rw [h]; exact measure_lt_top _ _
  have ham : Measurable fun x : E => ‖x‖ ^ 2 - 2 * φ x :=
    (continuous_norm.measurable.pow_const 2).sub (hφm.const_mul 2)
  have hm₁ : Measurable fun z : E × E => dist z.1 o := measurable_fst.dist measurable_const
  have hm₂ : Measurable fun z : E × E => dist z.2 o := measurable_snd.dist measurable_const
  have hP' : Integrable (fun z : E × E => dist z.1 o ^ (2 * p)) π := by
    rw [← hπ.map_fst] at hPq
    exact (integrable_map_measure (measurable_id.dist measurable_const |>.pow_const _
      |>.aestronglyMeasurable) measurable_fst.aemeasurable).1 hPq
  have hQ' : Integrable (fun z : E × E => dist z.2 o ^ (2 * p)) π := by
    rw [← hπ.map_snd] at hQq
    exact (integrable_map_measure (measurable_id.dist measurable_const |>.pow_const _
      |>.aestronglyMeasurable) measurable_snd.aemeasurable).1 hQq
  have hL₁ := memLp_sq_of_integrable_rpow_two_mul hm₁.aestronglyMeasurable
    (fun _ => dist_nonneg) hp hP'
  have hL₂ := memLp_sq_of_integrable_rpow_two_mul hm₂.aestronglyMeasurable
    (fun _ => dist_nonneg) hp hQ'
  set K := 12 * (1 + ‖o‖ + ‖x₀ - o‖ + ‖gradient φ x₀‖ + |φ x₀|) ^ 2
  have hg : MemLp (fun z : E × E => K * (1 + dist z.1 o ^ 2 + dist z.2 o ^ 2))
      (ENNReal.ofReal p) π :=
    (((memLp_const (1 : ℝ)).add hL₁).add hL₂).const_mul K
  have hd' : ∀ᵐ x ∂(π.map Prod.fst), x ∈ A ∧ DifferentiableAt ℝ φ x := by
    rw [hπ.map_fst]; exact hd
  rw [← hπ.map_fst, memLp_map_measure_iff (hπ.map_fst ▸ ham.aestronglyMeasurable)
    measurable_fst.aemeasurable]
  refine hg.of_le (ham.comp measurable_fst).aestronglyMeasurable ?_
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hd', hgrad] with z hz hz2
  have hb := abs_sq_sub_two_mul_le_of_convexOn hφ hx₀A hx₀d hz.1 hz.2 o
  rw [← hz2] at hb
  have hK : 0 ≤ K := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hK (by positivity))]
  exact hb

/-- **`E|a₀|^p < ∞` from moments of order `2p`**: under the hypotheses of
`memLp_sq_sub_two_mul_of_isCoupling`, `∫ |‖x‖² − 2φ(x)|^p dP < ∞` for every `p > 0`. -/
theorem integrable_abs_sq_sub_two_mul_rpow_of_isCoupling {P Q : Measure E} [IsFiniteMeasure P]
    {o : E} {p : ℝ} (hp : 0 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun x => dist x o ^ (2 * p)) P) {A : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ A φ) (hφm : Measurable φ)
    (hd : ∀ᵐ x ∂P, x ∈ A ∧ DifferentiableAt ℝ φ x) {π : Measure (E × E)}
    (hπ : IsCoupling π P Q) (hgrad : ∀ᵐ z ∂π, z.2 = gradient φ z.1) :
    Integrable (fun x => |‖x‖ ^ 2 - 2 * φ x| ^ p) P := by
  have h := (memLp_sq_sub_two_mul_of_isCoupling hp hQq hPq hφ hφm hd hπ hgrad).integrable_norm_rpow
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using h

end Moment

section Brenier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E}

/-- **`E|a₀(X₀)|^p < ∞` under the population Brenier hypotheses**: if the law `P` of `X₀`
satisfies condition (3) relative to a convex `S_P` (`PosDensityOnConvex`), `φ₀` is convex on the
interior of `S_P` and measurable, `π` is a coupling of `P` and `Q` with `y = ∇φ₀(x)` for
`π`-almost every `(x, y)`, and `P` and `Q` have moments of order `2p`, then
`E|‖X₀‖² − 2φ₀(X₀)|^p < ∞` for every `p > 0`. -/
theorem integrable_abs_sq_sub_two_mul_rpow_of_brenier (hXm : Measurable (X 0)) {Q : Measure E}
    {o : E} {p : ℝ} (hp : 0 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀) {π : Measure (E × E)}
    (hπ : IsCoupling π (μ.map (X 0)) Q) (hgrad : ∀ᵐ z ∂π, z.2 = gradient φ₀ z.1) :
    Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ := by
  have hPq' : Integrable (fun x => dist x o ^ (2 * p)) (μ.map (X 0)) :=
    (integrable_map_measure (measurable_id.dist measurable_const |>.pow_const _
      |>.aestronglyMeasurable) hXm.aemeasurable).2 hPq
  have hint : ∀ᵐ x ∂(μ.map (X 0)), x ∈ interior SP := ae_iff.2 hP.measure_compl_interior
  have hdiff : ∀ᵐ x ∂(μ.map (X 0)), x ∈ interior SP → DifferentiableAt ℝ φ₀ x :=
    hP.absolutelyContinuous.ae_le (ae_differentiableAt_of_convexOn μH isOpen_interior hφ₀)
  have hd : ∀ᵐ x ∂(μ.map (X 0)), x ∈ interior SP ∧ DifferentiableAt ℝ φ₀ x := by
    filter_upwards [hint, hdiff] with x h1 h2 using ⟨h1, h2 h1⟩
  have h := integrable_abs_sq_sub_two_mul_rpow_of_isCoupling hp hQq hPq' hφ₀ hφ₀m hd hπ hgrad
  have hm : Measurable fun x : E => |‖x‖ ^ 2 - 2 * φ₀ x| ^ p :=
    (continuous_abs.measurable.comp ((continuous_norm.measurable.pow_const 2).sub
      (hφ₀m.const_mul 2))).pow_const p
  exact (integrable_map_measure hm.aestronglyMeasurable hXm.aemeasurable).1 h

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports, from moments**: for
i.i.d. `X₀, X₁, …` in a finite-dimensional real inner product space, `Q` with a set `S` carrying
it, moments of order `2p > 4` of `P` (the law of `X₀`) and `Q`, `P` satisfying (3) relative to a
convex `S_P` (`PosDensityOnConvex`), and a measurable Brenier potential `φ₀` (convex on the
interior of `S_P`, with `π = (Id, ∇φ₀)_# P` the unique optimal plan from `P` to `Q`),
`n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0` with `a₀ = ‖·‖² − 2φ₀`. The moment
`E|a₀(X₀)|^p < ∞` is derived (`integrable_abs_sq_sub_two_mul_rpow_of_brenier`). -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_moments
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
        (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
          ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier' hXm hX hident hp hQq hPq hS
    μH hP hφ₀ hφ₀m (integrable_abs_sq_sub_two_mul_rpow_of_brenier (hXm 0) (by linarith) hQq hPq
      μH hP hφ₀ hφ₀m hπ.1 hgrad) hπ huniq hgrad

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports, from
moments**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_moments`,
`n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀)) = σ²(P, Q)`. -/
theorem tendsto_mul_variance_empiricalTransportCost_of_brenier_moments
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) :=
  tendsto_mul_variance_empiricalTransportCost_of_brenier' hXm hX hident hp hQq hPq hS μH hP hφ₀
    hφ₀m (integrable_abs_sq_sub_two_mul_rpow_of_brenier (hXm 0) (by linarith) hQq hPq μH hP hφ₀
      hφ₀m hπ.1 hgrad) hπ huniq hgrad

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports, from moments**:
under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_moments`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_moments
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier' hXm hX hident hp hQq hPq
    hS μH hP hφ₀ hφ₀m (integrable_abs_sq_sub_two_mul_rpow_of_brenier (hXm 0) (by linarith) hQq
      hPq μH hP hφ₀ hφ₀m hπ.1 hgrad) hπ huniq hgrad hY

end Brenier

/-! ### Non-vacuity: a translated Gaussian target, with `E|a₀(X₀)|^p < ∞` derived -/

section ShiftExample

/-- **Non-vacuity, every hypothesis discharged and `E|a₀(X₀)|³ < ∞` derived**: for i.i.d.
`N(1, 1)` observations, the target `Q = N(1, 1)` translated by `v`, and the Brenier potential
`φ₀(x) = x²/2 + v x` (optimal map `x ↦ x + v`, the unique optimal plan by
`eq_map_add_of_isQuadOptimalPlan`),
`tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_moments` gives
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, 4v²)`. Here `a₀ = ‖·‖² − 2φ₀ = −2v·` is unbounded for
`v ≠ 0`, and its third moment is obtained from sixth moments of `P` and `Q`; the limit is
nondegenerate exactly when `v ≠ 0`. -/
theorem tendstoInDistribution_empiricalTransportCost_shift_gaussian_of_brenier_moments (v : ℝ)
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
  refine tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_moments
    (X := fun i (ω : ℕ → ℝ) => ω i) (o := 0) (p := 3) (S := Set.univ)
    (φ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) (π := shiftPlan P 0 v)
    hXm hX hident (by norm_num) ?_ iidGaussianLaw_sixth_moment (by simp) volume
    (by rw [hmap]; exact posDensityOnConvex_gaussianReal_one)
    ((convexOn_halfSqNorm _ convex_univ.interior).add
      ((innerSL ℝ v).toLinearMap.convexOn convex_univ.interior)) (by fun_prop)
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
