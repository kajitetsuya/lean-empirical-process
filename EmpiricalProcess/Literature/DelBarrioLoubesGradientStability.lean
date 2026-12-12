/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPotentialStability
import EmpiricalProcess.Literature.DelBarrioLoubesPotential

/-!
# del Barrio and Loubes (2019), Remark 2.9 and Theorem 2.8 under `W₂` convergence

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Remark 2.9 (p. 936): in the setting of Theorem 2.8 with `Qₙ = Q`, the potentials `ψₙ` are
differentiable at almost every point of the interior `A` of the support of `Q`, and
`∇ψₙ(x) → ∇ψ(x)` at almost every `x ∈ A`, that is, the optimal maps converge `Q`-almost surely.
The paper derives this from the graphical convergence of `∂ψₙ` to `∂ψ` and Rockafellar and Wets
(1998), *Variational Analysis*, Exercise 12.40(a).

Theorem 2.8 (p. 935) assumes `W₂(Pₙ, P) → 0` and `W₂(Qₙ, Q) → 0`; its proof uses these
assumptions only through the weak convergence `πₙ → π` of the optimal plans ("it is easy to
see", p. 935). The formalized Theorem 2.8
(`EmpiricalProcess.DelBarrioLoubes.exists_tendsto_sub_of_tendsto_plan`) takes that convergence
as a hypothesis. This file defines the quadratic transport cost `W₂²` and optimal plans, states
the stability of optimal plans (`QuadPlanStabilityAt`, `QuadPlanStability`), and derives Theorem
2.8 and Remark 2.9 from `W₂` convergence, the uniqueness of the limit optimal plan and plan
stability. Plan stability is proved, with no moment condition, in
`EmpiricalProcess.Literature.DelBarrioLoubesPlanStability` (`quadPlanStabilityAt`,
`quadPlanStability`), which also gives the forms of Theorem 2.8 and Remark 2.9 without it.

## Main declarations

* `eventually_inner_le_of_subgradient`, `tendsto_of_subgradient_of_tendsto_sub` — the
  deterministic core of **Remark 2.9**: if `ψₙ − aₙ → ψ` on a neighbourhood of `x`, `ψ` is
  differentiable at `x`, and `gₙ` is a subgradient of `ψₙ` at `x` relative to every point of
  that neighbourhood (for large `n`), then `gₙ → ∇ψ(x)` (finite-dimensional `E`).
* `tendsto_of_mem_subdiffOn_of_tendsto_plan` — **Remark 2.9**, pointwise form: under the
  hypotheses of Theorem 2.8, at every `x` in the interior of `S` where `ψ` is differentiable,
  every choice of subgradients `gₙ ∈ ∂ψₙ(x)` converges to `∇ψ(x)`.
* `ae_tendsto_gradient_of_tendsto_plan` — **Remark 2.9**: if moreover each `ψₙ` is
  differentiable `Q`-almost everywhere, then `∇ψₙ → ∇ψ` `Q`-almost surely. The
  differentiability hypothesis is removed in `ae_tendsto_gradient_of_tendsto_plan_of_convexOn`
  (`EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence`).
* `quadPlanCost`, `quadTransportCost`, `IsQuadOptimalPlan` — the quadratic cost
  `∫ ‖x − y‖² dπ` (as an extended nonnegative integral), the transport cost
  `W₂²(Q, P) = inf_π ∫ ‖x − y‖² dπ` over couplings, and optimal plans.
* `QuadPlanStabilityAt`, `QuadPlanStability` — **stability of optimal plans** (Villani (2009),
  *Optimal Transport: Old and New*, Theorem 5.20, p. 77, with Theorem 6.9, p. 96):
  `W₂` convergence of the marginals and uniqueness of the limit optimal plan give weak
  convergence of the optimal plans. Proved (without moment conditions) as `quadPlanStabilityAt`
  and `quadPlanStability` in `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`.
* `exists_tendsto_sub_of_tendsto_quadTransportCost` — **Theorem 2.8** with the hypotheses
  `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, optimality of `πₙ` and of `π` and uniqueness of `π`
  (and the plan stability hypothesis) in place of the weak convergence `πₙ → π`; the form
  without the stability hypothesis is `exists_tendsto_sub_of_tendsto_quadTransportCost'`.
* `ae_tendsto_gradient_of_tendsto_quadTransportCost` — **Remark 2.9** under the same
  hypotheses (without the stability hypothesis:
  `ae_tendsto_gradient_of_tendsto_quadTransportCost'`).
* `quadTransportCost_self`, `isQuadOptimalPlan_map_diag`, `eq_map_diag_of_isQuadOptimalPlan` —
  the diagonal plan is the unique optimal plan from a measure to itself;
  `tendsto_shiftDiagPlan` — the plans `(Id, Id + sₙ)_# Q` converge weakly to the diagonal plan
  when `sₙ → 0`.
* Non-vacuity: `tendsto_of_subgradient_of_tendsto_sub_example` (gradients `(1 + 1/(n+1)) x` of
  `(1 + 1/(n+1)) ‖x‖²/2`), `ae_tendsto_gradient_example` (Remark 2.9 for `Q` uniform on
  `[0, 1]`, `ψₙ(x) = x²/2 + x/(n+1)` and the plans `(Id, Id + 1/(n+1))_# Q`, which converge
  weakly but are not constant), `exists_tendsto_sub_of_tendsto_quadTransportCost_example`
  (the `W₂` form of Theorem 2.8 for `Qₙ = Pₙ = Q = P` uniform on `[0, 1]`, where the plan
  stability hypothesis, the optimality of the diagonal plan and its uniqueness are proved).

## Method and deviations

* **Remark 2.9, route.** No graphical limit is used. For a direction `v` and small `t > 0`, the
  subgradient inequality gives `t ⟪gₙ, v⟫ ≤ ψₙ(x + t v) − ψₙ(x)`, and the right side tends to
  `ψ(x + t v) − ψ(x) = t ⟪∇ψ(x), v⟫ + o(t)`. Hence `lim sup ⟪gₙ, v⟫ ≤ ⟪∇ψ(x), v⟫` for every
  `v`, so `⟪gₙ, v⟫ → ⟪∇ψ(x), v⟫`, and in finite dimension `gₙ → ∇ψ(x)`. Only the pointwise
  convergence of Theorem 2.8 near `x` and differentiability of `ψ` at `x` are used; no
  convexity of `ψ` is needed for the core, and `ψₙ` need not be differentiable. The paper
  states the remark for `Qₙ = Q` (where `ψₙ` is differentiable almost everywhere); here `Qₙ`
  is arbitrary and the differentiability of `ψₙ` is a hypothesis of the gradient form only;
  it is removed in `ae_tendsto_gradient_of_tendsto_plan_of_convexOn` and
  `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn`
  (`EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence`).
* **Stability of optimal plans is stated here and proved elsewhere.** `QuadPlanStability E` is
  the statement, for
  Borel probability measures with finite second moments on a finite-dimensional real inner
  product space, that `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, `πₙ` optimal for `(Qₙ, Pₙ)` and `π`
  the unique optimal plan for `(Q, P)` imply `πₙ → π` weakly. It is true: by Villani (2009),
  Theorem 6.9 (p. 96), `W₂` convergence is weak convergence together with convergence of second
  moments (Definition 6.8 (i), p. 96), so `∫ ‖x − y‖² dπₙ ≤ 2 ∫ ‖x‖² dQₙ + 2 ∫ ‖y‖² dPₙ` is
  bounded; by Theorem 5.20 (p. 77) with `cₖ = c = ‖x − y‖²` every subsequence of `πₙ` has a
  further subsequence converging weakly to an optimal plan, which is `π` by uniqueness, so the
  whole sequence converges (the argument of the proof of Corollary 5.23, p. 79). It is proved
  in `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`: `quadPlanStabilityAt` proves
  the instance form for all sequences, with no moment condition, and `quadPlanStability` gives
  `QuadPlanStability E`. Theorems here take the instance form `QuadPlanStabilityAt` as a
  hypothesis; the primed versions there drop it.
* **What is a hypothesis in the `W₂` form of Theorem 2.8 here.** Plan stability aside (proved as
  `quadPlanStabilityAt`): the plans `πₙ` are concentrated on the graphs of `∂ψₙ` (the defining
  property of optimal potentials used in the paper's proof, p. 936, from Villani (2003), *Topics in
  Optimal Transportation*, Theorem 2.12), `π = (Id, ∇ψ)_# Q`, and the uniqueness of the optimal plan
  for `(Q, P)` (Brenier's theorem, Villani (2003), Theorem 2.12, under (3)). These are proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier` (cyclical monotonicity of optimal supports,
  Rockafellar's theorem, Brenier's theorem under (3)), and
  `exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier` in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT` states the theorem without them. Finite
  second moments enter only through `QuadPlanStability.at`, and are not needed for
  `quadPlanStabilityAt`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Remark 2.9: the deterministic core -/

section Core

/-- One direction of the deterministic core of Remark 2.9: if `ψₙ − aₙ → ψ` near `x`, `ψ` is
differentiable at `x` and `gₙ` is a subgradient of `ψₙ` at `x` relative to the points of a
neighbourhood of `x` (for large `n`, depending on the point), then for every direction `v` and
`ε > 0`, eventually `⟪gₙ, v⟫ ≤ Dψ(x) v + ε`. -/
theorem eventually_inner_le_of_subgradient {ψ : E → ℝ} {ψs : ℕ → E → ℝ} {a : ℕ → ℝ} {x : E}
    (hd : DifferentiableAt ℝ ψ x)
    (hlim : ∀ᶠ y in 𝓝 x, Tendsto (fun n => ψs n y - a n) atTop (𝓝 (ψ y)))
    {g : ℕ → E} (hg : ∀ᶠ y in 𝓝 x, ∀ᶠ n in atTop, ψs n x + ⟪g n, y - x⟫ ≤ ψs n y)
    (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ⟪g n, v⟫ ≤ fderiv ℝ ψ x v + ε := by
  have hline : HasDerivAt (fun t : ℝ => ψ (x + t • v)) (fderiv ℝ ψ x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd' : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hline.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
  have hsl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (ψ (x + t • v) - ψ x) < fderiv ℝ ψ x v + ε / 2 :=
    hslope.eventually (gt_mem_nhds (by linarith))
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hU := hcont.eventually (hlim.and hg)
  obtain ⟨t, ⟨⟨hlimt, hgt⟩, hslt⟩, ht⟩ := ((hU.and hsl).and self_mem_nhdsWithin).exists
  have ht : (0 : ℝ) < t := ht
  have hdiff : Tendsto (fun n => (ψs n (x + t • v) - a n) - (ψs n x - a n)) atTop
      (𝓝 (ψ (x + t • v) - ψ x)) := hlimt.sub hlim.self_of_nhds
  have hev := hdiff.eventually (gt_mem_nhds (show ψ (x + t • v) - ψ x <
    ψ (x + t • v) - ψ x + t * (ε / 2) by nlinarith))
  filter_upwards [hgt, hev] with n h1 h2
  rw [add_sub_cancel_left, inner_smul_right] at h1
  have h3 : ψ (x + t • v) - ψ x < t * (fderiv ℝ ψ x v + ε / 2) := by
    have := mul_lt_mul_of_pos_left hslt ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
  have h4 : t * ⟪g n, v⟫ < t * (fderiv ℝ ψ x v + ε) := by nlinarith
  exact (lt_of_mul_lt_mul_left h4 ht.le).le

theorem inner_gradient_eq_fderiv [CompleteSpace E] (ψ : E → ℝ) (x v : E) :
    ⟪gradient ψ x, v⟫ = fderiv ℝ ψ x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Remark 2.9** (p. 936), deterministic core: let `E` be finite-dimensional, `ψ`
differentiable at `x`, `ψₙ − aₙ → ψ` at every point of a neighbourhood of `x`, and let `gₙ`
satisfy the subgradient inequality `ψₙ(x) + ⟪gₙ, y − x⟫ ≤ ψₙ(y)` for every `y` of a
neighbourhood of `x` and all large `n` (depending on `y`). Then `gₙ → ∇ψ(x)`. No convexity is
assumed. -/
theorem tendsto_of_subgradient_of_tendsto_sub [FiniteDimensional ℝ E] {ψ : E → ℝ}
    {ψs : ℕ → E → ℝ} {a : ℕ → ℝ} {x : E} (hd : DifferentiableAt ℝ ψ x)
    (hlim : ∀ᶠ y in 𝓝 x, Tendsto (fun n => ψs n y - a n) atTop (𝓝 (ψ y)))
    {g : ℕ → E} (hg : ∀ᶠ y in 𝓝 x, ∀ᶠ n in atTop, ψs n x + ⟪g n, y - x⟫ ≤ ψs n y) :
    Tendsto g atTop (𝓝 (gradient ψ x)) := by
  have hw : ∀ v, Tendsto (fun n => ⟪g n, v⟫) atTop (𝓝 ⟪gradient ψ x, v⟫) := by
    intro v
    rw [inner_gradient_eq_fderiv]
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have h := eventually_inner_le_of_subgradient hd hlim hg (-v)
        (ε := (fderiv ℝ ψ x v - c) / 2) (by linarith)
      filter_upwards [h] with n hn
      rw [inner_neg_right, map_neg] at hn
      linarith
    · have h := eventually_inner_le_of_subgradient hd hlim hg v
        (ε := (c - fderiv ℝ ψ x v) / 2) (by linarith)
      filter_upwards [h] with n hn
      linarith
  let b := stdOrthonormalBasis ℝ E
  have hrep : ∀ w : E, ∑ i, ⟪b i, w⟫ • b i = w := fun w => b.sum_repr' w
  have hlim' : Tendsto (fun n => ∑ i, ⟪b i, g n⟫ • b i) atTop
      (𝓝 (∑ i, ⟪b i, gradient ψ x⟫ • b i)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ (b i)
    have h := hw (b i)
    simp only [real_inner_comm (b i)] at h
    exact h
  simpa only [hrep] using hlim'

end Core

/-! ### Remark 2.9 under the hypotheses of Theorem 2.8 -/

section Plans

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Remark 2.9** (p. 936), pointwise form: under the hypotheses of Theorem 2.8
(`exists_tendsto_sub_of_tendsto_plan`), at every `x` in the interior of `S` where `ψ` is
differentiable, every sequence of subgradients `gₙ ∈ ∂ψₙ(x)` (for large `n`) converges to
`∇ψ(x)`. Non-vacuity: `ae_tendsto_gradient_of_tendsto_plan` applies it at almost every `x`, so
`ae_tendsto_gradient_example` gives an instance with `gₙ = x + 1/(n+1)`. -/
theorem tendsto_of_mem_subdiffOn_of_tendsto_plan (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hlim : Tendsto πs atTop (𝓝 π))
    (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1)
    {x : E} (hx : x ∈ interior S) (hd : DifferentiableAt ℝ ψ x) {g : ℕ → E}
    (hg : ∀ᶠ n in atTop, g n ∈ subdiffOn (D n) (ψs n) x) :
    Tendsto g atTop (𝓝 (gradient ψ x)) := by
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs
  have hnhds : interior S ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  refine tendsto_of_subgradient_of_tendsto_sub (ψs := ψs) (a := a) hd ?_ ?_
  · filter_upwards [hnhds] with y hy using (ha y hy).2
  · filter_upwards [hnhds] with y hy
    filter_upwards [(ha y hy).1, hg] with n hyn hgn
    exact hgn.2 y hyn

/-- **Remark 2.9** (p. 936): under the hypotheses of Theorem 2.8
(`exists_tendsto_sub_of_tendsto_plan`), if each `ψₙ` is differentiable `Q`-almost everywhere
(in the paper, `Qₙ = Q` and `ψₙ` is convex on the interior of the support), then
`∇ψₙ(x) → ∇ψ(x)` for `Q`-almost every `x`: the optimal maps converge `Q`-almost surely.
The differentiability hypothesis is removed in `ae_tendsto_gradient_of_tendsto_plan_of_convexOn`
(`EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence`). -/
theorem ae_tendsto_gradient_of_tendsto_plan (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hlim : Tendsto πs atTop (𝓝 π))
    (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1)
    (hdiff : ∀ n, ∀ᵐ x ∂Q, DifferentiableAt ℝ (ψs n) x) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs
  have h1 : ∀ᵐ x ∂Q, x ∈ interior S := by
    rw [ae_iff]
    exact hQ.measure_compl_interior
  have h2 := hQ.absolutelyContinuous.ae_le
    (ae_differentiableAt_of_convexOn μ isOpen_interior hψ)
  filter_upwards [h1, h2, ae_all_iff.2 hdiff] with x hx1 hx2 hx3
  refine tendsto_of_mem_subdiffOn_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs hx1
    (hx2 hx1) ?_
  filter_upwards [(ha x hx1).1] with n hxn
  exact ⟨hxn, le_of_convexOn_of_differentiableAt (hconv n) hxn (hx3 n)⟩

end Plans

/-! ### The quadratic transport cost and stability of optimal plans -/

section Transport

variable [MeasurableSpace E]

/-- The quadratic cost `∫ ‖x − y‖² dπ(x, y)` of a plan, as an extended nonnegative integral. -/
noncomputable def quadPlanCost (π : Measure (E × E)) : ℝ≥0∞ :=
  ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π

/-- The quadratic transport cost `W₂²(Q, P) = inf_π ∫ ‖x − y‖² dπ` over couplings `π` of `Q`
and `P` (first marginal `Q`, second marginal `P`). -/
noncomputable def quadTransportCost (Q P : Measure E) : ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : IsCoupling π Q P), quadPlanCost π

/-- `π` is an optimal plan from `Q` to `P` for the quadratic cost: a coupling whose cost is the
transport cost. -/
def IsQuadOptimalPlan (π : Measure (E × E)) (Q P : Measure E) : Prop :=
  IsCoupling π Q P ∧ quadPlanCost π = quadTransportCost Q P

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Stability of optimal plans** for given sequences (instance form of `QuadPlanStability`):
if `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, `πₙ` is an optimal plan from `Qₙ` to `Pₙ`, and `π` is the
unique optimal plan from `Q` to `P`, then `πₙ → π` weakly. It holds for all sequences
(`quadPlanStabilityAt` in `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`). -/
def QuadPlanStabilityAt (Qs Ps : ℕ → Measure E) (Q P : Measure E)
    (πs : ℕ → ProbabilityMeasure (E × E)) (π : ProbabilityMeasure (E × E)) : Prop :=
  Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0) →
    Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0) →
    (∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) → IsQuadOptimalPlan π Q P →
    (∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π) →
    Tendsto πs atTop (𝓝 π)

variable (E) in
/-- **Stability of optimal plans** (C. Villani, *Optimal Transport: Old and New*, Springer,
2009, Theorem 5.20, p. 77, combined with Theorem 6.9 and Definition 6.8 (i), p. 96): for Borel
probability measures with finite second moments on a finite-dimensional real inner product space
(a Polish space), `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, `πₙ` optimal from `Qₙ` to `Pₙ` and `π` the
unique optimal plan from `Q` to `P` imply `πₙ → π` weakly. By Theorem 6.9, `W₂` convergence
is weak convergence with convergence of second moments, which bounds
`∫ ‖x − y‖² dπₙ ≤ 2 ∫ ‖x‖² dQₙ + 2 ∫ ‖y‖² dPₙ`; Theorem 5.20 (with `cₖ = c = ‖x − y‖²`) then
gives a weakly convergent subsequence of every subsequence, with an optimal limit, which is `π`.
This is the paper's "it is easy to see" (p. 935). It is proved, without the moment conditions,
as `quadPlanStability` in `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`. -/
def QuadPlanStability : Prop :=
  ∀ (Qs Ps : ℕ → ProbabilityMeasure E) (Q P : ProbabilityMeasure E)
    (πs : ℕ → ProbabilityMeasure (E × E)) (π : ProbabilityMeasure (E × E)),
    (∀ n, MemLp id 2 (Qs n : Measure E)) → (∀ n, MemLp id 2 (Ps n : Measure E)) →
    MemLp id 2 (Q : Measure E) → MemLp id 2 (P : Measure E) →
    QuadPlanStabilityAt (fun n => (Qs n : Measure E)) (fun n => (Ps n : Measure E)) Q P πs π

/-- Specialization of `QuadPlanStability` to given sequences with finite second moments. -/
theorem QuadPlanStability.at (h : QuadPlanStability E) {Qs Ps : ℕ → ProbabilityMeasure E}
    {Q P : ProbabilityMeasure E} (πs : ℕ → ProbabilityMeasure (E × E))
    (π : ProbabilityMeasure (E × E)) (hQs : ∀ n, MemLp id 2 (Qs n : Measure E))
    (hPs : ∀ n, MemLp id 2 (Ps n : Measure E)) (hQ : MemLp id 2 (Q : Measure E))
    (hP : MemLp id 2 (P : Measure E)) :
    QuadPlanStabilityAt (fun n => (Qs n : Measure E)) (fun n => (Ps n : Measure E)) Q P πs π :=
  h Qs Ps Q P πs π hQs hPs hQ hP

end Transport

section TransportPlans

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 2.8** (p. 935) under `W₂` convergence. Let `Q` satisfy (3) relative to `S`
(`PosDensityOnConvex`), `ψ` be convex on the interior of `S`, `W₂(Qₙ, Q) → 0`,
`W₂(Pₙ, P) → 0`, `πₙ` optimal plans from `Qₙ` to `Pₙ` concentrated on the graphs of `∂ψₙ`
(`ψₙ` convex on `Dₙ`), and `π` the unique optimal plan from `Q` to `P`, with
`π = (Id, ∇ψ)_# Q`. Given the stability of optimal plans for these sequences
(`QuadPlanStabilityAt`, which always holds by `quadPlanStabilityAt`; the form without this
hypothesis is `exists_tendsto_sub_of_tendsto_quadTransportCost'`), there are constants `aₙ`
with
`ψₙ(x) − aₙ → ψ(x)` for every `x` in the interior of `S` (and `x ∈ Dₙ` eventually). The
concentration of `πₙ` on the graph of `∂ψₙ`, the form of `π` and its uniqueness are hypotheses
(Villani (2003), *Topics in Optimal Transportation*, Theorem 2.12). -/
theorem exists_tendsto_sub_of_tendsto_quadTransportCost (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S)
    {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hstab : QuadPlanStabilityAt Qs Ps Q P πs π)
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) (hπ : IsQuadOptimalPlan π Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∃ a : ℕ → ℝ, ∀ x ∈ interior S, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) := by
  unfold QuadPlanStabilityAt at hstab
  exact exists_tendsto_sub_of_tendsto_plan μ hQ hψ (hstab hQs hPs hopt hπ huniq) hπ.1.map_fst
    hgrad hconv hπs

/-- **Remark 2.9** (p. 936) under `W₂` convergence: under the hypotheses of
`exists_tendsto_sub_of_tendsto_quadTransportCost`, if each `ψₙ` is differentiable `Q`-almost
everywhere, then `∇ψₙ → ∇ψ` `Q`-almost surely. The plan stability and differentiability
hypotheses are both removed in `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn`
(`EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence`). -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S)
    {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hstab : QuadPlanStabilityAt Qs Ps Q P πs π)
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) (hπ : IsQuadOptimalPlan π Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1)
    (hdiff : ∀ n, ∀ᵐ x ∂Q, DifferentiableAt ℝ (ψs n) x) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  unfold QuadPlanStabilityAt at hstab
  exact ae_tendsto_gradient_of_tendsto_plan μ hQ hψ (hstab hQs hPs hopt hπ huniq) hπ.1.map_fst
    hgrad hconv hπs hdiff

/-! #### The diagonal plan -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The diagonal plan `(Id, Id)_# Q` is a coupling of `Q` with itself. -/
theorem isCoupling_map_diag (Q : Measure E) :
    IsCoupling (Q.map fun x => (x, x)) Q Q := by
  have hm : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  exact ⟨by rw [Measure.map_map measurable_fst hm]; exact Measure.map_id,
    by rw [Measure.map_map measurable_snd hm]; exact Measure.map_id⟩

theorem quadPlanCost_map_diag (Q : Measure E) : quadPlanCost (Q.map fun x => (x, x)) = 0 := by
  have hm : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  rw [quadPlanCost, lintegral_map (by fun_prop) hm]
  simp

theorem quadTransportCost_self (Q : Measure E) : quadTransportCost Q Q = 0 := by
  refine le_antisymm ?_ bot_le
  unfold quadTransportCost
  exact (iInf₂_le (f := fun π (_ : IsCoupling π Q Q) => quadPlanCost π) _
    (isCoupling_map_diag Q)).trans (quadPlanCost_map_diag Q).le

theorem isQuadOptimalPlan_map_diag (Q : Measure E) :
    IsQuadOptimalPlan (Q.map fun x => (x, x)) Q Q :=
  ⟨isCoupling_map_diag Q, by rw [quadPlanCost_map_diag, quadTransportCost_self]⟩

/-- The diagonal plan is the unique optimal plan from `Q` to itself. -/
theorem eq_map_diag_of_isQuadOptimalPlan {Q : Measure E} {π : Measure (E × E)}
    (h : IsQuadOptimalPlan π Q Q) : π = Q.map fun x => (x, x) := by
  have hm : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have h0 : ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π = 0 := by
    have := h.2
    rwa [quadTransportCost_self] at this
  rw [lintegral_eq_zero_iff (by fun_prop)] at h0
  have hdiag : (fun p : E × E => p) =ᵐ[π] fun p => (p.1, p.1) := by
    filter_upwards [h0] with p hp
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, enorm_eq_zero, sub_eq_zero] at hp
    exact Prod.ext rfl hp.symm
  calc π = π.map (fun p : E × E => p) := Measure.map_id.symm
    _ = π.map (fun p : E × E => (p.1, p.1)) :=
        Measure.map_congr hdiag
    _ = (π.map Prod.fst).map (fun x => (x, x)) := by
        rw [Measure.map_map hm measurable_fst]; rfl
    _ = Q.map (fun x => (x, x)) := by rw [h.1.map_fst]

/-- The shifted diagonal plan `(Id, Id + s)_# Q`. -/
noncomputable def shiftDiagPlan (Q : Measure E) [IsProbabilityMeasure Q] (s : E) :
    ProbabilityMeasure (E × E) :=
  ⟨Q.map (fun x => (x, x + s)), inferInstance⟩

/-- The diagonal plan `(Id, Id)_# Q`. -/
noncomputable def diagPlan (Q : Measure E) [IsProbabilityMeasure Q] :
    ProbabilityMeasure (E × E) :=
  ⟨Q.map (fun x => (x, x)), inferInstance⟩

/-- Weak convergence of the shifted diagonal plans `(Id, Id + sₙ)_# Q` to the diagonal plan
when `sₙ → 0`. -/
theorem tendsto_shiftDiagPlan (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ → E}
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => shiftDiagPlan Q (s n)) atTop (𝓝 (diagPlan Q)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [shiftDiagPlan, diagPlan, ProbabilityMeasure.coe_mk]
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  have he : ∀ n, ∫ p, f p ∂(Q.map fun x => (x, x + s n)) = ∫ x, f (x, x + s n) ∂Q :=
    fun n => integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
  refine Eventually.of_forall fun x => ?_
  have h : Tendsto (fun n => (x, x + s n)) atTop (𝓝 (x, x + 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add hs)
  rw [add_zero] at h
  exact (f.continuous.tendsto _).comp h

/-- The translated diagonal plan `(Id + t, Id + u)_# Q`, a coupling of `Q` shifted by `t` with
`Q` shifted by `u`. -/
noncomputable def shiftPlan (Q : Measure E) [IsProbabilityMeasure Q] (t u : E) :
    ProbabilityMeasure (E × E) :=
  ⟨Q.map (fun x => (x + t, x + u)), inferInstance⟩

/-- Weak convergence of the plans `(Id + tₙ, Id + uₙ)_# Q` to the diagonal plan when `tₙ → 0`
and `uₙ → 0`. -/
theorem tendsto_shiftPlan (Q : Measure E) [IsProbabilityMeasure Q] {t u : ℕ → E}
    (ht : Tendsto t atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => shiftPlan Q (t n) (u n)) atTop (𝓝 (diagPlan Q)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [shiftPlan, diagPlan, ProbabilityMeasure.coe_mk]
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  have he : ∀ n, ∫ p, f p ∂(Q.map fun x => (x + t n, x + u n)) =
      ∫ x, f (x + t n, x + u n) ∂Q :=
    fun n => integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
  refine Eventually.of_forall fun x => ?_
  have h : Tendsto (fun n => (x + t n, x + u n)) atTop (𝓝 (x + 0, x + 0)) :=
    (tendsto_const_nhds.add ht).prodMk_nhds (tendsto_const_nhds.add hu)
  rw [add_zero] at h
  exact (f.continuous.tendsto _).comp h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem map_add_zero (Q : Measure E) : Q.map (fun x => x + (0 : E)) = Q := by
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isCoupling_shiftPlan (Q : Measure E) [IsProbabilityMeasure Q] (t u : E) :
    IsCoupling (shiftPlan Q t u : Measure (E × E)) (Q.map fun x => x + t)
      (Q.map fun x => x + u) := by
  have hm : Measurable fun x : E => (x + t, x + u) := by fun_prop
  exact ⟨by rw [shiftPlan, ProbabilityMeasure.coe_mk, Measure.map_map measurable_fst hm]; rfl,
    by rw [shiftPlan, ProbabilityMeasure.coe_mk, Measure.map_map measurable_snd hm]; rfl⟩

theorem quadPlanCost_shiftPlan (Q : Measure E) [IsProbabilityMeasure Q] (t u : E) :
    quadPlanCost (shiftPlan Q t u : Measure (E × E)) = ‖t - u‖ₑ ^ 2 := by
  rw [quadPlanCost, shiftPlan, ProbabilityMeasure.coe_mk, lintegral_map (by fun_prop)
    (by fun_prop)]
  simp [add_sub_add_left_eq_sub]

/-- `W₂²(Q + t, Q + u) ≤ ‖t − u‖²`. -/
theorem quadTransportCost_map_add_le (Q : Measure E) [IsProbabilityMeasure Q] (t u : E) :
    quadTransportCost (Q.map fun x => x + t) (Q.map fun x => x + u) ≤ ‖t - u‖ₑ ^ 2 := by
  unfold quadTransportCost
  exact (iInf₂_le (f := fun π (_ : IsCoupling π (Q.map fun x => x + t)
    (Q.map fun x => x + u)) => quadPlanCost π) _ (isCoupling_shiftPlan Q t u)).trans
    (quadPlanCost_shiftPlan Q t u).le

end TransportPlans

/-! ### Translations on the real line -/

section RealShift

/-- Lower bound for the quadratic cost of any coupling of `A` and `B` on `ℝ` (Jensen):
`(∫ y dB − ∫ x dA)² ≤ ∫ |x − y|² dπ`. -/
theorem ofReal_sq_sub_integral_le_quadPlanCost {A B : Measure ℝ} [IsProbabilityMeasure A]
    (hA : Integrable id A) (hB : Integrable id B) {π : Measure (ℝ × ℝ)}
    (hπ : IsCoupling π A B) :
    ENNReal.ofReal ((∫ y, y ∂B - ∫ x, x ∂A) ^ 2) ≤ quadPlanCost π := by
  have : IsProbabilityMeasure π := by
    constructor
    have h := hπ.map_fst
    have h1 : (π.map Prod.fst) univ = π univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [← h1, h, measure_univ]
  by_cases hfin : quadPlanCost π = ∞
  · rw [hfin]; exact le_top
  set f : ℝ × ℝ → ℝ := fun p => p.1 - p.2 with hfdef
  have hfm : AEStronglyMeasurable f π := by fun_prop
  have hi : Integrable (fun p => f p ^ 2) π := by
    refine ⟨hfm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    simpa [enorm_pow, hfdef, quadPlanCost] using lt_top_iff_ne_top.2 hfin
  have hf2 : MemLp f 2 π := (memLp_two_iff_integrable_sq hfm).2 hi
  obtain ⟨h1i, h1⟩ := hπ.integral_fst (φ := id) hA
  obtain ⟨h2i, h2⟩ := hπ.integral_snd (ψ := id) hB
  have hmean : ∫ p, f p ∂π = ∫ x, x ∂A - ∫ y, y ∂B := by
    simp only [id] at h1 h2 h1i h2i
    show ∫ p, (p.1 - p.2) ∂π = _
    rw [integral_sub h1i h2i, h1, h2]
  have hvar := ProbabilityTheory.variance_nonneg f π
  rw [ProbabilityTheory.variance_eq_sub hf2] at hvar
  have hjen : (∫ y, y ∂B - ∫ x, x ∂A) ^ 2 ≤ ∫ p, f p ^ 2 ∂π := by
    have e : (∫ y, y ∂B - ∫ x, x ∂A) ^ 2 = (∫ p, f p ∂π) ^ 2 := by rw [hmean]; ring
    rw [e]
    simp only [Pi.pow_apply] at hvar
    linarith
  calc ENNReal.ofReal ((∫ y, y ∂B - ∫ x, x ∂A) ^ 2)
      ≤ ENNReal.ofReal (∫ p, f p ^ 2 ∂π) := ENNReal.ofReal_le_ofReal hjen
    _ = ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂π :=
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p => sq_nonneg _)
    _ = quadPlanCost π := by
        rw [quadPlanCost]
        congr 1
        funext p
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- On `ℝ`, the translated diagonal plan `(Id + t, Id + u)_# Q` is optimal from `Q + t` to
`Q + u` (`Q` with a finite first moment), with cost `(t − u)²`. -/
theorem isQuadOptimalPlan_shiftPlan (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable id Q) (t u : ℝ) :
    IsQuadOptimalPlan (shiftPlan Q t u : Measure (ℝ × ℝ)) (Q.map fun x => x + t)
      (Q.map fun x => x + u) := by
  have hint : ∀ c : ℝ, Integrable id (Q.map fun x => x + c) ∧
      ∫ y, y ∂(Q.map fun x => x + c) = ∫ x, x ∂Q + c := by
    intro c
    have hm : Measurable fun x : ℝ => x + c := by fun_prop
    refine ⟨(integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).2
      (hQ.add (integrable_const c)), ?_⟩
    rw [integral_map (f := fun y : ℝ => y) hm.aemeasurable aestronglyMeasurable_id]
    rw [integral_add (f := fun x : ℝ => x) hQ (integrable_const c)]
    simp
  refine ⟨isCoupling_shiftPlan Q t u, le_antisymm ?_ ?_⟩
  · rw [quadPlanCost_shiftPlan]
    unfold quadTransportCost
    refine le_iInf₂ fun π hπ => ?_
    have h := ofReal_sq_sub_integral_le_quadPlanCost (hint t).1 (hint u).1 hπ
    rw [(hint t).2, (hint u).2] at h
    refine le_of_eq_of_le ?_ h
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    ring
  · unfold quadTransportCost
    exact iInf₂_le (f := fun π (_ : IsCoupling π (Q.map fun x => x + t)
      (Q.map fun x => x + u)) => quadPlanCost π) _ (isCoupling_shiftPlan Q t u)

theorem integrable_id_uniformIcc01 : Integrable id uniformIcc01 :=
  continuous_id.integrableOn_Icc

theorem tendsto_enorm_sq_zero {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ‖s n‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖s n‖ₑ) atTop (𝓝 ‖(0 : ℝ)‖ₑ) :=
    (continuous_enorm.tendsto 0).comp hs
  have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp h1
  simpa [Function.comp_def] using h2

end RealShift

/-! ### Non-vacuity -/

section Examples

/-- Non-vacuity of `tendsto_of_subgradient_of_tendsto_sub`: `ψₙ = (1 + 1/(n+1)) ‖·‖²/2` with
subgradients `gₙ = (1 + 1/(n+1)) x` at `x`, `aₙ = 0` and `ψ = ‖·‖²/2`; the conclusion is
`gₙ → x = ∇ψ(x)`, with `gₙ ≠ x` for `x ≠ 0`. -/
theorem tendsto_of_subgradient_of_tendsto_sub_example [FiniteDimensional ℝ E] (x : E) :
    Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
  have hc : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hc
  have hd : DifferentiableAt ℝ (fun x : E => ‖x‖ ^ 2 / 2) x := by
    have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)).differentiableAt
    convert h2 using 1
    funext y
    ring
  have h := tendsto_of_subgradient_of_tendsto_sub (x := x) (a := fun _ => 0)
    (ψs := fun n y => (1 + 1 / ((n : ℝ) + 1)) * (‖y‖ ^ 2 / 2))
    (g := fun n => (1 + 1 / ((n : ℝ) + 1)) • x) hd
    (Eventually.of_forall fun y => by
      have := hc.mul_const (‖y‖ ^ 2 / 2)
      simpa using this)
    (Eventually.of_forall fun y => Eventually.of_forall fun n => by
      have hpos : 0 ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
      have e := norm_sub_sq_real y x
      rw [inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      rw [real_inner_comm] at e
      nlinarith [mul_nonneg hpos (sq_nonneg ‖y - x‖)])
  rwa [gradient_halfSqNorm] at h

/-- Non-vacuity of `ae_tendsto_gradient_of_tendsto_plan` (Remark 2.9) with plans that are not
constant: `Q` uniform on `[0, 1]` (condition (3) with `S = [0, 1]`), `ψₙ(x) = x²/2 + x/(n+1)`
on `D = ℝ`, `πₙ = (Id, Id + 1/(n+1))_# Q` (concentrated on the graph of `∂ψₙ = ∇ψₙ`),
`ψ = x²/2` and `π = (Id, Id)_# Q`. The conclusion is `∇ψₙ(x) = x + 1/(n+1) → x` for almost
every `x`. -/
theorem ae_tendsto_gradient_example :
    ∀ᵐ x ∂uniformIcc01, Tendsto (fun n : ℕ =>
      gradient (fun y : ℝ => ‖y‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * y) x) atTop (𝓝 x) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have hsm : ∀ n, Measurable fun x : ℝ => (x, x + s n) := fun n => by fun_prop
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∀ n (x : ℝ), x + s n ∈ subdiffOn univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + s n * y) x := by
    intro n x
    refine ⟨mem_univ x, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - x)]
  have hconv : ∀ n, ConvexOn ℝ univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + s n * y) := fun n =>
    (convexOn_halfSqNorm univ convex_univ).add
      ((convexOn_id convex_univ).smul (by positivity : (0 : ℝ) ≤ s n))
  have hlim := tendsto_shiftDiagPlan uniformIcc01 (s := s)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ae_tendsto_gradient_of_tendsto_plan volume posDensityOnConvex_uniformIcc01
    (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hlim
    (by
      show (uniformIcc01.map (fun x : ℝ => (x, x))).map Prod.fst = uniformIcc01
      rw [Measure.map_map measurable_fst hdm]
      exact Measure.map_id)
    (by
      show ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x))), _
      have hae : ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x))), p.2 = p.1 :=
        (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)).2
          (Eventually.of_forall fun x => rfl)
      filter_upwards [hae] with p hp
      rw [gradient_halfSqNorm, hp])
    (D := fun _ => univ) hconv
    (fun n => by
      show ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x + s n))), _
      have hae : ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x + s n))), p.2 = p.1 + s n :=
        (ae_map_iff (hsm n).aemeasurable (measurableSet_eq_fun measurable_snd
          (by fun_prop))).2 (Eventually.of_forall fun x => rfl)
      filter_upwards [hae] with p hp
      rw [hp]
      exact hsub n p.1)
    (fun n => Eventually.of_forall fun x => by
      have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)).differentiableAt
      have h3 := h2.add ((differentiableAt_id (x := x)).const_mul (s n))
      convert h3 using 1
      funext y
      simp only [Pi.add_apply, id]
      ring)
  filter_upwards [h] with x hx
  rwa [gradient_halfSqNorm] at hx

/-- Non-vacuity of `exists_tendsto_sub_of_tendsto_quadTransportCost` (Theorem 2.8 under `W₂`
convergence): `Qₙ = Pₙ = Q = P` uniform on `[0, 1]`, so that `W₂(Qₙ, Q) = W₂(Pₙ, P) = 0`; the
diagonal plan is the unique optimal plan (`eq_map_diag_of_isQuadOptimalPlan`, proved), the plan
stability hypothesis holds, and `ψₙ = x²/2 + n` (centring constants needed), `ψ = x²/2`. -/
theorem exists_tendsto_sub_of_tendsto_quadTransportCost_example :
    ∃ a : ℕ → ℝ, ∀ x ∈ interior (Icc (0 : ℝ) 1), (∀ᶠ _n : ℕ in atTop, x ∈ (univ : Set ℝ)) ∧
      Tendsto (fun n => (‖x‖ ^ 2 / 2 + n) - a n) atTop (𝓝 (‖x‖ ^ 2 / 2)) := by
  have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  let π : ProbabilityMeasure (ℝ × ℝ) :=
    ⟨uniformIcc01.map (fun x => (x, x)), inferInstance⟩
  have hdiagae : ∀ᵐ p ∂(π : Measure (ℝ × ℝ)), p.2 = p.1 := by
    show ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x))), p.2 = p.1
    rw [ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)]
    exact Eventually.of_forall fun x => rfl
  have hzero : Tendsto (fun _ : ℕ => quadTransportCost uniformIcc01 uniformIcc01) atTop
      (𝓝 0) := by
    rw [quadTransportCost_self]
    exact tendsto_const_nhds
  refine exists_tendsto_sub_of_tendsto_quadTransportCost volume posDensityOnConvex_uniformIcc01
    (P := uniformIcc01) (Qs := fun _ => uniformIcc01) (Ps := fun _ => uniformIcc01)
    (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) (π := π)
    (πs := fun _ => π) (fun _ _ _ _ _ => tendsto_const_nhds) hzero hzero
    (fun _ => isQuadOptimalPlan_map_diag _) (isQuadOptimalPlan_map_diag _)
    (fun π' h => eq_map_diag_of_isQuadOptimalPlan h) ?_ (D := fun _ => univ)
    (ψs := fun n x => ‖x‖ ^ 2 / 2 + n)
    (fun _ => (convexOn_halfSqNorm univ convex_univ).add_const _) ?_
  · filter_upwards [hdiagae] with p hp
    rw [gradient_halfSqNorm]
    exact hp
  · intro n
    filter_upwards [hdiagae] with p hp
    rw [subdiffOn_univ_halfSqNorm_add, mem_singleton_iff]
    exact hp

/-- Non-vacuity of `exists_tendsto_sub_of_tendsto_quadTransportCost` (Theorem 2.8 under `W₂`
convergence) and of `ae_tendsto_gradient_of_tendsto_quadTransportCost` (Remark 2.9 under `W₂`
convergence) with plans that are not constant: `Qₙ = Q = P` uniform on `[0, 1]`, `Pₙ = Q`
translated by `sₙ = 1/(n+1)`, so `W₂²(Pₙ, P) ≤ sₙ² → 0`; the plans `πₙ = (Id, Id + sₙ)_# Q` are
optimal (`isQuadOptimalPlan_shiftPlan`, by `∫ |x − y|² dπ ≥ (∫ (y − x) dπ)² = sₙ²` for every
coupling), the diagonal plan is the unique optimal plan from `Q` to itself, and the plan
stability hypothesis holds (`tendsto_shiftPlan`). The potentials are
`ψₙ(x) = x²/2 + sₙ x` and `ψ = x²/2`; the conclusions are `ψₙ − aₙ → ψ` on `(0, 1)` and
`∇ψₙ(x) = x + sₙ → x` almost everywhere. -/
theorem tendsto_quadTransportCost_shift_example :
    (∃ a : ℕ → ℝ, ∀ x ∈ interior (Icc (0 : ℝ) 1), (∀ᶠ _n : ℕ in atTop, x ∈ (univ : Set ℝ)) ∧
      Tendsto (fun n : ℕ => (‖x‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * x) - a n) atTop
        (𝓝 (‖x‖ ^ 2 / 2))) ∧
    ∀ᵐ x ∂uniformIcc01, Tendsto (fun n : ℕ =>
      gradient (fun y : ℝ => ‖y‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * y) x) atTop (𝓝 x) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Q : Measure ℝ := uniformIcc01 with hQdef
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∀ n (x : ℝ), x + s n ∈ subdiffOn univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + s n * y) x := by
    intro n x
    refine ⟨mem_univ x, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - x)]
  have hconv : ∀ n, ConvexOn ℝ univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + s n * y) := fun n =>
    (convexOn_halfSqNorm univ convex_univ).add
      ((convexOn_id convex_univ).smul (by positivity : (0 : ℝ) ≤ s n))
  have hstab : QuadPlanStabilityAt (fun _ => Q) (fun n => Q.map fun x => x + s n) Q Q
      (fun n => shiftPlan Q 0 (s n)) (diagPlan Q) := fun _ _ _ _ _ =>
    tendsto_shiftPlan Q tendsto_const_nhds hs
  have hQs : Tendsto (fun _ : ℕ => quadTransportCost Q Q) atTop (𝓝 0) := by
    rw [quadTransportCost_self]
    exact tendsto_const_nhds
  have hPs : Tendsto (fun n => quadTransportCost (Q.map fun x => x + s n) Q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_enorm_sq_zero hs) (fun _ => bot_le) fun n => ?_
    have h := quadTransportCost_map_add_le Q (s n) 0
    rwa [map_add_zero, sub_zero] at h
  have hopt : ∀ n, IsQuadOptimalPlan (shiftPlan Q 0 (s n) : Measure (ℝ × ℝ)) Q
      (Q.map fun x => x + s n) := fun n => by
    have h := isQuadOptimalPlan_shiftPlan Q integrable_id_uniformIcc01 0 (s n)
    rwa [map_add_zero] at h
  have hπ : IsQuadOptimalPlan (diagPlan Q : Measure (ℝ × ℝ)) Q Q := isQuadOptimalPlan_map_diag Q
  have huniq : ∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' Q Q → π' = diagPlan Q :=
    fun π' h => eq_map_diag_of_isQuadOptimalPlan h
  have hgrad : ∀ᵐ p ∂(diagPlan Q : Measure (ℝ × ℝ)),
      p.2 = gradient (fun x : ℝ => ‖x‖ ^ 2 / 2) p.1 := by
    have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
    show ∀ᵐ p ∂(Q.map (fun x : ℝ => (x, x))), _
    have hae : ∀ᵐ p ∂(Q.map (fun x : ℝ => (x, x))), p.2 = p.1 :=
      (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)).2
        (Eventually.of_forall fun x => rfl)
    filter_upwards [hae] with p hp
    rw [gradient_halfSqNorm, hp]
  have hπs : ∀ n, ∀ᵐ p ∂(shiftPlan Q 0 (s n) : Measure (ℝ × ℝ)),
      p.2 ∈ subdiffOn univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + s n * y) p.1 := fun n => by
    show ∀ᵐ p ∂(Q.map (fun x : ℝ => (x + 0, x + s n))), _
    have hae : ∀ᵐ p ∂(Q.map (fun x : ℝ => (x + 0, x + s n))), p.2 = p.1 + s n :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_snd (by fun_prop))).2
        (Eventually.of_forall fun x => by simp)
    filter_upwards [hae] with p hp
    rw [hp]
    exact hsub n p.1
  refine ⟨exists_tendsto_sub_of_tendsto_quadTransportCost volume posDensityOnConvex_uniformIcc01
    (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hstab hQs
    hPs hopt hπ huniq hgrad (D := fun _ => univ) hconv hπs, ?_⟩
  have h := ae_tendsto_gradient_of_tendsto_quadTransportCost volume
    posDensityOnConvex_uniformIcc01 (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hstab hQs hPs hopt hπ huniq hgrad
    (D := fun _ => univ) hconv hπs
    (fun n => Eventually.of_forall fun x => by
      have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)).differentiableAt
      have h3 := h2.add ((differentiableAt_id (x := x)).const_mul (s n))
      convert h3 using 1
      funext y
      simp only [Pi.add_apply, id]
      ring)
  filter_upwards [h] with x hx
  rwa [gradient_halfSqNorm] at hx

end Examples

end EmpiricalProcess.DelBarrioLoubes
