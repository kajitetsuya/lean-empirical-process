/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesStabilityCLT

/-!
# Stability of optimal plans for the quadratic cost

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use in the proof of Theorem 2.8 (p. 935,
"it is easy to see") that `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, optimality of `πₙ` from `Qₙ` to `Pₙ`
and uniqueness of the optimal plan `π` from `Q` to `P` give the weak convergence `πₙ → π`. This
is the stability of optimal plans (C. Villani, *Optimal Transport: Old and New*, Springer, 2009,
Theorem 5.20, p. 77, with Theorem 6.9, p. 96). This file proves it for Borel probability measures
on a finite-dimensional real inner product space `E`, in the form `QuadPlanStabilityAt` used by
the library, so that the stability hypothesis can be dropped from the `W₂` forms of Theorem 2.8,
Remark 2.9 and of the derivation of `hstab`.

## Main declarations

* `quadPlanNorm` — the `L²` displacement norm `(∫ ‖x − y‖² dπ)^{1/2}` of a plan, with
  `quadPlanCost_eq_quadPlanNorm_sq`.
* `exists_isCoupling_quadPlanNorm_le_add` — **gluing**: couplings of `(μ, ρ)` and `(ρ, ν)` give a
  coupling of `(μ, ν)` whose displacement norm is at most the sum (so `W₂` satisfies the triangle
  inequality).
* `tendsto_of_isCoupling_tendsto_quadPlanCost` — couplings with vanishing quadratic cost force
  weak convergence of the marginals (`W₂` convergence implies weak convergence).
* `isTightMeasureSet_range_of_tendsto` — a weakly convergent sequence is tight.
* `quadPlanCost_le_liminf_of_tendsto` — lower semicontinuity of the quadratic cost under weak
  convergence of plans.
* `tendsto_of_isQuadOptimalPlan_of_tendsto_quadTransportCost`, `quadPlanStabilityAt` —
  **stability of optimal plans**; `quadPlanStability` — the cited hypothesis
  `QuadPlanStability E` holds.
* `exists_tendsto_sub_of_tendsto_quadTransportCost'`,
  `ae_tendsto_gradient_of_tendsto_quadTransportCost'`,
  `tendsto_avg_integral_incr_of_tendsto_quadTransportCost'` — Theorem 2.8, Remark 2.9 and the
  derivation of `hstab` under `W₂` convergence without the plan stability hypothesis. Remark 2.9
  without the differentiability hypothesis as well is
  `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn`
  (`EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence`).
* Non-vacuity: `quadPlanStabilityAt_shift_example`, `tendsto_quadTransportCost_shift_example'`,
  `tendsto_avg_integral_incr_quadMean_tendsto_quadTransportCost'` (every antecedent discharged,
  with plans that are not constant).

## Method

Let `γₙ` be couplings of `(Qₙ, Q)` with `∫ ‖x − y‖² dγₙ → 0` (from `W₂(Qₙ, Q) → 0`), and similarly
for `(Pₙ, P)`. Then `Qₙ → Q` and `Pₙ → P` weakly (for closed `F` and `δ > 0`,
`Qₙ(F) ≤ Q(F^δ) + δ⁻² ∫ ‖x − y‖² dγₙ`), so both marginal sequences are tight and hence so is
`(πₙ)`; by Prokhorov's theorem every subsequence has a weakly convergent further subsequence, with
limit `π'`. Continuity of the projections and uniqueness of weak limits make `π'` a coupling of
`(Q, P)`. Gluing `γₙ`, `π` and the reverse of the `P`-side coupling gives a coupling of
`(Qₙ, Pₙ)`, so by optimality `‖x − y‖_{L²(πₙ)} ≤ ‖x − y‖_{L²(γₙ)} + ‖x − y‖_{L²(π)} + o(1)`,
whence `lim sup ∫ ‖x − y‖² dπₙ ≤ ∫ ‖x − y‖² dπ`. Lower semicontinuity gives
`∫ ‖x − y‖² dπ' ≤ ∫ ‖x − y‖² dπ = W₂²(Q, P)`, so `π'` is optimal and equals `π` by uniqueness.
Gluing uses the disintegration of a coupling (conditional kernels on a standard Borel space).

## Deviations and scope

* No moment assumption is used: the theorem holds for arbitrary Borel probability measures with
  `W₂(Qₙ, Q) → 0` and `W₂(Pₙ, P) → 0`, which is more general than `QuadPlanStability` (stated
  under finite second moments). Villani's Theorem 5.20 assumes `∫ cₖ dπₖ < ∞` and, for the
  optimality of the limit, `lim inf ∫ cₖ dπₖ < ∞`; here, if `W₂(Q, P) = ∞`, every coupling of
  `(Q, P)` is optimal and the argument still applies. The marginals in `QuadPlanStabilityAt`
  are probability measures automatically, being the marginals of the probability measures `πₙ`
  and `π`.
* Only the quadratic cost on a finite-dimensional space is treated; Villani's theorem allows
  general continuous costs on Polish spaces.
* In the `W₂` forms of Theorem 2.8 and Remark 2.9 here, the concentration of `πₙ` on the graph
  of `∂ψₙ`, the form `π = (Id, ∇ψ)_# Q` and the uniqueness of `π` are hypotheses. For
  Theorem 2.8 they are discharged in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT`
  (`exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier`), using Brenier's theorem from
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`; for Remark 2.9 in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`
  (`exists_ae_tendsto_gradient_of_tendsto_quadTransportCost`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `L²` displacement norm `(∫ ‖x − y‖² dπ)^{1/2}` of a plan `π`. -/
noncomputable def quadPlanNorm (π : Measure (E × E)) : ℝ≥0∞ :=
  eLpNorm (fun p : E × E => p.1 - p.2) 2 π

/-- The displacement norm is the square root of the quadratic cost:
`quadPlanNorm π = (quadPlanCost π)^{1/2}`. -/
theorem quadPlanNorm_eq_rpow (π : Measure (E × E)) :
    quadPlanNorm π = quadPlanCost π ^ (1 / 2 : ℝ) := by
  rw [quadPlanNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (by fun_prop), quadPlanCost]
  norm_num

/-- The quadratic cost is the square of the displacement norm. -/
theorem quadPlanCost_eq_quadPlanNorm_sq (π : Measure (E × E)) :
    quadPlanCost π = quadPlanNorm π ^ 2 := by
  rw [quadPlanNorm_eq_rpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Swapping the coordinates of a coupling of `Q` and `P` gives a coupling of `P` and `Q`. -/
theorem IsCoupling.map_swap {π : Measure (E × E)} {Q P : Measure E} (h : IsCoupling π Q P) :
    IsCoupling (π.map Prod.swap) P Q :=
  ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact h.map_snd,
    by rw [Measure.map_map measurable_snd measurable_swap]; exact h.map_fst⟩

/-- The displacement norm is invariant under swapping the coordinates of the plan. -/
theorem quadPlanNorm_map_swap (π : Measure (E × E)) :
    quadPlanNorm (π.map Prod.swap) = quadPlanNorm π := by
  rw [quadPlanNorm, eLpNorm_map_measure (by fun_prop) (by fun_prop), quadPlanNorm,
    ← eLpNorm_neg]
  congr 1
  ext p
  simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A coupling whose first marginal is a probability measure is a probability measure. -/
theorem IsCoupling.isProbabilityMeasure_of_fst {π : Measure (E × E)} {Q P : Measure E}
    [IsProbabilityMeasure Q] (h : IsCoupling π Q P) : IsProbabilityMeasure π := by
  constructor
  have := congrArg (fun m : Measure E => m univ) h.map_fst
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
  rw [this]
  exact measure_univ

/-- **Gluing.** If `γ₁` couples `μ` and `ρ`, and `γ₂` couples `ρ` and `ν`, then some coupling
`γ` of `μ` and `ν` satisfies `‖x − y‖_{L²(γ)} ≤ ‖x − z‖_{L²(γ₁)} + ‖z − y‖_{L²(γ₂)}`. The
coupling is obtained by disintegrating `γ₁` along `ρ` and composing with `γ₂`. -/
theorem exists_isCoupling_quadPlanNorm_le_add {μ ρ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {γ₁ γ₂ : Measure (E × E)} (h₁ : IsCoupling γ₁ μ ρ)
    (h₂ : IsCoupling γ₂ ρ ν) :
    ∃ γ, IsCoupling γ μ ν ∧ quadPlanNorm γ ≤ quadPlanNorm γ₁ + quadPlanNorm γ₂ := by
  have : IsProbabilityMeasure γ₁ := h₁.isProbabilityMeasure_of_fst
  have : IsProbabilityMeasure γ₂ := h₂.isProbabilityMeasure_of_fst
  set γ₁' : Measure (E × E) := γ₁.map Prod.swap with hγ₁'
  have h₁' : IsCoupling γ₁' ρ μ := h₁.map_swap
  set κ : Kernel E E := γ₁'.condKernel
  have hdis : ρ ⊗ₘ κ = γ₁' := by
    have h := Measure.disintegrate γ₁' γ₁'.condKernel
    rwa [Measure.fst, h₁'.map_fst] at h
  set Γ : Measure ((E × E) × E) := γ₂ ⊗ₘ (κ.comap Prod.fst measurable_fst) with hΓ
  have hΓfst : Γ.map Prod.fst = γ₂ := Measure.fst_compProd _ _
  have hg : Measurable fun t : (E × E) × E => (t.1.1, t.2) := by fun_prop
  have hΓzx : Γ.map (fun t : (E × E) × E => (t.1.1, t.2)) = γ₁' := by
    rw [← hdis]
    ext s hs
    rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs), Measure.compProd_apply hs,
      ← h₂.map_fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
    rfl
  refine ⟨Γ.map fun t => (t.2, t.1.2), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst (by fun_prop)]
    have : (Prod.fst ∘ fun t : (E × E) × E => (t.2, t.1.2)) =
        Prod.snd ∘ fun t : (E × E) × E => (t.1.1, t.2) := rfl
    rw [this, ← Measure.map_map measurable_snd hg, hΓzx, h₁'.map_snd]
  · rw [Measure.map_map measurable_snd (by fun_prop)]
    have : (Prod.snd ∘ fun t : (E × E) × E => (t.2, t.1.2)) = Prod.snd ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_snd measurable_fst, hΓfst, h₂.map_snd]
  · rw [quadPlanNorm, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    have hsplit : ((fun p : E × E => p.1 - p.2) ∘ fun t : (E × E) × E => (t.2, t.1.2)) =
        (fun t : (E × E) × E => t.2 - t.1.1) + fun t => t.1.1 - t.1.2 := by
      ext t; simp
    rw [hsplit]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · have e1 : eLpNorm (fun t : (E × E) × E => t.2 - t.1.1) 2 Γ =
          eLpNorm (fun q : E × E => q.2 - q.1) 2 γ₁' := by
        rw [← hΓzx, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
        rfl
      rw [e1, hγ₁', eLpNorm_map_measure (by fun_prop) (by fun_prop)]
      rfl
    · rw [← hΓfst, quadPlanNorm, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
      rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `W₂²(μₙ, μ) → 0`, then there are measures `γₙ` that are couplings of `μₙ` and `μ` for
all large `n` and whose quadratic costs tend to `0`. -/
theorem exists_isCoupling_tendsto_quadPlanCost {μs : ℕ → Measure E} {μ : Measure E}
    (h : Tendsto (fun n => quadTransportCost (μs n) μ) atTop (𝓝 0)) :
    ∃ γ : ℕ → Measure (E × E), (∀ᶠ n in atTop, IsCoupling (γ n) (μs n) μ) ∧
      Tendsto (fun n => quadPlanCost (γ n)) atTop (𝓝 0) := by
  classical
  let A : ℕ → Prop := fun n => ∃ γ, IsCoupling γ (μs n) μ ∧
    quadPlanCost γ < quadTransportCost (μs n) μ + (n : ℝ≥0∞)⁻¹
  have hfin : ∀ᶠ n in atTop, quadTransportCost (μs n) μ < ⊤ :=
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hA : ∀ᶠ n in atTop, A n := by
    filter_upwards [hfin] with n hn
    have hlt : quadTransportCost (μs n) μ < quadTransportCost (μs n) μ + (n : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hn.ne (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    unfold quadTransportCost at hlt
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hc, hγ⟩ := iInf_lt_iff.1 hγ
    exact ⟨γ, hc, hγ⟩
  refine ⟨fun n => if hn : A n then hn.choose else 0, ?_, ?_⟩
  · filter_upwards [hA] with n hn
    simp only [hn, dite_true]
    exact hn.choose_spec.1
  · have hlim : Tendsto (fun n : ℕ => quadTransportCost (μs n) μ + (n : ℝ≥0∞)⁻¹) atTop
        (𝓝 0) := by
      simpa using h.add ENNReal.tendsto_inv_nat_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hA] with n hn
    simp only [hn, dite_true]
    exact hn.choose_spec.2.le

/-- For a coupling `γ` of `ν` and `μ` and `δ > 0`,
`ν(F) ≤ μ(F^δ) + δ⁻² ∫ ‖x − y‖² dγ`, where `F^δ` is the closed `δ`-thickening of `F`. -/
theorem measure_le_cthickening_add_quadPlanCost_div {ν μ : Measure E} {γ : Measure (E × E)}
    (h : IsCoupling γ ν μ) {F : Set E} (hF : MeasurableSet F) {δ : ℝ} (hδ : 0 < δ) :
    ν F ≤ μ (cthickening δ F) + quadPlanCost γ / ENNReal.ofReal δ ^ 2 := by
  have hε0 : ENNReal.ofReal δ ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hδ).ne'
  have hεt : ENNReal.ofReal δ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsub : Prod.fst ⁻¹' F ⊆ Prod.snd ⁻¹' cthickening δ F ∪
      {p : E × E | ENNReal.ofReal δ ^ 2 ≤ ‖p.1 - p.2‖ₑ ^ 2} := by
    intro p hp
    by_cases h2 : p.2 ∈ cthickening δ F
    · exact Or.inl h2
    · right
      rw [mem_cthickening_iff, not_le] at h2
      have h3 := h2.trans_le (infEDist_le_edist_of_mem hp)
      rw [edist_eq_enorm_sub, enorm_sub_rev] at h3
      show ENNReal.ofReal δ ^ 2 ≤ ‖p.1 - p.2‖ₑ ^ 2
      gcongr
  calc ν F = γ (Prod.fst ⁻¹' F) := by rw [← h.map_fst, Measure.map_apply measurable_fst hF]
    _ ≤ γ (Prod.snd ⁻¹' cthickening δ F) +
        γ {p : E × E | ENNReal.ofReal δ ^ 2 ≤ ‖p.1 - p.2‖ₑ ^ 2} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ μ (cthickening δ F) + quadPlanCost γ / ENNReal.ofReal δ ^ 2 := by
      refine add_le_add (le_of_eq ?_) ?_
      · rw [← h.map_snd, Measure.map_apply measurable_snd isClosed_cthickening.measurableSet]
      · rw [ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl hεt), mul_comm]
        exact mul_meas_ge_le_lintegral₀
          ((measurable_fst.sub measurable_snd).eNorm.pow_const 2).aemeasurable _

/-- `W₂` convergence implies weak convergence: if couplings `γₙ` of `μₙ` and `μ` have
`∫ ‖x − y‖² dγₙ → 0`, then `μₙ → μ` weakly. -/
theorem tendsto_of_isCoupling_tendsto_quadPlanCost {μs : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} {γ : ℕ → Measure (E × E)}
    (hγ : ∀ᶠ n in atTop, IsCoupling (γ n) (μs n) μ)
    (hc : Tendsto (fun n => quadPlanCost (γ n)) atTop (𝓝 0)) : Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  have hδ : ∀ δ : ℝ, 0 < δ → limsup (fun n => (μs n : Measure E) F) atTop ≤
      (μ : Measure E) (cthickening δ F) := by
    intro δ hδ
    have hε0 : ENNReal.ofReal δ ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hδ).ne'
    have hlim : Tendsto (fun n => (μ : Measure E) (cthickening δ F) +
        quadPlanCost (γ n) / ENNReal.ofReal δ ^ 2) atTop
        (𝓝 ((μ : Measure E) (cthickening δ F))) := by
      have := (tendsto_const_nhds (x := (μ : Measure E) (cthickening δ F))).add
        (ENNReal.Tendsto.div_const hc (Or.inr hε0))
      simpa using this
    calc limsup (fun n => (μs n : Measure E) F) atTop
        ≤ limsup (fun n => (μ : Measure E) (cthickening δ F) +
          quadPlanCost (γ n) / ENNReal.ofReal δ ^ 2) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [hγ] with n hn
          exact measure_le_cthickening_add_quadPlanCost_div hn hF.measurableSet hδ
      _ = _ := hlim.limsup_eq
  have hcl := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure E))
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  exact ge_of_tendsto (hcl.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ hδ' => hδ δ hδ')

/-- A weakly convergent sequence of probability measures on `E` is tight. -/
theorem isTightMeasureSet_range_of_tendsto {μs : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μs n : Measure E)) := by
  have hK := h.isCompact_insert_range
  have hcl : IsCompact (closure (range μs)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hK.isClosed)
  refine (isTightMeasureSet_of_isCompact_closure hcl).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μs n, ⟨n, rfl⟩, rfl⟩

/-- Lower semicontinuity of the quadratic cost under weak convergence of plans. -/
theorem quadPlanCost_le_liminf_of_tendsto {πs : ℕ → ProbabilityMeasure (E × E)}
    {π : ProbabilityMeasure (E × E)} (h : Tendsto πs atTop (𝓝 π)) :
    quadPlanCost (π : Measure (E × E)) ≤
      liminf (fun n => quadPlanCost (πs n : Measure (E × E))) atTop := by
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (π : Measure (E × E))) (μs := fun n => (πs n : Measure (E × E)))
    (f := fun p : E × E => ‖p.1 - p.2‖ ^ 2) (by fun_prop)
    (fun p => by simp only [Pi.zero_apply]; positivity)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG)
  have he : ∀ p : E × E, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) = ‖p.1 - p.2‖ₑ ^ 2 := fun p => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [he, quadPlanCost] using key

/-- **Stability of optimal plans for the quadratic cost**, probability-measure form. -/
theorem tendsto_of_isQuadOptimalPlan_of_tendsto_quadTransportCost
    {Qs Ps : ℕ → ProbabilityMeasure E} {Q P : ProbabilityMeasure E}
    {πs : ℕ → ProbabilityMeasure (E × E)} {π : ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n : Measure E) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n : Measure E) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n : Measure (E × E)) (Qs n) (Ps n))
    (hπ : IsQuadOptimalPlan (π : Measure (E × E)) Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π) :
    Tendsto πs atTop (𝓝 π) := by
  obtain ⟨γQ, hγQ, hcQ⟩ := exists_isCoupling_tendsto_quadPlanCost hQs
  obtain ⟨γP, hγP, hcP⟩ := exists_isCoupling_tendsto_quadPlanCost hPs
  have hQw := tendsto_of_isCoupling_tendsto_quadPlanCost hγQ hcQ
  have hPw := tendsto_of_isCoupling_tendsto_quadPlanCost hγP hcP
  have htight : IsTightMeasureSet (range fun n => (πs n : Measure (E × E))) := by
    refine IsTightMeasureSet.prodMk ((isTightMeasureSet_range_of_tendsto hQw).subset ?_)
      ((isTightMeasureSet_range_of_tendsto hPw).subset ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hopt n).1.map_fst.symm⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hopt n).1.map_snd.symm⟩
  have hcomp : IsCompact (closure (range πs)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hub : ∀ᶠ n in atTop, quadPlanCost (πs n : Measure (E × E)) ≤
      (quadPlanNorm (γQ n) + quadPlanNorm (π : Measure (E × E)) + quadPlanNorm (γP n)) ^ 2 := by
    filter_upwards [hγQ, hγP] with n hQn hPn
    obtain ⟨γ₁, hγ₁, hN₁⟩ := exists_isCoupling_quadPlanNorm_le_add hQn hπ.1
    obtain ⟨γ₂, hγ₂, hN₂⟩ := exists_isCoupling_quadPlanNorm_le_add hγ₁ hPn.map_swap
    rw [quadPlanNorm_map_swap] at hN₂
    calc quadPlanCost (πs n : Measure (E × E))
        = quadTransportCost (Qs n : Measure E) (Ps n) := (hopt n).2
      _ ≤ quadPlanCost γ₂ := iInf₂_le (f := fun π (_ : IsCoupling π (Qs n : Measure E)
          (Ps n)) => quadPlanCost π) γ₂ hγ₂
      _ = quadPlanNorm γ₂ ^ 2 := quadPlanCost_eq_quadPlanNorm_sq _
      _ ≤ _ := by
          gcongr
          exact hN₂.trans (add_le_add_left hN₁ _)
  have hN0 : ∀ {γ : ℕ → Measure (E × E)}, Tendsto (fun n => quadPlanCost (γ n)) atTop (𝓝 0) →
      Tendsto (fun n => quadPlanNorm (γ n)) atTop (𝓝 0) := by
    intro γ hc
    have h0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    simp_rw [quadPlanNorm_eq_rpow]
    rw [← h0]
    exact ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hc
  have hRHS : Tendsto (fun n => (quadPlanNorm (γQ n) + quadPlanNorm (π : Measure (E × E)) +
      quadPlanNorm (γP n)) ^ 2) atTop (𝓝 (quadPlanCost (π : Measure (E × E)))) := by
    rw [quadPlanCost_eq_quadPlanNorm_sq]
    have := ((hN0 hcQ).add (tendsto_const_nhds (x := quadPlanNorm (π : Measure (E × E))))).add
      (hN0 hcP)
    simp only [zero_add, add_zero] at this
    exact ((ENNReal.continuous_pow 2).tendsto _).comp this
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨π', -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun k => πs (ns k))
    (fun k => subset_closure ⟨ns k, rfl⟩)
  refine ⟨φ, ?_⟩
  have hm : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hmarg : ∀ {f : E × E → E} (hf : Continuous f) {R : ProbabilityMeasure E}
      {Rs : ℕ → ProbabilityMeasure E}, Tendsto Rs atTop (𝓝 R) →
      (∀ n, (πs n : Measure (E × E)).map f = Rs n) → (π' : Measure (E × E)).map f = R := by
    intro f hf R Rs hR hRs
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hf
    have heq : (fun k => (((fun k => πs (ns k)) ∘ φ) k).map f) =
        fun k => Rs (ns (φ k)) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      simp [hRs]
    rw [heq] at h1
    rw [← tendsto_nhds_unique h1 (hR.comp hm)]
    simp
  have hcoup : IsCoupling (π' : Measure (E × E)) Q P :=
    ⟨hmarg continuous_fst hQw fun n => (hopt n).1.map_fst,
      hmarg continuous_snd hPw fun n => (hopt n).1.map_snd⟩
  have hle : quadPlanCost (π' : Measure (E × E)) ≤ quadPlanCost (π : Measure (E × E)) := by
    calc quadPlanCost (π' : Measure (E × E))
        ≤ liminf (fun k => quadPlanCost (πs (ns (φ k)) : Measure (E × E))) atTop :=
          quadPlanCost_le_liminf_of_tendsto hlim
      _ ≤ liminf (fun k => (quadPlanNorm (γQ (ns (φ k))) + quadPlanNorm (π : Measure (E × E)) +
          quadPlanNorm (γP (ns (φ k)))) ^ 2) atTop := liminf_le_liminf (hm.eventually hub)
      _ = _ := (hRHS.comp hm).liminf_eq
  have hopt' : IsQuadOptimalPlan (π' : Measure (E × E)) Q P := by
    refine ⟨hcoup, le_antisymm (hle.trans hπ.2.le) ?_⟩
    exact iInf₂_le (f := fun π (_ : IsCoupling π (Q : Measure E) P) => quadPlanCost π) _ hcoup
  have : π' = π := ProbabilityMeasure.toMeasure_injective (huniq _ hopt')
  rw [← this]
  exact hlim

/-- **Stability of optimal plans for the quadratic cost** (instance form; C. Villani,
*Optimal Transport: Old and New*, Theorem 5.20 with Theorem 6.9), proved: if `W₂(Qₙ, Q) → 0`,
`W₂(Pₙ, P) → 0`, `πₙ` is an optimal plan from `Qₙ` to `Pₙ` and `π` is the unique optimal plan
from `Q` to `P`, then `πₙ → π` weakly. No moment assumption is needed. -/
theorem quadPlanStabilityAt {Qs Ps : ℕ → Measure E} {Q P : Measure E}
    {πs : ℕ → ProbabilityMeasure (E × E)} {π : ProbabilityMeasure (E × E)} :
    QuadPlanStabilityAt Qs Ps Q P πs π := by
  intro hQs hPs hopt hπ huniq
  obtain rfl : Qs = fun n => (((πs n).map Prod.fst : ProbabilityMeasure E) : Measure E) :=
    funext fun n => (hopt n).1.map_fst.symm
  obtain rfl : Ps = fun n => (((πs n).map Prod.snd : ProbabilityMeasure E) : Measure E) :=
    funext fun n => (hopt n).1.map_snd.symm
  obtain rfl : Q = ((π.map Prod.fst : ProbabilityMeasure E) : Measure E) := hπ.1.map_fst.symm
  obtain rfl : P = ((π.map Prod.snd : ProbabilityMeasure E) : Measure E) := hπ.1.map_snd.symm
  exact tendsto_of_isQuadOptimalPlan_of_tendsto_quadTransportCost hQs hPs hopt hπ huniq

variable (E) in
/-- The cited hypothesis `QuadPlanStability E` holds for every finite-dimensional real inner
product space `E`. -/
theorem quadPlanStability : QuadPlanStability E :=
  fun _ _ _ _ _ _ _ _ _ _ => quadPlanStabilityAt

/-! ### Theorem 2.8 and Remark 2.9 under `W₂` convergence without the stability hypothesis -/

/-- **Theorem 2.8** (p. 935) under `W₂` convergence, as
`exists_tendsto_sub_of_tendsto_quadTransportCost` with the plan stability hypothesis
discharged by `quadPlanStabilityAt`. The concentration of `πₙ` on the graph of `∂ψₙ`, the form
`π = (Id, ∇ψ)_# Q` and the uniqueness of `π` are hypotheses here; they are discharged in
`exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier`. -/
theorem exists_tendsto_sub_of_tendsto_quadTransportCost' (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S)
    {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) (hπ : IsQuadOptimalPlan π Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∃ a : ℕ → ℝ, ∀ x ∈ interior S, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) :=
  exists_tendsto_sub_of_tendsto_quadTransportCost μ hQ hψ quadPlanStabilityAt
    hQs hPs hopt hπ huniq hgrad hconv hπs

/-- **Remark 2.9** (p. 936) under `W₂` convergence, as
`ae_tendsto_gradient_of_tendsto_quadTransportCost` with the plan stability hypothesis
discharged by `quadPlanStabilityAt`. -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost' (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E}
    (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ)
    {π : ProbabilityMeasure (E × E)} {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) (hπ : IsQuadOptimalPlan π Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1)
    (hdiff : ∀ n, ∀ᵐ x ∂Q, DifferentiableAt ℝ (ψs n) x) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) :=
  ae_tendsto_gradient_of_tendsto_quadTransportCost μ hQ hψ quadPlanStabilityAt
    hQs hPs hopt hπ huniq hgrad hconv hπs hdiff

/-! ### `hstab` from Theorem 2.8 under `W₂` convergence without the stability hypothesis -/

section CLT

variable {Θ : Type*} [MeasurableSpace Θ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {a : Θ → E → ℝ} {θhat : ℕ → (ℕ → E) → Θ}
  {a₀ : E → ℝ}

/-- **`hstab` from Theorem 2.8 under `W₂` convergence**, as
`tendsto_avg_integral_incr_of_tendsto_quadTransportCost` with the plan stability hypothesis
removed from the path hypothesis (it is `quadPlanStabilityAt`). -/
theorem tendsto_avg_integral_incr_of_tendsto_quadTransportCost'
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (Finset.range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex ν (μ.map (X 0)) S) (hSb : Bornology.IsBounded S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {Q : Measure E} {π : ProbabilityMeasure (E × E)}
    (hπopt : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {Ps : Ω → ℕ → Measure E} {D : Ω → ℕ → Set E} {ψs : Ω → ℕ → E → ℝ}
    {πs : Ω → ℕ → ProbabilityMeasure (E × E)} {κ : ℝ} {L : ℝ≥0}
    (hpath : ∀ᵐ ω ∂μ,
      Tendsto (fun n => quadTransportCost (Ps ω n) (μ.map (X 0))) atTop (𝓝 0) ∧
      (∀ n, IsQuadOptimalPlan (πs ω n) (Ps ω n) Q) ∧
      (∀ n, ConvexOn ℝ (D ω n) (ψs ω n)) ∧
      (∀ n, ∀ᵐ p ∂(πs ω n : Measure (E × E)), p.2 ∈ subdiffOn (D ω n) (ψs ω n) p.1) ∧
      (∀ n, ∀ y ∈ interior S,
        pdiff a a₀ (θhat n (fun j => X j ω)) y = κ * (ψs ω n y - ψ y)) ∧
      ∀ n, LipschitzOnWith L (pdiff a a₀ (θhat n (fun j => X j ω))) (interior S)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0) := by
  refine tendsto_avg_integral_incr_of_tendsto_quadTransportCost hXm hX hident hθm hθd ham ha₀m
    haK ha₀K ν hP hSb hψ hπopt huniq hgrad (Ps := Ps) (D := D) (ψs := ψs) (πs := πs) (κ := κ)
    (L := L) ?_
  filter_upwards [hpath] with ω h
  exact ⟨quadPlanStabilityAt, h⟩

end CLT

/-! ### Non-vacuity -/

section Examples

open scoped RealInnerProductSpace

/-- **Non-vacuity of `quadPlanStabilityAt`** with plans that are not constant: `Qₙ = Q = P`
uniform on `[0, 1]` and `Pₙ = Q` translated by `sₙ = 1/(n+1)`, so `W₂²(Pₙ, P) ≤ sₙ² → 0`; the
plans `πₙ = (Id, Id + sₙ)_# Q` are optimal (`isQuadOptimalPlan_shiftPlan`) and the diagonal plan
is the unique optimal plan from `Q` to itself (`eq_map_diag_of_isQuadOptimalPlan`). Every
antecedent is discharged, and the conclusion is `πₙ → (Id, Id)_# Q` weakly. -/
theorem quadPlanStabilityAt_shift_example :
    Tendsto (fun n : ℕ => shiftPlan uniformIcc01 0 (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (diagPlan uniformIcc01)) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Q : Measure ℝ := uniformIcc01 with hQdef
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
  exact quadPlanStabilityAt (Qs := fun _ => Q) (Ps := fun n => Q.map fun x => x + s n) (Q := Q)
    (P := Q) hQs hPs hopt (isQuadOptimalPlan_map_diag Q)
    fun π' h => eq_map_diag_of_isQuadOptimalPlan h

/-- **Non-vacuity of `exists_tendsto_sub_of_tendsto_quadTransportCost'` and
`ae_tendsto_gradient_of_tendsto_quadTransportCost'`** (Theorem 2.8 and Remark 2.9 under `W₂`
convergence, no stability hypothesis), in the setting of `quadPlanStabilityAt_shift_example`:
the potentials are `ψₙ(x) = x²/2 + sₙ x` and `ψ = x²/2`; the conclusions are `ψₙ − aₙ → ψ` on
`(0, 1)` and `∇ψₙ(x) = x + sₙ → x` almost everywhere. -/
theorem tendsto_quadTransportCost_shift_example' :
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
  refine ⟨exists_tendsto_sub_of_tendsto_quadTransportCost' volume
    posDensityOnConvex_uniformIcc01 (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hQs hPs hopt hπ huniq hgrad
    (D := fun _ => univ) hconv hπs, ?_⟩
  have h := ae_tendsto_gradient_of_tendsto_quadTransportCost' volume
    posDensityOnConvex_uniformIcc01 (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hQs hPs hopt hπ huniq hgrad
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- **Non-vacuity of `tendsto_avg_integral_incr_of_tendsto_quadTransportCost'`** (`hstab`
through Theorem 2.8 under `W₂` convergence, no stability hypothesis): the quadratic functional
of the clamped observations, `X₀` uniform on `[0, 1]`, target `Q = P`; along almost every path,
with `sₙ = m̂ₙ − p`, the measures `Pₙ = P − sₙ` satisfy `W₂²(Pₙ, P) ≤ sₙ² → 0`, the plans
`πₙ = (Id − sₙ, Id)_# P` from `Pₙ` to `Q` are optimal and concentrated on the graphs of `∂ψₙ`,
`ψₙ(y) = y²/2 + sₙ y`, and the diagonal plan is the unique optimal plan from `P` to `Q`. -/
theorem tendsto_avg_integral_incr_quadMean_tendsto_quadTransportCost'
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = uniformIcc01) {α : ℝ}
    (hα : 0 ≤ α) (β : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, incr
      (fun (θ : Set.Icc (-1 : ℝ) 1) y => (2 * α * θ + β) * clampUnitIcc y)
      (fun y => (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc y)
      (quadMeanIccHat abs_clampUnitIcc_le) n i (fun j => X j ω) (X (n + i) ω) ∂μ) atTop
      (𝓝 0) := by
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β 0 abs_clampUnitIcc_le
  have hP : PosDensityOnConvex volume (μ.map (X 0)) (Set.Icc 0 1) := by
    rw [hlaw]; exact posDensityOnConvex_uniformIcc01
  set p := ∫ ω, clampUnitIcc (X 0 ω) ∂μ with hpdef
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∀ (c x : ℝ), x + c ∈ subdiffOn Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + c * y) x := by
    intro c x
    refine ⟨Set.mem_univ x, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - x)]
  have hπopt : IsQuadOptimalPlan (diagPlan uniformIcc01 : Measure (ℝ × ℝ)) (μ.map (X 0))
      uniformIcc01 := by
    rw [hlaw]; exact isQuadOptimalPlan_map_diag _
  have huniq : ∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' (μ.map (X 0)) uniformIcc01 →
      π' = diagPlan uniformIcc01 := by
    rw [hlaw]; exact fun π' h => eq_map_diag_of_isQuadOptimalPlan h
  refine tendsto_avg_integral_incr_of_tendsto_quadTransportCost' hXm hX hident
    (measurable_quadMeanIccHat measurable_clampUnitIcc abs_clampUnitIcc_le)
    (dependsOn_quadMeanIccHat abs_clampUnitIcc_le)
    (measurable_uncurry_quadMean_Icc measurable_clampUnitIcc 1 α β)
    (measurable_const.mul measurable_clampUnitIcc) h1 h2 volume hP (Metric.isBounded_Icc 0 1)
    (ψ := fun y : ℝ => ‖y‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior)
    hπopt huniq ae_diagPlan_gradient
    (Ps := fun ω n => uniformIcc01.map fun x =>
      x + -(empiricalMean clampUnitIcc n (fun j => X j ω) - p))
    (D := fun _ _ => Set.univ)
    (ψs := fun ω n y => ‖y‖ ^ 2 / 2 + (empiricalMean clampUnitIcc n (fun j => X j ω) - p) * y)
    (πs := fun ω n => shiftPlan uniformIcc01
      (-(empiricalMean clampUnitIcc n (fun j => X j ω) - p)) 0)
    (κ := 2 * α) (L := (4 * α).toNNReal) ?_
  filter_upwards [ae_path_quadMean_clampUnitIcc hXm hX hident hα β,
    ae_tendsto_empiricalMean hXm hX hident measurable_clampUnitIcc abs_clampUnitIcc_le]
    with ω ⟨_, hc, _, hpd, hlip⟩ hω
  set s : ℕ → ℝ := fun n => empiricalMean clampUnitIcc n (fun j => X j ω) - p with hsdef
  have hs0 : Tendsto (fun n => -s n) atTop (𝓝 0) := by
    have := (hω.sub_const p).neg
    rwa [sub_self, neg_zero] at this
  refine ⟨?_, fun n => ?_, hc, fun n => ?_, hpd, hlip⟩
  · rw [hlaw]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_enorm_sq_zero hs0) (fun _ => bot_le) fun n => ?_
    have h := quadTransportCost_map_add_le uniformIcc01 (-s n) 0
    rwa [map_add_zero, sub_zero] at h
  · have h := isQuadOptimalPlan_shiftPlan uniformIcc01 integrable_id_uniformIcc01 (-s n) 0
    rwa [map_add_zero] at h
  · show ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x + -s n, x + 0))), _
    have hae : ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x + -s n, x + 0))), q.2 = q.1 + s n :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_snd (by fun_prop))).2
        (Eventually.of_forall fun x => by simp)
    filter_upwards [hae] with q hq
    rw [hq]
    exact hsub (s n) q.1

end Examples

end EmpiricalProcess.DelBarrioLoubes
