/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPlanStability
import Mathlib.Topology.Instances.Irrational

/-!
# del Barrio and Loubes (2019), Remark 2.9, without a differentiability hypothesis

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, Remark 2.9 (p. 936): under the hypotheses
of Theorem 2.8, the gradients of the convex potentials `ψₙ` converge to `∇ψ` almost everywhere.
`ae_tendsto_gradient_of_tendsto_plan` and `ae_tendsto_gradient_of_tendsto_quadTransportCost'`
assume in addition that each `ψₙ` is differentiable `Q`-almost everywhere. This file removes that
hypothesis.

## Main declarations

* `ae_tendsto_gradient_of_tendsto_plan_of_convexOn` — **Remark 2.9** under plan convergence,
  without the differentiability hypothesis.
* `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn` — **Remark 2.9** under `W₂`
  convergence, without the differentiability hypothesis.
* `ae_tendsto_gradient_of_convexOn_example` — non-vacuity, in a case where the removed
  hypothesis fails for every `n` (`ψₙ` is the indicator of the irrationals, differentiable
  nowhere, on a set of positive `Q`-measure outside `Dₙ`).
* `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn_example` — non-vacuity of the
  `W₂` form (shifted uniform laws on `[0, 1]`).

## Method

Each `ψₙ` is convex on `Dₙ`, hence on the interior of `Dₙ`, and so differentiable at almost every
point of that interior (Rademacher's theorem for convex functions); `Q` has a density, so the
same holds `Q`-almost everywhere, simultaneously for all `n`. Theorem 2.8 gives, for `x` in the
interior of `S`, that `x ∈ Dₙ` for large `n`; applied to `x` and to the points `x ± ρ bᵢ` for an
orthonormal basis `(bᵢ)`, and using convexity of `Dₙ`, this gives `x ∈ interior Dₙ` for large
`n`. There `∇ψₙ(x)` is a subgradient, and the pointwise form of Remark 2.9
(`tendsto_of_mem_subdiffOn_of_tendsto_plan`) applies.

## Scope

Only the differentiability hypothesis is removed. The concentration of `πₙ` on the graph of
`∂ψₙ`, the form `π = (Id, ∇ψ)_# Q` and the uniqueness of `π` remain hypotheses, as in
`ae_tendsto_gradient_of_tendsto_quadTransportCost'`. They are discharged from conditions on
the measures in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`
(`exists_ae_tendsto_gradient_of_tendsto_quadTransportCost`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Interior

/-- If every point of an open set `U` eventually lies in the convex sets `Dₙ`, then every point
of `U` eventually lies in the interior of `Dₙ`: with an orthonormal basis `(bᵢ)` of the
`d`-dimensional space `E` and a small `ρ > 0`, the `2d + 1` points `x` and `x ± ρ bᵢ` of `U` all
lie in `Dₙ` for large `n`, and their convex hull contains the ball of radius `ρ/(d + 1)` around
`x`. -/
private theorem eventually_mem_interior_of_convex [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) {D : ℕ → Set E} (hD : ∀ n, Convex ℝ (D n))
    (hev : ∀ y ∈ U, ∀ᶠ n in atTop, y ∈ D n) : ∀ᶠ n in atTop, x ∈ interior (D n) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set P : Fin d × Bool → E := fun q => x + (if q.2 then ρ else -ρ) • b q.1
  have hPU : ∀ q, P q ∈ U := fun q => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, b.orthonormal.1 q.1,
      mul_one]
    split_ifs <;> simp only [Real.norm_eq_abs, abs_neg, abs_of_pos hρ0] <;> linarith)
  have hall : ∀ᶠ n in atTop, x ∈ D n ∧ ∀ q, P q ∈ D n :=
    (hev x hx).and (eventually_all.2 fun q => hev _ (hPU q))
  filter_upwards [hall] with n ⟨hxn, hPn⟩
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ρ / ((d : ℝ) + 1), by positivity, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  set v := y - x
  set c : Fin d → ℝ := fun i => ⟪b i, v⟫
  have hc : ∀ i, |((d : ℝ) + 1) * c i| < ρ := by
    intro i
    have h1 : |c i| ≤ ‖v‖ := by
      have := abs_real_inner_le_norm (b i) v
      rwa [b.orthonormal.1 i, one_mul] at this
    rw [abs_mul, abs_of_pos hd1]
    calc ((d : ℝ) + 1) * |c i| ≤ ((d : ℝ) + 1) * ‖v‖ := by gcongr
      _ < ((d : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) := by gcongr
      _ = ρ := by field_simp
  have hseg : ∀ i, x + (((d : ℝ) + 1) * c i) • b i ∈ D n := by
    intro i
    set t := ((d : ℝ) + 1) * c i
    have ht := abs_lt.1 (hc i)
    have h := hD n (hPn (i, true)) (hPn (i, false))
      (a := (1 + t / ρ) / 2) (b := (1 - t / ρ) / 2)
      (by have : -1 ≤ t / ρ := by rw [le_div_iff₀ hρ0]; linarith
          linarith)
      (by have : t / ρ ≤ 1 := by rw [div_le_iff₀ hρ0]; linarith
          linarith)
      (by ring)
    convert h using 1
    simp only [P, ite_true, Bool.false_eq_true, ite_false]
    match_scalars <;> field_simp <;> ring
  have hsum := (hD n).sum_mem (t := Finset.univ)
    (w := fun _ : Option (Fin d) => 1 / ((d : ℝ) + 1))
    (z := fun o => Option.elim o x fun i => x + (((d : ℝ) + 1) * c i) • b i)
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp)
    (fun o _ => by cases o with
      | none => exact hxn
      | some i => exact hseg i)
  convert hsum using 1
  simp only [Fintype.sum_option, Option.elim, smul_add, Finset.sum_add_distrib, smul_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hci : ∀ i, 1 / ((d : ℝ) + 1) * (((d : ℝ) + 1) * c i) = c i := fun i => by field_simp
  simp only [hci]
  have hrep : ∑ i, c i • b i = v := b.sum_repr' v
  rw [hrep, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have : y = x + v := by simp [v]
  rw [this]
  match_scalars <;> field_simp
  ring

end Interior

section Remark29

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Remark 2.9** (p. 936) without the differentiability hypothesis: under the hypotheses of
Theorem 2.8 (`exists_tendsto_sub_of_tendsto_plan`), `∇ψₙ(x) → ∇ψ(x)` for `Q`-almost every `x`.
Each `ψₙ` is convex on `Dₙ`, hence differentiable at almost every point of the interior of
`Dₙ` (Rademacher's theorem for convex functions), and every point of the interior of `S`
eventually lies in the interior of `Dₙ`. -/
theorem ae_tendsto_gradient_of_tendsto_plan_of_convexOn (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hlim : Tendsto πs atTop (𝓝 π))
    (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs
  have h1 : ∀ᵐ x ∂Q, x ∈ interior S := by
    rw [ae_iff]
    exact hQ.measure_compl_interior
  have h2 := hQ.absolutelyContinuous.ae_le
    (ae_differentiableAt_of_convexOn μ isOpen_interior hψ)
  have h3 : ∀ n, ∀ᵐ x ∂Q, x ∈ interior (D n) → DifferentiableAt ℝ (ψs n) x := fun n =>
    hQ.absolutelyContinuous.ae_le (ae_differentiableAt_of_convexOn μ isOpen_interior
      ((hconv n).subset interior_subset (hconv n).1.interior))
  filter_upwards [h1, h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  refine tendsto_of_mem_subdiffOn_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs hx1
    (hx2 hx1) ?_
  have hint := eventually_mem_interior_of_convex isOpen_interior hx1 (fun n => (hconv n).1)
    fun y hy => (ha y hy).1
  filter_upwards [hint] with n hn
  exact ⟨interior_subset hn,
    le_of_convexOn_of_differentiableAt (hconv n) (interior_subset hn) (hx3 n hn)⟩

/-- **Remark 2.9** (p. 936) under `W₂` convergence, without the differentiability hypothesis
of `ae_tendsto_gradient_of_tendsto_quadTransportCost'`: if `W₂(Qₙ, Q) → 0`,
`W₂(Pₙ, P) → 0`, `πₙ` is optimal from `Qₙ` to `Pₙ` and concentrated on the graph of `∂ψₙ`
with `ψₙ` convex on `Dₙ`, and `π = (Id, ∇ψ)_# Q` is the unique optimal plan from `Q` to `P`,
then `∇ψₙ(x) → ∇ψ(x)` for `Q`-almost every `x`. -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E}
    (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ)
    {π : ProbabilityMeasure (E × E)} {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n)) (hπ : IsQuadOptimalPlan π Q P)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' Q P → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) :=
  ae_tendsto_gradient_of_tendsto_plan_of_convexOn μ hQ hψ
    (quadPlanStabilityAt hQs hPs hopt hπ huniq) hπ.1.map_fst hgrad hconv hπs

end Remark29

section Example

/-- The indicator of the irrationals is nowhere differentiable (it is nowhere continuous). -/
private theorem not_differentiableAt_indicator_irrational (y : ℝ) :
    ¬ DifferentiableAt ℝ ({x : ℝ | Irrational x}.indicator (1 : ℝ → ℝ)) y := by
  intro hd
  have hc := hd.continuousAt
  have hev : ∀ᶠ z in 𝓝 y, dist ({x : ℝ | Irrational x}.indicator (1 : ℝ → ℝ) z)
      ({x : ℝ | Irrational x}.indicator (1 : ℝ → ℝ) y) < 1 / 2 :=
    hc.eventually (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨z₁, hz₁, hirr⟩ := (hev.and_frequently
    (mem_closure_iff_frequently.1 (dense_irrational y))).exists
  obtain ⟨z₂, hz₂, ⟨q, rfl⟩⟩ := (hev.and_frequently
    (mem_closure_iff_frequently.1 (Rat.denseRange_cast (𝕜 := ℝ) y))).exists
  rw [indicator_of_mem (show z₁ ∈ {x : ℝ | Irrational x} from hirr)] at hz₁
  rw [indicator_of_notMem (show (q : ℝ) ∉ {x : ℝ | Irrational x} from q.not_irrational)]
    at hz₂
  rw [Real.dist_eq] at hz₁ hz₂
  simp only [Pi.one_apply] at hz₁
  rw [abs_lt] at hz₁ hz₂
  linarith [hz₁.1, hz₂.2]

/-- Non-vacuity of `ae_tendsto_gradient_of_tendsto_plan_of_convexOn`, in a case where the
differentiability hypothesis of `ae_tendsto_gradient_of_tendsto_plan` fails for every `n`:
`Q` uniform on `[0, 1]`, `ψ = x²/2`, `π = (Id, Id)_# Q`; with `aₙ = 1 − 1/(n+2)` and
`sₙ = 1/(n+1)`, the domain is `Dₙ = [0, aₙ]`, `ψₙ(x) = x²/2 + sₙ x` for `x ≤ aₙ` and `ψₙ` is the
indicator of the irrationals for `x > aₙ` (so `ψₙ` is differentiable nowhere on `(aₙ, 1]`, a set
of positive `Q`-measure), and `πₙ = (aₙ Id, aₙ Id + sₙ)_# Q`, whose first marginal lives in
`Dₙ`. Then `∇ψₙ(x) → x` for almost every `x`. -/
theorem ae_tendsto_gradient_of_convexOn_example :
    (∀ᵐ x ∂uniformIcc01, Tendsto (fun n : ℕ => gradient (fun y : ℝ =>
        if y ≤ 1 - 1 / ((n : ℝ) + 2) then ‖y‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * y
        else {x : ℝ | Irrational x}.indicator 1 y) x) atTop (𝓝 x)) ∧
      ∀ n : ℕ, ¬ ∀ᵐ x ∂uniformIcc01, DifferentiableAt ℝ (fun y : ℝ =>
        if y ≤ 1 - 1 / ((n : ℝ) + 2) then ‖y‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * y
        else {x : ℝ | Irrational x}.indicator 1 y) x := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  set a : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with ha
  set ψs : ℕ → ℝ → ℝ := fun n y => if y ≤ a n then ‖y‖ ^ 2 / 2 + s n * y
    else {x : ℝ | Irrational x}.indicator 1 y with hψs
  set Q : Measure ℝ := uniformIcc01 with hQ
  have ha0 : ∀ n, 0 < a n ∧ a n < 1 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [ha]
    constructor <;> linarith
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hconv : ∀ n, ConvexOn ℝ (Icc 0 (a n)) (ψs n) := fun n =>
    (((convexOn_halfSqNorm univ convex_univ).add
      ((convexOn_id convex_univ).smul (by positivity : (0 : ℝ) ≤ s n))).subset
        (subset_univ _) (convex_Icc 0 (a n))).congr fun y hy => by
      simp only [hψs, hy.2, ↓reduceIte]
      rfl
  have hcm : ∀ n, Continuous fun x : ℝ => (a n * x, a n * x + s n) := fun n => by fun_prop
  have hm : ∀ n, Measurable fun x : ℝ => (a n * x, a n * x + s n) := fun n => (hcm n).measurable
  set πs : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n =>
    ⟨Q.map (fun x => (a n * x, a n * x + s n)), inferInstance⟩ with hπs
  have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have hlim : Tendsto πs atTop (𝓝 (diagPlan Q)) := by
    have hat : Tendsto a atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rwa [sub_zero] at h'
    have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [hπs, diagPlan, ProbabilityMeasure.coe_mk]
    rw [integral_map hdm.aemeasurable f.continuous.aestronglyMeasurable]
    have he : ∀ n, ∫ p, f p ∂(Q.map fun x => (a n * x, a n * x + s n)) =
        ∫ x, f (a n * x, a n * x + s n) ∂Q :=
      fun n => integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [he]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.comp (hcm n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
    refine Eventually.of_forall fun x => ?_
    have h1 : Tendsto (fun n => a n * x) atTop (𝓝 x) := by
      simpa using hat.mul_const x
    have h : Tendsto (fun n => (a n * x, a n * x + s n)) atTop (𝓝 (x, x + 0)) :=
      h1.prodMk_nhds (h1.add hst)
    rw [add_zero] at h
    exact (f.continuous.tendsto _).comp h
  have hmain := ae_tendsto_gradient_of_tendsto_plan_of_convexOn volume
    posDensityOnConvex_uniformIcc01 (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hlim
    (by
      show (Q.map (fun x : ℝ => (x, x))).map Prod.fst = Q
      rw [Measure.map_map measurable_fst hdm]
      exact Measure.map_id)
    (by
      show ∀ᵐ p ∂(Q.map (fun x : ℝ => (x, x))), _
      have hae : ∀ᵐ p ∂(Q.map (fun x : ℝ => (x, x))), p.2 = p.1 :=
        (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)).2
          (Eventually.of_forall fun x => rfl)
      filter_upwards [hae] with p hp
      rw [gradient_halfSqNorm, hp])
    hconv
    (fun n => by
      show ∀ᵐ p ∂(Q.map (fun x : ℝ => (a n * x, a n * x + s n))), _
      have hQI : ∀ᵐ x ∂Q, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have hae : ∀ᵐ p ∂(Q.map (fun x : ℝ => (a n * x, a n * x + s n))),
          p.2 = p.1 + s n ∧ p.1 ∈ Icc 0 (a n) := by
        refine (ae_map_iff (hm n).aemeasurable ((measurableSet_eq_fun measurable_snd
          (by fun_prop)).inter (measurableSet_Icc.preimage measurable_fst))).2 ?_
        filter_upwards [hQI] with x hx
        obtain ⟨h0, h1⟩ := ha0 n
        refine ⟨rfl, mul_nonneg h0.le hx.1, ?_⟩
        nlinarith [hx.1, hx.2]
      filter_upwards [hae] with p hp
      obtain ⟨hp2, hp1⟩ := hp
      refine ⟨hp1, fun z hz => ?_⟩
      simp only [hψs, hp1.2, hz.2, ↓reduceIte, hp2, hinner, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z - p.1)])
  refine ⟨?_, fun n h => ?_⟩
  · filter_upwards [hmain] with x hx
    rwa [gradient_halfSqNorm] at hx
  · obtain ⟨h0, h1⟩ := ha0 n
    have hnd : ∀ y, a n < y → ¬ DifferentiableAt ℝ (ψs n) y := by
      intro y hy hd
      have heq : ψs n =ᶠ[𝓝 y] {x : ℝ | Irrational x}.indicator (1 : ℝ → ℝ) :=
        (eventually_gt_nhds hy).mono fun z hz => by
          simp only [hψs, not_le.2 hz, ↓reduceIte]
      exact not_differentiableAt_indicator_irrational y (heq.differentiableAt_iff.1 hd)
    have hnull : Q (Ioc (a n) 1) = 0 :=
      measure_mono_null (by intro y hy hd; exact hnd y hy.1 hd) (ae_iff.1 h)
    rw [hQ, uniformIcc01, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc h0.le le_rfl)),
      Real.volume_Ioc] at hnull
    rw [ENNReal.ofReal_eq_zero] at hnull
    linarith

/-- Non-vacuity of `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn` (Remark 2.9
under `W₂` convergence): `Q = P` uniform on `[0, 1]`, `Pₙ = Q` shifted by `sₙ = 1/(n+1)`, the
optimal plans `πₙ = (Id, Id + sₙ)_# Q`, the unique optimal plan `π = (Id, Id)_# Q`,
`ψₙ(x) = x²/2 + sₙ x` and `ψ = x²/2`; the conclusion is `∇ψₙ(x) = x + sₙ → x` almost
everywhere. -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn_example :
    ∀ᵐ x ∂uniformIcc01, Tendsto (fun n : ℕ =>
      gradient (fun y : ℝ => ‖y‖ ^ 2 / 2 + 1 / ((n : ℝ) + 1) * y) x) atTop (𝓝 x) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Q : Measure ℝ := uniformIcc01 with hQdef
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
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
    refine ⟨mem_univ _, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - p.1)]
  have h := ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn volume
    posDensityOnConvex_uniformIcc01 (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) hQs hPs hopt hπ huniq hgrad
    (D := fun _ => univ) hconv hπs
  filter_upwards [h] with x hx
  rwa [gradient_halfSqNorm] at hx

end Example

end EmpiricalProcess.DelBarrioLoubes
