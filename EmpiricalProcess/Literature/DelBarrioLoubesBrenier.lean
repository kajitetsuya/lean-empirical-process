/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPlanStability
import EmpiricalProcess.Literature.DelBarrioLoubesRockafellar
import Mathlib.MeasureTheory.Measure.Support

/-!
# Brenier's theorem for the quadratic cost

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use throughout (pp. 930–931) Brenier's
theorem: if `P` is absolutely continuous, the optimal plan from `P` to `Q` for the quadratic
cost is unique and is `(Id, ∇φ₀)_# P` for a convex `φ₀`. This file proves it on a
finite-dimensional real inner product space `E`, for Borel probability measures `P` and `Q`
with `W₂(P, Q) < ∞` (for instance with finite second moments), when `P` satisfies the paper's
condition (3) relative to a convex set `S` (`PosDensityOnConvex`): `P` has a density, is
concentrated on `S`, and the density is positive on the interior of `S`.

## Main declarations

* `exists_isQuadOptimalPlan` — **existence of an optimal plan** for any two Borel probability
  measures (a minimizing sequence of couplings is tight; Prokhorov's theorem and lower
  semicontinuity of the cost give an optimal limit).
* `isCyclicallyMonotone_support_of_isQuadOptimalPlan` — **the support of an optimal plan with
  finite cost is cyclically monotone**: `∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ ≤ 0` along every cycle of
  points `(xᵢ, yᵢ)` of the support.
* `exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan` — every optimal plan with finite cost
  is concentrated on the graph of `∇φ` for some `φ` convex on the interior of `S` (Rockafellar's
  theorem, `exists_isProperLSCConvex_subset_subdiffOn`, and Rademacher's theorem for convex
  functions).
* `eq_of_isQuadOptimalPlan` — **uniqueness of the optimal plan**.
* `exists_brenier` — **Brenier's theorem**: some `φ₀` convex on the interior of `S` has
  `(Id, ∇φ₀)_# P` as the unique optimal plan from `P` to `Q`; `exists_brenier_of_memLp` — the
  same under finite second moments (`quadTransportCost_ne_top`).
* Non-vacuity: `exists_brenier_uniformIcc01_dirac` (`P` uniform on `[0, 1]`, `Q = δ₀`) and
  `exists_brenier_uniformIcc01_self` (`Q = P`).

## Method

* *Cyclical monotonicity.* If a cycle `(xᵢ, yᵢ)`, `i = 0, …, m`, of support points had
  `Λ = ∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ > 0`, then
  `∑ᵢ ‖xᵢ − yᵢ‖² − ∑ᵢ ‖x_{i+1} − yᵢ‖² = 2Λ`. Choose balls `Bᵢ` around `(xᵢ, yᵢ)` so small that
  the cost varies by less than `Λ / (2(m + 1))` on `Bᵢ` and on `B(x_{i+1}) × B(yᵢ)`; they have
  positive `π`-mass. With `νᵢ` the normalized restriction of `π` to `Bᵢ` and a small `κ > 0`,
  the measure `π − κ ∑ᵢ νᵢ + κ ∑ᵢ (νᵢ₊₁)_x ⊗ (νᵢ)_y` is a coupling of `P` and `Q` with strictly
  smaller cost, a contradiction. Measure subtraction is used only through
  `π = (π − A) + A` for `A ≤ π`.
* *Potential.* Rockafellar's construction gives a proper convex `f` (domain `D`) with the support
  in the graph of `∂f`. Under (3), every nonempty open subset of the interior of `S` has positive
  `P`-mass, so it meets the first projection of the support, which lies in `D`; hence `D` is
  dense in the interior of `S`. A convex set dense in a nonempty open set has nonempty interior
  (its affine span is everything) and contains that open set. So `f` is finite and convex on the
  interior of `S`; it is differentiable at `P`-almost every point, where the subgradient is the
  gradient.
* *Uniqueness.* The average of two optimal plans is optimal, so it is concentrated on the graph
  of a gradient `T`; so are both plans, which are therefore both `(Id, T)_# P`.

## Deviations and scope

* The paper (pp. 930–931) quotes Brenier's theorem from Villani (2003), *Topics in Optimal
  Transportation*, Theorem 2.12, under the assumption that `P` gives no mass to small sets; that
  locator was not checked against a copy of the book. Here `P` is assumed to satisfy (3) (which
  is the assumption of the paper's Theorems 2.8–4.1), and `W₂(P, Q) < ∞`; `Q` is arbitrary.
* The potential is real-valued and convex on the interior of `S`; values elsewhere are
  irrelevant (`P` is concentrated on the interior of `S`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Existence of an optimal plan -/

section Existence

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The product measure is a coupling of two probability measures. -/
theorem isCoupling_prod (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsCoupling (P.prod Q) P Q :=
  ⟨by rw [Measure.map_fst_prod, measure_univ, one_smul],
    by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem quadTransportCost_le {π : Measure (E × E)} {P Q : Measure E} (hπ : IsCoupling π P Q) :
    quadTransportCost P Q ≤ quadPlanCost π :=
  iInf₂_le (f := fun π (_ : IsCoupling π P Q) => quadPlanCost π) π hπ

/-- **Existence of an optimal plan** for the quadratic cost between any two Borel probability
measures on a finite-dimensional real inner product space. -/
theorem exists_isQuadOptimalPlan (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ∃ π : ProbabilityMeasure (E × E), IsQuadOptimalPlan (π : Measure (E × E)) P Q := by
  set W := quadTransportCost P Q with hWdef
  by_cases hW : W = ∞
  · refine ⟨⟨P.prod Q, inferInstance⟩, isCoupling_prod P Q, le_antisymm ?_ ?_⟩
    · rw [← hWdef, hW]; exact le_top
    · exact quadTransportCost_le (isCoupling_prod P Q)
  have hseq : ∀ n : ℕ, ∃ π : Measure (E × E), IsCoupling π P Q ∧
      quadPlanCost π < W + (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hlt : W < W + (n : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hW (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hc, hπ'⟩ := iInf_lt_iff.1 hπ
    exact ⟨π, hc, hπ'⟩
  choose πs hπc hπlt using hseq
  have hprob : ∀ n, IsProbabilityMeasure (πs n) := fun n => (hπc n).isProbabilityMeasure_of_fst
  let πp : ℕ → ProbabilityMeasure (E × E) := fun n => ⟨πs n, hprob n⟩
  have htight : IsTightMeasureSet (range fun n => (πp n : Measure (E × E))) := by
    refine IsTightMeasureSet.prodMk ((isTightMeasureSet_singleton (μ := P)).subset ?_)
      ((isTightMeasureSet_singleton (μ := Q)).subset ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hπc n).map_fst
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hπc n).map_snd
  have hcomp : IsCompact (closure (range πp)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨π', -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := πp)
    (fun n => subset_closure ⟨n, rfl⟩)
  have hmarg : ∀ {f : E × E → E} (hf : Continuous f) {R : Measure E} [IsProbabilityMeasure R],
      (∀ n, (πs n).map f = R) → (π' : Measure (E × E)).map f = R := by
    intro f hf R _ hR
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hf
    have heq : (fun k => ((πp ∘ φ) k).map f) =
        fun _ => (⟨R, inferInstance⟩ : ProbabilityMeasure E) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      exact hR (φ k)
    rw [heq] at h1
    have := congrArg (fun ν : ProbabilityMeasure E => (ν : Measure E))
      (tendsto_nhds_unique h1 tendsto_const_nhds)
    simpa using this
  have hcoup : IsCoupling (π' : Measure (E × E)) P Q :=
    ⟨hmarg continuous_fst fun n => (hπc n).map_fst,
      hmarg continuous_snd fun n => (hπc n).map_snd⟩
  have htend : Tendsto (fun n => quadPlanCost (πs n)) atTop (𝓝 W) := by
    have hu : Tendsto (fun n : ℕ => W + (n : ℝ≥0∞)⁻¹) atTop (𝓝 W) := by
      simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => quadTransportCost_le (hπc n)) fun n => (hπlt n).le
  have hle : quadPlanCost (π' : Measure (E × E)) ≤ W := by
    calc quadPlanCost (π' : Measure (E × E))
        ≤ liminf (fun k => quadPlanCost (πp (φ k) : Measure (E × E))) atTop :=
          quadPlanCost_le_liminf_of_tendsto hlim
      _ = W := (htend.comp hφ.tendsto_atTop).liminf_eq
  exact ⟨π', hcoup, le_antisymm hle (quadTransportCost_le hcoup)⟩

end Existence

/-! ### Cyclical monotonicity of the support of an optimal plan -/

section CyclicMonotone

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_forall_ball {α : Type*} [PseudoMetricSpace α] {p : α → Prop}
    {a : α} (h : ∀ᶠ z in 𝓝 a, p z) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ball a δ, p z := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz using hball z (ball_subset_ball hδ.2.le hz)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cost difference along a cycle:
`∑ ‖xᵢ − yᵢ‖² − ∑ ‖x_{i+1} − yᵢ‖² = 2 ∑ ⟪yᵢ, x_{i+1} − xᵢ⟫`. -/
private theorem sum_cost_sub_sum_cost {m : ℕ} (x t : Fin (m + 1) → E) :
    ∑ i, ‖x i - t i‖ ^ 2 - ∑ i, ‖x (i + 1) - t i‖ ^ 2 =
      2 * ∑ i, ⟪t i, x (i + 1) - x i⟫ := by
  have hshift : ∑ i : Fin (m + 1), ‖x (i + 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
  have e : ∀ i, ‖x i - t i‖ ^ 2 - ‖x (i + 1) - t i‖ ^ 2 =
      ‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2 + 2 * ⟪t i, x (i + 1) - x i⟫ := fun i => by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, inner_sub_right, real_inner_comm (x i),
      real_inner_comm (x (i + 1))]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hshift, ← Finset.mul_sum]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem enorm_sub_sq (z : E × E) :
    ‖z.1 - z.2‖ₑ ^ 2 = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The support of an optimal plan with finite cost is cyclically monotone**: for points
`(xᵢ, yᵢ)`, `i = 0, …, m`, of the support of an optimal plan `π` from `P` to `Q` with
`∫ ‖x − y‖² dπ < ∞`, `∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ ≤ 0` (indices modulo `m + 1`). -/
theorem isCyclicallyMonotone_support_of_isQuadOptimalPlan {P Q : Measure E}
    {π : Measure (E × E)} [IsFiniteMeasure π] (hπ : IsQuadOptimalPlan π P Q)
    (hfin : quadPlanCost π ≠ ∞) :
    IsCyclicallyMonotone (fun x => {y | (x, y) ∈ π.support}) := by
  intro m x t ht
  by_contra hS
  push Not at hS
  set S := ∑ i, ⟪t i, x (i + 1) - x i⟫ with hSdef
  set c : E × E → ℝ := fun z => ‖z.1 - z.2‖ ^ 2 with hc
  have hcont : Continuous c := by fun_prop
  set η : ℝ := S / (2 * (m + 1)) with hηdef
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hη : 0 < η := div_pos hS (by positivity)
  have hmη : (m + 1 : ℝ) * η = S / 2 := by rw [hηdef]; field_simp
  -- radii
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, (∀ z ∈ ball (x i, t i) δ, c (x i, t i) - η < c z) ∧
      (∀ z ∈ ball (x (i + 1), t i) δ, c z < c (x (i + 1), t i) + η) := by
    refine eventually_all.2 fun i => (eventually_forall_ball ?_).and (eventually_forall_ball ?_)
    · exact hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
    · exact hcont.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδpos : (0 : ℝ) < δ := hδpos
  set B : Fin (m + 1) → Set (E × E) := fun i => ball (x i, t i) δ with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => measurableSet_ball
  set a : Fin (m + 1) → ℝ≥0∞ := fun i => π (B i) with ha
  have ha0 : ∀ i, a i ≠ 0 := fun i =>
    ((Measure.mem_support_iff_forall _).1 (ht i) _ (ball_mem_nhds _ hδpos)).ne'
  have hatop : ∀ i, a i ≠ ∞ := fun i => measure_ne_top _ _
  set ν : Fin (m + 1) → Measure (E × E) := fun i => (a i)⁻¹ • π.restrict (B i) with hν
  have hνprob : ∀ i, IsProbabilityMeasure (ν i) := fun i => ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel (ha0 i) (hatop i)]⟩
  have hνB : ∀ i, ∀ᵐ z ∂(ν i), z ∈ B i := fun i =>
    Measure.ae_smul_measure (ae_restrict_mem (hBm i)) _
  set σ : ℝ≥0∞ := ∑ i, (a i)⁻¹ with hσ
  have hσ0 : σ ≠ 0 := by
    exact ((ENNReal.inv_pos.2 (hatop 0)).trans_le
      (Finset.single_le_sum (f := fun i => (a i)⁻¹) (fun _ _ => bot_le)
        (Finset.mem_univ 0))).ne'
  have hσtop : σ ≠ ∞ := by
    rw [hσ]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.inv_ne_top.2 (ha0 i)
  set κ : ℝ≥0∞ := σ⁻¹ with hκ
  have hκ0 : κ ≠ 0 := ENNReal.inv_ne_zero.2 hσtop
  have hκtop : κ ≠ ∞ := ENNReal.inv_ne_top.2 hσ0
  set A : Measure (E × E) := κ • ∑ i, ν i with hA
  set R : Fin (m + 1) → Measure (E × E) :=
    fun i => ((ν (i + 1)).map Prod.fst).prod ((ν i).map Prod.snd) with hR
  set Bm : Measure (E × E) := κ • ∑ i, R i with hBmdef
  -- `A ≤ π`
  have hAle : A ≤ π := by
    refine Measure.le_iff.2 fun s hs => ?_
    simp only [hA, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, hν,
      Measure.restrict_apply hs, smul_eq_mul]
    calc κ * ∑ i, (a i)⁻¹ * π (s ∩ B i) ≤ κ * ∑ i, (a i)⁻¹ * π s := by
          gcongr with i
          exact inter_subset_left
      _ = π s := by
          rw [← Finset.sum_mul, ← hσ, ← mul_assoc, hκ, ENNReal.inv_mul_cancel hσ0 hσtop,
            one_mul]
  have : IsFiniteMeasure A := isFiniteMeasure_of_le π hAle
  have hdec : π - A + A = π := Measure.sub_add_cancel_of_le hAle
  -- the competitor
  set π' : Measure (E × E) := π - A + Bm with hπ'
  have hAfst : ∀ s, MeasurableSet s → Bm (Prod.fst ⁻¹' s) = A (Prod.fst ⁻¹' s) := by
    intro s hs
    have hR1 : ∀ i, R i (Prod.fst ⁻¹' s) = ν (i + 1) (Prod.fst ⁻¹' s) := fun i => by
      have := hνprob i
      rw [← prod_univ, hR, Measure.prod_prod, measure_univ, mul_one,
        Measure.map_apply measurable_fst hs, prod_univ]
    simp only [hBmdef, hA, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, hR1,
      smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
  have hAsnd : ∀ s, MeasurableSet s → Bm (Prod.snd ⁻¹' s) = A (Prod.snd ⁻¹' s) := by
    intro s hs
    have hR2 : ∀ i, R i (Prod.snd ⁻¹' s) = ν i (Prod.snd ⁻¹' s) := fun i => by
      have := hνprob (i + 1)
      rw [← univ_prod, hR, Measure.prod_prod, measure_univ, one_mul,
        Measure.map_apply measurable_snd hs, univ_prod]
    simp only [hBmdef, hA, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, hR2,
      smul_eq_mul]
  have hcoup : IsCoupling π' P Q := by
    constructor
    · ext s hs
      rw [← hπ.1.map_fst, Measure.map_apply measurable_fst hs,
        Measure.map_apply measurable_fst hs, hπ', Measure.add_apply, hAfst s hs]
      conv_rhs => rw [← hdec]
      rw [Measure.add_apply]
    · ext s hs
      rw [← hπ.1.map_snd, Measure.map_apply measurable_snd hs,
        Measure.map_apply measurable_snd hs, hπ', Measure.add_apply, hAsnd s hs]
      conv_rhs => rw [← hdec]
      rw [Measure.add_apply]
  -- cost bounds
  set f : E × E → ℝ≥0∞ := fun z => ‖z.1 - z.2‖ₑ ^ 2 with hf
  set L : Fin (m + 1) → ℝ := fun i => c (x i, t i) - η with hL
  set U : Fin (m + 1) → ℝ := fun i => c (x (i + 1), t i) + η with hU
  have hlowA : ∀ i, ENNReal.ofReal (L i) ≤ ∫⁻ z, f z ∂(ν i) := fun i => by
    have := hνprob i
    calc ENNReal.ofReal (L i) = ∫⁻ _, ENNReal.ofReal (L i) ∂(ν i) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z, f z ∂(ν i) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hνB i] with z hz
          show _ ≤ ‖z.1 - z.2‖ₑ ^ 2
          rw [enorm_sub_sq]
          exact ENNReal.ofReal_le_ofReal ((hδ i).1 z hz).le
  have hupB : ∀ i, ∫⁻ z, f z ∂(R i) ≤ ENNReal.ofReal (U i) := fun i => by
    have := hνprob i
    have := hνprob (i + 1)
    have h1 : ∀ᵐ u ∂((ν (i + 1)).map Prod.fst), u ∈ ball (x (i + 1)) δ := by
      refine (ae_map_iff measurable_fst.aemeasurable measurableSet_ball).2 ?_
      filter_upwards [hνB (i + 1)] with z hz
      have hz' : z ∈ ball (x (i + 1)) δ ×ˢ ball (t (i + 1)) δ := by
        rw [ball_prod_same]; exact hz
      exact hz'.1
    have h2 : ∀ᵐ v ∂((ν i).map Prod.snd), v ∈ ball (t i) δ := by
      refine (ae_map_iff measurable_snd.aemeasurable measurableSet_ball).2 ?_
      filter_upwards [hνB i] with z hz
      have hz' : z ∈ ball (x i) δ ×ˢ ball (t i) δ := by
        rw [ball_prod_same]; exact hz
      exact hz'.2
    have h12 : ∀ᵐ z ∂(R i), z ∈ ball (x (i + 1), t i) δ := by
      rw [← ball_prod_same, ae_iff]
      change R i (ball (x (i + 1)) δ ×ˢ ball (t i) δ)ᶜ = 0
      rw [compl_prod_eq_union]
      refine measure_union_null ?_ ?_
      · rw [hR, Measure.prod_prod, measure_univ, mul_one]
        exact ae_iff.1 h1
      · rw [hR, Measure.prod_prod, measure_univ, one_mul]
        exact ae_iff.1 h2
    calc ∫⁻ z, f z ∂(R i) ≤ ∫⁻ _, ENNReal.ofReal (U i) ∂(R i) := by
          refine lintegral_mono_ae ?_
          filter_upwards [h12] with z hz
          show ‖z.1 - z.2‖ₑ ^ 2 ≤ _
          rw [enorm_sub_sq]
          exact ENNReal.ofReal_le_ofReal ((hδ i).2 z hz).le
      _ = ENNReal.ofReal (U i) := by rw [lintegral_const, measure_univ, mul_one]
  have hsumLU : ∑ i, U i < ∑ i, L i := by
    have hid := sum_cost_sub_sum_cost x t
    simp only [hU, hL, hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith
  have hU0 : ∀ i, 0 ≤ U i := fun i => by
    simp only [hU]; positivity
  have hstrict : ∑ i, ENNReal.ofReal (U i) < ∑ i, ENNReal.ofReal (L i) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hU0 i]
    calc ENNReal.ofReal (∑ i, U i) < ENNReal.ofReal (∑ i, L i) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
            (Finset.sum_nonneg fun i _ => hU0 i) hsumLU)).2 hsumLU
      _ ≤ ∑ i, ENNReal.ofReal (L i) :=
          Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
            (fun _ _ => ENNReal.ofReal_add_le) _ _
  have hBA : ∫⁻ z, f z ∂Bm < ∫⁻ z, f z ∂A := by
    rw [hBmdef, hA, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_finsetSum_measure, lintegral_finsetSum_measure]
    calc κ * ∑ i, ∫⁻ z, f z ∂(R i) ≤ κ * ∑ i, ENNReal.ofReal (U i) := by
          gcongr with i; exact hupB i
      _ < κ * ∑ i, ENNReal.ofReal (L i) := by
          rw [mul_comm κ, mul_comm κ]
          exact ENNReal.mul_lt_mul_left hκ0 hκtop hstrict
      _ ≤ κ * ∑ i, ∫⁻ z, f z ∂(ν i) := by
          gcongr with i; exact hlowA i
  have hX : ∫⁻ z, f z ∂(π - A) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [quadPlanCost]
    conv_rhs => rw [← hdec]
    rw [lintegral_add_measure]
    exact le_self_add
  have hlt : quadPlanCost π' < quadPlanCost π := by
    rw [quadPlanCost, quadPlanCost, hπ', lintegral_add_measure]
    conv_rhs => rw [← hdec]
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_add_left hX hBA
  have := (quadTransportCost_le hcoup).trans_lt hlt
  rw [hπ.2] at this
  exact lt_irrefl _ this

end CyclicMonotone

/-! ### Brenier's theorem -/

section Brenier

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A coupling concentrated on the graph of a measurable map `T` is `(Id, T)_# P`. -/
theorem IsCoupling.eq_map_of_ae_eq {π : Measure (E × E)} {P Q : Measure E}
    (hπ : IsCoupling π P Q) {T : E → E} (hT : Measurable T) (h : ∀ᵐ z ∂π, z.2 = T z.1) :
    π = P.map fun x => (x, T x) := by
  have hg : Measurable fun x : E => (x, T x) := measurable_id.prodMk hT
  calc π = π.map id := Measure.map_id.symm
    _ = π.map ((fun x => (x, T x)) ∘ Prod.fst) := by
        refine Measure.map_congr ?_
        filter_upwards [h] with z hz
        exact Prod.ext rfl hz
    _ = (π.map Prod.fst).map fun x => (x, T x) := (Measure.map_map hg measurable_fst).symm
    _ = P.map fun x => (x, T x) := by rw [hπ.map_fst]

private theorem measurable_gradient_of_finiteDimensional (φ : E → ℝ) :
    Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a point of differentiability, a subgradient relative to a neighbourhood is the gradient. -/
private theorem gradient_eq_of_forall_add_inner_le {A : Set E} {φ : E → ℝ} {x y : E}
    (hA : A ∈ 𝓝 x) (hd : DifferentiableAt ℝ φ x) (hsub : ∀ w ∈ A, φ x + ⟪y, w - x⟫ ≤ φ w) :
    gradient φ x = y := by
  have h := fderiv_eq_of_isSubgradientOn hA hd (p := innerSL ℝ y)
    (fun w hw => by simpa using hsub w hw)
  rw [gradient, h, LinearIsometryEquiv.symm_apply_eq]
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A convex set that is dense in an open set contains it (finite dimension). -/
private theorem subset_of_subset_closure_of_convex {D U : Set E} (hD : Convex ℝ D)
    (hU : IsOpen U) (hUD : U ⊆ closure D) : U ⊆ D := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact empty_subset _
  have hUi : U ⊆ interior (closure D) := interior_maximal hUD hU
  have hspan : affineSpan ℝ (closure D) = ⊤ :=
    hD.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨u, hUi hu⟩
  have hcl : closure D ⊆ (affineSpan ℝ D : Set E) :=
    closure_minimal (subset_affineSpan ℝ D) (AffineSubspace.closed_of_finiteDimensional _)
  have hspanD : affineSpan ℝ D = ⊤ := by
    rw [eq_top_iff, ← hspan]
    exact affineSpan_le.2 hcl
  have hDi : (interior D).Nonempty := hD.interior_nonempty_iff_affineSpan_eq_top.2 hspanD
  rw [hD.interior_closure_eq_interior_of_nonempty_interior hDi] at hUi
  exact hUi.trans interior_subset

/-- **Optimal plans lie on the graph of a gradient.** If `P` satisfies (3) relative to a convex
`S` (`PosDensityOnConvex`), every optimal plan `π` from `P` to `Q` with finite cost is
concentrated on the graph of `∇φ` for some `φ` convex on the interior of `S`. -/
theorem exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan (μH : Measure E)
    [μH.IsAddHaarMeasure] {P Q : Measure E} {S : Set E} (hP : PosDensityOnConvex μH P S)
    {π : Measure (E × E)} [IsFiniteMeasure π] (hπ : IsQuadOptimalPlan π P Q)
    (hfin : quadPlanCost π ≠ ∞) :
    ∃ φ : E → ℝ, ConvexOn ℝ (interior S) φ ∧ ∀ᵐ z ∂π, z.2 = gradient φ z.1 := by
  have hcm := isCyclicallyMonotone_support_of_isQuadOptimalPlan hπ hfin
  rcases π.support.eq_empty_or_nonempty with h0 | hne
  · refine ⟨0, convexOn_const 0 hP.convex.interior, ?_⟩
    rw [Measure.support_eq_empty_iff.1 h0]
    simp
  obtain ⟨D, ψ, hψ, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne hcm
  have hdense : interior S ⊆ closure D := by
    intro x hx
    rw [mem_closure_iff_nhds]
    intro U hU
    set V := interior U ∩ interior S
    have hV : IsOpen V := isOpen_interior.inter isOpen_interior
    have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.2 hU, hx⟩
    have hPV : 0 < P V := hP.pos_of_isOpen hV inter_subset_right ⟨x, hxV⟩
    have hπV : 0 < π (Prod.fst ⁻¹' V) := by
      rwa [← Measure.map_apply measurable_fst hV.measurableSet, hπ.1.map_fst]
    obtain ⟨q, hqV, hqs⟩ := Measure.nonempty_inter_support_of_pos hπV
    exact ⟨q.1, interior_subset hqV.1, (hsub q hqs).1⟩
  have hSD : interior S ⊆ D :=
    subset_of_subset_closure_of_convex hψ.2.1.1 isOpen_interior hdense
  have hφ : ConvexOn ℝ (interior S) ψ := hψ.2.1.subset hSD hP.convex.interior
  refine ⟨ψ, hφ, ?_⟩
  have hPint : ∀ᵐ x ∂P, x ∈ interior S := ae_iff.2 hP.measure_compl_interior
  have hPdiff : ∀ᵐ x ∂P, x ∈ interior S → DifferentiableAt ℝ ψ x :=
    hP.absolutelyContinuous.ae_le (ae_differentiableAt_of_convexOn μH isOpen_interior hφ)
  filter_upwards [Measure.support_mem_ae (μ := π), hπ.1.ae_fst hPint, hπ.1.ae_fst hPdiff]
    with z hzs hz1 hz2
  exact (gradient_eq_of_forall_add_inner_le (isOpen_interior.mem_nhds hz1) (hz2 hz1)
    fun w hw => (hsub z hzs).2 w (hSD hw)).symm

/-- **Uniqueness of the optimal plan.** If `P` satisfies (3) and `W₂(P, Q) < ∞`, any two
optimal plans from `P` to `Q` coincide. -/
theorem eq_of_isQuadOptimalPlan (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E}
    [IsProbabilityMeasure P] {S : Set E} (hP : PosDensityOnConvex μH P S)
    (hW : quadTransportCost P Q ≠ ∞) {π₁ π₂ : Measure (E × E)}
    (h₁ : IsQuadOptimalPlan π₁ P Q) (h₂ : IsQuadOptimalPlan π₂ P Q) : π₁ = π₂ := by
  set π₃ : Measure (E × E) := (2⁻¹ : ℝ≥0∞) • π₁ + (2⁻¹ : ℝ≥0∞) • π₂ with hπ₃
  have hmap : ∀ {f : E × E → E}, Measurable f →
      π₃.map f = (2⁻¹ : ℝ≥0∞) • π₁.map f + (2⁻¹ : ℝ≥0∞) • π₂.map f := fun hf => by
    rw [hπ₃, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]
    all_goals exact hf.aemeasurable
  have hhalf : ∀ R : Measure E, (2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R = R := fun R => by
    rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  have hc : IsCoupling π₃ P Q :=
    ⟨by rw [hmap measurable_fst, h₁.1.map_fst, h₂.1.map_fst, hhalf],
      by rw [hmap measurable_snd, h₁.1.map_snd, h₂.1.map_snd, hhalf]⟩
  have e₁ : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π₁ = quadTransportCost P Q := h₁.2
  have e₂ : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π₂ = quadTransportCost P Q := h₂.2
  have hcost : quadPlanCost π₃ = quadTransportCost P Q := by
    rw [quadPlanCost, hπ₃, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      e₁, e₂, smul_eq_mul, ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have : IsProbabilityMeasure π₃ := hc.isProbabilityMeasure_of_fst
  obtain ⟨φ, -, hφ⟩ := exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan μH hP ⟨hc, hcost⟩
    (by rw [hcost]; exact hW)
  have hac : ∀ s, π₃ s = 0 → π₁ s = 0 ∧ π₂ s = 0 := fun s hs => by
    simpa [hπ₃] using hs
  have hac₁ : π₁ ≪ π₃ := fun s hs => (hac s hs).1
  have hac₂ : π₂ ≪ π₃ := fun s hs => (hac s hs).2
  rw [h₁.1.eq_map_of_ae_eq (measurable_gradient_of_finiteDimensional φ) (hac₁.ae_le hφ),
    h₂.1.eq_map_of_ae_eq (measurable_gradient_of_finiteDimensional φ) (hac₂.ae_le hφ)]

/-- **Brenier's theorem.** Let `P` and `Q` be Borel probability measures on a
finite-dimensional real inner product space with `W₂(P, Q) < ∞`, and let `P` satisfy (3)
relative to a convex set `S` (`PosDensityOnConvex`). Then there are a function `φ₀` convex on
the interior of `S` and an optimal plan `π` from `P` to `Q` such that `π` is the unique optimal
plan, `π = (Id, ∇φ₀)_# P` (so `π` is concentrated on the graph of `∇φ₀`), and
`(∇φ₀)_# P = Q`. -/
theorem exists_brenier (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set E}
    (hP : PosDensityOnConvex μH P S) (hW : quadTransportCost P Q ≠ ∞) :
    ∃ (φ : E → ℝ) (π : ProbabilityMeasure (E × E)), ConvexOn ℝ (interior S) φ ∧
      IsQuadOptimalPlan (π : Measure (E × E)) P Q ∧
      (∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ z.1) ∧
      (π : Measure (E × E)) = P.map (fun x => (x, gradient φ x)) ∧
      P.map (gradient φ) = Q := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan P Q
  obtain ⟨φ, hφ, hgrad⟩ :=
    exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan μH hP hπ (by rw [hπ.2]; exact hW)
  have hmap := hπ.1.eq_map_of_ae_eq (measurable_gradient_of_finiteDimensional φ) hgrad
  refine ⟨φ, π, hφ, hπ, fun π' h' => eq_of_isQuadOptimalPlan μH hP hW h' hπ, hgrad, hmap, ?_⟩
  have hg : Measurable fun x : E => (x, gradient φ x) :=
    measurable_id.prodMk (measurable_gradient_of_finiteDimensional φ)
  rw [← hπ.1.map_snd, hmap, Measure.map_map measurable_snd hg]
  rfl

/-- Finite second moments give a finite transport cost: `W₂(P, Q) ≤ ‖x‖_{L²(P)} + ‖y‖_{L²(Q)}`
through the product coupling. -/
theorem quadTransportCost_ne_top {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    quadTransportCost P Q ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (quadTransportCost_le (isCoupling_prod P Q))
  rw [quadPlanCost_eq_quadPlanNorm_sq]
  refine ENNReal.pow_ne_top ?_
  have h1 : MemLp (fun z : E × E => z.1) 2 (P.prod Q) := by
    have h : MemLp id 2 ((P.prod Q).map Prod.fst) := by
      rw [(isCoupling_prod P Q).map_fst]; exact hP
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).1 h
  have h2 : MemLp (fun z : E × E => z.2) 2 (P.prod Q) := by
    have h : MemLp id 2 ((P.prod Q).map Prod.snd) := by
      rw [(isCoupling_prod P Q).map_snd]; exact hQ
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).1 h
  exact (h1.sub h2).eLpNorm_ne_top

/-- **Brenier's theorem under finite second moments**: `exists_brenier` with `W₂(P, Q) < ∞`
derived from `∫ ‖x‖² dP < ∞` and `∫ ‖y‖² dQ < ∞`. -/
theorem exists_brenier_of_memLp (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set E}
    (hP : PosDensityOnConvex μH P S) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    ∃ (φ : E → ℝ) (π : ProbabilityMeasure (E × E)), ConvexOn ℝ (interior S) φ ∧
      IsQuadOptimalPlan (π : Measure (E × E)) P Q ∧
      (∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ z.1) ∧
      (π : Measure (E × E)) = P.map (fun x => (x, gradient φ x)) ∧
      P.map (gradient φ) = Q :=
  exists_brenier μH hP (quadTransportCost_ne_top hP2 hQ2)

end Brenier

/-! ### Non-vacuity -/

section Examples

theorem memLp_id_two_uniformIcc01 : MemLp id 2 uniformIcc01 :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
    integrable_sq_uniformIcc01

/-- Non-vacuity of Brenier's theorem: `P` uniform on `[0, 1]` (condition (3) relative to
`[0, 1]`) and `Q = δ₀`. Some `φ` convex on `(0, 1)` has `(Id, ∇φ)_# P` as the unique optimal
plan, and `∇φ` pushes `P` to `δ₀`. -/
theorem exists_brenier_uniformIcc01_dirac :
    ∃ (φ : ℝ → ℝ) (π : ProbabilityMeasure (ℝ × ℝ)), ConvexOn ℝ (interior (Icc 0 1)) φ ∧
      IsQuadOptimalPlan (π : Measure (ℝ × ℝ)) uniformIcc01 (Measure.dirac 0) ∧
      (∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' uniformIcc01 (Measure.dirac 0) → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 = gradient φ z.1) ∧
      (π : Measure (ℝ × ℝ)) = uniformIcc01.map (fun x => (x, gradient φ x)) ∧
      uniformIcc01.map (gradient φ) = Measure.dirac 0 :=
  exists_brenier_of_memLp volume posDensityOnConvex_uniformIcc01 memLp_id_two_uniformIcc01
    (memLp_dirac (by simp))

/-- Non-vacuity of Brenier's theorem with `Q = P` uniform on `[0, 1]`. -/
theorem exists_brenier_uniformIcc01_self :
    ∃ (φ : ℝ → ℝ) (π : ProbabilityMeasure (ℝ × ℝ)), ConvexOn ℝ (interior (Icc 0 1)) φ ∧
      IsQuadOptimalPlan (π : Measure (ℝ × ℝ)) uniformIcc01 uniformIcc01 ∧
      (∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' uniformIcc01 uniformIcc01 → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 = gradient φ z.1) ∧
      (π : Measure (ℝ × ℝ)) = uniformIcc01.map (fun x => (x, gradient φ x)) ∧
      uniformIcc01.map (gradient φ) = uniformIcc01 :=
  exists_brenier_of_memLp volume posDensityOnConvex_uniformIcc01 memLp_id_two_uniformIcc01
    memLp_id_two_uniformIcc01

end Examples

end EmpiricalProcess.DelBarrioLoubes
