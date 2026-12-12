/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesFiniteCost
import EmpiricalProcess.Literature.DelBarrioLoubesMintyHilbert

/-!
# Optimal plans and Kantorovich duality for the quadratic cost in separable Hilbert spaces

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, work on `ℝᵈ` and quote Kantorovich duality
(display (2), p. 930) and the existence of optimal plans. Elsewhere in this library these are
proved on finite-dimensional real inner product spaces. This file proves them on every separable
real Hilbert space (a Polish space), where probability measures are tight and Prokhorov's
theorem applies.

## Main declarations

* `exists_isQuadOptimalPlan_of_completeSpace` — **existence of an optimal plan** for the
  quadratic cost between any two Borel probability measures (any complete separable normed
  additive group).
* `isCyclicallyMonotone_support_of_isQuadOptimalPlan_of_secondCountable` — the support of an
  optimal plan with finite cost is cyclically monotone (any separable real inner product space).
* `exists_isProperLSCConvex_ae_mem_subdiffOn_of_secondCountable` — such a plan is carried by the
  graph of the subdifferential of a proper lower semicontinuous convex function.
* `isQuadOptimalPlan_iff_isCyclicallyMonotone_support_of_secondCountable` — a coupling with
  finite cost is optimal if and only if its support is cyclically monotone (no moments).
* `quadKantorovichDuality_of_memLp_of_completeSpace` — **Kantorovich duality with attainment**
  (display (2), p. 930) for finite second moments: `QuadKantorovichDuality P Q`.
* `quadTransportCost_eq_iSup_isBoundedQuadCostPair_of_completeSpace`,
  `exists_quadCostPotentials_of_ne_top_of_completeSpace` — Kantorovich duality without moment
  assumptions when `W₂²(P, Q) < ∞` (bounded pairs; attainment by measurable potentials).
* `separableSpace_l2` — `ℓ²(ℕ)` is separable.
* Non-vacuity: `quadKantorovichDuality_segment_l2_example` — with ambient space `ℓ²(ℕ)` and
  any Borel σ-algebra on it, two uniform laws on segments `{t v : t ∈ [0, 1]}`,
  `{t w : t ∈ [0, 1]}` satisfy the hypotheses, and both forms of the duality hold.

## Method

The finite-dimensional proofs carry over once tightness of each probability measure is
available: in a complete separable metric space every finite Borel measure is tight
(`isTightMeasureSet_singleton`), the set of couplings of `P` and `Q` is tight, Prokhorov's
theorem gives a weakly convergent subsequence of nearly optimal couplings, and lower
semicontinuity of the cost under weak convergence makes the limit optimal. Cyclical
monotonicity of the support of an optimal plan (a local mass-exchange argument) and
Rockafellar's theorem need no dimension assumption; the duality then follows from the
potentials of `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse` (finite second
moments) and `EmpiricalProcess.Literature.DelBarrioLoubesFiniteCost` (finite cost only).

## Scope

* No literature result enters as a hypothesis.
* The duality without moments in this file assumes `W₂²(P, Q) < ∞`.
  `quadTransportCost_eq_iSup_isBoundedQuadCostPair_extended` gives the bounded-potential
  equality for arbitrary Borel probability marginals, including infinite transport cost.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

section Existence

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Lower semicontinuity of the quadratic cost under weak convergence of plans. -/
private theorem hd_quadPlanCost_le_liminf {πs : ℕ → ProbabilityMeasure (E × E)}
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

omit [InnerProductSpace ℝ E] in
/-- **Existence of an optimal plan** for the quadratic cost between any two Borel probability
measures on a complete separable normed additive group (for instance a separable real Hilbert
space or a separable Banach space). -/
theorem exists_isQuadOptimalPlan_of_completeSpace (P Q : Measure E) [IsProbabilityMeasure P]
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
          hd_quadPlanCost_le_liminf hlim
      _ = W := (htend.comp hφ.tendsto_atTop).liminf_eq
  exact ⟨π', hcoup, le_antisymm hle (quadTransportCost_le hcoup)⟩


end Existence

/-! ### Cyclical monotonicity of the support of an optimal plan -/

section CyclicMonotone

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem hd_eventually_forall_ball {α : Type*} [PseudoMetricSpace α] {p : α → Prop}
    {a : α} (h : ∀ᶠ z in 𝓝 a, p z) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ball a δ, p z := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz using hball z (ball_subset_ball hδ.2.le hz)

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The cost difference along a cycle:
`∑ ‖xᵢ − yᵢ‖² − ∑ ‖x_{i+1} − yᵢ‖² = 2 ∑ ⟪yᵢ, x_{i+1} − xᵢ⟫`. -/
private theorem hd_sum_cost_sub_sum_cost {m : ℕ} (x t : Fin (m + 1) → E) :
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

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem hd_enorm_sub_sq (z : E × E) :
    ‖z.1 - z.2‖ₑ ^ 2 = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [CompleteSpace E] in
/-- **The support of an optimal plan with finite cost is cyclically monotone**: for points
`(xᵢ, yᵢ)`, `i = 0, …, m`, of the support of an optimal plan `π` from `P` to `Q` with
`∫ ‖x − y‖² dπ < ∞`, `∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ ≤ 0` (indices modulo `m + 1`). -/
theorem isCyclicallyMonotone_support_of_isQuadOptimalPlan_of_secondCountable {P Q : Measure E}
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
    refine eventually_all.2 fun i =>
      (hd_eventually_forall_ball ?_).and (hd_eventually_forall_ball ?_)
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
          rw [hd_enorm_sub_sq]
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
          rw [hd_enorm_sub_sq]
          exact ENNReal.ofReal_le_ofReal ((hδ i).2 z hz).le
      _ = ENNReal.ofReal (U i) := by rw [lintegral_const, measure_univ, mul_one]
  have hsumLU : ∑ i, U i < ∑ i, L i := by
    have hid := hd_sum_cost_sub_sum_cost x t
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

section Duality

omit [CompleteSpace E] in
/-- An optimal plan with finite cost is concentrated on the graph of the subdifferential of a
proper lower semicontinuous convex function (separable real inner product space). -/
theorem exists_isProperLSCConvex_ae_mem_subdiffOn_of_secondCountable {P Q : Measure E}
    {π : Measure (E × E)} [IsFiniteMeasure π] (hπ : IsQuadOptimalPlan π P Q)
    (hfin : quadPlanCost π ≠ ∞) :
    ∃ (D : Set E) (ψ : E → ℝ), IsProperLSCConvex D ψ ∧
      ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1 := by
  rcases π.support.eq_empty_or_nonempty with h0 | hne
  · refine ⟨univ, fun x => ‖x‖ ^ 2 / 2, isProperLSCConvex_halfSqNorm, ?_⟩
    rw [Measure.support_eq_empty_iff.1 h0]
    simp
  obtain ⟨D, ψ, hψ, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne
    (isCyclicallyMonotone_support_of_isQuadOptimalPlan_of_secondCountable hπ hfin)
  refine ⟨D, ψ, hψ, ?_⟩
  filter_upwards [Measure.support_mem_ae (μ := π)] with z hz using hsub z hz

omit [CompleteSpace E] in
/-- **Optimal plans with finite cost are those with cyclically monotone support** (separable
real inner product space, no moment assumption). -/
theorem isQuadOptimalPlan_iff_isCyclicallyMonotone_support_of_secondCountable
    {P Q : Measure E} {π : Measure (E × E)} [IsProbabilityMeasure P] (hπ : IsCoupling π P Q)
    (hfin : quadPlanCost π ≠ ∞) :
    IsQuadOptimalPlan π P Q ↔ IsCyclicallyMonotone (fun x => {y | (x, y) ∈ π.support}) := by
  have := hπ.isProbabilityMeasure_of_fst
  exact ⟨fun h => isCyclicallyMonotone_support_of_isQuadOptimalPlan_of_secondCountable h hfin,
    fun h => isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone_of_ne_top hπ hfin h
      Measure.support_mem_ae⟩

omit [CompleteSpace E] in
private theorem hd_integrable_inner_of_isCoupling {P Q : Measure E} {π : Measure (E × E)}
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    Integrable (fun z : E × E => ⟪z.1, z.2⟫) π := by
  have m1 : MemLp (fun z : E × E => z.1) 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by rw [hπ.map_fst]; exact hP2
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).1 h
  have m2 : MemLp (fun z : E × E => z.2) 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by rw [hπ.map_snd]; exact hQ2
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).1 h
  have h1 := (memLp_two_iff_integrable_sq_norm m1.aestronglyMeasurable).1 m1
  have h2 := (memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2
  refine (h1.add h2).mono' (continuous_fst.inner continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show ‖⟪z.1, z.2⟫‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  rw [Real.norm_eq_abs]
  have h3 := abs_real_inner_le_norm z.1 z.2
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), norm_nonneg z.1, norm_nonneg z.2]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private theorem hd_quadPlanCost_ne_top_of_memLp {P Q : Measure E} {π : Measure (E × E)}
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    quadPlanCost π ≠ ∞ := by
  have m1 : MemLp (fun z : E × E => z.1) 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by rw [hπ.map_fst]; exact hP2
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).1 h
  have m2 : MemLp (fun z : E × E => z.2) 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by rw [hπ.map_snd]; exact hQ2
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).1 h
  have m := m1.sub m2
  have hi := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m
  have hlt := hi.lintegral_lt_top
  rw [quadPlanCost]
  refine (lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hlt).ne
  exact hd_enorm_sub_sq z

/-- **Kantorovich duality with attainment** (display (2), p. 930) on a separable real Hilbert
space: for Borel probability measures `P`, `Q` with finite second moments, some coupling `π` and
some dual-feasible pair `(φ, ψ)` have `J(φ, ψ) = ∫ ⟪x, y⟫ dπ`. -/
theorem quadKantorovichDuality_of_memLp_of_completeSpace {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP2 : MemLp id 2 P)
    (hQ2 : MemLp id 2 Q) : QuadKantorovichDuality P Q := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan_of_completeSpace P Q
  have hfin : quadPlanCost (π : Measure (E × E)) ≠ ∞ := by
    rw [hπ.2]
    exact ne_top_of_le_ne_top (hd_quadPlanCost_ne_top_of_memLp (isCoupling_prod P Q) hP2 hQ2)
      (quadTransportCost_le (isCoupling_prod P Q))
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn_of_secondCountable hπ hfin
  obtain ⟨φ₀, ψ₀, hf, heq⟩ := exists_isQuadDualFeasible_of_ae_mem_subdiffOn hπ.1 hP2 hQ2 hsub
  exact ⟨π, φ₀, ψ₀, hπ.1, hd_integrable_inner_of_isCoupling hπ.1 hP2 hQ2, hf,
    by rw [hf.quadDualValue_eq hπ.1]; exact integral_congr_ae heq⟩

/-- **Attainment in the dual problem without moments** (separable real Hilbert space): if
`W₂²(P, Q) < ∞`, some optimal plan `π` and measurable real potentials `u`, `v` have
`u x + v y ≤ ‖x − y‖²` on a product `SP × SQ` of sets of full `P`- and `Q`-measure and
`u x + v y = ‖x − y‖²` for `π`-almost every `(x, y)`. -/
theorem exists_quadCostPotentials_of_ne_top_of_completeSpace (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hW : quadTransportCost P Q ≠ ∞) :
    ∃ (π : Measure (E × E)) (u v : E → ℝ) (SP SQ : Set E), IsQuadOptimalPlan π P Q ∧
      Measurable u ∧ Measurable v ∧ P SPᶜ = 0 ∧ Q SQᶜ = 0 ∧
      (∀ x ∈ SP, ∀ y ∈ SQ, u x + v y ≤ ‖x - y‖ ^ 2) ∧
      ∀ᵐ z ∂π, u z.1 + v z.2 = ‖z.1 - z.2‖ ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan_of_completeSpace P Q
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn_of_secondCountable hπ
    (by rw [hπ.2]; exact hW)
  obtain ⟨u, v, SP, SQ, hum, hvm, -, -, hP, hQ, hle, hae⟩ :=
    exists_quadCostPotentials_of_ae_mem_subdiffOn hπ.1 hsub
  exact ⟨π, u, v, SP, SQ, hπ, hum, hvm, hP, hQ, hle, hae.mono fun z hz => hz.2.2⟩

/-- **Kantorovich duality without moment assumptions** (separable real Hilbert space): if
`W₂²(P, Q) < ∞`, then `W₂²(P, Q) = sup (∫ u dP + ∫ v dQ)` over bounded measurable `u`, `v` with
`u x + v y ≤ ‖x − y‖²` for all `x, y`. -/
theorem quadTransportCost_eq_iSup_isBoundedQuadCostPair_of_completeSpace (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hW : quadTransportCost P Q ≠ ∞) :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  refine le_antisymm ?_ iSup_isBoundedQuadCostPair_le_quadTransportCost
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan_of_completeSpace P Q
  have hfin : quadPlanCost (π : Measure (E × E)) ≠ ∞ := by rw [hπ.2]; exact hW
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn_of_secondCountable hπ hfin
  obtain ⟨u, v, hpair, hlim⟩ :=
    exists_isBoundedQuadCostPair_tendsto_of_ae_mem_subdiffOn hπ.1 hfin hsub
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_toReal hfin, hπ.2] at h
  exact le_of_tendsto' h fun n =>
    le_iSup₂_of_le (f := fun u v => ⨆ (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q)) (u n) (v n) (le_iSup_of_le (hpair n) le_rfl)

end Duality

section Example

/-- `ℓ²(ℕ)` is separable: finite sums `∑ᵢ fᵢ eᵢ` of the coordinate vectors are dense. -/
theorem separableSpace_l2 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) := by
  classical
  set s : Set (lp (fun _ : ℕ => ℝ) 2) :=
    range fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) with hs
  have hsep : TopologicalSpace.IsSeparable s := (countable_range _).isSeparable
  have hcl : closure (Submodule.span ℝ s : Set (lp (fun _ : ℕ => ℝ) 2)) = univ := by
    refine eq_univ_of_forall fun f => ?_
    have h := (lp.hasSum_single (p := 2) (by norm_num) f).tendsto_sum_nat
    refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : lp.single (E := fun _ : ℕ => ℝ) 2 i (f i) =
        f i • lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hcl]
  exact hsep.span.closure

private local instance l2SecondCountable :
    SecondCountableTopology (lp (fun _ : ℕ => ℝ) 2) := by
  have := separableSpace_l2
  infer_instance

/-- Non-vacuity with ambient space `ℓ²(ℕ)` (infinite-dimensional and separable:
`not_finiteDimensional_l2`, `separableSpace_l2`), for any Borel σ-algebra on it (the binders
`[MeasurableSpace _] [BorelSpace _]`; `borel _` is one instance): for any `v`, `w`, the
uniform laws `P`, `Q` on the segments `{t v : t ∈ [0, 1]}` and `{t w : t ∈ [0, 1]}` have finite
second moments, Kantorovich duality with attainment holds, and `W₂²(P, Q)` is the supremum of
`∫ u dP + ∫ v dQ` over bounded dual pairs. Both laws live in the finite-dimensional subspace
`span {v, w}`; only the ambient space is infinite-dimensional. -/
theorem quadKantorovichDuality_segment_l2_example
    [MeasurableSpace (lp (fun _ : ℕ => ℝ) 2)] [BorelSpace (lp (fun _ : ℕ => ℝ) 2)]
    (v w : lp (fun _ : ℕ => ℝ) 2) :
    MemLp id 2 (uniformIcc01.map fun t : ℝ => t • v) ∧
      MemLp id 2 (uniformIcc01.map fun t : ℝ => t • w) ∧
      QuadKantorovichDuality (uniformIcc01.map fun t : ℝ => t • v)
        (uniformIcc01.map fun t : ℝ => t • w) ∧
      quadTransportCost (uniformIcc01.map fun t : ℝ => t • v)
        (uniformIcc01.map fun t : ℝ => t • w) =
        ⨆ (u₁ : lp (fun _ : ℕ => ℝ) 2 → ℝ) (u₂ : lp (fun _ : ℕ => ℝ) 2 → ℝ)
          (_ : IsBoundedQuadCostPair _ u₁ u₂),
          ENNReal.ofReal (∫ x, u₁ x ∂(uniformIcc01.map fun t : ℝ => t • v) +
            ∫ y, u₂ y ∂(uniformIcc01.map fun t : ℝ => t • w)) := by
  have hmem : ∀ z : lp (fun _ : ℕ => ℝ) 2, MemLp id 2 (uniformIcc01.map fun t : ℝ => t • z) := by
    intro z
    have hm : Measurable fun t : ℝ => t • z := by fun_prop
    refine (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 ?_
    have e : (fun t : ℝ => t • z) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z := by
      ext t; simp
    rw [e]
    exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z).comp_memLp'
      memLp_id_two_uniformIcc01
  have hW : quadTransportCost (uniformIcc01.map fun t : ℝ => t • v)
      (uniformIcc01.map fun t : ℝ => t • w) ≠ ∞ :=
    ne_top_of_le_ne_top (hd_quadPlanCost_ne_top_of_memLp (isCoupling_prod _ _) (hmem v) (hmem w))
      (quadTransportCost_le (isCoupling_prod _ _))
  exact ⟨hmem v, hmem w, quadKantorovichDuality_of_memLp_of_completeSpace (hmem v) (hmem w),
    quadTransportCost_eq_iSup_isBoundedQuadCostPair_of_completeSpace _ _ hW⟩

/-- The Borel σ-algebra discharges the instance binders of
`quadKantorovichDuality_segment_l2_example`. -/
example : @BorelSpace (lp (fun _ : ℕ => ℝ) 2) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl

end Example

end EmpiricalProcess.DelBarrioLoubes
