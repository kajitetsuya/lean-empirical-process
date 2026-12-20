/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesHilbertDuality
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extended quadratic transport duality on separable Hilbert spaces

Del Barrio and Loubes (2019), *Central limit theorems for empirical transportation cost
in general dimension*, Annals of Probability 47, p. 930, discusses Kantorovich duality.
The bounded-potential formulation for the nonnegative quadratic cost extends to
arbitrary Borel probability marginals on a complete separable real Hilbert space,
including infinite transport cost. Closed-ball projections reduce the problem to
bounded marginals, and tightness of the resulting plans preserves the original
marginals in the weak limit.
-/

namespace EmpiricalProcess.DelBarrioLoubes

noncomputable section

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def projectionBall (n : ℕ) : Set E := closedBall 0 ((n : ℝ) + 1)

private theorem exists_ballProjection (n : ℕ) (x : E) :
    ∃ p ∈ projectionBall (E := E) n,
      ‖x - p‖ = ⨅ w : projectionBall (E := E) n, ‖x - (w : E)‖ := by
  apply exists_norm_eq_iInf_of_complete_convex
  · exact ⟨0, by simp only [projectionBall, mem_closedBall, dist_self]; positivity⟩
  · exact isClosed_closedBall.isComplete
  · exact convex_closedBall 0 _

private def ballProjection (n : ℕ) (x : E) : E := (exists_ballProjection n x).choose

private theorem ballProjection_mem (n : ℕ) (x : E) : ballProjection n x ∈ projectionBall n :=
  (exists_ballProjection n x).choose_spec.1

private theorem ballProjection_inner (n : ℕ) (x : E) :
    ∀ w ∈ projectionBall n, ⟪x - ballProjection n x, w - ballProjection n x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero (convex_closedBall 0 _) (ballProjection_mem n x)).mp
    (exists_ballProjection n x).choose_spec.2

private theorem ballProjection_lipschitz (n : ℕ) : LipschitzWith 1 (ballProjection (E := E) n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let p := ballProjection n x
  let q := ballProjection n y
  have h1 := ballProjection_inner n x q (ballProjection_mem n y)
  have h2 := ballProjection_inner n y p (ballProjection_mem n x)
  have he : ⟪x - p, q - p⟫ + ⟪y - q, p - q⟫ =
      ‖p - q‖ ^ 2 - ⟪x - y, p - q⟫ := by
    rw [norm_sub_sq_real]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm q p]
    ring
  have hbound : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    nlinarith [real_inner_le_norm (x - y) (p - q)]
  by_cases hz : ‖p - q‖ = 0
  · simp [p, q, hz]
  · have hpq : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    by_contra hn
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hpq
    nlinarith

private theorem norm_ballProjection_le (n : ℕ) (x : E) :
    ‖ballProjection n x‖ ≤ (n : ℝ) + 1 := by
  simpa only [projectionBall, mem_closedBall, dist_zero_right] using ballProjection_mem n x

private theorem ballProjection_eq_self (n : ℕ) {x : E} (hx : x ∈ projectionBall n) :
    ballProjection n x = x := by
  have h := ballProjection_inner n x x hx
  rw [real_inner_self_eq_norm_sq] at h
  have hz : ‖x - ballProjection n x‖ = 0 := by nlinarith [norm_nonneg (x - ballProjection n x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

private theorem eventually_ballProjection_eq (x : E) :
    ∀ᶠ n : ℕ in atTop, ballProjection n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
  apply ballProjection_eq_self n
  change dist x 0 ≤ (n : ℝ) + 1
  rw [dist_zero_right]
  linarith

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private def projectedLaw (P : ProbabilityMeasure E) (n : ℕ) : ProbabilityMeasure E :=
  P.map (ballProjection n)

private theorem memLp_projectedLaw (P : ProbabilityMeasure E) (n : ℕ) :
    MemLp id 2 (projectedLaw P n : Measure E) := by
  apply (memLp_map_measure_iff aestronglyMeasurable_id
    (ballProjection_lipschitz n).continuous.measurable.aemeasurable).mpr
  exact MemLp.of_bound (ballProjection_lipschitz n).continuous.aestronglyMeasurable
    ((n : ℝ) + 1) (ae_of_all _ fun x => norm_ballProjection_le n x)

omit [SecondCountableTopology E] in
private theorem tendsto_projectedLaw (P : ProbabilityMeasure E) :
    Tendsto (projectedLaw P) atTop (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h := tendsto_integral_of_dominated_convergence (μ := (P : Measure E))
    (F := fun n x => f (ballProjection n x)) (f := fun x => f x)
    (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (ballProjection_lipschitz n).continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _)
    (ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((eventually_ballProjection_eq x).mono fun n hn => by
        change f x = f (ballProjection n x)
        rw [hn]))
  have he : ∀ n, (∫ x, f x ∂(projectedLaw P n : Measure E)) =
      ∫ x, f (ballProjection n x) ∂(P : Measure E) := by
    intro n
    exact integral_map (ballProjection_lipschitz n).continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simpa only [he] using h

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private theorem extended_cost_ne_top_of_memLp {P Q : Measure E} {π : Measure (E × E)}
    (hπ : IsCoupling π P Q) (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    quadPlanCost π ≠ ∞ := by
  have m1 : MemLp (fun z : E × E => z.1) 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by rw [hπ.map_fst]; exact hP
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have m2 : MemLp (fun z : E × E => z.2) 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by rw [hπ.map_snd]; exact hQ
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have m := m1.sub m2
  have hi := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have hlt := hi.lintegral_lt_top
  rw [quadPlanCost]
  refine (lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hlt).ne
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private theorem projectedCost_ne_top (P Q : ProbabilityMeasure E) (n : ℕ) :
    quadTransportCost (projectedLaw P n : Measure E) (projectedLaw Q n : Measure E) ≠ ∞ :=
  ne_top_of_le_ne_top (extended_cost_ne_top_of_memLp (isCoupling_prod _ _)
    (memLp_projectedLaw P n) (memLp_projectedLaw Q n))
    (quadTransportCost_le (isCoupling_prod _ _))

omit [InnerProductSpace ℝ E] in
private theorem extended_tight_range_of_tendsto {μs : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μs n : Measure E)) := by
  have hK := h.isCompact_insert_range
  have hcl : IsCompact (closure (range μs)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hK.isClosed)
  refine (isTightMeasureSet_of_isCompact_closure hcl).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μs n, ⟨n, rfl⟩, rfl⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem extended_cost_le_liminf {πs : ℕ → ProbabilityMeasure (E × E)}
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

omit [SecondCountableTopology E] in
private theorem costPair_comp_ballProjection (n : ℕ) {u v : E → ℝ}
    (h : IsBoundedQuadCostPair E u v) :
    IsBoundedQuadCostPair E (fun x => u (ballProjection n x))
      (fun y => v (ballProjection n y)) := by
  obtain ⟨Cu, hCu⟩ := h.2.2.1
  obtain ⟨Cv, hCv⟩ := h.2.2.2.1
  refine ⟨h.1.comp (ballProjection_lipschitz n).continuous.measurable,
    h.2.1.comp (ballProjection_lipschitz n).continuous.measurable,
    ⟨Cu, fun x => hCu _⟩, ⟨Cv, fun y => hCv _⟩, fun x y => ?_⟩
  refine (h.2.2.2.2 _ _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (ballProjection_lipschitz n).dist_le_mul x y

/-- Extended Kantorovich duality for the nonnegative quadratic cost on any complete
separable real Hilbert space: for arbitrary Borel probability marginals, including
infinite transport cost, `W₂²(P,Q)` is the supremum of `∫u dP+∫v dQ` over bounded
measurable potentials satisfying `u(x)+v(y) ≤ ‖x−y‖²` globally. This extends the
quadratic dual problem discussed by del Barrio and Loubes (2019), p. 930. -/
theorem quadTransportCost_eq_iSup_isBoundedQuadCostPair_extended (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ)
      (_ : IsBoundedQuadCostPair E u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  let PP : ProbabilityMeasure E := ⟨P, inferInstance⟩
  let QQ : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  set S := ⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
    ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) with hS
  apply le_antisymm ?_ iSup_isBoundedQuadCostPair_le_quadTransportCost
  have hcost : ∀ n, quadTransportCost (projectedLaw PP n : Measure E)
      (projectedLaw QQ n : Measure E) ≤ S := by
    intro n
    rw [quadTransportCost_eq_iSup_isBoundedQuadCostPair_of_completeSpace _ _
      (projectedCost_ne_top PP QQ n)]
    refine iSup₂_le fun u v => iSup_le fun huv => ?_
    have hp := costPair_comp_ballProjection n huv
    have heP : (∫ x, u x ∂(projectedLaw PP n : Measure E)) =
        ∫ x, u (ballProjection n x) ∂P :=
      integral_map (ballProjection_lipschitz n).continuous.measurable.aemeasurable
        huv.1.aestronglyMeasurable
    have heQ : (∫ y, v y ∂(projectedLaw QQ n : Measure E)) =
        ∫ y, v (ballProjection n y) ∂Q :=
      integral_map (ballProjection_lipschitz n).continuous.measurable.aemeasurable
        huv.2.1.aestronglyMeasurable
    rw [heP, heQ]
    exact le_iSup₂_of_le (fun x => u (ballProjection n x))
      (fun y => v (ballProjection n y)) (le_iSup_of_le hp le_rfl)
  have hex : ∀ n, ∃ π : ProbabilityMeasure (E × E),
      IsQuadOptimalPlan (π : Measure (E × E)) (projectedLaw PP n) (projectedLaw QQ n) :=
    fun n => exists_isQuadOptimalPlan_of_completeSpace _ _
  choose π hπ using hex
  have hπcost : ∀ n, quadPlanCost (π n : Measure (E × E)) ≤ S := by
    intro n
    rw [(hπ n).2]
    exact hcost n
  have htight : IsTightMeasureSet (range fun n => (π n : Measure (E × E))) := by
    refine IsTightMeasureSet.prodMk
      ((extended_tight_range_of_tendsto (tendsto_projectedLaw PP)).subset ?_)
      ((extended_tight_range_of_tendsto (tendsto_projectedLaw QQ)).subset ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hπ n).1.map_fst.symm⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hπ n).1.map_snd.symm⟩
  have hcomp : IsCompact (closure (range π)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨π', -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := π)
    (fun n => subset_closure ⟨n, rfl⟩)
  have hmarg : ∀ {f : E × E → E} (hf : Continuous f) {R : ProbabilityMeasure E}
      {Rs : ℕ → ProbabilityMeasure E}, Tendsto Rs atTop (𝓝 R) →
      (∀ n, (π n : Measure (E × E)).map f = Rs n) → (π' : Measure (E × E)).map f = R := by
    intro f hf R Rs hR hRs
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hf
    have heq : (fun k => ((π ∘ φ) k).map f) = fun k => Rs (φ k) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      exact hRs (φ k)
    rw [heq] at h1
    have he := congrArg (fun ν : ProbabilityMeasure E => (ν : Measure E))
      (tendsto_nhds_unique h1 (hR.comp hφ.tendsto_atTop))
    simpa only [ProbabilityMeasure.toMeasure_map] using he
  have hcoup : IsCoupling (π' : Measure (E × E)) P Q :=
    ⟨hmarg continuous_fst (tendsto_projectedLaw PP) (fun n => (hπ n).1.map_fst),
      hmarg continuous_snd (tendsto_projectedLaw QQ) (fun n => (hπ n).1.map_snd)⟩
  exact (quadTransportCost_le hcoup).trans ((extended_cost_le_liminf hlim).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun k => hπcost (φ k)).frequently))

omit [InnerProductSpace ℝ E] in
private theorem cost_eq_top_of_not_memLp_left (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ¬ MemLp id 2 P) (hQ : MemLp id 2 Q) :
    quadTransportCost P Q = ∞ := by
  by_contra hW
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan_of_completeSpace P Q
  have hfin : quadPlanCost (π : Measure (E × E)) ≠ ∞ := by rw [hπ.2]; exact hW
  have hfin' : (∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂(π : Measure (E × E))) ≠ ∞ := by
    convert hfin using 1
    apply lintegral_congr
    intro z
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hi : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) (π : Measure (E × E)) := by
    have h := integrable_toReal_of_lintegral_ne_top
      (f := fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) (by fun_prop) hfin'
    exact h.congr (ae_of_all _ fun z => ENNReal.toReal_ofReal (by positivity))
  have md : MemLp (fun z : E × E => z.1 - z.2) 2 (π : Measure (E × E)) :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_fst.sub continuous_snd).aestronglyMeasurable).mpr hi
  have ms : MemLp (fun z : E × E => z.2) 2 (π : Measure (E × E)) := by
    have h : MemLp id 2 ((π : Measure (E × E)).map Prod.snd) := by
      rw [hπ.1.map_snd]
      exact hQ
    exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have mf : MemLp (fun z : E × E => z.1) 2 (π : Measure (E × E)) := by
    convert md.add ms using 1
    funext z
    simp
  apply hP
  have h := (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr mf
  rwa [hπ.1.map_fst] at h

/-- A non-Dirac infinite-cost instance of extended quadratic duality: the dyadic
heavy-tailed source and the uniform target on `[0,1]` are both non-Dirac probabilities,
their transport cost is infinite, and the bounded globally feasible dual supremum
equals that infinite cost. -/
theorem quadTransportCost_dyadic_uniform_extended_duality :
    (∀ a : ℝ, dyadicHeavyTailLaw ≠ Measure.dirac a) ∧
    (∀ a : ℝ, uniformIcc01 ≠ Measure.dirac a) ∧
    quadTransportCost dyadicHeavyTailLaw uniformIcc01 = ∞ ∧
    quadTransportCost dyadicHeavyTailLaw uniformIcc01 =
      ⨆ (u : ℝ → ℝ) (v : ℝ → ℝ) (_ : IsBoundedQuadCostPair ℝ u v),
        ENNReal.ofReal (∫ x, u x ∂dyadicHeavyTailLaw + ∫ y, v y ∂uniformIcc01) := by
  have hP : ∀ a : ℝ, dyadicHeavyTailLaw ≠ Measure.dirac a := by
    intro a heq
    apply not_memLp_two_dyadicHeavyTailLaw
    rw [heq]
    exact memLp_dirac (by simp)
  have hQ : ∀ a : ℝ, uniformIcc01 ≠ Measure.dirac a := by
    intro a heq
    have h := measure_singleton a (μ := uniformIcc01)
    rw [heq] at h
    simp at h
  exact ⟨hP, hQ, cost_eq_top_of_not_memLp_left _ _ not_memLp_two_dyadicHeavyTailLaw
    memLp_id_two_uniformIcc01,
    quadTransportCost_eq_iSup_isBoundedQuadCostPair_extended _ _⟩

end

end EmpiricalProcess.DelBarrioLoubes
