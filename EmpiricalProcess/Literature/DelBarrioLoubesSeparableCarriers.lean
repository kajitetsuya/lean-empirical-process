/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesExtendedDuality
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Cardinality
import EmpiricalProcess.Donsker.Rademacher

/-!
# Quadratic duality for separably carried laws on an arbitrary Hilbert space

The bounded-potential quadratic dual problem of del Barrio and Loubes (2019), p. 930,
extends to an ambient complete real Hilbert space when both probability laws are
carried by separable sets. The identity is assumed almost everywhere strongly
measurable under each law. A common closed separable linear subspace then carries
both laws, and its orthogonal projection transfers bounded globally feasible pairs
to the ambient space.

The coupling space carries the product of the two marginal Borel σ-algebras.
Measurable embeddings of the closed subspace give the lifted-cost integral identity,
with an arbitrary ambient integrand.
-/

namespace EmpiricalProcess.DelBarrioLoubes

noncomputable section

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [BorelSpace E] in
private theorem exists_closed_separable_carrier (P Q : Measure E)
    (hP : AEStronglyMeasurable id P) (hQ : AEStronglyMeasurable id Q) :
    ∃ K : Submodule ℝ E, IsClosed (K : Set E) ∧ TopologicalSpace.IsSeparable (K : Set E) ∧
      (∀ᵐ x ∂P, x ∈ K) ∧ ∀ᵐ x ∂Q, x ∈ K := by
  obtain ⟨A, hA, ha⟩ := hP.isSeparable_ae_range
  obtain ⟨B, hB, hb⟩ := hQ.isSeparable_ae_range
  let K := (Submodule.span ℝ (A ∪ B)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set E) :=
    (hA.union hB).span.closure
  refine ⟨K, Submodule.isClosed_topologicalClosure _, hsep, ?_, ?_⟩
  · filter_upwards [ha] with x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hx))
  · filter_upwards [hb] with x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr hx))

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
private theorem carrier_bounded_weak_duality (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {u v : E → ℝ} (h : IsBoundedQuadCostPair E u v)
    {π : Measure (E × E)} (hπ : IsCoupling π P Q) :
    ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) ≤ quadPlanCost π := by
  have := hπ.isProbabilityMeasure_of_fst
  obtain ⟨Cu, hCu⟩ := h.2.2.1
  obtain ⟨Cv, hCv⟩ := h.2.2.2.1
  have hu : Integrable u P := Integrable.of_bound h.1.aestronglyMeasurable Cu
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hCu x)
  have hv : Integrable v Q := Integrable.of_bound h.2.1.aestronglyMeasurable Cv
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hCv y)
  have h1 := hπ.integral_fst hu
  have h2 := hπ.integral_snd hv
  let F : E × E → ℝ := fun z => u z.1 + v z.2
  have hi : Integrable F π := h1.1.add h2.1
  have hip : Integrable (fun z => max (F z) 0) π := hi.pos_part
  have he : (∫ x, u x ∂P) + (∫ y, v y ∂Q) = ∫ z, F z ∂π := by
    rw [integral_add h1.1 h2.1, h1.2, h2.2]
  rw [he]
  calc
    ENNReal.ofReal (∫ z, F z ∂π) ≤ ENNReal.ofReal (∫ z, max (F z) 0 ∂π) :=
      ENNReal.ofReal_le_ofReal (integral_mono hi hip fun z => le_max_left _ _)
    _ = ∫⁻ z, ENNReal.ofReal (max (F z) 0) ∂π :=
      ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun _ => le_max_right _ _)
    _ ≤ quadPlanCost π := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (max (F z) 0) ≤ ‖z.1 - z.2‖ₑ ^ 2
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact max_le (h.2.2.2.2 z.1 z.2) (sq_nonneg _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
private theorem carrier_bounded_sup_weak (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q)) ≤ quadTransportCost P Q := by
  refine iSup₂_le fun u v => iSup_le fun h => ?_
  exact le_iInf₂ fun π hπ => carrier_bounded_weak_duality P Q h hπ

private theorem duality_on_closed_separable_carrier (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Submodule ℝ E)
    (hK : IsClosed (K : Set E)) (hsep : TopologicalSpace.IsSeparable (K : Set E))
    (hP : ∀ᵐ x ∂P, x ∈ K) (hQ : ∀ᵐ x ∂Q, x ∈ K) :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ)
      (_ : IsBoundedQuadCostPair E u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  have : SecondCountableTopology K := inferInstance
  let r : E →L[ℝ] K := K.orthogonalProjectionOnto
  let j : K → E := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK.measurableSet
  let PK := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure E) r
  let QK := ProbabilityMeasure.map (⟨Q, inferInstance⟩ : ProbabilityMeasure E) r
  have hinv : ∀ R : Measure E, (∀ᵐ x ∂R, x ∈ K) → (R.map r).map j = R := by
    intro R hR
    rw [Measure.map_map hj.measurable r.continuous.measurable]
    have he : j ∘ r =ᵐ[R] id := by
      filter_upwards [hR] with x hx
      change K.starProjection x = x
      exact K.starProjection_eq_self_iff.mpr hx
    rw [Measure.map_congr he, Measure.map_id]
  have hjP : (PK : Measure K).map j = P := hinv P hP
  have hjQ : (QK : Measure K).map j = Q := hinv Q hQ
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan_of_completeSpace (PK : Measure K) (QK : Measure K)
  let L : K × K → E × E := Prod.map j j
  have hL : MeasurableEmbedding L := hj.prodMap hj
  let γ : Measure (E × E) := (π : Measure (K × K)).map L
  have hc : IsCoupling γ P Q := by
    constructor
    · calc
        γ.map Prod.fst = ((π : Measure (K × K)).map Prod.fst).map j := by
          dsimp only [γ]
          rw [Measure.map_map measurable_fst hL.measurable,
            Measure.map_map hj.measurable measurable_fst]
          rfl
        _ = P := by rw [hπ.1.map_fst, hjP]
    · calc
        γ.map Prod.snd = ((π : Measure (K × K)).map Prod.snd).map j := by
          dsimp only [γ]
          rw [Measure.map_map measurable_snd hL.measurable,
            Measure.map_map hj.measurable measurable_snd]
          rfl
        _ = Q := by rw [hπ.1.map_snd, hjQ]
  have hcost : quadPlanCost γ = quadPlanCost (π : Measure (K × K)) := by
    rw [quadPlanCost]
    dsimp only [γ]
    rw [hL.lintegral_map, quadPlanCost]
    apply lintegral_congr
    intro z
    rfl
  apply le_antisymm ?_ (carrier_bounded_sup_weak P Q)
  calc
    quadTransportCost P Q ≤ quadTransportCost (PK : Measure K) (QK : Measure K) := by
      exact (quadTransportCost_le hc).trans_eq (hcost.trans hπ.2)
    _ = _ := quadTransportCost_eq_iSup_isBoundedQuadCostPair_extended _ _
    _ ≤ _ := by
      refine iSup₂_le fun u v => iSup_le fun h => ?_
      have hp : IsBoundedQuadCostPair E (fun x => u (r x)) (fun y => v (r y)) := by
        obtain ⟨Cu, hCu⟩ := h.2.2.1
        obtain ⟨Cv, hCv⟩ := h.2.2.2.1
        refine ⟨h.1.comp r.continuous.measurable, h.2.1.comp r.continuous.measurable,
          ⟨Cu, fun x => hCu _⟩, ⟨Cv, fun y => hCv _⟩, fun x y => ?_⟩
        apply (h.2.2.2.2 _ _).trans
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
          K.lipschitzWith_orthogonalProjectionOnto.dist_le_mul x y
      have heP : (∫ x, u x ∂(PK : Measure K)) = ∫ x, u (r x) ∂P :=
        integral_map r.continuous.measurable.aemeasurable h.1.aestronglyMeasurable
      have heQ : (∫ y, v y ∂(QK : Measure K)) = ∫ y, v (r y) ∂Q :=
        integral_map r.continuous.measurable.aemeasurable h.2.1.aestronglyMeasurable
      rw [heP, heQ]
      exact le_iSup₂_of_le (fun x => u (r x)) (fun y => v (r y))
        (le_iSup_of_le hp le_rfl)

/-- Extended bounded-potential quadratic duality on an arbitrary complete real Hilbert
space for Borel probabilities with almost everywhere strongly measurable identity.
These laws have a common closed separable linear carrier. Global feasibility is
preserved by orthogonal projection onto that carrier. -/
theorem quadTransportCost_eq_iSup_boundedPair_of_aestronglyMeasurable_id
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : AEStronglyMeasurable id P) (hQ : AEStronglyMeasurable id Q) :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ)
      (_ : IsBoundedQuadCostPair E u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  obtain ⟨K, hK, hsep, hPK, hQK⟩ := exists_closed_separable_carrier P Q hP hQ
  exact duality_on_closed_separable_carrier P Q K hK hsep hPK hQK

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem aestronglyMeasurable_id_of_tight (P : Measure E)
    (hP : IsTightMeasureSet {P}) : AEStronglyMeasurable id P := by
  have hex : ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧ P Kᶜ ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨K, hK, hμK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hP
      (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
    exact ⟨K, hK, hμK P (by simp)⟩
  choose K hK hμ using hex
  let S := ⋃ n, K n
  have hsep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun n => (hK n).isSeparable
  have hb : ∀ n : ℕ, P Sᶜ ≤ (n : ℝ≥0∞)⁻¹ := fun n =>
    (measure_mono (compl_subset_compl.mpr (subset_iUnion K n))).trans (hμ n)
  have hz : P Sᶜ = 0 := le_antisymm
    (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero hb) bot_le
  exact aestronglyMeasurable_id_of_isSeparable hsep hz

/-- Extended bounded-potential quadratic duality for tight Borel probability laws on
any complete real Hilbert space. Tightness supplies separable full-measure carriers
through a countable compact exhaustion. -/
theorem quadTransportCost_eq_iSup_boundedPair_of_tight (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsTightMeasureSet {P}) (hQ : IsTightMeasureSet {Q}) :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ)
      (_ : IsBoundedQuadCostPair E u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) :=
  quadTransportCost_eq_iSup_boundedPair_of_aestronglyMeasurable_id P Q
    (aestronglyMeasurable_id_of_tight P hP) (aestronglyMeasurable_id_of_tight Q hQ)

/-- Extended bounded-potential quadratic duality for inner-regular Borel probability
laws on an arbitrary complete real Hilbert space. Finite inner-regular laws are tight. -/
theorem quadTransportCost_eq_iSup_boundedPair_of_innerRegular (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [P.InnerRegular] [Q.InnerRegular] :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ)
      (_ : IsBoundedQuadCostPair E u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) :=
  quadTransportCost_eq_iSup_boundedPair_of_tight P Q
    isTightMeasureSet_singleton_of_innerRegular isTightMeasureSet_singleton_of_innerRegular

section NonseparableExample

local notation "HReal" => lp (fun _ : ℝ => ℝ) 2

private local instance : MeasurableSpace HReal := borel HReal
private local instance : BorelSpace HReal := ⟨rfl⟩

private theorem not_separableSpace_l2_real : ¬ TopologicalSpace.SeparableSpace HReal := by
  classical
  intro hsep
  have := hsep
  let e : ℝ → HReal := fun i => lp.single 2 i (1 : ℝ)
  have hd : Pairwise fun i j => Disjoint (ball (e i) (1 / 4)) (ball (e j) (1 / 4)) := by
    intro i j hij
    apply ball_disjoint_ball
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (e i - e j) i
    have h1 : (1 : ℝ) ≤ ‖e i - e j‖ := by
      simpa [e, lp.coeFn_sub, lp.single_apply, Pi.single_apply, hij, Ne.symm hij] using h
    rw [dist_eq_norm]
    linarith
  have hc : Countable ℝ := hd.countable_of_isOpen_disjoint (fun _ => isOpen_ball)
    (fun _ => nonempty_ball.mpr (by norm_num))
  exact not_countable hc

/-- A fully discharged nonseparable-ambient example. In `ℓ²(ℝ)`, which is proved
nonseparable, let `z` be the unit vector at coordinate zero. The two non-Dirac laws
equally weight `{0,z}` and `{0,2z}`. They are distinct, their identities are almost
everywhere strongly measurable, and extended bounded-potential duality holds. -/
theorem quadTransportCost_nonseparable_l2_atomic_example :
    let z : HReal := lp.single 2 (0 : ℝ) (1 : ℝ)
    let P : Measure HReal := boolUniform.map fun b : Bool => if b then z else 0
    let Q : Measure HReal := boolUniform.map fun b : Bool => if b then (2 : ℝ) • z else 0
    (¬ TopologicalSpace.SeparableSpace HReal) ∧ IsProbabilityMeasure P ∧
    IsProbabilityMeasure Q ∧ P ≠ Q ∧
    (∀ a : HReal, P ≠ Measure.dirac a) ∧ (∀ a : HReal, Q ≠ Measure.dirac a) ∧
    AEStronglyMeasurable id P ∧ AEStronglyMeasurable id Q ∧
    quadTransportCost P Q = ⨆ (u : HReal → ℝ) (v : HReal → ℝ)
      (_ : IsBoundedQuadCostPair HReal u v), ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  classical
  dsimp only
  let z : HReal := lp.single 2 (0 : ℝ) (1 : ℝ)
  let P : Measure HReal := boolUniform.map fun b : Bool => if b then z else 0
  let Q : Measure HReal := boolUniform.map fun b : Bool => if b then (2 : ℝ) • z else 0
  have hPm : Measurable (fun b : Bool => if b then z else 0) := measurable_of_countable _
  have hQm : Measurable (fun b : Bool => if b then (2 : ℝ) • z else 0) :=
    measurable_of_countable _
  have hPprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hPm.aemeasurable).mpr inferInstance
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hQm.aemeasurable).mpr inferInstance
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg (fun w : HReal => w (0 : ℝ)) he
    norm_num [z, lp.single_apply] at h
  have h2z : (2 : ℝ) • z ≠ z := by
    intro he
    have h := congrArg (fun w : HReal => w (0 : ℝ)) he
    norm_num [z, lp.coeFn_smul, lp.single_apply] at h
  have hmass : ∀ w : HReal, w ≠ 0 →
      (boolUniform.map fun b : Bool => if b then w else 0) {0} = (2 : ℝ≥0∞)⁻¹ := by
    intro w hw
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (fun b : Bool => if b then w else 0) ⁻¹' {0} = {false} := by
      ext b
      cases b <;> simp [hw]
    rw [he]
    simp [boolUniform]
  have hhalf0 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hhalf1 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have hnonDirac : ∀ μ : Measure HReal, μ {0} = (2 : ℝ≥0∞)⁻¹ →
      ∀ a : HReal, μ ≠ Measure.dirac a := by
    intro μ hm a he
    rw [he] at hm
    by_cases ha : a = 0
    · subst a
      norm_num at hm
      exact (ne_of_lt hhalf1) hm.symm
    · simp [Measure.dirac_apply', ha] at hm
      exact (ne_of_gt hhalf0) hm.symm
  have hPz : P {z} = (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [P]
    rw [Measure.map_apply hPm (measurableSet_singleton _)]
    have he : (fun b : Bool => if b then z else 0) ⁻¹' {z} = {true} := by
      ext b
      cases b <;> simp [hz, Ne.symm hz]
    rw [he]
    simp [boolUniform]
  have hQz : Q {z} = 0 := by
    dsimp only [Q]
    rw [Measure.map_apply hQm (measurableSet_singleton _)]
    have he : (fun b : Bool => if b then (2 : ℝ) • z else 0) ⁻¹' {z} = ∅ := by
      ext b
      cases b <;> simp [hz, Ne.symm hz, h2z]
    rw [he, measure_empty]
  have hne : P ≠ Q := by
    intro he
    rw [he, hQz] at hPz
    exact (ne_of_gt hhalf0) hPz.symm
  have hPs : StronglyMeasurable (fun b : Bool => if b then z else 0) :=
    stronglyMeasurable_iff_measurable_separable.mpr ⟨hPm, (Set.finite_range _).isSeparable⟩
  have hQs : StronglyMeasurable (fun b : Bool => if b then (2 : ℝ) • z else 0) :=
    stronglyMeasurable_iff_measurable_separable.mpr ⟨hQm, (Set.finite_range _).isSeparable⟩
  have hPid : AEStronglyMeasurable id P := hPs.aestronglyMeasurable.aestronglyMeasurable_id_map
  have hQid : AEStronglyMeasurable id Q := hQs.aestronglyMeasurable.aestronglyMeasurable_id_map
  exact ⟨not_separableSpace_l2_real, hPprob, hQprob, hne, hnonDirac P (hmass z hz),
    hnonDirac Q (hmass _ (smul_ne_zero (by norm_num) hz)), hPid, hQid,
    quadTransportCost_eq_iSup_boundedPair_of_aestronglyMeasurable_id P Q hPid hQid⟩

end NonseparableExample

end

end EmpiricalProcess.DelBarrioLoubes
