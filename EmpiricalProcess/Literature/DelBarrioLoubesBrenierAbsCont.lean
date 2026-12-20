/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesBrenier
import EmpiricalProcess.Literature.DelBarrioLoubesUniqueness

/-!
# Brenier's theorem for absolutely continuous measures

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, recall on p. 931 that if the source
measure (their `Q`; here `P`) gives no mass to sets of Hausdorff dimension `d − 1`, in particular
if it is absolutely continuous with respect to Lebesgue measure, then the optimal transportation
map is the gradient of a convex function, is unique almost surely for the source measure, and
the plan it induces is optimal (quoted from C. Villani (2003), *Topics in Optimal
Transportation*, Theorem 2.12; locator not checked against a copy of the book).
`EmpiricalProcess.Literature.DelBarrioLoubesBrenier` proves a version of this, including
uniqueness of the optimal plan, under the stronger condition (3) of Corollary 2.2 (p. 932; a
condition on the paper's `Q`, here `P`): a density positive on the interior of a convex set
carrying `P`. This file proves the same conclusions, uniqueness of the optimal plan included,
under absolute continuity alone, on a finite-dimensional real inner product space with any Haar
measure, for Borel probability measures with `W₂(P, Q) < ∞`.

## Main declarations

* `exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan_of_absolutelyContinuous` — every optimal
  plan with finite cost is concentrated on the graph of `∇φ` for some `φ` convex on an open
  convex set `U` of full `P`-measure and differentiable `P`-almost everywhere.
* `eq_of_isQuadOptimalPlan_of_absolutelyContinuous` — uniqueness of the optimal plan.
* `exists_brenier_of_absolutelyContinuous`, `exists_brenier_of_absolutelyContinuous_of_memLp` —
  **Brenier's theorem for absolutely continuous `P`**.
* `not_exists_posDensityOnConvex_twoBlockLaw` — the uniform law on `[−1/2, 0] ∪ [1, 3/2]`
  satisfies (3) (Corollary 2.2, p. 932) relative to no set; `exists_brenier_twoBlockLaw_dirac` and
  `exists_brenier_twoBlockLaw_uniformIcc01` apply the theorem to it (non-vacuity beyond (3)).

## Method

Rockafellar's construction gives a proper lower semicontinuous convex `ψ` with domain `D` whose
subdifferential contains the support of the optimal plan. The support has full plan measure, so
`P` is carried by the closure of the convex set `D`; the frontier of a convex set is Haar-null,
so by absolute continuity `P` is carried by `U = int D`. On the open convex set `U`, `ψ` is
convex and differentiable Haar-almost everywhere, hence `P`-almost everywhere, and there the
subgradient is the gradient. Uniqueness follows as under (3): the average of two optimal plans is
optimal, hence concentrated on the graph of a gradient, and so are both plans.

## Scope

* The set `U` depends on `Q` (it is the interior of the domain of the potential); under (3)
  it can be taken to be the interior of the convex set of (3), as in `exists_brenier`.
* The paper's more general hypothesis that the source measure gives no mass to sets of
  Hausdorff dimension `d − 1` is not treated: the proof uses Haar-almost-everywhere
  differentiability of convex functions.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section AbsCont

private theorem measurable_gradient_fd (φ : E → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_eq_of_subgradient {A : Set E} {φ : E → ℝ} {x y : E}
    (hA : A ∈ 𝓝 x) (hd : DifferentiableAt ℝ φ x) (hsub : ∀ w ∈ A, φ x + ⟪y, w - x⟫ ≤ φ w) :
    gradient φ x = y := by
  have h := fderiv_eq_of_isSubgradientOn hA hd (p := innerSL ℝ y)
    (fun w hw => by simpa using hsub w hw)
  rw [gradient, h, LinearIsometryEquiv.symm_apply_eq]
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Optimal plans lie on the graph of a gradient, for absolutely continuous `P`.** If `P` is
absolutely continuous with respect to a Haar measure, every optimal plan `π` from `P` to `Q`
with finite cost is concentrated on the graph of `∇φ` for some `φ` convex on an open convex set
`U` of full `P`-measure. -/
theorem exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan_of_absolutelyContinuous
    (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E} (hP : P ≪ μH)
    {π : Measure (E × E)} [IsFiniteMeasure π] (hπ : IsQuadOptimalPlan π P Q)
    (hfin : quadPlanCost π ≠ ∞) :
    ∃ (U : Set E) (φ : E → ℝ), IsOpen U ∧ Convex ℝ U ∧ P Uᶜ = 0 ∧ ConvexOn ℝ U φ ∧
      (∀ᵐ x ∂P, DifferentiableAt ℝ φ x) ∧ ∀ᵐ z ∂π, z.2 = gradient φ z.1 := by
  have hcm := isCyclicallyMonotone_support_of_isQuadOptimalPlan hπ hfin
  rcases π.support.eq_empty_or_nonempty with h0 | hne
  · have hπ0 : π = 0 := Measure.support_eq_empty_iff.1 h0
    have hP0 : P = 0 := by rw [← hπ.1.map_fst, hπ0, Measure.map_zero]
    refine ⟨∅, 0, isOpen_empty, convex_empty, by simp [hP0], convexOn_const 0 convex_empty,
      by simp [hP0], ?_⟩
    rw [hπ0]
    simp
  obtain ⟨D, ψ, hψ, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne hcm
  have hD : Convex ℝ D := hψ.2.1.1
  have hcl : P (closure D)ᶜ = 0 := by
    rw [← hπ.1.map_fst, Measure.map_apply measurable_fst isClosed_closure.measurableSet.compl]
    refine measure_mono_null ?_ (mem_ae_iff.1 (Measure.support_mem_ae (μ := π)))
    intro z hz hzs
    exact hz (subset_closure (hsub z hzs).1)
  have hU : P (interior D)ᶜ = 0 := by
    refine measure_mono_null (t := (closure D)ᶜ ∪ frontier D) (fun x hx => ?_)
      (measure_union_null hcl (hP (hD.addHaar_frontier μH)))
    by_cases hxD : x ∈ closure D
    · exact Or.inr ⟨hxD, hx⟩
    · exact Or.inl hxD
  have hφ : ConvexOn ℝ (interior D) ψ := hψ.2.1.subset interior_subset hD.interior
  have hPint : ∀ᵐ x ∂P, x ∈ interior D := ae_iff.2 hU
  have hPdiff : ∀ᵐ x ∂P, x ∈ interior D → DifferentiableAt ℝ ψ x :=
    hP.ae_le (ae_differentiableAt_of_convexOn μH isOpen_interior hφ)
  refine ⟨interior D, ψ, isOpen_interior, hD.interior, hU, hφ, ?_, ?_⟩
  · filter_upwards [hPint, hPdiff] with x hx1 hx2
    exact hx2 hx1
  filter_upwards [Measure.support_mem_ae (μ := π), hπ.1.ae_fst hPint, hπ.1.ae_fst hPdiff]
    with z hzs hz1 hz2
  exact (gradient_eq_of_subgradient (isOpen_interior.mem_nhds hz1) (hz2 hz1)
    fun w hw => (hsub z hzs).2 w (interior_subset hw)).symm

/-- **Uniqueness of the optimal plan for absolutely continuous `P`.** If `P` is absolutely
continuous with respect to a Haar measure and `W₂(P, Q) < ∞`, any two optimal plans from `P` to
`Q` coincide. -/
theorem eq_of_isQuadOptimalPlan_of_absolutelyContinuous (μH : Measure E) [μH.IsAddHaarMeasure]
    {P Q : Measure E} [IsProbabilityMeasure P] (hP : P ≪ μH)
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
  obtain ⟨U, φ, -, -, -, -, -, hφ⟩ :=
    exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan_of_absolutelyContinuous μH hP
      ⟨hc, hcost⟩ (by rw [hcost]; exact hW)
  have hac : ∀ s, π₃ s = 0 → π₁ s = 0 ∧ π₂ s = 0 := fun s hs => by
    simpa [hπ₃] using hs
  have hac₁ : π₁ ≪ π₃ := fun s hs => (hac s hs).1
  have hac₂ : π₂ ≪ π₃ := fun s hs => (hac s hs).2
  rw [h₁.1.eq_map_of_ae_eq (measurable_gradient_fd φ) (hac₁.ae_le hφ),
    h₂.1.eq_map_of_ae_eq (measurable_gradient_fd φ) (hac₂.ae_le hφ)]

/-- **Brenier's theorem for absolutely continuous `P`.** Let `P` and `Q` be Borel probability
measures on a finite-dimensional real inner product space with `W₂(P, Q) < ∞`, and let `P` be
absolutely continuous with respect to a Haar measure. Then there are an open convex set `U` of
full `P`-measure, a function `φ₀` convex on `U` and differentiable `P`-almost everywhere, and
an optimal plan `π` from `P` to `Q` such that `π` is the unique optimal plan,
`π = (Id, ∇φ₀)_# P` and `(∇φ₀)_# P = Q`. -/
theorem exists_brenier_of_absolutelyContinuous (μH : Measure E) [μH.IsAddHaarMeasure]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ≪ μH)
    (hW : quadTransportCost P Q ≠ ∞) :
    ∃ (U : Set E) (φ : E → ℝ) (π : ProbabilityMeasure (E × E)),
      IsOpen U ∧ Convex ℝ U ∧ P Uᶜ = 0 ∧ ConvexOn ℝ U φ ∧
      (∀ᵐ x ∂P, DifferentiableAt ℝ φ x) ∧ IsQuadOptimalPlan (π : Measure (E × E)) P Q ∧
      (∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ z.1) ∧
      (π : Measure (E × E)) = P.map (fun x => (x, gradient φ x)) ∧
      P.map (gradient φ) = Q := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan P Q
  obtain ⟨U, φ, hUo, hUc, hU, hφ, hdiff, hgrad⟩ :=
    exists_convexOn_ae_eq_gradient_of_isQuadOptimalPlan_of_absolutelyContinuous μH hP hπ
      (by rw [hπ.2]; exact hW)
  have hmap := hπ.1.eq_map_of_ae_eq (measurable_gradient_fd φ) hgrad
  refine ⟨U, φ, π, hUo, hUc, hU, hφ, hdiff, hπ,
    fun π' h' => eq_of_isQuadOptimalPlan_of_absolutelyContinuous μH hP hW h' hπ, hgrad, hmap,
    ?_⟩
  have hg : Measurable fun x : E => (x, gradient φ x) :=
    measurable_id.prodMk (measurable_gradient_fd φ)
  rw [← hπ.1.map_snd, hmap, Measure.map_map measurable_snd hg]
  rfl

/-- **Brenier's theorem for absolutely continuous `P` under finite second moments**:
`exists_brenier_of_absolutelyContinuous` with `W₂(P, Q) < ∞` derived from `∫ ‖x‖² dP < ∞`
and `∫ ‖y‖² dQ < ∞`. -/
theorem exists_brenier_of_absolutelyContinuous_of_memLp (μH : Measure E)
    [μH.IsAddHaarMeasure] {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ μH) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    ∃ (U : Set E) (φ : E → ℝ) (π : ProbabilityMeasure (E × E)),
      IsOpen U ∧ Convex ℝ U ∧ P Uᶜ = 0 ∧ ConvexOn ℝ U φ ∧
      (∀ᵐ x ∂P, DifferentiableAt ℝ φ x) ∧ IsQuadOptimalPlan (π : Measure (E × E)) P Q ∧
      (∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ z.1) ∧
      (π : Measure (E × E)) = P.map (fun x => (x, gradient φ x)) ∧
      P.map (gradient φ) = Q :=
  exists_brenier_of_absolutelyContinuous μH hP (quadTransportCost_ne_top hP2 hQ2)

end AbsCont

section Examples

/-- The two-block law (uniform on `[−1/2, 0] ∪ [1, 3/2]`) does not satisfy condition (3)
relative to any set: a convex set of full measure contains points below `1/2` and above `1/2`,
hence an open interval inside the gap `(0, 1)`, which has measure zero. -/
theorem not_exists_posDensityOnConvex_twoBlockLaw :
    ¬ ∃ S : Set ℝ, PosDensityOnConvex volume twoBlockLaw S := by
  rintro ⟨S, hS⟩
  have hfull : ∀ A : Set ℝ, MeasurableSet A → twoBlockLaw.real A = 1 / 2 → (A ∩ S).Nonempty := by
    intro A hA hA2
    by_contra h
    have hsub : A ⊆ Sᶜ := fun x hx hxS => h ⟨x, hx, hxS⟩
    have h0 : twoBlockLaw A = 0 := measure_mono_null hsub hS.measure_compl
    rw [measureReal_def, h0] at hA2
    norm_num at hA2
  obtain ⟨a, ha, haS⟩ := hfull _ measurableSet_Iio (twoBlockLaw_Iio (a := 1 / 2) (by norm_num)
    (by norm_num))
  obtain ⟨b, hb, hbS⟩ := hfull _ measurableSet_Ioi (twoBlockLaw_Ioi (a := 1 / 2) (by norm_num)
    (by norm_num))
  rw [mem_Iio] at ha
  rw [mem_Ioi] at hb
  set V : Set ℝ := Ioo (max a 0) (min b 1) with hV
  have hVo : IsOpen V := isOpen_Ioo
  have hVne : V.Nonempty := ⟨1 / 2, by
    rw [hV, mem_Ioo]
    exact ⟨max_lt ha (by norm_num), lt_min hb (by norm_num)⟩⟩
  have hVS : V ⊆ interior S := by
    refine interior_maximal (fun x hx => ?_) hVo
    have hseg := hS.convex.segment_subset haS hbS
    rw [segment_eq_Icc (le_of_lt (ha.trans hb))] at hseg
    exact hseg ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
  have hpos := hS.pos_of_isOpen hVo hVS hVne
  have hzero : twoBlockLaw V = 0 := by
    rw [twoBlockLaw, Measure.restrict_apply hVo.measurableSet]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext x
    simp only [mem_inter_iff, mem_union, mem_Icc, mem_empty_iff_false, iff_false, not_and,
      hV, mem_Ioo]
    rintro ⟨h1, h2⟩ (h3 | h3)
    · linarith [le_max_right a 0]
    · linarith [min_le_right b 1]
  exact hpos.ne' hzero

theorem memLp_id_two_twoBlockLaw : MemLp id 2 twoBlockLaw := by
  refine MemLp.of_bound aestronglyMeasurable_id (3 / 2) ?_
  rw [twoBlockLaw, ae_restrict_iff' (measurableSet_Icc.union measurableSet_Icc)]
  refine Eventually.of_forall fun x hx => ?_
  rw [id, Real.norm_eq_abs, abs_le]
  rcases hx with h | h
  · constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- Non-vacuity of Brenier's theorem beyond condition (3): the two-block law `P` (uniform on
`[−1/2, 0] ∪ [1, 3/2]`, a law of the kind used in Remark 2.3, p. 932: uniform on two disjoint
intervals) is absolutely
continuous but satisfies (3) relative to no set; still, with `Q = δ₀`, some `φ` convex on an
open convex set of full `P`-measure has `(Id, ∇φ)_# P` as the unique optimal plan. -/
theorem exists_brenier_twoBlockLaw_dirac :
    (¬ ∃ S : Set ℝ, PosDensityOnConvex volume twoBlockLaw S) ∧
    ∃ (U : Set ℝ) (φ : ℝ → ℝ) (π : ProbabilityMeasure (ℝ × ℝ)),
      IsOpen U ∧ Convex ℝ U ∧ twoBlockLaw Uᶜ = 0 ∧ ConvexOn ℝ U φ ∧
      (∀ᵐ x ∂twoBlockLaw, DifferentiableAt ℝ φ x) ∧
      IsQuadOptimalPlan (π : Measure (ℝ × ℝ)) twoBlockLaw (Measure.dirac 0) ∧
      (∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' twoBlockLaw (Measure.dirac 0) → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 = gradient φ z.1) ∧
      (π : Measure (ℝ × ℝ)) = twoBlockLaw.map (fun x => (x, gradient φ x)) ∧
      twoBlockLaw.map (gradient φ) = Measure.dirac 0 :=
  ⟨not_exists_posDensityOnConvex_twoBlockLaw,
    exists_brenier_of_absolutelyContinuous_of_memLp volume
      (by rw [twoBlockLaw]; exact Measure.restrict_le_self.absolutelyContinuous)
      memLp_id_two_twoBlockLaw (memLp_dirac (by simp))⟩

/-- Non-vacuity of Brenier's theorem beyond condition (3) with a non-degenerate target: for the
two-block law `P` and `Q` uniform on `[0, 1]`, some `φ` convex on an open convex set of full
`P`-measure has `(Id, ∇φ)_# P` as the unique optimal plan and `(∇φ)_# P = Q`. -/
theorem exists_brenier_twoBlockLaw_uniformIcc01 :
    ∃ (U : Set ℝ) (φ : ℝ → ℝ) (π : ProbabilityMeasure (ℝ × ℝ)),
      IsOpen U ∧ Convex ℝ U ∧ twoBlockLaw Uᶜ = 0 ∧ ConvexOn ℝ U φ ∧
      (∀ᵐ x ∂twoBlockLaw, DifferentiableAt ℝ φ x) ∧
      IsQuadOptimalPlan (π : Measure (ℝ × ℝ)) twoBlockLaw uniformIcc01 ∧
      (∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' twoBlockLaw uniformIcc01 → π' = π) ∧
      (∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 = gradient φ z.1) ∧
      (π : Measure (ℝ × ℝ)) = twoBlockLaw.map (fun x => (x, gradient φ x)) ∧
      twoBlockLaw.map (gradient φ) = uniformIcc01 :=
  exists_brenier_of_absolutelyContinuous_of_memLp volume
    (by rw [twoBlockLaw]; exact Measure.restrict_le_self.absolutelyContinuous)
    memLp_id_two_twoBlockLaw memLp_id_two_uniformIcc01

end Examples

end EmpiricalProcess.DelBarrioLoubes
