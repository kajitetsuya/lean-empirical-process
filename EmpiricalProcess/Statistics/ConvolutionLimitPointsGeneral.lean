/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionGeneral
import EmpiricalProcess.Statistics.ConvolutionLimitPoints
import EmpiricalProcess.Literature.FangSantosOpen

/-!
# Every limit point in the convolution theorem, for nonseparable `B` and arbitrary estimators

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 (convolution theorem, p. 561), part (b)
of its proof (p. 562): "Direct the finite-dimensional subspaces of `H` by inclusion, and construct
variables `(G_k, W_k)` for every subspace. Every weak limit point `(G, W)` of the net of laws
`(G_k, W_k)` satisfies the requirements of the theorem." The set-up is that of
`EmpiricalProcess.Statistics.Convolution`. The separable, measurable case is
`EmpiricalProcess.Statistics.ConvolutionLimitPoints`.

Here `B` is any real Banach space with its Borel σ-field (not necessarily separable) and the
estimators need not be measurable. A stage for a finite-dimensional `F ⊆ H` is a pair of tight
Borel laws `(γ_F, w_F)` on `B` with `L` the law of `G + W` for independent `G ~ γ_F`, `W ~ w_F`
(written `L = (γ_F ⊗ w_F) ∘ (+)⁻¹`; the sum is almost surely measurable for the product σ-field,
`aemeasurable_add_prod`), `b(γ_F) = N(0, ‖(b ∘ κ̇)|_F‖²)` for every `b ∈ B*`, and `γ_F`
concentrated on the closure of `κ̇(H)`.

## Main results

* `convolutionStages_exist`: stages exist for every finite-dimensional `F`, under the hypotheses
  of the convolution theorem (from `convolutionConclusion_of_regularEstimator` applied to the
  experiments restricted to `F`: `AsymptoticallyNormal.restrict`, `RegularParameter.restrict`,
  `RegularEstimator.restrict`).
* `isTightMeasureSet_range_of_stages`: the stages of any family are uniformly tight (the book's
  argument, with Fubini's theorem on the product of the laws).
* `stage_limit_of_mapClusterPt`: **every** weak limit point `(γ₀, w₀)` of the net of stages
  satisfies the requirements: `γ₀`, `w₀` are tight, `b(γ₀) = N(0, ‖b ∘ κ̇‖²)`, `γ₀` is
  concentrated on the closure of `κ̇(H)`, and `L` is the law of `G + W` for independent
  `G ~ γ₀`, `W ~ w₀`; `exists_mapClusterPt_stages`: a limit point exists.
* `convolution_everyLimitPoint_of_stages`: for **every** family of stages, the net of pairs of
  marginal laws (product of weak topologies) has a limit point, and every limit point satisfies
  `ConvolutionConclusion`; `convolution_everyLimitPoint`: the same assembled with the stages of
  `convolutionStages_exist`, under the hypotheses of Theorem 3.12.2 (nonseparable Banach `B`,
  arbitrary `Tₙ`).
* Tools: `ext_of_charFunDual_of_isTight` (tight laws on a Banach space are determined by their
  characteristic functionals), `measurableSet_fst_mem_add_mem` and `aemeasurable_add_prod` (the
  sum `B × B → B` is measurable for the product σ-field on `V × B`, `V` separable closed),
  `charFunDual_map_add_prod`.

## Deviations from the book

* `B` is complete (Banach), as in the book; separability is not needed. Completeness is used to
  identify tight laws by their characteristic functionals on separable closed subspaces.
* Laws on `B × B` are taken for the product σ-field; for nonseparable `B` this is smaller than
  the Borel σ-field of `B × B`. The joint law of `(G, W)` is the product law, and the law of
  `G + W` is the image of the product law under the almost surely measurable sum.
* The book's statement (every limit point) is proved here. The whole net converges, in the
  separable case by `tendsto_convolutionStages` and for any Banach `B` by
  `tendsto_convolutionStages_of_isTight` (`EmpiricalProcess.Statistics.ConvolutionStageNet`).
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Measurability

variable {B : Type*} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B]

omit [BorelSpace B] in
/-- A tight measure is concentrated on a closed separable set. -/
theorem exists_isClosed_isSeparable_of_isTight {μ : Measure B} (hμ : IsTightMeasureSet {μ}) :
    ∃ S : Set B, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧ μ Sᶜ = 0 := by
  have hc : ∀ m : ℕ, ∃ K : Set B, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    fun m => by
      obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hμ
        (ENNReal.ofReal (1 / ((m : ℝ) + 1))) (by simp; positivity)
      exact ⟨K, hK, hle μ rfl⟩
  choose K hK hle using hc
  refine ⟨closure (⋃ m, K m), isClosed_closure,
    (TopologicalSpace.IsSeparable.iUnion fun m => (hK m).isSeparable).closure, ?_⟩
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_antisymm (ge_of_tendsto' ht fun m => (measure_mono ?_).trans (hle m)) bot_le
  exact compl_subset_compl.2 ((subset_iUnion K m).trans subset_closure)

/-- **The sum is measurable on `V × B`** for the product σ-field, `V` closed and separable:
`{(g, w) : g ∈ V, g + w ∈ K}` is measurable for closed `K`. With `D` countable and dense in `V`,
`g + w ∈ K` iff for every `m` some `q ∈ D` has `‖g − q‖ < 1/(m + 1)` and
`d(q + w, K) < 1/(m + 1)`. -/
theorem measurableSet_fst_mem_add_mem {V K : Set B} (hV : IsClosed V)
    (hVs : TopologicalSpace.IsSeparable V) (hK : IsClosed K) :
    MeasurableSet {p : B × B | p.1 ∈ V ∧ p.1 + p.2 ∈ K} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨D, hDc, hVD⟩ := hVs
  have heq : {p : B × B | p.1 ∈ V ∧ p.1 + p.2 ∈ K} = (Prod.fst ⁻¹' V) ∩
      ⋂ m : ℕ, ⋃ q ∈ D, (Metric.ball q (1 / ((m : ℝ) + 1)) ×ˢ
        {w : B | Metric.infDist (q + w) K < 1 / ((m : ℝ) + 1)}) := by
    ext ⟨g, w⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion, mem_prod,
      Metric.mem_ball, exists_prop]
    constructor
    · rintro ⟨hg, hgw⟩
      refine ⟨hg, fun m => ?_⟩
      obtain ⟨q, hq, hgq⟩ := Metric.mem_closure_iff.1 (hVD hg) (1 / ((m : ℝ) + 1))
        (by positivity)
      refine ⟨q, hq, hgq, ?_⟩
      calc Metric.infDist (q + w) K ≤ Metric.infDist (g + w) K + dist (q + w) (g + w) :=
            Metric.infDist_le_infDist_add_dist
        _ = dist g q := by
            rw [Metric.infDist_zero_of_mem hgw, zero_add, dist_add_right, dist_comm]
        _ < 1 / ((m : ℝ) + 1) := hgq
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      rw [← hK.closure_eq, Metric.mem_closure_iff_infDist_zero hKne]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) Metric.infDist_nonneg
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨q, -, hgq, hqK⟩ := h m
      calc Metric.infDist (g + w) K ≤ Metric.infDist (q + w) K + dist (g + w) (q + w) :=
            Metric.infDist_le_infDist_add_dist
        _ = Metric.infDist (q + w) K + dist g q := by rw [dist_add_right]
        _ ≤ ε / 2 + ε / 2 := by linarith
        _ = 0 + ε := by ring
  rw [heq]
  refine (measurable_fst hV.measurableSet).inter (MeasurableSet.iInter fun m =>
    MeasurableSet.biUnion hDc fun q _ => measurableSet_ball.prod ?_)
  exact (isOpen_lt (Metric.continuous_infDist_pt K |>.comp (continuous_const.add continuous_id))
    continuous_const).measurableSet

/-- **The sum is almost surely measurable for a product law** whose first factor is concentrated on
a closed separable set. -/
theorem aemeasurable_add_prod {γ w : Measure B} [SFinite w] {V : Set B} (hV : IsClosed V)
    (hVs : TopologicalSpace.IsSeparable V) (hγV : γ Vᶜ = 0) :
    AEMeasurable (fun p : B × B => p.1 + p.2) (γ.prod w) := by
  classical
  refine ⟨fun p => if p.1 ∈ V then p.1 + p.2 else 0, ?_, ?_⟩
  · refine measurable_of_isClosed fun K hK => ?_
    have : (fun p : B × B => if p.1 ∈ V then p.1 + p.2 else 0) ⁻¹' K =
        {p : B × B | p.1 ∈ V ∧ p.1 + p.2 ∈ K} ∪ {p : B × B | p.1 ∉ V ∧ (0 : B) ∈ K} := by
      ext p
      by_cases hp : p.1 ∈ V <;> simp [hp]
    rw [this]
    refine (measurableSet_fst_mem_add_mem hV hVs hK).union ?_
    by_cases h0 : (0 : B) ∈ K
    · have : {p : B × B | p.1 ∉ V ∧ (0 : B) ∈ K} = Prod.fst ⁻¹' Vᶜ := by
        ext p
        simp [h0]
      rw [this]
      exact measurable_fst hV.measurableSet.compl
    · simp [h0]
  · have hnull : γ.prod w (Prod.fst ⁻¹' Vᶜ) = 0 := by
      rw [← prod_univ, Measure.prod_prod, hγV, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
    simp only [mem_preimage, mem_compl_iff, not_not] at hp
    simp [hp]

variable [NormedSpace ℝ B]

/-- **The characteristic functional of the law of a sum of independent elements**:
`φ_{(γ ⊗ w) ∘ (+)⁻¹} = φ_γ φ_w`, for any `B` (no separability). -/
theorem charFunDual_map_add_prod {γ w : Measure B} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure w] (hadd : AEMeasurable (fun p : B × B => p.1 + p.2) (γ.prod w))
    (b : StrongDual ℝ B) :
    charFunDual ((γ.prod w).map fun p => p.1 + p.2) b = charFunDual γ b * charFunDual w b := by
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable b.continuous.measurable.aemeasurable hadd]
  have hcomp : (⇑b ∘ fun p : B × B => p.1 + p.2) =
      (fun p : B × B => b p.1) + fun p : B × B => b p.2 := by
    funext p
    simp
  have hind : (fun p : B × B => b p.1) ⟂ᵢ[γ.prod w] (fun p : B × B => b p.2) :=
    indepFun_prod b.continuous.measurable b.continuous.measurable
  rw [hcomp, hind.charFun_map_add_eq_mul (by fun_prop) (by fun_prop)]
  have h1 : (γ.prod w).map (fun p : B × B => b p.1) = γ.map b := by
    rw [show (fun p : B × B => b p.1) = ⇑b ∘ Prod.fst from rfl,
      ← Measure.map_map b.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have h2 : (γ.prod w).map (fun p : B × B => b p.2) = w.map b := by
    rw [show (fun p : B × B => b p.2) = ⇑b ∘ Prod.snd from rfl,
      ← Measure.map_map b.continuous.measurable measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [Pi.mul_apply, h1, h2]

omit [NormedSpace ℝ B] in
/-- The law of the sum under a product of tight laws is tight. -/
theorem isTightMeasureSet_map_add_prod {γ w : Measure B} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure w]
    (hγ : IsTightMeasureSet {γ}) (hw : IsTightMeasureSet {w})
    (hadd : AEMeasurable (fun p : B × B => p.1 + p.2) (γ.prod w)) :
    IsTightMeasureSet {(γ.prod w).map fun p => p.1 + p.2} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hγ hw ⊢
  intro ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := hγ (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂, h₂⟩ := hw (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨(fun p : B × B => p.1 + p.2) '' (K₁ ×ˢ K₂), (hK₁.prod hK₂).image (by fun_prop), ?_⟩
  rintro _ rfl
  rw [Measure.map_apply_of_aemeasurable hadd ((hK₁.prod hK₂).image
    (by fun_prop)).isClosed.measurableSet.compl]
  calc γ.prod w ((fun p : B × B => p.1 + p.2) ⁻¹' ((fun p : B × B => p.1 + p.2) ''
        (K₁ ×ˢ K₂))ᶜ) ≤ γ.prod w (Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ) := by
        refine measure_mono fun p hp => ?_
        by_contra h
        simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at h
        exact hp ⟨p, ⟨h.1, h.2⟩, rfl⟩
    _ ≤ γ.prod w (Prod.fst ⁻¹' K₁ᶜ) + γ.prod w (Prod.snd ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = γ K₁ᶜ + w K₂ᶜ := by
        rw [← prod_univ, ← univ_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
          measure_univ, mul_one, one_mul]
    _ ≤ ε / 2 + ε / 2 := add_le_add (h₁ γ rfl) (h₂ w rfl)
    _ = ε := ENNReal.add_halves ε

end Measurability

section Tight

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

omit [NormedSpace ℝ B] in
/-- The image of a tight law under a continuous map is tight. -/
theorem isTightMeasureSet_singleton_map {μ : Measure B} (hμ : IsTightMeasureSet {μ})
    {f : B → B} (hf : Continuous f) : IsTightMeasureSet {μ.map f} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ ⊢
  intro ε hε
  obtain ⟨K, hK, hle⟩ := hμ ε hε
  refine ⟨f '' K, hK.image hf, ?_⟩
  rintro _ rfl
  rw [Measure.map_apply hf.measurable (hK.image hf).isClosed.measurableSet.compl]
  refine le_trans (measure_mono ?_) (hle μ rfl)
  intro x hx hxK
  exact (show f x ∉ f '' K from hx) ⟨x, hxK, rfl⟩

/-- **Tight laws on a Banach space are determined by their characteristic functionals.** Both
laws are concentrated on a separable closed subspace `S`; functionals on `S` extend to `B`
(Hahn–Banach), and on the separable Banach space `S` the characteristic functional determines
the law (`Measure.ext_of_charFunDual`). -/
theorem ext_of_charFunDual_of_isTight [CompleteSpace B] {μ ν : Measure B} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : IsTightMeasureSet {μ}) (hν : IsTightMeasureSet {ν})
    (h : charFunDual μ = charFunDual ν) : μ = ν := by
  obtain ⟨S₁, -, hS₁s, hμS⟩ := exists_isClosed_isSeparable_of_isTight hμ
  obtain ⟨S₂, -, hS₂s, hνS⟩ := exists_isClosed_isSeparable_of_isTight hν
  set S : Submodule ℝ B := (Submodule.span ℝ (S₁ ∪ S₂)).topologicalClosure with hSdef
  have hSc : IsClosed (S : Set B) := Submodule.isClosed_topologicalClosure _
  have hSs : TopologicalSpace.IsSeparable (S : Set B) := (hS₁s.union hS₂s).span.closure
  have hsub : S₁ ∪ S₂ ⊆ (S : Set B) :=
    Submodule.subset_span.trans (Submodule.le_topologicalClosure _)
  have h1 : μ (S : Set B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_left.trans hsub)) hμS
  have h2 : ν (S : Set B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_right.trans hsub)) hνS
  have : SecondCountableTopology S := hSs.secondCountableTopology
  have : CompleteSpace S := hSc.completeSpace_coe
  have hme : MeasurableEmbedding (Subtype.val : S → B) :=
    MeasurableEmbedding.subtypeVal hSc.measurableSet
  have hfin : ∀ ρ : Measure B, IsFiniteMeasure ρ →
      IsFiniteMeasure (ρ.comap (Subtype.val : S → B)) := fun ρ _ =>
    ⟨by rw [hme.comap_apply]; exact measure_lt_top _ _⟩
  have := hfin μ inferInstance
  have := hfin ν inferInstance
  have hchar : ∀ (ρ : Measure B), ρ (S : Set B)ᶜ = 0 → ∀ (f : StrongDual ℝ S)
      (g : StrongDual ℝ B), (∀ x : S, g x = f x) →
      charFunDual (ρ.comap (Subtype.val : S → B)) f = charFunDual ρ g := by
    intro ρ hρ f g hg
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    have hfg : (f : S → ℝ) = (g : B → ℝ) ∘ Subtype.val := funext fun x => (hg x).symm
    rw [hfg, ← Measure.map_map g.continuous.measurable hme.measurable,
      map_comap_subtype_val_eq hSc hρ]
  have hS : μ.comap (Subtype.val : S → B) = ν.comap Subtype.val := by
    refine Measure.ext_of_charFunDual (funext fun f => ?_)
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq S f
    rw [hchar μ h1 f g hg, hchar ν h2 f g hg, h]
  rw [← map_comap_subtype_val_eq hSc h1, ← map_comap_subtype_val_eq hSc h2, hS]

/-- A tight law whose one-dimensional images are centred normal is symmetric (any Banach `B`). -/
theorem map_neg_eq_self_of_isTight_of_map_eq_gaussianReal [CompleteSpace B] {γ : Measure B}
    [IsProbabilityMeasure γ]
    (hγt : IsTightMeasureSet {γ}) {v : StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ b : StrongDual ℝ B, γ.map b = gaussianReal 0 (v b)) : γ.map Neg.neg = γ := by
  refine ext_of_charFunDual_of_isTight (isTightMeasureSet_singleton_map hγt continuous_neg) hγt
    (funext fun b => ?_)
  have hneg : γ.map Neg.neg = γ.map (-ContinuousLinearMap.id ℝ B : B →L[ℝ] B) := by
    congr 1
  have hb : b.comp (-ContinuousLinearMap.id ℝ B) = (-1 : ℝ) • b := by
    ext x
    simp
  rw [hneg, charFunDual_map, hb, ← charFun_map_eq_charFunDual_smul,
    charFunDual_eq_charFun_map_one, hγ, charFun_gaussianReal, charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- **The stages are uniformly tight** (proof of Theorem 3.12.2, part (b), p. 562): if
`L = (γᵢ ⊗ wᵢ) ∘ (+)⁻¹` with `L` tight and every `γᵢ` tight and symmetric, then `{γᵢ}` and `{wᵢ}`
are uniformly tight. For `K` compact with `L(Kᶜ) ≤ ε/2`, Fubini's theorem gives `y₀` with
`γᵢ(K − y₀) ≥ 1 − ε/2`; by symmetry `γᵢ(½(K − K)) ≥ 1 − ε`. Then `wᵢ` is concentrated up to `ε`
on `K − K'` for a common compact `K'` of the `γᵢ`. -/
theorem isTightMeasureSet_range_of_stages {ι : Type*} {L : Measure B}
    (hL : IsTightMeasureSet {L}) {γ w : ι → Measure B} [∀ i, IsProbabilityMeasure (γ i)]
    [∀ i, IsProbabilityMeasure (w i)] (hγt : ∀ i, IsTightMeasureSet {γ i})
    (hsymm : ∀ i, (γ i).map Neg.neg = γ i)
    (hLeq : ∀ i, L = ((γ i).prod (w i)).map fun p => p.1 + p.2) :
    IsTightMeasureSet (range γ) ∧ IsTightMeasureSet (range w) := by
  have hsupp := fun i => exists_isClosed_isSeparable_of_isTight (hγt i)
  choose V hVc hVs hγV using hsupp
  have hadd : ∀ i, AEMeasurable (fun p : B × B => p.1 + p.2) ((γ i).prod (w i)) := fun i =>
    aemeasurable_add_prod (hVc i) (hVs i) (hγV i)
  have hLK : ∀ i {K : Set B}, IsClosed K →
      (γ i).prod (w i) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ) = L Kᶜ := fun i K hK => by
    rw [hLeq i, Measure.map_apply_of_aemeasurable (hadd i) hK.measurableSet.compl]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hL
  have hG : IsTightMeasureSet (range γ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hLK'⟩ := hL (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨(fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K),
      (hK.prod hK).image (by fun_prop), ?_⟩
    rintro _ ⟨i, rfl⟩
    set A : Set (B × B) := {p | p.1 ∈ V i ∧ p.1 + p.2 ∈ K} with hAdef
    have hA : MeasurableSet A := measurableSet_fst_mem_add_mem (hVc i) (hVs i) hK.isClosed
    have hAc : (γ i).prod (w i) Aᶜ ≤ ε / 2 := by
      calc (γ i).prod (w i) Aᶜ ≤ (γ i).prod (w i) (Prod.fst ⁻¹' (V i)ᶜ ∪
            (fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ) := by
            refine measure_mono fun p hp => ?_
            simp only [hAdef, mem_compl_iff, mem_ofPred_eq, not_and_or] at hp
            simpa only [mem_union, mem_preimage, mem_compl_iff] using hp
        _ ≤ (γ i).prod (w i) (Prod.fst ⁻¹' (V i)ᶜ) +
            (γ i).prod (w i) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ) := measure_union_le _ _
        _ = L Kᶜ := by
            rw [hLK i hK.isClosed, ← prod_univ, Measure.prod_prod, hγV i, zero_mul, zero_add]
        _ ≤ ε / 2 := hLK' L rfl
    rw [Measure.prod_apply_symm hA.compl] at hAc
    obtain ⟨y₀, hy₀⟩ := exists_le_lintegral (μ := w i)
      (measurable_measure_prodMk_right (μ := γ i) hA.compl).aemeasurable
    have h1 : γ i ((fun k => k - y₀) '' K)ᶜ ≤ ε / 2 := by
      refine (measure_mono fun x hx => ?_).trans (hy₀.trans hAc)
      simp only [mem_preimage, hAdef, mem_compl_iff, mem_ofPred_eq]
      rintro ⟨-, hxK⟩
      exact hx ⟨x + y₀, hxK, by simp⟩
    have hKc : IsClosed ((fun k => k - y₀) '' K) := (hK.image (by fun_prop)).isClosed
    have h2 : γ i (Neg.neg ⁻¹' ((fun k => k - y₀) '' K))ᶜ ≤ ε / 2 := by
      rw [← preimage_compl, ← Measure.map_apply measurable_neg hKc.measurableSet.compl,
        hsymm i]
      exact h1
    calc γ i ((fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K))ᶜ
        ≤ γ i (((fun k => k - y₀) '' K)ᶜ ∪ (Neg.neg ⁻¹' ((fun k => k - y₀) '' K))ᶜ) := by
          refine measure_mono fun x hx => ?_
          by_contra hcon
          simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage] at hcon
          obtain ⟨⟨k₁, hk₁, h₁⟩, ⟨k₂, hk₂, h₂⟩⟩ := hcon
          refine hx ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, ?_⟩
          simp only at h₁ h₂ ⊢
          rw [show k₁ - k₂ = (k₁ - y₀) - (k₂ - y₀) by abel, h₁, h₂, sub_neg_eq_add, ← two_smul ℝ,
            smul_smul]
          norm_num
      _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add h1 h2)
      _ = ε := ENNReal.add_halves ε
  refine ⟨hG, ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hG ⊢
  intro ε hε
  obtain ⟨K, hK, hLK'⟩ := hL (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K', hK', hGK'⟩ := hG (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨(fun p : B × B => p.1 - p.2) '' (K ×ˢ K'), (hK.prod hK').image (by fun_prop), ?_⟩
  rintro _ ⟨i, rfl⟩
  calc w i ((fun p : B × B => p.1 - p.2) '' (K ×ˢ K'))ᶜ
      = (γ i).prod (w i) (Prod.snd ⁻¹' ((fun p : B × B => p.1 - p.2) '' (K ×ˢ K'))ᶜ) := by
        rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]
    _ ≤ (γ i).prod (w i) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ ∪ Prod.fst ⁻¹' K'ᶜ) := by
        refine measure_mono fun p hp => ?_
        by_contra hcon
        simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
        exact hp ⟨(p.1 + p.2, p.1), ⟨hcon.1, hcon.2⟩, by simp⟩
    _ ≤ (γ i).prod (w i) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ) +
        (γ i).prod (w i) (Prod.fst ⁻¹' K'ᶜ) := measure_union_le _ _
    _ = L Kᶜ + γ i K'ᶜ := by
        rw [hLK i hK.isClosed, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hLK' L rfl) (hGK' _ ⟨i, rfl⟩)
    _ = ε := ENNReal.add_halves ε

omit [NormedSpace ℝ B] in
/-- A limit of a uniformly tight family of laws is tight (portmanteau for open sets). -/
theorem isTightMeasureSet_singleton_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {g : ι → ProbabilityMeasure B} (hgt : IsTightMeasureSet (range fun i => (g i : Measure B)))
    {γ : ProbabilityMeasure B} (h : Tendsto g F (𝓝 γ)) : IsTightMeasureSet {(γ : Measure B)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hgt ⊢
  intro ε hε
  obtain ⟨K, hK, hle⟩ := hgt ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ rfl
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hK.isClosed.isOpen_compl).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun i => hle _ ⟨i, rfl⟩))

/-- **Every limit point of the stages satisfies the requirements** (Theorem 3.12.2, part (b),
p. 562, any Banach `B`). Let `L` be tight and `(γᵢ, wᵢ)` uniformly tight laws with
`φ_L = φ_{γᵢ} φ_{wᵢ}`, `b(γᵢ) = N(0, vᵢ(b))`, `vᵢ(b) → v₀(b)` along `l`, and `γᵢ` concentrated on a
closed `C`. Every cluster point `(γ₀, w₀)` of `(γᵢ, wᵢ)` along `l` consists of tight laws with
`b(γ₀) = N(0, v₀(b))`, `γ₀(Cᶜ) = 0`, and `L` the law of `G + W` for independent `G ~ γ₀`,
`W ~ w₀`. -/
theorem stage_limit_of_mapClusterPt [CompleteSpace B] {ι : Type*} {l : Filter ι}
    {L : Measure B} [IsProbabilityMeasure L] (hLt : IsTightMeasureSet {L})
    {g w : ι → ProbabilityMeasure B}
    (hgt : IsTightMeasureSet (range fun i => (g i : Measure B)))
    (hwt : IsTightMeasureSet (range fun i => (w i : Measure B)))
    (hconv : ∀ i (b : StrongDual ℝ B),
      charFunDual L b = charFunDual (g i : Measure B) b * charFunDual (w i : Measure B) b)
    {v : ι → StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ i (b : StrongDual ℝ B), (g i : Measure B).map b = gaussianReal 0 (v i b))
    {v₀ : StrongDual ℝ B → ℝ≥0} (hv : ∀ b, Tendsto (fun i => v i b) l (𝓝 (v₀ b)))
    {C : Set B} (hC : IsClosed C) (hγC : ∀ i, (g i : Measure B) Cᶜ = 0)
    {p : ProbabilityMeasure B × ProbabilityMeasure B}
    (hp : MapClusterPt p l fun i => (g i, w i)) :
    IsTightMeasureSet {(p.1 : Measure B)} ∧ IsTightMeasureSet {(p.2 : Measure B)} ∧
      (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b = gaussianReal 0 (v₀ b)) ∧
      (p.1 : Measure B) Cᶜ = 0 ∧
      AEMeasurable (fun q : B × B => q.1 + q.2) ((p.1 : Measure B).prod p.2) ∧
      ((p.1 : Measure B).prod (p.2 : Measure B)).map (fun q => q.1 + q.2) = L := by
  obtain ⟨U, hU, hUp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  have hg : Tendsto g U (𝓝 p.1) := (continuous_fst.tendsto p).comp hUp
  have hw : Tendsto w U (𝓝 p.2) := (continuous_snd.tendsto p).comp hUp
  have ht1 := isTightMeasureSet_singleton_of_tendsto hgt hg
  have ht2 := isTightMeasureSet_singleton_of_tendsto hwt hw
  obtain ⟨V, hVc, hVs, hV⟩ := exists_isClosed_isSeparable_of_isTight ht1
  have hadd := aemeasurable_add_prod (w := (p.2 : Measure B)) hVc hVs hV
  have hchar : ∀ b : StrongDual ℝ B, charFunDual L b =
      charFunDual (p.1 : Measure B) b * charFunDual (p.2 : Measure B) b := by
    intro b
    have h1 := (tendsto_charFunDual_of_tendsto hg b).mul (tendsto_charFunDual_of_tendsto hw b)
    have h2 : (fun i => charFunDual (g i : Measure B) b * charFunDual (w i : Measure B) b) =
        fun _ => charFunDual L b := funext fun i => (hconv i b).symm
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  refine ⟨ht1, ht2, fun b => ?_, ?_, hadd, ?_⟩
  · refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_eq_charFunDual_smul]
    have h1 := tendsto_charFunDual_of_tendsto hg (t • b)
    have h2 : Tendsto (fun i => charFunDual (g i : Measure B) (t • b)) U
        (𝓝 (charFun (gaussianReal 0 (v₀ b)) t)) := by
      have : (fun i => charFunDual (g i : Measure B) (t • b)) =
          fun i => charFun (gaussianReal 0 (v i b)) t := funext fun i => by
        rw [← charFun_map_eq_charFunDual_smul, hγ]
      rw [this]
      exact ((continuous_charFun_gaussianReal t).tendsto _).comp ((hv b).mono_left hU)
    exact tendsto_nhds_unique h1 h2
  · have hCm : MeasurableSet C := hC.measurableSet
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hg hC
    have h2 : (fun i => (g i : Measure B) C) = fun _ => 1 :=
      funext fun i => (prob_compl_eq_zero_iff hCm).1 (hγC i)
    rw [h2, limsup_const] at h1
    exact (prob_compl_eq_zero_iff hCm).2 (le_antisymm prob_le_one h1)
  · refine ext_of_charFunDual_of_isTight (isTightMeasureSet_map_add_prod ht1 ht2 hadd) hLt
      (funext fun b => ?_)
    rw [charFunDual_map_add_prod hadd b, hchar b]

end Tight

section Stages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- Asymptotically normal experiments restricted to a linear subspace `F` of `H` are
asymptotically normal. -/
theorem AsymptoticallyNormal.restrict {P : ∀ n, H → Measure (𝒳 n)}
    (h : AsymptoticallyNormal P) (F : Submodule ℝ H) :
    AsymptoticallyNormal (fun n (f : F) => P n f) := by
  obtain ⟨Δ, h1, h2, h3⟩ := h
  refine ⟨fun n f => Δ n f, fun n f => by simpa using h1 n f, fun f => by simpa using h2 f,
    fun k hs => ?_⟩
  obtain ⟨ν, hν, hw, hg⟩ := h3 k fun j => hs j
  refine ⟨ν, hν, by simpa using hw, fun a => ?_⟩
  rw [hg a]
  congr 2
  have : ((∑ j, a j • hs j : F) : H) = ∑ j, a j • (hs j : H) := by simp
  rw [← this]
  rfl

omit [MeasurableSpace B] [BorelSpace B] in
/-- A regular parameter restricted to a linear subspace `F` of `H` is regular, with derivative
the restriction of `κ̇`. -/
theorem RegularParameter.restrict {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (h : RegularParameter κ κdot r) (F : Submodule ℝ H) :
    RegularParameter (fun n (f : F) => κ n f) (κdot.comp F.subtypeL) r := fun f => by
  simpa using h f

omit [BorelSpace B] in
/-- A regular estimator sequence remains regular for the experiments restricted to `F`. -/
theorem RegularEstimator.restrict {P : ∀ n, H → Measure (𝒳 n)} {κ : ∀ _ : ℕ, H → B}
    {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {L : Measure B} (h : RegularEstimator P κ r T L)
    (F : Submodule ℝ H) :
    RegularEstimator (fun n (f : F) => P n f) (fun n (f : F) => κ n f) r T L :=
  ⟨h.1, h.2.1, fun f => h.2.2 f⟩

/-- **The stages of Theorem 3.12.2, part (b)** (p. 562) for nonseparable `B` and arbitrary
estimators: for every linear subspace `F` of `H` (the book takes `F` finite-dimensional) there are
tight laws `γ_F`, `w_F` with `L = (γ_F ⊗ w_F) ∘ (+)⁻¹`, `b(γ_F) = N(0, ‖(b ∘ κ̇)|_F‖²)` and `γ_F`
concentrated on the closure of `κ̇(H)`. They are the laws of `G`, `W` in the convolution theorem
for the experiments restricted to `F` (`convolutionConclusion_of_regularEstimator`). -/
theorem convolutionStages_exist {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (F : Submodule ℝ H) :
    ∃ γ w : Measure B, IsProbabilityMeasure γ ∧ IsProbabilityMeasure w ∧
      IsTightMeasureSet {γ} ∧ IsTightMeasureSet {w} ∧
      AEMeasurable (fun p : B × B => p.1 + p.2) (γ.prod w) ∧
      L = (γ.prod w).map (fun p => p.1 + p.2) ∧
      (∀ b : StrongDual ℝ B, γ.map b = gaussianReal 0 (‖(b.comp κdot).comp F.subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := by
  obtain ⟨Ω', mΩ, μ, G, W, hμ, ⟨hGm, hGt, hGlaw⟩, hWm, hWt, hind, -, hlaw, hsupp⟩ :=
    convolutionConclusion_of_regularEstimator (hAN.restrict F) (hRP.restrict F)
      (hRE.restrict F)
  have hγp : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 hμ
  have hwp : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 hμ
  obtain ⟨V, hVc, hVs, hV⟩ := exists_isClosed_isSeparable_of_isTight hGt
  have hadd := aemeasurable_add_prod (w := μ.map W) hVc hVs hV
  have hjoint : μ.map (fun ω => (G ω, W ω)) = (μ.map G).prod (μ.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hGm.aemeasurable hWm.aemeasurable).1 hind
  refine ⟨μ.map G, μ.map W, hγp, hwp, hGt, hWt, hadd, ?_, fun b => ?_, ?_⟩
  · rw [← hjoint, AEMeasurable.map_map_of_aemeasurable (by rwa [hjoint])
      (hGm.prodMk hWm).aemeasurable]
    exact hlaw.symm
  · rw [Measure.map_map b.continuous.measurable hGm]
    exact hGlaw b
  · rw [Measure.map_apply hGm isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hsupp)
    exact fun h => hω (closure_mono (range_comp_subset_range _ _) h)

/-- **Theorem 3.12.2, part (b), every limit point, for every family of stages** (p. 562), any
real Banach `B` with its Borel σ-field. Let `L` be a tight Borel probability law and, for every
finite-dimensional subspace `F` of `H`, let `(γ_F, w_F)` be any stage: laws with `γ_F` tight,
`L = (γ_F ⊗ w_F) ∘ (+)⁻¹` (`L` is the law of `G + W` for independent `G ~ γ_F`, `W ~ w_F`),
`b(γ_F) = N(0, ‖(b ∘ κ̇)|_F‖²)` for `b ∈ B*`, and `γ_F` concentrated on the closure of `κ̇(H)`.
Direct the subspaces by inclusion. A *limit point* is a cluster point of the net
`F ↦ (γ_F, w_F)` of pairs of marginal laws, in the product of the weak topologies (for
independent pairs, the law of `(G_F, W_F)` is the product law). Then a limit point exists, and
every limit point `(γ₀, w₀)` satisfies the requirements of the theorem: `b(γ₀) = N(0, ‖b ∘ κ̇‖²)`,
`L = (γ₀ ⊗ w₀) ∘ (+)⁻¹`, and `ConvolutionConclusion` holds with `G`, `W` the coordinates of
`B × B` under `γ₀ ⊗ w₀`. Tightness of `w_F`, which the book also asks, follows and is not
assumed. -/
theorem convolution_everyLimitPoint_of_stages [CompleteSpace B] {κdot : H →L[ℝ] B}
    {L : Measure B} [IsProbabilityMeasure L] (hLt : IsTightMeasureSet {L})
    {g w : {F : Submodule ℝ H // FiniteDimensional ℝ F} → ProbabilityMeasure B}
    (hγt : ∀ F, IsTightMeasureSet {(g F : Measure B)})
    (hLeq : ∀ F, L = ((g F : Measure B).prod (w F : Measure B)).map (fun p => p.1 + p.2))
    (hγ : ∀ F (b : StrongDual ℝ B), (g F : Measure B).map b =
      gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2))
    (hγC : ∀ F, (g F : Measure B) (closure (range κdot))ᶜ = 0) :
    (∃ p, MapClusterPt p atTop fun F => (g F, w F)) ∧
      ∀ p, MapClusterPt p atTop (fun F => (g F, w F)) →
        (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b =
          gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) ∧
        L = ((p.1 : Measure B).prod (p.2 : Measure B)).map (fun q => q.1 + q.2) ∧
        ConvolutionConclusion κdot L := by
  let D := {F : Submodule ℝ H // FiniteDimensional ℝ F}
  have hadd : ∀ F : D, AEMeasurable (fun p : B × B => p.1 + p.2)
      ((g F : Measure B).prod (w F : Measure B)) := fun F => by
    obtain ⟨V, hVc, hVs, hV⟩ := exists_isClosed_isSeparable_of_isTight (hγt F)
    exact aemeasurable_add_prod hVc hVs hV
  have hsymm : ∀ F : D, (g F : Measure B).map Neg.neg = g F := fun F =>
    map_neg_eq_self_of_isTight_of_map_eq_gaussianReal (hγt F) (hγ F)
  obtain ⟨hGt, hWt⟩ := isTightMeasureSet_range_of_stages (γ := fun F => (g F : Measure B))
    (w := fun F => (w F : Measure B)) hLt hγt hsymm hLeq
  have hconv : ∀ F (b : StrongDual ℝ B), charFunDual L b =
      charFunDual (g F : Measure B) b * charFunDual (w F : Measure B) b := fun F b => by
    rw [← charFunDual_map_add_prod (hadd F) b, ← hLeq F]
  have : Nonempty D := ⟨⟨⊥, inferInstance⟩⟩
  have : IsDirected D (· ≤ ·) := ⟨fun a b => by
    have := a.2
    have := b.2
    exact ⟨⟨a.1 ⊔ b.1, inferInstance⟩, show a.1 ≤ a.1 ⊔ b.1 from le_sup_left,
      show b.1 ≤ a.1 ⊔ b.1 from le_sup_right⟩⟩
  have hv : ∀ b : StrongDual ℝ B, Tendsto (fun F : D => ‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)
      atTop (𝓝 (‖b.comp κdot‖₊ ^ 2)) := fun b => by
    rw [← NNReal.tendsto_coe]
    simpa using (tendsto_norm_comp_subtypeL (b.comp κdot)).pow 2
  refine ⟨?_, fun p hp => ?_⟩
  · have hcg : IsCompact (closure (range g)) := isCompact_closure_of_isTightMeasureSet
      (hGt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
    have hcw : IsCompact (closure (range w)) := isCompact_closure_of_isTightMeasureSet
      (hWt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
    obtain ⟨p, -, hp⟩ := (hcg.prod hcw).exists_mapClusterPt (f := atTop)
      (u := fun F => (g F, w F)) (le_principal_iff.2 (mem_map.2 (univ_mem' fun F =>
        ⟨subset_closure ⟨F, rfl⟩, subset_closure ⟨F, rfl⟩⟩)))
    exact ⟨p, hp⟩
  obtain ⟨ht1, ht2, hG, hC, hadd₀, hlaw⟩ := stage_limit_of_mapClusterPt hLt hGt hWt hconv
    hγ hv isClosed_closure hγC hp
  refine ⟨hG, hlaw.symm, B × B, inferInstance, (p.1 : Measure B).prod (p.2 : Measure B),
    Prod.fst, Prod.snd, inferInstance, ⟨measurable_fst, ?_, fun b => ?_⟩, measurable_snd, ?_,
    ?_, hadd₀, hlaw, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact ht1
  · rw [show (fun ω : B × B => b ω.1) = ⇑b ∘ Prod.fst from rfl,
      ← Measure.map_map b.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact hG b
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact ht2
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · rw [ae_iff]
    have : {a : B × B | ¬a.1 ∈ closure (range κdot)} = Prod.fst ⁻¹' (closure (range κdot))ᶜ :=
      rfl
    rw [this, ← prod_univ, Measure.prod_prod, hC, zero_mul]

/-- **Theorem 3.12.2, part (b), in the book's form, for nonseparable `B` and arbitrary
estimators** (pp. 561–562). Let `B` be a real Banach space with its Borel σ-field, `H` any real
inner product space, the experiments asymptotically normal, and the parameters and estimators
regular with limit law `L`. Then stages `(γ_F, w_F)` exist for the finite-dimensional subspaces
`F` of `H` (`convolutionStages_exist`), and for them the conclusions of
`convolution_everyLimitPoint_of_stages` hold, which applies to every family of stages: the net
of pairs of marginal laws (product of weak topologies) has a limit point, and every limit point
satisfies the requirements of the theorem. -/
theorem convolution_everyLimitPoint [CompleteSpace B] {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) :
    ∃ g w : {F : Submodule ℝ H // FiniteDimensional ℝ F} → ProbabilityMeasure B,
      (∀ F, IsTightMeasureSet {(g F : Measure B)} ∧ IsTightMeasureSet {(w F : Measure B)} ∧
        L = ((g F : Measure B).prod (w F : Measure B)).map (fun p => p.1 + p.2) ∧
        (∀ b : StrongDual ℝ B, (g F : Measure B).map b =
          gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)) ∧
        (g F : Measure B) (closure (range κdot))ᶜ = 0) ∧
      (∃ p, MapClusterPt p atTop fun F => (g F, w F)) ∧
      ∀ p, MapClusterPt p atTop (fun F => (g F, w F)) →
        (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b =
          gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) ∧
        L = ((p.1 : Measure B).prod (p.2 : Measure B)).map (fun q => q.1 + q.2) ∧
        ConvolutionConclusion κdot L := by
  have hL : IsProbabilityMeasure L := hRE.1
  have hLt : IsTightMeasureSet {L} := hRE.2.1
  have hstage := fun F : {F : Submodule ℝ H // FiniteDimensional ℝ F} =>
    convolutionStages_exist hAN hRP hRE F.1
  choose γ w hγp hwp hγt hwt _ hLeq hγ hγC using hstage
  let g := fun F => (⟨γ F, hγp F⟩ : ProbabilityMeasure B)
  let w' := fun F => (⟨w F, hwp F⟩ : ProbabilityMeasure B)
  exact ⟨g, w', fun F => ⟨hγt F, hwt F, hLeq F, hγ F, hγC F⟩,
    convolution_everyLimitPoint_of_stages (g := g) (w := w') hLt hγt hLeq hγ hγC⟩

end Stages

section Example

/-- Non-vacuity of `convolution_everyLimitPoint`: in the Gaussian shift `Pₙ,ₕ = N(h, 1)` on
`H = B = ℝ` with the regular estimator `Tₙ(x) = x` (limit law `N(0, 1)`), stages exist, the net
has a limit point, and every limit point `(γ₀, w₀)` has `γ₀ = N(0, 1)`. -/
example : ∃ g w : {F : Submodule ℝ ℝ // FiniteDimensional ℝ F} → ProbabilityMeasure ℝ,
    (∃ p, MapClusterPt p atTop fun F => (g F, w F)) ∧
    ∀ p, MapClusterPt p atTop (fun F => (g F, w F)) →
      (p.1 : Measure ℝ) = gaussianReal 0 1 := by
  have hRE : RegularEstimator (fun (_ : ℕ) (h : ℝ) => gaussianReal h 1) (fun _ h => h)
      (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ x => x) (gaussianReal 0 1) := by
    refine ⟨inferInstance, isTightMeasureSet_singleton, fun h f => ?_⟩
    have hm : Measurable fun x : ℝ => x - h := measurable_id.sub_const h
    have hc : outerExp (gaussianReal h 1) (fun x => f (x - h)) =
        ∫ y, f y ∂gaussianReal 0 1 := by
      rw [outerExp_eq_integral (isBoundedMap_comp f (fun x : ℝ => x - h))
          (f.continuous.measurable.comp hm)]
      rw [show (0 : ℝ) = h - h from (sub_self h).symm, ← gaussianReal_map_sub_const h,
        integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun _ => hc.symm
  obtain ⟨g, w, -, hex, hall⟩ := convolution_everyLimitPoint (κdot := ContinuousLinearMap.id ℝ ℝ)
    asymptoticallyNormal_gaussianShift (fun h => by simp) hRE
  refine ⟨g, w, hex, fun p hp => ?_⟩
  have := (hall p hp).1 (ContinuousLinearMap.id ℝ ℝ)
  have hid : ⇑(ContinuousLinearMap.id ℝ ℝ) = id := rfl
  rw [ContinuousLinearMap.comp_id, hid, Measure.map_id] at this
  rw [this]
  congr 1
  ext
  simp

end Example

end EmpiricalProcess
