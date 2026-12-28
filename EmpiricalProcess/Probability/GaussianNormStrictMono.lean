/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianConvexLevel
import EmpiricalProcess.Statistics.GaussianNormContinuity

/-!
# Corollary A.2.10: strict increase of the distribution function of the norm

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Corollary A.2.10 (p. 610): for a non-degenerate Gaussian random element `X` of a separable
Banach space whose support contains `0`, the distribution function of `‖X‖` is continuous on `ℝ`
and strictly increasing on `ℝ₊`; in particular this holds if `X` is zero-mean and non-zero.

The general form, with the book's hypotheses, is
`GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn`. This file adds the book's
"in particular" and the version for tight Gaussian laws on `ℓ^∞(T)`.

## Main results

* `measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self`: **Corollary A.2.10, zero-mean
  case**: for a symmetric Gaussian measure `μ ≠ δ₀` on a separable real Banach space, the
  distribution function of the norm is continuous on `ℝ` and strictly increasing on `ℝ₊`.
* `measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight`: the same for a tight law on `ℓ^∞(T)`
  (not separable) whose finite-dimensional marginals are centered multivariate normal, for
  instance the law of a tight Brownian bridge, provided it is not `δ₀`.

## Deviations from the book

* "Zero-mean" is read as symmetric, `μ ∘ (−·)⁻¹ = μ`; for a Gaussian measure the two agree. That
  the support contains `0` is proved from Proposition A.2.7
  (`measure_closedBall_zero_pos_of_isGaussian`) instead of the book's Anderson lemma.
* On `ℓ^∞(T)` the law is carried by a separable closed subspace on which it is Gaussian
  (Lemma 3.10.8 and the Hahn–Banach theorem) and symmetric; the reduction is the one used for
  the continuity part in `EmpiricalProcess.measure_norm_eq_eq_zero_of_isTight`.
-/

namespace EmpiricalProcess
namespace GaussianConvexLevel

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- **Corollary A.2.10, zero-mean case** (van der Vaart and Wellner (2023), p. 610): for a
symmetric Gaussian measure `μ ≠ δ₀` on a separable real Banach space, `μ{‖x‖ = c} = 0` for every
real `c` and `t ↦ μ{‖x‖ ≤ t}` is strictly increasing on `ℝ₊`. "Symmetric" (`μ ∘ (−·)⁻¹ = μ`)
replaces the book's "zero-mean". Non-vacuity: `N(0, 1)` on `ℝ`
(`measure_norm_eq_eq_zero_and_strictMonoOn_gaussianReal_symm`). -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self
    (hsymm : μ.map (fun x => -x) = μ) (hne : μ ≠ Measure.dirac 0) :
    (∀ c : ℝ, μ {x | ‖x‖ = c} = 0) ∧
      StrictMonoOn (fun t => μ.real {x | ‖x‖ ≤ t}) (Ici 0) :=
  measure_norm_eq_eq_zero_and_strictMonoOn
    (fun _ hr => measure_closedBall_zero_pos_of_isGaussian hsymm hr) hne

end Banach

/-- **Non-vacuity of the zero-mean case of Corollary A.2.10**: `N(0, 1)` on `ℝ` is symmetric and
not `δ₀`. -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn_gaussianReal_symm :
    (∀ c : ℝ, gaussianReal 0 1 {x : ℝ | ‖x‖ = c} = 0) ∧
      StrictMonoOn (fun t => (gaussianReal 0 1).real {x : ℝ | ‖x‖ ≤ t}) (Ici 0) := by
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  exact measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self hs
    (gaussianReal_zero_one_ne_dirac 0)

section LInf

variable {T : Type*}

/-- **Corollary A.2.10 for tight Gaussian laws on `ℓ^∞(T)`** (van der Vaart and Wellner (2023),
p. 610): let `ν` be a tight law on `ℓ^∞(T)` whose finite-dimensional marginals are centered
multivariate normal (for instance the law of a tight Brownian bridge), and `ν ≠ δ₀`. Then
`ν{‖z‖ = c} = 0` for every real `c`, and `t ↦ ν{‖z‖ ≤ t}` is strictly increasing on `ℝ₊`. The
space `ℓ^∞(T)` need not be separable: `ν` is carried by the closed linear span `V` of a
σ-compact set of full measure, which is separable; the restriction of `ν` to `V` is Gaussian
(Lemma 3.10.8, `isGaussian_map_of_isGaussianProcess`, and the Hahn–Banach theorem) and
symmetric, and `measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self` applies.
Non-vacuity: `measure_norm_eq_eq_zero_and_strictMonoOn_linfUnit` (the law of `Z · 1` on
`ℓ^∞(Unit)`); the Brownian bridge law `ν` of
`EmpiricalProcess.tendsto_measure_norm_gt_linPath_singleton` also satisfies all hypotheses (its
marginals are centered normal by `map_add_absolutelyContinuous_of_weakConv_empProc`, and
`ν ≠ δ₀`). -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) :
    (∀ c : ℝ, ν {z | ‖z‖ = c} = 0) ∧
      StrictMonoOn (fun t => ν.real {z | ‖z‖ ≤ t}) (Ici 0) := by
  -- a σ-compact set of full measure
  choose K hKc hKν using fun n : ℕ => ht (1 / ((n : ℝ) + 1)) (by positivity)
  set S0 := ⋃ n, K n with hS0
  have hS0m : MeasurableSet S0 := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hS0ν : ν S0ᶜ = 0 := by
    have hge : ∀ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) ≤ ν S0 := fun n =>
      (hKν n).trans (measure_mono (subset_iUnion K n))
    have h1 : (1 : ℝ≥0∞) ≤ ν S0 := by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal (1 - 0))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [sub_zero, ENNReal.ofReal_one] at hlim
      exact le_of_tendsto' hlim hge
    rw [measure_compl hS0m (measure_ne_top _ _), measure_univ]
    exact tsub_eq_zero_of_le h1
  -- the separable closed subspace `V`
  set V : Submodule ℝ (LInf T) := (Submodule.span ℝ S0).topologicalClosure with hVdef
  have hVc : IsClosed (V : Set (LInf T)) := Submodule.isClosed_topologicalClosure _
  have hVsep : TopologicalSpace.IsSeparable (V : Set (LInf T)) := by
    rw [hVdef, Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.iUnion fun n => (hKc n).isSeparable).span.closure
  have hS0V : S0 ⊆ V := Submodule.subset_span.trans
    (Submodule.le_topologicalClosure (Submodule.span ℝ S0))
  have hVν : ∀ᵐ z ∂ν, z ∈ (V : Set (LInf T)) :=
    measure_mono_null (compl_subset_compl.2 hS0V) hS0ν
  have : TopologicalSpace.SeparableSpace V := hVsep.separableSpace
  have : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  have : CompleteSpace V := hVc.completeSpace_coe
  have : BorelSpace V := Subtype.borelSpace _
  have hemb : MeasurableEmbedding (Subtype.val : V → LInf T) :=
    MeasurableEmbedding.subtypeVal hVc.measurableSet
  set μV : Measure V := ν.comap Subtype.val with hμVdef
  have hmapV : μV.map Subtype.val = ν := by
    rw [hμVdef, hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hVν
  have : IsProbabilityMeasure μV := ⟨by
    have := congrArg (fun m : Measure (LInf T) => m univ) hmapV
    simp only [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
      measure_univ] at this
    exact this⟩
  -- `ν` is Gaussian on `ℓ^∞(T)`
  have hGP : IsGaussianProcess (fun t (z : LInf T) => z t) ν :=
    isGaussianProcess_coord_of_map_coordVec_eq (m := fun _ _ => 0)
      (S := fun k c => (hmarg k c).choose) fun k c => (hmarg k c).choose_spec
  have hνG : IsGaussian ν := by
    have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧
        ν ((fun z : LInf T => z) ⁻¹' Cᶜ) ≤ ε := by
      intro ε hε
      rcases eq_or_ne ε ⊤ with rfl | hεt
      · exact ⟨∅, isCompact_empty, le_top⟩
      obtain ⟨C, hC, hνC⟩ := ht ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
      refine ⟨C, hC, ?_⟩
      have := measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hνC
      rwa [ENNReal.ofReal_toReal hεt] at this
    have := isGaussian_map_of_isGaussianProcess (P := ν) (X := fun z => z) htight hGP
    rwa [Measure.map_id'] at this
  -- `μV` is Gaussian
  have : IsGaussian μV := by
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq V L
    have hL : (L : V → ℝ) = g ∘ Subtype.val := by funext x; exact (hg x).symm
    refine ⟨ν[g], (Var[g; ν]).toNNReal, ?_⟩
    rw [hL, ← Measure.map_map g.continuous.measurable hemb.measurable, hmapV,
      IsGaussian.map_eq_gaussianReal g]
  -- `μV` is symmetric and not `δ₀`
  have hsymm : μV.map (fun x => -x) = μV := by
    have hcomm : (Subtype.val : V → LInf T) ∘ (fun x => -x) = (fun z => -z) ∘ Subtype.val := by
      funext x; rfl
    have h1 : (μV.map (fun x => -x)).map Subtype.val = μV.map Subtype.val := by
      rw [Measure.map_map hemb.measurable measurable_neg, hcomm,
        ← Measure.map_map measurable_neg hemb.measurable, hmapV,
        map_neg_eq_self_of_isTight ht hmarg]
    rw [← hemb.comap_map (μV.map fun x => -x), h1, hemb.comap_map]
  have hneV : μV ≠ Measure.dirac 0 := by
    intro h
    apply hne
    rw [← hmapV, h, Measure.map_dirac' hemb.measurable]
    rfl
  obtain ⟨hcont, hmono⟩ := measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self hsymm hneV
  -- transfer back to `ℓ^∞(T)`
  have htr : ∀ A : Set ℝ, MeasurableSet A → ν {z | ‖z‖ ∈ A} = μV {x | ‖x‖ ∈ A} := by
    intro A hA
    rw [← hmapV]
    show (μV.map Subtype.val) ((fun z : LInf T => ‖z‖) ⁻¹' A) = _
    rw [Measure.map_apply hemb.measurable (measurable_norm hA)]
    rfl
  refine ⟨fun c => ?_, fun s hs t ht' hst => ?_⟩
  · have h := htr {c} (measurableSet_singleton c)
    simp only [mem_singleton_iff] at h
    rw [h]
    exact hcont c
  · have h1 := htr (Iic s) measurableSet_Iic
    have h2 := htr (Iic t) measurableSet_Iic
    simp only [mem_Iic] at h1 h2
    simp only [measureReal_def, h1, h2]
    exact hmono hs ht' hst

/-- **Non-vacuity of `measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight`.** On `ℓ^∞(Unit)`,
let `ν` be the law of `Z · 1` with `Z ~ N(0, 1)` and `1` the constant function. Every hypothesis
of `measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight` is discharged: `ν` is tight (an image of
a compact set under the continuous embedding), its marginals are the centered Gaussian laws of
`(Z, …, Z)`, and `ν ≠ δ₀`. -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn_linfUnit :
    (∀ c : ℝ, (gaussianReal 0 1).map (fun x : ℝ => x • (lp.single ∞ () (1 : ℝ) : LInf Unit))
        {z | ‖z‖ = c} = 0) ∧
      StrictMonoOn (fun t => ((gaussianReal 0 1).map
        (fun x : ℝ => x • (lp.single ∞ () (1 : ℝ) : LInf Unit))).real {z | ‖z‖ ≤ t}) (Ici 0) := by
  set e : LInf Unit := lp.single ∞ () (1 : ℝ) with hedef
  have he : ∀ t : Unit, e t = 1 := fun t => by
    cases t; simp [hedef, lp.single_apply]
  set emb : ℝ → LInf Unit := fun x => x • e with hemb
  have hcont : Continuous emb := continuous_id.smul continuous_const
  set ν := (gaussianReal 0 1).map emb with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  refine measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight (ν := ν) ?_ ?_ ?_
  · intro ε hε
    obtain ⟨K, -, hKc, hK⟩ :=
      (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).exists_isCompact_lt_add
        (μ := gaussianReal 0 1) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
    refine ⟨emb '' K, hKc.image hcont, ?_⟩
    rw [hν, Measure.map_apply hcont.measurable (hKc.image hcont).isClosed.measurableSet]
    refine le_trans ?_ (measure_mono (subset_preimage_image emb K))
    rw [measure_univ] at hK
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 hK.le
  · intro k c
    set v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hv
    set M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearMap.toSpanSingleton ℝ v
      with hM
    have hcomp : coordVec c ∘ emb = M := by
      funext x
      ext j
      simp [hemb, hM, hv, coordVec, he]
    have hmap : ν.map (coordVec c) = (gaussianReal 0 1).map M := by
      rw [hν, Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp]
    have h0 : ((gaussianReal 0 1).map M)[id] = 0 := by
      rw [integral_map M.continuous.measurable.aemeasurable aestronglyMeasurable_id]
      calc ∫ x, id (M x) ∂gaussianReal 0 1 = M (∫ x, x ∂gaussianReal 0 1) :=
            M.integral_comp_comm (IsGaussian.integrable_id (μ := gaussianReal 0 1))
        _ = 0 := by rw [integral_id_gaussianReal, map_zero]
    exact ⟨_, hmap.trans (eq_multivariateGaussian_gaussianCovMatrix _ h0)⟩
  · intro h
    have h1 := congrArg (fun m : Measure (LInf Unit) => m {0}) h
    rw [Measure.dirac_apply_of_mem (mem_singleton 0), hν,
      Measure.map_apply hcont.measurable (measurableSet_singleton 0)] at h1
    have hpre : emb ⁻¹' {0} = {0} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hemb]
      constructor
      · intro hx
        have := congrArg (fun z : LInf Unit => z ()) hx
        simpa [he] using this
      · intro hx; rw [hx, zero_smul]
    rw [hpre, GaussianIsoperimetry.gaussianReal_zero_one_singleton] at h1
    exact zero_ne_one h1

end LInf

end GaussianConvexLevel
end EmpiricalProcess
