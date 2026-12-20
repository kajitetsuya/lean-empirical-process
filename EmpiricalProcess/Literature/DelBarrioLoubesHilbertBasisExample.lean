/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesHilbertDuality
import Mathlib.Probability.Distributions.Geometric

/-!
# Quadratic transport duality with genuinely infinite-dimensional support

Del Barrio and Loubes (2019), *Central limit theorems for empirical transportation cost
in general dimension*, Annals of Probability 47, display (2), p. 930, states quadratic
transport duality on Euclidean space. Here a concrete example exercises its extension
to the separable Hilbert space `ℓ²(ℕ)`.

The first law assigns geometric masses `2^{-(n+1)}` to an orthonormal Hilbert basis.
The second law dilates these atoms by `2`. Both support spans are infinite-dimensional.
The plan matching each basis vector with its dilation has cost `1`. The globally feasible
inner-product dual potentials `φ(x)=‖x‖²`, `ψ(y)=‖y‖²/4` attain value `2`. Their integrals
are both `1`, on the unit and radius-two spheres carrying the marginals.
-/

namespace EmpiricalProcess.DelBarrioLoubes

noncomputable section

open Filter Set Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

local notation "H" => lp (fun _ : ℕ => ℝ) 2

private local instance : MeasurableSpace H := borel H
private local instance : BorelSpace H := ⟨rfl⟩
private local instance : SecondCountableTopology H := by
  have := separableSpace_l2
  infer_instance

private def halfParameter : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def hilbertBasisAtom (n : ℕ) : H :=
  (default : HilbertBasis ℕ ℝ H) n

private theorem norm_hilbertBasisAtom (n : ℕ) : ‖hilbertBasisAtom n‖ = 1 :=
  (default : HilbertBasis ℕ ℝ H).orthonormal.norm_eq_one n

private theorem measurable_scaledBasis (a : ℝ) :
    Measurable (fun n => a • hilbertBasisAtom n) := measurable_of_countable _

/-- The law of `a e_N` in `ℓ²(ℕ)`, where `e_n` is the default orthonormal Hilbert basis
and `P(N=n)=2^{-(n+1)}`. The measurable structure is the Borel σ-algebra. -/
noncomputable def l2BasisLaw (a : ℝ) : Measure H :=
  (geometricMeasure halfParameter).map fun n => a • hilbertBasisAtom n

instance isProbabilityMeasure_l2BasisLaw (a : ℝ) : IsProbabilityMeasure (l2BasisLaw a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledBasis a).aemeasurable).mpr
    inferInstance

private theorem memLp_l2BasisLaw (a : ℝ) : MemLp id 2 (l2BasisLaw a) := by
  apply (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_scaledBasis a).aemeasurable).mpr
  exact MemLp.of_bound (measurable_scaledBasis a).aestronglyMeasurable |a|
    (ae_of_all _ fun n => by simp [norm_smul, norm_hilbertBasisAtom, Real.norm_eq_abs])

private theorem ae_norm_l2BasisLaw (a : ℝ) : ∀ᵐ x ∂l2BasisLaw a, ‖x‖ = |a| := by
  apply (ae_map_iff (measurable_scaledBasis a).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact ae_of_all _ fun n => by simp [norm_smul, norm_hilbertBasisAtom, Real.norm_eq_abs]

private theorem scaledBasis_mem_support (a : ℝ) (n : ℕ) :
    a • hilbertBasisAtom n ∈ (l2BasisLaw a).support := by
  have hp0 : halfParameter ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num
    [halfParameter] at this
  have hp1 : halfParameter ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num
    [halfParameter] at this
  have hpos : 0 < geometricMeasure halfParameter {n} := by
    rw [geometricMeasure_singleton hp0]
    exact ENNReal.ofReal_pos.mpr (geometricMeasure_pos hp0 hp1 n)
  have hatom : 0 < l2BasisLaw a {a • hilbertBasisAtom n} := by
    rw [l2BasisLaw, Measure.map_apply (measurable_scaledBasis a)
      (measurableSet_singleton _)]
    exact hpos.trans_le (measure_mono (by
      intro k hk
      rcases Set.mem_singleton_iff.mp hk with rfl
      rfl))
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  exact hatom.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- Every nonzero dilation of the discrete Hilbert-basis law has support whose real
linear span is infinite-dimensional. In particular the law is carried by no
finite-dimensional linear subspace. -/
theorem not_finiteDimensional_span_support_l2BasisLaw {a : ℝ} (ha : a ≠ 0) :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (l2BasisLaw a).support) := by
  intro hfin
  have := hfin
  have hmem : ∀ n, hilbertBasisAtom n ∈ Submodule.span ℝ (l2BasisLaw a).support := by
    intro n
    have hm : a • hilbertBasisAtom n ∈ Submodule.span ℝ (l2BasisLaw a).support :=
      Submodule.subset_span (scaledBasis_mem_support a n)
    have h := (Submodule.span ℝ (l2BasisLaw a).support).smul_mem a⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h
  have hsub := (default : HilbertBasis ℕ ℝ H).orthonormal.linearIndependent.codRestrict
    (Submodule.span ℝ (l2BasisLaw a).support) hmem
  have := hsub.finite
  exact not_finite ℕ

/-- The discrete plan matching `e_n` with `2 e_n`, with geometric atom masses. -/
noncomputable def l2BasisDilationPlan : Measure (H × H) :=
  (geometricMeasure halfParameter).map fun n => (hilbertBasisAtom n, (2 : ℝ) • hilbertBasisAtom n)

private theorem measurable_basisPair :
    Measurable (fun n => (hilbertBasisAtom n, (2 : ℝ) • hilbertBasisAtom n)) :=
  measurable_of_countable _

private theorem basisPlan_coupling :
    IsCoupling l2BasisDilationPlan (l2BasisLaw 1) (l2BasisLaw 2) := by
  constructor
  · rw [l2BasisDilationPlan, Measure.map_map measurable_fst measurable_basisPair]
    simp [l2BasisLaw, Function.comp_def]
  · rw [l2BasisDilationPlan, Measure.map_map measurable_snd measurable_basisPair]
    rfl

private theorem basisPlan_cost : quadPlanCost l2BasisDilationPlan = 1 := by
  have he : ∀ n, hilbertBasisAtom n - (2 : ℝ) • hilbertBasisAtom n = -hilbertBasisAtom n := by
    intro n
    rw [two_smul]
    abel
  rw [quadPlanCost, l2BasisDilationPlan,
    lintegral_map (by fun_prop) measurable_basisPair]
  have hc : ∀ n, ‖hilbertBasisAtom n - (2 : ℝ) • hilbertBasisAtom n‖ₑ ^ 2 = (1 : ℝ≥0∞) := by
    intro n
    rw [he, eNorm_neg, ← ofReal_norm, norm_hilbertBasisAtom]
    norm_num
  simp_rw [hc]
  simp

private theorem basisCost_lower : 1 ≤ quadTransportCost (l2BasisLaw 1) (l2BasisLaw 2) := by
  have h1 : ∀ᵐ x ∂l2BasisLaw 1, ‖x‖ = 1 := by simpa using ae_norm_l2BasisLaw 1
  have h2 : ∀ᵐ y ∂l2BasisLaw 2, ‖y‖ = 2 := by simpa using ae_norm_l2BasisLaw 2
  refine le_iInf₂ fun π hπ => ?_
  have := hπ.isProbabilityMeasure_of_fst
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : H × H, 1 ∂π := by simp
    _ ≤ quadPlanCost π := by
      apply lintegral_mono_ae
      filter_upwards [hπ.ae_fst h1, hπ.ae_snd h2] with z hz1 hz2
      have hl : 1 ≤ ‖z.1 - z.2‖ := by
        have h := norm_sub_norm_le z.2 z.1
        rw [norm_sub_rev, hz1, hz2] at h
        linarith
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hs : (1 : ℝ) ≤ ‖z.1 - z.2‖ ^ 2 := by nlinarith
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs

/-- A fully discharged quadratic transport example with infinite-dimensional support
spans on both sides. The distinct laws put geometric masses on `e_n` and `2 e_n`.
Their displayed plan has cost `1` and is optimal. The inner-dual potentials
`φ(x)=‖x‖²`, `ψ(y)=‖y‖²/4` are globally feasible and attain objective `2`.
Both Hilbert-space duality formulations hold. -/
theorem quadKantorovichDuality_basis_l2_example :
    let P := l2BasisLaw 1
    let Q := l2BasisLaw 2
    P ≠ Q ∧ MemLp id 2 P ∧ MemLp id 2 Q ∧
    (¬ FiniteDimensional ℝ (Submodule.span ℝ P.support)) ∧
    (¬ FiniteDimensional ℝ (Submodule.span ℝ Q.support)) ∧
    IsQuadOptimalPlan l2BasisDilationPlan P Q ∧
    quadPlanCost l2BasisDilationPlan = 1 ∧ quadTransportCost P Q = 1 ∧
    IsQuadDualFeasible P Q (fun x => ‖x‖ ^ 2) (fun y => ‖y‖ ^ 2 / 4) ∧
    IsQuadDualMinimizer P Q (fun x => ‖x‖ ^ 2) (fun y => ‖y‖ ^ 2 / 4) ∧
    (∀ x y : H, ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 / 4) ∧
    quadDualValue P Q (fun x => ‖x‖ ^ 2) (fun y => ‖y‖ ^ 2 / 4) = 2 ∧
    (∫ z, ⟪z.1, z.2⟫ ∂l2BasisDilationPlan) = 2 ∧
    QuadKantorovichDuality P Q ∧
    quadTransportCost P Q =
      ⨆ (u : H → ℝ) (v : H → ℝ) (_ : IsBoundedQuadCostPair H u v),
        ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  dsimp only
  let P := l2BasisLaw 1
  let Q := l2BasisLaw 2
  have hP : ∀ᵐ x ∂P, ‖x‖ = 1 := by simpa using ae_norm_l2BasisLaw 1
  have hQ : ∀ᵐ x ∂Q, ‖x‖ = 2 := by simpa using ae_norm_l2BasisLaw 2
  have hne : P ≠ Q := by
    intro heq
    rw [← heq] at hQ
    obtain ⟨x, hx1, hx2⟩ := (hP.and hQ).exists
    linarith
  have hcost := basisPlan_cost
  have hW : quadTransportCost P Q = 1 := le_antisymm
    (by rw [← hcost]; exact quadTransportCost_le basisPlan_coupling) basisCost_lower
  have hopt : IsQuadOptimalPlan l2BasisDilationPlan P Q :=
    ⟨basisPlan_coupling, hcost.trans hW.symm⟩
  have := basisPlan_coupling.isProbabilityMeasure_of_fst
  have hφ : (fun x : H => ‖x‖ ^ 2) =ᵐ[P] (fun _ => (1 : ℝ)) := by
    filter_upwards [hP] with x hx
    rw [hx]
    norm_num
  have hψ : (fun y : H => ‖y‖ ^ 2 / 4) =ᵐ[Q] (fun _ => (1 : ℝ)) := by
    filter_upwards [hQ] with y hy
    rw [hy]
    norm_num
  have hfen : ∀ x y : H, ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 / 4 := by
    intro x y
    nlinarith [real_inner_le_norm x y, sq_nonneg (2 * ‖x‖ - ‖y‖)]
  have hp : IsQuadDualFeasible P Q (fun x => ‖x‖ ^ 2) (fun y => ‖y‖ ^ 2 / 4) :=
    ⟨(integrable_const 1).congr hφ.symm, (integrable_const 1).congr hψ.symm,
      univ, univ, by simp, by simp, fun x _ y _ => hfen x y⟩
  have hd : quadDualValue P Q (fun x => ‖x‖ ^ 2) (fun y => ‖y‖ ^ 2 / 4) = 2 := by
    rw [quadDualValue, integral_congr_ae hφ, integral_congr_ae hψ]
    norm_num [P, Q]
  have hae : (fun z : H × H => ⟪z.1, z.2⟫) =ᵐ[l2BasisDilationPlan]
      (fun _ => (2 : ℝ)) := by
    apply (ae_map_iff measurable_basisPair.aemeasurable
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).measurableSet).mpr
    exact ae_of_all _ fun n => by
      simp [inner_smul_right, norm_hilbertBasisAtom]
  have hint : Integrable (fun z : H × H => ⟪z.1, z.2⟫) l2BasisDilationPlan :=
    (integrable_const (2 : ℝ)).congr hae.symm
  have hv : (∫ z, ⟪z.1, z.2⟫ ∂l2BasisDilationPlan) = 2 := by
    rw [integral_congr_ae hae]
    simp
  have hdual : QuadKantorovichDuality P Q :=
    ⟨l2BasisDilationPlan, fun x => ‖x‖ ^ 2, fun y => ‖y‖ ^ 2 / 4,
      basisPlan_coupling, hint, hp, hd.trans hv.symm⟩
  have hmin := isQuadDualMinimizer_of_quadDualValue_eq basisPlan_coupling hint hp
    (hd.trans hv.symm)
  exact ⟨hne, memLp_l2BasisLaw 1, memLp_l2BasisLaw 2,
    not_finiteDimensional_span_support_l2BasisLaw (by norm_num),
    not_finiteDimensional_span_support_l2BasisLaw (by norm_num), hopt, hcost, hW, hp, hmin,
    hfen, hd, hv,
    hdual, quadTransportCost_eq_iSup_isBoundedQuadCostPair_of_completeSpace P Q
      (by rw [hW]; exact ENNReal.one_ne_top)⟩

end

end EmpiricalProcess.DelBarrioLoubes
