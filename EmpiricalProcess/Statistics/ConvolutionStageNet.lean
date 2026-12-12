/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral

/-!
# Convergence of the net of stages in the convolution theorem, for nonseparable `B`

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 (convolution theorem, p. 561), part (b)
of its proof (p. 562), which constructs variables `(G_F, W_F)` for every finite-dimensional
subspace `F` of `H` and asserts that every weak limit point of the net satisfies the
requirements of the theorem. `EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral` proves
this for any real Banach `B` with its Borel σ-field; here the whole net is shown to converge.
The set-up (stages, the product of the weak topologies on pairs of laws) is that of that file.

## Main results

* `eq_of_map_add_prod_of_gaussian`: if `L` is the law of `G + W` and of `G' + W'` for
  independent pairs of tight laws with the same Gaussian marginals `b(G), b(G') ~ N(0, v(b))`,
  then `law(G) = law(G')` and `law(W) = law(W')` (characteristic functionals of Gaussian laws do
  not vanish; tight laws on a Banach space are determined by their characteristic functionals).
* `tendsto_convolutionStages_of_isTight`: for every family of stages the net converges to its
  unique limit point, which satisfies the requirements of the theorem.
* Non-vacuity: the Gaussian shift on `ℝ` with the estimator `Tₙ(x) = x`.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Unique

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- **Uniqueness of the decomposition `L = G + W` with a given Gaussian part**: if `γ, γ'` are
tight laws on a Banach space with the same Gaussian marginals `b(γ) = b(γ') = N(0, v(b))`, and
`w, w'` are tight laws with `L = (γ ⊗ w) ∘ (+)⁻¹ = (γ' ⊗ w') ∘ (+)⁻¹`, then `γ = γ'` and
`w = w'`. The characteristic functional of a Gaussian law does not vanish, so
`φ_w = φ_L / φ_γ` is determined. -/
theorem eq_of_map_add_prod_of_gaussian [CompleteSpace B] {L : Measure B}
    {γ γ' w w' : ProbabilityMeasure B} {v : StrongDual ℝ B → ℝ≥0}
    (hγt : IsTightMeasureSet {(γ : Measure B)}) (hγt' : IsTightMeasureSet {(γ' : Measure B)})
    (hwt : IsTightMeasureSet {(w : Measure B)}) (hwt' : IsTightMeasureSet {(w' : Measure B)})
    (hγ : ∀ b : StrongDual ℝ B, (γ : Measure B).map b = gaussianReal 0 (v b))
    (hγ' : ∀ b : StrongDual ℝ B, (γ' : Measure B).map b = gaussianReal 0 (v b))
    (hadd : AEMeasurable (fun q : B × B => q.1 + q.2) ((γ : Measure B).prod w))
    (hadd' : AEMeasurable (fun q : B × B => q.1 + q.2) ((γ' : Measure B).prod w'))
    (hL : ((γ : Measure B).prod (w : Measure B)).map (fun q => q.1 + q.2) = L)
    (hL' : ((γ' : Measure B).prod (w' : Measure B)).map (fun q => q.1 + q.2) = L) :
    γ = γ' ∧ w = w' := by
  have h1 : (γ : Measure B) = γ' := ext_of_charFunDual_of_isTight hγt hγt' (funext fun b => by
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hγ b, hγ' b])
  have h2 : (w : Measure B) = w' := ext_of_charFunDual_of_isTight hwt hwt' (funext fun b => ?_)
  · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hne : charFunDual (γ : Measure B) b ≠ 0 := by
    rw [charFunDual_eq_charFun_map_one, hγ b, charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  have e1 := charFunDual_map_add_prod hadd b
  have e2 := charFunDual_map_add_prod hadd' b
  rw [hL] at e1
  rw [hL', ← h1] at e2
  exact mul_left_cancel₀ hne (e1.symm.trans e2)

end Unique

section Stages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- **Theorem 3.12.2, part (b): the whole net of stages converges, for nonseparable `B`**
(p. 562, any real Banach `B` with its Borel σ-field). In the setting of
`convolution_everyLimitPoint_of_stages` (any family of stages `(γ_F, w_F)` indexed by the
finite-dimensional subspaces `F` of `H`, directed by inclusion), the net `F ↦ (γ_F, w_F)` of
pairs of marginal laws converges, in the product of the weak topologies, to a pair `(γ₀, w₀)`
that is its only limit point, with `b(γ₀) = N(0, ‖b ∘ κ̇‖²)` for `b ∈ B*`, `γ₀` and `w₀` tight,
`γ₀` concentrated on the closure of `κ̇(H)`, and `L` the law of `G + W` for independent
`G ~ γ₀`, `W ~ w₀`. The book asserts only that every limit point satisfies these requirements. -/
theorem tendsto_convolutionStages_of_isTight [CompleteSpace B] {κdot : H →L[ℝ] B}
    {L : Measure B} [IsProbabilityMeasure L] (hLt : IsTightMeasureSet {L})
    {g w : {F : Submodule ℝ H // FiniteDimensional ℝ F} → ProbabilityMeasure B}
    (hγt : ∀ F, IsTightMeasureSet {(g F : Measure B)})
    (hLeq : ∀ F, L = ((g F : Measure B).prod (w F : Measure B)).map (fun p => p.1 + p.2))
    (hγ : ∀ F (b : StrongDual ℝ B), (g F : Measure B).map b =
      gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2))
    (hγC : ∀ F, (g F : Measure B) (closure (range κdot))ᶜ = 0) :
    ∃ p : ProbabilityMeasure B × ProbabilityMeasure B,
      Tendsto (fun F => (g F, w F)) atTop (𝓝 p) ∧
      (∀ q, MapClusterPt q atTop (fun F => (g F, w F)) → q = p) ∧
      IsTightMeasureSet {(p.1 : Measure B)} ∧ IsTightMeasureSet {(p.2 : Measure B)} ∧
      (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) ∧
      (p.1 : Measure B) (closure (range κdot))ᶜ = 0 ∧
      L = ((p.1 : Measure B).prod (p.2 : Measure B)).map (fun q => q.1 + q.2) := by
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
  have hcg : IsCompact (closure (range g)) := isCompact_closure_of_isTightMeasureSet
    (hGt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  have hcw : IsCompact (closure (range w)) := isCompact_closure_of_isTightMeasureSet
    (hWt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  have hmem : ∀ᶠ F in atTop, (g F, w F) ∈ closure (range g) ×ˢ closure (range w) :=
    Eventually.of_forall fun F => ⟨subset_closure ⟨F, rfl⟩, subset_closure ⟨F, rfl⟩⟩
  obtain ⟨p, -, hp⟩ := (hcg.prod hcw).exists_mapClusterPt (f := atTop)
    (u := fun F => (g F, w F)) (le_principal_iff.2 (mem_map.2 hmem))
  have hlim := fun q (hq : MapClusterPt q atTop fun F => (g F, w F)) =>
    stage_limit_of_mapClusterPt hLt hGt hWt hconv hγ hv isClosed_closure hγC hq
  obtain ⟨hp1, hp2, hpG, hpC, hpadd, hpL⟩ := hlim p hp
  have huniq : ∀ q, MapClusterPt q atTop (fun F => (g F, w F)) → q = p := fun q hq => by
    obtain ⟨hq1, hq2, hqG, -, hqadd, hqL⟩ := hlim q hq
    obtain ⟨e1, e2⟩ := eq_of_map_add_prod_of_gaussian hq1 hp1 hq2 hp2 hqG hpG hqadd hpadd hqL hpL
    exact Prod.ext e1 e2
  exact ⟨p, (hcg.prod hcw).tendsto_nhds_of_unique_mapClusterPt hmem fun q _ hq => huniq q hq,
    huniq, hp1, hp2, hpG, hpC, hpL.symm⟩

end Stages

section Example

/-- Non-vacuity of `tendsto_convolutionStages_of_isTight`: in the Gaussian shift
`Pₙ,ₕ = N(h, 1)` on `H = B = ℝ` with the regular estimator `Tₙ(x) = x` (limit law `N(0, 1)`),
stages `(γ_F, w_F)` with `N(0, 1) = law(G_F + W_F)` exist, and the net of stages converges to a
pair `(γ₀, w₀)` with `γ₀ = N(0, 1)`. The example has `H = B = ℝ`, so the net is eventually
constant (at `F = ℝ`) and `B` is separable; the nonseparable case is not exercised here. -/
example : ∃ g w : {F : Submodule ℝ ℝ // FiniteDimensional ℝ F} → ProbabilityMeasure ℝ,
    (∀ F, gaussianReal 0 1 = ((g F : Measure ℝ).prod (w F : Measure ℝ)).map
      (fun p => p.1 + p.2)) ∧
    ∃ p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ,
      Tendsto (fun F => (g F, w F)) atTop (𝓝 p) ∧ (p.1 : Measure ℝ) = gaussianReal 0 1 := by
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
  obtain ⟨g, w, hst, -, -⟩ := convolution_everyLimitPoint (κdot := ContinuousLinearMap.id ℝ ℝ)
    asymptoticallyNormal_gaussianShift (fun h => by simp) hRE
  obtain ⟨p, hpt, -, -, -, hpG, -, -⟩ := tendsto_convolutionStages_of_isTight
    (κdot := ContinuousLinearMap.id ℝ ℝ) isTightMeasureSet_singleton (g := g) (w := w)
    (fun F => (hst F).1) (fun F => (hst F).2.2.1) (fun F => (hst F).2.2.2.1)
    (fun F => (hst F).2.2.2.2)
  refine ⟨g, w, fun F => (hst F).2.2.1, p, hpt, ?_⟩
  have := hpG (ContinuousLinearMap.id ℝ ℝ)
  have hid : ⇑(ContinuousLinearMap.id ℝ ℝ) = id := rfl
  rw [ContinuousLinearMap.comp_id, hid, Measure.map_id] at this
  rw [this]
  congr 1
  ext
  simp

end Example

end EmpiricalProcess
