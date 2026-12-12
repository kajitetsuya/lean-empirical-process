/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPotential
import EmpiricalProcess.Literature.DelBarrioLoubesOptimalPlan
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# del Barrio and Loubes (2019): Kantorovich duality for finitely supported `P`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

`QuadKantorovichDuality P Q` (`EmpiricalProcess.Literature.DelBarrioLoubesPotential`) is the
Kantorovich duality with attainment for the quadratic cost, display (2) (p. 930), which the paper
quotes from Villani (2003), *Topics in Optimal Transportation*, Theorems 1.3 and 2.9. This file
proves it when `P = ∑ᵢ pᵢ δ_{xᵢ}` has finite support, by translating the semi-discrete duality
(`semiDiscreteCost_eq_max_of_pos`) and the existence of optimal semi-discrete plans
(`exists_isSemiDiscretePlan_planCost_eq`) into couplings on `E × E` and potentials on `E`.

## Main declarations

* `finiteLaw x p` — the law `∑ᵢ pᵢ δ_{xᵢ}`.
* `quadKantorovichDuality_finiteLaw` — **Kantorovich duality (2) for finitely supported `P`**:
  for distinct atoms `xᵢ`, weights `pᵢ > 0` summing to `1`, and a probability `Q` with a finite
  first moment, `QuadKantorovichDuality (finiteLaw x p) Q`. The coupling is
  `∑ᵢ (xᵢ, ·)_# πᵢ` for an optimal semi-discrete plan `π` for the cost `−⟪xᵢ, y⟫`, and the
  potentials are `φ(xᵢ) = −gᵢ`, `ψ(y) = maxᵢ (⟪xᵢ, y⟫ + gᵢ)` for an optimal dual vector `g`.
* `exists_const_of_isQuadDualMinimizer_finiteLaw`,
  `exists_const_ae_of_isQuadDualMinimizer_finiteLaw` — **Corollary 2.2** (p. 932) for finitely
  supported `P` without the duality hypothesis.
* `quadKantorovichDuality_finiteLaw_twoPoint` — non-vacuity (two atoms, `Q = δ₀`).

## Deviations

* The paper assumes finite second moments; a finite first moment of `Q` suffices here (`P` has
  finite support). `E` is any real inner product space with a second-countable topology and its
  Borel σ-algebra (for Corollary 2.2, finite-dimensional, as in the paper).
* The atoms are assumed distinct (`Function.Injective x`); repeated atoms can be merged.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

section FiniteDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The finitely supported law `∑ᵢ pᵢ δ_{xᵢ}`. -/
noncomputable def finiteLaw (x : ι → E) (p : ι → ℝ) : Measure E :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)

/-- The cost `−⟪xᵢ, y⟫`, which differs from `‖xᵢ − y‖²/2` by `(‖xᵢ‖² + ‖y‖²)/2`. -/
def negInnerCost (x : ι → E) (i : ι) (y : E) : ℝ := -⟪x i, y⟫

omit [Fintype ι] in
theorem measurable_negInnerCost (x : ι → E) (i : ι) : Measurable (negInnerCost x i) :=
  (continuous_const.inner continuous_id).neg.measurable

omit [Fintype ι] in
theorem integrable_negInnerCost (x : ι → E) {Q : Measure E} (hQ : Integrable (fun y => ‖y‖) Q)
    (i : ι) : Integrable (negInnerCost x i) Q :=
  (hQ.const_mul ‖x i‖).mono' (measurable_negInnerCost x i).aestronglyMeasurable
    (ae_of_all _ fun y => by
      simp only [negInnerCost, norm_neg, Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

variable [SecondCountableTopology E] [Nonempty ι]

/-- **Kantorovich duality with attainment (display (2), p. 930) for finitely supported `P`**:
for distinct atoms `xᵢ` with weights `pᵢ > 0` summing to `1` and a probability `Q` with a finite
first moment, some coupling of `∑ᵢ pᵢ δ_{xᵢ}` and `Q` and some dual-feasible pair `(φ, ψ)` satisfy
`J(φ, ψ) = ∫ ⟪x, y⟫ dπ`. The paper quotes this from Villani (2003), Theorems 1.3 and 2.9, under
finite second moments. -/
theorem quadKantorovichDuality_finiteLaw {x : ι → E} (hx : Function.Injective x) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {Q : Measure E} [IsProbabilityMeasure Q]
    (hQ : Integrable (fun y => ‖y‖) Q) : QuadKantorovichDuality (finiteLaw x p) Q := by
  classical
  set c := negInnerCost x with hcdef
  have hcm : ∀ i, Measurable (c i) := measurable_negInnerCost x
  have hci : ∀ i, Integrable (c i) Q := integrable_negInnerCost x hQ
  obtain ⟨g, -, hg⟩ := semiDiscreteCost_eq_max_of_pos hcm hci hp hp1
  obtain ⟨π, hπ, hπc⟩ := exists_isSemiDiscretePlan_planCost_eq hcm hci hp hp1
  let φ : E → ℝ := fun z => if h : ∃ i, x i = z then -g h.choose else 0
  have hφ : ∀ i, φ (x i) = -g i := fun i => by
    have h : ∃ j, x j = x i := ⟨i, rfl⟩
    simp only [φ, h, ↓reduceDIte, hx h.choose_spec]
  let ψ : E → ℝ := fun y => -cMin c g y
  let emb : ι → E → E × E := fun i y => (x i, y)
  have hemb : ∀ i, Measurable (emb i) := fun i => measurable_const.prodMk measurable_id
  have hf : Measurable fun z : E × E => ⟪z.1, z.2⟫ := measurable_fst.inner measurable_snd
  have hcomp : ∀ i, (fun z : E × E => ⟪z.1, z.2⟫) ∘ emb i = fun y => -c i y := fun i => by
    funext y
    simp [emb, c, negInnerCost]
  have hint_i : ∀ i, Integrable (fun z : E × E => ⟪z.1, z.2⟫) ((π i).map (emb i)) := by
    intro i
    refine (integrable_map_measure hf.aestronglyMeasurable (hemb i).aemeasurable).2 ?_
    rw [hcomp i]
    exact ((hci i).neg).mono_measure (hπ.le i)
  have hφi : ∀ i, Integrable φ (ENNReal.ofReal (p i) • Measure.dirac (x i)) := fun i =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨∑ i, (π i).map (emb i), φ, ψ, ⟨?_, ?_⟩,
    integrable_finsetSum_measure.2 fun i _ => hint_i i,
    ⟨integrable_finsetSum_measure.2 fun i _ => hφi i, (integrable_cMin hcm hci g).neg, ?_⟩, ?_⟩
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.coe_finsetSum, Finset.sum_apply, finiteLaw,
      Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hemb i) (measurable_fst hs), Measure.smul_apply,
      Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases hxi : x i ∈ s
    · have : emb i ⁻¹' (Prod.fst ⁻¹' s) = univ := by
        ext y
        simp [emb, hxi]
      rw [this, hπ.mass i, Set.indicator_of_mem hxi, Pi.one_apply, mul_one]
    · have : emb i ⁻¹' (Prod.fst ⁻¹' s) = ∅ := by
        ext y
        simp [emb, hxi]
      rw [this, measure_empty, Set.indicator_of_notMem hxi, mul_zero]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.coe_finsetSum, Finset.sum_apply,
      ← hπ.sum, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hemb i) (measurable_snd hs)]
    rfl
  · refine ⟨range x, univ, ?_, by simp, ?_⟩
    · rw [finiteLaw, Measure.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ (finite_range x).measurableSet.compl,
        Set.indicator_of_notMem (by simp), smul_zero]
    · rintro _ ⟨i, rfl⟩ y -
      rw [hφ i]
      have := cMin_le c g y i
      simp only [ψ, hcdef, negInnerCost] at this ⊢
      linarith
  · have h1 : ∫ z, φ z ∂(finiteLaw x p) = ∑ i, p i * -g i := by
      rw [finiteLaw, integral_finsetSum_measure fun i _ => hφi i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, integral_dirac, hφ i, ENNReal.toReal_ofReal (hp i).le,
        smul_eq_mul]
    have h2 : ∫ z, ⟪z.1, z.2⟫ ∂(∑ i, (π i).map (emb i)) = -semiDiscretePlanCost c π := by
      rw [integral_finsetSum_measure fun i _ => hint_i i, semiDiscretePlanCost,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_map (hemb i).aemeasurable hf.aestronglyMeasurable, ← integral_neg]
      simp [emb, hcdef, negInnerCost]
    rw [quadDualValue, h1, h2, hπc, hg, semiDiscreteDual]
    simp only [ψ, integral_neg, Finset.sum_neg_distrib, mul_neg]
    ring

/-- Non-vacuity: two atoms `0, 1` in `ℝ` with weights `1/2` and `Q = δ₀`. -/
theorem quadKantorovichDuality_finiteLaw_twoPoint :
    QuadKantorovichDuality (finiteLaw ![(0 : ℝ), 1] ![1 / 2, 1 / 2]) (Measure.dirac 0) := by
  refine quadKantorovichDuality_finiteLaw ?_ ?_ ?_ (integrable_dirac (by simp))
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end FiniteDuality

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E}
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Corollary 2.2** (p. 932) for finitely supported `P = ∑ᵢ pᵢ δ_{xᵢ}`, without the duality
hypothesis: if `Q` satisfies (3) relative to the convex set `S` and has a finite first moment,
any two minimizers of the dual objective whose second components are convex on the interior of
`S` have `ψ₂ = ψ₁ + C` there. -/
theorem exists_const_of_isQuadDualMinimizer_finiteLaw {x : ι → E} (hx : Function.Injective x)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {Q : Measure E}
    [IsProbabilityMeasure Q] (hQ1 : Integrable (fun y => ‖y‖) Q) (hQ : PosDensityOnConvex μ Q S)
    {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ} (hm₁ : IsQuadDualMinimizer (finiteLaw x p) Q φ₁ ψ₁)
    (hm₂ : IsQuadDualMinimizer (finiteLaw x p) Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ y ∈ interior S, ψ₂ y = ψ₁ y + C :=
  exists_const_of_isQuadDualMinimizer hQ (quadKantorovichDuality_finiteLaw hx hp hp1 hQ1)
    hm₁ hm₂ hc₁ hc₂

/-- **Corollary 2.2**, last assertion, for finitely supported `P`: `ψ₂ = ψ₁ + C` `Q`-a.s. -/
theorem exists_const_ae_of_isQuadDualMinimizer_finiteLaw {x : ι → E}
    (hx : Function.Injective x) {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {Q : Measure E} [IsProbabilityMeasure Q] (hQ1 : Integrable (fun y => ‖y‖) Q)
    (hQ : PosDensityOnConvex μ Q S) {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hm₁ : IsQuadDualMinimizer (finiteLaw x p) Q φ₁ ψ₁)
    (hm₂ : IsQuadDualMinimizer (finiteLaw x p) Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ᵐ y ∂Q, ψ₂ y = ψ₁ y + C :=
  exists_const_ae_of_isQuadDualMinimizer hQ (quadKantorovichDuality_finiteLaw hx hp hp1 hQ1)
    hm₁ hm₂ hc₁ hc₂

end Corollary

end EmpiricalProcess.DelBarrioLoubes
