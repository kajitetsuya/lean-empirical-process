/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.PMeasurable
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paired symmetrization for actual P-measurable classes

The paired ghost-sample step of Lemma 2.3.1 (van der Vaart and Wellner
(2023), p. 172) is retained before separating the two samples. This is
the integration step for the all-law uniform pre-Gaussian remark (p. 262).
Arbitrary real coefficients on the actual class justify completion-Fubini.
No countable approximating subclass or centered-class closure is imposed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

private theorem aemeasurable_finite_coefficientSup {J : Type*} [Fintype J]
    {H : Set (X → ℝ)} (h : IsPMeasurableClass P H) (c : J → ℝ) :
    AEMeasurable (fun x : J → X => ⨆ f ∈ H, ‖∑ j, c j * f (x j)‖ₑ)
      (Measure.pi fun _ : J => P) := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hp := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card J) => X)
    (fun _ => P) e
  have hm := (h.2 (Fintype.card J) (fun k => c (e.symm k))).comp_quasiMeasurePreserving
    hp.quasiMeasurePreserving
  simp only [Function.comp_def, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, eq_rec_constant] at hm
  change AEMeasurable (fun x : J → X => ⨆ f ∈ H,
    ‖∑ k : Fin (Fintype.card J), c (e.symm k) * f (x (e.symm k))‖ₑ)
      (Measure.pi fun _ : J => P) at hm
  convert hm using 1
  funext x
  refine iSup_congr fun f => iSup_congr fun _hf => ?_
  rw [e.symm.sum_comp (fun j => c j * f (x j))]

/-- Completion-measurability of the ACTUAL paired signed supremum in
Lemma 2.3.1 (van der Vaart and Wellner (2023), p. 172), for a P-measurable
class as in Definition 2.3.3 (p. 173). The coefficients on the two samples
are concatenated with opposite signs. No centering or subclass closure is
inferred, and arbitrary ties in either sample are permitted. -/
theorem IsPMeasurableClass.aemeasurable_diffSup {H : Set (X → ℝ)}
    (h : IsPMeasurableClass P H) (n : ℕ) (e : Fin n → Bool) :
    AEMeasurable (diffSup H n e)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  let c : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => (n : ℝ)⁻¹ * boolSign (e i)) (fun i => -(n : ℝ)⁻¹ * boolSign (e i))
  have hp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin n ⊕ Fin n => X) (fun _ => P)
  have hm := (aemeasurable_finite_coefficientSup h c).comp_quasiMeasurePreserving
    hp.quasiMeasurePreserving
  change AEMeasurable (fun q : (Fin n → X) × (Fin n → X) =>
    ⨆ f ∈ H, ‖∑ j : Fin n ⊕ Fin n, c j * f (Sum.elim q.1 q.2 j)‖ₑ)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) at hm
  convert hm using 1
  funext q
  refine iSup_congr fun f => iSup_congr fun _hf => ?_
  congr 1
  dsimp only [diffSup, c]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

private theorem aemeasurable_paired_signedSup {H : Set (X → ℝ)}
    (h : IsPMeasurableClass P H) (n : ℕ) :
    AEMeasurable (fun q : ((Fin n → X) × (Fin n → X)) × (Fin n → Bool) =>
      diffSup H n q.2 q.1)
      (((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)).prod
        (rademacherMeasure n)) := by
  let μ := (Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)
  have hs : ∀ e : Fin n → Bool, AEMeasurable (diffSup H n e) μ :=
    fun e => h.aemeasurable_diffSup n e
  let G : ((Fin n → X) × (Fin n → X)) × (Fin n → Bool) → ℝ≥0∞ :=
    fun q => (hs q.2).mk _ q.1
  have hG : Measurable G :=
    measurable_from_prod_countable_left fun e => (hs e).measurable_mk
  refine ⟨G, hG, ?_⟩
  have hsub : {q | diffSup H n q.2 q.1 ≠ G q} ⊆
      ⋃ e : Fin n → Bool, {q | diffSup H n e q ≠ (hs e).mk _ q} ×ˢ univ := by
    rintro ⟨q, e⟩ hq
    exact mem_iUnion.2 ⟨e, hq, mem_univ e⟩
  refine measure_mono_null hsub (measure_iUnion_null fun e => ?_)
  rw [Measure.prod_prod]
  exact mul_eq_zero.2 (Or.inl (ae_iff.1 (hs e).ae_eq_mk))

/-- Paired outer symmetrization from Lemma 2.3.1 (van der Vaart and Wellner
(2023), p. 172), retaining the two samples before a triangle inequality.
The actual paired signed supremum is completion-measurable, so Fubini gives
the literal iterated paired bound in the order data then signs. This form is
used for the all-law uniform pre-Gaussian remark on p. 262. -/
theorem outerLIntegral_empiricalSup_le_paired_of_pMeasurable
    {H : Set (X → ℝ)} (h : IsPMeasurableClass P H)
    (hi : ∀ f ∈ H, Integrable f P) (n : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P H n) ≤
      ∫⁻ q, ∫⁻ e, diffSup H n e q ∂rademacherMeasure n
        ∂((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  let Pn := Measure.pi fun _ : Fin n => P
  let μ := Pn.prod Pn
  have hghost : outerLIntegral Pn (empiricalSup P H n) ≤
      outerLIntegral μ (diffSup H n (fun _ => true)) :=
    (outerLIntegral_mono fun x => empiricalSup_le_outerLIntegral P h.1 hi x).trans
      (outer_outer_le_outerLIntegral_prod (diffSup H n (fun _ => true)))
  have hsign : ∀ e : Fin n → Bool,
      outerLIntegral μ (diffSup H n (fun _ => true)) = outerLIntegral μ (diffSup H n e) := by
    intro e
    rw [← diffSup_comp_swapBySign H e, outerLIntegral_comp_involutive
      (measurePreserving_swapBySign P e) (swapBySign_involutive e)]
  refine hghost.trans_eq ?_
  calc outerLIntegral μ (diffSup H n (fun _ => true)) =
      ∫⁻ _e, outerLIntegral μ (diffSup H n (fun _ => true)) ∂rademacherMeasure n := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ e, outerLIntegral μ (diffSup H n e) ∂rademacherMeasure n := lintegral_congr hsign
    _ = ∫⁻ e, ∫⁻ q, diffSup H n e q ∂μ ∂rademacherMeasure n :=
      lintegral_congr fun e => outerLIntegral_eq_lintegral_of_aemeasurable
        (h.aemeasurable_diffSup n e)
    _ = _ := (lintegral_lintegral_swap (aemeasurable_paired_signedSup h n)).symm

end EmpiricalProcess
