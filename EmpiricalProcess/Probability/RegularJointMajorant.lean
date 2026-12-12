/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Product
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Finite real data majorants for coefficient-regular joint covers

For a nonnegative, possibly nonmeasurable real function dominated pointwise
by a finite measurable real envelope, the minimal extended measurable cover
can be clipped to that envelope and converted to a real majorant. This is
a data-majorant construction for the joint-star convention of van der Vaart
and Wellner (2023), printed pp. 267 and 274. The raw function is retained;
no essential supremum of the original class is substituted.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

/-- A structural finite measurable envelope gives a finite real measurable
majorant, with pointwise domination and AE minimality against every real
measurable AE upper bound (§1.2, Lemma 1.2.1, p. 6). Neither measurability
of the raw function nor integrability of the envelope is assumed. -/
theorem exists_measurable_real_majorant_of_envelope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f U : Ω → ℝ) (hU : Measurable U) (hf0 : ∀ x, 0 ≤ f x) (hfU : ∀ x, f x ≤ U x) :
    ∃ m : Ω → ℝ, Measurable m ∧ (∀ x, f x ≤ m x) ∧ (∀ x, m x ≤ U x) ∧
      ∀ V : Ω → ℝ, Measurable V → (f ≤ᵐ[μ] V) → m ≤ᵐ[μ] V := by
  let C := measurableCover μ (fun x => ENNReal.ofReal (f x))
  let B := fun x => ENNReal.ofReal (U x)
  let m := fun x => (min (C x) (B x)).toReal
  have hC : Measurable C := measurable_measurableCover _ _
  have hB : Measurable B := hU.ennreal_ofReal
  have hm : Measurable m := (hC.min hB).ennreal_toReal
  have hfinite (x : Ω) : min (C x) (B x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hdom (x : Ω) : ENNReal.ofReal (f x) ≤ min (C x) (B x) :=
    le_min (le_measurableCover μ (fun y => ENNReal.ofReal (f y)) x)
      (ENNReal.ofReal_le_ofReal (hfU x))
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · intro x
    have h := ENNReal.toReal_mono (hfinite x) (hdom x)
    simpa only [ENNReal.toReal_ofReal (hf0 x)] using h
  · intro x
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (min_le_right (C x) (B x))
    simpa only [ENNReal.toReal_ofReal ((hf0 x).trans (hfU x))] using h
  · intro V hV hfV
    have hcover : C ≤ᵐ[μ] fun x => ENNReal.ofReal (V x) :=
      measurableCover_ae_le hV.ennreal_ofReal
        (hfV.mono fun _ h => ENNReal.ofReal_le_ofReal h)
    filter_upwards [hcover, hfV] with x hc hx
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left (C x) (B x)).trans hc)
    simpa only [ENNReal.toReal_ofReal ((hf0 x).trans hx)] using h

/-- A coefficient-regular raw function has a JOINT measurable majorant whose
EVERY fixed-coefficient section is data-minimal. The countable dense set is
in the coefficient space, not in an original function class. This supplies
the shape-specific transfer needed for arbitrary last-coordinate spaces in
Lemma 2.9.8; no generic outer-integral pullback perfection is asserted. -/
theorem exists_sectionMinimal_joint_majorant
    {D E : Type*} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    (o : E) (f : D → E → ℝ) (K : D → ℝ) (hK : Measurable K)
    (_hK0 : ∀ x, 0 ≤ K x) (hf0 : ∀ x w, 0 ≤ f x w) (hfo : ∀ x, f x o = 0)
    (hfLip : ∀ x u v, f x u ≤ f x v + K x * dist u v) :
    ∃ H : D × E → ℝ≥0∞, Measurable H ∧
      (∀ x w, ENNReal.ofReal (f x w) ≤ H (x, w)) ∧
      (∀ x w, H (x, w) ≠ ⊤) ∧
      ∀ w (V : D → ℝ), Measurable V → (f · w) ≤ᵐ[μ] V →
        (fun x => H (x, w)) ≤ᵐ[μ] (fun x => ENNReal.ofReal (V x)) := by
  classical
  let : Nonempty E := ⟨o⟩
  obtain ⟨q, hq⟩ := exists_dense_seq E
  have hbound (x : D) (w : E) : f x w ≤ K x * dist w o := by
    simpa only [hfo, zero_add] using hfLip x w o
  have hex (n : ℕ) := exists_measurable_real_majorant_of_envelope μ
    (fun x => f x (q n)) (fun x => K x * dist (q n) o)
    (hK.mul_const _) (fun x => hf0 x _) (fun x => hbound x _)
  choose m hm hfm hmB hmMin using hex
  let H : D × E → ℝ≥0∞ := fun z =>
    ⨅ n : ℕ, ENNReal.ofReal (m n z.1 + K z.1 * dist (q n) z.2)
  have hterm (n : ℕ) : Measurable (fun z : D × E =>
      ENNReal.ofReal (m n z.1 + K z.1 * dist (q n) z.2)) :=
    (((hm n).comp measurable_fst).add
      ((hK.comp measurable_fst).mul (measurable_const.dist measurable_snd))).ennreal_ofReal
  have hH : Measurable H := Measurable.iInf hterm
  have hdom (x : D) (w : E) : ENNReal.ofReal (f x w) ≤ H (x, w) := by
    refine le_iInf fun n => ENNReal.ofReal_le_ofReal ?_
    exact (hfLip x w (q n)).trans (by
      rw [dist_comm w (q n)]
      exact add_le_add (hfm n x) le_rfl)
  have hfinite (x : D) (w : E) : H (x, w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ 0)
  refine ⟨H, hH, hdom, hfinite, ?_⟩
  intro w V hV hfV
  have hn (n : ℕ) : m n ≤ᵐ[μ] fun x => V x + K x * dist (q n) w := by
    apply hmMin n _ (hV.add (hK.mul_const _))
    filter_upwards [hfV] with x hx
    exact (hfLip x (q n) w).trans (add_le_add hx le_rfl)
  filter_upwards [ae_all_iff.2 hn] with x hx
  have hc : Continuous (fun v : E => ENNReal.ofReal (V x + 2 * K x * dist v w)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul (continuous_id.dist continuous_const)))
  have hclosed : IsClosed {v : E | H (x, w) ≤
      ENNReal.ofReal (V x + 2 * K x * dist v w)} :=
    isClosed_le continuous_const hc
  have hall : ∀ v : E, H (x, w) ≤
      ENNReal.ofReal (V x + 2 * K x * dist v w) := by
    apply isClosed_property hq hclosed
    intro n
    refine (iInf_le _ n).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only
    nlinarith [hx n]
  simpa only [dist_self, mul_zero, add_zero] using hall w

private theorem sectionMinimal_cover_comp_ae
    {D E Z : Type*} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace Z]
    (μ : Measure D) [IsFiniteMeasure μ] (ζ : Measure Z) [IsProbabilityMeasure ζ]
    (B : Z → E) (hB : Measurable B) (f : D → E → ℝ)
    (U : D → E → ℝ) (hU : ∀ w, Measurable (U · w))
    (hf0 : ∀ x w, 0 ≤ f x w) (hfU : ∀ x w, f x w ≤ U x w)
    (H : D × E → ℝ≥0∞) (hH : Measurable H)
    (hdom : ∀ x w, ENNReal.ofReal (f x w) ≤ H (x, w))
    (hmin : ∀ w (V : D → ℝ), Measurable V → (f · w) ≤ᵐ[μ] V →
      (fun x => H (x, w)) ≤ᵐ[μ] (fun x => ENNReal.ofReal (V x))) :
    measurableCover (μ.prod ζ) (fun z : D × Z => ENNReal.ofReal (f z.1 (B z.2)))
      =ᵐ[μ.prod ζ] (fun z => H (z.1, B z.2)) := by
  let T : D × Z → ℝ≥0∞ := fun z => ENNReal.ofReal (f z.1 (B z.2))
  let C := measurableCover (μ.prod ζ) T
  have hC : Measurable C := measurable_measurableCover _ _
  have hHB : Measurable (fun z : D × Z => H (z.1, B z.2)) :=
    hH.comp (measurable_fst.prodMk (hB.comp measurable_snd))
  refine (measurableCover_ae_le hHB (Eventually.of_forall fun z => hdom _ _)).antisymm ?_
  have hsection (z : Z) : (fun x => H (x, B z)) ≤ᵐ[μ] fun x => C (x, z) := by
    let V : D → ℝ := fun x => (min (C (x, z)) (ENNReal.ofReal (U x (B z)))).toReal
    have hVm : Measurable V :=
      ((hC.comp measurable_prodMk_right).min (hU (B z)).ennreal_ofReal).ennreal_toReal
    have hfinite (x : D) : min (C (x, z)) (ENNReal.ofReal (U x (B z))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have hfV (x : D) : f x (B z) ≤ V x := by
      have h := ENNReal.toReal_mono (hfinite x)
        (le_min (le_measurableCover (μ.prod ζ) T (x, z))
          (ENNReal.ofReal_le_ofReal (hfU x (B z))))
      dsimp only [T, V] at h ⊢
      simpa only [ENNReal.toReal_ofReal (hf0 x (B z))] using h
    filter_upwards [hmin (B z) V hVm (Eventually.of_forall hfV)] with x hx
    refine hx.trans ?_
    rw [ENNReal.ofReal_toReal (hfinite x)]
    exact min_le_left _ _
  have hbad : MeasurableSet {z : D × Z | C z < H (z.1, B z.2)} :=
    measurableSet_lt hC hHB
  have hz (z : Z) : μ {x : D | C (x, z) < H (x, B z)} = 0 := by
    simpa only [Filter.EventuallyLE, ae_iff, not_le] using hsection z
  have hnull : (μ.prod ζ) {z : D × Z | C z < H (z.1, B z.2)} = 0 := by
    rw [Measure.prod_apply_symm hbad]
    change (∫⁻ z, μ {x : D | C (x, z) < H (x, B z)} ∂ζ) = 0
    simp only [hz, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  exact not_lt.1 hz

/-- Shape-specific JOINT-star transfer to an arbitrary multiplier space.
Matching laws is used only AFTER constructing a joint measurable, every-section
minimal majorant from the fixed-data coefficient Lipschitz bound. -/
theorem jointCover_integral_comp_coefficients_ae
    {D E Z : Type*} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [MeasurableSpace Z] (ν : Measure E) [IsProbabilityMeasure ν]
    (ζ : Measure Z) [IsProbabilityMeasure ζ] (B : Z → E) (hB : Measurable B)
    (hLaw : Measure.map B ζ = ν) (o : E) (f : D → E → ℝ)
    (K : D → ℝ) (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x)
    (hf0 : ∀ x w, 0 ≤ f x w) (hfo : ∀ x, f x o = 0)
    (hfLip : ∀ x u v, f x u ≤ f x v + K x * dist u v) :
    (fun x => ∫⁻ z, measurableCover (μ.prod ζ)
      (fun y : D × Z => ENNReal.ofReal (f y.1 (B y.2))) (x, z) ∂ζ) =ᵐ[μ]
    (fun x => ∫⁻ w, measurableCover (μ.prod ν)
      (fun y : D × E => ENNReal.ofReal (f y.1 y.2)) (x, w) ∂ν) := by
  obtain ⟨H, hH, hdom, _, hmin⟩ :=
    exists_sectionMinimal_joint_majorant μ o f K hK hK0 hf0 hfo hfLip
  let U : D → E → ℝ := fun x w => K x * dist w o
  have hU (w : E) : Measurable (U · w) := hK.mul_const _
  have hfU (x : D) (w : E) : f x w ≤ U x w := by
    simpa only [U, hfo, zero_add] using hfLip x w o
  have hz := sectionMinimal_cover_comp_ae μ ζ B hB f U hU hf0 hfU H hH hdom hmin
  have hw := sectionMinimal_cover_comp_ae μ ν id measurable_id f U hU hf0 hfU
    H hH hdom hmin
  have hmp : MeasurePreserving B ζ ν := ⟨hB, hLaw⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hz, Measure.ae_ae_of_ae_prod hw] with x hx hy
  calc
    _ = ∫⁻ z, H (x, B z) ∂ζ := lintegral_congr_ae hx
    _ = ∫⁻ w, H (x, w) ∂ν :=
      hmp.lintegral_comp (hH.comp measurable_prodMk_left)
    _ = _ := (lintegral_congr_ae hy).symm

/-- A finite outer SECOND moment gives a proper measurable real envelope off
ONE measurable data null set. Squaring is majorized before taking a square root;
no fourth moment or original-class measurability is introduced. -/
theorem exists_measurable_envelope_outerL2
    {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    (F : D → ℝ≥0∞) (hF2 : outerLIntegral μ (fun x => F x ^ 2) < ⊤) :
    ∃ U : D → ℝ, ∃ B : Set D, Measurable U ∧ (∀ x, 0 ≤ U x) ∧
      MeasurableSet B ∧ μ B = 0 ∧
      (∀ x ∉ B, F x ≤ ENNReal.ofReal (U x)) ∧
      (∫⁻ x, ENNReal.ofReal (U x ^ 2) ∂μ) = outerLIntegral μ (fun x => F x ^ 2) := by
  let C := measurableCover μ (fun x => F x ^ 2)
  let B := {x | C x = ⊤}
  let U := fun x => Real.sqrt (C x).toReal
  have hC : Measurable C := measurable_measurableCover _ _
  have hCint : (∫⁻ x, C x ∂μ) ≠ ⊤ := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact hF2.ne
  have hCfin : ∀ᵐ x ∂μ, C x < ⊤ := ae_lt_top hC hCint
  have hB : MeasurableSet B := measurableSet_eq_fun hC measurable_const
  have hB0 : μ B = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hCfin.mono fun _ hx => hx.ne)
  refine ⟨U, B, hC.ennreal_toReal.sqrt, fun _ => Real.sqrt_nonneg _, hB, hB0, ?_, ?_⟩
  · intro x hx
    have hc : C x ≠ ⊤ := hx
    have hs : F x ^ 2 ≤ C x := le_measurableCover μ (fun y => F y ^ 2) x
    have hf : F x ≠ ⊤ := by
      intro h
      apply hc
      exact top_le_iff.1 (by simpa only [h, ENNReal.top_pow (by decide : 2 ≠ 0)] using hs)
    have ht := ENNReal.toReal_mono hc hs
    rw [ENNReal.toReal_pow] at ht
    have hr : (F x).toReal ≤ U x := by
      dsimp only [U]
      nlinarith [Real.sqrt_nonneg (C x).toReal,
        Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (C x).toReal)]
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hr
  · rw [outerLIntegral_eq_lintegral_measurableCover]
    apply lintegral_congr_ae
    filter_upwards [hCfin] with x hx
    dsimp only [U]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- Squaring commutes AE with a minimal nonnegative measurable cover,
including pointwise infinity. This identifies the source OUTER second moment
with the ordinary second moment of a measurable envelope, without F4. -/
theorem measurableCover_sq_ae_eq
    {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    (F : D → ℝ≥0∞) :
    (fun x => measurableCover μ F x ^ 2) =ᵐ[μ]
      measurableCover μ (fun x => F x ^ 2) := by
  let C := measurableCover μ (fun x => F x ^ 2)
  let S : D → ℝ≥0∞ := fun x =>
    if C x = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (C x).toReal)
  have hC : Measurable C := measurable_measurableCover _ _
  have hSm : Measurable S := Measurable.ite (measurableSet_eq_fun hC measurable_const)
    measurable_const hC.ennreal_toReal.sqrt.ennreal_ofReal
  have hSsq (x : D) : S x ^ 2 = C x := by
    by_cases hc : C x = ⊤
    · simp only [S, hc, ite_true, ENNReal.top_pow (by decide : 2 ≠ 0)]
    · simp only [S, hc, ite_false]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  have hFS (x : D) : F x ≤ S x := by
    by_cases hc : C x = ⊤
    · simp only [S, hc, ite_true, le_top]
    · simp only [S, hc, ite_false]
      have hs := le_measurableCover μ (fun y => F y ^ 2) x
      have hf : F x ≠ ⊤ := by
        intro h
        apply hc
        exact top_le_iff.1 (by simpa only [h, ENNReal.top_pow (by decide : 2 ≠ 0)] using hs)
      have ht := ENNReal.toReal_mono hc hs
      rw [ENNReal.toReal_pow] at ht
      have hr : (F x).toReal ≤ Real.sqrt (C x).toReal := by
        nlinarith [Real.sqrt_nonneg (C x).toReal,
          Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (C x).toReal)]
      rw [← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hr
  have hupper := measurableCover_ae_le (μ := μ) hSm (Eventually.of_forall hFS)
  have hlower := measurableCover_ae_le (μ := μ)
    ((measurable_measurableCover μ F).pow_const 2)
    (Eventually.of_forall fun x => pow_le_pow_left₀ zero_le (le_measurableCover μ F x) 2)
  filter_upwards [hupper, hlower] with x hx hy
  exact le_antisymm (by simpa only [hSsq] using pow_le_pow_left₀ zero_le hx 2) hy

end EmpiricalProcess
