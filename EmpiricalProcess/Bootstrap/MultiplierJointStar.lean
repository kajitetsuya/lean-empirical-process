/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Product
import EmpiricalProcess.Probability.RegularJointMajorant
import EmpiricalProcess.Weak.LInfty
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Bootstrap.MultiplierIsoperimetry
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multiplier averages with the source's joint measurable majorant

In Lemma 2.9.8 and Corollary 2.9.9 of van der Vaart and Wellner (2023),
printed pp. 274–275, the norm's first star is a majorant in data and
multipliers JOINTLY, before the multiplier integral. The raw class supremum
is retained. This object is distinct from an essential supremum of the
individual class members and from a literal inner integral of a possibly
nonmeasurable joint norm. The data space is an arbitrary measurable space.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-- Integrate the JOINT data/weight cover in the weight variable. For finite
product measures it is a minimal measurable majorant, as required by the
source probability setting. This is the star/integral order on p. 274. -/
noncomputable def jointStarAverage {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]
    (μ : Measure D) (ν : Measure W) (T : D × W → ℝ≥0∞) (x : D) : ℝ≥0∞ :=
  ∫⁻ w, measurableCover (μ.prod ν) T (x, w) ∂ν

/-- The joint-star average is measurable in the data, irrespective of the
measurability of the raw norm/class (Lemma 2.9.8, p. 274). -/
theorem measurable_jointStarAverage {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]
    (μ : Measure D) (ν : Measure W) [SFinite ν] (T : D × W → ℝ≥0∞) :
    Measurable (jointStarAverage μ ν T) :=
  (measurable_measurableCover (μ.prod ν) T).lintegral_prod_right'

/-- The RAW arbitrary-class multiplier norm on a finite coordinate block,
with its joint majorant taken BEFORE integrating weights (pp. 274–275).
No essential supremum or countable surrogate of the class is introduced. -/
noncomputable def multiplierJointStarAvg {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) (R : Measure ℝ) (H : Set (X → ℝ)) (x : I → X) : ℝ≥0∞ :=
  jointStarAverage (Measure.pi fun _ : I => P) (Measure.pi fun _ : I => R)
    (fun q : (I → X) × (I → ℝ) => ⨆ h ∈ H, ‖∑ i, q.2 i * h (q.1 i)‖ₑ) x

variable {X : Type*} [MeasurableSpace X]

/-- Two-coordinate block comparison for the joint-star object in
Lemma 2.9.8 (p. 274), in the pair representation of `N=2`, `I={0}`.
Mean-zero proper multipliers give the lower-block inequality AE in the
data by pointwise cover domination, Jensen, section minimality and Fubini.
There is no class countability, P-measurability or supplied control premise. -/
theorem ae_jointStarAverage_one_le_two (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) :
    ∀ᵐ y : X × X ∂P.prod P,
      jointStarAverage P R
          (fun q : X × ℝ => ⨆ h ∈ H, ‖q.2 * h q.1‖ₑ) y.1 ≤
        jointStarAverage (P.prod P) (R.prod R)
          (fun q : (X × X) × (ℝ × ℝ) =>
            ⨆ h ∈ H, ‖q.2.1 * h q.1.1 + q.2.2 * h q.1.2‖ₑ) y := by
  let T₁ : X × ℝ → ℝ≥0∞ := fun q => ⨆ h ∈ H, ‖q.2 * h q.1‖ₑ
  let T₂ : (X × X) × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ⨆ h ∈ H, ‖q.2.1 * h q.1.1 + q.2.2 * h q.1.2‖ₑ
  let C₂ := measurableCover ((P.prod P).prod (R.prod R)) T₂
  have hC₂ : Measurable C₂ := measurable_measurableCover _ _
  have hpoint (x c : X) (u : ℝ) :
      T₁ (x, u) ≤ ∫⁻ v, C₂ ((x, c), (u, v)) ∂R := by
    refine iSup₂_le fun h hh => ?_
    have hconst : Integrable (fun _ : ℝ => u * h x) R := integrable_const _
    have hlinear : Integrable (fun v : ℝ => v * h c) R := hRi.mul_const _
    have hrep : u * h x = ∫ v, u * h x + v * h c ∂R := by
      rw [integral_add hconst hlinear, integral_const, probReal_univ, one_smul,
        integral_mul_const, hR0, zero_mul, add_zero]
    rw [hrep]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    exact (le_iSup₂_of_le h hh le_rfl).trans
      (le_measurableCover ((P.prod P).prod (R.prod R)) T₂ ((x, c), (u, v)))
  have hsection (c : X) :
      ∀ᵐ x ∂P, jointStarAverage P R T₁ x ≤
        jointStarAverage (P.prod P) (R.prod R) T₂ (x, c) := by
    have hmap : Measurable (fun q : (X × ℝ) × ℝ => ((q.1.1, c), (q.1.2, q.2))) :=
      (measurable_fst.fst.prodMk measurable_const).prodMk
        (measurable_fst.snd.prodMk measurable_snd)
    have hK : Measurable (fun q : X × ℝ => ∫⁻ v, C₂ ((q.1, c), (q.2, v)) ∂R) :=
      (hC₂.comp hmap).lintegral_prod_right'
    have hmin : measurableCover (P.prod R) T₁ ≤ᵐ[P.prod R]
        (fun q : X × ℝ => ∫⁻ v, C₂ ((q.1, c), (q.2, v)) ∂R) :=
      measurableCover_ae_le hK (Eventually.of_forall fun q => hpoint q.1 c q.2)
    filter_upwards [Measure.ae_ae_of_ae_prod hmin] with x hx
    calc
      jointStarAverage P R T₁ x ≤ ∫⁻ u, ∫⁻ v, C₂ ((x, c), (u, v)) ∂R ∂R :=
        lintegral_mono_ae hx
      _ = jointStarAverage (P.prod P) (R.prod R) T₂ (x, c) :=
        (lintegral_prod _ (hC₂.comp measurable_prodMk_left).aemeasurable).symm
  have hS₁ : Measurable (jointStarAverage P R T₁) := measurable_jointStarAverage _ _ _
  have hS₂ : Measurable (jointStarAverage (P.prod P) (R.prod R) T₂) :=
    measurable_jointStarAverage _ _ _
  have hE : MeasurableSet {y : X × X |
      jointStarAverage (P.prod P) (R.prod R) T₂ y < jointStarAverage P R T₁ y.1} :=
    measurableSet_lt hS₂ (hS₁.comp measurable_fst)
  have hnull (c : X) : P {x : X | jointStarAverage (P.prod P) (R.prod R) T₂ (x, c) <
      jointStarAverage P R T₁ x} = 0 := by
    simpa only [ae_iff, not_le] using hsection c
  have hzero : (P.prod P) {y : X × X |
      jointStarAverage (P.prod P) (R.prod R) T₂ y < jointStarAverage P R T₁ y.1} = 0 := by
    rw [Measure.prod_apply_symm hE]
    change (∫⁻ c, P {x : X |
      jointStarAverage (P.prod P) (R.prod R) T₂ (x, c) <
        jointStarAverage P R T₁ x} ∂P) = 0
    simp only [hnull, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
  exact not_lt.1 hy

/-- Centered independent additions increase the JOINT-star average AE in data.
The proper mean-zero sections are primitive integral assumptions, not a supplied
comparison/control inequality. The class index is completely unrestricted. -/
theorem ae_jointStarAverage_add_centered
    {D E U V A : Type*} [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure D) [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (R : Measure U) [IsProbabilityMeasure R] (S : Measure V) [IsProbabilityMeasure S]
    (a : A → D → U → ℝ) (b : A → E → V → ℝ)
    (hbi : ∀ h c, Integrable (b h c) S) (hb0 : ∀ h c, ∫ v, b h c v ∂S = 0) :
    ∀ᵐ y : D × E ∂P.prod Q,
      jointStarAverage P R (fun q : D × U => ⨆ h, ‖a h q.1 q.2‖ₑ) y.1 ≤
        jointStarAverage (P.prod Q) (R.prod S)
          (fun q : (D × E) × (U × V) =>
            ⨆ h, ‖a h q.1.1 q.2.1 + b h q.1.2 q.2.2‖ₑ) y := by
  let T₁ : D × U → ℝ≥0∞ := fun q => ⨆ h, ‖a h q.1 q.2‖ₑ
  let T₂ : (D × E) × (U × V) → ℝ≥0∞ := fun q =>
    ⨆ h, ‖a h q.1.1 q.2.1 + b h q.1.2 q.2.2‖ₑ
  let C₂ := measurableCover ((P.prod Q).prod (R.prod S)) T₂
  have hC₂ : Measurable C₂ := measurable_measurableCover _ _
  have hpoint (x : D) (c : E) (u : U) :
      T₁ (x, u) ≤ ∫⁻ v, C₂ ((x, c), (u, v)) ∂S := by
    refine iSup_le fun h => ?_
    have hconst : Integrable (fun _ : V => a h x u) S := integrable_const _
    have hrep : a h x u = ∫ v, a h x u + b h c v ∂S := by
      rw [integral_add hconst (hbi h c), integral_const, probReal_univ,
        one_smul, hb0, add_zero]
    rw [hrep]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    exact (le_iSup_of_le h le_rfl).trans
      (le_measurableCover ((P.prod Q).prod (R.prod S)) T₂ ((x, c), (u, v)))
  have hsection (c : E) :
      ∀ᵐ x ∂P, jointStarAverage P R T₁ x ≤
        jointStarAverage (P.prod Q) (R.prod S) T₂ (x, c) := by
    have hmap : Measurable (fun q : (D × U) × V => ((q.1.1, c), (q.1.2, q.2))) :=
      (measurable_fst.fst.prodMk measurable_const).prodMk
        (measurable_fst.snd.prodMk measurable_snd)
    have hK : Measurable (fun q : D × U => ∫⁻ v, C₂ ((q.1, c), (q.2, v)) ∂S) :=
      (hC₂.comp hmap).lintegral_prod_right'
    have hmin : measurableCover (P.prod R) T₁ ≤ᵐ[P.prod R]
        (fun q : D × U => ∫⁻ v, C₂ ((q.1, c), (q.2, v)) ∂S) :=
      measurableCover_ae_le hK (Eventually.of_forall fun q => hpoint q.1 c q.2)
    filter_upwards [Measure.ae_ae_of_ae_prod hmin] with x hx
    calc
      jointStarAverage P R T₁ x ≤ ∫⁻ u, ∫⁻ v, C₂ ((x, c), (u, v)) ∂S ∂R :=
        lintegral_mono_ae hx
      _ = jointStarAverage (P.prod Q) (R.prod S) T₂ (x, c) :=
        (lintegral_prod _ (hC₂.comp measurable_prodMk_left).aemeasurable).symm
  have hS₁ : Measurable (jointStarAverage P R T₁) := measurable_jointStarAverage _ _ _
  have hS₂ : Measurable (jointStarAverage (P.prod Q) (R.prod S) T₂) :=
    measurable_jointStarAverage _ _ _
  have hE : MeasurableSet {y : D × E |
      jointStarAverage (P.prod Q) (R.prod S) T₂ y < jointStarAverage P R T₁ y.1} :=
    measurableSet_lt hS₂ (hS₁.comp measurable_fst)
  have hnull (c : E) : P {x : D | jointStarAverage (P.prod Q) (R.prod S) T₂ (x, c) <
      jointStarAverage P R T₁ x} = 0 := by
    simpa only [ae_iff, not_le] using hsection c
  have hzero : (P.prod Q) {y : D × E |
      jointStarAverage (P.prod Q) (R.prod S) T₂ y < jointStarAverage P R T₁ y.1} = 0 := by
    rw [Measure.prod_apply_symm hE]
    change (∫⁻ c, P {x : D |
      jointStarAverage (P.prod Q) (R.prod S) T₂ (x, c) <
        jointStarAverage P R T₁ x} ∂Q) = 0
    simp only [hnull, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
  exact not_lt.1 hy

/-- Transport both data and weight coordinates through genuine product
isomorphisms. The RAW function need not be measurable. -/
theorem jointStarAverage_comp_equiv_ae
    {D E U V : Type*} [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure D) [IsProbabilityMeasure μ] (P : Measure E) [IsProbabilityMeasure P]
    (ν : Measure U) [IsProbabilityMeasure ν] (R : Measure V) [IsProbabilityMeasure R]
    (e : D ≃ᵐ E) (f : U ≃ᵐ V) (he : MeasurePreserving e μ P)
    (hf : MeasurePreserving f ν R) (T : E × V → ℝ≥0∞) :
    jointStarAverage μ ν (T ∘ (e.prodCongr f)) =ᵐ[μ]
      (jointStarAverage P R T) ∘ e := by
  have h := measurableCover_comp_measurableEquiv_ae_eq
    (e.prodCongr f) (he.prod hf) T
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  calc
    jointStarAverage μ ν (T ∘ (e.prodCongr f)) x =
        ∫⁻ u, measurableCover (P.prod R) T (e x, f u) ∂ν := lintegral_congr_ae hx
    _ = jointStarAverage P R T (e x) :=
      hf.lintegral_comp
        ((measurable_measurableCover (P.prod R) T).comp measurable_prodMk_left)

/-- Ordinary Fubini of the JOINT cover gives the source expectation exactly.
It is NOT an interchange of arbitrary repeated outer integrals. -/
theorem lintegral_multiplierJointStarAvg
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (H : Set (X → ℝ)) :
    (∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : I => P)) =
      outerLIntegral ((Measure.pi fun _ : I => P).prod (Measure.pi fun _ : I => R))
        (fun z : (I → X) × (I → ℝ) => ⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) := by
  rw [outerLIntegral_eq_lintegral_measurableCover]
  exact (lintegral_prod _ (measurable_measurableCover _ _).aemeasurable).symm

/-- In the OLD countable measurable regime, the new source joint-star average
agrees AE with the library's literal inner-integral `multAvg`. This is a proved
compatibility statement, not a renaming of that old definition on raw classes. -/
theorem multiplierJointStarAvg_ae_eq_multAvg
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hHc : H.Countable) (hHm : ∀ h ∈ H, Measurable h) (N : ℕ) :
    multiplierJointStarAvg (I := Fin N) P R H =ᵐ[Measure.pi fun _ : Fin N => P]
      multAvg R H := by
  have hm : Measurable (fun z : (Fin N → X) × (Fin N → ℝ) =>
      ⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) := by
    simpa only [multSupOn] using
      measurable_multSupOn_uncurry hHc hHm (Finset.univ : Finset (Fin N))
  have he := measurableCover_ae_eq_of_measurable (μ :=
    (Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => R)) hm
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  simpa only [multiplierJointStarAvg, jointStarAverage, multAvg, multAvgOn,
    multSupOn] using lintegral_congr_ae hx

private noncomputable def boundedMultiplierVector
    {X I : Type*} [Fintype I] (H : Set (X → ℝ)) (U : X → ℝ)
    (hdom : ∀ h ∈ H, ∀ x, |h x| ≤ U x) (x : I → X) (w : I → ℝ) : LInf H :=
  ⟨fun h => ∑ i, w i * h.1 (x i), memℓp_infty_iff.2
    ⟨∑ i, |w i| * U (x i), by
      rintro _ ⟨h, rfl⟩
      change ‖∑ i, w i * h.1 (x i)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdom h.1 h.2 (x i)) (abs_nonneg _)⟩⟩

/-- A finite measurable data envelope yields the actual RAW norm as a finite
real function, Lipschitz in the whole finite coefficient vector. The bounded
function space is indexed by the ORIGINAL unrestricted class; no data-path
measurability or original-class separability is asserted. -/
theorem exists_real_multiplier_norm
    {X I : Type*} [Fintype I] (H : Set (X → ℝ)) (U : X → ℝ)
    (hU0 : ∀ x, 0 ≤ U x) (hdom : ∀ h ∈ H, ∀ x, |h x| ≤ U x) :
    ∃ f : (I → X) → (I → ℝ) → ℝ,
      (∀ x w, ENNReal.ofReal (f x w) = ⨆ h ∈ H, ‖∑ i, w i * h (x i)‖ₑ) ∧
      (∀ x w, 0 ≤ f x w) ∧ (∀ x, f x 0 = 0) ∧
      ∀ x u v, f x u ≤ f x v + (∑ i, U (x i)) * dist u v := by
  let V : (I → X) → (I → ℝ) → LInf H := boundedMultiplierVector H U hdom
  let f := fun x w => ‖V x w‖
  have hraw (x : I → X) (w : I → ℝ) :
      ENNReal.ofReal (f x w) = ⨆ h ∈ H, ‖∑ i, w i * h (x i)‖ₑ := by
    let T := ⨆ h ∈ H, ‖∑ i, w i * h (x i)‖ₑ
    have hle : T ≤ ENNReal.ofReal (f x w) := by
      refine iSup₂_le fun h hh => ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_apply_le_norm (V x w) ⟨h, hh⟩)
    have ht : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hn : f x w ≤ T.toReal := by
      apply lp.norm_le_of_forall_le ENNReal.toReal_nonneg
      intro h
      change |∑ i, w i * h.1 (x i)| ≤ T.toReal
      have hh : ‖∑ i, w i * h.1 (x i)‖ₑ ≤ T := le_iSup₂_of_le h.1 h.2 le_rfl
      have hc := ENNReal.toReal_mono ht hh
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hc
    exact le_antisymm (by
      change ENNReal.ofReal (f x w) ≤ T
      rw [← ENNReal.ofReal_toReal ht]
      exact ENNReal.ofReal_le_ofReal hn) hle
  have hzero (x : I → X) : f x 0 = 0 := by
    have hz : V x 0 = 0 := by
      ext h
      change (∑ i, (0 : ℝ) * h.1 (x i)) = 0
      simp only [zero_mul, Finset.sum_const_zero]
    change ‖V x 0‖ = 0
    rw [hz, norm_zero]
  refine ⟨f, hraw, fun _ _ => norm_nonneg _, hzero, ?_⟩
  intro x u v
  have hd : ‖V x u - V x v‖ ≤ (∑ i, U (x i)) * dist u v := by
    apply lp.norm_le_of_forall_le
      (mul_nonneg (Finset.sum_nonneg fun i _ => hU0 _) dist_nonneg)
    intro h
    change ‖(∑ i, u i * h.1 (x i)) - ∑ i, v i * h.1 (x i)‖ ≤ _
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    calc
      |∑ i, (u i * h.1 (x i) - v i * h.1 (x i))| ≤
          ∑ i, |u i * h.1 (x i) - v i * h.1 (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, dist u v * U (x i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_mul, abs_mul]
        have hc : |u i - v i| ≤ dist u v := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist u v i
        exact mul_le_mul hc (hdom h.1 h.2 _) (abs_nonneg _) dist_nonneg
      _ = _ := by rw [← Finset.mul_sum, mul_comm]
  have hn := norm_sub_norm_le (V x u) (V x v)
  change ‖V x u‖ ≤ ‖V x v‖ + _
  linarith

/-- The prescribed infinite canonical data product and its finite head give
the SAME joint-star average AE. This uses the genuine head/tail product
isomorphism and perfect coordinate projection, not generic same-law transfer. -/
theorem jointStarAverage_canonPrefix_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (ζ : Measure Z) [IsProbabilityMeasure ζ]
    (N : ℕ) (T : (Fin N → X) × Z → ℝ≥0∞) :
    jointStarAverage (canonLaw P) ζ
      (fun q : (ℕ → X) × Z => T ((fun i : Fin N => q.1 i), q.2)) =ᵐ[canonLaw P]
      (fun ω => jointStarAverage (Measure.pi fun _ : Fin N => P) ζ T
        (fun i : Fin N => ω i)) := by
  let e₁ : (((Fin N → X) × (ℕ → X)) × Z) ≃ᵐ (((Fin N → X) × Z) × (ℕ → X)) :=
    ((MeasurableEquiv.prodAssoc (α := Fin N → X) (β := ℕ → X) (γ := Z)).trans
      ((MeasurableEquiv.refl (Fin N → X)).prodCongr
        (MeasurableEquiv.prodComm (α := ℕ → X) (β := Z)))).trans
      (MeasurableEquiv.prodAssoc (α := Fin N → X) (β := Z) (γ := ℕ → X)).symm
  let e := ((seqInitTail N).prodCongr (MeasurableEquiv.refl Z)).trans e₁
  have he₁ : MeasurePreserving e₁
      (((Measure.pi fun _ : Fin N => P).prod (canonLaw P)).prod ζ)
      (((Measure.pi fun _ : Fin N => P).prod ζ).prod (canonLaw P)) :=
    (measurePreserving_prodAssoc (Measure.pi fun _ : Fin N => P) ζ (canonLaw P)).symm.comp
      (((MeasurePreserving.id (Measure.pi fun _ : Fin N => P)).prod
        (Measure.measurePreserving_swap (μ := canonLaw P) (ν := ζ))).comp
        (measurePreserving_prodAssoc (Measure.pi fun _ : Fin N => P) (canonLaw P) ζ))
  have he : MeasurePreserving e ((canonLaw P).prod ζ)
      (((Measure.pi fun _ : Fin N => P).prod ζ).prod (canonLaw P)) :=
    he₁.comp ((measurePreserving_seqInitTail P N).prod (MeasurePreserving.id ζ))
  have hc := measurableCover_comp_fst_comp_ae_eq e he T
  change measurableCover ((canonLaw P).prod ζ)
      (fun q : (ℕ → X) × Z => T ((fun i : Fin N => q.1 i), q.2)) =ᵐ[(canonLaw P).prod ζ]
    (fun q => measurableCover ((Measure.pi fun _ : Fin N => P).prod ζ) T
      ((fun i : Fin N => q.1 i), q.2)) at hc
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with ω hω
  exact lintegral_congr_ae hω

private theorem jointStarAverage_congr_ae
    {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]
    (μ : Measure D) [IsFiniteMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    {S T : D × W → ℝ≥0∞} (h : S =ᵐ[μ.prod ν] T) :
    jointStarAverage μ ν S =ᵐ[μ] jointStarAverage μ ν T := by
  have hc : measurableCover (μ.prod ν) S =ᵐ[μ.prod ν] measurableCover (μ.prod ν) T := by
    filter_upwards [measurableCover_mono_ae h.le, measurableCover_mono_ae h.ge] with z h₁ h₂
    exact le_antisymm h₁ h₂
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  exact lintegral_congr_ae hx

open Classical in
private noncomputable def repairMultiplierClass {X : Type*}
    (H : Set (X → ℝ)) (D : Set X) : Set (X → ℝ) :=
  (fun h : X → ℝ => fun x => if x ∈ D then 0 else h x) '' H

private theorem raw_multiplier_repair_eq
    {X I : Type*} [Fintype I] (H : Set (X → ℝ)) (D : Set X)
    (x : I → X) (hx : ∀ i, x i ∉ D) (w : I → ℝ) :
    (⨆ h ∈ H, ‖∑ i, w i * h (x i)‖ₑ) =
      ⨆ h ∈ repairMultiplierClass H D, ‖∑ i, w i * h (x i)‖ₑ := by
  classical
  have he (h : X → ℝ) : (∑ i, w i * (if x i ∈ D then 0 else h (x i))) =
      ∑ i, w i * h (x i) := Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (hx i)]
  refine le_antisymm (iSup₂_le fun h hh => ?_) (iSup₂_le fun h hh => ?_)
  · have hm : (fun u => if u ∈ D then 0 else h u) ∈ repairMultiplierClass H D :=
      ⟨h, hh, rfl⟩
    have hb : ‖∑ i, w i * (if x i ∈ D then 0 else h (x i))‖ₑ ≤
        ⨆ g ∈ repairMultiplierClass H D, ‖∑ i, w i * g (x i)‖ₑ :=
      le_iSup₂_of_le (fun u => if u ∈ D then 0 else h u) hm le_rfl
    simpa only [he] using hb
  · obtain ⟨h, hh, rfl⟩ := hh
    change ‖∑ i, w i * (if x i ∈ D then 0 else h (x i))‖ₑ ≤ _
    rw [he]
    exact le_iSup₂_of_le h hh le_rfl

private theorem jointStarAverage_repair_ae
    {X I W : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace W]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure W) [IsProbabilityMeasure Q]
    (H : Set (X → ℝ)) (D : Set X) (hD : P D = 0) (b : W → I → ℝ) :
    jointStarAverage (Measure.pi fun _ : I => P) Q
      (fun q : (I → X) × W => ⨆ h ∈ H, ‖∑ i, b q.2 i * h (q.1 i)‖ₑ) =ᵐ[
        Measure.pi fun _ : I => P]
    jointStarAverage (Measure.pi fun _ : I => P) Q
      (fun q : (I → X) × W =>
        ⨆ h ∈ repairMultiplierClass H D, ‖∑ i, b q.2 i * h (q.1 i)‖ₑ) := by
  have hgood : ∀ᵐ x ∂Measure.pi (fun _ : I => P), ∀ i, x i ∉ D :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : I => P) i).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hD)
  apply jointStarAverage_congr_ae
  filter_upwards [(measurePreserving_fst
    (μ := Measure.pi fun _ : I => P) (ν := Q)).quasiMeasurePreserving.ae hgood] with q hq
  exact raw_multiplier_repair_eq H D q.1 hq (b q.2)

/-- The ACTUAL unrestricted-class joint-star average transfers to ANY last
space Z carrying a measurable finite coefficient vector with the iid R law.
Only the source outer SECOND envelope moment is used. The common infinity
strip is repaired for ALL members before deriving coefficient regularity;
there is no Pm, countable class, standard-Borel data, or generic raw-map
pullback assumption. This is the arbitrary-Z shape in Lemma 2.9.8, p. 274. -/
theorem multiplierJointStarAvg_comp_weights_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (H : Set (X → ℝ)) (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤)
    (N : ℕ) (Q : Measure Z) [IsProbabilityMeasure Q]
    (b : Z → Fin N → ℝ) (hb : Measurable b)
    (hLaw : Q.map b = Measure.pi fun _ : Fin N => R) :
    jointStarAverage (Measure.pi fun _ : Fin N => P) Q
      (fun q : (Fin N → X) × Z => ⨆ h ∈ H, ‖∑ i, b q.2 i * h (q.1 i)‖ₑ) =ᵐ[
        Measure.pi fun _ : Fin N => P] multiplierJointStarAvg P R H := by
  classical
  obtain ⟨U, D, hUm, hU0, _, hD0, hFU, _⟩ :=
    exists_measurable_envelope_outerL2 P (envSup H) hL2
  let H' := repairMultiplierClass H D
  have hdom (h : X → ℝ) (hh : h ∈ H') (x : X) : |h x| ≤ U x := by
    obtain ⟨g, hg, rfl⟩ := hh
    change |if x ∈ D then 0 else g x| ≤ U x
    by_cases hx : x ∈ D
    · simpa only [ite_eq_left hx, abs_zero] using hU0 x
    · rw [ite_eq_right hx]
      have hgF : ‖g x‖ₑ ≤ envSup H x := le_iSup₂_of_le g hg le_rfl
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgF.trans (hFU x hx))
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_ofReal (hU0 x)] using ht
  obtain ⟨f, hf, hf0, hfzero, hfLip⟩ := exists_real_multiplier_norm (I := Fin N) H' U hU0 hdom
  let K : (Fin N → X) → ℝ := fun x => ∑ i, U (x i)
  have hK : Measurable K := Finset.measurable_sum Finset.univ fun i _ =>
    hUm.comp (measurable_pi_apply i)
  have hK0 (x : Fin N → X) : 0 ≤ K x := Finset.sum_nonneg fun i _ => hU0 _
  have htrans := jointCover_integral_comp_coefficients_ae
    (Measure.pi fun _ : Fin N => P) (Measure.pi fun _ : Fin N => R)
    Q b hb hLaw 0 f K hK hK0 hf0 hfzero hfLip
  have hz : (fun q : (Fin N → X) × Z => ENNReal.ofReal (f q.1 (b q.2))) =
      (fun q : (Fin N → X) × Z => ⨆ h ∈ H', ‖∑ i, b q.2 i * h (q.1 i)‖ₑ) := by
    funext q
    exact hf q.1 (b q.2)
  have hr : (fun q : (Fin N → X) × (Fin N → ℝ) => ENNReal.ofReal (f q.1 q.2)) =
      (fun q : (Fin N → X) × (Fin N → ℝ) =>
        ⨆ h ∈ H', ‖∑ i, q.2 i * h (q.1 i)‖ₑ) := by
    funext q
    exact hf q.1 q.2
  rw [hz, hr] at htrans
  have hleft := jointStarAverage_repair_ae P Q H D hD0 b
  have hright := jointStarAverage_repair_ae P (Measure.pi fun _ : Fin N => R) H D hD0 id
  exact hleft.trans (htrans.trans hright.symm)

/-- Full source shape: infinite canonical data, an arbitrary last multiplier
space Z, and the original unrestricted raw class. The transfer is derived
from true head/tail projection perfection and coefficient regularity after
the common infinity-strip repair, not a generic same-law assertion. -/
theorem multiplierJointStarAvg_canonSource_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (H : Set (X → ℝ)) (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤)
    (N : ℕ) (Q : Measure Z) [IsProbabilityMeasure Q]
    (b : Z → Fin N → ℝ) (hb : Measurable b)
    (hLaw : Q.map b = Measure.pi fun _ : Fin N => R) :
    jointStarAverage (canonLaw P) Q
      (fun q : (ℕ → X) × Z => ⨆ h ∈ H, ‖∑ i, b q.2 i * h (q.1 i)‖ₑ) =ᵐ[canonLaw P]
      (fun ω => multiplierJointStarAvg P R H (fun i : Fin N => ω i)) := by
  have hprefix := jointStarAverage_canonPrefix_ae P Q N
    (fun q : (Fin N → X) × Z => ⨆ h ∈ H, ‖∑ i, b q.2 i * h (q.1 i)‖ₑ)
  have hfinite := multiplierJointStarAvg_comp_weights_ae P R H hL2 N Q b hb hLaw
  have hmp : MeasurePreserving (fun ω : ℕ → X => fun i : Fin N => ω i)
      (canonLaw P) (Measure.pi fun _ : Fin N => P) :=
    measurePreserving_fst.comp (measurePreserving_seqInitTail P N)
  exact hprefix.trans (hmp.quasiMeasurePreserving.ae hfinite)

end EmpiricalProcess
