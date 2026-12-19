/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.Defs
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hellinger distance of density laws and independent experiments

Adapted from Tetsuya Kaji's Hellinger (Definitions, MLE.DensityBridge)
and NonparametricBayes (Affinity, Product, ProductAffinity), Apache 2.0.
Ghosal and van der Vaart (2017), Lemmas B.5 and B.8, pp. 520 and 523.
Van der Vaart and Wellner (2023), p. 441, uses the same unhalved convention.
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

variable {α : Type*} [MeasurableSpace α]

private noncomputable def pairMeasure (μ ν : Measure α) : Measure α := μ + ν

/-- The real Radon--Nikodym density with respect to the pairwise dominator.
For probability measures this is a finite density almost everywhere. -/
private noncomputable def pairDensity (μ ν : Measure α) : α → ℝ :=
  fun x ↦ (μ.rnDeriv (pairMeasure μ ν) x).toReal

/-- Squared Hellinger distance (Ghosal and van der Vaart 2017, Lemma B.5(i),
p. 520), without a factor `1/2`.
The second density uses the same dominator `μ + ν`, including mass outside `μ`'s support. -/
noncomputable def hellingerSq (μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    ((Real.sqrt (pairDensity μ ν x) -
      Real.sqrt ((ν.rnDeriv (pairMeasure μ ν) x).toReal)) ^ 2) ∂(pairMeasure μ ν)

private theorem sqrt_sub_sqrt_sq_homogeneous {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    t * (Real.sqrt a - Real.sqrt b) ^ 2 =
      (Real.sqrt (a * t) - Real.sqrt (b * t)) ^ 2 := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, ← sub_mul, mul_pow, Real.sq_sqrt ht]
  exact mul_comm _ _

section Density
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {p q r : 𝒳 → ℝ≥0}

private theorem isFiniteMeasure_law (hfin : ∫⁻ x, (p x : ℝ≥0∞) ∂μ ≠ ∞) : IsFiniteMeasure (law μ p) :=
  isFiniteMeasure_withDensity hfin

private theorem law_add (hp : Measurable p) (q : 𝒳 → ℝ≥0) : law μ (p + q) = law μ p + law μ q := by
  unfold law
  rw [← withDensity_add_left hp.coe_nnreal_ennreal]
  congr 1

private theorem lintegral_add_ne_top (hp : Measurable p) (hpf : ∫⁻ x, (p x : ℝ≥0∞) ∂μ ≠ ∞)
    (hqf : ∫⁻ x, (q x : ℝ≥0∞) ∂μ ≠ ∞) : ∫⁻ x, ((p + q) x : ℝ≥0∞) ∂μ ≠ ∞ := by
  simp only [Pi.add_apply, ENNReal.coe_add]
  rw [lintegral_add_left hp.coe_nnreal_ennreal]
  exact ENNReal.add_ne_top.2 ⟨hpf, hqf⟩

private theorem div_mul_cancel_of_imp {a b : ℝ≥0} (h : b = 0 → a = 0) : a / b * b = a := by
  rcases eq_or_ne b 0 with hb | hb
  · simp [h hb, hb]
  · exact div_mul_cancel₀ a hb

/-- Re-expressing a law relative to a dominating law. -/
private theorem law_eq_withDensity_div (hp : Measurable p) (hr : Measurable r)
    (h : ∀ x, r x = 0 → p x = 0) :
    law μ p = (law μ r).withDensity fun x ↦ ((p x / r x : ℝ≥0) : ℝ≥0∞) := by
  unfold law
  have hm : Measurable fun x ↦ ((p x / r x : ℝ≥0) : ℝ≥0∞) := (hp.div hr).coe_nnreal_ennreal
  rw [← withDensity_mul μ hr.coe_nnreal_ennreal hm]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.coe_mul, mul_comm, div_mul_cancel_of_imp (h x)]

/-- The density square of VW (2023), p. 441, equals the intrinsic square
for finite density laws over an arbitrary reference measure. -/
theorem hellingerFunSq_eq_hellingerSq_law (hp : Measurable p) (hq : Measurable q)
    (hpf : ∫⁻ x, (p x : ℝ≥0∞) ∂μ ≠ ∞) (hqf : ∫⁻ x, (q x : ℝ≥0∞) ∂μ ≠ ∞) :
    hellingerFunSq μ p q = hellingerSq (law μ p) (law μ q) := by
  have hrm : Measurable (p + q) := hp.add hq
  have : IsFiniteMeasure (law μ (p + q)) := isFiniteMeasure_law (lintegral_add_ne_top hp hpf hqf)
  have hP : law μ p = (law μ (p + q)).withDensity fun x ↦ ((p x / (p + q) x : ℝ≥0) : ℝ≥0∞) :=
    law_eq_withDensity_div hp hrm fun x hx ↦ (add_eq_zero.1 hx).1
  have hQ : law μ q = (law μ (p + q)).withDensity fun x ↦ ((q x / (p + q) x : ℝ≥0) : ℝ≥0∞) :=
    law_eq_withDensity_div hq hrm fun x hx ↦ (add_eq_zero.1 hx).2
  have hPd : (law μ p).rnDeriv (law μ (p + q)) =ᵐ[law μ (p + q)]
      fun x ↦ ((p x / (p + q) x : ℝ≥0) : ℝ≥0∞) := by
    conv_lhs => rw [hP]
    exact Measure.rnDeriv_withDensity _ (hp.div hrm).coe_nnreal_ennreal
  have hQd : (law μ q).rnDeriv (law μ (p + q)) =ᵐ[law μ (p + q)]
      fun x ↦ ((q x / (p + q) x : ℝ≥0) : ℝ≥0∞) := by
    conv_lhs => rw [hQ]
    exact Measure.rnDeriv_withDensity _ (hq.div hrm).coe_nnreal_ennreal
  have hpair : pairMeasure (law μ p) (law μ q) = law μ (p + q) := (law_add hp q).symm
  unfold hellingerSq pairDensity
  rw [hpair, eq_comm]
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((Real.sqrt ((p x / (p + q) x : ℝ≥0) : ℝ) -
          Real.sqrt ((q x / (p + q) x : ℝ≥0) : ℝ)) ^ 2) ∂law μ (p + q) := by
      apply lintegral_congr_ae
      filter_upwards [hPd, hQd] with x h1 h2
      rw [h1, h2, ENNReal.coe_toReal, ENNReal.coe_toReal]
    _ = ∫⁻ x, ((p + q) x : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt ((p x / (p + q) x : ℝ≥0) : ℝ) -
          Real.sqrt ((q x / (p + q) x : ℝ≥0) : ℝ)) ^ 2) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hrm.coe_nnreal_ennreal (by fun_prop)
    _ = _ := by
      unfold hellingerFunSq
      apply lintegral_congr
      intro x
      have h1 : ((p x / (p + q) x : ℝ≥0) : ℝ) * ((p + q) x : ℝ) = p x := by
        rw [← NNReal.coe_mul, div_mul_cancel_of_imp (a := p x) (b := (p + q) x)
          fun hx ↦ (add_eq_zero.1 hx).1]
      have h2 : ((q x / (p + q) x : ℝ≥0) : ℝ) * ((p + q) x : ℝ) = q x := by
        rw [← NNReal.coe_mul, div_mul_cancel_of_imp (a := q x) (b := (p + q) x)
          fun hx ↦ (add_eq_zero.1 hx).2]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        sqrt_sub_sqrt_sq_homogeneous (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
          (NNReal.coe_nonneg _), h1, h2]

end Density

section Reference
variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}

private theorem hellingerSq_le_two (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : hellingerSq μ ν ≤ 2 := by
  let ρ := pairMeasure μ ν
  have hs (a b : ℝ≥0∞) :
      ENNReal.ofReal ((Real.sqrt a.toReal - Real.sqrt b.toReal) ^ 2) ≤ a + b := by
    calc
      _ ≤ ENNReal.ofReal (a.toReal + b.toReal) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [Real.sq_sqrt a.toReal_nonneg, Real.sq_sqrt b.toReal_nonneg,
          mul_nonneg (Real.sqrt_nonneg a.toReal) (Real.sqrt_nonneg b.toReal)]
      _ ≤ _ := by
        rw [ENNReal.ofReal_add a.toReal_nonneg b.toReal_nonneg]
        exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  calc
    _ ≤ ∫⁻ x, μ.rnDeriv ρ x + ν.rnDeriv ρ x ∂ρ := lintegral_mono fun x => hs _ _
    _ ≤ μ Set.univ + ν Set.univ := by
      rw [lintegral_add_left (Measure.measurable_rnDeriv μ ρ)]
      exact add_le_add Measure.lintegral_rnDeriv_le Measure.lintegral_rnDeriv_le
    _ = 2 := by simp [one_add_one_eq_two]

/-- Reference invariance as in Ghosal and van der Vaart (2017), (B.1), p. 516. -/
theorem hellingerSq_reference [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite R]
    (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerSq P Q = ∫⁻ x, ENNReal.ofReal
      ((Real.sqrt ((P.rnDeriv R x).toReal) - Real.sqrt ((Q.rnDeriv R x).toReal))^2) ∂R := by
  let ρ := P + Q
  have hpr : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hqr : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hr : ρ ≪ R := hp.add_left hq
  let f := fun x => ENNReal.ofReal
    ((Real.sqrt ((P.rnDeriv ρ x).toReal) - Real.sqrt ((Q.rnDeriv ρ x).toReal))^2)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, f x ∂ρ) = _
  rw [← lintegral_rnDeriv_mul hr hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) hpr,
    Measure.rnDeriv_mul_rnDeriv (κ := R) hqr, Measure.rnDeriv_ne_top ρ R] with x h₁ h₂ ht
  unfold f
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    sqrt_sub_sqrt_sq_homogeneous ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  simp only [Pi.mul_apply] at h₁ h₂
  rw [h₁, h₂]

/-- Density of the geometric mean of two laws relative to a reference. -/
private def affinityDensity (P Q R : Measure X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (P.rnDeriv R x).toReal * Real.sqrt (Q.rnDeriv R x).toReal)

private theorem measurable_affinityDensity (P Q R : Measure X) :
    Measurable (affinityDensity P Q R) := by unfold affinityDensity; fun_prop

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Affinity is normalized to one at equality and zero for disjoint supports. -/
private def affinity (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ :=
  1 - (hellingerSq P Q).toReal / 2

private theorem affinity_nonneg (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ affinity P Q := by
  have h := ENNReal.toReal_mono (by norm_num) (hellingerSq_le_two P Q)
  norm_num at h
  unfold affinity
  linarith

private theorem affinity_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    affinity P Q ≤ 1 :=
  sub_le_self _ (div_nonneg ENNReal.toReal_nonneg (by norm_num))

/-- GV B.5(i) as an extended nonnegative integral, with no pairwise AC assumption. -/
private theorem hellingerSq_add_affinity [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerSq P Q + 2 * (∫⁻ x, affinityDensity P Q R x ∂R) = 2 := by
  have hm : Measurable (fun x => 2 * affinityDensity P Q R x) :=
    measurable_const.mul (measurable_affinityDensity P Q R)
  rw [hellingerSq_reference hp hq, ← lintegral_const_mul _ (measurable_affinityDensity P Q R),
    ← lintegral_add_right _ hm]
  calc
    _ = ∫⁻ x, P.rnDeriv R x + Q.rnDeriv R x ∂R := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top P R, Measure.rnDeriv_ne_top Q R] with x h₁ h₂
      dsimp only [affinityDensity]
      have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
          ENNReal.ofReal ((Real.sqrt a - Real.sqrt b)^2) +
            2 * ENNReal.ofReal (Real.sqrt a * Real.sqrt b) =
            ENNReal.ofReal a + ENNReal.ofReal b := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add ha hb]
        congr 1
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [h _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂]
    _ = _ := by
      rw [lintegral_add_left (Measure.measurable_rnDeriv _ _), Measure.lintegral_rnDeriv hp,
        Measure.lintegral_rnDeriv hq, measure_univ, measure_univ, one_add_one_eq_two]

private theorem affinity_reference [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    affinity P Q = (∫⁻ x, affinityDensity P Q R x ∂R).toReal := by
  have h := hellingerSq_add_affinity hp hq
  have hf : hellingerSq P Q + 2 * (∫⁻ x, affinityDensity P Q R x ∂R) ≠ ∞ := by
    rw [h]; norm_num
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hf).1 (ENNReal.add_ne_top.mp hf).2,
    ENNReal.toReal_mul] at hr
  norm_num at hr
  unfold affinity
  linarith

end Reference

section Products
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

private theorem lintegral_pi_prod {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P) = ∏ i, ∫⁻ y, f i y ∂P i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (μ := P) fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval P i).lintegral_comp (hf i)

/-- A coordinatewise change of reference produces the full product law.
No reverse domination is required. -/
private theorem pi_withDensity {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, (Q i).withDensity (f i) = P i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, f i (x i)) = Measure.pi P := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g := fun i => (s i).indicator (f i)
  calc
    _ = ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi Q := by
      refine lintegral_congr fun x => ?_
      by_cases h : ∀ i, x i ∈ s i
      · rw [indicator_of_mem (show x ∈ univ.pi s from fun i _ => h i)]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) (f i)).symm
      · have hh : x ∉ univ.pi s := fun hx => h fun i => hx i (mem_univ i)
        rw [indicator_of_notMem hh]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
    _ = _ := by
      rw [lintegral_pi_prod (f := g) (fun i => (hf i).indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hd i, withDensity_apply _ (hs i)]
      exact lintegral_indicator (hs i) (f i)

/-- Radon–Nikodym representation of a product of absolutely continuous laws. -/
private theorem pi_density_eq (h : ∀ i, P i ≪ Q i) :
    (Measure.pi Q).withDensity (fun x => ∏ i, (P i).rnDeriv (Q i) (x i)) = Measure.pi P :=
  pi_withDensity (fun i => Measure.measurable_rnDeriv (P i) (Q i))
    (fun i => Measure.withDensity_rnDeriv_eq _ _ (h i))

private theorem ac_pi (h : ∀ i, P i ≪ Q i) : Measure.pi P ≪ Measure.pi Q := by
  rw [← pi_density_eq h]
  exact withDensity_absolutelyContinuous _ _

private theorem rnDeriv_pi (h : ∀ i, P i ≪ Q i) :
    (Measure.pi P).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q]
      fun x => ∏ i, (P i).rnDeriv (Q i) (x i) := by
  rw [← pi_density_eq h]
  exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))

variable (P Q)

private theorem affinity_pi :
    affinity (Measure.pi P) (Measure.pi Q) = ∏ i, affinity (P i) (Q i) := by
  let R := fun i => (2 : ℝ≥0∞)⁻¹ • (P i + Q i)
  have : ∀ i, IsProbabilityMeasure (R i) := fun i => ⟨by
    simp only [R, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hp : ∀ i, P i ≪ R i := fun i =>
    (Measure.AbsolutelyContinuous.rfl.add_right (Q i)).smul_right (by simp)
  have hq : ∀ i, Q i ≪ R i := fun i =>
    (Measure.AbsolutelyContinuous.rfl.add_right' (P i)).smul_right (by simp)
  let f := fun i => affinityDensity (P i) (Q i) (R i)
  have hprod : affinityDensity (Measure.pi P) (Measure.pi Q) (Measure.pi R)
      =ᵐ[Measure.pi R] fun x => ∏ i, f i (x i) := by
    filter_upwards [rnDeriv_pi hp, rnDeriv_pi hq] with x hx hy
    dsimp only [f, affinityDensity]
    rw [hx, hy, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg),
      Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg), ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [affinity_reference (ac_pi hp) (ac_pi hq), lintegral_congr_ae hprod,
    lintegral_pi_prod (f := f) (fun i => measurable_affinityDensity _ _ _), ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => (affinity_reference (hp i) (hq i)).symm

omit [Fintype ι] in
/-- Union bound for one minus a product of numbers in the unit interval. -/
private theorem deficit_prod_le (f : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hl : ∏ i ∈ s, f i ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (s := s) (f := f) (g := fun _ => (1 : ℝ))
        (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hf a).2) (sub_nonneg.mpr hl)]

/-- GV B.8(iii). The right side is an unnormalized sum of squared distances. -/
theorem hellingerSq_pi_le :
    hellingerSq (Measure.pi P) (Measure.pi Q) ≤ ∑ i, hellingerSq (P i) (Q i) := by
  have hs (i : ι) : hellingerSq (P i) (Q i) ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by norm_num)
    (hellingerSq_le_two _ _)) (ENNReal.sum_ne_top.mpr (fun i _ => hs i))).mp
  rw [ENNReal.toReal_sum (fun i _ => hs i)]
  have h := deficit_prod_le (fun i => affinity (P i) (Q i))
    (fun i => ⟨affinity_nonneg _ _, affinity_le_one _ _⟩) Finset.univ
  rw [← affinity_pi] at h
  simp only [affinity, sub_sub_cancel, ← Finset.sum_div] at h
  linarith

/-- Exact tensorization of the unhalved square for heterogeneous products,
Ghosal and van der Vaart (2017), Lemma B.8(ii), p. 523. -/
theorem hellingerSq_pi :
    hellingerSq (Measure.pi P) (Measure.pi Q) = ENNReal.ofReal
      (2 * (1 - ∏ i, (1 - (hellingerSq (P i) (Q i)).toReal / 2))) := by
  have h := affinity_pi P Q
  unfold affinity at h
  rw [← h, sub_sub_cancel, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num)
    (hellingerSq_le_two _ _))).symm

end Products

section DataProcessing
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private def rootRatio (P Q R : Measure X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Q.rnDeriv R x).toReal / Real.sqrt (P.rnDeriv R x).toReal)

private theorem measurable_rootRatio (P Q R : Measure X) :
    Measurable (rootRatio P Q R) := by unfold rootRatio; fun_prop

private theorem lintegral_rootRatio {P Q R : Measure X} [IsFiniteMeasure P]
    [IsFiniteMeasure R] (hp : P ≪ R) :
    ∫⁻ x, rootRatio P Q R x ∂P = ∫⁻ x, affinityDensity P Q R x ∂R := by
  rw [← lintegral_rnDeriv_mul hp (measurable_rootRatio P Q R).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top P R] with x hx
  unfold rootRatio affinityDensity
  conv_lhs => lhs; rw [← ENNReal.ofReal_toReal hx]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  generalize (P.rnDeriv R x).toReal = a
  by_cases ha : 0 < a
  · have hr := Real.sqrt_pos.mpr ha
    conv_lhs => lhs; rw [← Real.sq_sqrt ha.le]
    field_simp
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ha)]

private theorem rootRatio_amgm {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ a * (v / u) + b * (u / v) := by
  field_simp
  nlinarith [sq_nonneg (Real.sqrt a * v - Real.sqrt b * u),
    congrArg (fun r : ℝ => r * v^2) (Real.sq_sqrt ha.le),
    congrArg (fun r : ℝ => r * u^2) (Real.sq_sqrt hb.le)]

private theorem rootRatio_support {P R : Measure X} [IsFiniteMeasure P]
    [IsFiniteMeasure R] {f : X → Y} (hf : Measurable f) {S : Measure Y}
    [IsFiniteMeasure S] (hp : P.map f ≪ S) :
    ∀ᵐ x ∂R, P.rnDeriv R x ≠ 0 → 0 < Real.sqrt ((P.map f).rnDeriv S (f x)).toReal := by
  refine Measure.ae_rnDeriv_ne_zero_imp_of_ae R (ae_of_ae_map (p := fun y =>
    0 < Real.sqrt ((P.map f).rnDeriv S y).toReal) (μ := P) hf.aemeasurable ?_)
  filter_upwards [Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_ne_top (P.map f) S)]
    with y h1 h2
  exact Real.sqrt_pos.mpr (ENNReal.toReal_pos h1.ne' h2)

/-- Squared Hellinger distance contracts under measurable statistics. This
deterministic case of Ghosal and van der Vaart (2017), Lemma B.11, p. 524 needs neither a regular conditional distribution
nor mutual absolute continuity. -/
theorem hellingerSq_map_le (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : X → Y} (hf : Measurable f) :
    hellingerSq (P.map f) (Q.map f) ≤ hellingerSq P Q := by
  have : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (Q.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  let R := P + Q
  let S := P.map f + Q.map f
  have hp : P ≪ R := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : Q ≪ R := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hp' : P.map f ≪ S := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq' : Q.map f ≪ S := Measure.AbsolutelyContinuous.rfl.add_right' _
  let u := rootRatio (P.map f) (Q.map f) S
  let v := rootRatio (Q.map f) (P.map f) S
  have hu : Measurable u := measurable_rootRatio (P.map f) (Q.map f) S
  have hv : Measurable v := measurable_rootRatio (Q.map f) (P.map f) S
  have he : 2 * (∫⁻ x, affinityDensity P Q R x ∂R) ≤
      2 * (∫⁻ y, affinityDensity (P.map f) (Q.map f) S y ∂S) := by
    have h1 : (∫⁻ x, P.rnDeriv R x * u (f x) ∂R) =
        ∫⁻ y, affinityDensity (P.map f) (Q.map f) S y ∂S := by
      refine (lintegral_rnDeriv_mul hp (hu.comp hf).aemeasurable).trans ?_
      refine (lintegral_map hu hf).symm.trans ?_
      exact lintegral_rootRatio hp'
    have h2 : (∫⁻ x, Q.rnDeriv R x * v (f x) ∂R) =
        ∫⁻ y, affinityDensity (P.map f) (Q.map f) S y ∂S := by
      refine (lintegral_rnDeriv_mul hq (hv.comp hf).aemeasurable).trans ?_
      refine (lintegral_map hv hf).symm.trans ?_
      refine (lintegral_rootRatio (Q := P.map f) hq').trans ?_
      simp only [affinityDensity, mul_comm]
    rw [two_mul (∫⁻ y, affinityDensity (P.map f) (Q.map f) S y ∂S)]
    refine le_trans ?_ (congrArg₂ (· + ·) h1 h2).le
    have hm : Measurable fun x => P.rnDeriv R x * u (f x) :=
      (Measure.measurable_rnDeriv P R).mul (hu.comp hf)
    rw [← lintegral_add_left hm,
      ← lintegral_const_mul _ (measurable_affinityDensity P Q R)]
    apply lintegral_mono_ae
    filter_upwards [rootRatio_support (R := R) hf hp', rootRatio_support (R := R) hf hq',
      Measure.rnDeriv_ne_top P R, Measure.rnDeriv_ne_top Q R] with x h₁ h₂ h₃ h₄
    rcases eq_or_ne (P.rnDeriv R x) 0 with h|h
    · simp [affinityDensity, h]
    rcases eq_or_ne (Q.rnDeriv R x) 0 with k|k
    · simp [affinityDensity, k]
    dsimp only [u,v,rootRatio,affinityDensity]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_toReal h₃, ← ENNReal.ofReal_toReal h₄,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (rootRatio_amgm (ENNReal.toReal_pos h h₃)
      (ENNReal.toReal_pos k h₄) (h₁ h) (h₂ k))
  have he' := hellingerSq_add_affinity hp' hq'
  have hf' := hellingerSq_add_affinity hp hq
  have hnt : 2 * (∫⁻ x, affinityDensity P Q R x ∂R) ≠ ⊤ := by
    intro h
    rw [h, add_top] at hf'
    norm_num at hf'
  exact (ENNReal.add_le_add_iff_right hnt).mp
    ((add_le_add le_rfl he).trans_eq (he'.trans hf'.symm))

end DataProcessing

end
end EmpiricalProcess.MaximumLikelihood
