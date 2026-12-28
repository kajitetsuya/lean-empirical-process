/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLipschitzCovering
import EmpiricalProcess.Probability.KleinRio
import Mathlib.Analysis.Real.Cardinality

/-!
# An uncountable bounded Lipschitz composition model

For Lemma 3.13.15 of van der Vaart and Wellner (2023), p. 576, the original class
is `{u ↦ a sin u : -1 ≤ a ≤ 1}`. Its source covering entropy is derived from
a one-dimensional function span. The local parameter is the first observation
of the SAME canonical fair-Bool sample, taking values zero and one.

The estimator remainder is not identically zero at finite sample sizes: at size
one it is `sin(1)/2 > 0` for coefficient one and a true first observation.
The latter event has probability one half. The asymptotic conclusion invokes
the unrestricted source-entropy composition theorem with all inputs derived.
-/

namespace EmpiricalProcess.RandomEmpiricalLipschitzSine

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- The real coefficient of an original function in the bounded sine class. -/
abbrev Coefficient := Icc (-1 : ℝ) 1

/-- The original, uncountably indexed class member. -/
noncomputable def sine (a : Coefficient) (u : ℝ) : ℝ := a.1 * Real.sin u

/-- The original function class, rather than a countable approximation. -/
noncomputable def sineClass : Set (ℝ → ℝ) := range sine

theorem abs_sine_le_one (a : Coefficient) (u : ℝ) : |sine a u| ≤ 1 := by
  have ha : |(a : ℝ)| ≤ 1 := abs_le.2 a.2
  rw [sine, abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (abs_nonneg _)).trans
    (by simpa using ha)

theorem lipschitzWith_sine (a : Coefficient) : LipschitzWith 1 (sine a) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have ha : |(a : ℝ)| ≤ 1 := abs_le.2 a.2
  rw [Real.dist_eq, sine, sine, ← mul_sub, abs_mul, NNReal.coe_one, one_mul]
  calc |(a : ℝ)| * |Real.sin u - Real.sin v| ≤ |Real.sin u - Real.sin v| :=
      mul_le_of_le_one_left (abs_nonneg _) ha
    _ ≤ dist u v := by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul u v

/-- Evaluation at pi/2 recovers every real coefficient, so the original class is uncountable. -/
theorem sineClass_uncountable : ¬ sineClass.Countable := by
  intro hc
  have hinj : Function.Injective sine := by
    intro a b hab
    apply Subtype.ext
    have he := congrFun hab (Real.pi / 2)
    simpa only [sine, Real.sin_pi_div_two, mul_one] using he
  let : Countable sineClass := hc.to_subtype
  have hmap : Function.Injective (fun a : Coefficient => (⟨sine a, mem_range_self a⟩ :
      sineClass)) := fun a b h => hinj (congrArg Subtype.val h)
  let : Countable Coefficient := hmap.countable
  have hI : (Icc (-1 : ℝ) 1).Countable := Set.countable_coe_iff.1 inferInstance
  have he := Cardinal.Real.Icc_countable_iff.1 hI
  norm_num at he

/-- Native open-covering entropy at one is finite on every restriction, by its actual
finite-dimensional span. Compactness is not needed for this particular class. -/
theorem coveringEntropy_sine_ne_top (A : Set ℝ) :
    finitelyDiscreteCoveringEntropyIntegral (range fun a => fun u : A => sine a u)
      (by
        rintro _ ⟨a, rfl⟩
        exact (lipschitzWith_sine a).continuous.measurable.comp measurable_subtypeVal)
      (fun _ => (1 : ℝ)) measurable_const 1 ≠ ⊤ := by
  let Φ := range fun a => fun u : A => sine a u
  let S : Submodule ℝ (A → ℝ) := Submodule.span ℝ {fun u : A => Real.sin u}
  have : FiniteDimensional ℝ S := inferInstance
  have hsub : Φ ⊆ S := by
    rintro _ ⟨a, rfl⟩
    change (a : ℝ) • (fun u : A => Real.sin u) ∈ S
    exact S.smul_mem _ (Submodule.subset_span (by simp))
  have hm : ∀ f ∈ Φ, Measurable f := by
    rintro _ ⟨a, rfl⟩
    exact (lipschitzWith_sine a).continuous.measurable.comp measurable_subtypeVal
  have hb : ∀ f ∈ Φ, ∀ u, |f u| ≤ (1 : ℝ) := by
    rintro _ ⟨a, rfl⟩ u
    exact abs_sine_le_one a u
  have hvc := isVCSubgraph_of_subset_finiteDimensional S hsub
  have hlim := tendsto_uniformEntropyIntegral_of_isVCClass hvc hm measurable_const hb
  have hj := uniformEntropyIntegral_ne_top_of_tendsto hlim (1 / 2)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hj⟩)
    (finitelyDiscreteCoveringEntropyIntegral_le Φ hm measurable_const 1)

/-- A direction with a bounded measurable input action. -/
def direction (h : ℝ) (x : Bool) : ℝ := if x then h else 0

/-- The nonconstant local parameter is observed on the SAME sample as the empirical process. -/
def localParameter (_n : ℕ) (ω : ℕ → Bool) : ℝ := if ω 0 then 1 else 0

/-- At every sample size, including zero, the SAME-sample local parameter takes both
values with probability one half. The zero-size empirical remainder is nevertheless zero. -/
theorem measure_localParameter_zero_and_one (n : ℕ) :
    canonLaw KleinRio.fairCoin {ω | localParameter n ω = 0} = 1 / 2 ∧
      canonLaw KleinRio.fairCoin {ω | localParameter n ω = 1} = 1 / 2 := by
  have hm (b : Bool) : canonLaw KleinRio.fairCoin {ω | ω 0 = b} = 1 / 2 := by
    have he := Measure.map_apply (μ := canonLaw KleinRio.fairCoin)
      (measurable_canonSample (𝒳 := Bool) 0)
      (measurableSet_singleton b)
    rw [map_canonSample KleinRio.fairCoin 0] at he
    have hs : {ω : ℕ → Bool | ω 0 = b} = canonSample 0 ⁻¹' {b} := by
      ext ω
      simp [canonSample, eq_comm]
    rw [hs, ← he]
    cases b <;> simp [KleinRio.fairCoin]
  have hzero : {ω : ℕ → Bool | localParameter n ω = 0} = {ω | ω 0 = false} := by
    ext ω
    cases hω : ω 0 <;> simp [localParameter, hω]
  have hone : {ω : ℕ → Bool | localParameter n ω = 1} = {ω | ω 0 = true} := by
    ext ω
    cases hω : ω 0 <;> simp [localParameter, hω]
  constructor
  · rw [hzero]
    exact hm false
  · rw [hone]
    exact hm true

/-- The actual original empirical remainder in the source normalization, including n=0. -/
noncomputable def remainder (n : ℕ) (a : Coefficient) (ω : ℕ → Bool) : ℝ :=
  empProc KleinRio.fairCoin
    ((fun z => sine a (0 + (Real.sqrt n)⁻¹ • direction (localParameter n ω) z)) -
      fun _z => sine a 0) (fun i : Fin n => ω i)

/-- Every input of the NEW original-class source theorem is discharged for the canonical
fair-Bool sample and an uncountable family with a nonconstant same-sample local parameter. -/
theorem tendsto_measure_sup_remainder {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw KleinRio.fairCoin {ω | ∃ a, x < |remainder n a ω|})
      atTop (𝓝 0) := by
  have htight : ∀ ε : ℝ, 0 < ε → ∃ A ∈ {A : Set ℝ | IsCompact A},
      ∀ δ : ℝ, 0 < δ → limsup (fun n => canonLaw KleinRio.fairCoin
        {ω | localParameter n ω ∉ thickening δ A}) atTop ≤ ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨Icc (0 : ℝ) 1, isCompact_Icc, fun δ hδ => ?_⟩
    have he : (fun n => canonLaw KleinRio.fairCoin
        {ω | localParameter n ω ∉ thickening δ (Icc (0 : ℝ) 1)}) = fun _ => 0 := by
      funext n
      refine Eq.trans ?_ (measure_empty (μ := canonLaw KleinRio.fairCoin))
      apply congrArg (fun s => (canonLaw KleinRio.fairCoin) s)
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      apply self_subset_thickening hδ
      simp only [localParameter]
      split <;> norm_num
    rw [he, limsup_const]
    exact zero_le
  have h := tendsto_measure_sup_empProc_comp_of_lipschitz_coveringEntropy
    (μ := canonLaw KleinRio.fairCoin) (obs := canonSample)
    measurable_canonSample (iIndepFun_canonSample _) (identDistrib_canonSample _)
    lipschitzWith_sine abs_sine_le_one (fun A _ => coveringEntropy_sine_ne_top A)
    (η₀ := fun _ : Bool => (0 : ℝ)) measurable_const ⟨0, by simp⟩
    (ev := direction) (fun h h' z => by cases z <;> simp [direction, dist_eq_norm])
    (fun _ => measurable_of_countable _)
    (𝒦 := {A : Set ℝ | IsCompact A}) (fun A hA => hA)
    (fun h _ => ⟨|h|, fun z => by cases z <;> simp [direction, Real.norm_eq_abs]⟩)
    (hh := localParameter) htight hx
  simpa only [map_canonSample, remainder, canonSample] using h

private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])

/-- Coefficient one belongs to the ORIGINAL continuum of coefficients. -/
def coefficientOne : Coefficient := ⟨1, by norm_num⟩

theorem remainder_one_true {ω : ℕ → Bool} (hω : ω 0 = true) :
    remainder 1 coefficientOne ω = Real.sin 1 / 2 := by
  rw [remainder, empProc_eq_sqrt_mul, KleinRio.integral_fairCoin]
  simp [coefficientOne, sine, localParameter, direction, hω]
  ring

theorem remainder_one_false {ω : ℕ → Bool} (hω : ω 0 = false) (a : Coefficient) :
    remainder 1 a ω = 0 := by
  simp [remainder, localParameter, direction, hω, sine, empProc]

/-- The positive finite-sample original remainder occurs with probability one half. -/
theorem measure_remainder_one_positive :
    canonLaw KleinRio.fairCoin {ω | 0 < remainder 1 coefficientOne ω} = 1 / 2 := by
  have he : {ω : ℕ → Bool | 0 < remainder 1 coefficientOne ω} =
      {ω | ω 0 = true} := by
    ext ω
    cases hω : ω 0
    · simp [remainder_one_false hω, hω]
    · simp [remainder_one_true hω, sin_one_pos, hω]
  rw [he]
  have hs : {ω : ℕ → Bool | ω 0 = true} = {ω | localParameter 1 ω = 1} := by
    ext ω
    cases hω : ω 0 <;> simp [localParameter, hω]
  rw [hs]
  exact (measure_localParameter_zero_and_one 1).2

end EmpiricalProcess.RandomEmpiricalLipschitzSine
