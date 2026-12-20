/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationSmoothEndpoint
import EmpiricalProcess.Donsker.MonotoneProcessDonsker
import EmpiricalProcess.Donsker.BracketingArraysPartitionExamples

/-!
# Local entropy of nested classification models

The input-dimension-one specialization of Example 3.4.25 of van der Vaart and
Wellner (2023), p. 460, requires a local entropy bound. The logarithmic global
entropy of thresholds does not give a linear global entropy integral. On a
localized nested family, measurable lower and upper envelopes have small squared
`L₂` distance. Clipping the entire monotone path to those envelopes permits the
bracketing construction of Example 2.11.16 on the localized index set.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MEstimators SupportVectorMachines
open scoped ENNReal

private theorem lintegral_enorm_sq_eq {X : Type*} [MeasurableSpace X] {P : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ x, f x ^ 2 ∂P) := by
  calc
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂P) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := by
      apply lintegral_congr
      intro x
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)).symm

/-- **Local bracketing of a monotone path**. A nonempty set of indices on which
every pair increment has squared `L₂` norm at most `V` has bracketing number
`N_[](ε)≤floor(2V/ε²)+1`. The index subset can be uncountable and need not be measurable.
The proof clips the full monotone process to measurable infimum/supremum envelopes. -/
theorem l2BracketingNumber_local_monotoneOn_le {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {Z : X → ℝ → ℝ} {a b V : ℝ}
    (hZm : ∀ t, Measurable fun x => Z x t)
    (hmono : ∀ x, MonotoneOn (Z x) (Icc a b))
    (hZ0 : ∀ x t, 0 ≤ Z x t) (hZ1 : ∀ x t, Z x t ≤ 1)
    {I : Set ℝ} (hI : I ⊆ Icc a b) (hne : I.Nonempty) (hV : 0 ≤ V)
    (hpair : ∀ s ∈ I, ∀ t ∈ I,
      ∫⁻ x, ‖Z x t - Z x s‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal V)
    {ε : ℝ} (hε : 0 < ε) :
    l2BracketingNumber P (ENNReal.ofReal ε) (range fun t : I => fun x => Z x t) ≤
      ((⌊2 * V / ε ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  obtain ⟨L, U, hLm, hUm, haL, hUb, hcov, hLU⟩ :=
    exists_bracket_of_monotoneOn hZm hmono hI hne hpair
  obtain ⟨t₀, ht₀⟩ := hne
  have hLUpt : ∀ x, L x ≤ U x := fun x => (hcov t₀ ht₀ x).1.trans (hcov t₀ ht₀ x).2
  have hL0 : ∀ x, 0 ≤ L x := fun x => (hZ0 x a).trans (haL x)
  have hU1 : ∀ x, U x ≤ 1 := fun x => (hUb x).trans (hZ1 x b)
  have hLm2 : MemLp L 2 P := MemLp.of_bound hLm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL0 x)]
      exact (hLUpt x).trans (hU1 x))
  have hUm2 : MemLp U 2 P := MemLp.of_bound hUm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hL0 x).trans (hLUpt x))]
      exact hU1 x)
  let C : X → ℝ → ℝ := fun x t => max (L x) (min (Z x t) (U x))
  have hCa : (fun x => C x a) = L := by
    funext x
    exact max_eq_left ((min_le_left _ _).trans (haL x))
  have hCb : (fun x => C x b) = U := by
    funext x
    dsimp [C]
    rw [min_eq_right (hUb x), max_eq_right (hLUpt x)]
  have hCcov : ∀ t ∈ I, (fun x => C x t) = fun x => Z x t := by
    intro t ht
    funext x
    dsimp [C]
    rw [min_eq_left (hcov t ht x).2, max_eq_right (hcov t ht x).1]
  have hab : a ≤ b := (hI ht₀).1.trans (hI ht₀).2
  have hN := l2BracketingNumber_monotoneOn_le (P := P) (Z := C) hab
    (fun t => hLm.max ((hZm t).min hUm))
    (fun x s hs t ht hst => max_le_max le_rfl (min_le_min (hmono x hs ht hst) le_rfl))
    (by rw [hCa]; exact hLm2) (by rw [hCb]; exact hUm2) hε
  simp_rw [show ∀ x, C x a = L x from fun x => congrFun hCa x,
    show ∀ x, C x b = U x from fun x => congrFun hCb x] at hN
  have hsub : (range fun t : I => fun x => Z x t) ⊆
      range fun t : Icc a b => fun x => C x t := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, hI t.2⟩, hCcov t t.2⟩
  have hVreal : ∫ x, (U x - L x) ^ 2 ∂P ≤ V := by
    rw [lintegral_enorm_sq_eq (f := fun x => U x - L x) (hUm2.sub hLm2)] at hLU
    exact (ENNReal.ofReal_le_ofReal_iff hV).1 hLU
  refine (bracketingNumber_mono_set hsub).trans (hN.trans ?_)
  exact_mod_cast Nat.add_le_add_right (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith : 2 * (∫ x, (U x - L x) ^ 2 ∂P) ≤ 2 * V)
      (sq_nonneg ε))) 1

/-- A fixed finite constant for the normalized localized-threshold entropy integral. -/
noncomputable def thresholdLocalEntropyConstant : ℝ :=
  1 + (∫⁻ u in Ioc (0 : ℝ) 1,
    entropyIntegrand (((⌊4 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞))).toReal

theorem thresholdLocalEntropyConstant_pos : 0 < thresholdLocalEntropyConstant := by
  unfold thresholdLocalEntropyConstant
  positivity

/-- A nested class whose pair increments have squared `L₂` norm at most `2ρ²`
has localized entropy integral at radius `ρ` bounded by a universal constant times `ρ`. -/
theorem l2BracketingIntegral_local_monotoneOn_le {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {Z : X → ℝ → ℝ} {a b ρ : ℝ}
    (hZm : ∀ t, Measurable fun x => Z x t)
    (hmono : ∀ x, MonotoneOn (Z x) (Icc a b))
    (hZ0 : ∀ x t, 0 ≤ Z x t) (hZ1 : ∀ x t, Z x t ≤ 1)
    {I : Set ℝ} (hI : I ⊆ Icc a b) (hne : I.Nonempty) (hρ : 0 < ρ)
    (hpair : ∀ s ∈ I, ∀ t ∈ I,
      ∫⁻ x, ‖Z x t - Z x s‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (2 * ρ ^ 2)) :
    l2BracketingIntegral P ρ (range fun t : I => fun x => Z x t) ≤
      ENNReal.ofReal (thresholdLocalEntropyConstant * ρ) := by
  let B := ∫⁻ u in Ioc (0 : ℝ) 1,
    entropyIntegrand (((⌊4 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞))
  have hB : B ≠ ⊤ := lintegral_entropyIntegrand_ne_top_of_le_inv_sq
    (C := 4) (by norm_num) fun _ _ _ => le_rfl
  unfold l2BracketingIntegral bracketingIntegral
  rw [show ρ = ρ * 1 from (mul_one _).symm, setLIntegral_Ioc_mul _ hρ, mul_one]
  have hN : ∀ u ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (ρ * u))
        (range fun t : I => fun x => Z x t)) ≤
      entropyIntegrand (((⌊4 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) := by
    intro u hu
    have hn := l2BracketingNumber_local_monotoneOn_le hZm hmono hZ0 hZ1 hI hne
      (by positivity : 0 ≤ 2 * ρ ^ 2) hpair (mul_pos hρ hu.1)
    have he : 2 * (2 * ρ ^ 2) / (ρ * u) ^ 2 = 4 / u ^ 2 := by
      field_simp [hρ.ne', hu.1.ne']
      ring
    rw [he] at hn
    exact entropyIntegrand_mono hn
  calc ENNReal.ofReal ρ * _ ≤ ENNReal.ofReal ρ * B := by
        gcongr
        exact setLIntegral_mono' measurableSet_Ioc hN
    _ = ENNReal.ofReal ρ * ENNReal.ofReal B.toReal := by
        congr 1
        exact (ENNReal.ofReal_toReal hB).symm
    _ = ENNReal.ofReal (ρ * B.toReal) := (ENNReal.ofReal_mul hρ.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        dsimp [thresholdLocalEntropyConstant]
        nlinarith)

private theorem lintegral_classifier_sub_sq_eq {X : Type*} [MeasurableSpace X]
    (P : Measure X) {θ θ' : X → Bool} (hm : Measurable θ) (hm' : Measurable θ') :
    ∫⁻ x, ‖classifierIndicator θ x - classifierIndicator θ' x‖ₑ ^ (2 : ℝ) ∂P =
      P {x | θ x ≠ θ' x} := by
  have he : (fun x => ‖classifierIndicator θ x - classifierIndicator θ' x‖ₑ ^ (2 : ℝ)) =
      {x | θ x ≠ θ' x}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    cases hθ : θ x <;> cases hθ' : θ' x <;>
      norm_num [classifierIndicator, hθ, hθ', Set.indicator]
  rw [he]
  exact lintegral_indicator_one (measurableSet_eq_fun hm hm').compl

private theorem pair_increment_le_of_disagreement {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {θ θ' θ₀ : X → Bool}
    (hm : Measurable θ) (hm' : Measurable θ') {R : ℝ} (hR : 0 ≤ R)
    (hθ : P.real {x | θ x ≠ θ₀ x} ≤ R) (hθ' : P.real {x | θ' x ≠ θ₀ x} ≤ R) :
    ∫⁻ x, ‖classifierIndicator θ x - classifierIndicator θ' x‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (2 * R) := by
  rw [lintegral_classifier_sub_sq_eq P hm hm']
  have hsub : {x | θ x ≠ θ' x} ⊆ {x | θ x ≠ θ₀ x} ∪ {x | θ' x ≠ θ₀ x} := by
    intro x hx
    by_cases he : θ x = θ₀ x
    · right
      intro he'
      exact hx (he.trans he'.symm)
    · exact Or.inl he
  have hA : P {x | θ x ≠ θ₀ x} ≤ ENNReal.ofReal R := by
    calc P {x | θ x ≠ θ₀ x} = ENNReal.ofReal (P.real {x | θ x ≠ θ₀ x}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hθ
  have hA' : P {x | θ' x ≠ θ₀ x} ≤ ENNReal.ofReal R := by
    calc P {x | θ' x ≠ θ₀ x} = ENNReal.ofReal (P.real {x | θ' x ≠ θ₀ x}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hθ'
  calc P {x | θ x ≠ θ' x} ≤ P ({x | θ x ≠ θ₀ x} ∪ {x | θ' x ≠ θ₀ x}) := measure_mono hsub
    _ ≤ P {x | θ x ≠ θ₀ x} + P {x | θ' x ≠ θ₀ x} := measure_union_le _ _
    _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hA hA'
    _ = ENNReal.ofReal (2 * R) := by rw [← ENNReal.ofReal_add hR hR, two_mul]

/-- **Localized entropy of a nested classifier family**. Classifiers at disagreement
probability at most `ρ²` from a fixed classifier have `J_[](ρ)≤Kρ`, for a fixed universal
`K`. The family can be uncountable. The input law may have atoms. -/
theorem l2BracketingIntegral_local_nested_classifier_le {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {θ : ℝ → X → Bool} {a b ρ : ℝ}
    (hm : ∀ t, Measurable (θ t))
    (hmono : ∀ x, MonotoneOn (fun t => classifierIndicator (θ t) x) (Icc a b))
    {I : Set ℝ} (hI : I ⊆ Icc a b) (hne : I.Nonempty) (hρ : 0 < ρ) (θ₀ : X → Bool)
    (hdis : ∀ t ∈ I, P.real {x | θ t x ≠ θ₀ x} ≤ ρ ^ 2) :
    l2BracketingIntegral P ρ (classifierIndicator '' (θ '' I)) ≤
      ENNReal.ofReal (thresholdLocalEntropyConstant * ρ) := by
  have he : classifierIndicator '' (θ '' I) =
      range fun t : I => fun x => classifierIndicator (θ t) x := by
    ext f
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨θ t, ⟨t, t.2, rfl⟩, rfl⟩
  rw [he]
  refine l2BracketingIntegral_local_monotoneOn_le (fun t => measurable_classifierIndicator (hm t))
    hmono (fun x t => ?_) (fun x t => ?_) hI hne hρ ?_
  · cases hθ : θ t x <;> norm_num [classifierIndicator, hθ]
  · cases hθ : θ t x <;> norm_num [classifierIndicator, hθ]
  · intro s hs t ht
    exact pair_increment_le_of_disagreement P (hm t) (hm s) (sq_nonneg ρ) (hdis t ht) (hdis s hs)

private theorem disagreement_le_rpow_excess {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {θ : X → Bool} (hm : Measurable θ) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap) :
    μ.real {x | θ x ≠ bayesClassifier κ x} ≤
      (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) *
        (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
          ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ))) ^ (kap / (kap + 1)) := by
  have h := tsybakov_measureReal_le μ (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (K := C / 2 ^ kap) (A := {x | θ x ≠ bayesClassifier κ x}) (by positivity) hkap
    (fun t ht => measureReal_bayesMargin_lt_le μ κ hT ht)
    (measurableSet_eq_fun hm (measurable_bayesClassifier κ)).compl
    (integrable_bayesMargin μ κ).integrableOn
  rw [← integral_zeroOneLoss_sub_bayesClassifier μ κ hm] at h
  exact h

private theorem sqrt_mul_powerRate_one_sq {kap : ℝ} (hkap : 0 < kap) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * powerClassificationRate kap 1 n ^ 2 =
      powerClassificationRate kap 1 n ^ (kap / (kap + 1)) := by
  let γ : ℝ := kap / (kap + 1)
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by linarith)]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold powerClassificationRate
  simp only [mul_one]
  change Real.sqrt n * ((n : ℝ) ^ (-1 / (2 * (2 - γ)))) ^ 2 =
    ((n : ℝ) ^ (-1 / (2 * (2 - γ)))) ^ γ
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  field_simp [show 2 - γ ≠ 0 by linarith]
  ring

/-- **Finite-margin rate for nested classifiers**, including the one-dimensional
threshold case of Example 3.4.25 (p. 460). Under the margin condition with exponent
`κ>0`, the excess-risk rate is `n^[-(κ+1)/(κ+2)]`. The model can be uncountable,
and the estimator can depend on the data. Its classifier belongs to `θ '' T`, `T⊆[a,b]`.
The result uses the square-root rate `powerClassificationRate κ 1`. -/
theorem classification_rate_nested {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (θ : ℝ → X → Bool)
    (hm : ∀ t, Measurable (θ t)) {a b : ℝ}
    (hmono : ∀ x, MonotoneOn (fun t => classifierIndicator (θ t) x) (Icc a b))
    {T : Set ℝ} (hTbox : T ⊆ Icc a b) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hBayes : θ t₀ = bayesClassifier κ) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ θ '' T)
    {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          powerClassificationRate kap 1 n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          powerClassificationRate kap 1 n := by
  let S := θ '' T
  have hSm : ∀ η ∈ S, Measurable η := by
    rintro _ ⟨t, _, rfl⟩
    exact hm t
  have hθ0 : bayesClassifier κ ∈ S := ⟨t₀, ht₀, hBayes⟩
  let γ : ℝ := kap / (kap + 1)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by linarith)]; linarith
  let cK : ℝ := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap)
  have hcK : 0 < cK := by dsimp [cK]; positivity
  let ρ : ℝ → ℝ := fun t => Real.sqrt (2 * (cK * t ^ 2) ^ γ)
  let r1 := ρ 1
  have hr1 : 0 < r1 := by dsimp [r1, ρ]; positivity
  let K := thresholdLocalEntropyConstant
  have hK : 0 < K := thresholdLocalEntropyConstant_pos
  let δ := powerClassificationRate kap 1
  have hδpos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hδ1 : ∀ n : ℕ, 1 ≤ n → δ n ≤ 1 := fun n hn =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by change 0 ≤ 2 * (2 - γ * 1); nlinarith))
  refine classification_rate_l2Bracketing_bayes μ κ hZ hind hlaw S hSm hθ0
    θh hθh
    hC hkap hT δ (fun _ t => K * ρ t) (fun _ _ => by positivity)
    (β := γ) (C₀ := K * r1) (by linarith) (by linarith) (by positivity)
    ?_ ?_ ?_ ((eventually_ge_atTop 1).mono hδpos) ((eventually_ge_atTop 1).mono hδ1) hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have ht0 : 0 < t := (hδpos n hn).trans ht
    let E : ℝ → ℝ := fun s => ∫ z, zeroOneLoss (θ s) z ∂(μ ⊗ₘ κ) -
      ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)
    let I := {s | s ∈ T ∧ Real.sqrt (E s) < t}
    have hI : I ⊆ Icc a b := fun s hs => hTbox hs.1
    have hIne : I.Nonempty := by
      refine ⟨t₀, ht₀, ?_⟩
      simpa [E, hBayes] using ht0
    let v := ρ t / Real.sqrt 2
    have hv : 0 < v := by dsimp [v, ρ]; positivity
    have hvSq : v ^ 2 = (cK * t ^ 2) ^ γ := by
      dsimp [v, ρ]
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      ring
    have hdis : ∀ s ∈ I, μ.real {x | θ s x ≠ bayesClassifier κ x} ≤ v ^ 2 := by
      intro s hs
      have hE0 : 0 ≤ E s :=
        sub_nonneg.2 (integral_zeroOneLoss_bayesClassifier_le μ κ (hm s))
      have hEd : E s ≤ t ^ 2 := by
        have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (E s)) hs.2.le 2
        rwa [Real.sq_sqrt hE0] at hh
      rw [hvSq]
      exact (disagreement_le_rpow_excess μ κ (hm s) hC hkap hT).trans
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hEd hcK.le) hγ0.le)
    have hJ := l2BracketingIntegral_local_nested_classifier_le hm hmono hI hIne hv
      (bayesClassifier κ) hdis
    have he : classifierIndicator '' {η | η ∈ S ∧
        Real.sqrt (∫ z, zeroOneLoss η z ∂(μ ⊗ₘ κ) -
          ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < t} =
        classifierIndicator '' (θ '' I) := by
      ext f
      constructor
      · rintro ⟨η, ⟨⟨s, hs, rfl⟩, hd⟩, rfl⟩
        exact ⟨θ s, ⟨s, ⟨hs, hd⟩, rfl⟩, rfl⟩
      · rintro ⟨η, ⟨s, ⟨hs, hd⟩, rfl⟩, rfl⟩
        exact ⟨θ s, ⟨⟨s, hs, rfl⟩, hd⟩, rfl⟩
    rw [he]
    calc ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ v _
        ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (K * v) := by
          gcongr
      _ = ENNReal.ofReal (K * ρ t) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        dsimp [v]
        field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn u hu
    have hscale : ρ (u * δ n) = u ^ γ * ρ (δ n) :=
      sqrt_two_mul_rpow_scale hcK.le (by linarith)
    rw [hscale]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_assoc (K * r1), sqrt_mul_powerRate_one_sq hkap hn]
    have hρ : ρ (δ n) = δ n ^ γ * r1 := by
      simpa [ρ, r1] using sqrt_two_mul_rpow_scale (γ := γ) (δ := 1) hcK.le (hδpos n hn)
    rw [hρ]
    change K * (δ n ^ γ * r1) ≤ (K * r1) * δ n ^ γ
    exact le_of_eq (by ring)

end EmpiricalProcess.RateApplications
