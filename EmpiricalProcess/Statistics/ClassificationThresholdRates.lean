/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationThresholdLocal
import EmpiricalProcess.Statistics.ClassificationVC

/-!
# Threshold classification rates

The one-dimensional threshold specialization of Example 3.4.25 of van der Vaart
and Wellner (2023), p. 460. Localized entropy of nested classifiers gives the
finite-margin rate and the bounded-away-margin endpoint. The input measure may
have atoms, and the model can contain an uncountable collection of thresholds.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MEstimators SievedMEstimators SupportVectorMachines
open scoped ENNReal

private theorem excess_ge_of_ae_gap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {c : ℝ} (hgap : ∀ᵐ x ∂μ, c ≤ |2 * condProb κ x - 1|) {θ : X → Bool}
    (hθ : Measurable θ) :
    c * μ.real {x | θ x ≠ bayesClassifier κ x} ≤
      ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_zeroOneLoss_sub_bayesClassifier μ κ hθ]
  calc c * μ.real {x | θ x ≠ bayesClassifier κ x}
      = ∫ x in {x | θ x ≠ bayesClassifier κ x}, c ∂μ := by
          rw [setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono_ae (integrable_const c) (integrable_bayesMargin μ κ).integrableOn
      (ae_restrict_of_ae hgap)

private theorem sqrt_mul_boundedAwayRate_one_sq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * boundedAwayClassificationRate 1 n ^ 2 = boundedAwayClassificationRate 1 n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold boundedAwayClassificationRate
  norm_num
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  norm_num

/-- **The bounded-away-margin endpoint for nested classifiers** (Example 3.4.25,
p. 460, for thresholds). A positive almost-sure gap gives excess-risk rate `n⁻¹`.
The displayed normalization is the square-root excess-risk rate `n^(-1/2)`. -/
theorem classification_rate_nested_boundedAway {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (θ : ℝ → X → Bool)
    (hm : ∀ t, Measurable (θ t)) {a b : ℝ}
    (hmono : ∀ x, MonotoneOn (fun t => classifierIndicator (θ t) x) (Icc a b))
    {T : Set ℝ} (hTbox : T ⊆ Icc a b) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hBayes : θ t₀ = bayesClassifier κ) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ θ '' T) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ᵐ x ∂μ, c ≤ |2 * condProb κ x - 1|)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          boundedAwayClassificationRate 1 n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          boundedAwayClassificationRate 1 n := by
  let P := μ ⊗ₘ κ
  have hfst : P.map Prod.fst = μ := Measure.fst_compProd μ κ
  let S := θ '' T
  have hSm : ∀ η ∈ S, Measurable η := by
    rintro _ ⟨t, _, rfl⟩
    exact hm t
  have hθ0 : bayesClassifier κ ∈ S := ⟨t₀, ht₀, hBayes⟩
  let E : (X → Bool) → ℝ := fun η =>
    ∫ z, zeroOneLoss η z ∂P - ∫ z, zeroOneLoss (bayesClassifier κ) z ∂P
  have hE0 : ∀ η ∈ S, 0 ≤ E η := fun η hη =>
    sub_nonneg.2 (integral_zeroOneLoss_bayesClassifier_le μ κ (hSm η hη))
  let K : ℝ := Real.sqrt (2 / c) + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (2 / c)]
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKsq : 2 / c ≤ K ^ 2 := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 / c)
    dsimp [K]
    nlinarith [Real.sqrt_nonneg (2 / c)]
  let A := thresholdLocalEntropyConstant * K
  have hA : 0 < A := mul_pos thresholdLocalEntropyConstant_pos hK0
  let δ := boundedAwayClassificationRate 1
  have hδpos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hint : ∀ η ∈ S, Integrable (fun z => -zeroOneLoss η z) P := fun η hη =>
    (integrable_zeroOneLoss P (hSm η hη)).neg
  refine boundedOuterProb_sieve_rate_bracketing hZ hind hlaw
    (fun _ η z => -zeroOneLoss η z) (fun _ => S)
    (fun _ => bayesClassifier κ) (fun _ => bayesClassifier κ)
    (Eventually.of_forall fun _ => ⟨hint, hint _ hθ0⟩) θh hθh
    (fun _ η => Real.sqrt (E η)) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ => -1) δ (fun _ t => A * max 0 t) (fun _ _ => by positivity)
    (β := 1) (K_B := K) (C₀ := A) (by norm_num) hK hA.le ?_ ?_ ?_ ?_
    (Eventually.of_forall fun _ => hθ0) ((eventually_ge_atTop 1).mono hδpos) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n η hη => ⟨?_, ?_⟩
    · exact ((measurable_zeroOneLoss (hSm η hη)).neg).sub
        (measurable_zeroOneLoss (hSm _ hθ0)).neg
    · have hBern := bernsteinFun_zeroOneLoss_le P (hSm η hη) (hSm _ hθ0)
      rw [hfst] at hBern
      have hE := excess_ge_of_ae_gap μ κ hgap (hSm η hη)
      have hEη := hE0 η hη
      have hd : μ.real {x | η x ≠ bayesClassifier κ x} ≤ E η / c :=
        (le_div_iff₀ hc).2 (by simpa [E, P, mul_comm] using hE)
      refine hBern.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmul : 2 * μ.real {x | η x ≠ bayesClassifier κ x} ≤ (2 / c) * E η := by
        calc 2 * μ.real {x | η x ≠ bayesClassifier κ x} ≤ 2 * (E η / c) := by linarith
          _ = (2 / c) * E η := by ring
      calc Real.sqrt (2 * μ.real {x | η x ≠ bayesClassifier κ x})
          ≤ Real.sqrt ((2 / c) * E η) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt (2 / c) * Real.sqrt (E η) := Real.sqrt_mul (by positivity) _
        _ ≤ K * Real.sqrt (E η) := by dsimp [K]; nlinarith [Real.sqrt_nonneg (E η)]
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have ht0 : 0 < t := (hδpos n hn).trans ht
    simp only [max_eq_right ht0.le]
    let I := {s | s ∈ T ∧ Real.sqrt (E (θ s)) < t}
    have hI : I ⊆ Icc a b := fun s hs => hTbox hs.1
    have hIne : I.Nonempty := by
      refine ⟨t₀, ht₀, ?_⟩
      simpa [E, hBayes] using ht0
    let v := K * t / Real.sqrt 2
    have hv : 0 < v := by dsimp [v]; positivity
    have hvSq : v ^ 2 = K ^ 2 * t ^ 2 / 2 := by
      dsimp [v]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hdis : ∀ s ∈ I, μ.real {x | θ s x ≠ bayesClassifier κ x} ≤ v ^ 2 := by
      intro s hs
      have hEs := hE0 (θ s) ⟨s, hs.1, rfl⟩
      have hEd : E (θ s) ≤ t ^ 2 := by
        have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (E (θ s))) hs.2.le 2
        rwa [Real.sq_sqrt hEs] at hh
      have hE := excess_ge_of_ae_gap μ κ hgap (hm s)
      have hd : μ.real {x | θ s x ≠ bayesClassifier κ x} ≤ E (θ s) / c :=
        (le_div_iff₀ hc).2 (by simpa [E, P, mul_comm] using hE)
      rw [hvSq]
      calc μ.real {x | θ s x ≠ bayesClassifier κ x} ≤ E (θ s) / c := hd
        _ ≤ t ^ 2 / c := div_le_div_of_nonneg_right hEd hc.le
        _ ≤ K ^ 2 * t ^ 2 / 2 := by
          have hh := mul_le_mul_of_nonneg_right hKsq (sq_nonneg t)
          calc t ^ 2 / c = ((2 / c) * t ^ 2) / 2 := by ring
            _ ≤ _ := div_le_div_of_nonneg_right hh (by norm_num)
    have hJ := l2BracketingIntegral_local_nested_classifier_le hm hmono hI hIne hv
      (bayesClassifier κ) hdis
    let U := {η | η ∈ S ∧ Real.sqrt (E η) < t}
    have he : classifierIndicator '' U = classifierIndicator '' (θ '' I) := by
      ext f
      constructor
      · rintro ⟨η, ⟨⟨s, hs, rfl⟩, hd⟩, rfl⟩
        exact ⟨θ s, ⟨s, ⟨hs, hd⟩, rfl⟩, rfl⟩
      · rintro ⟨η, ⟨s, ⟨hs, hd⟩, rfl⟩, rfl⟩
        exact ⟨θ s, ⟨⟨s, hs, rfl⟩, hd⟩, rfl⟩
    have hconv := bBracketingIntegral_lossDiff_le P (hSm _ hθ0) U v
    have hrv : Real.sqrt 2 * v = K * t := by dsimp [v]; field_simp
    rw [hrv, hfst, he] at hconv
    calc bBracketingIntegral P (K * t) _
        ≤ ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ v _ := hconv
      _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (thresholdLocalEntropyConstant * v) := by
            gcongr
      _ = ENNReal.ofReal (A * t) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        dsimp [A, v]
        field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn u hu
    simp only [max_eq_right (hδpos n hn).le,
      max_eq_right (mul_pos (by linarith : 0 < u) (hδpos n hn)).le, Real.rpow_one]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_right (hδpos n hn).le, mul_assoc A, sqrt_mul_boundedAwayRate_one_sq hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [hδpos n hn]
  · exact Eventually.of_forall fun n η hη _ => by
      rw [Real.sq_sqrt (hE0 η hη), integral_neg, integral_neg]
      dsimp [E]
      linarith
  · exact Eventually.of_forall fun n => by simp only [sub_self]; positivity
  · refine hnear.of_abs_le_mul zero_le_one fun n ω => le_of_eq ?_
    rw [one_mul]
    congr 3
    simp only [Finset.sum_neg_distrib]
    ring

/-- Strict lower-threshold classifier, the strict-subgraph convention of the book. -/
noncomputable def realThresholdClassifier (t x : ℝ) : Bool := decide (x < t)

/-- All lower-threshold classifiers whose parameters lie in `[a,b]`. -/
noncomputable def realThresholdClass (a b : ℝ) : Set (ℝ → Bool) := realThresholdClassifier '' Icc a b

theorem realThresholdClass_nonempty {a b : ℝ} (hab : a ≤ b) :
    (realThresholdClass a b).Nonempty :=
  ⟨realThresholdClassifier a, a, ⟨le_rfl, hab⟩, rfl⟩

theorem measurable_realThresholdClassifier (t : ℝ) : Measurable (realThresholdClassifier t) := by
  apply measurable_to_bool
  have he : realThresholdClassifier t ⁻¹' {true} = Iio t := by
    ext x
    simp [realThresholdClassifier]
  rw [he]
  exact measurableSet_Iio

private theorem monotone_realThresholdClassifier (x : ℝ) :
    Monotone (fun t => classifierIndicator (realThresholdClassifier t) x) := by
  intro s t hst
  by_cases hxs : x < s
  · have hxt : x < t := hxs.trans_le hst
    simp [classifierIndicator, realThresholdClassifier, hxs, hxt]
  · by_cases hxt : x < t <;> simp [classifierIndicator, realThresholdClassifier, hxs, hxt]

/-- A smooth boundary on the zero-dimensional domain gives a threshold. The
zeroth derivative bound places its parameter in the unit interval `[-1,1]`. -/
theorem holderBall_zero_boundary_threshold {m : ℕ} {α L : ℝ}
    {f : (Fin 0 → ℝ) → ℝ} (hf : f ∈ holderBall univ m α 1 L) :
    realThresholdClassifier (f 0) ∈ realThresholdClass (-1) 1 := by
  have hb := hf.2.1 0 (Nat.zero_le m) (fun i : Fin 0 => Fin.elim0 i) 0 (mem_univ _)
  simp only [iteratedPartial, iteratedFDeriv_zero_apply] at hb
  exact ⟨f 0, abs_le.1 hb, rfl⟩

/-- Exact indicator representation of a zero-dimensional strict subgraph. -/
theorem subgraph_zero_boundary_eq_threshold (f : (Fin 0 → ℝ) → ℝ) (x : ℝ) :
    subgraphInd f ((0 : Fin 0 → ℝ), x) = classifierIndicator (realThresholdClassifier (f 0)) x := by
  simp [subgraphInd, classifierIndicator, realThresholdClassifier, Set.indicator]

/-- Every nonempty finite intersection of thresholds in `[a,b]` is another
threshold in `[a,b]`, with parameter equal to the minimum component parameter. -/
theorem realThreshold_finiteIntersection {a b : ℝ} (k : ℕ) (t : Fin (k + 1) → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) :
    ∃ s ∈ Icc a b, ∀ x : ℝ, realThresholdClassifier s x = decide (∀ i, x < t i) := by
  let s := Finset.univ.inf' Finset.univ_nonempty t
  have hs : s ∈ Icc a b :=
    ⟨Finset.le_inf' _ _ (fun i _ => (ht i).1),
      (Finset.inf'_le t (Finset.mem_univ (0 : Fin (k + 1)))).trans (ht 0).2⟩
  refine ⟨s, hs, fun x => ?_⟩
  simp [realThresholdClassifier, s, Finset.lt_inf'_iff]

/-- **Example 3.4.25 in input dimension one, finite margin exponent** (p. 460).
Thresholds on any bounded parameter interval have excess-risk rate
`n^[-(κ+1)/(κ+2)]`. This also covers their nonempty finite intersections. -/
theorem classification_rate_realThreshold {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ : Kernel ℝ Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → ℝ × Bool}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hBayes : realThresholdClassifier t₀ = bayesClassifier κ)
    (θh : ℕ → Ω → ℝ → Bool) (hθh : ∀ n ω, θh n ω ∈ realThresholdClass a b)
    {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          powerClassificationRate kap 1 n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          powerClassificationRate kap 1 n :=
  classification_rate_nested μ κ hZ hind hlaw realThresholdClassifier
    measurable_realThresholdClassifier
    (fun x => (monotone_realThresholdClassifier x).monotoneOn (Icc a b))
    subset_rfl ht₀ hBayes θh hθh hC hkap hT hnear

/-- **Example 3.4.25 in input dimension one, bounded-away-margin endpoint**
(p. 460). The excess-risk rate is `n⁻¹`, with a positive almost-sure margin gap. -/
theorem classification_rate_realThreshold_boundedAway {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ : Kernel ℝ Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → ℝ × Bool}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hBayes : realThresholdClassifier t₀ = bayesClassifier κ)
    (θh : ℕ → Ω → ℝ → Bool) (hθh : ∀ n ω, θh n ω ∈ realThresholdClass a b)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ᵐ x ∂μ, c ≤ |2 * condProb κ x - 1|)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          boundedAwayClassificationRate 1 n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          boundedAwayClassificationRate 1 n :=
  classification_rate_nested_boundedAway μ κ hZ hind hlaw realThresholdClassifier
    measurable_realThresholdClassifier
    (fun x => (monotone_realThresholdClassifier x).monotoneOn (Icc a b))
    subset_rfl ht₀ hBayes θh hθh hc hgap hnear

end EmpiricalProcess.RateApplications
