/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockBootstrapCases
import DependentEmpiricalProcess.MixingSmallOscillation

/-!
# The block bootstrap for VC classes and classes with uniform entropy

For a strictly stationary, absolutely regular sequence, the block bootstrap is consistent for every class whose Donsker theorem
is proved by chaining along the block length, under the same conditions. The blocks are arbitrary, as in
`IsBlockBootstrapConsistent`, with moving and nonoverlapping blocks as cases (`IsBlockBootstrapConsistent.moving`,
`IsBlockBootstrapConsistent.nonoverlapping`). Their number and length tend to infinity, and
neither is tied to the mixing rate. The condition on the starting points limits the number: for moving blocks it is at most of
the order of `n / ℓ n`.

* `exists_weakConv_and_isBlockBootstrapConsistent_of_hasUniformL1Entropy_of_bounded`,
  `exists_weakConv_and_isBlockBootstrapConsistent_of_hasUniformL1Entropy_of_memLp`: classes with uniform entropy in `L₁`,
  uniformly bounded or with an envelope in `L_p`, `p > 2`.
* `exists_weakConv_and_isBlockBootstrapConsistent_of_isVCSubgraph_of_bounded`,
  `exists_weakConv_and_isBlockBootstrapConsistent_of_isVCSubgraph`: **VC subgraph classes**.
* `exists_weakConv_and_isBlockBootstrapConsistent_of_isVCClass`: **VC classes of sets**.
* `exists_weakConv_and_isBlockBootstrapConsistent_of_bracketing_mixingMeasure`: brackets in `L₁` of the mixing measure.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)} {N : ℕ → ℕ}

/-- **A Donsker theorem with a consistent block bootstrap**, for a bounded class with small oscillation. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hosc : HasSmallOscillation μ X 𝓕) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => M) hfM ν := by
  have : Nonempty 𝓕 := hne.to_subtype
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hfM _ hne.some_mem (X 0 ω))
  exact exists_weakConv_and_isBlockBootstrapConsistent hX.isStronglyMixing hst hb
    (isUniformEnvelope_of_bounded measurable_const (fun _ => hM) (M := M) (fun _ => le_rfl) hM hX.rate_nonneg hb) hfm hfM hosc hB

/-- **A Donsker theorem with a consistent block bootstrap**, for a class with an envelope in `L_p`, `p > 2`, and small
oscillation. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_memLp (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s) (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0))) (hosc : HasSmallOscillation μ X 𝓕)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X hfF ν := by
  have : Nonempty 𝓕 := hne.to_subtype
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hp2 : 0 < 2 / (p - 2) := div_pos two_pos (by linarith)
  have hle : ∀ r ≤ s, Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * b k := fun r hr =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hX.rate_nonneg k)) (fun k =>
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr)
        (hX.rate_nonneg k)) hb
  obtain ⟨C, -, hC⟩ := exists_betaNorm_le_mul_eLpNorm (𝒳 := 𝒳) hp hX.rate_nonneg (hle _ hs.le)
  have h1 : betaNorm (μ.map (X 0)) b F ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFp.eLpNorm_ne_top) (hC _ F hF)
  exact exists_weakConv_and_isBlockBootstrapConsistent hX.isStronglyMixing hst (by simpa using hle 0 (by linarith))
    (isUniformEnvelope_of_betaNormSq_ne_top hF (fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x))
      fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])) hfm hfF hosc hB

/-- **Bounded classes with brackets in `L₁` of the mixing measure**, under absolute regularity with summable coefficients: the
Donsker theorem with a consistent block bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_bracketing_mixingMeasure [StandardBorelSpace 𝒳]
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hN : ∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 (mixingMeasure μ X))
      (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => M) hfM ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_bounded hX hst hb hne hfm hfM
    (hasSmallOscillation_of_bracketing_mixingMeasure hX hst hb hne hfm hfM hN hsum) hB

variable [StandardBorelSpace 𝒳]

/-- **Uniformly bounded classes with uniform entropy in `L₁`**, under absolute regularity with summable coefficients: the
Donsker theorem with a consistent block bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_hasUniformL1Entropy_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) (fun _ => M) N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => M) hfM ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_bounded hX hst hb hne h𝓕.1 hfM
    (hasSmallOscillation_of_hasUniformL1Entropy_of_bounded hX hst hb hne h𝓕 hfM hN hsum) hB

/-- **Classes with uniform entropy in `L₁` and an envelope in `L_p`, `p > 2`**, for absolutely regular sequences with
`∑ k, k ^ s b k < ∞` for some `s > 2 / (p - 2)`: the Donsker theorem with a consistent block bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_hasUniformL1Entropy_of_memLp (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0)))
    (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X hfF ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_memLp hX hst hp hs hb hne h𝓕.1 hF hfF hFp
    (hasSmallOscillation_of_hasUniformL1Entropy_of_memLp hX hst hp hs hb hne h𝓕 hF hfF hFp hN hsum) hB

/-- **Uniformly bounded VC subgraph classes**, under absolute regularity with summable coefficients: the Donsker theorem with a
consistent block bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_isVCSubgraph_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => M) hfM ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_bounded hX hst hb hne h𝓕.1 hfM
    (hasSmallOscillation_of_isVCSubgraph_of_bounded hX hst hb h𝓕 hV hfM) hB

/-- **VC subgraph classes with an envelope in `L_p`, `p > 2`**, for absolutely regular sequences with `∑ k, k ^ s b k < ∞` for
some `s > 2 / (p - 2)`: the Donsker theorem with a consistent block bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_isVCSubgraph (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕)
    (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0)))
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X hfF ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_memLp hX hst hp hs hb hne h𝓕.1 hF hfF hFp
    (hasSmallOscillation_of_isVCSubgraph hX hst hp hs hb hne h𝓕 hV hF hfF hFp) hB

/-- **VC classes of sets**, under absolute regularity with summable coefficients: the Donsker theorem with a consistent block
bootstrap. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_isVCClass (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) {𝒞 : Set (Set 𝒳)} (hne : 𝒞.Nonempty) (hV : IsVCClass 𝒞) (h𝓕 : IsPointwiseMeasurable (indicatorClass 𝒞))
    (hf1 : ∀ f ∈ indicatorClass 𝒞, ∀ x, |f x| ≤ 1) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) (indicatorClass 𝒞)) :
    ∃ ν : Measure (LInf (indicatorClass 𝒞)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (indicatorClass 𝒞)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → indicatorClass 𝒞), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : indicatorClass 𝒞 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => 1) hf1 ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_of_bounded hX hst hb (hne.image _) h𝓕.1 hf1
    (hasSmallOscillation_of_isVCClass hX hst hb hV h𝓕) hB

end DependentEmpiricalProcess
