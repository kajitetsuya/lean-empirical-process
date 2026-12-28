/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrap
import EmpiricalProcess.Statistics.RankCLT

/-!
# The exchangeable bootstrap without assumed steps

van der Vaart and Wellner (2023), §3.7.2 (pp. 500–503). The library proves Lemma 3.7.15 and
Theorem 3.7.13 (first assertion) given the rank central limit theorem (`RankCLT`,
Proposition A.5.3, p. 627), for instance as `tendsto_measure_dBL_exchCondLaw`; `RankCLT` is
proved as `rankCLT`.
This file states the resulting unconditional versions. Each statement is that of the theorem
of the same name without the suffix `_unconditional`, with the hypothesis `RankCLT` removed;
the deviations from the book are those stated there.

## Main results

* `tendsto_rankCharFun_unconditional`, `tendsto_integral_exp_exchangeable_unconditional`:
  **Lemma 3.7.15** (p. 503), in characteristic-function form.
* `ae_tendsto_dBL_exchMeanLaw_unconditional`,
  `tendsto_measure_dBL_map_coordVec_exchCondLaw_unconditional`: conditional convergence of the
  marginals (proof of Theorem 3.7.13, p. 502).
* `tendsto_measure_dBL_exchCondLaw_unconditional`: **Theorem 3.7.13, first assertion**
  (p. 501).
* `exists_weakConv_and_tendsto_measure_dBL_exchCondLaw_unconditional`,
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional`: Theorem 3.7.13 for
  Donsker classes, with the limit constructed.
* `exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine_unconditional`: **Example 3.7.14**
  (p. 502), the bootstrap without replacement and, with `k n = n − h n`, `h n → ∞`, the
  delete-`hₙ` jackknife, for the rational
  half-line indicators and every law on `ℝ`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal RealInnerProductSpace

/-- **Lemma 3.7.15 for fixed weights along a sequence** (proof of Lemma 3.7.15, p. 503),
unconditional: `tendsto_rankCharFun` with the rank central limit theorem supplied by
`rankCLT`. -/
theorem tendsto_rankCharFun_unconditional {a : ∀ n : ℕ, Fin n → ℝ} {α β : ℝ}
    (ha1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 α))
    (ha2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i ^ 2) atTop (𝓝 β))
    (haUI : UnifSqIntegrable a) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : ∀ k, Fin (m k) → ℝ) (hb0 : ∀ k, ∑ i, b k i = 0) {τ2 : ℝ}
    (hb2 : Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i, b k i ^ 2) atTop (𝓝 τ2))
    (hbmax : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, b k i ^ 2 ≤ ε * m k) :
    Tendsto (fun k => rankCharFun (a (m k)) (b k) (√(m k : ℝ))⁻¹) atTop
      (𝓝 (Real.exp (-((β - α ^ 2) * τ2 / 2)) : ℂ)) :=
  tendsto_rankCharFun rankCLT ha1 ha2 haUI hm b hb0 hb2 hbmax

/-- **Lemma 3.7.15** (p. 503), in characteristic-function form, unconditional:
`tendsto_integral_exp_exchangeable` with the rank central limit theorem supplied by
`rankCLT`. For scores with `n⁻¹ ∑ aₙᵢ → α`, `n⁻¹ ∑ aₙᵢ² → β`, uniformly square integrable, and
exchangeable weights with `n⁻¹ ∑ ξₙᵢ² → τ²` and `n⁻¹ maxᵢ ξₙᵢ² → 0` in probability,
`n^{-1/2} ∑ᵢ aₙᵢ ξₙᵢ ⇝ N(0, (β − α²) τ²)`. -/
theorem tendsto_integral_exp_exchangeable_unconditional {a : ∀ n : ℕ, Fin n → ℝ} {α β : ℝ}
    (ha1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 α))
    (ha2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i ^ 2) atTop (𝓝 β))
    (haUI : UnifSqIntegrable a) (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ w, exp ((((√(n : ℝ))⁻¹ * ∑ i, a n i * centeredWeights w i : ℝ) : ℂ)
      * I) ∂Q n) atTop (𝓝 (Real.exp (-((β - α ^ 2) * τ2 / 2)) : ℂ)) :=
  tendsto_integral_exp_exchangeable rankCLT ha1 ha2 haUI Q hQ hW2 hWmax

section Marginal

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The conditional central limit theorem for exchangeable weights, almost surely in the
data** (proof of Theorem 3.7.13, p. 502, first paragraph), unconditional:
`ae_tendsto_dBL_exchMeanLaw` with the rank central limit theorem supplied by `rankCLT`. -/
theorem ae_tendsto_dBL_exchMeanLaw_unconditional (Y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (h2 : MemLp (Y 0) 2 μ) (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0)) (hτ : 0 ≤ τ2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => dBL (exchMeanLaw (Q n) (fun i : Fin n => Y i ω))
      (multivariateGaussian 0 (τ2 • covMatrix μ (Y 0)))) atTop (𝓝 0) :=
  ae_tendsto_dBL_exchMeanLaw rankCLT Y hY hind hid h2 Q hQ hW2 hWmax hτ

end Marginal

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Marginal convergence of the conditional exchangeable bootstrap in probability** (proof of
Theorem 3.7.13, p. 502, first paragraph), unconditional:
`tendsto_measure_dBL_map_coordVec_exchCondLaw` with the rank central limit theorem supplied by
`rankCLT`. -/
theorem tendsto_measure_dBL_map_coordVec_exchCondLaw_unconditional (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) = multivariateGaussian 0
      (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) :=
  tendsto_measure_dBL_map_coordVec_exchCondLaw rankCLT hX hind hid hP hFm hG2 hG φ Q hQ hW2
    hWmax hνm hε

/-- **Theorem 3.7.13, first assertion** (p. 501), unconditional:
`tendsto_measure_dBL_exchCondLaw` with the rank central limit theorem (Proposition A.5.3,
p. 627) supplied by `rankCLT`. The conditional law of the exchangeable bootstrap process
`Ĝₙ = n^{-1/2} ∑ᵢ (Wₙᵢ − W̄ₙ) δ_{Xᵢ}` converges to the law `ν` of `τ 𝔾` in the bounded
Lipschitz distance in outer probability. -/
theorem tendsto_measure_dBL_exchCondLaw_unconditional (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (exchCondLaw hG (Q n)
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0) :=
  tendsto_measure_dBL_exchCondLaw rankCLT hX hind hid hP hpm hG2 hG hnet hrad Q hQ hL hlay hmax
    hW2 hνm hνc

/-- **Theorem 3.7.13 for Donsker classes with the limit constructed** (p. 501),
unconditional: `exists_weakConv_and_tendsto_measure_dBL_exchCondLaw` with the rank central
limit theorem supplied by `rankCLT`. -/
theorem exists_weakConv_and_tendsto_measure_dBL_exchCondLaw_unconditional
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (exchCondLaw hG (Q n)
        (fun i : Fin n => X i ω)) (ν.map fun z => √τ2 • z)}) atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_exchCondLaw rankCLT hX hind hid hP hpm hG2 hG hnet
    haec Q hQ hL hlay hmax hW2

end Main

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 3.7.13 for `L₂`-Donsker classes** (p. 501) on the canonical space
`(𝒳^∞, P^∞)`, unconditional: `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw` with the
rank central limit theorem supplied by `rankCLT`. -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG (Q n)
        (fun i : Fin n => canonSample i ω)) (ν.map fun z => √τ2 • z)}) atTop (𝓝 0) :=
  IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw rankCLT hD hpm hG2 hG Q hQ hL hlay hmax
    hW2

/-- **Example 3.7.14** (p. 502), unconditional: for every law `P` on `ℝ`, the rational
half-line indicators and the without-replacement weights with subsample sizes `k n ≤ n`,
`k n → ∞`, `n − k n → ∞` (the bootstrap without replacement, and the delete-`h` jackknife
with `h n → ∞`, `n − h n → ∞`): the empirical process converges weakly to the
`P`-Brownian bridge law `ν`, and the conditional law of the weighted bootstrap process
converges to `ν` in the bounded Lipschitz distance in outer probability. This is
`exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine` with the rank central limit
theorem supplied by `rankCLT`. -/
theorem exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine_unconditional
    (P : Measure ℝ) [IsProbabilityMeasure P] {k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hk : Tendsto k atTop atTop) (hnk : Tendsto (fun n => n - k n) atTop atTop) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (permWeightLaw (withoutReplacementWeights n (k n))) (fun i : Fin n => canonSample i ω))
        ν}) atTop (𝓝 0) :=
  exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine rankCLT P hkn hk hnk

end Donsker

end EmpiricalProcess
