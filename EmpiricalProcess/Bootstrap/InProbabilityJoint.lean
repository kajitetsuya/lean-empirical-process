/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.AlmostSureOuter
import EmpiricalProcess.Statistics.DeltaMethodRateMeasurable

/-!
# The Efron bootstrap in outer probability on the product space

van der Vaart and Wellner (2023), Theorem 3.7.2 (iii) (p. 494) and its consequence in outer
probability, the mode of Theorem 3.7.1 (iii) (p. 494; §1.13, p. 76).

The product-space form of conditional weak convergence in outer probability,
`ProdCondWeakConvOuterProb`, has two clauses: `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − E h(G)| →P* 0`, and
the **unconditional asymptotic measurability** of `Ĝₙ` as a map of the data and the bootstrap
indices jointly on `Ω × (Fin n → Fin n)`: `E* f(Ĝₙ) − E_* f(Ĝₙ) → 0` for every bounded
continuous `f` on `ℓ^∞(𝓕)`. The first clause is `bootstrap_condWeakConvOuterProb`
(`Weak/ConditionalWeakConvergence.lean`).

## Main results

* `prodCondWeakConvOuterProb_bootProcLInf`: both clauses, under the hypotheses of
  `prodCondWeakConvOuterAS_bootProcLInf` (`Bootstrap/AlmostSureOuter.lean`, the almost sure
  Theorem 3.7.2 (iii)), and `asymptoticallyMeasurable_bootProcLInf` for the second clause
  alone.
* `exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf`: the same for Donsker classes,
  with the limit constructed.
* `exists_prodCondWeakConvOuterProb_bootProcLInf_ratHalfLine`: non-vacuity, for the rational
  half-line indicators under any law on `ℝ`.

## Proof

The almost sure mode of Theorem 3.7.2 (iii) (`ProdCondWeakConvOuterAS`) implies the
outer-probability mode jointly (`ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`,
`Statistics/DeltaMethodRateMeasurable.lean`), given measurable sections, which hold here
because the index space `Fin n → Fin n` is finite and discrete.

## Relation to the book

The book derives the in-probability Theorem 3.7.1 (iii) under the Donsker property alone,
through a coupling with the Poissonized multiplier process `Ŷₙ` and the conditional multiplier
central limit theorems (Theorems 2.9.6, 2.9.7); here the second
clause is obtained under the hypotheses of the almost sure Theorem 3.7.2 (square-integrable
envelope and pointwise measurability, as recorded at `prodCondWeakConvOuterAS_bootProcLInf`).
Both clauses of Theorem 3.7.1 (iii) without the square-integrable envelope (an integrable
envelope and square-integrable members instead, still with pointwise measurability) are in
`Bootstrap/DonskerOnly.lean` (`prodCondWeakConvOuterProb_bootProcLInf_of_integrable`,
`IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The uniform law on the index maps `Fin n → Fin n` is a probability measure. -/
theorem isProbabilityMeasure_unifLaw_indexMap (n : ℕ) :
    IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → (Fin n → Fin n))) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
/-- The sections `I ↦ Ĝₙ(ω, I)` of the bootstrap process are measurable (the index space is
finite and discrete). -/
theorem aemeasurable_bootProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (n : ℕ) (ω : Ω) :
    AEMeasurable (fun I => bootProcLInf hG (fun i : Fin n => X i ω) I)
      (unifLaw (id : (Fin n → Fin n) → _)) :=
  (measurable_of_countable _).aemeasurable

/-- **The Efron bootstrap in outer probability on the product space** (Theorem 3.7.2 (iii),
p. 494, in the outer-probability mode of Theorem 3.7.1 (iii)): under the hypotheses of
`prodCondWeakConvOuterAS_bootProcLInf`, `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − E h(G)| →P* 0` and `Ĝₙ` is
asymptotically measurable as a map of the data and the bootstrap indices jointly. -/
theorem prodCondWeakConvOuterProb_bootProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ProdCondWeakConvOuterProb μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν :=
  ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb
    (Eventually.of_forall fun n ω => aemeasurable_bootProcLInf hG n ω)
    (prodCondWeakConvOuterAS_bootProcLInf hX hind hid hpm hG2 hG hnet hrad hνm hνc)

/-- **Unconditional asymptotic measurability of the Efron bootstrap process** (the second
clause of Theorem 3.7.1 (iii), p. 494, in the product-space form of §1.13): under the hypotheses
of `prodCondWeakConvOuterAS_bootProcLInf`, `E* f(Ĝₙ) − E_* f(Ĝₙ) → 0` for every bounded
continuous `f`, with outer and inner expectations over the data and the bootstrap indices
jointly. -/
theorem asymptoticallyMeasurable_bootProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    AsymptoticallyMeasurable (Ω := fun n => Ω × (Fin n → Fin n))
      (fun n => μ.prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => X i p.1) p.2) atTop :=
  (prodCondWeakConvOuterProb_bootProcLInf hX hind hid hpm hG2 hG hnet hrad hνm hνc).2

/-- `prodCondWeakConvOuterProb_bootProcLInf` for Donsker classes with a given limit `ν` (the
companion of `bootstrap_condWeakConvOuterProb_of_donsker`): the Rademacher condition `hrad` is
derived from the asymptotic `L₂(P)`-equicontinuity `haec`
(`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). -/
theorem prodCondWeakConvOuterProb_bootProcLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ProdCondWeakConvOuterProb μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν :=
  prodCondWeakConvOuterProb_bootProcLInf hX hind hid hpm hG2 hG hnet
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec) hνm hνc

/-- **Theorem 3.7.2 (iii) in outer probability, for Donsker classes, with the limit
constructed** (p. 494): under the hypotheses of
`exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf`, the empirical process converges
weakly to a tight Borel law `ν` on `ℓ^∞(𝓕)`, and the Efron bootstrap process satisfies
`ProdCondWeakConvOuterProb` with limit `ν`, including unconditional asymptotic measurability on
the product space. -/
theorem exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν := by
  obtain ⟨ν, hν, htight, hw, has⟩ := exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf
    hX hind hid hpm hG2 hG hnet haec
  have : IsProbabilityMeasure ν := hν
  exact ⟨ν, hν, htight, hw, ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb
    (Eventually.of_forall fun n ω => aemeasurable_bootProcLInf hG n ω) has⟩

/-- **Non-vacuity**: for every law `P` on `ℝ`, the Efron bootstrap process of the rational
half-line indicators on the canonical space satisfies `ProdCondWeakConvOuterProb` with limit
the law `ν` of the `P`-Brownian bridge; in particular it is asymptotically measurable on the
product of the data and index spaces. -/
theorem exists_prodCondWeakConvOuterProb_bootProcLInf_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf ratHalfLineClass_le_one
          (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨ν, hν, -, -, has⟩ := exists_prodCondWeakConvOuterAS_bootProcLInf_ratHalfLine P
  have : IsProbabilityMeasure ν := hν
  exact ⟨ν, hν, ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb
    (Eventually.of_forall fun n ω => (measurable_of_countable _).aemeasurable) has⟩

end EmpiricalProcess
