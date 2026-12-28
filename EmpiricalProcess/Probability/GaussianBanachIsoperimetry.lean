/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianSeriesRepresentation
import EmpiricalProcess.Probability.Ehrhard
import Mathlib.MeasureTheory.Function.Egorov

/-!
# Ehrhard's inequality and the geometric Borell inequality for Gaussian measures on Banach spaces

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Proposition A.2.7 (p. 607) and Proposition A.2.13 (p. 612), for an arbitrary Gaussian
measure `μ` (Mathlib's `IsGaussian`) on a separable real Banach space `E`. Throughout `Φ` is the
distribution function of `N(0, 1)`.

`Probability/Ehrhard.lean` and `Probability/GeometricBorell.lean` prove both propositions for
Gaussian series `X = m + ∑ⱼ Zⱼ hⱼ`. The series representation of `μ`
(`Probability/GaussianSeriesRepresentation.lean`) removes that hypothesis here.

## Main results

* `exists_sigmaCompact_subset_of_ae_tendsto`: if `Y` is the almost sure limit of continuous maps
  `Fₙ` on a space whose finite measure `P` is inner regular for compact sets, then every Borel
  `T ⊆ Y⁻¹(C)` gives a σ-compact `S ⊆ C` with `(P ∘ Y⁻¹)(S) ≥ P(T)` (Egorov's theorem and inner
  regularity). This moves the conclusions from the coefficient space `ℝ^ℕ` to `E`.
* `exists_sigmaCompact_subset_add_of_isGaussian`: **Proposition A.2.7 (Ehrhard–Latała–Borell)**
  for every Gaussian `μ`: if `Φ(a) ≤ μ(A)` and `Φ(b) ≤ μ(B)` then `λA + (1 − λ)B` contains a
  σ-compact set of `μ`-measure at least `Φ(λa + (1 − λ)b)`.
* `exists_sigmaCompact_subset_add_smul_of_isGaussian`: **Proposition A.2.13 (geometric Borell)**
  for every Gaussian `μ`: if `Φ(a) ≤ μ(A)` and `ε > 0` then `A + ε𝔹₁` contains a σ-compact set
  of `μ`-measure at least `Φ(a + ε)`, where `𝔹₁` is the unit ball of the reproducing kernel
  Hilbert space of the series representation (`seriesUnitBall`).
* `exists_sigmaCompact_subset_add_smul_rkhsUnitBall`: the same with the intrinsic ball
  `rkhsUnitBall (centered μ)` of the reproducing kernel Hilbert space, which contains the series
  ball (`seriesUnitBall_subset_rkhsUnitBall`).
* `exists_measurableSet_subset_preimage_add_of_map_eq`,
  `exists_measurableSet_subset_preimage_add_smul_of_map_eq`,
  `exists_measurableSet_subset_preimage_add_smul_rkhsUnitBall_of_map_eq`: the same for a
  Gaussian random element `X` on any probability space (`P ∘ X⁻¹ = μ`), with no series
  hypothesis.
* Non-vacuity on `E = ℝ`, `μ = N(0, 1)`: `exists_sigmaCompact_subset_add_gaussianReal`,
  `exists_sigmaCompact_subset_add_smul_gaussianReal`,
  `exists_sigmaCompact_subset_add_smul_rkhsUnitBall_gaussianReal`.

## Deviations from the book

* **Measurability.** The book reads the left sides in the completion. Here the conclusion is a
  σ-compact subset (inner-measure form), which implies every such reading.
* **`Φ`-form.** As in `Ehrhard.lean` and `GeometricBorell.lean`: reals `a, b` with
  `Φ(a) ≤ μ(A)` replace `Φ⁻¹(μ(A))`, which also covers the book's conventions for `μ(A) ∈ {0, 1}`.
* **Mean.** Proposition A.2.13 is stated in the book for zero-mean `X`. Here the mean `m` is
  arbitrary and `𝔹₁` is the ball of the centered part `μ(· + m)`; for `m = 0` this is the book's
  statement (`centered_eq_self`).
* **The ball `𝔹₁`.** Two forms: `seriesUnitBall h`, the image of the open unit ball of `ℓ²` under
  the series map of the representation `h = seriesVec (centered μ)` as in `GeometricBorell.lean`,
  and the book's intrinsic ball `rkhsUnitBall (centered μ)`, which contains it. Only this
  containment is proved, not equality; it is the direction the lower bound needs.
-/

namespace EmpiricalProcess
namespace GaussianBanach

open MeasureTheory ProbabilityTheory Filter Set Topology GaussianSeries
open scoped ENNReal NNReal Pointwise

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-! ### From the coefficient space to the Banach space -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Pushing a Borel set forward along an almost sure limit of continuous maps.** Let `P` be a
finite measure on a topological space, inner regular for compact sets, `Fₙ` continuous maps into
a second-countable normed group `E`, and `Y` measurable with `Fₙ → Y` `P`-almost everywhere. If
`T` is Borel and `Y(T) ⊆ C`, then `C` contains a σ-compact set `S` with
`P(T) ≤ (P ∘ Y⁻¹)(S)`. Proof: Egorov's theorem makes `Y` continuous on `T` minus a small set,
inner regularity gives a compact subset, and its image under `Y` is compact. -/
theorem exists_sigmaCompact_subset_of_ae_tendsto {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [P.InnerRegularCompactLTTop] {F : ℕ → Ω → E}
    (hF : ∀ n, Continuous (F n)) {Y : Ω → E} (hY : Measurable Y)
    (hFY : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Y ω))) {T : Set Ω}
    (hT : MeasurableSet T) {C : Set E} (hTC : T ⊆ Y ⁻¹' C) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧ (⋃ k, K k) ⊆ C ∧
      P.real T ≤ (P.map Y).real (⋃ k, K k) := by
  have hk : ∀ k : ℕ, ∃ K, IsCompact K ∧ K ⊆ C ∧
      P.real T - 2 * (1 / ((k : ℝ) + 1)) ≤ (P.map Y).real K := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨t, htT, htm, hPt, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto
      (fun n => (hF n).stronglyMeasurable) hY.stronglyMeasurable hT (measure_ne_top P T)
      (hFY.mono fun ω hω _ => hω) (ENNReal.ofReal_pos.2 hε0)
    have hcont : ContinuousOn Y (T \ t) :=
      hunif.continuousOn (Frequently.of_forall fun n => (hF n).continuousOn)
    have hPt' : P.real t ≤ ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε0.le hPt
    have hdiff : P.real T - ε ≤ P.real (T \ t) := by
      have h2 : P.real T ≤ P.real (T \ t) + P.real t := by
        calc P.real T ≤ P.real ((T \ t) ∪ t) := measureReal_mono (by
                intro ω hω; by_cases h : ω ∈ t
                · exact Or.inr h
                · exact Or.inl ⟨hω, h⟩)
          _ ≤ P.real (T \ t) + P.real t := measureReal_union_le _ _
      linarith
    obtain ⟨K, hKsub, hKc, hKm⟩ := Ehrhard.exists_isCompact_subset_lt (hT.diff htm)
      (show P.real (T \ t) - ε < P.real (T \ t) by linarith)
    refine ⟨Y '' K, hKc.image_of_continuousOn (hcont.mono hKsub), ?_, ?_⟩
    · rintro _ ⟨ω, hω, rfl⟩
      exact hTC (hKsub hω).1
    · have hYK : MeasurableSet (Y '' K) :=
        (hKc.image_of_continuousOn (hcont.mono hKsub)).isClosed.measurableSet
      rw [map_measureReal_apply hY hYK]
      have : P.real K ≤ P.real (Y ⁻¹' (Y '' K)) :=
        measureReal_mono (subset_preimage_image Y K)
      linarith
  choose K hKc hKC hKm using hk
  refine ⟨K, hKc, iUnion_subset hKC, ?_⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < η / 2 by positivity)
  have h1 := hKm k
  have h2 : (P.map Y).real (K k) ≤ (P.map Y).real (⋃ k, K k) :=
    measureReal_mono (subset_iUnion K k)
  linarith

end Transfer

/-! ### Propositions A.2.7 and A.2.13 for Gaussian measures -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ]

/-- The series map `z ↦ m + ∑ⱼ zⱼ hⱼ` of the representation of `μ` (`m` the mean of `μ`,
`hⱼ = seriesVec (centered μ) j`). -/
noncomputable abbrev reprMap (z : ℕ → ℝ) : E :=
  ∫ y, y ∂μ + seriesLimit (seriesVec (centered μ)) z

omit [IsGaussian μ] in
/-- The representation map is measurable. -/
lemma measurable_reprMap : Measurable (reprMap μ) :=
  measurable_const.add (measurable_seriesLimit _)

/-- The series of the representation converges to `reprMap μ` almost surely. -/
lemma ae_tendsto_reprMap :
    ∀ᵐ z ∂GeometricBorell.gaussianSeq, Tendsto
      (fun n => ∫ y, y ∂μ + ∑ j ∈ Finset.range n, z j • seriesVec (centered μ) j) atTop
      (𝓝 (reprMap μ z)) := by
  have h := ae_tendsto_seriesVec_of_iIndepFun (integral_centered μ)
    (fun j => measurable_pi_apply j) map_coord_gaussianSeq iIndepFun_coord_gaussianSeq
  filter_upwards [h] with z hz
  exact hz.const_add _

/-- The centered series converges to its sum almost surely. -/
lemma ae_tendsto_seriesLimit_centered :
    ∀ᵐ z ∂GeometricBorell.gaussianSeq, Tendsto
      (fun n => ∑ j ∈ Finset.range n, z j • seriesVec (centered μ) j) atTop
      (𝓝 (seriesLimit (seriesVec (centered μ)) z)) :=
  ae_tendsto_seriesVec_of_iIndepFun (integral_centered μ)
    (fun j => measurable_pi_apply j) map_coord_gaussianSeq iIndepFun_coord_gaussianSeq

/-- The representation map has law `μ` under `N(0, 1)^ℕ`. -/
lemma map_reprMap : GeometricBorell.gaussianSeq.map (reprMap μ) = μ :=
  map_add_seriesLimit_seriesVec μ

/-- `P(reprMap μ ∈ A) = μ(A)` for Borel `A`. -/
lemma measureReal_preimage_reprMap {A : Set E} (hA : MeasurableSet A) :
    GeometricBorell.gaussianSeq.real (reprMap μ ⁻¹' A) = μ.real A := by
  rw [← map_measureReal_apply (measurable_reprMap μ) hA, map_reprMap]

/-- Transfer of a Borel `T ⊆ reprMap⁻¹(C)` to a σ-compact subset of `C`. -/
lemma exists_sigmaCompact_of_reprMap {T : Set (ℕ → ℝ)} (hT : MeasurableSet T) {C : Set E}
    (hTC : T ⊆ reprMap μ ⁻¹' C) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧ (⋃ k, K k) ⊆ C ∧
      GeometricBorell.gaussianSeq.real T ≤ μ.real (⋃ k, K k) := by
  have h := exists_sigmaCompact_subset_of_ae_tendsto
    (F := fun n (z : ℕ → ℝ) => ∫ y, y ∂μ + ∑ j ∈ Finset.range n, z j • seriesVec (centered μ) j)
    (fun n => continuous_const.add (GeometricBorell.continuous_partialSum _ n))
    (measurable_reprMap μ) (ae_tendsto_reprMap μ) hT hTC
  rwa [map_reprMap] at h

/-- **Proposition A.2.7 (Ehrhard–Latała–Borell inequality) for Gaussian measures on a separable
Banach space** (van der Vaart and Wellner (2023), p. 607). Let `μ` be a Gaussian measure (any
mean) on a separable real Banach space, `A, B` Borel, `0 < λ < 1`, and `a, b` reals with
`Φ(a) ≤ μ(A)` and `Φ(b) ≤ μ(B)`. Then `λA + (1 − λ)B` contains a σ-compact set `S` with
`μ(S) ≥ Φ(λa + (1 − λ)b)`; that is, `Φ⁻¹(μ_*(λA + (1 − λ)B)) ≥ λΦ⁻¹(μ(A)) + (1 − λ)Φ⁻¹(μ(B))`.
No series representation is assumed (it is proved in `GaussianSeriesRepresentation.lean`).
Non-vacuity: `exists_sigmaCompact_subset_add_gaussianReal`. -/
theorem exists_sigmaCompact_subset_add_of_isGaussian {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {a b : ℝ}
    (ha : Φ a ≤ μ.real A) (hb : Φ b ≤ μ.real B) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧ (⋃ k, K k) ⊆ lam • A + (1 - lam) • B ∧
      Φ (lam * a + (1 - lam) * b) ≤ μ.real (⋃ k, K k) := by
  obtain ⟨S, hSm, hSsub, hSμ⟩ := Ehrhard.exists_measurableSet_subset_preimage_add_of_add
    (fun j => measurable_pi_apply j) map_coord_gaussianSeq iIndepFun_coord_gaussianSeq
    (seriesVec (centered μ)) (∫ y, y ∂μ) (ae_tendsto_reprMap μ) hA hB hl0 hl1
    (by rwa [measureReal_preimage_reprMap μ hA]) (by rwa [measureReal_preimage_reprMap μ hB])
  obtain ⟨K, hKc, hKC, hKμ⟩ := exists_sigmaCompact_of_reprMap μ hSm hSsub
  exact ⟨K, hKc, hKC, hSμ.trans hKμ⟩

/-- **Proposition A.2.13 (geometric Borell inequality) for Gaussian measures on a separable
Banach space** (van der Vaart and Wellner (2023), p. 612). Let `μ` be a Gaussian measure with
mean `m` on a separable real Banach space, and let `𝔹₁ = seriesUnitBall h` be the unit ball of
the reproducing kernel Hilbert space of the series representation `h = seriesVec (centered μ)` of
the centered part. For every Borel `A`, real `a` with `Φ(a) ≤ μ(A)` and `ε > 0`, the set
`A + ε𝔹₁` contains a σ-compact set `S` with `μ(S) ≥ Φ(a + ε)`. For centered `μ`,
`centered μ = μ` (`centered_eq_self`), which is the book's statement. Non-vacuity:
`exists_sigmaCompact_subset_add_smul_gaussianReal`. -/
theorem exists_sigmaCompact_subset_add_smul_of_isGaussian {A : Set E} (hA : MeasurableSet A)
    {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ μ.real A) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ A + ε • GeometricBorell.seriesUnitBall (seriesVec (centered μ)) ∧
      Φ (a + ε) ≤ μ.real (⋃ k, K k) := by
  set m := ∫ y, y ∂μ
  set A' := (fun y => m + y) ⁻¹' A
  have hA' : MeasurableSet A' := (measurable_const.add measurable_id) hA
  have hpre : seriesLimit (seriesVec (centered μ)) ⁻¹' A' = reprMap μ ⁻¹' A := rfl
  obtain ⟨S, hSm, hSsub, hSμ⟩ := GeometricBorell.exists_measurableSet_subset_preimage_add_smul
    (fun j => measurable_pi_apply j) map_coord_gaussianSeq iIndepFun_coord_gaussianSeq
    (seriesVec (centered μ)) (ae_tendsto_seriesLimit_centered μ) hA' hε
    (by rwa [hpre, measureReal_preimage_reprMap μ hA])
  have hsub : S ⊆ reprMap μ ⁻¹'
      (A + ε • GeometricBorell.seriesUnitBall (seriesVec (centered μ))) := by
    intro z hz
    obtain ⟨a', ha', b', hb', he⟩ := hSsub hz
    refine ⟨m + a', ha', b', hb', ?_⟩
    change m + a' + b' = m + seriesLimit (seriesVec (centered μ)) z
    rw [add_assoc, ← he]
  obtain ⟨K, hKc, hKC, hKμ⟩ := exists_sigmaCompact_of_reprMap μ hSm hsub
  exact ⟨K, hKc, hKC, hSμ.trans hKμ⟩

/-- **Proposition A.2.7 for a Gaussian random element** (van der Vaart and Wellner (2023),
p. 607). If `X` is a measurable map on a probability space whose law `μ` is Gaussian on a
separable real Banach space, then for Borel `A, B`, `0 < λ < 1` and `Φ(a) ≤ P(X ∈ A)`,
`Φ(b) ≤ P(X ∈ B)`, the event `{X ∈ λA + (1 − λ)B}` contains a measurable set of probability at
least `Φ(λa + (1 − λ)b)`. This discharges the series hypothesis of
`Ehrhard.exists_measurableSet_subset_preimage_add`. -/
theorem exists_measurableSet_subset_preimage_add_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X) (hlaw : P.map X = μ)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {a b : ℝ} (ha : Φ a ≤ P.real (X ⁻¹' A)) (hb : Φ b ≤ P.real (X ⁻¹' B)) :
    ∃ S, MeasurableSet S ∧ S ⊆ X ⁻¹' (lam • A + (1 - lam) • B) ∧
      Φ (lam * a + (1 - lam) * b) ≤ P.real S := by
  rw [← map_measureReal_apply hX hA, hlaw] at ha
  rw [← map_measureReal_apply hX hB, hlaw] at hb
  obtain ⟨K, hKc, hKC, hKμ⟩ := exists_sigmaCompact_subset_add_of_isGaussian μ hA hB hl0 hl1 ha hb
  have hKm : MeasurableSet (⋃ k, K k) :=
    MeasurableSet.iUnion fun k => (hKc k).isClosed.measurableSet
  refine ⟨X ⁻¹' ⋃ k, K k, hX hKm, preimage_mono hKC, ?_⟩
  rwa [← map_measureReal_apply hX hKm, hlaw]

/-- **Proposition A.2.13 for a Gaussian random element** (van der Vaart and Wellner (2023),
p. 612). If `X` is a measurable map on a probability space whose law `μ` is Gaussian on a
separable real Banach space, then for Borel `A`, `ε > 0` and `Φ(a) ≤ P(X ∈ A)`, the event
`{X ∈ A + ε𝔹₁}` contains a measurable set of probability at least `Φ(a + ε)`, with
`𝔹₁ = seriesUnitBall (seriesVec (centered μ))`. This discharges the series hypothesis of
`GeometricBorell.exists_measurableSet_subset_preimage_add_smul`. -/
theorem exists_measurableSet_subset_preimage_add_smul_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X) (hlaw : P.map X = μ)
    {A : Set E} (hA : MeasurableSet A) {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ P.real (X ⁻¹' A)) :
    ∃ S, MeasurableSet S ∧
      S ⊆ X ⁻¹' (A + ε • GeometricBorell.seriesUnitBall (seriesVec (centered μ))) ∧
      Φ (a + ε) ≤ P.real S := by
  rw [← map_measureReal_apply hX hA, hlaw] at ha
  obtain ⟨K, hKc, hKC, hKμ⟩ := exists_sigmaCompact_subset_add_smul_of_isGaussian μ hA hε ha
  have hKm : MeasurableSet (⋃ k, K k) :=
    MeasurableSet.iUnion fun k => (hKc k).isClosed.measurableSet
  refine ⟨X ⁻¹' ⋃ k, K k, hX hKm, preimage_mono hKC, ?_⟩
  rwa [← map_measureReal_apply hX hKm, hlaw]

end Gaussian

/-! ### Non-vacuity -/

/-- `N(0, 1)((−∞, c]) = Φ(c)`. -/
lemma gaussianReal_real_Iic (c : ℝ) : (gaussianReal 0 1).real (Iic c) = Φ c :=
  (cdf_eq_real _ c).symm

/-- **Non-vacuity of Proposition A.2.7 for Gaussian measures.** On `E = ℝ` with `μ = N(0, 1)`,
`A = (−∞, 0]`, `B = (−∞, 2]` and `λ = 1/2`, the hypotheses hold with `a = 0`, `b = 2`, and the
conclusion is the sharp bound `μ(S) ≥ Φ(1)` for a σ-compact `S ⊆ ½A + ½B = (−∞, 1]`. -/
theorem exists_sigmaCompact_subset_add_gaussianReal :
    ∃ K : ℕ → Set ℝ, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ (1 / 2 : ℝ) • Iic (0 : ℝ) + (1 - 1 / 2 : ℝ) • Iic (2 : ℝ) ∧
      Φ 1 ≤ (gaussianReal 0 1).real (⋃ k, K k) := by
  have h := exists_sigmaCompact_subset_add_of_isGaussian (gaussianReal 0 1)
    (A := Iic (0 : ℝ)) (B := Iic (2 : ℝ)) measurableSet_Iic measurableSet_Iic (lam := 1 / 2)
    (by norm_num) (by norm_num) (a := 0) (b := 2) (gaussianReal_real_Iic 0).ge
    (gaussianReal_real_Iic 2).ge
  norm_num at h ⊢
  exact h

/-- **Non-vacuity of Proposition A.2.13 for Gaussian measures.** On `E = ℝ` with `μ = N(0, 1)`
and `A = (−∞, 0]`, the hypotheses hold with `a = 0`, and for every `ε > 0` the conclusion gives
`μ(S) ≥ Φ(ε) > 1/2` for a σ-compact `S ⊆ A + ε𝔹₁`. That `𝔹₁` is here `(−1, 1)`, so that
`A + ε𝔹₁ = (−∞, ε)` and the bound is sharp, is not proved. -/
theorem exists_sigmaCompact_subset_add_smul_gaussianReal {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ → Set ℝ, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ Iic 0 + ε • GeometricBorell.seriesUnitBall
        (seriesVec (centered (gaussianReal 0 1))) ∧
      Φ ε ≤ (gaussianReal 0 1).real (⋃ k, K k) := by
  have h := exists_sigmaCompact_subset_add_smul_of_isGaussian (gaussianReal 0 1)
    measurableSet_Iic hε (a := 0) (gaussianReal_real_Iic 0).ge
  simpa only [zero_add] using h

/-! ### Proposition A.2.13 with the intrinsic reproducing kernel Hilbert space ball -/

section RKHSBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ]

/-- **Proposition A.2.13 (geometric Borell inequality) with the reproducing kernel Hilbert space
ball** (van der Vaart and Wellner (2023), p. 612). Let `μ` be a Gaussian measure with mean `m`
on a separable real Banach space and `𝔹₁ = rkhsUnitBall (centered μ)` the open unit ball of the
reproducing kernel Hilbert space of the centered part `μ(· + m)`: the vectors `∫ f(x) x dμ₀(x)`
with `f` in the closure of `E*` in `L²(μ₀)`, `‖f‖ < 1`, `μ₀ = centered μ`. For every Borel `A`,
real `a` with `Φ(a) ≤ μ(A)` and `ε > 0`, `A + ε𝔹₁` contains a σ-compact set `S` with
`μ(S) ≥ Φ(a + ε)`. For centered `μ`, `centered μ = μ` (`centered_eq_self`) and this is the book's
statement. Non-vacuity: `exists_sigmaCompact_subset_add_smul_rkhsUnitBall_gaussianReal`. -/
theorem exists_sigmaCompact_subset_add_smul_rkhsUnitBall {A : Set E} (hA : MeasurableSet A)
    {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ μ.real A) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ A + ε • rkhsUnitBall (centered μ) ∧ Φ (a + ε) ≤ μ.real (⋃ k, K k) := by
  obtain ⟨K, hKc, hKC, hKμ⟩ := exists_sigmaCompact_subset_add_smul_of_isGaussian μ hA hε ha
  exact ⟨K, hKc, hKC.trans (Set.add_subset_add subset_rfl
    (Set.smul_set_mono seriesUnitBall_subset_rkhsUnitBall)), hKμ⟩

/-- **Proposition A.2.13 for a Gaussian random element, with the reproducing kernel Hilbert
space ball** (van der Vaart and Wellner (2023), p. 612). If `X` is a measurable map on a
probability space whose law `μ` is Gaussian on a separable real Banach space, then for Borel `A`,
`ε > 0` and `Φ(a) ≤ P(X ∈ A)`, the event `{X ∈ A + ε𝔹₁}`, `𝔹₁ = rkhsUnitBall (centered μ)`,
contains a measurable set of probability at least `Φ(a + ε)`. -/
theorem exists_measurableSet_subset_preimage_add_smul_rkhsUnitBall_of_map_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X)
    (hlaw : P.map X = μ) {A : Set E} (hA : MeasurableSet A) {a ε : ℝ} (hε : 0 < ε)
    (ha : Φ a ≤ P.real (X ⁻¹' A)) :
    ∃ S, MeasurableSet S ∧ S ⊆ X ⁻¹' (A + ε • rkhsUnitBall (centered μ)) ∧
      Φ (a + ε) ≤ P.real S := by
  obtain ⟨S, hSm, hSC, hSμ⟩ :=
    exists_measurableSet_subset_preimage_add_smul_of_map_eq μ hX hlaw hA hε ha
  exact ⟨S, hSm, hSC.trans (preimage_mono (Set.add_subset_add subset_rfl
    (Set.smul_set_mono seriesUnitBall_subset_rkhsUnitBall))), hSμ⟩

end RKHSBall

/-- **Non-vacuity of Proposition A.2.13 with the reproducing kernel Hilbert space ball.** On
`E = ℝ` with `μ = N(0, 1)` and `A = (−∞, 0]`, the hypotheses hold with `a = 0`, and for every
`ε > 0` the conclusion gives `μ(S) ≥ Φ(ε) > 1/2` for a σ-compact `S ⊆ A + ε𝔹₁`. That `𝔹₁` is
here `(−1, 1)`, so that the bound is sharp, is not proved. -/
theorem exists_sigmaCompact_subset_add_smul_rkhsUnitBall_gaussianReal {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ → Set ℝ, (∀ k, IsCompact (K k)) ∧
      (⋃ k, K k) ⊆ Iic 0 + ε • rkhsUnitBall (centered (gaussianReal 0 1)) ∧
      Φ ε ≤ (gaussianReal 0 1).real (⋃ k, K k) := by
  have h := exists_sigmaCompact_subset_add_smul_rkhsUnitBall (gaussianReal 0 1)
    measurableSet_Iic hε (a := 0) (gaussianReal_real_Iic 0).ge
  simpa only [zero_add] using h

end GaussianBanach
end EmpiricalProcess
