/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeLevy
import EmpiricalProcess.Symmetrization.MultiplierCLTConverseL1

/-!
# Theorem 3.7.1 under the book's finite envelope: (iii) ⇒ (i) and the equivalence

van der Vaart and Wellner (2023), Theorem 3.7.1 (p. 494) and its proof (pp. 494–496), with
Theorems 2.9.2 (p. 269) and 2.9.6 (p. 271) under an integrable envelope.

## Main results

* `isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`,
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`:
  **Theorem 2.9.6**, (ii) ⇒ (i) and the equivalence, with an envelope in `L₁(P)`.
* `isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable`: **Theorem 2.9.2**, both
  directions, with an envelope in `L₁(P)`.
* `isDonskerL2_of_weakConv_bootProcLInf_of_envelope`,
  `isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`,
  `isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`: **Theorem 3.7.1,
  (iii) ⇒ (i), under the book's finite envelope**.
* `isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc_of_integrable`: **Theorem 3.7.1,
  (ii) ⇒ (i)**, with an extra integrable envelope `H` (the book: a finite envelope only).
* `isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`: (i) ⇔ (iii);
  `tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`: **Theorem 3.7.1**,
  (i) ⇔ (ii) ⇔ (iii), under the book's finite envelope.
* Non-vacuity: `isDonsker_ratHalfLineClass_of_bootstrap_of_envelope`,
  `tfae_isDonsker_poissonMultProc_bootProcLInf_ratHalfLine_of_envelope`.

## Proof of (iii) ⇒ (i)

As in the book: statement (iii) gives an integrable envelope and the Glivenko–Cantelli property
in mean (the Lévy-type inequality of p. 496, `exists_integrable_envelope_of_weakConv_bootProcLInf`
and `tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf_of_integrable`), hence, through the
Poisson coupling, the weak convergence of the Poissonized process `Ŷₙ`
(`exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf`); the converse of Theorem 2.9.2 with
an integrable envelope (`isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`) then gives
the Donsker property. No square-integrable envelope is used anywhere.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and a nonempty class (for the predicate
  `IsDonsker`) are assumed; the book needs measurable members only. The envelope `G` is only
  assumed finite (real valued), as in the book.
* The limit in (ii) and (iii) is any tight Borel law (the book: the `P`-Brownian bridge). The
  converse directions use only the unconditional weak convergence on the product, which (ii)
  and (iii) imply (`ProdCondWeakConvOuterProb.weakConv_prod`).
* Statement (ii) places `Ŷₙ` in `ℓ^∞(𝓕)` through an integrable envelope `H` (the library's
  `multProcCenteredLInf`); its values do not depend on `H`. In the equivalence, (ii) asserts the
  existence of such an `H`, which under (i) or (iii) always exists. The book's (ii) assumes
  only the finite envelope, so (ii) ⇒ (i) is proved here only with this extra `H`.
* (iii) ⇒ (i) holds at the book's strength: the envelope `G` is only finite.
* Theorems 2.9.2 and 2.9.6 in the direction Donsker ⇒ multiplier CLT need the book's multiplier
  conditions (mean zero, variance one, `‖ξ‖_{2,1} < ∞`); the direction multiplier CLT ⇒
  Donsker needs only `E ξ² < ∞` and `E|ξ| > 0`.

## Not covered

* Classes that are not pointwise measurable.

## Related results elsewhere

* Theorem 3.7.1, (ii) ⇒ (i), with the finite envelope only (no integrable envelope in (ii)),
  through the derivation of `P*F < ∞` from the multiplier convergence (proof of Theorem 2.9.2,
  p. 269): `isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProcOf` and
  `tfae_isDonsker_poissonMultProcOf_bootProcLInf`
  (`EmpiricalProcess.Symmetrization.MultiplierEnvelope`).
* The book's remark that Donsker classes need not have square-integrable envelopes (p. 194,
  after Theorem 2.5.6): `isDonsker_spikeClass` and `not_memLp_two_of_spikeClass_envelope`
  (`EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample`); the non-vacuity examples of
  this file use the rational half-line indicators, which have the bounded envelope `1`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Theorems 2.9.2 and 2.9.6 with an integrable envelope -/

section Multiplier

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 2.9.6, (ii) ⇒ (i), with an integrable envelope** (van der Vaart and Wellner
(2023), p. 271; proof p. 272): on the canonical space `(𝒳^∞, P^∞)` with i.i.d. multipliers
`ξ₁, …, ξₙ` with law `Q` on `(ℝⁿ, Qⁿ)`, if the multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies `sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0` and
is asymptotically measurable jointly in the data and the multipliers
(`ProdCondWeakConvOuterProb`), for a tight Borel law `ν`, then `𝓕` is `P`-Donsker
(`IsDonskerL2`). This is `isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf` without
the envelope in `L₂(P)`: the pointwise measurable class needs only the integrable envelope `H`
that places the process in `ℓ^∞(𝓕)`. The multipliers need only `E ξ² < ∞` and `E|ξ| > 0`
(the book: mean zero, variance one, `‖ξ‖_{2,1} < ∞`); the limit is any tight Borel law. -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonskerL2 P 𝓕 := by
  have hw := h.weakConv_prod fun n ω =>
    (continuous_multProcCenteredLInf_weights hHi hH _).measurable.aemeasurable
  have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P Q
    (Z := fun n z => multProcCenteredLInf P hHi hH z)).1 hw
  exact isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable hpm hHi hH Q hQ2 hQ1 htight hw'

/-- **Theorem 2.9.6**, both directions, with an integrable envelope (van der Vaart and Wellner
(2023), p. 271), for the book's predicate `IsDonsker` (p. 130): for a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with an envelope `H ∈ L₁(P)` and i.i.d. multipliers
with mean zero, variance one and `‖ξ‖_{2,1} < ∞`, `𝓕` is `P`-Donsker if and only if the
multiplier process satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit. This is
`isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf` without the envelope in
`L₂(P)`. In the direction Donsker ⇒ multiplier CLT the witness is the Donsker limit; the right
side asks only for some tight limit (the book: the `P`-Brownian bridge). -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n ω ξ => multProcCenteredLInf P hHi hH
          (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  constructor
  · intro hD
    obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
    have : IsProbabilityMeasure ν := hν
    exact ⟨ν, hν, htight,
      hD.prodCondWeakConvOuterProb_multProcCenteredLInf hpm hHi hH hB hw Q hQ0 hQ1 hL⟩
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact (isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable hpm hHi
      hH Q (memLp_id_two_of_lorentzNorm_ne_top Q hL)
      (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [hQ1]; exact one_pos)) htight
      h).isDonsker hpm.1 hHi hH

/-- **Theorem 2.9.2**, both directions, with an integrable envelope (van der Vaart and Wellner
(2023), p. 269), for the book's predicate `IsDonsker` (p. 130): for a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with an envelope `G ∈ L₁(P)` and i.i.d. multipliers
with mean zero, variance one and `‖ξ‖_{2,1} < ∞`, independent of the data, `𝓕` is `P`-Donsker
if and only if the centered multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in
`ℓ^∞(𝓕)` to a tight Borel law. This is `isDonsker_iff_exists_weakConv_multProcCenteredLInf`
without the envelope in `L₂(P)`. The direction Donsker ⇒ multiplier CLT is obtained from the
conditional multiplier theorem (`IsDonsker.prodCondWeakConvOuterProb_multProcCenteredLInf`); the
direction multiplier CLT ⇒ Donsker is `isDonsker_of_weakConv_multProcCenteredLInf_of_integrable`,
which needs only `E ξ² < ∞` and `E|ξ| > 0`. The book's Theorem 2.9.2 speaks of a tight limit
process; its addendum identifying the limit as a `P`-Brownian bridge is not part of this
statement. -/
theorem isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν := by
  constructor
  · intro hD
    obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
    have : IsProbabilityMeasure ν := hν
    have h := hD.prodCondWeakConvOuterProb_multProcCenteredLInf hpm hGi hG hB hw Q hQ0 hQ1 hL
    have hw' := h.weakConv_prod fun n ω =>
      (continuous_multProcCenteredLInf_weights hGi hG _).measurable.aemeasurable
    exact ⟨ν, hν, htight, (weakConv_canonLaw_prod_pi_pairs_iff P Q
      (Z := fun n z => multProcCenteredLInf P hGi hG z)).1 hw'⟩
  · rintro ⟨ν, hν, htight, hw⟩
    have : IsProbabilityMeasure ν := hν
    exact isDonsker_of_weakConv_multProcCenteredLInf_of_integrable hpm hGi hG Q
      (memLp_id_two_of_lorentzNorm_ne_top Q hL)
      (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [hQ1]; exact one_pos)) htight hw

end Multiplier

/-! ### Theorem 3.7.1 under the book's finite envelope -/

section FiniteEnvelope

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 3.7.1, (iii) ⇒ (i), under the book's finite envelope, from the unconditional weak
convergence of the bootstrap process** (van der Vaart and Wellner (2023), p. 494; proof
pp. 494–496): if the pointwise measurable class `𝓕` has a finite envelope `G` (no measurability
or integrability of `G`) and the Efron bootstrap process `Ĝₙ` converges weakly in `ℓ^∞(𝓕)` on
the product of `(𝒳^∞, P^∞)` and the uniform law of the resampling indices to a tight Borel law
`ν`, then `𝓕` is `P`-Donsker (`IsDonskerL2`).

Proof, as in the book: an integrable envelope and the weak convergence of the Poissonized
process (`exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf`, through the Lévy-type
inequality of p. 496 and the Poisson coupling), transferred to the canonical space of the pairs
(`weakConv_canonLaw_prod_pi_pairs_iff`), and the converse of Theorem 2.9.2 with an integrable
envelope (`isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`) for the multipliers
`Po(1) − 1`.

Deviations from the book: pointwise measurability (Example 2.3.4, p. 174) in place of
measurable members; the hypothesis is the unconditional weak convergence, which (iii) implies;
the limit is any tight Borel law (the book: the `P`-Brownian bridge). This removes the envelope
`G ∈ L₂(P)` of `isDonskerL2_of_weakConv_bootProcLInf`. -/
theorem isDonskerL2_of_weakConv_bootProcLInf_of_envelope (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    IsDonskerL2 P 𝓕 := by
  obtain ⟨H, hHi, hH, hY⟩ := exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf hpm hG hw
  have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P poissonMultLaw
    (Z := fun n z => multProcCenteredLInf P hHi hH z)).1 hY
  exact isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable hpm hHi hH poissonMultLaw
    (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
    (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [integral_sq_poissonMultLaw]; exact one_pos))
    htight hw'

/-- **Theorem 3.7.1, (iii) ⇒ (i), under the book's finite envelope** (van der Vaart and Wellner
(2023), p. 494; proof pp. 494–496): if the Efron bootstrap process satisfies statement (iii),
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` with `Ĝₙ` asymptotically measurable jointly in the
data and the resampling indices (`ProdCondWeakConvOuterProb`), for a tight Borel law `ν`, then
the pointwise measurable class `𝓕` with a finite envelope `G` is `P`-Donsker (`IsDonskerL2`).
Through `ProdCondWeakConvOuterProb.weakConv_prod` this is
`isDonskerL2_of_weakConv_bootProcLInf_of_envelope`, whose docstring gives the proof and the
deviations (pointwise measurability; any tight limit). -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_weakConv_bootProcLInf_of_envelope hpm hG htight
    (h.weakConv_prod fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω)

/-- **Theorem 3.7.1, (iii) ⇒ (i), under the book's finite envelope, for the predicate
`IsDonsker`** (p. 130): under the hypotheses of
`isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope` and `𝓕` nonempty, `𝓕` is
`P`-Donsker in the book's sense (weak convergence of `𝔾ₙ` to a tight limit). The passage from
`IsDonskerL2` uses the integrable envelope that (iii) provides
(`exists_integrable_envelope_of_weakConv_bootProcLInf`). -/
theorem isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsDonsker P 𝓕 := by
  have hw := h.weakConv_prod fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω
  obtain ⟨H, -, hHi, -, hH⟩ := exists_integrable_envelope_of_weakConv_bootProcLInf hpm hG hw
  exact (isDonskerL2_of_weakConv_bootProcLInf_of_envelope hpm hG htight hw).isDonsker hpm.1 hHi
    hH

/-- **Theorem 3.7.1, (ii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 494; the book: "an
immediate consequence of" Theorem 2.9.6): if the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` (multipliers i.i.d. with law `poissonMultLaw`),
placed in `ℓ^∞(𝓕)` through an integrable envelope `H`, satisfies `ProdCondWeakConvOuterProb`
with a tight Borel limit `ν`, then the pointwise measurable class `𝓕` is `P`-Donsker
(`IsDonskerL2`). This is `isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc` without the
envelope in `L₂(P)`. The book's (ii) assumes only the finite envelope; here the extra
integrable envelope `H` is assumed. The form without it is
`isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProcOf`. -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc_of_integrable
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P)
      (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable hpm hHi hH
    poissonMultLaw (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
    (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [integral_sq_poissonMultLaw]; exact one_pos))
    htight h

/-- **Theorem 3.7.1, (i) ⇔ (iii), under the book's finite envelope** (van der Vaart and Wellner
(2023), p. 494), for the book's predicate `IsDonsker` (p. 130): for a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with a finite envelope `G`, `𝓕` is `P`-Donsker if and
only if the Efron bootstrap process satisfies `ProdCondWeakConvOuterProb` with a tight Borel
limit. In the direction (i) ⇒ (iii) the limit is the Donsker limit
(`IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`); the right side asks
only for some tight limit (the book: the `P`-Brownian bridge). This removes the envelope
`G ∈ L₂(P)` of `isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf`. -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  constructor
  · intro hD
    obtain ⟨-, ν, hν, htight, -, h⟩ :=
      hD.exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG
    exact ⟨ν, hν, htight, h⟩
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG htight h

/-- **Theorem 3.7.1 under the book's finite envelope** (van der Vaart and Wellner (2023),
p. 494): for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a finite
envelope `G`, the following are equivalent: (i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130);
(ii) for some integrable envelope `H` (which only places the process in `ℓ^∞(𝓕)`), the Poisson
multiplier process `Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` satisfies
`ProdCondWeakConvOuterProb` with a tight Borel limit; (iii) the Efron bootstrap process `Ĝₙ`
satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit. This removes the envelope
`G ∈ L₂(P)` of `tfae_isDonsker_poissonMultProc_bootProcLInf`.

Deviations: pointwise measurability and nonemptiness (the book: measurable members), the
integrable envelope in (ii), and a tight limit in place of the `P`-Brownian bridge. The book's
(ii) assumes only the finite envelope; here (ii) includes an integrable envelope `H`, so
(ii) ⇒ (i) is proved here only with this extra `H`; the form without it is
`tfae_isDonsker_poissonMultProcOf_bootProcLInf`. Under (i) or (iii) such an `H` exists, and
(iii) ⇒ (i) is at the book's finite-envelope strength. -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    List.TFAE [IsDonsker P 𝓕,
      ∃ H : 𝒳 → ℝ, ∃ hHi : Integrable H P, ∃ hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z,
        ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P hHi hH
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν,
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν] := by
  tfae_have 1 → 2 := fun hD => by
    obtain ⟨H, hHi, hH, -, ν, hν, htight, -, hmult, -⟩ :=
      hD.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf hpm hG
    exact ⟨H, hHi, hH, ν, hν, htight, hmult⟩
  tfae_have 2 → 1 := fun ⟨H, hHi, hH, ν, hν, htight, h⟩ => by
    have : IsProbabilityMeasure ν := hν
    exact (isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc_of_integrable hpm hHi hH
      htight h).isDonsker hpm.1 hHi hH
  tfae_have 1 ↔ 3 :=
    isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG
  tfae_finish

end FiniteEnvelope

/-! ### Non-vacuity -/

section Examples

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Non-vacuity of Theorem 3.7.1, (iii) ⇒ (i), under a finite envelope**
(`isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`): for every law `P` on `ℝ`,
the rational half-line indicators `1_{[q, ∞)}` with the finite envelope `G(z) = 1 + z²` (not
`P`-integrable when `P` is, for instance, a Cauchy law, so the theorems with an `L₁` or `L₂`
envelope `G` do not apply with this `G`) satisfy statement (iii) with a tight limit
(`exists_prodCondWeakConvOuterProb_ratHalfLine_of_envelope`), and the theorem gives the Donsker
property. The class itself has the bounded envelope `1`, so its Donsker property is known by
other means. A class none of whose envelopes is in `L₂(P)` is
`tfae_isDonsker_poissonMultProcOf_bootProcLInf_spikeClass`. -/
theorem isDonsker_ratHalfLineClass_of_bootstrap_of_envelope (P : Measure ℝ)
    [IsProbabilityMeasure P] : IsDonsker P ratHalfLineClass := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨-, ν, hν, htight, -, hboot, -⟩ :=
    exists_prodCondWeakConvOuterProb_ratHalfLine_of_envelope P
  have : IsProbabilityMeasure ν := hν
  exact isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope
    (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1 ratHalfLineClass_le_one_add_sq
    htight hboot

/-- **Non-vacuity of Theorem 3.7.1 as an equivalence under a finite envelope**
(`tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`): for every law `P` on `ℝ`, the
rational half-line indicators with the finite envelope `1 + z²` satisfy its hypotheses, and all
three statements hold (the class is Donsker,
`isPointwiseMeasurable_ratHalfLineClass_and_isDonsker`). -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf_ratHalfLine_of_envelope (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    IsDonsker P ratHalfLineClass ∧
      (∃ H : ℝ → ℝ, ∃ hHi : Integrable H P, ∃ hH : ∀ f ∈ ratHalfLineClass, ∀ z, |f z| ≤ H z,
        ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P hHi hH
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν) ∧
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf ratHalfLineClass_le_one_add_sq
            (fun i : Fin n => canonSample i ω) I) atTop ν := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hD⟩ := isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P
  have h := tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope (P := P) hpm
    ratHalfLineClass_le_one_add_sq
  exact ⟨hD, (h.out 1 2).1 hD, (h.out 1 3).1 hD⟩

end Examples

end EmpiricalProcess
