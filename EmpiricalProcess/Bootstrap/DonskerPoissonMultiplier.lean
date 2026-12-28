/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope
import EmpiricalProcess.Bootstrap.Exchangeable
import EmpiricalProcess.Donsker.LipschitzGaussianization
import EmpiricalProcess.Statistics.KacProcess

/-!
# Theorem 3.7.1 (i) ⇒ (ii): the Poisson multiplier process

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (ii), p. 494, both clauses, in the
product-space mode `ProdCondWeakConvOuterProb` (§1.13, p. 76), for the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` (p. 493), and through it the conditional multiplier
central limit theorem in probability (Theorem 2.9.6, (i) ⇒ (ii), p. 271) for Donsker classes
under an integrable envelope, with both clauses.

## Setting

The multipliers `ξᵢ = M_{Nₙ,i} − 1` are i.i.d. with law `poissonMultLaw`, the image of
`Poisson(1)` under `k ↦ k − 1` (p. 493: `M_{Nₙ,1}, …, M_{Nₙ,n}` are i.i.d. Poisson with mean
`1`). They live on `(ℝⁿ, Qⁿ)`; the multiplier process is the library's `multProcCenteredLInf`,
whose envelope argument only places it in `ℓ^∞(𝓕)`.

## Main results

* `tendsto_measure_dBL_multCondLaw_of_integrable` (in `EmpiricalProcess.Bootstrap.Exchangeable`,
  with its supporting lemmas): Theorem 2.9.6, first clause, with the
  envelope `G ∈ L₂(P)` of `tendsto_measure_dBL_multCondLaw` weakened to `G ∈ L₁(P)` plus
  square-integrable members (the proof is the same; there the `L₂` envelope is used only through
  the square-integrability of the members). Supporting:
  `exists_eventually_measure_multSupMean_le_of_integrable`,
  `exists_eventually_measure_lintegral_osc_multCondLaw_le_of_integrable`,
  `tendsto_measure_dBL_map_coordVec_multCondLaw_of_integrable`.
* `condCoverGap_multProcCenteredLInf_ae_le_of_net`,
  `condAsymptoticallyMeasurableOuterProb_multProcCenteredLInf_of_integrable`: the second clause
  of Theorem 2.9.6 (ii) (joint asymptotic measurability), proved directly by sandwiching
  `h(𝔾'ₙ)` between measurable maps, not through the unconditional multiplier CLT as in the
  book.
* `prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`: both clauses, limit given;
  `prodCondWeakConvOuterProb_multProcCenteredLInf_of_donsker_integrable`: for Donsker classes in
  the library's form, general sample space.
* `poissonMultLaw`, `integral_poissonMultLaw`, `integral_sq_poissonMultLaw`,
  `lorentzNorm_poissonMultLaw_ne_top`: the Poisson multipliers have mean `0`, variance `1` and
  `‖ξ‖_{2,1} < ∞`.
* `IsDonsker.prodCondWeakConvOuterProb_multProcCenteredLInf`: **Theorem 2.9.6, (i) ⇒ (ii)**,
  both clauses, for `IsDonsker` classes and multipliers of mean 0, variance 1, `‖ξ‖_{2,1} < ∞`.
* `IsDonsker.prodCondWeakConvOuterProb_poissonMultProc`: **Theorem 3.7.1, (i) ⇒ (ii)** for the
  book's predicate `IsDonsker` on the canonical space.
* `IsDonsker.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf`: (i) ⇒ (ii) and
  (i) ⇒ (iii) together, under a finite envelope.
* `exists_prodCondWeakConvOuterProb_ratHalfLine_of_envelope`: non-vacuity.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) is assumed throughout; the book needs only
  measurable members and a finite envelope.
* In (ii) the process is placed in `ℓ^∞(𝓕)` through an integrable envelope `H`; under the
  Donsker property one exists whenever a finite envelope does
  (`IsDonsker.exists_integrable_envelope_of_envelope`), and the values of the process do not
  depend on it.
* The variance of the multipliers is general (`σ² = ∫ ξ² dQ`) in the general-`Q` results; the
  limit then has the marginals of `σ 𝔾` (hypothesis `hνm`).

## Not covered

* The converses: Theorem 2.9.6, (ii) ⇒ (i), Theorem 3.7.1, (ii) ⇒ (i), and the
  Glivenko–Cantelli property under (iii) are in
  `EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse`; Theorem 3.7.1, (iii) ⇒ (i), is not
  completed (the Poissonization coupling of `Ĝₙ` and `Ŷₙ` is missing).
* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### The second clause: asymptotic measurability of the multiplier process -/

section SecondClause

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The conditional cover gap of the multiplier process is bounded by its oscillation**
(Theorem 2.9.6 (ii), p. 271, second clause; the library's direct route). For a pointwise
measurable class (Example 2.3.4, p. 174) with an integrable envelope `G`, square-integrable
members and finite `L₂(P)`-nets, i.i.d. multipliers with law `Q`, `h ∈ BL₁(ℓ^∞(𝓕))` and
`δ > 0`, at almost every data point
`E_ξ h(𝔾'ₙ)* − E_ξ h(𝔾'ₙ)_* ≤ 2 (E_ξ ‖n^{-1/2} ∑ ξᵢ δ_{Xᵢ}‖_{𝓕_δ} + E_ξ δ |n^{-1/2} ∑ ξᵢ|)`, the
stars being the measurable cover and minorant with respect to the data and the multipliers
jointly. The proof sandwiches `h(𝔾'ₙ)` between measurable maps through the projection onto a
finite net (`norm_sub_realStep_coordVec_le_oscSup`) and the oscillation bound
`ofReal_oscSup_multProcCenteredLInf_le`, with the supremum over `𝓕_δ` reduced to the countable
subclass (`supAbs_pairDiff_eq_of_net`). -/
theorem condCoverGap_multProcCenteredLInf_ae_le_of_net (hX : ∀ i, Measurable (X i))
    {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) :
    ∀ᵐ ω ∂μ, condCoverGap μ (Measure.pi fun _ : Fin n => Q)
      (fun p => h (multProcCenteredLInf P hGi hG (fun i => (p.2 i, X i p.1)))) ω ≤
      2 * (∫⁻ ξ, supAbs (pairDiff 𝓕 P δ) (fun g => (√(n : ℝ))⁻¹ * ∑ i, ξ i * g (X i ω))
          ∂(Measure.pi fun _ : Fin n => Q) +
        ∫⁻ ξ, ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i|)
          ∂(Measure.pi fun _ : Fin n => Q)) := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨m, φ, jf, hjf⟩ := exists_fin_net hnet hδ
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ g ∈ 𝓗, Measurable g := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  set S0 : Ω × (Fin n → ℝ) → ℝ≥0∞ := fun p => supAbs 𝓗
    (fun g => (√(n : ℝ))⁻¹ * ∑ i, p.2 i * g (X i p.1)) with hS0
  have hS0m : Measurable S0 :=
    Measurable.biSup _ hc fun g hg => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((hm g hg).comp ((hX i).comp measurable_fst)))))
  set C : Ω × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i : Fin n, p.2 i|) with hC
  have hCm : Measurable C := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (measurable_pi_apply i).comp measurable_snd))))
  have hSeq : ∀ p : Ω × (Fin n → ℝ), supAbs (pairDiff 𝓕 P δ)
      (fun g => (√(n : ℝ))⁻¹ * ∑ i, p.2 i * g (X i p.1)) = S0 p := fun p =>
    supAbs_pairDiff_eq_of_net hFm hf2 hnet h𝓖F happrox δ (fun i => (√(n : ℝ))⁻¹ * p.2 i)
      (fun i => X i p.1) (fun g => by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
  set Y : Ω × (Fin n → ℝ) → LInf 𝓕 := fun p =>
    multProcCenteredLInf P hGi hG (fun i => (p.2 i, X i p.1)) with hY
  have hcvm : Measurable fun p => coordVec φ (Y p) := by
    have heq : (fun p => coordVec φ (Y p)) = fun p => (WithLp.toLp 2 fun j =>
        (√(n : ℝ))⁻¹ * ∑ i : Fin n, p.2 i * ((φ j : 𝒳 → ℝ) (X i p.1) - ∫ x, (φ j : 𝒳 → ℝ) x ∂P) :
          EuclideanSpace ℝ (Fin m)) := by
      funext p
      simp only [coordVec, hY, multProcCenteredLInf_apply]
    rw [heq]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).mul
          (((hFm _ (φ j).2).comp ((hX i).comp measurable_fst)).sub_const _)))
  have hhc : Continuous h := hh.2.continuous
  set B : Ω × (Fin n → ℝ) → ℝ := fun p => h (realStep jf (coordVec φ (Y p))) with hB
  have hBm : Measurable B := hhc.measurable.comp ((continuous_realStep jf).measurable.comp hcvm)
  set s : Ω × (Fin n → ℝ) → ℝ := fun p => (min (S0 p + C p) 2).toReal with hs
  have hsm : Measurable s := ((hS0m.add hCm).min measurable_const).ennreal_toReal
  have hclose : ∀ p, |h (Y p) - B p| ≤ s p := fun p => by
    refine (abs_sub_BL1_le_min hh _ _).trans ?_
    refine (min_le_min_left 2 (norm_sub_realStep_coordVec_le_oscSup hjf (Y p))).trans ?_
    refine min_two_le_toReal_min ?_
    rw [← hSeq p]
    exact ofReal_oscSup_multProcCenteredLInf_le hGi hG hf2 δ (fun i => X i p.1) p.2
  filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ)
    (ν := Measure.pi fun _ : Fin n => Q)
    (T := fun p => h (Y p)) (U := fun p => B p + s p) (V := fun p => B p - s p)
    (hBm.add hsm) (hBm.sub hsm) (fun p => by linarith [(abs_le.1 (hclose p)).1])
    (fun p => by linarith [(abs_le.1 (hclose p)).2])] with ω hω
  refine hω.trans ?_
  calc ∫⁻ ξ, ENNReal.ofReal (B (ω, ξ) + s (ω, ξ) - (B (ω, ξ) - s (ω, ξ)))
        ∂(Measure.pi fun _ : Fin n => Q)
      ≤ ∫⁻ ξ, 2 * (S0 (ω, ξ) + C (ω, ξ)) ∂(Measure.pi fun _ : Fin n => Q) := by
        refine lintegral_mono fun ξ => ?_
        have hmin : min (S0 (ω, ξ) + C (ω, ξ)) 2 ≠ ⊤ :=
          ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
        rw [show B (ω, ξ) + s (ω, ξ) - (B (ω, ξ) - s (ω, ξ)) = 2 * s (ω, ξ) by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hs]
        dsimp only
        rw [ENNReal.ofReal_toReal hmin]
        exact mul_le_mul_right (min_le_left _ _) _
    _ = 2 * ∫⁻ ξ, (S0 (ω, ξ) + C (ω, ξ)) ∂(Measure.pi fun _ : Fin n => Q) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = _ := by
        rw [lintegral_add_left (f := fun ξ => S0 (ω, ξ)) (hS0m.comp measurable_prodMk_left)]
        congr 2
        exact lintegral_congr fun ξ => (hSeq (ω, ξ)).symm

/-- **Theorem 2.9.6, (i) ⇒ (ii), second clause, in its conditional form** (p. 271): for every
`h ∈ BL₁(ℓ^∞(𝓕))`, `E_ξ h(𝔾'ₙ)* − E_ξ h(𝔾'ₙ)_* → 0` in outer probability, the stars being the
measurable cover and minorant with respect to the data and the multipliers jointly
(`CondAsymptoticallyMeasurableOuterProb`), for the multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` with i.i.d. multipliers of mean zero and `‖ξ‖_{2,1} < ∞`.
Hypotheses: pointwise measurability (Example 2.3.4, p. 174), an integrable envelope,
square-integrable members, finite `L₂(P)`-nets and the Rademacher condition `hrad`. The book
derives the clause from the unconditional multiplier CLT (Theorem 2.9.2); here it is proved
directly from the gap bound `condCoverGap_multProcCenteredLInf_ae_le_of_net`. -/
theorem condAsymptoticallyMeasurableOuterProb_multProcCenteredLInf_of_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hL : lorentzNorm Q 2 ≠ ∞) :
    CondAsymptoticallyMeasurableOuterProb (fun _ => μ) (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInf P hGi hG (fun i : Fin n => (ξ i, X i ω))) atTop := by
  intro h hh ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨δ, hδ, hcent, hev⟩ := exists_eventually_measure_multSupMean_le_of_integrable hX hind
    hid hP hpm hGi hG hf2 hnet hrad Q hQ0 hL (half_pos hε) hr
  filter_upwards [hev] with n hn
  have hgap := condCoverGap_multProcCenteredLInf_ae_le_of_net (μ := μ) hX hpm hGi hG hf2 hnet Q
    n hδ hh
  have h4 : 2 * (ENNReal.ofReal (ε / 2 / 2) + ENNReal.ofReal (ε / 2 / 2)) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc μ {ω | ENNReal.ofReal ε < condCoverGap μ (Measure.pi fun _ : Fin n => Q)
        (fun p => h (multProcCenteredLInf P hGi hG (fun i => (p.2 i, X i p.1)))) ω}
      ≤ μ {ω | ENNReal.ofReal (ε / 2 / 2) ≤ ∫⁻ ξ, supAbs (pairDiff 𝓕 P δ)
          (fun g => (√(n : ℝ))⁻¹ * ∑ i, ξ i * g (X i ω)) ∂(Measure.pi fun _ : Fin n => Q)} := by
        refine measure_mono_ae ?_
        filter_upwards [hgap] with ω hω hlt
        show ENNReal.ofReal (ε / 2 / 2) ≤ _
        by_contra hle
        have hle' := (not_le.1 hle).le
        exact lt_irrefl _ (hlt.trans_le (hω.trans (le_of_le_of_eq
          (mul_le_mul_right (add_le_add hle' (hcent n)) 2) h4)))
    _ ≤ ENNReal.ofReal r := hn
    _ ≤ η := hrη.le

/-- **Theorem 2.9.6, (i) ⇒ (ii), both clauses, under an integrable envelope, with the limit
given** (p. 271; the product-space mode of §1.13, p. 76): for i.i.d. multipliers with mean zero
and `‖ξ‖_{2,1} < ∞` (variance `σ² = ∫ ξ² dQ`) and a limit `ν` with the marginals of `σ 𝔾`
(`hνm`) and uniformly `L₂(P)`-continuous paths (`hνc`), the multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies `ProdCondWeakConvOuterProb`:
`sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0` and `𝔾'ₙ` is asymptotically measurable jointly in the
data and the multipliers. Hypotheses: pointwise measurability (Example 2.3.4, p. 174), an
integrable envelope, square-integrable members, finite `L₂(P)`-nets and the Rademacher
condition `hrad`. Compared with `multiplier_condWeakConvOuterProb`, the envelope `G ∈ L₂(P)` is
weakened to `G ∈ L₁(P)` plus `hf2`, and the second clause is added. -/
theorem prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ProdCondWeakConvOuterProb μ (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInf P hGi hG (fun i : Fin n => (ξ i, X i ω))) atTop ν := by
  have h1 : TendstoOuterProb μ (fun n ω => condBLDist (Measure.pi fun _ : Fin n => Q)
      (fun ω ξ => multProcCenteredLInf P hGi hG (fun i : Fin n => (ξ i, X i ω))) ν ω) atTop
      fun _ => 0 := by
    have he : (fun n ω => condBLDist (Measure.pi fun _ : Fin n => Q)
        (fun ω ξ => multProcCenteredLInf P hGi hG (fun i : Fin n => (ξ i, X i ω))) ν ω) =
        fun n ω => dBL (multCondLaw P hGi hG Q (fun i : Fin n => X i ω)) ν :=
      funext fun n => funext fun ω => condBLDist_multProcCenteredLInf hGi hG Q
        (fun ω (i : Fin n) => X i ω) ν ω
    rw [he]
    exact condWeakConvOuterProb_iff.2 fun ε hε =>
      tendsto_measure_dBL_multCondLaw_of_integrable hX hind hid hP hpm hGi hG hf2 hnet hrad Q
        hQ0 hL hνm hνc ε hε
  exact prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb
    (Eventually.of_forall fun n ω =>
      (continuous_multProcCenteredLInf_weights hGi hG _).measurable.aemeasurable) h1
    (condAsymptoticallyMeasurableOuterProb_multProcCenteredLInf_of_integrable hX hind hid hP hpm
      hGi hG hf2 hnet hrad Q hQ0 hL)

end SecondClause

/-! ### Poisson multipliers -/

section PoissonWeights

/-- **The law of the Poisson multipliers** `M_{Nₙ,i} − 1` of the Poisson multiplier process
`Ŷₙ` (§3.7.1, p. 493: given `Nₙ ~ Poisson(n)` independent of the multinomial vectors,
`M_{Nₙ,1}, …, M_{Nₙ,n}` are i.i.d. Poisson with mean `1`): the image of `Poisson(1)` under
`k ↦ k − 1`. -/
noncomputable def poissonMultLaw : Measure ℝ :=
  (poissonMeasure 1).map fun k : ℕ => (k : ℝ) - 1

instance : IsProbabilityMeasure poissonMultLaw :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance

/-- The Poisson multipliers have mean zero. -/
theorem integral_poissonMultLaw : ∫ x, x ∂poissonMultLaw = 0 := by
  rw [poissonMultLaw, integral_map (measurable_of_countable _).aemeasurable
    measurable_id'.aestronglyMeasurable, integral_sub ((memLp_poisson_id 1).integrable one_le_two)
    (integrable_const _), integral_poisson_id]
  simp

/-- The Poisson multipliers have variance one. -/
theorem integral_sq_poissonMultLaw : ∫ x, x ^ 2 ∂poissonMultLaw = 1 := by
  rw [poissonMultLaw, integral_map (measurable_of_countable _).aemeasurable
    (continuous_pow 2).aestronglyMeasurable]
  simpa using integral_poisson_sub_sq 1

/-- `|N − 1|³` is integrable for `N ~ Poisson(1)` (from `y³/3! ≤ e^y`). -/
theorem integrable_abs_sub_one_pow_three_poisson :
    Integrable (fun k : ℕ => |(k : ℝ) - 1| ^ 3) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((Real.summable_pow_div_factorial (Real.exp 1)).mul_left
      (Real.exp (-1) * 6 * Real.exp 1)))
  have hab : |(n : ℝ) - 1| ≤ (n : ℝ) + 1 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : |(n : ℝ) - 1| ^ 3 ≤ 6 * Real.exp ((n : ℝ) + 1) := by
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg ((n : ℝ) - 1)) 3
    have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6, div_le_iff₀ (by norm_num)] at h
    calc |(n : ℝ) - 1| ^ 3 ≤ Real.exp |(n : ℝ) - 1| * 6 := h
      _ ≤ Real.exp ((n : ℝ) + 1) * 6 := by gcongr
      _ = 6 * Real.exp ((n : ℝ) + 1) := by ring
  have hexp : Real.exp ((n : ℝ) + 1) = Real.exp 1 * Real.exp 1 ^ n := by
    rw [Real.exp_add, ← Real.exp_natCast_mul, mul_one, mul_comm]
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [NNReal.coe_one, one_pow, mul_one]
  calc Real.exp (-1) / (n.factorial : ℝ) * |(n : ℝ) - 1| ^ 3
      ≤ Real.exp (-1) / (n.factorial : ℝ) * (6 * Real.exp ((n : ℝ) + 1)) := by gcongr
    _ = Real.exp (-1) * 6 * Real.exp 1 * (Real.exp 1 ^ n / (n.factorial : ℝ)) := by
        rw [hexp]; ring

/-- `‖ξ‖_{2,1} < ∞` for the Poisson multipliers (a finite third moment). -/
theorem lorentzNorm_poissonMultLaw_ne_top : lorentzNorm poissonMultLaw 2 ≠ ∞ := by
  refine LipschitzGaussianization.lorentzNorm_two_ne_top_of_integrable_rpow (r := 3)
    (by norm_num) ?_
  rw [poissonMultLaw, integrable_map_measure
    ((continuous_abs.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable)
    (measurable_of_countable _).aemeasurable]
  refine integrable_abs_sub_one_pow_three_poisson.congr (ae_of_all _ fun k => ?_)
  simp only [Function.comp_apply]
  exact_mod_cast (Real.rpow_natCast |(k : ℝ) - 1| 3).symm

end PoissonWeights

/-! ### Theorem 3.7.1, (i) ⇒ (ii) -/

section TheoremII

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The conditional multiplier CLT for Donsker classes under an integrable envelope**
(Theorem 2.9.6, (i) ⇒ (ii), both clauses, p. 271), general sample space: for i.i.d. `X₀, X₁, …`
with law `P`, a pointwise measurable class (Example 2.3.4, p. 174) with an integrable envelope,
square-integrable members (`hf2`), finite `L₂(P)`-nets (`hnet`) and asymptotically
`L₂(P)`-equicontinuous empirical process (`haec`), whose empirical process converges weakly in
`ℓ^∞(𝓕)` to `ν`, and i.i.d. multipliers with mean zero, variance one and `‖ξ‖_{2,1} < ∞`, the
multiplier process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies `ProdCondWeakConvOuterProb` with
limit `ν`. The Rademacher condition is derived from `haec` through the weak second moment of
`‖f − Pf‖_𝓕` (Corollary 2.3.13, p. 179). -/
theorem prodCondWeakConvOuterProb_multProcCenteredLInf_of_donsker_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf P hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    ProdCondWeakConvOuterProb μ (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInf P hGi hG (fun i : Fin n => (ξ i, X i ω))) atTop ν := by
  subst hP
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_weakMoment hX hind hid hpm hGi hG hf2
    hnet (tendsto_sq_mul_measure_lt_iSup_centered_of_donsker hX hind hid hpm hGi hG hf2 hnet haec)
    haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  have hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := fun k φ => by
    rw [hQ1, one_smul]
    exact map_coordVec_eq_multivariateGaussian_of_weakConv hX hind hid hpm.1 hGi hG hf2 hw φ
  exact prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable hX hind hid rfl hpm hGi hG
    hf2 hnet hrad Q hQ0 hL hνm (ae_uniformContinuous_empProcLInf_limit hGi hG hf2 haec hw)

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 2.9.6, (i) ⇒ (ii), both clauses, for `P`-Donsker classes** (van der Vaart and
Wellner (2023), p. 271; the product-space mode of §1.13, p. 76): on the canonical space
`(𝒳^∞, P^∞)`, let `𝓕` be a pointwise measurable (Example 2.3.4, p. 174) `P`-Donsker class
(`IsDonsker`, p. 130), `H` an integrable envelope (one exists under a finite envelope,
`IsDonsker.exists_integrable_envelope_of_envelope`; it only places the process in `ℓ^∞(𝓕)`, the
values do not depend on it), and `ν` the weak limit of `𝔾ₙ`. For i.i.d. multipliers with a law
`Q` of mean zero, variance one and `‖ξ‖_{2,1} < ∞`, the multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies `sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0`, and
`𝔾'ₙ` is asymptotically measurable jointly in the data and the multipliers
(`ProdCondWeakConvOuterProb`). Deviations: pointwise measurability is assumed (the book: the
Donsker property alone); the converse (ii) ⇒ (i) is
`isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf`. -/
theorem IsDonsker.prodCondWeakConvOuterProb_multProcCenteredLInf (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hB : IsPointwiseCenteredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
  obtain ⟨-, hnet, haec⟩ := hD.isDonskerL2 hpm.1 hf2 fun _ hf =>
    abs_integral_le_integral_of_envelope hHi hH hf
  exact prodCondWeakConvOuterProb_multProcCenteredLInf_of_donsker_integrable
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
    (map_canonSample P 0) hpm hHi hH hf2 hnet haec hw Q hQ0 hQ1 hL

/-- **Theorem 3.7.1, (i) ⇒ (ii), both clauses** (van der Vaart and Wellner (2023), p. 494; the
product-space mode of §1.13, p. 76): under the hypotheses of
`IsDonsker.prodCondWeakConvOuterProb_multProcCenteredLInf`, the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)`, with the multipliers `ξᵢ = M_{Nₙ,i} − 1` i.i.d.
with law `poissonMultLaw` (Poisson(1) shifted by `−1`; p. 493), satisfies
`sup_{h ∈ BL₁} |E_{M,N} h(Ŷₙ) − ∫ h dν| →P* 0`, and `Ŷₙ` is asymptotically measurable jointly in
the data and the multipliers (`ProdCondWeakConvOuterProb`).

Encoding: the multipliers live on `(ℝⁿ, Qⁿ)` with `Q = poissonMultLaw`, not on the book's space
of `(M, N)`; `Ŷₙ` depends on `(M, N)` only through the i.i.d. Poisson vector `M_{Nₙ}`, so the
conditional law given the data is the same. Deviations: pointwise measurability is assumed; the
book needs only measurable members and a finite envelope. In the book (i) ⇔ (ii) is the
conditional multiplier CLT (Theorem 2.9.6); the converse (ii) ⇒ (i) is
`isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc`. -/
theorem IsDonsker.prodCondWeakConvOuterProb_poissonMultProc (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hB : IsPointwiseCenteredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν :=
  hD.prodCondWeakConvOuterProb_multProcCenteredLInf hpm hHi hH hB hw poissonMultLaw
    integral_poissonMultLaw integral_sq_poissonMultLaw lorentzNorm_poissonMultLaw_ne_top

/-- **Theorem 3.7.1, (i) ⇒ (ii) and (i) ⇒ (iii), under a finite envelope** (van der Vaart and
Wellner (2023), p. 494): for a nonempty pointwise measurable (Example 2.3.4, p. 174)
`P`-Donsker class (`IsDonsker`, p. 130) with a finite envelope `G`, there are an integrable
envelope `H` and the tight limit `ν` of `𝔾ₙ` such that both the Poisson multiplier process `Ŷₙ`
(placed in `ℓ^∞(𝓕)` through `H`) and the Efron bootstrap process `Ĝₙ` satisfy
`ProdCondWeakConvOuterProb` with limit `ν`. Deviations: pointwise measurability and
nonemptiness are assumed. -/
theorem IsDonsker.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ H : 𝒳 → ℝ, ∃ hHi : Integrable H P, ∃ hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z,
      ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P)
        (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
        (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
        atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
  obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
  have : IsProbabilityMeasure ν := hν
  exact ⟨H, hHi, hH, hB, ν, hν, htight, hw,
    hD.prodCondWeakConvOuterProb_poissonMultProc hpm hHi hH hB hw,
    hD.prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG hB hw⟩

end TheoremII

/-! ### Non-vacuity -/

section Examples

/-- The rational half-line indicators are bounded by the finite envelope `z ↦ 1 + z²`. -/
theorem ratHalfLineClass_le_one_add_sq : ∀ f ∈ ratHalfLineClass, ∀ z : ℝ, |f z| ≤ 1 + z ^ 2 :=
  fun f hf z => (ratHalfLineClass_le_one f hf z).trans (le_add_of_nonneg_right (sq_nonneg z))

/-- **Non-vacuity of Theorem 3.7.1, (i) ⇒ (ii) and (iii), under a finite envelope**: for every
law `P` on `ℝ`, the rational half-line indicators `1_{[q, ∞)}` with the finite envelope
`G(z) = 1 + z²` (not `P`-integrable when `P` is, for instance, a Cauchy law) satisfy the
hypotheses of `IsDonsker.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf`:
the empirical process converges weakly to a tight limit `ν` (the `P`-Brownian bridge), and the
Efron bootstrap process and the Poisson multiplier process converge conditionally to `ν` in the
sense of `ProdCondWeakConvOuterProb`. The example shows that the hypotheses can hold together
with a nontrivial conclusion. It does not exercise a class without an integrable envelope: the
class is bounded by `1`, so `1` is an integrable envelope, and the non-integrable `G` only
enters the bound that places `Ĝₙ` in `ℓ^∞(𝓕)`. No Donsker class with an integrable but not
square-integrable envelope is given: every Donsker criterion in the library yields an `L₂(P)`
envelope. -/
theorem exists_prodCondWeakConvOuterProb_ratHalfLine_of_envelope (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ hB : IsPointwiseCenteredBounded P ratHalfLineClass,
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf ratHalfLineClass_le_one_add_sq
          (fun i : Fin n => canonSample i ω) I) atTop ν ∧
      ∃ H : ℝ → ℝ, ∃ hHi : Integrable H P,
        ∃ hH : ∀ f ∈ ratHalfLineClass, ∀ z, |f z| ≤ H z,
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P hHi hH
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker hm (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨H, hHi, hH, hB, ν, hν, htight, hw, hmult, hboot⟩ :=
    hD.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf hpm
      ratHalfLineClass_le_one_add_sq
  exact ⟨hB, ν, hν, htight, hw, hboot, H, hHi, hH, hmult⟩

end Examples

end EmpiricalProcess
