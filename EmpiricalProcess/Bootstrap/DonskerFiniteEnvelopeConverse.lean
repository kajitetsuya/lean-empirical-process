/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerPoissonMultiplier
import EmpiricalProcess.Symmetrization.MultiplierCLTConverse
import EmpiricalProcess.Statistics.DeltaMethodRateMeasurable
import EmpiricalProcess.Statistics.ContiguousAlternatives
import EmpiricalProcess.Weak.BoundedFunctionsMeasurable
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse

/-!
# Converses of the conditional multiplier CLT and of Theorem 3.7.1

van der Vaart and Wellner (2023): Theorem 2.9.6, (ii) ⇒ (i) (p. 271, proof p. 272);
Theorem 3.7.1, (ii) ⇒ (i) (p. 494, "an immediate consequence of" Theorem 2.9.6); and the first
half of the book's proof of (iii) ⇒ (i) (pp. 495–496): statement (iii) makes `𝓕`
Glivenko–Cantelli. All in the product-space mode `ProdCondWeakConvOuterProb` (§1.13, p. 76) on
the canonical space `(𝒳^∞, P^∞)`.

## Main results

* `ProdCondWeakConvOuterProb.weakConv_prod`: conditional weak convergence in the product-space
  form gives unconditional weak convergence on the product (the first step of the proof of
  Theorem 2.9.6, (ii) ⇒ (i)), for any filter and any limit, with measurable sections.
* `weakConv_canonLaw_prod_pi_pairs_iff`: weak convergence of maps of the pairs `(ξᵢ, Xᵢ)` is the
  same on `(𝒳^∞ × ℝⁿ, P^∞ ⊗ Qⁿ)` and on the canonical space of the pairs (Lemma 1.2.5, p. 10).
* `isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf`: **Theorem 2.9.6, (ii) ⇒ (i)**;
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf`: Theorem 2.9.6 as an
  equivalence.
* `isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc`: **Theorem 3.7.1, (ii) ⇒ (i)**;
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_poissonMultProc`: (i) ⇔ (ii).
* `ofReal_one_sub_inv_pow_mul_lintegral_le`: the comparison
  `(1 − 1/n)ⁿ E‖∑ (δ_{Xᵢ} − P)‖_𝓖 ≤ E‖∑ⱼ (δ_{X_{I j}} − ℙₙ)‖_𝓖` of the proof of Theorem 3.7.1
  (p. 496), for countable classes of integrable functions, with no envelope; through
  `lintegral_iSup_enorm_sum_ite_le` (deleting independent zero-mean terms decreases the mean
  supremum).
* `tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf`: statement (iii) gives the
  Glivenko–Cantelli property in mean (pp. 495–496).
* `isGlivenkoCantelli_of_weakConv_bootProcLInf`,
  `isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf`: **statement (iii) of
  Theorem 3.7.1 implies the Glivenko–Cantelli property** (pp. 495–496), with Lemma 2.4.6 for the
  almost sure upgrade.
* Non-vacuity: `exists_prodCondWeakConvOuterProb_ratHalfLine`.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and an envelope `G ∈ L₂(P)` are assumed in
  the converses (the book: measurable members, and in Theorem 3.7.1 a finite envelope). The
  `L₂(P)` envelope is inherited from the library's converse of Theorem 2.9.2
  (`isDonskerL2_of_weakConv_multProcCenteredLInf`), which needs it for the Rademacher
  equicontinuity in mean; the book's proof of Theorem 2.9.2 (p. 269) derives instead
  `P*(|ξ F| > x) = o(x⁻²)` from Lemma 2.3.9. In the Glivenko–Cantelli step it plays the role of
  the book's preliminary assumption `P*Fᵖ < ∞` for some `p > 1` (here `p = 2`). Versions
  without the `L₂(P)` envelope (an integrable envelope for Theorem 2.9.6; the book's finite
  envelope for Theorem 3.7.1, (i) ⇔ (iii)) are in
  `EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff`:
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope` and
  `tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`.
* The limit in (ii) and (iii) is any Borel probability measure (tight in (ii), as the converse of
  Theorem 2.9.2 requires); the book's limit is the `P`-Brownian bridge.

## Not covered

* **Theorem 3.7.1, (iii) ⇒ (i)** and the equivalence of (i), (ii), (iii) are in
  `Bootstrap/DonskerPoissonization.lean` (`isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf`,
  `tfae_isDonsker_poissonMultProc_bootProcLInf`): the bootstrap and the Poisson multiplier
  processes are coupled through their discrete weights, and the outer expectations are compared
  weight by weight, so no perfectness of a coupling map is needed.
* The removal of `P*Fᵖ < ∞` from the Glivenko–Cantelli step through the Lévy-type inequality for
  the bootstrap values and Problem 2.3.2 (p. 496) is in `Bootstrap/DonskerFiniteEnvelopeLevy.lean`
  (`isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope`, under a finite envelope).
* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Conditional convergence gives unconditional convergence on the product -/

section Unconditional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*}
  {W : ι → Type*} [∀ i, MeasurableSpace (W i)] {ν : ∀ i, Measure (W i)}
  [∀ i, IsProbabilityMeasure (ν i)] {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
  [OpensMeasurableSpace D] {Y : ∀ i, Ω → W i → D} {l : Filter ι} {L : Measure D}
  [IsProbabilityMeasure L]

/-- A real function bounded by `2` in absolute value has `∫ |g| ≤ ε + 2 μ(|g| > ε)`. -/
theorem integral_abs_le_add_two_mul_measure {g : Ω → ℝ} (hg : Measurable g)
    (hg2 : ∀ ω, |g ω| ≤ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, |g ω| ∂μ ≤ ε + 2 * (μ {ω | ε < |g ω|}).toReal := by
  set A := {ω | ε < |g ω|} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have hle : ∀ ω, |g ω| ≤ ε + A.indicator (fun _ => (2 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; linarith [hg2 ω]
    · rw [indicator_of_notMem hω]
      simp only [hA, mem_ofPred_eq, not_lt] at hω
      linarith
  calc ∫ ω, |g ω| ∂μ ≤ ∫ ω, (ε + A.indicator (fun _ => (2 : ℝ)) ω) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((integrable_const ε).add ((integrable_const 2).indicator hAm))
          (Eventually.of_forall hle)
    _ = ε + 2 * (μ A).toReal := by
        rw [integral_add (integrable_const ε) ((integrable_const 2).indicator hAm),
          integral_indicator hAm, setIntegral_const]
        simp [measureReal_def, mul_comm]

/-- **The sandwich step of Theorem 2.9.6, (ii) ⇒ (i)** (p. 272): for `T = h(Y)` with `|T| ≤ 1`,
a measurable `U ≥ T` with `E_ν(U − V) ≤ E_ν T* − E_ν T_*` for a measurable `V ≤ T`, and sections
of `T` measurable, `|E_ν U(ω, ·) − c| ≤ (E_ν T* − E_ν T_*)(ω) + |E_ν T(ω, ·) − c|`, and the same
for `V`. -/
theorem abs_integral_sandwich_sub_le {W' : Type*} [MeasurableSpace W'] {ρ : Measure W'}
    [IsProbabilityMeasure ρ] {T U V : W' → ℝ} (hT : AEStronglyMeasurable T ρ) (hU : Measurable U)
    (hV : Measurable V) (hVT : ∀ w, V w ≤ T w) (hTU : ∀ w, T w ≤ U w) (hU1 : ∀ w, |U w| ≤ 1)
    (hV1 : ∀ w, |V w| ≤ 1) {g : ℝ≥0∞} (hg : ∫⁻ w, ENNReal.ofReal (U w - V w) ∂ρ ≤ g)
    (hgt : g ≠ ⊤) (c : ℝ) :
    |∫ w, U w ∂ρ - c| ≤ g.toReal + |∫ w, T w ∂ρ - c| ∧
      |∫ w, V w ∂ρ - c| ≤ g.toReal + |∫ w, T w ∂ρ - c| := by
  have hUi : Integrable U ρ := Integrable.of_bound hU.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hU1 w)
  have hVi : Integrable V ρ := Integrable.of_bound hV.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hV1 w)
  have hTi : Integrable T ρ := Integrable.of_bound hT 1
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hVT w, (abs_le.1 (hV1 w)).1]
      · linarith [hTU w, (abs_le.1 (hU1 w)).2])
  have hUV : ∫ w, (U w - V w) ∂ρ ≤ g.toReal := by
    have h0 : ∀ w, 0 ≤ U w - V w := fun w => by linarith [hVT w, hTU w]
    have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun w => U w - V w) (hUi.sub hVi)
      (Eventually.of_forall h0)
    calc ∫ w, (U w - V w) ∂ρ = (ENNReal.ofReal (∫ w, (U w - V w) ∂ρ)).toReal :=
          (ENNReal.toReal_ofReal (integral_nonneg h0)).symm
      _ = (∫⁻ w, ENNReal.ofReal (U w - V w) ∂ρ).toReal := by rw [h1]
      _ ≤ g.toReal := ENNReal.toReal_mono hgt hg
  rw [integral_sub hUi hVi] at hUV
  have hTU' : ∫ w, T w ∂ρ ≤ ∫ w, U w ∂ρ := integral_mono hTi hUi hTU
  have hVT' : ∫ w, V w ∂ρ ≤ ∫ w, T w ∂ρ := integral_mono hVi hTi hVT
  have h1 := le_abs_self (∫ w, T w ∂ρ - c)
  have h2 := neg_abs_le (∫ w, T w ∂ρ - c)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **Conditional weak convergence in the product-space form gives unconditional weak
convergence on the product** (van der Vaart and Wellner (2023), proof of Theorem 2.9.6,
(ii) ⇒ (i), p. 272): if `sup_{h ∈ BL₁} |E_ν h(Yᵢ) − ∫ h dL| →P* 0` and `Yᵢ` is asymptotically
measurable on `Ω × Wᵢ` (`ProdCondWeakConvOuterProb`), and the sections `Yᵢ(ω, ·)` are measurable,
then `Yᵢ ⇝ L` under `μ ⊗ νᵢ`. The book's triangle inequality
`|E* h(Yᵢ) − E h| ≤ |E_ω E_ν h(Yᵢ)* − E*_ω E_ν h(Yᵢ)| + E*_ω |E_ν h(Yᵢ) − E h|` is replaced by a
measurable sandwich `V ≤ h(Yᵢ) ≤ U` whose conditional gap is that of the covers
(`exists_sandwich_lintegral_le_condCoverGap`), so no Fubini theorem for outer integrals is
needed. Any filter; the limit `L` need not be tight or separable. The measurability of the
sections (automatic in the book's multiplier and bootstrap settings, where the sections are
continuous or the weight space is finite) makes `E_ν h(Yᵢ)` a genuine integral. -/
theorem ProdCondWeakConvOuterProb.weakConv_prod (hY : ProdCondWeakConvOuterProb μ ν Y l L)
    (hYm : ∀ i ω, AEMeasurable (Y i ω) (ν i)) :
    WeakConv (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i)) (fun i p => Y i p.1 p.2) l L := by
  refine weakConv_of_forall_BL1 fun h hh => ?_
  have hgap := hY.condAsymptoticallyMeasurableOuterProb h hh
  have hd := hY.1
  set c := ∫ x, h x ∂L with hc
  have hhm : Measurable h := hh.2.continuous.measurable
  -- the conditional mean is within `condBLDist` of `c`
  have hcond : ∀ i ω, |∫ w, h (Y i ω w) ∂ν i - c| ≤ condBLDist (ν i) (Y i) L ω := by
    intro i ω
    rw [condBLDist_eq_dBL (hYm i ω), ← integral_map (hYm i ω)
      hhm.aestronglyMeasurable]
    exact abs_integral_sub_le_dBL hh
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ8 : (0 : ℝ) < δ / 8 := by positivity
  have hε : (0 : ℝ) < δ / 8 := hδ8
  have h1 := (ENNReal.tendsto_nhds_zero.1 (hgap (δ / 16) (by positivity)))
    (ENNReal.ofReal (δ / 16)) (ENNReal.ofReal_pos.2 (by positivity))
  have h2 := (ENNReal.tendsto_nhds_zero.1 (hd (δ / 16) (by positivity)))
    (ENNReal.ofReal (δ / 16)) (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [h1, h2] with i hi1 hi2
  set T : Ω × W i → ℝ := fun p => h (Y i p.1 p.2) with hTdef
  have hT1 : ∀ p, |T p| ≤ 1 := fun p => hh.1 _
  have hTb : IsBoundedMap T := ⟨1, hT1⟩
  obtain ⟨U, V, hUm, hVm, hVT, hTU, hU1, hV1, hUV⟩ :=
    exists_sandwich_lintegral_le_condCoverGap (ν := ν i) μ hT1
  set g : Ω → ℝ≥0∞ := fun ω => ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν i with hgdef
  have hgt : ∀ ω, g ω ≠ ⊤ := fun ω => by
    refine ne_top_of_le_ne_top (b := ∫⁻ _w, ENNReal.ofReal 2 ∂ν i) (by simp)
      (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_)
    linarith [(abs_le.1 (hU1 (ω, w))).2, (abs_le.1 (hV1 (ω, w))).1]
  have hTs : ∀ ω, AEStronglyMeasurable (fun w => T (ω, w)) (ν i) := fun ω =>
    (hhm.comp_aemeasurable (hYm i ω)).aestronglyMeasurable
  have hsand := fun ω => abs_integral_sandwich_sub_le (ρ := ν i) (hTs ω)
    (hUm.comp measurable_prodMk_left) (hVm.comp measurable_prodMk_left)
    (fun w => hVT (ω, w)) (fun w => hTU (ω, w)) (fun w => hU1 (ω, w)) (fun w => hV1 (ω, w))
    (le_refl (g ω)) (hgt ω) c
  -- the bad set
  have hbad : ∀ a : Ω → ℝ, (∀ ω, |a ω - c| ≤ (g ω).toReal + |∫ w, T (ω, w) ∂ν i - c|) →
      μ {ω | δ / 8 < |a ω - c|} ≤ ENNReal.ofReal (δ / 8) := by
    intro a ha
    calc μ {ω | δ / 8 < |a ω - c|}
        ≤ μ ({ω | ENNReal.ofReal (δ / 16) < condCoverGap μ (ν i) T ω} ∪
            {ω | δ / 16 < dist (condBLDist (ν i) (Y i) L ω) 0}) := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq] at hω
          by_cases hc1 : δ / 16 < (g ω).toReal
          · left
            show ENNReal.ofReal (δ / 16) < condCoverGap μ (ν i) T ω
            calc ENNReal.ofReal (δ / 16) < ENNReal.ofReal (g ω).toReal :=
                  (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hc1
              _ = g ω := ENNReal.ofReal_toReal (hgt ω)
              _ ≤ _ := hUV ω
          · right
            show δ / 16 < dist (condBLDist (ν i) (Y i) L ω) 0
            rw [Real.dist_eq, sub_zero]
            have := (ha ω).trans (add_le_add le_rfl (hcond i ω))
            have := le_abs_self (condBLDist (ν i) (Y i) L ω)
            linarith [not_lt.1 hc1]
      _ ≤ μ {ω | ENNReal.ofReal (δ / 16) < condCoverGap μ (ν i) T ω} +
            μ {ω | δ / 16 < dist (condBLDist (ν i) (Y i) L ω) 0} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 16) + ENNReal.ofReal (δ / 16) := add_le_add hi1 hi2
      _ = ENNReal.ofReal (δ / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- the integral bound
  have hint : ∀ a : Ω → ℝ, Measurable a → (∀ ω, |a ω| ≤ 1) →
      (∀ ω, |a ω - c| ≤ (g ω).toReal + |∫ w, T (ω, w) ∂ν i - c|) →
      ∫ ω, |a ω - c| ∂μ ≤ 3 * δ / 8 := by
    intro a ham ha1 ha
    have hc1 : |c| ≤ 1 := abs_integral_BL1_le_one hh
    have hb : ∀ ω, |a ω - c| ≤ 2 := fun ω => (abs_sub _ _).trans (by linarith [ha1 ω])
    have h3 := integral_abs_le_add_two_mul_measure (μ := μ) (ham.sub_const c) hb hδ8.le
    have h4 : (μ {ω | δ / 8 < |a ω - c|}).toReal ≤ δ / 8 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbad a ha)
      rwa [ENNReal.toReal_ofReal hδ8.le] at this
    linarith
  set a : Ω → ℝ := fun ω => ∫ w, U (ω, w) ∂ν i with hadef
  set b : Ω → ℝ := fun ω => ∫ w, V (ω, w) ∂ν i with hbdef
  have ham : Measurable a := hUm.stronglyMeasurable.integral_prod_right'.measurable
  have hbm : Measurable b := hVm.stronglyMeasurable.integral_prod_right'.measurable
  have hUi : Integrable U (μ.prod (ν i)) := Integrable.of_bound hUm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hU1 p)
  have hVi : Integrable V (μ.prod (ν i)) := Integrable.of_bound hVm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hV1 p)
  have ha1 : ∀ ω, |a ω| ≤ 1 := fun ω => by
    have := abs_integral_le_integral_abs (f := fun w => U (ω, w)) (μ := ν i)
    refine this.trans ?_
    calc ∫ w, |U (ω, w)| ∂ν i ≤ ∫ _w, (1 : ℝ) ∂ν i :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun w => hU1 (ω, w))
      _ = 1 := by simp
  have hb1 : ∀ ω, |b ω| ≤ 1 := fun ω => by
    have := abs_integral_le_integral_abs (f := fun w => V (ω, w)) (μ := ν i)
    refine this.trans ?_
    calc ∫ w, |V (ω, w)| ∂ν i ≤ ∫ _w, (1 : ℝ) ∂ν i :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun w => hV1 (ω, w))
      _ = 1 := by simp
  have hA := hint a ham ha1 fun ω => (hsand ω).1
  have hB := hint b hbm hb1 fun ω => (hsand ω).2
  have hup : outerExp (μ.prod (ν i)) T ≤ ∫ ω, a ω ∂μ := by
    rw [hadef, ← integral_prod U hUi]
    exact outerExp_le_integral hTb hUm hUi hTU
  have hlo : ∫ ω, b ω ∂μ ≤ outerExp (μ.prod (ν i)) T := by
    rw [hbdef, ← integral_prod V hVi]
    exact (integral_le_innerExp hTb hVm hVi hVT).trans (innerExp_le_outerExp hTb)
  have haI : Integrable a μ := Integrable.of_bound ham.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact ha1 ω)
  have hbI : Integrable b μ := Integrable.of_bound hbm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb1 ω)
  have hA' : ∫ ω, a ω ∂μ - c ≤ 3 * δ / 8 := by
    have : ∫ ω, a ω ∂μ - c = ∫ ω, (a ω - c) ∂μ := by
      rw [integral_sub haI (integrable_const c)]; simp
    rw [this]
    exact (integral_mono (haI.sub (integrable_const c)) (haI.sub (integrable_const c)).abs
      fun ω => le_abs_self _).trans hA
  have hB' : c - ∫ ω, b ω ∂μ ≤ 3 * δ / 8 := by
    have : c - ∫ ω, b ω ∂μ = ∫ ω, -(b ω - c) ∂μ := by
      rw [integral_neg, integral_sub hbI (integrable_const c)]; simp
    rw [this]
    exact (integral_mono (hbI.sub (integrable_const c)).neg (hbI.sub (integrable_const c)).abs
      fun ω => neg_le_abs _).trans hB
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Unconditional

/-! ### Transfer between the data-times-multiplier space and the canonical space of pairs -/

section Transfer

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (P : Measure 𝒳)
  [IsProbabilityMeasure P] (Q : Measure 𝒴) [IsProbabilityMeasure Q]

/-- **Perfectness of the pair map** (Lemma 1.2.5, p. 10, after rearranging the factors): on
`(𝒳^∞ × 𝒴ⁿ, P^∞ ⊗ Qⁿ)`, a map of the pairs `(ξᵢ, Xᵢ)_{i < n}` has the outer integral it has on
`((𝒴 × 𝒳)ⁿ, (Q ⊗ P)ⁿ)`. -/
theorem outerLIntegral_canonLaw_prod_pi_pairs {n : ℕ} (T : (Fin n → 𝒴 × 𝒳) → ℝ≥0∞) :
    outerLIntegral ((canonLaw P).prod (Measure.pi fun _ : Fin n => Q))
        (fun p => T fun i => (p.2 i, canonSample i p.1)) =
      outerLIntegral (Measure.pi fun _ : Fin n => Q.prod P) T := by
  set Pn := Measure.pi fun _ : Fin n => P
  set Qn := Measure.pi fun _ : Fin n => Q
  set e := MeasurableEquiv.arrowProdEquivProdArrow 𝒴 𝒳 (Fin n) with he
  have hep : MeasurePreserving e (Measure.pi fun _ : Fin n => Q.prod P) (Qn.prod Pn) :=
    measurePreserving_arrowProdEquivProdArrow 𝒴 𝒳 (Fin n) (fun _ => Q) (fun _ => P)
  set E : (ℕ → 𝒳) × (Fin n → 𝒴) ≃ᵐ ((Fin n → 𝒴) × (Fin n → 𝒳)) × (ℕ → 𝒳) :=
    (((MeasurableEquiv.prodCongr (seqSplitAt n) (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm)).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))) with hE
  have hEp : MeasurePreserving E ((canonLaw P).prod Qn) ((Qn.prod Pn).prod (canonLaw P)) :=
    ((((measurePreserving_seqSplitAt P n).prod (MeasurePreserving.id Qn)).trans
      (measurePreserving_prodAssoc Pn (canonLaw P) Qn)).trans
        ((MeasurePreserving.id Pn).prod Measure.measurePreserving_swap)).trans
      ((measurePreserving_prodAssoc Pn Qn (canonLaw P)).symm.trans
        ((Measure.measurePreserving_swap).prod (MeasurePreserving.id (canonLaw P))))
  have hfun : (fun p : (ℕ → 𝒳) × (Fin n → 𝒴) => T fun i => (p.2 i, canonSample i p.1)) =
      ((T ∘ e.symm) ∘ Prod.fst) ∘ E := by
    funext p
    rfl
  rw [hfun, outerLIntegral_comp_measurableEquiv E hEp, outerLIntegral_comp_fst,
    outerLIntegral_comp_measurableEquiv e.symm hep.symm]

/-- **Outer expectations of functions of the pairs** agree on `(𝒳^∞ × 𝒴ⁿ, P^∞ ⊗ Qⁿ)` and on the
canonical space `((𝒴 × 𝒳)^∞, (Q ⊗ P)^∞)` of the pairs (Lemma 1.2.5, p. 10). -/
theorem outerExp_canonLaw_prod_pi_pairs {n : ℕ} {g : (Fin n → 𝒴 × 𝒳) → ℝ}
    (hg : IsBoundedMap g) :
    outerExp ((canonLaw P).prod (Measure.pi fun _ : Fin n => Q))
        (fun p => g fun i => (p.2 i, canonSample i p.1)) =
      outerExp (canonLaw (Q.prod P)) (fun ω => g fun i : Fin n => canonSample i ω) := by
  rw [show (fun ω : ℕ → 𝒴 × 𝒳 => g fun i : Fin n => canonSample i ω) =
      fun ω => g (seqTake n ω) from rfl, outerExp_canonLaw_seqTake (Q.prod P) hg]
  obtain ⟨C, hC⟩ := hg
  have hg' : IsBoundedMap fun p : (ℕ → 𝒳) × (Fin n → 𝒴) =>
      g fun i => (p.2 i, canonSample i p.1) := ⟨C, fun p => hC _⟩
  have h0 : ∀ y, 0 ≤ g y + C := fun y => by linarith [neg_abs_le (g y), hC y]
  have key : outerExp ((canonLaw P).prod (Measure.pi fun _ : Fin n => Q))
        (fun p => g (fun i => (p.2 i, canonSample i p.1)) + C) =
      outerExp (Measure.pi fun _ : Fin n => Q.prod P) (fun y => g y + C) := by
    rw [outerExp_eq_toReal_outerLIntegral (hg'.add_const C) fun p => h0 _,
      outerExp_eq_toReal_outerLIntegral (IsBoundedMap.add_const ⟨C, hC⟩ C) h0]
    congr 1
    exact outerLIntegral_canonLaw_prod_pi_pairs P Q fun y => ENNReal.ofReal (g y + C)
  rwa [outerExp_add_const hg', outerExp_add_const ⟨C, hC⟩, add_left_inj] at key

/-- Weak convergence of maps of the pairs `(ξᵢ, Xᵢ)_{i < n}` is the same on
`(𝒳^∞ × 𝒴ⁿ, P^∞ ⊗ Qⁿ)` and on `((𝒴 × 𝒳)^∞, (Q ⊗ P)^∞)`. -/
theorem weakConv_canonLaw_prod_pi_pairs_iff {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {Z : ∀ n : ℕ, (Fin n → 𝒴 × 𝒳) → D} {l : Filter ℕ} {L : Measure D} :
    WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → 𝒴))
        (fun n => (canonLaw P).prod (Measure.pi fun _ : Fin n => Q))
        (fun n p => Z n fun i => (p.2 i, canonSample i p.1)) l L ↔
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => Z n fun i : Fin n => canonSample i ω) l L := by
  refine forall_congr' fun f => ?_
  have : ∀ n, outerExp ((canonLaw P).prod (Measure.pi fun _ : Fin n => Q))
      (fun p => f (Z n fun i => (p.2 i, canonSample i p.1))) =
      outerExp (canonLaw (Q.prod P)) fun ω => f (Z n fun i : Fin n => canonSample i ω) :=
    fun n => outerExp_canonLaw_prod_pi_pairs P Q (g := fun y => f (Z n y))
      (isBoundedMap_comp f (Z n))
  simp only [this]

end Transfer

/-! ### Theorem 2.9.6, (ii) ⇒ (i), and Theorem 3.7.1, (i) ⇔ (ii) -/

section Multiplier

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The centered multiplier process does not depend on the envelope that places it in
`ℓ^∞(𝓕)`. -/
theorem multProcCenteredLInf_congr_envelope {G H : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z)
    {n : ℕ} (z : Fin n → ℝ × 𝒳) :
    multProcCenteredLInf P hHi hH z = multProcCenteredLInf P hGi hG z := by
  ext f
  simp only [multProcCenteredLInf_apply]

/-- **Theorem 2.9.6, (ii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 271; proof p. 272): on
the canonical space `(𝒳^∞, P^∞)` with i.i.d. multipliers `ξ₁, …, ξₙ` with law `Q` on `(ℝⁿ, Qⁿ)`,
if the multiplier process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies
`sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0` and is asymptotically measurable jointly in the data
and the multipliers (`ProdCondWeakConvOuterProb`), for a tight Borel law `ν` on `ℓ^∞(𝓕)`, then
`𝓕` is `P`-Donsker (`IsDonskerL2`). The book's proof: (ii) gives the unconditional
`𝔾'ₙ ⇝ ν` on the product (`ProdCondWeakConvOuterProb.weakConv_prod`), which is transferred to
the canonical space of the pairs (`weakConv_canonLaw_prod_pi_pairs_iff`), and the converse of the
unconditional multiplier CLT (Theorem 2.9.2, `isDonskerL2_of_weakConv_multProcCenteredLInf`)
applies.

Deviations from the book: the class is pointwise measurable (Example 2.3.4, p. 174) with an
envelope `G ∈ L₂(P)` (the hypotheses of the library's converse of Theorem 2.9.2; the book needs
only measurable members). The process is placed in `ℓ^∞(𝓕)` through any integrable envelope
`H` (its values do not depend on `H`). The multipliers need only `E ξ² < ∞` and `E|ξ| > 0` (the
book: mean zero, variance one, `‖ξ‖_{2,1} < ∞`). The limit is any tight Borel law (the book:
the `P`-Brownian bridge, whose tightness is part of (ii)). -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {H : 𝒳 → ℝ} (hHi : Integrable H P)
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
    (Z := fun n z => multProcCenteredLInf P (hG2.integrable one_le_two) hG z)).1 (by
      simpa only [multProcCenteredLInf_congr_envelope (hG2.integrable one_le_two) hG hHi hH]
        using hw)
  exact isDonskerL2_of_weakConv_multProcCenteredLInf hpm hG2 hG Q hQ2 hQ1 htight hw'

/-- **Theorem 2.9.6** (van der Vaart and Wellner (2023), p. 271), both directions, for the book's
predicate `IsDonsker` (p. 130) on the canonical space: for a nonempty pointwise measurable class
(Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P)` and i.i.d. multipliers with mean zero,
variance one and `‖ξ‖_{2,1} < ∞`, `𝓕` is `P`-Donsker if and only if the multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges conditionally in outer probability, jointly
asymptotically measurable, to a tight Borel law (`ProdCondWeakConvOuterProb`). In the "only if"
direction the witness `ν` is the Donsker limit; the right side asks only for some tight limit
(the book: the `P`-Brownian bridge). Deviations: pointwise measurability and nonemptiness (the
book: measurable members only), and the `L₂(P)` envelope, which is needed only for the "if"
direction: the "only if" direction holds under an integrable envelope
(`IsDonsker.prodCondWeakConvOuterProb_multProcCenteredLInf`). The "if" direction is
`isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf`, which needs weaker multiplier
hypotheses. -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  constructor
  · intro hD
    obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
    have : IsProbabilityMeasure ν := hν
    exact ⟨ν, hν, htight, hD.prodCondWeakConvOuterProb_multProcCenteredLInf hpm
      (hG2.integrable one_le_two) hG hB hw Q hQ0 hQ1 hL⟩
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact (isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf hpm hG2 hG
      (hG2.integrable one_le_two) hG Q (memLp_id_two_of_lorentzNorm_ne_top Q hL)
      (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [hQ1]; exact one_pos)) htight
      h).isDonsker hpm.1 (hG2.integrable one_le_two) hG

/-- **Theorem 3.7.1, (ii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 494; the book: "an
immediate consequence of" Theorem 2.9.6): if the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` (multipliers i.i.d. with law `poissonMultLaw`, as
in `IsDonsker.prodCondWeakConvOuterProb_poissonMultProc`) converges conditionally in outer
probability, jointly asymptotically measurable, to a tight Borel law `ν`
(`ProdCondWeakConvOuterProb`), then `𝓕` is `P`-Donsker (`IsDonskerL2`). Deviations: as in
`isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf` (pointwise measurability and an
envelope in `L₂(P)`; the book: measurable members and a finite envelope). -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P)
      (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf hpm hG2 hG hHi hH poissonMultLaw
    (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
    (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [integral_sq_poissonMultLaw]; exact one_pos))
    htight h

/-- **Theorem 3.7.1, (i) ⇔ (ii)** (van der Vaart and Wellner (2023), p. 494), for the book's
predicate `IsDonsker` (p. 130): for a nonempty pointwise measurable class (Example 2.3.4,
p. 174) with an envelope `G ∈ L₂(P)`, `𝓕` is `P`-Donsker if and only if the Poisson multiplier
process `Ŷₙ` satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit; the limit may be any
tight Borel law (the book: the `P`-Brownian bridge). Deviations: the
`L₂(P)` envelope (the book: a finite envelope; the direction (i) ⇒ (ii) holds under a finite
envelope, `IsDonsker.exists_prodCondWeakConvOuterProb_poissonMultProc_and_bootProcLInf`),
pointwise measurability and nonemptiness. -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_poissonMultProc [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P)
        (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
        (fun n ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν :=
  isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf hpm hG2 hG poissonMultLaw
    integral_poissonMultLaw integral_sq_poissonMultLaw lorentzNorm_poissonMultLaw_ne_top

end Multiplier

/-! ### The comparison of the empirical and the bootstrap process in mean -/

section Comparison

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Mixing two independent samples coordinatewise along a fixed set `S` of indices
(`x` on `S`, `y` off `S`) preserves the product law: `(Pⁿ ⊗ Pⁿ) ∘ mix⁻¹ = Pⁿ`. -/
theorem measurePreserving_mixSample {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (S : Finset ι) :
    MeasurePreserving (fun p : (ι → 𝒳) × (ι → 𝒳) => fun i => if i ∈ S then p.1 i else p.2 i)
      ((Measure.pi fun _ : ι => P).prod (Measure.pi fun _ : ι => P))
      (Measure.pi fun _ : ι => P) := by
  have hmeas : Measurable fun p : (ι → 𝒳) × (ι → 𝒳) =>
      fun i => if i ∈ S then p.1 i else p.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    split_ifs
    exacts [(measurable_pi_apply i).comp measurable_fst,
      (measurable_pi_apply i).comp measurable_snd]
  refine ⟨hmeas, ?_⟩
  set e := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 𝒳 ι
  have hep : MeasurePreserving e (Measure.pi fun _ : ι => P.prod P)
      ((Measure.pi fun _ : ι => P).prod (Measure.pi fun _ : ι => P)) :=
    measurePreserving_arrowProdEquivProdArrow 𝒳 𝒳 ι (fun _ => P) (fun _ => P)
  set f : ι → 𝒳 × 𝒳 → 𝒳 := fun i => if i ∈ S then Prod.fst else Prod.snd with hf
  have hfm : ∀ i, Measurable (f i) := fun i => by
    simp only [hf]
    split_ifs
    exacts [measurable_fst, measurable_snd]
  have hcomp : (fun p : (ι → 𝒳) × (ι → 𝒳) => fun i => if i ∈ S then p.1 i else p.2 i) ∘ e =
      fun z i => f i (z i) := by
    funext z i
    simp only [Function.comp_apply, hf]
    split_ifs <;> rfl
  have hfP : ∀ i, (P.prod P).map (f i) = P := fun i => by
    simp only [hf]
    split_ifs
    · simp [Measure.map_fst_prod]
    · simp [Measure.map_snd_prod]
  have : ∀ i, SigmaFinite ((P.prod P).map (f i)) := fun i => by rw [hfP i]; infer_instance
  rw [← hep.map_eq, Measure.map_map hmeas e.measurable, hcomp,
    Measure.pi_map_pi (fun i => (hfm i).aemeasurable)]
  simp only [hfP]

/-- **Deleting terms decreases the mean of the supremum** (the step `E*‖U‖ ≤ E*‖U + V‖` for
independent zero-mean processes in the proof of Theorem 3.7.1, p. 496, applied conditionally
on the multinomial vector): for a countable class `𝓖` of measurable `P`-integrable functions,
coefficients `cᵢ` and a set `S` of indices,
`E sup_{g ∈ 𝓖} |∑_{i ∈ S} cᵢ (g(Xᵢ) − Pg)| ≤ E sup_{g ∈ 𝓖} |∑ᵢ cᵢ (g(Xᵢ) − Pg)|`
for `X₁, …, Xₙ` i.i.d. `P`. The proof writes the left sum as the mean over an independent copy
`Y` of the full sum at the mixed sample (`X` on `S`, `Y` off `S`; `measurePreserving_mixSample`),
so that only Jensen's inequality for the supremum is used. -/
theorem lintegral_iSup_enorm_sum_ite_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (h𝓖i : ∀ g ∈ 𝓖, Integrable g P) {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) :
    ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (if i ∈ S then c i else 0) * (g (x i) - ∫ z, g z ∂P)‖ₑ
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, c i * (g (x i) - ∫ z, g z ∂P)‖ₑ
        ∂(Measure.pi fun _ : Fin n => P) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set Φ : (Fin n → 𝒳) → ℝ≥0∞ := fun z => ⨆ g ∈ 𝓖, ‖∑ i, c i * (g (z i) - ∫ z, g z ∂P)‖ₑ
    with hΦdef
  have hΦ : Measurable Φ := Measurable.biSup _ h𝓖c fun g hg =>
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((h𝓖m g hg).comp (measurable_pi_apply i)).sub_const _)).eNorm
  set mix : (Fin n → 𝒳) × (Fin n → 𝒳) → Fin n → 𝒳 :=
    fun p i => if i ∈ S then p.1 i else p.2 i with hmix
  have hmp := measurePreserving_mixSample P S
  have hpt : ∀ x, (⨆ g ∈ 𝓖, ‖∑ i, (if i ∈ S then c i else 0) * (g (x i) - ∫ z, g z ∂P)‖ₑ) ≤
      ∫⁻ y, Φ (mix (x, y)) ∂Pn := by
    intro x
    refine iSup₂_le fun g hg => ?_
    have hint : ∀ i, Integrable (fun y : Fin n → 𝒳 =>
        c i * (g (mix (x, y) i) - ∫ z, g z ∂P)) Pn := fun i => by
      by_cases hi : i ∈ S
      · simp only [hmix, hi, ite_true]
        exact integrable_const _
      · simp only [hmix, hi, ite_false]
        exact ((integrable_comp_eval (h𝓖i g hg)).sub (integrable_const _)).const_mul _
    have hrep : ∑ i, (if i ∈ S then c i else 0) * (g (x i) - ∫ z, g z ∂P) =
        ∫ y, ∑ i, c i * (g (mix (x, y) i) - ∫ z, g z ∂P) ∂Pn := by
      rw [integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [hmix, hi, ite_true]
        simp
      · simp only [hmix, hi, ite_false, zero_mul]
        rw [integral_const_mul, integral_sub (integrable_comp_eval (h𝓖i g hg))
          (integrable_const _), integral_comp_eval (h𝓖m g hg).aestronglyMeasurable]
        simp
    have hkey : ∀ z : Fin n → 𝒳, ‖∑ i, c i * (g (z i) - ∫ z, g z ∂P)‖ₑ ≤ Φ z := fun z =>
      le_iSup₂_of_le g hg le_rfl
    rw [hrep]
    calc ‖∫ y, ∑ i, c i * (g (mix (x, y) i) - ∫ z, g z ∂P) ∂Pn‖ₑ
        ≤ ∫⁻ y, ‖∑ i, c i * (g (mix (x, y) i) - ∫ z, g z ∂P)‖ₑ ∂Pn :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, Φ (mix (x, y)) ∂Pn := lintegral_mono fun y => hkey (mix (x, y))
  calc _ ≤ ∫⁻ x, ∫⁻ y, Φ (mix (x, y)) ∂Pn ∂Pn := lintegral_mono hpt
    _ = ∫⁻ p, Φ (mix p) ∂(Pn.prod Pn) :=
        (lintegral_prod _ (hΦ.comp hmp.measurable).aemeasurable).symm
    _ = ∫⁻ z, Φ z ∂Pn := hmp.lintegral_comp hΦ

/-- The number of index maps `I : Fin n → Fin n` missing a given index `i` is `(n − 1)ⁿ`. -/
theorem sum_ite_forall_ne_eq {n : ℕ} (i : Fin n) :
    ∑ I : Fin n → Fin n, (if ∀ j, I j ≠ i then (1 : ℝ) else 0) = ((n : ℝ) - 1) ^ n := by
  have h1 : ∀ I : Fin n → Fin n, (if ∀ j, I j ≠ i then (1 : ℝ) else 0) =
      ∏ j, (if I j ≠ i then (1 : ℝ) else 0) := fun I => by
    rw [Finset.prod_boole]
    simp
  rw [Finset.sum_congr rfl fun I _ => h1 I, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
      (f := fun _ k => if k ≠ i then (1 : ℝ) else 0)]
  have h2 : ∀ k : Fin n, (if k ≠ i then (1 : ℝ) else 0) = 1 - if k = i then 1 else 0 :=
    fun k => by split_ifs <;> simp_all
  simp only [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.prod_const]

/-- **The probability that an index is not drawn** (proof of Theorem 3.7.1, p. 496: each
`M_{ni}` is binomial `(n, 1/n)`, so `P(M_{ni} = 0) = (1 − 1/n)ⁿ`), as an averaging identity:
`(1 − 1/n)ⁿ ∑ᵢ aᵢ = n⁻ⁿ ∑_I ∑ᵢ 1{i ∉ range I} aᵢ`. -/
theorem one_sub_inv_pow_mul_sum_eq {n : ℕ} (a : Fin n → ℝ) :
    (1 - (n : ℝ)⁻¹) ^ n * ∑ i, a i =
      ((n : ℝ) ^ n)⁻¹ * ∑ I : Fin n → Fin n, ∑ i, (if ∀ j, I j ≠ i then a i else 0) := by
  have hc : ∀ i, ∑ I : Fin n → Fin n, (if ∀ j, I j ≠ i then a i else 0) =
      a i * ((n : ℝ) - 1) ^ n := fun i => by
    rw [← sum_ite_forall_ne_eq i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hc i, ← Finset.sum_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (1 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / n by field_simp, div_pow]
  field_simp

/-- **The bootstrap sum through the multinomial counts**: with `M_i = #{j : I j = i}`,
`∑ᵢ (1 − Mᵢ)(g(xᵢ) − c) = −∑ⱼ (g(x_{I j}) − n⁻¹ ∑ᵢ g(xᵢ))` for every constant `c`. -/
theorem sum_one_sub_count_mul_eq {n : ℕ} (I : Fin n → Fin n) (a : Fin n → ℝ) (c : ℝ) :
    ∑ i, (1 - ((Finset.univ.filter fun j => I j = i).card : ℝ)) * (a i - c) =
      -∑ j, (a (I j) - (n : ℝ)⁻¹ * ∑ i, a i) := by
  have hcount : ∀ b : Fin n → ℝ,
      ∑ i, ((Finset.univ.filter fun j => I j = i).card : ℝ) * b i = ∑ j, b (I j) := fun b => by
    rw [← Finset.sum_fiberwise' Finset.univ I b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := hcount a
  have h2 := hcount fun _ => 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  simp only [sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, h1, h2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- **The comparison of the empirical and the bootstrap process in mean** (van der Vaart and
Wellner (2023), proof of Theorem 3.7.1, p. 496, display
`(1 − 1/n)ⁿ E*√n‖𝔾ₙ‖_𝓕 ≤ E*√n‖Ĝₙ‖_𝓕`): for a countable class `𝓖` of measurable `P`-integrable
functions and `X₁, …, Xₙ` i.i.d. `P`, with bootstrap indices `I` uniform on `Fin n → Fin n`,
`(1 − 1/n)ⁿ E sup_g |∑ᵢ (g(Xᵢ) − Pg)| ≤ E sup_g |∑ⱼ (g(X_{I j}) − ℙₙ g)|`. The proof is the
book's: average the indicators `1{Mᵢ = 0}` over `I` (`one_sub_inv_pow_mul_sum_eq`), use
Jensen's inequality for the supremum, and add the terms with `Mᵢ ≥ 1`, which are independent of
the others and have mean zero given `I` (`lintegral_iSup_enorm_sum_ite_le`). No envelope is
needed. -/
theorem ofReal_one_sub_inv_pow_mul_lintegral_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (h𝓖i : ∀ g ∈ 𝓖, Integrable g P) (n : ℕ) :
    ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) *
        ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P) ≤
      ∫⁻ x, ∫⁻ I, ⨆ g ∈ 𝓖, ‖∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))‖ₑ
        ∂(unifLaw (id : (Fin n → Fin n) → _)) ∂(Measure.pi fun _ : Fin n => P) := by
  classical
  set Pn := Measure.pi fun _ : Fin n => P
  set S : (Fin n → Fin n) → Finset (Fin n) := fun I =>
    Finset.univ.filter fun i => ∀ j, I j ≠ i with hS
  set c : (Fin n → Fin n) → Fin n → ℝ := fun I i =>
    1 - ((Finset.univ.filter fun j => I j = i).card : ℝ) with hc
  have hcS : ∀ I i, (if i ∈ S I then c I i else 0) = if ∀ j, I j ≠ i then 1 else 0 := by
    intro I i
    by_cases h : ∀ j, I j ≠ i
    · simp [hS, hc, h]
    · simp [hS, h]
  set Ψ : (Fin n → Fin n) → (Fin n → 𝒳) → ℝ≥0∞ := fun I x =>
    ⨆ g ∈ 𝓖, ‖∑ i, (if i ∈ S I then c I i else 0) * (g (x i) - ∫ z, g z ∂P)‖ₑ with hΨ
  have hΨm : ∀ I, Measurable (Ψ I) := fun I => Measurable.biSup _ h𝓖c fun g hg =>
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((h𝓖m g hg).comp (measurable_pi_apply i)).sub_const _)).eNorm
  have hcard : (Fintype.card (Fin n → Fin n) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) ^ n) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  -- the pointwise averaging step
  have hpt : ∀ x, ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) *
      (⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ) ≤
      (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ * ∑ I, Ψ I x := by
    intro x
    simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun g hg => ?_
    have hq : 0 ≤ (1 - (n : ℝ)⁻¹) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact pow_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast hn))) _
    have hid := one_sub_inv_pow_mul_sum_eq (fun i => g (x i) - ∫ z, g z ∂P)
    have hB : ∀ I, ∑ i, (if ∀ j, I j ≠ i then g (x i) - ∫ z, g z ∂P else 0) =
        ∑ i, (if i ∈ S I then c I i else 0) * (g (x i) - ∫ z, g z ∂P) := fun I =>
      Finset.sum_congr rfl fun i _ => by rw [hcS]; split_ifs <;> simp
    simp only [hB] at hid
    rw [← Real.eNorm_of_nonneg hq, ← eNorm_mul, hid, eNorm_mul]
    have hpos : 0 < (n : ℝ) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact pow_pos (by exact_mod_cast hn) n
    have hnn : (0 : ℝ) ≤ ((n : ℝ) ^ n)⁻¹ := (inv_pos.2 hpos).le
    rw [Real.eNorm_of_nonneg hnn, ENNReal.ofReal_inv_of_pos hpos, ← hcard]
    gcongr
    have hkey : ∀ I, ‖∑ i, (if i ∈ S I then c I i else 0) * (g (x i) - ∫ z, g z ∂P)‖ₑ ≤
        Ψ I x := fun I => le_iSup₂_of_le g hg le_rfl
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => hkey I)
  set Ψc : (Fin n → Fin n) → (Fin n → 𝒳) → ℝ≥0∞ := fun I x =>
    ⨆ g ∈ 𝓖, ‖∑ i, c I i * (g (x i) - ∫ z, g z ∂P)‖ₑ with hΨc
  have hΨcm : ∀ I, Measurable (Ψc I) := fun I => Measurable.biSup _ h𝓖c fun g hg =>
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((h𝓖m g hg).comp (measurable_pi_apply i)).sub_const _)).eNorm
  have hcardt : (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (by simp)
  calc ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) *
        ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂Pn
      = ∫⁻ x, ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) *
          ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂Pn :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x, (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ * ∑ I, Ψ I x ∂Pn := lintegral_mono hpt
    _ = (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ * ∑ I, ∫⁻ x, Ψ I x ∂Pn := by
        rw [lintegral_const_mul' _ _ hcardt, lintegral_finsetSum _ fun I _ => hΨm I]
    _ ≤ (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ * ∑ I, ∫⁻ x, Ψc I x ∂Pn := by
        refine mul_le_mul_right (Finset.sum_le_sum fun I _ => ?_) _
        exact lintegral_iSup_enorm_sum_ite_le P h𝓖c h𝓖m h𝓖i (S I) (c I)
    _ = ∫⁻ x, (Fintype.card (Fin n → Fin n) : ℝ≥0∞)⁻¹ * ∑ I, Ψc I x ∂Pn := by
        rw [lintegral_const_mul' _ _ hcardt, lintegral_finsetSum _ fun I _ => hΨcm I]
    _ = _ := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_unifLaw]
        congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        refine iSup_congr fun g => iSup_congr fun _ => ?_
        simp only [hc, id]
        rw [sum_one_sub_count_mul_eq I (fun i => g (x i)) (∫ z, g z ∂P), eNorm_neg]

end Comparison

/-! ### Theorem 3.7.1 (iii) gives the Glivenko–Cantelli property -/

section GlivenkoCantelli

/-- `(1 − 1/n)ⁿ ≥ e⁻²` for `n ≥ 2` (from `1 − t ≥ e^{−2t}` for `0 ≤ t ≤ 1/2`). -/
theorem exp_neg_two_le_one_sub_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (1 - (n : ℝ)⁻¹) ^ n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set t := (n : ℝ)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 2⁻¹ := inv_anti₀ two_pos hn2
  have h1 : Real.exp (-(2 * t)) ≤ 1 - t := by
    have h := Real.add_one_le_exp (2 * t)
    rw [Real.exp_neg]
    calc (Real.exp (2 * t))⁻¹ ≤ (2 * t + 1)⁻¹ := inv_anti₀ (by positivity) h
      _ ≤ 1 - t := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith
  calc Real.exp (-2) = Real.exp (-(2 * t)) ^ n := by
        rw [← Real.exp_natCast_mul]
        congr 1
        rw [ht]
        field_simp
    _ ≤ (1 - t) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- **Uniform integrability from a bounded second moment**: if `∫ Yᵢ² ≤ C < ∞` and `Yᵢ → 0` in
probability, then `∫ Yᵢ → 0` (from `Y ≤ a + Y²/K + K 1{Y > a}`). -/
theorem tendsto_lintegral_of_lintegral_sq_le {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Y : ∀ i, Ω i → ℝ≥0∞} (hY : ∀ i, Measurable (Y i)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h2 : ∀ i, ∫⁻ ω, Y i ω ^ 2 ∂μ i ≤ C)
    (hp : ∀ e : ℝ, 0 < e → Tendsto (fun i => μ i {ω | ENNReal.ofReal e < Y i ω}) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, Y i ω ∂μ i) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  set a := ENNReal.ofReal (r / 3) with ha
  have ha0 : 0 < a := ENNReal.ofReal_pos.2 (by positivity)
  set k : ℝ := 3 * C.toReal / r + 1 with hk
  have hk0 : 0 < k := by positivity
  set K := ENNReal.ofReal k with hK
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 hk0).ne'
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCK : C / K ≤ a := by
    rw [← ENNReal.ofReal_toReal hC, hK, ← ENNReal.ofReal_div_of_pos hk0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hk0, hk]
    have := C.toReal_nonneg
    field_simp
    nlinarith
  have hpt : ∀ i ω, Y i ω ≤ a + Y i ω ^ 2 / K +
      K * {ω | a < Y i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro i ω
    by_cases h1 : Y i ω ≤ a
    · exact le_add_right (le_add_right h1)
    · push Not at h1
      rw [indicator_of_mem (show ω ∈ {ω | a < Y i ω} from h1), mul_one]
      by_cases h2 : Y i ω ≤ K
      · exact le_add_left h2
      · push Not at h2
        refine le_add_right (le_add_left ?_)
        rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), sq]
        exact mul_le_mul' le_rfl h2.le
  have hev := (ENNReal.tendsto_nhds_zero.1 (hp (r / 3) (by positivity))) (a / K)
    (ENNReal.div_pos ha0.ne' hKt)
  filter_upwards [hev] with i hi
  have hAm : MeasurableSet {ω | a < Y i ω} := measurableSet_lt measurable_const (hY i)
  calc ∫⁻ ω, Y i ω ∂μ i
      ≤ ∫⁻ ω, (a + Y i ω ^ 2 / K + K * {ω | a < Y i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω)
          ∂μ i := lintegral_mono (hpt i)
    _ = a + (∫⁻ ω, Y i ω ^ 2 ∂μ i) / K + K * μ i {ω | a < Y i ω} := by
        rw [lintegral_add_right _ ((measurable_const.indicator hAm).const_mul K),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul K (measurable_const.indicator hAm), lintegral_indicator_const hAm,
          one_mul]
        congr 2
        simp only [div_eq_mul_inv]
        exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hK0)
    _ ≤ a + C / K + K * (a / K) := by gcongr; exact h2 i
    _ ≤ a + a + a := by
        gcongr
        rw [ENNReal.mul_div_cancel hK0 hKt]
    _ = ENNReal.ofReal r := by
        rw [ha, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ η := hrη.le


attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `√n ‖Ĝₙ‖_𝓖 = sup_{g ∈ 𝓖} |∑ⱼ (g(x_{I j}) − ℙₙ g)|` at the sample `x` and the bootstrap indices
`I`, in extended values. -/
noncomputable def bootSupSum (𝓖 : Set (𝒳 → ℝ)) {n : ℕ} (x : Fin n → 𝒳) (I : Fin n → Fin n) :
    ℝ≥0∞ :=
  ⨆ g ∈ 𝓖, ‖∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))‖ₑ

theorem measurable_bootSupSum {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (n : ℕ) :
    Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => bootSupSum 𝓖 p.1 p.2 :=
  measurable_from_prod_countable_left fun _I => Measurable.biSup _ h𝓖c fun g hg =>
    (Finset.measurable_sum _ fun _j _ => ((h𝓖m g hg).comp (measurable_pi_apply _)).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (h𝓖m g hg).comp (measurable_pi_apply i)))).eNorm

omit [MeasurableSpace 𝒳] in
/-- The envelope bound `√n ‖Ĝₙ‖_𝓖 ≤ ∑ⱼ H(x_{I j}) + ∑ᵢ H(xᵢ)`. -/
theorem bootSupSum_le {𝓖 : Set (𝒳 → ℝ)} {H : 𝒳 → ℝ} (hH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z)
    {n : ℕ} (x : Fin n → 𝒳) (I : Fin n → Fin n) :
    bootSupSum 𝓖 x I ≤ ENNReal.ofReal (∑ j, H (x (I j)) + ∑ i, H (x i)) := by
  refine iSup₂_le fun g hg => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := (n : ℝ)⁻¹ * ∑ i, g (x i) with hmdef
  have hm : (n : ℝ) * |m| ≤ ∑ i, H (x i) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hmdef, abs_mul, abs_inv, Nat.abs_cast, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hH g hg _)
  calc |∑ j, (g (x (I j)) - m)| ≤ ∑ j, |g (x (I j)) - m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|g (x (I j))| + |m|) := Finset.sum_le_sum fun j _ => abs_sub _ _
    _ = ∑ j, |g (x (I j))| + n * |m| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun j _ => hH g hg _) hm

/-- `(n⁻¹ (∑ aⱼ + ∑ bᵢ))² ≤ 2n⁻¹ ∑ aⱼ² + 2n⁻¹ ∑ bᵢ²`. -/
theorem sq_inv_mul_sum_add_sum_le {n : ℕ} (a b : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * (∑ j, a j + ∑ i, b i)) ^ 2 ≤
      2 * (n : ℝ)⁻¹ * ∑ j, a j ^ 2 + 2 * (n : ℝ)⁻¹ * ∑ i, b i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  have hb := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
  simp only [Finset.card_univ, Fintype.card_fin] at ha hb
  set A := ∑ j, a j
  set B := ∑ i, b i
  have h2 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  rw [mul_pow, inv_pow]
  calc ((n : ℝ) ^ 2)⁻¹ * (A + B) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * A ^ 2 + 2 * B ^ 2) := by gcongr
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * ((n : ℝ) * ∑ j, a j ^ 2) + 2 * ((n : ℝ) * ∑ i, b i ^ 2)) := by
        gcongr
    _ = _ := by field_simp

/-- **The second moment of `n^{-1/2} ‖Ĝₙ‖_𝓖`** (the `p = 2` case of the Hölder bound in the proof
of Theorem 3.7.1, p. 495): `E (n⁻¹ √n ‖Ĝₙ‖_𝓖)² ≤ 4 P H²` for a measurable envelope `H` of `𝓖`,
under `Pⁿ` times the uniform law of the bootstrap indices. -/
theorem lintegral_sq_ofReal_inv_mul_bootSupSum_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} {H : 𝒳 → ℝ} (hHm : Measurable H) (hH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z)
    (n : ℕ) :
    ∫⁻ p, (ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2) ^ 2
        ∂((Measure.pi fun _ : Fin n => P).prod (unifLaw (id : (Fin n → Fin n) → _))) ≤
      4 * ∫⁻ z, ENNReal.ofReal (H z ^ 2) ∂P := by
  set Pn := Measure.pi fun _ : Fin n => P
  set U := unifLaw (id : (Fin n → Fin n) → _)
  set m2 := ∫⁻ z, ENNReal.ofReal (H z ^ 2) ∂P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹ := by positivity
  have hpt : ∀ p : (Fin n → 𝒳) × (Fin n → Fin n),
      (ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2) ^ 2 ≤
        ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ j, ENNReal.ofReal (H (p.1 (p.2 j)) ^ 2) +
        ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ i, ENNReal.ofReal (H (p.1 i) ^ 2) := by
    intro p
    set v := (n : ℝ)⁻¹ * (∑ j, H (p.1 (p.2 j)) + ∑ i, H (p.1 i))
    have hsq : ENNReal.ofReal v ^ 2 ≤ ENNReal.ofReal (v ^ 2) := by
      rcases le_total 0 v with hv | hv
      · rw [ENNReal.ofReal_pow hv]
      · rw [ENNReal.ofReal_of_nonpos hv]
        simp
    calc (ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2) ^ 2
        ≤ (ENNReal.ofReal (n : ℝ)⁻¹ *
            ENNReal.ofReal (∑ j, H (p.1 (p.2 j)) + ∑ i, H (p.1 i))) ^ 2 := by
          gcongr
          exact bootSupSum_le hH p.1 p.2
      _ = ENNReal.ofReal v ^ 2 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _))]
      _ ≤ ENNReal.ofReal (v ^ 2) := hsq
      _ ≤ ENNReal.ofReal (2 * (n : ℝ)⁻¹ * ∑ j, H (p.1 (p.2 j)) ^ 2 +
            2 * (n : ℝ)⁻¹ * ∑ i, H (p.1 i) ^ 2) :=
          ENNReal.ofReal_le_ofReal (sq_inv_mul_sum_add_sum_le _ _)
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
            ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hHe : ∀ k : Fin n, Measurable fun x : Fin n → 𝒳 => ENNReal.ofReal (H (x k) ^ 2) :=
    fun k => ((hHm.comp (measurable_pi_apply k)).pow_const 2).ennreal_ofReal
  have hev : ∀ k : Fin n, ∫⁻ x, ENNReal.ofReal (H (x k) ^ 2) ∂Pn = m2 := fun k =>
    (measurePreserving_eval (fun _ : Fin n => P) k).lintegral_comp
      ((hHm.pow_const 2).ennreal_ofReal)
  have hmj : ∀ j, Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) =>
      ENNReal.ofReal (H (p.1 (p.2 j)) ^ 2) := fun j =>
    measurable_from_prod_countable_left fun I => hHe (I j)
  have hmi : ∀ i, Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) =>
      ENNReal.ofReal (H (p.1 i) ^ 2) := fun i => (hHe i).comp measurable_fst
  have hj : ∀ j, ∫⁻ p, ENNReal.ofReal (H (p.1 (p.2 j)) ^ 2) ∂(Pn.prod U) = m2 := fun j => by
    rw [lintegral_prod_symm _ (hmj j).aemeasurable]
    simp only [hev, lintegral_const, measure_univ, mul_one]
  have hi : ∀ i, ∫⁻ p, ENNReal.ofReal (H (p.1 i) ^ 2) ∂(Pn.prod U) = m2 := fun i => by
    rw [lintegral_prod_symm _ (hmi i).aemeasurable]
    simp only [hev, lintegral_const, measure_univ, mul_one]
  have hcn : ENNReal.ofReal (2 * (n : ℝ)⁻¹) * (n : ℝ≥0∞) = 2 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc,
      show 2 * (n : ℝ)⁻¹ * n = 2 by field_simp, ENNReal.ofReal_ofNat]
  calc _ ≤ ∫⁻ p, (ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ j, ENNReal.ofReal (H (p.1 (p.2 j)) ^ 2) +
        ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ i, ENNReal.ofReal (H (p.1 i) ^ 2)) ∂(Pn.prod U) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ _j : Fin n, m2 +
          ENNReal.ofReal (2 * (n : ℝ)⁻¹) * ∑ _i : Fin n, m2 := by
        rw [lintegral_add_left ((Finset.measurable_sum _ fun j _ => hmj j).const_mul _),
          lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hmj j),
          lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
          lintegral_finsetSum _ fun j _ => hmj j, lintegral_finsetSum _ fun i _ => hmi i]
        simp only [hj, hi]
    _ = 4 * m2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, hcn]
        ring


omit [MeasurableSpace 𝒳] in
/-- `√n ‖Ĝₙ‖_𝓖 ≤ √n ‖Ĝₙ‖_{ℓ^∞(𝓕)}` for `𝓖 ⊆ 𝓕`. -/
theorem bootSupSum_le_ofReal_sqrt_mul_enorm {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) (I : Fin n → Fin n) :
    bootSupSum 𝓖 x I ≤ ENNReal.ofReal √(n : ℝ) * ‖bootProcLInf hG x I‖ₑ := by
  refine iSup₂_le fun g hg => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hval := bootProcLInf_apply hG x I ⟨g, h𝓖𝓕 hg⟩
  have hle := abs_apply_le_norm (bootProcLInf hG x I) ⟨g, h𝓖𝓕 hg⟩
  rw [hval] at hle
  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul hs.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : |∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))| =
      √(n : ℝ) * |(√(n : ℝ))⁻¹ * ∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))| := by
    rw [abs_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_left hle hs.le

/-- The first `n` coordinates of `(𝒳^∞, P^∞)` have law `Pⁿ`. -/
theorem map_canonLaw_seqTake (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    (canonLaw P).map (seqTake n) = Measure.pi fun _ : Fin n => P := by
  rw [show seqTake n = Prod.fst ∘ seqSplitAt (𝒳 := 𝒳) n from rfl,
    ← Measure.map_map measurable_fst (seqSplitAt n).measurable,
    (measurePreserving_seqSplitAt P n).map_eq, Measure.map_fst_prod]
  simp

/-- **`n^{-1/2} ‖Ĝₙ‖_𝓖 → 0` in probability** when the bootstrap process converges weakly
(unconditionally) on the product of the canonical space and the bootstrap indices (proof of
Theorem 3.7.1, p. 495: "the sequence `n^{-1/2}‖Ĝₙ‖_𝓕` converges (unconditionally) to zero in
outer probability"), for a countable class `𝓖 ⊆ 𝓕` of measurable functions. The limit need not be
tight: `ν(‖z‖ ≥ M) → 0` as `M → ∞` for every Borel probability measure. -/
theorem tendsto_measure_lt_ofReal_inv_mul_bootSupSum (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin n => P).prod
      (unifLaw (id : (Fin n → Fin n) → _))) {p | ENNReal.ofReal e <
        ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2}) atTop (𝓝 0) := by
  set F : ℕ → Set (LInf 𝓕) := fun M => {z | (M : ℝ) ≤ ‖z‖} with hFdef
  have hFc : ∀ M, IsClosed (F M) := fun M => isClosed_le continuous_const continuous_norm
  have hFν : Tendsto (fun M => ν (F M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := F)
      (fun M => (hFc M).measurableSet.nullMeasurableSet)
      (fun M M' hMM' z hz => (show (M : ℝ) ≤ ‖z‖ from le_trans (by exact_mod_cast hMM') hz))
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ M, F M) = ∅ := by
      ext z
      simp only [mem_iInter, hFdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt _
    rwa [hempty, measure_empty] at h
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨M, hM⟩ := (hFν.eventually (gt_mem_nhds hη)).exists
  have hlim := hw.limsup_measure_le_of_isClosed (hFc M)
  have h1 := eventually_lt_of_limsup_lt (hlim.trans_lt hM)
  have h2 : ∀ᶠ n : ℕ in atTop, (M : ℝ) / e ≤ √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈((M : ℝ) / e) ^ 2⌉₊] with n hn
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn3
  set A := {p : (Fin n → 𝒳) × (Fin n → Fin n) | ENNReal.ofReal e <
    ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2}
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_bootSupSum h𝓖c h𝓖m n).const_mul _)
  set φ : (ℕ → 𝒳) × (Fin n → Fin n) → (Fin n → 𝒳) × (Fin n → Fin n) :=
    Prod.map (seqTake n) id
  have hφ : Measurable φ :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMap measurable_id
  have hmap : ((canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _))).map φ =
      (Measure.pi fun _ : Fin n => P).prod (unifLaw (id : (Fin n → Fin n) → _)) := by
    have hseqm : Measurable (seqTake (𝒳 := 𝒳) n) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h := Measure.map_prod_map (canonLaw P) (unifLaw (id : (Fin n → Fin n) → _)) hseqm
      measurable_id
    rw [map_canonLaw_seqTake, Measure.map_id] at h
    exact h.symm
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn3)
  rw [← hmap, Measure.map_apply hφ hAm]
  refine le_trans (measure_mono fun p hp => ?_) hn1.le
  simp only [A, φ, mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id] at hp ⊢
  have hb := bootSupSum_le_ofReal_sqrt_mul_enorm h𝓖𝓕 hG (seqTake n p.1) p.2
  have hlt : ENNReal.ofReal e < ENNReal.ofReal ((n : ℝ)⁻¹ * √(n : ℝ) *
      ‖bootProcLInf hG (seqTake n p.1) p.2‖) := by
    refine hp.trans_le ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
      mul_assoc]
    gcongr
  rw [ENNReal.ofReal_lt_ofReal_iff'] at hlt
  have hinv : (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ))⁻¹ := by
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
    calc (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ) * √(n : ℝ))⁻¹ * √(n : ℝ) := by rw [hsq]
      _ = (√(n : ℝ))⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  have hlt' := hlt.1
  rw [hinv, lt_inv_mul_iff₀ hs] at hlt'
  show (M : ℝ) ≤ ‖bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2‖
  exact ((div_le_iff₀ he).1 hn2).trans hlt'.le


/-- The supremum `‖∑_{j ∈ s} (δ_{y_j} − P)‖_𝓖 = sup_{g ∈ 𝓖} |∑_{j ∈ s} (g(y_j) − Pg)|`, in
`[0, ∞]`. -/
noncomputable def centeredSumSup (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) {ι : Type*} (s : Finset ι)
    (y : ι → 𝒳) : ℝ≥0∞ :=
  ⨆ g ∈ 𝓖, ‖∑ j ∈ s, (g (y j) - ∫ z, g z ∂P)‖ₑ

/-- **Statement (iii) of Theorem 3.7.1 gives the Glivenko–Cantelli property in mean** (proof of
Theorem 3.7.1, pp. 495–496: `𝓕` is Glivenko–Cantelli in outer mean): if the bootstrap process
converges weakly (unconditionally) on the product, then `n⁻¹ E‖∑_{i ≤ n} (δ_{Xᵢ} − P)‖_𝓖 → 0`
for every countable `𝓖 ⊆ 𝓕` of measurable integrable functions. It is the first part of the proof
of `isGlivenkoCantelli_of_weakConv_bootProcLInf`. The envelope
`G ∈ L₂(P)` plays the role of the book's preliminary assumption `P*Fᵖ < ∞` for some `p > 1`. -/
theorem tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (h𝓖i : ∀ g ∈ 𝓖, Integrable g P) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    Tendsto (fun L : ℕ => ENNReal.ofReal (L : ℝ)⁻¹ *
      ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)) atTop
        (𝓝 0) := by
  -- a measurable envelope of `𝓖` below `|G|`
  set S : 𝒳 → ℝ≥0∞ := fun z => ⨆ g ∈ 𝓖, ‖g z‖ₑ with hSdef
  have hSG : ∀ z, S z ≤ ENNReal.ofReal (G z) := fun z => iSup₂_le fun g hg => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hG g (h𝓖𝓕 hg) z)
  set H : 𝒳 → ℝ := fun z => (S z).toReal with hHdef
  have hHm : Measurable H :=
    (Measurable.biSup _ h𝓖c fun g hg => (h𝓖m g hg).eNorm).ennreal_toReal
  have hH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z := fun g hg z => by
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hSG z))
      (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) => ‖g z‖ₑ) g hg le_rfl)
  have hH2 : ∀ z, ENNReal.ofReal (H z ^ 2) ≤ ENNReal.ofReal (G z ^ 2) := fun z => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ H z := ENNReal.toReal_nonneg
    have h1 : H z ≤ |G z| := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSG z)).trans
      (by rw [ENNReal.toReal_ofReal']; exact max_le (le_abs_self _) (abs_nonneg _))
    rw [← sq_abs (G z)]
    exact pow_le_pow_left₀ h0 h1 2
  set m2 := ∫⁻ z, ENNReal.ofReal (H z ^ 2) ∂P
  have hm2 : 4 * m2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ne_top_of_le_ne_top hG2.integrable_sq.lintegral_lt_top.ne (lintegral_mono hH2))
  -- `n^{-1/2} ‖Ĝₙ‖_𝓖 → 0` in mean
  set Y : ∀ n : ℕ, (Fin n → 𝒳) × (Fin n → Fin n) → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2 with hYdef
  have hY : Tendsto (fun n => ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
      (unifLaw (id : (Fin n → Fin n) → _)))) atTop (𝓝 0) :=
    tendsto_lintegral_of_lintegral_sq_le
      (fun n => (measurable_bootSupSum h𝓖c h𝓖m n).const_mul _) hm2
      (fun n => lintegral_sq_ofReal_inv_mul_bootSupSum_le P hHm hH n)
      (fun e he => tendsto_measure_lt_ofReal_inv_mul_bootSupSum P h𝓖𝓕 h𝓖c h𝓖m hG hw he)
  -- the comparison gives `E ‖ℙₙ − P‖_𝓖 → 0`
  set D : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (n : ℝ)⁻¹ *
    ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P) with hDdef
  have hDle : ∀ n, 2 ≤ n → D n ≤ ENNReal.ofReal (Real.exp 2) *
      ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
        (unifLaw (id : (Fin n → Fin n) → _))) := by
    intro n hn
    have hK := ofReal_one_sub_inv_pow_mul_lintegral_le P h𝓖c h𝓖m h𝓖i n
    have hprod : ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
        (unifLaw (id : (Fin n → Fin n) → _))) = ENNReal.ofReal (n : ℝ)⁻¹ *
        ∫⁻ x, ∫⁻ I, bootSupSum 𝓖 x I ∂(unifLaw (id : (Fin n → Fin n) → _))
          ∂(Measure.pi fun _ : Fin n => P) := by
      rw [lintegral_const_mul _ (measurable_bootSupSum h𝓖c h𝓖m n),
        lintegral_prod _ (measurable_bootSupSum h𝓖c h𝓖m n).aemeasurable]
    have hq := ENNReal.ofReal_le_ofReal (exp_neg_two_le_one_sub_inv_pow hn)
    have he : ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    calc D n = ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-2)) * D n := by
          rw [he, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) * D n) := by
          rw [mul_assoc]
          gcongr
      _ = ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (n : ℝ)⁻¹ *
            (ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) * ∫⁻ x, ⨆ g ∈ 𝓖,
              ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P))) := by
          rw [hDdef]
          ring
      _ ≤ _ := by
          rw [hprod]
          gcongr
          exact hK
  have hD : Tendsto D atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul hY (Or.inr (ENNReal.ofReal_ne_top
      (r := Real.exp 2)))
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hDle n hn
  exact hD

/-- **Glivenko–Cantelli from the unconditional weak convergence of the bootstrap process**
(van der Vaart and Wellner (2023), proof of Theorem 3.7.1, (iii) ⇒ (i), pp. 495–496, first part:
"Conclude that `𝓕` is Glivenko–Cantelli in outer mean ... a martingale argument shows that `𝓕`
is Glivenko–Cantelli almost surely"): if the Efron bootstrap process `Ĝₙ` converges weakly in
`ℓ^∞(𝓕)` (unconditionally, on the product of `(𝒳^∞, P^∞)` and the uniform law of the bootstrap
indices) to a Borel probability measure, then `𝓕` is `P`-Glivenko–Cantelli. The steps are the
book's: `n^{-1/2}‖Ĝₙ‖_𝓕 → 0` in probability (`tendsto_measure_lt_ofReal_inv_mul_bootSupSum`) and
in mean by a moment bound (`lintegral_sq_ofReal_inv_mul_bootSupSum_le`,
`tendsto_lintegral_of_lintegral_sq_le`); the comparison
`(1 − 1/n)ⁿ E‖𝔾ₙ‖_𝓕 ≤ E‖Ĝₙ‖_𝓕` (`ofReal_one_sub_inv_pow_mul_lintegral_le`) gives
`E‖ℙₙ − P‖_𝓕 → 0` (`tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf`); Lemma 2.4.6
(`IsWeakGlivenkoCantelli.isGlivenkoCantelli`) upgrades it to almost sure convergence.

Deviations from the book: pointwise measurability (Example 2.3.4, p. 174) and an envelope
`G ∈ L₂(P)` are assumed. The book first assumes `P*Fᵖ < ∞` for some `p > 1` (here `p = 2`) and
then removes this assumption through a Lévy-type inequality for the bootstrap values and
Problem 2.3.2; that version, under a finite envelope, is
`isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope`. The limit need not be tight. -/
theorem isGlivenkoCantelli_of_weakConv_bootProcLInf {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    IsGlivenkoCantelli P 𝓕 := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have hGi : Integrable G P := hG2.integrable one_le_two
  have hFi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f hf z)
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg => hFi g (h𝓖𝓕 hg)
  -- `E ‖ℙₙ − P‖_𝓖 → 0`
  set D : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (n : ℝ)⁻¹ *
    ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P) with hDdef
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf P h𝓖𝓕 h𝓖c h𝓖m h𝓖i hG2 hG hw
  -- the weak Glivenko-Cantelli property
  have hsup : ∀ n, 0 < n → ∀ ω : ℕ → 𝒳, canonEmpiricalSup P 𝓖 n ω = ENNReal.ofReal (n : ℝ)⁻¹ *
      ⨆ g ∈ 𝓖, ‖∑ i : Fin n, (g (seqTake n ω i) - ∫ z, g z ∂P)‖ₑ := by
    intro n hn ω
    simp only [canonEmpiricalSup, ofReal_abs_empDev_eq P hn, ENNReal.mul_iSup]
    refine iSup_congr fun g => iSup_congr fun _ => ?_
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    rfl
  have hint : ∀ n, 0 < n → ∫⁻ ω, canonEmpiricalSup P 𝓖 n ω ∂canonLaw P = D n := by
    intro n hn
    have hΦ : Measurable fun x : Fin n → 𝒳 => ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ :=
      Measurable.biSup _ h𝓖c fun g hg => (Finset.measurable_sum _ fun i _ =>
        ((h𝓖m g hg).comp (measurable_pi_apply i)).sub_const _).eNorm
    have hseqm : Measurable (seqTake (𝒳 := 𝒳) n) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    simp only [hsup n hn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm := lintegral_map hΦ hseqm (μ := canonLaw P)
    rw [map_canonLaw_seqTake] at hm
    rw [hDdef]
    exact congrArg _ hm.symm
  have hW : IsWeakGlivenkoCantelli P 𝓕 := by
    refine ⟨hFi, fun x hx => ?_⟩
    have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
    have hlim := ENNReal.Tendsto.div_const hD (Or.inr hx0)
    rw [ENNReal.zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have heq := congrFun (congrFun (canonEmpiricalSup_eq_of_pointwise P h𝓖𝓕 h𝓖m happrox hGi
      hG) n)
    calc canonLaw P {ω | ∃ f ∈ 𝓕, x < |empDev P canonSample n f ω|}
        ≤ canonLaw P {ω | ENNReal.ofReal x ≤ canonEmpiricalSup P 𝓖 n ω} := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨f, hf, hlt⟩ := hω
          show ENNReal.ofReal x ≤ canonEmpiricalSup P 𝓖 n ω
          rw [← heq ω]
          exact (ENNReal.ofReal_le_ofReal hlt.le).trans
            (le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
              ENNReal.ofReal |empDev P canonSample n f ω|) f hf le_rfl)
      _ ≤ (∫⁻ ω, canonEmpiricalSup P 𝓖 n ω ∂canonLaw P) / ENNReal.ofReal x :=
          meas_ge_le_lintegral_div (measurable_canonEmpiricalSup P h𝓖c h𝓖m n).aemeasurable
            hx0 ENNReal.ofReal_ne_top
      _ = D n / ENNReal.ofReal x := by rw [hint n hn]
  exact hW.isGlivenkoCantelli h𝓖𝓕 h𝓖c h𝓖m happrox hGi hG

/-- **Theorem 3.7.1, (iii) ⇒ the Glivenko–Cantelli property** (van der Vaart and Wellner (2023),
proof of Theorem 3.7.1, pp. 495–496): if the Efron bootstrap process satisfies (iii),
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` with `Ĝₙ` asymptotically measurable jointly in the
data and the bootstrap indices (`ProdCondWeakConvOuterProb`), then `𝓕` is `P`-Glivenko–Cantelli.
Through `ProdCondWeakConvOuterProb.weakConv_prod` (the sections are measurable, the index space
being finite) this is `isGlivenkoCantelli_of_weakConv_bootProcLInf`, whose docstring lists the
deviations (pointwise measurability, an envelope in `L₂(P)`). -/
theorem isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_weakConv_bootProcLInf hpm hG2 hG
    (h.weakConv_prod fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω)

end GlivenkoCantelli

/-! ### Non-vacuity -/

section Examples

/-- The rational half-line indicators are pointwise measurable and `P`-Donsker for every law `P`
on `ℝ`. -/
theorem isPointwiseMeasurable_ratHalfLineClass_and_isDonsker (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧ IsDonsker P ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  exact ⟨⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    (isDonskerL2_ratHalfLineClass P).isDonsker hm (integrable_const 1) ratHalfLineClass_le_one⟩

/-- **Non-vacuity of the converses** (`isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc`
and `isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf`): for every law `P` on `ℝ`,
the rational half-line indicators, with the envelope `1` (in `L₂(P)`), satisfy statement (ii)
(the Poisson multiplier process) and statement (iii) (the Efron bootstrap process) of
Theorem 3.7.1 with a tight limit, so the hypotheses of both converses hold. The conclusions
(Donsker, Glivenko–Cantelli) are nontrivial but known for this class; no example is given in
which a converse yields a property not available otherwise. -/
theorem exists_prodCondWeakConvOuterProb_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P)
        (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
        (fun n ω ξ => multProcCenteredLInf P (integrable_const (1 : ℝ)) ratHalfLineClass_le_one
          (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf ratHalfLineClass_le_one
          (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨hpm, hD⟩ := isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
  have : IsProbabilityMeasure ν := hν
  exact ⟨ν, hν, htight, hD.prodCondWeakConvOuterProb_poissonMultProc hpm (integrable_const 1)
    ratHalfLineClass_le_one hB hw,
    hD.prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm ratHalfLineClass_le_one hB hw⟩

end Examples

end EmpiricalProcess
