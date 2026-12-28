/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.InProbabilityJoint
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Donsker.LipschitzHypotheses

/-!
# Theorem 3.7.1 (iii) without a square-integrable envelope

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, both clauses, in the
product-space mode `ProdCondWeakConvOuterProb` (§1.13, p. 76): for the Efron bootstrap process
`Ĝₙ(ω, I) = n^{-1/2} ∑ⱼ (δ_{X_{I j}(ω)} − ℙₙ)` on the product of the data space `(Ω, μ)` and the
resampling indices `I` uniform on `Fin n → Fin n`,

* `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − E h(𝔾)| → 0` in outer probability, and
* `Ĝₙ` is asymptotically measurable as a map of the data and the indices jointly.

The in-probability form `prodCondWeakConvOuterProb_bootProcLInf`
(`Bootstrap/InProbabilityJoint.lean`) is derived from the almost sure Theorem 3.7.2 (iii) and
assumes an envelope `G ∈ L₂(P)`. Here both clauses hold under the Donsker property with an
integrable envelope.

## Hypotheses removed and kept

Compared with `prodCondWeakConvOuterProb_bootProcLInf_of_donsker` (limit `ν` given) and
`exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf` (limit constructed), whose
counterparts here are `prodCondWeakConvOuterProb_bootProcLInf_of_donsker_integrable` and
`exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf_of_donsker_pointwise`:

* **removed**: only the square-integrable envelope `G ∈ L₂(P)` (the moment condition of the
  almost sure Theorem 3.7.2, `P*‖f − Pf‖²_𝓕 < ∞`). The Rademacher condition `hrad` is derived
  from `haec` as before, now under an integrable envelope through the weak second moment of
  `‖f − Pf‖_𝓕` (Corollary 2.3.13, p. 179) instead of an `L₂` maximal term;
* **weakened to**: an integrable envelope `G ∈ L₁(P)` together with `f ∈ L₂(P)` for each
  `f ∈ 𝓕` (`hf2`);
* **kept**: pointwise measurability of `𝓕` (Example 2.3.4, p. 174) and the library's form of
  the Donsker property, finite `L₂(P)`-nets (`hnet`) and asymptotic `L₂(P)`-equicontinuity
  (`haec`). In the form `IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf` the book's
  definition of a Donsker class (`IsDonsker`, p. 130) replaces `hnet` and `haec`.

Against the book's Theorem 3.7.1, (i) ⇒ (iii), the remaining extra hypotheses are pointwise
measurability, `hf2` and the integrability of the envelope (the book assumes a finite envelope
only). The last two are consequences of the Donsker property that the library does not derive:
`var f(X₀) < ∞` from the Gaussian marginal limits (proof of Lemma 2.3.9, p. 177), and
`P*‖f − Pf‖_𝓕 < ∞` from Lemma 2.3.9 and Corollary 2.3.13 (pp. 177–179). From the latter an
integrable envelope exists, `‖f − Pf‖*_𝓕 + ‖Pf‖_𝓕`: for a finite envelope `F` the means are
bounded by `F(x₀) + ‖f − Pf‖_𝓕(x₀)` at any point `x₀` with `‖f − Pf‖_𝓕(x₀) < ∞` (such points
exist since `P*‖f − Pf‖_𝓕 < ∞`). The library's Lemma 2.3.9 and Corollary 2.3.13 themselves
assume an integrable envelope. So the theorems here still do not have the book's hypotheses:
the book needs no measurability beyond measurable members and no envelope beyond a finite
one.

## Route

The first clause is `tendsto_measure_dBL_bootLawLInf_of_integrable` with `hrad` derived from
`haec` through the weak second moment of `‖f − Pf‖_𝓕` (Corollary 2.3.13,
`tendsto_sq_mul_measure_lt_iSup_centered_of_donsker`). The second clause is proved directly:
`condCoverGap_bootProcLInf_ae_le_of_net` bounds the conditional cover gap
`E_M h(Ĝₙ)* − E_M h(Ĝₙ)_*` by `2 E_M ‖Ĝₙ‖_{𝓕_δ}` (as `condCoverGap_bootProcLInf_ae_le`, with the
countable-subclass reduction done by Vitali's theorem from the finite nets instead of dominated
convergence under the `L₂` envelope), and `E_M ‖Ĝₙ‖_{𝓕_δ}` is small in outer probability by
`exists_eventually_measure_bootSupMean_le_of_integrable`. The two clauses combine through
`prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb`.

The book's proof (pp. 494–495) instead couples `Ĝₙ` with the Poissonized multiplier process
`Ŷₙ` and uses the conditional multiplier central limit theorems (Theorems 2.9.6–2.9.7), whose
second clauses are not in the library; the route above needs neither.

## Not covered

* Statement (ii) of Theorem 3.7.1 (the Poisson multiplier process `Ŷₙ`) and the equivalences
  (i) ⇔ (ii) ⇔ (iii); in particular the converse (iii) ⇒ (i). The direction (i) ⇒ (ii) is in
  `EmpiricalProcess.Bootstrap.DonskerPoissonMultiplier`.
* Here: a finite (non-integrable) envelope, non-measurable classes, and members not assumed in
  `L₂(P)`. For pointwise measurable `IsDonsker` classes a finite envelope suffices (the
  integrable envelope and `f ∈ L₂(P)` are derived):
  `IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope`
  (`EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope`). Non-measurable classes remain open.

## Main results

* `supAbs_pairDiff_bootSum_eq_of_net`, `bootSupMean_pairDiff_eq_of_net`: countable-subclass
  reductions of the bootstrap sums without an `L₂` envelope.
* `condCoverGap_bootProcLInf_ae_le_of_net`: the gap bound.
* `condAsymptoticallyMeasurableOuterProb_bootProcLInf_of_integrable`: the second clause in its
  conditional form.
* `prodCondWeakConvOuterProb_bootProcLInf_of_integrable`: both clauses, limit `ν` given.
* `prodCondWeakConvOuterProb_bootProcLInf_of_donsker_integrable`: the same with `hrad` derived
  from `haec`.
* `exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf_of_donsker_pointwise`: both
  clauses for Donsker classes in the form `hnet`, `haec`, limit constructed.
* `IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf`: the same for the book's predicate
  `IsDonsker` on the canonical space.
* `exists_prodCondWeakConvOuterProb_bootProcLInf_ratHalfLine_of_isDonsker`: non-vacuity.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Countable-subclass reductions without an `L₂` envelope -/

section Reduction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsFiniteMeasure P]
  {𝓕 𝓖 : Set (𝒳 → ℝ)}

/-- **Reduction of the bootstrap sum to the countable subclass without an `L₂` envelope**
(Example 2.3.4, p. 174): `supAbs_pairDiff_bootSum_eq` with the square-integrable envelope
replaced by square-integrable members `hf2` and finite `L₂(P)`-nets `hnet`. -/
theorem supAbs_pairDiff_bootSum_eq_of_net (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) :
    supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) -
      (n : ℝ)⁻¹ * ∑ i, h (x i))) =
    supAbs (pairDiff 𝓖 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) -
      (n : ℝ)⁻¹ * ∑ i, h (x i))) :=
  supAbs_pairDiff_eq_of_net hFm hf2 hnet h𝓖 happrox δ _ _ fun h => bootSum_eq_sum_append x I h

/-- `bootSupMean_pairDiff_eq` without an `L₂` envelope: `E_M ‖Ĝₙ‖_{𝓕_δ}` equals the mean over
the pair differences of the countable subclass. -/
theorem bootSupMean_pairDiff_eq_of_net (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    bootSupMean (pairDiff 𝓕 P δ) x = bootSupMean (pairDiff 𝓖 P δ) x := by
  simp only [bootSupMean_eq]
  congr 1
  funext I
  exact supAbs_pairDiff_bootSum_eq_of_net hFm hf2 hnet h𝓖 happrox δ x I

end Reduction

/-! ### The second clause in outer probability -/

section SecondClause

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **The conditional cover gap of the bootstrap is bounded by the oscillation, without an `L₂`
envelope** (Theorem 3.7.1 (iii), p. 494, second clause; the library's direct route). For a
pointwise measurable class with square-integrable members (`hf2`) and finite `L₂(P)`-nets, an
arbitrary pointwise envelope `G` (only used to place `Ĝₙ` in `ℓ^∞(𝓕)`), `h ∈ BL₁(ℓ^∞(𝓕))` and
`δ > 0`, at almost every data point `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* ≤ 2 E_M ‖Ĝₙ‖_{𝓕_δ}`, the stars being
the measurable cover and minorant with respect to the data and the resampling indices jointly.
This is `condCoverGap_bootProcLInf_ae_le` without its hypothesis `G ∈ L₂(P)`. -/
theorem condCoverGap_bootProcLInf_ae_le_of_net (hX : ∀ i, Measurable (X i)) {P : Measure 𝒳}
    [IsFiniteMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) :
    ∀ᵐ ω ∂μ, condCoverGap μ (unifLaw (id : (Fin n → Fin n) → _))
      (fun p => h (bootProcLInf hG (fun i : Fin n => X i p.1) p.2)) ω ≤
        2 * bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have : IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw _
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨m, φ, jf, hjf⟩ := exists_fin_net hnet hδ
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ g ∈ 𝓗, Measurable g := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  set xx : Ω → Fin n → 𝒳 := fun ω i => X i ω with hxx
  have hXm : Measurable xx := measurable_pi_iff.2 fun i => hX i
  -- the oscillation bound over the countable subclass
  set F : (Fin n → 𝒳) → (Fin n → Fin n) → ℝ≥0∞ := fun x I => supAbs 𝓗
    (fun g => (√(n : ℝ))⁻¹ * ∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))) with hF
  have hFm' : ∀ I, Measurable fun x => F x I := fun I =>
    Measurable.biSup _ hc fun g hg => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_bootSum (hm g hg) I))
  set S : (Ω × (Fin n → Fin n)) → ℝ≥0∞ := fun p => F (xx p.1) p.2 with hSdef
  have hSm : Measurable S :=
    measurable_from_prod_countable_left fun I => by
      have h := (hFm' I).comp hXm
      exact h
  have hSeq : ∀ p : Ω × (Fin n → Fin n), supAbs (pairDiff 𝓕 P δ)
      (fun g => (√(n : ℝ))⁻¹ * ∑ j, (g (xx p.1 (p.2 j)) - (n : ℝ)⁻¹ * ∑ i, g (xx p.1 i))) =
        S p := fun p =>
    supAbs_pairDiff_bootSum_eq_of_net hFm hf2 hnet h𝓖F happrox δ (xx p.1) p.2
  -- the projection onto the net
  set Y : Ω × (Fin n → Fin n) → LInf 𝓕 := fun p => bootProcLInf hG (xx p.1) p.2 with hY
  have hcv : ∀ I, Measurable fun x : Fin n → 𝒳 => coordVec φ (bootProcLInf hG x I) := by
    intro I
    show Measurable fun x : Fin n → 𝒳 => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ *
      ∑ k, ((φ j : 𝒳 → ℝ) (x (I k)) - (n : ℝ)⁻¹ * ∑ i, (φ j : 𝒳 → ℝ) (x i)) :
        EuclideanSpace ℝ (Fin m))
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      measurable_bootSum (hFm _ (φ j).2) I)
  have hcvm : Measurable fun p => coordVec φ (Y p) :=
    measurable_from_prod_countable_left fun I => by
      have h := (hcv I).comp hXm
      exact h
  have hhc : Continuous h := hh.2.continuous
  set B : Ω × (Fin n → Fin n) → ℝ := fun p => h (realStep jf (coordVec φ (Y p))) with hB
  have hBm : Measurable B := hhc.measurable.comp ((continuous_realStep jf).measurable.comp hcvm)
  set s : Ω × (Fin n → Fin n) → ℝ := fun p => (min (S p) 2).toReal with hs
  have hsm : Measurable s := (hSm.min measurable_const).ennreal_toReal
  have hclose : ∀ p, |h (Y p) - B p| ≤ s p := fun p => by
    refine (abs_sub_BL1_le_min hh _ _).trans ?_
    refine (min_le_min_left 2 (norm_sub_realStep_coordVec_le_oscSup hjf (Y p))).trans ?_
    refine min_two_le_toReal_min ?_
    rw [← hSeq p]
    exact ofReal_oscSup_bootProcLInf_le hG hf2 δ _ _
  filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ)
    (ν := unifLaw (id : (Fin n → Fin n) → _))
    (T := fun p => h (Y p)) (U := fun p => B p + s p) (V := fun p => B p - s p)
    (hBm.add hsm) (hBm.sub hsm) (fun p => by linarith [(abs_le.1 (hclose p)).1])
    (fun p => by linarith [(abs_le.1 (hclose p)).2])] with ω hω
  refine hω.trans ?_
  calc ∫⁻ I, ENNReal.ofReal (B (ω, I) + s (ω, I) - (B (ω, I) - s (ω, I)))
        ∂unifLaw (id : (Fin n → Fin n) → _)
      ≤ ∫⁻ I, 2 * S (ω, I) ∂unifLaw (id : (Fin n → Fin n) → _) := by
        refine lintegral_mono fun I => ?_
        have hmin : min (S (ω, I)) 2 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
        rw [show B (ω, I) + s (ω, I) - (B (ω, I) - s (ω, I)) = 2 * s (ω, I) by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hs]
        dsimp only
        rw [ENNReal.ofReal_toReal hmin]
        exact mul_le_mul_right (min_le_left _ _) _
    _ = 2 * ∫⁻ I, S (ω, I) ∂unifLaw (id : (Fin n → Fin n) → _) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) := by
        rw [lintegral_unifLaw, bootSupMean_pairDiff_eq_of_net hFm hf2 hnet h𝓖F happrox δ]
        rfl

/-- **Theorem 3.7.1, (i) ⇒ (iii), second clause, in its conditional form** (p. 494): for every
`h ∈ BL₁(ℓ^∞(𝓕))`, `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0` in outer probability, the stars being the
measurable cover and minorant with respect to the data and the resampling indices jointly
(`CondAsymptoticallyMeasurableOuterProb`). Hypotheses: pointwise measurability (Example 2.3.4,
p. 174), an integrable envelope `G ∈ L₁(P)`, square-integrable members, finite `L₂(P)`-nets and
the Rademacher condition `hrad`. The almost sure analogue
`condAsymptoticallyMeasurableAS_bootProcLInf` needs `G ∈ L₂(P)`. -/
theorem condAsymptoticallyMeasurableOuterProb_bootProcLInf_of_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε) :
    CondAsymptoticallyMeasurableOuterProb (fun _ => μ)
      (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop := by
  intro h hh ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_bootSupMean_le_of_integrable hX hind hid hpm
    hGi hG hf2 hnet hrad (half_pos hε) hr
  filter_upwards [hev] with n hn
  have hgap := condCoverGap_bootProcLInf_ae_le_of_net (μ := μ) hX hpm hG hf2 hnet n hδ hh
  calc μ {ω | ENNReal.ofReal ε < condCoverGap μ (unifLaw (id : (Fin n → Fin n) → _))
        (fun p => h (bootProcLInf hG (fun i : Fin n => X i p.1) p.2)) ω}
      ≤ μ {ω | ENNReal.ofReal (ε / 2) <
          bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω)} := by
        refine measure_mono_ae ?_
        filter_upwards [hgap] with ω hω hlt
        show ENNReal.ofReal (ε / 2) < _
        by_contra hle
        have hle' := not_lt.1 hle
        have h2 : 2 * ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact lt_irrefl _ (hlt.trans_le ((hω.trans (mul_le_mul_right hle' 2)).trans h2))
    _ ≤ ENNReal.ofReal r := hn
    _ ≤ η := hrη.le

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, under an integrable envelope, with the limit
given** (p. 494; the product-space mode of §1.13, p. 76): under the hypotheses of
`tendsto_measure_dBL_bootLawLInf_of_integrable` — pointwise measurability (Example 2.3.4,
p. 174), an integrable envelope, square-integrable members `hf2`, finite `L₂(P)`-nets, the
Rademacher condition `hrad`, and a limit `ν` with the Gaussian marginals `hνm` and uniformly
`L₂(P)`-continuous paths `hνc` — `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` and `Ĝₙ` is
asymptotically measurable jointly in the data and the indices (`ProdCondWeakConvOuterProb`).
Compared with `prodCondWeakConvOuterProb_bootProcLInf`, the envelope condition `G ∈ L₂(P)` is
weakened to `G ∈ L₁(P)` plus `hf2`. The book's envelope need only be finite. -/
theorem prodCondWeakConvOuterProb_bootProcLInf_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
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
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν := by
  have h1 : TendstoOuterProb μ (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) atTop fun _ => 0 := by
    have he : (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
        (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) =
        fun n ω => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν :=
      funext fun n => funext fun ω =>
        condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω
    rw [he]
    exact condWeakConvOuterProb_iff.2 fun ε hε =>
      tendsto_measure_dBL_bootLawLInf_of_integrable hX hind hid hpm hGi hG hf2 hnet hrad hνm
        hνc ε hε
  exact prodCondWeakConvOuterProb_of_condAsymptoticallyMeasurableOuterProb
    (Eventually.of_forall fun n ω => aemeasurable_bootProcLInf hG n ω) h1
    (condAsymptoticallyMeasurableOuterProb_bootProcLInf_of_integrable hX hind hid hpm hGi hG hf2
      hnet hrad)

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, for Donsker classes under an integrable
envelope, with the limit given** (p. 494): `prodCondWeakConvOuterProb_bootProcLInf_of_integrable`
with `hrad` derived from the asymptotic `L₂(P)`-equicontinuity `haec` through the weak second
moment of `‖f − Pf‖_𝓕` (Lemma 2.3.9 and Corollary 2.3.13, pp. 177–179). Compared with
`prodCondWeakConvOuterProb_bootProcLInf_of_donsker`, only the envelope condition `G ∈ L₂(P)` is
removed, replaced by `G ∈ L₁(P)` plus square-integrable members `hf2`. -/
theorem prodCondWeakConvOuterProb_bootProcLInf_of_donsker_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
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
  prodCondWeakConvOuterProb_bootProcLInf_of_integrable hX hind hid hpm hGi hG hf2 hnet
    (exists_lintegral_radSupMean_pairDiff_le_of_weakMoment hX hind hid hpm hGi hG hf2 hnet
      (tendsto_sq_mul_measure_lt_iSup_centered_of_donsker hX hind hid hpm hGi hG hf2 hnet haec)
      haec) hνm hνc

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, for Donsker classes under an integrable
envelope, with the limit constructed** (p. 494): for i.i.d. `X₀, X₁, …` with law `P` and a
nonempty pointwise measurable class `𝓕` (Example 2.3.4, p. 174) with an integrable envelope `G`,
square-integrable members (`hf2`), finite `L₂(P)`-nets (`hnet`) and asymptotically
`L₂(P)`-equicontinuous empirical process (`haec`) — the library's form of the Donsker
property (i) — the empirical process converges weakly in `ℓ^∞(𝓕)` to a tight Borel probability
measure `ν`, and the Efron bootstrap process satisfies `ProdCondWeakConvOuterProb` with limit
`ν`: `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` and `Ĝₙ` is asymptotically measurable on the
product of the data and index spaces. Compared with
`exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf`, the envelope `G ∈ L₂(P)` (the
moment condition of the almost sure Theorem 3.7.2) is weakened to `G ∈ L₁(P)` plus `hf2`; `hrad`
is derived from `haec` through the weak second moment of `‖f − Pf‖_𝓕` (Lemma 2.3.9 and
Corollary 2.3.13, pp. 177–179). The book assumes only a finite envelope and no measurability
of the class beyond measurable members (no pointwise measurability). -/
theorem exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf_of_donsker_pointwise
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν := by
  obtain ⟨ν, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1 hGi hG
    hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  exact ⟨ν, hνp, htight, hw, prodCondWeakConvOuterProb_bootProcLInf_of_donsker_integrable hX hind
    hid hpm hGi hG hf2 hnet haec (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit hGi hG hf2 haec hw)⟩

end SecondClause

/-! ### The book's predicate `IsDonsker` -/

section IsDonsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, for `P`-Donsker classes** (p. 494; Donsker class
as defined on p. 130, `IsDonsker`): on the canonical space `(𝒳^∞, P^∞)`, if `𝓕` is a nonempty
pointwise measurable (Example 2.3.4, p. 174) `P`-Donsker class of square-integrable functions
with an integrable envelope `G`, then the empirical process converges weakly in `ℓ^∞(𝓕)` to a
tight Borel probability measure `ν`, and the Efron bootstrap process satisfies
`ProdCondWeakConvOuterProb` with limit `ν`: `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` and `Ĝₙ`
is asymptotically measurable jointly in the data and the resampling indices.

Deviations from the book: pointwise measurability and an integrable envelope are assumed (the
book: measurable members and a finite envelope), and square-integrability of the members
(`hf2`), which in the book follows from the Gaussian marginal limits, is assumed. The
characterization `IsDonsker.isDonskerL2` (Theorem 1.5.7, p. 36, and Problem 2.1.2, p. 142)
supplies the nets and the asymptotic equicontinuity. -/
theorem IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P hGi hG
        (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨-, hnet, haec⟩ := hD.isDonskerL2 hpm.1 hf2 fun _ hf =>
    abs_integral_le_integral_of_envelope hGi hG hf
  have hmap := map_canonSample P 0
  have hGi' : Integrable G ((canonLaw P).map (canonSample 0)) := by rw [hmap]; exact hGi
  obtain ⟨ν, hν, htight, hw, hb⟩ :=
    exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf_of_donsker_pointwise
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm hGi' hG
      (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) (by rw [hmap]; exact haec)
  refine ⟨ν, hν, htight, ?_, hb⟩
  have heq : (fun n (ω : ℕ → 𝒳) => empProcLInf ((canonLaw P).map (canonSample 0)) hGi' hG
      (fun i : Fin n => canonSample i ω)) =
      fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω) := by
    funext n ω
    ext f
    simp [hmap]
  rwa [heq] at hw

/-- **Non-vacuity of `IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf`**: for every law
`P` on `ℝ`, the rational half-line indicators `1_{[q, ∞)}` form a pointwise measurable
`P`-Donsker class of square-integrable functions with the integrable envelope `1`, so the
hypotheses hold and the Efron bootstrap process satisfies `ProdCondWeakConvOuterProb` with the
Donsker limit. The envelope here is bounded, so the example does not exercise the gain over the
square-integrable envelope. No example with an integrable envelope outside `L₂(P)` is given:
every Donsker criterion in the library (bracketing, VC, uniform entropy) yields a class with an
`L₂(P)` envelope, and enlarging `G` alone is cosmetic, since `bootProcLInf` does not depend on
`G`. A candidate left open is `P{k} = 2^{-k}` on `ℕ` with `f_k = 2^{k/2} k^{-1/2} 1_{{k}}`. -/
theorem exists_prodCondWeakConvOuterProb_bootProcLInf_ratHalfLine_of_isDonsker (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (integrable_const 1)
        ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf ratHalfLineClass_le_one
          (fun i : Fin n => canonSample i ω) I) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker hm (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨ν, hν, -, hw, hb⟩ := hD.exists_prodCondWeakConvOuterProb_bootProcLInf hpm
    (fun f hf => MemLp.of_bound (hm f hf).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact ratHalfLineClass_le_one f hf x))
    (integrable_const 1) ratHalfLineClass_le_one
  exact ⟨ν, hν, hw, hb⟩

end IsDonsker

end EmpiricalProcess
