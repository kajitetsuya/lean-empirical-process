/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCLTConverse
import EmpiricalProcess.Probability.ConverseCLT

/-!
# The converse of the unconditional multiplier central limit theorem with an integrable envelope

van der Vaart and Wellner (2023), Theorem 2.9.2 (p. 269), direction multiplier CLT ⇒ Donsker
(the multiplier process converges weakly to a tight limit, hence `𝓕` is Donsker), under an
envelope in `L₁(P)` in place of `L₂(P)`.

## Main results

* `empProcSup_pairDiff_eq_of_net`: the reduction of `‖𝔾ₙ‖_{𝓕_δ}` to a countable subclass
  (Example 2.3.4, p. 174) under an integrable envelope, square-integrable members and finite
  `L₂(P)`-nets (Vitali's theorem in place of dominated convergence in `L₂(P)`).
* `isDonskerL2_of_radSupMean_of_integrable`: Rademacher equicontinuity in mean gives the
  Donsker property (Lemma 2.3.1, p. 172, and Markov's inequality) under an integrable envelope.
* `IsDonskerL2.exists_lintegral_radSupMean_le_of_integrable`: the Rademacher process of an
  `IsDonskerL2` class with an integrable envelope is asymptotically equicontinuous in mean
  (Lemma 2.3.11, p. 178, through Lemma 2.3.9 and Proposition A.2.3, and desymmetrization).
* `memLp_two_of_memLp_two_prod_mul`: `t h(x) ∈ L₂(Q ⊗ P)` with `Q` not concentrated at `0`
  forces `h ∈ L₂(P)`.
* `isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`: **Theorem 2.9.2, multiplier CLT
  ⇒ Donsker**, with an integrable envelope;
  `isDonsker_of_weakConv_multProcCenteredLInf_of_integrable`: the same for the book's predicate
  `IsDonsker`.
* `eLpNorm_id_two_ne_zero_of_lintegral_enorm_ne_zero`: `E|ξ| > 0` forces `‖ξ‖₂ ≠ 0`.
* Non-vacuity: `isDonskerL2_ratHalfLineClass_of_multiplier`.

## Where the `L₂(P)` envelope of `isDonskerL2_of_weakConv_multProcCenteredLInf` was used

1. Square-integrability of the members of `𝓕` and of the pair classes on `ℝ × 𝒳`: here it is
   derived from the weak convergence. The centered pair class `{(t, x) ↦ t (f(x) − Pf)}` is
   `Q ⊗ P`-Donsker, so its members are in `L₂(Q ⊗ P)` by the converse of the central limit
   theorem (`IsDonsker.memLp_two`, the step "marginal convergence implies `var Zᵢ(f) < ∞`" in
   the proof of Lemma 2.3.9, p. 177), and then `f − Pf ∈ L₂(P)` because `E ξ² > 0`.
2. The Rademacher equicontinuity of the pair class (Lemma 2.3.11): the pair class has the
   integrable envelope `|t| |G(x)|`, and Lemma 2.3.11 for Donsker classes with an integrable
   envelope is in the library through Lemma 2.3.9 and Proposition A.2.3
   (`IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le`).
3. The reductions to a countable subclass: Vitali's theorem with the finite nets
   (`radSupMean_pairDiff_eq_of_net`, `empProcSup_pairDiff_eq_of_net`).

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) is assumed; the book assumes measurable
  members only.
* An integrable envelope is assumed. The book derives `P*(|ξF| > x) = o(x⁻²)`, hence
  `P*F < ∞`, from the multiplier convergence (proof of Theorem 2.9.2, p. 269); that step and
  the converse under the book's finite envelope are
  `exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf` and
  `isDonskerL2_of_weakConv_multProcCenteredLInfOf`
  (`EmpiricalProcess.Symmetrization.MultiplierEnvelope`). In the iff forms the assumption
  costs nothing, since a Donsker class has one
  (`IsDonsker.exists_integrable_envelope_of_envelope`).
* The multipliers need only `E ξ² < ∞` and `E|ξ| > 0` (the book: mean zero, variance one,
  `‖ξ‖_{2,1} < ∞`), and the limit is any tight Borel law (the book's Theorem 2.9.2 likewise
  speaks of a tight limit process). The book's addendum identifying the limit as a
  `P`-Brownian bridge is not part of these statements.
* The book's proof uses the weak second moment `P(F > x) = o(x⁻²)` of the envelope from
  Lemma 2.3.9 for the pair class; here the same input enters through the library's
  Lemma 2.3.11 for Donsker classes with an integrable envelope.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Reductions to a countable subclass without an `L₂` envelope -/

section Reduction

/-- **Reduction to a countable subclass for `‖𝔾ₙ‖_{𝓕_δ}` without an `L₂` envelope**
(Example 2.3.4, p. 174): `empProcSup_pairDiff_eq` with the square-integrable envelope replaced
by an integrable envelope, square-integrable members (`hf2`) and finite `L₂(P)`-nets (`hnet`).
The approximating pairs stay within `δ` in `L₂(P)` by Vitali's theorem
(`tendsto_eLpNorm_sub_of_net`); the centring `P h` converges by dominated convergence with the
integrable bound `2G`. -/
theorem empProcSup_pairDiff_eq_of_net {P : Measure 𝒳} [IsFiniteMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empProcSup P (pairDiff 𝓕 P δ) y = empProcSup P (pairDiff 𝓖 P δ) y := by
  refine le_antisymm ?_ (iSup₂_mono' fun h ⟨f, hf, g, hg, hfg, he⟩ =>
    ⟨h, ⟨f, h𝓖 hf, g, h𝓖 hg, hfg, he⟩, le_rfl⟩)
  refine iSup₂_le fun h ⟨f, hf, g, hg, hfg, he⟩ => ?_
  subst he
  obtain ⟨a, ha𝓖, haf⟩ := happrox f hf
  obtain ⟨b, hb𝓖, hbg⟩ := happrox g hg
  have hA := tendsto_eLpNorm_sub_of_net hFm hf2 hnet hf (fun k => h𝓖 (ha𝓖 k)) haf
  have hB := tendsto_eLpNorm_sub_of_net hFm hf2 hnet hg (fun k => h𝓖 (hb𝓖 k)) hbg
  have hev : ∀ᶠ k in atTop, eLpNorm (a k - b k) 2 P < ENNReal.ofReal δ := by
    have hsum : Tendsto (fun k => eLpNorm (f - g) 2 P + eLpNorm (a k - f) 2 P +
        eLpNorm (b k - g) 2 P) atTop (𝓝 (eLpNorm (f - g) 2 P + 0 + 0)) :=
      (tendsto_const_nhds.add hA).add hB
    simp only [add_zero] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds hfg)] with k hk
    refine lt_of_le_of_lt ?_ hk
    have : a k - b k = (f - g) + (a k - f) - (b k - g) := by abel
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)
  have hint : Tendsto (fun k => ∫ z, (a k - b k) z ∂P) atTop (𝓝 (∫ z, (f - g) z ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * G z)
      (fun k => ((hFm _ (h𝓖 (ha𝓖 k))).sub (hFm _ (h𝓖 (hb𝓖 k)))).aestronglyMeasurable)
      (hGi.const_mul 2) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => (haf z).sub (hbg z))
    have h1 := hG _ (h𝓖 (ha𝓖 k)) z
    have h2 := hG _ (h𝓖 (hb𝓖 k)) z
    rw [Real.norm_eq_abs, Pi.sub_apply]
    calc |a k z - b k z| ≤ |a k z| + |b k z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hval : Tendsto (fun k => ENNReal.ofReal |empProc P (a k - b k) y|) atTop
      (𝓝 (ENNReal.ofReal |empProc P (f - g) y|)) := by
    simp only [empProc]
    refine ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp ?_
    exact (tendsto_finsetSum _ fun i _ => ((haf (y i)).sub (hbg (y i))).sub hint).const_mul _
  refine le_of_tendsto hval (hev.mono fun k hk => ?_)
  exact le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |empProc P h y|) (a k - b k)
    ⟨a k, ha𝓖 k, b k, hb𝓖 k, hk, rfl⟩ le_rfl

end Reduction

/-! ### Rademacher equicontinuity and the Donsker property under an integrable envelope -/

section RadToDonsker

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Rademacher equicontinuity in mean implies asymptotic equicontinuity in probability, under
an integrable envelope** (Lemma 2.3.1, p. 172, with Markov's inequality; the step "the
Rademacher variables can be deleted" in the proof of Theorem 2.9.2, p. 269):
`eventually_measure_empProc_le_of_radSupMean` with the envelope `G ∈ L₂(P)` replaced by
`G ∈ L₁(P)`, square-integrable members (`hf2`) and finite `L₂(P)`-nets (`hnet`). -/
theorem eventually_measure_empProc_le_of_radSupMean_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun n => le_top⟩
  set c := η * ENNReal.ofReal x
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  have hc0 : 0 < c := ENNReal.mul_pos hη.ne' hx0
  have hten : Tendsto (fun ε : ℝ => 2 * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  obtain ⟨ε, hεc, hε⟩ := ((hten.eventually (gt_mem_nhds hc0)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε hε
  refine ⟨δ, hδ, eventually_atTop.2 ⟨K₀, fun n hn => ?_⟩⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc𝓗 : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm𝓗 : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  have hi𝓗 : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (hint f (h𝓖𝓕 hf)).sub (hint g (h𝓖𝓕 hg))
  have hWy : Measurable fun y : Fin n → 𝒳 => empProcSup P 𝓗 y :=
    Measurable.biSup _ hc𝓗 fun h hh =>
      (continuous_abs.measurable.comp (measurable_empProc P (hm𝓗 h hh) n)).ennreal_ofReal
  have hsam : Measurable fun ω : ℕ → 𝒳 => fun i : Fin n => canonSample i ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample _
  set W : (ℕ → 𝒳) → ℝ≥0∞ := fun ω => empProcSup P 𝓗 (fun i : Fin n => canonSample i ω)
  have hWm : Measurable W := hWy.comp hsam
  have hsub : {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ⊆
      {ω | ENNReal.ofReal x ≤ W ω} := by
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    have h1 : ENNReal.ofReal x ≤
        empProcSup P (pairDiff 𝓕 P δ) (fun i : Fin n => canonSample i ω) :=
      (ENNReal.ofReal_le_ofReal hlt.le).trans
        (le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal
          |empProc P h (fun i : Fin n => canonSample i ω)|) (f - g)
          ⟨f, hf, g, hg, hfg, rfl⟩ le_rfl)
    rwa [empProcSup_pairDiff_eq_of_net hGi h𝓕m hG hf2 hnet h𝓖𝓕 happrox δ] at h1
  have hlaw : ∫⁻ ω, W ω ∂canonLaw P =
      ∫⁻ y, empProcSup P 𝓗 y ∂(Measure.pi fun _ : Fin n => P) := by
    rw [← map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n,
      lintegral_map hWy hsam]
  set Pn := Measure.pi fun _ : Fin n => P
  have hbound : ∫⁻ y, empProcSup P 𝓗 y ∂Pn ≤ 2 * ENNReal.ofReal ε := by
    calc ∫⁻ y, empProcSup P 𝓗 y ∂Pn
        = ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓗 n y ∂Pn := by
          simp_rw [empProcSup_eq_ofReal_sqrt_mul_empiricalSup]
      _ ≤ 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ e, symmetrizedSup 𝓗 n (y, e) ∂(rademacherMeasure n) ∂Pn :=
          lintegral_sqrt_mul_empiricalSup_le P hc𝓗 hm𝓗 hi𝓗 n
      _ = 2 * ∫⁻ y, radSupMean 𝓗 y ∂Pn := by
          simp_rw [← radSupMean_eq_ofReal_sqrt_mul_lintegral_symmetrizedSup]
      _ ≤ 2 * ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂Pn := by
          gcongr with y
          refine radSupMean_mono_class (fun h hh => ?_) y
          obtain ⟨f, hf, g, hg, hfg, he⟩ := hh
          exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, he⟩
      _ ≤ 2 * ENNReal.ofReal ε := by
          gcongr
          exact hK₀ n hn
  calc _ ≤ canonLaw P {ω | ENNReal.ofReal x ≤ W ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, W ω ∂canonLaw P) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hWm.aemeasurable hx0 ENNReal.ofReal_ne_top
    _ ≤ η := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [hlaw]
        exact (hbound.trans hεc.le)

/-- **The Donsker property from Rademacher equicontinuity in mean, under an integrable
envelope** (the "Rademacher variables can be deleted" step in the proof of Theorem 2.9.2,
p. 269, via the one-sided Lemma 2.3.1, p. 172): `isDonskerL2_of_radSupMean` with the envelope
`G ∈ L₂(P)` replaced by `G ∈ L₁(P)` and square-integrable members. -/
theorem isDonskerL2_of_radSupMean_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε) :
    IsDonskerL2 P 𝓕 :=
  ⟨hf2, hnet, fun _ hx _ hη =>
    eventually_measure_empProc_le_of_radSupMean_of_integrable hpm hGi hG hf2 hnet hrad hx hη⟩

/-- **Rademacher equicontinuity in mean for `L₂`-Donsker classes with an integrable envelope**
(Lemma 2.3.11, (ii) ⇒ (iii), p. 178, with desymmetrization, Lemma 2.3.6, p. 175):
`IsDonskerL2.exists_lintegral_radSupMean_le_of_memLp` with the envelope `G ∈ L₂(P)` replaced by
`G ∈ L₁(P)`. The mean bound over countable subclasses is
`IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le` (through Lemma 2.3.9, p. 177,
and Proposition A.2.3, p. 605), and the reduction to a countable subclass is
`radSupMean_pairDiff_eq_of_net`. -/
theorem IsDonskerL2.exists_lintegral_radSupMean_le_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
  have hmap := map_canonSample P 0
  have h := exists_lintegral_radSupMean_pairDiff_le_of_mean measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm (by rw [hmap]; exact hD.1)
    (by rw [hmap]; exact hD.2.1) (by
      rw [hmap]
      exact fun 𝓖 h𝓖𝓕 h𝓖c _ ε hε =>
        hD.exists_eventually_lintegral_empProcSup_pairDiff_le hpm hGi hG h𝓖𝓕 h𝓖c hε)
  rw [hmap] at h
  intro ε hε
  obtain ⟨δ, hδ, K₀, hK⟩ := h ε hε
  exact ⟨δ, hδ, K₀, fun k hk => (lintegral_radSupMean_pi_le k).trans (hK k hk)⟩

end RadToDonsker

/-! ### The converse with an integrable envelope -/

section Converse

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `E|ξ| > 0` under `Q` forces `‖ξ‖_{L₂(Q)} ≠ 0`. -/
theorem eLpNorm_id_two_ne_zero_of_lintegral_enorm_ne_zero {Q : Measure ℝ}
    (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) : eLpNorm id 2 Q ≠ 0 := by
  intro h0
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  apply hQ1
  have : ∫⁻ x, ‖x‖ₑ ∂Q = ∫⁻ _, 0 ∂Q :=
    lintegral_congr_ae (h0.mono fun x hx => by
      simp only [id, Pi.zero_apply] at hx
      simp [hx])
  simpa using this

/-- `t h(x) ∈ L₂(Q ⊗ P)` with `E|ξ| > 0` under `Q` forces `h ∈ L₂(P)`, for `h` a.e. strongly
measurable: `‖t h(x)‖_{L₂(Q ⊗ P)} = ‖ξ‖_{L₂(Q)} ‖h‖_{L₂(P)}` with `‖ξ‖_{L₂(Q)} > 0`. -/
theorem memLp_two_of_memLp_two_prod_mul {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {h : 𝒳 → ℝ} (hh : AEStronglyMeasurable h P)
    (h2 : MemLp (fun y : ℝ × 𝒳 => y.1 * h y.2) 2 (Q.prod P)) : MemLp h 2 P := by
  have hσ0 : eLpNorm id 2 Q ≠ 0 := eLpNorm_id_two_ne_zero_of_lintegral_enorm_ne_zero hQ1
  have hlt := h2.eLpNorm_lt_top
  rw [eLpNorm_two_mul_prod_of_aestronglyMeasurable Q hh] at hlt
  have hne : eLpNorm h 2 P ≠ ⊤ := fun hcon => by
    rw [hcon, ENNReal.mul_top hσ0] at hlt
    exact lt_irrefl _ hlt
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hne)

/-- **Theorem 2.9.2, multiplier CLT ⇒ Donsker, with an integrable envelope** (van der Vaart and
Wellner (2023), p. 269): if the centered multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)`
converges weakly in `ℓ^∞(𝓕)` to a tight Borel law, then `𝓕` is `IsDonskerL2`. Here `𝓕` is
pointwise measurable (Example 2.3.4, p. 174) with an envelope `G ∈ L₁(P)`, and the i.i.d.
multipliers `ξᵢ ∼ Q`, independent of the data (the coordinates of
`((ℝ × 𝒳)^∞, (Q ⊗ P)^∞)`), satisfy only `E ξ² < ∞` and `E|ξ| > 0`. No square-integrability of
the envelope or of the members of `𝓕` is assumed; the latter is part of the conclusion.

Proof (the book's route, as in `isDonskerL2_of_weakConv_multProcCenteredLInf`, with the `L₂`
envelope removed):
1. the centered pair class `{(t, x) ↦ t (f(x) − Pf)}` is `Q ⊗ P`-Donsker
   (`isDonsker_centeredMultClass_of_weakConv`); its members are in `L₂(Q ⊗ P)` by the converse
   of the central limit theorem (`IsDonsker.memLp_two`), hence `f ∈ L₂(P)` for `f ∈ 𝓕`
   (`memLp_two_of_memLp_two_prod_mul`), and the class is `IsDonskerL2`;
2. the uncentred pair class `{(t, x) ↦ t f(x)}` is `Q ⊗ P`-Donsker (`IsDonsker.linearImage`);
3. its Rademacher process is asymptotically equicontinuous in mean under the integrable envelope
   `|t| |G(x)|` (`IsDonskerL2.exists_lintegral_radSupMean_le_of_integrable`: Lemma 2.3.11
   through Lemma 2.3.9 and Proposition A.2.3), and the left inequality of Lemma 2.9.1
   transfers it to `𝓕`;
4. symmetrization and Markov's inequality give the asymptotic equicontinuity of `𝔾ₙ`
   (`isDonskerL2_of_radSupMean_of_integrable`).

Deviations from the book: pointwise measurability (the book: measurable members);
`E ξ² < ∞` and `E|ξ| > 0` in place of `E ξ = 0`, `E ξ² = 1`, `‖ξ‖_{2,1} < ∞`; any tight limit
(the book's addendum identifying the limit as a `P`-Brownian bridge is not part of this
statement). The integrable envelope: the book derives `P*(|ξF| > x) = o(x⁻²)`, hence
`P*F < ∞`, from the multiplier convergence (proof of Theorem 2.9.2, p. 269). Here an integrable
envelope is assumed; the finite-envelope form, through that derivation, is
`isDonskerL2_of_weakConv_multProcCenteredLInfOf`. In the iff forms the assumption costs nothing,
since a Donsker class has one (`IsDonsker.exists_integrable_envelope_of_envelope`). -/
theorem isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonskerL2 P 𝓕 := by
  classical
  have hFm := hpm.1
  have hQ : Integrable id Q := hQ2.integrable one_le_two
  have hPf : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, ‖G x‖ ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.norm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hPG : 0 ≤ ∫ x, ‖G x‖ ∂P := integral_nonneg fun x => norm_nonneg _
  -- Step 1: the centered pair class, and square-integrability of the members
  have hDc : IsDonsker (Q.prod P) (centeredMultClass P 𝓕) :=
    isDonsker_centeredMultClass_of_weakConv hGi hG Q hQ htight hw
  have hcm : ∀ h ∈ centeredMultClass P 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  have hc2 : ∀ h ∈ centeredMultClass P 𝓕, MemLp h 2 (Q.prod P) := fun h hh =>
    hDc.memLp_two hh (hcm h hh)
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := by
    intro f hf
    have h1 : MemLp (fun x => f x - ∫ x, f x ∂P) 2 P :=
      memLp_two_of_memLp_two_prod_mul hQ1 ((hFm f hf).sub_const _).aestronglyMeasurable
        (hc2 _ ⟨f, hf, rfl⟩)
    convert h1.add (memLp_const (∫ x, f x ∂P)) using 1
    funext x
    simp
  have hDc2 : IsDonskerL2 (Q.prod P) (centeredMultClass P 𝓕) :=
    hDc.isDonskerL2 hcm hc2 (M := 0) (by
      rintro _ ⟨f, hf, rfl⟩
      rw [integral_prod_mul_sub_integral Q f, abs_zero])
  -- Step 2: the uncentred pair class
  set u : ℝ × 𝒳 → ℝ := fun y => y.1 with hudef
  have hu2 : MemLp u 2 (Q.prod P) := by
    have := memLp_prod_mul (P := P) hQ2 (memLp_const (1 : ℝ))
    simpa using this
  have hD₁ := hDc2.adjoin hu2
  set E₁ : ℝ × 𝒳 → ℝ := fun y => |y.1| * (‖G y.2‖ + ∫ x, ‖G x‖ ∂P + 1) with hE₁def
  have hE₁i : Integrable E₁ (Q.prod P) :=
    hQ.abs.mul_prod ((hGi.norm.add (integrable_const _)).add (integrable_const _))
  have hE₁ : ∀ h ∈ insert u (centeredMultClass P 𝓕), ∀ y, |h y| ≤ E₁ y := by
    intro h hh y
    rcases hh with rfl | ⟨f, hf, rfl⟩
    · simp only [hudef, hE₁def]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg (G y.2)])
    · simp only [hE₁def]
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |f y.2 - ∫ x, f x ∂P| ≤ |f y.2| + |∫ x, f x ∂P| := abs_sub _ _
        _ ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P :=
            add_le_add ((hG f hf y.2).trans (le_abs_self _)) (hPf f hf)
        _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have hm₁ : ∀ h ∈ insert u (centeredMultClass P 𝓕), Measurable h := by
    intro h hh
    rcases hh with rfl | hh
    exacts [measurable_fst, hcm h hh]
  have : Nonempty (insert u (centeredMultClass P 𝓕) : Set (ℝ × 𝒳 → ℝ)) :=
    ⟨⟨u, mem_insert _ _⟩⟩
  have hD₁' : IsDonsker (Q.prod P) (insert u (centeredMultClass P 𝓕)) :=
    hD₁.isDonsker hm₁ hE₁i hE₁
  have hrec : ∀ c ∈ multClass 𝓕, (fun x => c (1, x)) ∈ 𝓕 ∧
      ∀ y : ℝ × 𝒳, c y = y.1 * c (1, y.2) := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨by simpa using hf, fun y => by simp⟩
  set fc : multClass 𝓕 → 𝒳 → ℝ := fun c x => (c : ℝ × 𝒳 → ℝ) (1, x) with hfcdef
  have hfc : ∀ c : multClass 𝓕, fc c ∈ 𝓕 := fun c => (hrec c c.2).1
  have hDm : IsDonsker (Q.prod P) (multClass 𝓕) := by
    refine hD₁'.linearImage (k := 2) (fun c => ![1, ∫ x, fc c x ∂P])
      (fun c => ![⟨fun y => y.1 * (fc c y.2 - ∫ x, fc c x ∂P),
        mem_insert_of_mem _ ⟨fc c, hfc c, rfl⟩⟩, ⟨u, mem_insert _ _⟩])
      (fun _ => 0) (M := max 1 (∫ x, ‖G x‖ ∂P)) ?_ ?_ ?_
    · intro c j
      fin_cases j
      · simp
      · exact (hPf _ (hfc c)).trans (le_max_right _ _)
    · intro c j
      fin_cases j
      · exact (hc2 _ ⟨fc c, hfc c, rfl⟩).integrable one_le_two
      · exact hu2.integrable one_le_two
    · intro c y
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hudef, zero_add, one_mul]
      rw [(hrec c c.2).2 y]
      ring
  have hmm : ∀ c ∈ multClass 𝓕, Measurable c := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul ((hFm f hf).comp measurable_snd)
  have hm2 : ∀ c ∈ multClass 𝓕, MemLp c 2 (Q.prod P) := by
    rintro _ ⟨f, hf, rfl⟩
    exact memLp_prod_mul hQ2 (hf2 f hf)
  have hDm2 : IsDonskerL2 (Q.prod P) (multClass 𝓕) :=
    hDm.isDonskerL2 hmm hm2 (M := |∫ t, t ∂Q| * ∫ x, ‖G x‖ ∂P) (by
      rintro _ ⟨f, hf, rfl⟩
      rw [integral_prod_mul (fun t : ℝ => t) f, abs_mul]
      exact mul_le_mul_of_nonneg_left (hPf f hf) (abs_nonneg _))
  -- Step 3: Rademacher equicontinuity of the pair class, transferred to `𝓕`
  have hEMi : Integrable (fun y : ℝ × 𝒳 => |y.1| * ‖G y.2‖) (Q.prod P) :=
    hQ.abs.mul_prod hGi.norm
  have hEM : ∀ c ∈ multClass 𝓕, ∀ y, |c y| ≤ |y.1| * ‖G y.2‖ := by
    rintro _ ⟨f, hf, rfl⟩ y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hG f hf y.2).trans (le_abs_self _)) (abs_nonneg _)
  have hradR := hDm2.exists_lintegral_radSupMean_le_of_integrable hpm.multClass hEMi hEM
  set σ := eLpNorm id 2 Q with hσdef
  have hσt : σ ≠ ⊤ := hQ2.eLpNorm_ne_top
  have hσ0 : σ ≠ 0 := eLpNorm_id_two_ne_zero_of_lintegral_enorm_ne_zero hQ1
  have hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσt
  have hnormR : ∀ f g : 𝒳 → ℝ, Measurable f → Measurable g →
      eLpNorm ((fun y : ℝ × 𝒳 => y.1 * f y.2) - fun y => y.1 * g y.2) 2 (Q.prod P) =
        σ * eLpNorm (f - g) 2 P := fun f g hf hg => by
    rw [mul_sub_mul_fun, eLpNorm_two_mul_prod Q (hf.sub hg)]
  -- Step 4: nets and the Donsker property of `𝓕`
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨S, hS, hSn⟩ := hDm2.2.1 (σ.toReal * ε) (mul_pos hσr hε)
    refine ⟨S.image fun c x => c (1, x), ?_, fun f hf => ?_⟩
    · intro g hg
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hg
      exact (hrec c (hS hc)).1
    · obtain ⟨c, hcS, hfc⟩ := hSn (fun y => y.1 * f y.2) ⟨f, hf, rfl⟩
      obtain ⟨g, hg, rfl⟩ := hS hcS
      refine ⟨g, ?_, ?_⟩
      · have hg' : (fun x => (fun y : ℝ × 𝒳 => y.1 * g y.2) (1, x)) = g := by
          funext x; simp
        rw [← hg']
        exact Finset.mem_image_of_mem _ hcS
      · rw [hnormR f g (hFm f hf) (hFm g hg), ENNReal.ofReal_mul hσr.le,
          ENNReal.ofReal_toReal hσt] at hfc
        exact (ENNReal.mul_lt_mul_iff_right hσ0 hσt).1 hfc
  obtain ⟨-, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    set m := ∫⁻ x, ‖x‖ₑ ∂Q with hmdef
    have hmt : m ≠ ⊤ := hQ.2.ne
    obtain ⟨δ, hδ, K₀, hK⟩ := hradR (m.toReal * ε) (mul_pos (ENNReal.toReal_pos hQ1 hmt) hε)
    refine ⟨δ / σ.toReal, div_pos hδ hσr, K₀, fun k hk => ?_⟩
    set 𝓚 := pairDiff 𝓖 P (δ / σ.toReal) with h𝓚
    have hc𝓚 : 𝓚.Countable := countable_pairDiff h𝓖c _
    have hm𝓚 : ∀ h ∈ 𝓚, Measurable h := by
      rintro _ ⟨f, hf, g, hg, -, rfl⟩
      exact (hFm f (h𝓖𝓕 hf)).sub (hFm g (h𝓖𝓕 hg))
    have hsubK : multClass 𝓚 ⊆ pairDiff (multClass 𝓕) (Q.prod P) δ := by
      rintro _ ⟨_, ⟨f, hf, g, hg, hfg, rfl⟩, rfl⟩
      refine ⟨fun y => y.1 * f y.2, ⟨f, h𝓖𝓕 hf, rfl⟩, fun y => y.1 * g y.2,
        ⟨g, h𝓖𝓕 hg, rfl⟩, ?_, (mul_sub_mul_fun f g).symm⟩
      rw [hnormR f g (hFm f (h𝓖𝓕 hf)) (hFm g (h𝓖𝓕 hg))]
      calc σ * eLpNorm (f - g) 2 P < σ * ENNReal.ofReal (δ / σ.toReal) :=
            ENNReal.mul_lt_mul_right hσ0 hσt hfg
        _ = ENNReal.ofReal δ := by
            have hδ' : δ = σ.toReal * (δ / σ.toReal) := by field_simp
            conv_rhs => rw [hδ', ENNReal.ofReal_mul hσr.le, ENNReal.ofReal_toReal hσt]
    have hcM : (multClass 𝓚).Countable := hc𝓚.image _
    have hmM : ∀ h ∈ multClass 𝓚, Measurable h := by
      rintro _ ⟨v, hv, rfl⟩
      exact measurable_fst.mul ((hm𝓚 v hv).comp measurable_snd)
    have hkey : m * ((ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓚 k) ≤ m * ENNReal.ofReal ε := by
      calc m * ((ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓚 k)
          = (ENNReal.ofReal √(k : ℝ))⁻¹ * (m * radMean P 𝓚 k) := mul_left_comm _ _ _
        _ ≤ (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean (Q.prod P) (multClass 𝓚) k := by
            gcongr
            exact lintegral_enorm_mul_radMean_le_radMean_multClass hc𝓚 hm𝓚 Q hQ k
        _ = ∫⁻ y, radSupMean (multClass 𝓚) y ∂(Measure.pi fun _ : Fin k => Q.prod P) :=
            (lintegral_radSupMean_eq hcM hmM k).symm
        _ ≤ ∫⁻ y, radSupMean (pairDiff (multClass 𝓕) (Q.prod P) δ) y
              ∂(Measure.pi fun _ : Fin k => Q.prod P) :=
            lintegral_mono fun y => radSupMean_mono_class hsubK y
        _ ≤ ENNReal.ofReal (m.toReal * ε) := hK k hk
        _ = m * ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmt]
    calc ∫⁻ y, radSupMean (pairDiff 𝓕 P (δ / σ.toReal)) y ∂(Measure.pi fun _ : Fin k => P)
        = ∫⁻ y, radSupMean 𝓚 y ∂(Measure.pi fun _ : Fin k => P) :=
          lintegral_congr fun y => radSupMean_pairDiff_eq_of_net hFm hf2 hnet h𝓖𝓕 happrox _ y
      _ = (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓚 k := lintegral_radSupMean_eq hc𝓚 hm𝓚 k
      _ ≤ ENNReal.ofReal ε := (ENNReal.mul_le_mul_iff_right hQ1 hmt).1 hkey
  exact isDonskerL2_of_radSupMean_of_integrable ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ hGi hG hf2 hnet
    hrad

/-- **Theorem 2.9.2, multiplier CLT ⇒ Donsker, with an integrable envelope, for the book's Donsker
predicate** (p. 269; `IsDonsker`, p. 130): under the hypotheses of
`isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable` and `𝓕` nonempty, `𝓕` is
`P`-Donsker (`IsDonskerL2.isDonsker`, Problem 2.1.2, p. 142). -/
theorem isDonsker_of_weakConv_multProcCenteredLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonsker P 𝓕 :=
  (isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable hpm hGi hG Q hQ2 hQ1 htight
    hw).isDonsker hpm.1 hGi hG

end Converse

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`**: for every
law `P` on `ℝ`, the rational half-line indicators `x ↦ 1{x ≥ q}` with the envelope `1` and
Rademacher multipliers satisfy its hypotheses (the multiplier process converges to a tight
limit, `exists_weakConv_empProcLInf_and_multProcCenteredLInf_ratHalfLine`), so the class is
`IsDonskerL2`. The envelope of this example is bounded; a class with no envelope in `L₂(P)`
whose multiplier process converges is `exists_weakConv_multProcCenteredLInfOf_spikeClass`. -/
theorem isDonskerL2_ratHalfLineClass_of_multiplier (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  obtain ⟨ν, hν, htight, -, hw⟩ :=
      exists_weakConv_empProcLInf_and_multProcCenteredLInf_ratHalfLine P
  have : IsProbabilityMeasure ν := hν
  obtain ⟨-, -, -, hQ1, hL⟩ := radLaw_hypotheses
  exact isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable hpm _ ratHalfLineClass_le_one
    radLaw (memLp_id_two_of_lorentzNorm_ne_top radLaw hL) hQ1 htight hw

end Examples

end EmpiricalProcess
