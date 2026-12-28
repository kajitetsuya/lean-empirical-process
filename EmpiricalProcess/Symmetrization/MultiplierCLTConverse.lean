/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCLT
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Bootstrap.VC
import EmpiricalProcess.Maximal.UniformEntropy

/-!
# The converse of the unconditional multiplier central limit theorem

van der Vaart and Wellner (2023), Theorem 2.9.2 (p. 269), "only if" direction, and the
equivalence of the two directions.

## Main results

* `eventually_measure_empProc_le_of_radSupMean`, `isDonskerL2_of_radSupMean`: asymptotic
  equicontinuity in mean of the Rademacher process gives that of `𝔾ₙ` in probability
  (Lemma 2.3.1, p. 172, and Markov's inequality), hence `IsDonskerL2` with `L₂(P)` nets.
* `lintegral_enorm_mul_radMean_le_radMean_multClass`: the left inequality of Lemma 2.9.1
  (p. 267) in its Rademacher-signed form with constant `1`,
  `‖ξ‖₁ E‖∑ εᵢ Zᵢ‖ ≤ E‖∑ εᵢ ξᵢ Zᵢ‖` (not the book's form with constant `½` for mean-zero `ξ`
  without signs), through the pair class `{(t, x) ↦ t u(x)}` on `ℝ × 𝒳`.
* `isDonsker_centeredMultClass_of_weakConv`: weak convergence of the centered multiplier process
  makes the class `{(t, x) ↦ t (f(x) − Pf)}` Donsker under `Q ⊗ P`.
* `isDonskerL2_of_weakConv_multProcCenteredLInf`: **Theorem 2.9.2, "only if"**, for multipliers
  with `E ξ² < ∞` and `E|ξ| > 0` only.
* `isDonskerL2_iff_exists_weakConv_multProcCenteredLInf`,
  `isDonsker_iff_exists_weakConv_multProcCenteredLInf`: **Theorem 2.9.2**, both directions.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and an envelope in `L₂(P)` are assumed; the
  book assumes only measurable members and derives the weak second moment of the envelope from
  Lemma 2.3.9. The version with an envelope in `L₁(P)` is
  `isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`
  (`EmpiricalProcess.Symmetrization.MultiplierCLTConverseL1`).
* The "only if" direction does not identify the limit as a `P`-Brownian bridge; the
  identification (for `E ξ² = 1`, the limit of `𝔾ₙ`) comes from the "if" direction
  (`IsDonskerL2.exists_weakConv_empProcLInf_and_multProcCenteredLInf`).
* The equivalences assume `𝓕` nonempty (`[Nonempty 𝓕]`), as the library's "if" direction does.
* The book deletes the Rademacher signs with Lemma 2.3.6 (p. 175, both sides); here only the
  one-sided symmetrization Lemma 2.3.1 (p. 172) is needed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Rademacher equicontinuity in mean gives the Donsker property -/

section RadToDonsker

omit [MeasurableSpace 𝒳] in
/-- The Rademacher average of a fixed sample is `√k` times the symmetrized supremum of
Lemma 2.3.1 (p. 172) averaged over the signs: `E_ε ‖k^{-1/2} ∑ εᵢ δ_{yᵢ}‖_𝓗 =
√k E_ε ‖ℙₖ°‖_𝓗`. -/
theorem radSupMean_eq_ofReal_sqrt_mul_lintegral_symmetrizedSup (𝓗 : Set (𝒳 → ℝ)) {k : ℕ}
    (y : Fin k → 𝒳) :
    radSupMean 𝓗 y = ENNReal.ofReal (Real.sqrt k) *
      ∫⁻ e, symmetrizedSup 𝓗 k (y, e) ∂(rademacherMeasure k) := by
  rw [lintegral_rademacherMeasure_eq_unifAvg, radSupMean, unifAvg, unifAvg, mul_left_comm,
    Finset.mul_sum (a := ENNReal.ofReal (Real.sqrt k))]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [symmetrizedSup, ENNReal.mul_iSup]
  refine iSup_congr fun h => iSup_congr fun _ => ?_
  set a := ∑ i, boolSign (e i) * h (y i)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  simp only [abs_mul, abs_inv, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
  rw [← mul_assoc, ← div_eq_mul_inv, Real.sqrt_div_self', one_div]

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Rademacher equicontinuity in mean implies asymptotic equicontinuity in probability**
(Lemma 2.3.1, p. 172, symmetrization, with Markov's inequality; the step "the Rademacher variables
can be deleted" and the passage from mean to probability in the proof of Theorem 2.9.2, p. 269,
where the book uses Lemma 2.3.6, p. 175; the one-sided Lemma 2.3.1 suffices here).
For a pointwise measurable class (Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P)`: if for
every `ε > 0` there is `δ > 0` with `E E_ε ‖k^{-1/2} ∑ εᵢ δ_{Xᵢ}‖_{𝓕_δ} ≤ ε` for all large `k`
(`𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}`), then `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous in
outer probability. -/
theorem eventually_measure_empProc_le_of_radSupMean {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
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
    (hG2.integrable one_le_two).mono' (h𝓕m f hf).aestronglyMeasurable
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
    rwa [empProcSup_pairDiff_eq hG2 h𝓕m hG h𝓖𝓕 happrox δ] at h1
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

/-- **The Donsker property from Rademacher equicontinuity in mean** (the "Rademacher variables
can be deleted" step in the proof of Theorem 2.9.2, p. 269, done there by Lemma 2.3.6, p. 175;
the one-sided Lemma 2.3.1, p. 172, suffices here): a pointwise
measurable class with an envelope in `L₂(P)` that is totally bounded in `L₂(P)` and whose
Rademacher process is asymptotically `L₂(P)`-equicontinuous in mean is `IsDonskerL2`. -/
theorem isDonskerL2_of_radSupMean {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε) :
    IsDonskerL2 P 𝓕 :=
  ⟨fun f hf => hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _)),
    hnet, fun _ hx _ hη => eventually_measure_empProc_le_of_radSupMean hpm hG2 hG hrad hx hη⟩

end RadToDonsker

/-! ### The pair classes on `ℝ × 𝒳` -/

section PairClasses

omit [MeasurableSpace 𝒳] in
/-- `‖∑ cᵢ δ_{yᵢ}‖_{multClass 𝓚} = ‖∑ cᵢ tᵢ δ_{xᵢ}‖_𝓚` at pairs `yᵢ = (tᵢ, xᵢ)`. -/
theorem wSup_multClass {ι : Type*} [Fintype ι] (𝓚 : Set (𝒳 → ℝ)) (c : ι → ℝ)
    (y : ι → ℝ × 𝒳) :
    wSup (multClass 𝓚) c y = wSup 𝓚 (fun i => c i * (y i).1) (fun i => (y i).2) := by
  rw [wSup, wSup, iSup_multClass (𝓗 := 𝓚) (F := fun f => ‖∑ i, c i * f (y i)‖ₑ)]
  simp only [mul_assoc]

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The Rademacher mean of the pair class `{(t, x) ↦ t u(x) : u ∈ 𝓚}` under `Q ⊗ P` is the
averaged signed multiplier mean: `E‖∑ εᵢ (ξᵢ, Xᵢ)‖_{multClass 𝓚} = E‖∑ εᵢ ξᵢ Zᵢ‖_𝓚`. -/
theorem radMean_prod_multClass_eq {𝓚 : Set (𝒳 → ℝ)} (hc : 𝓚.Countable)
    (hm : ∀ h ∈ 𝓚, Measurable h) (Q : Measure ℝ) [IsProbabilityMeasure Q] (k : ℕ) :
    radMean (Q.prod P) (multClass 𝓚) k =
      ∫⁻ ξ, signedMean P 𝓚 ξ ∂Measure.pi (fun _ : Fin k => Q) := by
  have hcM : (multClass 𝓚).Countable := hc.image _
  have hmM : ∀ h ∈ multClass 𝓚, Measurable h := by
    rintro _ ⟨u, hu, rfl⟩
    exact measurable_fst.mul ((hm u hu).comp measurable_snd)
  have hJ : Measurable fun p : (Fin k → ℝ × 𝒳) × (Fin k → Bool) =>
      wSup 𝓚 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2) :=
    measurable_wSup hc hm (fun i => (boolSign_measurable.comp ((measurable_pi_apply i).comp
      measurable_snd)).mul (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))
      (fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [← lintegral_pairs_signed_eq hc hm Q k, radMean, signedMean_eq_lintegral hcM hmM,
    rademacherMeasure_eq_pi, lintegral_prod _ hJ.aemeasurable,
    lintegral_lintegral_swap hJ.aemeasurable]
  refine lintegral_congr fun e => ?_
  simp only [weightedMean]
  refine lintegral_congr fun y => ?_
  rw [wSup_multClass]
  simp only [one_mul]

/-- **Lemma 2.9.1, left inequality, Rademacher-signed form, through the pair class** (p. 267):
for a countable class of measurable functions and integrable multipliers,
`‖ξ‖₁ E‖∑ εᵢ Zᵢ‖_𝓚 ≤ E‖∑ εᵢ ξᵢ Zᵢ‖_𝓚` (constant `1`, the signed form; not the book's
`½ ‖ξ‖₁ E‖∑ εᵢ Zᵢ‖ ≤ E‖∑ ξᵢ Zᵢ‖` for mean-zero `ξ`), and the right side is the Rademacher mean
of the pair class `{(t, x) ↦ t u(x)}` under `Q ⊗ P`. -/
theorem lintegral_enorm_mul_radMean_le_radMean_multClass {𝓚 : Set (𝒳 → ℝ)}
    (hc : 𝓚.Countable) (hm : ∀ h ∈ 𝓚, Measurable h) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable id Q) (k : ℕ) :
    (∫⁻ x, ‖x‖ₑ ∂Q) * radMean P 𝓚 k ≤ radMean (Q.prod P) (multClass 𝓚) k := by
  rw [radMean_prod_multClass_eq hc hm Q k]
  exact lintegral_enorm_mul_radMean_le hc hm Q hQ k

/-- `‖t h(x)‖_{L₂(Q ⊗ P)} = ‖ξ‖_{L₂(Q)} ‖h‖_{L₂(P)}` for `h` a.e. strongly measurable. -/
theorem eLpNorm_two_mul_prod_of_aestronglyMeasurable (Q : Measure ℝ) [SFinite Q]
    {h : 𝒳 → ℝ} (hh : AEStronglyMeasurable h P) :
    eLpNorm (fun y : ℝ × 𝒳 => y.1 * h y.2) 2 (Q.prod P) = eLpNorm id 2 Q * eLpNorm h 2 P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (f := fun y : ℝ × 𝒳 => y.1 * h y.2)
      (measurable_fst.aestronglyMeasurable.mul hh.comp_snd),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      measurable_id.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← lintegral_prod_mul (measurable_id.eNorm.pow_const _).aemeasurable
      (hh.eNorm.pow_const _)]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rfl

/-- `t h(x) ∈ L₂(Q ⊗ P)` for `ξ ∈ L₂(Q)` and `h ∈ L₂(P)`. -/
theorem memLp_prod_mul {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ2 : MemLp id 2 Q)
    {h : 𝒳 → ℝ} (h2 : MemLp h 2 P) :
    MemLp (fun y : ℝ × 𝒳 => y.1 * h y.2) 2 (Q.prod P) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_two_mul_prod_of_aestronglyMeasurable Q h2.aestronglyMeasurable]
  exact ENNReal.mul_lt_top hQ2.eLpNorm_lt_top h2.eLpNorm_lt_top

omit [IsProbabilityMeasure P] in
/-- The pair class of a pointwise measurable class is pointwise measurable. -/
theorem IsPointwiseMeasurable.multClass {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) :
    IsPointwiseMeasurable (multClass 𝓕) := by
  obtain ⟨hm, 𝓖, h𝓖, hc, happrox⟩ := hpm
  refine ⟨?_, EmpiricalProcess.multClass 𝓖, image_mono h𝓖, hc.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul ((hm f hf).comp measurable_snd)
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hlim⟩ := happrox f hf
    exact ⟨fun m y => y.1 * g m y.2, fun m => ⟨g m, hg m, rfl⟩,
      fun y => (hlim y.2).const_mul y.1⟩

/-- The centered pair class `{(t, x) ↦ t (f(x) − Pf) : f ∈ 𝓕}` on `ℝ × 𝒳`: its empirical process
under `Q ⊗ P` is the centered multiplier process `n^{-1/2} ∑ ξᵢ (f(Xᵢ) − Pf)`. -/
noncomputable def centeredMultClass (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Set (ℝ × 𝒳 → ℝ) :=
  (fun f y => y.1 * (f y.2 - ∫ x, f x ∂P)) '' 𝓕

/-- `E ξ (f(X) − Pf) = 0` for every `f` and every law of `ξ` (no integrability needed: if `f` is
not integrable both integrals vanish by convention). -/
theorem integral_prod_mul_sub_integral (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (f : 𝒳 → ℝ) : ∫ y, y.1 * (f y.2 - ∫ x, f x ∂P) ∂(Q.prod P) = 0 := by
  rw [integral_prod_mul (fun t : ℝ => t) (fun x => f x - ∫ x, f x ∂P)]
  by_cases hf : Integrable f P
  · rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self, mul_zero]
  · have h0 : ∫ x, f x ∂P = 0 := integral_undef hf
    simp [h0]

/-- **The centered multiplier CLT makes the centered pair class Donsker**: if the centered
multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel
law, then `centeredMultClass P 𝓕` is `Q ⊗ P`-Donsker (`IsDonsker`). Its empirical process is the
multiplier process reindexed along a section of `f ↦ (t, x) ↦ t (f(x) − Pf)`; reindexing is
continuous on `ℓ^∞`. No moment condition on `ξ` beyond integrability is used. -/
theorem isDonsker_centeredMultClass_of_weakConv {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ : Integrable id Q) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonsker (Q.prod P) (centeredMultClass P 𝓕) := by
  classical
  have hPf : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, ‖G x‖ ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.norm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  set E : ℝ × 𝒳 → ℝ := fun y => |y.1| * (‖G y.2‖ + ∫ x, ‖G x‖ ∂P) with hEdef
  have hEi : Integrable E (Q.prod P) := hQ.abs.mul_prod (hGi.norm.add (integrable_const _))
  have hE : ∀ h ∈ centeredMultClass P 𝓕, ∀ y, |h y| ≤ E y := by
    rintro _ ⟨f, hf, rfl⟩ y
    simp only [hEdef]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |f y.2 - ∫ x, f x ∂P| ≤ |f y.2| + |∫ x, f x ∂P| := abs_sub _ _
      _ ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P :=
          add_le_add ((hG f hf y.2).trans (le_abs_self _)) (hPf f hf)
  have hB := isPointwiseCenteredBounded_of_envelope hEi hE
  set s : centeredMultClass P 𝓕 → 𝓕 := fun h => ⟨h.2.choose, h.2.choose_spec.1⟩ with hsdef
  have hs : ∀ h : centeredMultClass P 𝓕, (fun y : ℝ × 𝒳 =>
      y.1 * ((s h : 𝒳 → ℝ) y.2 - ∫ x, (s h : 𝒳 → ℝ) x ∂P)) = h := fun h => h.2.choose_spec.2
  have hΦ : Continuous (lInfPrecomp s) := continuous_lInfPrecomp s
  have heq : ∀ n (z : Fin n → ℝ × 𝒳),
      lInfPrecomp s (multProcCenteredLInf P hGi hG z) = empProcLInfOf (Q.prod P) hB z := by
    intro n z
    ext h
    rw [lInfPrecomp_apply, multProcCenteredLInf_apply, empProcLInfOf_apply, empProc]
    conv_rhs => rw [← hs h]
    simp only [integral_prod_mul_sub_integral Q, sub_zero]
  refine ⟨hB, ν.map (lInfPrecomp s),
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance,
    isTight_map_of_continuous htight hΦ, ?_⟩
  have hw' := hw.map hΦ
  simp only [heq] at hw'
  exact hw'

end PairClasses

/-! ### The converse -/

section Converse

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.9.2, "only if" direction** (p. 269), in the library's `L₂(P)` form: if the
centered multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a tight
Borel law, then `𝓕` is `IsDonskerL2`. Here `𝓕` is pointwise measurable (Example 2.3.4, p. 174)
with an envelope `G ∈ L₂(P)`, and the i.i.d. multipliers `ξᵢ ∼ Q`, independent of the data
(the coordinates of `((ℝ × 𝒳)^∞, (Q ⊗ P)^∞)`), satisfy only `E ξ² < ∞` and `E|ξ| > 0`.

Proof (the book's route through the asymptotic equicontinuity conditions, with the multiplier
process written as an empirical process of the pairs `(ξᵢ, Xᵢ)`):
1. the centered multiplier process is the empirical process of the class
   `{(t, x) ↦ t (f(x) − Pf)}` under `Q ⊗ P`, which is therefore `Q ⊗ P`-Donsker
   (`isDonsker_centeredMultClass_of_weakConv`), hence `IsDonskerL2` (Theorem 1.5.7, necessity:
   `IsDonsker.isDonskerL2`);
2. adjoining `(t, x) ↦ t` and taking bounded linear combinations (`t f(x) = t (f(x) − Pf) +
   Pf · t`), the uncentred pair class `{(t, x) ↦ t f(x)}` is `Q ⊗ P`-Donsker
   (`IsDonsker.linearImage`), hence `IsDonskerL2`;
3. its Rademacher process is asymptotically equicontinuous in mean (Lemma 2.3.11 and
   desymmetrization, `IsDonskerL2.exists_lintegral_radSupMean_le_of_memLp`), and the left
   inequality of Lemma 2.9.1 (`lintegral_enorm_mul_radMean_le_radMean_multClass`) transfers
   this to the Rademacher process of `𝓕`, with `‖t(f − g)‖_{Q⊗P,2} = ‖ξ‖₂ ‖f − g‖_{P,2}`;
4. symmetrization (Lemma 2.3.1) and Markov's inequality give the asymptotic equicontinuity of
   `𝔾ₙ` (`isDonskerL2_of_radSupMean`); total boundedness of `𝓕` in `L₂(P)` is read off from that
   of the pair class.

Deviations from the book: the book assumes nothing on `𝓕` beyond measurability of its members
and derives `P*(F > x) = o(x⁻²)` from Lemma 2.3.9; here pointwise measurability and an envelope
in `L₂(P)` are assumed. The book's multiplier hypotheses (`E ξ = 0`, `E ξ² = 1`,
`‖ξ‖_{2,1} < ∞`) are weakened to `E ξ² < ∞` and `E|ξ| > 0` for this direction. -/
theorem isDonskerL2_of_weakConv_multProcCenteredLInf {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonskerL2 P 𝓕 := by
  classical
  have hFm := hpm.1
  have hGi : Integrable G P := hG2.integrable one_le_two
  have hQ : Integrable id Q := hQ2.integrable one_le_two
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hPf : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, ‖G x‖ ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.norm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hPG : 0 ≤ ∫ x, ‖G x‖ ∂P := integral_nonneg fun x => norm_nonneg _
  -- Step 1: the centered pair class
  have hDc : IsDonsker (Q.prod P) (centeredMultClass P 𝓕) :=
    isDonsker_centeredMultClass_of_weakConv hGi hG Q hQ htight hw
  have hcm : ∀ h ∈ centeredMultClass P 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  have hc2 : ∀ h ∈ centeredMultClass P 𝓕, MemLp h 2 (Q.prod P) := by
    rintro _ ⟨f, hf, rfl⟩
    exact memLp_prod_mul hQ2 ((hf2 f hf).sub (memLp_const _))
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
  have hEM2 : MemLp (fun y : ℝ × 𝒳 => |y.1| * ‖G y.2‖) 2 (Q.prod P) := by
    refine (memLp_prod_mul hQ2 hG2).of_le ((continuous_abs.measurable.comp
      measurable_fst).aestronglyMeasurable.mul hG2.aestronglyMeasurable.norm.comp_snd)
      (Eventually.of_forall fun y => ?_)
    simp [norm_mul]
  have hEM : ∀ c ∈ multClass 𝓕, ∀ y, |c y| ≤ |y.1| * ‖G y.2‖ := by
    rintro _ ⟨f, hf, rfl⟩ y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hG f hf y.2).trans (le_abs_self _)) (abs_nonneg _)
  have hradR := hDm2.exists_lintegral_radSupMean_le_of_memLp hpm.multClass hEM2 hEM
  set σ := eLpNorm id 2 Q with hσdef
  have hσt : σ ≠ ⊤ := hQ2.eLpNorm_ne_top
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [hσdef, eLpNorm_eq_zero_iff two_ne_zero] at h0
    apply hQ1
    have : ∫⁻ x, ‖x‖ₑ ∂Q = ∫⁻ _, 0 ∂Q :=
      lintegral_congr_ae (h0.mono fun x hx => by
        simp only [id, Pi.zero_apply] at hx
        simp [hx])
    simpa using this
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
          lintegral_congr fun y => radSupMean_pairDiff_eq hG2 hFm hG h𝓖𝓕 happrox _ y
      _ = (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓚 k := lintegral_radSupMean_eq hc𝓚 hm𝓚 k
      _ ≤ ENNReal.ofReal ε := (ENNReal.mul_le_mul_iff_right hQ1 hmt).1 hkey
  exact isDonskerL2_of_radSupMean ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ hG2 hG hnet hrad

/-- `0 < E ξ²` forces `E|ξ| > 0`. -/
theorem lintegral_enorm_ne_zero_of_integral_sq_pos {Q : Measure ℝ} (h : 0 < ∫ t, t ^ 2 ∂Q) :
    ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0 := by
  intro h0
  have hae := (lintegral_eq_zero_iff measurable_eNorm).1 h0
  have : ∫ t, t ^ 2 ∂Q = 0 := by
    rw [integral_congr_ae (hae.mono fun t ht => show t ^ 2 = (0 : ℝ → ℝ) t by
      have ht' : t = 0 := by simpa using ht
      simp [ht'])]
    simp
  linarith

/-- **Theorem 2.9.2** (p. 269), both directions, in the library's `L₂(P)` form: for a nonempty
pointwise measurable class with an envelope in `L₂(P)` and i.i.d. multipliers with `E ξ = 0`,
`0 < E ξ²` and `‖ξ‖_{2,1} < ∞`, independent of the data, `𝓕` is `IsDonskerL2` if and only if
the centered multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a
tight Borel law. The "only if" direction (multiplier CLT ⇒ Donsker) is
`isDonskerL2_of_weakConv_multProcCenteredLInf` (it needs only `E ξ² < ∞` and `E|ξ| > 0`), the
"if" direction (Donsker ⇒ multiplier CLT) `IsDonskerL2.exists_weakConv_multProcCenteredLInf`;
for `E ξ² = 1` the limit is that of `𝔾ₙ`
(`IsDonskerL2.exists_weakConv_empProcLInf_and_multProcCenteredLInf`). The book's hypotheses on
`𝓕` are weaker (measurability of the members only); see the deviations listed for the two
directions. -/
theorem isDonskerL2_iff_exists_weakConv_multProcCenteredLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    IsDonskerL2 P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν := by
  constructor
  · intro hD
    obtain ⟨ν, hν, ht, hw, -⟩ := hD.exists_weakConv_multProcCenteredLInf hpm hG2 hG Q hQ0 hL hQ2
    exact ⟨ν, hν, ht, hw⟩
  · rintro ⟨ν, hν, ht, hw⟩
    exact isDonskerL2_of_weakConv_multProcCenteredLInf hpm hG2 hG Q
      (memLp_id_two_of_lorentzNorm_ne_top Q hL) (lintegral_enorm_ne_zero_of_integral_sq_pos hQ2)
      ht hw

/-- **Theorem 2.9.2** (p. 269), both directions, for the book's Donsker predicate `IsDonsker`
(p. 130), under the hypotheses of `isDonskerL2_iff_exists_weakConv_multProcCenteredLInf`; the two
predicates agree here by Problem 2.1.2 (`isDonsker_iff_isDonskerL2`). -/
theorem isDonsker_iff_exists_weakConv_multProcCenteredLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  rw [isDonsker_iff_isDonskerL2 hpm.1 hf2 (hG2.integrable one_le_two) hG]
  exact isDonskerL2_iff_exists_weakConv_multProcCenteredLInf hpm hG2 hG Q hQ0 hL hQ2

end Converse

end EmpiricalProcess
