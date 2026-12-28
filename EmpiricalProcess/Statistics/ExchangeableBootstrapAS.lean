/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapPermutation
import EmpiricalProcess.Statistics.ExchangeableBootstrapRank
import EmpiricalProcess.Bootstrap.AlmostSure
import EmpiricalProcess.Statistics.DeltaMethodMeasurable

/-!
# The exchangeable bootstrap almost surely, and its measurability clause

van der Vaart and Wellner (2023), Theorem 3.7.13 (p. 501) and its proof (p. 502).

The in-probability first assertion is `tendsto_measure_dBL_exchCondLaw` in
`Statistics/ExchangeableBootstrap.lean`. This file proves the two remaining clauses:

* "If `P*‖f − Pf‖²_𝓕 < ∞`, then the convergence is also outer almost surely": almost surely
  `sup_{h ∈ BL₁} |E_W h(Ĝₙ) − E h(c 𝔾)| → 0`;
* "the sequence `E_W h(Ĝₙ)* − E_W h(Ĝₙ)_*` converges to zero in outer probability" (the
  measurability clause), and its almost sure version.

Page numbers are printed pages.

## Setting

As in `Statistics/ExchangeableBootstrap.lean`: i.i.d. data `X₀, X₁, …` on `(Ω, μ)` with law `P`,
exchangeable weight laws `Q n` on `ℝⁿ` independent of the data, `Ĝₙ = exchProc hG x w =
n^{-1/2} ∑ᵢ (wᵢ − w̄) δ_{xᵢ} ∈ ℓ^∞(𝓕)` and its conditional law `exchCondLaw hG (Q n) x`. The
stars of the measurability clause are the measurable cover and minorant on the product
`(Ω × ℝⁿ, μ ⊗ Qₙ)` of data and weights (`condCoverGap`, `CondAsymptoticallyMeasurableAS`,
`CondAsymptoticallyMeasurableOuterProb` of `Statistics/DeltaMethodMeasurable.lean`).

## Main results

* `exists_ae_limsup_exchSupMean_le`: conditional asymptotic equicontinuity almost surely,
  `limsup_n E_W ‖Ĝₙ‖_{𝓕_δ} ≤ 16 L ε` almost surely for a suitable `δ`.
* `ae_tendsto_dBL_map_coordVec_exchCondLaw`: almost sure convergence of the marginals.
* `ae_tendsto_dBL_exchCondLaw`: **Theorem 3.7.13, almost sure assertion**, given `RankCLT`.
* `condCoverGap_exchProc_ae_le`: the cover gap is at most `2 E_W ‖Ĝₙ‖_{𝓕_δ}`.
* `condAsymptoticallyMeasurableAS_exchProc`,
  `condAsymptoticallyMeasurableOuterProb_exchProc`: **Theorem 3.7.13, measurability clause**,
  almost surely and in outer probability.
* `exists_weakConv_and_ae_tendsto_dBL_exchCondLaw` (and `_unconditional`): both clauses for
  Donsker classes with the limit constructed.
* `exists_ae_tendsto_dBL_withoutReplacement_ratHalfLine`: non-vacuity (the bootstrap without
  replacement of Example 3.7.14, rational half-line indicators, every law `P` on `ℝ`).

## Proof and deviations from the book

* **Equicontinuity.** The book applies the exchangeable multiplier inequality (Lemma 3.7.7) with
  `Zᵢ = Xᵢ − ℙₙ` fixed, Hoeffding's inequality (Proposition A.1.10) and the almost sure Efron
  bootstrap bound of the proof of Theorem 3.7.3. Here the multiplier inequality given the data
  is `exchSupMean_le` (`Statistics/ExchangeableBootstrapPermutation.lean`), whose subsample sums
  are symmetrized directly (`permPartialSup_le_two_mul_permRadAvg`) instead of passing through
  sampling with replacement; the resulting Rademacher averages of subsamples are controlled
  almost surely by the reverse martingale argument of display (3.7.5) (Hewitt–Savage zero-one
  law and Corollary 2.9.9), as in `Bootstrap/AlmostSure.lean`. Exchangeability is used for this
  half (the in-probability proof does not use it).
* **Hypotheses.** Those of the in-probability theorem `tendsto_measure_dBL_exchCondLaw`
  (pointwise measurability, an envelope `G ∈ L₂(P)`, finite nets, `hrad`; the library's form of
  (3.7.8) with the layer condition `hlay`; weights need not be nonnegative and `τ² = 0` is
  allowed). The book's extra condition `P*‖f − Pf‖²_𝓕 < ∞` for the almost sure clause is implied
  by the envelope condition `G ∈ L₂(P)` (stronger than the book's hypotheses even for the
  in-probability clause), which is already assumed, so no hypothesis is added.
* **"Outer almost surely".** The almost sure assertion is that the exceptional set of sample
  sequences is `μ`-null. The book's outer almost sure convergence (of the measurable cover of
  `ω ↦ d_BL(…)`) and `ProdCondWeakConvOuterAS` are proved in
  `Statistics/ExchangeableBootstrapOuterAS.lean` (`tendstoOuterAS_dBL_exchCondLaw`,
  `prodCondWeakConvOuterAS_exchProc`), through a measurable majorant of that map. The
  cover gaps of the measurability clause are measurable in
  the data, so for that clause almost sure and outer almost sure convergence agree.
* **Measurability clause.** The book derives it from unconditional asymptotic measurability;
  here it is proved directly: `h(Ĝₙ)` is sandwiched between jointly measurable maps built from
  its projection on a finite net and the oscillation over a countable subclass, so the gap is
  at most twice the conditional mean oscillation, which tends to zero almost surely. The book
  states the clause in outer probability; the almost sure version is read from the book's last
  sentence of Theorem 3.7.13 as applying to both clauses (as in Theorem 3.7.2 (iii)), or else
  is a strengthening.
* **Lemma 3.7.16** is not used in the book's proof of Theorem 3.7.13 (it enters the proof of
  Theorem 3.7.2), and its almost sure form is not formalized; the in-probability form for
  countable classes is `tendsto_measure_measure_wSup_centeredClass_gt`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Conditional asymptotic equicontinuity almost surely -/

section Oscillation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The Rademacher condition `hrad` on the product space gives the same bound along the
sample. -/
theorem lintegral_radSupMean_pairDiff_eq_pi (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (δ : ℝ) (k : ℕ) :
    ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ =
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  have hc : (pairDiff 𝓖 (μ.map (X 0)) δ).Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ h ∈ pairDiff 𝓖 (μ.map (X 0)) δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  simp only [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
  rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective,
    lintegral_map (measurable_radSupMean hc hm k) (measurable_pi_iff.2 fun i : Fin k => hX i)]

/-- **Conditional asymptotic equicontinuity of the exchangeable bootstrap almost surely** (proof
of Theorem 3.7.13, p. 502, last sentence: under the envelope condition the convergence is
outer almost sure). Under the hypotheses of `tendsto_measure_dBL_exchCondLaw` (exchangeable
weight laws `Q n` with the layer condition `hlay` and `n^{-1/2} E maxᵢ |ξₙᵢ| → 0`, a pointwise
measurable class with envelope `G ∈ L₂(P)` and the Rademacher condition `hrad`), for every
`ε > 0` there is `δ > 0` such that almost surely `limsup_n E_W ‖Ĝₙ‖_{𝓕_δ} ≤ 16 L ε`.

Proof: the exchangeable multiplier inequality given the data (`exchSupMean_le`) bounds
`E_W ‖Ĝₙ‖_{𝓕_δ}` by `4 n₀ ℙₙ F · n^{-1/2} E maxᵢ |ξₙᵢ| + 4 L max_{n₀ < K ≤ n} R_K`, with
`R_K` the Rademacher averages of subsamples of size `K` (`permRadAvg`) and `F` an envelope of
`𝓕_δ`. The first term tends to zero almost surely by the strong law of large numbers; given
the symmetric σ-field `Sₙ`, each `R_K` is at most `E[sup_{K > n₀} U_K | Sₙ]`, which converges
almost surely to `E sup_{K > n₀} U_K ≤ 4ε` by the Hewitt–Savage zero-one law (the reverse
martingale argument of display (3.7.5), p. 498, as in `exists_ae_limsup_bootSupMean_le`). -/
theorem exists_ae_limsup_exchSupMean_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ ω ∂μ, limsup (fun n => exchSupMean (pairDiff 𝓕 P δ) (Q n)
      (fun i : Fin n => X i ω)) atTop ≤ 16 * L * ENNReal.ofReal ε := by
  subst hP
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  set P := μ.map (X 0) with hP
  have hG1 : Integrable G P := hG2.integrable one_le_two
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε hε
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- a measurable envelope of `𝓗`
  set Fe : 𝒳 → ℝ≥0∞ := fun y => supAbs 𝓗 fun h => h y with hFe
  have hFem : Measurable Fe := by
    show Measurable fun y => ⨆ h ∈ 𝓗, ENNReal.ofReal |h y|
    exact Measurable.biSup _ hc fun h hh =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm h hh))
  have hFe_env : ∀ h ∈ 𝓗, ∀ y, ENNReal.ofReal |h y| ≤ Fe y := fun h hh y =>
    le_iSup₂ (f := fun h (_ : h ∈ 𝓗) => ENNReal.ofReal |h y|) h hh
  have hFe_le : ∀ y, Fe y ≤ ENNReal.ofReal |2 * G y| := fun y => iSup₂_le fun h hh => by
    obtain ⟨f, hf, g, hg, _, rfl⟩ := hh
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f (h𝓖F hf) y
    have h2 := hG g (h𝓖F hg) y
    calc |(f - g) y| ≤ |f y| + |g y| := abs_sub _ _
      _ ≤ 2 * G y := by linarith
      _ ≤ |2 * G y| := le_abs_self _
  have hFe_ne : ∀ y, Fe y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFe_le y)
  set F : 𝒳 → ℝ := fun y => (Fe y).toReal with hFdef
  have hFm' : Measurable F := hFem.ennreal_toReal
  have hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y := fun h hh y =>
    (ENNReal.ofReal_le_iff_le_toReal (hFe_ne y)).1 (hFe_env h hh y)
  have hFle : ∀ y, F y ≤ |2 * G y| := fun y =>
    ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (hFe_le y)
  have hZint : Integrable (fun ω => F (X 0 ω)) μ :=
    ((hG1.comp_measurable (hX 0)).const_mul 2).abs.mono' (hFm'.comp (hX 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hFle (X 0 ω))
  have hF2 : ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ < ⊤ := by
    have hsq := (hG2.const_mul 2).integrable_sq
    have h1 : ∫⁻ z, ENNReal.ofReal (F z) ^ 2 ∂P < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hsq.lintegral_lt_top
      rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc F z ^ 2 ≤ |2 * G z| ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hFle z) 2
        _ = (2 * G z) ^ 2 := sq_abs _
    rw [hP, lintegral_map (f := fun z => ENNReal.ofReal (F z) ^ 2)
      ((ENNReal.measurable_ofReal.comp hFm').pow_const 2) (hX 0)] at h1
    exact h1
  have hofF : ∀ y, ENNReal.ofReal (F y) = Fe y := fun y => ENNReal.ofReal_toReal (hFe_ne y)
  have hEFe : ∀ i, ∫⁻ ω, Fe (X i ω) ∂μ < ⊤ := fun i => by
    have h0 : ∫⁻ ω, Fe (X 0 ω) ∂μ < ⊤ := by
      simpa only [hofF] using hZint.lintegral_lt_top
    exact (((hid i).comp hFem).lintegral_eq).trans_lt h0
  -- the Rademacher averages `U_K` of the first `K` observations
  have hfinU : ∀ (k : ℕ) (y : Fin k → 𝒳), radSup 𝓗 y ≠ ⊤ := fun k y =>
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hFe_ne _)
      ((radSup_eq_radSupMean 𝓗 y).trans_le (radSupMean_le_sum 𝓗 hFe_env y))
  set U : ℕ → Ω → ℝ≥0∞ := fun K ω => radSup 𝓗 (fun i : Fin K => X i ω) with hU
  have hUm : ∀ K, Measurable (U K) := fun K => measurable_radSup hc hm hX K
  have hEU_ne : ∀ K, ∫⁻ ω, U K ω ∂μ ≠ ⊤ := fun K => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω =>
      (radSup_eq_radSupMean 𝓗 _).trans_le (radSupMean_le_sum 𝓗 hFe_env _))
    rw [lintegral_finsetSum (f := fun (i : Fin K) ω => Fe (X i ω)) _
      fun i _ => hFem.comp (hX i)]
    exact ENNReal.sum_ne_top.2 fun i _ => (hEFe i).ne
  have hEU_K₀ : ∀ K ≥ K₀, ∫⁻ ω, U K ω ∂μ ≤ ENNReal.ofReal ε := fun K hK => by
    calc ∫⁻ ω, U K ω ∂μ
        = ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin K => X i ω) ∂μ :=
          lintegral_congr fun ω => by
            rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
            exact radSup_eq_radSupMean _ _
      _ = ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin K => P) :=
          lintegral_radSupMean_pairDiff_eq_pi hX hind hid ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ hG2 hG
            δ K
      _ ≤ _ := hK₀ K hK
  have hM : (⨆ K, ∫⁻ ω, U K ω ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ε + ∑ K ∈ Finset.range K₀, ∫⁻ ω, U K ω ∂μ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun K _ => hEU_ne K⟩)
      (iSup_le fun K => ?_)
    by_cases hK : K₀ ≤ K
    · exact (hEU_K₀ K hK).trans le_self_add
    · exact (Finset.single_le_sum (f := fun K => ∫⁻ ω, U K ω ∂μ) (fun _ _ => bot_le)
        (Finset.mem_range.2 (not_le.1 hK))).trans le_add_self
  have hsup : ∫⁻ ω, ⨆ K, U K ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_iSup_radSup_le hX hind hid hc hm hFm' hFenv)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hM,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF2.ne)⟩
  -- the tail suprema `V n₀ = sup_{K ≥ n₀} U_K`
  set V : ℕ → Ω → ℝ≥0∞ := fun n₀ ω => ⨆ K ≥ n₀, U K ω with hV
  have hVm : ∀ n₀, Measurable (V n₀) := fun n₀ =>
    Measurable.iSup fun K => Measurable.iSup fun _ => hUm K
  have hVanti : Antitone V := fun a b hab ω =>
    iSup₂_mono' fun K hK => ⟨K, hab.trans hK, le_rfl⟩
  have hV0 : ∫⁻ ω, V 0 ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top hsup
    (lintegral_mono fun ω => iSup₂_le fun K _ => le_iSup (fun K => U K ω) K)
  have hlimsupU : ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ ≤ 3 * ENNReal.ofReal ε := by
    have hae := ae_limsup_radSup_le hX hind hid hc hm hFm' hFenv hF2
    have hL' : limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ≤ ENNReal.ofReal ε :=
      limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K₀, hEU_K₀⟩)
    calc ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ = ∫⁻ ω, limsup (fun K => U K ω) atTop ∂μ :=
          lintegral_congr fun ω => by rw [limsup_eq_iInf_iSup_of_nat]
      _ ≤ ∫⁻ ω, 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ∂μ := lintegral_mono_ae hae
      _ = 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ 3 * ENNReal.ofReal ε := by gcongr
  have hinf : ⨅ n₀, ∫⁻ ω, V n₀ ω ∂μ < ENNReal.ofReal (4 * ε) := by
    rw [← lintegral_iInf hVm hVanti hV0]
    refine hlimsupU.trans_lt ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨n₀, hn₀⟩ := iInf_lt_iff.1 hinf
  have hVn₁ : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≤ ENNReal.ofReal (4 * ε) :=
    (lintegral_mono (hVanti (Nat.le_succ n₀))).trans hn₀.le
  have hVn₁ne : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVn₁
  set W : Ω → ℝ := fun ω => (V (n₀ + 1) ω).toReal with hW
  have hWint : Integrable W μ :=
    integrable_toReal_of_lintegral_ne_top (hVm (n₀ + 1)).aemeasurable hVn₁ne
  have hVfin : ∀ᵐ ω ∂μ, V (n₀ + 1) ω < ⊤ := ae_lt_top (hVm (n₀ + 1)) hVn₁ne
  have hWmean : ENNReal.ofReal (∫ ω, W ω ∂μ) = ∫⁻ ω, V (n₀ + 1) ω ∂μ := by
    show ENNReal.ofReal (∫ ω, (V (n₀ + 1) ω).toReal ∂μ) = _
    rw [integral_toReal (hVm (n₀ + 1)).aemeasurable hVfin, ENNReal.ofReal_toReal hVn₁ne]
  have huint : ∀ K, Integrable (fun ω => (U K ω).toReal) μ := fun K =>
    integrable_toReal_of_lintegral_ne_top (hUm K).aemeasurable (hEU_ne K)
  have hule : ∀ K, n₀ + 1 ≤ K → (fun ω => (U K ω).toReal) ≤ᵐ[μ] W := fun K hK => by
    filter_upwards [hVfin] with ω hω
    exact ENNReal.toReal_mono hω.ne (le_iSup₂ (f := fun K (_ : K ≥ n₀ + 1) => U K ω) K hK)
  have hφm : ∀ K, Measurable fun y : Fin K → 𝒳 => (radSup 𝓗 y).toReal := fun K => by
    simp only [radSup_eq_radSupMean]
    exact (measurable_radSupMean hc hm K).ennreal_toReal
  -- subsample averages are conditional expectations given the symmetric σ-field
  have hA : ∀ᵐ ω ∂μ, ∀ n K, n₀ + 1 ≤ K → K ≤ n →
      permRadAvg 𝓗 (fun i : Fin n => X i ω) K ≤ ENNReal.ofReal (μ[W | symmSigma X n] ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun K => ?_
    by_cases hK : n₀ + 1 ≤ K ∧ K ≤ n
    · have h12 := (condExp_symmSigma_ae_eq_average hX hind hid hK.2 (hφm K)
        (huint K)).symm.trans_le (condExp_mono (m := symmSigma X n) (huint K) hWint
          (hule K hK.1))
      filter_upwards [h12] with ω h _ _
      rw [permRadAvg_eq_ofReal 𝓗 hK.2 _ fun σ => hfinU _ _]
      exact ENNReal.ofReal_le_ofReal h
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hK
  have hB := tendsto_ae_condExp_symmSigma hX hind hid hWint
  -- the strong law for the envelope
  have hC := strong_law_ae_real (fun i ω => F (X i ω)) hZint
    (fun i j hij => (hind.comp (fun _ => F) (fun _ => hFm')).indepFun hij)
    (fun i => (hid i).comp hFm')
  filter_upwards [hA, hB, hC] with ω hAω hBω hCω
  have henv : ∀ n, envAvg 𝓗 (fun i : Fin n => X i ω) =
      ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n) := fun n => by
    refine Eq.trans ?_ (inv_mul_sum_eq_ofReal (fun i => Fe (X i ω)) (fun i => hFe_ne _) n)
    rw [envAvg_eq]
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ≥0∞, R = fun n : ℕ =>
      4 * (n₀ : ℝ≥0∞) * ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n) *
        ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) +
      4 * L * ENNReal.ofReal (μ[W | symmSigma X n] ω) := ⟨_, rfl⟩
  have hbound : ∀ n ≥ n₀ + 1, exchSupMean (pairDiff 𝓕 P δ) (Q n)
      (fun i : Fin n => X i ω) ≤ R n := by
    intro n hn
    have hn0 : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
    have heq : exchSupMean (pairDiff 𝓕 P δ) (Q n) (fun i : Fin n => X i ω) =
        exchSupMean 𝓗 (Q n) (fun i : Fin n => X i ω) := by
      refine lintegral_congr fun w => ?_
      exact supAbs_pairDiff_eq hG2 hFm hG h𝓖F happrox δ
        (fun i => (√(n : ℝ))⁻¹ * centeredWeights w i) (fun i : Fin n => X i ω) fun h => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    have hMx : (⨆ K ∈ Finset.Icc (n₀ + 1) n, permRadAvg 𝓗 (fun i : Fin n => X i ω) K) ≤
        ENNReal.ofReal (μ[W | symmSigma X n] ω) := by
      refine iSup₂_le fun K hK => ?_
      have hK' := Finset.mem_Icc.1 hK
      exact hAω n K hK'.1 hK'.2
    have hlay' : ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ L := by
      rw [ENNReal.ofReal_inv_of_pos hn0]
      calc _ ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * (ENNReal.ofReal √(n : ℝ) * L) :=
            mul_le_mul_right (hlay n) _
        _ ≤ L := by
            rw [← mul_assoc]
            exact mul_le_of_le_one_left zero_le (inv_mul_self_le_one _)
    have hcen := centeredEnvAvg_le 𝓗 (fun i : Fin n => X i ω)
    rw [henv] at hcen
    rw [heq, hR]
    refine (exchSupMean_le 𝓗 (hQ n) _ (n₀ := n₀ + 1) (by omega)).trans ?_
    simp only [Nat.add_sub_cancel]
    have hc' : ENNReal.ofReal (√(n : ℝ))⁻¹ = (ENNReal.ofReal √(n : ℝ))⁻¹ :=
      ENNReal.ofReal_inv_of_pos hn0
    calc ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * ((n₀ : ℝ≥0∞) *
          centeredEnvAvg 𝓗 (fun i : Fin n => X i ω) * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n +
          2 * (∫⁻ w, layerWeight (centeredWeights w) ∂Q n) *
            ⨆ K ∈ Finset.Icc (n₀ + 1) n, permRadAvg 𝓗 (fun i : Fin n => X i ω) K))
        = 2 * (n₀ : ℝ≥0∞) * centeredEnvAvg 𝓗 (fun i : Fin n => X i ω) *
            (ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) +
          4 * (ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ w, layerWeight (centeredWeights w) ∂Q n) *
            ⨆ K ∈ Finset.Icc (n₀ + 1) n, permRadAvg 𝓗 (fun i : Fin n => X i ω) K := by
          ring
      _ ≤ 2 * (n₀ : ℝ≥0∞) * (2 * ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n)) *
            (ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) +
          4 * L * ENNReal.ofReal (μ[W | symmSigma X n] ω) := by
          gcongr
      _ = _ := by rw [hc']; ring
  have hlim : Tendsto R atTop (𝓝 (4 * L * ENNReal.ofReal (∫ ω, W ω ∂μ))) := by
    have h1 : Tendsto (fun n : ℕ => 4 * (n₀ : ℝ≥0∞) *
        ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n)) atTop
        (𝓝 (4 * (n₀ : ℝ≥0∞) * ENNReal.ofReal (∫ ω, F (X 0 ω) ∂μ))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hCω)
        (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
    have h2 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) hmax
      (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))
        ENNReal.ofReal_ne_top))
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hBω)
      (Or.inr (ENNReal.mul_ne_top (by norm_num) hL) : _ ∨ 4 * L ≠ ⊤)
    rw [hR]
    simpa using h2.add h3
  calc limsup (fun n => exchSupMean (pairDiff 𝓕 P δ) (Q n) (fun i : Fin n => X i ω)) atTop
      ≤ limsup R atTop := limsup_le_limsup (eventually_atTop.2 ⟨n₀ + 1, hbound⟩)
    _ = 4 * L * ENNReal.ofReal (∫ ω, W ω ∂μ) := hlim.limsup_eq
    _ ≤ 4 * L * ENNReal.ofReal (4 * ε) := by rw [hWmean]; gcongr
    _ = 16 * L * ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-- The oscillation term of the conditional law is at most the conditional mean on `𝓕_δ`. -/
theorem lintegral_osc_exchCondLaw_le {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {P : Measure 𝒳} (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ)
    {n : ℕ} (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) :
    ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(exchCondLaw hG Q x) ≤
      exchSupMean (pairDiff 𝓕 P δ) Q x :=
  (lintegral_map_le _ (continuous_exchProc hG x).measurable.aemeasurable).trans
    (lintegral_mono fun w => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (ofReal_oscSup_exchProc_le hG hf2 δ x w))

end Oscillation

/-! ### Theorem 3.7.13 almost surely -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Marginal convergence of the conditional exchangeable bootstrap almost surely** (proof of
Theorem 3.7.13, p. 502, first paragraph): for finitely many members `φ₁, …, φₘ` of `𝓕`, almost
surely the bounded Lipschitz distance between the conditional law of `(Ĝₙ φⱼ)ⱼ` and
`N(0, τ² cov(φ(X₀)))` tends to zero (`ae_tendsto_dBL_exchMeanLaw`). -/
theorem ae_tendsto_dBL_map_coordVec_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
      (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))) atTop (𝓝 0) := by
  have hτ := nonneg_of_tendsto_measure_centeredWeights hW2
  have hG2' : MemLp G 2 (μ.map (X 0)) := by rw [hP]; exact hG2
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin m) := fun z => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) z
    with hψ
  have hψm : Measurable ψ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hFm _ (φ j).2)
  set Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => ψ (X i ω) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => hψm.comp (hX i)
  have hYind : iIndepFun Y μ := hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid i).comp hψm
  have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
    (memLp_comp_of_envelope (hX 0) hG2' (hFm _ (φ j).2) (hG _ (φ j).2)).2
  have hY2 : MemLp (Y 0) 2 μ := MemLp.of_eval_piLp fun j => hφ2 j
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    rfl
  filter_upwards [ae_tendsto_dBL_exchMeanLaw hR Y hYm hYind hYid hY2 Q hQ hW2 hWmax hτ]
    with ω hω
  refine hω.congr fun n => ?_
  rw [hνm, ← hcov, map_coordVec_exchCondLaw]

/-- **Theorem 3.7.13** (p. 501), **almost sure assertion**: under the hypotheses of
`tendsto_measure_dBL_exchCondLaw` (exchangeable weights satisfying the library's form of
(3.7.8), a pointwise measurable class with an envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets, the
Rademacher condition `hrad`, and `ν` with the marginals of `τ 𝔾` and uniformly continuous
paths), almost surely the conditional law of `Ĝₙ = n^{-1/2} ∑ᵢ (Wₙᵢ − W̄ₙ) δ_{Xᵢ}` given
`X₀, …, X_{n−1}` converges to `ν` in the bounded Lipschitz distance:
`sup_{h ∈ BL₁} |E_W h(Ĝₙ) − ∫ h dν| → 0` for almost every sample sequence.

The book's extra hypothesis `P*‖f − Pf‖²_𝓕 < ∞` for the almost sure clause is implied by the
envelope condition `G ∈ L₂(P)` (stronger than the book's hypotheses even for the
in-probability clause), which the library's in-probability theorem already assumes, so no
hypothesis is added. "Almost surely" here means that the exceptional set of sample sequences
is `μ`-null. The book's outer almost sure convergence (of the measurable cover of
`ω ↦ d_BL(…)`) is `tendstoOuterAS_dBL_exchCondLaw`, and `ProdCondWeakConvOuterAS` is
`prodCondWeakConvOuterAS_exchProc` (`Statistics/ExchangeableBootstrapOuterAS.lean`). The
equicontinuity half
(`exists_ae_limsup_exchSupMean_le`) follows the book's route (the multiplier inequality given
the data and the reverse martingale argument of the proof of Theorem 3.7.3), with the
symmetrization of sampling without replacement (`permPartialSup_le_two_mul_permRadAvg`) in place
of Hoeffding's inequality and the Efron bootstrap bound. -/
theorem ae_tendsto_dBL_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν) atTop
      (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist P 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  -- the countable union of finite nets
  choose k φ jf hjf using fun N : ℕ =>
    exists_fin_net hnet (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)
  have hD : ∀ δ > 0, ∃ m, ∃ ψ : Fin m → 𝓕, (∀ j, ψ j ∈ ⋃ N, range (φ N)) ∧
      ∀ t, ∃ j, l2Dist P 𝓕 t (ψ j) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨k N, φ N, fun j => mem_iUnion.2 ⟨N, j, rfl⟩, fun t => ⟨jf N t, (hjf N t).trans hN⟩⟩
  -- the marginals at the countably many tuples of net points
  have hmarg : ∀ᵐ ω ∂μ, ∀ q : Σ m : ℕ, Fin m → Σ N : ℕ, Fin (k N),
      Tendsto (fun n => dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
        (coordVec fun l => φ (q.2 l).1 (q.2 l).2))
        (ν.map (coordVec fun l => φ (q.2 l).1 (q.2 l).2))) atTop (𝓝 0) :=
    ae_all_iff.2 fun q => ae_tendsto_dBL_map_coordVec_exchCondLaw hR hX hind hid hP hpm.1 hG2 hG
      _ Q hQ hW2 (tendsto_measure_exists_sq_gt hmax) (hνm _ _)
  -- the oscillation at the countably many radii
  choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_exchSupMean_le hX hind hid hP hpm hG2
    hG hrad Q hQ hL hlay hmax (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have hsmall : Tendsto (fun j : ℕ => 16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
  filter_upwards [hmarg, ae_all_iff.2 hδae] with ω hmω hoω
  refine tendsto_dBL_of_marginals_of_osc
    (L := fun n => exchCondLaw hG (Q n) (fun i : Fin n => X i ω))
    (ρ := l2Dist P 𝓕) hD hνc' (fun m ψ hψ => ?_) (fun ε hε => ?_)
  · have hp : ∀ l, ∃ p : Σ N : ℕ, Fin (k N), φ p.1 p.2 = ψ l := fun l => by
      obtain ⟨N, j, hj⟩ := mem_iUnion.1 (hψ l)
      exact ⟨⟨N, j⟩, hj⟩
    choose p hp using hp
    obtain rfl : ψ = fun l => φ (p l).1 (p l).2 := funext fun l => (hp l).symm
    exact hmω ⟨m, p⟩
  · obtain ⟨j, hj⟩ := ((hsmall.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists)
    refine ⟨δ j, hδ j, ?_⟩
    calc limsup (fun n => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) (δ j) z))
          ∂(exchCondLaw hG (Q n) (fun i : Fin n => X i ω))) atTop
        ≤ limsup (fun n => exchSupMean (pairDiff 𝓕 P (δ j)) (Q n)
          (fun i : Fin n => X i ω)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n =>
            lintegral_osc_exchCondLaw_le hG hf2 (δ j) _ _)
      _ ≤ 16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hoω j
      _ ≤ ENNReal.ofReal ε := hj.le

end Main

/-! ### The measurability clause -/

section Measurability

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- `min 2 a ≤ (min s 2).toReal` when `ofReal a ≤ s`. -/
theorem min_two_le_toReal_min {a : ℝ} {s : ℝ≥0∞} (h : ENNReal.ofReal a ≤ s) :
    min 2 a ≤ (min s 2).toReal := by
  rcases le_total s 2 with hs | hs
  · have hst : s ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hs
    rw [min_eq_left hs]
    exact (min_le_right _ _).trans ((ENNReal.ofReal_le_iff_le_toReal hst).1 h)
  · rw [min_eq_right hs]
    simp

/-- Almost sure convergence to zero of measurable `[0, ∞]`-valued maps implies convergence in
probability. -/
theorem tendsto_measure_lt_of_ae_tendsto_zero {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c) :
    Tendsto (fun n => μ {ω | c < g n ω}) atTop (𝓝 0) := by
  have hS : ∀ n, MeasurableSet {ω | c < g n ω} := fun n => measurableSet_lt measurable_const (hg n)
  have hint : ∀ n, μ {ω | c < g n ω} = ∫⁻ ω, {ω | c < g n ω}.indicator 1 ω ∂μ := fun n => by
    rw [lintegral_indicator_one (hS n)]
  simp only [hint]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => {ω | c < g n ω}.indicator (1 : Ω → ℝ≥0∞) ω) atTop
      (𝓝 0) := by
    filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (gt_mem_nhds hc)] with n hn
    exact (Set.indicator_of_notMem (s := {ω | c < g n ω}) (a := ω)
      (fun hmem => absurd (show c < g n ω from hmem) (not_lt.2 hn.le)) (1 : Ω → ℝ≥0∞)).symm
  have := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => (1 : ℝ≥0∞))
    (fun n => (measurable_one : Measurable (1 : Ω → ℝ≥0∞)).indicator (hS n))
    (fun n => Eventually.of_forall fun ω => Set.indicator_le (fun _ _ => le_rfl) ω)
    (by simp) hlim
  simpa using this

/-- **The conditional cover gap is bounded by the oscillation** (the measurability clause of
Theorem 3.7.13, p. 501). For `h ∈ BL₁(ℓ^∞(𝓕))` and `δ > 0`, at almost every data point
`E_W h(Ĝₙ)* − E_W h(Ĝₙ)_* ≤ 2 E_W ‖Ĝₙ‖_{𝓕_δ}`, the stars being the measurable cover and minorant
with respect to the data and the weights jointly (`condCoverGap`). Proof: `h(Ĝₙ)` lies within
`min(2, osc_δ(Ĝₙ))` of `h(Π Ĝₙ)`, where `Π` projects onto a finite `δ`-net; both
`h(Π Ĝₙ)` and the oscillation bound `‖Ĝₙ‖_{𝓖_δ}` over a countable subclass are jointly
measurable, and they give a measurable sandwich. No exchangeability or moment condition on the
weights is used. -/
theorem condCoverGap_exchProc_ae_le (hX : ∀ i, Measurable (X i)) {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {n : ℕ} (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] {δ : ℝ} (hδ : 0 < δ)
    {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) :
    ∀ᵐ ω ∂μ, condCoverGap μ Q (fun p => h (exchProc hG (fun i : Fin n => X i p.1) p.2)) ω ≤
      2 * exchSupMean (pairDiff 𝓕 P δ) Q (fun i : Fin n => X i ω) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨m, φ, jf, hjf⟩ := exists_fin_net hnet hδ
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ g ∈ 𝓗, Measurable g := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- the oscillation bound over the countable subclass
  set S : (Ω × (Fin n → ℝ)) → ℝ≥0∞ := fun p => supAbs 𝓗
    (fun g => (√(n : ℝ))⁻¹ * ∑ i, centeredWeights p.2 i * g (X i p.1)) with hSdef
  have hSm : Measurable S := by
    refine Measurable.biSup _ hc fun g hg => ?_
    refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
    exact (Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (measurable_centeredWeights.comp measurable_snd)).mul
        ((hm g hg).comp ((hX i).comp measurable_fst)))).const_mul _
  have hSeq : ∀ p : Ω × (Fin n → ℝ), supAbs (pairDiff 𝓕 P δ)
      (fun g => (√(n : ℝ))⁻¹ * ∑ i, centeredWeights p.2 i * g (X i p.1)) = S p := fun p =>
    supAbs_pairDiff_eq hG2 hFm hG h𝓖F happrox δ
      (fun i => (√(n : ℝ))⁻¹ * centeredWeights p.2 i) (fun i : Fin n => X i p.1) fun g => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  -- the projection onto the net
  set Y : Ω × (Fin n → ℝ) → LInf 𝓕 := fun p => exchProc hG (fun i : Fin n => X i p.1) p.2
    with hY
  have hcv : ∀ p, coordVec φ (Y p) = WithLp.toLp 2 fun j =>
      (√(n : ℝ))⁻¹ * ∑ i, centeredWeights p.2 i * (φ j : 𝒳 → ℝ) (X i p.1) := fun p => rfl
  have hcvm : Measurable fun p => coordVec φ (Y p) := by
    simp only [hcv]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
    exact (Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (measurable_centeredWeights.comp measurable_snd)).mul
        ((hFm _ (φ j).2).comp ((hX i).comp measurable_fst)))).const_mul _
  have hhc : Continuous h := hh.2.continuous
  set B : Ω × (Fin n → ℝ) → ℝ := fun p => h (realStep jf (coordVec φ (Y p))) with hB
  have hBm : Measurable B := hhc.measurable.comp ((continuous_realStep jf).measurable.comp hcvm)
  set s : Ω × (Fin n → ℝ) → ℝ := fun p => (min (S p) 2).toReal with hs
  have hsm : Measurable s := (hSm.min measurable_const).ennreal_toReal
  have hclose : ∀ p, |h (Y p) - B p| ≤ s p := fun p => by
    refine (abs_sub_BL1_le_min hh _ _).trans ?_
    refine (min_le_min_left 2 (norm_sub_realStep_coordVec_le_oscSup hjf (Y p))).trans ?_
    refine min_two_le_toReal_min ?_
    rw [← hSeq p]
    exact ofReal_oscSup_exchProc_le hG hf2 δ _ _
  filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ) (ν := Q)
    (T := fun p => h (Y p)) (U := fun p => B p + s p) (V := fun p => B p - s p)
    (hBm.add hsm) (hBm.sub hsm) (fun p => by linarith [(abs_le.1 (hclose p)).1])
    (fun p => by linarith [(abs_le.1 (hclose p)).2])] with ω hω
  refine hω.trans ?_
  calc ∫⁻ w, ENNReal.ofReal (B (ω, w) + s (ω, w) - (B (ω, w) - s (ω, w))) ∂Q
      ≤ ∫⁻ w, 2 * S (ω, w) ∂Q := by
        refine lintegral_mono fun w => ?_
        have hmin : min (S (ω, w)) 2 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
        rw [show B (ω, w) + s (ω, w) - (B (ω, w) - s (ω, w)) = 2 * s (ω, w) by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hs]
        dsimp only
        rw [ENNReal.ofReal_toReal hmin]
        exact mul_le_mul_right (min_le_left _ _) _
    _ = 2 * ∫⁻ w, S (ω, w) ∂Q := lintegral_const_mul _ (hSm.comp measurable_prodMk_left)
    _ = 2 * exchSupMean (pairDiff 𝓕 P δ) Q (fun i : Fin n => X i ω) := by
        congr 1
        exact lintegral_congr fun w => (hSeq (ω, w)).symm

/-- **Theorem 3.7.13** (p. 501), **measurability clause, almost surely**: under the hypotheses
of `ae_tendsto_dBL_exchCondLaw` except those on the limit (`ν`, `τ²`), for every
`h ∈ BL₁(ℓ^∞(𝓕))`, almost surely `E_W h(Ĝₙ)* − E_W h(Ĝₙ)_* → 0`, the stars being the measurable
cover and minorant with respect to the data and the weights jointly on the product
`(Ω × ℝⁿ, μ ⊗ Qₙ)` (`CondAsymptoticallyMeasurableAS`). The book states this clause in outer
probability; its last sentence ("the convergence is also outer almost surely") is read here as
applying to both clauses, as in Theorem 3.7.2 (iii); otherwise this is a strengthening. By
`condCoverGap_exchProc_ae_le` and `exists_ae_limsup_exchSupMean_le`. -/
theorem condAsymptoticallyMeasurableAS_exchProc (hX : ∀ i, Measurable (X i))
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
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) :
    CondAsymptoticallyMeasurableAS μ Q
      (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop := by
  intro h hh
  choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_exchSupMean_le hX hind hid hP hpm hG2
    hG hrad Q hQ hL hlay hmax (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have hgap : ∀ j n, ∀ᵐ ω ∂μ, condCoverGap μ (Q n)
      (fun p => h (exchProc hG (fun i : Fin n => X i p.1) p.2)) ω ≤
        2 * exchSupMean (pairDiff 𝓕 P (δ j)) (Q n) (fun i : Fin n => X i ω) := fun j n =>
    condCoverGap_exchProc_ae_le hX hpm hG2 hG hnet (Q n) (hδ j) hh
  have hsmall : Tendsto (fun j : ℕ => 2 * (16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun j : ℕ => 16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  filter_upwards [ae_all_iff.2 hδae, ae_all_iff.2 fun j => ae_all_iff.2 (hgap j)] with ω hω hgω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  have hlim : limsup (fun n => condCoverGap μ (Q n)
      (fun p => h (exchProc hG (fun i : Fin n => X i p.1) p.2)) ω) atTop < ε := by
    calc _ ≤ limsup (fun n => 2 * exchSupMean (pairDiff 𝓕 P (δ j)) (Q n)
          (fun i : Fin n => X i ω)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => hgω j n)
      _ = 2 * limsup (fun n => exchSupMean (pairDiff 𝓕 P (δ j)) (Q n)
          (fun i : Fin n => X i ω)) atTop :=
          ENNReal.limsup_const_mul_of_ne_top (by norm_num)
      _ ≤ 2 * (16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1))) := by gcongr; exact hω j
      _ < ε := hj
  filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
  exact hn.le

/-- **Theorem 3.7.13** (p. 501), **measurability clause**: `E_W h(Ĝₙ)* − E_W h(Ĝₙ)_* → 0` in
outer probability for every `h ∈ BL₁(ℓ^∞(𝓕))`, the stars taken jointly in the data and the
weights (`CondAsymptoticallyMeasurableOuterProb`). Under the library's hypotheses (which
include the envelope condition `G ∈ L₂(P)`), it follows from the almost sure version
`condAsymptoticallyMeasurableAS_exchProc`, since the gaps are measurable in the data. -/
theorem condAsymptoticallyMeasurableOuterProb_exchProc (hX : ∀ i, Measurable (X i))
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
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) :
    CondAsymptoticallyMeasurableOuterProb (fun _ => μ) Q
      (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop := by
  intro h hh ε hε
  exact tendsto_measure_lt_of_ae_tendsto_zero (fun n => measurable_condCoverGap _)
    (condAsymptoticallyMeasurableAS_exchProc hX hind hid hP hpm hG2 hG hnet hrad Q hQ hL hlay
      hmax h hh) (ENNReal.ofReal_pos.2 hε)

end Measurability

/-! ### Donsker classes and non-vacuity -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 3.7.13 almost surely, for Donsker classes, with the limit constructed**: under
the hypotheses of `exists_weakConv_and_tendsto_measure_dBL_exchCondLaw` (the Donsker property
in the form of finite `L₂(P)`-nets `hnet` and asymptotic equicontinuity `haec`, pointwise
measurability, an envelope `G ∈ L₂(P)`, and exchangeable weights satisfying the library's form
of (3.7.8)), the empirical process converges weakly to a tight law `ν` (the `P`-Brownian
bridge), and, given the rank central limit theorem, almost surely the conditional law of `Ĝₙ`
converges to the law of `τ 𝔾`, `ν ∘ (τ ·)⁻¹`, in the bounded Lipschitz distance; moreover `Ĝₙ`
is conditionally asymptotically measurable almost surely (the measurability clause). The
book's `P*‖f − Pf‖²_𝓕 < ∞` is implied by the envelope condition `G ∈ L₂(P)` (stronger than the
book's hypotheses even for the in-probability clause), so no hypothesis is added. -/
theorem exists_weakConv_and_ae_tendsto_dBL_exchCondLaw (hR : RankCLT)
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
      (∀ᵐ ω ∂μ, Tendsto (fun n => dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω))
        (ν.map fun z => √τ2 • z)) atTop (𝓝 0)) ∧
      CondAsymptoticallyMeasurableAS μ Q
        (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop := by
  subst hP
  have hτ := nonneg_of_tendsto_measure_centeredWeights hW2
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  set σ := √τ2 with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = τ2 := Real.sq_sqrt hτ
  have hsm : Continuous fun z : LInf 𝓕 => σ • z := continuous_const_smul σ
  have : IsProbabilityMeasure (ν.map fun z => σ • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  have hνm : ∀ k (φ : Fin k → 𝓕), (ν.map fun z => σ • z).map (coordVec φ) =
      multivariateGaussian 0 (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
    intro k φ
    have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
      (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 _ (φ j).2) (hG _ (φ j).2)).2
    have hcomp : coordVec φ ∘ (fun z : LInf 𝓕 => σ • z) =
        (fun v : EuclideanSpace ℝ (Fin k) => σ • v) ∘ coordVec φ := by
      funext z
      ext j
      simp [coordVec]
    rw [Measure.map_map (continuous_coordVec φ).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul σ).measurable (continuous_coordVec φ).measurable,
      map_coordVec_eq (hmarg k φ),
      multivariateGaussian_map_const_smul (posSemidef_empiricalCovMatrix hφ2) σ, hσ2]
  have hνc0 := ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw
  have hνc : ∀ᵐ z ∂(ν.map fun z => σ • z), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε := by
    rcases hσ0.eq_or_lt with h0 | hpos
    · have hfun : (fun z : LInf 𝓕 => σ • z) = fun _ => 0 := by
        funext z; rw [← h0, zero_smul]
      rw [hfun, Measure.map_const, measure_univ, one_smul, ae_dirac_eq]
      exact fun ε hε => ⟨1, one_pos, fun s t _ => by simpa using hε.le⟩
    · have hme : MeasurableEmbedding fun z : LInf 𝓕 => σ • z :=
        (Homeomorph.smulOfNeZero σ hpos.ne').isClosedEmbedding.measurableEmbedding
      refine hme.ae_map_iff.2 ?_
      filter_upwards [hνc0] with z hz ε hε
      obtain ⟨δ, hδ, hzδ⟩ := hz (ε / σ) (div_pos hε hpos)
      refine ⟨δ, hδ, fun s t hst => ?_⟩
      have h1 := hzδ s t hst
      have h2 : (σ • z) s - (σ • z) t = σ * (z s - z t) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, abs_mul, abs_of_pos hpos]
      calc σ * |z s - z t| ≤ σ * (ε / σ) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ε := by field_simp
  exact ⟨ν, hνp, htight, hw, ae_tendsto_dBL_exchCondLaw hR hX hind hid rfl hpm hG2 hG hnet
    hrad Q hQ hL hlay hmax hW2 hνm hνc,
    condAsymptoticallyMeasurableAS_exchProc hX hind hid rfl hpm hG2 hG hnet hrad Q hQ hL hlay
      hmax⟩

/-- `exists_weakConv_and_ae_tendsto_dBL_exchCondLaw` without the hypothesis `RankCLT`, which is
proved as `rankCLT`. -/
theorem exists_weakConv_and_ae_tendsto_dBL_exchCondLaw_unconditional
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
      (∀ᵐ ω ∂μ, Tendsto (fun n => dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω))
        (ν.map fun z => √τ2 • z)) atTop (𝓝 0)) ∧
      CondAsymptoticallyMeasurableAS μ Q
        (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop :=
  exists_weakConv_and_ae_tendsto_dBL_exchCondLaw rankCLT hX hind hid hP hpm hG2 hG hnet haec Q
    hQ hL hlay hmax hW2

/-- **Non-vacuity of Theorem 3.7.13 almost surely** (Example 3.7.14, p. 502, the bootstrap
without replacement; with `k n = n − h n`, `h n → ∞`, this includes the delete-`hₙ`
jackknife). After centring,
`withoutReplacementWeights` are the book's weights `n (k (n − k))^{-1/2} 1{i ≤ k}`
(`centeredWeights_indicator_lt_eq_withoutReplacementWeights`). For every law `P` on `ℝ`, the
rational half-line indicators and the without-replacement weights with `k n ≤ n`, `k n → ∞`,
`n − k n → ∞` satisfy all hypotheses of
`exists_weakConv_and_ae_tendsto_dBL_exchCondLaw_unconditional` on the canonical space; almost
surely the conditional law of `Ĝₙ` converges to the law `ν` of the `P`-Brownian bridge, and the
measurability clause holds almost surely. -/
theorem exists_ae_tendsto_dBL_withoutReplacement_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] {k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n) (hk : Tendsto k atTop atTop)
    (hnk : Tendsto (fun n => n - k n) atTop atTop) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL (exchCondLaw ratHalfLineClass_le_one
        (permWeightLaw (withoutReplacementWeights n (k n))) (fun i : Fin n => canonSample i ω))
        ν) atTop (𝓝 0)) ∧
      CondAsymptoticallyMeasurableAS (canonLaw P)
        (fun n => permWeightLaw (withoutReplacementWeights n (k n)))
        (fun n ω w => exchProc ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω) w)
        atTop := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hlay, hmax, hvar⟩ := withoutReplacementWeights_conditions hkn hk hnk
  obtain ⟨hlay', hmax', hW2⟩ := permWeightLaw_conditions
    (fun n => withoutReplacementWeights n (k n)) hlay hmax hvar
  have hD := isDonskerL2_of_l2Bracketing hm hJ
  have h := exists_weakConv_and_ae_tendsto_dBL_exchCondLaw_unconditional measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0) hpm
    (memLp_const 1) ratHalfLineClass_le_one hD.2.1 hD.2.2
    (fun n => permWeightLaw (withoutReplacementWeights n (k n)))
    (fun n => isExchangeableLaw_permWeightLaw _) (by norm_num) hlay' hmax' hW2
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at h
  exact h

end Donsker

end EmpiricalProcess

