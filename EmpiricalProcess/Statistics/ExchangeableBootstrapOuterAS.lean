/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapAS
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# The exchangeable bootstrap outer almost surely

van der Vaart and Wellner (2023), Theorem 3.7.13 (p. 501) and its proof (p. 502), last
sentence: "If `P*‖f − Pf‖²_𝓕 < ∞`, then the convergence is also outer almost surely".
Page numbers are printed pages.

The almost sure form `ae_tendsto_dBL_exchCondLaw` of `Statistics/ExchangeableBootstrapAS.lean`
says that the set of sample sequences on which `d_BL(L(Ĝₙ | X), ν) → 0` fails is `μ`-null. The
book's mode is stronger: outer almost sure convergence (Definition 1.9.1 (iii), p. 52) asks the
measurable cover `d_BL(…)*` of the possibly non-measurable map `ω ↦ d_BL(…)` to tend to zero
almost surely. This file proves that mode, and with it the product-space form
`ProdCondWeakConvOuterAS` of the two clauses of Theorem 3.7.13.

## Method

No measurability of `ω ↦ d_BL(L(Ĝₙ | X(ω)), ν)` is claimed. Instead the map is dominated by a
measurable majorant that tends to zero almost surely (`tendstoOuterAS_of_edist_le`; the cover
is at most any measurable majorant). For a sequence of finite `1/(N+1)`-nets `φ_N` of `𝓕` in
`L₂(P)`, the projection inequality `dBL_le_osc_add_marginal` gives
`d_BL(L(Ĝₙ | x), ν) ≤ E_W ‖Ĝₙ‖_{𝓕_{1/(N+1)}} + d_BL(L(π_N Ĝₙ | x), ν ∘ π_N⁻¹) + c_N`
with `c_N = ∫ min(2, ‖z − Π_N z‖) dν(z)`. The majorant is the infimum over `N` of the right
side. It is measurable in the data because

* the conditional mean `E_W ‖Ĝₙ‖_{𝓕_δ}` over the pair differences equals the same mean over
  the pair differences of the countable subclass of the pointwise measurable class
  (`supAbs_pairDiff_eq`), a Tonelli integral of a jointly measurable map
  (`measurable_exchSupMean`);
* the marginal distance is a lower semicontinuous function of the finitely many vectors
  `(φ_N(xᵢ))ᵢ` (`measurable_dBL_exchMeanLaw`).

The majorant tends to zero almost surely by the two halves of the proof of
`ae_tendsto_dBL_exchCondLaw` (marginals, countably many `N`; equicontinuity, countably many
radii) and `c_N → 0`.

## Main results

* `tendstoOuterAS_of_edist_le`: a measurable majorant tending to zero almost surely gives
  outer almost sure convergence.
* `measurable_exchSupMean`, `measurable_dBL_map_coordVec_exchCondLaw`: the measurability
  steps.
* `exists_measurable_majorant_dBL_exchCondLaw`: the measurable majorant.
* `tendstoOuterAS_dBL_exchCondLaw`, `condWeakConvOuterAS_exchCondLaw`: **Theorem 3.7.13,
  outer almost sure assertion** (`d_BL(…)* → 0` almost surely, equivalently almost uniform
  conditional weak convergence).
* `prodCondWeakConvOuterAS_exchProc`: both clauses of Theorem 3.7.13 outer almost surely, in the
  product-space form `ProdCondWeakConvOuterAS`.
* `exists_weakConv_and_prodCondWeakConvOuterAS_exchProc` (and `_unconditional`): the same for
  Donsker classes with the limit constructed.
* `exists_prodCondWeakConvOuterAS_withoutReplacement_ratHalfLine`: non-vacuity (the bootstrap
  without replacement of Example 3.7.14, rational half-line indicators, every law `P` on `ℝ`).

## Deviations from the book

The hypotheses are those of `ae_tendsto_dBL_exchCondLaw` (see there and the header of
`Statistics/ExchangeableBootstrapAS.lean`): pointwise measurability, an envelope `G ∈ L₂(P)`
(which implies the book's `P*‖f − Pf‖²_𝓕 < ∞`), finite `L₂(P)`-nets, the Rademacher condition
`hrad`, the library's form of (3.7.8), the rank central limit theorem `RankCLT` (proved as
`rankCLT`), and a limit `ν` with the Gaussian marginals of `τ 𝔾` and uniformly continuous
paths. No hypothesis is added for the outer almost sure clause. The measurability clause in
`ProdCondWeakConvOuterAS` is almost sure (`condAsymptoticallyMeasurableAS_exchProc`); its gaps
are measurable in the data, so it is also outer almost sure.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Outer almost sure convergence from a measurable majorant -/

section Majorant

variable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] {ι : Type*}
  [Countable ι]

/-- **Outer almost sure convergence from a measurable majorant** (Definition 1.9.1 (iii),
p. 52; the measurable cover is a.e. below every measurable majorant, Lemma 1.2.1, p. 6): if
`d(Xᵢ, X₀) ≤ gᵢ` almost everywhere for measurable `gᵢ` with `gᵢ → 0` almost surely, then
`Xᵢ →as* X₀`. For a countable index set and an arbitrary filter. -/
theorem tendstoOuterAS_of_edist_le {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → D}
    {l : Filter ι} {X₀ : Ω → D} {g : ι → Ω → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hle : ∀ i, ∀ᵐ ω ∂μ, edist (X i ω) (X₀ ω) ≤ g i ω)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun i => g i ω) l (𝓝 0)) : TendstoOuterAS μ X l X₀ := by
  rw [tendstoOuterAS_iff_ae_tendsto]
  filter_upwards [ae_all_iff.2 fun i => measurableCover_ae_le (μ := μ)
    (T := fun ω => edist (X i ω) (X₀ ω)) (hg i) (hle i), h]
    with ω h1 h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1

end Majorant

/-! ### Measurability in the data -/

section Measurability

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For a countable class of measurable functions, the conditional mean
`E_W sup_{h ∈ 𝓗} |n^{-1/2} ∑ᵢ (Wᵢ − W̄) h(xᵢ)|` is measurable in the data `x` (Tonelli). -/
theorem measurable_exchSupMean {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ} (Q : Measure (Fin n → ℝ)) [SFinite Q] :
    Measurable fun x : Fin n → 𝒳 => exchSupMean 𝓗 Q x := by
  have hS : Measurable fun p : (Fin n → 𝒳) × (Fin n → ℝ) =>
      supAbs 𝓗 (fun h => (√(n : ℝ))⁻¹ * ∑ i, centeredWeights p.2 i * h (p.1 i)) := by
    refine Measurable.biSup _ hc fun h hh => ?_
    refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
    exact (Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (measurable_centeredWeights.comp measurable_snd)).mul
        ((hm h hh).comp ((measurable_pi_apply i).comp measurable_fst)))).const_mul _
  exact hS.lintegral_prod_right'

omit [MeasurableSpace 𝒳] in
/-- Monotonicity of the conditional mean in the class. -/
theorem exchSupMean_mono {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') {n : ℕ}
    (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) : exchSupMean 𝓗 Q x ≤ exchSupMean 𝓗' Q x :=
  lintegral_mono fun _ => biSup_mono fun _ hh => h hh

/-- For a pointwise measurable class with an envelope in `L₂(P)`, the conditional mean of the
pair differences `𝓕_δ` equals that of the pair differences of the countable subclass. -/
theorem exchSupMean_pairDiff_eq {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) {n : ℕ}
    (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) :
    exchSupMean (pairDiff 𝓕 P δ) Q x = exchSupMean (pairDiff 𝓖 P δ) Q x := by
  refine lintegral_congr fun w => ?_
  exact supAbs_pairDiff_eq hG2 hFm hG h𝓖 happrox δ
    (fun i => (√(n : ℝ))⁻¹ * centeredWeights w i) x fun h => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The bounded Lipschitz distance between a finite-dimensional marginal of the conditional law
of `Ĝₙ` and a fixed law is measurable in the data. -/
theorem measurable_dBL_map_coordVec_exchCondLaw {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    {n : ℕ} (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (N : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure N] :
    Measurable fun x : Fin n → 𝒳 => dBL ((exchCondLaw hG Q x).map (coordVec φ)) N := by
  simp_rw [map_coordVec_exchCondLaw]
  exact (measurable_dBL_exchMeanLaw Q N).comp (measurable_pi_iff.2 fun i =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (hFm _ (φ j).2).comp (measurable_pi_apply i)))

end Measurability

/-! ### The measurable majorant and Theorem 3.7.13 outer almost surely -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **A measurable majorant of the bounded Lipschitz distance** (proof of Theorem 3.7.13,
p. 502, with the outer almost sure clause): under the hypotheses of `ae_tendsto_dBL_exchCondLaw`
there are measurable `gₙ : Ω → [0, ∞]` with `d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) ≤ gₙ` everywhere and
`gₙ → 0` almost surely. Here `gₙ = inf_N (E_W ‖Ĝₙ‖_{𝓕_{1/(N+1)}} + d_BL(π_N-marginals) + c_N)`
for finite `1/(N+1)`-nets `φ_N` and `c_N = ∫ min(2, ‖z − Π_N z‖) dν(z)` (see the file header). -/
theorem exists_measurable_majorant_dBL_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
    ∃ g : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (g n)) ∧
      (∀ n ω, ENNReal.ofReal (dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν) ≤
        g n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0) := by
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
  have hpm0 := hpm
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm0
  have hm𝓖 : ∀ δ, ∀ h ∈ pairDiff 𝓖 P δ, Measurable h := by
    rintro δ _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- finite nets of radius `1 / (N + 1)`
  set r : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) with hr
  have hr0 : ∀ N, 0 < r N := fun N => by positivity
  choose k φ jf hjf using fun N : ℕ => exists_fin_net hnet (hr0 N)
  have hνφ : ∀ N, IsProbabilityMeasure (ν.map (coordVec (φ N))) := fun N =>
    (Measure.isProbabilityMeasure_map_iff
      (continuous_coordVec (φ N)).measurable.aemeasurable).2 inferInstance
  set c : ℕ → ℝ := fun N => ∫ z, min 2 ‖z - realStep (jf N) (coordVec (φ N) z)‖ ∂ν with hc
  have hc0 : Tendsto (fun N => ENNReal.ofReal (c N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_integral_min_norm_sub_proj_one_div ν hνc' φ jf hjf)
  set E : ℕ → ℕ → Ω → ℝ≥0∞ := fun N n ω =>
    exchSupMean (pairDiff 𝓕 P (r N)) (Q n) (fun i : Fin n => X i ω) +
      ENNReal.ofReal (dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
        (coordVec (φ N))) (ν.map (coordVec (φ N)))) + ENNReal.ofReal (c N) with hE
  have hXm : ∀ n : ℕ, Measurable fun ω => fun i : Fin n => X i ω := fun n =>
    measurable_pi_iff.2 fun i => hX i
  refine ⟨fun n ω => ⨅ N, E N n ω, fun n => ?_, fun n ω => le_iInf fun N => ?_, ?_⟩
  · -- measurability
    refine Measurable.iInf fun N => ?_
    have h1 : Measurable fun ω =>
        exchSupMean (pairDiff 𝓕 P (r N)) (Q n) (fun i : Fin n => X i ω) := by
      simp_rw [exchSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox (r N) (Q n)]
      exact (measurable_exchSupMean (countable_pairDiff h𝓖c (r N)) (hm𝓖 (r N)) (Q n)).comp
        (hXm n)
    have h2 := (measurable_dBL_map_coordVec_exchCondLaw hFm hG (φ N) (Q n)
      (ν.map (coordVec (φ N)))).comp (hXm n)
    exact (h1.add (ENNReal.measurable_ofReal.comp h2)).add measurable_const
  · -- the projection inequality
    have hd := dBL_le_osc_add_marginal (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν
      (φ N) (jf N) (hjf N)
    have hA := lintegral_osc_exchCondLaw_le hG hf2 (r N) (Q n) (fun i : Fin n => X i ω)
    calc ENNReal.ofReal (dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν)
        ≤ ENNReal.ofReal ((∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) (r N) z))
            ∂(exchCondLaw hG (Q n) (fun i : Fin n => X i ω))).toReal +
          dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map (coordVec (φ N)))
            (ν.map (coordVec (φ N))) + c N) := ENNReal.ofReal_le_ofReal hd
      _ ≤ ENNReal.ofReal ((∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) (r N) z))
            ∂(exchCondLaw hG (Q n) (fun i : Fin n => X i ω))).toReal) +
          ENNReal.ofReal (dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
            (coordVec (φ N))) (ν.map (coordVec (φ N)))) + ENNReal.ofReal (c N) :=
          ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)
      _ ≤ E N n ω := by
          refine add_le_add_left (add_le_add_left ?_ _) _
          exact ENNReal.ofReal_toReal_le.trans hA
  · -- convergence to zero
    have hmarg : ∀ᵐ ω ∂μ, ∀ N, Tendsto (fun n => dBL ((exchCondLaw hG (Q n)
        (fun i : Fin n => X i ω)).map (coordVec (φ N))) (ν.map (coordVec (φ N)))) atTop
        (𝓝 0) :=
      ae_all_iff.2 fun N => ae_tendsto_dBL_map_coordVec_exchCondLaw hR hX hind hid hP hFm hG2
        hG (φ N) Q hQ hW2 (tendsto_measure_exists_sq_gt hmax) (hνm _ _)
    choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_exchSupMean_le hX hind hid hP hpm hG2
      hG hrad Q hQ hL hlay hmax (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    have hsmall : Tendsto (fun j : ℕ => 16 * L * ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop
        (𝓝 0) := by
      have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
    filter_upwards [hmarg, ae_all_iff.2 hδae] with ω hmω hoω
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨j, hj⟩ := (hsmall.eventually (gt_mem_nhds hη3)).exists
    obtain ⟨N, hNr, hNc⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (hδ j))).and (hc0.eventually (gt_mem_nhds hη3))).exists
    have hlim : limsup (fun n => exchSupMean (pairDiff 𝓕 P (δ j)) (Q n)
        (fun i : Fin n => X i ω)) atTop < η / 3 := (hoω j).trans_lt hj
    have hm0 : Tendsto (fun n => ENNReal.ofReal (dBL ((exchCondLaw hG (Q n)
        (fun i : Fin n => X i ω)).map (coordVec (φ N))) (ν.map (coordVec (φ N))))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (hmω N)
    filter_upwards [eventually_lt_of_limsup_lt hlim, hm0.eventually (gt_mem_nhds hη3)]
      with n h1 h2
    refine (iInf_le _ N).trans ?_
    calc E N n ω ≤ η / 3 + η / 3 + η / 3 := by
          refine add_le_add (add_le_add ?_ h2.le) hNc.le
          exact ((exchSupMean_mono (pairDiff_mono hNr.le) _ _).trans h1.le)
      _ = η := ENNReal.add_thirds η

/-- **Theorem 3.7.13** (p. 501), **outer almost sure assertion**: under the hypotheses of
`ae_tendsto_dBL_exchCondLaw`, `d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) →as* 0` (Definition 1.9.1 (iii),
p. 52): the measurable covers of `ω ↦ sup_{h ∈ BL₁} |E_W h(Ĝₙ) − ∫ h dν|` tend to zero almost
surely. No measurability of that map is claimed; it is dominated by the measurable majorant
of `exists_measurable_majorant_dBL_exchCondLaw`. The book's extra hypothesis
`P*‖f − Pf‖²_𝓕 < ∞` is implied by the envelope condition `G ∈ L₂(P)`. -/
theorem tendstoOuterAS_dBL_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
    TendstoOuterAS μ (fun n ω => dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν) atTop
      (fun _ => 0) := by
  obtain ⟨g, hgm, hle, hlim⟩ := exists_measurable_majorant_dBL_exchCondLaw hR hX hind hid hP
    hpm hG2 hG hnet hrad Q hQ hL hlay hmax hW2 hνm hνc
  refine tendstoOuterAS_of_edist_le hgm (fun n => Eventually.of_forall fun ω => ?_) hlim
  rw [edist_dist, Real.dist_eq, sub_zero, abs_dBL]
  exact hle n ω

/-- **Theorem 3.7.13** (p. 501), outer almost sure assertion, as conditional weak convergence
almost uniformly (§1.13, p. 76; for sequences equivalent to `→as*` by Lemma 1.9.2 (iii)):
`sup_{h ∈ BL₁} |E_W h(Ĝₙ) − ∫ h dν| → 0` almost uniformly. Hypotheses as in
`tendstoOuterAS_dBL_exchCondLaw`. -/
theorem condWeakConvOuterAS_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
    CondWeakConvOuterAS μ (fun n ω => exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) atTop ν :=
  condWeakConvOuterAS_iff_tendstoOuterAS.2 (tendstoOuterAS_dBL_exchCondLaw hR hX hind hid hP
    hpm hG2 hG hnet hrad Q hQ hL hlay hmax hW2 hνm hνc)

/-- **Theorem 3.7.13** (p. 501), **both clauses outer almost surely, product-space form**: under
the hypotheses of `ae_tendsto_dBL_exchCondLaw`, `Ĝₙ(ω, w) = n^{-1/2} ∑ᵢ (wᵢ − w̄) δ_{Xᵢ(ω)}`
on the product of the data space `(Ω, μ)` and the weight spaces `(ℝⁿ, Qₙ)` satisfies
`ProdCondWeakConvOuterAS`: `sup_{h ∈ BL₁} |E_W h(Ĝₙ) − ∫ h dν| → 0` almost uniformly (the
book's `→as*`, Lemma 1.9.2 (iii)), and `E_W h(Ĝₙ)* − E_W h(Ĝₙ)_* → 0` almost surely for every
`h ∈ BL₁`, with covers taken jointly in the data and the weights. The book states the
measurability clause in outer probability; the almost sure form here
(`condAsymptoticallyMeasurableAS_exchProc`) reads the book's last sentence as applying to both
clauses, as in Theorem 3.7.2 (iii), or else is a strengthening. -/
theorem prodCondWeakConvOuterAS_exchProc (hR : RankCLT) (hX : ∀ i, Measurable (X i))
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
    ProdCondWeakConvOuterAS μ Q (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop
      ν := by
  refine prodCondWeakConvOuterAS_iff.2 ⟨?_, condAsymptoticallyMeasurableAS_exchProc hX hind hid
    hP hpm hG2 hG hnet hrad Q hQ hL hlay hmax⟩
  have he : (fun n ω => condBLDist (Q n) (fun ω w => exchProc hG (fun i : Fin n => X i ω) w)
      ν ω) = fun n ω => dBL (exchCondLaw hG (Q n) (fun i : Fin n => X i ω)) ν :=
    funext fun n => funext fun ω =>
      condBLDist_eq_dBL (continuous_exchProc hG _).measurable.aemeasurable ν
  rw [he]
  exact condWeakConvOuterAS_exchCondLaw hR hX hind hid hP hpm hG2 hG hnet hrad Q hQ hL hlay hmax
    hW2 hνm hνc

end Main

/-! ### Donsker classes and non-vacuity -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 3.7.13 outer almost surely, for Donsker classes, with the limit constructed**:
under the hypotheses of `exists_weakConv_and_ae_tendsto_dBL_exchCondLaw` (finite
`L₂(P)`-nets `hnet` and asymptotic equicontinuity `haec` of the empirical process, pointwise
measurability, an envelope `G ∈ L₂(P)`, exchangeable weights satisfying the library's form of
(3.7.8), and the rank central limit theorem), the empirical process converges weakly to a
tight law `ν` (the `P`-Brownian bridge), and `Ĝₙ` satisfies `ProdCondWeakConvOuterAS` with
limit the law of `τ 𝔾`, `ν ∘ (τ ·)⁻¹`: both clauses of Theorem 3.7.13 hold outer almost
surely (the measurability clause almost surely). The book's `P*‖f − Pf‖²_𝓕 < ∞` is implied
by the envelope condition. -/
theorem exists_weakConv_and_prodCondWeakConvOuterAS_exchProc (hR : RankCLT)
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
      ProdCondWeakConvOuterAS μ Q (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop
        (ν.map fun z => √τ2 • z) := by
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
  exact ⟨ν, hνp, htight, hw, prodCondWeakConvOuterAS_exchProc hR hX hind hid rfl hpm hG2 hG
    hnet hrad Q hQ hL hlay hmax hW2 hνm hνc⟩

/-- `exists_weakConv_and_prodCondWeakConvOuterAS_exchProc` without the hypothesis `RankCLT`,
which is proved as `rankCLT`. -/
theorem exists_weakConv_and_prodCondWeakConvOuterAS_exchProc_unconditional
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
      ProdCondWeakConvOuterAS μ Q (fun n ω w => exchProc hG (fun i : Fin n => X i ω) w) atTop
        (ν.map fun z => √τ2 • z) :=
  exists_weakConv_and_prodCondWeakConvOuterAS_exchProc rankCLT hX hind hid hP hpm hG2 hG hnet
    haec Q hQ hL hlay hmax hW2

/-- **Non-vacuity of Theorem 3.7.13 outer almost surely** (Example 3.7.14, p. 502, the
bootstrap without replacement; with `k n = n − h n`, `h n → ∞`, this includes the
delete-`hₙ` jackknife). For every law `P` on `ℝ`, the rational half-line indicators and the
without-replacement weights with `k n ≤ n`, `k n → ∞`, `n − k n → ∞` satisfy all hypotheses of
`exists_weakConv_and_prodCondWeakConvOuterAS_exchProc_unconditional` on the canonical space;
`Ĝₙ` satisfies `ProdCondWeakConvOuterAS` with limit the law `ν` of the `P`-Brownian bridge
(`τ² = 1`). -/
theorem exists_prodCondWeakConvOuterAS_withoutReplacement_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] {k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n) (hk : Tendsto k atTop atTop)
    (hnk : Tendsto (fun n => n - k n) atTop atTop) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterAS (canonLaw P)
        (fun n => permWeightLaw (withoutReplacementWeights n (k n)))
        (fun n ω w => exchProc ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω) w)
        atTop ν := by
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
  have h := exists_weakConv_and_prodCondWeakConvOuterAS_exchProc_unconditional
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
    (map_canonSample P 0) hpm (memLp_const 1) ratHalfLineClass_le_one hD.2.1 hD.2.2
    (fun n => permWeightLaw (withoutReplacementWeights n (k n)))
    (fun n => isExchangeableLaw_permWeightLaw _) (by norm_num) hlay' hmax' hW2
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at h
  exact h

end Donsker

end EmpiricalProcess
