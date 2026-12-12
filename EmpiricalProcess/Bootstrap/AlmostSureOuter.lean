/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapOuterAS

/-!
# The empirical bootstrap outer almost surely

van der Vaart and Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii) (p. 494), proved along the route of
the proof of Theorem 3.7.3 (pp. 497–498). Page numbers are printed pages.

`Bootstrap/AlmostSure.lean` proves the first clause of (iii) in the weaker almost sure form (the
set of sample sequences on which `d_BL(L(Ĝₙ | X), ν) → 0` fails is `μ`-null). This file proves
both clauses of (iii) in the book's modes, for the Efron bootstrap process
`Ĝₙ(ω, I) = n^{-1/2} ∑ⱼ (δ_{X_{I j}(ω)} − ℙₙ)` on the product of the data space `(Ω, μ)` and the
resampling indices `I` uniform on `Fin n → Fin n`:

* `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →as* 0` (Definition 1.9.1 (iii), p. 52), equivalently
  almost uniformly;
* `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0` almost surely for every `h ∈ BL₁`, with covers taken jointly
  in the data and the indices.

## Method

The first clause is the argument of `Statistics/ExchangeableBootstrapOuterAS.lean`: the map
`ω ↦ d_BL(…)` is dominated by the measurable majorant
`inf_N (E_M ‖Ĝₙ‖_{𝓕_{1/(N+1)}} + d_BL(π_N-marginals) + c_N)`, which tends to zero almost surely
by the two halves of the proof of `ae_tendsto_dBL_bootLawLInf`. The bootstrap mean over the pair
differences equals the mean over the pair differences of the countable subclass
(`bootSupMean_pairDiff_eq`), and the marginal distance is a continuous function of the `nⁿ`
atoms `π_N Ĝₙ(ω, I) ∈ ℝ^m` (`measurable_dBL_unifLaw`).

The second clause is not derived as in the book (from the conditional multiplier theorem
2.9.7 and the Poissonization coupling, neither formalized). It is proved directly, as the
measurability clause of Theorem 3.7.13 in `condCoverGap_exchProc_ae_le`: `h(Ĝₙ)` is within
`min(2, osc_δ(Ĝₙ))` of `h(Π Ĝₙ)`, with `Π` the projection onto a finite `δ`-net, and both
`h(Π Ĝₙ)` and the oscillation bound over the countable subclass are jointly measurable, so
the cover gap is at most `2 E_M ‖Ĝₙ‖_{𝓕_δ}`, which is eventually small almost surely
(`exists_ae_limsup_bootSupMean_le`).

## Main results

* `bootSupMean_pairDiff_eq`, `measurable_bootSupMean`,
  `measurable_dBL_map_coordVec_bootLawLInf`: the measurability steps.
* `exists_measurable_majorant_dBL_bootLawLInf`, `tendstoOuterAS_dBL_bootLawLInf`,
  `condWeakConvOuterAS_bootLawLInf`: **Theorem 3.7.2 (iii), first clause, outer almost surely**.
* `condCoverGap_bootProcLInf_ae_le`, `condAsymptoticallyMeasurableAS_bootProcLInf`:
  **Theorem 3.7.2 (iii), second clause**.
* `prodCondWeakConvOuterAS_bootProcLInf`: both clauses, `ProdCondWeakConvOuterAS`.
* `exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf`: for Donsker classes in the form
  `hnet`, `haec`, with the limit constructed and `hrad` discharged.
* `exists_prodCondWeakConvOuterAS_bootProcLInf_ratHalfLine`: non-vacuity (rational half-line
  indicators, every law `P` on `ℝ`).

## Deviations from the book

The hypotheses are those of `ae_tendsto_dBL_bootLawLInf` (see its docstring): pointwise
measurability (Example 2.3.4, p. 174, an extra hypothesis), an envelope `G ∈ L₂(P)`
(equivalent to the book's `P*‖f − Pf‖²_𝓕 < ∞` for a class with finite envelope), finite
`L₂(P)`-nets, the Rademacher condition `hrad`, and a limit `ν` with the Gaussian marginals and
uniformly continuous paths. In the Donsker form the book's (i) is replaced by `hnet` and the
asymptotic equicontinuity `haec`, from which `hrad` and `ν` are derived.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Reduction to the countable subclass and measurability -/

section Measurability

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- The bootstrap sum `n^{-1/2} ∑ⱼ (h(x_{I j}) − ℙₙ h)` at the index vector `I`, as a linear
combination `∑ₖ cₖ h(yₖ)` of `2n` point evaluations. -/
theorem bootSum_eq_sum_append {n : ℕ} (x : Fin n → 𝒳) (I : Fin n → Fin n) (h : 𝒳 → ℝ) :
    (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)) =
      ∑ k, Fin.append (fun _ : Fin n => (√(n : ℝ))⁻¹)
        (fun _ : Fin n => -((√(n : ℝ))⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹))) k *
        h (Fin.append (fun j => x (I j)) x k) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Reduction of the bootstrap sum to the countable subclass** (Example 2.3.4, p. 174): for a
pointwise measurable class with an envelope in `L₂(P)`, the supremum of the bootstrap sum over
the pair differences `𝓕_δ` equals that over the pair differences of the countable subclass. -/
theorem supAbs_pairDiff_bootSum_eq {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳)
    (I : Fin n → Fin n) :
    supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) -
      (n : ℝ)⁻¹ * ∑ i, h (x i))) =
    supAbs (pairDiff 𝓖 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) -
      (n : ℝ)⁻¹ * ∑ i, h (x i))) :=
  supAbs_pairDiff_eq hG2 hFm hG h𝓖 happrox δ _ _ fun h => bootSum_eq_sum_append x I h

/-- The bootstrap mean `E_M ‖Ĝₙ‖_{𝓕_δ}` equals the mean over the pair
differences of the countable subclass. -/
theorem bootSupMean_pairDiff_eq {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    bootSupMean (pairDiff 𝓕 P δ) x = bootSupMean (pairDiff 𝓖 P δ) x := by
  simp only [bootSupMean_eq]
  congr 1
  funext I
  exact supAbs_pairDiff_bootSum_eq hG2 hFm hG h𝓖 happrox δ x I

/-- The bootstrap sum is measurable in the data, for fixed `h` and index vector `I`. -/
theorem measurable_bootSum {h : 𝒳 → ℝ} (hh : Measurable h) {n : ℕ} (I : Fin n → Fin n) :
    Measurable fun x : Fin n → 𝒳 =>
      (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)) :=
  (Finset.measurable_sum _ fun j _ => (hh.comp (measurable_pi_apply (I j))).sub
    ((Finset.measurable_sum _ fun i _ => hh.comp (measurable_pi_apply i)).const_mul _)).const_mul _

/-- For a countable class of measurable functions, the bootstrap mean
`E_M sup_{h ∈ 𝓗} |n^{-1/2} ∑ⱼ (h(x_{I j}) − ℙₙ h)|` is measurable in the data. -/
theorem measurable_bootSupMean {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) :
    Measurable fun x : Fin n → 𝒳 => bootSupMean 𝓗 x := by
  unfold bootSupMean
  exact (Finset.measurable_sum _ fun I _ => Measurable.biSup _ hc fun h hh =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (measurable_bootSum (hm h hh) I))).const_mul _

/-- The bounded Lipschitz distance between a finite-dimensional marginal of the bootstrap law and
a fixed law is measurable in the data: it is a continuous function of the `nⁿ` atoms. -/
theorem measurable_dBL_map_coordVec_bootLawLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    (n : ℕ) (N : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure N] :
    Measurable fun x : Fin n → 𝒳 => dBL ((bootLawLInf hG x).map (coordVec φ)) N := by
  have hv : Measurable fun x : Fin n → 𝒳 => fun I : Fin n → Fin n =>
      coordVec φ (bootProcLInf hG x I) := by
    refine measurable_pi_iff.2 fun I => ?_
    show Measurable fun x : Fin n → 𝒳 => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ *
      ∑ k, ((φ j : 𝒳 → ℝ) (x (I k)) - (n : ℝ)⁻¹ * ∑ i, (φ j : 𝒳 → ℝ) (x i)) :
        EuclideanSpace ℝ (Fin m))
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      measurable_bootSum (hFm _ (φ j).2) I)
  have heq : ∀ x : Fin n → 𝒳, (bootLawLInf hG x).map (coordVec φ) =
      unifLaw fun I => coordVec φ (bootProcLInf hG x I) := fun x => by
    rw [bootLawLInf, map_unifLaw _ (continuous_coordVec φ).measurable]
    rfl
  simp_rw [heq]
  exact measurable_dBL_unifLaw N hv

/-- The oscillation of the bootstrap process at one index vector is at most the supremum of
the bootstrap sum over the pair differences. -/
theorem ofReal_oscSup_bootProcLInf_le {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ) {n : ℕ}
    (x : Fin n → 𝒳) (I : Fin n → Fin n) :
    ENNReal.ofReal (oscSup (l2Dist P 𝓕) δ (bootProcLInf hG x I)) ≤
      supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) -
        (n : ℝ)⁻¹ * ∑ i, h (x i))) := by
  refine ofReal_oscSup_le fun s t hst => ?_
  have hmem : ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) ∈ pairDiff 𝓕 P δ := by
    refine ⟨s, s.2, t, t.2, ?_, rfl⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hst)).2 hst
  rw [bootProcLInf_sub hG x I s t]
  exact le_iSup₂ (f := fun (h : 𝒳 → ℝ) (_ : h ∈ pairDiff 𝓕 P δ) => ENNReal.ofReal
    |(√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))|) _ hmem

end Measurability

/-! ### The first clause outer almost surely -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **A measurable majorant of the bounded Lipschitz distance for the bootstrap** (Theorem 3.7.2,
(i) ⇒ (iii), p. 494, first clause; route of the proof of Theorem 3.7.3, pp. 497–498): under the
hypotheses of `ae_tendsto_dBL_bootLawLInf` there are measurable `gₙ : Ω → [0, ∞]` with
`d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) ≤ gₙ` everywhere and `gₙ → 0` almost surely; here
`gₙ = inf_N (E_M ‖Ĝₙ‖_{𝓕_{1/(N+1)}} + d_BL(π_N-marginals) + c_N)` for finite `1/(N+1)`-nets
`φ_N` and `c_N = ∫ min(2, ‖z − Π_N z‖) dν(z)`. -/
theorem exists_measurable_majorant_dBL_bootLawLInf (hX : ∀ i, Measurable (X i))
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
    ∃ g : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (g n)) ∧
      (∀ n ω, ENNReal.ofReal (dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) ≤ g n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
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
    bootSupMean (pairDiff 𝓕 P (r N)) (fun i : Fin n => X i ω) +
      ENNReal.ofReal (dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
        (coordVec (φ N))) (ν.map (coordVec (φ N)))) + ENNReal.ofReal (c N) with hE
  have hXm : ∀ n : ℕ, Measurable fun ω => fun i : Fin n => X i ω := fun n =>
    measurable_pi_iff.2 fun i => hX i
  refine ⟨fun n ω => ⨅ N, E N n ω, fun n => ?_, fun n ω => le_iInf fun N => ?_, ?_⟩
  · refine Measurable.iInf fun N => ?_
    have h1 : Measurable fun ω => bootSupMean (pairDiff 𝓕 P (r N)) (fun i : Fin n => X i ω) := by
      have heq : (fun ω => bootSupMean (pairDiff 𝓕 P (r N)) (fun i : Fin n => X i ω)) =
          (fun x : Fin n → 𝒳 => bootSupMean (pairDiff 𝓖 P (r N)) x) ∘
            (fun ω => fun i : Fin n => X i ω) :=
        funext fun ω => bootSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox (r N) _
      rw [heq]
      exact Measurable.comp (measurable_bootSupMean (countable_pairDiff h𝓖c (r N)) (hm𝓖 (r N)) n)
        (hXm n)
    have h2 := (measurable_dBL_map_coordVec_bootLawLInf hFm hG (φ N) n
      (ν.map (coordVec (φ N)))).comp (hXm n)
    exact (h1.add (ENNReal.measurable_ofReal.comp h2)).add measurable_const
  · have hd := dBL_le_osc_add_marginal (bootLawLInf hG (fun i : Fin n => X i ω)) ν
      (φ N) (jf N) (hjf N)
    have hA := lintegral_osc_bootLawLInf_le hG hf2 (r N) (fun i : Fin n => X i ω)
    calc ENNReal.ofReal (dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν)
        ≤ ENNReal.ofReal ((∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) (r N) z))
            ∂(bootLawLInf hG (fun i : Fin n => X i ω))).toReal +
          dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec (φ N)))
            (ν.map (coordVec (φ N))) + c N) := ENNReal.ofReal_le_ofReal hd
      _ ≤ ENNReal.ofReal ((∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) (r N) z))
            ∂(bootLawLInf hG (fun i : Fin n => X i ω))).toReal) +
          ENNReal.ofReal (dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
            (coordVec (φ N))) (ν.map (coordVec (φ N)))) + ENNReal.ofReal (c N) :=
          ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)
      _ ≤ E N n ω := by
          refine add_le_add_left (add_le_add_left ?_ _) _
          exact ENNReal.ofReal_toReal_le.trans hA
  · have hmarg : ∀ᵐ ω ∂μ, ∀ N, Tendsto (fun n => dBL ((bootLawLInf hG
        (fun i : Fin n => X i ω)).map (coordVec (φ N))) (ν.map (coordVec (φ N)))) atTop
        (𝓝 0) :=
      ae_all_iff.2 fun N => ae_tendsto_dBL_map_coordVec hX hind hid hFm hG2 hG (φ N)
        (hνm _ _)
    choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_bootSupMean_le hX hind hid hpm hG2 hG
      hrad (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    have hsmall : Tendsto (fun j : ℕ => ENNReal.ofReal (32 * (1 / ((j : ℝ) + 1)))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (32 : ℝ)
    filter_upwards [hmarg, ae_all_iff.2 hδae] with ω hmω hoω
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨j, hj⟩ := (hsmall.eventually (gt_mem_nhds hη3)).exists
    obtain ⟨N, hNr, hNc⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (hδ j))).and (hc0.eventually (gt_mem_nhds hη3))).exists
    have hlim : limsup (fun n => bootSupMean (pairDiff 𝓕 P (δ j))
        (fun i : Fin n => X i ω)) atTop < η / 3 := (hoω j).trans_lt hj
    have hm0 : Tendsto (fun n => ENNReal.ofReal (dBL ((bootLawLInf hG
        (fun i : Fin n => X i ω)).map (coordVec (φ N))) (ν.map (coordVec (φ N))))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (hmω N)
    filter_upwards [eventually_lt_of_limsup_lt hlim, hm0.eventually (gt_mem_nhds hη3)]
      with n h1 h2
    refine (iInf_le _ N).trans ?_
    have hmono : bootSupMean (pairDiff 𝓕 P (r N)) (fun i : Fin n => X i ω) ≤
        bootSupMean (pairDiff 𝓕 P (δ j)) (fun i : Fin n => X i ω) := by
      unfold bootSupMean
      exact mul_le_mul_right (Finset.sum_le_sum fun I _ =>
        biSup_mono fun _ hh => pairDiff_mono hNr.le hh) _
    calc E N n ω ≤ η / 3 + η / 3 + η / 3 :=
          add_le_add (add_le_add (hmono.trans h1.le) h2.le) hNc.le
      _ = η := ENNReal.add_thirds η

/-- **Theorem 3.7.2, (i) ⇒ (iii), first clause, outer almost surely** (p. 494): under the
hypotheses of `ae_tendsto_dBL_bootLawLInf`, `d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) →as* 0`
(Definition 1.9.1 (iii), p. 52). No measurability of `ω ↦ d_BL(…)` is claimed; it is dominated
by the measurable majorant of `exists_measurable_majorant_dBL_bootLawLInf`. -/
theorem tendstoOuterAS_dBL_bootLawLInf (hX : ∀ i, Measurable (X i))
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
    TendstoOuterAS μ (fun n ω => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
      (fun _ => 0) := by
  obtain ⟨g, hgm, hle, hlim⟩ := exists_measurable_majorant_dBL_bootLawLInf hX hind hid hpm hG2
    hG hnet hrad hνm hνc
  refine tendstoOuterAS_of_edist_le hgm (fun n => Eventually.of_forall fun ω => ?_) hlim
  rw [edist_dist, Real.dist_eq, sub_zero, abs_dBL]
  exact hle n ω

/-- **Theorem 3.7.2, (i) ⇒ (iii), first clause** (p. 494), as conditional weak convergence
almost uniformly (§1.13, p. 76; equivalent to `→as*` for sequences, Lemma 1.9.2 (iii)).
Hypotheses as in `tendstoOuterAS_dBL_bootLawLInf`. -/
theorem condWeakConvOuterAS_bootLawLInf (hX : ∀ i, Measurable (X i))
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
    CondWeakConvOuterAS μ (fun n ω => bootLawLInf hG (fun i : Fin n => X i ω)) atTop ν :=
  condWeakConvOuterAS_iff_tendstoOuterAS.2 (tendstoOuterAS_dBL_bootLawLInf hX hind hid hpm hG2
    hG hnet hrad hνm hνc)

end Main

/-! ### The second clause -/

section SecondClause

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The conditional cover gap of the bootstrap is bounded by the oscillation** (Theorem 3.7.2
(iii), p. 494, second clause; the library's direct proof, as in `condCoverGap_exchProc_ae_le`).
For `h ∈ BL₁(ℓ^∞(𝓕))` and `δ > 0`, at almost every data point
`E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* ≤ 2 E_M ‖Ĝₙ‖_{𝓕_δ}`, the stars being the measurable cover and minorant
with respect to the data and the resampling indices jointly (`condCoverGap`). -/
theorem condCoverGap_bootProcLInf_ae_le (hX : ∀ i, Measurable (X i)) {P : Measure 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) :
    ∀ᵐ ω ∂μ, condCoverGap μ (unifLaw (id : (Fin n → Fin n) → _))
      (fun p => h (bootProcLInf hG (fun i : Fin n => X i p.1) p.2)) ω ≤
        2 * bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have : IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw _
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
    supAbs_pairDiff_bootSum_eq hG2 hFm hG h𝓖F happrox δ (xx p.1) p.2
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
        rw [lintegral_unifLaw, bootSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
        rfl

/-- **Theorem 3.7.2, (i) ⇒ (iii), second clause** (p. 494): under the hypotheses of
`ae_tendsto_dBL_bootLawLInf` except those on the limit `ν`, for every `h ∈ BL₁(ℓ^∞(𝓕))`,
almost surely `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0`, the stars being the measurable cover and minorant
with respect to the data and the resampling indices jointly on `Ω × (Fin n → Fin n)`
(`CondAsymptoticallyMeasurableAS`). The gaps are measurable in the data, so the convergence is
also outer almost sure. The book derives the clause from Theorem 2.9.7 and a Poissonization
coupling; the proof here is direct (`condCoverGap_bootProcLInf_ae_le` and
`exists_ae_limsup_bootSupMean_le`). -/
theorem condAsymptoticallyMeasurableAS_bootProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε) :
    CondAsymptoticallyMeasurableAS μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop := by
  intro h hh
  choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_bootSupMean_le hX hind hid hpm hG2 hG
    hrad (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have hgap : ∀ j n, ∀ᵐ ω ∂μ, condCoverGap μ (unifLaw (id : (Fin n → Fin n) → _))
      (fun p => h (bootProcLInf hG (fun i : Fin n => X i p.1) p.2)) ω ≤
        2 * bootSupMean (pairDiff 𝓕 (μ.map (X 0)) (δ j)) (fun i : Fin n => X i ω) :=
    fun j n => condCoverGap_bootProcLInf_ae_le hX hpm hG2 hG hnet n (hδ j) hh
  have hsmall : Tendsto (fun j : ℕ => 2 * ENNReal.ofReal (32 * (1 / ((j : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (32 * (1 / ((j : ℝ) + 1)))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (32 : ℝ)
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  filter_upwards [ae_all_iff.2 hδae, ae_all_iff.2 fun j => ae_all_iff.2 (hgap j)] with ω hω hgω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  have hlim : limsup (fun n => condCoverGap μ (unifLaw (id : (Fin n → Fin n) → _))
      (fun p => h (bootProcLInf hG (fun i : Fin n => X i p.1) p.2)) ω) atTop < ε := by
    calc _ ≤ limsup (fun n => 2 * bootSupMean (pairDiff 𝓕 (μ.map (X 0)) (δ j))
          (fun i : Fin n => X i ω)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => hgω j n)
      _ = 2 * limsup (fun n => bootSupMean (pairDiff 𝓕 (μ.map (X 0)) (δ j))
          (fun i : Fin n => X i ω)) atTop :=
          ENNReal.limsup_const_mul_of_ne_top (by norm_num)
      _ ≤ 2 * ENNReal.ofReal (32 * (1 / ((j : ℝ) + 1))) := by gcongr; exact hω j
      _ < ε := hj
  filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
  exact hn.le

/-- **Theorem 3.7.2, (i) ⇒ (iii)** (p. 494), **both clauses in the book's modes**, product-space
form: under the hypotheses of `ae_tendsto_dBL_bootLawLInf`, the Efron bootstrap process
`Ĝₙ(ω, I)`, `I` uniform on `Fin n → Fin n`, satisfies `ProdCondWeakConvOuterAS`:
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| → 0` almost uniformly (the book's `→as*`,
Lemma 1.9.2 (iii)), and `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0` almost surely for every `h ∈ BL₁`. -/
theorem prodCondWeakConvOuterAS_bootProcLInf (hX : ∀ i, Measurable (X i))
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
    ProdCondWeakConvOuterAS μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν := by
  refine prodCondWeakConvOuterAS_iff.2 ⟨?_, condAsymptoticallyMeasurableAS_bootProcLInf hX hind
    hid hpm hG2 hG hnet hrad⟩
  have he : (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) =
      fun n ω => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν :=
    funext fun n => funext fun ω =>
      condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω
  rw [he]
  exact condWeakConvOuterAS_bootLawLInf hX hind hid hpm hG2 hG hnet hrad hνm hνc

end SecondClause

/-! ### Donsker classes and non-vacuity -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 3.7.2, (i) ⇒ (iii), for Donsker classes, with the limit constructed** (p. 494):
under the hypotheses of `exists_weakConv_empProcLInf` (finite `L₂(P)`-nets and asymptotic
`L₂(P)`-equicontinuity `haec` of the empirical process), pointwise measurability (Example 2.3.4,
p. 174; an extra hypothesis) and a square-integrable envelope (equivalent to the book's
`P*‖f − Pf‖²_𝓕 < ∞` for a class with finite envelope), the empirical process converges weakly
in `ℓ^∞(𝓕)` to a tight Borel law `ν`, and the Efron bootstrap process satisfies
`ProdCondWeakConvOuterAS` with limit `ν`. The Rademacher condition `hrad` is derived from
`haec` (`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). -/
theorem exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf (hX : ∀ i, Measurable (X i))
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
      ProdCondWeakConvOuterAS μ (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) atTop ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  refine ⟨ν, hνp, htight, hw, prodCondWeakConvOuterAS_bootProcLInf hX hind hid hpm hG2 hG hnet
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec)
    (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw)⟩

/-- **Non-vacuity of Theorem 3.7.2 (iii) in the book's modes**: for every law `P` on `ℝ`, the
rational half-line indicators (a Donsker class by bracketing) satisfy all hypotheses of
`exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf` on the canonical space; the Efron
bootstrap process satisfies `ProdCondWeakConvOuterAS` with limit the law `ν` of the
`P`-Brownian bridge. -/
theorem exists_prodCondWeakConvOuterAS_bootProcLInf_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf ((canonLaw P).map (canonSample 0))
          ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf ratHalfLineClass_le_one
          (fun i : Fin n => canonSample i ω) I) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hP0 : (canonLaw P).map (canonSample 0) = P := map_canonSample P 0
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨-, hnet, haec⟩ := isDonskerL2_of_l2Bracketing hm hJ
  refine exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm (memLp_const 1)
    ratHalfLineClass_le_one ?_ ?_
  · rw [hP0]
    exact hnet
  · rw [hP0]
    exact haec

end Donsker

end EmpiricalProcess
