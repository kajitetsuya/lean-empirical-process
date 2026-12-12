/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleAlternativesCriticalValues

/-!
# Critical values of the pairwise `k`-sample tests under fixed alternatives

van der Vaart and Wellner (2023), Problem 3.8.3 (p. 512): in the setting of Problem 3.8.2,
"consider tests based on" `∑_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` and
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`, with critical values set by the pooled bootstrap
of §3.8.2 or the permutation procedure of §3.8.1, as for the two-sample test (pp. 509, 511:
`c̃_{m,n}, ĉ_{m,n} → c_H`).

Let `K` independent i.i.d. samples with laws `P₀, …, P_{K−1}` have sizes `nⱼ → ∞` with
`nⱼ/N → rⱼ > 0`, and let `H = ∑ⱼ rⱼ Pⱼ` (`kSampleMix`). Under a fixed alternative the pairwise
statistics diverge (`EmpiricalProcess.Statistics.KSampleAlternatives`), and the conditional laws
of the resampled pairwise statistics converge to the law of the statistic of the null limit of
the pairwise array for the pooled law `H`: the tight law `ν_H` on `ℓ^∞(Fin K × Fin K × 𝓕)` with
the marginals of `(√r_{jₐ} Z_{iₐ}(a) − √r_{iₐ} Z_{jₐ}(a))ₐ`, `Zⱼ` i.i.d. `N(0, Cov_H)`.

## Main results

* `exists_tendstoOuterProb_kSamplePairBootCritVal_of_donsker`: **the bootstrap pairwise
  statistics under fixed alternatives**: for every continuous statistic `T` of the array the
  conditional law of `T` of the bootstrap array converges in outer probability to
  `ν_H ∘ T⁻¹`, and the bootstrap critical value converges in outer probability to every
  point at which `ν_H ∘ T⁻¹` crosses `α` strictly.
* `exists_tendstoOuterProb_kSamplePairPermCritVal_of_donsker`: the same for the permutation
  pairwise statistics (at least two samples, measurable envelope).
* `tendstoOuterProb_kSamplePairCritVal_norm_of_donsker`: **for the supremum statistic** and
  `K ≥ 2` samples, if some `f ∈ 𝓕` has positive variance under `H`, both critical values
  converge in outer probability to the upper `α`-quantile `c_α > 0` of `‖ν_H‖`, at which the
  limit law crosses `α` strictly (Corollary A.2.10).
* `tendstoOuterProb_kSamplePairCritVal_shiftedTwoPoint_three`: non-vacuity with three samples
  from the three different two-point laws `½(δⱼ + δ_{j+1})`, `j = 0, 1, 2`, and the class of
  rational half-line indicators.

## Relation to the book

* The problem states no limit and no critical values; the bootstrap and permutation procedures
  are those of §3.8, and the limit `ν_H` is this formalization's identification, through the
  `K`-sample forms of Theorems 3.8.1 and 3.8.6 for the pooled sample
  (`EmpiricalProcess.Statistics.KSampleAlternativesResampling`).
* The class conditions are the library's: pointwise measurability, the `L₂` Donsker property
  under every `Pⱼ` (`IsDonskerL2`), an envelope in every `L₂(Pⱼ)` (measurable for the
  permutation procedure), a countably generated filter and `nⱼ/N → rⱼ > 0`.
* Probabilities of events in the data are outer probabilities; no measurability of the critical
  values is assumed.

## Not formalized

* Almost sure convergence of the permutation critical values (the bootstrap ones are in
  `EmpiricalProcess.Statistics.KSampleResamplingAS`); some `rⱼ = 0`; the strict crossing for the
  sum statistic.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### The pairwise limit from the law of one bridge -/

section Limit

variable {I : Type*} {k : ℕ}

/-- **The pairwise limit law from a tight Gaussian law**: if `ν_P` is a tight Borel law on
`ℓ^∞(I)` with centred normal marginals `N(0, S c)`, then for every weight vector `u` there is a
tight Borel law on `ℓ^∞(Fin k × Fin k × I)` whose marginal at `(iₐ, jₐ, tₐ)ₐ` is the law of
`(u(jₐ) Z_{iₐ}(a) − u(iₐ) Z_{jₐ}(a))ₐ` for i.i.d. `Zⱼ ∼ N(0, S (tₐ)ₐ)` (the law of
`kSamplePairMap u` of `k` i.i.d. copies of `𝔾 ∼ ν_P`). -/
private theorem exists_kSamplePairMap_limit_of_isTight [NeZero k] [Nonempty I]
    {νP : Measure (LInf I)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → I), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    (u : Fin k → ℝ) :
    ∃ ν : Measure (LInf (Fin k × Fin k × I)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × I)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ∀ d (c : Fin d → Fin k × Fin k × I), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (Fin k → LInf I),
      μ = fun _ => Measure.pi fun _ : Fin k => νP := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  have hid : WeakConv (fun _ : ℕ => νP) (fun _ x => x) atTop νP := fun f => by
    have e : outerExp νP (fun x => f x) = ∫ x, f x ∂νP := by
      simpa using outerExp_comp_eq_integral_map (μ' := νP) measurable_id f
    exact (tendsto_const_nhds (x := ∫ x, f x ∂νP)).congr fun _ => e.symm
  have hAT : AsymptoticallyTight (fun _ : ℕ => νP) (fun _ x => x) atTop :=
    hid.asymptoticallyTight_of_isTight htP
  have hATj : ∀ j : Fin k, AsymptoticallyTight μ (fun _ ω => ω j) atTop := fun j => by
    rw [hμ]
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin k => νP) j
      (X := fun (_ : ℕ) (x : LInf I) => x) hAT
  have hvec : AsymptoticallyTight μ (fun _ ω (j : Fin k) => ω j) atTop :=
    asymptoticallyTight_pi (X := fun j _ (ω : Fin k → LInf I) => ω j) hATj
  have hY : AsymptoticallyTight μ (fun _ ω => kSamplePairMap u ω) atTop :=
    hvec.comp_continuous (g := fun g => kSamplePairMap u g)
      (continuous_kSamplePairMap.comp (continuous_const.prodMk continuous_id))
  have hmY : ∀ d (c : Fin d → Fin k × Fin k × I),
      WeakConv μ (fun _ ω => coordVec c (kSamplePairMap u ω)) atTop
        ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1))) := by
    intro d c
    have hYc : ∀ _ : Fin k, WeakConv (fun _ : ℕ => νP)
        (fun _ x => coordVec (fun a => (c a).2.2) x) atTop
        (multivariateGaussian 0 (S d fun a => (c a).2.2)) := fun _ => by
      rw [← hmP]
      exact hid.map (continuous_coordVec _)
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin k => νP)
      (fun _ _ => (continuous_coordVec (fun a => (c a).2.2)).measurable) hYc
      (tendsto_const_nhds (x := (0 : ℝ)))
      (Φ := fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin d)) =>
        kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1) p.2)
      ((continuous_kSamplePairVec _ _).comp (continuous_const.prodMk continuous_snd))
    rw [hμ]
    refine fun f => (hcore f).congr fun i => ?_
    simp only [coordVec_kSamplePairMap]
  obtain ⟨ν, hν, htν, -, hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k =>
      multivariateGaussian 0 (S d fun a => (c a).2.2)).map
        (kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1))) hY hmY
  exact ⟨ν, hν, htν, fun d c => map_coordVec_eq (hint d c)⟩

end Limit

/-! ### The resampling limits under fixed alternatives -/

section Alternatives

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ}


/-- The `j`th sample of `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)` is an i.i.d. sequence. -/
private theorem iIndepFun_eval_pi_canonLaw_pa (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) :
    iIndepFun (fun t (ω : Fin K → ℕ → 𝒳) => ω j t) (Measure.pi fun q => canonLaw (P q)) := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  have e : ∀ A : Set (ℕ → 𝒳), MeasurableSet A →
      (Measure.pi fun q => canonLaw (P q)) (Function.eval j ⁻¹' A) = canonLaw (P j) A :=
    fun A hA => hmp.measure_preimage hA.nullMeasurableSet
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h := (iIndepFun_canonSample (P j)).measure_inter_preimage_eq_mul S hs
  have hI : MeasurableSet (⋂ t ∈ S, canonSample t ⁻¹' sets t) :=
    Finset.measurableSet_biInter S fun t ht => measurable_canonSample t (hs t ht)
  rw [show (⋂ t ∈ S, (fun ω : Fin K → ℕ → 𝒳 => ω j t) ⁻¹' sets t) =
      Function.eval j ⁻¹' (⋂ t ∈ S, canonSample t ⁻¹' sets t) by ext; simp [canonSample],
    e _ hI, h]
  exact Finset.prod_congr rfl fun t ht => (e _ (measurable_canonSample t (hs t ht))).symm

/-- The coordinates of the `j`th sample have law `Pⱼ`. -/
private theorem map_eval_pi_canonLaw_pa (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (t : ℕ) :
    (Measure.pi fun q => canonLaw (P q)).map (fun ω : Fin K → ℕ → 𝒳 => ω j t) = P j := by
  rw [show (fun ω : Fin K → ℕ → 𝒳 => ω j t) = canonSample t ∘ Function.eval j from rfl,
    ← Measure.map_map (measurable_canonSample t) (measurable_pi_apply j),
    (measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq, map_canonSample]

/-- Events in the `j`th sample: outer probabilities are at most those under `Pⱼ^∞`. -/
private theorem measure_eval_preimage_le_pa (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (A : Set (ℕ → 𝒳)) :
    (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin K → ℕ → 𝒳 => ω j) ⁻¹' A) ≤
      canonLaw (P j) A := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  calc (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin K → ℕ → 𝒳 => ω j) ⁻¹' A)
      ≤ (Measure.pi fun q => canonLaw (P q))
          (Function.eval j ⁻¹' toMeasurable (canonLaw (P j)) A) :=
        measure_mono fun ω hω => subset_toMeasurable _ _ hω
    _ = canonLaw (P j) (toMeasurable (canonLaw (P j)) A) :=
        hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = canonLaw (P j) A := measure_toMeasurable A

/-- **The resampling limits for `K` samples with different laws, with their marginals**: the
one-sample bootstrap processes of the pooled sample with resample sizes `nⱼ` converge
conditionally to the tight `H`-Brownian bridge (marginals `N(0, Cov_H)`), and the `j`th
permutation block to `√(1 − rⱼ)` times it. -/
private theorem kSample_resampling_limits_pa [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    (∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l ν) ∧
    ∀ j, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - r j) • covMatrix (kSampleMix r P) fun x =>
          WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l ν := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : Fin K → ℕ → (Fin K → ℕ → 𝒳) → 𝒳 := fun j t ω => ω j t
  have hX : ∀ j t, Measurable (X j t) := fun j t =>
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hXind : ∀ j, iIndepFun (X j) μ := fun j => iIndepFun_eval_pi_canonLaw_pa P j
  have hPX : ∀ j t, μ.map (X j t) = P j := fun j t => map_eval_pi_canonLaw_pa P j t
  have hXid : ∀ j t, IdentDistrib (X j t) (X j 0) μ μ := fun j t =>
    ⟨(hX j t).aemeasurable, (hX j 0).aemeasurable, by rw [hPX, hPX]⟩
  have hGP' : ∀ j, MemLp G 2 (μ.map (X j 0)) := fun j => by rw [hPX]; exact hGP j
  have hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε := fun j => by
    rw [hPX]; exact (hD j).2.1
  have haec : ∀ j, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X j 0)) (f - g) (fun t : Fin m => X j t ω)|} ≤ η := by
    intro j x hx η hη
    rw [hPX]
    obtain ⟨δ, hδ, h⟩ := (hD j).2.2 x hx η hη
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le_pa P j {y | ∃ f ∈ 𝓕,
      ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => canonSample t y)|}).trans hm⟩
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  have hkc : ∀ j, ∀ᶠ i in l, r j / 2 * ∑ q, (n i q : ℝ) ≤ n i j := fun j => by
    filter_upwards [(hr j).eventually (lt_mem_nhds (half_lt_self (hr0 j))), hN] with i hi hNi
    have hpos : (0 : ℝ) < ∑ q, (n i q : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hNi
    exact ((lt_div_iff₀ hpos).1 hi).le
  have hkN : ∀ j i, n i j ≤ ∑ q, n i q := fun j i =>
    Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)
  have hPfun : (fun j => μ.map (X j 0)) = P := funext fun j => hPX j 0
  obtain ⟨ν, hνp, htν, hνm, hconv⟩ := exists_poolBootLawLInf_kSamplePool_limit_of_donsker hX
    hXind hXid hpm hGP' hG hnet haec hn hr
  rw [hPfun] at hνm
  refine ⟨⟨ν, hνp, htν, hνm, fun j => hconv (fun i => n i j) (r j / 2) (half_pos (hr0 j))
    (hkc j)⟩, fun j => ?_⟩
  obtain ⟨ν, hνp, htν, hνm, h⟩ := exists_permLawLInf_kSamplePool_limit_of_donsker hX hXind hXid
    hpm hGP' hG hnet haec (k := fun i => n i j) (hkN j) hn hr (half_pos (hr0 j)) (hkc j)
    (hr j)
  rw [hPfun] at hνm
  refine ⟨ν, hνp, htν, hνm, ?_⟩
  have e : (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) =
      fun i ω => permLawLInf hG (kSamplePool (n i) fun q s => X q s ω) (hkN j i) := by
    funext i ω
    exact kSampleBlockLaw_eq_permLawLInf hG (n i) _ j (hkN j i)
  rw [e]
  exact h

/-- **The bootstrap pairwise statistics of Problem 3.8.3 under fixed alternatives.** On
`((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)` let `𝓕` be nonempty, pointwise measurable and `Pⱼ`-Donsker
(`IsDonskerL2`) for every `j`, with an envelope `G ∈ L₂(Pⱼ)` for every `j`, and let every
`nⱼ → ∞` with `nⱼ/N → rⱼ > 0` along a countably generated filter; let `H = ∑ⱼ rⱼ Pⱼ`. Then
there is a tight Borel law `ν` on `ℓ^∞(Fin K × Fin K × 𝓕)` whose marginal at `(iₐ, jₐ, fₐ)ₐ`
is the law of `(√r_{jₐ} Z_{iₐ}(a) − √r_{iₐ} Z_{jₐ}(a))ₐ` for i.i.d.
`Zⱼ ∼ N(0, (Cov_H(f_a, f_b))_{a,b})` (the null limit of the pairwise array for the pooled law
`H`), such that for every continuous statistic `T` of the array the conditional law of `T` of
the bootstrap array `√(nᵢnⱼ/N)(ℙ̂ᵢ − ℙ̂ⱼ)` converges in outer probability to `ν ∘ T⁻¹`, and the
bootstrap critical value `ĉ_α` converges in outer probability to any `c` at which `ν ∘ T⁻¹`
crosses `α` strictly. -/
theorem exists_tendstoOuterProb_kSamplePairBootCritVal_of_donsker [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf (Fin K × Fin K × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Fin K × Fin K × 𝓕)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (c : Fin d → Fin K × Fin K × 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin K => multivariateGaussian 0 (covMatrix (kSampleMix r P)
          fun x => WithLp.toLp 2 fun a => ((c a).2.2 : 𝒳 → ℝ) x)).map
          (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      ∀ T : LInf (Fin K × Fin K × 𝓕) → ℝ, Continuous T →
        CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
          (fun i ω => kSamplePairBootLaw hG (kSamplePool (n i) ω) (n i) T) l (ν.map T) ∧
        ∀ α c : ℝ, IsStrictUpperQuantile (ν.map T) α c →
          TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
            (fun i ω => kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α) l
            fun _ => c := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  obtain ⟨⟨νP, hνP, htP, hmP, hboot⟩, -⟩ :=
    kSample_resampling_limits_pa hD hpm hGP hG hn hr hr0
  have := hνP
  obtain ⟨ν, hν, htν, hmν⟩ :=
    exists_kSamplePairMap_limit_of_isTight htP hmP (fun j => √(r j))
  have := hν
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, hmν, fun T hT => ⟨?_, fun α c hc => ?_⟩⟩
  · exact condWeakConvOuterProb_kSamplePairBootLaw hG htP hmP htν hmν hT
      (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hr hboot
  · exact tendstoOuterProb_kSamplePairBootCritVal hG htP hmP htν hmν hT
      (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hr hboot hc

/-- **The permutation pairwise statistics of Problem 3.8.3 under fixed alternatives.** Under
the hypotheses of `exists_tendstoOuterProb_kSamplePairBootCritVal_of_donsker`, with `k + 1 ≥ 2`
samples and a measurable envelope `G`, the same tight law `ν` (the null limit of the pairwise
array for the pooled law `H = ∑ⱼ rⱼ Pⱼ`) is the limit of the permutation statistics: for every
continuous `T` the permutation law of `T` converges in outer probability to `ν ∘ T⁻¹`, and the
permutation critical value `c̃_α` converges in outer probability to any `c` at which `ν ∘ T⁻¹`
crosses `α` strictly. -/
theorem exists_tendstoOuterProb_kSamplePairPermCritVal_of_donsker [Nonempty 𝓕] {k : ℕ}
    (hk : k ≠ 0) {P : Fin (k + 1) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (c : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 (covMatrix (kSampleMix r P)
          fun x => WithLp.toLp 2 fun a => ((c a).2.2 : 𝒳 → ℝ) x)).map
          (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      ∀ T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ, Continuous T →
        CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
          (fun i ω => kSamplePairPermLaw hG (n i) (kSamplePool (n i) ω) T) l (ν.map T) ∧
        ∀ α c : ℝ, IsStrictUpperQuantile (ν.map T) α c →
          TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
            (fun i ω => kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) T α) l
            fun _ => c := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG (φ a).2)
  obtain ⟨⟨νP, hνP, htP, hmP, -⟩, hblock⟩ :=
    kSample_resampling_limits_pa hD hpm hGP hG hn hr hr0
  have := hνP
  choose νB hνB htB hmB hcB using hblock
  have : ∀ j, IsProbabilityMeasure (νB j) := hνB
  obtain ⟨ν, hν, htν, hmν⟩ :=
    exists_kSamplePairMap_limit_of_isTight htP hmP (fun j => √(r j))
  have := hν
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    obtain ⟨⟨f, hf⟩⟩ := (inferInstance : Nonempty 𝓕)
    exact le_trans (abs_nonneg _) (hG f hf x)
  obtain ⟨hBd, hLd⟩ := tendsto_measure_kSamplePool_moments_pi (hGm.add_const 1)
    (fun j => (hGP j).add (memLp_const 1)) (fun y => by linarith [hG0 y]) hn
  have hNt : Tendsto (fun i => ∑ q, n i q) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0)) (hn 0)
  refine ⟨ν, hν, htν, hmν, fun T hT => ⟨?_, fun α c hc => ?_⟩⟩
  · exact condWeakConvOuterProb_kSamplePairPermLaw hG hS hk hr0 htB (fun j d φ => hmB j d φ)
      htν hmν (F := fun x => G x + 1) (fun x => by linarith [hG0 x])
      (fun f hf x => by linarith [hG f hf x]) hT hNt hr hBd hLd hcB
  · exact tendstoOuterProb_kSamplePairPermCritVal hG hS hk hr0 htB (fun j d φ => hmB j d φ)
      htν hmν (F := fun x => G x + 1) (fun x => by linarith [hG0 x])
      (fun f hf x => by linarith [hG f hf x]) hT hNt hr hBd hLd hcB hc

/-- **The supremum pairwise test under fixed alternatives** (Problem 3.8.3 with the statistic
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`, at least two samples). Under the hypotheses of
`exists_tendstoOuterProb_kSamplePairPermCritVal_of_donsker` for `k + 2` samples, if some
`f ∈ 𝓕` has positive variance under `H = ∑ⱼ rⱼ Pⱼ`, then for every `α ∈ (0, 1)`, with `ν` the
null limit of the pairwise array for `H` and `c_α` the upper `α`-quantile of `‖·‖` under `ν`:
`c_α > 0`, the law of `‖·‖` under `ν` crosses `α` strictly at `c_α`, and both the bootstrap and
the permutation critical values of the supremum statistic converge to `c_α` in outer
probability. -/
theorem tendstoOuterProb_kSamplePairCritVal_norm_of_donsker [Nonempty 𝓕] {k : ℕ}
    {P : Fin (k + 2) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 2) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 2) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hv : 0 < variance f (kSampleMix r P))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf (Fin (k + 2) × Fin (k + 2) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Fin (k + 2) × Fin (k + 2) × 𝓕)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (c : Fin d → Fin (k + 2) × Fin (k + 2) × 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin (k + 2) => multivariateGaussian 0 (covMatrix (kSampleMix r P)
          fun x => WithLp.toLp 2 fun a => ((c a).2.2 : 𝒳 → ℝ) x)).map
          (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) (‖·‖) α) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) (‖·‖) α) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  obtain ⟨ν, hν, htν, hmν, hboot⟩ :=
    exists_tendstoOuterProb_kSamplePairBootCritVal_of_donsker hD hpm hGP hG hn hr hr0
  obtain ⟨ν', hν', htν', hmν', hperm⟩ :=
    exists_tendstoOuterProb_kSamplePairPermCritVal_of_donsker (k := k + 1) (Nat.succ_ne_zero k)
      hD hpm hGm hGP hG hn hr hr0
  have := hν
  have := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [hmν, hmν']
  rw [heq] at hperm
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG (φ a).2)
  have hmν2 : ∀ d (c : Fin d → Fin (k + 2) × Fin (k + 2) × 𝓕), ν.map (coordVec c) =
      multivariateGaussian 0 (kSamplePairCov (fun j => √(r j)) (fun a => (c a).1)
        (fun a => (c a).2.1) (S d fun a => (c a).2.2)) := fun d c => by
    rw [hmν]
    exact map_kSamplePairVec_pi_multivariateGaussian (hS d _) _ _ _
  have hfS : 0 < S 1 (fun _ => (⟨f, hf⟩ : 𝓕)) 0 0 := by
    simp only [hSdef, covMatrix, Matrix.of_apply]
    rw [show (fun ω : 𝒳 => (WithLp.toLp 2 (fun _ : Fin 1 => f ω) : EuclideanSpace ℝ (Fin 1))
      0) = f from rfl, covariance_self (hpm.1 f hf).aemeasurable]
    exact hv
  obtain ⟨hc, hpos, -⟩ := isStrictUpperQuantile_map_norm_kSamplePair hS
    (fun j => (hr0 j).le) hr1 htν hmν2 hfS hα0 hα1
  exact ⟨ν, hν, htν, hmν, hpos, hc, (hboot _ continuous_norm).2 α _ hc,
    (hperm _ continuous_norm).2 α _ hc⟩

end Alternatives


/-! ### Non-vacuity: three samples from three different laws -/

section Examples

/-- The facts about the class of rational half-line indicators used below. -/
private theorem ratHalfLineClass_facts_pa :
    Nonempty ratHalfLineClass ∧ IsPointwiseMeasurable ratHalfLineClass ∧
      (∀ (R : Measure ℝ) [IsProbabilityMeasure R], IsDonskerL2 R ratHalfLineClass) := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨⟨_, mem_range_self (0 : ℚ)⟩⟩, ⟨hmeas, ratHalfLineClass, subset_rfl,
    countable_range _, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    fun R _ => isDonskerL2_of_l2Bracketing hmeas (ne_top_of_le_ne_top
      l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset))⟩

/-- **Non-vacuity of the pairwise critical values under alternatives, with three samples from
three different laws.** Three samples of equal sizes `i` from `P₀ = ½(δ₀ + δ₁)`,
`P₁ = ½(δ₁ + δ₂)`, `P₂ = ½(δ₂ + δ₃)`, the class of rational half-line indicators (envelope `1`)
and `α ∈ (0, 1)`: with `H = ⅓(P₀ + P₁ + P₂)` (under which `1{x ≥ 2}` has variance `1/4`), the
null limit `ν` of the pairwise array for `H` has a positive upper `α`-quantile `c_α` of its
norm, crossed strictly, and both the bootstrap and the permutation critical values of the
supremum statistic `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` converge to `c_α` in outer
probability. -/
theorem tendstoOuterProb_kSamplePairCritVal_shiftedTwoPoint_three {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (c : Fin d → Fin 3 × Fin 3 × ratHalfLineClass), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin 3 => multivariateGaussian 0
          (covMatrix (kSampleMix (fun _ : Fin 3 => (1 / 3 : ℝ)) shiftedTwoPointLaw)
            fun x => WithLp.toLp 2 fun a => ((c a).2.2 : ℝ → ℝ) x)).map
          (kSamplePairVec (fun _ => √(1 / 3)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      TendstoOuterProb (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
        (fun i ω => kSamplePairBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun _ : Fin 3 => i) ω) (fun _ : Fin 3 => i) (‖·‖) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      TendstoOuterProb (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
        (fun i ω => kSamplePairPermCritVal ratHalfLineClass_le_one (fun _ : Fin 3 => i)
          (kSamplePool (fun _ : Fin 3 => i) ω) (‖·‖) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) := by
  obtain ⟨hne, hpm, hD⟩ := ratHalfLineClass_facts_pa
  have hn : ∀ j : Fin 3, Tendsto (fun i : ℕ => (fun _ : Fin 3 => i) j) atTop atTop :=
    fun _ => tendsto_id
  have hr : ∀ j : Fin 3, Tendsto (fun i : ℕ => (((fun _ : Fin 3 => i) j : ℕ) : ℝ) /
      ∑ q : Fin 3, (((fun _ : Fin 3 => i) q : ℕ) : ℝ)) atTop
      (𝓝 ((fun _ : Fin 3 => (1 / 3 : ℝ)) j)) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hr0 : ∀ j : Fin 3, (0 : ℝ) < (fun _ : Fin 3 => (1 / 3 : ℝ)) j := fun _ => by norm_num
  have hGP : ∀ j : Fin 3, MemLp (fun _ : ℝ => (1 : ℝ)) 2 (shiftedTwoPointLaw j) :=
    fun _ => memLp_const 1
  have hr1 : ∑ j : Fin 3, (fun _ : Fin 3 => (1 / 3 : ℝ)) j = 1 := by norm_num
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 shiftedTwoPointLaw
  set H := kSampleMix (fun _ : Fin 3 => (1 / 3 : ℝ)) shiftedTwoPointLaw with hH
  set t : ℝ → ℝ := (Ici ((2 : ℚ) : ℝ)).indicator fun _ => 1 with htdef
  have ht : t ∈ ratHalfLineClass := ⟨2, rfl⟩
  have hf2 : ∀ j, MemLp t 2 (shiftedTwoPointLaw j) := fun j =>
    memLp_two_of_envelope hpm (hGP j) ratHalfLineClass_le_one ht
  have hfi : ∀ j, Integrable t (shiftedTwoPointLaw j) := fun j =>
    (hf2 j).integrable one_le_two
  have hff : t * t = t := by
    funext x
    simp only [htdef, Pi.mul_apply, indicator_apply]
    split_ifs <;> norm_num
  have hI : ∫ x, t x ∂H = 1 / 2 := by
    rw [hH, integral_kSampleMix (fun j => (hr0 j).le) hfi, Fin.sum_univ_three]
    simp only [smul_eq_mul, htdef, integral_indicator_Ici_shiftedTwoPointLaw]
    norm_num [indicator_apply]
  have hv : 0 < variance t H := by
    rw [← covariance_self (hpm.1 t ht).aemeasurable,
      covariance_eq_sub (memLp_kSampleMix hf2) (memLp_kSampleMix hf2), hff, hI]
    norm_num
  exact tendstoOuterProb_kSamplePairCritVal_norm_of_donsker (k := 1) (fun j => hD _) hpm
    measurable_const hGP ratHalfLineClass_le_one hn hr hr0 ht hv hα0 hα1

end Examples

end EmpiricalProcess
