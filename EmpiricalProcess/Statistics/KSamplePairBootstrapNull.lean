/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSamplePairBootstrap
import EmpiricalProcess.Statistics.KSamplePermutationNull

/-!
# The bootstrap pairwise tests of the `k`-sample problem under the null hypothesis

van der Vaart and Wellner (2023), Problem 3.8.3 (p. 512), with the bootstrap of §3.8.2
(pp. 510–511). This file discharges the bootstrap hypotheses of
`EmpiricalProcess.Statistics.KSamplePairBootstrap` under the null hypothesis (`k + 1` independent
i.i.d. samples from `P` on the product of canonical spaces), and removes the convergence of the
proportions `nⱼ/N` for the level of the tests.

## Main results

* `kSamplePairBootTest_of_l2Bracketing`: under bracketing entropy, sizes `nⱼ → ∞` with
  `nⱼ ≥ c N` and `nⱼ/N → rⱼ`: weak convergence of the pairwise array to a tight centered Gaussian
  law, conditional convergence of the bootstrap law of every continuous statistic `T`, and
  convergence of the critical values and asymptotic level `α` given a strict crossing without
  atom.
* `tendsto_measure_kSamplePairBootCritVal_lt_of_l2Bracketing`: **the level without convergent
  proportions**: if the strict crossing without atom holds for the limit of every `r`, then
  `P*(T > ĉ_α) → α` for arbitrary (non-convergent) proportions. The limit depends on `r` and the
  critical values need not converge; the proof passes to ultrafilters.
* `kSamplePairBootTest_norm_of_l2Bracketing`: for the supremum statistic every hypothesis is
  discharged: exact asymptotic level `α` without convergent proportions, given one `f ∈ 𝓕` with
  positive variance.
* Non-vacuity: `kSamplePairBootTest_norm_twoPoint` (fully concrete, three samples from the
  two-point law with oscillating proportions, `kSamplePairOscSizes_ratio`),
  `condWeakConvOuterProb_kSamplePairBootLaw_sum_ratHalfLine` (the sum statistic, three samples,
  any law on `ℝ`) and `ne_kSamplePairLimit_ratHalfLine` (two size sequences with different
  limits of the pairwise array).

## Deviations and conditions

* The resample sizes are assumed of order `N` (`nⱼ ≥ c N`) because the library's Theorem 3.8.6
  assumes it; consequently every limit proportion is at least `c`.
* Only the conditional convergence in outer probability (Theorem 3.8.6) is discharged under the
  null; the almost-sure versions (`ae_tendsto_*`, Theorem 3.8.7) are not.
* For the sum statistic the strict crossing and the absence of atoms remain hypotheses.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### The null hypothesis -/

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The covariance matrices of the `P`-Brownian bridge are positive semidefinite. -/
private theorem posSemidef_covMatrix_pair {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {d : ℕ} (φ : Fin d → 𝓕) :
    (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef := by
  have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
    (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
  rwa [map_canonSample] at h

/-- The common setting of the null hypothesis: the `P`-Brownian bridge `ν_P`, the weak
convergence of the empirical process to it, and Theorem 3.8.6 for the pooled sample of `k + 1`
samples (`exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool`). -/
private theorem kSamplePairNull_setup [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) :
    ∃ νP : Measure (LInf 𝓕), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP ∧
      ∀ j, CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l νP := by
  obtain ⟨νP, hνP, htP, hmP, hboot⟩ :=
    exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool hpm hGP hG hJ hn hc hnc
  have : IsProbabilityMeasure νP := hνP
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  obtain ⟨ν₀, hν₀, ht₀, hw₀, hint₀⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  have : IsProbabilityMeasure ν₀ := hν₀
  have heq : ν₀ = νP := measure_eq_of_map_coordVec_eq_of_isTight ht₀ htP fun d φ => by
    rw [map_coordVec_eq (hint₀ d φ), hmP, empiricalCovMatrix_eq_covMatrix_map
      (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]
  rw [heq] at hw₀
  exact ⟨νP, hνP, htP, hmP, by exact hw₀, hboot⟩

/-- **The bootstrap tests of Problem 3.8.3 under the null hypothesis** (convergent proportions).
Let `𝓕` be pointwise measurable with an envelope `G ∈ L₂(P)` and a finite `L₂(P)` bracketing
integral, and let `k + 1` independent i.i.d. samples from `P` have sizes `nⱼ → ∞` with
`nⱼ ≥ c ∑ₗ nₗ` eventually (`c > 0`) and `nⱼ/∑ₗ nₗ → rⱼ`, along a countably generated filter.
Then the pairwise array `√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})` converges weakly to a tight law `ν`
whose marginals are centered Gaussian, `N(0, kSamplePairCov √r I J Cov_P)`; for every continuous
statistic `T` of the array (the book's `kSamplePairSumNorm` and `‖·‖`), `T ⇝ ν ∘ T⁻¹`, the
conditional law of the bootstrap statistic converges to `ν ∘ T⁻¹` in outer probability, and
whenever `ν ∘ T⁻¹` crosses `α` strictly at `c'` without an atom, the bootstrap critical value
converges to `c'` in outer probability and `P*(T > ĉ_α) → α`. -/
theorem kSamplePairBootTest_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    {T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ} (hT : Continuous T) :
    ∃ ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (kSamplePairCov (fun j => Real.sqrt (r j)) (fun a => (φ a).1)
          (fun a => (φ a).2.1)
          (covMatrix P fun x => WithLp.toLp 2 fun a => ((φ a).2.2 : 𝒳 → ℝ) x))) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSamplePairProc hB (n i) ω) l ν ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => T (kSamplePairProc hB (n i) ω)) l (ν.map T) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSamplePairBootLaw hG (kSamplePool (n i) ω) (n i) T) l (ν.map T) ∧
      ∀ α c' : ℝ, IsStrictUpperQuantile (ν.map T) α c' → ν.map T {c'} = 0 →
        TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          (fun i ω => kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α) l
          (fun _ => c') ∧
        Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          {ω | kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α <
            T (kSamplePairProc hB (n i) ω)}) l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨νP, hνP, htP, hmP, hwP, hboot⟩ := kSamplePairNull_setup hpm hGP hG hJ hB hn hc hnc
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  obtain ⟨ν, hν, htν, hwν, hmν, -, -⟩ := weakConv_kSamplePairProc hFm hB htP hwP hmP hn hr
  have : IsProbabilityMeasure ν := hν
  have hpos : ∀ᶠ i in l, 0 < ∑ j, n i j := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, fun d φ => (hmν d φ).trans
    (map_kSamplePairVec_pi_multivariateGaussian (posSemidef_covMatrix_pair hpm hGP hG _) _ _ _),
    hwν, hwν.map hT, condWeakConvOuterProb_kSamplePairBootLaw hG htP hmP htν hmν hT
      (N := fun i => ∑ j, n i j) (z := fun i ω => kSamplePool (n i) ω) hpos hr hboot,
    fun α c' hc' hatom => ?_⟩
  exact tendsto_measure_kSamplePairBootCritVal_lt hFm hB hG htP hwP hmP htν hmν hn hr hboot hT
    hc' hatom

/-- **The bootstrap tests of Problem 3.8.3 without convergent proportions.** Under the
hypotheses of `kSamplePairBootTest_of_l2Bracketing` but with no condition on the ratios
`nⱼ/∑ₗ nₗ` beyond `nⱼ ≥ c ∑ₗ nₗ`, let `T` be a continuous statistic of the pairwise array, and
suppose that for every vector of proportions `r` with `rⱼ ≥ c` and `∑ⱼ rⱼ = 1` (the possible
limit points of `nⱼ/∑ₗ nₗ`), every tight law `ν` with
the marginals of the corresponding null limit crosses `α` strictly at its upper `α`-quantile
under `T`, without an atom there. Then `P*(T > ĉ_α) → α`. The null limit depends on `r`
(`ne_of_map_coordVec_kSamplePair`) and the critical values need not converge; the proof passes
to ultrafilters, along which the weights `√(nⱼ/N)` converge. -/
theorem tendsto_measure_kSamplePairBootCritVal_lt_of_l2Bracketing [Nonempty 𝓕]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j)
    {T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ} (hT : Continuous T) {α : ℝ}
    (hcross : ∀ (r : Fin (k + 1) → ℝ) (ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕))),
      IsProbabilityMeasure ν → (∀ j, c ≤ r j) → ∑ j, r j = 1 →
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) →
      (∀ d (φ : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (kSamplePairCov (fun j => Real.sqrt (r j)) (fun a => (φ a).1)
          (fun a => (φ a).2.1)
          (covMatrix P fun x => WithLp.toLp 2 fun a => ((φ a).2.2 : 𝒳 → ℝ) x))) →
      IsStrictUpperQuantile (ν.map T) α (upperQuantile (ν.map T) α) ∧
        ν.map T {upperQuantile (ν.map T) α} = 0) :
    Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      {ω | kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α <
        T (kSamplePairProc hB (n i) ω)}) l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨νP, hνP, htP, hmP, hwP, hboot⟩ := kSamplePairNull_setup hpm hGP hG hJ hB hn hc hnc
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hK : IsCompact (univ.pi fun _ : Fin (k + 1) => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hle : ↑(U.map fun i => kSampleWeight (n i)) ≤
      𝓟 (univ.pi fun _ : Fin (k + 1) => Icc (0 : ℝ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (univ_mem' fun i => fun j _ => kSampleWeight_mem_Icc (n i) j)
  obtain ⟨u₀, -, hu₀⟩ := hK.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hu₀
  have hnU : ∀ j, Tendsto (fun i => n i j) (U : Filter ι) atTop := fun j => (hn j).mono_left hU
  have hpos : ∀ᶠ i in (U : Filter ι), 0 < ∑ j, n i j := by
    filter_upwards [(hnU 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  have hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) (U : Filter ι)
      (𝓝 (u₀ j ^ 2)) := by
    intro j
    refine ((((continuous_apply j).tendsto u₀).comp hu₀).pow 2).congr fun i => ?_
    simp only [Function.comp_apply, kSampleWeight]
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hr1 : ∑ j, u₀ j ^ 2 = 1 := by
    have h1 : Tendsto (fun i => ∑ j, kSampleWeight (n i) j ^ 2) (U : Filter ι)
        (𝓝 (∑ j, u₀ j ^ 2)) :=
      ((continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).tendsto u₀).comp hu₀
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos] with i hi
    exact (sum_sq_kSampleWeight (by exact_mod_cast hi)).symm
  have hbootU : ∀ j, CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) (U : Filter ι) νP :=
    fun j ε hε => (hboot j ε hε).mono_left hU
  obtain ⟨ν, hν, htν, -, hmν, -, -⟩ := weakConv_kSamplePairProc hFm hB htP hwP hmP hnU hr
  have : IsProbabilityMeasure ν := hν
  have hrc : ∀ j, c ≤ u₀ j ^ 2 := fun j => ge_of_tendsto (hr j) (by
    filter_upwards [(hnc j).filter_mono hU, hpos] with i hi hNi
    rw [le_div_iff₀ (by exact_mod_cast hNi)]
    exact hi)
  obtain ⟨hcr, hat⟩ := hcross (fun j => u₀ j ^ 2) ν hν hrc hr1 htν
    fun d φ => (hmν d φ).trans (map_kSamplePairVec_pi_multivariateGaussian
      (posSemidef_covMatrix_pair hpm hGP hG _) _ _ _)
  exact (tendsto_measure_kSamplePairBootCritVal_lt hFm hB hG htP hwP hmP htν hmν hnU hr hbootU
    hT hcr hat).2

/-- **The bootstrap supremum test of Problem 3.8.3 with every hypothesis discharged, without
convergent proportions.** Under the hypotheses of
`tendsto_measure_kSamplePairBootCritVal_lt_of_l2Bracketing` with at least two samples, if some
`f ∈ 𝓕` has positive variance under `P`, then for every `α ∈ (0, 1)` the bootstrap test rejecting
when `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` exceeds its bootstrap critical value has
asymptotic level exactly `α`: `P*(‖kSamplePairProc‖ > ĉ_α) → α`. The strict crossing and absence
of atoms come from Corollary A.2.10 (`isStrictUpperQuantile_map_norm_kSamplePair`). -/
theorem kSamplePairBootTest_norm_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 2) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (Measure.pi fun _ : Fin (k + 2) => canonLaw P)
      {ω | kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) (‖·‖) α <
        ‖kSamplePairProc hB (n i) ω‖}) l (𝓝 (ENNReal.ofReal α)) := by
  have hf' : 0 < (covMatrix P fun x => WithLp.toLp 2 fun _ : Fin 1 => f x) 0 0 := by
    simp only [covMatrix, Matrix.of_apply]
    rw [show (fun ω : 𝒳 => (WithLp.toLp 2 (fun _ : Fin 1 => f ω) : EuclideanSpace ℝ (Fin 1)) 0)
      = f from rfl, covariance_self (hpm.1 f hf).aemeasurable]
    exact hv
  refine tendsto_measure_kSamplePairBootCritVal_lt_of_l2Bracketing hpm hGP hG hJ hB hn hc hnc
    continuous_norm fun r ν hν hrc hr1 htν hmν => ?_
  have hr0 : ∀ j, 0 ≤ r j := fun j => hc.le.trans (hrc j)
  obtain ⟨h1, -, h3⟩ := isStrictUpperQuantile_map_norm_kSamplePair
    (S := fun d (φ : Fin d → 𝓕) => covMatrix P fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)
    (fun d φ => posSemidef_covMatrix_pair hpm hGP hG φ) hr0 hr1 htν hmν
    (f := ⟨f, hf⟩) (by exact hf') hα0 hα1
  exact ⟨h1, h3⟩

end Null

/-! ### Non-vacuity -/

section Examples

/-- The class of rational half-line indicators: pointwise measurable, bounded by `1`, with a
finite `L₂(P)` bracketing integral for every law `P` on `ℝ`. -/
private theorem ratHalfLineClass_facts_pair (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧
      l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)⟩

private theorem kSamplePairSizes_ge (i : ℕ) (j : Fin 3) :
    (1 / 6 : ℝ) * ∑ q : Fin 3, ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ) ≤
      ((((j : ℕ) + 1) * (i + 1) : ℕ) : ℝ) := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  nlinarith

private theorem tendsto_kSamplePairSizes_ratio (j : Fin 3) :
    Tendsto (fun i : ℕ => ((((j : ℕ) + 1) * (i + 1) : ℕ) : ℝ) /
      ∑ m : Fin 3, ((((m : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) atTop (𝓝 (((j : ℕ) + 1 : ℝ) / 6)) := by
  refine tendsto_const_nhds.congr fun i => ?_
  simp only [Fin.sum_univ_three, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp
  push_cast [Nat.succ_eq_add_one]
  ring

/-- The oscillating sizes `(i + 1, i + 1 or 2(i + 1), i + 1)` of the examples. -/
def kSamplePairOscSizes (i : ℕ) : Fin 3 → ℕ :=
  ![i + 1, if Even i then i + 1 else 2 * (i + 1), i + 1]

private theorem kSamplePairOscSizes_ge (i : ℕ) (j : Fin 3) :
    (1 / 4 : ℝ) * ∑ q, (kSamplePairOscSizes i q : ℝ) ≤ kSamplePairOscSizes i j := by
  have hsum : ∑ q, (kSamplePairOscSizes i q : ℝ) ≤ 4 * ((i : ℝ) + 1) := by
    simp only [Fin.sum_univ_three, kSamplePairOscSizes]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    split_ifs <;> push_cast <;> linarith
  have hge : ((i : ℝ) + 1) ≤ kSamplePairOscSizes i j := by
    fin_cases j <;> simp [kSamplePairOscSizes]
    split_ifs <;> linarith
  linarith

private theorem tendsto_kSamplePairOscSizes (j : Fin 3) :
    Tendsto (fun i => kSamplePairOscSizes i j) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_add_atTop_nat 1)
  fin_cases j <;> simp [kSamplePairOscSizes]
  split_ifs <;> omega

/-- The proportion of the first sample oscillates between `1/3` and `1/4`. -/
theorem kSamplePairOscSizes_ratio (i : ℕ) :
    (kSamplePairOscSizes i 0 : ℝ) / ∑ m, (kSamplePairOscSizes i m : ℝ) =
      if Even i then 1 / 3 else 1 / 4 := by
  have h : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  simp only [kSamplePairOscSizes, Fin.sum_univ_three]
  split_ifs <;> simp <;> field_simp <;> ring

/-- **A fully concrete instance of the supremum test without convergent proportions**: three
samples of sizes `i + 1`, `i + 1` or `2(i + 1)` (as `i` is even or odd) and `i + 1` from the
two-point law `½(δ₀ + δ₁)`, so that `n₀/N` alternates between `1/3` and `1/4`
(`kSamplePairOscSizes_ratio`), the Kolmogorov–Smirnov class of rational half-line indicators,
and `α ∈ (0, 1)`: the bootstrap test based on `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` has
asymptotic level exactly `α`. -/
theorem kSamplePairBootTest_norm_twoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (Measure.pi fun _ : Fin 3 =>
        canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
      {ω | kSamplePairBootCritVal ratHalfLineClass_le_one
          (kSamplePool (kSamplePairOscSizes i) ω) (kSamplePairOscSizes i) (‖·‖) α <
        ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
          (kSamplePairOscSizes i) ω‖}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pair
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1))
  exact kSamplePairBootTest_norm_of_l2Bracketing (k := 1) hpm (memLp_const 1)
    ratHalfLineClass_le_one hJ _ tendsto_kSamplePairOscSizes (c := 1 / 4) (by norm_num)
    (fun j => Eventually.of_forall fun i => kSamplePairOscSizes_ge i j)
    (mem_range_self 1) variance_indicator_Ici_one_twoPoint_pos hα0 hα1

/-- **Non-vacuity of the conditional convergence for the sum statistic**: three samples of sizes
`(j + 1)(i + 1)` from any law `P` on `ℝ` and the class of rational half-line indicators (so
`rⱼ = (j + 1)/6`): the statistic `∑_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` converges weakly to
`L = ν ∘ kSamplePairSumNorm⁻¹` and the conditional law of its bootstrap version converges to `L`
in outer probability. -/
theorem condWeakConvOuterProb_kSamplePairBootLaw_sum_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairSumNorm (kSamplePairProc
          (isPointwiseCenteredBounded_ratHalfLineClass P)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)) atTop
        (ν.map kSamplePairSumNorm) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairBootLaw ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) kSamplePairSumNorm) atTop
        (ν.map kSamplePairSumNorm) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pair P
  obtain ⟨ν, hν, -, -, -, hw, hcond, -⟩ := kSamplePairBootTest_of_l2Bracketing (k := 2) hpm
    (memLp_const 1) ratHalfLineClass_le_one hJ (isPointwiseCenteredBounded_ratHalfLineClass P)
    (fun j => tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)) (c := 1 / 6) (by norm_num)
    (fun j => Eventually.of_forall fun i => kSamplePairSizes_ge i j)
    (r := fun j => ((j : ℕ) + 1 : ℝ) / 6) (fun j => tendsto_kSamplePairSizes_ratio j)
    continuous_kSamplePairSumNorm
  exact ⟨ν, hν, hw, hcond⟩

/-- **The null limit of Problem 3.8.3 depends on the proportions, concretely.** Let `P` be a law
on `ℝ` under which some half-line indicator `1{x ≥ q}` has positive variance (e.g. the two-point
law, `variance_indicator_Ici_one_twoPoint_pos`). For three samples and the class of rational
half-line indicators, the pairwise array converges weakly to `ν` for sizes `(j + 1)(i + 1)`
(`r = (1/6, 1/3, 1/2)`) and to `ν'` for equal sizes `i + 1` (`r' = (1/3, 1/3, 1/3)`), and
`ν ≠ ν'`: the entry `(0, 1, 1{x ≥ q})` has variance `(1/2) Var` under `ν` and `(2/3) Var` under
`ν'`. -/
theorem ne_kSamplePairLimit_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) :
    ∃ ν ν' : Measure (LInf (Fin 3 × Fin 3 × ratHalfLineClass)),
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass P)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) atTop ν ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass P)
          (fun _ : Fin 3 => i + 1) ω) atTop ν' ∧
      ν ≠ ν' := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pair P
  obtain ⟨ν, -, -, hmν, hw, -⟩ := kSamplePairBootTest_of_l2Bracketing (k := 2) hpm
    (memLp_const 1) ratHalfLineClass_le_one hJ (isPointwiseCenteredBounded_ratHalfLineClass P)
    (fun j => tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)) (c := 1 / 6) (by norm_num)
    (fun j => Eventually.of_forall fun i => kSamplePairSizes_ge i j)
    (r := fun j => ((j : ℕ) + 1 : ℝ) / 6) (fun j => tendsto_kSamplePairSizes_ratio j)
    continuous_norm
  obtain ⟨ν', -, -, hmν', hw', -⟩ := kSamplePairBootTest_of_l2Bracketing (k := 2) hpm
    (memLp_const 1) ratHalfLineClass_le_one hJ (isPointwiseCenteredBounded_ratHalfLineClass P)
    (n := fun i _ => i + 1) (fun _ => tendsto_add_atTop_nat 1) (c := 1 / 3) (by norm_num)
    (fun j => Eventually.of_forall fun i => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith)
    (r := fun _ => 1 / 3) (fun j => tendsto_const_nhds.congr fun i => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      field_simp
      norm_num)
    continuous_norm
  refine ⟨ν, ν', hw, hw', ?_⟩
  have hf : (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) ∈ ratHalfLineClass := mem_range_self q
  have hf' : 0 < (covMatrix P fun x => WithLp.toLp 2 fun _ : Fin 1 =>
      (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) x) 0 0 := by
    simp only [covMatrix, Matrix.of_apply]
    rw [show (fun ω : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 =>
        (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) ω) : EuclideanSpace ℝ (Fin 1)) 0) =
      (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) from rfl,
      covariance_self (hpm.1 _ hf).aemeasurable]
    exact hq
  refine ne_of_map_coordVec_kSamplePair
    (S := fun d (φ : Fin d → ratHalfLineClass) =>
      covMatrix P fun x => WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x)
    (fun d φ => posSemidef_covMatrix_pair hpm (memLp_const 1) ratHalfLineClass_le_one φ)
    (fun j => by positivity) (fun _ => by norm_num) hmν hmν' (i := 0) (j := 1) (by decide)
    (f := ⟨_, hf⟩) (by exact hf') ?_
  norm_num

end Examples

end EmpiricalProcess
