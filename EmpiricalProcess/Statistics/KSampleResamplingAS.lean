/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleAlternativesCriticalValues

/-!
# Almost sure resampling limits for a pool of `K` samples with different laws

van der Vaart and Wellner (2023), §3.8: Theorems 3.8.2 (p. 508) and 3.8.7 (p. 511), the almost
sure forms of Theorems 3.8.1 and 3.8.6, stated in the book for two samples, extended to a pool
of `K` independent i.i.d. samples with different laws `P₀, …, P_{K−1}`, and the almost sure
convergence of the bootstrap critical values of the tests of Problems 3.8.2–3.8.3 (p. 512).

Let `X_{j,0}, X_{j,1}, …` be i.i.d. with law `Pⱼ` for each `j < K`, let the pooled sample of
size `N = ∑ⱼ nⱼ` list the first `nⱼ` observations of every sample (`kSamplePool`), let
`nⱼ/N → rⱼ` and `H = ∑ⱼ rⱼ Pⱼ` (`kSampleMix`).

## Main results

* `exists_ae_limsup_resampleSupMean_kSamplePool_le`: **conditional asymptotic equicontinuity
  of the bootstrap of the pooled sample almost surely**: the bootstrap mean
  `E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ}` has, almost surely, `limsup ≤ C ε` for a suitable `δ`, by
  the finite-sample bound `resampleSupMean_kSamplePool_le_weighted` and the almost sure
  subsample Rademacher bounds for each sample separately
  (`exists_ae_eventually_iSup_permRadAvg_le`, Hewitt–Savage and Corollary 2.9.9).
* `ae_tendsto_dBL_poolBootLawLInf_kSamplePool`, `ae_tendsto_dBL_permLawLInf_kSamplePool`:
  **Theorems 3.8.7 and 3.8.2 for `K` samples with different laws**, given the limit law;
  `exists_ae_tendsto_dBL_poolBootLawLInf_kSamplePool_of_donsker` and
  `exists_ae_tendsto_dBL_permLawLInf_kSamplePool_of_donsker` construct the limits (the
  `H`-Brownian bridge, resp. `√(1 − κ)` times it) from the Donsker properties under every `Pⱼ`.
* `exists_ae_tendsto_kSampleBootCritVal_of_donsker`: the bootstrap critical values of the
  `(k + 1)`-sample test of Problem 3.8.2 converge **almost surely** to the upper `α`-quantile of
  `‖∑_{j=1}^{k} 𝔾_{H,j}²‖_𝓕`, under the null hypothesis and under fixed alternatives alike.
* `exists_ae_tendsto_kSamplePairBootCritVal_of_donsker`: the same for the bootstrap critical
  values of any continuous statistic of the pairwise array of Problem 3.8.3.
* `exists_ae_tendsto_kSamplePairBootCritVal_norm_of_donsker`: for the supremum pairwise
  statistic, `c_α > 0`, the crossing at `c_α` is strict, and the bootstrap critical values
  converge to `c_α` almost surely.
* Non-vacuity with three samples from the three different two-point laws `½(δⱼ + δ_{j+1})`:
  `ae_tendsto_kSampleBootCritVal_shiftedTwoPoint_three` (sizes `i, i, i`),
  `ae_tendsto_dBL_permLawLInf_shiftedTwoPoint_three` (sizes `i, 2i, 3i`, subsample size `3i`)
  and `ae_tendsto_kSamplePairBootCritVal_shiftedTwoPoint_three` (sizes `i, 2i, 3i`).

## Relation to the book

* The book's Theorems 3.8.2 and 3.8.7 treat two samples, `k = m` and `λ ∈ (0, 1)`, and assume,
  besides the Donsker property, an envelope square integrable under both laws. Here any number
  of samples is allowed, with resample size `k ≥ c N` (`c > 0`) for the bootstrap and
  subsample size `c N ≤ k ≤ N`, `k/N → κ`, for the permutation; the class conditions are the
  library's (pointwise measurability, an envelope in every `L₂(Pⱼ)`, the `L₂` Donsker property
  under every `Pⱼ`), and the filter is countably generated. No independence between the samples
  is used for the resampling limits.
* The continuity semimetric of the limit is `∑ⱼ ‖f − g‖_{Pⱼ,2}`.

## Not formalized

* Almost sure convergence of the permutation critical values: the library's almost sure
  permutation theorems for the statistics also need almost sure forms of the moment and
  Lindeberg conditions of the pooled sample, which are not derived here.
* Some `rⱼ = 0` in the critical-value theorems.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### Almost sure limits for a pool of samples -/

section PoolAS

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ} {X : Fin K → ℕ → Ω → 𝒳}

/-- **Almost sure marginal convergence of the resampling laws of a pool of `K` samples**, at
finitely many members `φ₁, …, φ_d ∈ 𝓕` with `φᵢ ∈ L₂(Pⱼ)` for every `j`: the one-sample bootstrap
law converges to `N(0, Cov_H)`, and the permutation law with `k ≤ N`, `k/N → κ` to
`N(0, (1 − κ) Cov_H)`, `H = ∑ⱼ rⱼ Pⱼ`. -/
private theorem ae_tendsto_dBL_map_coordVec_kSamplePool_as [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ}
    (φ : Fin d → 𝓕) (hφm : ∀ i, Measurable (φ i : 𝒳 → ℝ))
    (hφ2 : ∀ j i, MemLp (φ i : 𝒳 → ℝ) 2 (μ.map (X j 0))) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin K → ℕ} {k : ι → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL ((poolBootLawLInf hG
        (kSamplePool (n i) fun j s => X j s ω) (k i)).map (coordVec φ))
        (multivariateGaussian 0 (covMatrix (kSampleMix r fun j => μ.map (X j 0))
          fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x))) l (𝓝 0) ∧
      ∀ (hkN : ∀ i, k i ≤ ∑ q, n i q) (κ : ℝ),
        Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ) →
        Tendsto (fun i => dBL ((permLawLInf hG (kSamplePool (n i) fun j s => X j s ω)
          (hkN i)).map (coordVec φ)) (multivariateGaussian 0
            ((1 - κ) • covMatrix (kSampleMix r fun j => μ.map (X j 0))
              fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x))) l (𝓝 0) := by
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x
    with hψ_def
  have hψ : Measurable ψ := measurable_toLp_coord φ hφm
  have hY2 : ∀ j, MemLp (fun ω => ψ (X j 0 ω)) 2 μ := fun j =>
    MemLp.of_eval_piLp fun i => (memLp_map_measure_iff (hφm i).aestronglyMeasurable
      (hX j 0).aemeasurable).1 (hφ2 j i)
  have hcov : covMatrix (kSampleMix r fun j => μ.map fun ω => ψ (X j 0 ω)) id =
      covMatrix (kSampleMix r fun j => μ.map (X j 0)) ψ := by
    rw [show (fun j => μ.map fun ω => ψ (X j 0 ω)) = fun j => (μ.map (X j 0)).map ψ from
      funext fun j => (Measure.map_map hψ (hX j 0)).symm]
    exact covMatrix_kSampleMix_map r _ hψ
  filter_upwards [ae_tendsto_dBL_resampleMeanLaw_and_permMeanLaw_kSamplePool
    (fun j i ω => ψ (X j i ω)) (fun j => (hXind j).comp (fun _ => ψ) fun _ => hψ)
    (fun j i => (hXid j i).comp hψ) hY2 hn hr hc hkc] with ω hω
  rw [hcov] at hω
  refine ⟨hω.1.congr fun i => ?_, fun hkN κ hκ => (hω.2 hkN κ hκ).congr fun i => ?_⟩
  · rw [map_coordVec_poolBootLawLInf]
    rfl
  · rw [map_coordVec_permLawLInf]
    rfl

omit [IsProbabilityMeasure μ] in
/-- Differences of members of `𝓕` close in `∑ⱼ ‖·‖_{Pⱼ,2}` lie in every `𝓕_{Pⱼ,δ}`. -/
private theorem sub_mem_iInter_pairDiff_as (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {δ : ℝ}
    (s t : 𝓕) (hst : ∑ j, l2Dist (μ.map (X j 0)) 𝓕 s t < δ) :
    ((s : 𝒳 → ℝ) - t) ∈ ⋂ j, pairDiff 𝓕 (μ.map (X j 0)) δ := by
  have hρj : ∀ j a b, l2Dist (μ.map (X j 0)) 𝓕 a b ≤ ∑ q, l2Dist (μ.map (X q 0)) 𝓕 a b :=
    fun j a b => Finset.single_le_sum (f := fun q => l2Dist (μ.map (X q 0)) 𝓕 a b)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  exact Set.mem_iInter.2 fun j => sub_mem_pairDiff_of_l2Dist_le hpm.1 (hGP j) hG (hρj j) s t hst

/-- **Conditional asymptotic equicontinuity of the bootstrap of a pool of `K` samples almost
surely** (the oscillation step of Theorem 3.8.7 of van der Vaart and Wellner (2023), p. 511, for
`K` samples with different laws). Let `X_{j,0}, X_{j,1}, …` be i.i.d. with law `Pⱼ` for each
`j < K`, `𝓕` pointwise measurable with an envelope `G ∈ L₂(Pⱼ)` for every `j`, and suppose the
Rademacher asymptotic equicontinuity in mean holds for every `Pⱼ` (`hrad`). Let every `nⱼ → ∞`
along any filter and `k ≥ c N`, `c > 0`. Then for every `ε > 0` there is `δ > 0` such that,
almost surely, `limsup E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ} ≤ (1 + 20 K (3 (1/c + 1))^{1/4}) ε`, where
`𝓕_δ` is the set of differences `f − g` of members of `𝓕` with `‖f − g‖_{Pⱼ,2} < δ` for every
`j`. The constants are the library's own. -/
theorem exists_ae_limsup_resampleSupMean_kSamplePool_le [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ j, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K' ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X j 0)) δ) (fun i : Fin K' => X j i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {n : ι → Fin K → ℕ} {k : ι → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ ω ∂μ, limsup (fun i => resampleSupMean (⋂ j, pairDiff 𝓕 (μ.map (X j 0)) δ)
      (kSamplePool (n i) fun j t => X j t ω) (k i)) l ≤
        ENNReal.ofReal ((1 + 20 * K * √√(3 * (1 / c + 1))) * ε) := by
  choose δs hδs ns hns Cs hCs haes using fun j =>
    exists_ae_eventually_iSup_permRadAvg_le (hX j) (hXind j) (hXid j) hpm (hGP j) hG (hrad j) hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Finset.univ.inf' Finset.univ_nonempty δs := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ, Finset.lt_inf'_iff]; exact fun j _ => hδs j
  have hδle : ∀ j, δ ≤ δs j := fun j => hδ ▸ Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = (∑ j, ns j) + 1 := ⟨_, rfl⟩
  have hnsn₀ : ∀ j, ns j ≤ n₀ := fun j => by
    have := Finset.single_le_sum (fun q _ => Nat.zero_le (ns q)) (Finset.mem_univ j)
    omega
  have h1 : 1 ≤ n₀ := by omega
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 4 * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  refine ⟨δ, hδ0, ?_⟩
  have hN : Tendsto (fun i => ∑ q, n i q) l atTop :=
    tendsto_atTop_mono (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0)) (hn 0)
  have hkR : Tendsto (fun i => (k i : ℝ)) l atTop := by
    have h1 : Tendsto (fun i => c * ((∑ q, n i q : ℕ) : ℝ)) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hkc] with i hi
    simpa using hi
  have hk : Tendsto k l atTop := tendsto_natCast_atTop_iff.1 hkR
  have hCs' : ∑ j, Cs j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hCs j
  have hlimE : Tendsto (fun i => resampleConst (k i) (∑ q, n i q) *
      ((n₀ - 1 : ℝ≥0∞) * ∑ j, Cs j)) l (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := (n₀ - 1 : ℝ≥0∞) * ∑ j, Cs j)
      (tendsto_resampleConst hk hN) (Or.inr (ENNReal.mul_ne_top
        (ENNReal.sub_ne_top (ENNReal.natCast_ne_top n₀)) hCs'))
    simpa using this
  filter_upwards [ae_all_iff.2 haes] with ω hω
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_all.2 fun j => (hn j).eventually (hω j),
    eventually_all.2 fun j => (hn j).eventually_ge_atTop n₀, hkc, hk.eventually_gt_atTop 0,
    hlimE.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hXi hni hki hk0 hEi
  have hNi : 0 < ∑ q, n i q := lt_of_lt_of_le (by have := hni 0; omega)
    (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0))
  have hsub : ∀ j, (⋂ q, pairDiff 𝓕 (μ.map (X q 0)) δ) ⊆ pairDiff 𝓕 (μ.map (X j 0)) (δs j) :=
    fun j => (Set.iInter_subset (fun q => pairDiff 𝓕 (μ.map (X q 0)) δ) j).trans
      (pairDiff_mono (hδle j))
  have hws : ∀ j, ∑ K' ∈ Finset.Icc n₀ (n i j),
      resampleBlockWeight (k i) (kSampleBlock (n i) j) K' ≤ ENNReal.ofReal Cw := by
    intro j
    rw [hCw]
    exact sum_resampleBlockWeight_le_of_le (kSampleBlock_injective _ _)
      (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)) hNi hk0
      h1 hc (by push_cast; linarith)
  set rc := resampleConst (k i) (∑ q, n i q) with hrc
  calc _ ≤ _ := resampleSupMean_kSamplePool_le_weighted (n i) (fun j t => X j t ω) h1 hni (k i)
    _ ≤ ∑ j, (rc * ((n₀ - 1 : ℝ≥0∞) * Cs j) +
          ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε)) := by
        refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
        · exact mul_le_mul_right (mul_le_mul_right
            ((envAvg_mono_set (hsub j) _).trans (hXi j).2) _) _
        · refine (Finset.sum_le_sum fun K' hK' => mul_le_mul_right
            ((permRadAvg_mono_set (hsub j) _ _).trans
              ((le_iSup₂_of_le K' ?_ le_rfl).trans (hXi j).1)) _).trans ?_
          · have hK'' := Finset.mem_Icc.1 hK'
            exact Finset.mem_Icc.2 ⟨(hnsn₀ j).trans hK''.1, hK''.2⟩
          · rw [← Finset.sum_mul]
            exact mul_le_mul_left (hws j) _
    _ = rc * ((n₀ - 1 : ℝ≥0∞) * ∑ j, Cs j) +
          (K : ℝ≥0∞) * (ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        simp
    _ ≤ ENNReal.ofReal ε + (K : ℝ≥0∞) * (ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε)) :=
        add_le_add hEi le_rfl
    _ = ENNReal.ofReal ((1 + 20 * K * √√(3 * (1 / c + 1))) * ε) := by
        rw [← ENNReal.ofReal_mul hCw0, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hε.le (by positivity)]
        congr 1
        rw [hCw]
        ring

/-- **Conditional asymptotic equicontinuity of the bootstrap and permutation processes of a
pool of `K` samples almost surely**: under the hypotheses of
`exists_ae_limsup_resampleSupMean_kSamplePool_le`, with `ρ = ∑ⱼ ‖· − ·‖_{Pⱼ,2}`, almost surely,
for every `ε > 0` there is `δ > 0` with `limsup ∫ min(2, osc_δ) dL ≤ ε` for the conditional law
`L` of the bootstrap process `√k(ℙ̂_{k,N} − ℍ_N)` and, when `k ≤ N`, of the permutation process
`√k(ℙ̃_{k,N} − ℍ_N)` (Hoeffding's comparison, Proposition A.1.10). -/
theorem ae_limsup_lintegral_osc_kSamplePool_le [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ j, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K' ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X j 0)) δ) (fun i : Fin K' => X j i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {n : ι → Fin K → ℕ} {k : ι → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ δ > 0, limsup (fun i => ∫⁻ z,
      ENNReal.ofReal (min 2 (oscSup (fun a b => ∑ j, l2Dist (μ.map (X j 0)) 𝓕 a b) δ z))
        ∂(poolBootLawLInf hG (kSamplePool (n i) fun j t => X j t ω) (k i))) l ≤
          ENNReal.ofReal ε ∧
      ∀ hkN : ∀ i, k i ≤ ∑ q, n i q, limsup (fun i => ∫⁻ z,
        ENNReal.ofReal (min 2 (oscSup (fun a b => ∑ j, l2Dist (μ.map (X j 0)) 𝓕 a b) δ z))
          ∂(permLawLInf hG (kSamplePool (n i) fun j t => X j t ω) (hkN i))) l ≤
            ENNReal.ofReal ε := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + 20 * K * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  choose δ hδ hae using fun m : ℕ => exists_ae_limsup_resampleSupMean_kSamplePool_le hX hXind
    hXid hpm hGP hG hrad hn hc hkc (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 hae] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / B by positivity)
  refine ⟨δ m, hδ m, ?_⟩
  have hρ : ∀ s t : 𝓕, ∑ j, l2Dist (μ.map (X j 0)) 𝓕 s t < δ m →
      ((s : 𝒳 → ℝ) - t) ∈ ⋂ j, pairDiff 𝓕 (μ.map (X j 0)) (δ m) :=
    fun s t hst => sub_mem_iInter_pairDiff_as hpm hGP hG s t hst
  have hle : ENNReal.ofReal ((1 + 20 * K * √√(3 * (1 / c + 1))) * (1 / ((m : ℝ) + 1))) ≤
      ENNReal.ofReal ε := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hB]
    have := (lt_div_iff₀ hB0).1 hm
    linarith [mul_comm B (1 / ((m : ℝ) + 1))]
  refine ⟨(limsup_le_limsup (Eventually.of_forall fun i =>
    lintegral_osc_poolBootLawLInf_le hG hρ _ _)).trans ((hω m).trans hle), fun hkN => ?_⟩
  exact (limsup_le_limsup (Eventually.of_forall fun i =>
    lintegral_osc_permLawLInf_le_resampleSupMean hG hρ _ (hkN i))).trans ((hω m).trans hle)


omit [IsProbabilityMeasure μ] in
/-- A countable subset of `𝓕` carrying finite `∑ⱼ ‖·‖_{Pⱼ,2}`-nets of every radius. -/
private theorem exists_countable_sum_l2Dist_net_as
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε) :
    ∃ D : Set 𝓕, D.Countable ∧ ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ a, φ a ∈ D) ∧
      ∀ t, ∃ a, ∑ j, l2Dist (μ.map (X j 0)) 𝓕 t (φ a) < δ := by
  choose d φ hφ using fun m : ℕ =>
    exists_finite_sum_l2Dist_net hnet (δ := 1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⋃ m, Set.range (φ m), Set.countable_iUnion fun m => Set.countable_range _,
    fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨d m, φ m, fun a => Set.mem_iUnion.2 ⟨m, a, rfl⟩,
    fun t => (hφ m t).imp fun a h => h.trans hm⟩

/-- **Theorem 3.8.7 for a pool of `K` samples with different laws** (van der Vaart and Wellner
(2023), p. 511, for `K` samples). Let `X_{j,0}, X_{j,1}, …` be i.i.d. with law `Pⱼ` for each
`j < K`, let `𝓕` be pointwise measurable with an envelope `G ∈ L₂(Pⱼ)`, finite `L₂(Pⱼ)`-nets
(`hnet`) and the Rademacher equicontinuity in mean (`hrad`) under every `Pⱼ`, let every
`nⱼ → ∞` with `nⱼ/N → rⱼ` along a countably generated filter, and let the resample sizes
satisfy `k ≥ c N`, `c > 0`. Let `ν` be a Borel probability law on `ℓ^∞(𝓕)` with the marginals
`N(0, Cov_H)` of the `H`-Brownian bridge, `H = ∑ⱼ rⱼ Pⱼ`, almost all of whose paths are
uniformly continuous for `∑ⱼ ‖f − g‖_{Pⱼ,2}`. Then, for almost every sequence of observations,
the conditional law of the bootstrap process `√k(ℙ̂_{k,N} − ℍ_N)` of the pooled sample
converges to `ν` in the bounded Lipschitz distance. -/
theorem ae_tendsto_dBL_poolBootLawLInf_kSamplePool [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε)
    (hrad : ∀ j, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K' ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X j 0)) δ) (fun i : Fin K' => X j i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    {k : ι → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, ∑ j, l2Dist (μ.map (X j 0)) 𝓕 a b < δ →
      |z a - z b| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (kSampleMix r fun j => μ.map (X j 0))
        fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (k i)) ν) l (𝓝 0) := by
  have hf2 : ∀ j, ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X j 0)) := fun j f hf =>
    memLp_two_of_envelope hpm (hGP j) hG hf
  obtain ⟨D, hD, hnetD⟩ := exists_countable_sum_l2Dist_net_as hnet
  have : Countable D := hD.to_subtype
  have hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → D), Tendsto (fun i => dBL ((poolBootLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (k i)).map (coordVec fun a => (φ a : 𝓕)))
        (ν.map (coordVec fun a => (φ a : 𝓕)))) l (𝓝 0) := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun φ => ?_
    filter_upwards [ae_tendsto_dBL_map_coordVec_kSamplePool_as hX hXind hXid hG
      (fun a => (φ a : 𝓕)) (fun a => hpm.1 _ (φ a : 𝓕).2)
      (fun j a => hf2 j _ (φ a : 𝓕).2) hn hr hc hkc] with ω hω
    rw [hνm]
    exact hω.1
  filter_upwards [hmarg, ae_limsup_lintegral_osc_kSamplePool_le hX hXind hXid hpm hGP hG hrad
    hn hc hkc] with ω h1 h2
  refine tendsto_dBL_of_marginals_of_osc_of_eventually ?_ hnetD hνc
    (fun d φ hφ => h1 d fun a => ⟨φ a, hφ a⟩) fun ε hε => ?_
  · filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    have : Nonempty (Fin (k i) → Fin (∑ q, n i q)) := ⟨fun _ => ⟨0, lt_of_lt_of_le hi
      (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0))⟩⟩
    infer_instance
  · obtain ⟨δ, hδ, h, -⟩ := h2 ε hε
    exact ⟨δ, hδ, h⟩

/-- **Theorem 3.8.2 for a pool of `K` samples with different laws** (van der Vaart and Wellner
(2023), p. 508, for `K` samples): under the hypotheses of
`ae_tendsto_dBL_poolBootLawLInf_kSamplePool`, for subsample sizes `c N ≤ k ≤ N` with
`k/N → κ`, and a Borel probability law `ν` with the marginals `N(0, (1 − κ) Cov_H)` of
`√(1 − κ) 𝔾_H` almost all of whose paths are uniformly continuous for `∑ⱼ ‖f − g‖_{Pⱼ,2}`, the
conditional law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` of the pooled sample converges
to `ν` in the bounded Lipschitz distance for almost every sequence of observations. -/
theorem ae_tendsto_dBL_permLawLInf_kSamplePool [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε)
    (hrad : ∀ j, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K' ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X j 0)) δ) (fun i : Fin K' => X j i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    {k : ι → ℕ} (hkN : ∀ i, k i ≤ ∑ q, n i q) (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    {r : Fin K → ℝ} (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {c : ℝ} (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, ∑ j, l2Dist (μ.map (X j 0)) 𝓕 a b < δ →
      |z a - z b| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((1 - κ) • covMatrix (kSampleMix r fun j => μ.map (X j 0))
        fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (hkN i)) ν) l (𝓝 0) := by
  have hf2 : ∀ j, ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X j 0)) := fun j f hf =>
    memLp_two_of_envelope hpm (hGP j) hG hf
  obtain ⟨D, hD, hnetD⟩ := exists_countable_sum_l2Dist_net_as hnet
  have : Countable D := hD.to_subtype
  have hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → D), Tendsto (fun i => dBL ((permLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (hkN i)).map (coordVec fun a => (φ a : 𝓕)))
        (ν.map (coordVec fun a => (φ a : 𝓕)))) l (𝓝 0) := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun φ => ?_
    filter_upwards [ae_tendsto_dBL_map_coordVec_kSamplePool_as hX hXind hXid hG
      (fun a => (φ a : 𝓕)) (fun a => hpm.1 _ (φ a : 𝓕).2)
      (fun j a => hf2 j _ (φ a : 𝓕).2) hn hr hc hkc] with ω hω
    rw [hνm]
    exact hω.2 hkN κ hκ
  filter_upwards [hmarg, ae_limsup_lintegral_osc_kSamplePool_le hX hXind hXid hpm hGP hG hrad
    hn hc hkc] with ω h1 h2
  refine tendsto_dBL_of_marginals_of_osc_of_eventually
    (Eventually.of_forall fun _ => inferInstance) hnetD hνc
    (fun d φ hφ => h1 d fun a => ⟨φ a, hφ a⟩) fun ε hε => ?_
  obtain ⟨δ, hδ, -, h⟩ := h2 ε hε
  exact ⟨δ, hδ, h hkN⟩

/-- **Theorem 3.8.7 for `K` samples with different laws, with the limit constructed** (van der
Vaart and Wellner (2023), p. 511, for `K` samples): under the library's `L₂` Donsker conditions
under every `Pⱼ` (finite `L₂(Pⱼ)`-nets and asymptotic `L₂(Pⱼ)`-equicontinuity of the empirical
process of the `j`th sample), with pointwise measurability, an envelope in every `L₂(Pⱼ)`, and
every `nⱼ → ∞` with `nⱼ/N → rⱼ` along a countably generated filter, there is a tight Borel law
`ν` on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)` of the `H`-Brownian bridge,
`H = ∑ⱼ rⱼ Pⱼ`, such that for every resample size `k ≥ c N` (`c > 0`) the conditional law of
the bootstrap process `√k(ℙ̂_{k,N} − ℍ_N)` of the pooled sample converges to `ν` in the bounded
Lipschitz distance for almost every sequence of observations. -/
theorem exists_ae_tendsto_dBL_poolBootLawLInf_kSamplePool_of_donsker [NeZero K] [Nonempty 𝓕]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε)
    (haec : ∀ j, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X j 0)) (f - g) (fun i : Fin m => X j i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r fun j => μ.map (X j 0))
          fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x)) ∧
      ∀ (k : ι → ℕ) (c : ℝ), 0 < c → (∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) →
        ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
          (kSamplePool (n i) fun j s => X j s ω) (k i)) ν) l (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  obtain ⟨ν, hνp, htν, hνc, hνm⟩ := exists_kSampleMix_bridge_of_donsker hX hXind hXid hpm hGP
    hG hnet haec hr0 hr1
  have := hνp
  refine ⟨ν, hνp, htν, hνm, fun k c hc hkc => ?_⟩
  exact ae_tendsto_dBL_poolBootLawLInf_kSamplePool hX hXind hXid hpm hGP hG hnet
    (fun j => exists_lintegral_radSupMean_pairDiff_le_of_donsker (hX j) (hXind j) (hXid j) hpm
      (hGP j) hG (haec j)) hn hr hc hkc hνc hνm

/-- **Theorem 3.8.2 for `K` samples with different laws, with the limit constructed** (van der
Vaart and Wellner (2023), p. 508, for `K` samples): under the hypotheses of
`exists_ae_tendsto_dBL_poolBootLawLInf_kSamplePool_of_donsker`, for subsample sizes
`c N ≤ k ≤ N` (`c > 0`) with `k/N → κ`, there is a tight Borel law `ν` on `ℓ^∞(𝓕)` with the
marginals `N(0, (1 − κ) Cov_H)` (the law of `√(1 − κ) 𝔾_H`, `H = ∑ⱼ rⱼ Pⱼ`) such that the
conditional law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` of the pooled sample converges
to `ν` in the bounded Lipschitz distance for almost every sequence of observations. -/
theorem exists_ae_tendsto_dBL_permLawLInf_kSamplePool_of_donsker [NeZero K] [Nonempty 𝓕]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε)
    (haec : ∀ j, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X j 0)) (f - g) (fun i : Fin m => X j i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    {k : ι → ℕ} (hkN : ∀ i, k i ≤ ∑ q, n i q) (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    {r : Fin K → ℝ} (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {c : ℝ} (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - κ) • covMatrix (kSampleMix r fun j => μ.map (X j 0))
          fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
        (kSamplePool (n i) fun j s => X j s ω) (hkN i)) ν) l (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have hκ1 : κ ≤ 1 := le_of_tendsto' hκ fun i => by
    rcases Nat.eq_zero_or_pos (∑ q, n i q) with h | h
    · simp [← Nat.cast_sum, h]
    · exact div_le_one_of_le₀ (by exact_mod_cast hkN i) (by positivity)
  have : ∀ j, IsProbabilityMeasure (μ.map (X j 0)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hX j 0).aemeasurable).2 inferInstance
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (kSampleMix r fun j => μ.map (X j 0)) := fun f hf =>
    memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG hf
  have := isProbabilityMeasure_kSampleMix hr0 hr1 fun j => μ.map (X j 0)
  obtain ⟨ν₀, hν₀p, htν₀, hνc₀, hνm₀⟩ := exists_kSampleMix_bridge_of_donsker hX hXind hXid hpm
    hGP hG hnet haec hr0 hr1
  have := hν₀p
  obtain ⟨ν, hνp, htν, hνc, hνm⟩ := exists_smul_of_isTight htν₀ hνc₀
    (fun k φ => posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2 _ (φ j).2)) hνm₀
    (√(1 - κ))
  have := hνp
  rw [Real.sq_sqrt (by linarith)] at hνm
  refine ⟨ν, hνp, htν, hνm, ?_⟩
  exact ae_tendsto_dBL_permLawLInf_kSamplePool hX hXind hXid hpm hGP hG hnet
    (fun j => exists_lintegral_radSupMean_pairDiff_le_of_donsker (hX j) (hXind j) (hXid j) hpm
      (hGP j) hG (haec j)) hkN hn hr hc hkc hκ hνc hνm

end PoolAS

/-! ### The pairwise limit from the law of one bridge -/

section PairLimit

variable {I : Type*} {k : ℕ}

/-- **The pairwise limit law from a tight Gaussian law**: if `ν_P` is a tight Borel law on
`ℓ^∞(I)` with centred normal marginals `N(0, S c)`, then for every weight vector `u` there is a
tight Borel law on `ℓ^∞(Fin k × Fin k × I)` whose marginal at `(iₐ, jₐ, tₐ)ₐ` is the law of
`(u(jₐ) Z_{iₐ}(a) − u(iₐ) Z_{jₐ}(a))ₐ` for i.i.d. `Zⱼ ∼ N(0, S (tₐ)ₐ)` (the law of
`kSamplePairMap u` of `k` i.i.d. copies of `𝔾 ∼ ν_P`). -/
private theorem exists_kSamplePairMap_limit_of_isTight_as [NeZero k] [Nonempty I]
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


end PairLimit

/-! ### Almost sure convergence of the bootstrap critical values under alternatives -/

section CritVal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ}

/-- The `j`th sample of `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)` is an i.i.d. sequence. -/
private theorem iIndepFun_eval_pi_canonLaw_as (P : Fin K → Measure 𝒳)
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
private theorem map_eval_pi_canonLaw_as (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (t : ℕ) :
    (Measure.pi fun q => canonLaw (P q)).map (fun ω : Fin K → ℕ → 𝒳 => ω j t) = P j := by
  rw [show (fun ω : Fin K → ℕ → 𝒳 => ω j t) = canonSample t ∘ Function.eval j from rfl,
    ← Measure.map_map (measurable_canonSample t) (measurable_pi_apply j),
    (measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq, map_canonSample]

/-- Events in the `j`th sample: outer probabilities are at most those under `Pⱼ^∞`. -/
private theorem measure_eval_preimage_le_as (P : Fin K → Measure 𝒳)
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

/-- **The bootstrap limits for `K` samples with different laws, almost surely**: on
`((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)`, the one-sample bootstrap processes of the pooled sample with resample
sizes `nⱼ` converge, for almost every sequence of observations, to the tight `H`-Brownian bridge
(marginals `N(0, Cov_H)`). -/
private theorem kSample_boot_limit_as [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      ∀ j, ∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
        dBL (poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) ν) l (𝓝 0) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : Fin K → ℕ → (Fin K → ℕ → 𝒳) → 𝒳 := fun j t ω => ω j t
  have hX : ∀ j t, Measurable (X j t) := fun j t =>
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hXind : ∀ j, iIndepFun (X j) μ := fun j => iIndepFun_eval_pi_canonLaw_as P j
  have hPX : ∀ j t, μ.map (X j t) = P j := fun j t => map_eval_pi_canonLaw_as P j t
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
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le_as P j {y | ∃ f ∈ 𝓕,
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
  have hPfun : (fun j => μ.map (X j 0)) = P := funext fun j => hPX j 0
  obtain ⟨ν, hνp, htν, hνm, hconv⟩ := exists_ae_tendsto_dBL_poolBootLawLInf_kSamplePool_of_donsker
    hX hXind hXid hpm hGP' hG hnet haec hn hr
  rw [hPfun] at hνm
  exact ⟨ν, hνp, htν, hνm, fun j => hconv (fun i => n i j) (r j / 2) (half_pos (hr0 j))
    (hkc j)⟩

/-- **The permutation limits for `K` samples with different laws, almost surely**: on
`((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)`, for subsample sizes `c N ≤ k ≤ N` with `k/N → κ`, the permutation process
of the pooled sample converges, for almost every sequence of observations, to a tight law with
the marginals `N(0, (1 − κ) Cov_H)`. -/
private theorem kSample_perm_limit_as [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ} {k : ι → ℕ}
    (hkN : ∀ i, k i ≤ ∑ q, n i q) (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    {r : Fin K → ℝ} (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {c : ℝ} (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - κ) • covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      ∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
        dBL (permLawLInf hG (kSamplePool (n i) ω) (hkN i)) ν) l (𝓝 0) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : Fin K → ℕ → (Fin K → ℕ → 𝒳) → 𝒳 := fun j t ω => ω j t
  have hX : ∀ j t, Measurable (X j t) := fun j t =>
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hXind : ∀ j, iIndepFun (X j) μ := fun j => iIndepFun_eval_pi_canonLaw_as P j
  have hPX : ∀ j t, μ.map (X j t) = P j := fun j t => map_eval_pi_canonLaw_as P j t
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
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le_as P j {y | ∃ f ∈ 𝓕,
      ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => canonSample t y)|}).trans hm⟩
  have hPfun : (fun j => μ.map (X j 0)) = P := funext fun j => hPX j 0
  obtain ⟨ν, hνp, htν, hνm, hconv⟩ := exists_ae_tendsto_dBL_permLawLInf_kSamplePool_of_donsker
    hX hXind hXid hpm hGP' hG hnet haec hkN hn hr hc hkc hκ
  rw [hPfun] at hνm
  exact ⟨ν, hνp, htν, hνm, hconv⟩

/-- **Almost sure convergence of the bootstrap critical values of the `(k + 1)`-sample test
under fixed alternatives** (Problem 3.8.2 of van der Vaart and Wellner (2023), p. 512, with
Theorem 3.8.7, p. 511). On `((𝒳^∞)^{k+1}, ⊗ⱼ Pⱼ^∞)` let `𝓕` be nonempty, pointwise measurable
and `Pⱼ`-Donsker (`IsDonskerL2`) for every `j`, with an envelope `G ∈ L₂(Pⱼ)` for every `j`, and
let every `nⱼ → ∞` with `nⱼ/N → rⱼ > 0` along a countably generated filter; let
`H = ∑ⱼ rⱼ Pⱼ`. Then there is a tight Borel law `ν` on `ℓ^∞(𝓕)` whose marginal at
`(f₁, …, f_d)` is the law of `∑_{j<k} Zⱼ²` for i.i.d. `Zⱼ ∼ N(0, (Cov_H(f_a, f_b))_{a,b})` (the
law of `∑_{j=1}^{k} 𝔾_{H,j}²` for i.i.d. `H`-Brownian bridges), such that, for almost every
sequence of observations, the conditional law of the bootstrap statistic `‖K̂‖_𝓕` converges to
`ν ∘ ‖·‖⁻¹` in the bounded Lipschitz distance and, for every `α ∈ (0, 1)`, the bootstrap
critical value `ĉ_α` converges to the upper `α`-quantile `c_α` of `ν ∘ ‖·‖⁻¹`, at which this
law crosses `α` strictly. Under the null hypothesis all `Pⱼ` coincide and `H = P`. -/
theorem exists_ae_tendsto_kSampleBootCritVal_of_donsker [Nonempty 𝓕] {k : ℕ}
    {P : Fin (k + 1) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix (kSampleMix r P) fun x =>
          WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)).map kSampleSqSum) ∧
      (∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
        dBL (kSampleBootLaw hG (kSamplePool (n i) ω) (n i)) (ν.map (‖·‖))) l (𝓝 0)) ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
        ∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
          kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l
          (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG (φ a).2)
  obtain ⟨νP, hνP, htP, hmP, hboot⟩ := kSample_boot_limit_as hD hpm hGP hG hn hr hr0
  have := hνP
  obtain ⟨ν, hν, htν, hmν⟩ := exists_kSampleSqSum_limit_of_isTight htP (S := S) hS hmP k
  have := hν
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, hmν, ae_tendsto_dBL_kSampleBootLaw hG htP hS hmP htν hmν
    (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hN hboot,
    fun α hα0 hα1 => ?_⟩
  have hc := isStrictUpperQuantile_map_norm_of_kSampleSqSum htP hS hmP htν hmν hα0 hα1
  exact ⟨hc, ae_tendsto_kSampleBootCritVal hG htP hS hmP htν hmν
    (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hN hboot hc⟩

/-- **Almost sure convergence of the bootstrap critical values of the pairwise statistics of
Problem 3.8.3 under fixed alternatives** (van der Vaart and Wellner (2023), p. 512, with
Theorem 3.8.7, p. 511). Under the hypotheses of `exists_ae_tendsto_kSampleBootCritVal_of_donsker`
with `K ≥ 1` samples, there is a tight Borel law `ν` on `ℓ^∞(Fin K × Fin K × 𝓕)` whose marginal
at `(iₐ, jₐ, fₐ)ₐ` is the law of `(√r_{jₐ} Z_{iₐ}(a) − √r_{iₐ} Z_{jₐ}(a))ₐ` for i.i.d.
`Zⱼ ∼ N(0, (Cov_H(f_a, f_b))_{a,b})`, `H = ∑ⱼ rⱼ Pⱼ` (the null limit of the pairwise array for
the pooled law `H`), such that for every continuous statistic `T` of the array, for almost every
sequence of observations, the conditional law of `T` of the bootstrap array converges to
`ν ∘ T⁻¹` in the bounded Lipschitz distance, and the bootstrap critical value `ĉ_α` converges
to every `c` at which `ν ∘ T⁻¹` crosses `α` strictly. -/
theorem exists_ae_tendsto_kSamplePairBootCritVal_of_donsker [NeZero K] [Nonempty 𝓕]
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
        (∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
          dBL (kSamplePairBootLaw hG (kSamplePool (n i) ω) (n i) T) (ν.map T)) l (𝓝 0)) ∧
        ∀ α c : ℝ, IsStrictUpperQuantile (ν.map T) α c →
          ∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
            kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α) l (𝓝 c) := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  obtain ⟨νP, hνP, htP, hmP, hboot⟩ := kSample_boot_limit_as hD hpm hGP hG hn hr hr0
  have := hνP
  obtain ⟨ν, hν, htν, hmν⟩ :=
    exists_kSamplePairMap_limit_of_isTight_as htP hmP (fun j => √(r j))
  have := hν
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, hmν, fun T hT => ⟨?_, fun α c hc => ?_⟩⟩
  · exact ae_tendsto_dBL_kSamplePairBootLaw hG htP hmP htν hmν hT
      (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hr hboot
  · exact ae_tendsto_kSamplePairBootCritVal hG htP hmP htν hmν hT
      (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hr hboot hc

/-- **The supremum pairwise test: almost sure convergence of the bootstrap critical values
under fixed alternatives** (Problem 3.8.3, p. 512, with the statistic
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`, at least two samples). Under the hypotheses of
`exists_ae_tendsto_kSamplePairBootCritVal_of_donsker` for `k + 2` samples, if some `f ∈ 𝓕` has
positive variance under `H = ∑ⱼ rⱼ Pⱼ`, then for every `α ∈ (0, 1)`, with `ν` the null limit of
the pairwise array for `H` and `c_α` the upper `α`-quantile of `‖·‖` under `ν`: `c_α > 0`, the
law of `‖·‖` under `ν` crosses `α` strictly at `c_α`, and the bootstrap critical value of the
supremum statistic converges to `c_α` for almost every sequence of observations. -/
theorem exists_ae_tendsto_kSamplePairBootCritVal_norm_of_donsker [Nonempty 𝓕] {k : ℕ}
    {P : Fin (k + 2) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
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
      ∀ᵐ ω ∂(Measure.pi fun q => canonLaw (P q)), Tendsto (fun i =>
        kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) (‖·‖) α) l
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  obtain ⟨ν, hν, htν, hmν, hall⟩ :=
    exists_ae_tendsto_kSamplePairBootCritVal_of_donsker hD hpm hGP hG hn hr hr0
  have := hν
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
  exact ⟨ν, hν, htν, hmν, hpos, hc, (hall _ continuous_norm).2 α _ hc⟩

end CritVal

/-! ### Non-vacuity: three samples from three different laws -/

section Examples

/-- The facts about the class of rational half-line indicators used below. -/
private theorem ratHalfLineClass_facts_as :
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

/-- **Non-vacuity of the almost sure convergence of the bootstrap critical values under
alternatives, with three samples from three different laws.** Three samples of equal sizes `i`
from `P₀ = ½(δ₀ + δ₁)`, `P₁ = ½(δ₁ + δ₂)`, `P₂ = ½(δ₂ + δ₃)`, the class of rational half-line
indicators (envelope `1`) and `α ∈ (0, 1)`: there is a tight law `ν` with the marginals of
`𝔾_{H,1}² + 𝔾_{H,2}²`, `H = ⅓(P₀ + P₁ + P₂)`, whose norm crosses `α` strictly at its upper
`α`-quantile `c_α > 0`, and the bootstrap critical values of the three-sample test converge to
`c_α` for almost every sequence of observations. -/
theorem ae_tendsto_kSampleBootCritVal_shiftedTwoPoint_three {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf ratHalfLineClass), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) =
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0
          (covMatrix (kSampleMix (fun _ : Fin 3 => (1 / 3 : ℝ)) shiftedTwoPointLaw) fun x =>
            WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x)).map kSampleSqSum) ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      ∀ᵐ ω ∂(Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q)), Tendsto (fun i =>
        kSampleBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 3 => i) ω)
          (fun _ : Fin 3 => i) α) atTop (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨hne, hpm, hD⟩ := ratHalfLineClass_facts_as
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
  obtain ⟨ν, hν, htν, hmν, -, hboot⟩ :=
    exists_ae_tendsto_kSampleBootCritVal_of_donsker (k := 2) (fun j => hD _) hpm hGP
      ratHalfLineClass_le_one hn hr hr0
  obtain ⟨ν', hν', htν', hmν', -, hpos, -⟩ :=
    tendstoOuterProb_kSampleCritVal_shiftedTwoPoint_three hα0 hα1
  have := hν
  have := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d φ => by
    rw [hmν, hmν']
  rw [heq] at hpos
  obtain ⟨hc, hb⟩ := hboot α hα0 hα1
  exact ⟨ν, hν, htν, hmν, hc, hpos, hb⟩

/-- The sizes `nⱼ = (j + 1) i`, `j < 3`, sum to `6 i`. -/
private theorem sum_sizes_nat_as (i : ℕ) : ∑ q : Fin 3, ((q : ℕ) + 1) * i = 6 * i := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private theorem sum_sizes_as (i : ℕ) :
    ∑ q : Fin 3, ((((q : ℕ) + 1) * i : ℕ) : ℝ) = 6 * (i : ℝ) := by
  rw [← Nat.cast_sum, sum_sizes_nat_as]
  push_cast
  ring

/-- The subsample size `3 i = n₀ + n₁` is at most the pooled size `6 i`. -/
private theorem three_mul_le_sum_sizes_as (i : ℕ) : 3 * i ≤ ∑ q : Fin 3, ((q : ℕ) + 1) * i := by
  rw [sum_sizes_nat_as]
  omega

private theorem tendsto_sizes_as (j : Fin 3) :
    Tendsto (fun i : ℕ => ((j : ℕ) + 1) * i) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) tendsto_id

/-- The proportions of the sizes `nⱼ = (j + 1) i`, `j < 3`, are `(j + 1)/6`. -/
private theorem tendsto_sizes_ratio_as (j : Fin 3) :
    Tendsto (fun i : ℕ => (((((j : ℕ) + 1) * i : ℕ) : ℝ)) /
      ∑ q : Fin 3, ((((q : ℕ) + 1) * i : ℕ) : ℝ)) atTop (𝓝 ((((j : ℕ) : ℝ) + 1) / 6)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have : (i : ℝ) ≠ 0 := by positivity
  rw [sum_sizes_as]
  push_cast
  field_simp

private theorem sizes_ratio_pos_as (j : Fin 3) : (0 : ℝ) < (((j : ℕ) : ℝ) + 1) / 6 := by
  positivity

/-- Under `H = ∑ⱼ ((j + 1)/6) ½(δⱼ + δ_{j+1})`, the indicator of `[2, ∞)` has variance
`2/9`. -/
private theorem variance_indicator_two_sizes_as :
    variance ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ))
      (kSampleMix (fun j : Fin 3 => (((j : ℕ) : ℝ) + 1) / 6) shiftedTwoPointLaw) = 2 / 9 := by
  obtain ⟨-, hpm, -⟩ := ratHalfLineClass_facts_as
  have hr1 : ∑ j : Fin 3, (((j : ℕ) : ℝ) + 1) / 6 = 1 := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have := isProbabilityMeasure_kSampleMix (fun j => (sizes_ratio_pos_as j).le) hr1
    shiftedTwoPointLaw
  set H := kSampleMix (fun j : Fin 3 => (((j : ℕ) : ℝ) + 1) / 6) shiftedTwoPointLaw with hH
  set t : ℝ → ℝ := (Ici ((2 : ℚ) : ℝ)).indicator fun _ => 1 with htdef
  have ht : t ∈ ratHalfLineClass := ⟨2, rfl⟩
  have hf2 : ∀ j : Fin 3, MemLp t 2 (shiftedTwoPointLaw j) := fun j =>
    memLp_two_of_envelope hpm (memLp_const 1) ratHalfLineClass_le_one ht
  have hfi : ∀ j, Integrable t (shiftedTwoPointLaw j) := fun j =>
    (hf2 j).integrable one_le_two
  have hff : t * t = t := by
    funext x
    simp only [htdef, Pi.mul_apply, indicator_apply]
    split_ifs <;> norm_num
  have hI : ∫ x, t x ∂H = 2 / 3 := by
    rw [hH, integral_kSampleMix (fun j => (sizes_ratio_pos_as j).le) hfi, Fin.sum_univ_three]
    simp only [smul_eq_mul, htdef, integral_indicator_Ici_shiftedTwoPointLaw, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    norm_num [indicator_apply]
  rw [← covariance_self (hpm.1 t ht).aemeasurable,
    covariance_eq_sub (memLp_kSampleMix hf2) (memLp_kSampleMix hf2), hff, hI]
  norm_num

/-- **Non-vacuity of Theorem 3.8.2 for `K` samples almost surely, with three samples from three
different laws of unequal sizes.** On `((ℝ^∞)³, ⊗ⱼ Pⱼ^∞)` with `Pⱼ = ½(δⱼ + δ_{j+1})`, samples
of sizes `nⱼ = (j + 1) i` (proportions `1/6, 1/3, 1/2`), subsample size `k = n₀ + n₁ = 3 i`
(`κ = 1/2`) and the class of rational half-line indicators (envelope `1`): there is a tight law
`ν` with the marginals `N(0, ½ Cov_H)`, `H = ∑ⱼ ((j + 1)/6) Pⱼ`, under which the indicator of
`[2, ∞)` has variance `2/9`, and the conditional law of the permutation process of the pooled
sample converges to `ν` in the bounded Lipschitz distance for almost every sequence of
observations. -/
theorem ae_tendsto_dBL_permLawLInf_shiftedTwoPoint_three :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf ratHalfLineClass), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 / 2 : ℝ) • covMatrix
          (kSampleMix (fun j : Fin 3 => (((j : ℕ) : ℝ) + 1) / 6) shiftedTwoPointLaw)
            fun x => WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x)) ∧
      variance ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ))
        (kSampleMix (fun j : Fin 3 => (((j : ℕ) : ℝ) + 1) / 6) shiftedTwoPointLaw) = 2 / 9 ∧
      ∀ᵐ ω ∂(Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q)), Tendsto (fun i =>
        dBL (permLawLInf ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * i) ω)
          (three_mul_le_sum_sizes_as i)) ν) atTop (𝓝 0) := by
  obtain ⟨hne, hpm, hD⟩ := ratHalfLineClass_facts_as
  have hkc : ∀ᶠ i in atTop, (1 / 2 : ℝ) * ∑ q : Fin 3, ((((q : ℕ) + 1) * i : ℕ) : ℝ) ≤
      ((3 * i : ℕ) : ℝ) := Eventually.of_forall fun i => by
    rw [sum_sizes_as]
    push_cast
    linarith
  have hκ : Tendsto (fun i : ℕ => ((3 * i : ℕ) : ℝ) /
      ∑ q : Fin 3, ((((q : ℕ) + 1) * i : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have : (i : ℝ) ≠ 0 := by positivity
    rw [sum_sizes_as]
    push_cast
    field_simp
    ring
  obtain ⟨ν, hν, htν, hνm, hae⟩ := kSample_perm_limit_as (P := shiftedTwoPointLaw)
    (fun j => hD _) hpm (fun _ => memLp_const 1) ratHalfLineClass_le_one
    three_mul_le_sum_sizes_as tendsto_sizes_as tendsto_sizes_ratio_as
    (by norm_num : (0 : ℝ) < 1 / 2) hkc hκ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hνm
  exact ⟨ν, hν, htν, hνm, variance_indicator_two_sizes_as, hae⟩

/-- **Non-vacuity of the almost sure convergence of the bootstrap critical values of the
supremum pairwise statistic under alternatives, with three samples from three different laws of
unequal sizes.** Samples of sizes `nⱼ = (j + 1) i` (proportions `1/6, 1/3, 1/2`, so the
weights `√rⱼ` of the pairwise limit differ) from `Pⱼ = ½(δⱼ + δ_{j+1})`, the class of rational
half-line indicators and `α ∈ (0, 1)`: with `H = ∑ⱼ ((j + 1)/6) Pⱼ` (under which `1{x ≥ 2}` has
variance `2/9`), the null limit `ν` of the pairwise array for `H` has a positive upper
`α`-quantile `c_α` of its norm, crossed strictly, and the bootstrap critical values of
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` converge to `c_α` for almost every sequence of
observations. -/
theorem ae_tendsto_kSamplePairBootCritVal_shiftedTwoPoint_three {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (c : Fin d → Fin 3 × Fin 3 × ratHalfLineClass), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin 3 => multivariateGaussian 0
          (covMatrix (kSampleMix (fun j : Fin 3 => (((j : ℕ) : ℝ) + 1) / 6) shiftedTwoPointLaw)
            fun x => WithLp.toLp 2 fun a => ((c a).2.2 : ℝ → ℝ) x)).map
          (kSamplePairVec (fun j : Fin 3 => √((((j : ℕ) : ℝ) + 1) / 6)) (fun a => (c a).1)
            (fun a => (c a).2.1))) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      ∀ᵐ ω ∂(Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q)), Tendsto (fun i =>
        kSamplePairBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * i) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * i) (‖·‖) α) atTop
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨hne, hpm, hD⟩ := ratHalfLineClass_facts_as
  have hGP : ∀ j : Fin 3, MemLp (fun _ : ℝ => (1 : ℝ)) 2 (shiftedTwoPointLaw j) :=
    fun _ => memLp_const 1
  exact exists_ae_tendsto_kSamplePairBootCritVal_norm_of_donsker (k := 1) (fun j => hD _) hpm
    hGP ratHalfLineClass_le_one tendsto_sizes_as tendsto_sizes_ratio_as sizes_ratio_pos_as
    (f := (Ici ((2 : ℚ) : ℝ)).indicator fun _ => 1) ⟨2, rfl⟩
    (by rw [variance_indicator_two_sizes_as]; norm_num) hα0 hα1

end Examples

end EmpiricalProcess
