/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleAlternatives

/-!
# Resampling limits for a pool of `K` samples with different laws

van der Vaart and Wellner (2023), §3.8: Theorems 3.8.1 (p. 508) and 3.8.6 (p. 511), stated in
the book for two samples, extended to a pool of `K` independent i.i.d. samples with different
laws `P₀, …, P_{K−1}`, and Problems 3.8.2–3.8.3 (p. 512) under fixed alternatives.

Let `X_{j,0}, X_{j,1}, …` be i.i.d. with law `Pⱼ` for each `j < K`, let the pooled sample `z`
of size `N = ∑ⱼ nⱼ` list the first `nⱼ` observations of every sample (`kSamplePool`), and let
`nⱼ/N → rⱼ`. The limits are expressed through the pooled law `H = ∑ⱼ rⱼ Pⱼ` (`kSampleMix`).

## Main results

* `kSampleMix`, `covariance_kSampleMix`: the pooled law and the covariance identity
  `Cov_H(f, g) = ∑ⱼ rⱼ Cov_{Pⱼ}(f, g) + ∑ⱼ rⱼ (Pⱼf − Hf)(Pⱼg − Hg)` (the mixture `H` of
  Theorem 3.8.1, p. 508, for `K` samples; the identity itself is not stated in the book).
* `exists_kSampleMix_bridge`, `exists_kSampleMix_bridge_of_donsker`: **the tight
  `H`-Brownian bridge**, constructed as `∑ⱼ √rⱼ 𝔾_{Pⱼ} + ∑ⱼ √rⱼ ξⱼ (Pⱼ − H)` with independent
  standard normal `ξⱼ`, from the Donsker properties under every `Pⱼ` (the `H`-Donsker property
  is not needed); almost all its paths are uniformly continuous for `∑ⱼ ‖f − g‖_{Pⱼ,2}`.
* `resampleSupMean_kSamplePool_le_weighted` and
  `exists_eventually_measure_resampleSupMean_kSamplePool_le`: a finite-sample maximal inequality
  for the bootstrap of the pooled sample, splitting the multiplier process into the `K` blocks,
  and the resulting conditional asymptotic equicontinuity in outer probability.
* `tendsto_charFun_resampleMeanLaw_kSamplePool`, `tendsto_charFun_permMeanLaw_kSamplePool` and
  `ae_tendsto_dBL_resampleMeanLaw_and_permMeanLaw_kSamplePool`: the finite-dimensional central
  limit theorems for sampling with and without replacement from the pooled sample.
* `condWeakConvOuterProb_poolBootLawLInf_kSamplePool`,
  `condWeakConvOuterProb_permLawLInf_kSamplePool`: **Theorems 3.8.6 and 3.8.1 for `K` samples
  with different laws**, given the limit law; `exists_poolBootLawLInf_kSamplePool_limit_of_donsker`
  and `exists_permLawLInf_kSamplePool_limit_of_donsker` construct the limits, the
  `H`-Brownian bridge for the one-sample bootstrap of the pooled sample with any resample size
  `k ≥ c N`, and `√(1 − κ)` times it for the permutation subsample of size `k ≤ N` with
  `k/N → κ` (for the `j`th permutation block, `κ = rⱼ`).
* `tendsto_measure_norm_kSampleProc_le_critVal_of_donsker`,
  `tendsto_measure_kSamplePairProc_le_critVal_of_donsker`: **consistency of the bootstrap and
  permutation `K`-sample tests for every `K`, with every hypothesis discharged**: the resampling
  hypotheses of the consistency theorems of `EmpiricalProcess.Statistics.KSampleAlternatives`
  are derived from the Donsker properties under every `Pⱼ`, pointwise measurability, an envelope
  in every `L₂(Pⱼ)` and `nⱼ/N → rⱼ > 0`.
* `tendsto_measure_kSample_le_critVal_shiftedTwoPoint_three`: non-vacuity with three samples
  from the three different two-point laws `½(δⱼ + δ_{j+1})`, `j = 0, 1, 2`, and the class of
  rational half-line indicators: all six tests are consistent.

## Relation to the book

* The book treats two samples, `λ = r ∈ (0, 1)` and resample size `k = m`. Here any number of
  samples is allowed, the weights `rⱼ ≥ 0` need only be limits of `nⱼ/N`, the bootstrap
  resample size is any `k ≥ c N` with `c > 0`, and the permutation subsample size any
  `c N ≤ k ≤ N` with `k/N → κ`. No independence between the samples is used for the resampling
  limits; the consistency theorems are stated on the product model `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)`.
* The book's hypotheses (`𝓕` Donsker under every law, `‖Pⱼ‖_𝓕 < ∞`) are replaced by the
  library's `L₂` Donsker conditions (`IsDonskerL2`) with pointwise measurability and an envelope
  in every `L₂(Pⱼ)`. The continuity semimetric of the limit is `∑ⱼ ‖f − g‖_{Pⱼ,2}`, not `ρ_H`.
* The equicontinuity step for the permutation process uses, as in the book, Hoeffding's
  comparison of sampling without and with replacement (Proposition A.1.10), followed by a
  finite-sample multiplier bound given the data (for each block separately) in place of the
  book's Poissonization (Lemma 3.7.6) and multiplier theorem; the bootstrap uses the same
  finite-sample bound directly.
* For the consistency theorems every `rⱼ` is assumed positive: the one-sample bootstrap of the
  `j`th block uses the resample size `nⱼ`, which must be at least `c N`.

## Not formalized

* The almost sure versions (Theorems 3.8.2 and 3.8.7 for `K` samples) are in
  `EmpiricalProcess.Statistics.KSampleResamplingAS`.
* The convergence of the critical values under alternatives is in
  `EmpiricalProcess.Statistics.KSampleAlternativesCriticalValues` for `‖K‖_𝓕` and in
  `EmpiricalProcess.Statistics.KSamplePairAlternativesCriticalValues` for the pairwise
  statistics of Problem 3.8.3.
* Power under contiguous alternatives.
* The case of some `rⱼ = 0` in the consistency theorems.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### The pooled law of finitely many samples -/

section Mixture

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- **The pooled law** `H = ∑ⱼ rⱼ Pⱼ` of `K` laws with weights `rⱼ` (the limit of the empirical
law of the pooled sample when `nⱼ/N → rⱼ`). -/
noncomputable def kSampleMix (r : Fin K → ℝ) (P : Fin K → Measure α) : Measure α :=
  ∑ j, ENNReal.ofReal (r j) • P j

theorem isProbabilityMeasure_kSampleMix {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∑ j, r j = 1) (P : Fin K → Measure α) [∀ j, IsProbabilityMeasure (P j)] :
    IsProbabilityMeasure (kSampleMix r P) := by
  constructor
  simp only [kSampleMix, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hr0 j, hr1, ENNReal.ofReal_one]

theorem memLp_kSampleMix {E : Type*} [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞}
    {r : Fin K → ℝ} {P : Fin K → Measure α} (h : ∀ j, MemLp f p (P j)) :
    MemLp f p (kSampleMix r P) := by
  unfold kSampleMix
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a).smul_measure ENNReal.ofReal_ne_top).add_measure ih

theorem integral_kSampleMix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : α → E} {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    {P : Fin K → Measure α} (h : ∀ j, Integrable f (P j)) :
    ∫ x, f x ∂(kSampleMix r P) = ∑ j, r j • ∫ x, f x ∂P j := by
  rw [kSampleMix, integral_finsetSum_measure fun j _ =>
    (h j).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hr0 j)]

/-- A finite sum identity behind the covariance of a mixture: for weights with `∑ rⱼ = 1`,
`∑ rⱼ cⱼ − (∑ rⱼ aⱼ)(∑ rⱼ bⱼ) = ∑ rⱼ (cⱼ − aⱼ bⱼ) + ∑ rⱼ (aⱼ − ā)(bⱼ − b̄)`. -/
private theorem sum_mix_identity {r a b c : Fin K → ℝ} (hr1 : ∑ j, r j = 1) :
    ∑ j, r j * c j - (∑ j, r j * a j) * (∑ j, r j * b j) =
      ∑ j, r j * (c j - a j * b j) +
        ∑ j, r j * ((a j - ∑ i, r i * a i) * (b j - ∑ i, r i * b i)) := by
  set A := ∑ i, r i * a i
  set B := ∑ i, r i * b i
  have e : ∀ j, r j * (c j - a j * b j) + r j * ((a j - A) * (b j - B)) =
      r j * c j - B * (r j * a j) - A * (r j * b j) + A * B * r j := fun j => by ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr1]
  ring

/-- **Covariances under the pooled law**: for `f, g` in `L₂(Pⱼ)` for every `j`, weights
`rⱼ ≥ 0` with `∑ rⱼ = 1` and `H = ∑ⱼ rⱼ Pⱼ`,
`Cov_H(f, g) = ∑ⱼ rⱼ Cov_{Pⱼ}(f, g) + ∑ⱼ rⱼ (Pⱼf − Hf)(Pⱼg − Hg)`. -/
theorem covariance_kSampleMix {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1)
    {P : Fin K → Measure α} [∀ j, IsProbabilityMeasure (P j)] {f g : α → ℝ}
    (hf : ∀ j, MemLp f 2 (P j)) (hg : ∀ j, MemLp g 2 (P j)) :
    cov[f, g; kSampleMix r P] = ∑ j, r j * cov[f, g; P j] +
      ∑ j, r j * (((∫ x, f x ∂P j) - ∫ x, f x ∂kSampleMix r P) *
        ((∫ x, g x ∂P j) - ∫ x, g x ∂kSampleMix r P)) := by
  have := isProbabilityMeasure_kSampleMix hr0 hr1 P
  have hfi : ∀ j, Integrable f (P j) := fun j => (hf j).integrable one_le_two
  have hgi : ∀ j, Integrable g (P j) := fun j => (hg j).integrable one_le_two
  rw [covariance_eq_sub (memLp_kSampleMix hf) (memLp_kSampleMix hg),
    integral_kSampleMix hr0 fun j => (hf j).integrable_mul (hg j), integral_kSampleMix hr0 hfi,
    integral_kSampleMix hr0 hgi]
  simp only [smul_eq_mul]
  rw [sum_mix_identity hr1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_eq_sub (hf j) (hg j)]

end Mixture

/-! ### Sums of independent tight Gaussian laws -/

section GaussianSum

variable {T : Type*}

/-- **The law of a finite sum of independent tight centered Gaussian processes** on `ℓ^∞(T)`:
for a nonempty finite family of tight Borel probability laws `Lⱼ` concentrated on a closed set
`C` stable under linear combinations, with marginals `N(0, Sⱼ(c))`, there is a tight Borel
probability law concentrated on `C` with marginals `N(0, ∑ⱼ Sⱼ(c))` (iterating
`exists_indepSum_of_isTight`). -/
theorem exists_finsetSum_gaussian_of_isTight {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {L : ι → Measure (LInf T)} [∀ j, IsProbabilityMeasure (L j)]
    (ht : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L j K)
    {C : Set (LInf T)} (hC : IsClosed C) (hCab : ∀ a b : ℝ, ∀ u ∈ C, ∀ v ∈ C, a • u + b • v ∈ C)
    (hLC : ∀ j, L j Cᶜ = 0) {S : ι → ∀ k, (Fin k → T) → Matrix (Fin k) (Fin k) ℝ}
    (hS : ∀ j k c, (S j k c).PosSemidef)
    (hm : ∀ j k (c : Fin k → T), (L j).map (coordVec c) = multivariateGaussian 0 (S j k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ν Cᶜ = 0 ∧
      ∀ k (c : Fin k → T), ν.map (coordVec c) = multivariateGaussian 0 (∑ j ∈ s, S j k c) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨L a, inferInstance, ht a, hLC a, fun k c => by rw [Finset.sum_singleton, hm]⟩
  | cons a s ha hs ih =>
    obtain ⟨ν', hν', ht', hC', hm'⟩ := ih
    have := hν'
    obtain ⟨ν, hν, htν, hCν, hmν⟩ := exists_indepSum_of_isTight (ht a) ht' 1 1 hC
      (hCab 1 1) (hLC a) hC'
    refine ⟨ν, hν, htν, hCν, fun k c => ?_⟩
    rw [hmν, hm, hm', multivariateGaussian_map_smul_conv (hS a k c)
      (Matrix.posSemidef_sum s fun j _ => hS j k c), Finset.sum_cons, one_pow, one_smul,
      one_smul]

end GaussianSum

/-! ### The Brownian bridge of the pooled law of finitely many samples -/

section Bridge

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ}

/-- `|Rs − Rt| ≤ ‖s − t‖_{R,2}` for members of `L₂(R)`, `R` a probability law. -/
theorem abs_integral_sub_le_l2Dist {R : Measure 𝒳} [IsProbabilityMeasure R]
    (hR : ∀ f ∈ 𝓕, MemLp f 2 R) (s t : 𝓕) :
    |(∫ x, (s : 𝒳 → ℝ) x ∂R) - ∫ x, (t : 𝒳 → ℝ) x ∂R| ≤ l2Dist R 𝓕 s t := by
  refine le_of_forall_gt_imp_ge_of_dense fun η hη => ?_
  have h0 : 0 < η := lt_of_le_of_lt ENNReal.toReal_nonneg hη
  have hm := (hR _ s.2).sub (hR _ t.2)
  have h := abs_integral_le_of_eLpNorm_lt hm h0 (by
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hη)
  rwa [Pi.sub_def, integral_sub ((hR _ s.2).integrable one_le_two)
    ((hR _ t.2).integrable one_le_two)] at h

variable {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]

/-- **The Brownian bridge of the pooled law `H = ∑ⱼ rⱼ Pⱼ` of `K ≥ 1` laws** (van der Vaart and
Wellner (2023), Theorems 3.8.1 and 3.8.6 and the mixture `H` of p. 508, for more than two
samples): given tight Borel laws `νⱼ` of `Pⱼ`-Brownian bridges on `ℓ^∞(𝓕)` (centered normal
marginals with the covariances `Cov_{Pⱼ}` and almost surely uniformly `L₂(Pⱼ)`-continuous
paths) and weights `rⱼ ≥ 0` with `∑ rⱼ = 1`, there is a tight Borel law on `ℓ^∞(𝓕)` with the
marginals `N(0, Cov_H)` and almost all paths uniformly continuous for `∑ⱼ ‖f − g‖_{Pⱼ,2}`. It is
the law of `∑ⱼ √rⱼ (𝔾_{Pⱼ} + ξⱼ (Pⱼ − H))` for independent `𝔾_{Pⱼ}` and standard normal `ξⱼ`,
by `Cov_H = ∑ⱼ rⱼ Cov_{Pⱼ} + ∑ⱼ rⱼ (Pⱼ − H)(Pⱼ − H)ᵀ` (`covariance_kSampleMix`). The members of
`𝓕` are measurable with an envelope `G` in every `L₂(Pⱼ)`. -/
theorem exists_kSampleMix_bridge [NeZero K] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {νP : Fin K → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νP j)]
    (htP : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ νP j C)
    (hcP : ∀ j, ∀ᵐ z ∂νP j, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist (P j) 𝓕 a b < δ →
      |z a - z b| ≤ ε)
    (hmP : ∀ j d (φ : Fin d → 𝓕), (νP j).map (coordVec φ) = multivariateGaussian 0
      (covMatrix (P j) fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x))
    {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, ∑ j, l2Dist (P j) 𝓕 a b < δ → |z a - z b| ≤ ε) ∧
      ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x) := by
  have hH := isProbabilityMeasure_kSampleMix hr0 hr1 P
  set H := kSampleMix r P with hHdef
  set ρ : 𝓕 → 𝓕 → ℝ := fun a b => ∑ j, l2Dist (P j) 𝓕 a b with hρ
  set C := {z : LInf 𝓕 | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε} with hCdef
  have hCc : IsClosed C := isClosed_setOf_uniformContinuousWrt ρ
  have hCab : ∀ a b : ℝ, ∀ u ∈ C, ∀ v ∈ C, a • u + b • v ∈ C := fun a b u hu v hv =>
    smul_add_smul_mem_setOf_uniformContinuousWrt a b hu hv
  have hd0 : ∀ j a b, 0 ≤ l2Dist (P j) 𝓕 a b := fun _ _ _ => ENNReal.toReal_nonneg
  have hρj : ∀ j a b, l2Dist (P j) 𝓕 a b ≤ ρ a b := fun j a b =>
    Finset.single_le_sum (f := fun i => l2Dist (P i) 𝓕 a b) (fun i _ => hd0 i a b)
      (Finset.mem_univ j)
  have hf2 : ∀ j, ∀ f ∈ 𝓕, MemLp f 2 (P j) := fun j f hf =>
    (hGP j).of_le (hFm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hG f hf z).trans (le_abs_self _))
  have hGi : ∀ j, Integrable G (P j) := fun j => (hGP j).integrable one_le_two
  have hGH : Integrable G H := (memLp_kSampleMix hGP).integrable one_le_two
  -- the drifts `Pⱼ − H`
  set dr : Fin K → LInf 𝓕 := fun j => meanLInf (P j) (hGi j) hG - meanLInf H hGH hG with hdr
  have hdr_apply : ∀ j (f : 𝓕), dr j f = (∫ x, (f : 𝒳 → ℝ) x ∂P j) -
      ∑ i, r i * ∫ x, (f : 𝒳 → ℝ) x ∂P i := by
    intro j f
    simp only [hdr, FunLike.coe_sub, Pi.sub_apply, meanLInf_apply]
    rw [hHdef, integral_kSampleMix hr0 fun i => (hf2 i _ f.2).integrable one_le_two]
    simp only [smul_eq_mul]
  have hdrC : ∀ j, dr j ∈ C := by
    intro j ε hε
    refine ⟨ε / 2, by positivity, fun s t hst => ?_⟩
    have hP' : ∀ i, |(∫ x, (s : 𝒳 → ℝ) x ∂P i) - ∫ x, (t : 𝒳 → ℝ) x ∂P i| ≤ ρ s t :=
      fun i => (abs_integral_sub_le_l2Dist (hf2 i) s t).trans (hρj i s t)
    have hH' : |(∑ i, r i * ∫ x, (s : 𝒳 → ℝ) x ∂P i) - ∑ i, r i * ∫ x, (t : 𝒳 → ℝ) x ∂P i|
        ≤ ρ s t := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, (r i * (∫ x, (s : 𝒳 → ℝ) x ∂P i) - r i * ∫ x, (t : 𝒳 → ℝ) x ∂P i)|
          ≤ ∑ i, |r i * (∫ x, (s : 𝒳 → ℝ) x ∂P i) - r i * ∫ x, (t : 𝒳 → ℝ) x ∂P i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, r i * ρ s t := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hr0 i)]
            exact mul_le_mul_of_nonneg_left (hP' i) (hr0 i)
        _ = ρ s t := by rw [← Finset.sum_mul, hr1, one_mul]
    rw [hdr_apply, hdr_apply]
    have := hP' j
    have e : (∫ x, (s : 𝒳 → ℝ) x ∂P j) - ∑ i, r i * (∫ x, (s : 𝒳 → ℝ) x ∂P i) -
        ((∫ x, (t : 𝒳 → ℝ) x ∂P j) - ∑ i, r i * ∫ x, (t : 𝒳 → ℝ) x ∂P i) =
        ((∫ x, (s : 𝒳 → ℝ) x ∂P j) - ∫ x, (t : 𝒳 → ℝ) x ∂P j) -
        ((∑ i, r i * ∫ x, (s : 𝒳 → ℝ) x ∂P i) - ∑ i, r i * ∫ x, (t : 𝒳 → ℝ) x ∂P i) := by
      ring
    rw [e]
    have hst' := hst
    calc _ ≤ _ := abs_sub _ _
      _ ≤ ρ s t + ρ s t := add_le_add this hH'
      _ ≤ ε := by linarith
  have hlineC : ∀ j (x : ℝ), x • (√(r j) • dr j) ∈ C := fun j x => by
    simpa [smul_smul] using hCab (x * √(r j)) 0 (dr j) (hdrC j) (dr j) (hdrC j)
  -- the summands
  have hPS : ∀ j d (φ : Fin d → 𝓕),
      (covMatrix (P j) fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x).PosSemidef :=
    fun j d φ => posSemidef_covMatrix (MemLp.of_eval_piLp fun i => hf2 j _ (φ i).2)
  choose νA hνA htA hcA hmA using fun j => exists_smul_of_isTight (htP j) (hcP j) (hPS j)
    (hmP j) (√(r j))
  choose νB hνB htB hCB hmB using fun j => exists_gaussianLine (√(r j) • dr j) hCc (hlineC j)
  have hAC : ∀ j, νA j Cᶜ = 0 := by
    intro j
    refine ae_iff.1 ((hcA j).mono fun z hz ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := hz ε hε
    exact ⟨δ, hδ, fun s t hst => h s t (lt_of_le_of_lt (hρj j s t) hst)⟩
  let L : Fin K ⊕ Fin K → Measure (LInf 𝓕) := Sum.elim νA νB
  have hL : ∀ x, IsProbabilityMeasure (L x) := by
    rintro (j | j)
    · exact hνA j
    · exact hνB j
  let S : Fin K ⊕ Fin K → ∀ k, (Fin k → 𝓕) → Matrix (Fin k) (Fin k) ℝ := Sum.elim
    (fun j d φ => √(r j) ^ 2 • covMatrix (P j) fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x)
    (fun j d φ => Matrix.vecMulVec (fun i => (√(r j) • dr j) (φ i))
      (fun i => (√(r j) • dr j) (φ i)))
  have hS : ∀ x k c, (S x k c).PosSemidef := by
    rintro (j | j) k c
    · exact (hPS j k c).smul (sq_nonneg _)
    · simp only [S, Sum.elim_inr]
      simpa using Matrix.posSemidef_vecMulVec_self_star (fun i => (√(r j) • dr j) (c i))
  have hne : (Finset.univ : Finset (Fin K ⊕ Fin K)).Nonempty :=
    ⟨Sum.inl 0, Finset.mem_univ _⟩
  obtain ⟨ν, hν, htν, hCν, hmν⟩ := exists_finsetSum_gaussian_of_isTight (L := L) (s := .univ)
    hne (by rintro (j | j); exacts [htA j, htB j]) hCc hCab
    (by rintro (j | j); exacts [hAC j, hCB j]) hS
    (by rintro (j | j) k c; exacts [hmA j k c, hmB j k c])
  refine ⟨ν, hν, htν, ae_iff.2 hCν, fun d φ => ?_⟩
  rw [hmν]
  congr 1
  ext a b
  simp only [S, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, covMatrix,
    Matrix.of_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [covariance_kSampleMix hr0 hr1 (fun j => hf2 j _ (φ a).2) (fun j => hf2 j _ (φ b).2)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sq_sqrt (hr0 j)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdr_apply, hdr_apply, ← hHdef, integral_kSampleMix hr0
      fun i => (hf2 i _ (φ a).2).integrable one_le_two, integral_kSampleMix hr0
      fun i => (hf2 i _ (φ b).2).integrable one_le_two]
    simp only [smul_eq_mul]
    have := Real.mul_self_sqrt (hr0 j)
    linear_combination (((∫ x, (φ a : 𝒳 → ℝ) x ∂P j) - ∑ i, r i * ∫ x, (φ a : 𝒳 → ℝ) x ∂P i) *
      ((∫ x, (φ b : 𝒳 → ℝ) x ∂P j) - ∑ i, r i * ∫ x, (φ b : 𝒳 → ℝ) x ∂P i)) * this

end Bridge

/-! ### Joint nets for finitely many `L₂` semimetrics -/

section JointNets

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {K : ℕ} {P : Fin K → Measure 𝒳}

/-- **Finite nets for the sum of finitely many `L₂` semimetrics**: if `𝓕` has finite
`L₂(Pⱼ)`-nets at every radius for every `j`, then for every `δ > 0` finitely many members of
`𝓕` form a `δ`-net for `∑ⱼ ‖f − g‖_{Pⱼ,2}`. -/
theorem exists_finite_sum_l2Dist_net
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, ∃ φ : Fin d → 𝓕, ∀ t, ∃ i, ∑ j, l2Dist (P j) 𝓕 t (φ i) < δ := by
  set ε₀ : ℝ := δ / (4 * ((K : ℝ) + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  choose S hSF hnS using fun j => hnet j ε₀ hε₀0
  choose a ha haP using fun j (t : 𝓕) => hnS j t t.2
  let key : 𝓕 → ((j : Fin K) → S j) := fun t j => ⟨a j t, ha j t⟩
  have : Finite (Set.range key) := Subtype.finite
  let rep : Set.range key → 𝓕 := fun k => k.2.choose
  have hrep : ∀ k : Set.range key, key (rep k) = k := fun k => k.2.choose_spec
  let e := Finite.equivFin (Set.range key)
  refine ⟨Nat.card (Set.range key), fun i => rep (e.symm i), fun t =>
    ⟨e ⟨key t, t, rfl⟩, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  set s := rep ⟨key t, t, rfl⟩
  have hk : key s = key t := hrep _
  have has : ∀ j, a j s = a j t := fun j =>
    congrArg (fun p : (j : Fin K) → S j => ((p j : S j) : 𝒳 → ℝ)) hk
  have hj : ∀ j, l2Dist (P j) 𝓕 t s < 2 * ε₀ := by
    intro j
    have h1 := haP j t
    have h2 := haP j s
    rw [has j] at h2
    have e1 : (t : 𝒳 → ℝ) - (s : 𝒳 → ℝ) = ((t : 𝒳 → ℝ) - a j t) - ((s : 𝒳 → ℝ) - a j t) := by
      abel
    have hlt : eLpNorm ((t : 𝒳 → ℝ) - (s : 𝒳 → ℝ)) 2 (P j) < ENNReal.ofReal (2 * ε₀) := by
      calc eLpNorm ((t : 𝒳 → ℝ) - (s : 𝒳 → ℝ)) 2 (P j)
          ≤ eLpNorm ((t : 𝒳 → ℝ) - a j t) 2 (P j) + eLpNorm ((s : 𝒳 → ℝ) - a j t) 2 (P j) := by
            rw [e1]
            exact eLpNorm_sub_le one_le_two
        _ < ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ := ENNReal.add_lt_add h1 h2
        _ = ENNReal.ofReal (2 * ε₀) := by
            rw [← ENNReal.ofReal_add hε₀0.le hε₀0.le]; ring_nf
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  calc ∑ j, l2Dist (P j) 𝓕 t s ≤ ∑ _j : Fin K, 2 * ε₀ :=
        Finset.sum_le_sum fun j _ => (hj j).le
    _ = K * (2 * ε₀) := by simp
    _ < δ := by
        rw [hε₀]
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        rw [show (K : ℝ) * (2 * (δ / (4 * ((K : ℝ) + 1)))) = δ * (K / (2 * (K + 1))) by
          field_simp; ring]
        have : (K : ℝ) / (2 * (K + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

end JointNets

/-! ### Sums over the pooled sample -/

section PoolSums

variable {𝒳 : Type*} {K : ℕ}

/-- The pooled sample at the `s`th position of the `j`th block is the `s`th observation of the
`j`th sample. -/
theorem kSamplePool_kSampleBlock (n : Fin K → ℕ) (x : Fin K → ℕ → 𝒳) (j : Fin K)
    (s : Fin (n j)) : kSamplePool n x (kSampleBlock n j s) = x j s := by
  let _ : MeasurableSpace 𝒳 := ⊤
  exact kSamplePool_finSigmaFinEquiv n x j s

/-- Sums of a function of the pooled sample are sums over the samples. -/
theorem sum_kSamplePool {M : Type*} [AddCommMonoid M] (n : Fin K → ℕ) (x : Fin K → ℕ → 𝒳)
    (F : 𝒳 → M) : ∑ t, F (kSamplePool n x t) = ∑ j, ∑ s : Fin (n j), F (x j s) := by
  rw [sum_eq_sum_kSampleBlock n]
  simp only [kSamplePool_kSampleBlock]

end PoolSums

/-! ### A maximal inequality for the bootstrap of a pool of samples -/

section Deterministic

variable {𝒳 : Type*} {𝓗 : Set (𝒳 → ℝ)} {K : ℕ}

/-- **A finite-sample maximal inequality for the bootstrap of the pooled sample of `K`
samples, given the data, for any resample size `k`** (the `K`-sample form of
`resampleSupMean_append_le_weighted`): for samples `xⱼ = (x_{j,0}, …, x_{j,nⱼ−1})` with pooled
sample `z` of size `N = ∑ⱼ nⱼ`, an arbitrary class `𝓗` and `1 ≤ n₀ ≤ minⱼ nⱼ`,
`E_J ‖k^{-1/2} ∑_{i<k} (δ_{z_{J i}} − ℍ_N)‖_𝓗 ≤ ∑ⱼ (resampleConst k N · (n₀ − 1) ℙ_{nⱼ}‖δ_{xⱼ}‖_𝓗
+ ∑_{n₀ ≤ K′ ≤ nⱼ} w_{j,K′} R_{K′}(xⱼ))`, with the subsample Rademacher averages `R_{K′}` of
each sample separately and the data-free block weights `w_{j,K′}` (`resampleBlockWeight`).
The proof splits the multiplier process into the `K` blocks by the triangle inequality and
bounds each block by `two_mul_unifAvg_block_le_weighted`. -/
theorem resampleSupMean_kSamplePool_le_weighted [NeZero K] (n : Fin K → ℕ)
    (x : Fin K → ℕ → 𝒳) {n₀ : ℕ} (h1 : 1 ≤ n₀) (hn : ∀ j, n₀ ≤ n j) (k : ℕ) :
    resampleSupMean 𝓗 (kSamplePool n x) k ≤
      ∑ j, (resampleConst k (∑ q, n q) *
          ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 (fun s : Fin (n j) => x j s)) +
        ∑ K' ∈ Finset.Icc n₀ (n j), resampleBlockWeight k (kSampleBlock n j) K' *
          permRadAvg 𝓗 (fun s : Fin (n j) => x j s) K') := by
  have hN : 0 < ∑ q, n q := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (h1.trans (hn 0)))
    (Finset.single_le_sum (fun q _ => Nat.zero_le (n q)) (Finset.mem_univ 0))
  have hsplit : ∀ (J : Fin k → Fin (∑ q, n q)) (e : Fin k → Bool),
      (supAbs 𝓗 fun h => ∑ i, boolSign (e i) * h (kSamplePool n x (J i))) ≤
        ∑ j, supAbs 𝓗 fun h => ∑ s : Fin (n j),
          resampleSignCount J e (kSampleBlock n j s) * h (x j s) := by
    intro J e
    refine le_of_eq_of_le (congrArg (supAbs 𝓗) (funext fun h => ?_))
      (supAbs_sum_le Finset.univ _)
    rw [sum_boolSign_mul_eq_sum_resampleSignCount J e (fun l => h (kSamplePool n x l)),
      sum_eq_sum_kSampleBlock n]
    simp only [kSamplePool_kSampleBlock]
  refine (resampleSupMean_le_two_mul 𝓗 _ hN k).trans ?_
  calc ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin (∑ q, n q) =>
        unifAvg fun e : Fin k → Bool =>
          supAbs 𝓗 fun h => ∑ i, boolSign (e i) * h (kSamplePool n x (J i)))
      ≤ ∑ j, ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg (fun J : Fin k → Fin (∑ q, n q) =>
          unifAvg fun e : Fin k → Bool => supAbs 𝓗 fun h => ∑ s : Fin (n j),
            resampleSignCount J e (kSampleBlock n j s) * h (x j s))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        rw [← unifAvg_sum]
        refine unifAvg_mono fun J => ?_
        rw [← unifAvg_sum]
        exact unifAvg_mono fun e => hsplit J e
    _ ≤ _ := Finset.sum_le_sum fun j _ => two_mul_unifAvg_block_le_weighted
        (fun s : Fin (n j) => x j s) (kSampleBlock_injective n j) hN h1 (hn j)

end Deterministic

/-! ### Conditional asymptotic equicontinuity for a pool of samples -/

section InProbability

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The weighted subsample Rademacher averages of one i.i.d. sample integrate to at most the
total weight times the Rademacher bound (the per-sample step of
`exists_eventually_measure_resampleSupMean_append_le`). -/
private theorem lintegral_sum_mul_permRadAvg_le {Z : ℕ → Ω → 𝒳} (hZ : ∀ i, Measurable (Z i))
    (hZind : iIndepFun Z μ) (hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {𝓖 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (h𝓖F : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hG2 : MemLp G 2 (μ.map (Z 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {δ δ₀ ε' Cw : ℝ}
    (hδ₀ : δ ≤ δ₀) {K₀ n₀ M : ℕ} (hK₀ : K₀ < n₀)
    (hrad : ∀ K' ≥ K₀, ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Z 0)) δ₀)
      (fun j : Fin K' => Z j ω) ∂μ ≤ ENNReal.ofReal ε') {w : ℕ → ℝ≥0∞}
    (hw : ∑ K' ∈ Finset.Icc n₀ M, w K' ≤ ENNReal.ofReal Cw) :
    ∫⁻ ω, ∑ K' ∈ Finset.Icc n₀ M,
      w K' * permRadAvg (pairDiff 𝓖 (μ.map (Z 0)) δ) (fun j : Fin M => Z j ω) K' ∂μ ≤
        ENNReal.ofReal Cw * ENNReal.ofReal ε' := by
  set R := μ.map (Z 0)
  have hcR : (pairDiff 𝓖 R δ).Countable := countable_pairDiff h𝓖c δ
  have hmR : ∀ h ∈ pairDiff 𝓖 R δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  have hZn : Measurable fun ω (j : Fin M) => Z j ω := measurable_pi_iff.2 fun j => hZ j
  have hm' : ∀ K', Measurable fun ω => permRadAvg (pairDiff 𝓖 R δ) (fun j : Fin M => Z j ω) K' :=
    fun K' => Measurable.permRadAvg hcR hmR (Y := fun ω (j : Fin M) => Z j ω) hZn K'
  rw [lintegral_finsetSum _ fun K' _ => (hm' K').const_mul _]
  calc ∑ K' ∈ Finset.Icc n₀ M, ∫⁻ ω, w K' *
        permRadAvg (pairDiff 𝓖 R δ) (fun j : Fin M => Z j ω) K' ∂μ
      ≤ ∑ K' ∈ Finset.Icc n₀ M, w K' * ENNReal.ofReal ε' := by
        refine Finset.sum_le_sum fun K' hK' => ?_
        rw [lintegral_const_mul _ (hm' K')]
        refine mul_le_mul_right ?_ _
        have hK'' := Finset.mem_Icc.1 hK'
        rw [lintegral_permRadAvg_eq_of_le hZ hZind hZid hcR hmR hK''.2]
        calc ∫⁻ ω, radSupMean (pairDiff 𝓖 R δ) (fun j : Fin K' => Z j ω) ∂μ
            = ∫⁻ ω, radSupMean (pairDiff 𝓕 R δ) (fun j : Fin K' => Z j ω) ∂μ := by
              simp_rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
          _ ≤ ∫⁻ ω, radSupMean (pairDiff 𝓕 R δ₀) (fun j : Fin K' => Z j ω) ∂μ :=
              lintegral_mono fun ω => radSupMean_mono_class (pairDiff_mono hδ₀) _
          _ ≤ _ := hrad K' (by omega)
    _ = (∑ K' ∈ Finset.Icc n₀ M, w K') * ENNReal.ofReal ε' := (Finset.sum_mul _ _ _).symm
    _ ≤ ENNReal.ofReal Cw * ENNReal.ofReal ε' := mul_le_mul_left hw _

omit [IsProbabilityMeasure μ] in
/-- The envelope average of one i.i.d. sample is almost everywhere measurable. -/
private theorem aemeasurable_envAvg_sample {Z : ℕ → Ω → 𝒳} (hZ : ∀ i, Measurable (Z i))
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hG2 : MemLp G 2 (μ.map (Z 0))) (M : ℕ) :
    AEMeasurable (fun ω => (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, ENNReal.ofReal (2 * G (Z j ω))) μ := by
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (Z 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hG2.aestronglyMeasurable.aemeasurable.const_mul 2)
  refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).const_mul _
  have hm' : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (Z j)) := by
    rw [(hZid j).map_eq]; exact hGm
  exact hm'.comp_aemeasurable (hZ j).aemeasurable

variable {K : ℕ} {X : Fin K → ℕ → Ω → 𝒳}

/-- The pointwise bound behind `exists_eventually_measure_resampleSupMean_kSamplePool_le`. -/
private theorem resampleSupMean_iInter_pairDiff_le [NeZero K] {P : Fin K → Measure 𝒳}
    {𝓖 : Set (𝒳 → ℝ)} (hGP : ∀ j, MemLp G 2 (P j)) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (h𝓖F : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) (δ : ℝ) (n : Fin K → ℕ)
    (x : Fin K → ℕ → 𝒳) {n₀ : ℕ} (h1 : 1 ≤ n₀) (hn : ∀ j, n₀ ≤ n j) (k : ℕ) :
    resampleSupMean (⋂ j, pairDiff 𝓕 (P j) δ) (kSamplePool n x) k ≤
      ∑ j, (resampleConst k (∑ q, n q) * ((n₀ - 1 : ℝ≥0∞) *
          ((n j : ℝ≥0∞)⁻¹ * ∑ s : Fin (n j), ENNReal.ofReal (2 * G (x j s)))) +
        ∑ K' ∈ Finset.Icc n₀ (n j), resampleBlockWeight k (kSampleBlock n j) K' *
          permRadAvg (pairDiff 𝓖 (P j) δ) (fun s : Fin (n j) => x j s) K') := by
  refine (resampleSupMean_kSamplePool_le_weighted n x h1 hn k).trans ?_
  refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
  · have h := (envAvg_mono_set (Set.iInter_subset (fun j => pairDiff 𝓕 (P j) δ) j)
      (fun s : Fin (n j) => x j s)).trans (envAvg_pairDiff_le (P := P j) hG δ _)
    gcongr
  · refine Finset.sum_le_sum fun K' _ => ?_
    have h := permRadAvg_mono_set (Set.iInter_subset (fun j => pairDiff 𝓕 (P j) δ) j)
      (fun s : Fin (n j) => x j s) K'
    rw [permRadAvg_pairDiff_eq (hGP j) hFm hG h𝓖F happrox δ] at h
    gcongr

/-- **Conditional asymptotic equicontinuity of the bootstrap of a pool of `K` samples in mean,
in probability** (the oscillation step of Theorem 3.8.6 of van der Vaart and Wellner (2023),
p. 511, for `K` samples with different laws, by the library's finite-sample route). Let
`X_{j,0}, X_{j,1}, …` be i.i.d. with law `Pⱼ` for each `j < K` (no independence between the
samples is needed), `𝓕` pointwise measurable with an envelope `G ∈ L₂(Pⱼ)` for every `j`, and
suppose the Rademacher asymptotic equicontinuity in mean holds for every `Pⱼ` (`hrad`). Let
every `nⱼ → ∞` along any filter and `k ≥ c N`, `N = ∑ⱼ nⱼ`, `c > 0`. Then for all `ε, η > 0`
there is `δ > 0` such that eventually
`P*(E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ} > ε) ≤ η`, where `𝓕_δ` is the set of differences `f − g`
of members of `𝓕` with `‖f − g‖_{Pⱼ,2} < δ` for every `j`. No ratio condition on `nⱼ/N` is
needed. -/
theorem exists_eventually_measure_resampleSupMean_kSamplePool_le [NeZero K]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ j, ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K' ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X j 0)) δ) (fun i : Fin K' => X j i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {n : ι → Fin K → ℕ} {k : ι → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * (∑ q, (n i q : ℝ)) ≤ k i) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ i in l, μ {ω | ENNReal.ofReal ε < resampleSupMean
      (⋂ j, pairDiff 𝓕 (μ.map (X j 0)) δ) (kSamplePool (n i) fun j t => X j t ω) (k i)} ≤
        ENNReal.ofReal η := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  set P : Fin K → Measure 𝒳 := fun j => μ.map (X j 0) with hP
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  -- constants
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 4 * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hCw0 : 0 < Cw := by
    rw [hCw]
    have : 0 < 3 * (1 / c + 1) := by positivity
    positivity
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε * η / (8 * Cw * K) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  choose δs hδs K₀ hK₀ using fun j => hrad j ε' hε'0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Finset.univ.inf' Finset.univ_nonempty δs := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ, Finset.lt_inf'_iff]; exact fun j _ => hδs j
  have hδle : ∀ j, δ ≤ δs j := fun j => hδ ▸ Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨δ, hδ0, ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = (∑ j, K₀ j) + 1 := ⟨_, rfl⟩
  have hK₀n₀ : ∀ j, K₀ j < n₀ := fun j => by
    have := Finset.single_le_sum (fun q _ => Nat.zero_le (K₀ q)) (Finset.mem_univ j)
    omega
  set C : Fin K → ℝ≥0∞ := fun j => ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P j with hC
  have hCtop : ∀ j, C j ≠ ⊤ := fun j =>
    ((((hGP j).integrable one_le_two).const_mul 2).lintegral_lt_top).ne
  have hCs : ∑ j, C j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hCtop j
  -- the sizes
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
  have hlimE : Tendsto (fun i => resampleConst (k i) (∑ q, n i q) *
      ((n₀ - 1 : ℝ≥0∞) * ∑ j, C j)) l (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := (n₀ - 1 : ℝ≥0∞) * ∑ j, C j)
      (tendsto_resampleConst hk hN) (Or.inr (ENNReal.mul_ne_top
        (ENNReal.sub_ne_top (ENNReal.natCast_ne_top n₀)) hCs))
    simpa using this
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [eventually_all.2 fun j => (hn j).eventually_ge_atTop n₀, hkc,
    hk.eventually_gt_atTop 0, hlimE.eventually (Iic_mem_nhds hpos)] with i hni hki hk0 hEi
  -- the per-sample terms
  set rc := resampleConst (k i) (∑ q, n i q) with hrc
  set w : Fin K → ℕ → ℝ≥0∞ := fun j => resampleBlockWeight (k i) (kSampleBlock (n i) j)
    with hw
  have hNi : 0 < ∑ q, n i q := lt_of_lt_of_le (by have := hni 0; omega)
    (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0))
  have hws : ∀ j, ∑ K' ∈ Finset.Icc n₀ (n i j), w j K' ≤ ENNReal.ofReal Cw := by
    intro j
    rw [hw, hCw]
    exact sum_resampleBlockWeight_le_of_le (kSampleBlock_injective _ _)
      (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)) hNi hk0
      (by omega) hc (by push_cast; linarith)
  set env : Fin K → Ω → ℝ≥0∞ := fun j ω =>
    (n i j : ℝ≥0∞)⁻¹ * ∑ s : Fin (n i j), ENNReal.ofReal (2 * G (X j s ω)) with henv
  set R : Fin K → Ω → ℝ≥0∞ := fun j ω => ∑ K' ∈ Finset.Icc n₀ (n i j),
      w j K' * permRadAvg (pairDiff 𝓖 (P j) δ) (fun s : Fin (n i j) => X j s ω) K' with hR
  have hRm : ∀ j, Measurable (R j) := by
    intro j
    have hcR : (pairDiff 𝓖 (P j) δ).Countable := countable_pairDiff h𝓖c δ
    have hmR : ∀ h ∈ pairDiff 𝓖 (P j) δ, Measurable h := by
      rintro _ ⟨f, hf, g, hg, _, rfl⟩
      exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
    have hXn : Measurable fun ω (s : Fin (n i j)) => X j s ω :=
      measurable_pi_iff.2 fun s => hX j s
    exact Finset.measurable_sum _ fun K' _ =>
      (Measurable.permRadAvg hcR hmR (Y := fun ω (s : Fin (n i j)) => X j s ω) hXn K').const_mul _
  have henvm : ∀ j, AEMeasurable (env j) μ := fun j =>
    aemeasurable_envAvg_sample (hX j) (hXid j) (hGP j) (n i j)
  set F : Ω → ℝ≥0∞ := fun ω => ∑ j, (rc * ((n₀ - 1 : ℝ≥0∞) * env j ω) + R j ω) with hF
  have hFm' : AEMeasurable F μ := Finset.aemeasurable_fun_sum _ fun j _ =>
    (((henvm j).const_mul _).const_mul _).add (hRm j).aemeasurable
  -- the pointwise bound
  have hbound : ∀ ω, resampleSupMean (⋂ j, pairDiff 𝓕 (P j) δ)
      (kSamplePool (n i) fun j t => X j t ω) (k i) ≤ F ω := fun ω =>
    resampleSupMean_iInter_pairDiff_le hGP hFm hG h𝓖F happrox δ (n i) (fun j t => X j t ω)
      (by omega : 1 ≤ n₀) (fun j => hni j) (k i)
  -- the integral of the bound
  have hRint : ∀ j, ∫⁻ ω, R j ω ∂μ ≤ ENNReal.ofReal Cw * ENNReal.ofReal ε' := fun j =>
    lintegral_sum_mul_permRadAvg_le (hX j) (hXind j) (hXid j) hFm h𝓖F h𝓖c happrox (hGP j) hG
      (hδle j) (hK₀n₀ j) (hK₀ j) (hws j)
  have hEint : ∀ j, ∫⁻ ω, env j ω ∂μ = C j := fun j =>
    lintegral_envelope_eq (hX j) (hXid j) (hGP j) (by have := hni j; omega)
  have hint : ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
    rw [show ∫⁻ ω, F ω ∂μ = ∑ j, ∫⁻ ω, (rc * ((n₀ - 1 : ℝ≥0∞) * env j ω) + R j ω) ∂μ from
      lintegral_finsetSum' _ fun j _ =>
        (((henvm j).const_mul _).const_mul _).add (hRm j).aemeasurable]
    calc ∑ j, ∫⁻ ω, (rc * ((n₀ - 1 : ℝ≥0∞) * env j ω) + R j ω) ∂μ
        = ∑ j, (rc * ((n₀ - 1 : ℝ≥0∞) * C j) + ∫⁻ ω, R j ω ∂μ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_add_left' (((henvm j).const_mul _).const_mul _),
            lintegral_const_mul'' _ ((henvm j).const_mul _),
            lintegral_const_mul'' _ (henvm j), hEint]
      _ ≤ ∑ j, (rc * ((n₀ - 1 : ℝ≥0∞) * C j) + ENNReal.ofReal Cw * ENNReal.ofReal ε') :=
          Finset.sum_le_sum fun j _ => add_le_add le_rfl (hRint j)
      _ = rc * ((n₀ - 1 : ℝ≥0∞) * ∑ j, C j) +
            (K : ℝ≥0∞) * (ENNReal.ofReal Cw * ENNReal.ofReal ε') := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          simp
      _ ≤ ENNReal.ofReal (ε * η / 2) + ENNReal.ofReal (ε * η / 8) := by
          refine add_le_add hEi (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hCw0.le, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hε']
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hε.le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hε hη])
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hFm' (ENNReal.ofReal ε)
  have hsub : {ω | ENNReal.ofReal ε < resampleSupMean (⋂ j, pairDiff 𝓕 (P j) δ)
      (kSamplePool (n i) fun j t => X j t ω) (k i)} ⊆ {ω | ENNReal.ofReal ε ≤ F ω} :=
    fun ω hω => (le_of_lt hω).trans (hbound ω)
  refine (measure_mono hsub).trans ?_
  have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmarkov.trans hint)

end InProbability

/-! ### Marginal central limit theorems for a pool of samples -/

section PoolPathwise

variable {K d : ℕ}

/-- Normalized sums over the pooled sample of `K` samples are mixtures of the sample means with
weights `nⱼ/N`, as for `ℍ_N = ∑ⱼ (nⱼ/N) ℙ_{nⱼ}`. -/
theorem inv_smul_sum_kSamplePool {V W : Type*} [MeasurableSpace W] [AddCommGroup V]
    [Module ℝ V] (n : Fin K → ℕ) (F : W → V) (x : Fin K → ℕ → W) :
    ((∑ q, n q : ℕ) : ℝ)⁻¹ • ∑ t, F (kSamplePool n x t) =
      ∑ j, ((n j : ℝ) / ∑ q, (n q : ℝ)) • ((n j : ℝ)⁻¹ • ∑ s ∈ Finset.range (n j), F (x j s)) := by
  rw [sum_kSamplePool, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun s => F (x j s)) (n j), smul_smul]
  rcases Nat.eq_zero_or_pos (n j) with h | h
  · simp [h]
  · have h' : (n j : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    congr 1
    push_cast
    field_simp

/-- If the ratios `nⱼ/N` converge to `rⱼ` and the sample sizes grow, then `rⱼ ≥ 0` and
`∑ⱼ rⱼ = 1`. -/
theorem nonneg_and_sum_eq_one_of_tendsto_div_sum {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ι → Fin K → ℕ} {a : Fin K} (hna : Tendsto (fun i => n i a) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) :
    (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 := by
  refine ⟨fun j => ge_of_tendsto' (hr j) fun i => by positivity, ?_⟩
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hr j) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hna.eventually_gt_atTop 0] with i hi
  have : (0 : ℝ) < ∑ q, (n i q : ℝ) := lt_of_lt_of_le (by exact_mod_cast hi)
    (Finset.single_le_sum (fun q _ => Nat.cast_nonneg (n i q)) (Finset.mem_univ a))
  rw [← Finset.sum_div, div_self this.ne']

/-- The pooled moments of `K` sequences with converging Cesàro means and second moments, and the
negligibility of the largest squared norm, for a pool with growing samples and ratios
`nⱼ/N → rⱼ` and resample sizes `k ≥ c N`. -/
private theorem kSamplePool_moments [NeZero K] {ι : Type*} {l : Filter ι} {n : ι → Fin K → ℕ}
    {k : ι → ℕ} {x : Fin K → ℕ → EuclideanSpace ℝ (Fin d)} {mx : Fin K → EuclideanSpace ℝ (Fin d)}
    {Mx : Fin K → Fin d → Fin d → ℝ}
    (hx1 : ∀ j, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ s ∈ Finset.range M, x j s) atTop
      (𝓝 (mx j)))
    (hx2 : ∀ j a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, x j s a * x j s b)
      atTop (𝓝 (Mx j a b)))
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) :
    Tendsto k l atTop ∧ (∀ᶠ i in l, 0 < ∑ q, n i q) ∧
      Tendsto (fun i => ((∑ q, n i q : ℕ) : ℝ)⁻¹ • ∑ t, kSamplePool (n i) x t) l
        (𝓝 (∑ j, r j • mx j)) ∧
      (∀ a b, Tendsto (fun i => ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
        ∑ t, kSamplePool (n i) x t a * kSamplePool (n i) x t b) l
          (𝓝 (∑ j, r j * Mx j a b))) ∧
      ∀ η > 0, ∀ᶠ i in l, ∀ t, ‖kSamplePool (n i) x t‖ ^ 2 ≤ η * k i := by
  have hle : ∀ i j, (n i j : ℝ) ≤ ∑ q, (n i q : ℝ) := fun i j =>
    Finset.single_le_sum (fun q _ => Nat.cast_nonneg (n i q)) (Finset.mem_univ j)
  have hk : Tendsto k l atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' l ?_
      ((tendsto_natCast_atTop_iff.2 (hn 0)).const_mul_atTop hc)
    filter_upwards [hkc] with i hi
    nlinarith [hle i 0]
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  · refine (tendsto_finsetSum _ fun j _ => (hr j).smul ((hx1 j).comp (hn j))).congr fun i => ?_
    exact (inv_smul_sum_kSamplePool (n i) (fun v => v) x).symm
  · intro a b
    refine (tendsto_finsetSum _ fun j _ => (hr j).mul ((hx2 j a b).comp (hn j))).congr
      fun i => ?_
    simpa only [smul_eq_mul, Function.comp_apply] using
      (inv_smul_sum_kSamplePool (n i) (fun v : EuclideanSpace ℝ (Fin d) => v a * v b) x).symm
  · intro η hη
    have hnorm : ∀ j, ∀ᶠ M in atTop, ∀ s < M, ‖x j s‖ ^ 2 ≤ η * c * M := by
      intro j
      have hn2 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ‖x j s‖ ^ 2) atTop
          (𝓝 (∑ a, Mx j a a)) := by
        have : (fun M : ℕ => (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, ‖x j s‖ ^ 2) = fun M : ℕ =>
            ∑ a, (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, x j s a * x j s a := by
          funext M
          simp_rw [EuclideanSpace.real_norm_sq_eq]
          simp only [sq, Finset.mul_sum]
          exact Finset.sum_comm
        rw [this]
        exact tendsto_finsetSum _ fun a _ => hx2 j a a
      exact eventually_forall_lt_le_mul (fun s => sq_nonneg ‖x j s‖) hn2 (by positivity)
    filter_upwards [eventually_all.2 fun j => (hn j).eventually (hnorm j), hkc] with i hx hki t
    obtain ⟨⟨j, s⟩, rfl⟩ := finSigmaFinEquiv.surjective t
    rw [kSamplePool_finSigmaFinEquiv]
    refine (hx j s s.2).trans ?_
    have h0 : 0 ≤ η * c := by positivity
    calc η * c * (n i j : ℝ) ≤ η * c * ∑ q, (n i q : ℝ) := mul_le_mul_of_nonneg_left (hle i j) h0
      _ = η * (c * ∑ q, (n i q : ℝ)) := by ring
      _ ≤ η * k i := mul_le_mul_of_nonneg_left hki hη.le

/-- **Pathwise CLT for the one-sample bootstrap of a pool of `K` samples** (the
finite-dimensional part of Theorem 3.8.6 of van der Vaart and Wellner (2023), p. 511, for `K`
samples, deterministic form). Let `xⱼ : ℕ → ℝ^d` be sequences whose Cesàro means and second
moments converge (to `mxⱼ`, `Mxⱼ`), and let every `nⱼ → ∞` along a filter with `nⱼ/N → rⱼ`
(`N = ∑ⱼ nⱼ`) and resample sizes `k ≥ c N`, `c > 0`. Then the characteristic function of the
law of `k^{-1/2} ∑_{i<k} (z_{J i} − z̄_N)`, `J` uniform, for the pooled sample `z`, converges to
that of the centered normal law with the covariance of the mixture `∑ⱼ rⱼ (mxⱼ, Mxⱼ)`. -/
theorem tendsto_charFun_resampleMeanLaw_kSamplePool [NeZero K] {ι : Type*} {l : Filter ι}
    {n : ι → Fin K → ℕ} {k : ι → ℕ} {x : Fin K → ℕ → EuclideanSpace ℝ (Fin d)}
    {mx : Fin K → EuclideanSpace ℝ (Fin d)} {Mx : Fin K → Fin d → Fin d → ℝ}
    (hx1 : ∀ j, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ s ∈ Finset.range M, x j s) atTop
      (𝓝 (mx j)))
    (hx2 : ∀ j a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, x j s a * x j s b)
      atTop (𝓝 (Mx j a b)))
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (resampleMeanLaw (kSamplePool (n i) x) (k i)) t) l
      (𝓝 (Complex.exp (-((∑ a, ∑ b, t a * t b * (∑ j, r j * Mx j a b) -
        ⟪∑ j, r j • mx j, t⟫ ^ 2 : ℝ) : ℂ) / 2))) := by
  obtain ⟨hk, hN, h1, h2, hmax⟩ := kSamplePool_moments hx1 hx2 hn hr hc hkc
  exact tendsto_charFun_resampleMeanLaw (N := fun i => ∑ q, n i q) hk hN h1 h2 hmax t

/-- **Pathwise combinatorial CLT for a pool of `K` samples** (the finite-dimensional part of
Theorem 3.8.1 of van der Vaart and Wellner (2023), p. 508, for `K` samples, deterministic
form): as `tendsto_charFun_resampleMeanLaw_kSamplePool` for the subsample
`k^{-1/2} ∑_{i<k} (z_{σ i} − z̄_N)` of a uniform permutation `σ`, with `k ≤ N` and `k/N → κ`; the
limit covariance carries the factor `1 − κ`. -/
theorem tendsto_charFun_permMeanLaw_kSamplePool [NeZero K] {ι : Type*} {l : Filter ι}
    {n : ι → Fin K → ℕ} {k : ι → ℕ} (hkN : ∀ i, k i ≤ ∑ q, n i q)
    {x : Fin K → ℕ → EuclideanSpace ℝ (Fin d)}
    {mx : Fin K → EuclideanSpace ℝ (Fin d)} {Mx : Fin K → Fin d → Fin d → ℝ}
    (hx1 : ∀ j, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ s ∈ Finset.range M, x j s) atTop
      (𝓝 (mx j)))
    (hx2 : ∀ j a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ s ∈ Finset.range M, x j s a * x j s b)
      atTop (𝓝 (Mx j a b)))
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ))
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (unifLaw fun σ : Equiv.Perm (Fin (∑ q, n i q)) =>
        resampleMean (kSamplePool (n i) x) (k i) fun j => σ (Fin.castLE (hkN i) j)) t) l
      (𝓝 (Complex.exp (-(((1 - κ) * (∑ a, ∑ b, t a * t b * (∑ j, r j * Mx j a b) -
        ⟪∑ j, r j • mx j, t⟫ ^ 2) : ℝ) : ℂ) / 2))) := by
  obtain ⟨hk, -, h1, h2, hmax⟩ := kSamplePool_moments hx1 hx2 hn hr hc hkc
  have hκ' : Tendsto (fun i => (k i : ℝ) / ((∑ q, n i q : ℕ) : ℝ)) l (𝓝 κ) := by
    simpa only [Nat.cast_sum] using hκ
  exact tendsto_charFun_permMeanLaw (N := fun i => ∑ q, n i q) hkN hk hκ' h1 h2 hmax t

end PoolPathwise

section PoolAS

variable {K d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The quadratic form of the covariance matrix of the pooled law of `K` laws on `ℝ^d` with
finite second moments, in terms of the moments of the laws. -/
private theorem dotProduct_covMatrix_kSampleMix_mulVec {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∑ j, r j = 1) {X : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hX2 : ∀ j, MemLp (X j) 2 μ) (t : EuclideanSpace ℝ (Fin d)) :
    t ⬝ᵥ covMatrix (kSampleMix r fun j => μ.map (X j)) id *ᵥ t =
      ∑ a, ∑ b, t a * t b * (∑ j, r j * μ[fun ω => X j ω a * X j ω b]) -
        ⟪∑ j, r j • μ[X j], t⟫ ^ 2 := by
  have hXm : ∀ j, AEMeasurable (X j) μ := fun j => (hX2 j).aestronglyMeasurable.aemeasurable
  have : ∀ j, IsProbabilityMeasure (μ.map (X j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hXm j)).2 inferInstance
  have := isProbabilityMeasure_kSampleMix hr0 hr1 fun j => μ.map (X j)
  have hXmap : ∀ j, MemLp id 2 (μ.map (X j)) := fun j =>
    (memLp_map_measure_iff aestronglyMeasurable_id (hXm j)).2 (hX2 j)
  have hH2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 (kSampleMix r fun j => μ.map (X j)) :=
    memLp_kSampleMix hXmap
  have hca : ∀ a b j, Integrable (fun x : EuclideanSpace ℝ (Fin d) => x a * x b)
      (μ.map (X j)) := fun a b j =>
    ((hXmap j).eval_piLp a).integrable_mul ((hXmap j).eval_piLp b)
  have hmom : ∀ a b, (kSampleMix r fun j => μ.map (X j))[fun x : EuclideanSpace ℝ (Fin d) =>
      x a * x b] = ∑ j, r j * μ[fun ω => X j ω a * X j ω b] := by
    intro a b
    rw [integral_kSampleMix hr0 (hca a b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, integral_map (hXm j) (by fun_prop)]
  have hmean : (kSampleMix r fun j => μ.map (X j))[id] = ∑ j, r j • μ[X j] := by
    rw [integral_kSampleMix hr0 fun j => (hXmap j).integrable one_le_two]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_map (hXm j) aestronglyMeasurable_id]
    rfl
  rw [dotProduct_covMatrix_mulVec hH2 t, hmean]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← hmom a b]
  rfl

/-- **Almost sure finite-dimensional CLT for the bootstrap and the permutation subsamples of a
pool of `K` samples** (the finite-dimensional parts of Theorems 3.8.6 and 3.8.1 of van der Vaart
and Wellner (2023), pp. 511 and 508, for `K` samples in `ℝ^d`). Let `X_{j,0}, X_{j,1}, …` be
i.i.d. in `ℝ^d` with finite second moments for each `j < K` (no independence between the
samples is needed), and fix a countably generated nontrivial filter along which every
`nⱼ → ∞` with `nⱼ/N → rⱼ`, and sizes `k ≥ c N` (`c > 0`). For almost every `ω`, the law of the
bootstrap mean `k^{-1/2} ∑_{i<k} (Z_{J i} − Z̄_N)` given the pooled sample converges in the
bounded Lipschitz distance to `N(0, Cov_H)`, `H = ∑ⱼ rⱼ L(X_{j,0})`; if also `k ≤ N` and
`k/N → κ`, the law of the permutation mean `k^{-1/2} ∑_{i<k} (Z_{σ i} − Z̄_N)` converges to
`N(0, (1 − κ) Cov_H)`. -/
theorem ae_tendsto_dBL_resampleMeanLaw_and_permMeanLaw_kSamplePool [NeZero K]
    (X : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hX2 : ∀ j, MemLp (X j 0) 2 μ)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    {k : ι → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ k i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (resampleMeanLaw (kSamplePool (n i) fun j s => X j s ω)
        (k i)) (multivariateGaussian 0
          (covMatrix (kSampleMix r fun j => μ.map (X j 0)) id))) l (𝓝 0) ∧
      ∀ (hkN : ∀ i, k i ≤ ∑ q, n i q) (κ : ℝ),
        Tendsto (fun i => (k i : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 κ) →
        Tendsto (fun i => dBL (unifLaw fun σ : Equiv.Perm (Fin (∑ q, n i q)) =>
          resampleMean (kSamplePool (n i) fun j s => X j s ω) (k i)
            fun j => σ (Fin.castLE (hkN i) j)) (multivariateGaussian 0
          ((1 - κ) • covMatrix (kSampleMix r fun j => μ.map (X j 0)) id))) l (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have : ∀ j, IsProbabilityMeasure (μ.map (X j 0)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hX2 j).aestronglyMeasurable.aemeasurable).2
      inferInstance
  have := isProbabilityMeasure_kSampleMix hr0 hr1 fun j => μ.map (X j 0)
  have hS := posSemidef_covMatrix (μ := kSampleMix r fun j => μ.map (X j 0))
    (X := (id : EuclideanSpace ℝ (Fin d) → _)) (by
      have hXm : ∀ j, AEMeasurable (X j 0) μ := fun j =>
        (hX2 j).aestronglyMeasurable.aemeasurable
      exact memLp_kSampleMix fun j =>
        (memLp_map_measure_iff aestronglyMeasurable_id (hXm j)).2 (hX2 j))
  have hX2' : ∀ j, MemLp ((fun j => X j 0) j) 2 μ := hX2
  filter_upwards [ae_all_iff.2 fun j => ae_tendsto_mean_and_moments (X j) (hXind j) (hXid j)
    (hX2 j)] with ω hω
  have hq := dotProduct_covMatrix_kSampleMix_mulVec hr0 hr1 hX2'
  obtain ⟨hk, hN, -, -, -⟩ := kSamplePool_moments (x := fun j s => X j s ω)
    (fun j => (hω j).1) (fun j => (hω j).2) hn hr hc hkc
  refine ⟨?_, fun hkN κ hκ => ?_⟩
  · refine tendsto_dBL_of_tendsto_charFun ?_ fun t => ?_
    · filter_upwards [hN, hk.eventually_gt_atTop 0] with i hi _
      have : Nonempty (Fin (k i) → Fin (∑ q, n i q)) := ⟨fun _ => ⟨0, hi⟩⟩
      exact isProbabilityMeasure_unifLaw _
    · rw [charFun_multivariateGaussian hS, inner_zero_right, hq]
      convert tendsto_charFun_resampleMeanLaw_kSamplePool (x := fun j s => X j s ω)
        (fun j => (hω j).1) (fun j => (hω j).2) hn hr hc hkc t using 2
      simp only [Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  · have hS' : ((1 - κ) • covMatrix (kSampleMix r fun j => μ.map (X j 0)) id).PosSemidef := by
      have hκ1 : κ ≤ 1 := le_of_tendsto' hκ fun i => by
        rcases Nat.eq_zero_or_pos (∑ q, n i q) with h | h
        · simp [← Nat.cast_sum, h]
        · exact div_le_one_of_le₀ (by exact_mod_cast hkN i) (by positivity)
      exact hS.smul (by linarith)
    refine tendsto_dBL_of_tendsto_charFun (Eventually.of_forall fun i =>
      isProbabilityMeasure_unifLaw _) fun t => ?_
    rw [charFun_multivariateGaussian hS', inner_zero_right, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hq]
    convert tendsto_charFun_permMeanLaw_kSamplePool hkN (x := fun j s => X j s ω)
      (fun j => (hω j).1) (fun j => (hω j).2) hn hr hc hkc hκ t using 2
    simp only [Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

end PoolAS

/-! ### Covariances of the pooled law under a map -/

section MixMap

variable {α : Type*} [MeasurableSpace α] {K d : ℕ}

/-- The image of the pooled law is the pooled law of the images. -/
theorem kSampleMix_map (r : Fin K → ℝ) (P : Fin K → Measure α) {β : Type*} [MeasurableSpace β]
    {ψ : α → β} (hψ : Measurable ψ) :
    kSampleMix r (fun j => (P j).map ψ) = (kSampleMix r P).map ψ := by
  unfold kSampleMix
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hψ, ← ih,
      Measure.map_smul _ hψ.aemeasurable]

/-- The covariance matrix of the image of the pooled law. -/
theorem covMatrix_kSampleMix_map (r : Fin K → ℝ) (P : Fin K → Measure α)
    {ψ : α → EuclideanSpace ℝ (Fin d)} (hψ : Measurable ψ) :
    covMatrix (kSampleMix r fun j => (P j).map ψ) id = covMatrix (kSampleMix r P) ψ := by
  ext a b
  simp only [covMatrix, Matrix.of_apply]
  rw [kSampleMix_map r P hψ, covariance_map (by fun_prop) (by fun_prop) hψ.aemeasurable]
  rfl

end MixMap

/-! ### The resampling processes of a pool of `K` samples in `ℓ^∞(𝓕)` -/

section PoolLimits

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ} {X : Fin K → ℕ → Ω → 𝒳}

/-- **Almost sure marginal convergence of the resampling laws of a pool of `K` samples**, at
finitely many members `φ₁, …, φ_d ∈ 𝓕` with `φᵢ ∈ L₂(Pⱼ)` for every `j`: the one-sample bootstrap
law converges to `N(0, Cov_H)`, and the permutation law with `k ≤ N`, `k/N → κ` to
`N(0, (1 − κ) Cov_H)`, `H = ∑ⱼ rⱼ Pⱼ`. -/
private theorem ae_tendsto_dBL_map_coordVec_kSamplePool [NeZero K]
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

/-- The bounded Lipschitz distance between a marginal of the bootstrap law of the pooled sample
and a fixed law is measurable in the data. -/
private theorem measurable_dBL_map_coordVec_poolBootLawLInf (hX : ∀ j i, Measurable (X j i))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ} (φ : Fin d → 𝓕)
    (hφm : ∀ i, Measurable (φ i : 𝒳 → ℝ)) (n : Fin K → ℕ) (k : ℕ)
    (L : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure L] :
    Measurable fun ω => dBL ((poolBootLawLInf hG (kSamplePool n fun j s => X j s ω) k).map
      (coordVec φ)) L := by
  have hψ := measurable_toLp_coord φ hφm
  simp only [map_coordVec_poolBootLawLInf, resampleMeanLaw]
  refine measurable_dBL_unifLaw _ (measurable_pi_iff.2 fun J => ?_)
  simp only [resampleMean]
  have hz : ∀ t, Measurable fun ω =>
      (WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) (kSamplePool n (fun j s => X j s ω) t) :
        EuclideanSpace ℝ (Fin d)) := fun t => hψ.comp (hX _ _)
  exact (Finset.measurable_sum _ fun j _ => (hz _).sub
    ((Finset.measurable_sum _ fun t _ => hz t).const_smul
      (((∑ q, n q : ℕ) : ℝ)⁻¹))).const_smul ((√(k : ℝ))⁻¹)

/-- The bounded Lipschitz distance between a marginal of the permutation law of the pooled
sample and a fixed law is measurable in the data. -/
private theorem measurable_dBL_map_coordVec_permLawLInf (hX : ∀ j i, Measurable (X j i))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ} (φ : Fin d → 𝓕)
    (hφm : ∀ i, Measurable (φ i : 𝒳 → ℝ)) (n : Fin K → ℕ) {k : ℕ} (hk : k ≤ ∑ q, n q)
    (L : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure L] :
    Measurable fun ω => dBL ((permLawLInf hG (kSamplePool n fun j s => X j s ω) hk).map
      (coordVec φ)) L := by
  have hψ := measurable_toLp_coord φ hφm
  simp only [map_coordVec_permLawLInf]
  refine measurable_dBL_unifLaw _ (measurable_pi_iff.2 fun σ => ?_)
  simp only [resampleMean]
  have hz : ∀ t, Measurable fun ω =>
      (WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) (kSamplePool n (fun j s => X j s ω) t) :
        EuclideanSpace ℝ (Fin d)) := fun t => hψ.comp (hX _ _)
  exact (Finset.measurable_sum _ fun j _ => (hz _).sub
    ((Finset.measurable_sum _ fun t _ => hz t).const_smul
      (((∑ q, n q : ℕ) : ℝ)⁻¹))).const_smul ((√(k : ℝ))⁻¹)

omit [IsProbabilityMeasure μ] in
/-- Differences of members of `𝓕` close in `∑ⱼ ‖·‖_{Pⱼ,2}` lie in every `𝓕_{Pⱼ,δ}`. -/
private theorem sub_mem_iInter_pairDiff (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {δ : ℝ}
    (s t : 𝓕) (hst : ∑ j, l2Dist (μ.map (X j 0)) 𝓕 s t < δ) :
    ((s : 𝒳 → ℝ) - t) ∈ ⋂ j, pairDiff 𝓕 (μ.map (X j 0)) δ := by
  have hρj : ∀ j a b, l2Dist (μ.map (X j 0)) 𝓕 a b ≤ ∑ q, l2Dist (μ.map (X q 0)) 𝓕 a b :=
    fun j a b => Finset.single_le_sum (f := fun q => l2Dist (μ.map (X q 0)) 𝓕 a b)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  exact Set.mem_iInter.2 fun j => sub_mem_pairDiff_of_l2Dist_le hpm.1 (hGP j) hG (hρj j) s t hst

/-- **Theorem 3.8.6 for a pool of `K` samples with different laws** (van der Vaart and Wellner
(2023), p. 511, under alternatives, for `K` samples): let `X_{j,0}, X_{j,1}, …` be i.i.d. with
law `Pⱼ` for each `j < K` (no independence between the samples is used), `𝓕` pointwise
measurable with an envelope `G ∈ L₂(Pⱼ)` for every `j`, finite `L₂(Pⱼ)`-nets (`hnet`) and the
Rademacher equicontinuity in mean (`hrad`, a consequence of the Donsker property; see
`exists_poolBootLawLInf_kSamplePool_limit_of_donsker`) under every `Pⱼ`. Let every `nⱼ → ∞`
along a countably generated filter with `nⱼ/N → rⱼ` (`N = ∑ⱼ nⱼ`) and resample sizes `k ≥ c N`,
`c > 0`. Let `ν` be a Borel law on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)` of the `H`-Brownian
bridge, `H = ∑ⱼ rⱼ Pⱼ`, almost all of whose paths are uniformly continuous for
`∑ⱼ ‖f − g‖_{Pⱼ,2}`. Then the conditional law of the one-sample bootstrap process
`√k(ℙ̂_{k,N} − ℍ_N)` of the pooled sample converges to `ν` in outer probability. -/
theorem condWeakConvOuterProb_poolBootLawLInf_kSamplePool [NeZero K]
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
    CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (k i)) l ν := by
  have hf2 : ∀ j, ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X j 0)) := fun j f hf =>
    memLp_two_of_envelope hpm (hGP j) hG hf
  refine condWeakConvOuterProb_of_marginals_of_osc (D := Set.univ) ?_ ?_ hνc ?_ ?_
  · filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi ω
    have : Nonempty (Fin (k i) → Fin (∑ q, n i q)) := ⟨fun _ => ⟨0, lt_of_lt_of_le hi
      (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0))⟩⟩
    infer_instance
  · intro δ hδ
    obtain ⟨d, φ, hφ⟩ := exists_finite_sum_l2Dist_net hnet hδ
    exact ⟨d, φ, fun _ => Set.mem_univ _, hφ⟩
  · intro d φ _ ε hε
    have hφm : ∀ i, Measurable (φ i : 𝒳 → ℝ) := fun i => hpm.1 _ (φ i).2
    refine tendsto_measure_lt_of_ae_tendsto (fun i =>
      measurable_dBL_map_coordVec_poolBootLawLInf hX hG φ hφm (n i) (k i) _) ?_ hε
    filter_upwards [ae_tendsto_dBL_map_coordVec_kSamplePool hX hXind hXid hG φ hφm
      (fun j i => hf2 j _ (φ i).2) hn hr hc hkc] with ω hω
    rw [hνm]
    exact hω.1
  · intro ε hε η hη
    obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_resampleSupMean_kSamplePool_le hX hXind
      hXid hpm hGP hG hrad hn hc hkc hε hη
    refine ⟨δ, hδ, hev.mono fun i hi => (measure_mono fun ω hω => ?_).trans hi⟩
    exact lt_of_lt_of_le hω (lintegral_osc_poolBootLawLInf_le hG
      (fun s t hst => sub_mem_iInter_pairDiff hpm hGP hG s t hst) _ _)

/-- **Theorem 3.8.1 for a pool of `K` samples with different laws** (van der Vaart and Wellner
(2023), p. 508, under alternatives, for `K` samples): under the hypotheses of
`condWeakConvOuterProb_poolBootLawLInf_kSamplePool`, for subsample sizes `c N ≤ k ≤ N` with
`k/N → κ`, and `ν` with the marginals `N(0, (1 − κ) Cov_H)` of `√(1 − κ) 𝔾_H`, the conditional
law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` of the pooled sample converges to `ν` in
outer probability. The equicontinuity step is Hoeffding's comparison with sampling with
replacement (`lintegral_osc_permLawLInf_le_resampleSupMean`). -/
theorem condWeakConvOuterProb_permLawLInf_kSamplePool [NeZero K]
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
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (kSamplePool (n i) fun j s => X j s ω) (hkN i)) l ν := by
  have hf2 : ∀ j, ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X j 0)) := fun j f hf =>
    memLp_two_of_envelope hpm (hGP j) hG hf
  refine condWeakConvOuterProb_of_marginals_of_osc (D := Set.univ)
    (Eventually.of_forall fun _ _ => inferInstance) ?_ hνc ?_ ?_
  · intro δ hδ
    obtain ⟨d, φ, hφ⟩ := exists_finite_sum_l2Dist_net hnet hδ
    exact ⟨d, φ, fun _ => Set.mem_univ _, hφ⟩
  · intro d φ _ ε hε
    have hφm : ∀ i, Measurable (φ i : 𝒳 → ℝ) := fun i => hpm.1 _ (φ i).2
    refine tendsto_measure_lt_of_ae_tendsto (fun i =>
      measurable_dBL_map_coordVec_permLawLInf hX hG φ hφm (n i) (hkN i) _) ?_ hε
    filter_upwards [ae_tendsto_dBL_map_coordVec_kSamplePool hX hXind hXid hG φ hφm
      (fun j i => hf2 j _ (φ i).2) hn hr hc hkc] with ω hω
    rw [hνm]
    exact hω.2 hkN κ hκ
  · intro ε hε η hη
    obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_resampleSupMean_kSamplePool_le hX hXind
      hXid hpm hGP hG hrad hn hc hkc hε hη
    refine ⟨δ, hδ, hev.mono fun i hi => (measure_mono fun ω hω => ?_).trans hi⟩
    exact lt_of_lt_of_le hω (lintegral_osc_permLawLInf_le_resampleSupMean hG
      (fun s t hst => sub_mem_iInter_pairDiff hpm hGP hG s t hst) _ _)

/-- **The tight Brownian bridge of the pooled law of `K` laws from the Donsker properties**
(van der Vaart and Wellner (2023), p. 508, for `K` samples): for i.i.d. sequences
`X_{j,·}` with laws `Pⱼ`, a nonempty pointwise measurable class with an envelope `G ∈ L₂(Pⱼ)`
that satisfies the library's `L₂` Donsker conditions under every `Pⱼ` (finite `L₂`-nets,
asymptotic `L₂`-equicontinuity of the empirical processes), and weights `rⱼ ≥ 0` with
`∑ⱼ rⱼ = 1`, there is a tight Borel law on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)`,
`H = ∑ⱼ rⱼ Pⱼ`, almost all of whose paths are uniformly continuous for `∑ⱼ ‖f − g‖_{Pⱼ,2}`. -/
theorem exists_kSampleMix_bridge_of_donsker [NeZero K] [Nonempty 𝓕]
    (hX : ∀ j i, Measurable (X j i)) (hXind : ∀ j, iIndepFun (X j) μ)
    (hXid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (μ.map (X j 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε)
    (haec : ∀ j, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X j 0)) (f - g) (fun i : Fin m => X j i ω)|} ≤ η)
    {r : Fin K → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, ∑ j, l2Dist (μ.map (X j 0)) 𝓕 a b < δ →
        |z a - z b| ≤ ε) ∧
      ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r fun j => μ.map (X j 0))
          fun x => WithLp.toLp 2 fun i => (φ i : 𝒳 → ℝ) x) := by
  have : ∀ j, IsProbabilityMeasure (μ.map (X j 0)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hX j 0).aemeasurable).2 inferInstance
  choose νP hνP htP hcP hmP using fun j => exists_smul_donskerLimit (hX j) (hXind j) (hXid j)
    hpm (hGP j) hG (hnet j) (haec j) 1
  have : ∀ j, IsProbabilityMeasure (νP j) := hνP
  simp only [one_pow, one_smul] at hmP
  exact exists_kSampleMix_bridge hpm.1 hGP hG htP hcP hmP hr0 hr1

/-- **Theorem 3.8.6 for `K` samples with different laws, with the limit constructed** (van der
Vaart and Wellner (2023), p. 511, under alternatives, for `K` samples): under the library's `L₂`
Donsker conditions under every `Pⱼ` (with pointwise measurability and an envelope in every
`L₂(Pⱼ)`), with every `nⱼ → ∞` and `nⱼ/N → rⱼ` along a countably generated filter, there is a
tight Borel law `ν` on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)` of the `H`-Brownian bridge,
`H = ∑ⱼ rⱼ Pⱼ`, such that for every resample size `k ≥ c N` (`c > 0`) the conditional law of the
one-sample bootstrap process `√k(ℙ̂_{k,N} − ℍ_N)` of the pooled sample converges to `ν` in outer
probability. The book treats two samples, `k = m`, `λ ∈ (0, 1)`. -/
theorem exists_poolBootLawLInf_kSamplePool_limit_of_donsker [NeZero K] [Nonempty 𝓕]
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
        CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
          (kSamplePool (n i) fun j s => X j s ω) (k i)) l ν := by
  obtain ⟨hr0, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  obtain ⟨ν, hνp, htν, hνc, hνm⟩ := exists_kSampleMix_bridge_of_donsker hX hXind hXid hpm hGP
    hG hnet haec hr0 hr1
  have := hνp
  refine ⟨ν, hνp, htν, hνm, fun k c hc hkc => ?_⟩
  exact condWeakConvOuterProb_poolBootLawLInf_kSamplePool hX hXind hXid hpm hGP hG hnet
    (fun j => exists_lintegral_radSupMean_pairDiff_le_of_donsker (hX j) (hXind j) (hXid j) hpm
      (hGP j) hG (haec j)) hn hr hc hkc hνc hνm

/-- **Theorem 3.8.1 for `K` samples with different laws, with the limit constructed** (van der
Vaart and Wellner (2023), p. 508, under alternatives, for `K` samples): under the hypotheses of
`exists_poolBootLawLInf_kSamplePool_limit_of_donsker`, for subsample sizes `c N ≤ k ≤ N`
(`c > 0`) with `k/N → κ`, there is a tight Borel law `ν` on `ℓ^∞(𝓕)` with the marginals
`N(0, (1 − κ) Cov_H)` (the law of `√(1 − κ) 𝔾_H`, `H = ∑ⱼ rⱼ Pⱼ`) such that the conditional law
of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` of the pooled sample converges to `ν` in outer
probability. For the `j`th permutation block, `k = nⱼ` and `κ = rⱼ`. -/
theorem exists_permLawLInf_kSamplePool_limit_of_donsker [NeZero K] [Nonempty 𝓕]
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
      CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
        (kSamplePool (n i) fun j s => X j s ω) (hkN i)) l ν := by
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
  exact condWeakConvOuterProb_permLawLInf_kSamplePool hX hXind hXid hpm hGP hG hnet
    (fun j => exists_lintegral_radSupMean_pairDiff_le_of_donsker (hX j) (hXind j) (hXid j) hpm
      (hGP j) hG (haec j)) hkN hn hr hc hkc hκ hνc hνm

end PoolLimits

/-! ### `K` samples: every hypothesis of the consistency theorems discharged -/

section KSamples

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ}

/-- The `j`th sample of `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)` is an i.i.d. sequence. -/
private theorem iIndepFun_eval_pi_canonLaw_pool (P : Fin K → Measure 𝒳)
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
private theorem map_eval_pi_canonLaw_pool (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (t : ℕ) :
    (Measure.pi fun q => canonLaw (P q)).map (fun ω : Fin K → ℕ → 𝒳 => ω j t) = P j := by
  rw [show (fun ω : Fin K → ℕ → 𝒳 => ω j t) = canonSample t ∘ Function.eval j from rfl,
    ← Measure.map_map (measurable_canonSample t) (measurable_pi_apply j),
    (measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq, map_canonSample]

/-- Events in the `j`th sample: outer probabilities are at most those under `Pⱼ^∞`. -/
private theorem measure_eval_preimage_le_pool (P : Fin K → Measure 𝒳)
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

/-- If `nⱼ/N → rⱼ > 0`, then eventually `(rⱼ/2) N ≤ nⱼ`. -/
private theorem eventually_half_mul_sum_le {ι : Type*} {l : Filter ι} {n : ι → Fin K → ℕ}
    {j : Fin K} {r : ℝ} (hr : Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 r))
    (hr0 : 0 < r) (hN : ∀ᶠ i in l, 0 < ∑ q, n i q) :
    ∀ᶠ i in l, r / 2 * ∑ q, (n i q : ℝ) ≤ n i j := by
  filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self hr0)), hN] with i hi hNi
  have hpos : (0 : ℝ) < ∑ q, (n i q : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hNi
  exact ((lt_div_iff₀ hpos).1 hi).le

/-- **The resampling hypotheses for `K` samples under arbitrary laws**, from the Donsker
properties under every `Pⱼ` (Theorems 3.8.6 and 3.8.1 under alternatives, for `K` samples): the
one-sample bootstrap processes and the permutation blocks of the pooled sample converge
conditionally in outer probability. -/
private theorem condWeakConv_kSample_of_donsker [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    (∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧ ∀ j,
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l ν) ∧
    ∃ ν : Fin K → Measure (LInf 𝓕), (∀ j, IsProbabilityMeasure (ν j)) ∧ ∀ j,
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l (ν j) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : Fin K → ℕ → (Fin K → ℕ → 𝒳) → 𝒳 := fun j t ω => ω j t
  have hX : ∀ j t, Measurable (X j t) := fun j t =>
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hXind : ∀ j, iIndepFun (X j) μ := fun j => iIndepFun_eval_pi_canonLaw_pool P j
  have hPX : ∀ j t, μ.map (X j t) = P j := fun j t => map_eval_pi_canonLaw_pool P j t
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
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le_pool P j {y | ∃ f ∈ 𝓕,
      ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => canonSample t y)|}).trans hm⟩
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  have hkc : ∀ j, ∀ᶠ i in l, r j / 2 * ∑ q, (n i q : ℝ) ≤ n i j := fun j =>
    eventually_half_mul_sum_le (hr j) (hr0 j) hN
  have hkN : ∀ j i, n i j ≤ ∑ q, n i q := fun j i =>
    Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)
  obtain ⟨ν, hνp, -, -, hconv⟩ := exists_poolBootLawLInf_kSamplePool_limit_of_donsker hX hXind
    hXid hpm hGP' hG hnet haec hn hr
  refine ⟨⟨ν, hνp, fun j => hconv (fun i => n i j) (r j / 2) (half_pos (hr0 j)) (hkc j)⟩, ?_⟩
  have hblock : ∀ j, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      CondWeakConvOuterProb μ
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l ν := by
    intro j
    obtain ⟨ν, hνp, -, -, h⟩ := exists_permLawLInf_kSamplePool_limit_of_donsker hX hXind hXid
      hpm hGP' hG hnet haec (k := fun i => n i j) (hkN j) hn hr (half_pos (hr0 j)) (hkc j)
      (hr j)
    refine ⟨ν, hνp, ?_⟩
    have e : (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) =
        fun i ω => permLawLInf hG (kSamplePool (n i) fun q s => X q s ω) (hkN j i) := by
      funext i ω
      exact kSampleBlockLaw_eq_permLawLInf hG (n i) _ j (hkN j i)
    rw [e]
    exact h
  choose ν hνp hν using hblock
  exact ⟨ν, hνp, hν⟩

/-- **Consistency of the bootstrap and permutation `K`-sample tests based on `‖K‖_𝓕`, with every
hypothesis discharged** (Problem 3.8.2 for any number of samples, with §§3.8.1–3.8.2 under
alternatives). On `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)`, let `𝓕` be nonempty, pointwise measurable and
`Pⱼ`-Donsker (`IsDonskerL2`) for every `j`, with an envelope `G ∈ L₂(Pⱼ)` for every `j`, and let
`Pₐ f₀ ≠ P_b f₀` for some `f₀ ∈ 𝓕`. If every `nⱼ → ∞` with `nⱼ/N → rⱼ > 0` along a countably
generated filter and `α > 0`, then `P*(‖K‖_𝓕 ≤ ĉ_α) → 0` and `P*(‖K‖_𝓕 ≤ c̃_α) → 0` for the
bootstrap and the permutation critical values. The statistic `kSampleProc hB` is formed with a
pointwise bound `hB` under an auxiliary law `R` (any law for which `𝓕` is pointwise centered
bounded); its values do not depend on `R` (`kSampleProc_apply`). -/
theorem tendsto_measure_norm_kSampleProc_le_critVal_of_donsker [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)] (hD : ∀ j, IsDonskerL2 (P j) 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : ∀ j, MemLp G 2 (P j))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) {a b : Fin K} (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α}) l
      (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α}) l
      (𝓝 0) := by
  obtain ⟨⟨ν, hνp, hboot⟩, ν', hν'p, hblock⟩ :=
    condWeakConv_kSample_of_donsker hD hpm hGP hG hn hr hr0
  have hint : ∀ j, Integrable f₀ (P j) := fun j =>
    (memLp_two_of_envelope hpm (hGP j) hG hf₀).integrable one_le_two
  exact ⟨tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal (ν := fun _ => ν) hB hG hf₀
      (hpm.1 f₀ hf₀) (hint a) (hint b) hab (hn a) (hn b) hboot hα,
    tendsto_measure_norm_kSampleProc_le_kSamplePermCritVal (ν := ν') hB hG hf₀
      (hpm.1 f₀ hf₀) (hint a) (hint b) hab (hn a) (hn b) hblock hα⟩

/-- **Consistency of the bootstrap and permutation pairwise `K`-sample tests, with every
hypothesis discharged** (Problem 3.8.3 for any number of samples): under the hypotheses of
`tendsto_measure_norm_kSampleProc_le_critVal_of_donsker`, for every statistic `S` of the
pairwise array with `|x(i, j, f)| ≤ S x` for `i ≠ j` and `S ≤ C ‖·‖` (`C > 0`), e.g. `‖·‖` and
`kSamplePairSumNorm`, `P*(S ≤ ĉ_α) → 0` and `P*(S ≤ c̃_α) → 0`. -/
theorem tendsto_measure_kSamplePairProc_le_critVal_of_donsker [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)] (hD : ∀ j, IsDonskerL2 (P j) 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : ∀ j, MemLp G 2 (P j))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) {a b : Fin K} (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) {S : LInf (Fin K × Fin K × 𝓕) → ℝ}
    (hSlow : ∀ x (p : Fin K × Fin K × 𝓕), p.1 ≠ p.2.1 → |x p| ≤ S x) {C : ℝ} (hC : 0 < C)
    (hSup : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) S α}) l (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) S α}) l (𝓝 0) := by
  obtain ⟨⟨ν, hνp, hboot⟩, ν', hν'p, hblock⟩ :=
    condWeakConv_kSample_of_donsker hD hpm hGP hG hn hr hr0
  have hint : ∀ j, Integrable f₀ (P j) := fun j =>
    (memLp_two_of_envelope hpm (hGP j) hG hf₀).integrable one_le_two
  have hN : Tendsto (fun i => ∑ q, n i q) l atTop :=
    tendsto_atTop_mono (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ a)) (hn a)
  have hnab := tendsto_mul_div_sum_atTop hN hr (hr0 a) (hr0 b)
  exact ⟨tendsto_measure_kSamplePairProc_le_kSamplePairBootCritVal (ν := fun _ => ν) hB hG
      hf₀ (hpm.1 f₀ hf₀) (hint a) (hint b) hab hnab hboot hSlow hC hSup hα,
    tendsto_measure_kSamplePairProc_le_kSamplePairPermCritVal (ν := ν') hB hG hf₀
      (hpm.1 f₀ hf₀) (hint a) (hint b) hab hnab hblock hSlow hC hSup hα⟩

end KSamples

/-! ### Non-vacuity: three samples from three different laws -/

section Examples

/-- The facts about the class of rational half-line indicators used below. -/
private theorem ratHalfLineClass_facts_pool :
    Nonempty ratHalfLineClass ∧ IsPointwiseMeasurable ratHalfLineClass ∧
      (∀ (R : Measure ℝ) [IsProbabilityMeasure R], IsDonskerL2 R ratHalfLineClass) ∧
      ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ)) ∈ ratHalfLineClass := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  refine ⟨⟨⟨_, mem_range_self (0 : ℚ)⟩⟩, ⟨hmeas, ratHalfLineClass, subset_rfl,
    countable_range _, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    fun R _ => isDonskerL2_of_l2Bracketing hmeas (ne_top_of_le_ne_top
      l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)), mem_range_self 2⟩

/-- **Non-vacuity of the `K`-sample theorems for three samples, with a genuine alternative.**
Three samples of equal sizes `i` from the three different two-point laws `P₀ = ½(δ₀ + δ₁)`,
`P₁ = ½(δ₁ + δ₂)`, `P₂ = ½(δ₂ + δ₃)`, the class of rational half-line indicators (envelope
`1`) and `α > 0`: the bootstrap and the permutation tests based on `‖K‖_𝓕`, on the pairwise
supremum and on the pairwise sum all have power tending to one. Every hypothesis of
`tendsto_measure_norm_kSampleProc_le_critVal_of_donsker` and
`tendsto_measure_kSamplePairProc_le_critVal_of_donsker` is discharged; the limits of the
resampling laws are the `H`-Brownian bridge and `√(2/3)` times it, `H = ⅓(P₀ + P₁ + P₂)`. -/
theorem tendsto_measure_kSample_le_critVal_shiftedTwoPoint_three {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3)))
          (fun _ : Fin 3 => i) ω‖ ≤
        kSampleBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 3 => i) ω)
          (fun _ : Fin 3 => i) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3)))
          (fun _ : Fin 3 => i) ω‖ ≤
        kSamplePermCritVal ratHalfLineClass_le_one (fun _ : Fin 3 => i)
          (kSamplePool (fun _ : Fin 3 => i) ω) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω‖ ≤
        kSamplePairBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 3 => i) ω)
          (fun _ : Fin 3 => i) (‖·‖) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω‖ ≤
        kSamplePairPermCritVal ratHalfLineClass_le_one (fun _ : Fin 3 => i)
          (kSamplePool (fun _ : Fin 3 => i) ω) (‖·‖) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | kSamplePairSumNorm (kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω) ≤
        kSamplePairBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 3 => i) ω)
          (fun _ : Fin 3 => i) kSamplePairSumNorm α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | kSamplePairSumNorm (kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω) ≤
        kSamplePairPermCritVal ratHalfLineClass_le_one (fun _ : Fin 3 => i)
          (kSamplePool (fun _ : Fin 3 => i) ω) kSamplePairSumNorm α}) atTop (𝓝 0) := by
  obtain ⟨hne, hpm, hD, hf₀⟩ := ratHalfLineClass_facts_pool
  have hab := integral_indicator_Ici_two_shiftedTwoPointLaw_ne (0 : Fin 3) 1 rfl rfl
  have hn : ∀ j : Fin 3, Tendsto (fun i : ℕ => (fun _ : Fin 3 => i) j) atTop atTop :=
    fun _ => tendsto_id
  have hr : ∀ j : Fin 3, Tendsto (fun i : ℕ => (((fun _ : Fin 3 => i) j : ℕ) : ℝ) /
      ∑ q : Fin 3, (((fun _ : Fin 3 => i) q : ℕ) : ℝ)) atTop (𝓝 (1 / 3)) := by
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
  have hB := isPointwiseCenteredBounded_ratHalfLineClass (shiftedTwoPointLaw (0 : Fin 3))
  have hK := tendsto_measure_norm_kSampleProc_le_critVal_of_donsker (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB hf₀ hab hn hr hr0 hα
  have hsup := tendsto_measure_kSamplePairProc_le_critVal_of_donsker (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB hf₀ hab hn hr hr0 (S := (‖·‖))
    (fun x p _ => abs_apply_le_norm x p) one_pos (fun x => (one_mul ‖x‖).symm.le) hα
  have hsum := tendsto_measure_kSamplePairProc_le_critVal_of_donsker (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB hf₀ hab hn hr hr0 (S := kSamplePairSumNorm)
    (fun x p hp => abs_apply_le_kSamplePairSumNorm x hp) (C := ((3 : ℕ) : ℝ) ^ 2 + 1)
    (by positivity) (fun x => (kSamplePairSumNorm_le x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))) hα
  exact ⟨hK.1, hK.2, hsup.1, hsup.2, hsum.1, hsum.2⟩

end Examples

end EmpiricalProcess
