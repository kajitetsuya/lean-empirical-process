/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSampleBootstrapTests
import EmpiricalProcess.Statistics.PermutationProcessNull
import EmpiricalProcess.Statistics.GaussianUpperQuantile
import EmpiricalProcess.Statistics.RandomSampleSizeDonsker

/-!
# Bootstrap and permutation critical values under the null hypothesis

van der Vaart and Wellner (2023), §3.8 (pp. 506–511). Notation: samples `X₁, …, X_m` from `P`
and `Y₁, …, Y_n` from `Q` are pooled into `Z₁, …, Z_N`, `N = m + n`; `λ = lim m/N` (written `r`
in the Lean statements); `D_{m,n} = √(mn/N) ‖ℙ_m − ℚ_n‖_𝓕` is the two-sample
Kolmogorov–Smirnov statistic; `c̃_{m,n}` (3.8.3) and `ĉ_{m,n}` (p. 511) are the upper
`α`-quantiles of the conditional laws of its permutation and bootstrap versions given the
pooled sample; `c_H = inf {t : P(‖𝔾_H‖_𝓕 > t) ≤ α}` with `H = λ P + (1 − λ) Q`.

The book asserts `c̃_{m,n} → c_H` (p. 509) and `ĉ_{m,n} → c_H` (p. 511) in probability and
almost surely under the conditions of Theorems 3.8.1–3.8.2, resp. 3.8.6–3.8.7, and concludes
that the tests rejecting for `D_{m,n} > c̃_{m,n}`, resp. `D_{m,n} > ĉ_{m,n}`, have asymptotic
level `α`. The library has the reductions of these statements to the conditional convergence of
the resampling laws and to a strict crossing of the limit law at `c_H`
(`EmpiricalProcess.Statistics.TwoSampleTests`,
`EmpiricalProcess.Statistics.TwoSampleBootstrapTests`).
This file assembles them under the null hypothesis `P = Q` (where `H = P`) with **no assumed
step**: the limit law is constructed, the conditional convergence comes from the library's
Theorems 3.8.1–3.8.2 and 3.8.6–3.8.7, and the strict crossing from Corollary A.2.10
(`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`).

## Main results

* `exists_poolBootLawLInf_limit_of_donsker`: **Theorems 3.8.6 and 3.8.7 under the null
  hypothesis, with the limit constructed**: one tight law `ν` (the law of `𝔾_P`) to which the
  conditional laws of `√k(ℙ̂_{k,N} − ℍ_N)` converge, in outer probability and almost surely, for
  every resample size `k ≥ c N`, `c > 0`.
* `tendsto_bootCritVal_of_donsker`: **`ĉ_{m,n} → c_P` in outer probability and almost surely**;
  `tendsto_measure_bootCritVal_lt_of_donsker`: **`P*(T_{m,n} > ĉ_{m,n}) → α`** for any
  statistic `T_{m,n}` with the limit law `‖𝔾_P‖_𝓕`, if `𝔾_P` is not degenerate.
* `tendsto_permCritVal_ksStat_of_donsker`: **`c̃_{m,n} → c_P` in outer probability and almost
  surely**; `tendsto_measure_permCritVal_lt_of_donsker`: **`P*(T_{m,n} > c̃_{m,n}) → α`**.
* `ne_dirac_zero_of_map_coordVec_eq`: a law with a non-degenerate centered normal marginal is not
  `δ₀`; it discharges the non-degeneracy hypothesis.
* `tendsto_critVal_ratHalfLine`: non-vacuity with a non-degenerate limit, the
  Kolmogorov–Smirnov class of rational half-line indicators for every law `P` on `ℝ` with a
  half-line of positive variance (e.g. `variance_indicator_Ici_one_twoPoint_pos`).

## Relation to the book

* This file treats the null hypothesis `P = Q`. Under an alternative the bootstrap limit is
  the `H`-Brownian bridge for the mixture `H = λ P + (1 − λ) Q`; it is constructed, and the
  convergence of the critical values and the consistency of both tests are proved with no
  assumed step, in `EmpiricalProcess.Statistics.TwoSampleAlternatives`.
* The positive density of `‖𝔾_H‖_𝓕` (Beran and Millar (1986), p. 509) is replaced by
  Corollary A.2.10 (no atoms and strict increase of the distribution function of the norm),
  which gives the strict crossing at every `α ∈ (0, 1)`. The exact level `α` needs `𝔾_P ≠ 0`
  (for `𝔾_P = 0`, i.e. every `f ∈ 𝓕` constant `P`-almost surely, the limit law has an atom at
  `c_P = 0`).
* The class conditions are those of the library's Theorems 3.8.1–3.8.2 and 3.8.6–3.8.7:
  pointwise measurability, an envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets and asymptotic
  `L₂(P)`-equicontinuity of the empirical processes of both samples, and a countably generated
  filter. The two samples need not be independent. `λ ∈ (0, 1)` as in the book; it makes both
  resample sizes `m` and `n` of order `N` and keeps the scale `(1 − λ_N)^{-1/2}` of the
  permutation statistic bounded.
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistics or critical values is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Nets

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **A countable net set from finite `L₂(P)`-nets**: if `𝓕` has a finite `L₂(P)`-net at every
radius, then some countable `D ⊆ 𝓕` contains, for every `δ > 0`, a finite `δ`-net in the
uncentred `L₂(P)` distance `l2Dist`. -/
theorem exists_countable_l2Dist_net
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) :
    ∃ D : Set 𝓕, D.Countable ∧ ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧
      ∀ t, ∃ j, l2Dist P 𝓕 t (φ j) < δ := by
  choose S hS hSnet using fun q : ℕ => hnet (1 / ((q : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨{t : 𝓕 | (t : 𝒳 → ℝ) ∈ ⋃ q, (S q : Set (𝒳 → ℝ))},
    (countable_iUnion fun q => (S q).countable_toSet).preimage Subtype.val_injective,
    fun δ hδ => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  refine ⟨(S q).card, fun j => ⟨((S q).equivFin.symm j : 𝒳 → ℝ), hS q ((S q).equivFin.symm j).2⟩,
    fun j => mem_iUnion.2 ⟨q, Finset.mem_coe.2 ((S q).equivFin.symm j).2⟩, fun t => ?_⟩
  obtain ⟨g, hg, hlt⟩ := hSnet q t t.2
  refine ⟨(S q).equivFin ⟨g, hg⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact lt_trans (ENNReal.toReal_lt_of_lt_ofReal hlt) hq

end Nets

section Sizes

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

/-- `m ≥ (r/2) N` eventually when `m/N → r > 0`. -/
theorem eventually_half_mul_add_le_left (hm : Tendsto m l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) :
    ∀ᶠ i in l, r / 2 * ((m i : ℝ) + n i) ≤ m i := by
  filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self hr0)), hm.eventually_gt_atTop 0]
    with i hi hmi
  have hpos : (0 : ℝ) < m i + n i := by
    have : (0 : ℝ) < m i := by exact_mod_cast hmi
    positivity
  rw [lt_div_iff₀ hpos] at hi
  exact hi.le

/-- `n ≥ ((1 − r)/2) N` eventually when `m/N → r < 1`. -/
theorem eventually_half_mul_add_le_right (hm : Tendsto m l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr1 : r < 1) :
    ∀ᶠ i in l, (1 - r) / 2 * ((m i : ℝ) + n i) ≤ n i := by
  filter_upwards [hr.eventually (gt_mem_nhds (show r < (1 + r) / 2 by linarith)),
    hm.eventually_gt_atTop 0] with i hi hmi
  have hpos : (0 : ℝ) < m i + n i := by
    have : (0 : ℝ) < m i := by exact_mod_cast hmi
    positivity
  rw [div_lt_iff₀ hpos] at hi
  linarith

end Sizes

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The covariance matrices of a class with an `L₂(P)` envelope are positive semidefinite. -/
theorem posSemidef_covMatrix_of_envelope (hX0 : Measurable (X 0))
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ} (φ : Fin d → 𝓕) :
    (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef := by
  rw [← empiricalCovMatrix_eq_covMatrix_map hX0 fun j => hpm.1 _ (φ j).2]
  exact posSemidef_empiricalCovMatrix fun j =>
    (memLp_comp_of_envelope hX0 hGP (hpm.1 _ (φ j).2) (hG _ (φ j).2)).2

/-- **Theorems 3.8.6 and 3.8.7 under the null hypothesis, with the limit constructed**
(van der Vaart and Wellner (2023), p. 511): let `X` and `Y` be i.i.d. sequences with the same
law `P` (`μ.map (Y 0) = μ.map (X 0)`; no independence between them), let `𝓕` be pointwise
measurable with an envelope `G ∈ L₂(P)` and satisfy the library's `L₂` Donsker conditions
(finite `L₂(P)`-nets and asymptotic equicontinuity of the empirical processes of both samples),
and let `m, n → ∞` with `m/N → r` along a countably generated filter. Then there is a tight
Borel law `ν` on `ℓ^∞(𝓕)` with `‖·‖_{P,2}`-uniformly continuous paths and the marginals
`N(0, Cov_P)` of the `P`-Brownian bridge such that, for every resample size `k` with
`k ≥ c (m + n)` eventually (`c > 0`), the conditional law of the two-sample bootstrap process
`√k(ℙ̂_{k,N} − ℍ_N)` given the pooled sample converges to `ν` in outer probability
(Theorem 3.8.6) and almost surely (Theorem 3.8.7, in the library's form).

Relative to the book: `P = Q` (the book allows `P ≠ Q`, with limit `𝔾_H`); any resample size
of order `N` (the book: `k = m`) and `r ∈ [0, 1]`; the class conditions of
`condWeakConvOuterProb_poolBootLawLInf_of_donsker`. Non-vacuity:
`tendsto_critVal_ratHalfLine`. -/
theorem exists_poolBootLawLInf_limit_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hYX : μ.map (Y 0) = μ.map (X 0))
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist (μ.map (X 0)) 𝓕 a b < δ →
        |z a - z b| ≤ ε) ∧
      ∀ (k : ι → ℕ) (c : ℝ), 0 < c → (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) →
        CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν ∧
        ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
            (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := mem_Icc_of_tendsto_div_add hr
  obtain ⟨ν, hνp, htight, hνc, hνm⟩ :=
    exists_smul_donskerLimit hX hXind hXid hpm hGP hG hnet haecP 1
  have : IsProbabilityMeasure ν := hνp
  simp only [one_pow, one_smul] at hνm
  have hGQ : MemLp G 2 (μ.map (Y 0)) := hYX ▸ hGP
  have hρQ : ∀ a b, l2Dist (μ.map (Y 0)) 𝓕 a b ≤ l2Dist (μ.map (X 0)) 𝓕 a b := fun a b => by
    rw [hYX]
  obtain ⟨D, hD, hnetD⟩ := exists_countable_l2Dist_net hnet
  have hνm' : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
    intro d φ
    rw [hYX, twoSampleMix_self hr0 hr1]
    exact hνm d φ
  refine ⟨ν, hνp, htight, hνm, hνc, fun k c hc hkc => ⟨?_, ?_⟩⟩
  · exact condWeakConvOuterProb_poolBootLawLInf_of_donsker hX hXind hXid hY hYind hYid hpm hGP
      hGQ hG haecP haecQ hm hn hr hc hkc (fun a b => le_rfl) hρQ hnetD hνc hνm'
  · exact ae_tendsto_dBL_poolBootLawLInf_of_donsker hX hXind hXid hY hYind hYid hpm hGP hGQ hG
      haecP haecQ hm hn hr hc hkc (fun a b => le_rfl) hρQ hD hnetD hνc hνm'

/-- **Convergence of the bootstrap critical values under the null hypothesis, with no assumed
step** (van der Vaart and Wellner (2023), p. 511: "`ĉ_{m,n} → c_H` … in probability and almost
surely, respectively"). Under the hypotheses of `exists_poolBootLawLInf_limit_of_donsker`, with
`m/N → r ∈ (0, 1)` and `α ∈ (0, 1)`, let `ν` be the law of a tight `P`-Brownian bridge on
`ℓ^∞(𝓕)` (tight, with marginals `N(0, Cov_P)`; it exists by
`exists_poolBootLawLInf_limit_of_donsker` and is unique by Lemma 1.5.3) and
`c_P = upperQuantile (ν ∘ ‖·‖⁻¹) α` its upper `α`-quantile in norm. Then the two-sample
bootstrap critical value `ĉ_{m,n}` (`bootCritVal`) converges to `c_P` in outer probability and
for almost every data sequence.

The proof assembles Theorems 3.8.6–3.8.7 for the resample sizes `k = m` and `k = n`
(`exists_poolBootLawLInf_limit_of_donsker`), the identification of the limit of
`D̂_{m,n}` with `‖𝔾_P‖_𝓕` (`isPairNormLaw_map_norm_of_gaussian`), the strict crossing of
Corollary A.2.10 (`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`) and the continuity
of upper quantiles (`tendstoOuterProb_bootCritVal`, `ae_tendsto_bootCritVal`). Relative to the
book: `P = Q`; Corollary A.2.10 in place of the positive density of `‖𝔾_H‖`; the library's class
conditions (see the module docstring). Non-vacuity: `tendsto_critVal_ratHalfLine`. -/
theorem tendsto_bootCritVal_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hYX : μ.map (Y 0) = μ.map (X 0))
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoOuterProb μ (fun i ω => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun i => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨ν₀, hν₀p, ht₀, hm₀, -, hconv⟩ := exists_poolBootLawLInf_limit_of_donsker hX hXind
    hXid hY hYind hYid hYX hpm hGP hG hnet haecP haecQ hm hn hr
  have : IsProbabilityMeasure ν₀ := hν₀p
  have heq : ν = ν₀ :=
    measure_eq_of_map_coordVec_eq_of_isTight htν ht₀ fun k c => by rw [hνm, hm₀]
  subst heq
  obtain ⟨h₁, h₁'⟩ := hconv m (r / 2) (by positivity)
    (eventually_half_mul_add_le_left hm hr hr0)
  obtain ⟨h₂, h₂'⟩ := hconv n ((1 - r) / 2) (by linarith)
    (eventually_half_mul_add_le_right hm hr hr1)
  have := isProbabilityMeasure_map_norm ν
  have hL : IsPairNormLaw (ν.map (‖·‖)) ν ν (√(1 - r)) (√r) :=
    isPairNormLaw_map_norm_of_gaussian htν
      (fun k c => ⟨_, posSemidef_covMatrix_of_envelope (hX 0) hpm hGP hG c, hνm k c⟩)
      (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr0.le]; ring)
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  exact ⟨tendstoOuterProb_bootCritVal hG hm hr h₁ h₂ hL hc,
    ae_tendsto_bootCritVal hG hm hr h₁' h₂' hL hc⟩

/-- **Exact asymptotic level `α` of the two-sample bootstrap test under the null hypothesis**
(van der Vaart and Wellner (2023), pp. 506 and 511): under the hypotheses of
`tendsto_bootCritVal_of_donsker`, if `ν ≠ δ₀` (some `f ∈ 𝓕` is not `P`-a.s. constant; see
`ne_dirac_zero_of_map_coordVec_eq`) and the test statistics `Tᵢ` converge weakly to the law of
`‖𝔾_P‖_𝓕` (for instance `D_{m,n}` under `P = Q`, Problem 3.8.1, see
`IsDonskerL2.weakConv_twoSampleProc_null`), then `P*(Tᵢ > ĉ_{m,n}) → α`. The book's notion of
asymptotic level (p. 506) is `limsup P(D_{m,n} > ĉ_{m,n}) ≤ α`; the limit here is exact because
`‖𝔾_P‖_𝓕` has no atoms (Corollary A.2.10). -/
theorem tendsto_measure_bootCritVal_lt_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hYX : μ.map (Y 0) = μ.map (X 0))
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    (hne : ν ≠ Measure.dirac 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {T : ι → Ω → ℝ}
    (hT : WeakConv (fun _ : ι => μ) T l (ν.map (‖·‖))) :
    Tendsto (fun i => μ {ω | bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) < T i ω}) l
        (𝓝 (ENNReal.ofReal α)) := by
  have := isProbabilityMeasure_map_norm ν
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  have hatom := measure_singleton_map_norm_eq_zero_of_isTight htν (fun k c => ⟨_, hνm k c⟩) hne
    (upperQuantile (ν.map (‖·‖)) α)
  rw [← hc.measure_Ioi_eq hatom]
  exact tendsto_measure_lt_of_weakConv hT (tendsto_bootCritVal_of_donsker hX hXind hXid hY
    hYind hYid hYX hpm hGP hG hnet haecP haecQ hm hn hr hr0 hr1 htν hνm hα0 hα1).1 hatom

/-- **Convergence of the permutation critical values under the null hypothesis, with no assumed
step** (van der Vaart and Wellner (2023), p. 509: "`c̃_{m,n} → c_H` in probability and almost
surely, respectively"). Under the hypotheses of `tendsto_bootCritVal_of_donsker`, the
permutation critical value `c̃_{m,n}` (3.8.3) of the Kolmogorov–Smirnov statistic converges to
`c_P = upperQuantile (ν ∘ ‖·‖⁻¹) α` in outer probability and for almost every data sequence.

The proof takes Theorems 3.8.1–3.8.2 with the limit constructed
(`exists_permLawLInf_limit_of_donsker`, subsample size `k = m`, limit `√(1 − r) 𝔾_P`),
identifies that limit with the image of `ν` under `z ↦ √(1 − r) z` (Lemma 1.5.3), applies the
strict crossing of Corollary A.2.10 and `tendstoOuterProb_permCritVal_ksStat`,
`ae_tendsto_permCritVal_ksStat`, and cancels the scale `(1 − λ_N)^{-1/2} → (1 − r)^{-1/2}` of
`D̃_{m,n}` (p. 509). Relative to the book: as for `tendsto_bootCritVal_of_donsker`.
Non-vacuity: `tendsto_critVal_ratHalfLine`. -/
theorem tendsto_permCritVal_ksStat_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hYX : μ.map (Y 0) = μ.map (X 0))
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoOuterProb μ (fun i ω => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun i => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  obtain ⟨ν₀, hν₀p, ht₀, hm₀, -, h₁, h₁'⟩ := exists_permLawLInf_limit_of_donsker hX hXind hXid
    hY hYind hYid hYX hpm hGP hG hnet haecP haecQ hm hn (k := m)
    (fun i => Nat.le_add_right _ _) (c := r / 2) (by positivity)
    (eventually_half_mul_add_le_left hm hr hr0) hr hr
  have : IsProbabilityMeasure ν₀ := hν₀p
  set s : ℝ := √(1 - r) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsm : Continuous fun z : LInf 𝓕 => s • z := continuous_const_smul s
  have : IsProbabilityMeasure (ν.map fun z => s • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  have heq : ν₀ = ν.map fun z => s • z := by
    refine measure_eq_of_map_coordVec_eq_of_isTight ht₀ (isTight_map_of_continuous htν hsm)
      fun d φ => ?_
    have hcomp : coordVec φ ∘ (fun z : LInf 𝓕 => s • z) =
        (fun v : EuclideanSpace ℝ (Fin d) => s • v) ∘ coordVec φ := by
      funext z
      ext j
      simp [coordVec]
    rw [hm₀, Measure.map_map (continuous_coordVec φ).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul s).measurable (continuous_coordVec φ).measurable,
      hνm d φ, multivariateGaussian_map_const_smul
        (posSemidef_covMatrix_of_envelope (hX 0) hpm hGP hG φ) s, hs,
      Real.sq_sqrt (by linarith)]
  have hnorm : ν₀.map (‖·‖) = (ν.map (‖·‖)).map fun x => s * x := by
    rw [heq, Measure.map_map continuous_norm.measurable hsm.measurable,
      Measure.map_map (measurable_const_mul s) continuous_norm.measurable]
    congr 1
    funext z
    simp [Function.comp, norm_smul, abs_of_pos hs0]
  have hc₀ := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight ht₀
    (fun k c => ⟨_, hm₀ k c⟩) hα0 hα1
  have hlim : (√(1 - r))⁻¹ * upperQuantile (ν₀.map (‖·‖)) α =
      upperQuantile (ν.map (‖·‖)) α := by
    rw [hnorm, upperQuantile_map_const_mul _ _ hs0, ← hs, ← mul_assoc, inv_mul_cancel₀ hs0.ne',
      one_mul]
  have hn0 : ∀ᶠ i in l, 0 < n i := hn.eventually_gt_atTop 0
  have h₁o := tendstoOuterProb_permCritVal_ksStat (μ := μ) (X := X) (Y := Y) hG hn0 hr hr1 h₁
    hα0.le hc₀
  have h₁a := ae_tendsto_permCritVal_ksStat (μ := μ) (X := X) (Y := Y) hG hn0 hr hr1 h₁'
    hα0.le hc₀
  rw [hlim] at h₁o h₁a
  exact ⟨h₁o, h₁a⟩

/-- **Exact asymptotic level `α` of the permutation test under the null hypothesis**
(van der Vaart and Wellner (2023), p. 509: the tests are "asymptotically of level `α`"):
under the hypotheses of `tendsto_permCritVal_ksStat_of_donsker`, if `ν ≠ δ₀` and the
statistics `Tᵢ` converge weakly to the law of `‖𝔾_P‖_𝓕`, then `P*(Tᵢ > c̃_{m,n}) → α`. For
`Tᵢ = D_{m,n}` the bound `P(D_{m,n} > c̃_{m,n}) ≤ α` holds for every finite sample
(`measure_lt_permCritVal_le`); the limit here is exact. -/
theorem tendsto_measure_permCritVal_lt_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hYX : μ.map (Y 0) = μ.map (X 0))
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    (hne : ν ≠ Measure.dirac 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {T : ι → Ω → ℝ}
    (hT : WeakConv (fun _ : ι => μ) T l (ν.map (‖·‖))) :
    Tendsto (fun i => μ {ω | permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) < T i ω}) l
        (𝓝 (ENNReal.ofReal α)) := by
  have := isProbabilityMeasure_map_norm ν
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  have hatom := measure_singleton_map_norm_eq_zero_of_isTight htν (fun k c => ⟨_, hνm k c⟩) hne
    (upperQuantile (ν.map (‖·‖)) α)
  rw [← hc.measure_Ioi_eq hatom]
  exact tendsto_measure_lt_of_weakConv hT (tendsto_permCritVal_ksStat_of_donsker hX hXind hXid
    hY hYind hYid hYX hpm hGP hG hnet haecP haecQ hm hn hr hr0 hr1 htν hνm hα0 hα1).1 hatom

end Null

section NonDegenerate

/-- **A law with a non-degenerate centered normal marginal is not `δ₀`**: if
`ν ∘ (z ↦ (z(φ₁), …, z(φ_d)))⁻¹ = N(0, S)` and `xᵀ S x > 0` for some `x`, then `ν ≠ δ₀`
(compare the characteristic functions at `x`). -/
theorem ne_dirac_zero_of_map_coordVec_eq {T : Type*} {ν : Measure (LInf T)} {d : ℕ}
    {φ : Fin d → T} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hν : ν.map (coordVec φ) = multivariateGaussian 0 S) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < x.ofLp ⬝ᵥ S.mulVec x.ofLp) : ν ≠ Measure.dirac 0 := by
  rintro rfl
  have h0 : coordVec φ (0 : LInf T) = 0 := by
    ext j
    simp [coordVec]
  rw [Measure.map_dirac' (continuous_coordVec φ).measurable, h0] at hν
  have h := congrArg (fun m => charFun m x) hν
  simp only [charFun_dirac, charFun_multivariateGaussian hS, inner_zero_left,
    inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_sub] at h
  have h2 : ((Real.exp (-(x.ofLp ⬝ᵥ S.mulVec x.ofLp / 2)) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp]
    push_cast
    exact h.symm
  have h3 := Real.exp_eq_one_iff _ |>.1 (Complex.ofReal_eq_one.1 h2)
  linarith

/-- **Non-degeneracy from a positive variance**: if the marginals of `ν` are `N(0, Cov_P)` and
some `f ∈ 𝓕` has `Var_P f > 0`, then `ν ≠ δ₀`. -/
theorem ne_dirac_zero_of_variance_pos {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} {ν : Measure (LInf 𝓕)}
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hfm : AEMeasurable f P)
    (hS : (covMatrix P fun x => WithLp.toLp 2 fun _ : Fin 1 => f x).PosSemidef)
    (hv : 0 < variance f P) : ν ≠ Measure.dirac 0 := by
  refine ne_dirac_zero_of_map_coordVec_eq hS (hνm 1 fun _ => ⟨f, hf⟩)
    (x := WithLp.toLp 2 fun _ => (1 : ℝ)) ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, covMatrix, Matrix.of_apply, one_mul,
    mul_one]
  rw [show (fun ω : 𝒳 => (WithLp.toLp 2 (fun _ : Fin 1 => f ω) : EuclideanSpace ℝ (Fin 1)) 0) =
    f from rfl, covariance_self hfm]
  exact hv

end NonDegenerate

section Examples

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The coordinates of the second factor of `(𝒵 × 𝒳^∞, ρ ⊗ P^∞)` are independent. -/
theorem iIndepFun_snd_prod_canonLaw {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] :
    iIndepFun (fun i (p : 𝒵 × (ℕ → 𝒳)) => p.2 i) (ρ.prod (canonLaw P)) := by
  have e : ∀ A : Set (ℕ → 𝒳), (ρ.prod (canonLaw P)) (Prod.snd ⁻¹' A) = canonLaw P A :=
    fun A => by
      rw [show Prod.snd ⁻¹' A = (Set.univ : Set 𝒵) ×ˢ A by ext; simp, Measure.prod_prod,
        measure_univ, one_mul]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h := (iIndepFun_canonSample P).measure_inter_preimage_eq_mul S hs
  rw [show (⋂ i ∈ S, (fun p : 𝒵 × (ℕ → 𝒳) => p.2 i) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, canonSample i ⁻¹' sets i) by ext; simp [canonSample], e, h]
  exact Finset.prod_congr rfl fun i _ => (e _).symm

/-- The coordinates of the second factor of `(𝒵 × 𝒳^∞, ρ ⊗ P^∞)` have law `P`. -/
theorem map_snd_prod_canonLaw {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (ρ : Measure 𝒵) [IsProbabilityMeasure ρ] (i : ℕ) :
    (ρ.prod (canonLaw P)).map (fun p : 𝒵 × (ℕ → 𝒳) => p.2 i) = P := by
  rw [show (fun p : 𝒵 × (ℕ → 𝒳) => p.2 i) = canonSample i ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_canonSample i) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, map_canonSample]

/-- **Non-vacuity of the theorems of this file, with a non-degenerate limit**: the two-sample
Kolmogorov–Smirnov test on `ℝ` with the class of rational half-line indicators
`x ↦ 1{x ≥ q}`, two independent samples of equal sizes `m = n` from the same law `P` (the
canonical space `ℝ^∞ × ℝ^∞` under `P^∞ ⊗ P^∞`, `λ = 1/2`), and `α ∈ (0, 1)`. If some
half-line indicator has positive variance under `P` (for instance
`variance_indicator_Ici_one_twoPoint_pos`), then for the tight `P`-Brownian bridge law `ν`
the critical value `c_P = upperQuantile (ν ∘ ‖·‖⁻¹) α` is positive, the bootstrap and
permutation critical values converge to `c_P` almost surely, and both tests have exact
asymptotic level `α`: `P(D_{n,n} > ĉ_{n,n}) → α` and `P(D_{n,n} > c̃_{n,n}) → α`. Every
hypothesis of `tendsto_bootCritVal_of_donsker`, `tendsto_measure_bootCritVal_lt_of_donsker`,
`tendsto_permCritVal_ksStat_of_donsker` and `tendsto_measure_permCritVal_lt_of_donsker` is
discharged. -/
theorem tendsto_critVal_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      (∀ᵐ ω ∂(canonLaw P).prod (canonLaw P), Tendsto (fun i => bootCritVal ratHalfLineClass i i
        α (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))) atTop
          (𝓝 (upperQuantile (ν.map (‖·‖)) α))) ∧
      (∀ᵐ ω ∂(canonLaw P).prod (canonLaw P), Tendsto (fun i =>
        permCritVal (ksStat ratHalfLineClass_le_one i i) α
          (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))) atTop
            (𝓝 (upperQuantile (ν.map (‖·‖)) α))) ∧
      Tendsto (fun i => (canonLaw P).prod (canonLaw P)
        {ω | bootCritVal ratHalfLineClass i i α
          (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j)) <
            ksStat ratHalfLineClass_le_one i i
              (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop
        (𝓝 (ENNReal.ofReal α)) ∧
      Tendsto (fun i => (canonLaw P).prod (canonLaw P)
        {ω | permCritVal (ksStat ratHalfLineClass_le_one i i) α
          (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j)) <
            ksStat ratHalfLineClass_le_one i i
              (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop
        (𝓝 (ENNReal.ofReal α)) := by
  set μ := (canonLaw P).prod (canonLaw P) with hμ
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD := isDonskerL2_of_l2Bracketing hmeas hJ
  let X : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω => ω.1 j
  let Y : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω => ω.2 j
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hY : ∀ i, Measurable (Y i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have hXind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod (canonLaw P)
  have hYind : iIndepFun Y μ := iIndepFun_snd_prod_canonLaw P (canonLaw P)
  have hPX : ∀ i, μ.map (X i) = P := map_fst_canonLaw_prod (canonLaw P)
  have hPY : ∀ i, μ.map (Y i) = P := map_snd_prod_canonLaw P (canonLaw P)
  have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hPX, hPX]⟩
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hPY, hPY]⟩
  have hGP : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (μ.map (X 0)) := memLp_const 1
  have hJX : l2BracketingIntegral (μ.map (X 0)) 1 ratHalfLineClass ≠ ⊤ := by
    rw [hPX]; exact hJ
  have hJY : l2BracketingIntegral (μ.map (Y 0)) 1 ratHalfLineClass ≠ ⊤ := by
    rw [hPY]; exact hJ
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ ratHalfLineClass ∧
      ∀ f ∈ ratHalfLineClass, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    rw [hPX]; exact hD.2.1
  have haecP := fun x (hx : (0 : ℝ) < x) η (hη : (0 : ℝ≥0∞) < η) =>
    eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hXind hXid hmeas hJX hx hη
  have haecQ := fun x (hx : (0 : ℝ) < x) η (hη : (0 : ℝ≥0∞) < η) =>
    eventually_measure_empProc_le_of_l2Bracketing_sample μ Y hY hYind hYid hmeas hJY hx hη
  have hYX : μ.map (Y 0) = μ.map (X 0) := (hPY 0).trans (hPX 0).symm
  have hr := tendsto_natCast_div_add_self
  obtain ⟨ν, hνp, htν, hνm, -, -⟩ := exists_poolBootLawLInf_limit_of_donsker hX hXind hXid hY
    hYind hYid hYX hpm hGP ratHalfLineClass_le_one hnet haecP haecQ (l := atTop) (m := id)
    (n := id) tendsto_id tendsto_id hr
  have : IsProbabilityMeasure ν := hνp
  -- non-degeneracy
  have hfq : ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) ∈ ratHalfLineClass := mem_range_self q
  have hne : ν ≠ Measure.dirac 0 := by
    refine ne_dirac_zero_of_variance_pos hνm hfq (hmeas _ hfq).aemeasurable
      (posSemidef_covMatrix_of_envelope (hX 0) hpm hGP ratHalfLineClass_le_one
        fun _ : Fin 1 => ⟨_, hfq⟩) ?_
    rw [hPX]; exact hq
  -- the null limit of `D_{n,n}`
  have hB : IsPointwiseCenteredBounded P ratHalfLineClass :=
    isPointwiseCenteredBounded_of_envelope (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨νP, hνPp, htP, -, hmP, -, hwN⟩ := hD.weakConv_twoSampleProc_null hmeas
    (integrable_const 1) ratHalfLineClass_le_one hB (l := atTop) (m := id) (n := id) tendsto_id
    tendsto_id
  have : IsProbabilityMeasure νP := hνPp
  have heq : ν = νP := by
    refine measure_eq_of_map_coordVec_eq_of_isTight htν htP fun k c => ?_
    rw [hνm, hmP, empiricalCovMatrix_eq_covMatrix_map (measurable_canonSample 0)
      fun j => hmeas _ (c j).2, map_canonSample, hPX]
  subst heq
  have hT : WeakConv (fun _ : ℕ => μ) (fun i ω => ksStat ratHalfLineClass_le_one i i
      (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))) atTop (ν.map (‖·‖)) := by
    intro f
    refine (hwN f).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    congr 1
    funext ω
    rw [ksStat_append_eq_norm ratHalfLineClass_le_one hB hB (d := 0) (fun f => by simp) hi hi,
      smul_zero, add_zero]
    rfl
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hboot := tendsto_bootCritVal_of_donsker hX hXind hXid hY hYind hYid hYX hpm hGP
    ratHalfLineClass_le_one hnet haecP haecQ (l := atTop) (m := id) (n := id) tendsto_id
    tendsto_id hr hr0 hr1 htν hνm hα0 hα1
  have hperm := tendsto_permCritVal_ksStat_of_donsker hX hXind hXid hY hYind hYid hYX hpm hGP
    ratHalfLineClass_le_one hnet haecP haecQ (l := atTop) (m := id) (n := id) tendsto_id
    tendsto_id hr hr0 hr1 htν hνm hα0 hα1
  refine ⟨ν, hνp, htν, fun d φ => by rw [hνm, hPX],
    upperQuantile_map_norm_pos_of_isTight htν (fun k c => ⟨_, hνm k c⟩) hne hα0 hα1,
    hboot.2, hperm.2, ?_, ?_⟩
  · exact tendsto_measure_bootCritVal_lt_of_donsker hX hXind hXid hY hYind hYid hYX hpm hGP
      ratHalfLineClass_le_one hnet haecP haecQ (l := atTop) (m := id) (n := id) tendsto_id
      tendsto_id hr hr0 hr1 htν hνm hne hα0 hα1 hT
  · exact tendsto_measure_permCritVal_lt_of_donsker hX hXind hXid hY hYind hYid hYX hpm hGP
      ratHalfLineClass_le_one hnet haecP haecQ (l := atTop) (m := id) (n := id) tendsto_id
      tendsto_id hr hr0 hr1 htν hνm hne hα0 hα1 hT

/-- The hypothesis of `tendsto_critVal_ratHalfLine` is satisfiable: under the two-point law
`(δ₀ + δ₁)/2` the indicator of `[1, ∞)` has variance `1/4 > 0`. -/
theorem variance_indicator_Ici_one_twoPoint_pos :
    0 < variance ((Ici ((1 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ))
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)) := by
  set f : ℝ → ℝ := (Ici ((1 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ) with hfdef
  set ρ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1) with hρ
  have h0 : f 0 = 0 := by simp [hfdef]
  have h1 : f 1 = 1 := by simp [hfdef]
  have : IsProbabilityMeasure ρ := ⟨by simp [hρ, ENNReal.inv_two_add_inv_two]⟩
  have hf : MemLp f 2 ρ :=
    memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun x => by
      simp only [indicator_apply]
      split_ifs <;> norm_num)
      (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable 2
  have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ρ = 2⁻¹ * (g 0 + g 1) := fun g => by
    rw [hρ, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  rw [variance_eq_sub hf, hint, hint]
  simp only [Pi.pow_apply, h0, h1]
  norm_num

end Examples

end EmpiricalProcess
