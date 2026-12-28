/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrap

/-!
# Theorems 3.8.1–3.8.2 with the limit constructed

van der Vaart and Wellner (2023), §3.8.1, Theorems 3.8.1 and 3.8.2 (p. 508). The library states
the two theorems with no assumed step in `Statistics/CombinatorialCLT.lean`
(`condWeakConvOuterProb_permLawLInf_of_donsker_hajek`,
`ae_tendsto_dBL_permLawLInf_of_donsker_hajek`). Notation: samples `X₁, …, X_m` from `P` and
`Y₁, …, Y_n` from `Q` are pooled into `Z₁, …, Z_N`, `N = m + n`, with empirical law `ℍ_N`; the
permutation process is `√k(ℙ̃_{k,N} − ℍ_N)`, `ℙ̃_{k,N}` the empirical law of the first `k`
pooled points after a uniform random permutation; `λ = lim m/N` (written `r` in the Lean
statements), `κ = lim k/N`, and `H = λ P + (1 − λ) Q`. There the marginal convergence comes
from the rank
central limit theorem (Proposition A.5.3, p. 627, for indicator scores), the conditional
equicontinuity from Hoeffding's comparison (Proposition A.1.10, p. 600). There the limit
`ν`, the law of `√(1 − κ) 𝔾_H` on `ℓ^∞(𝓕)`, is taken as given through its marginals and the
continuity of its paths. This file constructs `ν` when the two samples have the same law `P`
(the null hypothesis of the permutation test, under which `H = P`), and gives a non-vacuity
example with every hypothesis discharged.

## Main results

* `exists_smul_donskerLimit`: for a class satisfying the library's Donsker conditions under
  `P`, the law of `s 𝔾_P` for any real `s`: tight, with `‖·‖_{P,2}`-uniformly continuous
  paths and centered normal marginals of covariance `s² Cov_P`.
* `exists_permLawLInf_limit_of_donsker`: **Theorems 3.8.1 and 3.8.2 under the null
  hypothesis, with the limit constructed**: one tight `ν` (the law of `√(1 − κ) 𝔾_P`, with
  `‖·‖_{P,2}`-uniformly continuous paths) such
  that the conditional law of the permutation process given the pooled sample converges to `ν`
  in outer probability (3.8.1) and almost surely (3.8.2).
* `exists_permLawLInf_limit_ratHalfLine`: non-vacuity, the Kolmogorov–Smirnov permutation
  process (rational half-line indicators) for every law `P` on `ℝ`, two independent samples
  (the even and odd coordinates of one i.i.d. sequence), `m = n = k`.

## Relation to the book

The book's Theorems 3.8.1–3.8.2 are stated for arbitrary `P` and `Q`, with the limit
`√(1 − λ) 𝔾_H`, `H = λ P + (1 − λ) Q`. The theorems of `Statistics/CombinatorialCLT.lean`
cover that case with `ν` given; here `ν` is constructed for `P = Q`, from the Donsker limit
under `P`. For `P ≠ Q` it is constructed in `EmpiricalProcess.Statistics.TwoSampleAlternatives`
(`exists_permLawLInf_limit_of_donsker_mix`) from the Donsker limits under `P` and under `Q`.
The other hypotheses and deviations are those of the `_hajek` theorems: pointwise
measurability, an envelope in `L₂(P)`, the library's `L₂` form of the Donsker property under
both sample laws, a countably generated filter, subsample sizes `c (m + n) ≤ k ≤ m + n` with
`k/N → κ` (the book: `k = m`), and no independence between the two samples. The limits may be
`λ ∈ [0, 1]` and `κ ∈ [c, 1]` (the book: `κ = λ ∈ (0, 1)`). The convergence `m/N → λ` is not
needed for the conclusion when `P = Q` (`H = P` for every `λ`); it is kept because the
`_hajek` theorems, which treat `P ≠ Q`, use it. The asymptotic equicontinuity hypothesis is
taken for both samples (`haecP`, `haecQ`): it bounds the outer probability of an event that
need not be measurable, so it does not transfer from `X` to `Y` through the equality of the
laws of `(X₁, …, X_n)` and `(Y₁, …, Y_n)` alone.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Limit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The pooled law of two equal laws is that law: `r P + (1 − r) P = P` for `r ∈ [0, 1]`. -/
theorem twoSampleMix_self {α : Type*} [MeasurableSpace α] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : Measure α) : twoSampleMix r P P = P := by
  rw [twoSampleMix, ← add_smul, ← ENNReal.ofReal_add hr0 (by linarith), add_sub_cancel,
    ENNReal.ofReal_one, one_smul]

omit [IsProbabilityMeasure μ] in
/-- The covariance matrix of `(f₁(X₀), …, f_d(X₀))` is that of `(f₁, …, f_d)` under the law
of `X₀`. -/
theorem empiricalCovMatrix_eq_covMatrix_map (hX0 : Measurable (X 0)) {d : ℕ}
    {f : Fin d → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j)) :
    empiricalCovMatrix μ X f =
      covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => f j x := by
  ext j l
  simp only [empiricalCovMatrix, covMatrix, Matrix.of_apply]
  exact (covariance_map (hf j).aestronglyMeasurable (hf l).aestronglyMeasurable
    hX0.aemeasurable).symm

/-- **The law of `s 𝔾_P`** (van der Vaart and Wellner (2023), §2.1, p. 130; Addendum 1.5.8,
p. 36): for a pointwise measurable class with an envelope in `L₂(P)`, `P = law(X₀)`, finite
`L₂(P)`-nets and asymptotically `L₂(P)`-equicontinuous empirical process (the library's `L₂`
Donsker conditions), and any `s ∈ ℝ`, there is a tight Borel law `ν` on `ℓ^∞(𝓕)` whose paths
are almost surely uniformly continuous for `‖f − g‖_{P,2}` and whose marginals at
`(φ₁, …, φ_d)` are `N(0, s² Cov_P(φᵢ, φⱼ))`: the image of the Donsker limit under `z ↦ s z`. -/
theorem exists_smul_donskerLimit (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) (s : ℝ) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist (μ.map (X 0)) 𝓕 a b < δ →
        |z a - z b| ≤ ε) ∧
      ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (s ^ 2 • covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    memLp_two_of_envelope hpm hG2 hG hf
  obtain ⟨ν₀, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν₀ := hνp
  have hsm : Continuous fun z : LInf 𝓕 => s • z := continuous_const_smul s
  have hprob : IsProbabilityMeasure (ν₀.map fun z => s • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  refine ⟨ν₀.map fun z => s • z, hprob, fun ε hε => ?_, ?_, fun d φ => ?_⟩
  · obtain ⟨K, hK, hνK⟩ := htight ε hε
    refine ⟨(fun z : LInf 𝓕 => s • z) '' K, hK.image hsm, hνK.trans ?_⟩
    exact (measure_mono (subset_preimage_image _ K)).trans
      (Measure.le_map_apply hsm.measurable.aemeasurable _)
  · have hνc0 := ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2
      haec hw
    have hρ : ∀ (a b : 𝓕) (δ : ℝ), 0 < δ → l2Dist (μ.map (X 0)) 𝓕 a b < δ →
        eLpNorm ((a : 𝒳 → ℝ) - (b : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ := by
      intro a b δ hδ h
      have hne := ((hf2 a a.2).sub (hf2 b b.2)).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 h
    rcases eq_or_ne s 0 with h0 | hs
    · have hfun : (fun z : LInf 𝓕 => s • z) = fun _ => 0 := by
        funext z; rw [h0, zero_smul]
      rw [hfun, Measure.map_const, measure_univ, one_smul, ae_dirac_eq]
      exact fun ε hε => ⟨1, one_pos, fun a b _ => by simpa using hε.le⟩
    · have hme : MeasurableEmbedding fun z : LInf 𝓕 => s • z :=
        (Homeomorph.smulOfNeZero s hs).isClosedEmbedding.measurableEmbedding
      have habs : 0 < |s| := abs_pos.2 hs
      refine hme.ae_map_iff.2 ?_
      filter_upwards [hνc0] with z hz ε hε
      obtain ⟨δ, hδ, hzδ⟩ := hz (ε / |s|) (div_pos hε habs)
      refine ⟨δ, hδ, fun a b hab => ?_⟩
      have h1 := hzδ a b (hρ a b δ hδ hab)
      have h2 : (s • z) a - (s • z) b = s * (z a - z b) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, abs_mul]
      calc |s| * |z a - z b| ≤ |s| * (ε / |s|) := mul_le_mul_of_nonneg_left h1 habs.le
        _ = ε := by field_simp
  · have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
      (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 _ (φ j).2) (hG _ (φ j).2)).2
    have hcomp : coordVec φ ∘ (fun z : LInf 𝓕 => s • z) =
        (fun v : EuclideanSpace ℝ (Fin d) => s • v) ∘ coordVec φ := by
      funext z
      ext j
      simp [coordVec]
    rw [Measure.map_map (continuous_coordVec φ).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul s).measurable (continuous_coordVec φ).measurable,
      map_coordVec_eq (hmarg d φ),
      multivariateGaussian_map_const_smul (posSemidef_empiricalCovMatrix hφ2) s,
      empiricalCovMatrix_eq_covMatrix_map (hX 0) fun j => hpm.1 _ (φ j).2]

/-- **Theorems 3.8.1 and 3.8.2 under the null hypothesis, with the limit constructed**
(van der Vaart and Wellner (2023), p. 508): let `X` and `Y` be i.i.d. sequences with the same
law `P` (`μ.map (Y 0) = μ.map (X 0)`), let `𝓕` be pointwise measurable with an envelope
`G ∈ L₂(P)` and satisfy the library's `L₂` Donsker conditions (finite `L₂(P)`-nets and
asymptotic equicontinuity of the empirical processes of both samples), and let
`m, n → ∞`, `c (m + n) ≤ k ≤ m + n` with `c > 0`, `m/N → r` and `k/N → κ` along a countably
generated filter (`N = m + n`; `r` is the book's `λ`, and `r ∈ [0, 1]`, `κ ∈ [c, 1]`).
Then there is a tight Borel law `ν` on `ℓ^∞(𝓕)` with `‖·‖_{P,2}`-uniformly continuous paths
and marginals `N(0, (1 − κ) Cov_P)` (the law of `√(1 − κ) 𝔾_P`) such that the conditional
law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` given the pooled sample converges to `ν` in
the bounded Lipschitz distance in outer probability (Theorem 3.8.1) and almost surely
(Theorem 3.8.2).

Compared with the book: `P = Q` (the book allows `P ≠ Q` with limit `√(1 − λ) 𝔾_H`; see the
module docstring), the book's `k = m` and `λ ∈ (0, 1)` are generalized as stated, `m/N → r`
is used only through the `_hajek` theorems (see the module docstring), and the class conditions
are the library's (pointwise measurability, an envelope in `L₂(P)` in place of `‖P‖_𝓕 < ∞`). -/
theorem exists_permLawLInf_limit_of_donsker (hX : ∀ i, Measurable (X i))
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
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {r κ : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - κ) • covMatrix (μ.map (X 0)) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist (μ.map (X 0)) 𝓕 a b < δ →
        |z a - z b| ≤ ε) ∧
      CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
          (𝓝 0) := by
  have hsum0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) + n i := fun i => by positivity
  have hr0 : 0 ≤ r := ge_of_tendsto hr (Eventually.of_forall fun i =>
    div_nonneg (Nat.cast_nonneg _) (hsum0 i))
  have hr1 : r ≤ 1 := le_of_tendsto hr (Eventually.of_forall fun i =>
    div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hsum0 i))
  have hκ1 : κ ≤ 1 := le_of_tendsto hκ (Eventually.of_forall fun i =>
    div_le_one_of_le₀ (by exact_mod_cast hk i) (hsum0 i))
  obtain ⟨ν, hνp, htight, hνc, hνm⟩ := exists_smul_donskerLimit hX hXind hXid hpm hGP hG hnet
    haecP (√(1 - κ))
  have : IsProbabilityMeasure ν := hνp
  have hsq : √(1 - κ) ^ 2 = 1 - κ := Real.sq_sqrt (by linarith)
  rw [hsq] at hνm
  have hGQ : MemLp G 2 (μ.map (Y 0)) := hYX ▸ hGP
  have hρQ : ∀ a b, l2Dist (μ.map (Y 0)) 𝓕 a b ≤ l2Dist (μ.map (X 0)) 𝓕 a b := fun a b => by
    rw [hYX]
  have hnet' : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ (univ : Set 𝓕)) ∧
      ∀ t, ∃ j, l2Dist (μ.map (X 0)) 𝓕 t (φ j) < δ := by
    intro δ hδ
    obtain ⟨S, hS, hSnet⟩ := hnet δ hδ
    refine ⟨S.card, fun j => ⟨(S.equivFin.symm j : 𝒳 → ℝ), hS (S.equivFin.symm j).2⟩,
      fun _ => mem_univ _, fun t => ?_⟩
    obtain ⟨g, hg, hlt⟩ := hSnet t t.2
    refine ⟨S.equivFin ⟨g, hg⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  have hνm' : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ (univ : Set 𝓕)) → ν.map (coordVec φ) =
      multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
        (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
    intro d φ _
    rw [hYX, twoSampleMix_self hr0 hr1]
    exact hνm d φ
  refine ⟨ν, hνp, htight, hνm, hνc, ?_, ?_⟩
  · exact condWeakConvOuterProb_permLawLInf_of_donsker_hajek hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG haecP haecQ hm hn hk hc hkc hr hκ (fun a b => le_rfl) hρQ hnet' hνc hνm'
  · exact ae_tendsto_dBL_permLawLInf_of_donsker_hajek hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG haecP haecQ hm hn hk hc hkc hr hκ (fun a b => le_rfl) hρQ hnet' hνc hνm'

end Limit

section Example

/-- `i/(i + i) → 1/2`. -/
theorem tendsto_natCast_div_add_self :
    Tendsto (fun i : ℕ => (i : ℝ) / (i + i)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have : (0 : ℝ) < i := by exact_mod_cast hi
  field_simp
  ring

/-- **Non-vacuity of Theorems 3.8.1–3.8.2 with every hypothesis discharged**: the
Kolmogorov–Smirnov permutation process. For every law `P` on `ℝ`, the class of rational
half-line indicators `x ↦ 1{x ≥ q}`, two independent i.i.d. samples from `P` (the even
coordinates `Xⱼ = ξ_{2j}` and the odd coordinates `Yⱼ = ξ_{2j+1}` of the canonical i.i.d.
sequence `ξ`), and `m = n = k` (the book's `k = m`, `λ = 1/2`), there is a tight law `ν` on
`ℓ^∞(𝓕)` with `‖·‖_{P,2}`-uniformly continuous paths and the marginals of `𝔾_P/√2` such that
the conditional law of the permutation process given the pooled sample converges to `ν` in
outer probability and almost surely. -/
theorem exists_permLawLInf_limit_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - 1 / 2 : ℝ) • covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist P ratHalfLineClass a b < δ →
        |z a - z b| ≤ ε) ∧
      CondWeakConvOuterProb (canonLaw P) (fun i ω => permLawLInf ratHalfLineClass_le_one
        (Fin.append (fun j : Fin i => canonSample (2 * (j : ℕ)) ω)
          (fun j : Fin i => canonSample (2 * (j : ℕ) + 1) ω)) (Nat.le_add_right i i)) atTop ν ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun i => dBL (permLawLInf ratHalfLineClass_le_one
        (Fin.append (fun j : Fin i => canonSample (2 * (j : ℕ)) ω)
          (fun j : Fin i => canonSample (2 * (j : ℕ) + 1) ω)) (Nat.le_add_right i i)) ν) atTop
        (𝓝 0) := by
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
  have hD := isDonskerL2_of_l2Bracketing hm hJ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j => canonSample (2 * j)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j => canonSample (2 * j + 1)
  have hX : ∀ i, Measurable (X i) := fun i => measurable_canonSample _
  have hY : ∀ i, Measurable (Y i) := fun i => measurable_canonSample _
  have hXind : iIndepFun X (canonLaw P) :=
    (iIndepFun_canonSample P).precomp (g := fun j => 2 * j) fun a b h => by
      simp only at h; omega
  have hYind : iIndepFun Y (canonLaw P) :=
    (iIndepFun_canonSample P).precomp (g := fun j => 2 * j + 1) fun a b h => by
      simp only at h; omega
  have hXid : ∀ i, IdentDistrib (X i) (X 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P (2 * i)).trans (identDistrib_canonSample P (2 * 0)).symm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P (2 * i + 1)).trans
      (identDistrib_canonSample P (2 * 0 + 1)).symm
  have hPX : (canonLaw P).map (X 0) = P := map_canonSample P _
  have hPY : (canonLaw P).map (Y 0) = P := map_canonSample P _
  have hGP : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ((canonLaw P).map (X 0)) := memLp_const 1
  have hJX : l2BracketingIntegral ((canonLaw P).map (X 0)) 1 ratHalfLineClass ≠ ⊤ := by
    rw [hPX]; exact hJ
  have hJY : l2BracketingIntegral ((canonLaw P).map (Y 0)) 1 ratHalfLineClass ≠ ⊤ := by
    rw [hPY]; exact hJ
  have h := exists_permLawLInf_limit_of_donsker (μ := canonLaw P) hX hXind hXid hY hYind hYid
    (hPY.trans hPX.symm) hpm hGP ratHalfLineClass_le_one
    (by simp only [hPX]; exact hD.2.1)
    (fun x hx η hη => eventually_measure_empProc_le_of_l2Bracketing_sample _ X hX hXind hXid
      hm hJX hx hη)
    (fun x hx η hη => eventually_measure_empProc_le_of_l2Bracketing_sample _ Y hY hYind hYid
      hm hJY hx hη)
    (l := atTop) (m := id) (n := id) (k := id) tendsto_id tendsto_id
    (fun i => Nat.le_add_right i i) (c := 1 / 2) (by norm_num)
    (Eventually.of_forall fun i => by simp only [id]; linarith) tendsto_natCast_div_add_self
    tendsto_natCast_div_add_self
  rw [hPX] at h
  exact h

end Example

end EmpiricalProcess
