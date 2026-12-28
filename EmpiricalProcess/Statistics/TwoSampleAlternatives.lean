/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull
import EmpiricalProcess.Statistics.CombinatorialCLT

/-!
# The two-sample tests under alternatives

van der Vaart and Wellner (2023), §3.8 (pp. 506–511). Notation: samples `X₁, …, X_m` from `P`
and `Y₁, …, Y_n` from `Q` are pooled into `Z₁, …, Z_N`, `N = m + n`; `λ = lim m/N` (written `r`
in the Lean statements) and `H = λ P + (1 − λ) Q` (`twoSampleMix`); `D_{m,n}` is the two-sample
Kolmogorov–Smirnov statistic (`ksStat`), `c̃_{m,n}` and `ĉ_{m,n}` its permutation and bootstrap
critical values (`permCritVal`, `bootCritVal`), and `c_H` the upper `α`-quantile of
`‖𝔾_H‖_𝓕` for a tight `H`-Brownian bridge `𝔾_H`.

The book's Theorems 3.8.1–3.8.2 and 3.8.6–3.8.7 have the limit `√(1 − λ) 𝔾_H`, resp. `𝔾_H`,
for arbitrary `P` and `Q`, and the book concludes that `c̃_{m,n}, ĉ_{m,n} → c_H` and that both
tests are consistent against every alternative with `‖P − Q‖_𝓕 > 0` (pp. 509, 511). The
library's forms of these theorems take a law with the marginals of the limit as given. This
file constructs the tight `H`-Brownian bridge from the Donsker properties under `P` and `Q`,
and derives the convergence of the critical values and the consistency of both tests with no
assumed step.

## Main results

* `exists_indepSum_of_isTight`, `exists_gaussianLine`: the laws of `a U + b V` for independent
  tight `U`, `V` on `ℓ^∞(T)` and of `ξ d` for a standard normal `ξ`, with their marginals.
* `covariance_twoSampleMix`, `covMatrix_twoSampleMix`:
  `Cov_H = λ Cov_P + (1 − λ) Cov_Q + λ(1 − λ)(P − Q)(P − Q)ᵀ`.
* `exists_twoSampleMix_bridge`, `exists_twoSampleMix_bridge_of_donsker`: **the tight
  `H`-Brownian bridge**, as the law of `√λ 𝔾_P + √(1 − λ) 𝔾_Q + √(λ(1 − λ)) ξ (P − Q)`, with
  paths uniformly continuous for `‖f − g‖_{P,2} + ‖f − g‖_{Q,2}`.
* `exists_finite_add_l2Dist_net`, `exists_countable_add_l2Dist_net`: joint finite nets for the
  `L₂(P)` and `L₂(Q)` semimetrics.
* `exists_poolBootLawLInf_limit_of_donsker_mix`, `exists_permLawLInf_limit_of_donsker_mix`:
  **Theorems 3.8.6–3.8.7 and 3.8.1–3.8.2 for arbitrary `P`, `Q`, with the limit constructed**.
* `tendsto_bootCritVal_of_donsker_mix`, `tendsto_permCritVal_ksStat_of_donsker_mix`:
  **`ĉ_{m,n} → c_H` and `c̃_{m,n} → c_H`** in outer probability and almost surely (pp. 509,
  511).
* `tendsto_measure_ksStat_le_bootCritVal_of_donsker`,
  `tendsto_measure_ksStat_le_permCritVal_of_donsker`: **consistency of the bootstrap and the
  permutation Kolmogorov–Smirnov tests against every alternative** with `Pf₀ ≠ Qf₀` for some
  `f₀ ∈ 𝓕`, when `𝓕` is `P`- and `Q`-Donsker (pp. 509, 511).
* `tendsto_measure_ksStat_le_critVal_ratHalfLine`: non-vacuity on `ℝ` with the rational
  half-line indicators and any `P`, `Q` with `P[q, ∞) ≠ Q[q, ∞)` (e.g. `δ₀`, `δ₁`,
  `dirac_Ici_one_ne`).

## Relation to the book

* The book does not construct `𝔾_H`. Here the limit law is built directly from the laws of
  `𝔾_P` and `𝔾_Q` and an independent normal variable `ξ`; the identification with
  the `H`-bridge is through the covariance identity above and Lemma 1.5.3. The `H`-Donsker
  property itself is not formalized and not needed.
* The class conditions are the library's: pointwise measurability, an envelope
  `G ∈ L₂(P) ∩ L₂(Q)` (the book's envelope condition of Theorems 3.8.2 and 3.8.7; for
  Theorems 3.8.1 and 3.8.6 the book assumes only `‖P‖_𝓕, ‖Q‖_𝓕 < ∞`), and the `L₂` form of the
  Donsker property under `P` and under `Q` (finite nets and asymptotic equicontinuity). The
  filter is countably generated; `λ ∈ (0, 1)` for the tests, as in the book.
* The positive density of `‖𝔾_H‖_𝓕` (Beran and Millar (1986), p. 509) is replaced by
  Corollary A.2.10 (`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`).
* **Problem 3.8.4 (p. 512) is incorrect as stated**; the formal counterexample (for `𝓕 = {f}`,
  `m = n`, and every candidate limit law) is `not_condWeakConvOuterProb_defBootLaw` in
  `EmpiricalProcess.Statistics.DeficientBootstrap`. There `ℙ̂_m`, `ℚ̂_n` are
  resampled from `ℙ_m` and `ℚ_n` separately, and the problem asserts that
  `D̂_{m,n} = √(mn/N) ‖ℙ̂_m − ℚ̂_n‖_𝓕` converges under `P = Q`, conditionally on the data, to
  `‖𝔾_P‖_𝓕`. But
  `ℙ̂_m − ℚ̂_n = (ℙ̂_m − ℙ_m) − (ℚ̂_n − ℚ_n) + (ℙ_m − ℚ_n)`, so given the data `D̂_{m,n}` is
  approximately `‖√(n/N) Z₁ − √(m/N) Z₂ + 𝔻_{m,n}‖_𝓕` with independent bridges `Z₁`, `Z₂` and
  the observed two-sample process `𝔻_{m,n} = √(mn/N)(ℙ_m − ℚ_n)`, which is data-dependent and
  converges in law to a non-degenerate limit. Scalar witness: `𝓕 = {f}` with
  `Var_P f = σ² > 0`; conditionally `D̂_{m,n} ≈ |N(d_N, σ²)|` with `d_N = 𝔻_{m,n} f`, a law
  stochastically increasing in `|d_N|`, and `|d_N|` has a non-degenerate limit law, so
  `E[min(D̂_{m,n}, K) | data]` cannot converge in probability to a constant. The centered variant
  (dropping `ℙ_m − ℚ_n`) would satisfy the stated null limit but contradict the problem's hint
  `D̂_{m,n}/√(mn/N) → ‖P − Q‖_𝓕` in probability; no misprint fix reconciles statement and hint.
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistics or the critical values is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Sums of independent tight laws on `ℓ^∞(T)` -/

section IndepSum

variable {T : Type*}

/-- **The law of `a U + b V` for independent tight `U ∼ ν₁`, `V ∼ ν₂`** on `ℓ^∞(T)`: a tight
Borel probability law whose finite-dimensional marginals are the convolutions of the scaled
marginals of `ν₁` and `ν₂`. If both laws are concentrated on a closed set `C` with
`a C + b C ⊆ C`, so is the new law. The law is built as the image of the product of the
restrictions of `ν₁` and `ν₂` to closed separable sets of full measure (on which
`(u, v) ↦ a u + b v` is measurable for the product σ-field). -/
theorem exists_indepSum_of_isTight {ν₁ ν₂ : Measure (LInf T)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂]
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ K)
    (ht₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ K)
    (a b : ℝ) {C : Set (LInf T)} (hC : IsClosed C)
    (hCab : ∀ u ∈ C, ∀ v ∈ C, a • u + b • v ∈ C) (h₁ : ν₁ Cᶜ = 0) (h₂ : ν₂ Cᶜ = 0) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ν Cᶜ = 0 ∧
      ∀ k (c : Fin k → T), ν.map (coordVec c) =
        (ν₁.map (coordVec c)).map (a • ·) ∗ (ν₂.map (coordVec c)).map (b • ·) := by
  obtain ⟨S₁, hS₁c, hS₁, hν₁, hK₁⟩ := exists_isClosed_isSeparable_of_tight ht₁
  obtain ⟨S₂, hS₂c, hS₂, hν₂, hK₂⟩ := exists_isClosed_isSeparable_of_tight ht₂
  set A₁ := S₁ ∩ C with hA₁
  set A₂ := S₂ ∩ C with hA₂
  have hA₁c : IsClosed A₁ := hS₁c.inter hC
  have hA₂c : IsClosed A₂ := hS₂c.inter hC
  have hA₁s : TopologicalSpace.IsSeparable A₁ := hS₁.mono inter_subset_left
  have hA₂s : TopologicalSpace.IsSeparable A₂ := hS₂.mono inter_subset_left
  have hνA₁ : ν₁ A₁ᶜ = 0 := by rw [hA₁, compl_inter]; exact measure_union_null hν₁ h₁
  have hνA₂ : ν₂ A₂ᶜ = 0 := by rw [hA₂, compl_inter]; exact measure_union_null hν₂ h₂
  have := hA₁s.separableSpace
  have := hA₂s.separableSpace
  have := isProbabilityMeasure_comap_subtype hA₁c.measurableSet hνA₁
  have := isProbabilityMeasure_comap_subtype hA₂c.measurableSet hνA₂
  set ν₁S := ν₁.comap ((↑) : A₁ → LInf T) with hν₁S
  set ν₂S := ν₂.comap ((↑) : A₂ → LInf T) with hν₂S
  have hmap₁ := map_comap_subtype_eq_of_measure_compl hA₁c.measurableSet hνA₁
  have hmap₂ := map_comap_subtype_eq_of_measure_compl hA₂c.measurableSet hνA₂
  set Φ : A₁ × A₂ → LInf T := fun p => a • (p.1 : LInf T) + b • (p.2 : LInf T) with hΦdef
  have hΦc : Continuous Φ :=
    ((continuous_const_smul a).comp (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_const_smul b).comp (continuous_subtypeVal.comp continuous_snd))
  have hΦ : Measurable Φ := hΦc.measurable
  have hprob : IsProbabilityMeasure ((ν₁S.prod ν₂S).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine ⟨(ν₁S.prod ν₂S).map Φ, hprob, fun ε hε => ?_, ?_, fun k c => ?_⟩
  · -- tightness
    obtain ⟨K₁, hK₁S, hK₁, hνK₁⟩ := hK₁ (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂S, hK₂, hνK₂⟩ := hK₂ (ε / 2) (half_pos hε)
    set K₁' : Set A₁ := (↑) ⁻¹' (K₁ ∩ C)
    set K₂' : Set A₂ := (↑) ⁻¹' (K₂ ∩ C)
    have hK₁' : IsCompact K₁' :=
      hA₁c.isClosedEmbedding_subtypeVal.isCompact_preimage (hK₁.inter_right hC)
    have hK₂' : IsCompact K₂' :=
      hA₂c.isClosedEmbedding_subtypeVal.isCompact_preimage (hK₂.inter_right hC)
    have hν₁K : ν₁S K₁' = ν₁ K₁ := by
      rw [hν₁S, (MeasurableEmbedding.subtypeVal hA₁c.measurableSet).comap_apply,
        Subtype.image_preimage_coe, show A₁ ∩ (K₁ ∩ C) = K₁ ∩ C by
          rw [hA₁]; exact inter_eq_right.2 (inter_subset_inter_left C hK₁S)]
      exact measure_inter_conull h₁
    have hν₂K : ν₂S K₂' = ν₂ K₂ := by
      rw [hν₂S, (MeasurableEmbedding.subtypeVal hA₂c.measurableSet).comap_apply,
        Subtype.image_preimage_coe, show A₂ ∩ (K₂ ∩ C) = K₂ ∩ C by
          rw [hA₂]; exact inter_eq_right.2 (inter_subset_inter_left C hK₂S)]
      exact measure_inter_conull h₂
    refine ⟨_, (hK₁'.prod hK₂').image hΦc, ?_⟩
    calc ENNReal.ofReal (1 - ε) ≤ ν₁ K₁ * ν₂ K₂ := by
          by_cases hε2 : ε ≤ 2
          · have h0 : 0 ≤ 1 - ε / 2 := by linarith
            calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal ((1 - ε / 2) * (1 - ε / 2)) :=
                  ENNReal.ofReal_le_ofReal (by nlinarith)
              _ = ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) :=
                  ENNReal.ofReal_mul h0
              _ ≤ ν₁ K₁ * ν₂ K₂ := mul_le_mul' hνK₁ hνK₂
          · rw [ENNReal.ofReal_of_nonpos (by linarith)]
            exact bot_le
      _ = (ν₁S.prod ν₂S) (K₁' ×ˢ K₂') := by rw [Measure.prod_prod, hν₁K, hν₂K]
      _ ≤ (ν₁S.prod ν₂S) (Φ ⁻¹' (Φ '' (K₁' ×ˢ K₂'))) := measure_mono (subset_preimage_image _ _)
      _ ≤ (ν₁S.prod ν₂S).map Φ _ := Measure.le_map_apply hΦ.aemeasurable _
  · -- concentration on `C`
    rw [Measure.map_apply hΦ hC.isOpen_compl.measurableSet]
    have : Φ ⁻¹' Cᶜ = ∅ := by
      ext p
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, hΦdef]
      exact hCab _ p.1.2.2 _ p.2.2.2
    rw [this, measure_empty]
  · -- marginals
    have hcv := (continuous_coordVec c).measurable
    have hf₁ : Measurable fun x : A₁ => a • coordVec c (x : LInf T) :=
      ((continuous_const_smul a).comp ((continuous_coordVec c).comp
        continuous_subtypeVal)).measurable
    have hf₂ : Measurable fun x : A₂ => b • coordVec c (x : LInf T) :=
      ((continuous_const_smul b).comp ((continuous_coordVec c).comp
        continuous_subtypeVal)).measurable
    have hν₁f : ν₁S.map (fun x : A₁ => a • coordVec c (x : LInf T)) =
        (ν₁.map (coordVec c)).map (a • ·) := by
      conv_rhs => rw [← hmap₁]
      rw [Measure.map_map hcv measurable_subtypeVal,
        Measure.map_map (measurable_const_smul a) (hcv.comp measurable_subtypeVal)]
      rfl
    have hν₂f : ν₂S.map (fun x : A₂ => b • coordVec c (x : LInf T)) =
        (ν₂.map (coordVec c)).map (b • ·) := by
      conv_rhs => rw [← hmap₂]
      rw [Measure.map_map hcv measurable_subtypeVal,
        Measure.map_map (measurable_const_smul b) (hcv.comp measurable_subtypeVal)]
      rfl
    have hcomp : coordVec c ∘ Φ =
        (fun x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => x.1 + x.2) ∘
          Prod.map (fun x : A₁ => a • coordVec c (x : LInf T))
            (fun x : A₂ => b • coordVec c (x : LInf T)) := by
      funext p
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hΦdef, coordVec_add,
        coordVec_smul]
    rw [Measure.map_map hcv hΦ, hcomp,
      ← Measure.map_map (show Measurable fun x : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin k) => x.1 + x.2 from measurable_fst.add measurable_snd)
        (hf₁.prodMap hf₂),
      ← Measure.map_prod_map _ _ hf₁ hf₂, hν₁f, hν₂f]
    rfl

/-- **The law of `ξ v` for a standard normal `ξ`** and `v ∈ ℝ^k` is `N(0, v vᵀ)`. -/
theorem map_gaussianReal_smul_eq_multivariateGaussian {k : ℕ} (v : EuclideanSpace ℝ (Fin k))
    (hS : (Matrix.vecMulVec v.ofLp v.ofLp).PosSemidef) :
    (gaussianReal 0 1).map (fun x : ℝ => x • v) =
      multivariateGaussian 0 (Matrix.vecMulVec v.ofLp v.ofLp) := by
  have hg : Continuous fun x : ℝ => x • v := continuous_id.smul continuous_const
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map hg.measurable.aemeasurable (by fun_prop)]
  have h := charFun_gaussianReal (μ := 0) (v := 1) (inner ℝ v t)
  rw [charFun_apply] at h
  simp only [real_inner_smul_left]
  simp only [RCLike.inner_apply, conj_trivial] at h
  rw [show (fun x : ℝ => Complex.exp (↑(x * inner ℝ v t) * Complex.I)) =
      fun x : ℝ => Complex.exp (↑(inner ℝ v t * x) * Complex.I) by
    funext x; rw [mul_comm x], h]
  congr 1
  rw [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]
  ring

/-- **The law of `ξ d` for a standard normal `ξ`** and a fixed `d ∈ ℓ^∞(T)`: a tight Borel
probability law, concentrated on any closed set `C` containing the line `ℝ d`, whose marginal
at `(t₁, …, t_k)` is `N(0, v vᵀ)` with `v = (d(t₁), …, d(t_k))`. -/
theorem exists_gaussianLine (d : LInf T) {C : Set (LInf T)} (hC : IsClosed C)
    (hCd : ∀ x : ℝ, x • d ∈ C) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ν Cᶜ = 0 ∧
      ∀ k (c : Fin k → T), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.vecMulVec (fun j => d (c j)) (fun j => d (c j))) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hg : Continuous fun x : ℝ => x • d := continuous_id.smul continuous_const
  refine ⟨γ.map fun x => x • d,
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).2 inferInstance,
    isTight_map_of_continuous (fun ε hε => ?_) hg, ?_, fun k c => ?_⟩
  · obtain ⟨K, -, hK, hγK⟩ := MeasurableSet.univ.exists_lt_isCompact_of_ne_top (μ := γ)
      (measure_ne_top γ univ) (r := ENNReal.ofReal (1 - ε)) (by
        rw [measure_univ]; exact ENNReal.ofReal_lt_one.2 (by linarith))
    exact ⟨K, hK, hγK.le⟩
  · rw [Measure.map_apply hg.measurable hC.isOpen_compl.measurableSet]
    have : (fun x : ℝ => x • d) ⁻¹' Cᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact hCd x
    rw [this, measure_empty]
  · set v : EuclideanSpace ℝ (Fin k) := coordVec c d with hv
    have hcomp : coordVec c ∘ (fun x : ℝ => x • d) = fun x : ℝ => x • v := by
      funext x
      simp only [Function.comp_apply, coordVec_smul, hv]
    rw [Measure.map_map (continuous_coordVec c).measurable hg.measurable, hcomp]
    have hS : (Matrix.vecMulVec (fun j => d (c j)) (fun j => d (c j))).PosSemidef := by
      have := Matrix.posSemidef_vecMulVec_self_star (fun j => d (c j))
      simpa using this
    exact map_gaussianReal_smul_eq_multivariateGaussian v (by simpa [hv, coordVec] using hS)

end IndepSum

/-! ### Uniform continuity with respect to a function `ρ` -/

section UniformWrt

variable {T : Type*}

/-- The paths in `ℓ^∞(T)` that are uniformly continuous with respect to a function
`ρ : T → T → ℝ` (in the sense `∀ ε > 0, ∃ δ > 0, ρ s t < δ → |z s − z t| ≤ ε`) form a closed
set. -/
theorem isClosed_setOf_uniformContinuousWrt (ρ : T → T → ℝ) :
    IsClosed {z : LInf T | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε} := by
  refine isClosed_of_closure_subset fun z hz ε hε => ?_
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hwδ⟩ := hw (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  have h1 := abs_apply_sub_le z w s
  have h2 := abs_apply_sub_le z w t
  rw [← dist_eq_norm] at h1 h2
  have h3 := hwδ s t hst
  have : |z s - z t| ≤ |z s - w s| + |w s - w t| + |w t - z t| := by
    have := abs_sub_le (z s) (w s) (z t)
    have := abs_sub_le (w s) (w t) (z t)
    linarith
  rw [abs_sub_comm (w t)] at this
  linarith

/-- Linear combinations of `ρ`-uniformly continuous paths are `ρ`-uniformly continuous. -/
theorem smul_add_smul_mem_setOf_uniformContinuousWrt {ρ : T → T → ℝ} (a b : ℝ) {u v : LInf T}
    (hu : u ∈ {z : LInf T | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε})
    (hv : v ∈ {z : LInf T | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε}) :
    a • u + b • v ∈ {z : LInf T | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε} := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hu (ε / (2 * (|a| + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hv (ε / (2 * (|b| + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hst => ?_⟩
  have e : (a • u + b • v) s - (a • u + b • v) t = a * (u s - u t) + b * (v s - v t) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ha : |a| * (ε / (2 * (|a| + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg a]
  have hb : |b| * (ε / (2 * (|b| + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg b]
  rw [e]
  calc |a * (u s - u t) + b * (v s - v t)| ≤ |a| * |u s - u t| + |b| * |v s - v t| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * (ε / (2 * (|a| + 1))) + |b| * (ε / (2 * (|b| + 1))) := by
        gcongr
        · exact h₁ s t (lt_of_lt_of_le hst (min_le_left _ _))
        · exact h₂ s t (lt_of_lt_of_le hst (min_le_right _ _))
    _ ≤ ε := by linarith

end UniformWrt

/-! ### Covariances under the pooled law -/

section MixtureCovariance

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {r : ℝ}

/-- **Covariances under the pooled law**: for `f, g ∈ L₂(P) ∩ L₂(Q)` and `H = r P + (1 − r) Q`,
`Cov_H(f, g) = r Cov_P(f, g) + (1 − r) Cov_Q(f, g) + r (1 − r) (Pf − Qf)(Pg − Qg)`. -/
theorem covariance_twoSampleMix (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {f g : α → ℝ} (hfP : MemLp f 2 P)
    (hfQ : MemLp f 2 Q) (hgP : MemLp g 2 P) (hgQ : MemLp g 2 Q) :
    cov[f, g; twoSampleMix r P Q] = r * cov[f, g; P] + (1 - r) * cov[f, g; Q] +
      r * (1 - r) * (((∫ x, f x ∂P) - ∫ x, f x ∂Q) * ((∫ x, g x ∂P) - ∫ x, g x ∂Q)) := by
  have := isProbabilityMeasure_twoSampleMix hr0 hr1 P Q
  rw [covariance_eq_sub (memLp_twoSampleMix hfP hfQ) (memLp_twoSampleMix hgP hgQ),
    covariance_eq_sub hfP hgP, covariance_eq_sub hfQ hgQ,
    integral_twoSampleMix hr0 hr1 (hfP.integrable_mul hgP) (hfQ.integrable_mul hgQ),
    integral_twoSampleMix hr0 hr1 (hfP.integrable one_le_two) (hfQ.integrable one_le_two),
    integral_twoSampleMix hr0 hr1 (hgP.integrable one_le_two) (hgQ.integrable one_le_two)]
  simp only [smul_eq_mul]
  ring

/-- **The covariance matrix under the pooled law**:
`Cov_H = r Cov_P + (1 − r) Cov_Q + r (1 − r) v vᵀ` with `v_j = Pφ_j − Qφ_j`. -/
theorem covMatrix_twoSampleMix (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {d : ℕ} {φ : Fin d → α → ℝ}
    (hP : ∀ j, MemLp (φ j) 2 P) (hQ : ∀ j, MemLp (φ j) 2 Q) :
    covMatrix (twoSampleMix r P Q) (fun x => WithLp.toLp 2 fun j => φ j x) =
      r • covMatrix P (fun x => WithLp.toLp 2 fun j => φ j x) +
        (1 - r) • covMatrix Q (fun x => WithLp.toLp 2 fun j => φ j x) +
        (r * (1 - r)) • Matrix.vecMulVec (fun j => (∫ x, φ j x ∂P) - ∫ x, φ j x ∂Q)
          (fun j => (∫ x, φ j x ∂P) - ∫ x, φ j x ∂Q) := by
  ext j l
  simp only [covMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact covariance_twoSampleMix hr0 hr1 (hP j) (hQ j) (hP l) (hQ l)

end MixtureCovariance

/-! ### Joint nets for two `L₂` semimetrics -/

section JointNets

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **Finite nets for the sum of two `L₂` semimetrics**: if `𝓕` has finite
`L₂(P)`-nets and finite `L₂(Q)`-nets at every radius, then for every `δ > 0` finitely many
members of `𝓕` form a `δ`-net for `‖f − g‖_{P,2} + ‖f − g‖_{Q,2}` (the class is totally bounded
in `L₂(P)` and `L₂(Q)` jointly). -/
theorem exists_finite_add_l2Dist_net
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ENNReal.ofReal ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, ∃ φ : Fin d → 𝓕, ∀ t, ∃ j, l2Dist P 𝓕 t (φ j) + l2Dist Q 𝓕 t (φ j) < δ := by
  obtain ⟨SP, -, hnP⟩ := hnetP (δ / 4) (by positivity)
  obtain ⟨SQ, -, hnQ⟩ := hnetQ (δ / 4) (by positivity)
  choose a ha haP using fun t : 𝓕 => hnP t t.2
  choose b hb hbQ using fun t : 𝓕 => hnQ t t.2
  let key : 𝓕 → SP × SQ := fun t => (⟨a t, ha t⟩, ⟨b t, hb t⟩)
  have : Finite (Set.range key) := Subtype.finite
  let rep : Set.range key → 𝓕 := fun k => k.2.choose
  have hrep : ∀ k : Set.range key, key (rep k) = k := fun k => k.2.choose_spec
  let e := Finite.equivFin (Set.range key)
  refine ⟨Nat.card (Set.range key), fun j => rep (e.symm j), fun t =>
    ⟨e ⟨key t, t, rfl⟩, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  set s := rep ⟨key t, t, rfl⟩
  have hk : key s = key t := hrep _
  have has : a s = a t := congrArg (fun p : SP × SQ => (p.1 : 𝒳 → ℝ)) hk
  have hbs : b s = b t := congrArg (fun p : SP × SQ => (p.2 : 𝒳 → ℝ)) hk
  have key2 : ∀ (R : Measure 𝒳) (c : 𝓕 → 𝒳 → ℝ) (hcR : ∀ u : 𝓕, eLpNorm ((u : 𝒳 → ℝ) - c u) 2 R <
        ENNReal.ofReal (δ / 4)) (hcs : c s = c t), l2Dist R 𝓕 t s < δ / 2 := by
    intro R c hcR hcs
    have h1 := hcR t
    have h2 := hcR s
    rw [hcs] at h2
    have e1 : (t : 𝒳 → ℝ) - (s : 𝒳 → ℝ) = ((t : 𝒳 → ℝ) - c t) - ((s : 𝒳 → ℝ) - c t) := by abel
    have hle : eLpNorm ((t : 𝒳 → ℝ) - (s : 𝒳 → ℝ)) 2 R ≤
        eLpNorm ((t : 𝒳 → ℝ) - c t) 2 R + eLpNorm ((s : 𝒳 → ℝ) - c t) 2 R := by
      rw [e1]
      exact eLpNorm_sub_le one_le_two
    have hlt : eLpNorm ((t : 𝒳 → ℝ) - (s : 𝒳 → ℝ)) 2 R < ENNReal.ofReal (δ / 2) := by
      calc eLpNorm ((t : 𝒳 → ℝ) - (s : 𝒳 → ℝ)) 2 R
          ≤ eLpNorm ((t : 𝒳 → ℝ) - c t) 2 R + eLpNorm ((s : 𝒳 → ℝ) - c t) 2 R := hle
        _ < ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := ENNReal.add_lt_add h1 h2
        _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  have hP' := key2 P a haP has
  have hQ' := key2 Q b hbQ hbs
  linarith

/-- **A countable net set for the sum of two `L₂` semimetrics** (from
`exists_finite_add_l2Dist_net`): some countable `D ⊆ 𝓕` contains, for every `δ > 0`, a finite
`δ`-net for `‖f − g‖_{P,2} + ‖f − g‖_{Q,2}`. -/
theorem exists_countable_add_l2Dist_net
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ENNReal.ofReal ε) :
    ∃ D : Set 𝓕, D.Countable ∧ ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧
      ∀ t, ∃ j, l2Dist P 𝓕 t (φ j) + l2Dist Q 𝓕 t (φ j) < δ := by
  choose d φ hφ using fun q : ℕ =>
    exists_finite_add_l2Dist_net hnetP hnetQ (Nat.one_div_pos_of_nat (n := q))
  refine ⟨⋃ q, range (φ q), countable_iUnion fun q => countable_range _, fun δ hδ => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  exact ⟨d q, φ q, fun j => mem_iUnion.2 ⟨q, j, rfl⟩, fun t => (hφ q t).imp fun j h =>
    h.trans hq⟩

end JointNets

/-! ### The Brownian bridge of the pooled law -/

section Bridge

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The drift `P − Q` on `𝓕`** as an element of `ℓ^∞(𝓕)`, for an envelope `G` integrable
under `P` and `Q`: `f ↦ Pf − Qf`, bounded by `PG + QG`. -/
noncomputable def meanDiffLInf (hGP : Integrable G P) (hGQ : Integrable G Q)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : LInf 𝓕 :=
  ⟨fun f => (∫ x, (f : 𝒳 → ℝ) x ∂P) - ∫ x, (f : 𝒳 → ℝ) x ∂Q,
    memℓp_infty_iff.2 ⟨(∫ x, G x ∂P) + ∫ x, G x ∂Q, by
      rintro _ ⟨f, rfl⟩
      simp only [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_of_envelope hGP hG f.2)
        (abs_integral_le_integral_of_envelope hGQ hG f.2))⟩⟩

theorem meanDiffLInf_apply (hGP : Integrable G P) (hGQ : Integrable G Q)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (f : 𝓕) :
    meanDiffLInf hGP hGQ hG f = (∫ x, (f : 𝒳 → ℝ) x ∂P) - ∫ x, (f : 𝒳 → ℝ) x ∂Q :=
  rfl

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The Brownian bridge of the pooled law `H = r P + (1 − r) Q`** (van der Vaart and Wellner
(2023), Theorems 3.8.1 and 3.8.6, pp. 508 and 511, where the limit `𝔾_H` is "a tight Brownian
bridge process corresponding to the measure `H`"): given tight Borel laws `ν_P`, `ν_Q` of a
`P`- and a `Q`-Brownian bridge on `ℓ^∞(𝓕)` (centered normal marginals with the covariances
`Cov_P`, `Cov_Q`, and almost surely uniformly `L₂(P)`-, resp. `L₂(Q)`-continuous paths), and
`r ∈ [0, 1]`, there is a tight Borel law on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)` and
almost all paths uniformly continuous for `‖f − g‖_{P,2} + ‖f − g‖_{Q,2}`. It is the law of
`√r 𝔾_P + √(1 − r) 𝔾_Q + √(r(1 − r)) ξ (P − Q)` for independent `𝔾_P`, `𝔾_Q` and a standard
normal `ξ`, by `Cov_H = r Cov_P + (1 − r) Cov_Q + r(1 − r)(P − Q)(P − Q)ᵀ`
(`covMatrix_twoSampleMix`). The members of `𝓕` are measurable with an envelope
`G ∈ L₂(P) ∩ L₂(Q)`. -/
theorem exists_twoSampleMix_bridge (hFm : ∀ f ∈ 𝓕, Measurable f) (hGP : MemLp G 2 P)
    (hGQ : MemLp G 2 Q) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {νP νQ : Measure (LInf 𝓕)}
    [IsProbabilityMeasure νP] [IsProbabilityMeasure νQ]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (htQ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νQ K)
    (hcP : ∀ᵐ z ∂νP, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist P 𝓕 a b < δ → |z a - z b| ≤ ε)
    (hcQ : ∀ᵐ z ∂νQ, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist Q 𝓕 a b < δ → |z a - z b| ≤ ε)
    (hmP : ∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
      (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    (hmQ : ∀ d (φ : Fin d → 𝓕), νQ.map (coordVec φ) = multivariateGaussian 0
      (covMatrix Q fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, l2Dist P 𝓕 a b + l2Dist Q 𝓕 a b < δ →
        |z a - z b| ≤ ε) ∧
      ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (twoSampleMix r P Q) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
  set ρ : 𝓕 → 𝓕 → ℝ := fun a b => l2Dist P 𝓕 a b + l2Dist Q 𝓕 a b with hρ
  set C := {z : LInf 𝓕 | ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε} with hCdef
  have hCc : IsClosed C := isClosed_setOf_uniformContinuousWrt ρ
  have hCab : ∀ a b : ℝ, ∀ u ∈ C, ∀ v ∈ C, a • u + b • v ∈ C := fun a b u hu v hv =>
    smul_add_smul_mem_setOf_uniformContinuousWrt a b hu hv
  have hP0 : ∀ a b, 0 ≤ l2Dist P 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  have hQ0 : ∀ a b, 0 ≤ l2Dist Q 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  have hρP : ∀ a b, l2Dist P 𝓕 a b ≤ ρ a b := fun a b => le_add_of_nonneg_right (hQ0 a b)
  have hρQ : ∀ a b, l2Dist Q 𝓕 a b ≤ ρ a b := fun a b => le_add_of_nonneg_left (hP0 a b)
  have hνPC : νP Cᶜ = 0 := by
    refine ae_iff.1 (hcP.mono fun z hz ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := hz ε hε
    exact ⟨δ, hδ, fun s t hst => h s t (lt_of_le_of_lt (hρP s t) hst)⟩
  have hνQC : νQ Cᶜ = 0 := by
    refine ae_iff.1 (hcQ.mono fun z hz ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := hz ε hε
    exact ⟨δ, hδ, fun s t hst => h s t (lt_of_le_of_lt (hρQ s t) hst)⟩
  have hf2P : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hGP.of_le (hFm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hG f hf z).trans (le_abs_self _))
  have hf2Q : ∀ f ∈ 𝓕, MemLp f 2 Q := fun f hf =>
    hGQ.of_le (hFm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hG f hf z).trans (le_abs_self _))
  set d := meanDiffLInf (hGP.integrable one_le_two) (hGQ.integrable one_le_two) hG with hd
  have hint : ∀ (R : Measure 𝒳) [IsProbabilityMeasure R], (∀ f ∈ 𝓕, MemLp f 2 R) →
      ∀ s t : 𝓕, ∀ η > 0, l2Dist R 𝓕 s t < η →
        |(∫ x, (s : 𝒳 → ℝ) x ∂R) - ∫ x, (t : 𝒳 → ℝ) x ∂R| ≤ η := by
    intro R _ hR s t η hη hst
    have hm := (hR _ s.2).sub (hR _ t.2)
    have h := abs_integral_le_of_eLpNorm_lt hm hη (by
      rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hst)
    rwa [Pi.sub_def, integral_sub ((hR _ s.2).integrable one_le_two)
      ((hR _ t.2).integrable one_le_two)] at h
  have hdC : d ∈ C := by
    intro ε hε
    refine ⟨ε / 2, by positivity, fun s t hst => ?_⟩
    have aP := hint P hf2P s t (ε / 2) (by positivity) (lt_of_le_of_lt (hρP s t) hst)
    have aQ := hint Q hf2Q s t (ε / 2) (by positivity) (lt_of_le_of_lt (hρQ s t) hst)
    rw [hd, meanDiffLInf_apply, meanDiffLInf_apply]
    calc |(∫ x, (s : 𝒳 → ℝ) x ∂P) - (∫ x, (s : 𝒳 → ℝ) x ∂Q) -
          ((∫ x, (t : 𝒳 → ℝ) x ∂P) - ∫ x, (t : 𝒳 → ℝ) x ∂Q)|
        = |((∫ x, (s : 𝒳 → ℝ) x ∂P) - ∫ x, (t : 𝒳 → ℝ) x ∂P) -
          ((∫ x, (s : 𝒳 → ℝ) x ∂Q) - ∫ x, (t : 𝒳 → ℝ) x ∂Q)| := by ring_nf
      _ ≤ |(∫ x, (s : 𝒳 → ℝ) x ∂P) - ∫ x, (t : 𝒳 → ℝ) x ∂P| +
          |(∫ x, (s : 𝒳 → ℝ) x ∂Q) - ∫ x, (t : 𝒳 → ℝ) x ∂Q| := abs_sub _ _
      _ ≤ ε := by linarith
  have hlineC : ∀ x : ℝ, x • d ∈ C := fun x => by
    simpa using hCab x 0 d hdC d hdC
  obtain ⟨ν₁, hν₁, ht₁, hC₁, hm₁⟩ := exists_indepSum_of_isTight htP htQ (√r) (√(1 - r)) hCc
    (hCab _ _) hνPC hνQC
  have := hν₁
  obtain ⟨νd, hνd, htd, hCd, hmd⟩ := exists_gaussianLine d hCc hlineC
  have := hνd
  obtain ⟨ν, hν, ht, hCν, hm⟩ := exists_indepSum_of_isTight ht₁ htd 1 (√(r * (1 - r))) hCc
    (hCab _ _) hC₁ hCd
  refine ⟨ν, hν, ht, ae_iff.2 hCν, fun k φ => ?_⟩
  have hSP : (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef :=
    posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2P _ (φ j).2)
  have hSQ : (covMatrix Q fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef :=
    posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2Q _ (φ j).2)
  have hSd : (Matrix.vecMulVec (fun j => d (φ j)) (fun j => d (φ j))).PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (fun j => d (φ j))
    simpa using this
  rw [hm, hm₁, hmP, hmQ, hmd, multivariateGaussian_map_smul_conv hSP hSQ,
    multivariateGaussian_map_smul_conv ((hSP.smul (sq_nonneg _)).add (hSQ.smul (sq_nonneg _)))
      hSd,
    covMatrix_twoSampleMix hr0 hr1 (fun j => hf2P _ (φ j).2) (fun j => hf2Q _ (φ j).2),
    one_pow, one_smul, Real.sq_sqrt hr0, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (mul_nonneg hr0 (by linarith))]
  rfl

end Bridge

/-! ### The resampling theorems under alternatives, with the limit constructed -/

section Alternatives

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- Scaling preserves tightness, the concentration on the `ρ`-uniformly continuous paths, and
scales the centered normal marginals: the law of `s U` for `U ∼ ν`. -/
theorem exists_smul_of_isTight {T : Type*} {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {ρ : T → T → ℝ} (hc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b, ρ a b < δ → |z a - z b| ≤ ε)
    {S : ∀ k, (Fin k → T) → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ k c, (S k c).PosSemidef)
    (hm : ∀ k (c : Fin k → T), ν.map (coordVec c) = multivariateGaussian 0 (S k c)) (s : ℝ) :
    ∃ ν' : Measure (LInf T), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      (∀ᵐ z ∂ν', ∀ ε > 0, ∃ δ > 0, ∀ a b, ρ a b < δ → |z a - z b| ≤ ε) ∧
      ∀ k (c : Fin k → T), ν'.map (coordVec c) = multivariateGaussian 0 (s ^ 2 • S k c) := by
  have hsm : Continuous fun z : LInf T => s • z := continuous_const_smul s
  set C := {z : LInf T | ∀ ε > 0, ∃ δ > 0, ∀ a b, ρ a b < δ → |z a - z b| ≤ ε}
  have hCc : IsClosed C := isClosed_setOf_uniformContinuousWrt ρ
  refine ⟨ν.map fun z => s • z,
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance,
    isTight_map_of_continuous ht hsm, ae_iff.2 ?_, fun k c => ?_⟩
  · show (ν.map fun z => s • z) Cᶜ = 0
    rw [Measure.map_apply hsm.measurable hCc.isOpen_compl.measurableSet]
    have h0 : ν Cᶜ = 0 := (ae_iff (μ := ν) (p := fun z => z ∈ C)).1 hc
    have hsub : (fun z : LInf T => s • z) ⁻¹' Cᶜ ⊆ Cᶜ := by
      intro z hz hzC
      have h := smul_add_smul_mem_setOf_uniformContinuousWrt s 0 hzC hzC
      rw [zero_smul, add_zero] at h
      exact hz h
    exact measure_mono_null hsub h0
  · have hcomp : coordVec c ∘ (fun z : LInf T => s • z) =
        (fun v : EuclideanSpace ℝ (Fin k) => s • v) ∘ coordVec c := by
      funext z
      simp [coordVec_smul]
    rw [Measure.map_map (continuous_coordVec c).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul s).measurable (continuous_coordVec c).measurable,
      hm, multivariateGaussian_map_const_smul (hS k c) s]

/-- **The tight Brownian bridge of the pooled law from the Donsker properties under `P` and
`Q`** (van der Vaart and Wellner (2023), Theorems 3.8.1 and 3.8.6, pp. 508 and 511): for
i.i.d. sequences `X` with law `P` and `Y` with law `Q`, a pointwise measurable class with an
envelope `G ∈ L₂(P) ∩ L₂(Q)` that satisfies the library's `L₂` Donsker conditions under `P` and
under `Q` (finite `L₂`-nets, asymptotic `L₂`-equicontinuity of the empirical processes), and
`r ∈ [0, 1]`, there is a tight Borel law on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)`,
`H = r P + (1 − r) Q`, and almost all paths uniformly continuous for
`‖f − g‖_{P,2} + ‖f − g‖_{Q,2}`. -/
theorem exists_twoSampleMix_bridge_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ a b,
        l2Dist (μ.map (X 0)) 𝓕 a b + l2Dist (μ.map (Y 0)) 𝓕 a b < δ → |z a - z b| ≤ ε) ∧
      ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
          fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  obtain ⟨νP, hνP, htP, hcP, hmP⟩ := exists_smul_donskerLimit hX hXind hXid hpm hGP hG hnetP
    haecP 1
  obtain ⟨νQ, hνQ, htQ, hcQ, hmQ⟩ := exists_smul_donskerLimit hY hYind hYid hpm hGQ hG hnetQ
    haecQ 1
  have := hνP
  have := hνQ
  simp only [one_pow, one_smul] at hmP hmQ
  exact exists_twoSampleMix_bridge hpm.1 hGP hGQ hG htP htQ hcP hcQ hmP hmQ hr0 hr1

/-- **Theorems 3.8.6 and 3.8.7 under alternatives, with the limit constructed** (van der Vaart
and Wellner (2023), p. 511): under the hypotheses of `exists_twoSampleMix_bridge_of_donsker`
(no relation between `P` and `Q`), with `m, n → ∞` and `m/N → r` along a countably generated
filter, there is a tight Borel law `ν` on `ℓ^∞(𝓕)` with the marginals `N(0, Cov_H)` of the
`H`-Brownian bridge, `H = r P + (1 − r) Q`, such that for every resample size `k` with
`k ≥ c (m + n)` eventually (`c > 0`) the conditional law of the two-sample bootstrap process
`√k(ℙ̂_{k,N} − ℍ_N)` given the pooled sample converges to `ν` in outer probability and almost
surely.

Relative to the book: the book's `‖P‖_𝓕, ‖Q‖_𝓕 < ∞` and Donsker property are replaced by the
library's `L₂` Donsker conditions with pointwise measurability and an envelope in
`L₂(P) ∩ L₂(Q)` (the book's own envelope condition of Theorem 3.8.7); `r ∈ [0, 1]` and any
resample size of order `N` (the book: `λ ∈ (0, 1)`, `k = m`); no independence between the two
samples is used. -/
theorem exists_poolBootLawLInf_limit_of_donsker_mix (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε)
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
        (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
          fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      ∀ (k : ι → ℕ) (c : ℝ), 0 < c → (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) →
        CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν ∧
        ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
            (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := mem_Icc_of_tendsto_div_add hr
  obtain ⟨ν, hνp, htν, hνc, hνm⟩ := exists_twoSampleMix_bridge_of_donsker hX hXind hXid hY
    hYind hYid hpm hGP hGQ hG hnetP hnetQ haecP haecQ hr0 hr1
  have := hνp
  obtain ⟨D, hD, hnetD⟩ := exists_countable_add_l2Dist_net hnetP hnetQ
  have hP0 : ∀ a b, 0 ≤ l2Dist (μ.map (X 0)) 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  have hQ0 : ∀ a b, 0 ≤ l2Dist (μ.map (Y 0)) 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  refine ⟨ν, hνp, htν, hνm, fun k c hc hkc => ⟨?_, ?_⟩⟩
  · exact condWeakConvOuterProb_poolBootLawLInf_of_donsker hX hXind hXid hY hYind hYid hpm hGP
      hGQ hG haecP haecQ hm hn hr hc hkc (fun a b => le_add_of_nonneg_right (hQ0 a b))
      (fun a b => le_add_of_nonneg_left (hP0 a b)) hnetD hνc hνm
  · exact ae_tendsto_dBL_poolBootLawLInf_of_donsker hX hXind hXid hY hYind hYid hpm hGP hGQ hG
      haecP haecQ hm hn hr hc hkc (fun a b => le_add_of_nonneg_right (hQ0 a b))
      (fun a b => le_add_of_nonneg_left (hP0 a b)) hD hnetD hνc hνm

/-- **Theorems 3.8.1 and 3.8.2 under alternatives, with the limit constructed** (van der Vaart
and Wellner (2023), p. 508): under the hypotheses of
`exists_poolBootLawLInf_limit_of_donsker_mix`, for subsample sizes `c (m + n) ≤ k ≤ m + n`
(`c > 0`) with `k/N → κ`, there is a tight Borel law `ν` on `ℓ^∞(𝓕)` with the marginals
`N(0, (1 − κ) Cov_H)` (the law of `√(1 − κ) 𝔾_H`, `H = r P + (1 − r) Q`) such that the
conditional law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` given the pooled sample
converges to `ν` in outer probability (Theorem 3.8.1) and almost surely (Theorem 3.8.2). The
book takes `k = m`, so `κ = r = λ ∈ (0, 1)`. The envelope `G ∈ L₂(P) ∩ L₂(Q)` is an extra
assumption for Theorem 3.8.1 (the book assumes only `‖P‖_𝓕, ‖Q‖_𝓕 < ∞` there) and the book's
own condition for Theorem 3.8.2. -/
theorem exists_permLawLInf_limit_of_donsker_mix (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε)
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
        ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
          fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
          (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := mem_Icc_of_tendsto_div_add hr
  have hκ1 : κ ≤ 1 := le_of_tendsto hκ (Eventually.of_forall fun i =>
    div_le_one_of_le₀ (by exact_mod_cast hk i) (by positivity))
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_twoSampleMix hr0 hr1 (μ.map (X 0)) (μ.map (Y 0))
  obtain ⟨ν₀, hν₀p, htν₀, hνc₀, hνm₀⟩ := exists_twoSampleMix_bridge_of_donsker hX hXind hXid hY
    hYind hYid hpm hGP hGQ hG hnetP hnetQ haecP haecQ hr0 hr1
  have := hν₀p
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0))) := fun f hf =>
    memLp_twoSampleMix (memLp_two_of_envelope hpm hGP hG hf) (memLp_two_of_envelope hpm hGQ hG hf)
  obtain ⟨ν, hνp, htν, hνc, hνm⟩ := exists_smul_of_isTight htν₀ hνc₀
    (fun k φ => posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2 _ (φ j).2)) hνm₀
    (√(1 - κ))
  have := hνp
  rw [Real.sq_sqrt (by linarith)] at hνm
  obtain ⟨D, -, hnetD⟩ := exists_countable_add_l2Dist_net hnetP hnetQ
  have hP0 : ∀ a b, 0 ≤ l2Dist (μ.map (X 0)) 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  have hQ0 : ∀ a b, 0 ≤ l2Dist (μ.map (Y 0)) 𝓕 a b := fun _ _ => ENNReal.toReal_nonneg
  refine ⟨ν, hνp, htν, hνm, ?_, ?_⟩
  · exact condWeakConvOuterProb_permLawLInf_of_donsker_hajek hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG haecP haecQ hm hn hk hc hkc hr hκ
      (fun a b => le_add_of_nonneg_right (hQ0 a b)) (fun a b => le_add_of_nonneg_left (hP0 a b))
      hnetD hνc fun d φ _ => hνm d φ
  · exact ae_tendsto_dBL_permLawLInf_of_donsker_hajek hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG haecP haecQ hm hn hk hc hkc hr hκ
      (fun a b => le_add_of_nonneg_right (hQ0 a b)) (fun a b => le_add_of_nonneg_left (hP0 a b))
      hnetD hνc fun d φ _ => hνm d φ

end Alternatives

/-! ### Critical values under alternatives -/

section CriticalValues

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Convergence of the bootstrap critical values under alternatives, with no assumed step**
(van der Vaart and Wellner (2023), p. 511: "`ĉ_{m,n} → c_H` … in probability and almost
surely"). Under the hypotheses of `exists_poolBootLawLInf_limit_of_donsker_mix`, with
`m/N → r ∈ (0, 1)` and `α ∈ (0, 1)`, let `ν` be the law of a tight `H`-Brownian bridge on
`ℓ^∞(𝓕)`, `H = r P + (1 − r) Q` (tight, with marginals `N(0, Cov_H)`; it exists by
`exists_twoSampleMix_bridge_of_donsker` and is unique by Lemma 1.5.3), and
`c_H = upperQuantile (ν ∘ ‖·‖⁻¹) α`. Then the two-sample bootstrap critical value `ĉ_{m,n}`
(`bootCritVal`) converges to `c_H` in outer probability and for almost every data sequence.
`P` and `Q` are arbitrary; the positive density of `‖𝔾_H‖_𝓕` (Beran and Millar (1986)) is
replaced by Corollary A.2.10. -/
theorem tendsto_bootCritVal_of_donsker_mix (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε)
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
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoOuterProb μ (fun i ω => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun i => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_twoSampleMix hr0.le hr1.le (μ.map (X 0)) (μ.map (Y 0))
  obtain ⟨ν₀, hν₀p, ht₀, hm₀, hconv⟩ := exists_poolBootLawLInf_limit_of_donsker_mix hX hXind
    hXid hY hYind hYid hpm hGP hGQ hG hnetP hnetQ haecP haecQ hm hn hr
  have : IsProbabilityMeasure ν₀ := hν₀p
  have heq : ν = ν₀ :=
    measure_eq_of_map_coordVec_eq_of_isTight htν ht₀ fun k c => by rw [hνm, hm₀]
  subst heq
  obtain ⟨h₁, h₁'⟩ := hconv m (r / 2) (by positivity)
    (eventually_half_mul_add_le_left hm hr hr0)
  obtain ⟨h₂, h₂'⟩ := hconv n ((1 - r) / 2) (by linarith)
    (eventually_half_mul_add_le_right hm hr hr1)
  have := isProbabilityMeasure_map_norm ν
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0))) := fun f hf =>
    memLp_twoSampleMix (memLp_two_of_envelope hpm hGP hG hf) (memLp_two_of_envelope hpm hGQ hG hf)
  have hL : IsPairNormLaw (ν.map (‖·‖)) ν ν (√(1 - r)) (√r) :=
    isPairNormLaw_map_norm_of_gaussian htν
      (fun k c => ⟨_, posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2 _ (c j).2),
        hνm k c⟩)
      (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr0.le]; ring)
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  exact ⟨tendstoOuterProb_bootCritVal hG hm hr h₁ h₂ hL hc,
    ae_tendsto_bootCritVal hG hm hr h₁' h₂' hL hc⟩

/-- **Convergence of the permutation critical values under alternatives, with no assumed
step** (van der Vaart and Wellner (2023), p. 509: "`c̃_{m,n} → c_H` in probability and almost
surely"). Under the hypotheses of `tendsto_bootCritVal_of_donsker_mix`, the permutation
critical value `c̃_{m,n}` (3.8.3) of the Kolmogorov–Smirnov statistic converges to
`c_H = upperQuantile (ν ∘ ‖·‖⁻¹) α` in outer probability and for almost every data sequence.
The limit of the permutation process is `√(1 − r) 𝔾_H`
(`exists_permLawLInf_limit_of_donsker_mix` with `k = m`), and the scale `(1 − λ_N)^{-1/2}` of
`D̃_{m,n}` cancels the factor `√(1 − r)`. -/
theorem tendsto_permCritVal_ksStat_of_donsker_mix (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε)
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
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoOuterProb μ (fun i ω => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun i => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (𝓝 (upperQuantile (ν.map (‖·‖)) α)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_twoSampleMix hr0.le hr1.le (μ.map (X 0)) (μ.map (Y 0))
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0))) := fun f hf =>
    memLp_twoSampleMix (memLp_two_of_envelope hpm hGP hG hf) (memLp_two_of_envelope hpm hGQ hG hf)
  have hPSD : ∀ d (φ : Fin d → 𝓕), (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
      fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2 _ (φ j).2)
  obtain ⟨ν₀, hν₀p, ht₀, hm₀, h₁, h₁'⟩ := exists_permLawLInf_limit_of_donsker_mix hX hXind
    hXid hY hYind hYid hpm hGP hGQ hG hnetP hnetQ haecP haecQ hm hn (k := m)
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
      hνm d φ, multivariateGaussian_map_const_smul (hPSD d φ) s, hs,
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

end CriticalValues

/-! ### Consistency of the two tests against every alternative -/

section Consistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- Events in the first sample of the canonical two-sample space: `(P^∞ ⊗ Q^∞)(A × 𝒳^∞)
= P^∞(A)` for every set `A` (outer measures). -/
theorem measure_fst_preimage_canonLaw_prod (A : Set (ℕ → 𝒳)) :
    ((canonLaw P).prod (canonLaw Q)) (Prod.fst ⁻¹' A) = canonLaw P A := by
  rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set (ℕ → 𝒳)) by ext; simp, Measure.prod_prod,
    measure_univ, mul_one]

/-- Events in the second sample of the canonical two-sample space. -/
theorem measure_snd_preimage_canonLaw_prod (A : Set (ℕ → 𝒳)) :
    ((canonLaw P).prod (canonLaw Q)) (Prod.snd ⁻¹' A) = canonLaw Q A := by
  rw [show Prod.snd ⁻¹' A = (univ : Set (ℕ → 𝒳)) ×ˢ A by ext; simp, Measure.prod_prod,
    measure_univ, one_mul]

/-- The asymptotic equicontinuity of `IsDonskerL2 P 𝓕` for the first sample of the canonical
two-sample space. -/
theorem IsDonskerL2.aec_fst (hP : IsDonskerL2 P 𝓕) (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ((canonLaw P).prod (canonLaw Q)) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
          x < |empProc P (f - g) (fun i : Fin n => ω.1 i)|} ≤ η := by
  intro x hx η hη
  obtain ⟨δ, hδ, h⟩ := hP.2.2 x hx η hη
  refine ⟨δ, hδ, h.mono fun n hn => ?_⟩
  exact (measure_fst_preimage_canonLaw_prod (Q := Q) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
    eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}).trans_le hn

/-- The asymptotic equicontinuity of `IsDonskerL2 Q 𝓕` for the second sample of the canonical
two-sample space. -/
theorem IsDonskerL2.aec_snd (hQ : IsDonskerL2 Q 𝓕) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ((canonLaw P).prod (canonLaw Q)) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧
          x < |empProc Q (f - g) (fun i : Fin n => ω.2 i)|} ≤ η := by
  intro x hx η hη
  obtain ⟨δ, hδ, h⟩ := hQ.2.2 x hx η hη
  refine ⟨δ, hδ, h.mono fun n hn => ?_⟩
  exact (measure_snd_preimage_canonLaw_prod (P := P) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
    eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧
      x < |empProc Q (f - g) (fun i : Fin n => canonSample i ω)|}).trans_le hn

/-- **Consistency of the bootstrap Kolmogorov–Smirnov test against every alternative, with no
assumed step** (van der Vaart and Wellner (2023), p. 509: "the sequence of tests is consistent
against any alternative `(P, Q)` for which `‖P − Q‖_𝓕 > 0` and for which `𝓕` is both `P`- and
`Q`-Donsker", with p. 511 for the bootstrap critical values). On the canonical two-sample
space `(𝒳^∞ × 𝒳^∞, P^∞ ⊗ Q^∞)`, let `𝓕` be pointwise measurable, `P`- and `Q`-Donsker
(`IsDonskerL2`), with an envelope `G ∈ L₂(P) ∩ L₂(Q)`, and let `Pf₀ ≠ Qf₀` for some
`f₀ ∈ 𝓕`. If `m, n → ∞` with `m/N → r ∈ (0, 1)` along a countably generated filter and
`α ∈ (0, 1)`, then `P*(D_{m,n} ≤ ĉ_{m,n}) → 0`. The bootstrap limit (the tight
`H`-Brownian bridge) is constructed (`exists_poolBootLawLInf_limit_of_donsker_mix`) and its
strict crossing at the upper `α`-quantile comes from Corollary A.2.10. -/
theorem tendsto_measure_ksStat_le_bootCritVal_of_donsker [Nonempty 𝓕]
    (hP : IsDonskerL2 P 𝓕) (hQ : IsDonskerL2 Q 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 P) (hGQ : MemLp G 2 Q) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hPQ : ∫ x, f₀ x ∂P ≠ ∫ x, f₀ x ∂Q)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat hG (m i) (n i) (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) ≤ bootCritVal 𝓕 (m i) (n i) α
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l
      (𝓝 0) := by
  set μ := (canonLaw P).prod (canonLaw Q) with hμ
  let X : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.1 j
  let Y : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.2 j
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hY : ∀ i, Measurable (Y i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have hXind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod (canonLaw Q)
  have hYind : iIndepFun Y μ := iIndepFun_snd_prod_canonLaw Q (canonLaw P)
  have hPX : ∀ i, μ.map (X i) = P := map_fst_canonLaw_prod (canonLaw Q)
  have hPY : ∀ i, μ.map (Y i) = Q := map_snd_prod_canonLaw Q (canonLaw P)
  have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hPX, hPX]⟩
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hPY, hPY]⟩
  have hGP' : MemLp G 2 (μ.map (X 0)) := by rw [hPX]; exact hGP
  have hGQ' : MemLp G 2 (μ.map (Y 0)) := by rw [hPY]; exact hGQ
  have hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    rw [hPX]; exact hP.2.1
  have hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε := by
    rw [hPY]; exact hQ.2.1
  have haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η := by
    rw [hPX]; exact hP.aec_fst Q
  have haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η := by
    rw [hPY]; exact hQ.aec_snd P
  obtain ⟨ν, hνp, htν, hνm, hconv⟩ := exists_poolBootLawLInf_limit_of_donsker_mix hX hXind hXid
    hY hYind hYid hpm hGP' hGQ' hG hnetP hnetQ haecP haecQ hm hn hr
  have := hνp
  rw [hPX, hPY] at hνm
  obtain ⟨h₁, -⟩ := hconv m (r / 2) (by positivity) (eventually_half_mul_add_le_left hm hr hr0)
  obtain ⟨h₂, -⟩ := hconv n ((1 - r) / 2) (by linarith)
    (eventually_half_mul_add_le_right hm hr hr1)
  have := isProbabilityMeasure_map_norm ν
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (twoSampleMix r P Q) := fun f hf =>
    memLp_twoSampleMix (memLp_two_of_envelope hpm hGP hG hf) (memLp_two_of_envelope hpm hGQ hG hf)
  have := isProbabilityMeasure_twoSampleMix hr0.le hr1.le P Q
  have hL : IsPairNormLaw (ν.map (‖·‖)) ν ν (√(1 - r)) (√r) :=
    isPairNormLaw_map_norm_of_gaussian htν
      (fun k c => ⟨_, posSemidef_covMatrix (MemLp.of_eval_piLp fun j => hf2 _ (c j).2),
        hνm k c⟩)
      (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr0.le]; ring)
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  have hGPi := hGP.integrable one_le_two
  have hGQi := hGQ.integrable one_le_two
  have hBP := isPointwiseCenteredBounded_of_envelope hGPi hG
  have hBQ := isPointwiseCenteredBounded_of_envelope hGQi hG
  obtain ⟨L', hL'p, htL, hw, -⟩ := hP.weakConv_twoSampleProc hQ hpm.1 hGPi hG hGQi hG hBP hBQ
    hm hn hr
  have := hL'p
  have hd0 : 0 < ‖meanDiffLInf hGPi hGQi hG‖ := by
    refine lt_of_lt_of_le ?_ (abs_apply_le_norm _ ⟨f₀, hf₀⟩)
    rw [meanDiffLInf_apply]
    exact abs_pos.2 (sub_ne_zero.2 hPQ)
  exact tendsto_measure_ksStat_le_bootCritVal hG hBP hBQ hm hn hr htL hw
    (meanDiffLInf_apply hGPi hGQi hG) hd0 h₁ h₂ hL hc

/-- **Consistency of the permutation Kolmogorov–Smirnov test against every alternative, with
no assumed step** (van der Vaart and Wellner (2023), p. 509: "the sequence of tests is
consistent against any alternative `(P, Q)` for which `‖P − Q‖_𝓕 > 0` and for which `𝓕` is both
`P`- and `Q`-Donsker"). Under the hypotheses of
`tendsto_measure_ksStat_le_bootCritVal_of_donsker`, `P*(D_{m,n} ≤ c̃_{m,n}) → 0` for the
permutation critical values (3.8.3). The permutation limit `√(1 − r) 𝔾_H` is constructed
(`exists_permLawLInf_limit_of_donsker_mix`). -/
theorem tendsto_measure_ksStat_le_permCritVal_of_donsker [Nonempty 𝓕]
    (hP : IsDonskerL2 P 𝓕) (hQ : IsDonskerL2 Q 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 P) (hGQ : MemLp G 2 Q) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hPQ : ∫ x, f₀ x ∂P ≠ ∫ x, f₀ x ∂Q)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat hG (m i) (n i) (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) ≤ permCritVal (ksStat hG (m i) (n i)) α
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l
      (𝓝 0) := by
  set μ := (canonLaw P).prod (canonLaw Q) with hμ
  let X : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.1 j
  let Y : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.2 j
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hY : ∀ i, Measurable (Y i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have hXind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod (canonLaw Q)
  have hYind : iIndepFun Y μ := iIndepFun_snd_prod_canonLaw Q (canonLaw P)
  have hPX : ∀ i, μ.map (X i) = P := map_fst_canonLaw_prod (canonLaw Q)
  have hPY : ∀ i, μ.map (Y i) = Q := map_snd_prod_canonLaw Q (canonLaw P)
  have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hPX, hPX]⟩
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hPY, hPY]⟩
  have hGP' : MemLp G 2 (μ.map (X 0)) := by rw [hPX]; exact hGP
  have hGQ' : MemLp G 2 (μ.map (Y 0)) := by rw [hPY]; exact hGQ
  have hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    rw [hPX]; exact hP.2.1
  have hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε := by
    rw [hPY]; exact hQ.2.1
  have haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η := by
    rw [hPX]; exact hP.aec_fst Q
  have haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η := by
    rw [hPY]; exact hQ.aec_snd P
  obtain ⟨ν, hνp, htν, hνm, h, -⟩ := exists_permLawLInf_limit_of_donsker_mix hX hXind hXid
    hY hYind hYid hpm hGP' hGQ' hG hnetP hnetQ haecP haecQ hm hn (k := m)
    (fun i => Nat.le_add_right _ _) (c := r / 2) (by positivity)
    (eventually_half_mul_add_le_left hm hr hr0) hr hr
  have := hνp
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν
    (fun k c => ⟨_, hνm k c⟩) hα0 hα1
  have hGPi := hGP.integrable one_le_two
  have hGQi := hGQ.integrable one_le_two
  have hBP := isPointwiseCenteredBounded_of_envelope hGPi hG
  have hBQ := isPointwiseCenteredBounded_of_envelope hGQi hG
  obtain ⟨L', hL'p, htL, hw, -⟩ := hP.weakConv_twoSampleProc hQ hpm.1 hGPi hG hGQi hG hBP hBQ
    hm hn hr
  have := hL'p
  have hd0 : 0 < ‖meanDiffLInf hGPi hGQi hG‖ := by
    refine lt_of_lt_of_le ?_ (abs_apply_le_norm _ ⟨f₀, hf₀⟩)
    rw [meanDiffLInf_apply]
    exact abs_pos.2 (sub_ne_zero.2 hPQ)
  exact tendsto_measure_ksStat_le_permCritVal hG hBP hBQ hm hn hr hr1 htL hw
    (meanDiffLInf_apply hGPi hGQi hG) hd0 h hα0.le hc

end Consistency

/-! ### Non-vacuity: the Kolmogorov–Smirnov tests on the real line -/

section Example

/-- **Non-vacuity of the consistency theorems, with a genuine alternative**: the two-sample
Kolmogorov–Smirnov test on `ℝ` with the class of rational half-line indicators
`x ↦ 1{x ≥ q}`, two independent samples of equal sizes `m = n` from laws `P` and `Q`
(`λ = 1/2`) and `α ∈ (0, 1)`. If `P[q, ∞) ≠ Q[q, ∞)` for some rational `q` (for instance
`P = δ₀`, `Q = δ₁`, `q = 1`: `dirac_Ici_one_ne`), then both the bootstrap test and the
permutation test are consistent: `P*(D_{n,n} ≤ ĉ_{n,n}) → 0` and `P*(D_{n,n} ≤ c̃_{n,n}) → 0`.
Every hypothesis of `tendsto_measure_ksStat_le_bootCritVal_of_donsker` and
`tendsto_measure_ksStat_le_permCritVal_of_donsker` is discharged. -/
theorem tendsto_measure_ksStat_le_critVal_ratHalfLine (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {q : ℚ}
    (hq : P (Ici (q : ℝ)) ≠ Q (Ici (q : ℝ))) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat ratHalfLineClass_le_one i i (Fin.append (fun j : Fin i => ω.1 j)
        (fun j : Fin i => ω.2 j)) ≤ bootCritVal ratHalfLineClass i i α
          (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop (𝓝 0) ∧
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat ratHalfLineClass_le_one i i (Fin.append (fun j : Fin i => ω.1 j)
        (fun j : Fin i => ω.2 j)) ≤ permCritVal (ksStat ratHalfLineClass_le_one i i) α
          (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop (𝓝 0) := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : ∀ (R : Measure ℝ) [IsProbabilityMeasure R],
      l2BracketingIntegral R 1 ratHalfLineClass ≠ ⊤ := fun R _ =>
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hDP := isDonskerL2_of_l2Bracketing hmeas (hJ P)
  have hDQ := isDonskerL2_of_l2Bracketing hmeas (hJ Q)
  have hfq : ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) ∈ ratHalfLineClass := mem_range_self q
  have hPQ : ∫ x, (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂P ≠
      ∫ x, (Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂Q := by
    rw [integral_indicator_const _ measurableSet_Ici, integral_indicator_const _ measurableSet_Ici,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def]
    exact fun h => hq ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).1 h)
  have hr := tendsto_natCast_div_add_self
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨tendsto_measure_ksStat_le_bootCritVal_of_donsker hDP hDQ hpm (memLp_const 1)
      (memLp_const 1) ratHalfLineClass_le_one hfq hPQ (l := atTop) (m := id) (n := id)
      tendsto_id tendsto_id hr hr0 hr1 hα0 hα1,
    tendsto_measure_ksStat_le_permCritVal_of_donsker hDP hDQ hpm (memLp_const 1)
      (memLp_const 1) ratHalfLineClass_le_one hfq hPQ (l := atTop) (m := id) (n := id)
      tendsto_id tendsto_id hr hr0 hr1 hα0 hα1⟩

/-- The hypothesis of `tendsto_measure_ksStat_le_critVal_ratHalfLine` is satisfiable:
`δ₀[1, ∞) = 0 ≠ 1 = δ₁[1, ∞)`. -/
theorem dirac_Ici_one_ne :
    (Measure.dirac (0 : ℝ)) (Ici ((1 : ℚ) : ℝ)) ≠ (Measure.dirac (1 : ℝ)) (Ici ((1 : ℚ) : ℝ)) := by
  rw [Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici]
  simp

end Example

end EmpiricalProcess
