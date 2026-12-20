/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosQMD
import EmpiricalProcess.Statistics.LANDQM
import EmpiricalProcess.Probability.ConverseCLT
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Fang and Santos (2019): estimators linear in a Donsker empirical process

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 3.4: the path (29) and Assumption 5 (p. 393), Lemma 3.1 (p. 394),
Theorem 3.3 (pp. 394–395) and Corollary 3.2 (p. 396); Supplementary Appendix, p. 10 (contiguity
of the local laws from (29)).

## Setting

The data are an i.i.d. sample `y = (y₁, …, yₙ)` with law `Pⁿ` under the null and
`P_{λ/√n}ⁿ` under the local alternatives, for a path `t ↦ Pₜ` differentiable in quadratic mean
at `0` with score `g` (display (29)). The Lean variable `c` is the paper's local parameter `λ`.
The estimator `θ̂_n` takes values in an arbitrary real normed space `D` (for instance
`ℝ^{d_z} × ℓ^∞(B)` in Example 2.2), and is assumed linear in the empirical process of a
`P`-Donsker class `𝓕` up to a remainder that vanishes in outer probability:

`r_n(θ̂_n − θ₀) = A(𝔾ₙ) + o_{P*}(1)` under `Pⁿ`, with `A : ℓ^∞(𝓕) → D` continuous linear.

This covers every estimator obtained from the empirical measure by the functional delta method
(van der Vaart and Wellner (2023), Theorem 3.10.4, with `A` the Hadamard derivative), with
`ℓ^∞(𝓕)` in place of `ℝ^k`.

## Main results

* `IsDonsker.exists_weakConv_pi`: the Donsker property on `(𝒳ⁿ, Pⁿ)`.
* `weakConv_smul_sub_of_empProcLInf`: `r_n(θ̂_n − θ₀) ⇝ A(𝔾)` under `Pⁿ`, `𝔾 ∼ ν` the Donsker
  limit (Assumption 2 under the null).
* `weakConv_prod_empProc_of_empProcLInf`: **the joint central limit theorem `hjoint`** of
  `Literature/FangSantosQMD.lean` for such estimators:
  `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ (A(𝔾|_𝓕), 𝔾(g))` under `Pⁿ`, with `𝔾` the tight limit of the
  empirical process on the formal union `𝓕 ⊕ {g}` (centred Gaussian marginals with the
  covariance of `P`).
* `weakConv_local_of_qmdPath_of_empProcLInf`: **contiguity and Assumption 5 (ii) from the path
  (29)**: `P_{λ/√n}ⁿ ◁▷ Pⁿ` and `r_n(θ̂_n − θ_n) ⇝ A(𝔾)` under the local laws, given
  `r_n(θ_n − θ₀) → θ'` and the pathwise-derivative condition `A(λ P(· g)) = θ'` (`hpd`).
  No Gaussianity, separability or completeness of `D` is used; the infinite-dimensional
  Le Cam step is Theorem 3.11.12 of van der Vaart and Wellner (2023) for the Donsker class,
  followed by the continuous mapping theorem for `A`.
* Lemma 3.1, Theorem 3.3 and Corollary 3.2 along the path (29) for such estimators, with the
  bootstrap (Assumption 3 (ii)) and derivative-estimator (Assumption 4) hypotheses required
  under the null laws only: `HadamardDirDiff.weakConv_local_of_qmdPath_of_empProcLInf`,
  `HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf`,
  `HadamardDirDiff.limsup_rejection_local_le_of_qmdPath_of_empProcLInf`.
* `exists_isCompact_subset_map_compl_le`: the compactness hypotheses (`hcpt`, `hcptθ`) when
  `A` (shifted by `θ'`) maps into `D₀`.
* Non-vacuity: `weakConv_local_ratHalfLine_gaussShift` (the empirical distribution function
  on the rational half-lines in `ℓ^∞`, the normal location path `N(t, 1)`, `λ` arbitrary;
  every hypothesis discharged, the limit the Donsker limit `ν` itself) and
  `weakConv_local_ratHalfLine_gaussShift_eval` (Lemma 3.1 for the evaluation `z ↦ z(1_{[0,∞)})`),
  and `weakConv_prod_empProc_ratHalfLine_gaussShift` (the null results
  `weakConv_smul_sub_of_empProcLInf` and `weakConv_prod_empProc_of_empProcLInf` in the same
  setting, with the score `g(x) = x`).
* No fully discharged example is given here for the Theorem 3.3 and Corollary 3.2 variants (one
  for the Theorem 3.3 variant, in `ℝ^{d_z} × ℓ^∞(B)`, is
  `intervalRegression_rejection_local_efron_example` in
  `Literature/FangSantosIntervalLinear.lean`): in this setting the local and compactness
  hypotheses are witnessed by the examples above and `hboot`
  for the Efron bootstrap by `tendsto_measure_dBL_efron_ratHalfLine`
  (`Literature/FangSantosDonskerBootstrap.lean`), but the quantile condition `hq` (and, for
  Corollary 3.2, `hcont`) for the law of `φ'(A(𝔾))` and `hA4` for a derivative estimator are not
  verified together in this half-line setting. A Theorem 3.3 example with every
  hypothesis discharged, the Efron bootstrap and the pre-test estimator (26), is in
  `Literature/FangSantosEfronPretest.lean` (through the Gaussian route of
  `Literature/FangSantosQMD.lean`).

## Relation to the paper

* The hypothesis `hlin` (asymptotic linearity in the empirical process of a Donsker class)
  replaces the paper's Assumption 2, which asks only that `r_n(θ̂_n − θ₀) ⇝ G₀` with `G₀` tight.
  It is strictly stronger, and it is what makes Assumption 5 (ii) derivable.
* The paper's Assumption 5 (ii) (the local limit of `r_n(θ̂_n − θ_n)` is the null limit `G₀`)
  is derived, not assumed. The condition `hpd` is the standard regularity (pathwise
  differentiability) condition; it is not a display of the paper.
* For a Gaussian joint limit in a separable Banach space `D`, `Literature/FangSantosQMD.lean`
  derives Assumption 5 (ii) from `hjoint`; that route needs a separable `D`, which excludes
  `ℓ^∞(B)`. The route here needs no separability: the shift of the Donsker limit under the local
  laws is identified in `ℓ^∞(𝓕)` through its finite-dimensional marginals.
* As in `Literature/FangSantosQMD.lean`, `θ_n` is an arbitrary deterministic sequence with
  `r_n(θ_n − θ₀) → θ'`; only `hlim` and `hpd` tie it to the path.

## Literature inputs

None: Theorem 3.11.12 and Lemma 3.11.11 of van der Vaart and Wellner (2023) are proved in the
library (`weakConv_empProc_of_differentiableInQuadraticMean`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D]

/-- **The Donsker property on `(𝒳ⁿ, Pⁿ)`**: for a `P`-Donsker class (`IsDonsker`, p. 130 of
van der Vaart and Wellner (2023), stated on `(𝒳^∞, P^∞)`), the empirical process of the sample
`y ∈ 𝒳ⁿ` converges weakly in `ℓ^∞(𝓕)` under `Pⁿ` to a tight Borel probability measure. The
coordinate projection `𝒳^∞ → 𝒳ⁿ` is perfect (`weakConv_canonLaw_seqTake_iff`). -/
theorem IsDonsker.exists_weakConv_pi (hD : IsDonsker P 𝓕) (hB : IsPointwiseCentredBounded P 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
        (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν := by
  obtain ⟨hB', ν, hν, ht, hw⟩ := hD
  exact ⟨ν, hν, ht,
    (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y)).1 hw⟩

/-- **Estimators linear in the empirical process, under the null** (Assumption 2 of Fang and
Santos (2019), p. 384, for such estimators): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` under `Pⁿ` and
`r_n(θ̂_n − θ₀) = A(𝔾ₙ) + o_{P*}(1)` with `A` continuous linear, then `r_n(θ̂_n − θ₀) ⇝ A(𝔾)`,
`𝔾 ∼ ν`. The continuous mapping theorem and Slutsky's lemma. -/
theorem weakConv_smul_sub_of_empProcLInf (hB : IsPointwiseCentredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    (A : LInf 𝓕 →L[ℝ] D) {r : ℕ → ℝ} {θ₀ : D} {θh : ∀ n, (Fin n → 𝒳) → D}
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0)) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => r n • (θh n y - θ₀)) atTop (ν.map A) := by
  have : IsProbabilityMeasure (ν.map A) :=
    (Measure.isProbabilityMeasure_map_iff A.continuous.aemeasurable).2 inferInstance
  refine (hν.map A.continuous).of_distTendstoOuterProb fun ε hε =>
    (hlin ε hε).congr fun n => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq]
  rw [dist_comm, dist_eq_norm]

/-- The pair `(A(z|_𝓕), z(g))` for `z ∈ ℓ^∞(𝓕 ⊕ {g})`. -/
noncomputable def linearScorePair (A : LInf 𝓕 →L[ℝ] D) (g : 𝒳 → ℝ)
    (z : LInf (𝓕 ⊕ ({g} : Set (𝒳 → ℝ)))) : D × ℝ :=
  (A (lInfInl z), z (Sum.inr ⟨g, mem_singleton g⟩))

omit [MeasurableSpace 𝒳] [MeasurableSpace D] [BorelSpace D] in
theorem continuous_linearScorePair (A : LInf 𝓕 →L[ℝ] D) (g : 𝒳 → ℝ) :
    Continuous (linearScorePair A g) :=
  (A.continuous.comp continuous_lInfInl).prodMk (continuous_apply_linf _)

/-- **The joint central limit theorem `hjoint` for estimators linear in a Donsker empirical
process** (the hypothesis `hjoint` of `weakConv_local_of_qmdPath`, Fang and Santos (2019),
Section 3.4). Let `𝓕` be a `P`-Donsker class of measurable functions, `g` measurable in
`L₂(P)`, and `r_n(θ̂_n − θ₀) = A(𝔾ₙ) + o_{P*}(1)` under `Pⁿ`, `A` continuous linear into any
normed space `D`. Then `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ (A(𝔾|_𝓕), 𝔾(g))` under `Pⁿ`, where `𝔾` is a
tight Borel law on `ℓ^∞(𝓕 ⊕ {g})` with centred Gaussian marginals of covariance `cov_P`. The
joint step is the convergence on the formal union `𝓕 ⊕ {g}` (`exists_weakConv_sumLInf_empProc`,
from the asymptotic tightness of each part and the multivariate central limit theorem). -/
theorem weakConv_prod_empProc_of_empProcLInf (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCentredBounded P 𝓕) (A : LInf 𝓕 →L[ℝ] D)
    {g : 𝒳 → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P) {r : ℕ → ℝ} {θ₀ : D}
    {θh : ∀ n, (Fin n → 𝒳) → D}
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf (𝓕 ⊕ ({g} : Set (𝒳 → ℝ)))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 ⊕ ({g} : Set (𝒳 → ℝ)))), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → 𝓕 ⊕ ({g} : Set (𝒳 → ℝ))), ν.map (coordVec c) =
        multivariateGaussian 0 (empiricalCovMatrix (canonLaw P) canonSample
          fun j => sumVal (c j))) ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
        (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop
        (ν.map (linearScorePair A g)) := by
  have hF2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  obtain ⟨hBg, νg, hνg, htg, hwg⟩ := isDonsker_singleton (P := P) hgm hg2
  have := hνg
  obtain ⟨hB', ν𝓕, hν𝓕, ht𝓕, hw𝓕⟩ := hD
  have := hν𝓕
  have : Nonempty (𝓕 ⊕ ({g} : Set (𝒳 → ℝ))) := ⟨Sum.inr ⟨g, mem_singleton g⟩⟩
  have hm : ∀ t : 𝓕 ⊕ ({g} : Set (𝒳 → ℝ)), Measurable (sumVal t) := by
    rintro (f | f)
    · exact hFm f f.2
    · show Measurable (f : 𝒳 → ℝ)
      rw [mem_singleton_iff.1 f.2]
      exact hgm
  have h2 : ∀ t : 𝓕 ⊕ ({g} : Set (𝒳 → ℝ)), MemLp (sumVal t) 2 P := by
    rintro (f | f)
    · exact hF2 f f.2
    · show MemLp (f : 𝒳 → ℝ) 2 P
      rw [mem_singleton_iff.1 f.2]
      exact hg2
  obtain ⟨ν, hν, ht, hw, hmarg⟩ := exists_weakConv_sumLInf_empProc hB hBg hm h2
    (hw𝓕.asymptoticallyTight_of_isTight ht𝓕) (hwg.asymptoticallyTight_of_isTight htg)
  have := hν
  refine ⟨ν, hν, ht, hmarg, ?_⟩
  have hw' := (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) =>
    sumLInf (empProcLInfOf P hB y, empProcLInfOf P hBg y))).1 hw
  have : IsProbabilityMeasure (ν.map (linearScorePair A g)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_linearScorePair A g).aemeasurable).2 inferInstance
  refine (hw'.map (continuous_linearScorePair A g)).of_distTendstoOuterProb fun ε hε =>
    (hlin ε hε).congr fun n => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq, linearScorePair, lInfInl_sumLInf]
  rw [Prod.dist_eq, dist_comm, dist_eq_norm]
  have : (sumLInf (empProcLInfOf P hB y, empProcLInfOf P hBg y))
      (Sum.inr ⟨g, mem_singleton g⟩) = empProc P g y := rfl
  rw [this, dist_self, max_eq_left (norm_nonneg _)]

end Null

section Local

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {𝓕 : Set (𝒳 → ℝ)} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D]

/-- **Contiguity and Assumption 5 (ii) of Fang and Santos (2019) along the path (29), for
estimators linear in a Donsker empirical process** (Section 3.4, p. 393; Supplementary
Appendix, p. 10). Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable score
`g` and `P₀ = P`, `c` the local parameter (the paper's `λ`); let `𝓕` be a `P`-Donsker class of
measurable functions with bounded means, `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` under `Pⁿ`; let `θ̂_n` satisfy
`r_n(θ̂_n − θ₀) = A(𝔾ₙ) + o_{P*}(1)` under `Pⁿ` with `A : ℓ^∞(𝓕) → D` continuous linear; and
let `r_n(θ_n − θ₀) → θ'` with `A(cv) = θ'` for `cv(f) = λ P(f g)` (`hpd`). Then
`P_{λ/√n}ⁿ ◁▷ Pⁿ`, and under the local laws `r_n(θ̂_n − θ_n) ⇝ A(𝔾)`, `𝔾 ∼ ν`, the null limit.

`D` is any real normed space: no separability, completeness or Gaussianity is assumed. The rate
`r_n` is arbitrary (it enters only through `hlin` and `hlim`). The proof: under the local laws,
`𝔾ₙ ⇝ 𝔾 + cv` (Theorem 3.11.12 of van der Vaart and Wellner (2023),
`weakConv_empProc_of_differentiableInQuadraticMean`), hence `A(𝔾ₙ) ⇝ A(𝔾) + θ'`; the
remainder is `o_{P*}(1)` under the local laws by contiguity. -/
theorem weakConv_local_of_qmdPath_of_empProcLInf (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ)
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hB : IsPointwiseCentredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    (A : LInf 𝓕 →L[ℝ] D) {r : ℕ → ℝ} {θ₀ θ' : D} {θs : ℕ → D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    (hpd : ∀ cv : LInf 𝓕, (∀ f : 𝓕, cv f = c * ∫ x, (f : 𝒳 → ℝ) x * g x ∂P) → A cv = θ')
    {θh : ∀ n, (Fin n → 𝒳) → D}
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0)) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n y => r n • (θh n y - θs n)) atTop (ν.map A) := by
  have hF2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  obtain ⟨hB', ν', hν', -, hw', cv, hcv, hmc, hloc⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean (measurable_const.mul hgm)
      (hpath.differentiableInQuadraticMean hP0 c) hD hFm hF2 hM
  have := hν'
  have hw'' := (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) =>
    empProcLInfOf P hB y)).1 hw'
  have he : ν' = ν := hw''.unique hν
  subst he
  refine ⟨hmc, ?_⟩
  have hAcv : A cv = θ' := hpd cv fun f => by
    rw [hcv f, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have : IsProbabilityMeasure (ν'.map (· + cv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const cv).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((ν'.map (· + cv)).map A) :=
    (Measure.isProbabilityMeasure_map_iff A.continuous.aemeasurable).2 inferInstance
  have h1 := weakConv_add_const (hloc.map A.continuous)
    (Y := fun n _ => -(r n • (θs n - θ₀))) (c := -θ')
    (tendsto_measure_dist_const_lt _ hlim.neg)
  have hlaw : ((ν'.map (· + cv)).map A).map (fun x => x + -θ') = ν'.map A := by
    rw [Measure.map_map A.continuous.measurable (measurable_add_const cv),
      Measure.map_map (measurable_add_const _) (A.continuous.measurable.comp
        (measurable_add_const cv))]
    congr 1
    funext z
    simp only [Function.comp, map_add, hAcv, add_neg_cancel_right]
  rw [hlaw] at h1
  have : IsProbabilityMeasure (ν'.map A) :=
    (Measure.isProbabilityMeasure_map_iff A.continuous.aemeasurable).2 inferInstance
  refine h1.of_distTendstoOuterProb fun ε hε =>
    (hmc.2.tendsto_measure le_rfl _ (hlin ε hε)).congr fun n => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq]
  rw [dist_comm, dist_eq_norm, smul_sub, smul_sub, smul_sub]
  abel_nf

end Local

section Compact

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]

/-- **The compactness hypotheses for push-forwards of a tight law**: if `ν` is a tight
probability law and `T` is continuous with values in `D₀`, then `ν ∘ T⁻¹` is concentrated on
compacts inside `D₀`. With `T = A` this is the hypothesis `hcpt` of Lemma 3.1 and Theorem 3.3
(the support condition of Assumption 5 (iii)), and with `T = A + θ'` the hypothesis `hcptθ`
(the paper's (S.10)), when `A` maps into `D₀` and `θ' ∈ D₀` for a subspace `D₀`. -/
theorem exists_isCompact_subset_map_compl_le {ν : Measure S} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {T : S → D} (hT : Continuous T) {D₀ : Set D} (hTD : ∀ z, T z ∈ D₀) (η : ℝ) (hη : 0 < η) :
    ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν.map T Kᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hνK⟩ := ht η hη
  refine ⟨T '' K, hK.image hT, image_subset_iff.2 fun z _ => hTD z, ?_⟩
  rw [Measure.map_apply hT.measurable (hK.image hT).isClosed.measurableSet.compl]
  calc ν (T ⁻¹' (T '' K)ᶜ) ≤ ν Kᶜ := by
        refine measure_mono fun z hz hzK => hz ⟨z, hzK, rfl⟩
    _ = 1 - ν K := prob_compl_eq_one_sub hK.isClosed.measurableSet
    _ ≤ 1 - ENNReal.ofReal (1 - η) := tsub_le_tsub_left hνK 1
    _ ≤ ENNReal.ofReal η := by
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (η + (1 - η)) := by simp
          _ ≤ ENNReal.ofReal η + ENNReal.ofReal (1 - η) := ENNReal.ofReal_add_le

end Compact

section LocalTheorems

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {𝓕 : Set (𝒳 → ℝ)} {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

/-- **Lemma 3.1 of Fang and Santos (2019) along the path (29), for estimators linear in a
Donsker empirical process** (p. 394, display (30)). Under the hypotheses of
`weakConv_local_of_qmdPath_of_empProcLInf`, if `φ` is Hadamard directionally differentiable at
`θ₀` tangentially to `D₀` with `φ'` continuous on `D`, `θ̂_n, θ_n ∈ D_φ`, `θ' ∈ D₀` and the law
of `A(𝔾) + θ'` is concentrated on compacts inside `D₀` (`hcpt`), then under the local laws
`P_{λ/√n}ⁿ`, `r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(A(𝔾) + θ') − φ'(θ')`. Every local hypothesis is
derived from the null laws and (29). -/
theorem HadamardDirDiff.weakConv_local_of_qmdPath_of_empProcLInf
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ)
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hB : IsPointwiseCentredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    (A : LInf 𝓕 →L[ℝ] D) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θ' : D} (hθ' : θ' ∈ D₀)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    (hpd : ∀ cv : LInf 𝓕, (∀ f : 𝓕, cv f = c * ∫ x, (f : 𝒳 → ℝ) x * g x ∂P) → A cv = θ')
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      (ν.map A).map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n y => r n • (φ (θh n y) - φ (θs n))) atTop
      ((ν.map A).map fun h => φ' (h + θ') - φ' θ') :=
  hφ.weakConv_local hφ' hr hθs hθ' hlim hθh
    (EmpiricalProcess.weakConv_local_of_qmdPath_of_empProcLInf hgm hpath hP0 c hD hFm hM hB hν A
      hlim hpd hlin).2 hcpt

variable {φ : D → ℝ} {φ' : D → ℝ}

/-- **Theorem 3.3 of Fang and Santos (2019) along the path (29), for estimators linear in a
Donsker empirical process** (pp. 394–395, display (32)). Under the hypotheses of
`weakConv_local_of_qmdPath_of_empProcLInf`, with `φ(θ₀) = 0`, the null limit `L = ν ∘ A⁻¹` and
the law of `A(𝔾) + θ'` concentrated on compacts inside `D₀`, Assumption 3 (ii) (bootstrap
consistency for `L`) and Assumption 4 (consistency of `φ̂'_n`) **under the null laws `Pⁿ`**, and
the `1 − α` quantile condition at `c` for `φ'(A(𝔾))`, the rejection probability of the test
`r_n φ(θ̂_n) > ĉ_{1−α}` under `P_{λ/√n}ⁿ` satisfies
`P(φ'(A(𝔾) + θ') > c) ≤ liminf` and `limsup ≤ P(φ'(A(𝔾) + θ') ≥ c)`. The bootstrap and
derivative-estimator hypotheses are transferred to the local laws by contiguity. -/
theorem HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (cl : ℝ) (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hB : IsPointwiseCentredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    (A : LInf 𝓕 →L[ℝ] D) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θ' : D}
    {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    (hpd : ∀ cv : LInf 𝓕, (∀ f : 𝓕, cv f = cl * ∫ x, (f : 𝒳 → ℝ) x * g x ∂P) → A cv = θ')
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν.map A Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      (ν.map A).map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (ν.map A)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((ν.map A).map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < ((ν.map A).map φ').real (Iic (c + ε))) :
    ((ν.map A).map fun h => φ' (h + θ')) (Ioi c) ≤
        liminf (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
          genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
            r n * φ (θh n y)}) atTop ∧
      limsup (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
          genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
            r n * φ (θh n y)}) atTop ≤ ((ν.map A).map fun h => φ' (h + θ')) (Ici c) := by
  obtain ⟨hmc, hconv⟩ :=
    EmpiricalProcess.weakConv_local_of_qmdPath_of_empProcLInf hgm hpath hP0 cl hD hFm hM hB hν A
      hlim hpd hlin
  exact hφ.rejection_local hφ' hφ0 hr hlim hθh hconv hcpt hcptθ hGm hφm
    (hmc.2.forall_tendsto_measure hboot) (hmc.2.derivEstConsistent hA4) hq

/-- **Corollary 3.2 of Fang and Santos (2019) along the path (29), for estimators linear in a
Donsker empirical process** (p. 396): as
`HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf`,
if moreover the local parameters are eventually in the null (`φ(θ_n) ≤ 0`), `θ_n ∈ D_φ`,
`θ' ∈ D₀`, `φ'` is convex on `D₀` with `φ'(2x) = 2φ'(x)`, and `c` is not an atom of the law of
`φ'(A(𝔾))`, then the asymptotic local size is at most `α`. -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_qmdPath_of_empProcLInf
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (cl : ℝ) (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hB : IsPointwiseCentredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    (A : LInf 𝓕 →L[ℝ] D) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θ' : D} (hθ' : θ' ∈ D₀)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    (hpd : ∀ cv : LInf 𝓕, (∀ f : 𝓕, cv f = cl * ∫ x, (f : 𝒳 → ℝ) x * g x ∂P) → A cv = θ')
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < ‖r n • (θh n y - θ₀) - A (empProcLInfOf P hB y)‖}) atTop (𝓝 0))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν.map A Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      (ν.map A).map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (ν.map A)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((ν.map A).map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < ((ν.map A).map φ').real (Iic (c + ε)))
    (hcont : ((ν.map A).map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop ≤ ENNReal.ofReal α := by
  obtain ⟨hmc, hconv⟩ :=
    EmpiricalProcess.weakConv_local_of_qmdPath_of_empProcLInf hgm hpath hP0 cl hD hFm hM hB hν A
      hlim hpd hlin
  exact hφ.limsup_rejection_local_le hφ' hφ0 hr hθs hnull hθ' hlim hθh hconv hcpt hcptθ hGm
    hφm (hmc.2.forall_tendsto_measure hboot) (hmc.2.derivEstConsistent hA4) hq hcont hcvx hhom

end LocalTheorems

section Example

/-- The mean functional `f ↦ ∫ f dP` on the rational half-line indicators, as an element of
`ℓ^∞`. -/
noncomputable def ratHalfLineMean (P : Measure ℝ) [IsProbabilityMeasure P] :
    LInf ratHalfLineClass :=
  ⟨fun f => ∫ x, (f : ℝ → ℝ) x ∂P, memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨f, rfl⟩
    show ‖∫ x, (f : ℝ → ℝ) x ∂P‖ ≤ 1
    rw [Real.norm_eq_abs]
    simpa using abs_integral_le_integral_of_envelope (integrable_const (1 : ℝ))
      ratHalfLineClass_le_one f.2 (P := P)⟩⟩

theorem empProcLInfOf_zero {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCentredBounded P 𝓕) (y : Fin 0 → 𝒳) :
    empProcLInfOf P hB y = 0 := by
  refine lp.ext (funext fun f => ?_)
  simp [empProcLInfOf_apply, empProc]

/-- `√n((a + n^{-1/2} b) − a) → b`. -/
theorem tendsto_sqrt_smul_add_inv_sqrt_smul_sub {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] (a b : D) :
    Tendsto (fun n : ℕ => Real.sqrt n • ((a + (Real.sqrt n)⁻¹ • b) - a)) atTop (𝓝 b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  simp [smul_smul, mul_inv_cancel₀ hs]

/-- The estimator `θ₀ + n^{-1/2} 𝔾ₙ` is exactly linear: `√n((θ₀ + n^{-1/2} 𝔾ₙ) − θ₀) = 𝔾ₙ`
(also for `n = 0`, where both sides vanish). -/
theorem sqrt_smul_add_inv_sqrt_smul_empProcLInfOf_sub {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCentredBounded P 𝓕) (a : LInf 𝓕)
    {n : ℕ} (y : Fin n → 𝒳) :
    Real.sqrt n • ((a + (Real.sqrt n)⁻¹ • empProcLInfOf P hB y) - a) = empProcLInfOf P hB y := by
  rw [add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProcLInfOf_zero]
  · have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem measurable_of_mem_ratHalfLineClass : ∀ f ∈ ratHalfLineClass, Measurable f := by
  rintro _ ⟨q, rfl⟩
  exact measurable_const.indicator measurableSet_Ici

/-- The data of the examples below: the Donsker limit `ν` of the rational half-line
indicators under `N(0, 1)` (tight, the weak limit of `𝔾ₙ` under `N(0, 1)ⁿ`) and
`θ'(f) = λ E[f(X) X]` in `ℓ^∞`. -/
theorem exists_ratHalfLine_gaussShift_data (c : ℝ) :
    ∃ hB : IsPointwiseCentredBounded (gaussianReal 0 1) ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n (y : Fin n → ℝ) => empProcLInfOf (gaussianReal 0 1) hB y) atTop ν ∧
      ∃ θ' : LInf ratHalfLineClass,
        ∀ f : ratHalfLineClass, θ' f = c * ∫ x, (f : ℝ → ℝ) x * x ∂gaussianReal 0 1 := by
  set P := gaussianReal 0 1 with hPdef
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker measurable_of_mem_ratHalfLineClass
      (integrable_const 1) ratHalfLineClass_le_one
  have hB : IsPointwiseCentredBounded P ratHalfLineClass :=
    isPointwiseCentredBounded_of_envelope (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨ν, hν, ht, hw⟩ := hD.exists_weakConv_pi hB
  have hg2 : MemLp (fun x : ℝ => c * x) 2 P :=
    (differentiableInQuadraticMeanPath_gaussShift.memLp_two measurable_id).const_mul c
  obtain ⟨θ', hθ'⟩ := exists_lInf_integral_mul (isDonskerL2_ratHalfLineClass P) hg2
  refine ⟨hB, ν, hν, ht, hw, θ', fun f => ?_⟩
  rw [hθ' f, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- The remaining hypotheses of `weakConv_local_of_qmdPath_of_empProcLInf` in the examples
below (`A = id`, `θ̂_n = θ₀ + n^{-1/2} 𝔾ₙ`, `θ_n = θ₀ + n^{-1/2} θ'`). -/
theorem ratHalfLine_gaussShift_hpd_hlin (c : ℝ)
    (hB : IsPointwiseCentredBounded (gaussianReal 0 1) ratHalfLineClass)
    {θ' : LInf ratHalfLineClass}
    (hθ' : ∀ f : ratHalfLineClass, θ' f = c * ∫ x, (f : ℝ → ℝ) x * x ∂gaussianReal 0 1) :
    (∀ cv : LInf ratHalfLineClass, (∀ f : ratHalfLineClass,
        cv f = c * ∫ x, (f : ℝ → ℝ) x * id x ∂gaussianReal 0 1) →
        ContinuousLinearMap.id ℝ (LInf ratHalfLineClass) cv = θ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => gaussianReal 0 1)
        {y | ε < ‖Real.sqrt n • ((ratHalfLineMean (gaussianReal 0 1) +
          (Real.sqrt n)⁻¹ • empProcLInfOf (gaussianReal 0 1) hB y) -
            ratHalfLineMean (gaussianReal 0 1)) -
          ContinuousLinearMap.id ℝ (LInf ratHalfLineClass)
            (empProcLInfOf (gaussianReal 0 1) hB y)‖}) atTop (𝓝 0) := by
  refine ⟨fun cv hcv => lp.ext (funext fun f => ?_), fun ε hε => ?_⟩
  · simp only [ContinuousLinearMap.id_apply]
    rw [hcv f, hθ' f]
    rfl
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine Eq.trans ?_ (measure_empty (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1))
    apply congrArg (fun s => (Measure.pi fun _ : Fin n => gaussianReal 0 1) s)
    refine eq_empty_of_forall_notMem fun y hy => ?_
    simp only [mem_ofPred_eq, ContinuousLinearMap.id_apply,
      sqrt_smul_add_inv_sqrt_smul_empProcLInfOf_sub, sub_self, norm_zero] at hy
    linarith

/-- **Non-vacuity of `weakConv_smul_sub_of_empProcLInf` and
`weakConv_prod_empProc_of_empProcLInf`**: in the setting of
`weakConv_local_ratHalfLine_gaussShift` under the null `N(0, 1)ⁿ` (the empirical distribution
function `θ̂_n = θ₀ + n^{-1/2} 𝔾ₙ` on the rational half-lines, `A = id`, `r_n = √n`), with the
score `g(x) = x`: `√n(θ̂_n − θ₀) ⇝ ν` and `(√n(θ̂_n − θ₀), 𝔾ₙ g)` converges jointly. -/
theorem weakConv_prod_empProc_ratHalfLine_gaussShift :
    ∃ hB : IsPointwiseCentredBounded (gaussianReal 0 1) ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n y => Real.sqrt n • ((ratHalfLineMean (gaussianReal 0 1) +
          (Real.sqrt n)⁻¹ • empProcLInfOf (gaussianReal 0 1) hB y) -
            ratHalfLineMean (gaussianReal 0 1))) atTop
        (ν.map (ContinuousLinearMap.id ℝ (LInf ratHalfLineClass))) ∧
      ∃ ν' : Measure (LInf (ratHalfLineClass ⊕ ({id} : Set (ℝ → ℝ)))),
        IsProbabilityMeasure ν' ∧
        WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (fun n y => (Real.sqrt n • ((ratHalfLineMean (gaussianReal 0 1) +
            (Real.sqrt n)⁻¹ • empProcLInfOf (gaussianReal 0 1) hB y) -
              ratHalfLineMean (gaussianReal 0 1)), empProc (gaussianReal 0 1) id y)) atTop
          (ν'.map (linearScorePair (ContinuousLinearMap.id ℝ (LInf ratHalfLineClass)) id)) := by
  obtain ⟨hB, ν, hν, -, hw, -⟩ := exists_ratHalfLine_gaussShift_data 0
  have := hν
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨-, hlin⟩ := ratHalfLine_gaussShift_hpd_hlin 0 hB (θ' := 0) (fun f => by simp)
  have hD : IsDonsker (gaussianReal 0 1) ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass _).isDonsker measurable_of_mem_ratHalfLineClass
      (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨ν', hν', -, -, hj⟩ := weakConv_prod_empProc_of_empProcLInf hD
    measurable_of_mem_ratHalfLineClass hB (ContinuousLinearMap.id ℝ _) measurable_id
    (differentiableInQuadraticMeanPath_gaussShift.memLp_two measurable_id)
    (r := fun n => Real.sqrt n) hlin
  exact ⟨hB, ν, hν, weakConv_smul_sub_of_empProcLInf hB hw (ContinuousLinearMap.id ℝ _)
    (r := fun n => Real.sqrt n) hlin, ν', hν', hj⟩

/-- **Non-vacuity of `weakConv_local_of_qmdPath_of_empProcLInf`** in `D = ℓ^∞(𝓕)`, `𝓕` the
rational half-line indicators `{1_{[q, ∞)} : q ∈ ℚ}` (an infinite `P`-Donsker class), for the
normal location path `Pₜ = N(t, 1)` (score `g(x) = x`) and any local parameter `λ` (the Lean
`c`): the estimator is the empirical distribution `θ̂_n = θ₀ + n^{-1/2} 𝔾ₙ` (`θ̂_n(f) = ℙₙ f`),
`θ₀(f) = ∫ f dN(0, 1)`, `A = id`, `r_n = √n`, and `θ_n = θ₀ + n^{-1/2} θ'` with
`θ'(f) = λ E[f(X) X]`. Every hypothesis is discharged; the conclusion is contiguity and
`√n(θ̂_n − θ_n) ⇝ 𝔾` under `N(λ/√n, 1)ⁿ`, where `𝔾 ∼ ν` is the null Donsker limit (whose
marginals are those of a Brownian bridge, non-degenerate). -/
theorem weakConv_local_ratHalfLine_gaussShift (c : ℝ) :
    ∃ hB : IsPointwiseCentredBounded (gaussianReal 0 1) ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n (y : Fin n → ℝ) => empProcLInfOf (gaussianReal 0 1) hB y) atTop ν ∧
      ∃ θ' : LInf ratHalfLineClass,
        (∀ f : ratHalfLineClass, θ' f = c * ∫ x, (f : ℝ → ℝ) x * x ∂gaussianReal 0 1) ∧
        MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
          (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) atTop ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
          (fun n y => Real.sqrt n • ((ratHalfLineMean (gaussianReal 0 1) +
              (Real.sqrt n)⁻¹ • empProcLInfOf (gaussianReal 0 1) hB y) -
            (ratHalfLineMean (gaussianReal 0 1) + (Real.sqrt n)⁻¹ • θ'))) atTop ν := by
  obtain ⟨hB, ν, hν, -, hw, θ', hθ'⟩ := exists_ratHalfLine_gaussShift_data c
  have := hν
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  refine ⟨hB, ν, hν, hw, θ', hθ', ?_⟩
  obtain ⟨hpd, hlin⟩ := ratHalfLine_gaussShift_hpd_hlin c hB hθ'
  have h := weakConv_local_of_qmdPath_of_empProcLInf (D := LInf ratHalfLineClass)
    measurable_id differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c
    ((isDonskerL2_ratHalfLineClass _).isDonsker measurable_of_mem_ratHalfLineClass
      (integrable_const 1) ratHalfLineClass_le_one) measurable_of_mem_ratHalfLineClass
    (fun f hf => abs_integral_le_integral_of_envelope (integrable_const 1)
      ratHalfLineClass_le_one hf) hB hw (ContinuousLinearMap.id ℝ _) (r := fun n => Real.sqrt n)
    (tendsto_sqrt_smul_add_inv_sqrt_smul_sub (ratHalfLineMean (gaussianReal 0 1)) θ') hpd hlin
  rwa [show ν.map (ContinuousLinearMap.id ℝ (LInf ratHalfLineClass)) = ν by simp] at h

/-- The evaluation `z ↦ z(1_{[0,∞)})` on `ℓ^∞` of the rational half-line indicators. -/
noncomputable def ratHalfLineEvalZero : LInf ratHalfLineClass →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ratHalfLineClass => ℝ) ∞ ⟨_, mem_range_self (0 : ℚ)⟩

/-- **Non-vacuity of `HadamardDirDiff.weakConv_local_of_qmdPath_of_empProcLInf`** (Lemma 3.1):
the setting of `weakConv_local_ratHalfLine_gaussShift` with `φ` the evaluation
`z ↦ z(1_{[0,∞)})` (Hadamard differentiable, `D_φ = D₀ = ℓ^∞`, `φ' = φ`): under
`N(λ/√n, 1)ⁿ`, `√n(ℙₙ[0, ∞) − θ_n(1_{[0,∞)}))` converges weakly to the law of
`𝔾(1_{[0,∞)}) + θ'(1_{[0,∞)}) − θ'(1_{[0,∞)})`. -/
theorem weakConv_local_ratHalfLine_gaussShift_eval (c : ℝ) :
    ∃ hB : IsPointwiseCentredBounded (gaussianReal 0 1) ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n (y : Fin n → ℝ) => empProcLInfOf (gaussianReal 0 1) hB y) atTop ν ∧
      ∃ θ' : LInf ratHalfLineClass,
        (∀ f : ratHalfLineClass, θ' f = c * ∫ x, (f : ℝ → ℝ) x * x ∂gaussianReal 0 1) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
          (fun n y => Real.sqrt n •
            (ratHalfLineEvalZero (ratHalfLineMean (gaussianReal 0 1) +
                (Real.sqrt n)⁻¹ • empProcLInfOf (gaussianReal 0 1) hB y) -
              ratHalfLineEvalZero
                (ratHalfLineMean (gaussianReal 0 1) + (Real.sqrt n)⁻¹ • θ'))) atTop
          ((ν.map (ContinuousLinearMap.id ℝ (LInf ratHalfLineClass))).map fun h =>
            ratHalfLineEvalZero (h + θ') - ratHalfLineEvalZero θ') := by
  obtain ⟨hB, ν, hν, ht, hw, θ', hθ'⟩ := exists_ratHalfLine_gaussShift_data c
  have := hν
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  refine ⟨hB, ν, hν, hw, θ', hθ', ?_⟩
  obtain ⟨hpd, hlin⟩ := ratHalfLine_gaussShift_hpd_hlin c hB hθ'
  have hφ : HadamardDirDiff ratHalfLineEvalZero univ (ratHalfLineMean (gaussianReal 0 1)) univ
      ratHalfLineEvalZero :=
    (HasFDerivWithinAt.hadamardDiff
      (ratHalfLineEvalZero.hasFDerivAt.hasFDerivWithinAt (s := univ)) univ).hadamardDirDiff
  refine hφ.weakConv_local_of_qmdPath_of_empProcLInf ratHalfLineEvalZero.continuous
    measurable_id differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c
    ((isDonskerL2_ratHalfLineClass _).isDonsker measurable_of_mem_ratHalfLineClass
      (integrable_const 1) ratHalfLineClass_le_one) measurable_of_mem_ratHalfLineClass
    (fun f hf => abs_integral_le_integral_of_envelope (integrable_const 1)
      ratHalfLineClass_le_one hf) hB hw (ContinuousLinearMap.id ℝ _) (r := fun n => Real.sqrt n)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (mem_univ _)
    (Eventually.of_forall fun _ => mem_univ _)
    (tendsto_sqrt_smul_add_inv_sqrt_smul_sub (ratHalfLineMean (gaussianReal 0 1)) θ') hpd
    (fun _ _ => mem_univ _) hlin fun η hη => ?_
  rw [Measure.map_map (measurable_add_const θ')
    (ContinuousLinearMap.id ℝ _).continuous.measurable]
  exact exists_isCompact_subset_map_compl_le ht
    ((continuous_id.add continuous_const).comp (ContinuousLinearMap.id ℝ _).continuous)
    (fun _ => mem_univ _) η hη

end Example

end EmpiricalProcess
