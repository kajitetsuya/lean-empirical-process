/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosContiguity
import EmpiricalProcess.Statistics.QMDPath

/-!
# Fang and Santos (2019): local analysis along a quadratic-mean-differentiable path

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 3.4: the path (29) and Assumption 5 (p. 393), Lemma 3.1 (p. 394),
Theorem 3.3 (pp. 394–395), Corollary 3.2 (p. 396); Supplementary Appendix, p. 10 (contiguity of
the local laws from (29)). The local laws are `P_{λ/√n}ⁿ` for an i.i.d. sample from a path
`t ↦ Pₜ` differentiable in quadratic mean at `0` with score `g` (display (29),
`DifferentiableInQuadraticMeanPath`), and the null laws are `P₀ⁿ`. The Lean variable `c` is the
paper's local parameter `λ`; critical values are written `cα`.

`EmpiricalProcess.Literature.FangSantosContiguity` restates the local results with two
hypotheses on the sequence of experiments: contiguity of the local laws and the joint weak
convergence of `(r_n(θ̂_n − θ₀), dP_{λ/√n}ⁿ/dP₀ⁿ)` under the null. Here both are derived from
(29) and one hypothesis on the estimator:

* contiguity `P_{λ/√n}ⁿ ◁▷ P₀ⁿ` is `DifferentiableInQuadraticMeanPath.mutuallyContiguous`
  (local asymptotic normality, van der Vaart (1998), Theorem 7.2, and Le Cam's first lemma,
  Example 6.5), from (29) alone;
* the joint weak convergence of the statistic and the likelihood ratio follows, through the
  local asymptotic normality expansion and Slutsky's lemma
  (`DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio`), from the joint weak
  convergence under `P₀ⁿ` of the statistic and the score sum,
  `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ N` in `D × ℝ` (`hjoint`).

The results assume `hjoint` in place of the paper's Assumption 5 (ii) (which is stated under the
local laws). The general forms (`..._of_leCamLaw_eq`) assume in addition the regularity identity
`hreg` of `FangSantosContiguity` for Le Cam's law. The Gaussian forms replace `hreg` by `IsGaussian
N`, `hcent` (the joint limit is centred), the covariance condition `hcov`
(`λ Cov(b(G₀), Z) = b(θ')` for `b ∈ D*`) and `D` separable and complete; regularity then rests on
`hcov`. For an asymptotically linear estimator, `r_n(θ̂_n − θ₀) = 𝔾ₙ ψ + o_P(1)`, `hjoint` is a
joint central limit theorem for `(ψ, g)` in `D × ℝ`.

## Main results

* `DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio_logNormalTilt`: the joint
  limit of the statistic and the likelihood ratio, written as `N'.map (logNormalTilt σ²)` with
  `N'` the law of `(X, λ Z)`, `(X, Z) ∼ N`, and `σ² = λ² Pg²`.
* `leCamLaw_map_pathTilt_eq_of_isGaussian`: in the Gaussian case Le Cam's law of the joint limit
  is the law of `G₀ + θ'` (the identity `hreg`).
* `weakConv_local_of_qmdPath`: under (29), `hjoint` with `N` centred Gaussian and `hcov`, the
  local laws are contiguous and `r_n(θ̂_n − θ_n) ⇝ G₀` under them (Assumption 5 (ii)).
* Lemma 3.1: `HadamardDirDiff.weakConv_local_of_qmdPath` (any joint limit, no regularity; the
  limit is expressed through Le Cam's law), `..._of_leCamLaw_eq` (any joint limit, with `hreg`;
  display (30)), `..._of_isGaussian` (Gaussian, with `hcov`).
* Theorem 3.3, Theorem 3.3 (i) and Corollary 3.2: `HadamardDirDiff.rejection_local_of_qmdPath`,
  `HadamardDirDiff.tendsto_rejection_local_of_qmdPath`,
  `HadamardDirDiff.limsup_rejection_local_le_of_qmdPath` (Gaussian, with `hcov`) and their
  `..._of_leCamLaw_eq` forms (any joint limit, with `hreg`). The bootstrap and
  derivative-estimator assumptions are required under the null laws only. The Theorem 3.3 form
  gives, besides the lower bound (32) for the `liminf`, the upper bound
  `limsup ≤ P(φ'(G₀ + θ') ≥ cα)`.
* Theorem 3.3 (ii): `HadamardDirDiff.tendsto_rejection_local_zero_of_qmdPath` (at `λ = 0` the
  rejection probability tends to `α`).
* Non-vacuity, in the normal location model `Pₜ = N(t, 1)` (`gaussShift`), score `g(x) = x`,
  estimator the sample mean (`finMean`), `r_n = √n`, `φ(θ) = max{θ, 0}` at `θ₀ = 0`:
  `differentiableInQuadraticMeanPath_gaussShift` (display (29) for `N(t, 1)`, with
  `∫ [t⁻¹(√pₜ − 1) − x/2]² dN(0, 1) ≤ t²/16`), `weakConv_finMean_score` (`hjoint`), and an
  `example` for each main theorem. In these examples the bootstrap and derivative-estimator
  witnesses are oracle choices (bootstrap law `ξ = N(0, 1)` with `G*_n = id`, so that the
  bootstrap law is the limit law itself, and `φ̂'_n = φ'`); they discharge the hypotheses but do
  not model a data-driven bootstrap.

## Literature inputs

None: every step is proved in the library (Lemma 3.11.11 of van der Vaart and Wellner (2023) as
`lanExpansion_of_differentiableInQuadraticMean`, the central limit theorem from Mathlib).

## Deviations

* The paper's Assumption 5 (ii) (the regular local limit of `r_n(θ̂_n − θ(P_{λ/√n}))` under the
  local laws) is replaced by `hjoint` under the null together with regularity in the form `hreg`
  or, for a Gaussian joint limit, `hcov`. Given `hjoint` with a centred Gaussian `N`, `hcov` is
  the paper's regularity in covariance form: by Le Cam's third lemma the local limit of
  `r_n(θ̂_n − θ_n)` is the law of `G₀ + K − θ'` with `b(K) = λ Cov(b(G₀), Z)`, so it equals the
  law of `G₀` iff `K = θ'`, i.e. iff `hcov` holds. This file proves the direction `hcov` ⇒
  Assumption 5 (ii) (`weakConv_local_of_qmdPath`); both directions, for a Gaussian joint limit
  that need not be centred, are `weakConv_local_iff_of_qmdPath` in
  `Literature/FangSantosJointLimit.lean`. The paper states no covariance condition.
* `hcent` (the joint limit has mean zero) is not in the paper. For the second coordinate it holds
  automatically (`DifferentiableInQuadraticMeanPath.map_snd_eq`); for the first it is inherited
  from the centred case of van der Vaart and Wellner (2023), Example 3.11.8, used in
  `leCamLaw_map_logNormalTilt_eq`. In `Literature/FangSantosJointLimit.lean` it is removed for
  the Assumption 5 (ii) equivalence (`weakConv_local_iff_of_qmdPath`) and derived for weakly
  asymptotically linear estimators; the Gaussian Lemma 3.1 and Theorem 3.3 forms here still
  take it.
* Lemma 3.1, Theorem 3.3 and Theorem 3.3 (i) of the paper hold for any tight `G₀`. Here they are
  stated for any joint limit `N` with `hreg` (`..._of_leCamLaw_eq`), and for Gaussian `N` with
  `hcov`; without `hreg`, `HadamardDirDiff.weakConv_local_of_qmdPath` gives Lemma 3.1 with the
  limit expressed through Le Cam's law.
* `θ_n` is an arbitrary deterministic sequence with `r_n(θ_n − θ₀) → θ'`; there is no estimand
  map `θ` on the model. Only `hlim` and `hcov` (or `hreg`) tie `θ_n` to the path.
* The paper's path is indexed by `t` in a neighbourhood of `0`; here `t ↦ Pₜ` is defined on `ℝ`,
  and only the values `Pₜ`, `t ≠ 0` near `0`, and `P₀ = P` (for `λ = 0`) enter.

## Not formalized

* The joint central limit theorem `hjoint` for a general estimator in a Banach space `D` (for an
  asymptotically linear estimator it holds when `(ψ, g)` satisfies the central limit theorem in
  `D × ℝ`); it is verified in the example for the sample mean in `ℝ`. For asymptotically
  linear estimators in `ℝ^k` it is derived in `Literature/FangSantosOpen.lean`
  (`weakConv_prod_empProc_of_asymptoticallyLinear`,
  `weakConv_local_of_qmdPath_of_asymptoticallyLinear`), and for estimators linear in the
  empirical process of a Donsker class, in any normed space `D` (for instance `ℓ^∞(B)`), in
  `Literature/FangSantosDonsker.lean` (`weakConv_prod_empProc_of_empProcLInf`; Assumption 5 (ii)
  and contiguity directly, without Gaussianity or separability,
  `weakConv_local_of_qmdPath_of_empProcLInf`). For weakly asymptotically linear estimators in
  any Banach space (`b(r_n(θ̂_n − θ₀)) = 𝔾ₙ ψ_b + o_{P*}(1)` for `b ∈ D*`, with
  `r_n(θ̂_n − θ₀) ⇝ G₀` tight) it is derived in `Literature/FangSantosJointLimit.lean`
  (`weakConv_prod_empProc_of_forall_dual`), together with the converse `5 (ii) ⇒ hcov` and
  multi-parameter local alternatives.
* Dependent data (Supplementary Appendix, Assumption S.1).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal

section Scale

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The continuous linear map `(x, z) ↦ (x, c z)` on `D × ℝ`. -/
noncomputable def scaleSnd (c : ℝ) : D × ℝ →L[ℝ] D × ℝ :=
  (ContinuousLinearMap.fst ℝ D ℝ).prod (c • ContinuousLinearMap.snd ℝ D ℝ)

theorem scaleSnd_apply (c : ℝ) (p : D × ℝ) : scaleSnd c p = (p.1, c * p.2) := by
  simp [scaleSnd]

variable [MeasurableSpace D] [BorelSpace D]

/-- The first marginal is unchanged by `scaleSnd`. -/
theorem map_fst_map_scaleSnd (N : Measure (D × ℝ)) (c : ℝ) :
    (N.map (scaleSnd c)).map Prod.fst = N.map Prod.fst := by
  rw [Measure.map_map measurable_fst (scaleSnd c).continuous.measurable]
  congr 1

/-- A centred law stays centred under `scaleSnd`. -/
theorem integral_map_scaleSnd {N : Measure (D × ℝ)}
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) (c : ℝ)
    (ℓ : StrongDual ℝ (D × ℝ)) : ∫ p, ℓ p ∂(N.map (scaleSnd c)) = 0 := by
  rw [integral_map (scaleSnd c).continuous.measurable.aemeasurable
    ℓ.continuous.aestronglyMeasurable]
  exact hcent (ℓ.comp (scaleSnd c))

/-- `Cov(b(X), c Z) = c Cov(b(X), Z)` for `(X, Z) ∼ N`. -/
theorem covariance_map_scaleSnd (N : Measure (D × ℝ)) [IsProbabilityMeasure N] (c : ℝ)
    (b : StrongDual ℝ D) :
    cov[fun p => b p.1, Prod.snd; N.map (scaleSnd c)] = c * cov[fun p => b p.1, Prod.snd; N] := by
  rw [covariance_map (X := fun p : D × ℝ => b p.1)
    (b.continuous.comp continuous_fst).aestronglyMeasurable continuous_snd.aestronglyMeasurable
    (scaleSnd c).continuous.measurable.aemeasurable]
  have h1 : (fun p : D × ℝ => b p.1) ∘ scaleSnd c = fun p => b p.1 :=
    funext fun p => by simp [scaleSnd_apply]
  have h2 : (Prod.snd ∘ scaleSnd (D := D) c) = fun p => c * p.2 :=
    funext fun p => by simp [scaleSnd_apply]
  rw [h1, h2, covariance_const_mul_right]

end Scale

section Tilt

/-- The map `(x, z) ↦ (x, exp(c z − ½ c² s))`: with `s = Pg²`, the image of the joint limit of
`(Xₙ, 𝔾ₙ g)` under it is the joint limit of `(Xₙ, dP_{c/√n}ⁿ/dPⁿ)`
(`DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio`). -/
noncomputable def pathTilt {D : Type*} (c s : ℝ) (p : D × ℝ) : D × ℝ :=
  (p.1, Real.exp (c * p.2 - c ^ 2 / 2 * s))

theorem continuous_pathTilt {D : Type*} [TopologicalSpace D] (c s : ℝ) :
    Continuous (pathTilt (D := D) c s) :=
  continuous_fst.prodMk (Real.continuous_exp.comp
    ((continuous_const.mul continuous_snd).sub continuous_const))

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

omit [NormedSpace ℝ D] in
/-- `pathTilt` leaves the first marginal unchanged. -/
theorem map_fst_map_pathTilt (N : Measure (D × ℝ)) (c s : ℝ) :
    (N.map (pathTilt c s)).map Prod.fst = N.map Prod.fst := by
  rw [Measure.map_map measurable_fst (continuous_pathTilt c s).measurable]
  rfl

/-- If the second coordinate of `N` has variance `s`, the image of `N` under `pathTilt c s` is
`N'.map (logNormalTilt (Var Λ))` with `N'` the law of `(X, Λ) = (X, c Z)`, `(X, Z) ∼ N`. -/
theorem map_scaleSnd_map_logNormalTilt (N : Measure (D × ℝ)) (c : ℝ) {s : ℝ}
    (hvar : Var[Prod.snd; N] = s) :
    (N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N.map (scaleSnd c)]) =
      N.map (pathTilt c s) := by
  have hL := (scaleSnd (D := D) c).continuous.measurable
  have hv : Var[Prod.snd; N.map (scaleSnd c)] = c ^ 2 * s := by
    rw [variance_map measurable_snd.aemeasurable hL.aemeasurable]
    have h2 : (Prod.snd ∘ scaleSnd (D := D) c) = fun p => c * p.2 :=
      funext fun p => by simp [scaleSnd_apply]
    rw [h2, variance_const_mul, hvar]
  rw [hv, Measure.map_map (continuous_logNormalTilt _).measurable hL]
  congr 1
  funext p
  simp only [Function.comp_apply, logNormalTilt, scaleSnd_apply, pathTilt]
  congr 2
  ring

variable [SecondCountableTopology D] [CompleteSpace D]

/-- The joint limit, its first marginal and Le Cam's law, for a centred Gaussian `N`:
`M = N'.map (logNormalTilt σ²)` with `N' = N.map (scaleSnd c)` has the first marginal of `N`,
and if `c Cov(b(X), Z) = b(θ')` for `b ∈ D*`, `leCamLaw M` is that marginal shifted by `θ'`
(`leCamLaw_map_logNormalTilt_eq`). -/
theorem leCamLaw_map_logNormalTilt_scaleSnd (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) (c : ℝ) {θ' : D}
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ') :
    ((N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N.map (scaleSnd c)])).map
        Prod.fst = N.map Prod.fst ∧
      leCamLaw ((N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N.map (scaleSnd c)])) =
        (N.map Prod.fst).map fun h => h + θ' := by
  refine ⟨?_, ?_⟩
  · rw [Measure.map_map measurable_fst (continuous_logNormalTilt _).measurable]
    exact map_fst_map_scaleSnd N c
  · rw [leCamLaw_map_logNormalTilt_eq _ (integral_map_scaleSnd hcent c)
      (fun b => by rw [covariance_map_scaleSnd, hcov b]), map_fst_map_scaleSnd]

end Tilt

section JointLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- **The joint limit of a statistic and the likelihood ratio in log-normal form**: under the
hypotheses of `DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio`, the joint limit
under `Pⁿ` of `(Xₙ, dP_{c/√n}ⁿ/dPⁿ)` is `N'.map (logNormalTilt (Var Λ))`, where `N'` is the law
of `(X, Λ) = (X, c Z)`, `(X, Z) ∼ N`; this is the form of the joint limit used in
`EmpiricalProcess.Literature.FangSantosContiguity`. -/
theorem DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio_logNormalTilt
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {X : ∀ n, (Fin n → 𝒳) → D} {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, likelihoodRatio (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => P) y)) atTop
      ((N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N.map (scaleSnd c)])) := by
  rw [map_scaleSnd_map_logNormalTilt N c (hpath.variance_snd_eq hgm hjoint)]
  exact hpath.weakConv_prod_likelihoodRatio hgm hP0 c hjoint

/-- **Le Cam's law of the joint limit along the path, Gaussian case** (the identity `hreg` of
`EmpiricalProcess.Literature.FangSantosContiguity`): if `(Xₙ, 𝔾ₙ g) ⇝ (X, Z) ∼ N` under `Pⁿ`
with `N` centred Gaussian on `D × ℝ`, `D` a separable Banach space, and
`c Cov(b(X), Z) = b(θ')` for `b ∈ D*`, then Le Cam's law
`B ↦ E 1_B(X) exp(c Z − ½ c² Pg²)` is the law of `X + θ'`. -/
theorem leCamLaw_map_pathTilt_eq_of_isGaussian [SecondCountableTopology D] [CompleteSpace D]
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    {X : ∀ n, (Fin n → 𝒳) → D} (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) (c : ℝ) {θ' : D}
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) :
    leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) = (N.map Prod.fst).map fun h => h + θ' := by
  rw [← map_scaleSnd_map_logNormalTilt N c (hpath.variance_snd_eq hgm hjoint)]
  exact (leCamLaw_map_logNormalTilt_scaleSnd N hcent c hcov).2

end JointLimit

section Local

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- **Contiguity and Assumption 5 (ii) of Fang and Santos (2019) along the path (29)**
(Section 3.4, p. 393; Supplementary Appendix, p. 10). Let `t ↦ Pₜ` be differentiable in
quadratic mean at `0` with measurable score `g` and `P₀ = P`, let `D` be a separable Banach
space, `θ̂_n` an estimator with `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ (G₀, Z) ∼ N` under `Pⁿ` with `N`
centred Gaussian, and let `θ_n` satisfy `r_n(θ_n − θ₀) → θ'` and the regularity condition in
covariance form `λ Cov(b(G₀), Z) = b(θ')` for `b ∈ D*` (`hcov`). Then the local laws
`P_{λ/√n}ⁿ` are contiguous with respect to `Pⁿ` (from (29) alone), and under them
`r_n(θ̂_n − θ_n) ⇝ G₀`: Assumption 5 (ii) follows from `hjoint` and `hcov`. -/
theorem weakConv_local_of_qmdPath [SecondCountableTopology D] [CompleteSpace D]
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} {θ₀ θ' : D} {θs : ℕ → D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n y => r n • (θh n y - θs n)) atTop (N.map Prod.fst) := by
  have h := weakConv_local_of_isGaussian (P := fun n => Measure.pi fun _ : Fin n => P)
    (Q := fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) hlim (N.map (scaleSnd c))
    (integral_map_scaleSnd hcent c) (fun b => by rw [covariance_map_scaleSnd, hcov b])
    (hpath.weakConv_prod_likelihoodRatio_logNormalTilt hgm hP0 c hjoint)
  rwa [map_fst_map_scaleSnd] at h

end Local

section LocalTheorems

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

/-- **Lemma 3.1 of Fang and Santos (2019) along the path (29), without regularity** (p. 394).
Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable score `g` and `P₀ = P`,
and suppose that `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ N` under `Pⁿ` for some law `N` on `D × ℝ` whose
first marginal is concentrated on compacts inside `D₀`. If `θ_n ∈ D_φ` and
`r_n(θ_n − θ₀) → θ' ∈ D₀`, then under the local laws `P_{λ/√n}ⁿ`,
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(Y) − φ'(θ')`, where `Y` has Le Cam's law
`B ↦ E 1_B(X) exp(λZ − ½ λ² Pg²)`, `(X, Z) ∼ N`. No Gaussianity, regularity or covariance
condition is assumed; contiguity is derived from (29). -/
theorem HadamardDirDiff.weakConv_local_of_qmdPath (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n y => r n • (φ (θh n y) - φ (θs n))) atTop
      ((leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P)))).map fun h => φ' h - φ' θ') :=
  hφ.weakConv_local_of_contiguous (M := N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) hφ' hr hθs hθ'
    hlim hθh (hpath.contiguous hgm hP0 c) (hpath.weakConv_prod_likelihoodRatio hgm hP0 c hjoint)
    (by rwa [map_fst_map_pathTilt])

/-- **Lemma 3.1 of Fang and Santos (2019) along the path (29), regular case** (p. 394, display
(30)). Under the hypotheses of `HadamardDirDiff.weakConv_local_of_qmdPath`, if Le Cam's law of
the joint limit is the law of `G₀ + θ'`, `G₀ ∼ N.map Prod.fst` (`hreg`, the regularity of
`θ̂_n` along the path), then under the local laws
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')`. -/
theorem HadamardDirDiff.weakConv_local_of_qmdPath_of_leCamLaw_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D}
    (hθ' : θ' ∈ D₀) (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    (hreg : leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) =
      (N.map Prod.fst).map fun h => h + θ') :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n y => r n • (φ (θh n y) - φ (θs n))) atTop
      ((N.map Prod.fst).map fun h => φ' (h + θ') - φ' θ') := by
  have h := hφ.weakConv_local_of_qmdPath hφ' hgm hpath hP0 c hr hθs hθ' hlim hθh hjoint hcpt0
  have hm : Measurable fun h : D => φ' h - φ' θ' := hφ'.measurable.sub_const _
  rwa [hreg, Measure.map_map hm (measurable_add_const θ')] at h

/-- **Lemma 3.1 of Fang and Santos (2019) along the path (29), Gaussian case** (p. 394, display
(30)). Under the hypotheses of `weakConv_local_of_qmdPath` (a centred Gaussian joint limit
`(G₀, Z) ∼ N` of `(r_n(θ̂_n − θ₀), 𝔾ₙ g)` and the regularity condition in covariance form
`λ Cov(b(G₀), Z) = b(θ')`), with `θ_n ∈ D_φ`, `θ' ∈ D₀` and the law of `G₀` concentrated on
compacts inside `D₀`, under the local laws `r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')`. -/
theorem HadamardDirDiff.weakConv_local_of_qmdPath_of_isGaussian [SecondCountableTopology D]
    [CompleteSpace D] (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ')
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) (N : Measure (D × ℝ))
    [IsGaussian N] (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n y => r n • (φ (θh n y) - φ (θs n))) atTop
      ((N.map Prod.fst).map fun h => φ' (h + θ') - φ' θ') :=
  hφ.weakConv_local_of_qmdPath_of_leCamLaw_eq hφ' hgm hpath hP0 c hr hθs hθ' hlim hθh hjoint
    hcpt0 (leCamLaw_map_pathTilt_eq_of_isGaussian hgm hpath N hcent c hcov hjoint)

end LocalTheorems

section RejectionGeneral

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Theorem 3.3 of Fang and Santos (2019) along the path (29), any joint limit** (pp. 394–395,
display (32)). Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable score `g`
and `P₀ = P`, let `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ N` under `Pⁿ` (`hjoint`), and let Le Cam's law of
the joint limit be the law of `G₀ + θ'`, `G₀ ∼ L = N.map Prod.fst` (`hreg`). With
`r_n(θ_n − θ₀) → θ'`, `φ(θ₀) = 0`, `L` concentrated on compacts inside `D₀`, and the bootstrap
and derivative-estimator assumptions (Assumptions 3 (ii) and 4) under the null laws `Pⁿ`, the
rejection probability of the test `r_n φ(θ̂_n) > ĉ_{1−α}` under the local laws `P_{λ/√n}ⁿ`
satisfies `P(φ'(G₀ + θ') > cα) ≤ liminf` (display (32)) and `limsup ≤ P(φ'(G₀ + θ') ≥ cα)`. -/
theorem HadamardDirDiff.rejection_local_of_qmdPath_of_leCamLaw_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D} {θ' : D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hreg : leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) =
      (N.map Prod.fst).map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε))) :
    ((N.map Prod.fst).map fun h => φ' (h + θ')) (Ioi cα) ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop ∧
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop ≤ ((N.map Prod.fst).map fun h => φ' (h + θ')) (Ici cα) :=
  hφ.rejection_local_of_contiguous_of_map_fst_eq (M := N.map (pathTilt c (∫ x, g x ^ 2 ∂P)))
    hφ' hφ0 hr hlim hθh (hpath.contiguous hgm hP0 c)
    (hpath.weakConv_prod_likelihoodRatio hgm hP0 c hjoint) (map_fst_map_pathTilt N c _) hreg hcpt
    hGm hφm hboot hA4 hq

/-- **Theorem 3.3 (i) of Fang and Santos (2019) along the path (29), any joint limit** (p. 395;
Remark 3.6, display (35), p. 396): under the hypotheses of
`HadamardDirDiff.rejection_local_of_qmdPath_of_leCamLaw_eq`, if `cα` is a continuity point of
the cdf of `φ'(G₀ + θ')`, the local rejection probability converges to `P(φ'(G₀ + θ') > cα)`. -/
theorem HadamardDirDiff.tendsto_rejection_local_of_qmdPath_of_leCamLaw_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D} {θ' : D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hreg : leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) =
      (N.map Prod.fst).map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε)))
    (hcont : ((N.map Prod.fst).map fun h => φ' (h + θ')) {cα} = 0) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop
      (𝓝 (((N.map Prod.fst).map fun h => φ' (h + θ')) (Ioi cα))) :=
  hφ.tendsto_rejection_local_of_contiguous_of_map_fst_eq
    (M := N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) hφ' hφ0 hr hlim hθh (hpath.contiguous hgm hP0 c)
    (hpath.weakConv_prod_likelihoodRatio hgm hP0 c hjoint) (map_fst_map_pathTilt N c _) hreg hcpt
    hGm hφm hboot hA4 hq hcont

/-- **Corollary 3.2 of Fang and Santos (2019) along the path (29), any joint limit** (p. 396):
local size control for a convex, positively homogeneous derivative. Under the hypotheses of
`HadamardDirDiff.rejection_local_of_qmdPath_of_leCamLaw_eq`, with the local parameters in the
null (`φ(θ_n) ≤ 0`), `θ' ∈ D₀`, `φ'` convex on `D₀`, and the cdf of `φ'(G₀)` continuous at its
`1 − α` quantile `cα`, `limsup P_{λ/√n}ⁿ(r_n φ(θ̂_n) > ĉ_{1−α}) ≤ α`. -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_qmdPath_of_leCamLaw_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀) (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ)
    {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hreg : leCamLaw (N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) =
      (N.map Prod.fst).map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε)))
    (hcont : ((N.map Prod.fst).map φ') {cα} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
      genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
        r n * φ (θh n y)}) atTop ≤ ENNReal.ofReal α :=
  hφ.limsup_rejection_local_le_of_contiguous_of_map_fst_eq
    (M := N.map (pathTilt c (∫ x, g x ^ 2 ∂P))) hφ' hφ0 hr hθs hnull hθ' hlim hθh
    (hpath.contiguous hgm hP0 c) (hpath.weakConv_prod_likelihoodRatio hgm hP0 c hjoint)
    (map_fst_map_pathTilt N c _) hreg hcpt hGm hφm hboot hA4 hq hcont hcvx hhom

end RejectionGeneral

section RejectionTheorems

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] [CompleteSpace D]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Theorem 3.3 of Fang and Santos (2019) along the path (29), Gaussian case** (pp. 394–395,
display (32)). As `HadamardDirDiff.rejection_local_of_qmdPath_of_leCamLaw_eq`, with `hreg`
replaced by a centred Gaussian joint limit `(G₀, Z) ∼ N` (`hcent`) and the regularity condition
in covariance form `λ Cov(b(G₀), Z) = b(θ')` (`hcov`), `D` a separable Banach space:
`P(φ'(G₀ + θ') > cα) ≤ liminf` and `limsup ≤ P(φ'(G₀ + θ') ≥ cα)` for the local rejection
probability. -/
theorem HadamardDirDiff.rejection_local_of_qmdPath (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → D} {θ' : D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) (N : Measure (D × ℝ))
    [IsGaussian N] (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε))) :
    ((N.map Prod.fst).map fun h => φ' (h + θ')) (Ioi cα) ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop ∧
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop ≤ ((N.map Prod.fst).map fun h => φ' (h + θ')) (Ici cα) :=
  hφ.rejection_local_of_qmdPath_of_leCamLaw_eq hφ' hφ0 hgm hpath hP0 c hr hlim hθh hjoint
    (leCamLaw_map_pathTilt_eq_of_isGaussian hgm hpath N hcent c hcov hjoint) hcpt hGm hφm hboot
    hA4 hq

/-- **Theorem 3.3 (i) of Fang and Santos (2019) along the path (29), Gaussian case** (p. 395;
Remark 3.6, display (35), p. 396): under the hypotheses of
`HadamardDirDiff.rejection_local_of_qmdPath`, if `cα` is a continuity point of the cdf of
`φ'(G₀ + θ')`, the local rejection probability converges to `P(φ'(G₀ + θ') > cα)`. -/
theorem HadamardDirDiff.tendsto_rejection_local_of_qmdPath (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → D} {θ' : D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) (N : Measure (D × ℝ))
    [IsGaussian N] (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε)))
    (hcont : ((N.map Prod.fst).map fun h => φ' (h + θ')) {cα} = 0) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop
      (𝓝 (((N.map Prod.fst).map fun h => φ' (h + θ')) (Ioi cα))) :=
  hφ.tendsto_rejection_local_of_qmdPath_of_leCamLaw_eq hφ' hφ0 hgm hpath hP0 c hr hlim hθh hjoint
    (leCamLaw_map_pathTilt_eq_of_isGaussian hgm hpath N hcent c hcov hjoint) hcpt hGm hφm hboot
    hA4 hq hcont

/-- **Theorem 3.3 (ii) of Fang and Santos (2019) along the path (29)** (p. 395; (S.18),
Supplementary Appendix p. 5): at `λ = 0`, with `r_n(θ_n − θ₀) → 0`, a centred Gaussian joint
limit and the cdf of `φ'(G₀)` continuous and increasing at its `1 − α` quantile `cα`, the
rejection probability under `Pⁿ` tends to `α`. The covariance condition is automatic at
`λ = 0`. -/
theorem HadamardDirDiff.tendsto_rejection_local_zero_of_qmdPath
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 0))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) (N : Measure (D × ℝ))
    [IsGaussian N] (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε)))
    (hcont : ((N.map Prod.fst).map φ') {cα} = 0) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y |
        genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
          r n * φ (θh n y)}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have e : ((N.map Prod.fst).map fun h => φ' (h + 0)) = (N.map Prod.fst).map φ' := by
    simp only [add_zero]
  have h := hφ.tendsto_rejection_local_of_qmdPath hφ' hφ0 hgm hpath hP0 0 hr hlim hθh N hcent
    (fun b => by simp) hjoint hcpt hGm hφm hboot hA4 hq (by rw [e]; exact hcont)
  simp only [zero_div, hP0] at h
  rwa [e, measure_Ioi_eq_ofReal_one_sub hq hcont, sub_sub_cancel] at h

/-- **Corollary 3.2 of Fang and Santos (2019) along the path (29), Gaussian case** (p. 396):
local size control for a convex, positively homogeneous derivative. Under the hypotheses of
`HadamardDirDiff.rejection_local_of_qmdPath`, with the local parameters in the null
(`φ(θ_n) ≤ 0`), `θ' ∈ D₀`, `φ'` convex on `D₀`, and the cdf of `φ'(G₀)` continuous at its
`1 − α` quantile `cα`, `limsup P_{λ/√n}ⁿ(r_n φ(θ̂_n) > ĉ_{1−α}) ≤ α`. -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_qmdPath
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0)
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀) (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) (N : Measure (D × ℝ))
    [IsGaussian N] (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, (Fin n → 𝒳) → W n → D}
    {φh : ∀ n, (Fin n → 𝒳) → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (Gs n y) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ y, AEMeasurable (fun w => φh n y (Gs n y w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((ξ n).map (Gs n y)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P) φh φ' D₀) {α cα : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (cα - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (cα + ε)))
    (hcont : ((N.map Prod.fst).map φ') {cα} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) {y |
      genInv (fun x => ((ξ n).map fun w => φh n y (Gs n y w)).real (Iic x)) (1 - α) <
        r n * φ (θh n y)}) atTop ≤ ENNReal.ofReal α :=
  hφ.limsup_rejection_local_le_of_qmdPath_of_leCamLaw_eq hφ' hφ0 hgm hpath hP0 c hr hθs hnull
    hθ' hlim hθh hjoint (leCamLaw_map_pathTilt_eq_of_isGaussian hgm hpath N hcent c hcov hjoint)
    hcpt hGm hφm hboot hA4 hq hcont hcvx hhom

end RejectionTheorems

section GaussianLocation

/-- The path `t ↦ N(t, 1)` passes through `N(0, 1)` at `t = 0`. -/
theorem gaussShift_zero : gaussShift 0 = gaussianReal 0 1 := by
  simp [gaussShift, gaussShiftDensity]

/-- `√(exp(tx − t²/2)) = exp(−t²/4) exp(tx/2)`. -/
theorem sqrt_gaussShiftDensity (t x : ℝ) :
    Real.sqrt (gaussShiftDensity t x) = Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) := by
  have : gaussShiftDensity t x = Real.exp (-(t ^ 2 / 4) + t / 2 * x) ^ 2 := by
    rw [gaussShiftDensity, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [this, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_add]

/-- `∫ exp(ux) dN(0, 1)(x) = exp(u²/2)`. -/
theorem integral_exp_mul_gaussianReal_zero_one (u : ℝ) :
    ∫ x, Real.exp (u * x) ∂gaussianReal 0 1 = Real.exp (u ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
  simp only [mgf, id] at h
  rw [h]; congr 1; simp

/-- `∫ x exp(ux) dN(0, 1)(x) = u exp(u²/2)` (the derivative of the moment generating
function). -/
theorem integral_mul_exp_mul_gaussianReal_zero_one (u : ℝ) :
    ∫ x, x * Real.exp (u * x) ∂gaussianReal 0 1 = u * Real.exp (u ^ 2 / 2) := by
  have hd := hasDerivAt_mgf (X := id) (μ := gaussianReal 0 1) (t := u)
    (by rw [integrableExpSet_id_gaussianReal, interior_univ]; exact mem_univ u)
  have hf : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; funext t; simp
  rw [hf] at hd
  have hd2 := ((hasDerivAt_pow 2 u).div_const 2).exp
  have h := hd.unique hd2
  simp only [id] at h
  rw [h]
  push_cast
  ring

/-- The integrand of (29) for the normal location model, `[t⁻¹(√pₜ − 1) − x/2]²`
with `pₜ(x) = exp(tx − t²/2)`, is integrable under `N(0, 1)` with integral
`t⁻² (2 + t²/4 − (2 + t²/2) exp(−t²/8))`, `t ≠ 0`. -/
theorem integrable_integral_gaussShift_dqm {t : ℝ} (ht : t ≠ 0) :
    Integrable (fun x => ((Real.sqrt (gaussShiftDensity t x) - 1) / t - x / 2) ^ 2)
        (gaussianReal 0 1) ∧
      ∫ x, ((Real.sqrt (gaussShiftDensity t x) - 1) / t - x / 2) ^ 2 ∂gaussianReal 0 1 =
        (t ^ 2)⁻¹ * (2 + t ^ 2 / 4 - (2 + t ^ 2 / 2) * Real.exp (-(t ^ 2 / 8))) := by
  have hpt : ∀ x : ℝ, ((Real.sqrt (gaussShiftDensity t x) - 1) / t - x / 2) ^ 2 =
      (t ^ 2)⁻¹ * (Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
        2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) -
        t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x)) + 1 + t * x +
        t ^ 2 / 4 * x ^ 2) := by
    intro x
    have h1 : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(t ^ 2 / 4)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (t * x) = Real.exp (t / 2 * x) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [sqrt_gaussShiftDensity, h1, h2]
    field_simp
    ring
  have hv : t / 2 ∈ interior (integrableExpSet id (gaussianReal (0 : ℝ) 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; exact mem_univ _
  have hxe : Integrable (fun x : ℝ => x * Real.exp (t / 2 * x)) (gaussianReal 0 1) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hv 1
  have hi1 : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal t).const_mul _
  have hi2 : Integrable (fun x : ℝ => 2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal (t / 2)).const_mul _
  have hi3 : Integrable (fun x : ℝ => t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x)))
      (gaussianReal 0 1) := hxe.const_mul _
  have hx : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hx2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hi5 : Integrable (fun x : ℝ => t * x) (gaussianReal 0 1) := hx.const_mul t
  have hi6 : Integrable (fun x : ℝ => t ^ 2 / 4 * x ^ 2) (gaussianReal 0 1) := hx2.const_mul _
  have hi12 : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
      2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x)) (gaussianReal 0 1) := hi1.sub hi2
  have hi123 : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
      2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) -
      t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x))) (gaussianReal 0 1) :=
    hi12.sub hi3
  have hi1234 : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
      2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) -
      t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x)) + 1) (gaussianReal 0 1) :=
    hi123.add (integrable_const _)
  have hi12345 : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
      2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) -
      t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x)) + 1 + t * x)
      (gaussianReal 0 1) := hi1234.add hi5
  have hall : Integrable (fun x : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * x) -
      2 * Real.exp (-(t ^ 2 / 4)) * Real.exp (t / 2 * x) -
      t * Real.exp (-(t ^ 2 / 4)) * (x * Real.exp (t / 2 * x)) + 1 + t * x +
      t ^ 2 / 4 * x ^ 2) (gaussianReal 0 1) := hi12345.add hi6
  have hx2int : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_eq_sub (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp))
    rw [variance_id_gaussianReal] at h
    simp only [Pi.pow_apply, id, NNReal.coe_one] at h
    rw [integral_id_gaussianReal] at h
    linarith
  refine ⟨(hall.const_mul (t ^ 2)⁻¹).congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  congr 1
  rw [integral_add hi12345 hi6, integral_add hi1234 hi5, integral_add hi123 (integrable_const _),
    integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_gaussianReal_zero_one, integral_exp_mul_gaussianReal_zero_one,
    integral_mul_exp_mul_gaussianReal_zero_one, integral_id_gaussianReal, hx2int]
  have e1 : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(t ^ 2 / 4)) * Real.exp ((t / 2) ^ 2 / 2) = Real.exp (-(t ^ 2 / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linear_combination e1 - (2 + t ^ 2 / 2) * e2

/-- `t⁻² (2 + t²/4 − (2 + t²/2) exp(−t²/8)) ≤ t²/16`. -/
theorem gaussShift_dqm_bound {t : ℝ} (ht : t ≠ 0) :
    (t ^ 2)⁻¹ * (2 + t ^ 2 / 4 - (2 + t ^ 2 / 2) * Real.exp (-(t ^ 2 / 8))) ≤ t ^ 2 / 16 := by
  have he := Real.add_one_le_exp (-(t ^ 2 / 8))
  have hnum : 2 + t ^ 2 / 4 - (2 + t ^ 2 / 2) * Real.exp (-(t ^ 2 / 8)) ≤ t ^ 4 / 16 := by
    nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 + t ^ 2 / 2)]
  calc (t ^ 2)⁻¹ * (2 + t ^ 2 / 4 - (2 + t ^ 2 / 2) * Real.exp (-(t ^ 2 / 8)))
      ≤ (t ^ 2)⁻¹ * (t ^ 4 / 16) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = t ^ 2 / 16 := by field_simp

/-- **The normal location model is differentiable in quadratic mean** (Fang and Santos (2019),
display (29), for `Pₜ = N(t, 1)`, score `g(x) = x`): `∫ [t⁻¹(√pₜ − 1) − x/2]² dN(0, 1) ≤ t²/16`. -/
theorem differentiableInQuadraticMeanPath_gaussShift :
    DifferentiableInQuadraticMeanPath (gaussianReal 0 1) gaussShift id := by
  rw [differentiableInQuadraticMeanPath_withDensity_iff (Pt := gaussShift) (p := gaussShiftDensity)
    measurable_gaussShiftDensity (fun t x => (Real.exp_pos _).le) (fun t => rfl) measurable_id]
  have h0 : Tendsto (fun t : ℝ => t ^ 2 / 16) (𝓝[≠] 0) (𝓝 0) := by
    have := ((continuous_pow 2).div_const (16 : ℝ)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ 2 / 16)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  obtain ⟨hint, hval⟩ := integrable_integral_gaussShift_dqm ht0
  simp only [id]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), hval]
  exact ENNReal.ofReal_le_ofReal (gaussShift_dqm_bound ht0)

/-- The sample mean `(∑ yᵢ)/n`. -/
noncomputable def finMean {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

/-- `√n (ȳ − 0) = 𝔾ₙ id` under `N(0, 1)`. -/
theorem sqrt_smul_finMean (n : ℕ) (y : Fin n → ℝ) :
    Real.sqrt n • (finMean y - 0) = empProc (gaussianReal 0 1) id y := by
  simp only [empProc, id, finMean, sub_zero, smul_eq_mul]
  rw [integral_id_gaussianReal]
  simp only [sub_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    have key : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    linear_combination (∑ i, y i) * key

/-- **The joint central limit theorem for the sample mean and the score in the normal location
model** (the hypothesis `hjoint` for `θ̂_n = ȳ`, `r_n = √n`, `g = id`): under `N(0, 1)ⁿ`,
`(√n ȳ, 𝔾ₙ id) ⇝ (Z, Z)`, `Z ∼ N(0, 1)`. -/
theorem weakConv_finMean_score :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => (Real.sqrt n • (finMean y - 0), empProc (gaussianReal 0 1) id y)) atTop
      (gaussPair 1) := by
  have h := weakConv_pi_empProc_gaussianReal (P := gaussianReal 0 1) measurable_id
    (memLp_id_gaussianReal' 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simp only [NNReal.coe_one, Real.toNNReal_one] at h
  have h2 := h.map (gaussPairMap 1).continuous
  simp only [sqrt_smul_finMean, gaussPairMap_apply, one_mul] at h2 ⊢
  exact h2

/-- `√n (c/√n − 0) → c`. -/
theorem tendsto_sqrt_smul_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n • (c / Real.sqrt n - 0)) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  rw [sub_zero, smul_eq_mul]
  field_simp

/-- `c Cov(b(Z), Z) = b(c)` for `Z ∼ N(0, 1)` and `b ∈ ℝ*` (the covariance condition `hcov` in
the normal location model, with `θ' = c`). -/
theorem mul_covariance_gaussPair_one (c : ℝ) (b : StrongDual ℝ ℝ) :
    c * cov[fun p => b p.1, Prod.snd; gaussPair 1] = b c := by
  rw [covariance_gaussPair, show b c = c * b 1 by simpa using b.map_smul c 1]

/-- `√n → ∞`. -/
theorem tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-! ### Non-vacuity of the path results of `EmpiricalProcess.Statistics.QMDPath` -/

/-- Non-vacuity of `DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio`
(local asymptotic normality) in the normal location model. -/
example (c ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y | ¬(0 <
      likelihoodRatio (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) y ∧
      |Real.log (likelihoodRatio (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) y) -
        (c * empProc (gaussianReal 0 1) id y - c ^ 2 / 2 * ∫ x, id x ^ 2 ∂gaussianReal 0 1)| ≤
          ε)}) atTop (𝓝 0) :=
  differentiableInQuadraticMeanPath_gaussShift.tendsto_measure_logLikelihoodRatio measurable_id
    gaussShift_zero c hε

/-- Non-vacuity of `DifferentiableInQuadraticMeanPath.mutuallyContiguous`. -/
example (c : ℝ) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
      (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) atTop :=
  differentiableInQuadraticMeanPath_gaussShift.mutuallyContiguous measurable_id gaussShift_zero c

/-- Non-vacuity of `DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio` and of
`DifferentiableInQuadraticMeanPath.map_snd_eq`: the sample mean and the likelihood ratio. -/
example (c : ℝ) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => (Real.sqrt n • (finMean y - 0),
        likelihoodRatio (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
          (Measure.pi fun _ : Fin n => gaussianReal 0 1) y)) atTop
      ((gaussPair 1).map fun p => (p.1,
        Real.exp (c * p.2 - c ^ 2 / 2 * ∫ x, id x ^ 2 ∂gaussianReal 0 1))) ∧
    (gaussPair 1).map Prod.snd = gaussianReal 0 (∫ x, id x ^ 2 ∂gaussianReal 0 1).toNNReal :=
  ⟨differentiableInQuadraticMeanPath_gaussShift.weakConv_prod_likelihoodRatio measurable_id
    gaussShift_zero c weakConv_finMean_score,
   differentiableInQuadraticMeanPath_gaussShift.map_snd_eq measurable_id weakConv_finMean_score⟩

/-! ### Non-vacuity of the Fang–Santos results -/

/-- Non-vacuity of `weakConv_local_of_qmdPath`: under `N(c/√n, 1)ⁿ`,
`√n(ȳ − c/√n) ⇝ N(0, 1)`, and the local laws are contiguous. -/
example (c : ℝ) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (fun n y => Real.sqrt n • (finMean y - c / Real.sqrt n)) atTop (gaussianReal 0 1) := by
  have h := weakConv_local_of_qmdPath measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero c (θ₀ := (0 : ℝ)) (tendsto_sqrt_smul_div_sqrt c) (gaussPair 1)
    (integral_gaussPair 1) (mul_covariance_gaussPair_one c) weakConv_finMean_score
  rwa [map_fst_gaussPair] at h

/-- Non-vacuity of `HadamardDirDiff.weakConv_local_of_qmdPath` (Lemma 3.1 without regularity)
for `φ(θ) = max{θ, 0}` at `θ₀ = 0`. -/
example (c : ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
      (fun n y => Real.sqrt n • (max (finMean y) 0 - max (c / Real.sqrt n) 0)) atTop
      ((leCamLaw ((gaussPair 1).map fun p => (p.1,
        Real.exp (c * p.2 - c ^ 2 / 2 * ∫ x, id x ^ 2 ∂gaussianReal 0 1)))).map
        fun h => max h 0 - max c 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.weakConv_local_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero c tendsto_sqrt_natCast_atTop (Eventually.of_forall fun _ => trivial) trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)

/-- Non-vacuity of `HadamardDirDiff.weakConv_local_of_qmdPath_of_isGaussian` (Lemma 3.1, display
(30)): `√n(max{ȳ, 0} − max{c/√n, 0}) ⇝ max{Z + c, 0} − max{c, 0}` under `N(c/√n, 1)ⁿ`. -/
example (c : ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
      (fun n y => Real.sqrt n • (max (finMean y) 0 - max (c / Real.sqrt n) 0)) atTop
      ((gaussianReal 0 1).map fun h => max (h + c) 0 - max c 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.weakConv_local_of_qmdPath_of_isGaussian (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero c tendsto_sqrt_natCast_atTop (Eventually.of_forall fun _ => trivial) trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
  rwa [map_fst_gaussPair] at h

/-- Non-vacuity of `HadamardDirDiff.rejection_local_of_qmdPath` (Theorem 3.3): the test
`√n max{ȳ, 0} > ĉ` in the normal location model, with the bootstrap and derivative-estimator
hypotheses under `N(0, 1)ⁿ` only. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα) ≤ liminf (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.rejection_local_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
  rw [map_fst_gaussPair] at h
  exact h.1

/-- Non-vacuity of `HadamardDirDiff.tendsto_rejection_local_of_qmdPath` (Theorem 3.3 (i)): the
local power of the test converges to `P(max{Z + c, 0} > ĉ)`. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        Real.sqrt n * max (finMean y) 0}) atTop
      (𝓝 (((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα))) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.tendsto_rejection_local_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_add_zero_gaussianReal_singleton hc c)
  rwa [map_fst_gaussPair] at h

/-- Non-vacuity of `HadamardDirDiff.limsup_rejection_local_le_of_qmdPath` (Corollary 3.2): local
size control of the test `√n max{ȳ, 0} > ĉ` along the null paths `N(c/√n, 1)`, `c ≤ 0`. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {c : ℝ}
    (hc0 : c ≤ 0) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        Real.sqrt n * max (finMean y) 0}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, max (c / Real.sqrt n) 0 ≤ 0 :=
    Eventually.of_forall fun n => max_le (div_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _))
      le_rfl
  exact hφ.limsup_rejection_local_le_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc) hcvx hhom


/-- Non-vacuity of `leCamLaw_map_pathTilt_eq_of_isGaussian`: in the normal location model, Le Cam's
law of the joint limit of the sample mean and the likelihood ratio is the law of `Z + c`; this is
the identity `hreg` used below for the `..._of_leCamLaw_eq` results. -/
theorem leCamLaw_map_pathTilt_gaussPair (c : ℝ) :
    leCamLaw ((gaussPair 1).map (pathTilt c (∫ x, id x ^ 2 ∂gaussianReal 0 1))) =
      ((gaussPair 1).map Prod.fst).map fun h => h + c :=
  leCamLaw_map_pathTilt_eq_of_isGaussian measurable_id differentiableInQuadraticMeanPath_gaussShift
    (gaussPair 1) (integral_gaussPair 1) c (mul_covariance_gaussPair_one c)
    weakConv_finMean_score

/-- Non-vacuity of `HadamardDirDiff.weakConv_local_of_qmdPath_of_leCamLaw_eq` (Lemma 3.1 with
`hreg`). -/
example (c : ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
      (fun n y => Real.sqrt n • (max (finMean y) 0 - max (c / Real.sqrt n) 0)) atTop
      ((gaussianReal 0 1).map fun h => max (h + c) 0 - max c 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.weakConv_local_of_qmdPath_of_leCamLaw_eq (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero c tendsto_sqrt_natCast_atTop (Eventually.of_forall fun _ => trivial) trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (leCamLaw_map_pathTilt_gaussPair c)
  rwa [map_fst_gaussPair] at h

/-- Non-vacuity of `HadamardDirDiff.rejection_local_of_qmdPath_of_leCamLaw_eq` (Theorem 3.3 with
`hreg`): the upper bound for the local rejection probability. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) :
    limsup (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ≤
      ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ici cα) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.rejection_local_of_qmdPath_of_leCamLaw_eq (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) weakConv_finMean_score
    (leCamLaw_map_pathTilt_gaussPair c)
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
  rw [map_fst_gaussPair] at h
  exact h.2

/-- Non-vacuity of `HadamardDirDiff.tendsto_rejection_local_of_qmdPath_of_leCamLaw_eq`
(Theorem 3.3 (i) with `hreg`). -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        Real.sqrt n * max (finMean y) 0}) atTop
      (𝓝 (((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα))) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.tendsto_rejection_local_of_qmdPath_of_leCamLaw_eq (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) weakConv_finMean_score
    (leCamLaw_map_pathTilt_gaussPair c)
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_add_zero_gaussianReal_singleton hc c)
  rwa [map_fst_gaussPair] at h

/-- Non-vacuity of `HadamardDirDiff.limsup_rejection_local_le_of_qmdPath_of_leCamLaw_eq`
(Corollary 3.2 with `hreg`), along the null paths `N(c/√n, 1)`, `c ≤ 0`. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {c : ℝ}
    (hc0 : c ≤ 0) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        Real.sqrt n * max (finMean y) 0}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, max (c / Real.sqrt n) 0 ≤ 0 :=
    Eventually.of_forall fun n => max_le (div_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _))
      le_rfl
  exact hφ.limsup_rejection_local_le_of_qmdPath_of_leCamLaw_eq (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) weakConv_finMean_score
    (leCamLaw_map_pathTilt_gaussPair c)
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc) hcvx hhom

/-- Non-vacuity of `HadamardDirDiff.tendsto_rejection_local_zero_of_qmdPath` (Theorem 3.3 (ii)):
under `N(0, 1)ⁿ` the rejection probability of `√n max{ȳ, 0} > ĉ` tends to `α`. -/
example {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        Real.sqrt n * max (finMean y) 0}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.tendsto_rejection_local_zero_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero tendsto_sqrt_natCast_atTop
    (θs := fun _ => (0 : ℝ)) (by simp) (fun _ _ => trivial) (gaussPair 1)
    (integral_gaussPair 1) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_map_id_self _ _)
    (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc)

end GaussianLocation

end EmpiricalProcess
