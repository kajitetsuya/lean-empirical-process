/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.NormNum
import EmpiricalProcess.Literature.CubeRootMaxScoreIndexCDF
import EmpiricalProcess.Literature.CubeRootMaxScorePopulation
import EmpiricalProcess.Literature.CubeRootGaussianBootstrapCompact

/-!
# Local population C2 and source maximum-score bootstrap composition

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, displays (9)--(10), main
p.2210, and Condition MS/Corollary MS, supplement pp.14--18. Actual local
population C2 is the separate MS(iv) assumption. Source index/error-CDF C1,
regressor-almost-everywhere median zero, feature second moments and positive
explicit source curvature derive the population callbacks and identification.
The compact bootstrap conclusions use the same process and selector witness.

The canonical C1 index/error-CDF version, all-threshold positivity, common
bounds and per-rational agreement remain explicit qualifications. No inference
from an arbitrary positive Radon--Nikodym representative is made. Broader
source-model and curvature-risk questions are outside these conclusions.
-/

namespace EmpiricalProcess.CubeRoot.PopulationC2Bootstrap

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual local population C2 supplies derivative callbacks with the SAME
boundary curvature. The supplied gradient and its boundary derivative are the
population-geometry inputs; the canonical derivative families, continuity and
their curvature identity are conclusions. Local analytic ingredient for
Cattaneo, Jansson and Nagasawa (2020), Condition MS(iv), supplement p.14, and
Theorem 1, displays (9)--(10), main p.2210. -/
theorem populationC2_callbacks (M : E → ℝ) (G : E → E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (θ0 : E) {η : ℝ} (hη : 0 < η)
    (hC2 : ContDiffOn ℝ 2 M (ball θ0 η))
    (hGrad : ∀ θ : E, HasFDerivAt M (G θ) θ)
    (hBoundary : HasFDerivAt G (-H) θ0) :
    let DM := fderiv ℝ M
    let D2M := fderiv ℝ DM
    (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
      (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
      ContinuousAt D2M θ0 ∧ -D2M θ0 = H := by
  let DM : E → E →L[ℝ] ℝ := fderiv ℝ M
  let D2M : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ DM
  change (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
    (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
    ContinuousAt D2M θ0 ∧ -D2M θ0 = H
  have hAt (θ : E) (hθ : θ ∈ ball θ0 η) : ContDiffAt ℝ 2 M θ :=
    hC2.contDiffAt (isOpen_ball.mem_nhds hθ)
  have hFirst (θ : E) (hθ : θ ∈ ball θ0 η) : HasFDerivAt M (DM θ) θ :=
    ((hAt θ hθ).differentiableAt (by norm_num)).hasFDerivAt
  have hSecond (θ : E) (hθ : θ ∈ ball θ0 η) : HasFDerivAt DM (D2M θ) θ := by
    have hC1 : ContDiffAt ℝ 1 DM θ :=
      (hAt θ hθ).fderiv_right (by norm_num)
    exact (hC1.differentiableAt (by norm_num)).hasFDerivAt
  have hDM : DM = G := by
    funext θ
    exact (hGrad θ).fderiv
  have hBoundaryDM : HasFDerivAt DM (-H) θ0 := by
    rw [hDM]
    exact hBoundary
  have hθ0 : θ0 ∈ ball θ0 η := mem_ball_self hη
  have hC1 : ContDiffAt ℝ 1 DM θ0 :=
    (hAt θ0 hθ0).fderiv_right (by norm_num)
  have hC0 : ContDiffAt ℝ 0 D2M θ0 := hC1.fderiv_right (by norm_num)
  have hH : D2M θ0 = -H := (hSecond θ0 hθ0).unique hBoundaryDM
  exact ⟨hFirst, hSecond, hC0.continuousAt, neg_eq_iff_eq_neg.mpr hH⟩

end EmpiricalProcess.CubeRoot.PopulationC2Bootstrap

namespace EmpiricalProcess.CubeRoot.PopulationC2Bootstrap

open Set Filter Topology Metric

section SourcePopulation

open MeasureTheory ProbabilityTheory MSPrimitive MSPopulation
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual canonical C1 source primitives and MS(iv) local population C2 give
the SAME explicit HMS operator and all population callbacks. Regular-kernel
same-law transport and global identification are derived by the public source
population owner. The strictly positive canonical ALLt version remains explicit;
it is not inferred from an arbitrary positive RN representative. Cattaneo, Jansson and Nagasawa
(2020),
Theorem 1, main p.2210, and MS/Corollary MS, supplement pp.14--17. -/
theorem exists_sourcePopulationC2_callbacks
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta F θ0 s s)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η)) :
    let P := observedLaw Q eta k θ0
    let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
    let H := sourceCurvature Q eta F θ0
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = P ∧
      kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
        (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        HasMsCondDensity P f ∧
        (∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) ∧
        Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P ∧
        Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        populationCurvature Q f d θ0 = H ∧
        let DM := fderiv ℝ M
        let D2M := fderiv ℝ DM
        (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
        (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
        ContinuousAt D2M θ0 ∧ -D2M θ0 = H ∧ DM θ0 = 0 ∧
        (∀ s : E, s ≠ 0 → D2M θ0 s s < 0) ∧
        (∀ θ, θ ≠ θ0 → M θ < M θ0) ∧
        (∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → M θ ≤ M θ0 - gap) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta F θ0
  have hIndexLaw : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B :=
    hIndex.mono fun v hv ↦ ⟨hv.1, measure_eq_withDensity_deriv_cdf hv.1, hv.2⟩
  obtain ⟨kh, hkh, hkAE, hAll, _hError, hLat⟩ :=
    CDFVersions.exists_regular_errorKernel Q eta k F hCt
      (hIndexLaw.mono fun v hv ↦ ⟨hv.1, hv.2.1, fun t ↦ (hv.2.2 t).1⟩)
      hReg hAgree
  have hLaw : observedLaw Q eta kh θ0 = P :=
    congrArg (fun μ : Measure ((E × ℝ) × ℝ) ↦ μ.map (observed θ0)) hLat
  obtain ⟨khPop, _hkhPop, _hLawPop, f1, d, _hmm, _hfm1, hdm, _hcanon1, hdF,
      _hCurve1, hRaw, _hMs1, _hSigned1, hGrad, hGrad0, hBoundary,
      _hPeano, hUnique, hGap⟩ :=
    MSPopulation.exists_population_geometry_of_givenCDF Q eta k F θ0
      hB hCu hCt hIndexLaw hReg hAgree hmed hQ2 hPD
  obtain ⟨A, f, _hA, hAQ, hfm, hcanon, _hzero, hfB, hden, _hfpos,
      hfcont, hnorm⟩ := IndexCDF.exists_measurable_indexDensity_of_cdf Q eta hB hIndex
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by
    rw [ae_iff]
    exact hAQ
  have hfc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t :=
    hAae.mono fun v hv ↦ hcanon v hv
  have hMs : HasMsCondDensity P f :=
    hasMsCondDensity_observedLaw Q eta k θ0 hfm hden
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2) P Q :=
    ⟨hproj, observedLaw_feature_map Q eta k θ0⟩
  have hfcMap : ∀ᵐ v ∂P.map (fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hfcont.mono fun v hv ↦ hv.continuousAt
  have hboundaryCont : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫) :=
    ae_of_ae_map hproj.aemeasurable hfcMap
  have hQ1 : Integrable (fun v : E ↦ ‖v‖) Q := by
    apply (hQ2.add (integrable_const 1)).mono'
      continuous_norm.measurable.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    change ‖v‖ ≤ ‖v‖ ^ 2 + 1
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P :=
    hmp.integrable_comp_of_integrable hQ1
  have hRawEq : (fun v ↦ (-(2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0) *
      deriv (cdf (eta v)) (-⟪v, θ0⟫))) • innerRankOne v) =ᵐ[Q]
      (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) := by
    filter_upwards [hdF, hfc] with v hd hf
    rw [hd, hf]
  have hOp : Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q :=
    hRaw.congr hRawEq
  have hCurve : populationCurvature Q f d θ0 = H := by
    unfold populationCurvature H sourceCurvature indexHess
    congr 1
    apply integral_congr_ae
    filter_upwards [hdF, hfc] with v hd hf
    rw [hd, hf]
  let G : E → E →L[ℝ] ℝ :=
    indexGrad Q (fun v t ↦ response khPop θ0 v t * f1 v t)
  have hG : ∀ θ : E, HasFDerivAt M (G θ) θ := hGrad
  have hG2 : HasFDerivAt G (-H) θ0 := hBoundary
  obtain ⟨hFirst, hSecond, hSecondCont, hH⟩ :=
    populationC2_callbacks M G H θ0 hη hC2 hG hG2
  have hZero : fderiv ℝ M θ0 = 0 := (hG θ0).fderiv.trans hGrad0
  have hD2H : fderiv ℝ (fderiv ℝ M) θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hNeg (s : E) (hs : s ≠ 0) : fderiv ℝ (fderiv ℝ M) θ0 s s < 0 := by
    rw [hD2H]
    change -(H s s) < 0
    exact neg_lt_zero.mpr (hPD s hs)
  exact ⟨kh, hkh, hLaw, hkAE, hAll, f, d, hfm, hdm, hfB, hfc, hden, hnorm, hdF, hMs,
    hboundaryCont, hV, hOp, hCurve, hFirst, hSecond, hSecondCont, hH,
    hZero, hNeg, hUnique, hGap⟩

end SourcePopulation
section SourceProvidedBootstrap

open MeasureTheory ProbabilityTheory MSPrimitive MSPopulation
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Canonical ALLt density versions give the SAME actual source covariance.
The common feature event is pulled through the actual observed-law marginal;
no evaluation of an arbitrary product-AE density on a null boundary is used.
Cattaneo, Jansson and Nagasawa (2020), Corollary MS, supplement p.15. -/
theorem msCov_eq_of_canonical_versions
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (f g : E → ℝ → ℝ)
    (hf : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t)
    (hg : ∀ᵐ v ∂Q, ∀ t, g v t = deriv (cdf (eta v)) t) (s t : E) :
    msCov (observedLaw Q eta k θ0) f θ0 s t =
      msCov (observedLaw Q eta k θ0) g θ0 s t := by
  have he : ∀ᵐ v ∂Q, ∀ u, f v u = g v u := by
    filter_upwards [hf, hg] with v hv hw u
    exact (hv u).trans (hw u).symm
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmap : ∀ᵐ v ∂(observedLaw Q eta k θ0).map
      (fun z : Bool × ℝ × E ↦ z.2.2), ∀ u, f v u = g v u := by
    rw [observedLaw_feature_map]
    exact he
  have hdata := ae_of_ae_map hproj.aemeasurable hmap
  apply integral_congr_ae
  filter_upwards [hdata] with z hz
  rw [hz]

/-- Actual source C1 primitives and local MS(iv) C2 feed the PROVIDED process
and selector. Derivative families, their HMS match and identification are
derived by the source population adapter; no GP or selector is constructed.
Original sample and JOINT bootstrap localization are conclusions of the compact
engine. Measurable procedures and the genuine Theorem1 Hn/near-max conditions
remain explicit. Cattaneo, Jansson and Nagasawa (2020), main p.2210 and supplement MS, pp.14--18. -/
theorem sourcePopulationC2_provided_bootstrap
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (Fsource : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (Fsource v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (Fsource v) p (1, 0)| ≤ Cu ∧
        |fderiv ℝ (Fsource v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), Fsource p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta Fsource θ0 s s)
    {Θ : Set E} (hΘ : IsCompact Θ) (hint : ball θ0 η ⊆ Θ)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η))
    {ΩG : Type*} [MeasurableSpace ΩG] (μG : Measure ΩG) [IsProbabilityMeasure μG]
    (fOld : E → ℝ → ℝ)
    (hcanonOld : ∀ᵐ v ∂Q, ∀ t, fOld v t = deriv (cdf (eta v)) t)
    (F : ΩG → C(E, ℝ)) (hFm : Measurable F)
    (hGP : IsCenteredGaussianProcess (fun s ω ↦ F ω s)
      (msCov (observedLaw Q eta k θ0) fOld θ0) μG)
    (S : ΩG → E) (hSm : Measurable S)
    (hStrict : ∀ᵐ ω ∂μG, ∀ s : E, s ≠ S ω →
      F ω s - sourceCurvature Q eta Fsource θ0 s s / 2 <
        F ω (S ω) - sourceCurvature Q eta Fsource θ0 (S ω) (S ω) / 2)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E)
    (hhatm : ∀ n, Measurable (hat n)) (hhatΘ : ∀ n x, hat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) {x | ∃ θ ∈ Θ,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
        {x | ε < ‖Hn n x - sourceCurvature Q eta Fsource θ0‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0))
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) :
    WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) ∧
      CondWeakConvOuterProb μ
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (μG.map S) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta Fsource θ0
  obtain ⟨_kh, _hkh, _hLaw, _hkAE, _hAll, f, _d, hfm, _hdm, hfB, hcanon,
      _hden, _hnorm, _hdF, hMs, hfc, hV, _hOp, _hCurve, hDM, hD2M, hD2c, hH,
      _hZero, hNeg, hUnique, _hGap⟩ :=
    exists_sourcePopulationC2_callbacks Q eta k Fsource θ0 hB hCu hCt hη
      hIndex hReg hAgree hmed hQ2 hPD hC2
  let DM := fderiv ℝ M
  let D2M := fderiv ℝ DM
  have hD2H : D2M θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hGPf : IsCenteredGaussianProcess (fun s ω ↦ F ω s) (msCov P f θ0) μG :=
    ⟨hGP.isGaussianProcess, hGP.integral_eq_zero, fun s t ↦
      (hGP.covariance_eq s t).trans
        (msCov_eq_of_canonical_versions Q eta k θ0 fOld f hcanonOld hcanon s t)⟩
  have hStrictD : ∀ᵐ ω ∂μG, ∀ s : E, s ≠ S ω →
      F ω s + D2M θ0 s s / 2 < F ω (S ω) + D2M θ0 (S ω) (S ω) / 2 := by
    simpa only [hD2H, neg_apply, neg_div, sub_eq_add_neg] using hStrict
  have hHnD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ P) {x | ε < ‖Hn n x - (-D2M θ0)‖})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [hD2H, neg_neg] using hHn ε hε
  have hSamplingPair :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) ∧
      (∀ (A0 : Type) [MeasurableSpace A0] (ν0 : Measure A0) [IsProbabilityMeasure ν0]
        (X0 : ℕ → A0 → Bool × ℝ × E) (_hXm0 : ∀ i, Measurable (X0 i))
        (_hInd0 : iIndepFun X0 ν0) (_hXLaw0 : ∀ i, ν0.map (X0 i) = P),
        WeakConv (fun _ : ℕ ↦ ν0)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n (fun i ↦ X0 i x) - θ0))
          atTop (μG.map S)) :=
    GaussianEstimatorCompact.weakConv_msVecEstimator_of_isCompact
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun ω ↦ (F ω).continuous) hGPf hSm hStrictD hhatΘ hnear
  have hSampling : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) :=
    hSamplingPair.1
  have hConditional := GaussianBootstrapCompact.condWeakConvOuterProb_msVecBootstrap_of_isCompact
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun ω ↦ (F ω).continuous) hGPf hSm hStrictD
    hat hhatm hhatΘ hnear Hn hHnm hHnD boot hbootm hbootΘ hnearB μ X hXm hlawn
  exact ⟨hSampling, hConditional⟩

end SourceProvidedBootstrap
universe uBootstrapIid

section FullSourceBootstrap

open MeasureTheory ProbabilityTheory MSPrimitive MSPopulation
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual source population C2 derives the callbacks and explicit HMS before
ONE inherited compact-bootstrap constructor. ALL process, law, unit,
trajectory, ALL-radius, sampling and conditional/ANYiid fields are retained.
No desired derivative-family, identification, negative-Hessian or stochastic
limit conclusion is supplied as a model premise. The genuine Theorem1 Hn and
near-max procedure conditions and the canonical ALLt C1 source version remain
explicit. Cattaneo, Jansson and Nagasawa (2020), main p.2210 and supplement MS/Corollary MS,
pp.14--18. -/
theorem exists_sourcePopulationC2_bootstrap
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (J : E → ℝ → ℝ)
    (hIndexGiven : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧
      ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hIndexAgree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hPD : ∀ s : E, s ≠ 0 → 0 < sourceCurvature Q eta F θ0 s s)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η))
    {Θ : Set E} (hΘ : IsCompact Θ) (hint : ball θ0 η ⊆ Θ)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      Measure.pi (fun _ : Fin n => (observedLaw Q eta k θ0)) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (hθhatm : ∀ n, Measurable (θhat n))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0))
      {x | ε < ‖Hn n x - sourceCurvature Q eta F θ0‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0)).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0)) :
    let P := observedLaw Q eta k θ0
    let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
    let H := sourceCurvature Q eta F θ0
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧
      observedLaw Q eta kh θ0 = P ∧
      kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
        Measurable (Function.uncurry f) ∧ Measurable d ∧
        (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
        (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
        (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
        (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
          (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
        (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (F v) (0, -⟪v, θ0⟫) (1, 0)) ∧
        HasMsCondDensity P f ∧
        (∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) ∧
        Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P ∧
        Integrable (fun v ↦ (-(d v * f v (-⟪v, θ0⟫))) • innerRankOne v) Q ∧
        populationCurvature Q f d θ0 = H ∧
        let DM := fderiv ℝ M
        let D2M := fderiv ℝ DM
        (∀ θ ∈ ball θ0 η, HasFDerivAt M (DM θ) θ) ∧
        (∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) ∧
        ContinuousAt D2M θ0 ∧ -D2M θ0 = H ∧ DM θ0 = 0 ∧
        (∀ s : E, s ≠ 0 → D2M θ0 s s < 0) ∧
        (∀ θ, θ ≠ θ0 → M θ < M θ0) ∧
        (∀ Θ : Set E, IsCompact Θ → ∀ δ : ℝ, 0 < δ → ∃ gap : ℝ, 0 < gap ∧
          ∀ θ ∈ Θ, δ ≤ ‖θ - θ0‖ → M θ ≤ M θ0 - gap) ∧
        let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
        let w := GaussianSkeleton.sourceBoundaryWeight f θ0
        let Happ := H
        ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
          IsProbabilityMeasure μ ∧
          ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
            Measurable F ∧ (∀ x, F x 0 = 0) ∧
            F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
            μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s)
              (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
            (∀ (K : Set E), IsCompact K →
              Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
            IsTightMeasureSet {μ.map F} ∧
            (∀ (m : ℕ) (c : Fin m → E),
              μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
                EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
                  (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
            (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
            (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
              ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
              (μ.map F).map (amplitudeProfileDilate a)) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
            (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
            (∀ T : C(E, ℝ) → C(E, ℝ),
              μ.map (T ∘ F) = μ.map (T ∘ WeightedGlobal.weightedGlobalGlue)) ∧
            ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
              F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
            (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
              F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
            IsTightMeasureSet {μ.map S} ∧
            WeakConv (fun n => Measure.pi fun _ : Fin n => P)
              (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
            (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
                atTop (μ.map S)) ∧
            CondWeakConvOuterProb (canonLaw P)
              (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
            (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = P),
              CondWeakConvOuterProb ν
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
            ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
              (hν : IsProbabilityMeasure ν),
              let _ := hν
              ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                  C(Metric.closedBall (0 : E) 1, ℝ),
                Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
                Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
                IsCenteredGaussianProcess (fun s p ↦ U p s)
                  (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
                  (ν.prod (gaussianReal 0 1)) ∧
                μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
                ∀ (r : ℝ) (hr : 0 < r),
                  (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                    WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                  (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                    r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let P := observedLaw Q eta k θ0
  let M := fun θ : E ↦ ∫ z, msCritVec θ z ∂P
  let H := sourceCurvature Q eta F θ0
  obtain ⟨_A, _fJ, _hA, _hAQ, _hfmJ, _hcanonJ, _hzeroJ, _hfBJ, _hdenJ,
      _hposJ, _hcontJ, _hnormJ, hJF⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta J hB
      hIndexGiven hIndexAgree
  have hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B := by
    filter_upwards [hIndexGiven, hJF] with v hv hfield
    have heq : J v = (cdf (eta v) : ℝ → ℝ) := funext hfield.2.1
    rwa [heq] at hv
  obtain ⟨kh, hkh, hLaw, hkAE, hAll, f, d, hfm, hdm, hfB, hcanon,
      hden, hnorm, hdF, hMs, hfc, hV, hOp, hCurve, hDM, hD2M, hD2c, hH,
      hZero, hNeg, hUnique, hGap⟩ :=
    exists_sourcePopulationC2_callbacks Q eta k F θ0 hB hCu hCt hη
      hIndex hReg hAgree hmed hQ2 hPD hC2
  let DM := fderiv ℝ M
  let D2M := fderiv ℝ DM
  have hD2H : D2M θ0 = -H := neg_eq_iff_eq_neg.mp hH
  have hHnD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ P) {x | ε < ‖Hn n x - (-D2M θ0)‖})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [hD2H, neg_neg] using hHn ε hε
  have hOld := GaussianBootstrapCompact.exists_gaussianBootstrap_argmax
    P hMs hfm (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hV
    hΘ hη hint hfc hDM hD2M hD2c hNeg
    (fun θ _ hne ↦ hUnique θ hne) hθhatΘ hnear hθhatm
    Hn hHnm hHnD boot hbootm hbootΘ hnearB
  have hWitness :
        let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
        let w := GaussianSkeleton.sourceBoundaryWeight f θ0
        let Happ := H
        ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
          IsProbabilityMeasure μ ∧
          ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
            Measurable F ∧ (∀ x, F x 0 = 0) ∧
            F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
            μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s)
              (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
            IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
            (∀ (K : Set E), IsCompact K →
              Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
            IsTightMeasureSet {μ.map F} ∧
            (∀ (m : ℕ) (c : Fin m → E),
              μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
                EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
                  (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
            (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
            (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
              ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
              (μ.map F).map (amplitudeProfileDilate a)) ∧
            (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
            (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
            (∀ T : C(E, ℝ) → C(E, ℝ),
              μ.map (T ∘ F) = μ.map (T ∘ WeightedGlobal.weightedGlobalGlue)) ∧
            ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
              F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
            (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
              F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
            IsTightMeasureSet {μ.map S} ∧
            WeakConv (fun n => Measure.pi fun _ : Fin n => P)
              (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
            (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
                atTop (μ.map S)) ∧
            CondWeakConvOuterProb (canonLaw P)
              (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
            (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A)
              [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = P),
              CondWeakConvOuterProb ν
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
            ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
              (hν : IsProbabilityMeasure ν),
              let _ := hν
              ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                  C(Metric.closedBall (0 : E) 1, ℝ),
                Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
                Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
                IsCenteredGaussianProcess (fun s p ↦ U p s)
                  (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
                  (ν.prod (gaussianReal 0 1)) ∧
                μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
                ∀ (r : ℝ) (hr : 0 < r),
                  (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                    WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                  (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                    r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
    rw [hH] at hOld
    exact hOld
  exact ⟨kh, hkh, hLaw, hkAE, hAll, f, d, hfm, hdm, hfB, hcanon, hden, hnorm,
    hdF, hMs, hfc, hV, hOp, hCurve, hDM, hD2M, hD2c, hH,
    hZero, hNeg, hUnique, hGap, hWitness⟩

end FullSourceBootstrap

end EmpiricalProcess.CubeRoot.PopulationC2Bootstrap
