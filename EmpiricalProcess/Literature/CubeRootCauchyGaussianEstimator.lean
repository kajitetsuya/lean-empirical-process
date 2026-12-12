/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianEstimator

/-!
# The original Cauchy sampler and its retained Gaussian argmax law

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (9), p.2210,
Section 4.1, pp.2211–2212, and supplement Corollary MS, pp.14–17.
One actual Gaussian argmax witness and one measurable finite-row sample procedure
supply the conclusion. An auxiliary bounded conditional-density version is proved
equal to the retained canonical density on one full-feature ALL-t event.
The original score and estimator are not replaced. ANY measurable iid sample space
inherits the same limit by expectation inequalities and squeezing. The positive-probability
n=1 witness excludes an oracle/constant estimator. No estimator-risk, curvature MSE/AMSE,
bootstrap conclusion or minimum-source MS closure follows.
-/

namespace EmpiricalProcess.CubeRoot.GaussianEstimator

universe uCauchyIid

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.CubeRoot.CauchySampling
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- An internal bridge for a retained Cauchy Gaussian witness and the original
finite-row near maximizer. Only the outer constructor supplies these witness fields.
Actual population derivatives and an auxiliary bounded density are derived here. -/
private theorem weakConv_retainedCauchySample
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E2 → ℝ → ℝ) (_hfm : Measurable (Function.uncurry f))
    (hcanon : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (H : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ))
    (hPD : ∀ s : E2, s ≠ 0 → 0 < H s s)
    (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGD : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw f 0) μ)
    (S : A → E2) (hSm : Measurable S)
    (hStrict : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
        F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2))
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop (μ.map S) := by
  obtain ⟨g, dg, _, hgm, _, _, _, hgcanon, _, hd, _, hgB, _, _, _, _, hgc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hfg : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = g v t := by
    filter_upwards [hcanon, hgcanon] with v hf hg t
    exact (hf t).trans (hg t).symm
  have hproj : Measurable (fun z : Bool × ℝ × E2 ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hfgMap : ∀ᵐ v ∂cauchyMsLaw.map
      (fun z : Bool × ℝ × E2 ↦ z.2.2), ∀ t, f v t = g v t := by
    simpa only [cauchyMsLaw, observedLaw_feature_map] using hfg
  have hfgData := ae_of_ae_map hproj.aemeasurable hfgMap
  have hCov (s t : E2) : msCov cauchyMsLaw f 0 s t = msCov cauchyMsLaw g 0 s t := by
    apply integral_congr_ae
    filter_upwards [hfgData] with z hz
    rw [hz]
  have hGG : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw g 0) μ :=
    ⟨hGD.isGaussianProcess, hGD.integral_eq_zero, fun s t ↦
      (hGD.covariance_eq s t).trans (hCov s t)⟩
  have hx : Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hDActual : -D2M 0 = H := by
    rw [hD0, hH]
    simp only [neg_neg]
  have hDiag (s : E2) : D2M 0 s s = -(H s s) := by
    have he := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ ↦ L s s) hDActual
    simp only [neg_apply] at he
    exact neg_eq_iff_eq_neg.mp he
  have hpd (s : E2) (hs : s ≠ 0) : D2M 0 s s < 0 := by
    rw [hDiag]
    exact neg_lt_zero.mpr (hPD s hs)
  have hq (s : E2) : D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hDiag, hH]
    change -((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  have hsl : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s + D2M 0 s s / 2 < F x (S x) + D2M 0 (S x) (S x) / 2 := by
    filter_upwards [hStrict] with x hx s hs
    simpa only [hq, sub_eq_add_neg, neg_div] using hx s hs
  have hfc : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    simpa only [cauchyMsLaw] using ae_of_ae_map hproj.aemeasurable hgc
  simpa only [sub_zero] using weakConv_msVecEstimator_argmax cauchyMsLaw hd hgm
    (fun v t ↦ (hgB v t).1) (fun v t ↦ (le_abs_self _).trans (hgB v t).2) hx
    (isCompact_closedBall (0 : E2) 1) (convex_closedBall 0 1)
    (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall hfc
    (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
    (fun b _ hb ↦ hUnique b hb)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGG hSm hsl hΘ (tendsto_near_cauchySample hat hmax)


/-- ONE Gaussian-argmax call and ONE actual measurable sample selector. The original
finite-row statistic converges to THAT retained S law; all prior f,d,H,process and
correlated joint calibration fields remain. The density-only auxiliary certificate
is obtained inside weakConv_retainedCauchySample, not a new process or selector.
No original-estimator risk or curvature-estimator MSE/AMSE consequence is asserted.
CJN (2020), Theorem 1, display (9), p.2210; supplement Corollary MS, pp.14–17. -/
theorem exists_cauchyGaussianEstimator :
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
      H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
      Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
        cauchyFeatureLaw ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
          (∀ (K : Set E2), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E2), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          (∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
          (μ.map F).map (spatialProfileDilate 4) =
            (μ.map F).map (amplitudeProfileDilate 4) ∧
          (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
          (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
          IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            IsTightMeasureSet {μ.map S} ∧
          ∃ hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hat n)) ∧
            (∀ n x, hat n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hat 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hat 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
          let q := (1 / 4 : ℝ) • msVecBasis 0
          let t := (2 : ℝ) • msVecBasis 0
          let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
          let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
            cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
            Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
          (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
            cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
            Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) := by
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hJoint⟩ := GaussianArgmax.exists_cauchyGaussianArgmax
  let _ := hμ
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  obtain ⟨hat, hhatm, hhatΘ, hhatmax⟩ := exists_measurable_cauchySample
  have hWeak := weakConv_retainedCauchySample μ f hfm hcanon H hH hPD F hFm hGD
    S hSm hStrict hat hhatΘ hhatmax
  have hNonconstant := cauchySample_nonconstant_canon hat hhatmax
  have hAny (A : Type uCauchyIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : ℕ → A → Bool × ℝ × E2) (hXm : ∀ i, Measurable (X i))
      (hInd : iIndepFun X ν) (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n (fun i ↦ X i x)) atTop (μ.map S) :=
    weakConv_iid_prefix ν cauchyMsLaw X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) hWeak
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hat, hhatm, hhatΘ, hhatmax, hWeak, hAny, hNonconstant, hJoint⟩


end EmpiricalProcess.CubeRoot.GaussianEstimator
