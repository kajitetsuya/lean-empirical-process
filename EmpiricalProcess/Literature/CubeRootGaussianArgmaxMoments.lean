/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.QuadraticArgmaxMoments
import EmpiricalProcess.Literature.CubeRootGaussianArgmax

/-!
# Proper moments of the SAME selected Gaussian argmax

These local consequences concern the covariance and quadratic drift associated with
Cattaneo, Jansson and Nagasawa (2020), main pp. 2211–2212 and supplement pp. 14–18.
The paper's curvature-estimator MSE expansions are distinct from moments of a limit
argmax. A proper compact second moment and true dyadic shells give the constants below.

Every application retains one selected process and maximizer. Generic Happ is a separate
positive-diagonal application form. The canonical ALL-index positive/C1 sufficient source
version is stronger than minimum SF1 or positivity of arbitrary RN representatives.
The Cauchy application retains its SAME actual f,d,H, process and selector. No sample-risk
convergence, original-noise FCLT, full MS/CRA, CMS/HK/AMSE or optimality is inferred.
-/

namespace EmpiricalProcess.CubeRoot.GaussianArgmaxMoments

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGrowth
open EmpiricalProcess.WeightedGaussianLaw EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.ArgmaxMoments
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An actual AE strict maximizer dominates the origin for the SAME quadratic objective.
No uniqueness, origin-zero or moment premise is needed for this comparison. -/
private theorem originCompare_of_strict
    {A : Type*} [MeasurableSpace A] (P : Measure A) (F : A → C(E, ℝ)) (S : A → E)
    (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hStrict : ∀ᵐ x ∂P, ∀ t : E, t ≠ S x →
      F x t - argmaxQuadratic H t < F x (S x) - argmaxQuadratic H (S x)) :
    ∀ᵐ x ∂P, F x 0 ≤ F x (S x) - argmaxQuadratic H (S x) := by
  filter_upwards [hStrict] with x hx
  by_cases hs : S x = 0
  · simpa only [hs, argmaxQuadratic, map_zero, zero_apply, zero_div, sub_zero] using
      (le_refl (F x 0))
  · simpa only [argmaxQuadratic, map_zero, zero_apply, zero_div, sub_zero] using
      (hx 0 (Ne.symm hs)).le

/-- ONE inherited weighted law/selector witness supplies its actual proper unit
moment. Positive diagonal derives ONE common κ and the SAME S has the all-radius cubic
tail, proper second moment and MemLp2. Every old process/unit/trajectory/radius field is
retained. No headline moment, tail, expected supremum, rank or positive-weight premise. -/
theorem exists_weightedGaussianArgmax_moments (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    (Happ : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < Happ s s) :
    ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
      IsProbabilityMeasure μ ∧
      ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
        Measurable F ∧ (∀ x, F x 0 = 0) ∧
        F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
        μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s)
          (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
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
            (∀ (r : ℝ) (hr : 0 < r),
              (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
              (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)) ∧
            let c : ℝ := ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)
            0 ≤ c ∧ ∃ κ : ℝ, 0 < κ ∧
              (∀ s : E, κ * ‖s‖ ^ 2 ≤ argmaxQuadratic Happ s) ∧
              (∀ R : ℝ, 0 < R → μ {x | R ≤ ‖S x‖} ≤
                ENNReal.ofReal (((16 / 7 : ℝ) * c) / (κ ^ 2 * R ^ 3))) ∧
              Integrable (fun x ↦ ‖S x‖ ^ 2) μ ∧ MemLp S 2 μ ∧
              (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 1 + (128 / 7 : ℝ) * c / κ ^ 2 := by
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hInc, hTransfer, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_weightedGaussianArgmax Q hwm hw hW Happ hpd
  let _ := hμ
  obtain ⟨T, ν, hν, hUnit⟩ := hunit
  let _ := hν
  obtain ⟨U, hUm, hU0, hU2, hUG, hTrajectory, hRadius⟩ := hUnit
  let c : ℝ := ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)
  have hc : 0 ≤ c := integral_nonneg (fun p ↦ sq_nonneg _)
  have hMfun (r : ℝ) : (fun x ↦ growthBallNorm r (F x) ^ 2) =
      (fun x ↦ (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2) :=
    funext fun x ↦ congrArg (fun a : ℝ ↦ a ^ 2) (growthBallNorm_eq_iSup_abs r (F x))
  have hI (r : ℝ) (_hr : 0 < r) : Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) μ := by
    rw [hMfun]
    exact hM _ (isCompact_closedBall _ _)
  have hMoment (r : ℝ) (hr : 0 < r) :
      (∫ x, growthBallNorm r (F x) ^ 2 ∂μ) = r * c := by
    rw [hMfun]
    exact (hRadius r hr).2
  have hCompare := originCompare_of_strict μ F S Happ hStrict
  obtain ⟨κ, hκ, hCoerce, hTail, hInt, hLp, hBound⟩ :=
    argmax_tail_and_memLp_of_posDef μ hFm hSm Happ hpd (hInc 0) hCompare hc hI
      (fun r hr ↦ (hMoment r hr).le)
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hInc, hTransfer, S, hSm, hUnique, hStrict, hST,
    T, ν, hν, U, hUm, hU0, hU2, hUG, hTrajectory, hRadius,
    hc, κ, hκ, hCoerce, hTail, hInt, hLp, hBound⟩

/-- The actual canonical source frontend retains SAME f/eta/Q/Pdata, process and
selected S/unit/radius witness. Feature M2 supplies proper W; the strict canonical
ALL-index positive/C1 rational-agreement version remains a sufficient stronger version.
Happ is a separate PD application drift, not curvature identified from density alone.
The new SAME-selector moment outputs add no index/error moment or outcome premise. -/
theorem exists_sourceGaussianArgmax_moments (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧ ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q)
    (Happ : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < Happ s s) :
    ∃ f : E → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E) n) → C(E, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ ∧
          (∀ (K : Set E), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦
                msCov (observedLaw Q eta k θ0) f θ0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
            (μ.map F).map (amplitudeProfileDilate a)) ∧
          (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
          (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
          (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
            F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
          (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
            F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
          IsTightMeasureSet {μ.map S} ∧
          ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
            (hν : IsProbabilityMeasure ν),
            let _ := hν
            ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                C(Metric.closedBall (0 : E) 1, ℝ),
              Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
              Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
              μ = weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
              (∀ (r : ℝ) (hr : 0 < r),
                (μ.map F).map (globalProfileRestriction r) =
                  scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                  r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)) ∧
              let c : ℝ := ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)
              0 ≤ c ∧ ∃ κ : ℝ, 0 < κ ∧
                (∀ s : E, κ * ‖s‖ ^ 2 ≤ argmaxQuadratic Happ s) ∧
                (∀ R : ℝ, 0 < R → μ {x | R ≤ ‖S x‖} ≤
                  ENNReal.ofReal (((16 / 7 : ℝ) * c) / (κ ^ 2 * R ^ 3))) ∧
                Integrable (fun x ↦ ‖S x‖ ^ 2) μ ∧ MemLp S 2 μ ∧
                (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 1 + (128 / 7 : ℝ) * c / κ ^ 2 := by
  obtain ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hInc, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_sourceGaussianArgmax Q eta k θ0 J hB hreg hagree hV2 Happ hpd
  let _ := hμ
  obtain ⟨T, ν, hν, hUnit⟩ := hunit
  let _ := hν
  obtain ⟨U, hUm, hU0, hU2, hTrajectory, hRadius⟩ := hUnit
  let c : ℝ := ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)
  have hc : 0 ≤ c := integral_nonneg (fun p ↦ sq_nonneg _)
  have hMfun (r : ℝ) : (fun x ↦ growthBallNorm r (F x) ^ 2) =
      (fun x ↦ (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2) :=
    funext fun x ↦ congrArg (fun a : ℝ ↦ a ^ 2) (growthBallNorm_eq_iSup_abs r (F x))
  have hI (r : ℝ) (_hr : 0 < r) : Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) μ := by
    rw [hMfun]
    exact hM _ (isCompact_closedBall _ _)
  have hMoment (r : ℝ) (hr : 0 < r) :
      (∫ x, growthBallNorm r (F x) ^ 2 ∂μ) = r * c := by
    rw [hMfun]
    exact (hRadius r hr).2
  have hCompare := originCompare_of_strict μ F S Happ hStrict
  obtain ⟨κ, hκ, hCoerce, hTail, hInt, hLp, hBound⟩ :=
    argmax_tail_and_memLp_of_posDef μ hFm hSm Happ hpd (hInc 0) hCompare hc hI
      (fun r hr ↦ (hMoment r hr).le)
  exact ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hInc, S, hSm, hUnique, hStrict, hST,
    T, ν, hν, U, hUm, hU0, hU2, hTrajectory, hRadius,
    hc, κ, hκ, hCoerce, hTail, hInt, hLp, hBound⟩


section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The SAME actual Cauchy process gives its own proper unit-ball moment and every
positive-scale moment identity. Signed covariance transport and whole laws suffice;
no globally nonnegative density version, hidden unit witness or second process is used. -/
private theorem cauchy_selected_moment_data
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E2 → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hW : Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
      cauchyFeatureLaw) (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGD : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ)
    (hM : ∀ K : Set E2, IsCompact K →
      Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ)
    (S : A → E2) (hSm : Measurable S) (H : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ))
    (hStrict : ∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
      F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
        F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) :
    let c : ℝ := ∫ x, growthBallNorm 1 (F x) ^ 2 ∂μ
    0 ≤ c ∧
      (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
        (μ.map F).map (amplitudeProfileDilate a)) ∧
      (∀ r : ℝ, 0 < r →
        Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) μ ∧
        (∫ x, growthBallNorm r (F x) ^ 2 ∂μ) = r * c) ∧
      (∀ R : ℝ, 0 < R → μ {x | R ≤ ‖S x‖} ≤
        ENNReal.ofReal (((64 * Real.pi ^ 4 / 7) * c) / R ^ 3)) ∧
      Integrable (fun x ↦ ‖S x‖ ^ 2) μ ∧ MemLp S 2 μ ∧
      (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 1 + (512 * Real.pi ^ 4 / 7) * c := by
  let w := GaussianSkeleton.sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm 0
  have hK (s t : E2) : msCov cauchyMsLaw f 0 s t =
      WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w s t :=
    (GaussianLaw.source_covariance_transport_signed cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel 0 hfm hW s t).2
  have hGW : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w) μ :=
    ⟨hGD.isGaussianProcess, hGD.integral_eq_zero, fun s t ↦
      (hGD.covariance_eq s t).trans (hK s t)⟩
  have hSym := weightedProfileLaw_symmetries cauchyFeatureLaw hwm hW hFm hGW
  have hI1 : Integrable (fun x ↦ growthBallNorm 1 (F x) ^ 2) μ := by
    have he : (fun x ↦ growthBallNorm 1 (F x) ^ 2) =
        (fun x ↦ (⨆ b : Metric.closedBall (0 : E2) 1, |F x b.1|) ^ 2) :=
      funext fun x ↦ congrArg (fun a : ℝ ↦ a ^ 2) (growthBallNorm_eq_iSup_abs 1 (F x))
    rw [he]
    exact hM _ (isCompact_closedBall _ _)
  let c : ℝ := ∫ x, growthBallNorm 1 (F x) ^ 2 ∂μ
  have hMom : 0 ≤ c ∧ ∀ r : ℝ, 0 < r →
      Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) μ ∧
      (∫ x, growthBallNorm r (F x) ^ 2 ∂μ) = r * c :=
    proper_compact_second_moments_of_whole_scaling μ hFm hI1 hSym.1
  have hQ (s : E2) : argmaxQuadratic H s = ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    unfold argmaxQuadratic
    rw [hH]
    change (Real.pi ^ 2)⁻¹ * ⟪s, s⟫ / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  have hStrictH : ∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
      F x t - argmaxQuadratic H t < F x (S x) - argmaxQuadratic H (S x) := by
    simpa only [hQ] using hStrict
  have hCompare := originCompare_of_strict μ F S H hStrictH
  let κ : ℝ := (2 * Real.pi ^ 2)⁻¹
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hCoerce (s : E2) : κ * ‖s‖ ^ 2 ≤ argmaxQuadratic H s := by
    rw [hQ]
    apply le_of_eq
    dsimp only [κ]
    ring
  have hκCoeff : (16 / 7 : ℝ) / κ ^ 2 = 64 * Real.pi ^ 4 / 7 := by
    dsimp only [κ]
    field_simp [Real.pi_ne_zero]
    norm_num
  have h0 := ae_origin_zero_of_whole_shift_zero μ hFm (hSym.2.2 0)
  have hTail (R : ℝ) (hR : 0 < R) : μ {x | R ≤ ‖S x‖} ≤
      ENNReal.ofReal (((64 * Real.pi ^ 4 / 7) * c) / R ^ 3) := by
    have h := measure_norm_argmax_ge_le μ hFm H hκ hMom.1 h0 hCompare hCoerce
      (fun r hr ↦ (hMom.2 r hr).1) (fun r hr ↦ (hMom.2 r hr).2.le) hR
    have he : (16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3) =
        ((64 * Real.pi ^ 4 / 7) * c) / R ^ 3 := by
      calc
        (16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3) = ((16 / 7 : ℝ) / κ ^ 2) * c / R ^ 3 := by
          ring
        _ = _ := by rw [hκCoeff]
    exact h.trans_eq (congrArg ENNReal.ofReal he)
  have hC : 0 ≤ (64 * Real.pi ^ 4 / 7) * c := mul_nonneg (by positivity) hMom.1
  obtain ⟨hInt, hLp, hBound⟩ := memLp_two_of_cubic_norm_tail μ hSm hC hTail
  refine ⟨hMom.1, hSym.1, hMom.2, hTail, hInt, hLp, ?_⟩
  calc
    (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 1 + 8 * ((64 * Real.pi ^ 4 / 7) * c) := hBound
    _ = 1 + (512 * Real.pi ^ 4 / 7) * c := by ring

/-- ONE actual Cauchy argmax constructor supplies THAT f,d,H=I/pi², μ,F,S and all
old joint Gaussian calibration fields. Actual whole scaling laws and proper compact
observables derive c=E M₁² and every radius moment for THAT process; no hidden unit or
second law is borrowed. The cubic tail coefficient is 64pi⁴/7 and the square bound is
1+(512pi⁴/7)c for the actual norm-square drift. This is a local limit-law consequence,
not a sample-risk convergence or curvature-estimator MSE theorem. -/
theorem exists_cauchyGaussianArgmax_moments :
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
            (let c : ℝ := ∫ x, WeightedGrowth.growthBallNorm 1 (F x) ^ 2 ∂μ
             0 ≤ c ∧
             (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
               (μ.map F).map (amplitudeProfileDilate a)) ∧
             (∀ r : ℝ, 0 < r →
               Integrable (fun x ↦ WeightedGrowth.growthBallNorm r (F x) ^ 2) μ ∧
               (∫ x, WeightedGrowth.growthBallNorm r (F x) ^ 2 ∂μ) = r * c) ∧
             (∀ R : ℝ, 0 < R → μ {x | R ≤ ‖S x‖} ≤
               ENNReal.ofReal (((64 * Real.pi ^ 4 / 7) * c) / R ^ 3)) ∧
             Integrable (fun x ↦ ‖S x‖ ^ 2) μ ∧ MemLp S 2 μ ∧
             (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 1 + (512 * Real.pi ^ 4 / 7) * c) ∧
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
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST, hJoint⟩ :=
    GaussianArgmax.exists_cauchyGaussianArgmax
  let _ := hμ
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  have hActualH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := hH
  have hNewMom := cauchy_selected_moment_data μ f hfm hW F hFm hGD hM S hSm H hActualH hStrict
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST, hNewMom, hJoint⟩

end CauchyClient
end EmpiricalProcess.CubeRoot.GaussianArgmaxMoments
