/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.StationaryIncrementArgmax
import EmpiricalProcess.Literature.CubeRootGaussianLaw

/-!
# Unique measurable argmax of the SAME weighted Gaussian noise

The tilt/Rademacher/Fubini argument is a local derivation for the noise and quadratic
application drift associated with Cattaneo, Jansson and Nagasawa (2020), main p.2212 and
supplement pp.14–15. Positive diagonal of a supplied application form Happ is a separate
condition, not an assertion that canonical index density identifies a population Hessian.
The source's strict canonical ALL-index positive/C1 sufficient version remains explicit.
The Cauchy application retains its SAME returned actual f,d,H,process probability and F.
No original-noise FCLT, estimator limit, full MS/CRA, CMS/HK/AMSE/optimality or selector
moment is inferred. The conclusions concern AE strict argmax, not every exceptional path.
-/

namespace EmpiricalProcess.CubeRoot.GaussianArgmax

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- ONE actual weighted Gaussian law supplies the SAME selected process and actual unit
witness/trajectory/radius outputs. Subquadratic growth and ALL-h increment laws are derived
constructor outputs; the NEW abstract route yields AE uniqueness and an actual measurable
strict maximizer. Happ is an explicit PD application input, not manufactured curvature.
No supplied argmax, selector, rank, positive weight, expected supremum or extra moment. -/
theorem exists_weightedGaussianArgmax (Q : Measure E) {w : E → ℝ}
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
            ∀ (r : ℝ) (hr : 0 < r),
              (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
              (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, hunit⟩ :=
    WeightedGaussianLaw.exists_weightedGaussianLaw Q hwm hw hW
  let _ := hμ
  obtain ⟨S, hSm, hUnique, hStrict, hST⟩ :=
    exists_measurable_strict_argmax_of_wholeIncrements μ (F := F) hFm
      (ae_of_all _ hSub) Happ hpd hI
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hunit⟩

/-- The source frontend retains SAME canonical f/actual eta/Q/observed law and selected
process/unit/radius witness, then proves AE strict argmax for a PD APPLICATION Happ.
Happ is not identified as a data Hessian from index density or properW alone. The strict
canonical ALL-index positive/C1 plus rational agreement is a sufficient stronger source
version, not minimum SF1 or positive RN representatives. FEATURE M2 derives properW;
no index/error moment, hidden noise rank or new outcome premise is added. -/
theorem exists_sourceGaussianArgmax (Q : Measure E) [IsProbabilityMeasure Q]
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
              ∀ (r : ℝ) (hr : 0 < r),
                (μ.map F).map (globalProfileRestriction r) =
                  scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                  r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  obtain ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, hunit⟩ :=
    GaussianLaw.exists_sourceGaussianLaw Q eta k θ0 J hB hreg hagree hV2
  let _ := hμ
  obtain ⟨S, hSm, hUnique, hStrict, hST⟩ :=
    exists_measurable_strict_argmax_of_wholeIncrements μ (F := F) hFm
      (ae_of_all _ hSub) Happ hpd hI
  exact ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST, hunit⟩

section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem cauchy_selected_allIncrements_subquadratic
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E2 → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hW : Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
      cauchyFeatureLaw) (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGD : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ)
    (hAff : ∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) :
    (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
    (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) := by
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
  refine ⟨(weightedProfileLaw_symmetries cauchyFeatureLaw hwm hW hFm hGW).2.2, ?_⟩
  intro x
  obtain ⟨C, hC, hb⟩ := hAff x
  exact WeightedGrowth.subquadratic_of_affine_bound (F x) hC hb

private theorem cauchy_selected_measurable_argmax
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hSub : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2)
    (H : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hpd : ∀ s : E2, s ≠ 0 → 0 < H s s)
    (hH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ))
    (hI : ∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) :
    ∃ S : A → E2, Measurable S ∧
      (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
        F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
          F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
      (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
        F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
          F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
      IsTightMeasureSet {μ.map S} := by
  obtain ⟨S, hSm, hU, hStrict, hT⟩ :=
    exists_measurable_strict_argmax_of_wholeIncrements μ (F := F) hFm
      (ae_of_all _ hSub) H hpd hI
  have hQ (s : E2) : argmaxQuadratic H s = ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    unfold argmaxQuadratic
    rw [hH]
    change (Real.pi ^ 2)⁻¹ * ⟪s, s⟫ / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  refine ⟨S, hSm, ?_, ?_, hT⟩
  · simpa only [hQ] using hU
  · simpa only [hQ] using hStrict

/-- The SAME actual Cauchy f,d,H,process probability and continuous F are obtained ONCE.
All-h increment laws and uniform subquadratic growth are derived from that witness's
properW/actual GP and affine bound via public utilities, not assumed from its I_e0 test.
AE unique attainment and a measurable STRICT maximizer belong to the ACTUAL retained
H=I/pi2 drift F(s)-norm(s)^2/(2pi2). All previous Gaussian/source/growth/attainment and
joint calibration fields are kept. No second witness, hidden globally nonnegative f/unit
assumption, selector moment, old strict-argmax oracle or sampling limit is an input.
CJN (2020), main p.2212 and supplement pp.14–15; uniqueness is a local derivation. -/
theorem exists_cauchyGaussianArgmax :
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
    hA4, hN4, hI0, hGN, hGI, hJoint⟩ := GaussianLaw.exists_cauchyGaussianLaw
  let _ := hμ
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  have hActualH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := hH
  have hActualPD : ∀ s : E2, s ≠ 0 → 0 < H s s := hPD
  obtain ⟨hAllI, hSub⟩ :=
    cauchy_selected_allIncrements_subquadratic μ f hfm hW F hFm hGD hAff
  obtain ⟨S, hSm, hUnique, hStrict, hST⟩ :=
    cauchy_selected_measurable_argmax μ F hFm hSub H hActualPD hActualH hAllI
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST, hJoint⟩

end CauchyClient
end EmpiricalProcess.CubeRoot.GaussianArgmax
