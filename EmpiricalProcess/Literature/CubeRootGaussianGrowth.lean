/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianGrowth
import EmpiricalProcess.Literature.CubeRootGaussianGlobal
import EmpiricalProcess.Literature.CubeRootMaxScoreMulti
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveExample
import Mathlib.Topology.Order.Compact

/-!
# Actual-source Gaussian growth and positive-curvature attainment

The growth and coercivity arguments are local derivations for the noise/drift in Cattaneo,
Jansson and Nagasawa (2020), main p.2212 and Corollary MS, supplement pp.14–15. Positive
curvature belongs to the quadratic application, not to the minimal Gaussian construction.
The conditional-CDF adapter retains the actual index law and SAME canonical density. Its
strict canonical ALL-index positivity/C1 assumptions are a sufficient stronger version,
not minimum SF1 or a consequence of a merely positive RN representative.
Attainment does not assert uniqueness, a measurable maximizer, localization, the original
noise FCLT, the full MS/CRA implication, or CMS/HK/AMSE/optimality conclusions.
-/

namespace EmpiricalProcess.CubeRoot.GaussianGrowth

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGrowth
open scoped ENNReal NNReal RealInnerProductSpace

section DeterministicAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A subquadratic path plus an actual continuous bilinear form with positive diagonal
is coercive downward. The public finite-dimensional coercivity bound includes dimension
zero; no nonempty unit sphere or nontriviality assumption is added. -/
theorem quadraticDrift_atBot_of_subquadratic (f : E → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) :
    Tendsto (fun s : E ↦ f s - H s s / 2) (cocompact E) atBot := by
  obtain ⟨κ, hκ, hH⟩ := exists_coercive_of_posDef H hpd
  obtain ⟨R, hR, hg⟩ := hf (κ / 2) (half_pos hκ)
  apply tendsto_atBot.2
  intro b
  have hn : Tendsto (norm : E → ℝ) (cocompact E) atTop :=
    tendsto_norm_cocompact_atTop
  filter_upwards [hn.eventually_ge_atTop (max R (max 1 (-2 * b / κ)))] with s hs
  have hsR : R ≤ ‖s‖ := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsB : -2 * b / κ ≤ ‖s‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hprod : -2 * b ≤ ‖s‖ * κ := (div_le_iff₀ hκ).1 hsB
  have hsq : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hκ.le
  have hbound := (le_abs_self (f s)).trans (hg s hsR)
  have hcurv := hH s
  nlinarith

/-- Continuous positive-curvature drift actually attains its global maximum. This is an
existence statement for each path, not uniqueness or a measurable argmax selection. -/
theorem exists_max_quadraticDrift (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) :
    ∃ s : E, ∀ t : E, f t - H t t / 2 ≤ f s - H s s / 2 := by
  have hc : Continuous (fun s : E ↦ f s - H s s / 2) := by fun_prop
  exact hc.exists_forall_ge (quadraticDrift_atBot_of_subquadratic f hf H hpd)

end DeterministicAttainment

section ActualSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual/rational conditional-index-CDF frontend first selects SAME canonical f,
then the NEW minimal-weight growth constructor derives the growth representative under
ONE actual process law. Feature M2 supplies proper boundary-weight first norm. The actual
observed-data law is distinct from the process law; no unrelated unit witness is borrowed.
Strict canonical positivity/C1 at ALL indices is a sufficient stronger source version,
not an implication asserted from minimum SF1 or a positive RN representative. -/
theorem exists_sourceGaussianGrowth (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧ ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q) :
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
          (∀ (m : ℕ) (c : Fin m → E),
            μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
              EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
                (Matrix.of fun i j ↦ msCov (observedLaw Q eta k θ0) f θ0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
          ∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2 := by
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hproper, hJ⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta J hB hreg hagree
  have hc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t := by
    have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
    exact hAAE.mono fun v hv t ↦ hcanon v hv t
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  have hW := GaussianSkeleton.integrable_sourceBoundaryWeight Q hfm hfB hV2 θ0
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub, hunit⟩ :=
    exists_weightedGaussianGrowth Q hwm hw hW
  have hK : WeightedGaussian.gaussianWeightedCov Q w =
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) := by
    funext s t
    exact (GaussianGlobal.source_global_covariance_transport Q eta k θ0 hfm
      (fun v t ↦ (hfB v t).1) hW s t).2.symm
  have hData : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦ (hG.covariance_eq s t).trans
      (congrFun (congrFun hK s) t)⟩
  refine ⟨f, hfm, hfB, hc, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hData, hM, hT, ?_, hAff, hSub⟩
  intro m points
  exact (hFD m points).trans (congrArg (fun K : E → E → ℝ ↦ multivariateGaussian 0
    (Matrix.of fun i j ↦ K (points i) (points j))) hK)

end ActualSource

section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The SAME actual canonical f and error slope d determine the proper positive boundary
operator H=I/pi². The NEW growth constructor supplies the process, without an old Cauchy
GP/argmax/sampling-limit oracle. Every repaired path has affine growth and its drift
G(s)-norm(s)^2/(2pi²) is coercive downward and actually attains a maximum. No index/error
moment, unique maximizer or measurable selector is assumed or inferred.
Cattaneo, Jansson and Nagasawa (2020), main p.2212 and supplement pp.14–15. -/
theorem exists_cauchyGaussianGrowth_attainment :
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
              multivariateGaussian 0 (Matrix.of fun i j ↦
                msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          ∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
  obtain ⟨f, d, hrm, hfm, hdm, hL, hden, hcanon, hdcanon, hMs, hSigned, hfB,
    hfpos, hmB, hm0, hDeriv, hCont, hLip, hM6, hOp, hH, hPD, hresponse⟩ :=
    exists_cauchy_positive_boundary_operator
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  let w := GaussianSkeleton.sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm 0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  obtain ⟨hW, hc, hR, hm, hdiag, hcross⟩ :=
    GaussianSkeleton.cauchy_weighted_calibration hfm (fun v t ↦ (hfB v t).1) hcanon
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub, hunit⟩ :=
    exists_weightedGaussianGrowth cauchyFeatureLaw hwm hw hW
  have hKC (s t : E2) : WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w s t =
      CauchySampling.cauchyGaussianCov s t :=
    (GaussianGlobal.source_global_covariance_transport cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel 0 hfm (fun v t ↦ (hfB v t).1) hW s t).2.symm.trans
      (CauchySampling.msCov_cauchy hfm hcanon s t)
  have hGC : IsCenteredGaussianProcess (fun s x ↦ F x s)
      CauchySampling.cauchyGaussianCov μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦ (hG.covariance_eq s t).trans
      (hKC s t)⟩
  have hGD : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ :=
    ⟨hGC.isGaussianProcess, hGC.integral_eq_zero, fun s t ↦ (hGC.covariance_eq s t).trans
      (CauchySampling.msCov_cauchy hfm hcanon s t).symm⟩
  have hHE : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := hH
  have hHs (s : E2) : H s s = (Real.pi ^ 2)⁻¹ * ‖s‖ ^ 2 := by
    rw [hHE]
    change (Real.pi ^ 2)⁻¹ * ⟪s, s⟫ = _
    rw [real_inner_self_eq_norm_sq]
  have hDrift (s : E2) : H s s / 2 = ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hHs]
    field_simp [Real.pi_ne_zero]
  refine ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, ?_, hAff, ?_, ?_⟩
  · intro m points
    have hK : WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w =
        (fun s t ↦ msCov cauchyMsLaw f 0 s t) := by
      funext s t
      exact (hKC s t).trans (CauchySampling.msCov_cauchy hfm hcanon s t).symm
    exact (hFD m points).trans (congrArg (fun K : E2 → E2 → ℝ ↦ multivariateGaussian 0
      (Matrix.of fun i j ↦ K (points i) (points j))) hK)
  · intro x
    simpa only [hDrift] using quadraticDrift_atBot_of_subquadratic (F x) (hSub x) H hPD
  · intro x
    simpa only [hDrift] using exists_max_quadraticDrift (F x) (hSub x) H hPD

end CauchyClient
end EmpiricalProcess.CubeRoot.GaussianGrowth
