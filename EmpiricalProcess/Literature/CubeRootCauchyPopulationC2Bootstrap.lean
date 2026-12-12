/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPopulationC2Bootstrap
import EmpiricalProcess.Literature.CubeRootCauchyGaussianBootstrapCompact
import EmpiricalProcess.Literature.CubeRootMaxScorePopulationExample

/-!
# Actual Cauchy population C2 and the retained compact bootstrap witness

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, displays (9)--(10), main
p.2210, maximum score on pp.2211--2212 and supplement MS, pp.14--18.
The actual Cauchy population is smooth; its local C2 property feeds the source
adapter. One inherited process/selector/sampler tuple supplies the original
disconnected-set procedures, while sampling and conditional limits are proved
through that adapter. Source-selected density and slope versions are retained
separately and related to the inherited versions almost everywhere.

The canonical conditional-CDF qualification is explicit. This actual-model
client does not assert the unrestricted source theorem or curvature risk.
-/

namespace EmpiricalProcess.CubeRoot.CauchyPopulationC2Bootstrap

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive MSPopulation
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

private theorem c2_cauchy_cdf (t : ℝ) :
    cdf (cauchyMeasure 0 1) t = 1 / 2 + Real.arctan t / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfm : AEMeasurable (cauchyPDF 0 1) (volume.restrict (Iic t)) :=
    (measurable_cauchyPDF 0 1).aemeasurable
  have hft : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Iic t → cauchyPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top
  rw [withDensity_real_apply_eq_integral (μ := volume) (f := cauchyPDF 0 1)
    (s := Iic t) hfm hft measurableSet_Iic.nullMeasurableSet]
  have he : ∀ x : ℝ, (cauchyPDF 0 1 x).toReal = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 (by norm_num) x).le]
    simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem c2_cauchy_deriv (t : ℝ) :
    HasDerivAt (cdf (cauchyMeasure 0 1)) (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) t := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext c2_cauchy_cdf
  rw [he]
  simpa only [div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_arctan' t).div_const Real.pi).const_add (1 / 2 : ℝ)

private theorem c2_cauchy_contDiff : ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext c2_cauchy_cdf
  rw [he]
  exact contDiff_const.add (Real.contDiff_arctan.div_const Real.pi)

private theorem c2_cauchy_density_bound (t : ℝ) :
    0 < Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ∧ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ≤ Real.pi⁻¹ := by
  constructor
  · positivity
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
    exact le_mul_of_one_le_right (inv_nonneg.mpr Real.pi_pos.le)
      (by nlinarith [sq_nonneg t])

private theorem c2_cauchy_index_inputs :
    ∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cdf (cauchyIndexKernel v)) ∧
      ∀ t, 0 < deriv (cdf (cauchyIndexKernel v)) t ∧
        deriv (cdf (cauchyIndexKernel v)) t ≤ Real.pi⁻¹ := by
  apply ae_of_all
  intro v
  change ContDiff ℝ 1 (cdf (cauchyMeasure 0 1)) ∧ _
  refine ⟨c2_cauchy_contDiff, fun t ↦ ?_⟩
  change 0 < deriv (cdf (cauchyMeasure 0 1)) t ∧
    deriv (cdf (cauchyMeasure 0 1)) t ≤ Real.pi⁻¹
  rw [(c2_cauchy_deriv t).deriv]
  exact c2_cauchy_density_bound t

private theorem c2_cauchy_error_derivatives (v : E2) :
    ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) ∧
      ∀ p : ℝ × ℝ,
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (1, 0) =
          Real.pi⁻¹ * (1 + p.1 ^ 2)⁻¹ ∧
        fderiv ℝ (errorCDF cauchyErrorKernel v) p (0, 1) = 0 := by
  have he : errorCDF cauchyErrorKernel v =
      fun p : ℝ × ℝ ↦ cdf (cauchyMeasure 0 1) p.1 := by funext p; rfl
  have hc : ContDiff ℝ 1 (errorCDF cauchyErrorKernel v) := by
    rw [he]
    exact c2_cauchy_contDiff.comp contDiff_fst
  refine ⟨hc, ?_⟩
  rintro ⟨u, t⟩
  let D := fderiv ℝ (errorCDF cauchyErrorKernel v) (u, t)
  have hD : HasFDerivAt (errorCDF cauchyErrorKernel v) D (u, t) :=
    ((hc.differentiable (by norm_num)) (u, t)).hasFDerivAt
  have hU : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t))
      (D (1, 0)) u := by
    simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t)))
  have hUeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (x, t)) =
      cdf (cauchyMeasure 0 1) := by funext x; rfl
  rw [hUeq] at hU
  have hT : HasDerivAt (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x))
      (D (0, 1)) t := by
    simpa only [Function.comp_def] using!
      (hD.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)))
  have hTeq : (fun x : ℝ ↦ errorCDF cauchyErrorKernel v (u, x)) =
      fun _ : ℝ ↦ cdf (cauchyMeasure 0 1) u := by funext x; rfl
  rw [hTeq] at hT
  exact ⟨hU.unique (c2_cauchy_deriv u), hT.unique (hasDerivAt_const t _)⟩

private theorem c2_cauchy_source_field (v : E2) :
    cauchyPopulationCDF v = errorCDF cauchyErrorKernel v := by
  rfl

private theorem c2_cauchy_source_inputs :
    (∀ᵐ v ∂cauchyFeatureLaw, ContDiff ℝ 1 (cauchyPopulationCDF v) ∧
      ∀ p : ℝ × ℝ,
        |fderiv ℝ (cauchyPopulationCDF v) p (1, 0)| ≤ Real.pi⁻¹ ∧
          |fderiv ℝ (cauchyPopulationCDF v) p (0, 1)| ≤ 0) ∧
    (∀ q : ℚ, ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      cauchyPopulationCDF p.1 (q, p.2) = cdf (cauchyErrorKernel p) q) := by
  constructor
  · apply ae_of_all
    intro v
    rw [c2_cauchy_source_field v]
    refine ⟨(c2_cauchy_error_derivatives v).1, fun p ↦ ?_⟩
    rw [((c2_cauchy_error_derivatives v).2 p).1,
      ((c2_cauchy_error_derivatives v).2 p).2]
    constructor
    · rw [abs_of_pos (c2_cauchy_density_bound p.1).1]
      exact (c2_cauchy_density_bound p.1).2
    · exact le_of_eq (abs_zero : |(0 : ℝ)| = 0)
  · intro q
    exact ae_of_all _ fun p ↦ congrFun (c2_cauchy_source_field p.1) ((q : ℝ), p.2)

private theorem c2_cauchy_median :
    ∀ᵐ p ∂(cauchyFeatureLaw ⊗ₘ cauchyIndexKernel),
      (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Iic 0) ∧
        (1 / 2 : ℝ≥0∞) ≤ cauchyErrorKernel p (Ici 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  have hz : μ {(0 : ℝ)} = 0 := by
    rw [show μ = volume.withDensity (cauchyPDF 0 1) from
      cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have h0 : cdf μ 0 = 1 / 2 := by
    simpa only [μ, Real.arctan_zero, zero_div, add_zero] using c2_cauchy_cdf 0
  have hi : μ.real (Iic 0) = 1 / 2 := (cdf_eq_real μ 0).symm.trans h0
  have ho : μ.real (Iio 0) = 1 / 2 := by
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic' hz)]
    exact hi
  have hsum := probReal_add_probReal_compl (μ := μ) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio] at hsum
  have hc : μ.real (Ici 0) = 1 / 2 := by linarith
  have hIic : μ (Iic 0) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← hi]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hIci : μ (Ici 0) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← hc]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  apply ae_of_all
  intro p
  change (1 / 2 : ℝ≥0∞) ≤ μ (Iic 0) ∧ (1 / 2 : ℝ≥0∞) ≤ μ (Ici 0)
  rw [hIic, hIci, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem c2_cauchy_feature_M2 :
    Integrable (fun v : E2 ↦ ‖v‖ ^ 2) cauchyFeatureLaw := by
  have hn : ∀ᵐ v ∂cauchyFeatureLaw, ‖v‖ = 1 := by
    rw [ae_iff]
    have hd : ∀ j : Fin 2, Measure.dirac (msVecBasis j) {v : E2 | ‖v‖ ≠ 1} = 0 := by
      intro j
      rw [Measure.dirac_apply]
      simp [Set.indicator]
    simp only [cauchyFeatureLaw, unifLaw, Measure.smul_apply, Measure.coe_finsetSum,
      Finset.sum_apply, hd, Finset.sum_const_zero, smul_zero]
  exact (integrable_const (1 : ℝ)).congr (hn.mono fun v hv ↦ by
    change (1 : ℝ) = ‖v‖ ^ 2
    rw [hv, one_pow])

private theorem c2_cauchy_source_PD (s : E2) (hs : s ≠ 0) :
    0 < sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF 0 s s := by
  rw [sourceCurvature_cauchy]
  change 0 < (Real.pi ^ 2)⁻¹ * ⟪s, s⟫
  exact mul_pos (inv_pos.mpr (pow_pos Real.pi_pos 2)) (real_inner_self_pos.mpr hs)

private theorem c2_cauchy_source_quad (s : E2) :
    sourceCurvature cauchyFeatureLaw cauchyIndexKernel cauchyPopulationCDF 0 s s / 2 =
      ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
  rw [sourceCurvature_cauchy]
  change ((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
  rw [real_inner_self_eq_norm_sq]
  field_simp [Real.pi_ne_zero]

private theorem c2_cauchy_population_C2 :
    ContDiffOn ℝ 2 (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) (ball 0 1) :=
  (contDiff_population_cauchy.of_le (by simp)).contDiffOn

open EmpiricalProcess.CubeRoot.CauchyBootstrapCompact

universe uCauchyPopulationC2Iid

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive MSPopulation
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.CubeRoot.CauchyEstimatorCompact
open EmpiricalProcess.CubeRoot.CauchySampling
open EmpiricalProcess.CubeRoot.PopulationC2Bootstrap
open scoped ENNReal NNReal RealInnerProductSpace

/-- ONE retained actual Cauchy tuple feeds the source-population local-C2
adapter and SAME provided bootstrap engine. Inherited f/d/H/process/selector,
sampler/bootstrap/Hn, law, trajectory, radius, calibration and nonconstancy
fields remain. Sampling and conditional limits for THIS actual procedure are
proved through the source adapter; old limit fields are not their proof inputs.
The actual population C-infinity supplies MS(iv), not index-CDF C1 alone.
Cattaneo, Jansson and Nagasawa (2020), Theorem1, main p.2210 and supplement MS, pp.14--18. -/
theorem exists_cauchyPopulationC2_bootstrap :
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
          ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hatOld n)) ∧
            (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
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
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
          IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
          ¬Convex ℝ disconnectedTheta ∧
          ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
            hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
            (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
            (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
              tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto
              (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ∃ θ ∈ disconnectedTheta,
                  (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                    ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
             0 < (canonLaw cauchyMsLaw)
               {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
            (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
              hatNew 1 (fun i ↦ ω i) = c) ∧
            let Hn := cauchyFiniteKernelHessian hatNew
            (∀ n, Measurable (Hn n)) ∧
            (∀ x : Fin 0 → ZMS, Hn 0 x = 0) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
              (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x) H‖})
              atTop (𝓝 0)) ∧
            ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
              (∀ n, Measurable (Function.uncurry (boot n))) ∧
              (∀ n x w, boot n x w ∈ disconnectedTheta) ∧
              (∀ n x w, ∀ θ ∈ disconnectedTheta,
                disconnectedTiltReshape hatNew Hn n x w θ ≤
                  disconnectedTiltReshape hatNew Hn n x w (boot n x w) + ermBootTol n) ∧
              (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
                {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈ disconnectedTheta,
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1)
                    (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1) θ})
                atTop (𝓝 0)) ∧
              CondWeakConvOuterProb (canonLaw cauchyMsLaw)
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) ∧
              (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
                (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                CondWeakConvOuterProb ν
                  (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                    (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω))))
                  atTop (μ.map S)) ∧
              (∀ (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0),
                (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0) ∧
              let M := fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw
              let DM := fderiv ℝ M
              let D2M := fderiv ℝ DM
              (∀ b ∈ ball (0 : E2) 1, HasFDerivAt M (DM b) b) ∧
              (∀ b ∈ ball (0 : E2) 1, HasFDerivAt DM (D2M b) b) ∧
              ContinuousAt D2M 0 ∧ -D2M 0 = H ∧ DM 0 = 0 ∧
              (∀ s : E2, s ≠ 0 → D2M 0 s s < 0) ∧
              (∀ b : E2, b ≠ 0 → M b < M 0) ∧
              ∃ (fSource : E2 → ℝ → ℝ) (dSource : E2 → ℝ),
                Measurable (Function.uncurry fSource) ∧ Measurable dSource ∧
                (∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
                  fSource v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, dSource v =
                  2 * fderiv ℝ (cauchyPopulationCDF v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = fSource v t) ∧
                (∀ᵐ v ∂cauchyFeatureLaw, d v = dSource v) ∧
                populationCurvature cauchyFeatureLaw fSource dSource (0 : E2) = H
 := by
  have hOld :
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
              ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
                (∀ n, Measurable (hatOld n)) ∧
                (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
                (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
                  (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                    (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
                WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                  (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
                (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
                  (ν : Measure A) [IsProbabilityMeasure ν]
                  (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
                  (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                  WeakConv (fun _ : ℕ ↦ ν)
                    (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                    atTop (μ.map S)) ∧
                (0 < (canonLaw cauchyMsLaw)
                  {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
                 0 < (canonLaw cauchyMsLaw)
                  {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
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
                0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
              IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
              ¬Convex ℝ disconnectedTheta ∧
              ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
                hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
                (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
                (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
                (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
                  tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
                (∀ ε : ℝ, 0 < ε → Tendsto
                  (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                    {x | ∃ θ ∈ disconnectedTheta,
                      (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                          (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
                WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                  (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
                (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
                  (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                  (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                  (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                  WeakConv (fun _ : ℕ ↦ ν)
                    (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                    atTop (μ.map S)) ∧
                (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
                 0 < (canonLaw cauchyMsLaw)
                   {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
                (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
                  hatNew 1 (fun i ↦ ω i) = c) ∧
                let Hn := cauchyFiniteKernelHessian hatNew
                (∀ n, Measurable (Hn n)) ∧
                (∀ x : Fin 0 → ZMS, Hn 0 x = 0) ∧
                (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                  (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                    {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x) H‖})
                  atTop (𝓝 0)) ∧
                ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
                  (∀ n, Measurable (Function.uncurry (boot n))) ∧
                  (∀ n x w, boot n x w ∈ disconnectedTheta) ∧
                  (∀ n x w, ∀ θ ∈ disconnectedTheta,
                    disconnectedTiltReshape hatNew Hn n x w θ ≤
                      disconnectedTiltReshape hatNew Hn n x w (boot n x w) + ermBootTol n) ∧
                  (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                    ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
                    {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈ disconnectedTheta,
                      reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                        (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1)
                        (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                        (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1) θ})
                    atTop (𝓝 0)) ∧
                  CondWeakConvOuterProb (canonLaw cauchyMsLaw)
                    (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                      (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) ∧
                  (∀ (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
                    (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                    (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                    (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                    CondWeakConvOuterProb ν
                      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                        (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω))))
                      atTop (μ.map S)) ∧
                  (∀ (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0),
                    (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0) :=
    CauchyBootstrapCompact.exists_cauchyGaussianBootstrap_compact
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μG, hμG, F, hFm, hF0, he, hLaw, hGC, hGD, hMoment, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear,
    _hNewWeakOld, _hNewAnyOld, hNewEvents, hNewNotConstant,
    hHnm, hHn0, hHnCons, boot, hbootm, hbootΘ, hbootMax, hnearB,
    _hConditionalOld, _hAnyConditionalOld, hBoot0⟩ := hOld
  let : IsProbabilityMeasure μG := hμG
  let H : Bilin := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  let Hn : ∀ n, (Fin n → ZMS) → Bilin := cauchyFiniteKernelHessian hatNew
  have hHsource : sourceCurvature cauchyFeatureLaw cauchyIndexKernel
      cauchyPopulationCDF 0 = H := sourceCurvature_cauchy.trans hH.symm
  have hB : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hη : (0 : ℝ) < 1 := by norm_num
  obtain ⟨hReg, hAgree⟩ := c2_cauchy_source_inputs
  have hHnSource : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x)
          (sourceCurvature cauchyFeatureLaw cauchyIndexKernel
            cauchyPopulationCDF 0)‖}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [hHsource] using hHnCons ε hε
  have hStrictSource : ∀ᵐ ω ∂μG, ∀ s : E2, s ≠ S ω →
      F ω s - sourceCurvature cauchyFeatureLaw cauchyIndexKernel
        cauchyPopulationCDF 0 s s / 2 <
      F ω (S ω) - sourceCurvature cauchyFeatureLaw cauchyIndexKernel
        cauchyPopulationCDF 0 (S ω) (S ω) / 2 := by
    simpa only [c2_cauchy_source_quad] using hStrict
  have hCanonicalRoute := sourcePopulationC2_provided_bootstrap
    cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
    hB hB le_rfl hη c2_cauchy_index_inputs hReg hAgree c2_cauchy_median
    c2_cauchy_feature_M2 c2_cauchy_source_PD hΘcompact hΘinterior
    c2_cauchy_population_C2 μG f hcanon F hFm hGD S hSm hStrictSource
    hatNew hNewm hNewΘ hNewNear Hn hHnm hHnSource boot hbootm hbootΘ hnearB
    (canonLaw cauchyMsLaw) (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
    CauchySampling.cauchy_prefix_law
  have hNewWeak : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μG.map S) := by
    simpa only [cauchyMsLaw, sub_zero] using! hCanonicalRoute.1
  have hCanonical : CondWeakConvOuterProb (canonLaw cauchyMsLaw)
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μG.map S) :=
    hCanonicalRoute.2
  have hNewAny (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
        atTop (μG.map S) :=
    GaussianEstimator.weakConv_iid_prefix ν cauchyMsLaw X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) hNewWeak
  have hAnyConditional (A : Type uCauchyPopulationC2Iid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      CondWeakConvOuterProb ν
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω)))) atTop (μG.map S) := by
    have hRoute := sourcePopulationC2_provided_bootstrap
      cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel cauchyPopulationCDF (0 : E2)
      hB hB le_rfl hη c2_cauchy_index_inputs hReg hAgree c2_cauchy_median
      c2_cauchy_feature_M2 c2_cauchy_source_PD hΘcompact hΘinterior
      c2_cauchy_population_C2 μG f hcanon F hFm hGD S hSm hStrictSource
      hatNew hNewm hNewΘ hNewNear Hn hHnm hHnSource boot hbootm hbootΘ hnearB
      ν X hXm (fun n ↦ EmpiricalProcess.map_sample_eq_pi hXm hInd hXLaw n)
    exact hRoute.2
  obtain ⟨_kh, _hkh, _hLaw, _hkAE, _hAll, fAux, dAux, hfmAux, hdmAux, _hfBAux,
      hcanonAux, _hdenAux, _hnormAux, hdFAux, _hMsAux, _hfcAux, _hVAux,
      _hOpAux, hCurveAux, hFirst, hSecond, hSecondCont, hSourceH,
      hZero, hNeg, hPopUnique, _hGap⟩ :=
    exists_sourcePopulationC2_callbacks cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel cauchyPopulationCDF (0 : E2) hB hB le_rfl hη
      c2_cauchy_index_inputs hReg hAgree c2_cauchy_median c2_cauchy_feature_M2
      c2_cauchy_source_PD c2_cauchy_population_C2
  have hCurvature : -(fderiv ℝ (fderiv ℝ
      (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw)) (0 : E2)) = H :=
    hSourceH.trans hHsource
  have hDensityAE : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = fAux v t := by
    filter_upwards [hcanon, hcanonAux] with v hf hg t
    exact (hf t).trans (hg t).symm
  have hSlopeAE : ∀ᵐ v ∂cauchyFeatureLaw, d v = dAux v := by
    filter_upwards [hdcanon, hdFAux] with v hd hg
    rw [c2_cauchy_source_field v] at hg
    exact hd.trans hg.symm
  have hAuxCurvature : populationCurvature cauchyFeatureLaw fAux dAux (0 : E2) = H :=
    hCurveAux.trans hHsource
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μG, hμG, F, hFm, hF0, he, hLaw, hGC, hGD, hMoment, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear,
    hNewWeak, hNewAny, hNewEvents, hNewNotConstant,
    hHnm, hHn0, hHnCons, boot, hbootm, hbootΘ, hbootMax, hnearB,
    hCanonical, hAnyConditional, hBoot0,
    hFirst, hSecond, hSecondCont, hCurvature, hZero, hNeg, hPopUnique,
    fAux, dAux, hfmAux, hdmAux, hcanonAux, hdFAux,
    hDensityAE, hSlopeAE, hAuxCurvature⟩

end EmpiricalProcess.CubeRoot.CauchyPopulationC2Bootstrap
