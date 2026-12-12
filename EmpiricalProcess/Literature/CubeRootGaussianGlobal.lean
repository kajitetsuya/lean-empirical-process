/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianGlobal
import EmpiricalProcess.Literature.CubeRootGaussianSkeleton

/-!
# Actual-source global Gaussian noise and a cross-shell Cauchy calibration

Cattaneo, Jansson and Nagasawa (2020), main p.2212 and Corollary MS, supplement pp.14–15.
The actual conditional index kernel and its SAME featurewise canonical density are retained.
The selected strictly positive canonical-derivative version below is an explicit sufficient
stronger version, not minimum SF1 or a consequence of a merely positive RN representative.
This constructs the global noise law, not its original-sample FCLT, growth or argmax.
-/

namespace EmpiricalProcess.CubeRoot.GaussianGlobal

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedGlobal
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Proper transport of the formal boundary-weight covariance to the ACTUAL observed law
at ALL spatial pairs. The index kernel is pinned by the threshold-image construction; the
separate source constructor supplies the canonical interpretation of f. This transport lemma
does not assert that an arbitrary f is a density, and has no unit-ball parameter restriction. -/
theorem source_global_covariance_transport (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ v t, 0 ≤ f v t)
    (hW : Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f θ0 v * ‖v‖) Q)
    (s t : E) :
    Integrable (fun z : Bool × ℝ × E ↦ f z.2.2 (-⟪z.2.2, θ0⟫) *
      twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫) (observedLaw Q eta k θ0) ∧
    msCov (observedLaw Q eta k θ0) f θ0 s t =
      WeightedGaussian.gaussianWeightedCov Q (GaussianSkeleton.sourceBoundaryWeight f θ0) s t := by
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ hf0 v _
  have hs := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW s
  have ht := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW t
  have hst := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW (s - t)
  let g : E → ℝ := fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫
  have hi : Integrable g Q := by
    apply (((hs.add ht).sub hst).div_const 2).congr
    exact ae_of_all Q fun v ↦ by
      simp only [g, Pi.add_apply, Pi.sub_apply,
        WindowEstimator.twoSidedBrownianCov_eq_abs, inner_sub_right]
      ring
  have hx : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q := ⟨hx, observedLaw_feature_map Q eta k θ0⟩
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  have hm := integral_map (μ := observedLaw Q eta k θ0) hx.aemeasurable
    (by rw [observedLaw_feature_map]; exact hi.aestronglyMeasurable)
  change (∫ z, g z.2.2 ∂observedLaw Q eta k θ0) = ∫ v, g v ∂Q
  rw [observedLaw_feature_map] at hm
  exact hm.symm

/-- The actual/rational conditional-index-CDF frontend derives SAME canonical f and its law
before the NEW minimal-weight constructor builds an actual global full Gaussian process.
Strict canonical positivity at ALL t/C1 is a sufficient stronger source version. Feature M2
supplies the proper boundary-weight first norm; no index/error moment or density derivative
is required. The observed-data law is DISTINCT from the newly constructed process law.
Cattaneo, Jansson and Nagasawa (2020), main p.2212 and supplement pp.14–15. -/
theorem exists_sourceGaussianGlobal (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (H : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (H v) ∧ ∀ t, 0 < deriv (H v) t ∧ deriv (H v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, H v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q) :
    ∃ f : E → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E) n), IsProbabilityMeasure μ ∧
        Measurable (weightedGlobalGlue (E := E)) ∧
        (∀ x : Π n, weightedGlobalState (E := E) n, weightedGlobalGlue x 0 = 0) ∧
        IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
          (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ ∧
        (∀ (K : Set E), IsCompact K →
          Integrable (fun x ↦ (⨆ b : K, |weightedGlobalGlue x b.1|) ^ 2) μ) ∧
        IsTightMeasureSet {μ.map weightedGlobalGlue} ∧
        ∀ (m : ℕ) (c : Fin m → E),
          μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ weightedGlobalGlue x (c j) :
            EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
              (Matrix.of fun i j ↦ msCov (observedLaw Q eta k θ0) f θ0 (c i) (c j)) := by
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hproper, hF⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta H hB hreg hagree
  have hc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t := by
    have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
    exact hAAE.mono fun v hv t ↦ hcanon v hv t
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  have hW := GaussianSkeleton.integrable_sourceBoundaryWeight Q hfm hfB hV2 θ0
  obtain ⟨μ, hμ, hYm, hY0, hG, hM, hT, hFD, hunit⟩ :=
    exists_weightedGaussianGlobal Q hwm hw hW
  have hK : WeightedGaussian.gaussianWeightedCov Q w =
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) := by
    funext s t
    exact (source_global_covariance_transport Q eta k θ0 hfm
      (fun v t ↦ (hfB v t).1) hW s t).2.symm
  have hData : IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦ (hG.covariance_eq s t).trans
      (congrFun (congrFun hK s) t)⟩
  refine ⟨f, hfm, hfB, hc, hden, μ, hμ, hYm, hY0, hData, hM, hT, ?_⟩
  intro m c
  exact (hFD m c).trans (congrArg (fun K : E → E → ℝ ↦ multivariateGaussian 0
    (Matrix.of fun i j ↦ K (c i) (c j))) hK)

section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem cauchy_global_cov_pair :
    CauchySampling.cauchyGaussianCov ((1 / 4 : ℝ) • msVecBasis 0)
        ((1 / 4 : ℝ) • msVecBasis 0) = 1 / (8 * Real.pi) ∧
      CauchySampling.cauchyGaussianCov ((2 : ℝ) • msVecBasis 0)
        ((2 : ℝ) • msVecBasis 0) = 1 / Real.pi ∧
      CauchySampling.cauchyGaussianCov ((1 / 4 : ℝ) • msVecBasis 0)
        ((2 : ℝ) • msVecBasis 0) = 1 / (8 * Real.pi) := by
  have hray (r q : ℝ) : CauchySampling.cauchyGaussianCov (r • msVecBasis 0) (q • msVecBasis 0) =
      twoSidedBrownianCov (1 / (2 * Real.pi)) r q := by
    simp only [CauchySampling.cauchyGaussianCov, Fin.sum_univ_two,
      real_inner_smul_right, msVec_inner_basis_basis]
    norm_num [twoSidedBrownianCov]
  refine ⟨(hray _ _).trans ?_, (hray _ _).trans ?_, (hray _ _).trans ?_⟩
  · norm_num [twoSidedBrownianCov, div_eq_mul_inv, mul_inv_rev]
    ring
  · norm_num [twoSidedBrownianCov, div_eq_mul_inv, mul_inv_rev]
    ring
  · norm_num [twoSidedBrownianCov, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem cauchy_global_pair {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (G : E2 → X → ℝ)
    (hG : IsCenteredGaussianProcess G CauchySampling.cauchyGaussianCov μ) :
    let q := (1 / 4 : ℝ) • msVecBasis 0
    let t := (2 : ℝ) • msVecBasis 0
    Var[G q; μ] = 1 / (8 * Real.pi) ∧ Var[G t; μ] = 1 / Real.pi ∧
      cov[G q, G t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[G q, G t; μ] ∧
      Var[G q; μ] * Var[G t; μ] - cov[G q, G t; μ] ^ 2 = 7 / (64 * Real.pi ^ 2) ∧
      0 < Var[G q; μ] * Var[G t; μ] - cov[G q, G t; μ] ^ 2 := by
  let q := (1 / 4 : ℝ) • msVecBasis 0
  let t := (2 : ℝ) • msVecBasis 0
  have hq : Var[G q; μ] = 1 / (8 * Real.pi) := by
    rw [← covariance_self (hG.isGaussianProcess.hasGaussianLaw_eval q).memLp_two.aemeasurable,
      hG.covariance_eq]
    exact cauchy_global_cov_pair.1
  have ht : Var[G t; μ] = 1 / Real.pi := by
    rw [← covariance_self (hG.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.aemeasurable,
      hG.covariance_eq]
    exact cauchy_global_cov_pair.2.1
  have hc : cov[G q, G t; μ] = 1 / (8 * Real.pi) :=
    (hG.covariance_eq q t).trans cauchy_global_cov_pair.2.2
  have hd : Var[G q; μ] * Var[G t; μ] - cov[G q, G t; μ] ^ 2 =
      7 / (64 * Real.pi ^ 2) := by
    rw [hq, ht, hc]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hq, ht, hc, by rw [hc]; positivity, hd, ?_⟩
  rw [hd]
  positivity

/-- A nondegenerate ACTUAL Cauchy client calls the NEW minimal-weight global constructor.
The SAME primitive canonical f/observed law is retained. Quarter e0 and twice e0 share ONE
compatible global realization, with positive covariance and determinant7/(64pi²). The second
point is outside the unit ball; no old global GP/argmax or point-dependent radial stitch is input.
Cattaneo, Jansson and Nagasawa (2020), Corollary MS covariance, supplement p.15. -/
theorem exists_cauchyGaussianGlobal :
    ∃ f : E2 → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        Measurable (weightedGlobalGlue (E := E2)) ∧
        (∀ x : Π n, weightedGlobalState (E := E2) n, weightedGlobalGlue x 0 = 0) ∧
        IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
          CauchySampling.cauchyGaussianCov μ ∧
        IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
          (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
        (∀ (K : Set E2), IsCompact K →
          Integrable (fun x ↦ (⨆ b : K, |weightedGlobalGlue x b.1|) ^ 2) μ) ∧
        IsTightMeasureSet {μ.map weightedGlobalGlue} ∧
        (∀ (m : ℕ) (c : Fin m → E2), μ.map
          (fun x ↦ (WithLp.toLp 2 fun j ↦ weightedGlobalGlue x (c j) :
            EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
              (Matrix.of fun i j ↦ CauchySampling.cauchyGaussianCov (c i) (c j))) ∧
        (let q := (1 / 4 : ℝ) • msVecBasis 0
         let t := (2 : ℝ) • msVecBasis 0
         Var[(fun x ↦ weightedGlobalGlue x q); μ] = 1 / (8 * Real.pi) ∧
           Var[(fun x ↦ weightedGlobalGlue x t); μ] = 1 / Real.pi ∧
           cov[(fun x ↦ weightedGlobalGlue x q), (fun x ↦ weightedGlobalGlue x t); μ] =
             1 / (8 * Real.pi) ∧
           0 < cov[(fun x ↦ weightedGlobalGlue x q), (fun x ↦ weightedGlobalGlue x t); μ] ∧
           Var[(fun x ↦ weightedGlobalGlue x q); μ] * Var[(fun x ↦ weightedGlobalGlue x t); μ] -
             cov[(fun x ↦ weightedGlobalGlue x q), (fun x ↦ weightedGlobalGlue x t); μ] ^ 2 =
               7 / (64 * Real.pi ^ 2) ∧
           0 < Var[(fun x ↦ weightedGlobalGlue x q); μ] *
             Var[(fun x ↦ weightedGlobalGlue x t); μ] -
               cov[(fun x ↦ weightedGlobalGlue x q), (fun x ↦ weightedGlobalGlue x t); μ] ^ 2) ∧
        Integrable (fun x ↦ (⨆ b : Metric.closedBall (0 : E2) 3,
          |weightedGlobalGlue x b.1|) ^ 2) μ ∧
        ¬ (2 : ℝ) • msVecBasis 0 ∈ Metric.closedBall (0 : E2) 1 := by
  obtain ⟨f, d, hrm, hfm, hdm, hL, hden, hcanon, hdcanon, hMs, hSigned, hfB,
    hfpos, hmB, hm0, hDeriv, hCont, hLip, hM6⟩ := exists_cauchy_source_primitives
  let w := GaussianSkeleton.sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm 0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  obtain ⟨hW, hc, hR, hm, hdiag, hcross⟩ :=
    GaussianSkeleton.cauchy_weighted_calibration hfm (fun v t ↦ (hfB v t).1) hcanon
  obtain ⟨μ, hμ, hYm, hY0, hG, hM, hT, hFD, hunit⟩ :=
    exists_weightedGaussianGlobal cauchyFeatureLaw hwm hw hW
  let _ := hμ
  have hKC (s t : E2) : WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w s t =
      CauchySampling.cauchyGaussianCov s t :=
    (source_global_covariance_transport cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel 0
      hfm (fun v t ↦ (hfB v t).1) hW s t).2.symm.trans
      (CauchySampling.msCov_cauchy hfm hcanon s t)
  have hGC : IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
      CauchySampling.cauchyGaussianCov μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦ (hG.covariance_eq s t).trans (hKC s t)⟩
  have hGD : IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
      (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ :=
    ⟨hGC.isGaussianProcess, hGC.integral_eq_zero, fun s t ↦ (hGC.covariance_eq s t).trans
      (CauchySampling.msCov_cauchy hfm hcanon s t).symm⟩
  refine ⟨f, hfm, hcanon, μ, hμ, hYm, hY0, hGC, hGD, hM, hT, ?_,
    cauchy_global_pair μ (fun s x ↦ weightedGlobalGlue x s) hGC, ?_, ?_⟩
  · intro m c
    have hK : WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w =
        CauchySampling.cauchyGaussianCov := funext fun s ↦ funext fun t ↦ hKC s t
    exact (hFD m c).trans (congrArg (fun K : E2 → E2 → ℝ ↦ multivariateGaussian 0
      (Matrix.of fun i j ↦ K (c i) (c j))) hK)
  · exact hM (Metric.closedBall (0 : E2) 3) (isCompact_closedBall _ _)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, msVecBasis.norm_eq_one]
    norm_num

end CauchyClient
end EmpiricalProcess.CubeRoot.GaussianGlobal
