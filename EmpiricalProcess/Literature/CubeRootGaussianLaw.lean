/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianLaw
import EmpiricalProcess.Literature.CubeRootGaussianGrowth

/-!
# Whole weighted Gaussian laws with the actual maximum-score source

These whole-law symmetries are local derivations for the covariance in Cattaneo, Jansson
and Nagasawa (2020), main p.2212 and Corollary MS, supplement pp.14–15. The actual conditional
index kernel and SAME selected canonical density are retained. The strict canonical ALL-index
positive/C1 source version is explicitly stronger than minimum SF1 or a positive RN version.
The data law is distinct from the selected process law. Whole scaling/stationary-increment
law identities are not individual-path identities. No unique/measurable argmax, original-noise
FCLT, localization, full MS/CRA or CMS/HK/AMSE/optimality conclusion is inferred.
-/

namespace EmpiricalProcess.CubeRoot.GaussianLaw

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Proper ALL-E covariance transport under the ACTUAL observed-law feature marginal.
Signed formal weights are allowed if their first weighted norm is proper; this helper alone
does not assert that an arbitrary f is a density. Canonical source frontends provide that
interpretation. No global f-nonnegativity is assumed or borrowed for an already selected f. -/
theorem source_covariance_transport_signed (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f))
    (hW : Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f θ0 v * ‖v‖) Q)
    (s t : E) :
    Integrable (fun z : Bool × ℝ × E ↦ f z.2.2 (-⟪z.2.2, θ0⟫) *
      twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫) (observedLaw Q eta k θ0) ∧
    msCov (observedLaw Q eta k θ0) f θ0 s t =
      WeightedGaussian.gaussianWeightedCov Q (GaussianSkeleton.sourceBoundaryWeight f θ0) s t := by
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  let g : E → ℝ := fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫
  have hi : Integrable g Q := integrable_weightedCov_signed Q hwm hW s t
  have hx : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q := ⟨hx, observedLaw_feature_map Q eta k θ0⟩
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  have hm := integral_map (μ := observedLaw Q eta k θ0) hx.aemeasurable
    (by rw [observedLaw_feature_map]; exact hi.aestronglyMeasurable)
  change (∫ z, g z.2.2 ∂observedLaw Q eta k θ0) = ∫ v, g v ∂Q
  rw [observedLaw_feature_map] at hm
  exact hm.symm

/-- Select the SAME actual canonical f through the rational conditional-CDF frontend,
derive proper W from the density bound and FEATURE M2, then call the NEW minimal law
constructor ONCE. Every returned law and unit/trajectory/radius output belongs to that
same selected process. Strict canonical ALL-index positivity/C1 is a sufficient stronger
source version, not minimum SF1 or an implication from RN-positive representatives. -/
theorem exists_sourceGaussianLaw (Q : Measure E) [IsProbabilityMeasure Q]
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
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hproper, hJ⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta J hB hreg hagree
  have hc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t := by
    have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
    exact hAAE.mono fun v hv t ↦ hcanon v hv t
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  have hW := GaussianSkeleton.integrable_sourceBoundaryWeight Q hfm hfB hV2 θ0
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, T, ν, hν, U, hUm, hU0, hU2, hUg, hμtraj, hRad⟩ :=
    exists_weightedGaussianLaw Q hwm hw hW
  have hK : WeightedGaussian.gaussianWeightedCov Q w =
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) := by
    funext s t
    exact (source_covariance_transport_signed Q eta k θ0 hfm hW s t).2.symm
  have hData : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦ (hG.covariance_eq s t).trans
      (congrFun (congrFun hK s) t)⟩
  refine ⟨f, hfm, hfB, hc, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hData, hM, hT, ?_, hAff, hSub, hA, hN, hI, T, ν, hν,
    U, hUm, hU0, hU2, hμtraj, hRad⟩
  intro m points
  exact (hFD m points).trans (congrArg (fun C : E → E → ℝ ↦ multivariateGaussian 0
    (Matrix.of fun i j ↦ C (points i) (points j))) hK)

section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem integrable_cauchy_selectedBoundaryWeight {f : E2 → ℝ → ℝ}
    (hc : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) :
    Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
      cauchyFeatureLaw := by
  have hBasis : ∀ᵐ v ∂cauchyFeatureLaw, ∃ j : Fin 2, v = msVecBasis j := by
    rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)]
    rw [ae_finsetSum_measure_iff]
    intro j hj
    simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq] using
      (show ∃ k : Fin 2, msVecBasis j = msVecBasis k from ⟨j, rfl⟩)
  have he : (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
      =ᵐ[cauchyFeatureLaw] (fun _ ↦ Real.pi⁻¹) := by
    filter_upwards [hBasis] with v hv
    obtain ⟨j, rfl⟩ := hv
    simp only [GaussianSkeleton.sourceBoundaryWeight, inner_zero_right, neg_zero,
      CauchySampling.canonical_cauchy_density_at_basis hc j, msVecBasis.norm_eq_one, mul_one]
  exact (integrable_const Real.pi⁻¹).congr he.symm

private theorem cauchy_selected_pair_kernel :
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

private theorem cauchy_selected_pair_calibration {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (G : E2 → A → ℝ)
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
    exact cauchy_selected_pair_kernel.1
  have ht : Var[G t; μ] = 1 / Real.pi := by
    rw [← covariance_self (hG.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.aemeasurable,
      hG.covariance_eq]
    exact cauchy_selected_pair_kernel.2.1
  have hc : cov[G q, G t; μ] = 1 / (8 * Real.pi) :=
    (hG.covariance_eq q t).trans cauchy_selected_pair_kernel.2.2
  have hd : Var[G q; μ] * Var[G t; μ] - cov[G q, G t; μ] ^ 2 =
      7 / (64 * Real.pi ^ 2) := by
    rw [hq, ht, hc]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hq, ht, hc, by rw [hc]; positivity, hd, ?_⟩
  rw [hd]
  positivity


private theorem cauchy_selected_transforms_joint {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (F : A → C(E2, ℝ))
    (hGN : IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
      CauchySampling.cauchyGaussianCov μ)
    (hGI : IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
      CauchySampling.cauchyGaussianCov μ) :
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
  let q : E2 := (1 / 4 : ℝ) • msVecBasis 0
  let t : E2 := (2 : ℝ) • msVecBasis 0
  let GN : E2 → A → ℝ := fun s x ↦ normalizedProfileDilate 4 (F x) s
  let GI : E2 → A → ℝ := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
  have hGN' : IsCenteredGaussianProcess GN CauchySampling.cauchyGaussianCov μ := hGN
  have hGI' : IsCenteredGaussianProcess GI CauchySampling.cauchyGaussianCov μ := hGI
  have hJN := hGN'.map_toLp_eq (![q, t] : Fin 2 → E2)
  have hJI := hGI'.map_toLp_eq (![q, t] : Fin 2 → E2)
  have hCalN := cauchy_selected_pair_calibration (A := A) μ GN hGN'
  have hCalI := cauchy_selected_pair_calibration (A := A) μ GI hGI'
  exact ⟨hJN, hJI, hCalN, hCalI⟩

/-- The SAME committed actual Cauchy growth witness supplies f,d,H,Pprocess,F. ProperW
is derived from THIS canonical AE density on the actual finite feature law, without global
nonnegativity or a hidden unit-tuple assumption. The NEW law utilities prove normalized
scale a=4 and anchored h=e0 WHOLE laws for THIS process, plus FULL joint two-point Gaussian
laws and their nondegenerate calibration. No second constructor, desired law, separate
normal assembly, old argmax/sampling-limit oracle or index/error moment is supplied.
CJN (2020), main p.2212 and Corollary MS covariance, supplement p.15. -/
theorem exists_cauchyGaussianLaw :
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
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax⟩ :=
    GaussianGrowth.exists_cauchyGaussianGrowth_attainment
  let _ := hμ
  let w := GaussianSkeleton.sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm 0
  have hW : Integrable (fun v ↦ w v * ‖v‖) cauchyFeatureLaw :=
    integrable_cauchy_selectedBoundaryWeight hcanon
  have hK (s t : E2) : msCov cauchyMsLaw f 0 s t =
      WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w s t :=
    (source_covariance_transport_signed cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel 0
      hfm hW s t).2
  have hGW : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w) μ :=
    ⟨hGD.isGaussianProcess, hGD.integral_eq_zero, fun s t ↦
      (hGD.covariance_eq s t).trans (hK s t)⟩
  have hKC (s t : E2) : WeightedGaussian.gaussianWeightedCov cauchyFeatureLaw w s t =
      CauchySampling.cauchyGaussianCov s t :=
    (hK s t).symm.trans (CauchySampling.msCov_cauchy hfm hcanon s t)
  obtain ⟨hA, hN, hI⟩ := weightedProfileLaw_symmetries cauchyFeatureLaw hwm hW hFm hGW
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hGNw := centeredGaussian_normalizedProfileDilate hGW h4
    (WeightedGlobal.weightedCov_commonScale cauchyFeatureLaw w 4 h4.le)
  have hGIw := centeredGaussian_anchoredProfileShift hGW (msVecBasis 0)
    (weightedCov_shiftIncrements cauchyFeatureLaw hwm hW (msVecBasis 0))
  have hGN : IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
      CauchySampling.cauchyGaussianCov μ :=
    ⟨hGNw.isGaussianProcess, hGNw.integral_eq_zero, fun s t ↦
      (hGNw.covariance_eq s t).trans (hKC s t)⟩
  have hGI : IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
      CauchySampling.cauchyGaussianCov μ :=
    ⟨hGIw.isGaussianProcess, hGIw.integral_eq_zero, fun s t ↦
      (hGIw.covariance_eq s t).trans (hKC s t)⟩
  have hJoint := cauchy_selected_transforms_joint
    (A := Π n, weightedGlobalState (E := E2) n) μ F hGN hGI
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA 4 h4, hN 4 h4, hI (msVecBasis 0), hGN, hGI, hJoint⟩

end CauchyClient
end EmpiricalProcess.CubeRoot.GaussianLaw
