/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianUnitBall
import EmpiricalProcess.Literature.CubeRootGaussianSkeleton

/-!
# SAME-law Gaussian extension on the full closed unit ball

Cattaneo, Jansson and Nagasawa (2020), main pp.2211–2212, Corollary MS, supplement p.15.
The old countable witness is extended on its SAME process sample space and probability.
The original observed data law is a DISTINCT law retained in the actual covariance.
The canonical conditional-index density version is preserved at every index value on one
full feature event. Its source C1/strict CANONICAL derivative positivity branch is an
explicit sufficient stronger version, not minimum SF1 or positivity of an arbitrary RN
representative. No density derivative, median, curvature or score-rate premise is added.

The process is now defined on the FULL UNIT BALL, with norm-Borel measurable bounded
profiles, every-path inherited-metric uniform continuity, literal restriction, a proper
actual supremum second moment, a tight profile law and full finite Gaussian laws.
Global shell assembly/scaling-in-law/growth/attainment/argmax, compact-Theta localization,
original max-score noise FCLT and full generic MS/CRA remain separate. A deterministic
radial stitch does not give the correct covariance at unequal radii.
-/

namespace EmpiricalProcess.CubeRoot.GaussianUnitBall

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open EmpiricalProcess.WeightedUnitBall
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The ACTUAL qualified conditional-CDF frontend supplies the SAME f and countable
Gaussian witness. Extend that witness under its ORIGINAL process probability, while
retaining the DISTINCT observed-data law in msCov. Strict canonical positivity at ALL t
is an explicit sufficient source version, not a minimum-SF1 or positive-RN implication.
Cattaneo, Jansson and Nagasawa (2020), main p.2212 and supplement pp.14–15. -/
theorem exists_sourceGaussianUnitBall (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (H : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (H v) ∧ ∀ t, 0 < deriv (H v) t ∧ deriv (H v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, H v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q) :
    ∃ f : E → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      ∃ (T : Set E) (hT : T ⊆ Metric.closedBall (0 : E) 1), T.Countable ∧ (0 : E) ∈ T ∧
        Metric.closedBall (0 : E) 1 ⊆ closure T ∧
        ∃ ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)), IsProbabilityMeasure ν ∧
          ∃ X : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) → LInf T,
            Measurable X ∧ (∀ p, UniformContinuous (fun s ↦ X p s)) ∧
            ∃ Y : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                LInf (Metric.closedBall (0 : E) 1),
              Measurable Y ∧ (∀ p, UniformContinuous (fun b ↦ Y p b)) ∧
              (∀ p s, Y p (unitBallInclusion hT s) = X p s) ∧
              (∀ p, Y p ⟨0, by simp⟩ = 0) ∧ (∀ p, ‖Y p‖ = ‖X p‖) ∧
              Integrable (fun p ↦ (⨆ b : Metric.closedBall (0 : E) 1, |Y p b|) ^ 2)
                (ν.prod (gaussianReal 0 1)) ∧
              IsCenteredGaussianProcess (fun b p ↦ Y p b)
                (fun b c ↦ msCov (observedLaw Q eta k θ0) f θ0 b.1 c.1)
                (ν.prod (gaussianReal 0 1)) ∧
              (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Metric.closedBall (0 : E) 1)),
                IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ (ν.prod (gaussianReal 0 1)).map Y C) ∧
              ∀ (n : ℕ) (c : Fin n → Metric.closedBall (0 : E) 1),
                ((ν.prod (gaussianReal 0 1)).map Y).map (coordVec c) = multivariateGaussian 0
                  (Matrix.of (fun i l ↦ msCov (observedLaw Q eta k θ0) f θ0 (c i).1 (c l).1)) := by
  let B0 := Metric.closedBall (0 : E) 1
  let : CompactSpace B0 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  obtain ⟨T, hTc, hT0, hT, hTd⟩ := WeightedGaussian.exists_countable_unitBall_skeleton (E := E)
  obtain ⟨f, hfm, hfB, hcanon, hden, ν, hν, X, hXm, hXuc, hX0, hXg, hX2⟩ :=
    GaussianSkeleton.exists_sourceGaussianSkeleton Q eta k θ0 H hB hreg hagree hV2 hTc hT0 hT
  let := hν
  let jT := unitBallInclusion hT
  have hj := isometry_unitBallInclusion hT
  have hd := denseRange_unitBallInclusion hT hTd
  let K : B0 → B0 → ℝ := fun b c ↦ msCov (observedLaw Q eta k θ0) f θ0 b.1 c.1
  have hW := GaussianSkeleton.integrable_sourceBoundaryWeight Q hfm hfB hV2 θ0
  have hwm := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hC := continuous_gaussianWeightedCov Q hwm (fun v ↦ (hfB v _).1) hW
  have hK : Continuous (fun p : B0 × B0 ↦ K p.1 p.2) := by
    have he : (fun p : B0 × B0 ↦ K p.1 p.2) = (fun p : B0 × B0 ↦
        WeightedGaussian.gaussianWeightedCov Q (GaussianSkeleton.sourceBoundaryWeight f θ0)
          p.1.1 p.2.1) := by
      funext p
      exact (GaussianSkeleton.source_covariance_transport Q eta k θ0 hfm
        (fun v t ↦ (hfB v t).1) hW (by
          have hh : dist p.1.1 (0 : E) ≤ 1 := p.1.2
          simpa only [dist_zero_right] using hh) (by
          have hh : dist p.2.1 (0 : E) ≤ 1 := p.2.2
          simpa only [dist_zero_right] using hh)).2
    rw [he]
    have hi : Continuous (fun p : B0 × B0 => (p.1.1, p.2.1)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    have hcomp := hC.comp hi
    exact hcomp
  have hgX : IsCenteredGaussianProcess (fun s p ↦ X p s) (fun s t ↦ K (jT s) (jT t))
      (ν.prod (gaussianReal 0 1)) := hXg
  obtain ⟨Y, hYm, hYuc, hYr, hYn, hY2, hYg, hYt, hYf⟩ :=
    exists_centeredGaussianProfileExtension hj hd hXm hXuc hX2 hK hgX
  refine ⟨f, hfm, hfB, hcanon, hden, T, hT, hTc, hT0, hTd, ν, hν, X, hXm, hXuc,
    Y, hYm, hYuc, hYr, ?_, hYn, hY2, hYg, hYt, hYf⟩
  intro p
  calc Y p ⟨0, by simp⟩ = X p ⟨0, hT0⟩ := hYr p ⟨0, hT0⟩
    _ = 0 := hX0 p


section CauchyBall

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem cauchyQuarter_mem_ball :
    (1 / 4 : ℝ) • msVecBasis 0 ∈ Metric.closedBall (0 : E2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, msVecBasis.norm_eq_one]
  norm_num

private theorem cauchyBasis_mem_ball : msVecBasis 0 ∈ Metric.closedBall (0 : E2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, msVecBasis.norm_eq_one]

private theorem cauchyZero_mem_ball : (0 : E2) ∈ Metric.closedBall (0 : E2) 1 := by simp

private theorem continuous_cauchyGaussianCov :
    Continuous (fun p : E2 × E2 ↦ CauchySampling.cauchyGaussianCov p.1 p.2) := by
  unfold CauchySampling.cauchyGaussianCov
  apply continuous_finsetSum
  intro j hj
  have hs : Continuous (fun p : E2 × E2 ↦ ⟪msVecBasis j, p.1⟫) :=
    continuous_const.inner continuous_fst
  have ht : Continuous (fun p : E2 × E2 ↦ ⟪msVecBasis j, p.2⟫) :=
    continuous_const.inner continuous_snd
  exact continuous_const.mul (((hs.min ht).sub (hs.min (continuous_const (y := (0 : ℝ))))).sub
    ((continuous_const (y := (0 : ℝ))).min ht))

private theorem cauchyBall_compactSpace : CompactSpace (Metric.closedBall (0 : E2) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E2) 1)

private theorem continuous_cauchyBallCov :
    Continuous (fun p : Metric.closedBall (0 : E2) 1 × Metric.closedBall (0 : E2) 1 ↦
      CauchySampling.cauchyGaussianCov p.1.1 p.2.1) := by
  have h1 : Continuous (fun p : Metric.closedBall (0 : E2) 1 ×
      Metric.closedBall (0 : E2) 1 ↦ (p.1.1 : E2)) :=
    continuous_subtypeVal.comp continuous_fst
  have h2 : Continuous (fun p : Metric.closedBall (0 : E2) 1 ×
      Metric.closedBall (0 : E2) 1 ↦ (p.2.1 : E2)) :=
    continuous_subtypeVal.comp continuous_snd
  have he : Continuous (fun p : Metric.closedBall (0 : E2) 1 ×
      Metric.closedBall (0 : E2) 1 ↦ ((p.1.1 : E2), (p.2.1 : E2))) := h1.prodMk h2
  simpa only [Function.comp_def] using continuous_cauchyGaussianCov.comp he

private theorem cauchyCov_quarter_basis :
    CauchySampling.cauchyGaussianCov ((1 / 4 : ℝ) • msVecBasis 0)
        ((1 / 4 : ℝ) • msVecBasis 0) = 1 / (8 * Real.pi) ∧
      CauchySampling.cauchyGaussianCov (msVecBasis 0) (msVecBasis 0) = 1 / (2 * Real.pi) ∧
      CauchySampling.cauchyGaussianCov ((1 / 4 : ℝ) • msVecBasis 0) (msVecBasis 0) =
        1 / (8 * Real.pi) := by
  have hray (r q : ℝ) : CauchySampling.cauchyGaussianCov (r • msVecBasis 0) (q • msVecBasis 0) =
      twoSidedBrownianCov (1 / (2 * Real.pi)) r q := by
    simp only [CauchySampling.cauchyGaussianCov, Fin.sum_univ_two,
      real_inner_smul_right, msVec_inner_basis_basis]
    norm_num [twoSidedBrownianCov]
  have hq : twoSidedBrownianCov (1 / (2 * Real.pi)) (1 / 4 : ℝ) (1 / 4) =
      1 / (8 * Real.pi) := by
    norm_num [twoSidedBrownianCov, div_eq_mul_inv, mul_inv_rev]
    ring
  have he : twoSidedBrownianCov (1 / (2 * Real.pi)) (1 : ℝ) 1 =
      1 / (2 * Real.pi) := by simp [twoSidedBrownianCov]
  have hc : twoSidedBrownianCov (1 / (2 * Real.pi)) (1 / 4 : ℝ) 1 =
      1 / (8 * Real.pi) := by
    norm_num [twoSidedBrownianCov, div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨(hray _ _).trans hq, ?_, ?_⟩
  · simpa only [one_smul] using (hray 1 1).trans he
  · simpa only [one_smul] using (hray (1 / 4) 1).trans hc

private theorem exists_cauchyFullBallProfile :
    ∃ (f : E2 → ℝ → ℝ) (T : Set E2) (hT : T ⊆ Metric.closedBall (0 : E2) 1),
      Measurable (Function.uncurry f) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      T.Countable ∧ (0 : E2) ∈ T ∧ Metric.closedBall (0 : E2) 1 ⊆ closure T ∧
      ∃ ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)), IsProbabilityMeasure ν ∧
        ∃ X : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) → LInf T,
          Measurable X ∧ (∀ p, UniformContinuous (fun s ↦ X p s)) ∧
          ∃ Y : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) → LInf (Metric.closedBall
            (0 : E2) 1),
            Measurable Y ∧ (∀ p, UniformContinuous (fun b ↦ Y p b)) ∧
            (∀ p s, Y p (unitBallInclusion hT s) = X p s) ∧
            (∀ p, Y p ⟨0, cauchyZero_mem_ball⟩ = 0) ∧ (∀ p, ‖Y p‖ = ‖X p‖) ∧
            Integrable (fun p ↦ (⨆ b : (Metric.closedBall (0 : E2) 1), |Y p b|) ^ 2) (ν.prod
              (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun b p ↦ Y p b)
              (fun b c ↦ CauchySampling.cauchyGaussianCov b.1 c.1) (ν.prod (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun b p ↦ Y p b)
              (fun b c ↦ msCov cauchyMsLaw f 0 b.1 c.1) (ν.prod (gaussianReal 0 1)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Metric.closedBall (0 : E2) 1)), IsCompact C ∧
              ENNReal.ofReal (1 - ε) ≤ (ν.prod (gaussianReal 0 1)).map Y C) ∧
            (∀ (n : ℕ) (c : Fin n → (Metric.closedBall (0 : E2) 1)),
              ((ν.prod (gaussianReal 0 1)).map Y).map (coordVec c) = multivariateGaussian 0
                (Matrix.of (fun i l ↦ CauchySampling.cauchyGaussianCov (c i).1 (c l).1))) := by
  let B0 := Metric.closedBall (0 : E2) 1
  let : CompactSpace B0 := cauchyBall_compactSpace
  obtain ⟨f, T, hfm, hcanon, hTc, hT0, hT, hTd, b, hbas, hc, hR, hm,
    ν, hν, hBd, hBc, X, hXm, hXuc, ⟨s0, hs0, hX0⟩, hXg, hX2, hV, hC⟩ :=
    GaussianSkeleton.exists_cauchyGaussianSkeleton
  let := hν
  have hj := isometry_unitBallInclusion hT
  have hd := denseRange_unitBallInclusion hT hTd
  let K : B0 → B0 → ℝ := fun b c ↦ CauchySampling.cauchyGaussianCov b.1 c.1
  have hK : Continuous (fun p : B0 × B0 ↦ K p.1 p.2) := continuous_cauchyBallCov
  have hgX : IsCenteredGaussianProcess (fun s p ↦ X p s)
      (fun s t ↦ K (unitBallInclusion hT s) (unitBallInclusion hT t))
      (ν.prod (gaussianReal 0 1)) := hXg
  obtain ⟨Y, hYm, hYuc, hYr, hYn, hY2, hYg, hYt, hYf⟩ :=
    exists_centeredGaussianProfileExtension hj hd hXm hXuc hX2 hK hgX
  have hYdata : IsCenteredGaussianProcess (fun b p ↦ Y p b)
      (fun b c ↦ msCov cauchyMsLaw f 0 b.1 c.1) (ν.prod (gaussianReal 0 1)) := by
    refine ⟨hYg.isGaussianProcess, hYg.integral_eq_zero, fun b c ↦ ?_⟩
    rw [hYg.covariance_eq]
    exact (CauchySampling.msCov_cauchy hfm hcanon b.1 c.1).symm
  refine ⟨f, T, hT, hfm, hcanon, hTc, hT0, hTd, ν, hν, X, hXm, hXuc,
    Y, hYm, hYuc, hYr, ?_, hYn, hY2, hYg, hYdata, hYt, hYf⟩
  intro p
  have hz : unitBallInclusion hT s0 = (⟨0, cauchyZero_mem_ball⟩ : B0) := Subtype.ext hs0
  calc Y p ⟨0, cauchyZero_mem_ball⟩ = Y p (unitBallInclusion hT s0) := by rw [hz]
    _ = X p s0 := hYr p s0
    _ = 0 := hX0 p


private theorem cauchyFullBall_pair {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → LInf (Metric.closedBall (0 : E2) 1))
    (hG : IsCenteredGaussianProcess (fun b p ↦ Y p b)
      (fun b c ↦ CauchySampling.cauchyGaussianCov b.1 c.1) P) :
    let q : Metric.closedBall (0 : E2) 1 :=
      ⟨(1 / 4 : ℝ) • msVecBasis 0, cauchyQuarter_mem_ball⟩
    let e : Metric.closedBall (0 : E2) 1 := ⟨msVecBasis 0, cauchyBasis_mem_ball⟩
    Var[(fun p ↦ Y p q); P] = 1 / (8 * Real.pi) ∧
      Var[(fun p ↦ Y p e); P] = 1 / (2 * Real.pi) ∧
      cov[(fun p ↦ Y p q), (fun p ↦ Y p e); P] = 1 / (8 * Real.pi) ∧
      0 < cov[(fun p ↦ Y p q), (fun p ↦ Y p e); P] ∧
      0 < Var[(fun p ↦ Y p q); P] * Var[(fun p ↦ Y p e); P] -
        cov[(fun p ↦ Y p q), (fun p ↦ Y p e); P] ^ 2 := by
  let q : Metric.closedBall (0 : E2) 1 :=
    ⟨(1 / 4 : ℝ) • msVecBasis 0, cauchyQuarter_mem_ball⟩
  let e : Metric.closedBall (0 : E2) 1 := ⟨msVecBasis 0, cauchyBasis_mem_ball⟩
  have hq : Var[(fun p ↦ Y p q); P] = 1 / (8 * Real.pi) := by
    have h2 := (hG.isGaussianProcess.hasGaussianLaw_eval q).memLp_two
    rw [← covariance_self h2.aemeasurable, hG.covariance_eq]
    exact cauchyCov_quarter_basis.1
  have he : Var[(fun p ↦ Y p e); P] = 1 / (2 * Real.pi) := by
    have h2 := (hG.isGaussianProcess.hasGaussianLaw_eval e).memLp_two
    rw [← covariance_self h2.aemeasurable, hG.covariance_eq]
    exact cauchyCov_quarter_basis.2.1
  have hc : cov[(fun p ↦ Y p q), (fun p ↦ Y p e); P] = 1 / (8 * Real.pi) := by
    rw [hG.covariance_eq]
    exact cauchyCov_quarter_basis.2.2
  refine ⟨hq, he, hc, ?_, ?_⟩
  · rw [hc]
    positivity
  · rw [hq, he, hc]
    have hh : (1 / (8 * Real.pi)) * (1 / (2 * Real.pi)) - (1 / (8 * Real.pi)) ^ 2 =
        3 / (64 * Real.pi ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hh]
    positivity

/-- Extend the ACTUAL countable Cauchy witness on the SAME process sample/law by the NEW
full-ball operator. No old global GP/argmax is an input. The quarter/basis pair is queried
through the FULL-ball API without any skeleton-membership premise; neither point is
asserted outside the existentially selected skeleton. The positive covariance determinant
certifies a nondegenerate joint Gaussian two-vector. The observed law and canonical f are
retained separately from the process probability. CJN (2020), main p.2212, supplement p.15. -/
theorem exists_cauchyGaussianUnitBall :
    let B0 := Metric.closedBall (0 : E2) 1
    let q : B0 := ⟨(1 / 4 : ℝ) • msVecBasis 0, cauchyQuarter_mem_ball⟩
    let e : B0 := ⟨msVecBasis 0, cauchyBasis_mem_ball⟩
    ∃ (f : E2 → ℝ → ℝ) (T : Set E2) (hT : T ⊆ Metric.closedBall (0 : E2) 1),
      Measurable (Function.uncurry f) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      T.Countable ∧ (0 : E2) ∈ T ∧ Metric.closedBall (0 : E2) 1 ⊆ closure T ∧
      ∃ ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)), IsProbabilityMeasure ν ∧
        ∃ X : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) → LInf T,
          Measurable X ∧ (∀ p, UniformContinuous (fun s ↦ X p s)) ∧
          ∃ Y : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) → LInf B0,
            Measurable Y ∧ (∀ p, UniformContinuous (fun b ↦ Y p b)) ∧
            (∀ p s, Y p (unitBallInclusion hT s) = X p s) ∧
            (∀ p, Y p ⟨0, cauchyZero_mem_ball⟩ = 0) ∧ (∀ p, ‖Y p‖ = ‖X p‖) ∧
            Integrable (fun p ↦ (⨆ b : B0, |Y p b|) ^ 2) (ν.prod (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun b p ↦ Y p b)
              (fun b c ↦ CauchySampling.cauchyGaussianCov b.1 c.1) (ν.prod (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun b p ↦ Y p b)
              (fun b c ↦ msCov cauchyMsLaw f 0 b.1 c.1) (ν.prod (gaussianReal 0 1)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf B0), IsCompact C ∧
              ENNReal.ofReal (1 - ε) ≤ (ν.prod (gaussianReal 0 1)).map Y C) ∧
            (∀ (n : ℕ) (c : Fin n → B0),
              ((ν.prod (gaussianReal 0 1)).map Y).map (coordVec c) = multivariateGaussian 0
                (Matrix.of (fun i l ↦ CauchySampling.cauchyGaussianCov (c i).1 (c l).1))) ∧
            Var[(fun p ↦ Y p q); ν.prod (gaussianReal 0 1)] = 1 / (8 * Real.pi) ∧
            Var[(fun p ↦ Y p e); ν.prod (gaussianReal 0 1)] = 1 / (2 * Real.pi) ∧
            cov[(fun p ↦ Y p q), (fun p ↦ Y p e); ν.prod (gaussianReal 0 1)] =
              1 / (8 * Real.pi) ∧
            0 < cov[(fun p ↦ Y p q), (fun p ↦ Y p e); ν.prod (gaussianReal 0 1)] ∧
            0 < Var[(fun p ↦ Y p q); ν.prod (gaussianReal 0 1)] *
              Var[(fun p ↦ Y p e); ν.prod (gaussianReal 0 1)] -
                cov[(fun p ↦ Y p q), (fun p ↦ Y p e); ν.prod (gaussianReal 0 1)] ^ 2 := by
  obtain ⟨f, T, hT, hfm, hcanon, hTc, hT0, hTd, ν, hν, X, hXm, hXuc,
    Y, hYm, hYuc, hYr, hY0, hYn, hY2, hYg, hYdata, hYt, hYf⟩ := exists_cauchyFullBallProfile
  let := hν
  obtain ⟨hq, he, hc, hp, hd⟩ := cauchyFullBall_pair (ν.prod (gaussianReal 0 1)) Y hYg
  exact ⟨f, T, hT, hfm, hcanon, hTc, hT0, hTd, ν, hν, X, hXm, hXuc,
    Y, hYm, hYuc, hYr, hY0, hYn, hY2, hYg, hYdata, hYt, hYf, hq, he, hc, hp, hd⟩

end CauchyBall

end EmpiricalProcess.CubeRoot.GaussianUnitBall
