/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianUnitBall
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Compatible compact laws for a global weighted Gaussian process

The covariance is the weighted two-sided Brownian kernel in Cattaneo, Jansson and
Nagasawa (2020), main p. 2212 and Corollary MS, supplement p. 15. Common-radius
scaling preserves every cross-covariance. Separately scaled paths need not agree
on overlaps: restriction compatibility below is an equality of probability laws.
-/

namespace EmpiricalProcess.WeightedGlobal

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Closed balls in a finite-dimensional feature space are compact, including dimension zero. -/
instance compactSpace_weightedGlobalBall (r : ℝ) :
    CompactSpace (Metric.closedBall (0 : E) r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) r)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A single nonnegative spatial scale gives one-homogeneity of the actual integral kernel.
This algebraic identity also holds for the totalized integral; properness is proved separately. -/
theorem weightedCov_commonScale (Q : Measure E) (w : E → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (s t : E) :
    WeightedGaussian.gaussianWeightedCov Q w (r • s) (r • t) =
      r * WeightedGaussian.gaussianWeightedCov Q w s t := by
  have hk (a b : ℝ) : twoSidedBrownianCov 1 (r * a) (r * b) =
      r * twoSidedBrownianCov 1 a b := by
    simp only [WindowEstimator.twoSidedBrownianCov_eq_abs, abs_mul, abs_of_nonneg hr,
      ← mul_sub]
    ring
  unfold WeightedGaussian.gaussianWeightedCov
  simp only [real_inner_smul_right, hk]
  calc
    (∫ v, w v * (r * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) ∂Q) =
        ∫ v, r * (w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) ∂Q := by
      congr 1
      funext v
      ring
    _ = _ := integral_const_mul _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inv_smul_mem_globalBall (r : ℝ) (hr : 0 < r)
    (s : Metric.closedBall (0 : E) r) : r⁻¹ • s.1 ∈ Metric.closedBall (0 : E) 1 := by
  have hs : ‖s.1‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using s.2
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hr]
  exact (inv_mul_le_iff₀ hr).2 (by simpa only [mul_one] using hs)

/-- Normalize EVERY point of one radius-r ball by the SAME positive r. -/
noncomputable def globalBallNormalize (r : ℝ) (hr : 0 < r) :
    C(Metric.closedBall (0 : E) r, Metric.closedBall (0 : E) 1) :=
  ⟨fun s ↦ ⟨r⁻¹ • s.1, inv_smul_mem_globalBall r hr s⟩,
    (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

/-- Restriction along the actual closed-ball inclusion. -/
def globalBallRestriction {r R : ℝ} (h : r ≤ R) :
    C(Metric.closedBall (0 : E) R, ℝ) →L[ℝ] C(Metric.closedBall (0 : E) r, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ
    ⟨fun s ↦ ⟨s.1, Metric.closedBall_subset_closedBall h s.2⟩,
      continuous_subtype_val.subtype_mk _⟩

/-- Common-radius scaling of an actual continuous unit-ball path. -/
noncomputable def scaledGlobalBallPath (r : ℝ) (hr : 0 < r) :
    C(Metric.closedBall (0 : E) 1, ℝ) →L[ℝ] C(Metric.closedBall (0 : E) r, ℝ) :=
  Real.sqrt r • ContinuousMap.compCLM ℝ ℝ (globalBallNormalize r hr)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Literal coordinates of the common-radius path operator. -/
theorem scaledGlobalBallPath_apply (r : ℝ) (hr : 0 < r)
    (f : C(Metric.closedBall (0 : E) 1, ℝ)) (s : Metric.closedBall (0 : E) r) :
    scaledGlobalBallPath r hr f s = Real.sqrt r * f (globalBallNormalize r hr s) := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Common-radius scaling retains FULL joint Gaussianity, zero means and all covariances. -/
theorem centeredGaussian_scaledGlobalBallPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → C(Metric.closedBall (0 : E) 1, ℝ)}
    {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (r : ℝ) (hr : 0 < r) :
    IsCenteredGaussianProcess (fun s ω ↦ scaledGlobalBallPath r hr (U ω) s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P := by
  have hsmall := hG.comp_right (globalBallNormalize (E := E) r hr)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [scaledGlobalBallPath_apply, smul_eq_mul] using
      hsmall.isGaussianProcess.smul (fun _ ↦ Real.sqrt r)
  · intro s
    simp only [scaledGlobalBallPath_apply]
    rw [integral_const_mul, hsmall.integral_eq_zero, mul_zero]
  · intro s t
    simp only [scaledGlobalBallPath_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, hsmall.covariance_eq]
    have hh := weightedCov_commonScale Q w r hr.le (r⁻¹ • s.1) (r⁻¹ • t.1)
    have hn : r ≠ 0 := ne_of_gt hr
    simp only [smul_smul, mul_inv_cancel₀ hn, one_smul] at hh
    change Real.sqrt r * (Real.sqrt r *
      WeightedGaussian.gaussianWeightedCov Q w (r⁻¹ • s.1) (r⁻¹ • t.1)) = _
    rw [← mul_assoc, Real.mul_self_sqrt hr.le]
    exact hh.symm

section ContinuousLaw

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  [SecondCountableTopology T] [LocallyCompactSpace T]

private theorem tight_continuousProfile_image (μ : Measure C(T, ℝ)) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (LInf T), IsCompact K ∧
      (μ.map continuousMapToLInf) Kᶜ ≤ ENNReal.ofReal ε := by
  have ht : IsTightMeasureSet {μ} := isTightMeasureSet_singleton_of_innerRegular
  obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht
    (ENNReal.ofReal ε) (by simpa using hε)
  have hc := (lipschitzWith_continuousMapToLInf (T := T)).continuous
  refine ⟨continuousMapToLInf '' K, hK.image hc, ?_⟩
  rw [Measure.map_apply hc.measurable (hK.image hc).isClosed.measurableSet.compl]
  apply le_trans (measure_mono ?_) (hKμ μ rfl)
  intro f hf hfK
  exact hf ⟨f, hfK, rfl⟩

/-- Finite evaluation laws determine an actual continuous compact-path probability law.
Tightness is derived through continuous paths; arbitrary coordinate-measurable LInf laws
are not identified without that condition. -/
theorem continuousPathLaw_eq_of_finite (μ ν : Measure C(T, ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (c : Fin k → T),
      μ.map (fun f ↦ (WithLp.toLp 2 fun j ↦ f (c j) : EuclideanSpace ℝ (Fin k))) =
        ν.map (fun f ↦ (WithLp.toLp 2 fun j ↦ f (c j) : EuclideanSpace ℝ (Fin k)))) :
    μ = ν := by
  have hc := (lipschitzWith_continuousMapToLInf (T := T)).continuous
  have hi : Function.Injective (continuousMapToLInf (T := T)) := by
    intro f g he
    ext t
    exact congrArg (fun z : LInf T ↦ z t) he
  apply (hc.measurableEmbedding hi).map_injective
  apply measure_eq_of_map_coordVec_eq
    (tight_continuousProfile_image μ) (tight_continuousProfile_image ν)
  intro k c
  rw [Measure.map_map (continuous_coordVec c).measurable hc.measurable,
    Measure.map_map (continuous_coordVec c).measurable hc.measurable]
  exact h k c

end ContinuousLaw

section ScaledLaws

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ))

/-- Mapped radius-r continuous-path measure. Measurability of the whole unit profile
identifies this measure with the actual common-radius profile law. -/
noncomputable def scaledGlobalBallLaw (r : ℝ) (hr : 0 < r) :
    Measure C(Metric.closedBall (0 : E) r, ℝ) :=
  P.map (fun ω ↦ scaledGlobalBallPath r hr (U ω))

/-- The actual compact law is finite before any disintegration is formed. -/
instance isFiniteMeasure_scaledGlobalBallLaw (r : ℝ) (hr : 0 < r) :
    IsFiniteMeasure (scaledGlobalBallLaw P U r hr) := by
  unfold scaledGlobalBallLaw
  infer_instance

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Proper measurability of the entire continuous profile gives probability normalization. -/
theorem isProbabilityMeasure_scaledGlobalBallLaw (hUm : Measurable U) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (scaledGlobalBallLaw P U r hr) := by
  unfold scaledGlobalBallLaw
  exact (Measure.isProbabilityMeasure_map_iff
    ((scaledGlobalBallPath r hr).continuous.measurable.comp hUm).aemeasurable).2 inferInstance

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- ALL finite-vector laws of the actual scaled compact probability. -/
theorem scaledGlobalBallLaw_finite (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (r : ℝ) (hr : 0 < r) (k : ℕ) (c : Fin k → Metric.closedBall (0 : E) r) :
    (scaledGlobalBallLaw P U r hr).map
      (fun f ↦ (WithLp.toLp 2 fun j ↦ f (c j) : EuclideanSpace ℝ (Fin k))) =
      multivariateGaussian 0
        (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i).1 (c j).1) := by
  have hm : Measurable (fun ω ↦ scaledGlobalBallPath r hr (U ω)) :=
    (scaledGlobalBallPath r hr).continuous.measurable.comp hUm
  have he : Measurable (fun f : C(Metric.closedBall (0 : E) r, ℝ) ↦
      (WithLp.toLp 2 fun j ↦ f (c j) : EuclideanSpace ℝ (Fin k))) := by
    exact ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_eval_const (c j)))).measurable
  rw [scaledGlobalBallLaw, Measure.map_map he hm]
  exact (centeredGaussian_scaledGlobalBallPath hG r hr).map_toLp_eq c

omit [BorelSpace E] in
/-- Restriction of separately scaled compact laws agrees IN LAW, not pathwise on the old sample. -/
theorem scaledGlobalBallLaw_restrict (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (h : r ≤ R) :
    (scaledGlobalBallLaw P U R hR).map (globalBallRestriction (E := E) h) =
      scaledGlobalBallLaw P U r hr := by
  let := isProbabilityMeasure_scaledGlobalBallLaw P U hUm r hr
  let := isProbabilityMeasure_scaledGlobalBallLaw P U hUm R hR
  apply continuousPathLaw_eq_of_finite
  intro k c
  have he : Measurable (fun f : C(Metric.closedBall (0 : E) r, ℝ) ↦
      (WithLp.toLp 2 fun j ↦ f (c j) : EuclideanSpace ℝ (Fin k))) := by
    exact ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_eval_const (c j)))).measurable
  rw [Measure.map_map he (globalBallRestriction (E := E) h).continuous.measurable]
  let cR : Fin k → Metric.closedBall (0 : E) R :=
    fun j ↦ ⟨(c j).1, Metric.closedBall_subset_closedBall h (c j).2⟩
  change (scaledGlobalBallLaw P U R hR).map
    (fun f ↦ (WithLp.toLp 2 fun j ↦ f (cR j) : EuclideanSpace ℝ (Fin k))) = _
  rw [scaledGlobalBallLaw_finite P U hUm hG R hR k cR,
    scaledGlobalBallLaw_finite P U hUm hG r hr k c]

end ScaledLaws

section GraphJoint

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
  [T2Space A] [MeasurableEq A] [StandardBorelSpace B] [Nonempty B]

/-- Pushforward graph measure of a continuous restriction map and the larger path.
It is a joint probability when the larger-path measure is a probability. -/
noncomputable def globalRestrictionJoint (ν : Measure B) (ρ : C(B, A)) : Measure (A × B) :=
  ν.map (fun f ↦ (ρ f, f))

omit [T2Space A] [MeasurableEq A] [StandardBorelSpace B] [Nonempty B] in
/-- The first marginal is the actual restricted larger-path measure. -/
theorem globalRestrictionJoint_fst (ν : Measure B) (ρ : C(B, A)) :
    (globalRestrictionJoint ν ρ).fst = ν.map ρ :=
  Measure.fst_map_prodMk ρ.continuous.measurable measurable_id

omit [T2Space A] [MeasurableEq A] [StandardBorelSpace B] [Nonempty B] in
/-- The second marginal is the larger-path measure. -/
theorem globalRestrictionJoint_snd (ν : Measure B) (ρ : C(B, A)) :
    (globalRestrictionJoint ν ρ).snd = ν := by
  exact (Measure.snd_map_prodMk (X := fun f ↦ ρ f) (Y := fun f ↦ f)
    ρ.continuous.measurable measurable_id).trans (Measure.map_id)

omit [T2Space A] [StandardBorelSpace B] [Nonempty B] in
/-- The ACTUAL joint law is concentrated on the closed restriction graph. -/
theorem globalRestrictionJoint_ae (ν : Measure B) (ρ : C(B, A)) :
    ∀ᵐ z ∂globalRestrictionJoint ν ρ, ρ z.2 = z.1 := by
  apply (ae_map_iff (ρ.continuous.measurable.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (ρ.continuous.measurable.comp measurable_snd) measurable_fst)).2
  exact ae_of_all ν fun _ ↦ rfl

/-- The actual graph joint of a finite compact law is finite. -/
instance isFiniteMeasure_globalRestrictionJoint (ν : Measure B) [IsFiniteMeasure ν]
    (ρ : C(B, A)) : IsFiniteMeasure (globalRestrictionJoint ν ρ) := by
  unfold globalRestrictionJoint
  infer_instance

/-- Actual conditional Markov kernel obtained by disintegrating the graph joint. -/
noncomputable def globalRestrictionKernel (ν : Measure B) [IsFiniteMeasure ν] (ρ : C(B, A)) :
    Kernel A B := (globalRestrictionJoint ν ρ).condKernel

/-- The conditional kernel is Markov, with arbitrary lawful fallback off marginal support. -/
instance isMarkovKernel_globalRestrictionKernel (ν : Measure B) [IsFiniteMeasure ν]
    (ρ : C(B, A)) : IsMarkovKernel (globalRestrictionKernel ν ρ) := by
  unfold globalRestrictionKernel
  infer_instance

omit [T2Space A] [MeasurableEq A] in
/-- Disintegration identifies the ACTUAL graph joint, rather than assuming a coupling. -/
theorem globalRestrictionKernel_disintegrate (ν : Measure B) [IsFiniteMeasure ν] (ρ : C(B, A)) :
    (ν.map ρ) ⊗ₘ globalRestrictionKernel ν ρ = globalRestrictionJoint ν ρ := by
  change (ν.map ρ) ⊗ₘ (globalRestrictionJoint ν ρ).condKernel = _
  rw [← globalRestrictionJoint_fst ν ρ]
  exact (globalRestrictionJoint ν ρ).disintegrate (globalRestrictionJoint ν ρ).condKernel

omit [T2Space A] in
/-- Graph consistency is required only almost everywhere under the actual first marginal. -/
theorem globalRestrictionKernel_ae (ν : Measure B) [IsFiniteMeasure ν] (ρ : C(B, A)) :
    ∀ᵐ f ∂ν.map ρ, ∀ᵐ g ∂globalRestrictionKernel ν ρ f, ρ g = f := by
  apply Measure.ae_ae_of_ae_compProd
    (μ := ν.map ρ) (κ := globalRestrictionKernel ν ρ) (p := fun z ↦ ρ z.2 = z.1)
  rw [globalRestrictionKernel_disintegrate]
  exact globalRestrictionJoint_ae ν ρ

end GraphJoint

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every finite spatial tuple fits one COMMON positive radius, including an empty tuple. -/
theorem exists_commonWeightedRadius {k : ℕ} (c : Fin k → E) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, c i ∈ Metric.closedBall (0 : E) r := by
  let r : ℝ := 1 + ∑ j : Fin k, ‖c j‖
  have hs : 0 ≤ ∑ j : Fin k, ‖c j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg (c j)
  refine ⟨r, by dsimp only [r]; linarith, ?_⟩
  intro i
  have hi : ‖c i‖ ≤ ∑ j : Fin k, ‖c j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ i)
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only [r]
  linarith

/-- Minimal proper weighted norm DERIVES the unit witness and the actual compact-law graph
joint/disintegration at ANY two positive radii. The conditional graph identity is marginal-AE;
no desired Gaussian process, compatibility or coupling is supplied as an input.
Cattaneo, Jansson and Nagasawa (2020), Corollary MS covariance, supplement p. 15. -/
theorem exists_weightedCompactLawTower (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
      (hν : IsProbabilityMeasure ν),
      let := hν
      ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
          C(Metric.closedBall (0 : E) 1, ℝ),
        Measurable U ∧
        (∀ p, U p ⟨0, by simp⟩ = 0) ∧
        Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
        IsCenteredGaussianProcess (fun s p ↦ U p s)
          (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
          (ν.prod (gaussianReal 0 1)) ∧
        ∀ (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (h : r ≤ R),
          let μr := scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr
          let μR := scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U R hR
          let ρ : C(C(Metric.closedBall (0 : E) R, ℝ),
              C(Metric.closedBall (0 : E) r, ℝ)) :=
            ⟨globalBallRestriction h, (globalBallRestriction h).continuous⟩
          IsProbabilityMeasure μr ∧ IsProbabilityMeasure μR ∧
          μR.map ρ = μr ∧
          (globalRestrictionJoint μR ρ).fst = μr ∧
          (globalRestrictionJoint μR ρ).snd = μR ∧
          (∀ᵐ z ∂globalRestrictionJoint μR ρ, ρ z.2 = z.1) ∧
          μr ⊗ₘ globalRestrictionKernel μR ρ = globalRestrictionJoint μR ρ ∧
          (∀ᵐ f ∂μr, ∀ᵐ g ∂globalRestrictionKernel μR ρ f, ρ g = f) := by
  obtain ⟨T, hT, hTc, hT0, hTd, ν, hν, X, hXm, hXuc,
    Y, hYm, hYuc, hYr, hY0, hYn, hY2, hYg, hYt, hYf⟩ :=
      WeightedUnitBall.exists_weightedGaussianUnitBall Q hwm hw hW
  let := hν
  let U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
      C(Metric.closedBall (0 : E) 1, ℝ) :=
    fun p ↦ ⟨fun s ↦ Y p s, (hYuc p).continuous⟩
  have hUm : Measurable U := ContinuousMap.measurable_iff_eval.2 fun s ↦
    (continuous_apply_linf s).measurable.comp hYm
  have hUg : IsCenteredGaussianProcess (fun s p ↦ U p s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
      (ν.prod (gaussianReal 0 1)) := hYg
  have hU0 : ∀ p, U p ⟨0, by simp⟩ = 0 := hY0
  have hUnorm (p) : ‖U p‖ = ⨆ b, |Y p b| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    congr 1
  have hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) := by
    apply hY2.congr
    exact ae_of_all _ fun p ↦ congrArg (fun z : ℝ ↦ z ^ 2) (hUnorm p).symm
  refine ⟨T, ν, hν, U, hUm, hU0, hU2, hUg, ?_⟩
  intro r R hr hR h
  dsimp only
  have hc := scaledGlobalBallLaw_restrict (ν.prod (gaussianReal 0 1)) U hUm hUg hr hR h
  let ρ : C(C(Metric.closedBall (0 : E) R, ℝ),
      C(Metric.closedBall (0 : E) r, ℝ)) :=
    ⟨globalBallRestriction h, (globalBallRestriction h).continuous⟩
  refine ⟨isProbabilityMeasure_scaledGlobalBallLaw _ U hUm r hr,
    isProbabilityMeasure_scaledGlobalBallLaw _ U hUm R hR, hc, ?_,
    globalRestrictionJoint_snd _ ρ, globalRestrictionJoint_ae _ ρ, ?_, ?_⟩
  · exact (globalRestrictionJoint_fst _ ρ).trans hc
  · rw [← hc]
    exact globalRestrictionKernel_disintegrate _ ρ
  · rw [← hc]
    exact globalRestrictionKernel_ae _ ρ

/-- The ALL-space finite covariance matrix is DERIVED positive semidefinite from one
common-radius actual finite Gaussian vector. Empty, duplicate and singular tuples are allowed. -/
theorem posSemidef_weightedCov (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) {k : ℕ} (c : Fin k → E) :
    (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j)).PosSemidef := by
  obtain ⟨T, ν, hν, U, hUm, hU0, hU2, hUg, hcompat⟩ := exists_weightedCompactLawTower Q hwm hw hW
  let := hν
  obtain ⟨r, hr, hc⟩ := exists_commonWeightedRadius c
  let cr : Fin k → Metric.closedBall (0 : E) r := fun i ↦ ⟨c i, hc i⟩
  exact (centeredGaussian_scaledGlobalBallPath hUg r hr).posSemidef cr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The common-radius normalization covers the entire unit ball. -/
theorem surjective_globalBallNormalize (r : ℝ) (hr : 0 < r) :
    Function.Surjective (globalBallNormalize (E := E) r hr) := by
  intro b
  have hb : ‖b.1‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using b.2
  have hs : r • b.1 ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hr.le
  refine ⟨⟨r • b.1, hs⟩, ?_⟩
  apply Subtype.ext
  change r⁻¹ • (r • b.1) = b.1
  simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual compact supremum norm scales exactly under common-radius reindexing. -/
theorem norm_scaledGlobalBallPath (r : ℝ) (hr : 0 < r)
    (f : C(Metric.closedBall (0 : E) 1, ℝ)) :
    ‖scaledGlobalBallPath r hr f‖ = Real.sqrt r * ‖f‖ := by
  have hu : ‖scaledGlobalBallPath r hr f‖ ≤ Real.sqrt r * ‖f‖ := by
    apply ((scaledGlobalBallPath r hr f).norm_le
      (mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg f))).2
    intro s
    simp only [scaledGlobalBallPath_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg r)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (globalBallNormalize r hr s))
      (Real.sqrt_nonneg r)
  apply le_antisymm hu
  have hl : ‖Real.sqrt r • f‖ ≤ ‖scaledGlobalBallPath r hr f‖ := by
    apply ((Real.sqrt r • f).norm_le (norm_nonneg (scaledGlobalBallPath r hr f))).2
    intro b
    obtain ⟨s, hs⟩ := surjective_globalBallNormalize r hr b
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, scaledGlobalBallPath_apply, hs] using
      (scaledGlobalBallPath r hr f).norm_coe_le_norm s
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)] using hl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Exact squared-norm identity for the actual full compact-ball profile. -/
theorem norm_scaledGlobalBallPath_sq (r : ℝ) (hr : 0 < r)
    (f : C(Metric.closedBall (0 : E) 1, ℝ)) :
    ‖scaledGlobalBallPath r hr f‖ ^ 2 = r * ‖f‖ ^ 2 := by
  rw [norm_scaledGlobalBallPath r hr f, mul_pow, Real.sq_sqrt hr.le]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Proper actual compact supremum squared follows from the SAME unit-profile moment. -/
theorem integrable_scaledGlobalBallPath_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → C(Metric.closedBall (0 : E) 1, ℝ)}
    (hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) P) (r : ℝ) (hr : 0 < r) :
    Integrable (fun p ↦ ‖scaledGlobalBallPath r hr (U p)‖ ^ 2) P := by
  have he : (fun p ↦ ‖scaledGlobalBallPath r hr (U p)‖ ^ 2) =
      fun p ↦ r * ‖U p‖ ^ 2 := by
    funext p
    exact norm_scaledGlobalBallPath_sq r hr (U p)
  rw [he]
  exact hU2.const_mul r

omit [MeasurableSpace E] [BorelSpace E] in
/-- Properness transfers to the ACTUAL compact continuous-path law using its whole map. -/
theorem integrable_norm_sq_scaledGlobalBallLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ)) (hUm : Measurable U)
    (hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) P) (r : ℝ) (hr : 0 < r) :
    Integrable (fun f ↦ ‖f‖ ^ 2) (scaledGlobalBallLaw P U r hr) := by
  have hm := (scaledGlobalBallPath r hr).continuous.measurable.comp hUm
  unfold scaledGlobalBallLaw
  exact (integrable_map_measure (measurable_norm.pow_const 2).aestronglyMeasurable
    hm.aemeasurable).2 (integrable_scaledGlobalBallPath_sq hU2 r hr)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Scaling of the actual compact squared-norm integral. This identity of ordinary integrals
is totalized; the preceding properness theorem gives a finite second moment from unit norm2. -/
theorem integral_norm_sq_scaledGlobalBallLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ)) (hUm : Measurable U)
    (r : ℝ) (hr : 0 < r) :
    (∫ f, ‖f‖ ^ 2 ∂scaledGlobalBallLaw P U r hr) = r * ∫ p, ‖U p‖ ^ 2 ∂P := by
  have hm := (scaledGlobalBallPath r hr).continuous.measurable.comp hUm
  change (∫ f, ‖f‖ ^ 2 ∂P.map ((scaledGlobalBallPath r hr) ∘ U)) = _
  rw [integral_map hm.aemeasurable (measurable_norm.pow_const 2).aestronglyMeasurable]
  simp only [Function.comp_def]
  simp_rw [norm_scaledGlobalBallPath_sq r hr]
  exact integral_const_mul _ _

section CountableTrajectory

open Preorder

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  (κ : (n : ℕ) → Kernel (X n) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]

/-- Pull an actual Markov transition back along the last coordinate of a finite history. -/
noncomputable def globalHistoryKernel (n : ℕ) :
    Kernel ((i : Finset.Iic n) → X i) (X (n + 1)) :=
  (κ n).comap (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

/-- History-last pullback preserves the Markov property at every history. -/
instance isMarkovKernel_globalHistoryKernel (n : ℕ) :
    IsMarkovKernel (globalHistoryKernel κ n) := by
  unfold globalHistoryKernel
  infer_instance

/-- Countable trajectory measure from the actual Ionescu–Tulcea construction.
A probability initial measure gives a probability trajectory measure. -/
noncomputable def globalTrajectoryLaw (ν0 : Measure (X 0)) : Measure (Π n, X n) :=
  Kernel.trajMeasure ν0 (globalHistoryKernel κ)

/-- A proper probability initial law and Markov transitions give an actual probability. -/
instance isProbabilityMeasure_globalTrajectoryLaw (ν0 : Measure (X 0))
    [IsProbabilityMeasure ν0] : IsProbabilityMeasure (globalTrajectoryLaw κ ν0) := by
  unfold globalTrajectoryLaw
  infer_instance

/-- Heterogeneous history-last transport of the actual measure-kernel product. -/
theorem map_compProd_comap_globalLast {H A B : Type*} [MeasurableSpace H]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure H) [IsFiniteMeasure μ]
    (f : H → A) (hf : Measurable f) (k : Kernel A B) [IsMarkovKernel k] :
    (μ ⊗ₘ k.comap f hf).map (fun z ↦ (f z.1, z.2)) = (μ.map f) ⊗ₘ k := by
  have hm : Measurable (fun z : H × B ↦ (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- The actual adjacent joint law is the last-coordinate marginal times its Markov transition. -/
theorem globalTrajectoryLaw_adjacent (ν0 : Measure (X 0)) [IsProbabilityMeasure ν0]
    (n : ℕ) :
    ((globalTrajectoryLaw κ ν0).map (fun x ↦ x n)) ⊗ₘ κ n =
      (globalTrajectoryLaw κ ν0).map (fun x ↦ (x n, x (n + 1))) := by
  let μ : Measure (Π n, X n) := globalTrajectoryLaw κ ν0
  let f : ((i : Finset.Iic n) → X i) → X n :=
    fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hf : Measurable f := measurable_pi_apply _
  have h : μ.map (frestrictLe n) ⊗ₘ globalHistoryKernel κ n =
      μ.map (fun x ↦ (frestrictLe n x, x (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := ν0) (κ := globalHistoryKernel κ) (a := n)
  have hm := congrArg
    (fun η : Measure (((i : Finset.Iic n) → X i) × X (n + 1)) ↦
      η.map (fun z ↦ (f z.1, z.2))) h
  have ht :
      (μ.map (frestrictLe n) ⊗ₘ globalHistoryKernel κ n).map (fun z ↦ (f z.1, z.2)) =
        ((μ.map (frestrictLe n)).map f) ⊗ₘ κ n :=
    map_compProd_comap_globalLast (μ.map (frestrictLe n)) f hf (κ n)
  let a : (Π i, X i) → (((i : Finset.Iic n) → X i) × X (n + 1)) :=
    fun x ↦ (frestrictLe n x, x (n + 1))
  let b : (((i : Finset.Iic n) → X i) × X (n + 1)) → X n × X (n + 1) :=
    fun z ↦ (f z.1, z.2)
  have ha : Measurable a := (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hb : Measurable b := (hf.comp measurable_fst).prodMk measurable_snd
  have hfcomp : f ∘ frestrictLe n = (fun x : Π i, X i ↦ x n) := rfl
  have hbcomp : b ∘ a = (fun x : Π i, X i ↦ (x n, x (n + 1))) := rfl
  have hl : (μ.map (frestrictLe n)).map f = μ.map (fun x ↦ x n) :=
    (Measure.map_map hf (measurable_frestrictLe n)).trans
      (congrArg (fun g ↦ μ.map g) hfcomp)
  have hr : (μ.map a).map b = μ.map (fun x ↦ (x n, x (n + 1))) :=
    (Measure.map_map hb ha).trans (congrArg (fun g ↦ μ.map g) hbcomp)
  exact (congrArg (fun η : Measure (X n) ↦ η ⊗ₘ κ n) hl.symm).trans
    ((ht.symm.trans hm).trans hr)

/-- The actual trajectory starts with the GIVEN initial probability. -/
theorem globalTrajectoryLaw_zero (ν0 : Measure (X 0)) [IsProbabilityMeasure ν0] :
    (globalTrajectoryLaw κ ν0).map (fun x ↦ x 0) = ν0 := by
  let e := (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ X i)).symm
  have hp : (globalTrajectoryLaw κ ν0).map (frestrictLe 0) = ν0.map e := by
    rw [globalTrajectoryLaw, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le (κ := globalHistoryKernel κ) (a := 0) (b := 0) le_rfl,
      Measure.deterministic_comp_eq_map,
      Measure.map_map (measurable_frestrictLe₂ _) e.measurable]
    congr 1
  have he := congrArg (fun η : Measure ((i : Finset.Iic (0 : ℕ)) → X i) ↦
    η.map (fun x ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)) hp
  rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0),
    Measure.map_map (measurable_pi_apply _) e.measurable] at he
  have hev : (fun x ↦ (e x) ⟨0, Finset.mem_Iic.mpr le_rfl⟩) = (id : X 0 → X 0) := by
    funext x
    exact e.symm_apply_apply x
  change (globalTrajectoryLaw κ ν0).map (fun x ↦ x 0) =
    ν0.map (fun x ↦ (e x) ⟨0, Finset.mem_Iic.mpr le_rfl⟩) at he
  rw [hev, Measure.map_id] at he
  exact he

/-- Marginals are DERIVED inductively from actual one-step law identities. -/
theorem globalTrajectoryLaw_marginals (ν : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hstep : ∀ n, κ n ∘ₘ ν n = ν (n + 1)) :
    ∀ n, (globalTrajectoryLaw κ (ν 0)).map (fun x ↦ x n) = ν n := by
  intro n
  induction n with
  | zero => exact globalTrajectoryLaw_zero κ (ν 0)
  | succ n ih =>
    have hj := globalTrajectoryLaw_adjacent κ (ν 0) n
    rw [ih] at hj
    calc
      (globalTrajectoryLaw κ (ν 0)).map (fun x ↦ x (n + 1)) =
          ((globalTrajectoryLaw κ (ν 0)).map (fun x ↦ (x n, x (n + 1)))).snd :=
        (Measure.snd_map_prodMk (X := fun x : Π i, X i ↦ x n)
          (Y := fun x : Π i, X i ↦ x (n + 1))
          (measurable_pi_apply _) (measurable_pi_apply _)).symm
      _ = (ν n ⊗ₘ κ n).snd := congrArg Measure.snd hj.symm
      _ = κ n ∘ₘ ν n := Measure.snd_compProd _ _
      _ = ν (n + 1) := hstep n

end CountableTrajectory

/-- A countable increasing exhaustion by strictly positive ball radii. -/
def weightedGlobalRadius (n : ℕ) : ℝ := (n + 1 : ℕ)

/-- Every exhaustion radius is strictly positive, so no scaling denominator vanishes. -/
theorem weightedGlobalRadius_pos (n : ℕ) : 0 < weightedGlobalRadius n := by
  unfold weightedGlobalRadius
  exact_mod_cast Nat.succ_pos n

/-- The exhaustion balls are nested by the actual order of their radii. -/
theorem weightedGlobalRadius_mono : Monotone weightedGlobalRadius := by
  intro m n h
  unfold weightedGlobalRadius
  exact_mod_cast Nat.succ_le_succ h

/-- The actual state at each time is the continuous-path space of its compact ball. -/
@[reducible]
def weightedGlobalState (n : ℕ) := C(Metric.closedBall (0 : E) (weightedGlobalRadius n), ℝ)

/-- Continuous restriction from the next compact-path space to the current one. -/
noncomputable def weightedGlobalRestriction (n : ℕ) :
    C(weightedGlobalState (E := E) (n + 1), weightedGlobalState (E := E) n) :=
  ⟨globalBallRestriction (weightedGlobalRadius_mono (Nat.le_succ n)),
    (globalBallRestriction (E := E) (weightedGlobalRadius_mono (Nat.le_succ n))).continuous⟩

section WeightedTrajectory

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ))

/-- Common-radius mapped compact measure at an exhaustion radius. Whole-profile
measurability below identifies it with the actual profile law. -/
noncomputable def weightedGlobalCompactLaw (n : ℕ) : Measure (weightedGlobalState (E := E) n) :=
  scaledGlobalBallLaw P U (weightedGlobalRadius n) (weightedGlobalRadius_pos n)

/-- The actual compact law is finite before its conditional kernel is constructed. -/
instance isFiniteMeasure_weightedGlobalCompactLaw (n : ℕ) :
    IsFiniteMeasure (weightedGlobalCompactLaw P U n) := by
  unfold weightedGlobalCompactLaw
  infer_instance

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The measurable whole unit profile gives a genuine probability at every radius. -/
theorem isProbabilityMeasure_weightedGlobalCompactLaw (hUm : Measurable U) (n : ℕ) :
    IsProbabilityMeasure (weightedGlobalCompactLaw P U n) :=
  isProbabilityMeasure_scaledGlobalBallLaw P U hUm _ _

/-- ACTUAL Markov transition, derived by disintegrating the next-law restriction graph. -/
noncomputable def weightedGlobalTransition (n : ℕ) :
    Kernel (weightedGlobalState (E := E) n) (weightedGlobalState (E := E) (n + 1)) :=
  globalRestrictionKernel (weightedGlobalCompactLaw P U (n + 1)) (weightedGlobalRestriction n)

/-- The actual graph disintegration is Markov at every base state. -/
instance isMarkovKernel_weightedGlobalTransition (n : ℕ) :
    IsMarkovKernel (weightedGlobalTransition P U n) := by
  unfold weightedGlobalTransition
  infer_instance

omit [BorelSpace E] in
/-- Restriction LAW compatibility DERIVES the next marginal of the actual transition. -/
theorem weightedGlobalTransition_step (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) (n : ℕ) :
    weightedGlobalTransition P U n ∘ₘ weightedGlobalCompactLaw P U n =
      weightedGlobalCompactLaw P U (n + 1) := by
  have hc : (weightedGlobalCompactLaw P U (n + 1)).map (weightedGlobalRestriction n) =
      weightedGlobalCompactLaw P U n :=
    scaledGlobalBallLaw_restrict P U hUm hG (weightedGlobalRadius_pos n)
      (weightedGlobalRadius_pos (n + 1)) (weightedGlobalRadius_mono (Nat.le_succ n))
  have hd := globalRestrictionKernel_disintegrate (weightedGlobalCompactLaw P U (n + 1))
    (weightedGlobalRestriction n)
  rw [hc] at hd
  have hs := congrArg Measure.snd hd
  rw [Measure.snd_compProd, globalRestrictionJoint_snd] at hs
  exact hs

/-- Countable trajectory measure formed from the derived graph transitions and initial
compact measure. The probability and actual marginal laws are proved below. -/
noncomputable def weightedGlobalTrajectoryLaw : Measure (Π n, weightedGlobalState (E := E) n) :=
  globalTrajectoryLaw (weightedGlobalTransition P U) (weightedGlobalCompactLaw P U 0)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The ACTUAL compact-profile trajectory law is a probability. -/
theorem isProbabilityMeasure_weightedGlobalTrajectoryLaw (hUm : Measurable U) :
    IsProbabilityMeasure (weightedGlobalTrajectoryLaw P U) := by
  let := isProbabilityMeasure_weightedGlobalCompactLaw P U hUm 0
  unfold weightedGlobalTrajectoryLaw
  infer_instance

omit [BorelSpace E] in
/-- Every trajectory marginal is DERIVED to equal its actual common-radius compact law. -/
theorem weightedGlobalTrajectoryLaw_marginal (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) (n : ℕ) :
    (weightedGlobalTrajectoryLaw P U).map (fun x ↦ x n) = weightedGlobalCompactLaw P U n := by
  let : ∀ n, IsProbabilityMeasure (weightedGlobalCompactLaw P U n) :=
    fun n ↦ isProbabilityMeasure_weightedGlobalCompactLaw P U hUm n
  exact globalTrajectoryLaw_marginals (weightedGlobalTransition P U)
    (weightedGlobalCompactLaw P U) (weightedGlobalTransition_step P U hUm hG) n

omit [BorelSpace E] in
/-- The adjacent joint law is the ACTUAL restriction graph, not an assumed compatible coupling. -/
theorem weightedGlobalTrajectoryLaw_adjacent (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) (n : ℕ) :
    (weightedGlobalTrajectoryLaw P U).map (fun x ↦ (x n, x (n + 1))) =
      globalRestrictionJoint (weightedGlobalCompactLaw P U (n + 1))
        (weightedGlobalRestriction n) := by
  let := isProbabilityMeasure_weightedGlobalCompactLaw P U hUm 0
  have ha := globalTrajectoryLaw_adjacent (weightedGlobalTransition P U)
    (weightedGlobalCompactLaw P U 0) n
  change (weightedGlobalTrajectoryLaw P U).map (fun x ↦ x n) ⊗ₘ weightedGlobalTransition P U n =
    (weightedGlobalTrajectoryLaw P U).map (fun x ↦ (x n, x (n + 1))) at ha
  rw [weightedGlobalTrajectoryLaw_marginal P U hUm hG n] at ha
  have hc : (weightedGlobalCompactLaw P U (n + 1)).map (weightedGlobalRestriction n) =
      weightedGlobalCompactLaw P U n :=
    scaledGlobalBallLaw_restrict P U hUm hG (weightedGlobalRadius_pos n)
      (weightedGlobalRadius_pos (n + 1)) (weightedGlobalRadius_mono (Nat.le_succ n))
  exact ha.symm.trans (by
    rw [← hc]
    exact globalRestrictionKernel_disintegrate _ _)

omit [BorelSpace E] in
/-- One countable full event carries ALL adjacent graph identities of the ACTUAL trajectory.
No conditional graph equality at every base state or uncountable null union is used. -/
theorem ae_weightedGlobalTrajectory_coherent (hUm : Measurable U) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) :
    ∀ᵐ x ∂weightedGlobalTrajectoryLaw P U, ∀ n,
      weightedGlobalRestriction n (x (n + 1)) = x n := by
  apply ae_all_iff.2
  intro n
  have hp : Measurable (fun x : Π i, weightedGlobalState (E := E) i ↦
      (x n, x (n + 1))) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hg : MeasurableSet {z : weightedGlobalState (E := E) n ×
      weightedGlobalState (E := E) (n + 1) | weightedGlobalRestriction n z.2 = z.1} :=
    measurableSet_eq_fun ((weightedGlobalRestriction n).continuous.measurable.comp measurable_snd)
      measurable_fst
  apply (ae_map_iff hp.aemeasurable hg).1
  rw [weightedGlobalTrajectoryLaw_adjacent P U hUm hG n]
  exact globalRestrictionJoint_ae _ _

end WeightedTrajectory


section GlobalGluing

private def weightedOrigin (n : ℕ) : Metric.closedBall (0 : E) (weightedGlobalRadius n) :=
  ⟨0, by simp only [Metric.mem_closedBall, dist_self]; exact (weightedGlobalRadius_pos n).le⟩

private def coherentWeightedProfiles : Set (Π n, weightedGlobalState (E := E) n) :=
  {x | ∀ n, weightedGlobalRestriction n (x (n + 1)) = x n ∧ x n (weightedOrigin n) = 0}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem measurableSet_coherentWeightedProfiles :
    MeasurableSet (coherentWeightedProfiles (E := E)) := by
  simp only [coherentWeightedProfiles, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hn : Measurable (fun x : Π i, weightedGlobalState (E := E) i ↦ x n) :=
    measurable_pi_apply _
  have hn1 : Measurable (fun x : Π i, weightedGlobalState (E := E) i ↦ x (n + 1)) :=
    measurable_pi_apply _
  have hc : MeasurableSet {x : Π i, weightedGlobalState (E := E) i |
      weightedGlobalRestriction n (x (n + 1)) = x n} :=
    measurableSet_eq_fun ((weightedGlobalRestriction n).continuous.measurable.comp hn1) hn
  have hz : MeasurableSet {x : Π i, weightedGlobalState (E := E) i |
      x n (weightedOrigin n) = 0} :=
    measurableSet_eq_fun ((continuous_eval_const (weightedOrigin n)).measurable.comp hn)
      measurable_const
  exact hc.inter hz

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem zero_mem_coherentWeightedProfiles :
    (0 : Π n, weightedGlobalState (E := E) n) ∈ coherentWeightedProfiles := by
  intro n
  constructor
  · ext s
    rfl
  · rfl

private noncomputable def repairWeightedProfiles (x : Π n, weightedGlobalState (E := E) n) :
    Π n, weightedGlobalState (E := E) n := by
  classical
  exact coherentWeightedProfiles.piecewise id (fun _ ↦ 0) x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem measurable_repairWeightedProfiles :
    Measurable (repairWeightedProfiles (E := E)) := by
  classical
  exact measurable_id.piecewise measurableSet_coherentWeightedProfiles measurable_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem repairWeightedProfiles_mem (x : Π n, weightedGlobalState (E := E) n) :
    repairWeightedProfiles x ∈ coherentWeightedProfiles := by
  classical
  by_cases hx : x ∈ coherentWeightedProfiles
  · simp only [repairWeightedProfiles, Set.piecewise, hx, ite_true, id_eq]
  · simpa only [repairWeightedProfiles, Set.piecewise, hx, ite_false] using
      (zero_mem_coherentWeightedProfiles (E := E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem repairWeightedProfiles_eq {x : Π n, weightedGlobalState (E := E) n}
    (hx : x ∈ coherentWeightedProfiles) : repairWeightedProfiles x = x := by
  classical
  simp only [repairWeightedProfiles, Set.piecewise, hx, ite_true, id_eq]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coherentWeightedProfiles_eval_le (x : Π n, weightedGlobalState (E := E) n)
    (hx : x ∈ coherentWeightedProfiles) {m n : ℕ} (hmn : m ≤ n)
    (s : Metric.closedBall (0 : E) (weightedGlobalRadius m)) :
    x n ⟨s.1, Metric.closedBall_subset_closedBall (weightedGlobalRadius_mono hmn) s.2⟩ =
      x m s := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hs := congrArg (fun f : weightedGlobalState (E := E) n ↦
      f ⟨s.1, Metric.closedBall_subset_closedBall (weightedGlobalRadius_mono hmn) s.2⟩) (hx n).1
    exact hs.trans ih

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coherentWeightedProfiles_agree (x : Π n, weightedGlobalState (E := E) n)
    (hx : x ∈ coherentWeightedProfiles) (i j : ℕ) (s : E)
    (hsi : s ∈ Metric.closedBall (0 : E) (weightedGlobalRadius i))
    (hsj : s ∈ Metric.closedBall (0 : E) (weightedGlobalRadius j)) :
    x i ⟨s, hsi⟩ = x j ⟨s, hsj⟩ := by
  rcases le_total i j with hij | hji
  · exact (coherentWeightedProfiles_eval_le x hx hij ⟨s, hsi⟩).symm
  · exact coherentWeightedProfiles_eval_le x hx hji ⟨s, hsj⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weightedGlobalBall_cover :
    ∀ s : E, ∃ n, Metric.closedBall (0 : E) (weightedGlobalRadius n) ∈ 𝓝 s := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt ‖s‖
  have hn1 : (n : ℝ) < weightedGlobalRadius n := by
    simpa only [weightedGlobalRadius, Nat.cast_add, Nat.cast_one] using lt_add_one (n : ℝ)
  have hs : s ∈ Metric.ball (0 : E) (weightedGlobalRadius n) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans hn1
  exact ⟨n, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) Metric.ball_subset_closedBall⟩

/-- A WHOLE global continuous profile. One measurable common coherence event is used;
the entire incoherent trajectory is repaired to zero, not coordinatewise on varying null sets. -/
noncomputable def weightedGlobalGlue (x : Π n, weightedGlobalState (E := E) n) : C(E, ℝ) :=
  ContinuousMap.liftCover (fun n ↦ Metric.closedBall (0 : E) (weightedGlobalRadius n))
    (repairWeightedProfiles x) (coherentWeightedProfiles_agree _ (repairWeightedProfiles_mem x))
    weightedGlobalBall_cover

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weightedGlobalGlue_apply (x : Π n, weightedGlobalState (E := E) n) (n : ℕ)
    (s : Metric.closedBall (0 : E) (weightedGlobalRadius n)) :
    weightedGlobalGlue x s.1 = repairWeightedProfiles x n s :=
  ContinuousMap.liftCover_coe
    (S := fun n : ℕ ↦ Metric.closedBall (0 : E) (weightedGlobalRadius n))
    (φ := repairWeightedProfiles x)
    (hφ := coherentWeightedProfiles_agree _ (repairWeightedProfiles_mem x))
    (hS := weightedGlobalBall_cover) (i := n) s

omit [MeasurableSpace E] [BorelSpace E] in
/-- The WHOLE compact-open Borel profile map is measurable. This is the continuous-map
criterion, not a promotion of coordinate measurability into the global LInf norm Borel sigma. -/
theorem measurable_weightedGlobalGlue : Measurable (weightedGlobalGlue (E := E)) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  obtain ⟨n, hn⟩ := weightedGlobalBall_cover (E := E) s
  let b : Metric.closedBall (0 : E) (weightedGlobalRadius n) := ⟨s, mem_of_mem_nhds hn⟩
  have he : Measurable (fun f : weightedGlobalState (E := E) n ↦ f b) :=
    (continuous_eval_const b).measurable
  have hf : (fun x : Π i, weightedGlobalState (E := E) i ↦ weightedGlobalGlue x s) =
      (fun x ↦ repairWeightedProfiles x n b) :=
    funext fun x ↦ weightedGlobalGlue_apply x n b
  rw [hf]
  exact he.comp ((measurable_pi_apply _).comp measurable_repairWeightedProfiles)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every repaired global path is zero at the origin, including off the full-probability event. -/
theorem weightedGlobalGlue_zero (x : Π n, weightedGlobalState (E := E) n) :
    weightedGlobalGlue x 0 = 0 := by
  exact (weightedGlobalGlue_apply x 0 (weightedOrigin 0)).trans
    ((repairWeightedProfiles_mem x) 0).2

/-- Continuous restriction of a global compact-open path to a compact ball.
No global sup norm or globally bounded function space is introduced. -/
def globalProfileRestriction (r : ℝ) : C(E, ℝ) →L[ℝ] C(Metric.closedBall (0 : E) r, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weightedGlobalGlue_restrict (x : Π n, weightedGlobalState (E := E) n) (n : ℕ) :
    globalProfileRestriction (weightedGlobalRadius n) (weightedGlobalGlue x) =
      repairWeightedProfiles x n := by
  ext s
  exact weightedGlobalGlue_apply x n s

section GluingLaw

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P] in
private theorem ae_weightedGlobalCompactLaw_zero (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) (n : ℕ) :
    ∀ᵐ f ∂weightedGlobalCompactLaw P U n, f (weightedOrigin n) = 0 := by
  have hm : Measurable (fun p ↦ scaledGlobalBallPath (weightedGlobalRadius n)
      (weightedGlobalRadius_pos n) (U p)) :=
    (scaledGlobalBallPath _ _).continuous.measurable.comp hUm
  have hz : globalBallNormalize (weightedGlobalRadius n) (weightedGlobalRadius_pos n)
      (weightedOrigin (E := E) n) = ⟨0, by simp⟩ := by
    apply Subtype.ext
    change (weightedGlobalRadius n)⁻¹ • (0 : E) = 0
    exact smul_zero _
  change ∀ᵐ f ∂P.map (fun p ↦ scaledGlobalBallPath (weightedGlobalRadius n)
    (weightedGlobalRadius_pos n) (U p)), f (weightedOrigin n) = 0
  have hzm : MeasurableSet {f : weightedGlobalState (E := E) n | f (weightedOrigin n) = 0} :=
    measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const
  apply (ae_map_iff hm.aemeasurable hzm).2
  exact ae_of_all _ fun p ↦ by
    rw [scaledGlobalBallPath_apply, hz, hU0 p, mul_zero]

omit [BorelSpace E] in
private theorem ae_weightedGlobalTrajectory_zero (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) :
    ∀ᵐ x ∂weightedGlobalTrajectoryLaw P U, ∀ n, x n (weightedOrigin n) = 0 := by
  apply ae_all_iff.2
  intro n
  have hz : ∀ᵐ f ∂(weightedGlobalTrajectoryLaw P U).map (fun x ↦ x n),
      f (weightedOrigin n) = 0 := by
    rw [weightedGlobalTrajectoryLaw_marginal P U hUm hG n]
    exact ae_weightedGlobalCompactLaw_zero P U hUm hU0 n
  have hp : Measurable (fun x : Π i, weightedGlobalState (E := E) i ↦ x n) :=
    measurable_pi_apply _
  have hzm : MeasurableSet {f : weightedGlobalState (E := E) n | f (weightedOrigin n) = 0} :=
    measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const
  exact (ae_map_iff hp.aemeasurable hzm).1 hz

omit [BorelSpace E] in
private theorem ae_mem_coherentWeightedProfiles (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) :
    ∀ᵐ x ∂weightedGlobalTrajectoryLaw P U, x ∈ coherentWeightedProfiles := by
  filter_upwards [ae_weightedGlobalTrajectory_coherent P U hUm hG,
    ae_weightedGlobalTrajectory_zero P U hUm hU0 hG] with x hc hz
  intro n
  exact ⟨hc n, hz n⟩

omit [BorelSpace E] in
/-- The ACTUAL global profile law restricts to the SAME common-radius compact law at every
exhaustion ball. The proof uses one measurable common repair with probability one. -/
theorem map_weightedGlobalGlue_restriction (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) (n : ℕ) :
    ((weightedGlobalTrajectoryLaw P U).map weightedGlobalGlue).map
      (globalProfileRestriction (weightedGlobalRadius n)) = weightedGlobalCompactLaw P U n := by
  rw [Measure.map_map (globalProfileRestriction _).continuous.measurable
    measurable_weightedGlobalGlue]
  have he : (globalProfileRestriction (weightedGlobalRadius n) ∘ weightedGlobalGlue) =ᵐ[
      weightedGlobalTrajectoryLaw P U] (fun x ↦ x n) := by
    filter_upwards [ae_mem_coherentWeightedProfiles P U hUm hU0 hG] with x hx
    exact (weightedGlobalGlue_restrict x n).trans
      (congrArg (fun y ↦ y n) (repairWeightedProfiles_eq hx))
  rw [Measure.map_congr he]
  exact weightedGlobalTrajectoryLaw_marginal P U hUm hG n

end GluingLaw
end GlobalGluing


section FullGlobalLaws

omit [BorelSpace E]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ))

/-- The global law matches the SAME actual common-radius compact law at EVERY positive radius.
This is equality in law after a new compatible realization, not a radial path identity. -/
theorem map_weightedGlobalGlue_ball (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (r : ℝ) (hr : 0 < r) :
    ((weightedGlobalTrajectoryLaw P U).map weightedGlobalGlue).map (globalProfileRestriction r) =
      scaledGlobalBallLaw P U r hr := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hnr : r ≤ weightedGlobalRadius n := by
    have h1 : (n : ℝ) ≤ weightedGlobalRadius n := by
      simp only [weightedGlobalRadius, Nat.cast_add, Nat.cast_one]
      linarith
    exact hn.le.trans h1
  let μ := (weightedGlobalTrajectoryLaw P U).map weightedGlobalGlue
  have hf : (globalBallRestriction hnr) ∘ globalProfileRestriction (weightedGlobalRadius n) =
      globalProfileRestriction (E := E) r := by
    funext f
    ext b
    rfl
  have hm : (μ.map (globalProfileRestriction (weightedGlobalRadius n))).map
      (globalBallRestriction hnr) = μ.map (globalProfileRestriction r) :=
    (Measure.map_map (globalBallRestriction hnr).continuous.measurable
      (globalProfileRestriction (weightedGlobalRadius n)).continuous.measurable).trans
      (congrArg (fun g ↦ μ.map g) hf)
  calc
    μ.map (globalProfileRestriction r) =
        (μ.map (globalProfileRestriction (weightedGlobalRadius n))).map
          (globalBallRestriction hnr) := hm.symm
    _ = (weightedGlobalCompactLaw P U n).map (globalBallRestriction hnr) :=
      congrArg (fun ν ↦ ν.map (globalBallRestriction hnr))
        (map_weightedGlobalGlue_restriction P U hUm hU0 hG n)
    _ = scaledGlobalBallLaw P U r hr :=
      scaledGlobalBallLaw_restrict P U hUm hG hr (weightedGlobalRadius_pos n) hnr

/-- ALL finite vectors of the ACTUAL global realization have the full correlated Gaussian law.
A single common ball contains the whole tuple; coordinatewise Gaussianity is not substituted. -/
theorem weightedGlobalGlue_finiteLaw (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (k : ℕ) (c : Fin k → E) :
    (weightedGlobalTrajectoryLaw P U).map
      (fun x ↦ (WithLp.toLp 2 fun j ↦ weightedGlobalGlue x (c j) :
        EuclideanSpace ℝ (Fin k))) =
      multivariateGaussian 0
        (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j)) := by
  obtain ⟨r, hr, hc⟩ := exists_commonWeightedRadius c
  let cr : Fin k → Metric.closedBall (0 : E) r := fun j ↦ ⟨c j, hc j⟩
  let V : C(E, ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun f ↦ WithLp.toLp 2 fun j ↦ f (c j)
  let Vr : C(Metric.closedBall (0 : E) r, ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun f ↦ WithLp.toLp 2 fun j ↦ f (cr j)
  have hV : Measurable V := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ continuous_eval_const (c j))).measurable
  have hVr : Measurable Vr := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ continuous_eval_const (cr j))).measurable
  let μ := (weightedGlobalTrajectoryLaw P U).map weightedGlobalGlue
  have hf : Vr ∘ globalProfileRestriction r = V := by
    funext f
    ext j
    rfl
  have hm : (μ.map (globalProfileRestriction r)).map Vr = μ.map V :=
    (Measure.map_map hVr (globalProfileRestriction r).continuous.measurable).trans
      (congrArg (fun g ↦ μ.map g) hf)
  have hb : μ.map V = multivariateGaussian 0
      (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j)) :=
    hm.symm.trans ((congrArg (fun ν ↦ ν.map Vr)
      (map_weightedGlobalGlue_ball P U hUm hU0 hG r hr)).trans
      (scaledGlobalBallLaw_finite P U hUm hG r hr k cr))
  have hg : μ.map V = (weightedGlobalTrajectoryLaw P U).map
      (fun x ↦ (WithLp.toLp 2 fun j ↦ weightedGlobalGlue x (c j) :
        EuclideanSpace ℝ (Fin k))) :=
    Measure.map_map hV measurable_weightedGlobalGlue
  exact hg.symm.trans hb

end FullGlobalLaws

private theorem centeredGaussian_of_finiteVectorLaws {T A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {G : T → A → ℝ} {K : T → T → ℝ}
    (hGm : ∀ t, Measurable (G t))
    (hK : ∀ (k : ℕ) (c : Fin k → T), (Matrix.of fun i j ↦ K (c i) (c j)).PosSemidef)
    (hF : ∀ (k : ℕ) (c : Fin k → T),
      μ.map (fun a ↦ (WithLp.toLp 2 fun j ↦ G (c j) a : EuclideanSpace ℝ (Fin k))) =
        multivariateGaussian 0 (Matrix.of fun i j ↦ K (c i) (c j))) :
    IsCenteredGaussianProcess G K μ := by
  have hv (k : ℕ) (c : Fin k → T) : HasGaussianLaw
      (fun a ↦ (WithLp.toLp 2 fun j ↦ G (c j) a : EuclideanSpace ℝ (Fin k))) μ := by
    refine ⟨?_, ?_⟩
    · exact ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun j ↦ hGm (c j))).aemeasurable
    · rw [hF]
      infer_instance
  have hg : IsGaussianProcess G μ := by
    refine ⟨?_⟩
    intro I
    classical
    let e := I.equivFin
    let c : Fin I.card → T := fun j ↦ (e.symm j : T)
    let L0 : (Fin I.card → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x (e i)
        map_add' x y := by ext; simp
        map_smul' r x := by ext; simp }
    let L := L0.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin I.card ↦ ℝ)).toContinuousLinearMap
    have h := (hv _ c).map_fun L
    convert h using 1
    funext a i
    simp [L, L0, c]
  refine ⟨hg, ?_, ?_⟩
  · intro t
    have hm := (hv 1 (![t] : Fin 1 → T)).aemeasurable
    have h1 : (∫ a, G t a ∂μ) = ∫ v, v 0 ∂μ.map
        (fun a ↦ (WithLp.toLp 2 fun j ↦ G ((![t] : Fin 1 → T) j) a :
          EuclideanSpace ℝ (Fin 1))) :=
      (integral_map (f := fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hm (by fun_prop)).symm
    have h2 := (measurePreserving_eval_multivariateGaussian (μ := 0)
      (hK 1 (![t] : Fin 1 → T)) (i := 0)).map_eq
    rw [h1, hF 1 (![t] : Fin 1 → T)]
    have h3 := integral_map
      (μ := multivariateGaussian 0 (Matrix.of fun i j ↦ K ((![t] : Fin 1 → T) i) (![t] j)))
      (φ := fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (by fun_prop) (f := fun y : ℝ ↦ y)
      aestronglyMeasurable_id
    rw [h2, integral_id_gaussianReal] at h3
    simpa using h3.symm
  · intro s t
    have hm := (hv 2 (![s, t] : Fin 2 → T)).aemeasurable
    have h := covariance_eval_multivariateGaussian (μ := 0)
      (hK 2 (![s, t] : Fin 2 → T)) 0 1
    rw [← hF 2 (![s, t] : Fin 2 → T), covariance_map (by fun_prop) (by fun_prop) hm] at h
    simpa [Function.comp_def] using h

section GlobalGaussianMoments

omit [BorelSpace E]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : Ω → C(Metric.closedBall (0 : E) 1, ℝ))

/-- The ACTUAL global realization is a FULL centred Gaussian process with ALL weighted
cross-covariances. Its finite laws and probability are derived from the compatible joint law. -/
theorem centeredGaussian_weightedGlobalGlue (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P) :
    IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
      (WeightedGaussian.gaussianWeightedCov Q w) (weightedGlobalTrajectoryLaw P U) := by
  let := isProbabilityMeasure_weightedGlobalTrajectoryLaw P U hUm
  apply centeredGaussian_of_finiteVectorLaws
    (fun s ↦ (continuous_eval_const s).measurable.comp measurable_weightedGlobalGlue)
  · intro k c
    obtain ⟨r, hr, hc⟩ := exists_commonWeightedRadius c
    exact (centeredGaussian_scaledGlobalBallPath hG r hr).posSemidef (fun j ↦ ⟨c j, hc j⟩)
  · exact weightedGlobalGlue_finiteLaw P U hUm hU0 hG

/-- Proper ACTUAL full-ball supremum squared under the NEW process law is transported
from the SAME unit-profile moment. This is not a global boundedness assertion. -/
theorem integrable_weightedGlobalGlue_ballSup_sq (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) (hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) P)
    {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (r : ℝ) (hr : 0 < r) :
    Integrable (fun x ↦ (⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1|) ^ 2)
      (weightedGlobalTrajectoryLaw P U) := by
  have hm : Measurable (globalProfileRestriction (E := E) r ∘ weightedGlobalGlue (E := E)) :=
    (globalProfileRestriction r).continuous.measurable.comp measurable_weightedGlobalGlue
  have he : (weightedGlobalTrajectoryLaw P U).map
      (globalProfileRestriction (E := E) r ∘ weightedGlobalGlue (E := E)) =
      scaledGlobalBallLaw P U r hr := by
    exact (Measure.map_map (globalProfileRestriction r).continuous.measurable
      measurable_weightedGlobalGlue).symm.trans (map_weightedGlobalGlue_ball P U hUm hU0 hG r hr)
  have hi : Integrable (fun f : C(Metric.closedBall (0 : E) r, ℝ) ↦ ‖f‖ ^ 2)
      ((weightedGlobalTrajectoryLaw P U).map
        (globalProfileRestriction (E := E) r ∘ weightedGlobalGlue (E := E))) := by
    rw [he]
    exact integrable_norm_sq_scaledGlobalBallLaw P U hUm hU2 r hr
  have hb := hi.comp_measurable hm
  apply hb.congr
  apply ae_of_all
  intro x
  have hn : ‖globalProfileRestriction r (weightedGlobalGlue x)‖ =
      ⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    congr 1
  exact congrArg (fun z : ℝ ↦ z ^ 2) hn

/-- The full-ball second moment scales in LAW by r, with the actual unit supremum moment.
Properness is supplied by the SAME unit norm2 hypothesis, not by a totalized integral shortcut. -/
theorem integral_weightedGlobalGlue_ballSup_sq (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) (hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) P)
    {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    (r : ℝ) (hr : 0 < r) :
    Integrable (fun x ↦ (⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1|) ^ 2)
      (weightedGlobalTrajectoryLaw P U) ∧
    (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1|) ^ 2
      ∂weightedGlobalTrajectoryLaw P U) = r * ∫ p, ‖U p‖ ^ 2 ∂P := by
  refine ⟨integrable_weightedGlobalGlue_ballSup_sq P U hUm hU0 hU2 hG r hr, ?_⟩
  have hn (x) : ‖globalProfileRestriction r (weightedGlobalGlue x)‖ =
      ⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    congr 1
  have hm : Measurable (globalProfileRestriction (E := E) r ∘ weightedGlobalGlue (E := E)) :=
    (globalProfileRestriction r).continuous.measurable.comp measurable_weightedGlobalGlue
  have he : (weightedGlobalTrajectoryLaw P U).map
      (globalProfileRestriction (E := E) r ∘ weightedGlobalGlue (E := E)) =
      scaledGlobalBallLaw P U r hr :=
    (Measure.map_map (globalProfileRestriction r).continuous.measurable
      measurable_weightedGlobalGlue).symm.trans (map_weightedGlobalGlue_ball P U hUm hU0 hG r hr)
  have hi := integral_map (μ := weightedGlobalTrajectoryLaw P U) hm.aemeasurable
    (f := fun f : C(Metric.closedBall (0 : E) r, ℝ) ↦ ‖f‖ ^ 2)
    (measurable_norm.pow_const 2).aestronglyMeasurable
  have hswap : (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1|) ^ 2
      ∂weightedGlobalTrajectoryLaw P U) =
      ∫ x, ‖globalProfileRestriction r (weightedGlobalGlue x)‖ ^ 2
        ∂weightedGlobalTrajectoryLaw P U := integral_congr_ae (ae_of_all _ fun x ↦
          (congrArg (fun z : ℝ ↦ z ^ 2) (hn x)).symm)
  exact hswap.trans (hi.symm.trans (by
    rw [he]
    exact integral_norm_sq_scaledGlobalBallLaw P U hUm r hr))

omit [MeasurableSpace E] in
/-- The WHOLE compact-open global continuous-path law is tight. Finite-dimensional E
supplies the actual Polish continuous-map topology; no global LInf norm law is used. -/
theorem tight_weightedGlobalGlueLaw (hUm : Measurable U) :
    IsTightMeasureSet {(weightedGlobalTrajectoryLaw P U).map weightedGlobalGlue} := by
  let := isProbabilityMeasure_weightedGlobalTrajectoryLaw P U hUm
  exact isTightMeasureSet_singleton_of_innerRegular


/-- Every ACTUAL compact-index supremum squared is proper, including the empty compact set.
The proof uses its continuous-map norm and domination by a positive-radius ball; no global
boundedness or supplied envelope moment is assumed. -/
theorem integrable_weightedGlobalGlue_compactSup_sq (hUm : Measurable U)
    (hU0 : ∀ p, U p ⟨0, by simp⟩ = 0) (hU2 : Integrable (fun p ↦ ‖U p‖ ^ 2) P)
    {Q : Measure E} {w : E → ℝ}
    (hG : IsCenteredGaussianProcess (fun s ω ↦ U ω s)
      (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1) P)
    {K : Set E} (hK : IsCompact K) :
    Integrable (fun x ↦ (⨆ b : K, |weightedGlobalGlue x b.1|) ^ 2)
      (weightedGlobalTrajectoryLaw P U) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  let V : C(E, ℝ) →L[ℝ] C(K, ℝ) :=
    ContinuousMap.compCLM ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩
  have hVm : Measurable (fun x : Π n, weightedGlobalState (E := E) n ↦
      V (weightedGlobalGlue x)) := V.continuous.measurable.comp measurable_weightedGlobalGlue
  have hBall := integrable_weightedGlobalGlue_ballSup_sq P U hUm hU0 hU2 hG r hr
  have hNorm : Integrable (fun x ↦ ‖V (weightedGlobalGlue x)‖ ^ 2)
      (weightedGlobalTrajectoryLaw P U) := by
    apply hBall.mono' ((measurable_norm.pow_const 2).comp hVm).aestronglyMeasurable
    apply ae_of_all
    intro x
    have hb : ‖V (weightedGlobalGlue x)‖ ≤
        ‖globalProfileRestriction r (weightedGlobalGlue x)‖ := by
      apply ((V (weightedGlobalGlue x)).norm_le (norm_nonneg _)).2
      intro b
      exact (globalProfileRestriction r (weightedGlobalGlue x)).norm_coe_le_norm ⟨b.1, hKr b.2⟩
    have hn : ‖globalProfileRestriction r (weightedGlobalGlue x)‖ =
        ⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1| := by
      rw [ContinuousMap.norm_eq_iSup_norm]
      congr 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  apply hNorm.congr
  apply ae_of_all
  intro x
  have hn : ‖V (weightedGlobalGlue x)‖ = ⨆ b : K, |weightedGlobalGlue x b.1| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    congr 1
  exact congrArg (fun z : ℝ ↦ z ^ 2) hn

end GlobalGaussianMoments


/-- An ACTUAL global continuous weighted Gaussian process from ONLY measurable nonnegative w
and proper w*norm(v). The old unit witness is obtained once; all global coupling, Gaussian,
measurability, compact-moment and tightness conclusions are derived. The NEW process law may
use a different sample space. Every compact-ball restriction matches the rescaled old unit law.
Cattaneo, Jansson and Nagasawa (2020), main p.2212 and Corollary MS, supplement p.15.
This noise-law construction does not prove growth, argmax attainment, FCLT or full MS/CRA. -/
theorem exists_weightedGaussianGlobal (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    ∃ μ : Measure (Π n, weightedGlobalState (E := E) n), IsProbabilityMeasure μ ∧
      Measurable (weightedGlobalGlue (E := E)) ∧
      (∀ x : Π n, weightedGlobalState (E := E) n, weightedGlobalGlue x 0 = 0) ∧
      IsCenteredGaussianProcess (fun s x ↦ weightedGlobalGlue x s)
        (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
      (∀ (K : Set E), IsCompact K →
        Integrable (fun x ↦ (⨆ b : K, |weightedGlobalGlue x b.1|) ^ 2) μ) ∧
      IsTightMeasureSet {μ.map weightedGlobalGlue} ∧
      (∀ (k : ℕ) (c : Fin k → E),
        μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ weightedGlobalGlue x (c j) :
          EuclideanSpace ℝ (Fin k))) = multivariateGaussian 0
            (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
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
          μ = weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
          ∀ (r : ℝ) (hr : 0 < r),
            (μ.map weightedGlobalGlue).map (globalProfileRestriction r) =
              scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
            (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |weightedGlobalGlue x b.1|) ^ 2 ∂μ) =
              r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  obtain ⟨T, ν, hν, U, hUm, hU0, hU2, hUg, hcompat⟩ :=
    exists_weightedCompactLawTower Q hwm hw hW
  let _ := hν
  let μ := weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U
  refine ⟨μ, isProbabilityMeasure_weightedGlobalTrajectoryLaw _ U hUm,
    measurable_weightedGlobalGlue, weightedGlobalGlue_zero,
    centeredGaussian_weightedGlobalGlue _ U hUm hU0 hUg, ?_,
    tight_weightedGlobalGlueLaw _ U hUm, weightedGlobalGlue_finiteLaw _ U hUm hU0 hUg,
    T, ν, hν, U, hUm, hU0, hU2, hUg, rfl, ?_⟩
  · intro K hK
    exact integrable_weightedGlobalGlue_compactSup_sq _ U hUm hU0 hU2 hUg hK
  · intro r hr
    exact ⟨map_weightedGlobalGlue_ball _ U hUm hU0 hUg r hr,
      (integral_weightedGlobalGlue_ballSup_sq _ U hUm hU0 hU2 hUg r hr).2⟩

end EmpiricalProcess.WeightedGlobal
