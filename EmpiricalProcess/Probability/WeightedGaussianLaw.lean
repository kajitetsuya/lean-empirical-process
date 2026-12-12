/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianGrowth
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Whole continuous-profile law identities

The first ingredient is Gaussian-free: finite evaluation laws determine actual compact-open
Borel probability laws on the NONCOMPACT finite-dimensional domain. Dense evaluations give a
Borel measurable embedding, not a topological embedding or a closed-image claim. No global
supremum norm on the profile space is used. This is a local probability-law ingredient for
the covariance in Cattaneo, Jansson and Nagasawa (2020), main p.2212 and supplement p.15;
no new printed theorem, original-noise FCLT or argmax assertion is attributed to the paper.
-/

namespace EmpiricalProcess.WeightedGaussianLaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Evaluation on ONE actual countable dense sequence, with repetitions allowed. The target
has the ordinary countable-product topology and sigma-algebra, not an LInf norm topology. -/
noncomputable def denseProfileEval (f : C(E, ℝ)) : ℕ → ℝ :=
  fun n ↦ f (TopologicalSpace.denseSeq E n)

/-- Fixed evaluations make the dense-sequence profile map continuous to the product space. -/
theorem continuous_denseProfileEval : Continuous (denseProfileEval (E := E)) :=
  continuous_pi fun n ↦ continuous_eval_const (TopologicalSpace.denseSeq E n)

/-- Continuous profiles are determined by the dense sequence, even when the domain is not
compact or has dimension zero. No injectivity of the sequence itself is required. -/
theorem injective_denseProfileEval : Function.Injective (denseProfileEval (E := E)) := by
  intro f g h
  apply ContinuousMap.injective_restrict (TopologicalSpace.denseRange_denseSeq E)
  ext x
  obtain ⟨n, hn⟩ := x.2
  change f x.1 = g x.1
  rw [← hn]
  exact congrFun h n

/-- The ACTUAL dense evaluation map is a Borel measurable embedding, by the Polish-space
Borel injection theorem. Pointwise convergence on a dense set is NOT asserted to induce the
compact-open topology, and no closed-image or continuous-inverse claim is made. -/
theorem measurableEmbedding_denseProfileEval :
    MeasurableEmbedding (denseProfileEval (E := E)) :=
  continuous_denseProfileEval.measurableEmbedding injective_denseProfileEval

private theorem map_denseProfileEval_restrict (μ : Measure C(E, ℝ)) (I : Finset ℕ) :
    (μ.map denseProfileEval).map I.restrict =
      (μ.map (fun f : C(E, ℝ) ↦ (WithLp.toLp 2 fun j : Fin I.card ↦
        f (TopologicalSpace.denseSeq E ((I.equivFin).symm j : ℕ)) :
          EuclideanSpace ℝ (Fin I.card)))).map
        (fun v : EuclideanSpace ℝ (Fin I.card) ↦ fun i : I ↦ v (I.equivFin i)) := by
  let points : Fin I.card → E :=
    fun j ↦ TopologicalSpace.denseSeq E ((I.equivFin).symm j : ℕ)
  let V : C(E, ℝ) → EuclideanSpace ℝ (Fin I.card) :=
    fun f ↦ WithLp.toLp 2 fun j ↦ f (points j)
  let Φ : EuclideanSpace ℝ (Fin I.card) → (I → ℝ) :=
    fun v i ↦ v (I.equivFin i)
  have hV : Measurable V := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ continuous_eval_const (points j))).measurable
  have hΦ : Measurable Φ := (continuous_pi fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (I.equivFin i)).continuous).measurable
  change (μ.map denseProfileEval).map I.restrict = (μ.map V).map Φ
  rw [Measure.map_map (Finset.measurable_restrict I) continuous_denseProfileEval.measurable,
    Measure.map_map hΦ hV]
  apply congrArg (fun g : C(E, ℝ) → (I → ℝ) ↦ μ.map g)
  funext f i
  simp [Finset.restrict_def, denseProfileEval, Φ, V, points]

/-- Finite evaluation-vector laws determine WHOLE compact-open Borel probability laws on
the NONCOMPACT domain E. The proof uses a genuine countable dense Borel embedding and actual
finite-subset projective uniqueness. It assumes no Gaussianity, desired whole equality,
compactness of E, global path bound or Borel inverse. Empty and repeated tuples are allowed. -/
theorem continuousProfileLaw_eq_of_finite (μ ν : Measure C(E, ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (m : ℕ) (points : Fin m → E),
      μ.map (fun f ↦ (WithLp.toLp 2 fun j ↦ f (points j) : EuclideanSpace ℝ (Fin m))) =
        ν.map (fun f ↦ (WithLp.toLp 2 fun j ↦ f (points j) : EuclideanSpace ℝ (Fin m)))) :
    μ = ν := by
  apply measurableEmbedding_denseProfileEval.map_injective
  let P : (I : Finset ℕ) → Measure (I → ℝ) :=
    fun I ↦ (μ.map denseProfileEval).map I.restrict
  have hμ : IsProjectiveLimit (μ.map denseProfileEval) P := fun _ ↦ rfl
  have hν : IsProjectiveLimit (ν.map denseProfileEval) P := by
    intro I
    change (ν.map denseProfileEval).map I.restrict = (μ.map denseProfileEval).map I.restrict
    rw [map_denseProfileEval_restrict, map_denseProfileEval_restrict]
    exact congrArg (fun ρ ↦ ρ.map
      (fun v : EuclideanSpace ℝ (Fin I.card) ↦ fun i : I ↦ v (I.equivFin i)))
      (h I.card (fun j ↦ TopologicalSpace.denseSeq E ((I.equivFin).symm j : ℕ))).symm
  exact hμ.unique hν


section WholeProfileOperators

omit [FiniteDimensional ℝ E]

/-- One common spatial factor acts on the ENTIRE continuous profile. -/
noncomputable def spatialProfileDilate (a : ℝ) : C(E, ℝ) →L[ℝ] C(E, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun s : E ↦ a • s,
    (continuous_const : Continuous (fun _ : E ↦ a)).smul
      (continuous_id : Continuous (fun s : E ↦ s))⟩

/-- Whole-profile amplitude scaling uses sqrt(a); law identities require positive a. -/
noncomputable def amplitudeProfileDilate (a : ℝ) : C(E, ℝ) →L[ℝ] C(E, ℝ) :=
  Real.sqrt a • ContinuousLinearMap.id ℝ C(E, ℝ)

/-- Normalized whole spatial scaling. It is defined by totalized real operations; the
self-similarity theorem is only asserted for a>0. -/
noncomputable def normalizedProfileDilate (a : ℝ) : C(E, ℝ) →L[ℝ] C(E, ℝ) :=
  (Real.sqrt a)⁻¹ • spatialProfileDilate a

/-- Whole anchored increments subtract the SAME profile's value at h. -/
noncomputable def anchoredProfileShift (h : E) : C(E, ℝ) →L[ℝ] C(E, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun s : E ↦ h + s, continuous_const.add continuous_id⟩ -
    (ContinuousLinearMap.const ℝ E).comp (ContinuousMap.evalCLM ℝ h)

/-- Actual fixed spatial coordinates of the whole operator. -/
theorem spatialProfileDilate_apply (a : ℝ) (f : C(E, ℝ)) (s : E) :
    spatialProfileDilate a f s = f (a • s) := rfl

omit [InnerProductSpace ℝ E] in
/-- Actual fixed amplitude coordinates of the whole operator. -/
theorem amplitudeProfileDilate_apply (a : ℝ) (f : C(E, ℝ)) (s : E) :
    amplitudeProfileDilate a f s = Real.sqrt a * f s := rfl

/-- Actual fixed normalized coordinates of the whole operator. -/
theorem normalizedProfileDilate_apply (a : ℝ) (f : C(E, ℝ)) (s : E) :
    normalizedProfileDilate a f s = (Real.sqrt a)⁻¹ * f (a • s) := rfl

omit [InnerProductSpace ℝ E] in
/-- Actual anchored increment coordinates of the whole operator. -/
theorem anchoredProfileShift_apply (h : E) (f : C(E, ℝ)) (s : E) :
    anchoredProfileShift h f s = f (h + s) - f h := rfl

omit [InnerProductSpace ℝ E] in
/-- Literal origin zero for anchored increments holds for EVERY continuous input profile. -/
theorem anchoredProfileShift_zero (h : E) (f : C(E, ℝ)) :
    anchoredProfileShift h f 0 = 0 := by
  rw [anchoredProfileShift_apply, add_zero, sub_self]

/-- All fixed whole operators are genuinely compact-open Borel maps. -/
theorem measurable_fixedProfileOperators (a : ℝ) (h : E) :
    Measurable (spatialProfileDilate (E := E) a) ∧
      Measurable (amplitudeProfileDilate (E := E) a) ∧
      Measurable (normalizedProfileDilate (E := E) a) ∧
      Measurable (anchoredProfileShift h) :=
  ⟨(spatialProfileDilate a).continuous.measurable,
    (amplitudeProfileDilate a).continuous.measurable,
    (normalizedProfileDilate a).continuous.measurable,
    (anchoredProfileShift h).continuous.measurable⟩

end WholeProfileOperators

/-- Genuine whole profile probabilities with the SAME fully correlated centered Gaussian
kernel have the SAME whole compact-open law, without a global LInf norm. These utility
inputs must be DERIVED from the actual constructor in the minimal-weight headline. -/
theorem profileLaw_eq_of_centeredGaussian
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : A → C(E, ℝ)} {G : B → C(E, ℝ)} (hFm : Measurable F) (hGm : Measurable G)
    {K : E → E → ℝ} (hF : IsCenteredGaussianProcess (fun s x ↦ F x s) K P)
    (hG : IsCenteredGaussianProcess (fun s y ↦ G y s) K Q) :
    P.map F = Q.map G := by
  let _ : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (Q.map G) :=
    (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance
  apply continuousProfileLaw_eq_of_finite
  intro m points
  have hVm : Measurable (fun f : C(E, ℝ) ↦
      (WithLp.toLp 2 fun j ↦ f (points j) : EuclideanSpace ℝ (Fin m))) :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ continuous_eval_const (points j))).measurable
  rw [Measure.map_map hVm hFm, Measure.map_map hVm hGm]
  exact (hF.map_toLp_eq points).trans (hG.map_toLp_eq points).symm

section ProperCovariance

variable [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E]

/-- The actual weighted absolute-inner integral, proper under the first weighted norm. -/
noncomputable def weightedAbsoluteMoment (Q : Measure E) (w : E → ℝ) (s : E) : ℝ :=
  ∫ v, w v * |⟪v, s⟫| ∂Q

/-- Proper ALL-offset absolute-inner integrands, allowing signed weights. This uses the
absolute norm of the SAME proper weighted first norm, without separate integrability of w. -/
theorem integrable_weightedAbsInner_signed (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s : E) :
    Integrable (fun v ↦ w v * |⟪v, s⟫|) Q := by
  have hm : Measurable (fun v : E ↦ w v * |⟪v, s⟫|) :=
    hwm.mul ((continuous_id.inner continuous_const).abs.measurable)
  apply (hW.norm.mul_const ‖s‖).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro v
  change ‖w v * |⟪v, s⟫|‖ ≤ ‖w v * ‖v‖‖ * ‖s‖
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs, abs_mul, abs_norm]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v s) (abs_nonneg (w v))

omit [BorelSpace E] in
/-- Parity is pointwise algebra and does not invoke an integral linearity shortcut. -/
theorem weightedAbsoluteMoment_neg (Q : Measure E) (w : E → ℝ) (s : E) :
    weightedAbsoluteMoment Q w (-s) = weightedAbsoluteMoment Q w s := by
  simp only [weightedAbsoluteMoment, inner_neg_right, abs_neg]

omit [BorelSpace E] in
/-- The actual absolute-inner moment at zero is zero, including zero feature measure. -/
theorem weightedAbsoluteMoment_zero (Q : Measure E) (w : E → ℝ) :
    weightedAbsoluteMoment Q w 0 = 0 := by
  simp only [weightedAbsoluteMoment, inner_zero_right, abs_zero, mul_zero, integral_zero]

/-- ALL-E kernel integrands are proper, even when shifted points lie outside every fixed
unit ball. This signed-weight utility does not infer positive semidefiniteness by itself. -/
theorem integrable_weightedCov_signed (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s t : E) :
    Integrable (fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) Q := by
  have hs := integrable_weightedAbsInner_signed Q hwm hW s
  have ht := integrable_weightedAbsInner_signed Q hwm hW t
  have hst := integrable_weightedAbsInner_signed Q hwm hW (s - t)
  apply (((hs.add ht).sub hst).div_const 2).congr
  apply ae_of_all
  intro v
  simp only [Pi.add_apply, Pi.sub_apply, WindowEstimator.twoSidedBrownianCov_eq_abs,
    inner_sub_right]
  ring

/-- The proper covariance integral equals its absolute-increment representation at ALL
spatial pairs. The definition is totalized, but this linearity proof first supplies proper
integrands. Signed weights are permitted here for use with an already constructed process. -/
theorem weightedCov_eq_absoluteMoments (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s t : E) :
    WeightedGaussian.gaussianWeightedCov Q w s t =
      (weightedAbsoluteMoment Q w s + weightedAbsoluteMoment Q w t -
        weightedAbsoluteMoment Q w (s - t)) / 2 := by
  have hs := integrable_weightedAbsInner_signed Q hwm hW s
  have ht := integrable_weightedAbsInner_signed Q hwm hW t
  have hst := integrable_weightedAbsInner_signed Q hwm hW (s - t)
  have he : (fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) =
      (fun v ↦ (w v * |⟪v, s⟫| + w v * |⟪v, t⟫| - w v * |⟪v, s - t⟫|) / 2) := by
    funext v
    rw [WindowEstimator.twoSidedBrownianCov_eq_abs, inner_sub_right]
    ring
  have hsub := integral_sub (hs.add ht) hst
  have hadd := integral_add hs ht
  simp only [Pi.add_apply] at hsub hadd
  unfold WeightedGaussian.gaussianWeightedCov weightedAbsoluteMoment
  rw [he, integral_div, hsub, hadd]

/-- Stationary-increment covariance is derived at arbitrary h,s,t from the SAME proper
weighted integral. No covariance-shift conclusion or extra moment is supplied as input. -/
theorem weightedCov_shiftIncrements (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (h s t : E) :
    WeightedGaussian.gaussianWeightedCov Q w (h + s) (h + t) -
        WeightedGaussian.gaussianWeightedCov Q w (h + s) h -
        WeightedGaussian.gaussianWeightedCov Q w h (h + t) +
        WeightedGaussian.gaussianWeightedCov Q w h h =
      WeightedGaussian.gaussianWeightedCov Q w s t := by
  have hst : (h + s) - (h + t) = s - t := by abel
  have hs : (h + s) - h = s := by abel
  have ht : h - (h + t) = -t := by abel
  simp only [weightedCov_eq_absoluteMoments Q hwm hW, hst, hs, ht, sub_self,
    weightedAbsoluteMoment_neg, weightedAbsoluteMoment_zero]
  ring

end ProperCovariance



section TransformedGaussianProcesses

omit [FiniteDimensional ℝ E]

variable {A : Type*} [MeasurableSpace A] {P : Measure A}
  {F : A → C(E, ℝ)} {K : E → E → ℝ}

/-- Whole common spatial reindexing preserves the FULL joint Gaussian process, with the
actual reindexed covariance. This is not independent coordinate assembly. -/
theorem centeredGaussian_spatialProfileDilate
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) (a : ℝ) :
    IsCenteredGaussianProcess (fun s x ↦ spatialProfileDilate a (F x) s)
      (fun s t ↦ K (a • s) (a • t)) P := by
  simpa only [spatialProfileDilate_apply] using hG.comp_right (fun s : E ↦ a • s)

omit [InnerProductSpace ℝ E] in
/-- Actual amplitude scaling preserves FULL joint Gaussianity, with its squared amplitude
in every covariance entry. Singular covariance is allowed. -/
theorem centeredGaussian_amplitudeProfileDilate
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) (a : ℝ) :
    IsCenteredGaussianProcess (fun s x ↦ amplitudeProfileDilate a (F x) s)
      (fun s t ↦ (Real.sqrt a) ^ 2 * K s t) P := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [amplitudeProfileDilate_apply, smul_eq_mul] using
      hG.isGaussianProcess.smul (fun _ ↦ Real.sqrt a)
  · intro t
    simp only [amplitudeProfileDilate_apply]
    rw [integral_const_mul, hG.integral_eq_zero, mul_zero]
  · intro s t
    simp only [amplitudeProfileDilate_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, hG.covariance_eq]
    ring

/-- One positive common spatial scale and its inverse square-root amplitude retain the
original covariance kernel. The kernel identity is actual scalar algebra; in the minimal
weighted headline it is DERIVED from the proper original kernel, not a source assumption. -/
theorem centeredGaussian_normalizedProfileDilate
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) {a : ℝ} (ha : 0 < a)
    (hscale : ∀ s t : E, K (a • s) (a • t) = a * K s t) :
    IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate a (F x) s) K P := by
  have hS := hG.comp_right (fun s : E ↦ a • s)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [normalizedProfileDilate_apply, smul_eq_mul] using
      hS.isGaussianProcess.smul (fun _ ↦ (Real.sqrt a)⁻¹)
  · intro t
    simp only [normalizedProfileDilate_apply]
    rw [integral_const_mul, hS.integral_eq_zero, mul_zero]
  · intro s t
    simp only [normalizedProfileDilate_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, hS.covariance_eq, hscale]
    have hz : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
    have hcoef : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * a = 1 := by
      calc
        (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * a =
            (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) :=
          congrArg (fun r : ℝ ↦ (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * r)
            (Real.mul_self_sqrt ha.le).symm
        _ = 1 := by field_simp [hz]
    calc
      (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * (a * K s t)) =
          ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * a) * K s t := by ring
      _ = K s t := by rw [hcoef, one_mul]

omit [InnerProductSpace ℝ E] in
/-- Anchored increments of ONE full joint Gaussian process remain fully Gaussian. All
four covariance terms are proper Gaussian-coordinate L2 integrals. The weighted application
derives its displayed shift identity at ALL offsets from proper original-Q integrals. -/
theorem centeredGaussian_anchoredProfileShift
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) (h : E)
    (hshift : ∀ s t : E,
      K (h + s) (h + t) - K (h + s) h - K h (h + t) + K h h = K s t) :
    IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift h (F x) s) K P := by
  classical
  let _ := hG.isGaussianProcess.isProbabilityMeasure
  have h2 (s : E) : MemLp (fun x ↦ F x s) 2 P :=
    (hG.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  refine ⟨?_, ?_, ?_⟩
  · apply hG.isGaussianProcess.of_isGaussianProcess
    intro s
    let I : Finset E := {h + s, h}
    let L : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj ⟨h + s, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨h, by simp [I]⟩
    refine ⟨I, L, ?_⟩
    intro x
    rfl
  · intro s
    change (∫ x, F x (h + s) - F x h ∂P) = 0
    rw [integral_sub ((h2 _).integrable one_le_two) ((h2 _).integrable one_le_two),
      hG.integral_eq_zero, hG.integral_eq_zero, sub_self]
  · intro s t
    change cov[fun x ↦ F x (h + s) - F x h, fun x ↦ F x (h + t) - F x h; P] = K s t
    rw [covariance_fun_sub_fun_sub (h2 _) (h2 _) (h2 _) (h2 _)]
    simpa only [hG.covariance_eq] using hshift s t

end TransformedGaussianProcesses

section WholeProfileLaws

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {F : A → C(E, ℝ)} {K : E → E → ℝ}

/-- Positive common spatial dilation and square-root amplitude scaling have exactly the
SAME WHOLE compact-open law. This is not an identity of two paths at the same sample. -/
theorem map_spatialProfileDilate_eq_amplitude (hFm : Measurable F)
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) {a : ℝ} (ha : 0 < a)
    (hscale : ∀ s t : E, K (a • s) (a • t) = a * K s t) :
    (P.map F).map (spatialProfileDilate a) = (P.map F).map (amplitudeProfileDilate a) := by
  have hS := centeredGaussian_spatialProfileDilate hG a
  have hS' : IsCenteredGaussianProcess (fun s x ↦ spatialProfileDilate a (F x) s)
      (fun s t ↦ a * K s t) P :=
    ⟨hS.isGaussianProcess, hS.integral_eq_zero, fun s t ↦
      (hS.covariance_eq s t).trans (hscale s t)⟩
  have hB := centeredGaussian_amplitudeProfileDilate hG a
  have hB' : IsCenteredGaussianProcess (fun s x ↦ amplitudeProfileDilate a (F x) s)
      (fun s t ↦ a * K s t) P :=
    ⟨hB.isGaussianProcess, hB.integral_eq_zero, fun s t ↦
      (hB.covariance_eq s t).trans (congrArg (fun r : ℝ ↦ r * K s t)
        (Real.sq_sqrt ha.le))⟩
  rw [Measure.map_map (spatialProfileDilate a).continuous.measurable hFm,
    Measure.map_map (amplitudeProfileDilate a).continuous.measurable hFm]
  exact profileLaw_eq_of_centeredGaussian
    ((spatialProfileDilate a).continuous.measurable.comp hFm)
    ((amplitudeProfileDilate a).continuous.measurable.comp hFm) hS' hB'

/-- Positive normalized spatial scaling preserves the ACTUAL WHOLE profile probability. -/
theorem map_normalizedProfileDilate_eq (hFm : Measurable F)
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) {a : ℝ} (ha : 0 < a)
    (hscale : ∀ s t : E, K (a • s) (a • t) = a * K s t) :
    (P.map F).map (normalizedProfileDilate a) = P.map F := by
  rw [Measure.map_map (normalizedProfileDilate a).continuous.measurable hFm]
  exact profileLaw_eq_of_centeredGaussian
    ((normalizedProfileDilate a).continuous.measurable.comp hFm) hFm
    (centeredGaussian_normalizedProfileDilate hG ha hscale) hG

/-- Stationary increments preserve the ACTUAL WHOLE compact-open law; subtracting the SAME
random anchor is essential. Neither stationarity nor independent increments are claimed. -/
theorem map_anchoredProfileShift_eq (hFm : Measurable F)
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s) K P) (h : E)
    (hshift : ∀ s t : E,
      K (h + s) (h + t) - K (h + s) h - K h (h + t) + K h h = K s t) :
    (P.map F).map (anchoredProfileShift h) = P.map F := by
  rw [Measure.map_map (anchoredProfileShift h).continuous.measurable hFm]
  exact profileLaw_eq_of_centeredGaussian
    ((anchoredProfileShift h).continuous.measurable.comp hFm) hFm
    (centeredGaussian_anchoredProfileShift hG h hshift) hG

end WholeProfileLaws



section WeightedWholeLaws

variable [MeasurableSpace E] [BorelSpace E]
  {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {F : A → C(E, ℝ)}

/-- All WHOLE weighted covariance-law symmetries for an actual selected process. Signed
weights are permitted for this utility when their SAME weighted first norm is proper and
the actual full GP has already been constructed. The minimal constructor below derives
that process from globally nonnegative w, rather than assuming it. -/
theorem weightedProfileLaw_symmetries (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hW : Integrable (fun v ↦ w v * ‖v‖) Q)
    (hFm : Measurable F)
    (hG : IsCenteredGaussianProcess (fun s x ↦ F x s)
      (WeightedGaussian.gaussianWeightedCov Q w) P) :
    (∀ a : ℝ, 0 < a → (P.map F).map (spatialProfileDilate a) =
      (P.map F).map (amplitudeProfileDilate a)) ∧
    (∀ a : ℝ, 0 < a → (P.map F).map (normalizedProfileDilate a) = P.map F) ∧
    ∀ h : E, (P.map F).map (anchoredProfileShift h) = P.map F := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact map_spatialProfileDilate_eq_amplitude hFm hG ha
      (WeightedGlobal.weightedCov_commonScale Q w a ha.le)
  · intro a ha
    exact map_normalizedProfileDilate_eq hFm hG ha
      (WeightedGlobal.weightedCov_commonScale Q w a ha.le)
  · intro h
    exact map_anchoredProfileShift_eq hFm hG h (weightedCov_shiftIncrements Q hwm hW h)

end WeightedWholeLaws

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- WHOLE profile AE equality survives every functional transformation. Actual whole-law
composition with map_map additionally uses the separately proved Borel measurability of
the fixed operators; no coordinatewise or uncountable-null-set shortcut is needed. -/
theorem map_profileTransformation_eq_of_ae {A : Type*} [MeasurableSpace A]
    {P : Measure A} {F G : A → C(E, ℝ)} (he : F =ᵐ[P] G) (T : C(E, ℝ) → C(E, ℝ)) :
    P.map (T ∘ F) = P.map (T ∘ G) :=
  Measure.map_congr (he.mono fun _ hx ↦ congrArg T hx)

section MinimalHeadline

variable [MeasurableSpace E] [BorelSpace E]

/-- From ONLY the actual measurable nonnegative weight and proper weighted first norm,
select ONE existing global-growth process and retain its SAME unit witness, trajectory
identity and every positive-radius law/moment output. ALL whole scaling and increment laws
are derived for THAT process, with exact transfer through its whole-profile growth repair.
No desired GP, covariance-law identity, moment, growth, rank or positive mass is an input.
These are local consequences for the CJN (2020) covariance, main p.2212 and supplement p.15,
not a claim of original-noise convergence, a unique/measurable argmax or full MS/CRA. -/
theorem exists_weightedGaussianLaw (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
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
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub, hunit⟩ :=
    WeightedGrowth.exists_weightedGaussianGrowth Q hwm hw hW
  let _ := hμ
  obtain ⟨hA, hN, hI⟩ := weightedProfileLaw_symmetries Q hwm hW hFm hG
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, fun T ↦ map_profileTransformation_eq_of_ae he T, hunit⟩

end MinimalHeadline

end EmpiricalProcess.WeightedGaussianLaw
