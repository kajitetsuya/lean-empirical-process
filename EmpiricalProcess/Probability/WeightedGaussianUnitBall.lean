/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianSkeleton
import EmpiricalProcess.Statistics.DeltaMethodGaussian
import EmpiricalProcess.Statistics.ArgmaxIntegralMode
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Uniformly continuous bounded profiles and dense linear extension

The deterministic operator extends the WHOLE bounded profile, rather than defining a
stochastic extension one coordinate at a time. It uses the metric inherited by the dense
index space and preserves the actual supremum norm. Its Gaussian application concerns the
weighted maximum-score covariance of Cattaneo, Jansson and Nagasawa (2020), main p.2212 and
Corollary MS, supplement p.15. Global shell assembly, growth and argmax are separate.
-/

namespace EmpiricalProcess.WeightedUnitBall

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {S B : Type*} [PseudoMetricSpace S] [MetricSpace B]

/-- Uniformly continuous real paths form a REAL submodule of the supremum-norm space.
The uniform structure on S is its given metric structure, not a discrete replacement. -/
noncomputable def ucLInfSubmodule (S : Type*) [PseudoMetricSpace S] : Submodule ℝ (LInf S) where
  carrier := {z | UniformContinuous (fun s ↦ z s)}
  zero_mem' := uniformContinuous_const
  add_mem' := by
    intro z w hz hw
    exact hz.add hw
  smul_mem' := by
    intro r z hz
    exact hz.const_smul r

/-- Uniform convergence in the ACTUAL supremum norm preserves uniform continuity,
so the uniformly continuous path submodule is closed. No common modulus is assumed. -/
theorem isClosed_ucLInfSubmodule : IsClosed (ucLInfSubmodule S : Set (LInf S)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f z hf hz
  have hn : Tendsto (fun n ↦ ‖f n - z‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hz.sub_const z).norm
  have hu : TendstoUniformly (fun n s ↦ f n s) (fun s ↦ z s) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hn).2 ε hε] with n hn s
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_apply_sub_le (f n) z s).trans_lt hn
  exact hu.uniformContinuous (Eventually.of_forall hf).frequently

variable {j : S → B}

/-- The unique continuous extension of a uniformly continuous bounded profile along
an ACTUAL dense isometric inclusion. Compactness supplies the continuous-function norm. -/
noncomputable def ucDenseExtension (hj : Isometry j) (hd : DenseRange j)
    (z : ucLInfSubmodule S) : C(B, ℝ) :=
  ⟨(hj.isUniformInducing.isDenseInducing hd).extend (fun s ↦ z.1 s),
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd z.2).continuous⟩

/-- Exact restriction holds at EVERY old index, without a sample-dependent exception. -/
theorem ucDenseExtension_apply (hj : Isometry j) (hd : DenseRange j)
    (z : ucLInfSubmodule S) (s : S) : ucDenseExtension hj hd z (j s) = z.1 s :=
  uniformly_extend_of_ind hj.isUniformInducing hd z.2 s

/-- Continuity and agreement on the ACTUAL dense image determine the extension uniquely. -/
theorem ucDenseExtension_unique (hj : Isometry j) (hd : DenseRange j)
    (z : ucLInfSubmodule S) {f : C(B, ℝ)} (hf : ∀ s, f (j s) = z.1 s) :
    ucDenseExtension hj hd z = f := by
  ext b
  apply congrFun (hd.equalizer (ucDenseExtension hj hd z).continuous f.continuous ?_) b
  funext s
  exact (ucDenseExtension_apply hj hd z s).trans (hf s).symm

/-- Dense extension preserves zero as a literal continuous function. -/
theorem ucDenseExtension_zero (hj : Isometry j) (hd : DenseRange j) :
    ucDenseExtension hj hd 0 = 0 :=
  ucDenseExtension_unique hj hd 0 (fun _ ↦ rfl)

/-- Dense extension is additive. -/
theorem ucDenseExtension_add (hj : Isometry j) (hd : DenseRange j)
    (z w : ucLInfSubmodule S) :
    ucDenseExtension hj hd (z + w) = ucDenseExtension hj hd z + ucDenseExtension hj hd w := by
  apply ucDenseExtension_unique
  intro s
  simp only [_root_.add_apply, ucDenseExtension_apply]
  rfl

/-- Dense extension preserves real scalar multiplication. -/
theorem ucDenseExtension_smul (hj : Isometry j) (hd : DenseRange j)
    (r : ℝ) (z : ucLInfSubmodule S) :
    ucDenseExtension hj hd (r • z) = r • ucDenseExtension hj hd z := by
  apply ucDenseExtension_unique
  intro s
  simp only [_root_.smul_apply, ucDenseExtension_apply]
  rfl

variable [CompactSpace B]

/-- The continuous extension preserves the ACTUAL supremum norm exactly. -/
theorem norm_ucDenseExtension (hj : Isometry j) (hd : DenseRange j)
    (z : ucLInfSubmodule S) : ‖ucDenseExtension hj hd z‖ = ‖(z : LInf S)‖ := by
  have hb (b : B) : |ucDenseExtension hj hd z b| ≤ ‖(z : LInf S)‖ :=
    hd.induction_on b (isClosed_le (ucDenseExtension hj hd z).continuous.abs continuous_const)
      (fun s ↦ by rw [ucDenseExtension_apply]; exact abs_apply_le_norm z.1 s)
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg (z : LInf S))).mpr
    intro b
    simpa only [Real.norm_eq_abs] using hb b
  · apply lp.norm_le_of_forall_le (norm_nonneg (ucDenseExtension hj hd z))
    intro s
    rw [← ucDenseExtension_apply hj hd z s]
    exact (ucDenseExtension hj hd z).norm_coe_le_norm (j s)

/-- A genuine LINEAR isometry from the CLOSED UC submodule to continuous paths on the
compact metric space. Its continuity supplies whole-profile Borel composition later. -/
noncomputable def ucDenseExtensionLinearIsometry (hj : Isometry j) (hd : DenseRange j) :
    ucLInfSubmodule S →ₗᵢ[ℝ] C(B, ℝ) where
  toLinearMap :=
    { toFun := ucDenseExtension hj hd
      map_add' := ucDenseExtension_add hj hd
      map_smul' := ucDenseExtension_smul hj hd }
  norm_map' := norm_ucDenseExtension hj hd


omit [CompactSpace B] in
/-- The dense extension has uniform continuity for the ACTUAL target metric. -/
theorem uniformContinuous_ucDenseExtension (hj : Isometry j) (hd : DenseRange j)
    (z : ucLInfSubmodule S) : UniformContinuous (fun b ↦ ucDenseExtension hj hd z b) :=
  uniformContinuous_uniformly_extend hj.isUniformInducing hd z.2

section Profiles

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extend the WHOLE old bounded profile on the SAME sample space by the continuous
linear isometry. Its membership proof uses every-path UC, not an AE modification. -/
noncomputable def ucProfileExtension (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) : Ω → C(B, ℝ) :=
  fun ω ↦ ucDenseExtension hj hd ⟨X ω, hUC ω⟩

/-- Whole norm-Borel measurability is transported by the closed-submodule lift and
continuous linear operator. Coordinate measurability is NOT substituted for it. -/
theorem measurable_ucProfileExtension (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) :
    Measurable (ucProfileExtension hj hd X hUC) := by
  exact (ucDenseExtensionLinearIsometry hj hd).continuous.measurable.comp
    (hXm.subtype_mk : Measurable (fun ω ↦ (⟨X ω, hUC ω⟩ : ucLInfSubmodule S)))

/-- The continuous extension as an ACTUAL bounded profile on the full target space. -/
noncomputable def ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) : Ω → LInf B :=
  fun ω ↦ continuousMapToLInf (ucProfileExtension hj hd X hUC ω)

/-- The ACTUAL full bounded-profile map is norm-Borel measurable, by composition. -/
theorem measurable_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) :
    Measurable (ucProfileExtensionLInf hj hd X hUC) :=
  lipschitzWith_continuousMapToLInf.continuous.measurable.comp
    (measurable_ucProfileExtension hj hd hXm hUC)

omit [MeasurableSpace Ω] in
/-- Literal restriction is preserved at every old index and EVERY sample. -/
theorem ucProfileExtensionLInf_apply (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) (ω : Ω) (s : S) :
    ucProfileExtensionLInf hj hd X hUC ω (j s) = X ω s :=
  ucDenseExtension_apply hj hd ⟨X ω, hUC ω⟩ s

omit [MeasurableSpace Ω] in
/-- Every extended path is uniformly continuous for the inherited target metric. -/
theorem uniformContinuous_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) (ω : Ω) :
    UniformContinuous (fun b ↦ ucProfileExtensionLInf hj hd X hUC ω b) :=
  uniformContinuous_ucDenseExtension hj hd ⟨X ω, hUC ω⟩

omit [MeasurableSpace Ω] in
/-- Exact norm preservation on the SAME sample space, for every profile. -/
theorem norm_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) (ω : Ω) :
    ‖ucProfileExtensionLInf hj hd X hUC ω‖ = ‖X ω‖ := by
  have he (f : C(B, ℝ)) : ‖continuousMapToLInf f‖ = ‖f‖ := by
    change (⨆ b : B, ‖f b‖) = ‖f‖
    exact f.norm_eq_iSup_norm.symm
  change ‖continuousMapToLInf (ucProfileExtension hj hd X hUC ω)‖ = _
  rw [he]
  exact norm_ucDenseExtension hj hd ⟨X ω, hUC ω⟩

omit [MeasurableSpace Ω] in
/-- The SAME actual raw supremum transfers exactly, rather than an essential supremum
or a bound under another process law. -/
theorem iSup_abs_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) (ω : Ω) :
    (⨆ b : B, |ucProfileExtensionLInf hj hd X hUC ω b|) = ⨆ s : S, |X ω s| := by
  calc (⨆ b : B, |ucProfileExtensionLInf hj hd X hUC ω b|) =
      ‖ucProfileExtensionLInf hj hd X hUC ω‖ := by
        simpa only [Real.norm_eq_abs] using
          (lp.norm_eq_ciSup (ucProfileExtensionLInf hj hd X hUC ω)).symm
    _ = ‖X ω‖ := norm_ucProfileExtensionLInf hj hd X hUC ω
    _ = ⨆ s : S, |X ω s| := by simpa only [Real.norm_eq_abs] using lp.norm_eq_ciSup (X ω)

/-- Proper actual supremum second moment is preserved under the SAME probability.
No new moment, envelope or process conclusion is assumed. -/
theorem integrable_iSup_sq_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    {P : Measure Ω} (X : Ω → LInf S) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s))
    (hM : Integrable (fun ω ↦ (⨆ s : S, |X ω s|) ^ 2) P) :
    Integrable (fun ω ↦ (⨆ b : B, |ucProfileExtensionLInf hj hd X hUC ω b|) ^ 2) P := by
  apply hM.congr
  exact ae_of_all P fun ω ↦ congrArg (fun r : ℝ ↦ r ^ 2)
    (iSup_abs_ucProfileExtensionLInf hj hd X hUC ω).symm

/-- The full profile law is tight THROUGH continuous paths on compact metric B.
An arbitrary Borel law on a nonseparable LInf space is not assumed tight. -/
theorem exists_isCompact_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → LInf S} (hXm : Measurable X)
    (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s)) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (LInf B), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
      P.map (ucProfileExtensionLInf hj hd X hUC) K := by
  have hm (b : B) : Measurable (fun ω ↦ ucProfileExtensionLInf hj hd X hUC ω b) :=
    (continuous_apply_linf b).measurable.comp (measurable_ucProfileExtensionLInf hj hd hXm hUC)
  have hc (ω : Ω) : Continuous (fun b ↦ ucProfileExtensionLInf hj hd X hUC ω b) :=
    (uniformContinuous_ucProfileExtensionLInf hj hd X hUC ω).continuous
  have he : (fun ω ↦ continuousMapToLInf
      ⟨fun b ↦ ucProfileExtensionLInf hj hd X hUC ω b, hc ω⟩) =
        ucProfileExtensionLInf hj hd X hUC := by
    funext ω
    rfl
  have ht := exists_isCompact_le_map_continuousMapToLInf_path (P := P) hm hc ε hε
  rw [he] at ht
  exact ht

end Profiles


omit [PseudoMetricSpace S] [CompactSpace B] in
private theorem exists_seq_denseRange (hd : DenseRange j) (b : B) :
    ∃ u : ℕ → S, Tendsto (fun n ↦ j (u n)) atTop (𝓝 b) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd b)
  choose u hu using hv
  refine ⟨u, ?_⟩
  have he : (fun n ↦ j (u n)) = v := funext hu
  rw [he]
  exact ht

section GaussianLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Deterministic dense-index sequences preserve FULL finite Gaussian vectors under the
SAME probability. Scalar projection closure is applied to every linear functional, not
merely to the individual coordinates. Empty, repeated and singular tuples are allowed. -/
theorem isGaussianProcess_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s))
    (hG : IsGaussianProcess (fun s ω ↦ X ω s) P) :
    IsGaussianProcess (fun b ω ↦ ucProfileExtensionLInf hj hd X hUC ω b) P := by
  classical
  constructor
  intro I
  change HasGaussianLaw (fun ω (i : I) ↦ ucProfileExtensionLInf hj hd X hUC ω i.1) P
  choose u hu using (fun i : I ↦ exists_seq_denseRange hd i.1)
  let V : ℕ → Ω → I → ℝ := fun n ω i ↦ X ω (u i n)
  let V0 : Ω → I → ℝ := fun ω i ↦ ucProfileExtensionLInf hj hd X hUC ω i.1
  have hVm : Measurable V0 := Measurable.of_eval (fun i : I ↦
    (continuous_apply_linf i.1).measurable.comp (measurable_ucProfileExtensionLInf hj hd hXm hUC))
  have hV (n : ℕ) : HasGaussianLaw (V n) P := by
    let J : Finset S := Finset.univ.image (fun i : I ↦ u i n)
    let L : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun i : I ↦
      ContinuousLinearMap.proj ⟨u i n, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    convert (hG.hasGaussianLaw J).map L using 1
    funext ω i
    rfl
  have hlim (ω : Ω) : Tendsto (fun n ↦ V n ω) atTop (𝓝 (V0 ω)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := ((uniformContinuous_ucProfileExtensionLInf hj hd X hUC ω).continuous.tendsto i.1)
      |>.comp (hu i)
    simpa only [V, V0, Function.comp_def, ucProfileExtensionLInf_apply] using ht
  refine ⟨hVm.aemeasurable, isGaussian_of_isGaussian_map (fun L ↦ ?_)⟩
  rw [Measure.map_map L.continuous.measurable hVm]
  have hproj : HasGaussianLaw (L ∘ V0) P :=
    hasGaussianLaw_of_tendsto_ae (fun n ↦ (hV n).map L)
      (ae_of_all P fun ω ↦ (L.continuous.tendsto (V0 ω)).comp (hlim ω))
  exact hproj.isGaussian_map

end GaussianLimits


section WeightedKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def weightedAbsInnerIntegral (Q : Measure E) (w : E → ℝ) (s : E) : ℝ :=
  ∫ v, w v * |⟪v, s⟫| ∂Q

private theorem abs_weightedAbsInnerIntegral_sub_le (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s t : E) :
    |weightedAbsInnerIntegral Q w s - weightedAbsInnerIntegral Q w t| ≤
      WeightedGaussian.weightedMass Q w * ‖s - t‖ := by
  have hs := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW s
  have ht := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW t
  have hst := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW (s - t)
  have he := integral_sub hs ht
  unfold weightedAbsInnerIntegral
  rw [← he, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hst ?_).trans
    (WeightedGaussian.integral_weightedIncrement_le Q hwm hw hW (s - t))
  apply ae_of_all
  intro v
  change ‖w v * |⟪v, s⟫| - w v * |⟪v, t⟫|‖ ≤ w v * |⟪v, s - t⟫|
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw v), inner_sub_right]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (hw v)

private theorem continuous_weightedAbsInnerIntegral (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    Continuous (weightedAbsInnerIntegral Q w) := by
  have hL : LipschitzWith ⟨WeightedGaussian.weightedMass Q w,
      WeightedGaussian.weightedMass_nonneg Q hw⟩ (weightedAbsInnerIntegral Q w) :=
    LipschitzWith.of_dist_le_mul (fun s t ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_weightedAbsInnerIntegral_sub_le Q hwm hw hW s t)
  exact hL.continuous

private theorem gaussianWeightedCov_eq_absIntegral (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (s t : E) :
    WeightedGaussian.gaussianWeightedCov Q w s t =
      (weightedAbsInnerIntegral Q w s + weightedAbsInnerIntegral Q w t -
        weightedAbsInnerIntegral Q w (s - t)) / 2 := by
  have hs := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW s
  have ht := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW t
  have hst := WeightedGaussian.integrable_weightedIncrement Q hwm hw hW (s - t)
  have he : (fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫) =
      (fun v ↦ (w v * |⟪v, s⟫| + w v * |⟪v, t⟫| - w v * |⟪v, s - t⟫|) / 2) := by
    funext v
    rw [WindowEstimator.twoSidedBrownianCov_eq_abs, inner_sub_right]
    ring
  have hsub := integral_sub (hs.add ht) hst
  have hadd := integral_add hs ht
  simp only [Pi.add_apply] at hsub hadd
  unfold WeightedGaussian.gaussianWeightedCov weightedAbsInnerIntegral
  rw [he, integral_div, hsub, hadd]

/-- Continuity of the ACTUAL weighted covariance is DERIVED from ONLY proper w*norm(v).
The proof uses the public absolute-increment kernel identity and a weighted first-moment
Lipschitz bound. This global deterministic kernel fact is not a global process construction. -/
theorem continuous_gaussianWeightedCov (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    Continuous (fun p : E × E ↦ WeightedGaussian.gaussianWeightedCov Q w p.1 p.2) := by
  have hD := continuous_weightedAbsInnerIntegral Q hwm hw hW
  have hh := (((hD.comp continuous_fst).add (hD.comp continuous_snd)).sub
    (hD.comp (continuous_fst.sub continuous_snd))).div_const 2
  simpa only [gaussianWeightedCov_eq_absIntegral Q hwm hw hW, Function.comp_def,
    Pi.add_apply, Pi.sub_apply] using hh

end WeightedKernel


section CenteredLimits

variable {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem memLp_normProfile {X : Ω → LInf A} (hXm : Measurable X)
    (hM : Integrable (fun ω ↦ (⨆ a : A, |X ω a|) ^ 2) P) :
    MemLp (fun ω ↦ ‖X ω‖) 2 P := by
  apply (memLp_two_iff_integrable_sq (measurable_norm.comp hXm).aestronglyMeasurable).mpr
  apply hM.congr
  exact ae_of_all P fun ω ↦ congrArg (fun r : ℝ ↦ r ^ 2) (by
    simpa only [Function.comp_def, Real.norm_eq_abs] using (lp.norm_eq_ciSup (X ω)).symm)

omit [IsProbabilityMeasure P] in
private theorem memLp_ucProfileExtensionLInf_apply (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s))
    (hM : Integrable (fun ω ↦ (⨆ s : S, |X ω s|) ^ 2) P) (b : B) :
    MemLp (fun ω ↦ ucProfileExtensionLInf hj hd X hUC ω b) 2 P := by
  apply (memLp_normProfile hXm hM).of_le
    ((continuous_apply_linf b).measurable.comp
      (measurable_ucProfileExtensionLInf hj hd hXm hUC)).aestronglyMeasurable
  apply ae_of_all
  intro ω
  change ‖ucProfileExtensionLInf hj hd X hUC ω b‖ ≤ ‖‖X ω‖‖
  rw [norm_norm]
  calc ‖ucProfileExtensionLInf hj hd X hUC ω b‖ ≤
      ‖ucProfileExtensionLInf hj hd X hUC ω‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ b
    _ = ‖X ω‖ := norm_ucProfileExtensionLInf hj hd X hUC ω

/-- A constructed centered Gaussian skeleton extends under the SAME sample law.
Proper means and ALL cross-covariances follow by DCT under the old ACTUAL supremum L2;
continuity of the specified target kernel identifies the dense limits. This is an extension
utility; the weighted and source constructors derive all process premises from the countable
construction. -/
theorem isCenteredGaussianProcess_ucProfileExtensionLInf (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s))
    (hM : Integrable (fun ω ↦ (⨆ s : S, |X ω s|) ^ 2) P) {K : B → B → ℝ}
    (hK : Continuous (fun p : B × B ↦ K p.1 p.2))
    (hG : IsCenteredGaussianProcess (fun s ω ↦ X ω s) (fun s t ↦ K (j s) (j t)) P) :
    IsCenteredGaussianProcess (fun b ω ↦ ucProfileExtensionLInf hj hd X hUC ω b) K P := by
  have hN := memLp_normProfile hXm hM
  have hY2 := memLp_ucProfileExtensionLInf_apply hj hd hXm hUC hM
  have hOld2 (s : S) := (hG.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hpoint {u : ℕ → S} {b : B}
      (hu : Tendsto (fun n ↦ j (u n)) atTop (𝓝 b)) (ω : Ω) :
      Tendsto (fun n ↦ X ω (u n)) atTop
        (𝓝 (ucProfileExtensionLInf hj hd X hUC ω b)) := by
    have ht := ((uniformContinuous_ucProfileExtensionLInf hj hd X hUC ω).continuous.tendsto b)
      |>.comp hu
    simpa only [Function.comp_def, ucProfileExtensionLInf_apply] using ht
  have hMean (b : B) : (∫ ω, ucProfileExtensionLInf hj hd X hUC ω b ∂P) = 0 := by
    obtain ⟨u, hu⟩ := exists_seq_denseRange hd b
    have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖)
      (fun n ↦ ((continuous_apply_linf (u n)).measurable.comp hXm).aestronglyMeasurable)
      (hN.integrable one_le_two)
      (fun n ↦ ae_of_all P fun ω ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (X ω) (u n))
      (ae_of_all P fun ω ↦ hpoint hu ω)
    have he : (fun n ↦ ∫ ω, X ω (u n) ∂P) = (fun _ : ℕ ↦ (0 : ℝ)) :=
      funext (fun n ↦ hG.integral_eq_zero (u n))
    simp only [Function.comp_def] at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨isGaussianProcess_ucProfileExtensionLInf hj hd hXm hUC hG.isGaussianProcess,
    hMean, fun b c ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_seq_denseRange hd b
  obtain ⟨v, hv⟩ := exists_seq_denseRange hd c
  have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖ ^ 2)
    (fun n ↦ (((continuous_apply_linf (u n)).measurable.comp hXm).mul
      ((continuous_apply_linf (v n)).measurable.comp hXm)).aestronglyMeasurable)
    hN.integrable_sq (fun n ↦ ae_of_all P fun ω ↦ by
      calc ‖X ω (u n) * X ω (v n)‖ = ‖X ω (u n)‖ * ‖X ω (v n)‖ := norm_mul _ _
        _ ≤ ‖X ω‖ * ‖X ω‖ := mul_le_mul
          (lp.norm_apply_le_norm ENNReal.top_ne_zero (X ω) (u n))
          (lp.norm_apply_le_norm ENNReal.top_ne_zero (X ω) (v n))
          (norm_nonneg _) (norm_nonneg _)
        _ = ‖X ω‖ ^ 2 := (sq _).symm)
    (ae_of_all P fun ω ↦ (hpoint hu ω).mul (hpoint hv ω))
  have he (n : ℕ) : (∫ ω, X ω (u n) * X ω (v n) ∂P) = K (j (u n)) (j (v n)) := by
    have hh := covariance_eq_sub (hOld2 (u n)) (hOld2 (v n))
    simp only [Pi.mul_apply] at hh
    rw [hG.integral_eq_zero, hG.integral_eq_zero] at hh
    simp only [zero_mul, sub_zero] at hh
    exact hh.symm.trans (hG.covariance_eq (u n) (v n))
  have hseq : (fun n ↦ ∫ ω, X ω (u n) * X ω (v n) ∂P) =
      (fun n ↦ K (j (u n)) (j (v n))) := funext he
  simp only [Function.comp_def, Pi.mul_apply] at ht
  rw [hseq] at ht
  have hk := (hK.tendsto (b, c)).comp (hu.prodMk_nhds hv)
  have hprod := tendsto_nhds_unique ht hk
  have hh := covariance_eq_sub (hY2 b) (hY2 c)
  simp only [Pi.mul_apply] at hh
  rw [hMean, hMean] at hh
  simp only [zero_mul, sub_zero] at hh
  exact hh.trans hprod

end CenteredLimits

section UnitBallGeometry

variable {E : Type*} [NormedAddCommGroup E] {T : Set E}

/-- The ACTUAL inclusion of the inherited-metric skeleton into the closed unit ball. -/
def unitBallInclusion (hT : T ⊆ Metric.closedBall (0 : E) 1) :
    T → Metric.closedBall (0 : E) 1 := fun s ↦ ⟨s.1, hT s.2⟩

/-- Both subtypes inherit the SAME ambient metric, so the actual inclusion is isometric. -/
theorem isometry_unitBallInclusion (hT : T ⊆ Metric.closedBall (0 : E) 1) :
    Isometry (unitBallInclusion hT) := fun _ _ ↦ rfl

/-- Ambient closure density implies density in the ACTUAL ball subtype. -/
theorem denseRange_unitBallInclusion (hT : T ⊆ Metric.closedBall (0 : E) 1)
    (hd : Metric.closedBall (0 : E) 1 ⊆ closure T) : DenseRange (unitBallInclusion hT) := by
  intro b
  rw [closure_subtype]
  have he : ((↑) : Metric.closedBall (0 : E) 1 → E) '' Set.range (unitBallInclusion hT) = T := by
    ext v
    constructor
    · rintro ⟨b, ⟨s, rfl⟩, rfl⟩
      exact s.2
    · intro hv
      exact ⟨unitBallInclusion hT ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  rw [he]
  exact hd b.2

end UnitBallGeometry


section ExtensionBundle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bundle the SAME-law extension of an already constructed skeleton. Exact restriction,
whole norm-Borel measurability, actual sup2, tight law and FULL finite Gaussian laws all
refer to the original P. This utility does not manufacture an independent realization. -/
theorem exists_centeredGaussianProfileExtension (hj : Isometry j) (hd : DenseRange j)
    {X : Ω → LInf S} (hXm : Measurable X) (hUC : ∀ ω, UniformContinuous (fun s ↦ X ω s))
    (hM : Integrable (fun ω ↦ (⨆ s : S, |X ω s|) ^ 2) P) {K : B → B → ℝ}
    (hK : Continuous (fun p : B × B ↦ K p.1 p.2))
    (hG : IsCenteredGaussianProcess (fun s ω ↦ X ω s) (fun s t ↦ K (j s) (j t)) P) :
    ∃ Y : Ω → LInf B, Measurable Y ∧ (∀ ω, UniformContinuous (fun b ↦ Y ω b)) ∧
      (∀ ω s, Y ω (j s) = X ω s) ∧ (∀ ω, ‖Y ω‖ = ‖X ω‖) ∧
      Integrable (fun ω ↦ (⨆ b : B, |Y ω b|) ^ 2) P ∧
      IsCenteredGaussianProcess (fun b ω ↦ Y ω b) K P ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf B), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ P.map Y C) ∧
      ∀ (k : ℕ) (c : Fin k → B), (P.map Y).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of (fun i l ↦ K (c i) (c l))) := by
  let Y := ucProfileExtensionLInf hj hd X hUC
  have hYm : Measurable Y := measurable_ucProfileExtensionLInf hj hd hXm hUC
  have hYg := isCenteredGaussianProcess_ucProfileExtensionLInf hj hd hXm hUC hM hK hG
  refine ⟨Y, hYm, uniformContinuous_ucProfileExtensionLInf hj hd X hUC,
    ucProfileExtensionLInf_apply hj hd X hUC, norm_ucProfileExtensionLInf hj hd X hUC,
    integrable_iSup_sq_ucProfileExtensionLInf hj hd X hUC hM, hYg,
    exists_isCompact_ucProfileExtensionLInf hj hd hXm hUC, ?_⟩
  intro k c
  rw [Measure.map_map (continuous_coordVec c).measurable hYm]
  exact hYg.map_toLp_eq c

end ExtensionBundle

section ActualWeightedBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma continuous_weightedCov_restrict (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) (A : Set E) :
    Continuous (fun p : A × A ↦ WeightedGaussian.gaussianWeightedCov Q w p.1.1 p.2.1) := by
  have h : Continuous fun p : A × A => (p.1.1, p.2.1) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  change Continuous ((fun p : E × E => WeightedGaussian.gaussianWeightedCov Q w p.1 p.2) ∘
    (fun p : A × A => (p.1.1, p.2.1)))
  exact (continuous_gaussianWeightedCov Q hwm hw hW).comp h

/-- Derive an ACTUAL weighted full-unit-ball Gaussian process from ONLY measurable
nonnegative w and proper w*norm(v), by constructing its countable skeleton and extending
that SAME whole profile. No GP/continuity/moment/envelope conclusion is an input.
Cattaneo, Jansson and Nagasawa (2020), main p.2212, Corollary MS, supplement p.15.
The result is on the full UNIT BALL, not compatible global shells or a global argmax. -/
theorem exists_weightedGaussianUnitBall (Q : Measure E) {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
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
              (fun b c ↦ WeightedGaussian.gaussianWeightedCov Q w b.1 c.1)
              (ν.prod (gaussianReal 0 1)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Metric.closedBall (0 : E) 1)),
              IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ (ν.prod (gaussianReal 0 1)).map Y C) ∧
            ∀ (k : ℕ) (c : Fin k → Metric.closedBall (0 : E) 1),
              ((ν.prod (gaussianReal 0 1)).map Y).map (coordVec c) = multivariateGaussian 0
                (Matrix.of (fun i l ↦
                  WeightedGaussian.gaussianWeightedCov Q w (c i).1 (c l).1)) := by
  let B0 := Metric.closedBall (0 : E) 1
  let : CompactSpace B0 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  obtain ⟨T, hTc, hT0, hT, hTd⟩ := WeightedGaussian.exists_countable_unitBall_skeleton (E := E)
  obtain ⟨ν, hν, hBridge, G, hGm, hGuc, hGb, hG0, hGg, hG2, ⟨X, hXm, hXeq⟩, hraw⟩ :=
    WeightedGaussian.exists_weightedGaussianSkeleton Q hwm hw hW hTc hT0 hT
  let := hν
  have hXuc (p : LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) :
      UniformContinuous (fun s ↦ X p s) := by simpa only [hXeq] using hGuc p
  have hX2 : Integrable (fun p ↦ (⨆ s : T, |X p s|) ^ 2) (ν.prod (gaussianReal 0 1)) := by
    simpa only [hXeq] using hG2
  let jT := unitBallInclusion hT
  have hj := isometry_unitBallInclusion hT
  have hd := denseRange_unitBallInclusion hT hTd
  let K : B0 → B0 → ℝ := fun b c ↦ WeightedGaussian.gaussianWeightedCov Q w b.1 c.1
  have hK : Continuous (fun p : B0 × B0 ↦ K p.1 p.2) :=
    continuous_weightedCov_restrict Q hwm hw hW B0
  have hgX : IsCenteredGaussianProcess (fun s p ↦ X p s) (fun s t ↦ K (jT s) (jT t))
      (ν.prod (gaussianReal 0 1)) := by
    have he : (fun s p ↦ X p s) = G := by funext s p; exact hXeq p s
    rw [he]
    exact hGg
  obtain ⟨Y, hYm, hYuc, hYr, hYnorm, hY2, hYg, hYt, hYf⟩ :=
    exists_centeredGaussianProfileExtension hj hd hXm hXuc hX2 hK hgX
  refine ⟨T, hT, hTc, hT0, hTd, ν, hν, X, hXm, hXuc, Y, hYm, hYuc, hYr,
    ?_, hYnorm, hY2, hYg, hYt, hYf⟩
  intro p
  calc Y p ⟨0, by simp⟩ = X p ⟨0, hT0⟩ := hYr p ⟨0, hT0⟩
    _ = G ⟨0, hT0⟩ p := hXeq p ⟨0, hT0⟩
    _ = 0 := hG0 p

end ActualWeightedBall

end EmpiricalProcess.WeightedUnitBall
