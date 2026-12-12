/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianEstimatorCompact
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap
import EmpiricalProcess.Literature.CubeRootBootstrapConditional
import EmpiricalProcess.Bootstrap.BL

/-!
# Compact-domain localization for the reshaped maximum-score bootstrap

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p.2210, and
supplement Lemma A.6, p.6, Condition MS(iii), p.14, and Corollary MS, p.15.
The global Efron uniform law is restricted from a convex containing ball to the
ORIGINAL compact parameter set. The actual joint bootstrap localization follows
from the original near-max contract and consistent data-only curvature. Conditional
rare agreement uses proper section integrals and the joint-to-conditional upper
bound. Localization derives consistency rather than assuming it. The law-transfer
lemma takes an existing conditional limit for a comparison statistic.
-/

namespace EmpiricalProcess.CubeRoot.GaussianBootstrapCompact

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

section EfronLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The global Efron tilted-score deviation vanishes on any compact ORIGINAL
parameter set. The proof restricts the maximal bound on a convex containing ball;
no near maximization on that ball is needed. Local ingredient for Cattaneo,
Jansson and Nagasawa (2020), Theorem 1, display (10), p.2210, and Lemma A.6, p.6. -/
theorem tendsto_uniform_msTilt_boot_of_isCompact
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool × ℝ × E) (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P)
    (θ0 : E) {Θ : Set E} (hΘ : IsCompact Θ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ.prod (efronMeasure n)) {p : Ω × (Fin n → Fin n) |
      ∃ θ ∈ Θ, ε < |sampleMean (fun z θ ↦ msTiltCrit θ0 θ z)
        (fun j ↦ X (p.2 j) p.1) θ -
          sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun i : Fin n ↦ X i p.1) θ|})
      atTop (𝓝 0) := by
  obtain ⟨R, hR, hcover⟩ := hΘ.isBounded.subset_closedBall_lt 0 θ0
  obtain ⟨C, _hC, hPollard⟩ := exists_pollard_msTilt_boot θ0
  have hmax : ∀ᶠ n : ℕ in atTop,
      outerLIntegral (μ.prod (efronMeasure n))
        (fun p ↦ ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun j ↦ X (p.2 j) p.1) θ -
            sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun i : Fin n ↦ X i p.1) θ|) ≤
        ENNReal.ofReal (C * Real.sqrt (1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (outerLIntegral_comp_bootSample_le hX (hlawn n) (efronMeasure n)
      (fun p ↦ ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun j ↦ p.1 (p.2 j)) θ -
          sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) p.1 θ|)).trans ?_
    refine (outerLIntegral_mono (fun p ↦ ?_)).trans
      (((hPollard P (by omega)).1 (closedBall θ0 R) (convex_closedBall θ0 R)
        R hR ball_subset_closedBall))
    exact iSup₂_le fun θ hθ ↦ le_iSup₂_of_le θ (hcover hθ) le_rfl
  have hlim := tendsto_measure_lt_of_maximal
    (μ := fun n ↦ μ.prod (efronMeasure n))
    (X := fun n p ↦ ⨆ θ ∈ Θ, ENNReal.ofReal
      |sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun j ↦ X (p.2 j) p.1) θ -
        sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun i : Fin n ↦ X i p.1) θ|)
    (e := fun _ ↦ 1) (q := fun _ ↦ 1) (A := 1) hmax
    (Eventually.of_forall fun _ ↦ one_pos)
    (Eventually.of_forall fun _ ↦ by norm_num)
    (by simpa only [mul_one] using tendsto_natCast_atTop_atTop) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  rintro p ⟨θ, hθ, hx⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2 hx).trans_le
    (le_iSup₂_of_le θ hθ le_rfl)

/-- The ORIGINAL reshaped bootstrap near-maximizer is jointly consistent relative
to the sample estimator on an arbitrary compact parameter set. The Efron uniform
law and Lemma A.6 derive this result from actual density/null ties, a consistent
data-only form and coercivity, rather than assuming a bootstrap rate or
consistency conclusion. Cattaneo, Jansson and Nagasawa (2020), Lemma A.6, p.6. -/
theorem tendsto_measure_norm_boot_sub_of_isCompact
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hfB : ∀ v t, f v t ≤ B)
    (X : ℕ → Ω → Bool × ℝ × E) (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P)
    (θ0 : E) {Θ : Set E} (hΘ : IsCompact Θ)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop (fun _ ↦ H))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {hat : ℕ → Ω → E} (hhatΘ : ∀ n ω, hat n ω ∈ Θ)
    {boot : ∀ n, Ω → (Fin n → Fin n) → E} (hbootΘ : ∀ n ω w, boot n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ X (p.2 j) p.1))
          (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ X i p.1))
          (hat n p.1) (Ht n p.1) (boot n p.1 p.2) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ X (p.2 j) p.1))
          (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ X i p.1))
          (hat n p.1) (Ht n p.1) θ}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | δ < ‖boot n p.1 p.2 - hat n p.1‖}) atTop (𝓝 0) := by
  have hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd hfB
  let Mstar : ∀ n, (Ω × (Fin n → Fin n)) → E → ℝ :=
    fun n p ↦ sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun j ↦ X (p.2 j) p.1)
  let Mhat : ∀ n, (Ω × (Fin n → Fin n)) → E → ℝ :=
    fun n p ↦ sampleMean (fun z θ ↦ msTiltCrit θ0 θ z) (fun i : Fin n ↦ X i p.1)
  let Rhat : ∀ n, (Ω × (Fin n → Fin n)) → E → ℝ :=
    fun n p ↦ reshape (Mstar n p) (Mhat n p) (hat n p.1) (Ht n p.1)
  have hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ, ε < |Mstar n p θ - Mhat n p θ|})
      atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_uniform_msTilt_boot_of_isCompact P X hX hlawn θ0 hΘ hε
  have hHjoint : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ε < ‖Ht n p.1 - H‖}) atTop (𝓝 0) := by
    intro ε hε
    have heq (n : ℕ) : (μ.prod (efronMeasure n))
        {p : Ω × (Fin n → Fin n) | ε < ‖Ht n p.1 - H‖} =
        μ {ω | ε < ‖Ht n ω - H‖} := by
      have hs : {p : Ω × (Fin n → Fin n) | ε < ‖Ht n p.1 - H‖} =
          {ω | ε < ‖Ht n ω - H‖} ×ˢ (Set.univ : Set (Fin n → Fin n)) := by
        ext p
        simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
      rw [hs, Measure.prod_prod, measure_univ, mul_one]
    have hnorm : Tendsto (fun n ↦ μ {ω | ε < ‖Ht n ω - H‖}) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using hH ε hε
    exact hnorm.congr (fun n ↦ (heq n).symm)
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  have htilt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
        Rhat n p (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Rhat n p θ})
      atTop (𝓝 0) :=
    tendsto_near_reshape_msTilt_of_msCritVec hnull θ0 hX hlawn hnear
  have hOrd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
        Rhat n p (boot n p.1 p.2) + ε < Rhat n p θ}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_near_of_near_rate (μ := fun n ↦ μ.prod (efronMeasure n))
      (Θ := Θ) (Mhat := Rhat) (θhat := fun n p ↦ boot n p.1 p.2) hr htilt ε hε
  exact tendsto_measure_norm_reshape_sub (Θ := Θ) (Mstar := Mstar) (Mhat := Mhat)
    hstoch hHjoint hκ hcoer (fun n p ↦ hhatΘ n p.1)
    (fun n p ↦ hbootΘ n p.1 p.2) hOrd hδ

end EfronLocalization

section ConditionalRare

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- Laws of two measurable maps from the SAME probability space have bounded
Lipschitz distance at most twice their disagreement probability. All section test
integrals are proper before integral subtraction. Local transfer ingredient for
Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p.2210. -/
theorem dBL_map_le_disagreement {W : Type*} [MeasurableSpace W]
    (ν : Measure W) [IsProbabilityMeasure ν] {U V : W → D}
    (hU : Measurable U) (hV : Measurable V) :
    dBL (ν.map U) (ν.map V) ≤ 2 * (ν {w | U w ≠ V w}).toReal := by
  let A : Set W := toMeasurable ν {w | U w ≠ V w}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hBA : {w | U w ≠ V w} ⊆ A := subset_toMeasurable _ _
  unfold dBL
  refine Real.iSup_le (fun f ↦ ?_) (by positivity)
  have hfc : Continuous (f : D → ℝ) := f.2.2.continuous
  have hOne : Integrable (fun _ : W ↦ (1 : ℝ)) ν := integrable_const 1
  have hfi : Integrable (fun w ↦ (f : D → ℝ) (U w)) ν :=
    hOne.mono' (hfc.measurable.comp hU).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using f.2.1 (U w))
  have hgi : Integrable (fun w ↦ (f : D → ℝ) (V w)) ν :=
    hOne.mono' (hfc.measurable.comp hV).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using f.2.1 (V w))
  have hmU : (∫ z, (f : D → ℝ) z ∂ν.map U) = ∫ w, (f : D → ℝ) (U w) ∂ν :=
    integral_map hU.aemeasurable hfc.aestronglyMeasurable
  have hmV : (∫ z, (f : D → ℝ) z ∂ν.map V) = ∫ w, (f : D → ℝ) (V w) ∂ν :=
    integral_map hV.aemeasurable hfc.aestronglyMeasurable
  rw [hmU, hmV, ← integral_sub hfi hgi]
  have hb (w : W) : |(f : D → ℝ) (U w) - (f : D → ℝ) (V w)| ≤
      A.indicator (fun _ ↦ (2 : ℝ)) w := by
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith [f.2.1 (U w), f.2.1 (V w)])
    · have heq : U w = V w := by
        by_contra hn
        exact h (hBA hn)
      rw [indicator_of_notMem h, heq, sub_self, abs_zero]
  calc
    |∫ w, (f : D → ℝ) (U w) - (f : D → ℝ) (V w) ∂ν| ≤
        ∫ w, |(f : D → ℝ) (U w) - (f : D → ℝ) (V w)| ∂ν :=
          abs_integral_le_integral_abs
    _ ≤ ∫ w, A.indicator (fun _ ↦ (2 : ℝ)) w ∂ν :=
      integral_mono (hfi.sub hgi).abs ((integrable_const 2).indicator hA) hb
    _ = 2 * (ν {w | U w ≠ V w}).toReal := by
      rw [integral_indicator_const (2 : ℝ) hA]
      change (ν A).toReal * 2 = _
      rw [show ν A = ν {w | U w ≠ V w} from measure_toMeasurable (μ := ν) _]
      ring

/-- Vanishing JOINT disagreement transfers a conditional weak limit between two
jointly measurable statistics under the same resampling laws. The proof uses
proper bounded section integrals and the outer joint-to-conditional upper bound,
without an assumed Fubini identity for arbitrary outer sections. Local ingredient
for Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p.2210. -/
theorem condWeakConvOuterProb_of_joint_rareAgreement
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    {U V : ∀ n, Ω → W n → D}
    (hU : ∀ n, Measurable (Function.uncurry (U n)))
    (hV : ∀ n, Measurable (Function.uncurry (V n)))
    {L : Measure D} [IsProbabilityMeasure L]
    (hLimit : CondWeakConvOuterProb μ (fun n ω ↦ (ν n).map (U n ω)) atTop L)
    (hJoint : Tendsto (fun n ↦ (μ.prod (ν n))
      {p : Ω × W n | U n p.1 p.2 ≠ V n p.1 p.2}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω ↦ (ν n).map (V n ω)) atTop L := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hε4 : 0 < ε / 4 := by linarith
  have hCond := tendsto_measure_lt_measure_prodMk_preimage hJoint
    (η := ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr hε4)
  have hsum := (hLimit (ε / 2) hε2).add hCond
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hbad : ε / 2 < dist (dBL ((ν n).map (U n ω)) L) 0
  · exact Or.inl hbad
  · right
    by_contra hn
    change ¬ENNReal.ofReal (ε / 4) < ν n {w : W n | U n ω w ≠ V n ω w} at hn
    have hp : (ν n {w : W n | U n ω w ≠ V n ω w}).toReal ≤ ε / 4 := by
      have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (not_lt.mp hn)
      simpa only [ENNReal.toReal_ofReal hε4.le] using hb
    have hUw : Measurable (U n ω) :=
      (hU n).comp (measurable_const.prodMk measurable_id)
    have hVw : Measurable (V n ω) :=
      (hV n).comp (measurable_const.prodMk measurable_id)
    have hdist := dBL_map_le_disagreement (ν n) hUw hVw
    have ht := dBL_triangle ((ν n).map (V n ω)) ((ν n).map (U n ω)) L
    rw [dBL_comm ((ν n).map (V n ω)) ((ν n).map (U n ω))] at ht
    have hlow : dBL ((ν n).map (U n ω)) L ≤ ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
        using not_lt.mp hbad
    have hhigh : ε < dBL ((ν n).map (V n ω)) L := by
      change ε < dist (dBL ((ν n).map (V n ω)) L) 0 at hω
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] using hω
    linarith

end ConditionalRare

section OuterPullbacks

/-- A measure-preserving map gives an UPPER bound for the outer probability of
every preimage event. Equality is not assumed for an arbitrary nonmeasurable set.
Local iid-transfer ingredient for Cattaneo, Jansson and Nagasawa (2020),
Theorem 1, displays (9)–(10), p.2210. -/
theorem measure_preimage_le_of_measurePreserving
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {T : A → B}
    (hT : MeasurePreserving T μ ν) (S : Set B) : μ (T ⁻¹' S) ≤ ν S := by
  calc
    μ (T ⁻¹' S) ≤ μ (T ⁻¹' toMeasurable ν S) :=
      measure_mono fun x hx ↦ subset_toMeasurable _ _ hx
    _ = ν (toMeasurable ν S) :=
      hT.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = ν S := measure_toMeasurable S

end OuterPullbacks

section PointTruncation

variable {E : Type*} [NormedAddCommGroup E]

/-- Closed-ball localization retains a point in the ball and otherwise returns
the true point. It is a pointwise device, with no sampling rate assumption.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), Lemma A.6, p.6,
and Theorem 1, display (10), p.2210. -/
noncomputable def truncatePoint (θ0 : E) (ρ : ℝ) (θ : E) : E := by
  classical
  exact if θ ∈ closedBall θ0 ρ then θ else θ0

/-- Localization always returns a point of the closed ball when its radius is
nonnegative. Local ingredient for Cattaneo, Jansson and Nagasawa (2020),
Lemma A.6, p.6, and Theorem 1, display (10), p.2210. -/
theorem truncatePoint_mem (θ0 : E) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) :
    truncatePoint θ0 ρ θ ∈ closedBall θ0 ρ := by
  classical
  by_cases hθ : θ ∈ closedBall θ0 ρ
  · simpa only [truncatePoint, ite_eq_left hθ] using hθ
  · simpa only [truncatePoint, ite_eq_right hθ] using mem_closedBall_self (x := θ0) hρ

variable [MeasurableSpace E] [BorelSpace E]

/-- Closed-ball localization is Borel measurable, so composing a measurable
statistic requires no topology on its sample space. Local ingredient for
Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p.2210. -/
theorem measurable_truncatePoint (θ0 : E) (ρ : ℝ) : Measurable (truncatePoint θ0 ρ) := by
  classical
  exact Measurable.ite isClosed_closedBall.measurableSet measurable_id measurable_const

end PointTruncation

section ReshapeTruncation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Failure of local ORIGINAL-reshape near maximization is contained in the
two localization failures and the ORIGINAL-domain failure, with the SAME
data-only form and tolerance. This is a deterministic containment, not an
assumed bootstrap consistency result. Local ingredient for Cattaneo, Jansson
and Nagasawa (2020), Lemma A.6, p.6, and display (10), p.2210. -/
theorem reshape_nearMaxFailure_truncate_subset
    {A W : Type*} (θ0 : E) (ρ τ : ℝ) {Θ : Set E}
    (hball : closedBall θ0 ρ ⊆ Θ)
    (hat : A → E) (boot : A → W → E)
    (Mstar : A × W → E → ℝ) (Mhat : A → E → ℝ)
    (Ht : A → E →L[ℝ] E →L[ℝ] ℝ) :
    {p : A × W | ∃ θ ∈ closedBall θ0 ρ,
      reshape (Mstar p) (Mhat p.1) (truncatePoint θ0 ρ (hat p.1)) (Ht p.1)
        (truncatePoint θ0 ρ (boot p.1 p.2)) + τ <
      reshape (Mstar p) (Mhat p.1) (truncatePoint θ0 ρ (hat p.1)) (Ht p.1) θ} ⊆
      ({p : A × W | ρ < dist (hat p.1) θ0} ∪
       {p : A × W | ρ < dist (boot p.1 p.2) θ0}) ∪
      {p : A × W | ∃ θ ∈ Θ,
        reshape (Mstar p) (Mhat p.1) (hat p.1) (Ht p.1) (boot p.1 p.2) + τ <
          reshape (Mstar p) (Mhat p.1) (hat p.1) (Ht p.1) θ} := by
  classical
  rintro p ⟨θ, hθ, hlt⟩
  by_cases hh : hat p.1 ∈ closedBall θ0 ρ
  · by_cases hb : boot p.1 p.2 ∈ closedBall θ0 ρ
    · right
      refine ⟨θ, hball hθ, ?_⟩
      simpa only [truncatePoint, ite_eq_left hh, ite_eq_left hb] using hlt
    · left
      right
      exact lt_of_not_ge (by simpa only [mem_closedBall] using hb)
  · left
    left
    exact lt_of_not_ge (by simpa only [mem_closedBall] using hh)

/-- Vanishing JOINT localization events transfer the original-reshape near-max
contract to the closed local ball with the same rate/tolerance and original
data-only form. These rare events are utility inputs; the final bootstrap engine
must derive them. Local ingredient for Cattaneo, Jansson and Nagasawa (2020),
Lemma A.6, p.6, and Theorem 1, display (10), p.2210. -/
theorem tendsto_near_truncate_reshape
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] (ν : ∀ n, Measure (W n))
    (θ0 : E) (ρ : ℝ) {Θ : Set E} (hball : closedBall θ0 ρ ⊆ Θ)
    (hat : ℕ → A → E) (boot : ∀ n, A → W n → E)
    (Mstar : ∀ n, A × W n → E → ℝ) (Mhat : ℕ → A → E → ℝ)
    (Ht : ℕ → A → E →L[ℝ] E →L[ℝ] ℝ) (r : ℕ → ℝ)
    (hhatRare : Tendsto (fun n ↦ (μ.prod (ν n))
      {p : A × W n | ρ < dist (hat n p.1) θ0}) atTop (𝓝 0))
    (hbootRare : Tendsto (fun n ↦ (μ.prod (ν n))
      {p : A × W n | ρ < dist (boot n p.1 p.2) θ0}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (ν n))
      {p : A × W n | ∃ θ ∈ Θ,
        reshape (Mstar n p) (Mhat n p.1) (hat n p.1) (Ht n p.1) (boot n p.1 p.2) +
          ε / (r n) ^ 2 < reshape (Mstar n p) (Mhat n p.1) (hat n p.1) (Ht n p.1) θ})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ.prod (ν n)) {p : A × W n | ∃ θ ∈ closedBall θ0 ρ,
      reshape (Mstar n p) (Mhat n p.1) (truncatePoint θ0 ρ (hat n p.1)) (Ht n p.1)
        (truncatePoint θ0 ρ (boot n p.1 p.2)) + ε / (r n) ^ 2 <
      reshape (Mstar n p) (Mhat n p.1) (truncatePoint θ0 ρ (hat n p.1)) (Ht n p.1) θ})
      atTop (𝓝 0) := by
  have hsum := (hhatRare.add hbootRare).add (hnear ε hε)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  exact (measure_mono (reshape_nearMaxFailure_truncate_subset θ0 ρ (ε / (r n) ^ 2)
    hball (hat n) (boot n) (Mstar n) (Mhat n) (Ht n))).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

end ReshapeTruncation

private theorem tendsto_measure_preimage_zero
    {A B : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    {μ : ∀ n, Measure (A n)} {ν : ∀ n, Measure (B n)} {T : ∀ n, A n → B n}
    (hT : ∀ n, MeasurePreserving (T n) (μ n) (ν n)) (S : ∀ n, Set (B n))
    (h : Tendsto (fun n ↦ ν n (S n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ n (T n ⁻¹' S n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ measure_preimage_le_of_measurePreserving (hT n) (S n))

section ProvidedWitnessEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The ORIGINAL reshaped bootstrap on an arbitrary compact parameter set has
the conditional limit of the PROVIDED actual Gaussian process and selector.
Canonical finite-row near-max and consistent data-only curvature inputs are
transported to any measurable iid prefix law. Sample and JOINT bootstrap
localization are DERIVED, the same Hessian is kept fixed over resamples, and
the convex local-ball result is transferred back by conditional rare agreement.
This supporting engine constructs no process or selector. Density/population
geometry and procedure measurability remain explicit. Cattaneo, Jansson and
Nagasawa (2020), Theorem 1, display (10), p.2210; supplement Lemma A.6, p.6,
Condition MS(iii) and Corollary MS, pp.14–17. -/
theorem condWeakConvOuterProb_msVecBootstrap_of_isCompact
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ ↦ ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ)
    (hD2c : ContinuousAt D2M θ0) (hpd : ∀ s : E, s ≠ 0 → D2M θ0 s s < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable (fun ω ↦ G0 ω s))
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω ↦ G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E) (hhatm : ∀ n, Measurable (hat n))
    (hhatΘ : ∀ n x, hat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0))
    (Ht : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (_hHtm : ∀ n, Measurable (Ht n))
    (hH : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ε < ‖Ht n x - (-D2M θ0)‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ P).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Ht n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Ht n p.1) θ})
      atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Bool × ℝ × E) (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P) :
    CondWeakConvOuterProb μ
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (P'.map sl) := by
  let ξ : ∀ n, Ω → (Fin n → Bool × ℝ × E) := fun n ω i ↦ X i ω
  have hξ (n : ℕ) : MeasurePreserving (ξ n) μ (Measure.pi fun _ : Fin n ↦ P) :=
    ⟨measurable_pi_iff.2 (fun i : Fin n ↦ hX i), hlawn n⟩
  have hpair (n : ℕ) : MeasurePreserving
      (fun p : Ω × (Fin n → Fin n) ↦ (ξ n p.1, p.2))
      (μ.prod (efronMeasure n)) ((Measure.pi fun _ : Fin n ↦ P).prod (efronMeasure n)) :=
    (hξ n).prod (MeasurePreserving.id (efronMeasure n))
  have hfst (n : ℕ) : MeasurePreserving
      (Prod.fst : Ω × (Fin n → Fin n) → Ω) (μ.prod (efronMeasure n)) μ :=
    measurePreserving_fst
  let a : ℕ → Ω → E := fun n ω ↦ hat n (ξ n ω)
  let b : ∀ n, Ω → (Fin n → Fin n) → E := fun n ω w ↦ boot n (ξ n ω) w
  let Hdata : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ := fun n ω ↦ Ht n (ξ n ω)
  have ham (n : ℕ) : Measurable (a n) := (hhatm n).comp (hξ n).measurable
  have hbm (n : ℕ) : Measurable (Function.uncurry (b n)) :=
    (hbootm n).comp (hpair n).measurable
  have hHdata : TendstoOuterProb μ Hdata atTop (fun _ ↦ -D2M θ0) := by
    intro ε hε
    have ht := tendsto_measure_preimage_zero hξ
      (fun n ↦ {x : Fin n → Bool × ℝ × E | ε < ‖Ht n x - (-D2M θ0)‖}) (hH ε hε)
    simpa only [Hdata, ξ, Set.preimage_ofPred_eq, dist_eq_norm] using ht
  have hNearData : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ X (p.2 j) p.1))
          (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ X i p.1))
          (a n p.1) (Hdata n p.1) (b n p.1 p.2) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ X (p.2 j) p.1))
          (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ X i p.1))
          (a n p.1) (Hdata n p.1) θ}) atTop (𝓝 0) := by
    intro ε hε
    exact tendsto_measure_preimage_zero hpair
      (fun n ↦ {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Ht n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Ht n p.1) θ})
      (hnearB ε hε)
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hconsPi (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
        {x | δ < dist (hat n x) θ0}) atTop (𝓝 0) :=
    GaussianEstimatorCompact.tendsto_measure_dist_msVecEstimator_of_isCompact
      P hd hfm hf0 hfB hV hΘ hθ0 hfc huniq hhatΘ hnear hδ
  have hcons (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ μ {ω | δ < dist (a n ω) θ0}) atTop (𝓝 0) :=
    tendsto_measure_preimage_zero hξ
      (fun n ↦ {x : Fin n → Bool × ℝ × E | δ < dist (hat n x) θ0}) (hconsPi δ hδ)
  have hhatJoint (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (μ.prod (efronMeasure n))
        {p : Ω × (Fin n → Fin n) | δ < dist (a n p.1) θ0}) atTop (𝓝 0) :=
    tendsto_measure_preimage_zero hfst (fun n ↦ {ω : Ω | δ < dist (a n ω) θ0})
      (hcons δ hδ)
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive_of_posDef (-D2M θ0) (fun s hs ↦ by
    simp only [neg_apply]
    linarith [hpd s hs])
  have hrel (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (μ.prod (efronMeasure n))
        {p : Ω × (Fin n → Fin n) | δ < ‖b n p.1 p.2 - a n p.1‖}) atTop (𝓝 0) :=
    tendsto_measure_norm_boot_sub_of_isCompact P hd hfB X hX hlawn θ0 hΘ
      hHdata hκ hcoer (fun n ω ↦ hhatΘ n (ξ n ω))
      (fun n ω w ↦ hbootΘ n (ξ n ω) w) hNearData hδ
  have hbootJoint (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (μ.prod (efronMeasure n))
        {p : Ω × (Fin n → Fin n) | δ < dist (b n p.1 p.2) θ0}) atTop (𝓝 0) := by
    have hhalf : 0 < δ / 2 := by linarith
    have hs := (hrel (δ / 2) hhalf).add (hhatJoint (δ / 2) hhalf)
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp
    by_cases hb : δ / 2 < ‖b n p.1 p.2 - a n p.1‖
    · exact Or.inl hb
    · right
      by_contra hh
      have hbd : dist (b n p.1 p.2) (a n p.1) ≤ δ / 2 := by
        simpa only [dist_eq_norm] using not_lt.mp hb
      have hhd : dist (a n p.1) θ0 ≤ δ / 2 := not_lt.mp hh
      have ht := dist_triangle (b n p.1 p.2) (a n p.1) θ0
      change δ < dist (b n p.1 p.2) θ0 at hp
      linarith
  let ρ : ℝ := η / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρη : ρ < η := by dsimp [ρ]; linarith
  have hclosed : closedBall θ0 ρ ⊆ Θ := (closedBall_subset_ball hρη).trans hint
  have hball : ball θ0 ρ ⊆ ball θ0 η := ball_subset_ball hρη.le
  let aL : ℕ → Ω → E := fun n ω ↦ truncatePoint θ0 ρ (a n ω)
  let bL : ∀ n, Ω → (Fin n → Fin n) → E :=
    fun n ω w ↦ truncatePoint θ0 ρ (b n ω w)
  have haLm (n : ℕ) : Measurable (aL n) :=
    (measurable_truncatePoint θ0 ρ).comp (ham n)
  have hbLm (n : ℕ) : Measurable (Function.uncurry (bL n)) :=
    (measurable_truncatePoint θ0 ρ).comp (hbm n)
  have hNearLocal : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ {ω | ∃ θ ∈ closedBall θ0 ρ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (aL n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0) := by
    intro ε hε
    have ht := tendsto_measure_preimage_zero hξ
      (fun n ↦ {x : Fin n → Bool × ℝ × E | ∃ θ ∈ closedBall θ0 ρ,
        (n : ℝ)⁻¹ * ∑ i, msCritVec
          (GaussianEstimatorCompact.localEstimator θ0 ρ hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      (GaussianEstimatorCompact.tendsto_near_localEstimator P θ0 hρ hclosed hat
        (hconsPi ρ hρ) hnear hε)
    simpa only [aL, a, ξ, truncatePoint, GaussianEstimatorCompact.localEstimator,
      Set.preimage_ofPred_eq] using ht
  let Mstar : ∀ n, Ω × (Fin n → Fin n) → E → ℝ :=
    fun n p ↦ sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ X (p.2 j) p.1)
  let Mhat : ℕ → Ω → E → ℝ :=
    fun n ω ↦ sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ X i ω)
  have hNearBootLocal : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) | ∃ θ ∈ closedBall θ0 ρ,
        reshape (Mstar n p) (Mhat n p.1) (aL n p.1) (Hdata n p.1) (bL n p.1 p.2) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (Mstar n p) (Mhat n p.1) (aL n p.1) (Hdata n p.1) θ}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_near_truncate_reshape μ (fun n ↦ efronMeasure n) θ0 ρ hclosed
      a b Mstar Mhat Hdata (fun n ↦ (n : ℝ) ^ (1 / 3 : ℝ))
      (hhatJoint ρ hρ) (hbootJoint ρ hρ) hNearData hε
  have hLocal : CondWeakConvOuterProb μ
      (fun n ω ↦ (efronMeasure n).map
        (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (bL n ω w - aL n ω))) atTop (P'.map sl) :=
    condWeakConvOuterProb_msVecBootstrap_argmax P hd hfm hf0 hfB hV
      (isCompact_closedBall θ0 ρ) (convex_closedBall θ0 ρ) hρ ball_subset_closedBall hfc
      (fun θ hθ ↦ hDM θ (hball hθ)) (fun θ hθ ↦ hD2M θ (hball hθ)) hD2c hpd
      (fun θ hθ hne ↦ huniq θ (hclosed hθ) hne) hG0m hG0c hG0 hslm hsl hX hlawn
      haLm (fun n ω ↦ truncatePoint_mem θ0 hρ.le (a n ω)) hNearLocal hHdata
      hbLm (fun n ω w ↦ truncatePoint_mem θ0 hρ.le (b n ω w)) hNearBootLocal
  have hDisagree : Tendsto (fun n ↦ (μ.prod (efronMeasure n))
      {p : Ω × (Fin n → Fin n) |
        (n : ℝ) ^ (1 / 3 : ℝ) • (bL n p.1 p.2 - aL n p.1) ≠
          (n : ℝ) ^ (1 / 3 : ℝ) • (b n p.1 p.2 - a n p.1)}) atTop (𝓝 0) := by
    have hs := (hhatJoint ρ hρ).add (hbootJoint ρ hρ)
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp
    by_cases hh : a n p.1 ∈ closedBall θ0 ρ
    · by_cases hb : b n p.1 p.2 ∈ closedBall θ0 ρ
      · exfalso
        change (n : ℝ) ^ (1 / 3 : ℝ) • (bL n p.1 p.2 - aL n p.1) ≠
          (n : ℝ) ^ (1 / 3 : ℝ) • (b n p.1 p.2 - a n p.1) at hp
        apply hp
        simp only [bL, aL, truncatePoint, ite_eq_left hb, ite_eq_left hh]
      · right
        exact lt_of_not_ge (by simpa only [mem_closedBall] using hb)
    · left
      exact lt_of_not_ge (by simpa only [mem_closedBall] using hh)
  have hUL (n : ℕ) : Measurable (Function.uncurry
      (fun ω w ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (bL n ω w - aL n ω))) := by
    have hm : Measurable (fun p : Ω × (Fin n → Fin n) ↦ bL n p.1 p.2 - aL n p.1) :=
      (hbLm n).sub ((haLm n).comp measurable_fst)
    exact (measurable_const : Measurable
      (fun _ : Ω × (Fin n → Fin n) ↦ (n : ℝ) ^ (1 / 3 : ℝ))).smul hm
  have hVR (n : ℕ) : Measurable (Function.uncurry
      (fun ω w ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (b n ω w - a n ω))) := by
    have hm : Measurable (fun p : Ω × (Fin n → Fin n) ↦ b n p.1 p.2 - a n p.1) :=
      (hbm n).sub ((ham n).comp measurable_fst)
    exact (measurable_const : Measurable
      (fun _ : Ω × (Fin n → Fin n) ↦ (n : ℝ) ^ (1 / 3 : ℝ))).smul hm
  exact condWeakConvOuterProb_of_joint_rareAgreement μ (fun n ↦ efronMeasure n)
    hUL hVR hLocal hDisagree

end ProvidedWitnessEngine


universe uBootstrapIid

section RichBootstrapHeadlines

open MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- ONE inherited constructor and the ZERO-constructor compact bootstrap
engine give sampling (9) and conditional bootstrap (10) to the SAME selected
law, retaining all process/unit/trajectory/radius/selector fields. Theta need
not be convex. Actual population geometry, consistent data-only curvature and
original canonical sample/joint bootstrap near-max remain explicit, with
measurable procedures and ANY measurable iid source. Cattaneo, Jansson and
Nagasawa (2020), Theorem 1, displays (9)–(10), p.2210; supplement MS(iii) and
Corollary MS, pp.14–17. -/
theorem exists_gaussianBootstrap_argmax (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (hθhatm : ∀ n, Measurable (θhat n))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ε < ‖Hn n x - (-D2M θ0)‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ P).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0)) :
    let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
    let w := GaussianSkeleton.sourceBoundaryWeight f θ0
    let Happ := -D2M θ0
    ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
      IsProbabilityMeasure μ ∧
      ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
        Measurable F ∧ (∀ x, F x 0 = 0) ∧
        F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
        μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s)
          (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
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
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
        (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
          (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
          (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
          WeakConv (fun _ : ℕ ↦ ν)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
            atTop (μ.map S)) ∧
        CondWeakConvOuterProb (canonLaw P)
          (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
            (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
        (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A)
          [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
          (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
          (_hXLaw : ∀ i, ν.map (X i) = P),
          CondWeakConvOuterProb ν
            (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
              (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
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
  have hOld :
    let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
    let w := GaussianSkeleton.sourceBoundaryWeight f θ0
    let Happ := -D2M θ0
    ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
      IsProbabilityMeasure μ ∧
      ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
        Measurable F ∧ (∀ x, F x 0 = 0) ∧
        F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
        μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s)
          (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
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
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
        (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
          (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
          (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
          WeakConv (fun _ : ℕ ↦ ν)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
            atTop (μ.map S)) ∧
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
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) :=
    GaussianEstimatorCompact.exists_gaussianEstimator_argmax P hd hfm
      hf0 hfB hx2 hΘ hη hint hfc hDM hD2M hD2c hpd huniq hθhatΘ hnear
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hGD, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hWeak, hAnySampling, hunit⟩ := hOld
  let _ := hμ
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, neg_apply, neg_div, sub_neg_eq_add] using hStrict
  have hCanonical : CondWeakConvOuterProb (canonLaw P)
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) :=
    condWeakConvOuterProb_msVecBootstrap_of_isCompact P hd hfm
    hf0 hfB hx2 hΘ hη hint hfc
    hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGD hSm hStrictD
    θhat hθhatm hθhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB
      (canonLaw P) (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
      (fun n ↦ Measure.map_infinitePi_fin_eq_pi P n)
  have hAnyConditional (A : Type uBootstrapIid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = P) :
      CondWeakConvOuterProb ν
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S) :=
    condWeakConvOuterProb_msVecBootstrap_of_isCompact P hd hfm
    hf0 hfB hx2 hΘ hη hint hfc
    hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGD hSm hStrictD
    θhat hθhatm hθhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB
      ν X hXm (fun n ↦ EmpiricalProcess.map_sample_eq_pi hXm hInd hXLaw n)
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hGD, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST,
    hWeak, hAnySampling, hCanonical, hAnyConditional, hunit⟩

/-- ONE qualified source constructor supplies the SAME canonical density,
Gaussian process, selector and complete inherited tuple for sampling (9) and
conditional bootstrap (10) on compact, possibly nonconvex Theta. Actual
data-only curvature consistency and original joint near-max remain the genuine
Theorem 1 procedure conditions. Canonical CDF strict positivity/common bounds,
nearby population geometry and procedure measurability retain their stated
qualifications. Cattaneo, Jansson and Nagasawa (2020), Theorem 1, p.2210,
Condition MS and Corollary MS, supplement pp.14–17. -/
theorem exists_sourceGaussianBootstrap (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧ ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q)
    {Θ : Set E} (hΘ : IsCompact Θ) {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂(observedLaw Q eta k θ0)) (DM
      θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂(observedLaw Q eta k θ0) < ∫ z, msCritVec θ0 z
      ∂(observedLaw Q eta k θ0))
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => (observedLaw Q eta k
      θ0)) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (hθhatm : ∀ n, Measurable (θhat n))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0))
      {x | ε < ‖Hn n x - (-D2M θ0)‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0)).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (θhat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0)) :
    let Happ := -D2M θ0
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
          WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦
            observedLaw Q eta k θ0)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
          (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
            (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
            (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)),
            WeakConv (fun _ : ℕ ↦ ν)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
              atTop (μ.map S)) ∧
          CondWeakConvOuterProb (canonLaw (observedLaw Q eta k θ0))
            (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
              (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) ∧
          (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A)
            [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
            (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
            (_hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)),
            CondWeakConvOuterProb ν
              (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S)) ∧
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
  have hOld :
    let Happ := -D2M θ0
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
          WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦
            observedLaw Q eta k θ0)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
          (∀ (A : Type uBootstrapIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
            (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
            (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)),
            WeakConv (fun _ : ℕ ↦ ν)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
              atTop (μ.map S)) ∧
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
                  r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) :=
    GaussianEstimatorCompact.exists_sourceGaussianEstimator Q eta k θ0 J
      hB hreg hagree hV2 hΘ hη hint hDM hD2M hD2c hpd huniq hθhatΘ hnear
  obtain ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST,
    hWeak, hAnySampling, hunit⟩ := hOld
  let _ := hμ
  have hd := hasMsCondDensity_observedLaw Q eta k θ0 hfm hden
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q := ⟨hproj, observedLaw_feature_map Q eta k θ0⟩
  have hx : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖)
      (observedLaw Q eta k θ0) :=
    hmp.integrable_comp_of_integrable (hV2.integrable one_le_two).norm
  have hfcQ := GaussianEstimator.ae_continuous_selectedCanonicalDensity
    Q eta J hB hreg hagree hcanon
  have hfcMap : ∀ᵐ v ∂(observedLaw Q eta k θ0).map
      (fun z : Bool × ℝ × E ↦ z.2.2), ContinuousAt (f v) (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hfcQ.mono (fun v hv ↦ hv.continuousAt)
  have hfc := ae_of_ae_map hproj.aemeasurable hfcMap
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, neg_apply, neg_div, sub_neg_eq_add] using hStrict
  have hCanonical : CondWeakConvOuterProb (canonLaw (observedLaw Q eta k θ0))
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ ω i) w - θhat n (fun i ↦ ω i)))) atTop (μ.map S) :=
    condWeakConvOuterProb_msVecBootstrap_of_isCompact (observedLaw Q eta k θ0) hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hx hΘ hη hint hfc
    hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hG hSm hStrictD
    θhat hθhatm hθhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB
      (canonLaw (observedLaw Q eta k θ0)) (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
      (fun n ↦ Measure.map_infinitePi_fin_eq_pi (observedLaw Q eta k θ0) n)
  have hAnyConditional (A : Type uBootstrapIid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)) :
      CondWeakConvOuterProb ν
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - θhat n (fun i ↦ X i ω)))) atTop (μ.map S) :=
    condWeakConvOuterProb_msVecBootstrap_of_isCompact (observedLaw Q eta k θ0) hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hx hΘ hη hint hfc
    hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hG hSm hStrictD
    θhat hθhatm hθhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB
      ν X hXm (fun n ↦ EmpiricalProcess.map_sample_eq_pi hXm hInd hXLaw n)
  exact ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST,
    hWeak, hAnySampling, hCanonical, hAnyConditional, hunit⟩

end RichBootstrapHeadlines

end EmpiricalProcess.CubeRoot.GaussianBootstrapCompact
