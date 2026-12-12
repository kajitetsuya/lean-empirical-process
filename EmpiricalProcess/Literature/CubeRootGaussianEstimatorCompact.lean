/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianEstimator
import EmpiricalProcess.Literature.CubeRootBootstrapCRA
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Original maximum-score estimators on compact parameter sets

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (9), p.2210,
Section 4.1, p.2212, and supplement Condition MS(iii), p.14, require a compact
parameter set containing the true point in its interior. Consistency uses uniform
control on a convex closed-ball cover and restricts it to the actual compact set.
The sampling reduction localizes the estimator to a convex ball, where the existing
sampling theorem uses convexity for localized-class pointwise separability. The
original near-max domain is the actual compact set throughout.
Density, population geometry, identification and density-version qualifications
remain explicit in the estimator applications.
-/

namespace EmpiricalProcess.CubeRoot.GaussianEstimatorCompact

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

section CompactConsistency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The tilted-score uniform law on any compact parameter set follows by restricting Pollard's bound
on a convex closed-ball cover. No near maximization on that cover is required. This is a local
consistency ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210, and
Condition MS(iii), supplement p.14. -/
theorem tendsto_uniform_msTilt_of_isCompact
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P] (θ0 : E)
    {Θ : Set E} (hΘ : IsCompact Θ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P) {x | ∃ θ ∈ Θ,
      ε < |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - ∫ z, msTiltCrit θ0 θ z ∂P|})
      atTop (𝓝 0) := by
  obtain ⟨R, hR, hcover⟩ := hΘ.isBounded.subset_closedBall_lt 0 θ0
  obtain ⟨C, _hC, hPollard⟩ := exists_pollard_msTilt θ0
  have hmax : ∀ᶠ n : ℕ in atTop,
      outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
        (fun x ↦ ⨆ θ ∈ Θ, ENNReal.ofReal
          |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - ∫ z, msTiltCrit θ0 θ z ∂P|) ≤
        ENNReal.ofReal (C * Real.sqrt (1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (outerLIntegral_mono (fun x ↦ ?_)).trans
      (((hPollard P (by omega)).1 (closedBall θ0 R) (convex_closedBall θ0 R)
        R hR ball_subset_closedBall))
    exact iSup₂_le fun θ hθ ↦ le_iSup₂_of_le θ (hcover hθ) le_rfl
  have hlim := tendsto_measure_lt_of_maximal
    (μ := fun n ↦ Measure.pi fun _ : Fin n ↦ P)
    (X := fun n x ↦ ⨆ θ ∈ Θ, ENNReal.ofReal
      |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - ∫ z, msTiltCrit θ0 θ z ∂P|)
    (e := fun _ ↦ 1) (q := fun _ ↦ 1) (A := 1) hmax
    (Eventually.of_forall fun _ ↦ one_pos)
    (Eventually.of_forall fun _ ↦ by norm_num)
    (by simpa only [mul_one] using tendsto_natCast_atTop_atTop) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  rintro x ⟨θ, hθ, hx⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2 hx).trans_le
    (le_iSup₂_of_le θ hθ le_rfl)

/-- Local population separation transfer for Cattaneo, Jansson and Nagasawa
(2020), Corollary MS, supplement pp.15–17. Equality of the actual population
criteria is used through explicit equality chains. -/
private theorem population_gap_msTilt
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (θ0 : E)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 →
      (∫ z, msTiltCrit θ0 θ z ∂P) + c ≤ ∫ z, msTiltCrit θ0 θ0 z ∂P := by
  have heq : (fun θ : E ↦ ∫ z, msTiltCrit θ0 θ z ∂P) =
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂P) :=
    funext fun θ ↦ integral_msTiltCrit_eq hd hfB θ0 θ
  have hc : Continuous (fun θ : E ↦ ∫ z, msTiltCrit θ0 θ z ∂P) := by
    rw [heq]
    exact continuous_integral_msCritVec hd hf0 hfB hV
  have hu : ∀ θ ∈ Θ, θ ≠ θ0 →
      (∫ z, msTiltCrit θ0 θ z ∂P) < ∫ z, msTiltCrit θ0 θ0 z ∂P := by
    intro θ hθ hne
    calc
      _ = ∫ z, msCritVec θ z ∂P := integral_msTiltCrit_eq hd hfB θ0 θ
      _ < ∫ z, msCritVec θ0 z ∂P := huniq θ hθ hne
      _ = _ := (integral_msTiltCrit_eq hd hfB θ0 θ0).symm
  exact exists_gap_of_isCompact hΘ hc.continuousOn hu hδ

/-- Local additive near-max reduction for Cattaneo, Jansson and Nagasawa (2020),
Theorem 1, display (9), p.2210, and Corollary MS, supplement pp.15–17.
The ORIGINAL competitor set is retained throughout. -/
private theorem ordinary_near_msTilt
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hfB : ∀ v t, f v t ≤ B) (θ0 : E) {Θ : Set E}
    {hat : ∀ n, (Fin n → Bool × ℝ × E) → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 (hat n x) (x i) + ε <
        (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i)}) atTop (𝓝 0) := by
  have hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd hfB
  have ht : ∀ e : ℝ, 0 < e → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 (hat n x) (x i) +
        e / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i)})
      atTop (𝓝 0) :=
    tendsto_near_msTilt_of_msCritVec (P := P) (Θ := Θ) (θhat := hat) hnull θ0 hnear
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  exact tendsto_near_of_near_rate
    (μ := fun n ↦ Measure.pi fun _ : Fin n ↦ P) (Θ := Θ)
    (Mhat := fun n x θ ↦ (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i))
    (θhat := hat) hr ht ε hε

/-- The ORIGINAL canonical finite-row estimator is consistent on compact `Θ`, without convexity or
estimator measurability. A convex-cover uniform law and the actual globally identified
population criterion derive consistency; it is not an input. The original near-max contract
remains on `Θ`. Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210, Condition MS(iii)
and Corollary MS, supplement pp.14–17. -/
theorem tendsto_measure_dist_msVecEstimator_of_isCompact
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    (_hfm : Measurable (Function.uncurry f)) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) {θ0 : E} (hθ0 : θ0 ∈ Θ)
    (_hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {hat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hhat : ∀ n x, hat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | δ < dist (hat n x) θ0}) atTop (𝓝 0) := by
  let Mhat : ∀ n, (Fin n → Bool × ℝ × E) → E → ℝ :=
    fun n x θ ↦ (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i)
  let M0 : E → ℝ := fun θ ↦ ∫ z, msTiltCrit θ0 θ z ∂P
  have hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
        {x | ∃ θ ∈ Θ, ε < |Mhat n x θ - M0 θ|}) atTop (𝓝 0) := by
    intro ε hε
    exact tendsto_uniform_msTilt_of_isCompact P θ0 hΘ hε
  have hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |M0 θ - M0 θ| ≤ ε := by
    intro ε hε
    exact Eventually.of_forall fun _ _ _ ↦ by
      simpa only [sub_self, abs_zero] using hε.le
  have hsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ,
      δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0 := by
    intro δ hδ
    exact population_gap_msTilt P hd hf0 hfB hV hΘ θ0 huniq hδ
  have hnear0 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
        {x | ∃ θ ∈ Θ, Mhat n x (hat n x) + ε < Mhat n x θ}) atTop (𝓝 0) := by
    intro ε hε
    exact ordinary_near_msTilt P hd hfB θ0 hnear hε
  exact tendsto_measure_dist_of_uniform_sub
    (μ := fun n ↦ Measure.pi fun _ : Fin n ↦ P)
    (Mhat := Mhat) (Mn := fun _ θ ↦ M0 θ) (M0 := M0)
    (θ0 := θ0) (θhat := hat) hstoch hdet hθ0 hsep hhat hnear0 hδ

end CompactConsistency

section LocalTruncation

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise localization retains the ORIGINAL estimator inside a closed ball and uses the true
point outside it. No estimator measurability is assumed. Local device for Cattaneo, Jansson and
Nagasawa (2020), display (9), p.2210, and MS(iii), supplement p.14. -/
noncomputable def localEstimator (θ0 : E) (ρ : ℝ)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E) :
    ∀ n, (Fin n → Bool × ℝ × E) → E := by
  classical
  exact fun n x ↦ if hat n x ∈ closedBall θ0 ρ then hat n x else θ0

/-- The localized statistic is pointwise valued in the closed ball at every sample index, including
zero, when its radius is nonnegative. Local localization ingredient for Cattaneo, Jansson and
Nagasawa (2020), MS(iii), supplement p.14. -/
theorem localEstimator_mem (θ0 : E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E) (n : ℕ)
    (x : Fin n → Bool × ℝ × E) : localEstimator θ0 ρ hat n x ∈ closedBall θ0 ρ := by
  classical
  by_cases hx : hat n x ∈ closedBall θ0 ρ
  · simpa only [localEstimator, ite_eq_left hx] using hx
  · simpa only [localEstimator, ite_eq_right hx] using mem_closedBall_self (x := θ0) hρ

variable [InnerProductSpace ℝ E]

/-- Local near-max failure is contained in the ORIGINAL failure event plus the rare event that the
ORIGINAL statistic leaves the closed local ball. Competitors are restricted from `Θ` to that
ball, never enlarged to the convex cover. Local reduction for Cattaneo, Jansson and Nagasawa
(2020), display (9), p.2210, and MS(iii), supplement p.14. -/
theorem nearMaxFailure_localEstimator_subset (θ0 : E) (ρ : ℝ)
    {Θ : Set E} (hball : closedBall θ0 ρ ⊆ Θ)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E) (n : ℕ) (ε : ℝ) :
    {x | ∃ θ ∈ closedBall θ0 ρ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (localEstimator θ0 ρ hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)} ⊆
    {x | ρ < dist (hat n x) θ0} ∪
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)} := by
  classical
  rintro x ⟨θ, hθ, hlt⟩
  by_cases hx : hat n x ∈ closedBall θ0 ρ
  · right
    refine ⟨θ, hball hθ, ?_⟩
    simpa only [localEstimator, ite_eq_left hx] using hlt
  · left
    exact lt_of_not_ge (by simpa only [mem_closedBall] using hx)

variable [MeasurableSpace E]

/-- A vanishing outer-probability localization event transfers the ORIGINAL canonical near-max
contract to the local ball at the same cube-root tolerance. This supporting reduction uses no
scaled-consistency rate. Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (9), p.2210,
and MS(iii), supplement p.14. -/
theorem tendsto_near_localEstimator
    (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P] (θ0 : E)
    {ρ : ℝ} (_hρ : 0 < ρ) {Θ : Set E} (hball : closedBall θ0 ρ ⊆ Θ)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E)
    (hcons : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ρ < dist (hat n x) θ0}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ∃ θ ∈ closedBall θ0 ρ,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (localEstimator θ0 ρ hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0) := by
  have hlim := hcons.add (hnear ε hε)
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦
      (measure_mono (nearMaxFailure_localEstimator_subset θ0 ρ hball hat n ε)).trans
        (measure_union_le _ _)

end LocalTruncation


universe uCompactIid

section CompactSampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The original near-max estimator on an arbitrary compact parameter set has the
limit of the PROVIDED Gaussian process and strict selector. Consistency and the
local near-max contract are derived before using a convex local ball. No Gaussian
or selector is constructed in this supporting theorem. ANY iid observations inherit
the same canonical limit without estimator measurability or a topology on their
sample space. Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (9), p.2210,
and supplement Condition MS(iii) and Corollary MS, pp.14–17. -/
theorem weakConv_msVecEstimator_of_isCompact (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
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
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) ∧
    (∀ (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A)
      [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
      (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
      (_hXLaw : ∀ i, ν.map (X i) = P),
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
        atTop (P'.map sl)) := by
  let ρ : ℝ := η / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρη : ρ < η := by dsimp [ρ]; linarith
  have hclosed : closedBall θ0 ρ ⊆ Θ :=
    (closedBall_subset_ball hρη).trans hint
  have hball : ball θ0 ρ ⊆ ball θ0 η := ball_subset_ball hρη.le
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcons : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
      {x | ρ < dist (θhat n x) θ0}) atTop (𝓝 0) :=
    tendsto_measure_dist_msVecEstimator_of_isCompact P hd hfm hf0 hfB hx2
      hΘ hθ0 hfc huniq hθhatΘ hnear hρ
  have hDMlocal : ∀ θ ∈ ball θ0 ρ,
      HasFDerivAt (fun θ ↦ ∫ z, msCritVec θ z ∂P) (DM θ) θ :=
    fun θ hθ ↦ hDM θ (hball hθ)
  have hD2local : ∀ θ ∈ ball θ0 ρ, HasFDerivAt DM (D2M θ) θ :=
    fun θ hθ ↦ hD2M θ (hball hθ)
  have huniqlocal : ∀ θ ∈ closedBall θ0 ρ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P :=
    fun θ hθ hne ↦ huniq θ (hclosed hθ) hne
  have hnearlocal : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P)
        {x | ∃ θ ∈ closedBall θ0 ρ,
          (n : ℝ)⁻¹ * ∑ i, msCritVec (localEstimator θ0 ρ θhat n x) (x i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
              (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_near_localEstimator P θ0 hρ hclosed θhat hcons hnear hε
  have hLocal : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (localEstimator θ0 ρ θhat n x - θ0))
      atTop (P'.map sl) :=
    weakConv_msVecEstimator_argmax P hd hfm hf0 hfB hx2
      (isCompact_closedBall θ0 ρ) (convex_closedBall θ0 ρ) hρ ball_subset_closedBall
      hfc hDMlocal hD2local hD2c hpd huniqlocal hG0m hG0c hG0 hslm hsl
      (localEstimator_mem θ0 hρ.le θhat) hnearlocal
  have hRare : DistTendstoOuterProb (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (localEstimator θ0 ρ θhat n x - θ0))
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcons
      (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
    intro x hx
    by_contra hn
    have hm : θhat n x ∈ closedBall θ0 ρ := mem_closedBall.mpr (not_lt.mp hn)
    change ε < dist
      ((n : ℝ) ^ (1 / 3 : ℝ) • (localEstimator θ0 ρ θhat n x - θ0))
      ((n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) at hx
    have heq : localEstimator θ0 ρ θhat n x = θhat n x := by
      simp only [localEstimator, ite_eq_left hm]
    rw [heq, dist_self] at hx
    exact (not_lt_of_ge hε.le) hx
  have hOriginal : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) :=
    hLocal.of_distTendstoOuterProb hRare
  refine ⟨hOriginal, ?_⟩
  intro A _ ν _ X hXm hInd hXLaw
  exact GaussianEstimator.weakConv_iid_prefix ν P X hXm hInd hXLaw
    (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) hOriginal

open MSPrimitive GaussianEstimator
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax

/-- ONE weighted Gaussian constructor and the compact sampling engine give the
original-score limit on compact parameter sets, with no convexity assumption.
All process, unit, trajectory, radius-law and selector fields refer to that ONE
constructor witness. Actual bounded density, nearby population derivatives,
curvature and identification remain explicit. Cattaneo, Jansson and Nagasawa
(2020), Theorem 1, display (9), p.2210, and supplement Corollary MS, pp.14–17. -/
theorem exists_gaussianEstimator_argmax (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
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
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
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
        (∀ (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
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
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let Q : Measure E := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
  let w : E → ℝ := GaussianSkeleton.sourceBoundaryWeight f θ0
  let Happ : E →L[ℝ] E →L[ℝ] ℝ := -D2M θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ hf0 v _
  have hW : Integrable (fun v ↦ w v * ‖v‖) Q :=
    integrable_boundaryWeight_featureMap P hfm hf0 hfB hx2 θ0
  have hH : ∀ s : E, s ≠ 0 → 0 < Happ s s := by
    intro s hs
    simpa only [Happ, neg_apply] using neg_pos.mpr (hpd s hs)
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_weightedGaussianArgmax Q hwm hw hW Happ hH
  let _ := hμ
  have hCov (s t : E) : msCov P f θ0 s t =
      WeightedGaussian.gaussianWeightedCov Q w s t :=
    (covariance_featureMap P hfm θ0 hW s t).2
  have hGD : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦
      (hG.covariance_eq s t).trans (hCov s t).symm⟩
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, Happ, neg_apply, neg_div,
      sub_neg_eq_add] using hStrict
  have hLimits :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
      (∀ (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A)
        [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
        (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
        (_hXLaw : ∀ i, ν.map (X i) = P),
        WeakConv (fun _ : ℕ ↦ ν)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
          atTop (μ.map S)) :=
    weakConv_msVecEstimator_of_isCompact P hd hfm hf0 hfB hx2 hΘ hη hint
    hfc hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGD hSm hStrictD hθhatΘ hnear
  have hWeak := hLimits.1
  have hAny (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
      (hInd : iIndepFun X ν) (hXLaw : ∀ i, ν.map (X i) = P) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0)) atTop (μ.map S) :=
    weakConv_iid_prefix ν P X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) hWeak
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hGD, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hWeak, hAny, hunit⟩

/-- The rational conditional-CDF frontend supplies ONE selected actual density
and ONE Gaussian/selector witness for the compact sampling engine. The ALL-t
canonical strict-positivity and common derivative bound form a sufficient source
version; nearby population C2, negative curvature and identification remain
assumptions. Compact parameter sets need not be convex. Cattaneo, Jansson and
Nagasawa (2020), Theorem 1, display (9), p.2210, Condition MS(ii)–(iv) and
Corollary MS, supplement pp.14–17. -/
theorem exists_sourceGaussianEstimator (Q : Measure E) [IsProbabilityMeasure Q]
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
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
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
          (∀ (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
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
                  r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let Happ : E →L[ℝ] E →L[ℝ] ℝ := -D2M θ0
  have hPD : ∀ s : E, s ≠ 0 → 0 < Happ s s := by
    intro s hs
    simpa only [Happ, neg_apply] using neg_pos.mpr (hpd s hs)
  obtain ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_sourceGaussianArgmax Q eta k θ0 J hB hreg hagree hV2 Happ hPD
  let _ := hμ
  have hd := hasMsCondDensity_observedLaw Q eta k θ0 hfm hden
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q :=
    ⟨hproj, observedLaw_feature_map Q eta k θ0⟩
  have hx : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖)
      (observedLaw Q eta k θ0) :=
    hmp.integrable_comp_of_integrable (hV2.integrable one_le_two).norm
  have hfcQ := ae_continuous_selectedCanonicalDensity Q eta J hB hreg hagree hcanon
  have hfcMap : ∀ᵐ v ∂(observedLaw Q eta k θ0).map
      (fun z : Bool × ℝ × E ↦ z.2.2), ContinuousAt (f v) (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hfcQ.mono (fun v hv ↦ hv.continuousAt)
  have hfc := ae_of_ae_map hproj.aemeasurable hfcMap
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, Happ, neg_apply, neg_div, sub_neg_eq_add] using hStrict
  have hLimits :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ (observedLaw Q eta k θ0))
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
      (∀ (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A)
        [IsProbabilityMeasure ν] (X : ℕ → A → Bool × ℝ × E)
        (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
        (_hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)),
        WeakConv (fun _ : ℕ ↦ ν)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
          atTop (μ.map S)) :=
    weakConv_msVecEstimator_of_isCompact (observedLaw Q eta k θ0) hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hx hΘ hη hint
    hfc hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hG hSm hStrictD hθhatΘ hnear
  have hWeak := hLimits.1
  have hAny (A : Type uCompactIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
      (hInd : iIndepFun X ν) (hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0)) atTop (μ.map S) :=
    weakConv_iid_prefix ν (observedLaw Q eta k θ0) X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) hWeak
  exact ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST,
    hWeak, hAny, hunit⟩

end CompactSampling

end EmpiricalProcess.CubeRoot.GaussianEstimatorCompact
