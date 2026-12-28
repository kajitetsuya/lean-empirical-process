/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal

/-!
# Example 3.2.15: the argmax limit for current status data

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (current status, pp. 405–407). Onset
times `X` with distribution function `F` are observed only through `Δ = 1{X ≤ T}` at an
independent inspection time `T` with distribution function `G`. The maximum likelihood estimator
`F̂ₙ` is characterized by the points of minimum of `s ↦ Vₙ(s) − aGₙ(s)`,
`Vₙ(s) = ℙₙ 1_A 1{T ≤ s}`, `Gₙ(s) = ℙₙ 1{T ≤ s}`, `A = {X ≤ T}`, and the book shows that
`n^{1/3}(argmin_s {Vₙ(s) − (F(t) + xn^{−1/3})Gₙ(s)} − t)` converges to the point of minimum of
`h ↦ √(F(1 − F)g(t)) ℤ(h) + ½h²f(t)g(t) − xg(t)h`.

This file proves that limit theorem with the sign of the criterion reversed (points of maximum of
`s ↦ ℙₙ (F₀ + cn^{−1/3} − 1_A) 1{T ≤ s}`) for a general law `Q` on a measurable space `𝒳`
carrying an observation time `T : 𝒳 → ℝ` and an observed event `A ⊆ 𝒳`. Only the functions
`G(s) = Q(T ≤ s)` and `H(s) = Q(A ∩ {T ≤ s})` enter: `G′(t) = g > 0` and the expansion
`F₀(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½κu² + o(u²)`, `κ > 0`. In the book's setting
`F₀ = F(t)`, `κ = f(t)g(t)` (`CurrentStatus.expansion_prod` in
`EmpiricalProcess.Statistics.ArgmaxCurrentStatusProduct`).

## Main declarations

* `weakConv_of_changingClassBracketing`: Theorem 2.11.25 with the limit identified by its
  marginals, for general changing classes `f_{n,h}` (the localized classes here depend on `n`
  beyond the localization, through `F₀ + cn^{−1/3}`).
* `timeCdf`, `eventCdf`, `statusCrit`: `G`, `H` and the criterion `(b − 1_A)1{T ≤ s}`.
* `l2BracketingNumber_weight_mul_halfLine_sub_le`: bracketing numbers of
  `{w (1{T ≤ s} − 1{T ≤ t}) : s ∈ [a, b]}` for a bounded weight `w`.
* `hasDerivAt_of_sub_mul_expansion`, `pos_lt_one_of_expansion`: the expansion gives `H′(t) = F₀g`
  and `0 < F₀ < 1`.
* `statusLocalClass`, `changingClassBracketing_statusLocalClass`, `tendsto_cov_statusLocalClass`:
  the hypotheses of Theorem 2.11.25 for the localized classes and the covariance of a two-sided
  Brownian motion with variance parameter `F₀(1 − F₀)g`.
* `weakConv_currentStatusArgmax`: **Example 3.2.15**, with the tightness of `n^{1/3}(ŝₙ − t)` as
  a hypothesis.

## Compared with the book

* General `(𝒳, Q, A, T)` instead of independent `X`, `T` on `[0, ∞)`; the parameter set is any
  neighbourhood of `t`; near maximizers up to `o_P(n^{−2/3})` are allowed (the book: the smallest
  minimizer). The book's limit is stated for the minimizer of the negated process; `−W` is again a
  two-sided Brownian motion, so the laws agree.
* The term `−xn^{1/3}ℙₙ(1_{ℝ×[0,t+hn^{−1/3}]} − 1_{ℝ×[0,t]})` of the book's display (p. 406) is
  random; here it is part of the localized class `statusLocalClass`, whose weight
  `F₀ + cn^{−1/3} − 1_A` depends on `n`, so that Theorem 2.11.25 applies directly.

## Not formalized

* The tightness of `n^{1/3}(ŝₙ − t)` is a hypothesis here; it is derived in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusRate`. The switching relation for the
  estimator defined as the slope of the greatest convex minorant, and the final Chernoff form
  through Problem 3.2.5, are in `EmpiricalProcess.Statistics.ArgmaxCurrentStatusSwitching`; in
  the general setting, `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff_general` in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusGeneral`. That
  this estimator is the maximum likelihood estimator (the book cites Theorems 1.2.1 and 1.5.1 of
  Robertson, Wright and Dykstra (1988)) is proved directly in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusMLE`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section ChangingClassLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- **Theorem 2.11.25 with the limit identified** (van der Vaart and Wellner (2023), p. 312, and
Lemma 1.5.3). Let `f_{n,t}`, `t ∈ T`, be changing classes on `(𝒳, P)` satisfying the
hypotheses of Theorem 2.11.25 (`ChangingClassBracketing`) with covariances converging to `Kc`,
`T` totally bounded. Then `h ↦ 𝔾ₙ f_{n,h}` converges weakly in `ℓ^∞(T)` to the law of any
process `G'` whose law on `ℓ^∞(T)` is tight with marginals `N(0, Kc)`. -/
theorem weakConv_of_changingClassBracketing (P : Measure 𝒳) [IsProbabilityMeasure P]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hcond : ChangingClassBracketing P f) {Kc : T → T → ℝ}
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n, 0 < n → ∀ x (h : T),
      X n x h = (Real.sqrt n)⁻¹ * ∑ i, (f n h (x i) - ∫ z, f n h z ∂P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : Ω' → LInf T}
    (hG'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map G' C)
    (hG'marg : ∀ k (c : Fin k → T), (P'.map G').map (coordVec c) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l))) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop (P'.map G') := by
  rcases isEmpty_or_nonempty T with hT0 | hne
  · have hsub : ∀ z w : LInf T, z = w := fun z w => lp.ext (funext fun t => isEmptyElim t)
    intro g
    have h1 : ∀ n, outerExp (Measure.pi fun _ : Fin n => P) (fun x => g (X n x)) = g 0 :=
      fun n => by
        rw [show (fun x => g (X n x)) = fun _ => g 0 from funext fun x => by rw [hsub (X n x) 0]]
        exact outerExp_const _
    have h2 : ∫ z, g z ∂(P'.map G') = g 0 := by
      calc ∫ z, g z ∂(P'.map G') = ∫ _z, g 0 ∂(P'.map G') :=
            integral_congr_ae (Eventually.of_forall fun z => by
              show g z = g 0
              rw [hsub z 0])
        _ = g 0 := by simp
    simp_rw [h1, h2]
    exact tendsto_const_nhds
  set X' : ∀ n, (Fin n → 𝒳) → LInf T := fun n x => if n = 0 then 0 else X n x with hX'def
  have hX' : ∀ n x (h : T),
      X' n x h = (Real.sqrt n)⁻¹ * ∑ i, (f n h (x i) - ∫ z, f n h z ∂P) := by
    intro n x h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hX'def]
    · simp only [hX'def, hn.ne', ↓reduceIte]
      exact hX n hn x h
  obtain ⟨ν, hν, hνt, hw, hνm, -⟩ := hcond.exists_weakConv hT hcov hX'
  have hνeq : ν = P'.map G' := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hνt hG'tight fun k c => ?_
    rw [hG'marg]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact hνm k c g
  rw [← hνeq]
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hX'def, hn.ne', ↓reduceIte]

end ChangingClassLimit

namespace CurrentStatus

open MonotoneDensity WindowEstimator IntervalIndicators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The observation-time distribution and the event sub-distribution -/

section Distributions

/-- The distribution function `G(s) = Q(T ≤ s)` of the observation time `T`. -/
noncomputable def timeCdf (Q : Measure 𝒳) (T : 𝒳 → ℝ) (s : ℝ) : ℝ := Q.real (T ⁻¹' Iic s)

/-- The sub-distribution function `H(s) = Q(A ∩ {T ≤ s})` of the observed event `A`. -/
noncomputable def eventCdf (Q : Measure 𝒳) (A : Set 𝒳) (T : 𝒳 → ℝ) (s : ℝ) : ℝ :=
  Q.real (A ∩ T ⁻¹' Iic s)

/-- The current status criterion `m_{b,s}(z) = (b − 1_A(z)) 1{T(z) ≤ s}`. -/
noncomputable def statusCrit (A : Set 𝒳) (T : 𝒳 → ℝ) (b s : ℝ) (z : 𝒳) : ℝ :=
  (b - A.indicator 1 z) * halfLine s (T z)

variable {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
theorem halfLine_comp_eq (T : 𝒳 → ℝ) (s : ℝ) (z : 𝒳) :
    halfLine s (T z) = (T ⁻¹' Iic s).indicator 1 z := by
  simp only [halfLine, indicator, mem_preimage, Pi.one_apply]

theorem measurable_indicator_one_set (hA : MeasurableSet A) :
    Measurable (A.indicator (1 : 𝒳 → ℝ)) :=
  measurable_one.indicator hA

theorem measurable_halfLine_comp (hT : Measurable T) (s : ℝ) :
    Measurable fun z => halfLine s (T z) :=
  (measurable_halfLine s).comp hT

theorem measurable_statusCrit (hA : MeasurableSet A) (hT : Measurable T) (b s : ℝ) :
    Measurable (statusCrit A T b s) :=
  (measurable_const.sub (measurable_indicator_one_set hA)).mul (measurable_halfLine_comp hT s)

theorem integral_halfLine_comp [IsFiniteMeasure Q] (hT : Measurable T) (s : ℝ) :
    ∫ z, halfLine s (T z) ∂Q = timeCdf Q T s := by
  simp_rw [halfLine_comp_eq]
  exact integral_indicator_one (hT measurableSet_Iic)

theorem integral_indicator_mul_halfLine_comp [IsFiniteMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) (s : ℝ) :
    ∫ z, A.indicator 1 z * halfLine s (T z) ∂Q = eventCdf Q A T s := by
  have e : ∀ z, A.indicator (1 : 𝒳 → ℝ) z * halfLine s (T z) =
      (A ∩ T ⁻¹' Iic s).indicator 1 z := fun z => by
    rw [halfLine_comp_eq, inter_indicator_one]; rfl
  simp_rw [e]
  exact integral_indicator_one (hA.inter (hT measurableSet_Iic))

theorem integrable_halfLine_comp [IsFiniteMeasure Q] (hT : Measurable T) (s : ℝ) :
    Integrable (fun z => halfLine s (T z)) Q :=
  (integrable_const (1 : ℝ)).mono' (measurable_halfLine_comp hT s).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_halfLine_le_one s (T z))

theorem integrable_indicator_mul_halfLine_comp [IsFiniteMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) (s : ℝ) :
    Integrable (fun z => A.indicator 1 z * halfLine s (T z)) Q :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_indicator_one_set hA).mul (measurable_halfLine_comp hT s)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |A.indicator (1 : 𝒳 → ℝ) z| ≤ 1 := by by_cases hz : z ∈ A <;> simp [hz]
      nlinarith [abs_halfLine_le_one s (T z), abs_nonneg (halfLine s (T z))])

theorem integral_statusCrit [IsFiniteMeasure Q] (hA : MeasurableSet A) (hT : Measurable T)
    (b s : ℝ) : ∫ z, statusCrit A T b s z ∂Q = b * timeCdf Q T s - eventCdf Q A T s := by
  have e : ∀ z, statusCrit A T b s z =
      b * halfLine s (T z) - A.indicator 1 z * halfLine s (T z) := fun z => by
    simp only [statusCrit]; ring
  simp_rw [e]
  rw [integral_sub ((integrable_halfLine_comp hT s).const_mul b)
    (integrable_indicator_mul_halfLine_comp hA hT s), integral_const_mul,
    integral_halfLine_comp hT, integral_indicator_mul_halfLine_comp hA hT]

theorem integrable_statusCrit [IsFiniteMeasure Q] (hA : MeasurableSet A) (hT : Measurable T)
    (b s : ℝ) : Integrable (statusCrit A T b s) Q := by
  have e : statusCrit A T b s =
      fun z => b * halfLine s (T z) - A.indicator 1 z * halfLine s (T z) := funext fun z => by
    simp only [statusCrit]; ring
  rw [e]
  exact ((integrable_halfLine_comp hT s).const_mul b).sub
    (integrable_indicator_mul_halfLine_comp hA hT s)

omit [MeasurableSpace 𝒳] in
theorem preimage_Ioc_eq_diff (T : 𝒳 → ℝ) (a a' : ℝ) :
    T ⁻¹' Ioc a a' = T ⁻¹' Iic a' \ T ⁻¹' Iic a := by
  ext z; simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; exact and_comm

theorem timeCdf_sub [IsFiniteMeasure Q] (hT : Measurable T) {a a' : ℝ} (h : a ≤ a') :
    timeCdf Q T a' - timeCdf Q T a = Q.real (T ⁻¹' Ioc a a') := by
  rw [preimage_Ioc_eq_diff, measureReal_sdiff (preimage_mono (Iic_subset_Iic.2 h))
    (hT measurableSet_Iic)]
  rfl

theorem eventCdf_sub [IsFiniteMeasure Q] (hA : MeasurableSet A) (hT : Measurable T) {a a' : ℝ}
    (h : a ≤ a') :
    eventCdf Q A T a' - eventCdf Q A T a = Q.real (A ∩ T ⁻¹' Ioc a a') := by
  have e : A ∩ T ⁻¹' Ioc a a' = (A ∩ T ⁻¹' Iic a') \ (A ∩ T ⁻¹' Iic a) := by
    rw [preimage_Ioc_eq_diff]; ext z
    simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_Iic]; tauto
  rw [e, measureReal_sdiff (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h)))
    (hA.inter (hT measurableSet_Iic))]
  rfl

theorem monotone_timeCdf [IsFiniteMeasure Q] (T : 𝒳 → ℝ) : Monotone (timeCdf Q T) :=
  fun _ _ h => measureReal_mono (preimage_mono (Iic_subset_Iic.2 h))

theorem monotone_eventCdf [IsFiniteMeasure Q] (A : Set 𝒳) (T : 𝒳 → ℝ) :
    Monotone (eventCdf Q A T) :=
  fun _ _ h => measureReal_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h)))

theorem eventCdf_sub_le [IsFiniteMeasure Q] (hA : MeasurableSet A) (hT : Measurable T)
    {a a' : ℝ} (h : a ≤ a') :
    eventCdf Q A T a' - eventCdf Q A T a ≤ timeCdf Q T a' - timeCdf Q T a := by
  rw [eventCdf_sub hA hT h, timeCdf_sub hT h]
  exact measureReal_mono inter_subset_right

omit [MeasurableSpace 𝒳] in
/-- `((b − 1_A)(1{T ≤ a'} − 1{T ≤ a}))² = b² 1{T ∈ (a, a']} + (1 − 2b) 1_A 1{T ∈ (a, a']}`. -/
theorem sq_statusWeight_mul_sub_eq (b : ℝ) {a a' : ℝ} (h : a ≤ a') (z : 𝒳) :
    ((b - A.indicator 1 z) * (halfLine a' (T z) - halfLine a (T z))) ^ 2 =
      b ^ 2 * (T ⁻¹' Ioc a a').indicator 1 z +
        (1 - 2 * b) * (A ∩ T ⁻¹' Ioc a a').indicator 1 z := by
  simp only [halfLine]
  rcases le_or_gt (T z) a with h1 | h1
  · have e1 : T z ∈ Iic a' := mem_Iic.2 (h1.trans h)
    have e2 : T z ∈ Iic a := mem_Iic.2 h1
    have e3 : z ∉ T ⁻¹' Ioc a a' := fun hm => absurd hm.1 (not_lt.2 h1)
    have e4 : z ∉ A ∩ T ⁻¹' Ioc a a' := fun hm => e3 hm.2
    rw [indicator_of_mem e1, indicator_of_mem e2, indicator_of_notMem e3,
      indicator_of_notMem e4]
    simp
  · rcases le_or_gt (T z) a' with h2 | h2
    · have e1 : T z ∈ Iic a' := mem_Iic.2 h2
      have e2 : T z ∉ Iic a := fun hm => absurd (mem_Iic.1 hm) (not_le.2 h1)
      have e3 : z ∈ T ⁻¹' Ioc a a' := ⟨h1, h2⟩
      rw [indicator_of_mem e1, indicator_of_notMem e2, indicator_of_mem e3]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem (show z ∈ A ∩ T ⁻¹' Ioc a a' from ⟨hz, e3⟩), indicator_of_mem hz]
        simp only [Pi.one_apply]; ring
      · rw [indicator_of_notMem (show z ∉ A ∩ T ⁻¹' Ioc a a' from fun hm => hz hm.1),
          indicator_of_notMem hz]
        simp only [Pi.one_apply]; ring
    · have e1 : T z ∉ Iic a' := fun hm => absurd (mem_Iic.1 hm) (not_le.2 h2)
      have e2 : T z ∉ Iic a := fun hm => absurd (mem_Iic.1 hm) (not_le.2 h1)
      have e3 : z ∉ T ⁻¹' Ioc a a' := fun hm => absurd hm.2 (not_le.2 h2)
      have e4 : z ∉ A ∩ T ⁻¹' Ioc a a' := fun hm => e3 hm.2
      rw [indicator_of_notMem e1, indicator_of_notMem e2, indicator_of_notMem e3,
        indicator_of_notMem e4]
      simp

theorem integral_sq_statusWeight_mul_sub [IsFiniteMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) (b : ℝ) {a a' : ℝ} (h : a ≤ a') :
    ∫ z, ((b - A.indicator 1 z) * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ∂Q =
      b ^ 2 * (timeCdf Q T a' - timeCdf Q T a) +
        (1 - 2 * b) * (eventCdf Q A T a' - eventCdf Q A T a) := by
  simp_rw [sq_statusWeight_mul_sub_eq b h]
  have m1 : MeasurableSet (T ⁻¹' Ioc a a') := hT measurableSet_Ioc
  have m2 : MeasurableSet (A ∩ T ⁻¹' Ioc a a') := hA.inter m1
  have h1 : Integrable ((T ⁻¹' Ioc a a').indicator (1 : 𝒳 → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator m1
  have h2 : Integrable ((A ∩ T ⁻¹' Ioc a a').indicator (1 : 𝒳 → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator m2
  rw [integral_add (h1.const_mul (b ^ 2)) (h2.const_mul (1 - 2 * b)),
    integral_const_mul, integral_const_mul, integral_indicator_one m1, integral_indicator_one m2,
    timeCdf_sub hT h, eventCdf_sub hA hT h]

/-- The `L₂` distance of two localized criterion increments, with absolute values. -/
theorem integral_sq_statusWeight_mul_sub_abs [IsFiniteMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) (b a a' : ℝ) :
    ∫ z, ((b - A.indicator 1 z) * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ∂Q =
      b ^ 2 * |timeCdf Q T a' - timeCdf Q T a| +
        (1 - 2 * b) * |eventCdf Q A T a' - eventCdf Q A T a| := by
  rcases le_total a a' with h | h
  · rw [integral_sq_statusWeight_mul_sub hA hT b h,
      abs_of_nonneg (sub_nonneg.2 (monotone_timeCdf T h)),
      abs_of_nonneg (sub_nonneg.2 (monotone_eventCdf A T h))]
  · have e : ∀ z, ((b - A.indicator 1 z) * (halfLine a' (T z) - halfLine a (T z))) ^ 2 =
        ((b - A.indicator 1 z) * (halfLine a (T z) - halfLine a' (T z))) ^ 2 :=
      fun z => by ring
    simp_rw [e]
    rw [integral_sq_statusWeight_mul_sub hA hT b h,
      abs_of_nonpos (sub_nonpos.2 (monotone_timeCdf T h)),
      abs_of_nonpos (sub_nonpos.2 (monotone_eventCdf A T h))]
    ring

/-- `E(w (1{T ≤ a'} − 1{T ≤ a}))² ≤ B² |G(a') − G(a)|` for a weight `|w| ≤ B`. -/
theorem integral_sq_weight_mul_sub_le [IsFiniteMeasure Q] (hT : Measurable T) {w : 𝒳 → ℝ}
    (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (a a' : ℝ) :
    ∫ z, (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ∂Q ≤
      B ^ 2 * |timeCdf Q T a' - timeCdf Q T a| := by
  have key : ∀ {a a' : ℝ}, a ≤ a' →
      ∫ z, (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ∂Q ≤
        B ^ 2 * (timeCdf Q T a' - timeCdf Q T a) := by
    intro a a' h
    have m1 : MeasurableSet (T ⁻¹' Ioc a a') := hT measurableSet_Ioc
    have hpt : ∀ z, (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ≤
        B ^ 2 * (T ⁻¹' Ioc a a').indicator 1 z := fun z => by
      have hsq : (halfLine a' (T z) - halfLine a (T z)) ^ 2 = (T ⁻¹' Ioc a a').indicator 1 z := by
        simp only [halfLine]
        rw [show ((Iic a').indicator (1 : ℝ → ℝ) (T z) - (Iic a).indicator 1 (T z)) ^ 2 =
          ((Iic a).indicator (1 : ℝ → ℝ) (T z) - (Iic a').indicator 1 (T z)) ^ 2 by ring,
          sq_indicator_Iic_sub_of_le h]
        simp only [indicator, mem_preimage, Pi.one_apply]
      rw [mul_pow, hsq]
      refine mul_le_mul_of_nonneg_right ?_ (indicator_nonneg (fun _ _ => zero_le_one) _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwB z) 2
    have hint : Integrable (fun z => (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2) Q :=
      (integrable_const (B ^ 2)).mono' ((hw.mul ((measurable_halfLine_comp hT a').sub
        (measurable_halfLine_comp hT a))).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          refine (hpt z).trans ?_
          refine mul_le_of_le_one_right (sq_nonneg _) ?_
          by_cases hz : z ∈ T ⁻¹' Ioc a a' <;> simp [hz])
    calc ∫ z, (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2 ∂Q
        ≤ ∫ z, B ^ 2 * (T ⁻¹' Ioc a a').indicator 1 z ∂Q :=
          integral_mono hint (((integrable_indicator_iff m1).2
            (integrable_const _).integrableOn).const_mul _) hpt
      _ = B ^ 2 * (timeCdf Q T a' - timeCdf Q T a) := by
          rw [integral_const_mul, integral_indicator_one m1, timeCdf_sub hT h]
  rcases le_total a a' with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (monotone_timeCdf T h))]
    exact key h
  · have e : ∀ z, (w z * (halfLine a' (T z) - halfLine a (T z))) ^ 2 =
        (w z * (halfLine a (T z) - halfLine a' (T z))) ^ 2 := fun z => by ring
    simp_rw [e]
    rw [abs_of_nonpos (sub_nonpos.2 (monotone_timeCdf T h)), neg_sub]
    exact key h

theorem halfLine_mono {s s' : ℝ} (h : s ≤ s') (y : ℝ) : halfLine s y ≤ halfLine s' y :=
  indicator_le_indicator_of_subset (Iic_subset_Iic.2 h) (fun _ => zero_le_one) y

theorem memLp_two_of_abs_le_const [IsFiniteMeasure Q] {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ z, |f z| ≤ C) : MemLp f 2 Q :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)

omit [MeasurableSpace 𝒳] in
theorem abs_weight_mul_halfLine_sub_le {w : 𝒳 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    (s t : ℝ) (z : 𝒳) : |w z * (halfLine s (T z) - halfLine t (T z))| ≤ B * 2 := by
  rw [abs_mul]
  refine mul_le_mul (hwB z) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hwB z))
  refine (abs_sub _ _).trans ?_
  linarith [abs_halfLine_le_one s (T z), abs_halfLine_le_one t (T z)]

/-- **Bracketing numbers of weighted half-line increments**: for a measurable weight `|w| ≤ B`,
the class `{w (1{T ≤ s} − 1{T ≤ t}) : s ∈ [a, b]}` has `N_[](η, L₂(Q)) ≤ (⌊8V/η²⌋ + 1)²` when
`B² Q(T ∈ (a, b]) ≤ V` (the positive and negative parts of `w` give two monotone families, each
bracketed as in Example 2.11.16, p. 306). -/
theorem l2BracketingNumber_weight_mul_halfLine_sub_le (Q : Measure 𝒳) [IsFiniteMeasure Q]
    (hT : Measurable T) {w : 𝒳 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    (t : ℝ) {a b : ℝ} (hab : a ≤ b) {V : ℝ} (hV : B ^ 2 * Q.real (T ⁻¹' Ioc a b) ≤ V)
    {η : ℝ} (hη : 0 < η) {S : Set (𝒳 → ℝ)}
    (hS : S ⊆ (fun s z => w z * (halfLine s (T z) - halfLine t (T z))) '' Icc a b) :
    l2BracketingNumber Q (ENNReal.ofReal η) S ≤ (((⌊8 * V / η ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞) := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hsplit : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hfam : ∀ v : 𝒳 → ℝ, Measurable v → (∀ z, 0 ≤ v z) → (∀ z, |v z| ≤ B) →
      l2BracketingNumber Q (ENNReal.ofReal (η / 2))
        (range fun s : Icc a b => fun z => v z * (halfLine s (T z) - halfLine t (T z))) ≤
      ((⌊8 * V / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
    intro v hvm hv0 hvB
    have hm : ∀ s, Measurable fun z => v z * (halfLine s (T z) - halfLine t (T z)) := fun s =>
      hvm.mul ((measurable_halfLine_comp hT s).sub (measurable_halfLine_comp hT t))
    have h := l2BracketingNumber_monotoneOn_le (P := Q)
      (Z := fun z s => v z * (halfLine s (T z) - halfLine t (T z))) hab hm
      (fun z s _ s' _ hss' => mul_le_mul_of_nonneg_left
        (sub_le_sub_right (halfLine_mono hss' _) _) (hv0 z))
      (memLp_two_of_abs_le_const (hm a) (abs_weight_mul_halfLine_sub_le hvB a t))
      (memLp_two_of_abs_le_const (hm b) (abs_weight_mul_halfLine_sub_le hvB b t)) hη2
    refine h.trans (Nat.cast_le.2 (Nat.add_le_add_right (floor_two_mul_div_half_sq_le hη ?_) 1))
    have e : ∀ z, v z * (halfLine b (T z) - halfLine t (T z)) -
        v z * (halfLine a (T z) - halfLine t (T z)) =
        v z * (halfLine b (T z) - halfLine a (T z)) := fun z => by ring
    simp_rw [e]
    refine (integral_sq_weight_mul_sub_le hT hvm hvB a b).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 (monotone_timeCdf T hab)), timeCdf_sub hT hab]
    exact hV
  have hwpB : ∀ z, |max (w z) 0| ≤ B := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hwB z)) ((abs_nonneg _).trans (hwB z))
  have hwmB : ∀ z, |max (-w z) 0| ≤ B := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hwB z)) ((abs_nonneg _).trans (hwB z))
  rw [hsplit, sq]
  refine l2BracketingNumber_le_mul_of_forall_eq_sub Q (c := 0) measurable_const MemLp.zero
    (fun f hf => ?_) (hfam _ (hw.max measurable_const) (fun z => le_max_right _ _) hwpB)
    (hfam _ (hw.neg.max measurable_const) (fun z => le_max_right _ _) hwmB)
  obtain ⟨s, hs, rfl⟩ := hS hf
  refine ⟨_, ⟨⟨s, hs⟩, rfl⟩, _, ⟨⟨s, hs⟩, rfl⟩, funext fun z => ?_⟩
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, sub_zero]
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

end Distributions

/-! ### Derivatives -/

section Derivatives

/-- A derivative bound in the `ε`–`η` form. -/
theorem exists_pos_abs_sub_sub_le_of_hasDerivAt {G : ℝ → ℝ} {g t : ℝ} (hG : HasDerivAt G g t)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ u, |u| ≤ η → |G (t + u) - G t - g * u| ≤ ε * |u| := by
  have h := (hasDerivAt_iff_isLittleO_nhds_zero.1 hG).def hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨η / 2, half_pos hη, fun u hu => ?_⟩
  have := hball (show dist u 0 < η by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm u g] at this
  exact this

/-- Two-point form: `|G(t + u) − G(t + v) − g(u − v)| ≤ ε(|u| + |v|)` for `|u|, |v| ≤ η`. -/
theorem exists_pos_abs_sub_sub_le_two_of_hasDerivAt {G : ℝ → ℝ} {g t : ℝ}
    (hG : HasDerivAt G g t) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ u v, |u| ≤ η → |v| ≤ η →
      |G (t + u) - G (t + v) - g * (u - v)| ≤ ε * (|u| + |v|) := by
  obtain ⟨η, hη, h⟩ := exists_pos_abs_sub_sub_le_of_hasDerivAt hG hε
  refine ⟨η, hη, fun u v hu hv => ?_⟩
  have e : G (t + u) - G (t + v) - g * (u - v) =
      (G (t + u) - G t - g * u) - (G (t + v) - G t - g * v) := by ring
  rw [e, mul_add]
  exact (abs_sub _ _).trans (add_le_add (h u hu) (h v hv))

/-- If `F₀(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½κu² + o(u²)` and `G′(t) = g`, then
`H′(t) = F₀ g`. -/
theorem hasDerivAt_of_sub_mul_expansion {G H : ℝ → ℝ} {g t F0 κ : ℝ} (hG : HasDerivAt G g t)
    (hK : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (G (t + u) - G t) - (H (t + u) - H t) + κ / 2 * u ^ 2| ≤ ε * u ^ 2) :
    HasDerivAt H (F0 * g) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hG ⊢
  have h1 := hG.const_mul_left F0
  obtain ⟨δ, hδ, hb⟩ := hK 1 one_pos
  have hO : (fun u => F0 * (G (t + u) - G t) - (H (t + u) - H t)) =O[𝓝 0]
      fun u : ℝ => u ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (1 + |κ| / 2) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
    have hu' : |u| < δ := by simpa [Real.dist_eq] using hu
    have h := hb u hu'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
    have e : F0 * (G (t + u) - G t) - (H (t + u) - H t) =
        (F0 * (G (t + u) - G t) - (H (t + u) - H t) + κ / 2 * u ^ 2) - κ / 2 * u ^ 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg u), abs_two]
    nlinarith [sq_nonneg u]
  have h2 := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
  refine (h1.sub h2).congr_left fun u => ?_
  simp only [smul_eq_mul]
  ring

end Derivatives

/-! ### The localized classes -/

section Localized

variable {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

/-- The localized current status class
`n^{1/6}(F₀ + c n^{−1/3} − 1_A)(1{T ≤ t + h n^{−1/3}} − 1{T ≤ t})`, `h ∈ K`
(van der Vaart and Wellner (2023), Example 3.2.15, p. 406, inside the argmin, with the sign of the
criterion reversed). -/
noncomputable def statusLocalClass (A : Set 𝒳) (T : 𝒳 → ℝ) (F0 c t : ℝ) (K : Set ℝ) (n : ℕ)
    (h : K) (z : 𝒳) : ℝ :=
  (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
    ((F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) - A.indicator 1 z) *
      (halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * h) (T z) - halfLine t (T z)))

theorem abs_div_rpow_one_third_le (c : ℝ) (n : ℕ) : |c / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ |c| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, abs_of_pos (rpow_one_third_pos hn)]
    exact div_le_self (abs_nonneg _) (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

omit [MeasurableSpace 𝒳] in
theorem abs_statusWeight_le (F0 c : ℝ) (n : ℕ) (z : 𝒳) :
    |F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) - A.indicator 1 z| ≤ |F0| + |c| + 1 := by
  have h1 : |A.indicator (1 : 𝒳 → ℝ) z| ≤ 1 := by by_cases hz : z ∈ A <;> simp [hz]
  have h2 := abs_div_rpow_one_third_le c n
  calc |F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) - A.indicator 1 z|
      ≤ |F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)| + |A.indicator (1 : 𝒳 → ℝ) z| := abs_sub _ _
    _ ≤ |F0| + |c / (n : ℝ) ^ (1 / 3 : ℝ)| + |A.indicator (1 : 𝒳 → ℝ) z| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |F0| + |c| + 1 := by linarith

theorem measurable_statusWeight (hA : MeasurableSet A) (b : ℝ) :
    Measurable fun z => b - A.indicator (1 : 𝒳 → ℝ) z :=
  measurable_const.sub (measurable_indicator_one_set hA)

omit [MeasurableSpace 𝒳] in
theorem indicator_preimage_one_apply (S : Set ℝ) (z : 𝒳) :
    (T ⁻¹' S).indicator (1 : 𝒳 → ℝ) z = S.indicator 1 (T z) := rfl

/-- **The hypotheses of Theorem 2.11.25 for the localized current status classes**
(van der Vaart and Wellner (2023), Example 3.2.15, p. 406: "By Theorems 2.11.24 and 2.11.25, the
sequence of processes inside the argmin converges"): if the distribution function `G` of the
observation time is differentiable at `t`, then for every compact `K` the classes
`statusLocalClass A T F₀ c t K` satisfy `ChangingClassBracketing`. -/
theorem changingClassBracketing_statusLocalClass [IsProbabilityMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) {g t : ℝ} (hG : HasDerivAt (timeCdf Q T) g t) (F0 c : ℝ) {K : Set ℝ}
    (hK : IsCompact K) : ChangingClassBracketing Q (statusLocalClass A T F0 c t K) := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  set B := |F0| + |c| + 1 with hBdef
  have hB0 : 0 < B := by positivity
  have hwB : ∀ (n : ℕ) z, |F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) - A.indicator 1 z| ≤ B :=
    fun n z => abs_statusWeight_le F0 c n z
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  set κ : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 with hκdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  have hRabs : ∀ h : K, |(h : ℝ)| ≤ R := fun h => by simpa [Real.norm_eq_abs] using hR h h.2
  obtain ⟨η1, hη1, hd1⟩ := exists_pos_abs_sub_sub_le_two_of_hasDerivAt hG one_pos
  have hsmallR : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (rr n)⁻¹ * R ≤ η := fun η hη => by
    have h := (tendsto_inv_atTop_zero.comp hrr).mul_const R
    rw [zero_mul] at h
    exact (h.eventually (ge_mem_nhds hη)).mono fun n hn => hn
  have hθK : ∀ n (h : K), |(rr n)⁻¹ * (h : ℝ)| ≤ (rr n)⁻¹ * R := fun n h => by
    have hr0 : 0 ≤ (rr n)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left (hRabs h) hr0
  have hwin : ∀ w : ℝ, 0 ≤ w → w ≤ η1 →
      Q.real (T ⁻¹' Ioc (t - w) (t + w)) ≤ 2 * (|g| + 1) * w := by
    intro w hw hwη
    rw [← timeCdf_sub hT (by linarith)]
    have h := hd1 w (-w) (by rw [abs_of_nonneg hw]; exact hwη)
      (by rw [abs_neg, abs_of_nonneg hw]; exact hwη)
    rw [show t - w = t + -w by ring]
    have h' := (abs_le.1 h).2
    rw [abs_neg, abs_of_nonneg hw] at h'
    nlinarith [le_abs_self g]
  refine ⟨fun n s => ?_, ?_, fun δ _ _ hδ0 => ?_, fun δ _ _ hδ0 => ?_⟩
  · exact measurable_const.mul ((measurable_statusWeight hA _).mul
      ((measurable_halfLine_comp hT _).sub (measurable_halfLine_comp hT _)))
  · refine ⟨fun n z => κ n * B * (T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator 1 z,
      fun n => measurable_const.mul (measurable_indicator_one_set (hT measurableSet_Ioc)),
      fun n s z => ?_,
      fun n => memLp_two_of_abs_le_const (measurable_const.mul
        (measurable_indicator_one_set (hT measurableSet_Ioc))) (C := κ n * B * 1) fun z => ?_,
      fun η hη => ?_⟩
    · have hΔ := MonotoneDensity.abs_halfLine_sub_le (t := t) (s := t + (rr n)⁻¹ * s)
        (w := (rr n)⁻¹ * R) (by rw [add_sub_cancel_left]; exact hθK n s) (T z)
      rw [← indicator_preimage_one_apply] at hΔ
      change |κ n * ((F0 + c / rr n - A.indicator 1 z) *
        (halfLine (t + (rr n)⁻¹ * s) (T z) - halfLine t (T z)))| ≤ κ n * B *
          (T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator 1 z
      rw [abs_mul, abs_of_nonneg (scale_nonneg n), abs_mul, mul_assoc (κ n) B]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hwB n z) hΔ (abs_nonneg _) hB0.le)
        (scale_nonneg n)
    · have hind : 0 ≤ (T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator
          (1 : 𝒳 → ℝ) z := indicator_nonneg (fun _ _ => zero_le_one) z
      rw [abs_mul, abs_of_nonneg (mul_nonneg (scale_nonneg n) hB0.le), abs_of_nonneg hind]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (scale_nonneg n) hB0.le)
      by_cases hz : z ∈ T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R) <;> simp [hz]
    · have hsmall := tendsto_scale_div_sqrt.eventually (gt_mem_nhds (div_pos hη hB0))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
      have hκη : κ n * B * 1 ≤ η * √(n : ℝ) := by
        have h1 := (div_lt_iff₀ hs).1 hn
        have h2 : κ n < η / B * √(n : ℝ) := by simpa [hκdef] using h1
        rw [mul_one]
        calc κ n * B ≤ η / B * √(n : ℝ) * B := mul_le_mul_of_nonneg_right h2.le hB0.le
          _ = η * √(n : ℝ) := by field_simp
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      refine indicator_of_notMem (fun hz => ?_) _
      have h1 : κ n * B * (T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator 1 z ≤
          κ n * B * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (scale_nonneg n) hB0.le)
        by_cases hz : z ∈ T ⁻¹' Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R) <;> simp [hz]
      exact absurd (hz.trans_le h1) (not_lt.2 hκη)
  · -- the `L₂` condition
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨e', he'0, he'⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e := by
      obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
      exact ⟨r, ENNReal.ofReal_pos.1 hr1, hr2.le⟩
    set ε0 := e' / (4 * B ^ 2 * R) with hε0
    have hε0p : 0 < ε0 := by positivity
    obtain ⟨η, hη, hd⟩ := exists_pos_abs_sub_sub_le_two_of_hasDerivAt hG hε0p
    have hδsmall : ∀ᶠ n in atTop, B ^ 2 * |g| * (δ n : ℝ) ≤ e' / 2 := by
      have h := (NNReal.tendsto_coe.2 hδ0).const_mul (B ^ 2 * |g|)
      rw [NNReal.coe_zero, mul_zero] at h
      exact (h.eventually (ge_mem_nhds (by positivity))).mono fun n hn => hn
    filter_upwards [hsmallR η hη, hδsmall, eventually_gt_atTop 0] with n hn hδn hn0
    refine iSup_le fun s => iSup_le fun u => iSup_le fun hsu => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) he'
    have hrpos : 0 < rr n := rpow_one_third_pos hn0
    have hκ2 : κ n ^ 2 = rr n := inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)
    have e1 : ∀ z, (statusLocalClass A T F0 c t K n s z - statusLocalClass A T F0 c t K n u z) ^ 2
        = κ n ^ 2 * ((F0 + c / rr n - A.indicator 1 z) *
          (halfLine (t + (rr n)⁻¹ * s) (T z) - halfLine (t + (rr n)⁻¹ * u) (T z))) ^ 2 :=
      fun z => by simp only [statusLocalClass, hκdef, hrrdef]; ring
    simp_rw [e1]
    rw [integral_const_mul, hκ2]
    have hI := integral_sq_weight_mul_sub_le (Q := Q) hT (measurable_statusWeight hA _) (hwB n)
      (t + (rr n)⁻¹ * u) (t + (rr n)⁻¹ * s)
    have hs := hθK n s
    have hu := hθK n u
    have hG2 := hd ((rr n)⁻¹ * s) ((rr n)⁻¹ * u) (hs.trans hn) (hu.trans hn)
    have hdist : |(s : ℝ) - u| < δ n := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]; exact hsu
    have hkey : rr n * |timeCdf Q T (t + (rr n)⁻¹ * s) - timeCdf Q T (t + (rr n)⁻¹ * u)| ≤
        |g| * δ n + ε0 * (2 * R) := by
      have e2 : rr n * |timeCdf Q T (t + (rr n)⁻¹ * s) - timeCdf Q T (t + (rr n)⁻¹ * u)| =
          |rr n * (timeCdf Q T (t + (rr n)⁻¹ * s) - timeCdf Q T (t + (rr n)⁻¹ * u) -
            g * ((rr n)⁻¹ * s - (rr n)⁻¹ * u)) + g * ((s : ℝ) - u)| := by
        rw [mul_sub, mul_sub, show rr n * (g * ((rr n)⁻¹ * s - (rr n)⁻¹ * u)) =
          g * ((s : ℝ) - u) by field_simp, sub_add_cancel, ← mul_sub, abs_mul,
          abs_of_pos hrpos]
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (rr n), abs_of_pos hrpos, abs_mul g]
      have h3 : rr n * (ε0 * (|(rr n)⁻¹ * (s : ℝ)| + |(rr n)⁻¹ * (u : ℝ)|)) =
          ε0 * (|(s : ℝ)| + |(u : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hrpos)]; field_simp
      have h4 := mul_le_mul_of_nonneg_left hG2 hrpos.le
      rw [h3] at h4
      have h5 : ε0 * (|(s : ℝ)| + |(u : ℝ)|) ≤ ε0 * (2 * R) := by
        have := hRabs s; have := hRabs u
        exact mul_le_mul_of_nonneg_left (by linarith) hε0p.le
      have h6 : |g| * |(s : ℝ) - u| ≤ |g| * δ n :=
        mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
      linarith
    calc rr n * ∫ z, ((F0 + c / rr n - A.indicator 1 z) *
          (halfLine (t + (rr n)⁻¹ * s) (T z) - halfLine (t + (rr n)⁻¹ * u) (T z))) ^ 2 ∂Q
        ≤ rr n * (B ^ 2 * |timeCdf Q T (t + (rr n)⁻¹ * s) -
            timeCdf Q T (t + (rr n)⁻¹ * u)|) := mul_le_mul_of_nonneg_left hI hrpos.le
      _ = B ^ 2 * (rr n * |timeCdf Q T (t + (rr n)⁻¹ * s) -
            timeCdf Q T (t + (rr n)⁻¹ * u)|) := by ring
      _ ≤ B ^ 2 * (|g| * δ n + ε0 * (2 * R)) := mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
      _ = B ^ 2 * |g| * δ n + e' / 2 := by rw [hε0]; field_simp; ring
      _ ≤ e' := by linarith
  · -- the bracketing condition
    set C' := 16 * B ^ 2 * (|g| + 1) * R with hC'
    set gfun : ℝ → ℝ≥0∞ := fun ε =>
      entropyIntegrand ((((⌊C' / ε ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) with hgdef
    have hgfin : ∫⁻ ε in Ioc (0 : ℝ) 1, gfun ε ≠ ⊤ :=
      lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by positivity) fun _ _ _ => le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_setLIntegral_Ioc_of_tendsto_nnreal hgfin hδ0)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hsmallR η1 hη1, eventually_gt_atTop 0] with n hn hn0
    unfold l2BracketingIntegral bracketingIntegral
    refine setLIntegral_mono' measurableSet_Ioc fun ε hε => entropyIntegrand_mono ?_
    have hrpos : 0 < rr n := rpow_one_third_pos hn0
    have hκpos : 0 < κ n := by
      simp only [hκdef]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn0))) (pow_pos hrpos 2)
    have hκ2 : κ n ^ 2 = rr n := inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)
    set w := (rr n)⁻¹ * R with hwdef
    have hw : 0 ≤ w := by positivity
    have hsub : range (statusLocalClass A T F0 c t K n) ⊆
        (fun f => κ n • f) '' ((fun s z => (F0 + c / rr n - A.indicator 1 z) *
          (halfLine s (T z) - halfLine t (T z))) '' Icc (t - w) (t + w)) := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (hθK n h)
      refine ⟨_, ⟨t + (rr n)⁻¹ * h, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, statusLocalClass, hκdef, hrrdef]
    have hV : B ^ 2 * Q.real (T ⁻¹' Ioc (t - w) (t + w)) ≤ B ^ 2 * (2 * (|g| + 1) * w) :=
      mul_le_mul_of_nonneg_left (hwin w hw hn) (sq_nonneg _)
    have hεκ : 0 < ε / κ n := div_pos hε.1 hκpos
    have hbr := l2BracketingNumber_weight_mul_halfLine_sub_le Q hT
      (measurable_statusWeight hA (F0 + c / rr n)) (hwB n) t
      (show t - w ≤ t + w by linarith) hV hεκ subset_rfl
    have harg : 8 * (B ^ 2 * (2 * (|g| + 1) * w)) / (ε / κ n) ^ 2 = C' / ε ^ 2 := by
      rw [div_pow, hκ2, hwdef, hC']
      field_simp
      ring
    rw [harg] at hbr
    refine (bracketingNumber_mono_set hsub).trans ((l2BracketingNumber_smul_image_le Q hκpos
      (ε' := ENNReal.ofReal (ε / κ n)) ?_ _).trans hbr)
    rw [← ENNReal.ofReal_mul hκpos.le, mul_div_cancel₀ _ hκpos.ne']

omit [MeasurableSpace 𝒳] in
theorem integral_mul_eq_half_sq {𝒴 : Type*} [MeasurableSpace 𝒴] {P : Measure 𝒴}
    {f h : 𝒴 → ℝ} (hf : MemLp f 2 P) (hh : MemLp h 2 P) :
    ∫ z, f z * h z ∂P =
      1 / 2 * (∫ z, f z ^ 2 ∂P + ∫ z, h z ^ 2 ∂P - ∫ z, (f z - h z) ^ 2 ∂P) := by
  have e : ∀ z, (f z - h z) ^ 2 = (f z ^ 2 + h z ^ 2) - 2 * (f z * h z) := fun z => by ring
  simp_rw [e]
  rw [integral_sub (show Integrable (fun z => f z ^ 2 + h z ^ 2) P from
      hf.integrable_sq.add hh.integrable_sq)
    (show Integrable (fun z => 2 * (f z * h z)) P from (hf.integrable_mul hh).const_mul 2),
    integral_add hf.integrable_sq hh.integrable_sq, integral_const_mul]
  ring

/-- **Covariances of the localized current status classes** (Example 3.2.15, p. 406: the limit
`√(F(1 − F)g(t)) ℤ(h)`): if `G′(t) = g ≥ 0` and `H′(t) = F₀ g` with `F₀ ≥ 0`, the covariances of
`statusLocalClass` converge to those of a two-sided Brownian motion with variance parameter
`F₀(1 − F₀)g`. -/
theorem tendsto_cov_statusLocalClass [IsProbabilityMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) {g t F0 : ℝ} (hG : HasDerivAt (timeCdf Q T) g t)
    (hH : HasDerivAt (eventCdf Q A T) (F0 * g) t) (hg : 0 ≤ g) (hF0 : 0 ≤ F0) (c : ℝ)
    (K : Set ℝ) (s u : K) :
    Tendsto (fun n => ∫ z, (statusLocalClass A T F0 c t K n s z -
        ∫ z', statusLocalClass A T F0 c t K n s z' ∂Q) *
      (statusLocalClass A T F0 c t K n u z - ∫ z', statusLocalClass A T F0 c t K n u z' ∂Q) ∂Q)
      atTop (𝓝 (twoSidedBrownianCov (F0 * (1 - F0) * g) s u)) := by
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  set κ : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 with hκdef
  set bb : ℕ → ℝ := fun n => F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) with hbbdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  have hb : Tendsto bb atTop (𝓝 F0) := by
    have h := (tendsto_inv_atTop_zero.comp hrr).const_mul c
    rw [mul_zero] at h
    have h2 := tendsto_const_nhds (x := F0) |>.add h
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    simp only [hbbdef, Function.comp, div_eq_mul_inv, hrrdef]
  have hgF : 0 ≤ F0 * g := mul_nonneg hF0 hg
  have TD : ∀ {Φ : ℝ → ℝ} {d : ℝ}, HasDerivAt Φ d t → 0 ≤ d → ∀ a b : ℝ,
      Tendsto (fun n => rr n * |Φ (t + (rr n)⁻¹ * a) - Φ (t + (rr n)⁻¹ * b)|) atTop
        (𝓝 (d * |a - b|)) := by
    intro Φ d hΦ hd a b
    have h := ((tendsto_mul_sub_of_hasDerivAt hΦ hrr a).sub
      (tendsto_mul_sub_of_hasDerivAt hΦ hrr b)).abs
    rw [← mul_sub, abs_mul, abs_of_nonneg hd] at h
    refine h.congr' ((hrr.eventually_ge_atTop 0).mono fun n hn => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    ring_nf
  have TD0 : ∀ {Φ : ℝ → ℝ} {d : ℝ}, HasDerivAt Φ d t → 0 ≤ d → ∀ a : ℝ,
      Tendsto (fun n => rr n * |Φ (t + (rr n)⁻¹ * a) - Φ t|) atTop (𝓝 (d * |a|)) := by
    intro Φ d hΦ hd a
    have h := TD hΦ hd a 0
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h
  have hmean : ∀ a : ℝ, Tendsto (fun n => κ n * (bb n * (timeCdf Q T (t + (rr n)⁻¹ * a) -
      timeCdf Q T t) - (eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T t))) atTop
      (𝓝 0) := by
    intro a
    have h1 := tendsto_mul_sub_of_hasDerivAt hG hrr a
    have h2 := tendsto_mul_sub_of_hasDerivAt hH hrr a
    have h := tendsto_scale_div_rate.mul ((hb.mul h1).sub h2)
    rw [zero_mul] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hr0 : rr n ≠ 0 := (rpow_one_third_pos hn).ne'
    simp only [hκdef, hrrdef] at hr0 ⊢
    field_simp
  have hD2 : ∀ (n : ℕ) (a : K), MemLp (statusLocalClass A T F0 c t K n a) 2 Q := fun n a =>
    memLp_two_of_abs_le_const (measurable_const.mul ((measurable_statusWeight hA _).mul
      ((measurable_halfLine_comp hT _).sub (measurable_halfLine_comp hT _))))
      (C := |κ n| * ((|F0| + |c| + 1) * 2)) fun z => by
        change |κ n * _| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_weight_mul_halfLine_sub_le
          (w := fun z => F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) - A.indicator 1 z)
          (fun z => abs_statusWeight_le F0 c n z) _ _ z) (abs_nonneg _)
  have hint : ∀ (n : ℕ) (a : K), ∫ z, statusLocalClass A T F0 c t K n a z ∂Q =
      κ n * (bb n * (timeCdf Q T (t + (rr n)⁻¹ * a) - timeCdf Q T t) -
        (eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T t)) := fun n a => by
    have e : ∀ z, statusLocalClass A T F0 c t K n a z = κ n *
        (statusCrit A T (bb n) (t + (rr n)⁻¹ * a) z - statusCrit A T (bb n) t z) := fun z => by
      simp only [statusLocalClass, statusCrit, hκdef, hrrdef, hbbdef]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub (integrable_statusCrit hA hT _ _)
      (integrable_statusCrit hA hT _ _), integral_statusCrit hA hT, integral_statusCrit hA hT]
    ring
  have hsq : ∀ (n : ℕ) (a a' : K), 0 < n → ∫ z, (statusLocalClass A T F0 c t K n a z -
      statusLocalClass A T F0 c t K n a' z) ^ 2 ∂Q =
      bb n ^ 2 * (rr n * |timeCdf Q T (t + (rr n)⁻¹ * a) - timeCdf Q T (t + (rr n)⁻¹ * a')|) +
        (1 - 2 * bb n) *
          (rr n * |eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T (t + (rr n)⁻¹ * a')|) := by
    intro n a a' hn0
    have hκ2 : κ n ^ 2 = rr n := inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)
    have e : ∀ z, (statusLocalClass A T F0 c t K n a z -
        statusLocalClass A T F0 c t K n a' z) ^ 2 = κ n ^ 2 * ((bb n - A.indicator 1 z) *
          (halfLine (t + (rr n)⁻¹ * a) (T z) - halfLine (t + (rr n)⁻¹ * a') (T z))) ^ 2 :=
      fun z => by simp only [statusLocalClass, hκdef, hrrdef, hbbdef]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_statusWeight_mul_sub_abs hA hT, hκ2]
    ring
  have hsq0 : ∀ (n : ℕ) (a : K), 0 < n → ∫ z, (statusLocalClass A T F0 c t K n a z) ^ 2 ∂Q =
      bb n ^ 2 * (rr n * |timeCdf Q T (t + (rr n)⁻¹ * a) - timeCdf Q T t|) +
        (1 - 2 * bb n) * (rr n * |eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T t|) := by
    intro n a hn0
    have hκ2 : κ n ^ 2 = rr n := inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)
    have e : ∀ z, (statusLocalClass A T F0 c t K n a z) ^ 2 = κ n ^ 2 *
        ((bb n - A.indicator 1 z) * (halfLine (t + (rr n)⁻¹ * a) (T z) - halfLine t (T z))) ^ 2 :=
      fun z => by simp only [statusLocalClass, hκdef, hrrdef, hbbdef]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_statusWeight_mul_sub_abs hA hT, hκ2]
    ring
  set v := F0 * (1 - F0) * g with hvdef
  have L : ∀ a a' : ℝ, Tendsto (fun n => bb n ^ 2 *
      (rr n * |timeCdf Q T (t + (rr n)⁻¹ * a) - timeCdf Q T (t + (rr n)⁻¹ * a')|) +
      (1 - 2 * bb n) *
        (rr n * |eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T (t + (rr n)⁻¹ * a')|))
      atTop (𝓝 (v * |a - a'|)) := by
    intro a a'
    have h := ((hb.pow 2).mul (TD hG hg a a')).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_mul 2)).mul (TD hH hgF a a'))
    convert h using 2
    rw [hvdef]; ring
  have L0 : ∀ a : ℝ, Tendsto (fun n => bb n ^ 2 *
      (rr n * |timeCdf Q T (t + (rr n)⁻¹ * a) - timeCdf Q T t|) +
      (1 - 2 * bb n) * (rr n * |eventCdf Q A T (t + (rr n)⁻¹ * a) - eventCdf Q A T t|))
      atTop (𝓝 (v * |a|)) := by
    intro a
    have h := ((hb.pow 2).mul (TD0 hG hg a)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_mul 2)).mul (TD0 hH hgF a))
    convert h using 2
    rw [hvdef]; ring
  have hlim := ((L0 s).add (L0 u)).sub (L s u)
  have hlimit : v * |(s : ℝ)| + v * |(u : ℝ)| - v * |(s : ℝ) - u| =
      2 * twoSidedBrownianCov v s u := by
    rw [twoSidedBrownianCov_eq_abs]; ring
  rw [hlimit] at hlim
  have hfin := (hlim.const_mul (1 / 2)).sub ((hmean s).mul (hmean u))
  rw [mul_zero, sub_zero, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  change _ = cov[statusLocalClass A T F0 c t K n s, statusLocalClass A T F0 c t K n u; Q]
  rw [covariance_eq_sub (hD2 n s) (hD2 n u)]
  simp only [Pi.mul_apply]
  rw [integral_mul_eq_half_sq (hD2 n s) (hD2 n u), hsq0 n s hn0, hsq0 n u hn0, hsq n s u hn0,
    hint, hint]

end Localized

/-! ### The argmax limit -/

section Argmax

variable {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

/-- Under the expansion `F₀(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½κu² + o(u²)` with `κ > 0`,
necessarily `0 < F₀ < 1` (`H` is nondecreasing and `H` increases no faster than `G`). -/
theorem pos_lt_one_of_expansion [IsFiniteMeasure Q] (hA : MeasurableSet A) (hT : Measurable T)
    {t F0 κ : ℝ} (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2) :
    0 < F0 ∧ F0 < 1 := by
  obtain ⟨δ, hδ, h⟩ := hexp (κ / 4) (by positivity)
  set u := δ / 2 with hudef
  have hu : 0 < u := by positivity
  have hu2 : 0 < u ^ 2 := by positivity
  have h1 := (abs_le.1 (h u (by rw [abs_of_pos hu]; linarith))).2
  have h2 := (abs_le.1 (h (-u) (by rw [abs_neg, abs_of_pos hu]; linarith))).2
  have a1 := eventCdf_sub_le (Q := Q) hA hT (show t ≤ t + u by linarith)
  have a2 := monotone_eventCdf (Q := Q) A T (show t ≤ t + u by linarith)
  have a3 := eventCdf_sub_le (Q := Q) hA hT (show t + -u ≤ t by linarith)
  have a4 := monotone_eventCdf (Q := Q) A T (show t + -u ≤ t by linarith)
  rw [neg_sq] at h2
  constructor
  · by_contra hcon
    push Not at hcon
    have hm : 0 ≤ -F0 * (timeCdf Q T t - timeCdf Q T (t + -u)) :=
      mul_nonneg (neg_nonneg.2 hcon) (by linarith)
    nlinarith
  · by_contra hcon
    push Not at hcon
    have hm : timeCdf Q T (t + u) - timeCdf Q T t ≤
        F0 * (timeCdf Q T (t + u) - timeCdf Q T t) := by
      have := mul_le_mul_of_nonneg_right hcon (show 0 ≤ timeCdf Q T (t + u) - timeCdf Q T t by
        linarith)
      linarith
    nlinarith

/-- **Example 3.2.15: the argmax limit for current status data** (van der Vaart and Wellner
(2023), pp. 405–407), with the convergence of the localized processes and of the drift derived and
the tightness of the rescaled maximizer as a hypothesis.

Let `Z₁, Z₂, …` be i.i.d. with law `Q` on a measurable space `𝒳`, carrying an observation time
`T : 𝒳 → ℝ` and an observed event `A ⊆ 𝒳` (the book: `Z = (X, T)`, `A = {X ≤ T}`). Write
`G(s) = Q(T ≤ s)` and `H(s) = Q(A ∩ {T ≤ s})`. Suppose `G′(t) = g > 0` and, for some `F₀` and
`κ > 0`, `F₀(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½κu² + o(u²)` (in the book `F₀ = F(t)` and
`κ = f(t)g(t)`, see `expansion_prod`). Fix `c ∈ ℝ` (the book's `x`) and let `ŝₙ` maximize
`s ↦ ℙₙ (F₀ + c n^{−1/3} − 1_A) 1{T ≤ s}` over a neighbourhood `Θ` of `t` up to `o_P(n^{−2/3})`
(the book: `argmin_s {Vₙ(s) − (F(t) + xn^{−1/3})Gₙ(s)}`, the same criterion with the opposite
sign). If `n^{1/3}(ŝₙ − t)` is tight, then it converges in distribution to `ĥ`, a measurable point
of maximum, almost surely, of `h ↦ W(h) + cgh − ½κh²` (a.s. unique by Proposition A.2.25), where
`W` is a two-sided Brownian motion with variance parameter `F₀(1 − F₀)g` (the book: the minimizer
of `√(F(1 − F)g(t)) ℤ(h) + ½h²f(t)g(t) − xg(t)h`; `−W` is again such a motion).

**Derived here**: `0 < F₀ < 1` and `H′(t) = F₀g`; the convergence of the centered localized
criterion in `ℓ^∞(K)` for every compact `K` through Theorem 2.11.25
(`changingClassBracketing_statusLocalClass`, `tendsto_cov_statusLocalClass`); the uniform
convergence on compacta of the drift, including the term `−xn^{1/3}ℙₙ(1{T ≤ t + hn^{−1/3}} −
1{T ≤ t})` of the book's display, which here belongs to the localized class; the Gaussian limit
and its maximizer. The tightness is derived in
`EmpiricalProcess.Statistics.ArgmaxCurrentStatusRate`. -/
theorem weakConv_currentStatusArgmax [IsProbabilityMeasure Q] (hA : MeasurableSet A)
    (hT : Measurable T) {t g F0 κ : ℝ} (hG : HasDerivAt (timeCdf Q T) g t) (hg : 0 < g)
    (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2)
    (c : ℝ) {Θ : Set ℝ} (hΘ : Θ ∈ 𝓝 t)
    {sn : ∀ n, (Fin n → 𝒳) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y)
          (y i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t) ∉ K}) atTop ≤ ENNReal.ofReal ε) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (W ω)) ∧
      IsCenteredGaussianProcess (fun s ω => W ω s) (twoSidedBrownianCov (F0 * (1 - F0) * g)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, W ω h + (c * g * h - κ / 2 * h ^ 2) ≤
        W ω (hl ω) + (c * g * hl ω - κ / 2 * hl ω ^ 2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  obtain ⟨hF0, hF1⟩ := pos_lt_one_of_expansion hA hT hκ hexp
  have hH : HasDerivAt (eventCdf Q A T) (F0 * g) t := hasDerivAt_of_sub_mul_expansion hG hexp
  set v := F0 * (1 - F0) * g with hvdef
  have hv : 0 < v := mul_pos (mul_pos hF0 (sub_pos.2 hF1)) hg
  obtain ⟨Ω', _, P', Bm, hP', hBm, hBc, -, -, hB⟩ := exists_twoSidedBrownianMotion v hv.le
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  set b : ℕ → ℝ := fun n => F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) with hbdef
  set M : ∀ n, (Fin n → 𝒳) → ℝ → ℝ := fun n y s =>
    (n : ℝ)⁻¹ * ∑ i, statusCrit A T (b n) s (y i) with hMdef
  set Mbar : ℕ → ℝ → ℝ := fun n s => ∫ z, statusCrit A T (b n) s z ∂Q with hMbardef
  set q : ℝ → ℝ := fun h => c * g * h - κ / 2 * h ^ 2 with hqdef
  have hqc : Continuous q := by
    simp only [hqdef]; fun_prop
  obtain ⟨δΘ, hδΘ, hballΘ⟩ := Metric.mem_nhds_iff.1 hΘ
  have hin : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ h : ℝ, |h| ≤ R → t + (rr n)⁻¹ * h ∈ Θ := by
    intro R
    have h1 := (tendsto_inv_atTop_zero.comp hrr).mul_const R
    rw [zero_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hδΘ), hrr.eventually_gt_atTop 0] with n hn hn0
    intro h hh
    refine hballΘ (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hn0)]
    calc (rr n)⁻¹ * |h| ≤ (rr n)⁻¹ * R := mul_le_mul_of_nonneg_left hh (inv_nonneg.2 hn0.le)
      _ < δΘ := hn
  have hbddK : ∀ K : Set ℝ, IsCompact K → ∃ R, 0 < R ∧ ∀ h ∈ K, |h| ≤ R := fun K hK => by
    obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
    exact ⟨R, hR0, fun h hh => by simpa [Real.norm_eq_abs] using hR h hh⟩
  set Bw := |F0| + |c| + 1 with hBwdef
  have hcritB : ∀ n s z, |statusCrit A T (b n) s z| ≤ Bw := fun n s z => by
    simp only [statusCrit, abs_mul]
    calc |b n - A.indicator 1 z| * |halfLine s (T z)| ≤ Bw * 1 :=
          mul_le_mul (abs_statusWeight_le F0 c n z) (abs_halfLine_le_one s (T z))
            (abs_nonneg _) (by positivity)
      _ = Bw := mul_one _
  have hMB : ∀ n (y : Fin n → 𝒳) s, |M n y s| ≤ Bw := fun n y s => by
    simp only [hMdef]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    rw [abs_mul, abs_of_pos (inv_pos.2 (by exact_mod_cast hn : (0 : ℝ) < n))]
    calc (n : ℝ)⁻¹ * |∑ i, statusCrit A T (b n) s (y i)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Bw := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hcritB n s (y i))
      _ = Bw := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hMbB : ∀ n s, |Mbar n s| ≤ Bw := fun n s => by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (C := Bw)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hcritB n s z)
    simpa [hMbardef] using h
  have hdiff : ∀ n (y : Fin n → 𝒳) s, |(M n y - Mbar n) s| ≤ 2 * Bw := fun n y s => by
    simp only [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith [hMB n y s, hMbB n s])
  have hbdd : ∀ (K : Set ℝ) (n : ℕ) (Θ' : Set ℝ) (f : ℝ → ℝ),
      (∀ s, |f s| ≤ 2 * Bw) → BddAbove (range fun h : K =>
        ‖ArgmaxLimits.localCrit Θ' (rr n ^ 2) (rr n) t f h‖) := by
    intro K n Θ' f hf
    refine ⟨|rr n ^ 2| * (2 * Bw + 2 * Bw), ?_⟩
    rintro _ ⟨h, rfl⟩
    simp only [Real.norm_eq_abs, ArgmaxLimits.localCrit]
    by_cases hm : t + (rr n)⁻¹ • (h : ℝ) ∈ Θ'
    · rw [indicator_of_mem hm, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [hf (t + (rr n)⁻¹ • (h : ℝ)), hf t]
    · rw [indicator_of_notMem hm, abs_zero]; positivity
  set GK : ∀ K : Set ℝ, ∀ n, (Fin n → 𝒳) → LInf K := fun K n y => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (M n y - Mbar n) h with hGKdef
  have hGK : ∀ K : Set ℝ, IsCompact K → ∀ n y (h : K), GK K n y h =
      ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (M n y - Mbar n) h := fun K _ n y h =>
    CubeRoot.toLInf_apply (hbdd K n Θ _ (hdiff n y)) h
  set GKu : ∀ K : Set ℝ, ∀ n, (Fin n → 𝒳) → LInf K := fun K n y => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit univ (rr n ^ 2) (rr n) t (M n y - Mbar n) h with hGKudef
  have hGKu : ∀ K : Set ℝ, ∀ n y (h : K), GKu K n y h =
      ArgmaxLimits.localCrit univ (rr n ^ 2) (rr n) t (M n y - Mbar n) h := fun K n y h =>
    CubeRoot.toLInf_apply (hbdd K n univ _ (hdiff n y)) h
  -- the localized criterion is the empirical process of the localized class
  have hX : ∀ K : Set ℝ, ∀ n, 0 < n → ∀ (y : Fin n → 𝒳) (h : K), GKu K n y h =
      (√(n : ℝ))⁻¹ * ∑ i, (statusLocalClass A T F0 c t K n h (y i) -
        ∫ z, statusLocalClass A T F0 c t K n h z ∂Q) := by
    intro K n hn y h
    rw [hGKu]
    set a := t + (rr n)⁻¹ * (h : ℝ) with hadef
    have e1 : ∀ z, statusLocalClass A T F0 c t K n h z = (√(n : ℝ))⁻¹ * rr n ^ 2 *
        (statusCrit A T (b n) a z - statusCrit A T (b n) t z) := fun z => by
      simp only [statusLocalClass, statusCrit, hrrdef, hbdef, hadef]; ring
    simp_rw [e1]
    rw [integral_const_mul, integral_sub (integrable_statusCrit hA hT _ _)
      (integrable_statusCrit hA hT _ _)]
    simp only [ArgmaxLimits.localCrit, indicator_of_mem (mem_univ _), smul_eq_mul, hMdef,
      hMbardef, Pi.sub_apply, ← hadef]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    generalize √(n : ℝ) = s at hs hs0 ⊢
    rw [← hs]
    field_simp
    ring
  -- the Brownian limit
  set W : Ω' → ℝ → ℝ := fun ω s => Bm s ω with hWdef
  set GK' : ∀ K : Set ℝ, Ω' → LInf K := fun K ω => restrictLInf (hBc ω) K with hGK'def
  have hconv : ∀ K, IsCompact K → WeakConv (fun n => Measure.pi fun _ : Fin n => Q) (GK K)
      atTop (P'.map (GK' K)) := by
    intro K hK
    have hTB : TotallyBounded (univ : Set K) :=
      (isCompact_iff_isCompact_univ.1 hK).totallyBounded
    have hu := weakConv_of_changingClassBracketing Q hTB
      (changingClassBracketing_statusLocalClass hA hT hG F0 c hK)
      (Kc := fun s u => twoSidedBrownianCov v s u)
      (tendsto_cov_statusLocalClass hA hT hG hH hg.le hF0.le c K) (X := GKu K) (hX K)
      (exists_isCompact_le_map_restrictLInf_path hBm hBc hK)
      (fun k c => map_coordVec_map_restrictLInf_path hB hBm hBc hK c)
    obtain ⟨R, -, hR⟩ := hbddK K hK
    intro f
    refine (hu f).congr' ?_
    filter_upwards [hin R] with n hn
    congr 1
    funext y
    congr 1
    simp only [hGKdef, hGKudef]
    congr 1
    funext h
    have hm := hn h (hR h h.2)
    simp only [ArgmaxLimits.localCrit, smul_eq_mul, indicator_of_mem (mem_univ _),
      indicator_of_mem hm]
  -- the drift
  have hq : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ K,
      |ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (Mbar n) h - q h| ≤ ε := by
    intro K hK ε hε
    obtain ⟨R, hR0, hR⟩ := hbddK K hK
    obtain ⟨δ1, hδ1, hexp1⟩ := hexp (ε / (2 * R ^ 2)) (by positivity)
    obtain ⟨η2, hη2, hd2⟩ := exists_pos_abs_sub_sub_le_of_hasDerivAt hG
      (show 0 < ε / (2 * (|c| * R + 1)) by positivity)
    have h1 := (tendsto_inv_atTop_zero.comp hrr).mul_const R
    rw [zero_mul] at h1
    filter_upwards [hin R, h1.eventually (gt_mem_nhds hδ1), h1.eventually (ge_mem_nhds hη2),
      eventually_gt_atTop 0] with n hn hsmall hsmall2 hn0
    intro h hh
    have hm := hn h (hR h hh)
    have hr : 0 < rr n := rpow_one_third_pos hn0
    have hu : |(rr n)⁻¹ * h| ≤ (rr n)⁻¹ * R := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
      exact mul_le_mul_of_nonneg_left (hR h hh) (inv_nonneg.2 hr.le)
    have e1 := hexp1 ((rr n)⁻¹ * h) (hu.trans_lt hsmall)
    have e2 := hd2 ((rr n)⁻¹ * h) (hu.trans hsmall2)
    have key : ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (Mbar n) h - q h =
        rr n ^ 2 * (F0 * (timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t) -
          (eventCdf Q A T (t + (rr n)⁻¹ * h) - eventCdf Q A T t) +
            κ / 2 * ((rr n)⁻¹ * h) ^ 2) +
        c * (rr n * (timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t - g * ((rr n)⁻¹ * h))) := by
      simp only [ArgmaxLimits.localCrit, smul_eq_mul, indicator_of_mem hm, hMbardef, hqdef,
        hbdef]
      rw [integral_statusCrit hA hT, integral_statusCrit hA hT]
      have hr0 : rr n ≠ 0 := hr.ne'
      simp only [hrrdef] at hr0 ⊢
      field_simp
      ring
    rw [key]
    have hh2 : h ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) (hR h hh) 2
    have b1 : |rr n ^ 2 * (F0 * (timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t) -
          (eventCdf Q A T (t + (rr n)⁻¹ * h) - eventCdf Q A T t) +
            κ / 2 * ((rr n)⁻¹ * h) ^ 2)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc rr n ^ 2 * |F0 * (timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t) -
            (eventCdf Q A T (t + (rr n)⁻¹ * h) - eventCdf Q A T t) +
              κ / 2 * ((rr n)⁻¹ * h) ^ 2|
          ≤ rr n ^ 2 * (ε / (2 * R ^ 2) * ((rr n)⁻¹ * h) ^ 2) :=
            mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
        _ = ε / (2 * R ^ 2) * h ^ 2 := by field_simp
        _ ≤ ε / (2 * R ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hh2 (by positivity)
        _ = ε / 2 := by field_simp
    have b2 : |c * (rr n * (timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t -
        g * ((rr n)⁻¹ * h)))| ≤ ε / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hr]
      have e2' : rr n * |timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t - g * ((rr n)⁻¹ * h)| ≤
          ε / (2 * (|c| * R + 1)) * R := by
        calc rr n * |timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t - g * ((rr n)⁻¹ * h)|
            ≤ rr n * (ε / (2 * (|c| * R + 1)) * |(rr n)⁻¹ * h|) :=
              mul_le_mul_of_nonneg_left e2 hr.le
          _ = ε / (2 * (|c| * R + 1)) * |h| := by
              rw [abs_mul, abs_of_pos (inv_pos.2 hr)]; field_simp
          _ ≤ ε / (2 * (|c| * R + 1)) * R :=
              mul_le_mul_of_nonneg_left (hR h hh) (by positivity)
      calc |c| * (rr n * |timeCdf Q T (t + (rr n)⁻¹ * h) - timeCdf Q T t - g * ((rr n)⁻¹ * h)|)
          ≤ |c| * (ε / (2 * (|c| * R + 1)) * R) :=
            mul_le_mul_of_nonneg_left e2' (abs_nonneg _)
        _ = ε / 2 * (|c| * R / (|c| * R + 1)) := by field_simp
        _ ≤ ε / 2 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
        _ = ε / 2 := mul_one _
    exact (abs_add_le _ _).trans (by linarith)
  have hq'b : ∀ K : Set ℝ, IsCompact K → BddAbove (range fun h : K => ‖q h‖) := by
    intro K hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hqc.continuousOn
    exact ⟨C, by rintro _ ⟨h, rfl⟩; exact hC h h.2⟩
  have hWvar : ∀ g h : ℝ, g ≠ h → Var[fun ω => W ω g - W ω h; P'] ≠ 0 := by
    intro g h hgh
    change Var[Bm g - Bm h; P'] ≠ 0
    rw [hB.variance_sub, twoSidedBrownianCov_incr]
    exact mul_ne_zero hv.ne' (abs_ne_zero.2 (sub_ne_zero.2 hgh))
  obtain ⟨hl, hlm, hmax, hw⟩ :=
    ArgmaxMaximizer.exists_weakConv_localCrit_argmax_add_drift_of_gaussian
      (Ω := fun n => Fin n → 𝒳) (μ := fun n => Measure.pi fun _ : Fin n => Q) (l := atTop)
      (Ω' := Ω') (P := P') (E := ℝ) (Θ := Θ) (θc := fun _ => t)
      (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (r := rr) (a := fun n => rr n ^ 2)
      ((hrr.eventually_gt_atTop 0).mono fun _ h => h.ne')
      ((hrr.eventually_gt_atTop 0).mono fun _ h => pow_pos h 2) (M := M) (Mbar := Mbar)
      (GK := GK) hGK (G := W) (GK' := GK')
      (fun K hK ω h => restrictLInf_apply (hBc ω) hK h)
      (fun K hK => (measurable_restrictLInf_path hBm hBc hK).aemeasurable) hconv (q := q)
      hq'b hq (θn := sn) hsnΘ hnear htight hB.isGaussianProcess
      (ae_of_all _ fun ω => (hBc ω).add hqc) hWvar
  exact ⟨Ω', inferInstance, P', W, hl, hP', hBc, hB, hlm, hmax, hw⟩

end Argmax

end CurrentStatus

end EmpiricalProcess
