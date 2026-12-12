/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusRate

/-!
# Example 3.2.15 for independent onset and inspection times

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (current status, pp. 405–407), in the
book's setting: `X ~ μ` and `T ~ ν` independent, `A = {X ≤ T}`, with the distribution functions
`F` of `μ` and `G` of `ν` differentiable at `t` with derivatives `f(t) > 0` and `g(t) > 0`.

## Main declarations

* `measureReal_le_inter_snd`, `eventCdf_sub_mul_timeCdf_prod`: `H(b) − H(a) = ∫_{(a,b]} F dν` and
  `K(b) − K(a) = ∫_{(a,b]} (F − F(t)) dν`.
* `setIntegral_Ioc_sub_eq`, `setIntegral_Ioc_sub_eq'`: the layer cake formulas
  `∫_{(t,t+u]} (τ − t) dν = ∫₀ᵘ (G(t + u) − G(t + s)) ds` and its mirror image.
* `expansion_prod`: `F(t)(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½f(t)g(t)u² + o(u²)` from
  differentiability of `F` and `G` at `t` only.
* `weakConv_currentStatusArgmax_prod`: **Example 3.2.15 in the book's setting**, every step of the
  argmax argument derived.
* `weakConv_currentStatusArgmax_uniform`: non-vacuity, for `X`, `T` uniform on `[0, 1]` at
  `t = 1/2` with exact maximizers (`exists_isMaxOn_statusCrit`).

## Compared with the book

* `μ` and `ν` are arbitrary laws on `ℝ` (the book: on `[0, ∞)`, `t > 0`). The hypothesis
  "derivatives `f(t)` and `g(t) > 0`" (p. 406) is read as `f(t) > 0` and `g(t) > 0`: with
  `f(t) = 0` the limit has no quadratic drift and no point of maximum.

## Not formalized

* Nothing beyond the argmax limit in this file. The switching relation
  `F̂ₙ(Tᵢ) < a ⟺ argmin_s {Vₙ(s) − aGₙ(s)} ≥ Tᵢ` for the estimator defined as the slope of the
  greatest convex minorant, the passage from `F̂ₙ(t)` to the argmin, and the identification
  `(4F(1 − F)f/g)^{1/3} argmin_h {ℤ(h) + h²}` through Problem 3.2.5 are in
  `Statistics/ArgmaxCurrentStatusSwitching.lean`. That this estimator is the maximum likelihood
  estimator (the book cites Theorems 1.2.1 and 1.5.1 of Robertson, Wright and Dykstra (1988)) is
  proved directly in `Statistics/ArgmaxCurrentStatusMLE.lean`.
-/

namespace EmpiricalProcess

namespace CurrentStatus

open MeasureTheory Set Filter Topology ProbabilityTheory MonotoneDensity WindowEstimator
  IntervalIndicators
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Independent onset and inspection times -/

section Product

variable {μ ν : Measure ℝ}

theorem measureReal_Ioc_eq_sub (ν : Measure ℝ) [IsFiniteMeasure ν] {a b : ℝ} (h : a ≤ b) :
    ν.real (Ioc a b) = ν.real (Iic b) - ν.real (Iic a) := by
  rw [← Iic_sdiff_Iic_eq, measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic]

theorem monotone_measureReal_Iic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Monotone fun s => ν.real (Iic s) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

theorem integrableOn_of_measurable_of_abs_le (ν : Measure ℝ) [IsFiniteMeasure ν] {φ : ℝ → ℝ}
    (hφ : Measurable φ) {S : Set ℝ} (hS : MeasurableSet S) {C : ℝ} (h : ∀ y ∈ S, |φ y| ≤ C) :
    IntegrableOn φ S ν :=
  Measure.integrableOn_of_bounded (measure_ne_top ν S) hφ.aestronglyMeasurable
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]; exact h y hy))

/-- **Layer cake on the right of `t`**:
`∫_{(t, t+u]} (τ − t) dν(τ) = ∫₀ᵘ (G(t + u) − G(t + s)) ds`, `G(s) = ν(−∞, s]`. -/
theorem setIntegral_Ioc_sub_eq (ν : Measure ℝ) [IsFiniteMeasure ν] {t u : ℝ} (hu : 0 ≤ u) :
    ∫ τ in Ioc t (t + u), (τ - t) ∂ν =
      ∫ s in Ioc 0 u, (ν.real (Iic (t + u)) - ν.real (Iic (t + s))) := by
  have hint : Integrable (fun τ => τ - t) (ν.restrict (Ioc t (t + u))) :=
    integrableOn_of_measurable_of_abs_le ν (measurable_id.sub_const t) measurableSet_Ioc
      (C := u) fun τ hτ => by
        show |τ - t| ≤ u
        rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hnn : 0 ≤ᵐ[ν.restrict (Ioc t (t + u))] fun τ => τ - t :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
      simp only [Pi.zero_apply]; linarith [hτ.1]
  rw [hint.integral_eq_integral_meas_lt hnn,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [measureReal_restrict_apply (show MeasurableSet {τ : ℝ | s < τ - t} from
      measurableSet_lt measurable_const (measurable_id.sub_const t))]
    have e : {τ : ℝ | s < τ - t} ∩ Ioc t (t + u) = Ioc (t + s) (t + u) := by
      ext τ
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨by linarith, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨by linarith, by linarith [hs.1], h3⟩
    rw [e, measureReal_Ioc_eq_sub ν (by linarith [hs.2])]
  · intro s hs
    have hsu : u < s := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hs
      exact hs.2 hs.1
    rw [measureReal_restrict_apply (show MeasurableSet {τ : ℝ | s < τ - t} from
      measurableSet_lt measurable_const (measurable_id.sub_const t))]
    have e : {τ : ℝ | s < τ - t} ∩ Ioc t (t + u) = ∅ := by
      ext τ
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, -, h3⟩; linarith
    rw [e, measureReal_empty]

/-- **Layer cake on the left of `t`**:
`∫_{(t−a, t]} (t − τ) dν(τ) = ∫₀ᵃ (G(t − s) − G(t − a)) ds`. -/
theorem setIntegral_Ioc_sub_eq' (ν : Measure ℝ) [IsFiniteMeasure ν] {t a : ℝ} (ha : 0 ≤ a) :
    ∫ τ in Ioc (t - a) t, (t - τ) ∂ν =
      ∫ s in Ioc 0 a, (ν.real (Iic (t - s)) - ν.real (Iic (t - a))) := by
  have hint : Integrable (fun τ => t - τ) (ν.restrict (Ioc (t - a) t)) :=
    integrableOn_of_measurable_of_abs_le ν (measurable_const.sub measurable_id) measurableSet_Ioc
      (C := a) fun τ hτ => by
        show |t - τ| ≤ a
        rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hnn : 0 ≤ᵐ[ν.restrict (Ioc (t - a) t)] fun τ => t - τ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
      simp only [Pi.zero_apply]; linarith [hτ.2]
  have hbdd : (fun τ => t - τ) ≤ᵐ[ν.restrict (Ioc (t - a) t)] fun _ => a :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
      show t - τ ≤ a
      linarith [hτ.1]
  rw [hint.integral_eq_integral_Ioc_meas_le hnn hbdd]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [measureReal_restrict_apply (show MeasurableSet {τ : ℝ | s ≤ t - τ} from
    measurableSet_le measurable_const (measurable_const.sub measurable_id))]
  have e : {τ : ℝ | s ≤ t - τ} ∩ Ioc (t - a) t = Ioc (t - a) (t - s) := by
    ext τ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h3⟩; exact ⟨by linarith, h2, by linarith [hs.1]⟩
  rw [e, measureReal_Ioc_eq_sub ν (by linarith [hs.2])]

/-- `|∫₀ᵘ φ − gu²/2| ≤ Cu` when `|φ(s) − g(u − s)| ≤ C` on `(0, u]`. -/
theorem abs_setIntegral_Ioc_sub_half_sq_le {φ : ℝ → ℝ} {g u C : ℝ} (hu : 0 ≤ u)
    (hφ : IntegrableOn φ (Ioc 0 u)) (hb : ∀ s ∈ Ioc 0 u, |φ s - g * (u - s)| ≤ C) :
    |(∫ s in Ioc 0 u, φ s) - g * u ^ 2 / 2| ≤ C * u := by
  have hlin : ∫ s in Ioc 0 u, g * (u - s) = g * u ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const]
    simp; ring
  have hglin : IntegrableOn (fun s => g * (u - s)) (Ioc 0 u) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  rw [← hlin, ← integral_sub hφ hglin]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 u)
    (f := fun s => φ s - g * (u - s)) (C := C) measure_Ioc_lt_top
    fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hu, sub_zero] at h
  exact h

omit [MeasurableSpace 𝒳] in
/-- The book's sub-distribution function for independent `X ~ μ`, `T ~ ν`:
`Q(X ≤ T, T ∈ I) = ∫_I F dν`, `F(s) = μ(−∞, s]`. -/
theorem measureReal_le_inter_snd (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {I : Set ℝ} (hI : MeasurableSet I) :
    (μ.prod ν).real ({z : ℝ × ℝ | z.1 ≤ z.2} ∩ Prod.snd ⁻¹' I) = ∫ y in I, μ.real (Iic y) ∂ν := by
  have hS : MeasurableSet ({z : ℝ × ℝ | z.1 ≤ z.2} ∩ Prod.snd ⁻¹' I) :=
    (measurableSet_le measurable_fst measurable_snd).inter (measurable_snd hI)
  rw [measureReal_def, Measure.prod_apply_symm hS]
  have e : ∀ y, μ ((fun x => (x, y)) ⁻¹' ({z : ℝ × ℝ | z.1 ≤ z.2} ∩ Prod.snd ⁻¹' I)) =
      I.indicator (fun y => μ (Iic y)) y := by
    intro y
    by_cases hy : y ∈ I
    · rw [indicator_of_mem hy]
      congr 1
      ext x
      simp [hy]
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := μ)
      ext x
      simp [hy]
  simp_rw [e]
  rw [lintegral_indicator hI]
  have hm : Measurable fun y => μ (Iic y) :=
    Monotone.measurable fun a b h => measure_mono (Iic_subset_Iic.2 h)
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ fun y => measure_lt_top μ _)]
  rfl

omit [MeasurableSpace 𝒳] in
theorem timeCdf_prod_snd (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) : timeCdf (μ.prod ν) Prod.snd s = ν.real (Iic s) := by
  simp only [timeCdf, measureReal_def]
  rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]

omit [MeasurableSpace 𝒳] in
theorem eventCdf_prod_sub (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (h : a ≤ b) :
    eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd b -
      eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd a =
        ∫ y in Ioc a b, μ.real (Iic y) ∂ν := by
  rw [eventCdf_sub (measurableSet_le measurable_fst measurable_snd) measurable_snd h,
    measureReal_le_inter_snd μ ν measurableSet_Ioc]

omit [MeasurableSpace 𝒳] in
/-- `K(b) − K(a) = ∫_{(a, b]} (F − F(t)) dν` for `K(s) = H(s) − F(t)G(s)`. -/
theorem eventCdf_sub_mul_timeCdf_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (t : ℝ) {a b : ℝ} (h : a ≤ b) :
    (eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd b -
        μ.real (Iic t) * timeCdf (μ.prod ν) Prod.snd b) -
      (eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd a -
        μ.real (Iic t) * timeCdf (μ.prod ν) Prod.snd a) =
      ∫ y in Ioc a b, (μ.real (Iic y) - μ.real (Iic t)) ∂ν := by
  have hFm : Measurable fun y => μ.real (Iic y) := (monotone_measureReal_Iic μ).measurable
  have hFi : IntegrableOn (fun y => μ.real (Iic y)) (Ioc a b) ν :=
    integrableOn_of_measurable_of_abs_le ν hFm measurableSet_Ioc (C := 1) fun y _ => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [integral_sub hFi (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
    ← eventCdf_prod_sub μ ν h, timeCdf_prod_snd, timeCdf_prod_snd, measureReal_Ioc_eq_sub ν h,
    smul_eq_mul]
  ring

/-- **The expansion of Example 3.2.15 for independent onset and inspection times**: if
`X ~ μ` and `T ~ ν` are independent with distribution functions `F`, `G` differentiable at `t`
with derivatives `f`, `g`, then for `Q = μ ⊗ ν`, `A = {X ≤ T}`,
`F(t)(G(t + u) − G(t)) − (H(t + u) − H(t)) = −½ f g u² + o(u²)`. This is the computation behind
the book's drift `n^{2/3} P(1_A − F(t))(1_{ℝ×[0,t+hn^{−1/3}]} − 1_{ℝ×[0,t]}) → ½h²f(t)g(t)`
(p. 406), carried out under differentiability of `F` and `G` at `t` only, through the layer cake
formula. -/
theorem expansion_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t f g : ℝ}
    (hF : HasDerivAt (fun s => μ.real (Iic s)) f t)
    (hG : HasDerivAt (fun s => ν.real (Iic s)) g t) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |μ.real (Iic t) * (timeCdf (μ.prod ν) Prod.snd (t + u) - timeCdf (μ.prod ν) Prod.snd t) -
        (eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd (t + u) -
          eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd t) +
        f * g / 2 * u ^ 2| ≤ ε * u ^ 2 := by
  set F : ℝ → ℝ := fun s => μ.real (Iic s) with hFdef
  set G : ℝ → ℝ := fun s => ν.real (Iic s) with hGdef
  have hFm : Measurable F := (monotone_measureReal_Iic μ).measurable
  intro ε hε
  set ε1 := ε / (2 * (|g| + 1)) with hε1
  set ε2 := ε / (8 * (|f| + 1)) with hε2
  obtain ⟨η1, hη1, hd1⟩ := exists_pos_abs_sub_sub_le_of_hasDerivAt hF
    (show 0 < ε1 by positivity)
  obtain ⟨η2, hη2, hd2⟩ := exists_pos_abs_sub_sub_le_two_of_hasDerivAt hG
    (show 0 < ε2 by positivity)
  obtain ⟨η3, hη3, hd3⟩ := exists_pos_abs_sub_sub_le_two_of_hasDerivAt hG one_pos
  refine ⟨min η1 (min η2 η3), by positivity, fun u hu => ?_⟩
  have hu1 : |u| ≤ η1 := (hu.trans_le (min_le_left _ _)).le
  have hu2 : |u| ≤ η2 := (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hu3 : |u| ≤ η3 := (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  -- the error term of `F`
  set e : ℝ → ℝ := fun y => F y - F t - f * (y - t) with hedef
  have hem : Measurable e := (hFm.sub measurable_const).sub (measurable_const.mul
    (measurable_id.sub_const t))
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · -- `u < 0`: the window `(t − a, t]`, `a = −u`
    set a := -u with hadef
    have ha : 0 < a := by linarith
    have hua : u = -a := by rw [hadef, neg_neg]
    have hD : μ.real (Iic t) * (timeCdf (μ.prod ν) Prod.snd (t + u) -
          timeCdf (μ.prod ν) Prod.snd t) -
        (eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd (t + u) -
          eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd t) =
        ∫ y in Ioc (t - a) t, (F y - F t) ∂ν := by
      rw [← eventCdf_sub_mul_timeCdf_prod μ ν t (show t - a ≤ t by linarith),
        show t + u = t - a by rw [hua]; ring]
      ring
    have haη1 : a ≤ η1 := by
      have := hu1; rw [abs_of_neg hneg] at this; linarith
    have haη2 : a ≤ η2 := by
      have := hu2; rw [abs_of_neg hneg] at this; linarith
    have haη3 : a ≤ η3 := by
      have := hu3; rw [abs_of_neg hneg] at this; linarith
    have hτa : ∀ τ ∈ Ioc (t - a) t, |τ - t| ≤ a := fun τ hτ => by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hebd : ∀ τ ∈ Ioc (t - a) t, |e τ| ≤ ε1 * a := fun τ hτ => by
      have := hd1 (τ - t) ((hτa τ hτ).trans haη1)
      rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hτa τ hτ) (by positivity))
    have hsplit : ∫ y in Ioc (t - a) t, (F y - F t) ∂ν =
        -(f * ∫ y in Ioc (t - a) t, (t - y) ∂ν) + ∫ y in Ioc (t - a) t, e y ∂ν := by
      have i1 : IntegrableOn (fun y => t - y) (Ioc (t - a) t) ν :=
        integrableOn_of_measurable_of_abs_le ν (measurable_const.sub measurable_id)
          measurableSet_Ioc (C := a) fun τ hτ => by
            show |t - τ| ≤ a
            rw [abs_sub_comm]; exact hτa τ hτ
      have i2 : IntegrableOn e (Ioc (t - a) t) ν :=
        integrableOn_of_measurable_of_abs_le ν hem measurableSet_Ioc hebd
      have hcg : ∫ y in Ioc (t - a) t, (F y - F t) ∂ν =
          ∫ y in Ioc (t - a) t, (-(f * (t - y)) + e y) ∂ν :=
        setIntegral_congr_fun measurableSet_Ioc fun y _ => by simp only [hedef]; ring
      rw [hcg, integral_add (show IntegrableOn (fun y => -(f * (t - y))) (Ioc (t - a) t) ν from
        (i1.const_mul f).neg) i2, integral_neg, integral_const_mul]
    rw [hD, hsplit, setIntegral_Ioc_sub_eq' ν ha.le]
    have hφ : IntegrableOn (fun s => ν.real (Iic (t - s)) - ν.real (Iic (t - a))) (Ioc 0 a) := by
      refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
        ((((monotone_measureReal_Iic ν).comp_antitone fun x y h => by linarith).measurable).sub
          measurable_const).aestronglyMeasurable (M := 1) (Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(measureReal_nonneg : 0 ≤ ν.real (Iic (t - s))),
        (measureReal_le_one : ν.real (Iic (t - s)) ≤ 1),
        (measureReal_nonneg : 0 ≤ ν.real (Iic (t - a))),
        (measureReal_le_one : ν.real (Iic (t - a)) ≤ 1)]
    have hA := abs_setIntegral_Ioc_sub_half_sq_le (g := g) (C := ε2 * (2 * a)) ha.le hφ
      fun s hs => by
        have h := hd2 (-s) (-a) (by rw [abs_neg, abs_of_pos hs.1]; linarith [hs.2])
          (by rw [abs_neg, abs_of_pos ha]; exact haη2)
        rw [abs_neg, abs_neg, abs_of_pos hs.1, abs_of_pos ha] at h
        simp only [← sub_eq_add_neg] at h
        rw [show -s - -a = a - s by ring] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
    have hE : |∫ y in Ioc (t - a) t, e y ∂ν| ≤ ε1 * a * ((|g| + 1) * a) := by
      have hνI : ν.real (Ioc (t - a) t) ≤ (|g| + 1) * a := by
        rw [measureReal_Ioc_eq_sub ν (by linarith)]
        have h := hd3 0 (-a) (by simp; exact hη3.le)
          (by rw [abs_neg, abs_of_pos ha]; exact haη3)
        rw [add_zero, abs_zero, zero_add, abs_neg, abs_of_pos ha, ← sub_eq_add_neg, zero_sub,
          neg_neg] at h
        have h' := (abs_le.1 h).2
        nlinarith [le_abs_self g]
      have h := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := Ioc (t - a) t) (f := e)
        (C := ε1 * a) (measure_lt_top _ _) fun τ hτ => by
          rw [Real.norm_eq_abs]; exact hebd τ hτ
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left hνI (by positivity))
    have hu2' : u ^ 2 = a ^ 2 := by rw [hua, neg_sq]
    rw [hu2']
    have key : -(f * ∫ s in Ioc 0 a, (ν.real (Iic (t - s)) - ν.real (Iic (t - a)))) +
        ∫ y in Ioc (t - a) t, e y ∂ν + f * g / 2 * a ^ 2 =
        -(f * ((∫ s in Ioc 0 a, (ν.real (Iic (t - s)) - ν.real (Iic (t - a)))) - g * a ^ 2 / 2)) +
          ∫ y in Ioc (t - a) t, e y ∂ν := by ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h1 : |f| * |(∫ s in Ioc 0 a, (ν.real (Iic (t - s)) - ν.real (Iic (t - a)))) -
        g * a ^ 2 / 2| ≤
        |f| * (ε2 * (2 * a) * a) := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    have h2 : |f| * (ε2 * (2 * a) * a) ≤ ε / 4 * a ^ 2 := by
      rw [hε2]
      have hf1 : |f| / (|f| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc |f| * (ε / (8 * (|f| + 1)) * (2 * a) * a) = ε / 4 * a ^ 2 * (|f| / (|f| + 1)) := by
            field_simp; ring
        _ ≤ ε / 4 * a ^ 2 * 1 := mul_le_mul_of_nonneg_left hf1 (by positivity)
        _ = ε / 4 * a ^ 2 := mul_one _
    have h3 : ε1 * a * ((|g| + 1) * a) = ε / 2 * a ^ 2 := by rw [hε1]; field_simp
    nlinarith [sq_nonneg a]
  · simp
  · -- `u > 0`: the window `(t, t + u]`
    have hD : μ.real (Iic t) * (timeCdf (μ.prod ν) Prod.snd (t + u) -
          timeCdf (μ.prod ν) Prod.snd t) -
        (eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd (t + u) -
          eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd t) =
        -∫ y in Ioc t (t + u), (F y - F t) ∂ν := by
      rw [← eventCdf_sub_mul_timeCdf_prod μ ν t (show t ≤ t + u by linarith)]
      ring
    have huη1 : u ≤ η1 := by
      have := hu1; rw [abs_of_pos hpos] at this; exact this
    have huη2 : u ≤ η2 := by
      have := hu2; rw [abs_of_pos hpos] at this; exact this
    have huη3 : u ≤ η3 := by
      have := hu3; rw [abs_of_pos hpos] at this; exact this
    have hτu : ∀ τ ∈ Ioc t (t + u), |τ - t| ≤ u := fun τ hτ => by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hebd : ∀ τ ∈ Ioc t (t + u), |e τ| ≤ ε1 * u := fun τ hτ => by
      have := hd1 (τ - t) ((hτu τ hτ).trans huη1)
      rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hτu τ hτ) (by positivity))
    have hsplit : ∫ y in Ioc t (t + u), (F y - F t) ∂ν =
        f * ∫ y in Ioc t (t + u), (y - t) ∂ν + ∫ y in Ioc t (t + u), e y ∂ν := by
      have i1 : IntegrableOn (fun y => y - t) (Ioc t (t + u)) ν :=
        integrableOn_of_measurable_of_abs_le ν (measurable_id.sub_const t)
          measurableSet_Ioc (C := u) fun τ hτ => hτu τ hτ
      have i2 : IntegrableOn e (Ioc t (t + u)) ν :=
        integrableOn_of_measurable_of_abs_le ν hem measurableSet_Ioc hebd
      rw [← integral_const_mul, ← integral_add (i1.const_mul f) i2]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      simp only [hedef]; ring
    rw [hD, hsplit, setIntegral_Ioc_sub_eq ν hpos.le]
    have hφ : IntegrableOn (fun s => ν.real (Iic (t + u)) - ν.real (Iic (t + s))) (Ioc 0 u) := by
      refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
        ((measurable_const.sub ((monotone_measureReal_Iic ν).comp
          (show Monotone fun s : ℝ => t + s from fun x y h => by linarith)).measurable)
          ).aestronglyMeasurable (M := 1) (Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(measureReal_nonneg : 0 ≤ ν.real (Iic (t + s))),
        (measureReal_le_one : ν.real (Iic (t + s)) ≤ 1),
        (measureReal_nonneg : 0 ≤ ν.real (Iic (t + u))),
        (measureReal_le_one : ν.real (Iic (t + u)) ≤ 1)]
    have hA := abs_setIntegral_Ioc_sub_half_sq_le (g := g) (C := ε2 * (2 * u)) hpos.le hφ
      fun s hs => by
        have h := hd2 u s (by rw [abs_of_pos hpos]; exact huη2)
          (by rw [abs_of_pos hs.1]; linarith [hs.2])
        rw [abs_of_pos hpos, abs_of_pos hs.1] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
    have hE : |∫ y in Ioc t (t + u), e y ∂ν| ≤ ε1 * u * ((|g| + 1) * u) := by
      have hνI : ν.real (Ioc t (t + u)) ≤ (|g| + 1) * u := by
        rw [measureReal_Ioc_eq_sub ν (by linarith)]
        have h := hd3 u 0 (by rw [abs_of_pos hpos]; exact huη3) (by simp; exact hη3.le)
        rw [add_zero, abs_zero, add_zero, abs_of_pos hpos, sub_zero] at h
        have h' := (abs_le.1 h).2
        nlinarith [le_abs_self g]
      have h := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := Ioc t (t + u)) (f := e)
        (C := ε1 * u) (measure_lt_top _ _) fun τ hτ => by
          rw [Real.norm_eq_abs]; exact hebd τ hτ
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left hνI (by positivity))
    have key : -(f * (∫ s in Ioc 0 u, (ν.real (Iic (t + u)) - ν.real (Iic (t + s)))) +
        ∫ y in Ioc t (t + u), e y ∂ν) + f * g / 2 * u ^ 2 =
        -(f * ((∫ s in Ioc 0 u, (ν.real (Iic (t + u)) - ν.real (Iic (t + s)))) - g * u ^ 2 / 2)) -
          ∫ y in Ioc t (t + u), e y ∂ν := by ring
    rw [key]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h1 : |f| * |(∫ s in Ioc 0 u, (ν.real (Iic (t + u)) - ν.real (Iic (t + s)))) -
        g * u ^ 2 / 2| ≤
        |f| * (ε2 * (2 * u) * u) := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    have h2 : |f| * (ε2 * (2 * u) * u) ≤ ε / 4 * u ^ 2 := by
      rw [hε2]
      have hf1 : |f| / (|f| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc |f| * (ε / (8 * (|f| + 1)) * (2 * u) * u) = ε / 4 * u ^ 2 * (|f| / (|f| + 1)) := by
            field_simp; ring
        _ ≤ ε / 4 * u ^ 2 * 1 := mul_le_mul_of_nonneg_left hf1 (by positivity)
        _ = ε / 4 * u ^ 2 := mul_one _
    have h3 : ε1 * u * ((|g| + 1) * u) = ε / 2 * u ^ 2 := by rw [hε1]; field_simp
    nlinarith [sq_nonneg u]

omit [MeasurableSpace 𝒳] in
/-- `K(s) = H(s) − F(t)G(s)` is nondecreasing on `[t, ∞)` for independent `X ~ μ`, `T ~ ν`. -/
theorem monotoneOn_eventCdf_sub_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (t : ℝ) :
    MonotoneOn (fun s => eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd s -
      μ.real (Iic t) * timeCdf (μ.prod ν) Prod.snd s) (Ici t) := by
  intro a ha b _ hab
  have h := eventCdf_sub_mul_timeCdf_prod μ ν t hab
  have h0 : 0 ≤ ∫ y in Ioc a b, (μ.real (Iic y) - μ.real (Iic t)) ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun y hy => sub_nonneg.2
      (monotone_measureReal_Iic μ ((mem_Ici.1 ha).trans hy.1.le))
  simp only
  linarith

omit [MeasurableSpace 𝒳] in
/-- `K(s) = H(s) − F(t)G(s)` is nonincreasing on `(−∞, t]` for independent `X ~ μ`, `T ~ ν`. -/
theorem antitoneOn_eventCdf_sub_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (t : ℝ) :
    AntitoneOn (fun s => eventCdf (μ.prod ν) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd s -
      μ.real (Iic t) * timeCdf (μ.prod ν) Prod.snd s) (Iic t) := by
  intro a _ b hb hab
  have h := eventCdf_sub_mul_timeCdf_prod μ ν t hab
  have h0 : ∫ y in Ioc a b, (μ.real (Iic y) - μ.real (Iic t)) ∂ν ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioc fun y hy => sub_nonpos.2
      (monotone_measureReal_Iic μ (hy.2.trans (mem_Iic.1 hb)))
  simp only
  linarith

/-- **Example 3.2.15 in the book's setting** (current status data; van der Vaart and Wellner
(2023), pp. 405–407). Let `(X₁, T₁), (X₂, T₂), …` be i.i.d. with `X ~ μ` and `T ~ ν` independent,
observed through `Δ = 1{X ≤ T}` and `T`, and let the distribution functions `F` of `μ` and `G` of
`ν` be differentiable at `t` with derivatives `f > 0` and `g > 0`. Fix `c ∈ ℝ` (the book's `x`)
and let `ŝₙ` (eventually in a neighbourhood `Θ` of `t`) maximize
`s ↦ ℙₙ (F(t) + cn^{−1/3} − 1{X ≤ T}) 1{T ≤ s}` over `Θ` up to `o_P(n^{−2/3})`; this is the book's
`argmin_s {Vₙ(s) − (F(t) + xn^{−1/3})Gₙ(s)}` (p. 406). Then `n^{1/3}(ŝₙ − t)` converges in
distribution to a measurable point of maximum `ĥ` of `h ↦ W(h) + cgh − ½fgh²`, `W` a two-sided
Brownian motion with variance parameter `F(t)(1 − F(t))g` (the book: the point of minimum of
`√(F(1 − F)g(t)) ℤ(h) + ½h²f(t)g(t) − xg(t)h`, the same law).

Every step of the argmax argument is derived: the expansion `expansion_prod`, the monotonicity of
`K` on each side of `t`, and `weakConv_currentStatusArgmax_of_monotoneOn`.

**Compared with the book**: `μ` and `ν` are arbitrary laws on `ℝ` (the book: on `[0, ∞)`, with
`t > 0`), the parameter set is any neighbourhood of `t` and near maximizers are allowed (the book:
the smallest minimizer). The book's hypothesis "derivatives `f(t)` and `g(t) > 0`" is read as
`f(t) > 0` and `g(t) > 0`; with `f(t) = 0` the limit process has no quadratic drift and no
point of maximum. The switching relation `F̂ₙ(Tᵢ) < a ⟺ argmin_s {Vₙ(s) − aGₙ(s)} ≥ Tᵢ` for
the estimator defined as the slope of the greatest convex minorant, and the final form through
Problem 3.2.5, are `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff` in
`Statistics/ArgmaxCurrentStatusSwitching.lean`; that this estimator is the maximum likelihood
estimator (the book cites Theorems 1.2.1 and 1.5.1 of Robertson, Wright and Dykstra (1988)) is
proved directly in `Statistics/ArgmaxCurrentStatusMLE.lean`. -/
theorem weakConv_currentStatusArgmax_prod {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t f g : ℝ} (hF : HasDerivAt (fun s => μ.real (Iic s)) f t)
    (hf : 0 < f) (hG : HasDerivAt (fun s => ν.real (Iic s)) g t) (hg : 0 < g) (c : ℝ)
    {Θ : Set ℝ} (hΘ : Θ ∈ 𝓝 t)
    {sn : ∀ n, (Fin n → ℝ × ℝ) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ.prod ν)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (μ.real (Iic t) + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y) (y i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (μ.real (Iic t) + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (W ω)) ∧
      IsCenteredGaussianProcess (fun s ω => W ω s)
        (twoSidedBrownianCov (μ.real (Iic t) * (1 - μ.real (Iic t)) * g)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, W ω h + (c * g * h - f * g / 2 * h ^ 2) ≤
        W ω (hl ω) + (c * g * hl ω - f * g / 2 * hl ω ^ 2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => μ.prod ν)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  have hG' : HasDerivAt (timeCdf (μ.prod ν) Prod.snd) g t := by
    have e : timeCdf (μ.prod ν) Prod.snd = fun s => ν.real (Iic s) :=
      funext (timeCdf_prod_snd μ ν)
    rw [e]; exact hG
  exact weakConv_currentStatusArgmax_of_monotoneOn
    (measurableSet_le measurable_fst measurable_snd) measurable_snd hG' hg (mul_pos hf hg)
    (expansion_prod hF hG) (monotoneOn_eventCdf_sub_prod μ ν t)
    (antitoneOn_eventCdf_sub_prod μ ν t) c hΘ hsnΘ hnear

end Product

/-! ### Non-vacuity: uniform onset and inspection times -/

section Uniform

omit [MeasurableSpace 𝒳] in
/-- The criterion `s ↦ ℙₙ (b − 1_A) 1{T ≤ s}` attains its maximum on every nonempty set (it
takes finitely many values). -/
theorem exists_isMaxOn_statusCrit {n : ℕ} (A : Set 𝒳) (T : 𝒳 → ℝ) (b : ℝ) (y : Fin n → 𝒳)
    {Θ : Set ℝ} (hne : Θ.Nonempty) : ∃ s ∈ Θ, ∀ s' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, statusCrit A T b s' (y i) ≤ (n : ℝ)⁻¹ * ∑ i, statusCrit A T b s (y i) := by
  classical
  set M : ℝ → ℝ := fun s => (n : ℝ)⁻¹ * ∑ i, statusCrit A T b s (y i) with hMdef
  have hfin : (M '' Θ).Finite := by
    refine ((Set.finite_univ (α := Finset (Fin n))).image
      (fun S => (n : ℝ)⁻¹ * ∑ i ∈ S, (b - A.indicator 1 (y i)))).subset ?_
    rintro _ ⟨s, -, rfl⟩
    refine ⟨Finset.univ.filter (fun i => T (y i) ≤ s), trivial, ?_⟩
    simp only [hMdef]
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T (y i) ≤ s
    · simp [statusCrit, halfLine, h]
    · simp [statusCrit, halfLine, h]
  obtain ⟨v, ⟨s, hs, rfl⟩, hmax⟩ := Set.exists_max_image (M '' Θ) id hfin (hne.image M)
  exact ⟨s, hs, fun s' hs' => hmax (M s') ⟨s', hs', rfl⟩⟩

/-- The uniform law on `[0, 1]`. -/
theorem isProbabilityMeasure_uniformIcc : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem uniformIcc_real_Iic {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic s) = s := by
  have e : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h2, h3, -⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨h2, h3, by linarith⟩
  rw [measureReal_restrict_apply measurableSet_Iic, e, Real.volume_real_Icc_of_le h0, sub_zero]

theorem hasDerivAt_uniformIcc_real_Iic {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun s => (volume.restrict (Icc (0 : ℝ) 1)).real (Iic s)) 1 t := by
  refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with s hs
  exact uniformIcc_real_Iic hs.1.le hs.2.le

/-- **Non-vacuity of `weakConv_currentStatusArgmax_prod`**: for `X` and `T` independent and
uniform on `[0, 1]`, `t = 1/2` (`F(t) = 1/2`, `f = g = 1`), every `c`, and exact maximizers over
`ℝ` of `s ↦ ℙₙ (1/2 + cn^{−1/3} − 1{X ≤ T}) 1{T ≤ s}`, `n^{1/3}(ŝₙ − 1/2)` converges to a point
of maximum of `W(h) + ch − h²/2`, `W` a two-sided Brownian motion with variance parameter `1/4`. -/
theorem weakConv_currentStatusArgmax_uniform (c : ℝ) :
    ∃ sn : ∀ n, (Fin n → ℝ × ℝ) → ℝ,
      (∀ (n : ℕ) y s, (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (1 / 2 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i) ≤
        (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (1 / 2 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y) (y i)) ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (W ω)) ∧
      IsCenteredGaussianProcess (fun s ω => W ω s) (twoSidedBrownianCov (1 / 4)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, W ω h + (c * h - h ^ 2 / 2) ≤ W ω (hl ω) + (c * hl ω - hl ω ^ 2 / 2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n =>
          (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - 1 / 2)) atTop (P'.map hl) := by
  have := isProbabilityMeasure_uniformIcc
  have hd := hasDerivAt_uniformIcc_real_Iic (t := 1 / 2) (by norm_num) (by norm_num)
  have hF : (volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / 2)) = 1 / 2 :=
    uniformIcc_real_Iic (by norm_num) (by norm_num)
  choose sn hsn hmax using fun (n : ℕ) (y : Fin n → ℝ × ℝ) =>
    exists_isMaxOn_statusCrit (Θ := univ) {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
      (1 / 2 + c / (n : ℝ) ^ (1 / 3 : ℝ)) y univ_nonempty
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi
      (fun _ : Fin n => (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      {y | ∃ s ∈ (univ : Set ℝ), (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          ((volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / 2)) + c / (n : ℝ) ^ (1 / 3 : ℝ))
          (sn n y) (y i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          ((volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / 2)) + c / (n : ℝ) ^ (1 / 3 : ℝ)) s
          (y i)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, -, hlt⟩ := hy
    rw [hF] at hlt
    have h1 := hmax n y s (mem_univ _)
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hlt (not_lt.2 (by linarith))
  obtain ⟨Ω', m, P', W, hl, h1, h2, h3, h4, h5, h6⟩ :=
    weakConv_currentStatusArgmax_prod hd one_pos hd one_pos c univ_mem
      (Eventually.of_forall fun n y => mem_univ _) hnear
  rw [hF, show (1 / 2 : ℝ) * (1 - 1 / 2) * 1 = 1 / 4 by norm_num] at h3
  refine ⟨sn, fun n y s => hmax n y s (mem_univ _), Ω', m, P', W, hl, h1, h2, h3, h4,
    h5.mono fun ω hω h => ?_, h6⟩
  have := hω h
  linarith

end Uniform

end CurrentStatus

end EmpiricalProcess
