/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxIntegralMode

/-!
# Example 3.2.14: the switching argmax for monotone densities

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405).
For i.i.d. observations with a Lebesgue density `p`, the book studies the points of maximum
`ŝₙ(a) = argmax_s {𝔽ₙ(s) − a s}` at `a = p(t) + x n^{−1/3}` and shows that
`ĥₙ = n^{1/3}(ŝₙ − t)` is a point of maximum of
`h ↦ n^{2/3}(ℙₙ − P)(1_{[0, t+hn^{−1/3}]} − 1_{[0,t]})
  + n^{2/3}(F(t+hn^{−1/3}) − F(t) − p(t)hn^{−1/3}) − xh`,
whose limit in `ℓ^∞(−K, K)` is `√p(t) Z(h) + ½p′(t)h² − xh` "by Theorem 2.11.24 or 2.11.25".

## Main declarations

* `halfLine`, `integral_sq_halfLine_sub`, `l2BracketingNumber_halfLine_sub_le`: the half-line
  criterion and its localized classes.
* `tendsto_cov_localCritClass_halfLine`, `changingClassBracketing_localCritClass_halfLine`: the
  hypotheses of Theorem 2.11.25 for `n^{1/6}(1_{(−∞, t+hn^{−1/3}]} − 1_{(−∞, t]})`, `h ∈ K`.
* `weakConv_switchingArgmax`: `ĥₙ ⇝ argmax_h {G(h) + ½p′(t)h² − xh}`, `G` a two-sided Brownian
  motion with variance parameter `p(t)`, with the convergence of the localized processes and of
  the drift derived and the tightness of `ĥₙ` as a hypothesis.

## Compared with the book

* Only differentiability of `p` at `t` with `p′(t) < 0` is used (the book: a decreasing density on
  `[0, ∞)`, differentiable at `t`); `p(t) > 0` is derived. The parameter set is any neighbourhood
  of `t` and near maximizers up to `o_P(n^{−2/3})` are allowed. The half-lines are `(−∞, s]`
  (the book: `[0, s]`, the same for a law on `[0, ∞)`).

## Not formalized

* The tightness of `ĥₙ` (p. 405: Theorem 3.2.5 with `φₙ(δ) = √δ + δn^{1/6}` and the concavity of
  `F` for the consistency) is the hypothesis `htight` here. It is derived for maximization over a
  small window `[t − δ, t + δ]`, with a non-vacuity example, in
  `EmpiricalProcess.Statistics.ArgmaxMonotoneDensityRate`, and for the book's `s ≥ 0` (any
  neighbourhood of `t` inside an interval on which `p` is nonincreasing), with consistency, in
  `EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal`.
* The switching relation `f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (the book cites van der Laan and van der Vaart
  (2006), Lemma 4.1) and the Grenander estimator are formalized in
  `EmpiricalProcess.Statistics.ArgmaxGrenander`, `P(ĥ = 0) = 0` in
  `EmpiricalProcess.Statistics.ArgmaxChernoffAtoms` and Problem 3.2.5 in
  `EmpiricalProcess.Statistics.ArgmaxChernoffLaw`; together they give Example 3.2.14 for the
  Grenander estimator (`MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff`).
-/

namespace EmpiricalProcess

namespace MonotoneDensity

open MeasureTheory Set Filter Topology ProbabilityTheory IntervalIndicators WindowEstimator
open scoped ENNReal NNReal

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-! ### The half-line criterion -/

section HalfLine

/-- The half-line indicator `1_{(−∞, s]}`, the criterion of the switching argmax
`ŝₙ(a) = argmax_s {𝔽ₙ(s) − a s}` (Example 3.2.14, p. 403). -/
noncomputable def halfLine (s : ℝ) : ℝ → ℝ := (Iic s).indicator 1

theorem measurable_halfLine (s : ℝ) : Measurable (halfLine s) :=
  measurable_indicator_one measurableSet_Iic

theorem abs_halfLine_le_one (s y : ℝ) : |halfLine s y| ≤ 1 := by
  rw [halfLine, abs_of_nonneg (indicator_one_nonneg _ _)]; exact indicator_one_le_one _ _

theorem integrable_halfLine (P : Measure ℝ) [IsFiniteMeasure P] (s : ℝ) :
    Integrable (halfLine s) P :=
  (memLp_indicator_one P measurableSet_Iic).integrable one_le_two

omit [IsProbabilityMeasure P] in
/-- `P 1_{(−∞, s]} − P 1_{(−∞, s']} = Φ(s) − Φ(s')`. -/
theorem integral_halfLine_sub [IsFiniteMeasure P] (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (s s' : ℝ) :
    ∫ z, halfLine s z ∂P - ∫ z, halfLine s' z ∂P =
      densityPrimitive p s - densityPrimitive p s' := by
  have key : ∀ a b : ℝ, a ≤ b → ∫ z, halfLine b z ∂P - ∫ z, halfLine a z ∂P =
      densityPrimitive p b - densityPrimitive p a := by
    intro a b hab
    rw [halfLine, halfLine, integral_indicator_one measurableSet_Iic,
      integral_indicator_one measurableSet_Iic, ← measureReal_sdiff (Iic_subset_Iic.2 hab)
        measurableSet_Iic, Iic_sdiff_Iic_eq]
    exact measureReal_eq_densityPrimitive_sub hpm hp0 hP hab measurableSet_Ioc (Filter.EventuallyEqSet.refl _ _)
  rcases le_total s' s with h | h
  · exact key s' s h
  · have := key s s' h
    linarith

omit [IsProbabilityMeasure P] in
/-- `P(1_{(−∞, s]} − 1_{(−∞, s']})² = |Φ(s) − Φ(s')|`. -/
theorem integral_sq_halfLine_sub [IsFiniteMeasure P] (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (s s' : ℝ) :
    ∫ z, (halfLine s z - halfLine s' z) ^ 2 ∂P =
      |densityPrimitive p s - densityPrimitive p s'| := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hmono := monotone_densityPrimitive hpi hp0
  have key : ∀ a b : ℝ, a ≤ b → ∫ z, (halfLine b z - halfLine a z) ^ 2 ∂P =
      densityPrimitive p b - densityPrimitive p a := by
    intro a b hab
    have e : ∀ z, (halfLine b z - halfLine a z) ^ 2 = (Ioc a b).indicator 1 z := fun z => by
      rw [show (halfLine b z - halfLine a z) ^ 2 = (halfLine a z - halfLine b z) ^ 2 by ring]
      exact sq_indicator_Iic_sub_of_le hab z
    simp_rw [e]
    rw [integral_indicator_one measurableSet_Ioc]
    exact measureReal_eq_densityPrimitive_sub hpm hp0 hP hab measurableSet_Ioc (Filter.EventuallyEqSet.refl _ _)
  rcases le_total s' s with h | h
  · rw [key s' s h, abs_of_nonneg (sub_nonneg.2 (hmono h))]
  · rw [show (fun z => (halfLine s z - halfLine s' z) ^ 2) =
      fun z => (halfLine s' z - halfLine s z) ^ 2 from funext fun z => by ring, key s s' h,
      abs_of_nonpos (sub_nonpos.2 (hmono h))]
    ring

/-- `|1_{(−∞, s]} − 1_{(−∞, t]}| ≤ 1_{(t − w, t + w]}` for `|s − t| ≤ w`. -/
theorem abs_halfLine_sub_le {t s w : ℝ} (hs : |s - t| ≤ w) (x : ℝ) :
    |halfLine s x - halfLine t x| ≤ (Ioc (t - w) (t + w)).indicator 1 x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hI : ∀ u, t - w ≤ u → u ≤ t + w →
      (Iic (t - w)).indicator (1 : ℝ → ℝ) x ≤ (Iic u).indicator 1 x ∧
        (Iic u).indicator (1 : ℝ → ℝ) x ≤ (Iic (t + w)).indicator 1 x := fun u hu1 hu2 =>
    ⟨indicator_le_indicator_of_subset (Iic_subset_Iic.2 hu1) (fun _ => zero_le_one) x,
      indicator_le_indicator_of_subset (Iic_subset_Iic.2 hu2) (fun _ => zero_le_one) x⟩
  have hw : 0 ≤ w := (abs_nonneg _).trans hs
  have i1 := congrFun (indicator_Iic_sub_indicator_Iic (show t - w ≤ t + w by linarith)) x
  simp only [Pi.sub_apply] at i1
  rw [← i1]
  exact abs_sub_le_of_mem_Icc' (hI s (by linarith) (by linarith)) (hI t (by linarith) (by linarith))

/-- The zero function has `L₂` bracketing number at most `1`. -/
theorem l2BracketingNumber_singleton_zero_le (P : Measure ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    l2BracketingNumber P ε {(0 : ℝ → ℝ)} ≤ ((1 : ℕ) : ℕ∞) := by
  unfold l2BracketingNumber bracketingNumber
  refine iInf₂_le_of_le 1 ⟨fun _ => (0, 0), fun _ => ⟨⟨measurable_const, measurable_const,
    MemLp.zero, MemLp.zero⟩, le_rfl, ?_⟩, fun f hf => ⟨0, ?_, ?_⟩⟩ le_rfl
  · simp [l2BracketSize, hε]
  · rw [mem_singleton_iff.1 hf]
  · rw [mem_singleton_iff.1 hf]

/-- Bracketing numbers of `{1_{(−∞, s]} − 1_{(−∞, t]} : s ∈ [a, b]}`:
`N_[](η) ≤ ⌊8V/η²⌋ + 1` when `P(a, b] ≤ V`. -/
theorem l2BracketingNumber_halfLine_sub_le (P : Measure ℝ) [IsFiniteMeasure P] (t : ℝ) {a b : ℝ}
    (hab : a ≤ b) {V : ℝ} (hV : P.real (Ioc a b) ≤ V) {η : ℝ} (hη : 0 < η) {S : Set (ℝ → ℝ)}
    (hS : S ⊆ (fun s => halfLine s - halfLine t) '' Icc a b) :
    l2BracketingNumber P (ENNReal.ofReal η) S ≤ ((⌊8 * V / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hsplit : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hV' : P.real (Ioc (a + 0) (b + 0)) ≤ V := by simpa using hV
  rw [hsplit, ← mul_one (⌊8 * V / η ^ 2⌋₊ + 1)]
  refine l2BracketingNumber_le_mul_of_forall_eq_sub P (B := {0}) (measurable_halfLine t)
    (memLp_indicator_one P measurableSet_Iic) (fun s hs => ?_)
    ((l2BracketingNumber_Iic_family_le P hab 0 hη2).trans
      (Nat.cast_le.2 (Nat.add_le_add_right (floor_two_mul_div_half_sq_le hη hV') 1)))
    (l2BracketingNumber_singleton_zero_le P (ENNReal.ofReal_pos.2 hη2))
  obtain ⟨s, hs', rfl⟩ := hS hs
  refine ⟨_, ⟨⟨s, hs'⟩, rfl⟩, 0, rfl, ?_⟩
  simp [halfLine]

end HalfLine

/-! ### The localized classes -/

section Localized

theorem localCritClass_halfLine_eq (t : ℝ) (K : Set ℝ) (n : ℕ) (h : K) :
    localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
        (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n h =
      fun z => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * h) z - halfLine t z) := by
  funext z
  simp only [localCritClass, indicator_univ, smul_eq_mul]
  ring

/-- **Covariances of the localized half-line classes** (Example 3.2.14, p. 404: the limit
`√f(t) Z(h)`): the covariance of `n^{1/6}(1_{(−∞, t+s n^{−1/3}]} − 1_{(−∞, t]})` and
`n^{1/6}(1_{(−∞, t+u n^{−1/3}]} − 1_{(−∞, t]})` converges to `p(t)(s ∧ u − s ∧ 0 − 0 ∧ u)`, given
continuity of `p` at `t`. -/
theorem tendsto_cov_localCritClass_halfLine (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t : ℝ}
    (hc : ContinuousAt p t) (K : Set ℝ) (s u : K) :
    Tendsto (fun n => ∫ z,
      (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n s z -
        ∫ z', localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n s z' ∂P) *
      (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n u z -
        ∫ z', localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n u z' ∂P) ∂P)
      atTop (𝓝 (twoSidedBrownianCov (p t) s u)) := by
  simp only [localCritClass_halfLine_eq]
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hΦ := hasDerivAt_densityPrimitive hpm hpi hc
  set Φ := densityPrimitive p with hΦdef
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  set κ : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 with hκdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  have T : ∀ a b : ℝ, Tendsto (fun n => rr n * |Φ (t + (rr n)⁻¹ * a) - Φ (t + (rr n)⁻¹ * b)|)
      atTop (𝓝 (p t * |a - b|)) := by
    intro a b
    have h := ((tendsto_mul_sub_of_hasDerivAt hΦ hrr a).sub
      (tendsto_mul_sub_of_hasDerivAt hΦ hrr b)).abs
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp0 t)] at h
    refine h.congr' ((hrr.eventually_ge_atTop 0).mono fun n hn => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    ring_nf
  have hmean : ∀ a : ℝ, Tendsto (fun n => κ n * (Φ (t + (rr n)⁻¹ * a) - Φ t)) atTop (𝓝 0) := by
    intro a
    have h := tendsto_scale_div_rate.mul (tendsto_mul_sub_of_hasDerivAt hΦ hrr a)
    rw [zero_mul] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hr0 : rr n ≠ 0 := (rpow_one_third_pos hn).ne'
    simp only [hκdef, hrrdef] at hr0 ⊢
    field_simp
  have hD2 : ∀ (n : ℕ) (a : ℝ), MemLp (fun z => κ n *
      (halfLine (t + (rr n)⁻¹ * a) z - halfLine t z)) 2 P := fun n a =>
    memLp_of_abs_le P (measurable_const.mul ((measurable_halfLine _).sub
      (measurable_halfLine _))) (C := |κ n| * 2) fun z => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [abs_halfLine_le_one (t + (rr n)⁻¹ * a) z, abs_halfLine_le_one t z]
  have hint : ∀ (n : ℕ) (a : ℝ), ∫ z, κ n * (halfLine (t + (rr n)⁻¹ * a) z - halfLine t z) ∂P =
      κ n * (Φ (t + (rr n)⁻¹ * a) - Φ t) := fun n a => by
    rw [integral_const_mul, integral_sub (integrable_halfLine P _) (integrable_halfLine P _),
      integral_halfLine_sub hpm hp0 hP]
  have hsq : ∀ (n : ℕ) (a b : ℝ), 0 < n → ∫ z, (κ n *
      (halfLine (t + (rr n)⁻¹ * a) z - halfLine t z) - κ n *
      (halfLine (t + (rr n)⁻¹ * b) z - halfLine t z)) ^ 2 ∂P =
      rr n * |Φ (t + (rr n)⁻¹ * a) - Φ (t + (rr n)⁻¹ * b)| := by
    intro n a b hn0
    have e : ∀ z, (κ n * (halfLine (t + (rr n)⁻¹ * a) z - halfLine t z) -
        κ n * (halfLine (t + (rr n)⁻¹ * b) z - halfLine t z)) ^ 2 =
        κ n ^ 2 * (halfLine (t + (rr n)⁻¹ * a) z - halfLine (t + (rr n)⁻¹ * b) z) ^ 2 :=
      fun z => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_halfLine_sub hpm hp0 hP, hκdef,
      inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)]
  have hsq0 : ∀ (n : ℕ) (a : ℝ), 0 < n → ∫ z, (κ n *
      (halfLine (t + (rr n)⁻¹ * a) z - halfLine t z)) ^ 2 ∂P =
      rr n * |Φ (t + (rr n)⁻¹ * a) - Φ (t + (rr n)⁻¹ * 0)| := by
    intro n a hn0
    rw [← hsq n a 0 hn0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_zero, add_zero, sub_self, sub_zero]
  have hlim := ((T s 0).add (T u 0)).sub (T s u)
  have hlimit : p t * |(s : ℝ) - 0| + p t * |(u : ℝ) - 0| - p t * |(s : ℝ) - u| =
      2 * twoSidedBrownianCov (p t) s u := by
    rw [twoSidedBrownianCov_eq_abs, sub_zero, sub_zero]; ring
  rw [hlimit] at hlim
  have hfin := (hlim.const_mul (1 / 2)).sub ((hmean s).mul (hmean u))
  rw [mul_zero, sub_zero, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  change _ = cov[fun z => κ n * (halfLine (t + (rr n)⁻¹ * s) z - halfLine t z),
    fun z => κ n * (halfLine (t + (rr n)⁻¹ * u) z - halfLine t z); P]
  rw [covariance_eq_sub (hD2 n s) (hD2 n u)]
  simp only [Pi.mul_apply]
  rw [integral_mul_eq_half (hD2 n s) (hD2 n u), hsq0 n s hn0, hsq0 n u hn0, hsq n s u hn0,
    hint, hint]

/-- **The hypotheses of Theorem 2.11.25 for the localized half-line classes** (Example 3.2.14,
p. 404: "By Theorem 2.11.24 or 2.11.25, this sequence of processes converges"): for `P` with a
density `p` continuous at `t` and every compact `K`, the classes
`{n^{1/6}(1_{(−∞, t+h n^{−1/3}]} − 1_{(−∞, t]}) : h ∈ K}` satisfy `ChangingClassBracketing`. -/
theorem changingClassBracketing_localCritClass_halfLine (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t : ℝ}
    (hc : ContinuousAt p t) {K : Set ℝ} (hK : IsCompact K) :
    ChangingClassBracketing P (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨C, w0, hC, hw0, hL⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hc
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  set κ : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 with hκdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  have hwn : ∀ᶠ n in atTop, (rr n)⁻¹ * R ≤ w0 := by
    have h := (tendsto_inv_atTop_zero.comp hrr).mul_const R
    rw [zero_mul] at h
    exact (h.eventually (ge_mem_nhds hw0)).mono fun n hn => hn
  have hθK : ∀ n (h : K), |(rr n)⁻¹ * (h : ℝ)| ≤ (rr n)⁻¹ * R := fun n h => by
    have hr0 : 0 ≤ (rr n)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hR h h.2) hr0
  refine ⟨fun n s => ?_, ?_, fun δ _ _ hδ0 => ?_, fun δ _ _ hδ0 => ?_⟩
  · rw [localCritClass_halfLine_eq]
    exact measurable_const.mul ((measurable_halfLine _).sub (measurable_halfLine _))
  · refine ⟨fun n z => κ n * (Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator 1 z,
      fun n => measurable_const.mul (measurable_indicator_one measurableSet_Ioc),
      fun n s z => ?_,
      fun n => memLp_of_abs_le P (measurable_const.mul (measurable_indicator_one measurableSet_Ioc))
        (C := κ n * 1) fun z => ?_, fun η hη => ?_⟩
    · rw [localCritClass_halfLine_eq, abs_mul, abs_of_nonneg (scale_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (abs_halfLine_sub_le (by rw [add_sub_cancel_left]; exact hθK n s) z) (scale_nonneg n)
    · rw [abs_mul, abs_of_nonneg (scale_nonneg n), abs_of_nonneg (indicator_one_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (indicator_one_le_one _ _) (scale_nonneg n)
    · have hsmall := tendsto_scale_div_sqrt.eventually (gt_mem_nhds hη)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
      have hκη : κ n * 1 ≤ η * √(n : ℝ) := by
        have := (div_lt_iff₀ hs).1 hn
        simp only [hκdef] at this ⊢
        linarith
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      refine indicator_of_notMem (fun hz => ?_) _
      have h1 : κ n * (Ioc (t - (rr n)⁻¹ * R) (t + (rr n)⁻¹ * R)).indicator 1 z ≤ κ n * 1 :=
        mul_le_mul_of_nonneg_left (indicator_one_le_one _ _) (scale_nonneg n)
      exact absurd (hz.trans_le h1) (not_lt.2 hκη)
  · have hlim : Tendsto (fun n => ENNReal.ofReal (C * δ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (NNReal.tendsto_coe.2 hδ0).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hwn, eventually_gt_atTop 0] with n hn hn0
    refine iSup_le fun s => iSup_le fun u => iSup_le fun hsu => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpos : 0 < rr n := rpow_one_third_pos hn0
    have hs := hθK n s
    have hu := hθK n u
    rw [localCritClass_halfLine_eq, localCritClass_halfLine_eq]
    simp only
    have e : ∀ z, ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
          (halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) z - halfLine t z) -
        (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
          (halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * u) z - halfLine t z)) ^ 2 =
        ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ^ 2 *
          (halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) z -
            halfLine (t + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * u) z) ^ 2 := fun z => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_halfLine_sub hpm hp0 hP,
      inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)]
    have e1 := hL (t + (rr n)⁻¹ * u) (t + (rr n)⁻¹ * s)
      (by rw [add_sub_cancel_left]; linarith) (by rw [add_sub_cancel_left]; linarith)
    have ed : |t + (rr n)⁻¹ * (s : ℝ) - (t + (rr n)⁻¹ * u)| = (rr n)⁻¹ * |(s : ℝ) - u| := by
      rw [show t + (rr n)⁻¹ * (s : ℝ) - (t + (rr n)⁻¹ * u) = (rr n)⁻¹ * ((s : ℝ) - u) by ring,
        abs_mul, abs_of_pos (inv_pos.2 hrpos)]
    rw [ed] at e1
    have hdist : |(s : ℝ) - u| < δ n := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]; exact hsu
    calc rr n * |densityPrimitive p (t + (rr n)⁻¹ * s) - densityPrimitive p (t + (rr n)⁻¹ * u)|
        ≤ rr n * (C * ((rr n)⁻¹ * |(s : ℝ) - u|)) := mul_le_mul_of_nonneg_left e1 hrpos.le
      _ = C * |(s : ℝ) - u| := by field_simp
      _ ≤ C * δ n := by gcongr
  · set g : ℝ → ℝ≥0∞ := fun ε =>
      entropyIntegrand ((((⌊16 * C * R / ε ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) with hgdef
    have hgfin : ∫⁻ ε in Ioc (0 : ℝ) 1, g ε ≠ ⊤ :=
      lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by positivity) fun _ _ _ => le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_setLIntegral_Ioc_of_tendsto_nnreal hgfin hδ0)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hwn, eventually_gt_atTop 0] with n hn hn0
    unfold l2BracketingIntegral bracketingIntegral
    refine setLIntegral_mono' measurableSet_Ioc fun ε hε => entropyIntegrand_mono ?_
    have hrpos : 0 < rr n := rpow_one_third_pos hn0
    have hκpos : 0 < κ n := by
      simp only [hκdef]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn0))) (pow_pos hrpos 2)
    have hκ2 : κ n ^ 2 = rr n := inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)
    set w := (rr n)⁻¹ * R with hwdef
    have hw : 0 ≤ w := by positivity
    have hsub : range (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
        (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => t) halfLine K n) ⊆
        (fun f => κ n • f) '' ((fun s => halfLine s - halfLine t) '' Icc (t - w) (t + w)) := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (hθK n h)
      refine ⟨_, ⟨t + (rr n)⁻¹ * h, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [localCritClass_halfLine_eq]
      funext z
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hκdef, hrrdef]
    have hV : P.real (Ioc (t - w) (t + w)) ≤ 2 * C * w := by
      have h := (measureReal_window_le (θ0 := t) (γ := 0) hpm hp0 hP
        (fun a b ha hb => hL a b (by simpa using ha) (by simpa using hb)) hw hn).1
      simpa using h
    have hεκ : 0 < ε / κ n := div_pos hε.1 hκpos
    have hbr := l2BracketingNumber_halfLine_sub_le P t (show t - w ≤ t + w by linarith) hV hεκ
      subset_rfl
    have harg : 8 * (2 * C * w) / (ε / κ n) ^ 2 = 16 * C * R / ε ^ 2 := by
      rw [div_pow, hκ2, hwdef]
      field_simp
      ring
    rw [harg] at hbr
    refine (bracketingNumber_mono_set hsub).trans ((l2BracketingNumber_smul_image_le P hκpos
      (ε' := ENNReal.ofReal (ε / κ n)) ?_ _).trans (hbr.trans ?_))
    · rw [← ENNReal.ofReal_mul hκpos.le, mul_div_cancel₀ _ hκpos.ne']
    · exact Nat.cast_le.2 (Nat.le_self_pow two_ne_zero _)

end Localized

/-! ### The switching argmax of Example 3.2.14 -/

section Switching

omit [IsProbabilityMeasure P] in
/-- A nonnegative density with negative derivative at `t` is positive at `t`. -/
theorem pos_of_hasDerivAt_neg (hp0 : ∀ x, 0 ≤ p x) {t d : ℝ} (hd : HasDerivAt p d t)
    (hd0 : d < 0) : 0 < p t := by
  rcases (hp0 t).eq_or_lt with h | h
  · have hmin : IsLocalMin p t := Eventually.of_forall fun y => by rw [← h]; exact hp0 y
    exact absurd (hmin.hasDerivAt_eq_zero hd) hd0.ne
  · exact h

/-- **Example 3.2.14, the switching argmax** (monotone densities; van der Vaart and Wellner
(2023), pp. 403–405), with the convergence of the localized processes derived. Let `X₁, X₂, …` be
i.i.d. with a Lebesgue density `p` differentiable at `t` with `p′(t) = d < 0`, fix `x ∈ ℝ`, and let
`ŝₙ` nearly maximize `s ↦ 𝔽ₙ(s) − (p(t) + x n^{−1/3}) s` over a neighbourhood `Θ` of `t` up to
`o_P(n^{−2/3})` (the book: `ŝₙ(p(t) + x n^{−1/3})`, the argmax over `s ≥ 0`). If
`ĥₙ = n^{1/3}(ŝₙ − t)` is tight, then `ĥₙ ⇝ ĥ`, a measurable point of maximum, almost surely,
of `h ↦ G(h) + ½ d h² − x h` (a.s. unique by Proposition A.2.25, not stated here), where `G` is a
two-sided Brownian motion with variance parameter `p(t)` (the book's `√f(t) Z(h)`).

**Derived here**: the convergence of `h ↦ n^{2/3}(ℙₙ − P)(1_{[0, t+hn^{−1/3}]} − 1_{[0,t]})` in
`ℓ^∞(K)` for every compact `K` (the book: "By Theorem 2.11.24 or 2.11.25"), through
Theorem 2.11.25 (`changingClassBracketing_localCritClass_halfLine`,
`tendsto_cov_localCritClass_halfLine`), the uniform convergence of the drift
`n^{2/3}(F(t + hn^{−1/3}) − F(t) − p(t)hn^{−1/3}) − xh → ½ d h² − x h` on compacta (from the
second-order expansion `abs_densityPrimitive_sub_le`), the Gaussian limit and its maximizer
(`exists_twoSidedBrownianMotion`,
`ArgmaxMaximizer.exists_weakConv_localCrit_argmax_add_drift_of_gaussian`;
`p(t) > 0` follows from `d < 0`).

**Not formalized**: the tightness of `ĥₙ` (the book derives it on p. 405 from Theorem 3.2.5 and
the concavity of `F`; here it is the hypothesis `htight`). The switching relation
`f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (the book cites Lemma 4.1 of van der Laan and van der Vaart (2006)) and
the Grenander estimator are in `EmpiricalProcess.Statistics.ArgmaxGrenander`, Problem 3.2.5 in
`EmpiricalProcess.Statistics.ArgmaxChernoffLaw`. Only differentiability of `p` at `t` is used
(the book: `f` decreasing on `[0, ∞)` and differentiable at `t`). The tightness is derived for
maximization over a small window `[t − δ, t + δ]` in
`EmpiricalProcess.Statistics.ArgmaxMonotoneDensityRate`
(`exists_pos_forall_weakConv_switchingArgmax_Icc`, with a non-vacuity example); for a general
neighbourhood it remains a hypothesis; for the book's `s ≥ 0` (and any neighbourhood inside an
interval on which `p` is nonincreasing) it is derived in
`EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal`
(`weakConv_switchingArgmax_of_antitoneOn_Ici`). -/
theorem weakConv_switchingArgmax (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t d : ℝ}
    (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ) {Θ : Set ℝ} (hΘ : Θ ∈ 𝓝 t)
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t) ∉ K}) atTop ≤ ENNReal.ofReal ε) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (p t)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * d * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * d * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hpt := pos_of_hasDerivAt_neg hp0 hd hd0
  obtain ⟨Ω', _, P', B, hP', hBm, hBc, -, -, hB⟩ := exists_twoSidedBrownianMotion (p t) (hp0 t)
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  set b : ℕ → ℝ := fun n => p t + x / (n : ℝ) ^ (1 / 3 : ℝ) with hbdef
  set M : ∀ n, (Fin n → ℝ) → ℝ → ℝ := fun n y s =>
    (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - b n * s with hMdef
  set Mbar : ℕ → ℝ → ℝ := fun n s => ∫ z, halfLine s z ∂P - b n * s with hMbardef
  set q : ℝ → ℝ := fun h => 1 / 2 * d * h ^ 2 - x * h with hqdef
  have hqc : Continuous q := by
    simp only [hqdef]; fun_prop
  obtain ⟨δΘ, hδΘ, hballΘ⟩ := Metric.mem_nhds_iff.1 hΘ
  -- eventually the localized parameters stay in `Θ`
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
  -- the restrictions of the localized criterion
  have hbdd : ∀ (K : Set ℝ) (n : ℕ) (y : Fin n → ℝ) (Θ' : Set ℝ) (f : ℝ → ℝ),
      (∀ s, |f s| ≤ 2) → BddAbove (range fun h : K =>
        ‖ArgmaxLimits.localCrit Θ' (rr n ^ 2) (rr n) t f h‖) := by
    intro K n y Θ' f hf
    refine ⟨|rr n ^ 2| * (2 * 2), ?_⟩
    rintro _ ⟨h, rfl⟩
    simp only [Real.norm_eq_abs, ArgmaxLimits.localCrit]
    by_cases hm : t + (rr n)⁻¹ • (h : ℝ) ∈ Θ'
    · rw [indicator_of_mem hm, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [hf (t + (rr n)⁻¹ • (h : ℝ)), hf t]
    · rw [indicator_of_notMem hm, abs_zero]; positivity
  have hdiff : ∀ (n : ℕ) (y : Fin n → ℝ) (s : ℝ), |(M n y - Mbar n) s| ≤ 2 := by
    intro n y s
    simp only [hMdef, hMbardef, Pi.sub_apply]
    have h1 : |(n : ℝ)⁻¹ * ∑ i, halfLine s (y i)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) from
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ => indicator_one_nonneg _ _))]
      have hs : ∑ i, halfLine s (y i) ≤ n := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun i => halfLine s (y i)) 1
          (fun i _ => indicator_one_le_one (Iic s) (y i))
        simpa using this
      calc (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) ≤ (n : ℝ)⁻¹ * n :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')
    have h2 : |∫ z, halfLine s z ∂P| ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_halfLine_le_one s z)
      simpa using h
    rw [show (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - b n * s - (∫ z, halfLine s z ∂P - b n * s) =
      (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - ∫ z, halfLine s z ∂P by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hdiff' : ∀ (n : ℕ) (y : Fin n → ℝ) (s : ℝ),
      |((fun θ => (n : ℝ)⁻¹ * ∑ i, halfLine θ (y i)) - fun θ => ∫ z, halfLine θ z ∂P) s| ≤ 2 := by
    intro n y s
    have := hdiff n y s
    simp only [hMdef, hMbardef, Pi.sub_apply] at this ⊢
    rwa [show (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - b n * s - (∫ z, halfLine s z ∂P - b n * s) =
      (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - ∫ z, halfLine s z ∂P by ring] at this
  set GK : ∀ K : Set ℝ, ∀ n, (Fin n → ℝ) → LInf K := fun K n y => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (M n y - Mbar n) h with hGKdef
  have hGK : ∀ K : Set ℝ, IsCompact K → ∀ n y (h : K), GK K n y h =
      ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (M n y - Mbar n) h := fun K _ n y h =>
    CubeRoot.toLInf_apply (hbdd K n y Θ _ (hdiff n y)) h
  set GKu : ∀ K : Set ℝ, ∀ n, (Fin n → ℝ) → LInf K := fun K n y => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit univ (rr n ^ 2) (rr n) t
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, halfLine θ (y i)) - fun θ => ∫ z, halfLine θ z ∂P) h
    with hGKudef
  have hGKu : ∀ K : Set ℝ, ∀ n y (h : K), GKu K n y h = ArgmaxLimits.localCrit univ (rr n ^ 2)
      (rr n) t ((fun θ => (n : ℝ)⁻¹ * ∑ i, halfLine θ (y i)) - fun θ => ∫ z, halfLine θ z ∂P) h :=
    fun K n y h => CubeRoot.toLInf_apply (hbdd K n y univ _ (hdiff' n y)) h
  -- the Brownian limit
  set G : Ω' → ℝ → ℝ := fun ω s => B s ω with hGdef
  have hGc : ∀ ω, Continuous fun s => B s ω := hBc
  set GK' : ∀ K : Set ℝ, Ω' → LInf K := fun K ω => restrictLInf (hGc ω) K with hGK'def
  have hconv : ∀ K, IsCompact K → WeakConv (fun n => Measure.pi fun _ : Fin n => P) (GK K)
      atTop (P'.map (GK' K)) := by
    intro K hK
    have hu := weakConv_localCrit_of_changingClassBracketing P (Θ := univ)
      (a := fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) (r := fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ))
      (θc := fun _ => t) (m := halfLine) (fun θ _ => integrable_halfLine P θ) hK
      (changingClassBracketing_localCritClass_halfLine hpm hp0 hP hd.continuousAt hK)
      (Kc := fun s u => twoSidedBrownianCov (p t) s u)
      (tendsto_cov_localCritClass_halfLine hpm hp0 hP hd.continuousAt K) (GK := GKu K)
      (hGKu K) (measurable_restrictLInf_path hBm hBc hK).aemeasurable
      (exists_isCompact_le_map_restrictLInf_path hBm hBc hK)
      (fun k c => map_coordVec_map_restrictLInf_path hB hBm hBc hK c)
    obtain ⟨R, -, hR⟩ := hbddK K hK
    intro g
    refine (hu g).congr' ?_
    filter_upwards [hin R] with n hn
    congr 1
    funext y
    congr 1
    simp only [hGKdef, hGKudef]
    congr 1
    funext h
    have hm := hn h (hR h h.2)
    simp only [ArgmaxLimits.localCrit, smul_eq_mul, indicator_of_mem (mem_univ _),
      indicator_of_mem hm, hMdef, hMbardef, Pi.sub_apply]
    ring
  -- the drift
  have hq : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ K,
      |ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (Mbar n) h - q h| ≤ ε := by
    intro K hK ε hε
    obtain ⟨R, hR0, hR⟩ := hbddK K hK
    obtain ⟨δ, hδ, hexp⟩ := abs_densityPrimitive_sub_le hpi hd (ε := ε / R ^ 2) (by positivity)
    have h1 := (tendsto_inv_atTop_zero.comp hrr).mul_const R
    rw [zero_mul] at h1
    filter_upwards [hin R, h1.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0]
      with n hn hsmall hn0
    intro h hh
    have hm := hn h (hR h hh)
    have hr : 0 < rr n := rpow_one_third_pos hn0
    have hu : |(rr n)⁻¹ * h| < δ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
      calc (rr n)⁻¹ * |h| ≤ (rr n)⁻¹ * R := mul_le_mul_of_nonneg_left (hR h hh)
            (inv_nonneg.2 hr.le)
        _ < δ := hsmall
    have e := hexp ((rr n)⁻¹ * h) hu
    have key : ArgmaxLimits.localCrit Θ (rr n ^ 2) (rr n) t (Mbar n) h - q h =
        rr n ^ 2 * (densityPrimitive p (t + (rr n)⁻¹ * h) - densityPrimitive p t -
          p t * ((rr n)⁻¹ * h) - d / 2 * ((rr n)⁻¹ * h) ^ 2) := by
      simp only [ArgmaxLimits.localCrit, smul_eq_mul, indicator_of_mem hm, hMbardef, hqdef,
        hbdef]
      have hI := integral_halfLine_sub hpm hp0 hP (t + (rr n)⁻¹ * h) t
      have hr0 : rr n ≠ 0 := hr.ne'
      rw [show ∫ z, halfLine (t + (rr n)⁻¹ * h) z ∂P - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) *
          (t + (rr n)⁻¹ * h) - (∫ z, halfLine t z ∂P - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * t) =
          (∫ z, halfLine (t + (rr n)⁻¹ * h) z ∂P - ∫ z, halfLine t z ∂P) -
            (p t + x / rr n) * ((rr n)⁻¹ * h) by simp only [hrrdef]; ring, hI]
      field_simp
      ring
    rw [key, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hh2 : h ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) (hR h hh) 2
    calc rr n ^ 2 * |densityPrimitive p (t + (rr n)⁻¹ * h) - densityPrimitive p t -
          p t * ((rr n)⁻¹ * h) - d / 2 * ((rr n)⁻¹ * h) ^ 2|
        ≤ rr n ^ 2 * (ε / R ^ 2 * ((rr n)⁻¹ * h) ^ 2) :=
          mul_le_mul_of_nonneg_left e (sq_nonneg _)
      _ = ε / R ^ 2 * h ^ 2 := by field_simp
      _ ≤ ε / R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = ε := by field_simp
  have hq'b : ∀ K : Set ℝ, IsCompact K → BddAbove (range fun h : K => ‖q h‖) := by
    intro K hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hqc.continuousOn
    exact ⟨C, by rintro _ ⟨h, rfl⟩; exact hC h h.2⟩
  have hGvar : ∀ g h : ℝ, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0 := by
    intro g h hgh
    change Var[B g - B h; P'] ≠ 0
    rw [hB.variance_sub, twoSidedBrownianCov_incr]
    exact mul_ne_zero hpt.ne' (abs_ne_zero.2 (sub_ne_zero.2 hgh))
  obtain ⟨hl, hlm, hmax, hw⟩ :=
    ArgmaxMaximizer.exists_weakConv_localCrit_argmax_add_drift_of_gaussian
      (Ω := fun n => Fin n → ℝ) (μ := fun n => Measure.pi fun _ : Fin n => P) (l := atTop)
      (Ω' := Ω') (P := P') (E := ℝ) (Θ := Θ) (θc := fun _ => t)
      (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (r := rr) (a := fun n => rr n ^ 2)
      ((hrr.eventually_gt_atTop 0).mono fun _ h => h.ne')
      ((hrr.eventually_gt_atTop 0).mono fun _ h => pow_pos h 2) (M := M) (Mbar := Mbar)
      (GK := GK) hGK (G := G) (GK' := GK')
      (fun K hK ω h => restrictLInf_apply (hGc ω) hK h)
      (fun K hK => (measurable_restrictLInf_path hBm hBc hK).aemeasurable) hconv (q := q)
      hq'b hq (θn := sn) hsnΘ hnear htight hB.isGaussianProcess
      (ae_of_all _ fun ω => (hBc ω).add hqc) hGvar
  exact ⟨Ω', inferInstance, P', G, hl, hP', hBc, hB, hlm, hmax, hw⟩

end Switching

end MonotoneDensity

end EmpiricalProcess
