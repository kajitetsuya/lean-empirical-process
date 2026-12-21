/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxWindowClasses

/-!
# Example 3.2.13: the integral mode estimator, with every step derived

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.13 (integral mode, pp. 402–403), through
Theorem 3.2.10 (pp. 400–401). For i.i.d. observations with a Lebesgue density `p`, the
estimator `θ̂ₙ` maximizes `θ ↦ ℙₙ 1_{[θ+α, θ+β]}` (the book: `α = −1`, `β = 1`); the theorem
`weakConv_windowEstimator` gives `n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_h {G(h) + ½(p′(θ₀+β) − p′(θ₀+α))h²}`
for a two-sided Brownian motion `G` with variance parameter `p(θ₀ + α) + p(θ₀ + β)`. No input
of the general argmax theorems remains a hypothesis: the convergence of the localized
criterion, the rate, the consistency, the drift and the limit maximizer are all derived.

## Main declarations

* `tendsto_cov_localCritClass_windowCrit`, `changingClassBracketing_localCritClass_windowCrit`:
  the hypotheses of Theorem 2.11.25 for the localized classes
  `n^{1/6}(m_{θ₀+h n^{−1/3}} − m_{θ₀})`, `h ∈ K` (p. 403: "the classes of functions `𝓜_δ`
  satisfy the conditions of the preceding theorem"), with the covariance of a two-sided Brownian
  motion in the limit.
* `outerLIntegral_empProcSup_windowCrit_le`: the modulus bound `E*‖𝔾ₙ‖_{𝓜_δ} ≲ √δ`
  (Theorem 2.14.16); `boundedOuterProb_rate_windowEstimator`: the rate
  `n^{1/3}|θ̂ₙ − θ₀| = O*_P(1)` (Corollary 3.2.6 with `φ(δ) = c√δ`).
* `tendsto_measure_exists_lt_abs_windowCrit`: `sup_θ |(ℙₙ − P)1_{[θ+α, θ+β]}| → 0` in outer
  probability for every law on `ℝ` (the book: "the classical Glivenko–Cantelli theorem");
  `tendsto_measure_windowEstimator`: consistency (Corollary 3.2.3).
* `weakConv_windowEstimator`: **Example 3.2.13**.
* `weakConv_windowArgmax_epanechnikov`: non-vacuity, for the Epanechnikov density
  `(3/4)(1 − x²)⁺`, the window `[θ − 1/2, θ + 1/2]` and exact maximizers (`windowArgmax`, whose
  existence is `exists_forall_mean_windowCrit_le`).

## Compared with the book

* The density need only be differentiable at the two ends `θ₀ + α`, `θ₀ + β` of the optimal
  window (the book: a differentiable density). The first-order condition
  `p(θ₀ + α) = p(θ₀ + β)` is derived from the maximality of `θ₀`.
* Near maximizers up to `o_P(n^{−2/3})` are allowed (the book: maximizers).
* The book's route to the convergence of the localized criterion is Theorem 3.2.10, which
  requires (3.2.8) or (3.2.9); the book notes that the classes are VC (the uniform entropy
  route). Here the bracketing route (Theorem 2.11.25) is used directly on the localized classes,
  with bracketing numbers from the monotonicity of half-line indicators.
* The well-separated maximum (p. 403) is stated in the form of Corollary 3.2.3: for every open
  `G ∋ θ₀` there is `δ > 0` with `P m_θ ≤ P m_{θ₀} − δ` off `G`.
* The book's limit "up to a scale factor, a two-sided Brownian motion" is the two-sided Brownian
  motion with variance parameter `p(θ₀ + α) + p(θ₀ + β)` of
  `exists_twoSidedBrownianMotion_limit`. Under the hypotheses the variance parameter is
  positive (`MonotoneDensity.pos_add_of_hasDerivAt_sub_neg`: a nonnegative density vanishing at
  both ends would have zero derivatives there, contradicting `p′(θ₀ + β) − p′(θ₀ + α) < 0`).

## Not formalized

* The law of `argmax_h (Z(h) − h²)` (Problem 3.2.5).
-/

namespace EmpiricalProcess

namespace WindowEstimator

open MeasureTheory Set Filter Topology ProbabilityTheory IntervalIndicators
open scoped ENNReal NNReal

/-! ### Scales and elementary facts -/

section Scales

theorem inv_sqrt_mul_rpow_sq_eq {x : ℝ} (hx : 0 < x) :
    (√x)⁻¹ * (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le,
    ← Real.rpow_add hx]
  norm_num

theorem inv_sqrt_mul_rpow_sq_sq {x : ℝ} (hx : 0 < x) :
    ((√x)⁻¹ * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 = x ^ (1 / 3 : ℝ) := by
  rw [inv_sqrt_mul_rpow_sq_eq hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

theorem tendsto_rpow_one_third : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem rpow_one_third_pos {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- `n^{1/6} / n^{1/3} → 0`. -/
theorem tendsto_scale_div_rate :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [inv_sqrt_mul_rpow_sq_eq hx, ← Real.rpow_sub hx]
  norm_num

/-- `n^{1/6} / √n → 0`. -/
theorem tendsto_scale_div_sqrt :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / √(n : ℝ))
      atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [inv_sqrt_mul_rpow_sq_eq hx, Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
  norm_num

theorem memLp_of_abs_le (P : Measure ℝ) [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ y, |f y| ≤ C) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y)

theorem integral_mul_eq_half {P : Measure ℝ} {g h : ℝ → ℝ} (hg : MemLp g 2 P)
    (hh : MemLp h 2 P) :
    ∫ z, g z * h z ∂P =
      1 / 2 * (∫ z, g z ^ 2 ∂P + ∫ z, h z ^ 2 ∂P - ∫ z, (g z - h z) ^ 2 ∂P) := by
  have e : ∀ z, (g z - h z) ^ 2 = (g z ^ 2 + h z ^ 2) - 2 * (g z * h z) := fun z => by ring
  simp_rw [e]
  rw [integral_sub (show Integrable (fun z => g z ^ 2 + h z ^ 2) P from
      hg.integrable_sq.add hh.integrable_sq)
    (show Integrable (fun z => 2 * (g z * h z)) P from (hg.integrable_mul hh).const_mul 2),
    integral_add hg.integrable_sq hh.integrable_sq, integral_const_mul]
  ring

theorem min_eq_half_add_sub_abs (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- The two-sided Brownian covariance as `v (|s| + |t| − |s − t|)/2`. -/
theorem twoSidedBrownianCov_eq_abs (v s t : ℝ) :
    twoSidedBrownianCov v s t = v / 2 * (|s| + |t| - |s - t|) := by
  rw [twoSidedBrownianCov, min_eq_half_add_sub_abs, min_eq_half_add_sub_abs s 0,
    min_eq_half_add_sub_abs 0 t, sub_zero, zero_sub, abs_neg]
  ring

end Scales

/-! ### The localized classes of Example 3.2.13 -/

section Localized

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The localized class `n^{1/6}(m_{θ₀+h n^{−1/3}} − m_{θ₀})` of the window criterion
(`localCritClass` with `aₙ = n^{2/3}`, `rₙ = n^{1/3}`, `Θ = ℝ`). -/
theorem localCritClass_windowCrit (α β θ0 : ℝ) (K : Set ℝ) (n : ℕ) (h : K) (z : ℝ) :
    localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
        (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n h z =
      (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * h) z - windowCrit α β θ0 z) := by
  simp only [localCritClass, indicator_univ, smul_eq_mul]
  ring

/-- `P(m_{θ₀+u} − m_{θ₀+w})² = |Φ(θ₀+β+u) − Φ(θ₀+β+w)| + |Φ(θ₀+α+u) − Φ(θ₀+α+w)|`. -/
theorem integral_sq_windowCrit_add_sub (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β : ℝ} (hαβ : α ≤ β)
    (θ0 : ℝ) {u w : ℝ} (huw : |u - w| ≤ β - α) :
    ∫ z, (windowCrit α β (θ0 + u) z - windowCrit α β (θ0 + w) z) ^ 2 ∂P =
      |densityPrimitive p (θ0 + β + u) - densityPrimitive p (θ0 + β + w)| +
        |densityPrimitive p (θ0 + α + u) - densityPrimitive p (θ0 + α + w)| := by
  rw [integral_sq_windowCrit_sub hpm hp0 hP hαβ (by rwa [show θ0 + u - (θ0 + w) = u - w by ring])]
  simp only [show ∀ a b : ℝ, θ0 + a + b = θ0 + b + a from fun a b => by ring]

/-- **Covariances of the localized window classes** (Example 3.2.13, p. 403: "variance function
`E(G(g) − G(h))² = (p(θ₀ − 1) + p(θ₀ + 1))|g − h|`"): the covariance of
`n^{1/6}(m_{θ₀+s n^{−1/3}} − m_{θ₀})` and `n^{1/6}(m_{θ₀+t n^{−1/3}} − m_{θ₀})` converges to
`v (s ∧ t − s ∧ 0 − 0 ∧ t)` with `v = p(θ₀ + α) + p(θ₀ + β)`, the covariance of a two-sided
Brownian motion with variance parameter `v`. Only continuity of `p` at `θ₀ + α`, `θ₀ + β` is
used. -/
theorem tendsto_cov_localCritClass_windowCrit (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 : ℝ} (hαβ : α < β)
    (hc1 : ContinuousAt p (θ0 + α)) (hc2 : ContinuousAt p (θ0 + β)) (K : Set ℝ) (s t : K) :
    Tendsto (fun n => ∫ z,
      (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n s z -
        ∫ z', localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n s z' ∂P) *
      (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n t z -
        ∫ z', localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
          (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n t z' ∂P) ∂P)
      atTop (𝓝 (twoSidedBrownianCov (p (θ0 + α) + p (θ0 + β)) s t)) := by
  simp only [localCritClass_windowCrit]
  set Φ := densityPrimitive p with hΦdef
  set rr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrrdef
  set κ : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 with hκdef
  have hrr : Tendsto rr atTop atTop := tendsto_rpow_one_third
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hΦ1 := hasDerivAt_densityPrimitive hpm hpi hc1
  have hΦ2 := hasDerivAt_densityPrimitive hpm hpi hc2
  -- the limit of `r |Φ(c + u/r) − Φ(c + w/r)|`
  have L : ∀ c : ℝ, HasDerivAt Φ (p c) c → ∀ u w : ℝ, Tendsto
      (fun n => rr n * |Φ (c + (rr n)⁻¹ * u) - Φ (c + (rr n)⁻¹ * w)|) atTop
      (𝓝 (p c * |u - w|)) := by
    intro c hc u w
    have h := ((tendsto_mul_sub_of_hasDerivAt hc hrr u).sub
      (tendsto_mul_sub_of_hasDerivAt hc hrr w)).abs
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp0 c)] at h
    refine h.congr' ((hrr.eventually_ge_atTop 0).mono fun n hn => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    ring_nf
  have T : ∀ u w : ℝ, Tendsto (fun n => rr n *
      (|Φ (θ0 + β + (rr n)⁻¹ * u) - Φ (θ0 + β + (rr n)⁻¹ * w)| +
        |Φ (θ0 + α + (rr n)⁻¹ * u) - Φ (θ0 + α + (rr n)⁻¹ * w)|)) atTop
      (𝓝 ((p (θ0 + α) + p (θ0 + β)) * |u - w|)) := by
    intro u w
    have h := (L _ hΦ2 u w).add (L _ hΦ1 u w)
    rw [← add_mul, add_comm (p (θ0 + β))] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  -- the means
  have hmean : ∀ u : ℝ, Tendsto (fun n => κ n *
      (windowMean p α β (θ0 + (rr n)⁻¹ * u) - windowMean p α β θ0)) atTop (𝓝 0) := by
    intro u
    have h := tendsto_scale_div_rate.mul ((tendsto_mul_sub_of_hasDerivAt hΦ2 hrr u).sub
      (tendsto_mul_sub_of_hasDerivAt hΦ1 hrr u))
    rw [zero_mul] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hr0 : rr n ≠ 0 := (rpow_one_third_pos hn).ne'
    simp only [windowMean, hκdef]
    rw [show θ0 + (rr n)⁻¹ * u + β = θ0 + β + (rr n)⁻¹ * u by ring,
      show θ0 + (rr n)⁻¹ * u + α = θ0 + α + (rr n)⁻¹ * u by ring]
    field_simp
    ring
  -- the integrals, eventually
  have hD2 : ∀ (n : ℕ) (u : ℝ), MemLp (fun z => κ n *
      (windowCrit α β (θ0 + (rr n)⁻¹ * u) z - windowCrit α β θ0 z)) 2 P := fun n u =>
    memLp_of_abs_le P (measurable_const.mul ((measurable_windowCrit _ _ _).sub
      (measurable_windowCrit _ _ _))) (C := |κ n| * 2) fun z => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [abs_windowCrit_le_one α β (θ0 + (rr n)⁻¹ * u) z, abs_windowCrit_le_one α β θ0 z]
  have hint : ∀ (n : ℕ) (u : ℝ), ∫ z, κ n *
      (windowCrit α β (θ0 + (rr n)⁻¹ * u) z - windowCrit α β θ0 z) ∂P =
      κ n * (windowMean p α β (θ0 + (rr n)⁻¹ * u) - windowMean p α β θ0) := fun n u => by
    rw [integral_const_mul, integral_sub (integrable_windowCrit P _ _ _)
      (integrable_windowCrit P _ _ _), integral_windowCrit hpm hp0 hP hαβ.le,
      integral_windowCrit hpm hp0 hP hαβ.le]
    rfl
  -- eventually the increments are small
  have hsmall : ∀ u w : ℝ, ∀ᶠ n in atTop, |(rr n)⁻¹ * u - (rr n)⁻¹ * w| ≤ β - α := by
    intro u w
    have h := ((tendsto_inv_atTop_zero.comp hrr).mul_const (u - w)).abs
    rw [zero_mul, abs_zero] at h
    exact (h.eventually (ge_mem_nhds (sub_pos.2 hαβ))).mono fun n hn => by
      simp only [Function.comp] at hn; rwa [← mul_sub]
  have hsq : ∀ u w : ℝ, ∀ᶠ n in atTop, ∫ z, (κ n *
      (windowCrit α β (θ0 + (rr n)⁻¹ * u) z - windowCrit α β θ0 z) - κ n *
      (windowCrit α β (θ0 + (rr n)⁻¹ * w) z - windowCrit α β θ0 z)) ^ 2 ∂P =
      rr n * (|Φ (θ0 + β + (rr n)⁻¹ * u) - Φ (θ0 + β + (rr n)⁻¹ * w)| +
        |Φ (θ0 + α + (rr n)⁻¹ * u) - Φ (θ0 + α + (rr n)⁻¹ * w)|) := by
    intro u w
    filter_upwards [hsmall u w, eventually_gt_atTop 0] with n hn hn0
    have e : ∀ z, (κ n * (windowCrit α β (θ0 + (rr n)⁻¹ * u) z - windowCrit α β θ0 z) -
        κ n * (windowCrit α β (θ0 + (rr n)⁻¹ * w) z - windowCrit α β θ0 z)) ^ 2 =
        κ n ^ 2 * (windowCrit α β (θ0 + (rr n)⁻¹ * u) z -
          windowCrit α β (θ0 + (rr n)⁻¹ * w) z) ^ 2 := fun z => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_windowCrit_add_sub hpm hp0 hP hαβ.le θ0 hn,
      hκdef, inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn0)]
  have hsq0 : ∀ u : ℝ, ∀ᶠ n in atTop, ∫ z, (κ n *
      (windowCrit α β (θ0 + (rr n)⁻¹ * u) z - windowCrit α β θ0 z)) ^ 2 ∂P =
      rr n * (|Φ (θ0 + β + (rr n)⁻¹ * u) - Φ (θ0 + β + (rr n)⁻¹ * 0)| +
        |Φ (θ0 + α + (rr n)⁻¹ * u) - Φ (θ0 + α + (rr n)⁻¹ * 0)|) := by
    intro u
    refine (hsq u 0).mono fun n hn => ?_
    rw [← hn]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_zero, add_zero, sub_self, sub_zero]
  -- assemble
  have hlim := ((T s 0).add (T t 0)).sub (T s t)
  have hlimit : (p (θ0 + α) + p (θ0 + β)) * |(s : ℝ) - 0| +
      (p (θ0 + α) + p (θ0 + β)) * |(t : ℝ) - 0| - (p (θ0 + α) + p (θ0 + β)) * |(s : ℝ) - t| =
      2 * twoSidedBrownianCov (p (θ0 + α) + p (θ0 + β)) s t := by
    rw [twoSidedBrownianCov_eq_abs, sub_zero, sub_zero]; ring
  rw [hlimit] at hlim
  have hfin := (hlim.const_mul (1 / 2)).sub ((hmean s).mul (hmean t))
  rw [mul_zero, sub_zero, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [hsq0 s, hsq0 t, hsq s t] with n h1 h2 h3
  change _ = cov[fun z => κ n * (windowCrit α β (θ0 + (rr n)⁻¹ * s) z - windowCrit α β θ0 z),
    fun z => κ n * (windowCrit α β (θ0 + (rr n)⁻¹ * t) z - windowCrit α β θ0 z); P]
  rw [covariance_eq_sub (hD2 n s) (hD2 n t)]
  simp only [Pi.mul_apply]
  rw [integral_mul_eq_half (hD2 n s) (hD2 n t), h1, h2, h3, hint, hint]

theorem localCritClass_windowCrit_eq (α β θ0 : ℝ) (K : Set ℝ) (n : ℕ) (h : K) :
    localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
        (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n h =
      fun z => (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * h) z - windowCrit α β θ0 z) :=
  funext (localCritClass_windowCrit α β θ0 K n h)

theorem scale_nonneg (n : ℕ) : 0 ≤ (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)

omit [IsProbabilityMeasure P] in
/-- `|Φ(b) − Φ(a)| ≤ C |b − a|` near a point of continuity of the density. -/
theorem exists_abs_densityPrimitive_sub_le (hpi : Integrable p volume) (hp0 : ∀ x, 0 ≤ p x)
    {c : ℝ} (hc : ContinuousAt p c) : ∃ C w0 : ℝ, 0 < C ∧ 0 < w0 ∧ ∀ a b, |a - c| ≤ w0 →
      |b - c| ≤ w0 → |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a| := by
  obtain ⟨C, w0, hC, hw0, h⟩ := exists_densityPrimitive_sub_le hpi hc
  refine ⟨C, w0, hC, hw0, fun a b ha hb => ?_⟩
  have hmono := monotone_densityPrimitive hpi hp0
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 (hmono hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    exact h a b (by linarith) hab (by linarith)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hab)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact h b a (by linarith) hab (by linarith)

/-- `n^{1/3} P(f_{n,s} − f_{n,t})²` for the localized window classes, by
`integral_sq_windowCrit_add_sub`. -/
theorem integral_sq_scaled_windowCrit_sub (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β : ℝ} (hαβ : α ≤ β)
    (θ0 : ℝ) {n : ℕ} (hn : 0 < n) {s t : ℝ}
    (hst : |((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s - ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t| ≤ β - α) :
    ∫ z, ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) z - windowCrit α β θ0 z) -
      (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t) z - windowCrit α β θ0 z)) ^ 2 ∂P =
      (n : ℝ) ^ (1 / 3 : ℝ) *
        (|densityPrimitive p (θ0 + β + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) -
            densityPrimitive p (θ0 + β + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t)| +
          |densityPrimitive p (θ0 + α + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) -
            densityPrimitive p (θ0 + α + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t)|) := by
  have e : ∀ z, ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) z - windowCrit α β θ0 z) -
      (√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t) z - windowCrit α β θ0 z)) ^ 2 =
      ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ^ 2 *
        (windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * s) z -
          windowCrit α β (θ0 + ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ * t) z) ^ 2 := fun z => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_sq_windowCrit_add_sub hpm hp0 hP hαβ θ0 hst,
    inv_sqrt_mul_rpow_sq_sq (by exact_mod_cast hn)]

/-- **The hypotheses of Theorem 2.11.25 for the localized window classes** (Example 3.2.13,
p. 403: "the classes of functions `𝓜_δ` satisfy the conditions of the preceding theorem"; the
book's route to the convergence of the localized criterion is Theorems 2.11.24/2.11.25, p. 400).
For `P` with a density `p` continuous at `θ₀ + α` and `θ₀ + β`, and every compact `K`, the
classes `{n^{1/6}(m_{θ₀+h n^{−1/3}} − m_{θ₀}) : h ∈ K}`, `m_θ = 1_{[θ+α, θ+β]}`, satisfy
`ChangingClassBracketing`: envelopes `n^{1/6}(1_{(θ₀+β−R/n^{1/3}, θ₀+β+R/n^{1/3}]} + 1_{[…)})`
(`R` a bound of `K`) with the Lindeberg condition (they are bounded by `2n^{1/6} = o(√n)`), the
`L₂` condition (`P(f_{n,s} − f_{n,t})² ≤ 2C|s − t|` eventually), and bracketing numbers
`N_[](ε) ≤ (⌊16CR/ε²⌋ + 1)²` uniformly in `n` (Example 2.11.16 for the half-lines). -/
theorem changingClassBracketing_localCritClass_windowCrit (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {α β θ0 : ℝ} (hαβ : α < β) (hc1 : ContinuousAt p (θ0 + α))
    (hc2 : ContinuousAt p (θ0 + β)) {K : Set ℝ} (hK : IsCompact K) :
    ChangingClassBracketing P (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨C1, w1, hC1, hw1, hL1⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hc1
  obtain ⟨C2, w2, hC2, hw2, hL2⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hc2
  set C := max C1 C2 with hCdef
  have hC : 0 < C := lt_max_of_lt_left hC1
  set w0 := min (min w1 w2) ((β - α) / 2) with hw0def
  have hw0 : 0 < w0 := lt_min (lt_min hw1 hw2) (by linarith)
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
  refine ⟨fun n t => ?_, ?_, fun δ _ _ hδ0 => ?_, fun δ _ _ hδ0 => ?_⟩
  · rw [localCritClass_windowCrit_eq]
    exact measurable_const.mul ((measurable_windowCrit _ _ _).sub (measurable_windowCrit _ _ _))
  · -- envelope and Lindeberg
    refine ⟨fun n z => κ n * windowEnvelope α β θ0 ((rr n)⁻¹ * R) z,
      fun n => measurable_const.mul (measurable_windowEnvelope _ _ _ _), fun n t z => ?_,
      fun n => memLp_of_abs_le P (measurable_const.mul (measurable_windowEnvelope _ _ _ _))
        (C := κ n * 2) fun z => ?_, fun η hη => ?_⟩
    · rw [localCritClass_windowCrit, abs_mul, abs_of_nonneg (scale_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (abs_windowCrit_sub_le_windowEnvelope hαβ.le
          (by rw [add_sub_cancel_left]; exact hθK n t) z) (scale_nonneg n)
    · rw [abs_mul, abs_of_nonneg (scale_nonneg n),
        abs_of_nonneg (windowEnvelope_nonneg _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (windowEnvelope_le_two _ _ _ _ _) (scale_nonneg n)
    · have hsmall := tendsto_scale_div_sqrt.eventually (gt_mem_nhds (half_pos hη))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
      have hκη : κ n * 2 ≤ η * √(n : ℝ) := by
        have := (div_lt_iff₀ hs).1 hn
        simp only [hκdef] at this ⊢
        linarith
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      refine indicator_of_notMem (fun hz => ?_) _
      have h1 : κ n * windowEnvelope α β θ0 ((rr n)⁻¹ * R) z ≤ κ n * 2 :=
        mul_le_mul_of_nonneg_left (windowEnvelope_le_two _ _ _ _ _) (scale_nonneg n)
      exact absurd (hz.trans_le h1) (not_lt.2 hκη)
  · -- the `L₂` condition
    have hlim : Tendsto (fun n => ENNReal.ofReal (2 * C * δ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (NNReal.tendsto_coe.2 hδ0).const_mul (2 * C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hwn, eventually_gt_atTop 0] with n hn hn0
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpos : 0 < rr n := rpow_one_third_pos hn0
    have hs := hθK n s
    have ht := hθK n t
    have hst' : |(rr n)⁻¹ * (s : ℝ) - (rr n)⁻¹ * t| ≤ β - α := by
      have := abs_sub (( rr n)⁻¹ * (s : ℝ)) ((rr n)⁻¹ * t)
      have hw0' : w0 ≤ (β - α) / 2 := min_le_right _ _
      linarith
    rw [localCritClass_windowCrit_eq, localCritClass_windowCrit_eq]
    simp only
    rw [integral_sq_scaled_windowCrit_sub hpm hp0 hP hαβ.le θ0 hn0 hst']
    have hw1' : (rr n)⁻¹ * R ≤ w1 := hn.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hw2' : (rr n)⁻¹ * R ≤ w2 := hn.trans ((min_le_left _ _).trans (min_le_right _ _))
    have e1 := hL2 (θ0 + β + (rr n)⁻¹ * t) (θ0 + β + (rr n)⁻¹ * s)
      (by rw [show θ0 + β + (rr n)⁻¹ * t - (θ0 + β) = (rr n)⁻¹ * t by ring]; linarith)
      (by rw [show θ0 + β + (rr n)⁻¹ * s - (θ0 + β) = (rr n)⁻¹ * s by ring]; linarith)
    have e2 := hL1 (θ0 + α + (rr n)⁻¹ * t) (θ0 + α + (rr n)⁻¹ * s)
      (by rw [show θ0 + α + (rr n)⁻¹ * t - (θ0 + α) = (rr n)⁻¹ * t by ring]; linarith)
      (by rw [show θ0 + α + (rr n)⁻¹ * s - (θ0 + α) = (rr n)⁻¹ * s by ring]; linarith)
    have ed : |θ0 + β + (rr n)⁻¹ * (s : ℝ) - (θ0 + β + (rr n)⁻¹ * t)| =
        (rr n)⁻¹ * |(s : ℝ) - t| := by
      rw [show θ0 + β + (rr n)⁻¹ * (s : ℝ) - (θ0 + β + (rr n)⁻¹ * t) =
        (rr n)⁻¹ * ((s : ℝ) - t) by ring, abs_mul, abs_of_pos (inv_pos.2 hrpos)]
    have ed' : |θ0 + α + (rr n)⁻¹ * (s : ℝ) - (θ0 + α + (rr n)⁻¹ * t)| =
        (rr n)⁻¹ * |(s : ℝ) - t| := by
      rw [show θ0 + α + (rr n)⁻¹ * (s : ℝ) - (θ0 + α + (rr n)⁻¹ * t) =
        (rr n)⁻¹ * ((s : ℝ) - t) by ring, abs_mul, abs_of_pos (inv_pos.2 hrpos)]
    rw [ed] at e1
    rw [ed'] at e2
    have hdist : |(s : ℝ) - t| < δ n := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]; exact hst
    have hC1' : C1 ≤ C := le_max_left _ _
    have hC2' : C2 ≤ C := le_max_right _ _
    have hab : 0 ≤ (rr n)⁻¹ * |(s : ℝ) - t| := by positivity
    calc rr n * (|densityPrimitive p (θ0 + β + (rr n)⁻¹ * s) -
            densityPrimitive p (θ0 + β + (rr n)⁻¹ * t)| +
          |densityPrimitive p (θ0 + α + (rr n)⁻¹ * s) -
            densityPrimitive p (θ0 + α + (rr n)⁻¹ * t)|)
        ≤ rr n * (C * ((rr n)⁻¹ * |(s : ℝ) - t|) + C * ((rr n)⁻¹ * |(s : ℝ) - t|)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hrpos.le
          · exact e1.trans (mul_le_mul_of_nonneg_right hC2' hab)
          · exact e2.trans (mul_le_mul_of_nonneg_right hC1' hab)
      _ = 2 * C * |(s : ℝ) - t| := by field_simp; ring
      _ ≤ 2 * C * δ n := by gcongr
  · -- the bracketing condition
    set g : ℝ → ℝ≥0∞ := fun ε =>
      entropyIntegrand ((((⌊16 * C * R / ε ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) with hgdef
    have hgfin : ∫⁻ ε in Ioc 0 1, g ε ≠ ⊤ :=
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
    have hw1' : w ≤ w1 := hn.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hw2' : w ≤ w2 := hn.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hsub : range (localCritClass univ (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
        (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ => θ0) (windowCrit α β) K n) ⊆
        (fun f => κ n • f) '' ((fun θ => windowCrit α β θ - windowCrit α β θ0) ''
          Icc (θ0 - w) (θ0 + w)) := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (hθK n h)
      refine ⟨_, ⟨θ0 + (rr n)⁻¹ * h, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [localCritClass_windowCrit_eq]
      funext z
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hκdef, hrrdef]
    have hV1 : P.real (Ioc (θ0 - w + β) (θ0 + w + β)) ≤ 2 * C * w := by
      rw [measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ioc
        (Filter.EventuallyEqSet.refl _ _)]
      have hb1 : |θ0 - w + β - (θ0 + β)| ≤ w2 := by
        rw [show θ0 - w + β - (θ0 + β) = -w by ring, abs_neg, abs_of_nonneg hw]
        exact hw2'
      have hb2 : |θ0 + w + β - (θ0 + β)| ≤ w2 := by
        rw [show θ0 + w + β - (θ0 + β) = w by ring, abs_of_nonneg hw]
        exact hw2'
      have := hL2 (θ0 - w + β) (θ0 + w + β) hb1 hb2
      rw [show θ0 + w + β - (θ0 - w + β) = 2 * w by ring,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * w by linarith)] at this
      have hC2' : C2 ≤ C := le_max_right _ _
      calc _ ≤ |densityPrimitive p (θ0 + w + β) - densityPrimitive p (θ0 - w + β)| :=
            le_abs_self _
        _ ≤ C2 * (2 * w) := this
        _ ≤ C * (2 * w) := mul_le_mul_of_nonneg_right hC2' (by linarith)
        _ = 2 * C * w := by ring
    have hV2 : P.real (Ico (θ0 - w + α) (θ0 + w + α)) ≤ 2 * C * w := by
      rw [measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ico
        Ico_ae_eq_Ioc]
      have hb1 : |θ0 - w + α - (θ0 + α)| ≤ w1 := by
        rw [show θ0 - w + α - (θ0 + α) = -w by ring, abs_neg, abs_of_nonneg hw]
        exact hw1'
      have hb2 : |θ0 + w + α - (θ0 + α)| ≤ w1 := by
        rw [show θ0 + w + α - (θ0 + α) = w by ring, abs_of_nonneg hw]
        exact hw1'
      have := hL1 (θ0 - w + α) (θ0 + w + α) hb1 hb2
      rw [show θ0 + w + α - (θ0 - w + α) = 2 * w by ring,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * w by linarith)] at this
      have hC1' : C1 ≤ C := le_max_left _ _
      calc _ ≤ |densityPrimitive p (θ0 + w + α) - densityPrimitive p (θ0 - w + α)| :=
            le_abs_self _
        _ ≤ C1 * (2 * w) := this
        _ ≤ C * (2 * w) := mul_le_mul_of_nonneg_right hC1' (by linarith)
        _ = 2 * C * w := by ring
    have hεκ : 0 < ε / κ n := div_pos hε.1 hκpos
    have hbr := l2BracketingNumber_windowCrit_sub_le P hαβ.le θ0 (show θ0 - w ≤ θ0 + w by linarith)
      hV1 hV2 hεκ subset_rfl
    have harg : 8 * (2 * C * w) / (ε / κ n) ^ 2 = 16 * C * R / ε ^ 2 := by
      rw [div_pow, hκ2, hwdef]
      field_simp
      ring
    rw [harg] at hbr
    refine (bracketingNumber_mono_set hsub).trans ((l2BracketingNumber_smul_image_le P hκpos
      (ε' := ENNReal.ofReal (ε / κ n)) ?_ _).trans hbr)
    rw [← ENNReal.ofReal_mul hκpos.le, mul_div_cancel₀ _ hκpos.ne']

omit [IsProbabilityMeasure P] in
/-- `P(θ₀ − w + γ, θ₀ + w + γ] ≤ 2Cw` and `P[θ₀ − w + γ, θ₀ + w + γ) ≤ 2Cw` from a local Lipschitz
bound of `Φ` at `θ₀ + γ`. -/
theorem measureReal_window_le [IsFiniteMeasure P] (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {θ0 γ C w0 : ℝ}
    (hL : ∀ a b, |a - (θ0 + γ)| ≤ w0 → |b - (θ0 + γ)| ≤ w0 →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a|) {w : ℝ} (hw : 0 ≤ w)
    (hww : w ≤ w0) :
    P.real (Ioc (θ0 - w + γ) (θ0 + w + γ)) ≤ 2 * C * w ∧
      P.real (Ico (θ0 - w + γ) (θ0 + w + γ)) ≤ 2 * C * w := by
  have hb1 : |θ0 - w + γ - (θ0 + γ)| ≤ w0 := by
    rw [show θ0 - w + γ - (θ0 + γ) = -w by ring, abs_neg, abs_of_nonneg hw]; exact hww
  have hb2 : |θ0 + w + γ - (θ0 + γ)| ≤ w0 := by
    rw [show θ0 + w + γ - (θ0 + γ) = w by ring, abs_of_nonneg hw]; exact hww
  have h := hL _ _ hb1 hb2
  rw [show θ0 + w + γ - (θ0 - w + γ) = 2 * w by ring,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * w by linarith)] at h
  have h' : densityPrimitive p (θ0 + w + γ) - densityPrimitive p (θ0 - w + γ) ≤ 2 * C * w := by
    linarith [le_abs_self (densityPrimitive p (θ0 + w + γ) - densityPrimitive p (θ0 - w + γ))]
  constructor
  · rw [measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ioc
      (Filter.EventuallyEqSet.refl _ _)]; exact h'
  · rw [measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ico
      Ico_ae_eq_Ioc]; exact h'

omit [IsProbabilityMeasure P] in
/-- `‖f‖_{P,2} ≤ √B` when `P f² ≤ B`. -/
theorem eLpNorm_two_le_of_integral_sq_le {f : ℝ → ℝ} (hf : MemLp f 2 P) {B : ℝ}
    (h : ∫ z, f z ^ 2 ∂P ≤ B) : eLpNorm f 2 P ≤ ENNReal.ofReal (√B) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt h

/-- **The modulus bound for Example 3.2.13** (p. 403: the classes `𝓜_δ` have envelopes with
`‖M_δ‖_{P,2} ≲ √δ` and bounded bracketing integrals, "the conditions of the theorem are
satisfied with `φ(δ) = c√δ`"; Theorem 2.14.16, p. 337, for the expectation): with the local
Lipschitz constant `C` of `Φ` at `θ₀ + α` and `θ₀ + β` valid on windows of radius `w₀`,
`E*‖𝔾ₙ‖_{𝓜_δ} ≤ 195 √(8C) B √δ` for `0 < δ ≤ w₀`, `n ≥ 1`, with
`B = ∫₀¹ √(1 + log (⌊2/u²⌋ + 1)²) du`. -/
theorem outerLIntegral_empProcSup_windowCrit_le (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 C w0 : ℝ}
    (hαβ : α ≤ β) (hC : 0 < C)
    (hL1 : ∀ a b, |a - (θ0 + α)| ≤ w0 → |b - (θ0 + α)| ≤ w0 →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a|)
    (hL2 : ∀ a b, |a - (θ0 + β)| ≤ w0 → |b - (θ0 + β)| ≤ w0 →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a|)
    {δ : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w0) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P
        ((fun θ z => windowCrit α β θ z - windowCrit α β θ0 z) '' {θ | |θ - θ0| < δ})) ≤
      ENNReal.ofReal (195 * √(8 * C) * (∫⁻ u in Ioc (0 : ℝ) 1,
        entropyIntegrand ((((⌊2 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞))).toReal * √δ) := by
  set 𝓕 := (fun θ z => windowCrit α β θ z - windowCrit α β θ0 z) '' {θ | |θ - θ0| < δ}
    with h𝓕def
  set B := ∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊2 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) with hBdef
  have hB : B ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by norm_num) fun _ _ _ => le_rfl
  set A := √(8 * C) with hAdef
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hρ : 0 < A * √δ := mul_pos hA (Real.sqrt_pos.2 hδ)
  obtain ⟨hI1, hO1⟩ := measureReal_window_le hpm hp0 hP hL1 hδ.le hδw
  obtain ⟨hI2, hO2⟩ := measureReal_window_le hpm hp0 hP hL2 hδ.le hδw
  -- the envelope
  have hG2 : eLpNorm (windowEnvelope α β θ0 δ) 2 P ≤ ENNReal.ofReal (A * √δ) := by
    have hm : MemLp (windowEnvelope α β θ0 δ) 2 P :=
      memLp_of_abs_le P (measurable_windowEnvelope _ _ _ _) (C := 2) fun z => by
        rw [abs_of_nonneg (windowEnvelope_nonneg _ _ _ _ _)]
        exact windowEnvelope_le_two _ _ _ _ _
    refine (eLpNorm_two_le_of_integral_sq_le hm (B := 8 * C * δ) ?_).trans
      (le_of_eq (by rw [hAdef, ← Real.sqrt_mul (show (0 : ℝ) ≤ 8 * C by positivity)]))
    have hpt : ∀ z, windowEnvelope α β θ0 δ z ^ 2 ≤
        2 * (Ioc (θ0 - δ + β) (θ0 + δ + β)).indicator 1 z +
          2 * (Ico (θ0 - δ + α) (θ0 + δ + α)).indicator 1 z := fun z => by
      unfold windowEnvelope
      have h1 := indicator_one_sq (Ioc (θ0 - δ + β) (θ0 + δ + β)) z
      have h2 := indicator_one_sq (Ico (θ0 - δ + α) (θ0 + δ + α)) z
      nlinarith [sq_nonneg ((Ioc (θ0 - δ + β) (θ0 + δ + β)).indicator (1 : ℝ → ℝ) z -
        (Ico (θ0 - δ + α) (θ0 + δ + α)).indicator 1 z)]
    have hi1 := (memLp_indicator_one P (measurableSet_Ioc (a := θ0 - δ + β)
      (b := θ0 + δ + β))).integrable one_le_two
    have hi2 := (memLp_indicator_one P (measurableSet_Ico (a := θ0 - δ + α)
      (b := θ0 + δ + α))).integrable one_le_two
    calc ∫ z, windowEnvelope α β θ0 δ z ^ 2 ∂P
        ≤ ∫ z, (2 * (Ioc (θ0 - δ + β) (θ0 + δ + β)).indicator 1 z +
          2 * (Ico (θ0 - δ + α) (θ0 + δ + α)).indicator 1 z) ∂P :=
          integral_mono hm.integrable_sq ((hi1.const_mul 2).add (hi2.const_mul 2)) hpt
      _ = 2 * P.real (Ioc (θ0 - δ + β) (θ0 + δ + β)) +
          2 * P.real (Ico (θ0 - δ + α) (θ0 + δ + α)) := by
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
            integral_const_mul, integral_indicator_one measurableSet_Ioc,
            integral_indicator_one measurableSet_Ico]
      _ ≤ 8 * C * δ := by linarith
  have h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ ∀ x, |f x| ≤ windowEnvelope α β θ0 δ x := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨(measurable_windowCrit _ _ _).sub (measurable_windowCrit _ _ _),
      fun x => abs_windowCrit_sub_le_windowEnvelope hαβ (le_of_lt hθ) x⟩
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P 𝓕
    (measurable_windowEnvelope _ _ _ _) hn hρ hG2 h𝓕).trans ?_
  -- the bracketing integral
  have hJ : l2BracketingIntegral P (A * √δ) 𝓕 ≤ ENNReal.ofReal (A * √δ) * B := by
    unfold l2BracketingIntegral bracketingIntegral
    rw [show A * √δ = A * √δ * 1 by ring, setLIntegral_Ioc_mul _ hρ, mul_one]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
    refine entropyIntegrand_mono ?_
    have hsub : 𝓕 ⊆ (fun θ => windowCrit α β θ - windowCrit α β θ0) '' Icc (θ0 - δ) (θ0 + δ) := by
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |θ - θ0| < δ from hθ)
      exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
    have h := l2BracketingNumber_windowCrit_sub_le P hαβ θ0 (show θ0 - δ ≤ θ0 + δ by linarith)
      (V := 2 * C * δ) (by simpa only [add_comm] using hI2) (by simpa only [add_comm] using hO1)
      (mul_pos hρ hu.1) hsub
    have harg : 8 * (2 * C * δ) / (A * √δ * u) ^ 2 = 2 / u ^ 2 := by
      rw [mul_pow, mul_pow, hAdef, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]
      have hu0 : u ≠ 0 := hu.1.ne'
      field_simp
    rwa [harg] at h
  calc 195 * l2BracketingIntegral P (A * √δ) 𝓕 ≤ 195 * (ENNReal.ofReal (A * √δ) * B) :=
        mul_le_mul_right hJ _
    _ = ENNReal.ofReal (195 * A * B.toReal * √δ) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hB]
        rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_ofNat 195,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

theorem rpow_one_third_sq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 3 : ℝ)) ^ 2 * √(1 / x ^ (1 / 3 : ℝ)) = √x := by
  have hy : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow zero_le_one hy.le, Real.one_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, mul_one_div,
    ← Real.rpow_sub hx]
  norm_num

/-- **The `n^{1/3}`-rate in Example 3.2.13** (p. 403: "leading to a rate of convergence
`n^{1/3}`"; Theorem 3.2.5 and Corollary 3.2.6, pp. 397–399, with `φ(δ) = c√δ`). Under the
density assumptions of the example, if `θ̂ₙ` nearly maximizes `θ ↦ ℙₙ 1_{[θ+α, θ+β]}` up to
`o_P(n^{−2/3})` and is consistent, then `n^{1/3}|θ̂ₙ − θ₀| = O*_P(1)`. -/
theorem boundedOuterProb_rate_windowEstimator (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 d1 d2 : ℝ}
    (hαβ : α < β) (hd1 : HasDerivAt p d1 (θ0 + α)) (hd2 : HasDerivAt p d2 (θ0 + β))
    (hV : d2 - d1 < 0) (heq : p (θ0 + α) = p (θ0 + β)) {θn : ∀ n, (Fin n → ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ε < |θn n x - θ0|}) atTop (𝓝 0)) :
    MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => (n : ℝ) ^ (1 / 3 : ℝ) * |θn n x - θ0| := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  obtain ⟨C1, w1, hC1, hw1, hL1⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hd1.continuousAt
  obtain ⟨C2, w2, hC2, hw2, hL2⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hd2.continuousAt
  set C := max C1 C2 with hCdef
  have hC : 0 < C := lt_max_of_lt_left hC1
  obtain ⟨δT, hδT, hT⟩ := abs_windowMean_sub_le hpi hd1 hd2 heq
    (show 0 < -(d2 - d1) / 4 by linarith)
  set η := min δT (min w1 w2) with hηdef
  have hη : 0 < η := lt_min hδT (lt_min hw1 hw2)
  have hL1' : ∀ a b, |a - (θ0 + α)| ≤ η → |b - (θ0 + α)| ≤ η →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a| := fun a b ha hb =>
    (hL1 a b (ha.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hb.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hL2' : ∀ a b, |a - (θ0 + β)| ≤ η → |b - (θ0 + β)| ≤ η →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a| := fun a b ha hb =>
    (hL2 a b (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  set Cm := 195 * √(8 * C) * (∫⁻ u in Ioc (0 : ℝ) 1,
    entropyIntegrand ((((⌊2 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞))).toReal with hCmdef
  have hr : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => rpow_one_third_pos hn
  refine MEstimators.boundedOuterProb_rate_mul_dist_iid_general
    (fun n => Measure.pi fun _ : Fin n => P) P (fun _ x => x) (fun _ => windowCrit α β)
    (fun _ => θ0) (fun _ θ => |θ - θ0|) (Eventually.of_forall fun _ _ => abs_nonneg _) θn
    (fun n => (n : ℝ) ^ (1 / 3 : ℝ)) (fun _ δ => √δ) (α := 1 / 2) (c := -(d2 - d1) / 4)
    (C := Cm) (η0 := ENNReal.ofReal η) (by norm_num) (by linarith) (by positivity)
    (Eventually.of_forall fun _ θ => integrable_windowCrit P α β θ) hr ?_ ?_ ?_ ?_ ?_ ?_
  · -- the drift
    refine Eventually.of_forall fun _ θ hθ => ?_
    have hθ' : |θ - θ0| < η := (ENNReal.ofReal_lt_ofReal_iff hη).1 hθ
    have h := hT (θ - θ0) (hθ'.trans_le (min_le_left _ _))
    rw [add_sub_cancel] at h
    rw [integral_windowCrit hpm hp0 hP hαβ.le, integral_windowCrit hpm hp0 hP hαβ.le, sq_abs]
    have h' := le_abs_self (windowMean p α β θ - windowMean p α β θ0 -
      1 / 2 * (d2 - d1) * (θ - θ0) ^ 2)
    unfold windowMean at h h'
    nlinarith [sq_nonneg (θ - θ0)]
  · -- the modulus
    filter_upwards [eventually_gt_atTop 0] with n hn δ hδ hδη
    have hrpos := rpow_one_third_pos hn
    have hδ0 : 0 < δ := lt_trans (one_div_pos.2 hrpos) hδ
    have hδη' : δ ≤ η := ((ENNReal.ofReal_lt_ofReal_iff hη).1 hδη).le
    exact outerLIntegral_empProcSup_windowCrit_le hpm hp0 hP hαβ.le hC hL1' hL2' hδ0 hδη' hn
  · -- the scaling of `φ = √·`
    filter_upwards [hr] with n hn t ht
    rw [Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow t]
  · -- `rₙ² φ(1/rₙ) = √n`
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rpow_one_third_sq_mul_sqrt (by exact_mod_cast hn)]
  · -- near maximization
    intro e he
    refine ⟨1, ?_⟩
    filter_upwards [MEstimators.eventually_le_ofReal_of_tendsto (hnear 1 one_pos) he, hr]
      with n hn hrn
    refine le_trans (measure_mono fun x hx => ?_) hn
    simp only [mem_ofPred_eq] at hx ⊢
    rw [abs_of_nonneg (le_max_left _ _), lt_max_iff] at hx
    rcases hx with hx | hx
    · linarith
    refine ⟨θ0, ?_⟩
    have hr2 : 0 < ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    have : 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ0 (x i) -
        (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) := by
      rw [div_lt_iff₀ hr2]; linarith
    linarith
  · -- consistency
    intro e he
    refine (MEstimators.eventually_le_ofReal_of_tendsto (hcons (η / 8) (by positivity)) he).mono
      fun n hn => le_trans (measure_mono fun x hx => ?_) hn
    simp only [mem_ofPred_eq] at hx ⊢
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx
    linarith

end Localized

/-! ### Consistency -/

section Consistency

/-- **Markov's inequality for outer integrals**: `μ(c ≤ T) ≤ E* T / c`. -/
theorem measure_le_outerLIntegral_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    μ {ω | c ≤ T ω} ≤ outerLIntegral μ T / c := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)]
  unfold outerLIntegral
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
  calc μ {ω | c ≤ T ω} * c ≤ μ {ω | c ≤ U ω} * c :=
        mul_le_mul' (measure_mono (μ := μ) (s := {ω | c ≤ T ω}) (t := {ω | c ≤ U ω})
          fun ω hω => le_trans hω (hTU ω)) le_rfl
    _ = c * μ {ω | c ≤ U ω} := mul_comm _ _
    _ ≤ ∫⁻ ω, U ω ∂μ := mul_meas_ge_le_lintegral₀ hU.aemeasurable c

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Uniform convergence of the window criteria in outer probability** (Example 3.2.13,
p. 403: "By the classical Glivenko–Cantelli theorem, the sequence
`sup_θ |(ℙₙ − P)[θ − 1, θ + 1]|` converges in probability to zero"), for every law `P` on `ℝ`:
from `E*‖𝔾ₙ‖ ≤ 195 J_[](1)` (Theorem 2.14.16, envelope `1`) and the bracketing numbers of
`l2BracketingNumber_range_windowCrit_le`, with Markov's inequality. -/
theorem tendsto_measure_exists_lt_abs_windowCrit {α β : ℝ} (hαβ : α ≤ β) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P) {x | ∃ θ,
      ε < |(n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i) - ∫ z, windowCrit α β θ z ∂P|})
      atTop (𝓝 0) := by
  set J := l2BracketingIntegral P 1 (range (windowCrit α β)) with hJdef
  have hJ : J ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by norm_num) fun η hη _ =>
      l2BracketingNumber_range_windowCrit_le P hαβ hη
  have hG2 : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 := by
    have h := eLpNorm_two_le_of_integral_sq_le (P := P) (memLp_const (1 : ℝ)) (B := 1)
      (by simp)
    rwa [Real.sqrt_one] at h
  have hE : ∀ n : ℕ, 0 < n → outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empProcSup P (range (windowCrit α β))) ≤ 195 * J := fun n hn =>
    outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P _ measurable_const hn one_pos hG2
      (by rintro _ ⟨θ, rfl⟩; exact ⟨measurable_windowCrit _ _ _, abs_windowCrit_le_one α β θ⟩)
  have hden : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (195 * J.toReal / (ε * √(n : ℝ)))) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop hden)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc0 : ENNReal.ofReal (ε * √(n : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc _ ≤ Measure.pi (fun _ : Fin n => P)
        {x | ENNReal.ofReal (ε * √(n : ℝ)) ≤ empProcSup P (range (windowCrit α β)) x} := by
        refine measure_mono fun x hx => ?_
        obtain ⟨θ, hθ⟩ := hx
        refine le_trans ?_ (le_iSup₂_of_le (f := fun f (_ : f ∈ range (windowCrit α β)) =>
          ENNReal.ofReal |empProc P f x|) (windowCrit α β θ) ⟨θ, rfl⟩ le_rfl)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [empProc_eq_sqrt_mul, abs_mul, abs_of_pos hs, mul_comm ε]
        exact mul_le_mul_of_nonneg_left hθ.le hs.le
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (range (windowCrit α β))) /
        ENNReal.ofReal (ε * √(n : ℝ)) :=
        measure_le_outerLIntegral_div _ _ hc0 ENNReal.ofReal_ne_top
    _ ≤ 195 * J / ENNReal.ofReal (ε * √(n : ℝ)) := by gcongr; exact hE n hn
    _ = ENNReal.ofReal (195 * J.toReal / (ε * √(n : ℝ))) := by
        rw [ENNReal.ofReal_div_of_pos (mul_pos hε hs)]
        congr 1
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hJ, ENNReal.ofReal_ofNat]

/-- **Consistency of the window estimator** (Example 3.2.13, p. 403: "if the map
`θ ↦ P[θ − 1, θ + 1]` has a unique 'well-separated' point of maximum `θ₀`, then the sequence `θ̂ₙ`
converges in probability to `θ₀`"; Corollary 3.2.3 (i), p. 395), for every law `P` on `ℝ` and
near maximizers up to `o_P(n^{−2/3})` (in particular exact maximizers). -/
theorem tendsto_measure_windowEstimator {α β : ℝ} (hαβ : α ≤ β) {θ0 : ℝ}
    (hsep : ∀ G : Set ℝ, IsOpen G → θ0 ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G →
      ∫ z, windowCrit α β θ z ∂P ≤ ∫ z, windowCrit α β θ0 z ∂P - δ)
    {θn : ∀ n, (Fin n → ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P) {x | ε < |θn n x - θ0|}) atTop
      (𝓝 0) := by
  have hnear' : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) + e <
        (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop (𝓝 0) := by
    intro e he
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ e := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_rpow_one_third).pow 2
      rw [zero_pow two_ne_zero] at h
      exact (h.eventually (ge_mem_nhds he)).mono fun n hn => by
        simpa only [Function.comp, one_div, inv_pow] using hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear 1 one_pos)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hsmall] with n hn
    refine measure_mono fun x hx => ?_
    obtain ⟨θ, hθ⟩ := hx
    exact ⟨θ, by linarith⟩
  have h := tendsto_measure_dist_argmax_of_uniform (μ := fun n => Measure.pi fun _ : Fin n => P)
    (l := atTop) (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i))
    (M0 := fun θ => ∫ z, windowCrit α β θ z ∂P)
    (fun e he => tendsto_measure_exists_lt_abs_windowCrit P hαβ he) hsep hnear' ε hε
  simpa only [Real.dist_eq] using h

end Consistency

/-! ### Example 3.2.13 -/

section Example

/-- `|aₙ(f(θ₀ + h/rₙ) − f(θ₀))| ≤ |aₙ| (2B)` when `|f| ≤ B`. -/
theorem abs_localCrit_univ_le {f : ℝ → ℝ} {B : ℝ} (hf : ∀ θ, |f θ| ≤ B) (a r θ0 h : ℝ) :
    |ArgmaxLimits.localCrit univ a r θ0 f h| ≤ |a| * (2 * B) := by
  simp only [ArgmaxLimits.localCrit, indicator_univ]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  linarith [hf (θ0 + r⁻¹ • h), hf θ0]

/-- A measurable real random variable is tight. -/
theorem exists_isCompact_measure_not_mem_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → ℝ} (hY : Measurable Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ P' {ω | Y ω ∉ K} ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, hKm⟩ := isTight_of_polishSpace (P'.map Y) ε hε
  refine ⟨K, hK, ?_⟩
  have hmeas : MeasurableSet (Y ⁻¹' K) := hY hK.isClosed.measurableSet
  rw [Measure.map_apply hY hK.isClosed.measurableSet] at hKm
  rw [show {ω | Y ω ∉ K} = (Y ⁻¹' K)ᶜ from rfl, measure_compl hmeas (measure_ne_top _ _),
    measure_univ]
  refine tsub_le_iff_right.2 ?_
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε + (1 - ε)) := by simp
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ε + P' (Y ⁻¹' K) := by gcongr

theorem abs_mean_windowCrit_le_one (α β θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => windowCrit_nonneg _ _ _ _))]
  have hs : ∑ i, windowCrit α β θ (x i) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ 1
      (fun i _ => windowCrit_le_one α β θ (x i))
  calc (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i) ≤ (n : ℝ)⁻¹ * n :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')

theorem abs_integral_windowCrit_le_one (P : Measure ℝ) [IsProbabilityMeasure P] (α β θ : ℝ) :
    |∫ z, windowCrit α β θ z ∂P| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_windowCrit_le_one α β θ x)
  simpa using h

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Example 3.2.13** (integral mode; van der Vaart and Wellner (2023), pp. 402–403), with every
step derived. Let `X₁, X₂, …` be i.i.d. with a Lebesgue density `p`, and let `θ̂ₙ` maximize
`θ ↦ ℙₙ 1_{[θ+α, θ+β]}` (`α < β`; the book: `α = −1`, `β = 1`) up to `o_P(n^{−2/3})`. Assume
that `θ ↦ P 1_{[θ+α, θ+β]}` has a well-separated point of maximum `θ₀`, that `p` is
differentiable at `θ₀ + α` and `θ₀ + β` with derivatives `d₁`, `d₂`, and that `d₂ − d₁ < 0`.
Then `n^{1/3}(θ̂ₙ − θ₀)` converges in distribution to the almost surely unique maximizer `ĥ` of
`h ↦ G(h) + ½(d₂ − d₁)h²`, where `G` is a two-sided Brownian motion with variance parameter
`p(θ₀ + α) + p(θ₀ + β)` (covariance `v(s ∧ t − s ∧ 0 − 0 ∧ t)`) with continuous paths.

**Route** (the book's): consistency from uniform convergence and the well-separated maximum
(`tendsto_measure_windowEstimator`); the rate `n^{1/3}` from Corollary 3.2.6 with
`φ(δ) = c√δ` (`boundedOuterProb_rate_windowEstimator`); convergence of the localized criterion
in `ℓ^∞(K)` for every compact `K` from Theorem 2.11.25
(`changingClassBracketing_localCritClass_windowCrit`,
`tendsto_cov_localCritClass_windowCrit`, `weakConv_localCrit_of_changingClassBracketing`);
the drift from `abs_windowMean_sub_le`, with `p(θ₀ + α) = p(θ₀ + β)` derived from the
maximality (`eq_of_forall_windowMean_le`); the two-sided Brownian motion and its a.s. unique
maximizer from `exists_twoSidedBrownianMotion_limit`; Theorem 3.2.10 in the form
`ArgmaxLimits.weakConv_cubeRoot_argmax`.

**Compared with the book.** The book assumes a differentiable density everywhere, exact
maximization and the window `[θ − 1, θ + 1]`; here `p` need only be differentiable at the two
ends of the optimal window, near maximization up to `o_P(n^{−2/3})` suffices and the window is
`[θ + α, θ + β]`. The book's "likely to be strictly negative" second derivative
`p′(θ₀ + 1) − p′(θ₀ − 1)` is the assumption `d₂ − d₁ < 0`. The book identifies the limit "up to
a scale factor" as a two-sided Brownian motion; here it is a two-sided Brownian motion with the
stated variance parameter. The book's variance function
`(p(θ₀ − 1) + p(θ₀ + 1))|g − h|` is the variance of `G(g) − G(h)` here. -/
theorem weakConv_windowEstimator (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 d1 d2 : ℝ}
    (hαβ : α < β) (hd1 : HasDerivAt p d1 (θ0 + α)) (hd2 : HasDerivAt p d2 (θ0 + β))
    (hV : d2 - d1 < 0)
    (hsep : ∀ G : Set ℝ, IsOpen G → θ0 ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G →
      ∫ z, windowCrit α β θ z ∂P ≤ ∫ z, windowCrit α β θ0 z ∂P - δ)
    {θn : ∀ n, (Fin n → ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop
      (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s)
        (twoSidedBrownianCov (p (θ0 + α) + p (θ0 + β))) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, h ≠ hl ω →
        G ω h + 1 / 2 * (d2 - d1) * h ^ 2 < G ω (hl ω) + 1 / 2 * (d2 - d1) * hl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n x - θ0)) atTop (P'.map hl) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hM : ∀ θ, ∫ z, windowCrit α β θ z ∂P = windowMean p α β θ := fun θ =>
    integral_windowCrit hpm hp0 hP hαβ.le θ
  have hmax : ∀ θ, windowMean p α β θ ≤ windowMean p α β θ0 := by
    intro θ
    rcases eq_or_ne θ θ0 with rfl | hne
    · exact le_rfl
    obtain ⟨δ, hδ, h⟩ := hsep {θ}ᶜ isOpen_compl_singleton hne.symm
    have := h θ (by simp)
    rw [hM, hM] at this
    linarith
  have heq := eq_of_forall_windowMean_le hpm hpi hd1.continuousAt hd2.continuousAt hmax
  have hcons := tendsto_measure_windowEstimator P hαβ.le hsep hnear
  have hrate := boundedOuterProb_rate_windowEstimator hpm hp0 hP hαβ hd1 hd2 hV heq hnear hcons
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hcont, hG, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hsl⟩ :=
    exists_twoSidedBrownianMotion_limit (p (θ0 + α) + p (θ0 + β)) (-(d2 - d1) / 2)
      (add_nonneg (hp0 _) (hp0 _)) (by linarith)
  have hq : ∀ (ω : Ω') (s : ℝ), G0 ω s + 1 / 2 * (d2 - d1) * s ^ 2 =
      G0 ω s - -(d2 - d1) / 2 * s ^ 2 := fun ω s => by ring
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hcont, hG, hslm, ?_, ?_⟩
  · filter_upwards [hsl] with ω hω h hh
    rw [hq, hq]
    exact hω.2 h hh
  -- the bilinear form `V h h = (d₂ − d₁) h²`
  set V : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (d2 - d1) • ContinuousLinearMap.mul ℝ ℝ with hVdef
  have hVhh : ∀ h : ℝ, V h h = (d2 - d1) * h ^ 2 := fun h => by
    simp [hVdef, sq]
  have hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : ℝ, ‖k‖ < δ →
      |∫ z, windowCrit α β (θ0 + k) z ∂P - ∫ z, windowCrit α β θ0 z ∂P - 1 / 2 * V k k| ≤
        η * ‖k‖ ^ 2 := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := abs_windowMean_sub_le hpi hd1 hd2 heq hη
    refine ⟨δ, hδ, fun k hk => ?_⟩
    rw [hM, hM, hVhh, Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs] at hk
    have := h k hk
    rwa [show 1 / 2 * ((d2 - d1) * k ^ 2) = 1 / 2 * (d2 - d1) * k ^ 2 by ring]
  -- the restrictions of the localized criterion to compacta
  have hbdd : ∀ (n : ℕ) (x : Fin n → ℝ) (K : Set ℝ), BddAbove (range fun h : K =>
      ‖ArgmaxLimits.localCrit univ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
          fun θ => ∫ z, windowCrit α β θ z ∂P) h‖) := by
    intro n x K
    have hb : ∀ θ, |((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
        fun θ => ∫ z, windowCrit α β θ z ∂P) θ| ≤ 2 := fun θ => by
      have h1 := abs_mean_windowCrit_le_one α β θ x
      have h2 := abs_integral_windowCrit_le_one P α β θ
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by norm_num))
    refine ⟨|((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2| * (2 * 2), ?_⟩
    rintro _ ⟨h, rfl⟩
    exact (le_of_eq (Real.norm_eq_abs _)).trans (abs_localCrit_univ_le hb _ _ _ _)
  set GK : ∀ K : Set ℝ, ∀ n, (Fin n → ℝ) → LInf K := fun K n x => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit univ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
        fun θ => ∫ z, windowCrit α β θ z ∂P) h with hGKdef
  have hGK : ∀ K : Set ℝ, ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit univ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
          fun θ => ∫ z, windowCrit α β θ z ∂P) h := fun K n x h =>
    CubeRoot.toLInf_apply (hbdd n x K) h
  have hconv : ∀ K, IsCompact K → WeakConv (fun n => Measure.pi fun _ : Fin n => P) (GK K)
      atTop (P'.map (G0K K)) := fun K hK =>
    weakConv_localCrit_of_changingClassBracketing P (Θ := univ)
      (a := fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) (r := fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ))
      (θc := fun _ => θ0) (m := windowCrit α β) (fun θ _ => integrable_windowCrit P α β θ) hK
      (changingClassBracketing_localCritClass_windowCrit hpm hp0 hP hαβ hd1.continuousAt
        hd2.continuousAt hK)
      (Kc := fun s t => twoSidedBrownianCov (p (θ0 + α) + p (θ0 + β)) s t)
      (tendsto_cov_localCritClass_windowCrit hpm hp0 hP hαβ hd1.continuousAt hd2.continuousAt K)
      (hGK K) (hG0Km K hK).aemeasurable (hG0Kt K hK) (hG0Kmarg K hK)
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ univ, (fun n x θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) n x (θn n x) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (fun n x θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) n x θ}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [mem_univ, true_and] using hnear ε hε
  have hrate' : MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n x - θ0‖ := by
    simpa only [Real.norm_eq_abs] using hrate
  have hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun h => G0 ω h + 1 / 2 * V h h) ∧
      ∀ h, h ≠ sl ω → G0 ω h + 1 / 2 * V h h < G0 ω (sl ω) + 1 / 2 * V (sl ω) (sl ω) := by
    filter_upwards [hsl] with ω hω
    have e : (fun h => G0 ω h + 1 / 2 * V h h) = fun s => G0 ω s - -(d2 - d1) / 2 * s ^ 2 := by
      funext s; rw [hVhh]; ring
    refine ⟨by rw [e]; exact hω.1, fun h hh => ?_⟩
    have e' : ∀ s, G0 ω s + 1 / 2 * V s s = G0 ω s - -(d2 - d1) / 2 * s ^ 2 :=
      fun s => congrFun e s
    rw [e', e']
    exact hω.2 h hh
  exact ArgmaxLimits.weakConv_cubeRoot_argmax (E := ℝ) (Ω := fun n => Fin n → ℝ)
    (μ := fun n => Measure.pi fun _ : Fin n => P) (Ω' := Ω') (P := P') (Θ := univ) (θ0 := θ0)
    univ_mem (Mn := fun n x θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i))
    (M := fun θ => ∫ z, windowCrit α β θ z ∂P) (V := V) hexp (GK := GK)
    (fun K _ n x h => hGK K n x h) (G := G0) (GK' := G0K) hG0K
    (fun K hK => (hG0Km K hK).aemeasurable) hconv (θn := θn)
    (Eventually.of_forall fun _ _ => mem_univ _) hnear' hrate' (hl := sl) hslm hpath
    (fun ε hε => exists_isCompact_measure_not_mem_le hslm ε hε)

end Example

/-! ### A worked example: the Epanechnikov density -/

section Epanechnikov

/-- The sample criterion `θ ↦ ℙₙ 1_{[θ+α, θ+β]}` attains its maximum: it takes the finitely many
values `k/n`, `k ≤ n`. -/
theorem exists_forall_mean_windowCrit_le (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ∃ θm, ∀ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i) ≤
      (n : ℝ)⁻¹ * ∑ i, windowCrit α β θm (x i) := by
  classical
  set F : ℝ → ℝ := fun θ => ∑ i, windowCrit α β θ (x i) with hFdef
  have hF : ∀ θ, F θ = ((Finset.univ.filter fun i => x i ∈ Icc (θ + α) (θ + β)).card : ℝ) := by
    intro θ
    simp only [hFdef, windowCrit, indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hsub : range F ⊆ range fun k : Fin (n + 1) => ((k : ℕ) : ℝ) := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨⟨(Finset.univ.filter fun i => x i ∈ Icc (θ + α) (θ + β)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩, (hF θ).symm⟩
  obtain ⟨_, ⟨θm, rfl⟩, hmax⟩ := Set.exists_max_image (range F) id
    ((Set.finite_range _).subset hsub) (range_nonempty F)
  exact ⟨θm, fun θ => mul_le_mul_of_nonneg_left (hmax _ ⟨θ, rfl⟩) (inv_nonneg.2 (by positivity))⟩

/-- An exact maximizer of `θ ↦ ℙₙ 1_{[θ+α, θ+β]}` for every sample. -/
noncomputable def windowArgmax (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Classical.choose (exists_forall_mean_windowCrit_le α β x)

theorem mean_windowCrit_le_windowArgmax (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i) ≤
      (n : ℝ)⁻¹ * ∑ i, windowCrit α β (windowArgmax α β n x) (x i) :=
  Classical.choose_spec (exists_forall_mean_windowCrit_le α β x) θ

/-- The Epanechnikov density `p(x) = (3/4)(1 − x²)⁺`. -/
noncomputable def epanechnikov (x : ℝ) : ℝ := max 0 (3 / 4 * (1 - x ^ 2))

theorem continuous_epanechnikov : Continuous epanechnikov :=
  continuous_const.max (continuous_const.mul (continuous_const.sub (continuous_pow 2)))

theorem epanechnikov_nonneg (x : ℝ) : 0 ≤ epanechnikov x := le_max_left _ _

theorem epanechnikov_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : epanechnikov x = 3 / 4 * (1 - x ^ 2) := by
  refine max_eq_right ?_
  have : x ^ 2 ≤ 1 := by nlinarith [abs_le.1 hx, sq_abs x, abs_nonneg x]
  linarith

theorem epanechnikov_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : epanechnikov x = 0 := by
  refine max_eq_left ?_
  have : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  linarith

theorem hasDerivAt_epanechnikov {x : ℝ} (hx : |x| < 1) :
    HasDerivAt epanechnikov (-(3 / 2) * x) x := by
  have h : HasDerivAt (fun t : ℝ => 3 / 4 * (1 - t ^ 2)) (3 / 4 * (0 - (2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).const_sub 1).const_mul (3 / 4 : ℝ)
    simpa using this
  have e : (3 / 4 : ℝ) * (0 - 2 * x) = -(3 / 2) * x := by ring
  rw [e] at h
  refine h.congr_of_eventuallyEq ?_
  have hU : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hU.mem_nhds hx] with t ht
  exact epanechnikov_of_abs_le (le_of_lt ht)

theorem densityPrimitive_epanechnikov_of_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    densityPrimitive epanechnikov x = 3 / 4 * (x - x ^ 3 / 3) := by
  have hI : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => 3 / 4 * (t - t ^ 3 / 3))
      (epanechnikov t) t := by
    intro t ht
    have ht' : |t| ≤ 1 := (abs_le.2 ⟨by
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.1]
      · rw [uIcc_of_ge h] at ht; linarith [ht.1, (abs_le.1 hx).1], by
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.2, (abs_le.1 hx).2]
      · rw [uIcc_of_ge h] at ht; linarith [ht.2]⟩)
    rw [epanechnikov_of_abs_le ht']
    have h := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).const_mul (3 / 4 : ℝ)
    exact h.congr_deriv (by norm_num)
  unfold densityPrimitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hI
    (continuous_epanechnikov.intervalIntegrable _ _)]
  ring

theorem densityPrimitive_epanechnikov_eq_one (hpi : Integrable epanechnikov volume) {x : ℝ}
    (hx : 1 ≤ x) : densityPrimitive epanechnikov x = 1 / 2 := by
  have h1 := densityPrimitive_epanechnikov_of_abs_le (show |(1 : ℝ)| ≤ 1 by simp)
  have h0 : ∫ t in (1 : ℝ)..x, epanechnikov t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hx] at ht
    exact epanechnikov_of_one_le_abs (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
  rw [intervalIntegral_eq_sub_densityPrimitive hpi, h1] at h0
  linarith

theorem densityPrimitive_epanechnikov_eq_neg_one (hpi : Integrable epanechnikov volume) {x : ℝ}
    (hx : x ≤ -1) : densityPrimitive epanechnikov x = -(1 / 2) := by
  have h1 := densityPrimitive_epanechnikov_of_abs_le (show |(-1 : ℝ)| ≤ 1 by simp)
  have h0 : ∫ t in x..(-1 : ℝ), epanechnikov t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hx] at ht
    exact epanechnikov_of_one_le_abs (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  rw [intervalIntegral_eq_sub_densityPrimitive hpi, h1] at h0
  linarith

theorem integrable_epanechnikov : Integrable epanechnikov volume := by
  refine continuous_epanechnikov.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
  refine epanechnikov_of_one_le_abs ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The law with the Epanechnikov density. -/
noncomputable def epanechnikovLaw : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (epanechnikov x)

theorem abs_densityPrimitive_epanechnikov_le (x : ℝ) :
    -(1 / 2) ≤ densityPrimitive epanechnikov x ∧ densityPrimitive epanechnikov x ≤ 1 / 2 := by
  rcases le_or_gt |x| 1 with hx | hx
  · rw [densityPrimitive_epanechnikov_of_abs_le hx]
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  · rcases lt_abs.1 hx with h | h
    · rw [densityPrimitive_epanechnikov_eq_one integrable_epanechnikov h.le]; norm_num
    · rw [densityPrimitive_epanechnikov_eq_neg_one integrable_epanechnikov (by linarith)]
      norm_num

instance : IsProbabilityMeasure epanechnikovLaw := by
  constructor
  have hpi := integrable_epanechnikov
  have hout : ∀ x ∉ Ioc (-1 : ℝ) 1, epanechnikov x = 0 := by
    intro x hx
    refine epanechnikov_of_one_le_abs ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [epanechnikovLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ epanechnikov_nonneg),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral_eq_sub_densityPrimitive hpi,
    densityPrimitive_epanechnikov_of_abs_le (show |(1 : ℝ)| ≤ 1 by simp),
    densityPrimitive_epanechnikov_of_abs_le (show |(-1 : ℝ)| ≤ 1 by simp)]
  norm_num

theorem densityPrimitive_epanechnikov_zero : densityPrimitive epanechnikov 0 = 0 := by
  rw [densityPrimitive_epanechnikov_of_abs_le (by simp)]; ring

theorem integral_windowCrit_epanechnikov (θ : ℝ) :
    ∫ z, windowCrit (-(1 / 2)) (1 / 2) θ z ∂epanechnikovLaw =
      densityPrimitive epanechnikov (θ + 1 / 2) - densityPrimitive epanechnikov (θ + -(1 / 2)) :=
  integral_windowCrit (P := epanechnikovLaw) continuous_epanechnikov.measurable
    epanechnikov_nonneg rfl (by norm_num) θ

theorem windowMean_epanechnikov_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    densityPrimitive epanechnikov (θ + 1 / 2) - densityPrimitive epanechnikov (θ + -(1 / 2)) =
      11 / 16 - 3 / 4 * θ ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  rw [densityPrimitive_epanechnikov_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    densityPrimitive_epanechnikov_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

theorem windowMean_epanechnikov_le {θ : ℝ} (hθ : 1 / 2 ≤ |θ|) :
    densityPrimitive epanechnikov (θ + 1 / 2) - densityPrimitive epanechnikov (θ + -(1 / 2)) ≤
      1 / 2 := by
  have hmono := monotone_densityPrimitive integrable_epanechnikov epanechnikov_nonneg
  rcases le_abs'.1 hθ with h | h
  · have a := hmono (show θ + 1 / 2 ≤ 0 by linarith)
    have b := (abs_densityPrimitive_epanechnikov_le (θ + -(1 / 2))).1
    rw [densityPrimitive_epanechnikov_zero] at a
    linarith
  · have a := hmono (show (0 : ℝ) ≤ θ + -(1 / 2) by linarith)
    have b := (abs_densityPrimitive_epanechnikov_le (θ + 1 / 2)).2
    rw [densityPrimitive_epanechnikov_zero] at a
    linarith

/-- The window criterion of the Epanechnikov law has a well-separated maximum at `0`
(`M(θ) = 11/16 − 3θ²/4` for `|θ| ≤ 1/2` and `M(θ) ≤ 1/2` otherwise). -/
theorem wellSeparated_windowCrit_epanechnikov : ∀ G : Set ℝ, IsOpen G → (0 : ℝ) ∈ G →
    ∃ δ > 0, ∀ θ, θ ∉ G → ∫ z, windowCrit (-(1 / 2)) (1 / 2) θ z ∂epanechnikovLaw ≤
      ∫ z, windowCrit (-(1 / 2)) (1 / 2) 0 z ∂epanechnikovLaw - δ := by
  intro G hG h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG 0 h0
  set m := min ε (1 / 2) with hmdef
  have hm : 0 < m := lt_min hε (by norm_num)
  refine ⟨min (3 / 4 * m ^ 2) (3 / 16), lt_min (by positivity) (by norm_num), fun θ hθ => ?_⟩
  rw [integral_windowCrit_epanechnikov, integral_windowCrit_epanechnikov,
    windowMean_epanechnikov_of_abs_le (θ := 0) (by norm_num)]
  have hεθ : ε ≤ |θ| := by
    by_contra h
    exact hθ (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact not_le.1 h))
  rcases le_or_gt |θ| (1 / 2) with h | h
  · rw [windowMean_epanechnikov_of_abs_le h]
    have hmθ : m ≤ |θ| := (min_le_left _ _).trans hεθ
    have : m ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ hm.le hmθ 2
    have := min_le_left (3 / 4 * m ^ 2) (3 / 16)
    nlinarith
  · have := windowMean_epanechnikov_le h.le
    have := min_le_right (3 / 4 * m ^ 2) (3 / 16)
    linarith

/-- **Non-vacuity of `weakConv_windowEstimator`** (Example 3.2.13): for the Epanechnikov law
`p(x) = (3/4)(1 − x²)⁺`, the window `[θ − 1/2, θ + 1/2]` and exact maximizers `θ̂ₙ`, every
hypothesis holds with `θ₀ = 0`, `p′(−1/2) = 3/4`, `p′(1/2) = −3/4`, and
`n^{1/3} θ̂ₙ ⇝ argmax_h (G(h) − (3/4)h²)` for a two-sided Brownian motion `G` with variance
parameter `p(−1/2) + p(1/2) = 9/8`. -/
theorem weakConv_windowArgmax_epanechnikov :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (9 / 8)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, h ≠ hl ω → G ω h - 3 / 4 * h ^ 2 < G ω (hl ω) - 3 / 4 * hl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => epanechnikovLaw)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • windowArgmax (-(1 / 2)) (1 / 2) n x) atTop
        (P'.map hl) := by
  have hd1 : HasDerivAt epanechnikov (3 / 4) (0 + -(1 / 2)) := by
    have := hasDerivAt_epanechnikov (x := 0 + -(1 / 2)) (by norm_num)
    convert this using 1; norm_num
  have hd2 : HasDerivAt epanechnikov (-(3 / 4)) (0 + 1 / 2) := by
    have := hasDerivAt_epanechnikov (x := 0 + 1 / 2) (by norm_num)
    convert this using 1; norm_num
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi
      (fun _ : Fin n => epanechnikovLaw) {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit (-(1 / 2)) (1 / 2)
        (windowArgmax (-(1 / 2)) (1 / 2) n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i, windowCrit (-(1 / 2)) (1 / 2) θ (x i)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨θ, hθ⟩ := hx
    have h1 := mean_windowCrit_le_windowArgmax (-(1 / 2)) (1 / 2) x θ
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hθ (not_lt.2 (by linarith))
  obtain ⟨Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩ :=
    weakConv_windowEstimator (P := epanechnikovLaw) continuous_epanechnikov.measurable
      epanechnikov_nonneg rfl (by norm_num) hd1 hd2 (by norm_num)
      wellSeparated_windowCrit_epanechnikov hnear
  have hv : epanechnikov (0 + -(1 / 2)) + epanechnikov (0 + 1 / 2) = 9 / 8 := by
    rw [epanechnikov_of_abs_le (by norm_num), epanechnikov_of_abs_le (by norm_num)]; norm_num
  rw [hv] at h3
  refine ⟨Ω', m, P', G, hl, h1, h2, h3, h4, ?_, ?_⟩
  · filter_upwards [h5] with ω hω h hh
    have := hω h hh
    linarith
  · simpa only [sub_zero] using h6

end Epanechnikov

end WindowEstimator

end EmpiricalProcess
