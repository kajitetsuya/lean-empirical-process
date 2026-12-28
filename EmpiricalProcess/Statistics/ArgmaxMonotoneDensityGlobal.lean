/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensityRate
import Mathlib.Probability.Distributions.Exponential

/-!
# Example 3.2.14 globally: monotone densities on `[0, ∞)`

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405).
For i.i.d. observations with a Lebesgue density `p` that is nonincreasing on `[0, ∞)` and
differentiable at `t > 0` with `p′(t) < 0`, the book studies the points of maximum
`ŝₙ(a) = argmax_{s ≥ 0} {𝔽ₙ(s) − a s}` at `a = p(t) + x n^{−1/3}` and shows that
`n^{1/3}(ŝₙ − t)` converges in distribution to the point of maximum of
`h ↦ √p(t) Z(h) + ½p′(t)h² − xh`. This file derives the tightness of `n^{1/3}(ŝₙ − t)` on the
book's parameter set, so that no input of the argmax argument remains a hypothesis.

The book (p. 405) obtains the consistency of `ŝₙ` from Theorem 3.2.5 and the concavity of the
centring `M(g) = F(t + g) − F(t) − p(t)g`. Here consistency is proved directly: monotonicity of
`p` on each side of `t` and `p′(t) < 0` give `M(g) ≤ −c(1 + |g|)` for `|g| ≥ δ`
(`exists_pos_densityPrimitive_sub_le_of_antitoneOn`), which dominates both the empirical error
`sup_s |𝔽ₙ(s) − F(s)|` (the classical Glivenko–Cantelli theorem in outer probability,
`tendsto_measure_exists_lt_abs_halfLine`) and the drift `xgn^{−1/3}`, which is unbounded on
`s ≥ 0`. The rate then follows from the localized rate theorem
`boundedOuterProb_rate_switchingArgmax_Icc` applied to a truncation of `ŝₙ`.

## Main declarations

* `l2BracketingNumber_range_halfLine_le`, `tendsto_measure_exists_lt_abs_halfLine`:
  `sup_s |(ℙₙ − P)1_{(−∞, s]}| → 0` in outer probability for every law `P` on `ℝ`.
* `tendsto_measure_le_abs_switchingArgmax_sub`: consistency of near maximizers of
  `s ↦ 𝔽ₙ(s) − (a₀ + xn^{−1/3})s` over any parameter set, for any law, under a linear
  separation condition.
* `exists_pos_densityPrimitive_sub_le_of_antitoneOn`: the separation condition for a density
  nonincreasing on an interval containing `t`, with `p′(t) < 0`.
* `weakConv_switchingArgmax_of_antitoneOn`: **Example 3.2.14 with every step derived**, on any
  neighbourhood `Θ` of `t` contained in an interval on which `p` is nonincreasing.
* `weakConv_switchingArgmax_of_antitoneOn_Ici`: the book's form, `s ≥ 0`.
* `weakConv_switchingArgmax_exponential`: non-vacuity, for the standard exponential law at
  `t = 1` with exact maximizers over `s ≥ 0` (`exists_isMaxOn_switchingCrit_Ici`).

## Compared with the book

* Near maximizers up to `o_P(n^{−2/3})` are allowed (the book: the largest maximizer).
* `p` need only be nonincreasing on an interval `I ⊇ Θ` (the book: on `[0, ∞)`, with `Θ = [0, ∞)`)
  and differentiable at `t` with `p′(t) < 0`; `P` need not be supported on `[0, ∞)`, and
  `p(t) > 0` is derived. The half-lines are `(−∞, s]` (the book: `[0, s]`, the same for a law
  on `[0, ∞)`). The book's `argmax_s` is over `s ≥ 0`: for `s < 0`, `𝔽ₙ(s) − as = −as` is
  unbounded above when `a > 0`.
* Consistency is proved directly instead of through Theorem 3.2.5 with `d(g, 0)² = −M(g)`.
  (The book prints `d(g, 0) = −M(g)`; its conclusion `−n^{2/3}M(ĝₙ) = O*_P(1)` and the
  condition `M(g) ≲ −d²(g, 0)` of Theorem 3.2.5, which fails for `d = −M` since `M` is unbounded
  below on `s ≥ 0`, require `d(g, 0) = √(−M(g))`.) On `s ≥ 0` and for `x ≠ 0` the term
  `xgn^{−1/3}` of the centered process is of order `δ²n^{−1/3}` on `{−M(g) < δ²}` for large `δ`,
  so the conditions of Theorem 3.2.5 do not hold for every `δ` with an admissible `φₙ`, as
  p. 405 asserts; the linear bound `M(g) ≤ −c(1 + |g|)` handles this term.

## Not formalized

* Nothing on the estimator itself in this file. The switching relation
  `f̂ₙ(t) < a ⟺ ŝₙ(a) < t` for the Grenander estimator `f̂ₙ` (the left derivative of the least
  concave majorant of `𝔽ₙ`; the book cites Lemma 4.1 of van der Laan and van der Vaart (2006)),
  the least concave majorant and the Grenander estimator are formalized in
  `EmpiricalProcess.Statistics.ArgmaxGrenander`; `P(ĥ = 0) = 0` is proved in
  `EmpiricalProcess.Statistics.ArgmaxChernoffAtoms` and the identification of the limit law
  (Problem 3.2.5) in `EmpiricalProcess.Statistics.ArgmaxChernoffLaw`. Together they give
  Example 3.2.14 for the Grenander estimator
  (`MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff`).
-/

namespace EmpiricalProcess

namespace MonotoneDensity

open MeasureTheory Set Filter Topology ProbabilityTheory IntervalIndicators WindowEstimator
open scoped ENNReal NNReal

/-! ### The classical Glivenko–Cantelli theorem for half-lines, in outer probability -/

section GlivenkoCantelli

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Bracketing numbers of all half-lines** `{1_{(−∞, s]} : s ∈ ℝ}`, for every law `P` on `ℝ`:
`N_[](η, L₂(P)) ≤ ⌊2/η²⌋ + 1` (Example 2.11.16, p. 306, after the monotone reparametrization of
`[−∞, ∞]` by `[−1, 1]`). -/
theorem l2BracketingNumber_range_halfLine_le {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber P (ENNReal.ofReal η) (range halfLine) ≤
      ((⌊2 / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  have hI := l2BracketingNumber_monotoneOn_le (P := P) (Z := fun y s => halfLineIic s y)
    (by norm_num : (-1 : ℝ) ≤ 1) measurable_halfLineIic monotoneOn_halfLineIic
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIic _) (abs_halfLineIic_le _))
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIic _) (abs_halfLineIic_le _)) hη
  rw [(integral_halfLine_one_sub_neg_one P).1, mul_one] at hI
  refine (bracketingNumber_mono_set ?_).trans hI
  rintro _ ⟨s, rfl⟩
  have hm := arctan_param_bounds s
  exact ⟨⟨_, hm.1.le, hm.2.le⟩, halfLineIic_arctan s⟩

/-- **The classical Glivenko–Cantelli theorem in outer probability** (Example 3.2.14, p. 405,
consistency; Theorem 2.4.1, p. 185, through the half-line brackets): for every law `P` on `ℝ`,
`sup_s |𝔽ₙ(s) − F(s)| → 0` in outer probability, from `E*‖𝔾ₙ‖ ≤ 195 J_[](1)`
(Theorem 2.14.16, envelope `1`) and Markov's inequality. -/
theorem tendsto_measure_exists_lt_abs_halfLine {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P) {y | ∃ s,
      ε < |(n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - ∫ z, halfLine s z ∂P|}) atTop (𝓝 0) := by
  set J := l2BracketingIntegral P 1 (range halfLine) with hJdef
  have hJ : J ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_inv_sq (by norm_num) fun η hη _ =>
      l2BracketingNumber_range_halfLine_le P hη
  have hG2 : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 := by
    have h := eLpNorm_two_le_of_integral_sq_le (P := P) (memLp_const (1 : ℝ)) (B := 1)
      (by simp)
    rwa [Real.sqrt_one] at h
  have hE : ∀ n : ℕ, 0 < n → outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empProcSup P (range halfLine)) ≤ 195 * J := fun n hn =>
    outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P _ measurable_const hn one_pos hG2
      (by rintro _ ⟨s, rfl⟩; exact ⟨measurable_halfLine s, abs_halfLine_le_one s⟩)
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
        {y | ENNReal.ofReal (ε * √(n : ℝ)) ≤ empProcSup P (range halfLine) y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨s, hs'⟩ := hy
        refine le_trans ?_ (le_iSup₂_of_le (f := fun f (_ : f ∈ range halfLine) =>
          ENNReal.ofReal |empProc P f y|) (halfLine s) ⟨s, rfl⟩ le_rfl)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [empProc_eq_sqrt_mul, abs_mul, abs_of_pos hs, mul_comm ε]
        exact mul_le_mul_of_nonneg_left hs'.le hs.le
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (range halfLine)) /
        ENNReal.ofReal (ε * √(n : ℝ)) :=
        measure_le_outerLIntegral_div _ _ hc0 ENNReal.ofReal_ne_top
    _ ≤ 195 * J / ENNReal.ofReal (ε * √(n : ℝ)) := by gcongr; exact hE n hn
    _ = ENNReal.ofReal (195 * J.toReal / (ε * √(n : ℝ))) := by
        rw [ENNReal.ofReal_div_of_pos (mul_pos hε hs)]
        congr 1
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hJ, ENNReal.ofReal_ofNat]

/-- **Consistency of the switching argmax** (Example 3.2.14, p. 405: "`ĝₙ` converges to zero in
probability"), for every law `P` on `ℝ` and every parameter set `Θ ∋ t`. Write
`F(s) = P 1_{(−∞, s]}` and suppose the linear separation condition: for every `δ > 0` there is
`c > 0` with `F(s) − F(t) − a₀(s − t) ≤ −c(1 + |s − t|)` for `s ∈ Θ`, `|s − t| ≥ δ`. If `ŝₙ ∈ Θ`
eventually and `ŝₙ` maximizes `s ↦ 𝔽ₙ(s) − (a₀ + xn^{−1/3})s` over `Θ` up to `n^{−2/3}` with outer
probability tending to one, then `ŝₙ → t` in outer probability. The book derives consistency from
Theorem 3.2.5 and the concavity of `M`; here it follows from the Glivenko–Cantelli theorem
`tendsto_measure_exists_lt_abs_halfLine`, the linear term in the separation absorbing the drift
`xn^{−1/3}(s − t)`. -/
theorem tendsto_measure_le_abs_switchingArgmax_sub {t a0 x : ℝ} {Θ : Set ℝ} (htΘ : t ∈ Θ)
    (hsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ s ∈ Θ, δ ≤ |s - t| →
      ∫ z, halfLine s z ∂P - ∫ z, halfLine t z ∂P - a0 * (s - t) ≤ -(c * (1 + |s - t|)))
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (a0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (a0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P) {y | δ ≤ |sn n y - t|}) atTop
      (𝓝 0) := by
  obtain ⟨c, hc, hsepc⟩ := hsep δ hδ
  have hr := tendsto_rpow_one_third
  have h1 : ∀ᶠ n : ℕ in atTop, |x| / (n : ℝ) ^ (1 / 3 : ℝ) ≤ c / 2 := by
    filter_upwards [hr.eventually_gt_atTop (2 * |x| / c), eventually_gt_atTop 0] with n hn hn0
    have hrp := rpow_one_third_pos hn0
    rw [div_le_iff₀ hrp]
    have := (div_lt_iff₀ hc).1 hn
    nlinarith
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ c / 4 := by
    have h := (tendsto_inv_atTop_zero.comp hr).pow 2
    rw [zero_pow two_ne_zero] at h
    exact (h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c / 4))).mono fun n hn => by
      simpa only [Function.comp, one_div, inv_pow] using hn
  have hsum := hnear.add (tendsto_measure_exists_lt_abs_halfLine P
    (show 0 < c / 8 by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, h2, hsnΘ, eventually_gt_atTop 0] with n hn1 hn2 hnΘ hn0
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq] at hy
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hrp := rpow_one_third_pos hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set g := sn n y - t with hgdef
  have e1 := hA t htΘ
  have e2 := hsepc (sn n y) (hnΘ y) hy
  have e3 := abs_le.1 (hB (sn n y))
  have e4 := abs_le.1 (hB t)
  have e5 : |x / r * g| ≤ c / 2 * |g| := by
    rw [abs_mul, abs_div, abs_of_pos hrp]
    exact mul_le_mul_of_nonneg_right hn1 (abs_nonneg _)
  have e6 := neg_abs_le (x / r * g)
  have e7 : x / r * sn n y - x / r * t = x / r * g := by rw [hgdef]; ring
  have hg0 := abs_nonneg g
  nlinarith

end GlivenkoCantelli

/-! ### The separation condition for a nonincreasing density -/

section Separation

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **The centring of Example 3.2.14 is linearly separated** (p. 405: "The concavity of `M`
shows that `ĝₙ` converges to zero"). Let `P` have a Lebesgue density `p` that is nonincreasing on
an interval `I ∋ t` and differentiable at `t` with `p′(t) < 0`, and let `Φ` be its primitive. For
every `δ > 0` there is `c > 0` such that
`Φ(s) − Φ(t) − p(t)(s − t) ≤ −c(1 + |s − t|)` for all `s ∈ I` with `|s − t| ≥ δ`.

The book's `M(g) = F(t + g) − F(t) − p(t)g` is concave on `[−t, ∞)`; the proof uses only that
`p − p(t)` is nonpositive to the right of `t` and nonnegative to the left within `I`, the
expansion `M(g) = ½p′(t)g² + o(g²)`, and `F ≤ 1`. -/
theorem exists_pos_densityPrimitive_sub_le_of_antitoneOn (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {I : Set ℝ} (hI : I.OrdConnected) (hanti : AntitoneOn p I) {t d : ℝ} (htI : t ∈ I)
    (hd : HasDerivAt p d t) (hd0 : d < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ s ∈ I, δ ≤ |s - t| →
      densityPrimitive p s - densityPrimitive p t - p t * (s - t) ≤ -(c * (1 + |s - t|)) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hpt := pos_of_hasDerivAt_neg hp0 hd hd0
  obtain ⟨δT, hδT, hT⟩ := abs_densityPrimitive_sub_le hpi hd (show 0 < -d / 4 by linarith)
  set δ1 := min δ (δT / 2) with hδ1def
  have hδ1 : 0 < δ1 := lt_min hδ (by linarith)
  have hδ1δ : δ1 ≤ δ := min_le_left _ _
  have hδ1T : δ1 < δT := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set Φ := densityPrimitive p with hΦdef
  set m := -d / 4 * δ1 ^ 2 with hmdef
  have hm : 0 < m := mul_pos (by linarith) (by positivity)
  have hplus : Φ (t + δ1) - Φ t - p t * δ1 ≤ -m := by
    have e := hT δ1 (by rw [abs_of_pos hδ1]; exact hδ1T)
    have := le_abs_self (Φ (t + δ1) - Φ t - p t * δ1 - d / 2 * δ1 ^ 2)
    rw [hmdef]; linarith
  have hminus : Φ (t - δ1) - Φ t + p t * δ1 ≤ -m := by
    have e := hT (-δ1) (by rw [abs_neg, abs_of_pos hδ1]; exact hδ1T)
    have := le_abs_self (Φ (t + -δ1) - Φ t - p t * (-δ1) - d / 2 * (-δ1) ^ 2)
    rw [← sub_eq_add_neg] at e this
    rw [hmdef]; nlinarith
  have hcmp : ∀ a b, a ≤ b → (∀ u ∈ Icc a b, p u ≤ p t) → Φ b - Φ a ≤ p t * (b - a) := by
    intro a b hab hu
    have h0 : 0 ≤ ∫ u in a..b, (p t - p u) :=
      intervalIntegral.integral_nonneg hab fun u hu' => sub_nonneg.2 (hu u hu')
    rw [intervalIntegral.integral_sub intervalIntegrable_const hpi.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral_eq_sub_densityPrimitive hpi]
      at h0
    linarith
  have hcmp' : ∀ a b, a ≤ b → (∀ u ∈ Icc a b, p t ≤ p u) → p t * (b - a) ≤ Φ b - Φ a := by
    intro a b hab hu
    have h0 : 0 ≤ ∫ u in a..b, (p u - p t) :=
      intervalIntegral.integral_nonneg hab fun u hu' => sub_nonneg.2 (hu u hu')
    rw [intervalIntegral.integral_sub hpi.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral_eq_sub_densityPrimitive hpi]
      at h0
    linarith
  have hle1 : ∀ a b, a ≤ b → Φ b - Φ a ≤ 1 := by
    intro a b hab
    rw [hΦdef, ← measureReal_eq_densityPrimitive_sub hpm hp0 hP hab measurableSet_Ioc
      (Filter.EventuallyEqSet.refl _ _)]
    exact measureReal_le_one
  set G0 := 2 / p t + 1 with hG0
  have hG0pos : 0 < G0 := by positivity
  set c := min (p t / 4) (m / (1 + G0)) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ p t / 4 := min_le_left _ _
  have hc2' : c * (1 + G0) ≤ m := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨c, hc, fun s hs hst => ?_⟩
  rcases le_or_gt t s with hts | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hts)] at hst ⊢
    have hIcc : Icc t s ⊆ I := hI.out htI hs
    have hr := hcmp (t + δ1) s (by linarith) fun u hu =>
      hanti htI (hIcc ⟨by linarith [hu.1], hu.2⟩) (by linarith [hu.1])
    have hM : Φ s - Φ t - p t * (s - t) ≤ -m := by linarith
    have hM1 : Φ s - Φ t - p t * (s - t) ≤ 1 - p t * (s - t) := by linarith [hle1 t s hts]
    rcases le_or_gt (s - t) G0 with hg | hg
    · have : c * (1 + (s - t)) ≤ c * (1 + G0) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    · have h3 : c * (1 + (s - t)) ≤ p t / 4 * (1 + (s - t)) :=
        mul_le_mul_of_nonneg_right hc1 (by linarith)
      have hg' : p t * G0 < p t * (s - t) := mul_lt_mul_of_pos_left hg hpt
      have e : p t * G0 = 2 + p t := by rw [hG0, mul_add, mul_div_cancel₀ _ hpt.ne', mul_one]
      nlinarith
  · rw [abs_of_neg (sub_neg.2 hts)] at hst ⊢
    have hIcc : Icc s t ⊆ I := hI.out hs htI
    have hl := hcmp' s (t - δ1) (by linarith) fun u hu =>
      hanti (hIcc ⟨hu.1, by linarith [hu.2]⟩) htI (by linarith [hu.2])
    have hM : Φ s - Φ t - p t * (s - t) ≤ -m := by linarith
    have hg : t - s ≤ G0 := by
      have h1 := hle1 s t hts.le
      have h4 : p t * (t - s) ≤ 1 := by linarith
      have h2 : t - s ≤ 1 / p t := by rw [le_div_iff₀ hpt]; linarith
      have h3 : 1 / p t ≤ 2 / p t := div_le_div_of_nonneg_right (by norm_num) hpt.le
      linarith
    have : c * (1 + -(s - t)) ≤ c * (1 + G0) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith

end Separation

/-! ### Example 3.2.14 on a global parameter set -/

section Global

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Example 3.2.14 with every step of the argmax argument derived** (monotone densities;
van der Vaart and Wellner (2023), pp. 403–405). Let `X₁, X₂, …` be i.i.d. with a Lebesgue
density `p` that is nonincreasing on an interval `I` and differentiable at `t` with
`p′(t) = d < 0`, fix `x ∈ ℝ`, and let `Θ ⊆ I` be a neighbourhood of `t`. If `ŝₙ ∈ Θ` eventually
and `ŝₙ` maximizes `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over `Θ` up to `o_P(n^{−2/3})`, then
`n^{1/3}(ŝₙ − t)` converges in distribution to a measurable point of maximum `ĥ`, almost surely,
of `h ↦ G(h) + ½dh² − xh` (a.s. unique by Proposition A.2.25, not stated here), where `G` is a
two-sided Brownian motion with variance parameter `p(t)` (the book's `√f(t) Z(h)`).

The tightness of `n^{1/3}(ŝₙ − t)` (p. 405) is derived: consistency from
`tendsto_measure_le_abs_switchingArgmax_sub` and
`exists_pos_densityPrimitive_sub_le_of_antitoneOn`, then the rate of
`boundedOuterProb_rate_switchingArgmax_Icc` for the truncation of `ŝₙ` to a small window around
`t`; the rest is `weakConv_switchingArgmax`.

**Compared with the book**: `p` nonincreasing on `I ⊇ Θ` instead of on `[0, ∞)` with
`Θ = [0, ∞)` (`weakConv_switchingArgmax_of_antitoneOn_Ici` is the book's form); near maximizers
instead of the largest maximizer; consistency is proved directly rather than by Theorem 3.2.5
with `d(g, 0)² = −M(g)`. -/
theorem weakConv_switchingArgmax_of_antitoneOn (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {I : Set ℝ} (hI : I.OrdConnected)
    (hanti : AntitoneOn p I) {t d : ℝ} (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ)
    {Θ : Set ℝ} (hΘ : Θ ∈ 𝓝 t) (hΘI : Θ ⊆ I)
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (p t)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * d * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * d * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  classical
  have htΘ : t ∈ Θ := mem_of_mem_nhds hΘ
  -- consistency
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | δ ≤ |sn n y - t|}) atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_measure_le_abs_switchingArgmax_sub P htΘ (fun δ' hδ' => ?_) hsnΘ
      (hnear 1 one_pos) hδ
    obtain ⟨c, hc, h⟩ := exists_pos_densityPrimitive_sub_le_of_antitoneOn hpm hp0 hP hI hanti
      (hΘI htΘ) hd hd0 hδ'
    refine ⟨c, hc, fun s hs hst => ?_⟩
    rw [integral_halfLine_sub hpm hp0 hP]
    exact h s (hΘI hs) hst
  -- the truncation to a small window
  obtain ⟨δ0, hδ0, hrate⟩ := boundedOuterProb_rate_switchingArgmax_Icc hpm hp0 hP hd hd0 x
  obtain ⟨εΘ, hεΘ, hballΘ⟩ := Metric.mem_nhds_iff.1 hΘ
  set δ := min δ0 (εΘ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hδε : δ ≤ εΘ / 2 := min_le_right _ _
  have hIccΘ : Icc (t - δ) (t + δ) ⊆ Θ := fun s hs => hballΘ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  set sn' : ∀ n, (Fin n → ℝ) → ℝ := fun n y =>
    if sn n y ∈ Icc (t - δ) (t + δ) then sn n y else t with hsn'def
  have hsn' : ∀ n y, sn' n y ∈ Icc (t - δ) (t + δ) := fun n y => by
    simp only [hsn'def]
    split_ifs with h
    · exact h
    · exact ⟨by linarith, by linarith⟩
  have hdich : ∀ n y, sn' n y = sn n y ∨ δ ≤ |sn n y - t| := fun n y => by
    by_cases h : sn n y ∈ Icc (t - δ) (t + δ)
    · left; simp only [hsn'def, ite_eq_left h]
    · right
      simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Icc (t - δ) (t + δ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn' n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn' n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0) := by
    intro ε hε
    have hsum := (hnear ε hε).add (hcons δ hδ)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
    obtain ⟨s, hs, hlt⟩ := hy
    rcases hdich n y with h | h
    · left
      rw [h] at hlt
      exact ⟨s, hIccΘ hs, hlt⟩
    · right; exact h
  have hr' := hrate δ hδ (min_le_left _ _) sn' hsn' hnear'
  -- the rate transfers back to `ŝₙ`
  have hr : MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => (n : ℝ) ^ (1 / 3 : ℝ) * |sn n y - t| := by
    intro ε hε
    obtain ⟨K, hK⟩ := hr' (ε / 2) (half_pos hε)
    have hc := (hcons δ hδ).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))
    refine ⟨K, ?_⟩
    filter_upwards [hK, hc] with n hn1 hn2
    calc _ ≤ Measure.pi (fun _ : Fin n => P)
          {y | K < |((n : ℝ) ^ (1 / 3 : ℝ) * |sn' n y - t|)|} +
          Measure.pi (fun _ : Fin n => P) {y | δ ≤ |sn n y - t|} := by
          refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
          rcases hdich n y with h | h
          · left
            simp only [mem_ofPred_eq] at hy ⊢
            rw [h]; exact hy
          · right; exact h
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn1 hn2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  exact weakConv_switchingArgmax hpm hp0 hP hd hd0 x hΘ hsnΘ hnear
    (fun ε hε => ArgmaxLimits.tight_smul_sub_of_boundedOuterProb
      ((eventually_gt_atTop 0).mono fun n hn => (rpow_one_third_pos hn).le)
      (by simpa only [Real.norm_eq_abs] using hr) ε hε)

/-- **Example 3.2.14, the book's form** (pp. 403–405). Let `X₁, X₂, …` be i.i.d. with a Lebesgue
density `p` nonincreasing on `[0, ∞)`, differentiable at `t > 0` with `p′(t) = d < 0`, and fix
`x ∈ ℝ`. If `ŝₙ ≥ 0` maximizes `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over `s ≥ 0` up to
`o_P(n^{−2/3})` (for instance the book's `ŝₙ(p(t) + xn^{−1/3})`, whenever it exists), then
`n^{1/3}(ŝₙ − t)` converges in distribution to a measurable point of maximum `ĥ` of
`h ↦ G(h) + ½dh² − xh`, `G` a two-sided Brownian motion with variance parameter `p(t)`.

**Compared with the book**: the support of `P` is not restricted to `[0, ∞)`; near maximizers
are allowed. The switching relation and the Grenander estimator are in
`EmpiricalProcess.Statistics.ArgmaxGrenander` (`tendsto_measure_grenanderEstimator_lt_chernoff`,
with the exponential example `tendsto_measure_grenanderEstimator_lt_chernoff_exponential`). -/
theorem weakConv_switchingArgmax_of_antitoneOn_Ici (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (hanti : AntitoneOn p (Ici 0))
    {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ)
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsn : ∀ n y, sn n y ∈ Ici (0 : ℝ))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Ici (0 : ℝ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (p t)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * d * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * d * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) :=
  weakConv_switchingArgmax_of_antitoneOn hpm hp0 hP ordConnected_Ici hanti hd hd0 x
    (Ici_mem_nhds ht) subset_rfl (Eventually.of_forall hsn) hnear

end Global

/-! ### Non-vacuity: the standard exponential law -/

section Exponential

/-- For `a > 0` the criterion `s ↦ 𝔽ₙ(s) − a s` attains its maximum over `s ≥ 0`: it is
nonincreasing beyond `∑ᵢ |yᵢ|`, and attains its maximum on the compact `[0, ∑ᵢ |yᵢ|]`. -/
theorem exists_isMaxOn_switchingCrit_Ici {n : ℕ} (y : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ s, 0 ≤ s ∧ ∀ s', 0 ≤ s' →
      (n : ℝ)⁻¹ * ∑ i, halfLine s' (y i) - a * s' ≤ (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - a * s := by
  set M := ∑ i, |y i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨s, hs, hmax⟩ := exists_isMaxOn_switchingCrit y a (isCompact_Icc (a := 0) (b := M))
    (nonempty_Icc.2 hM0)
  refine ⟨s, hs.1, fun s' hs' => ?_⟩
  rcases le_or_gt s' M with h | h
  · exact hmax s' ⟨hs', h⟩
  · have hyM : ∀ i, y i ≤ M := fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |y i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have e : ∑ i, halfLine s' (y i) = ∑ i, halfLine M (y i) := Finset.sum_congr rfl fun i _ => by
      simp only [halfLine, indicator_of_mem (show y i ∈ Iic s' from (hyM i).trans h.le),
        indicator_of_mem (show y i ∈ Iic M from hyM i)]
    have h1 := hmax M ⟨hM0, le_rfl⟩
    rw [e]
    have : a * M ≤ a * s' := mul_le_mul_of_nonneg_left h.le ha.le
    linarith

/-- The standard exponential density: `exponentialPDFReal 1 x = e^{−x} 1{x ≥ 0}`. -/
theorem exponentialPDFReal_one_eq (x : ℝ) :
    exponentialPDFReal 1 x = if 0 ≤ x then Real.exp (-x) else 0 := by
  simp [exponentialPDFReal, gammaPDFReal]

/-- The standard exponential density is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_exponentialPDFReal_one : AntitoneOn (exponentialPDFReal 1) (Ici 0) := by
  intro a ha b hb hab
  simp only [exponentialPDFReal_one_eq, ite_eq_left (show (0 : ℝ) ≤ a from ha),
    ite_eq_left (show (0 : ℝ) ≤ b from hb)]
  exact Real.exp_le_exp.2 (neg_le_neg hab)

/-- The standard exponential density has derivative `−e^{−x}` at every `x > 0`. -/
theorem hasDerivAt_exponentialPDFReal_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (exponentialPDFReal 1) (-Real.exp (-x)) x := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  rw [mul_neg_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with u hu
  rw [exponentialPDFReal_one_eq, ite_eq_left (le_of_lt hu)]

/-- **Non-vacuity of `weakConv_switchingArgmax_of_antitoneOn_Ici`** (Example 3.2.14 for the
standard exponential law at `t = 1`: `p(1) = e^{−1}`, `p′(1) = −e^{−1}`). For every `x` there are
exact maximizers `ŝₙ ≥ 0` of `s ↦ 𝔽ₙ(s) − (e^{−1} + xn^{−1/3})s` over `s ≥ 0` for every `n`
with `e^{−1} + xn^{−1/3} > 0`, which holds for all sufficiently large `n`, and
`n^{1/3}(ŝₙ − 1)` converges in distribution to a maximizer of `G(h) − ½e^{−1}h² − xh`, `G` a
two-sided Brownian motion with variance parameter `e^{−1}`. -/
theorem weakConv_switchingArgmax_exponential (x : ℝ) :
    ∃ sn : ∀ n, (Fin n → ℝ) → ℝ, (∀ n y, 0 ≤ sn n y) ∧
    (∀ᶠ n : ℕ in atTop, 0 < Real.exp (-1) + x / (n : ℝ) ^ (1 / 3 : ℝ)) ∧
    (∀ n : ℕ, 0 < Real.exp (-1) + x / (n : ℝ) ^ (1 / 3 : ℝ) → ∀ y s, 0 ≤ s →
      (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (Real.exp (-1) + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s ≤
        (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (Real.exp (-1) + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y) ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (Real.exp (-1))) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * (-Real.exp (-1)) * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * (-Real.exp (-1)) * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => expMeasure 1)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - 1)) atTop (P'.map hl) := by
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hp1 : exponentialPDFReal 1 1 = Real.exp (-1) := by
    rw [exponentialPDFReal_one_eq, ite_eq_left zero_le_one]
  have hd := hasDerivAt_exponentialPDFReal_one (x := 1) one_pos
  set a : ℕ → ℝ := fun n => exponentialPDFReal 1 1 + x / (n : ℝ) ^ (1 / 3 : ℝ) with hadef
  have hapos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    have he := Real.exp_pos (-1)
    filter_upwards [tendsto_rpow_one_third.eventually_gt_atTop (|x| / Real.exp (-1)),
      eventually_gt_atTop 0] with n hn hn0
    have hr := rpow_one_third_pos hn0
    have h1 := (div_lt_iff₀ he).1 hn
    have h3 : |x| / (n : ℝ) ^ (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [div_lt_iff₀ hr]; linarith
    have h2 : -|x| / (n : ℝ) ^ (1 / 3 : ℝ) ≤ x / (n : ℝ) ^ (1 / 3 : ℝ) := by
      gcongr; exact neg_abs_le x
    rw [neg_div] at h2
    simp only [hadef, hp1]
    linarith
  let sn : ∀ n, (Fin n → ℝ) → ℝ := fun n y =>
    if h : 0 < a n then (exists_isMaxOn_switchingCrit_Ici y h).choose else 0
  have hsn0 : ∀ n y, 0 ≤ sn n y := by
    intro n y
    simp only [sn]
    split_ifs with h
    · exact (exists_isMaxOn_switchingCrit_Ici y h).choose_spec.1
    · exact le_rfl
  have hsnmax : ∀ n, 0 < a n → ∀ y s, 0 ≤ s →
      (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - a n * s ≤
        (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) - a n * sn n y := by
    intro n h y s hs
    simp only [sn, dite_eq_left h]
    exact (exists_isMaxOn_switchingCrit_Ici y h).choose_spec.2 s hs
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi
      (fun _ : Fin n => expMeasure 1) {y | ∃ s ∈ Ici (0 : ℝ),
        (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (exponentialPDFReal 1 1 + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) -
          (exponentialPDFReal 1 1 + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hapos] with n hn
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, hs, hlt⟩ := hy
    have h1 := hsnmax n hn y s hs
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    simp only [hadef] at h1
    exact absurd hlt (not_lt.2 (by linarith))
  obtain ⟨Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩ :=
    weakConv_switchingArgmax_of_antitoneOn_Ici (P := expMeasure 1)
      (measurable_exponentialPDFReal 1) (exponentialPDFReal_nonneg one_pos) rfl
      antitoneOn_exponentialPDFReal_one one_pos hd (neg_neg_of_pos (Real.exp_pos _)) x
      hsn0 hnear
  rw [hp1] at h3
  refine ⟨sn, hsn0, ?_, ?_, Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩
  · filter_upwards [hapos] with n hn
    simpa only [hadef, hp1] using hn
  · intro n hn y s hs
    have hn' : 0 < a n := by simpa only [hadef, hp1] using hn
    have := hsnmax n hn' y s hs
    simpa only [hadef, hp1] using this

end Exponential

end MonotoneDensity

end EmpiricalProcess
