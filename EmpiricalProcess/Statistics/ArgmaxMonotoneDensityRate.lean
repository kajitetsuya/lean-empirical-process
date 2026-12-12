/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensity

/-!
# Example 3.2.14 with the tightness derived (localized parameter set)

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405).
`MonotoneDensity.weakConv_switchingArgmax` takes the tightness of `ĥₙ = n^{1/3}(ŝₙ − t)` as a
hypothesis. The book proves it on p. 405 by Theorem 3.2.5 with the criterion
`Mₙ(g) = (ℙₙ − P)(1_{[0,t+g]} − 1_{[0,t]}) + F(t+g) − F(t) − f(t)g − xgn^{−1/3}`, the centring
`M(g) = F(t+g) − F(t) − f(t)g` and `φₙ(δ) = √δ + δn^{1/6}`. This file carries out that argument
when the maximization is over a small compact window `Θ = [t − δ, t + δ]`, where
`M(g) ≤ −c g²` holds on all of `Θ` (from `p′(t) < 0`), so that no consistency step is needed.

## Main declarations

* `pos_add_of_hasDerivAt_sub_neg`: the variance parameter `p(θ₀ + α) + p(θ₀ + β)` of
  Example 3.2.13 is positive under the hypotheses of `WindowEstimator.weakConv_windowEstimator`.
* `outerLIntegral_add_const_le`: `E*(T + c) ≤ E*T + c` on a probability space.
* `outerLIntegral_empProcSup_halfLine_le`: `E*‖𝔾ₙ‖ ≲ √w` over the localized half-line classes
  of radius `w` (Theorem 2.14.16).
* `boundedOuterProb_rate_switchingArgmax_Icc`: `n^{1/3}|ŝₙ − t| = O*_P(1)` (Theorem 3.2.5 in the
  general form `MEstimators.boundedOuterProb_rate_mul_dist_general`, with `n`-dependent `φₙ`).
* `exists_pos_forall_weakConv_switchingArgmax_Icc`: **Example 3.2.14 on a localized parameter
  set, with every step of the argmax argument derived**: there is `δ₀ > 0` such that for every
  `0 < δ ≤ δ₀` and every near maximizer `ŝₙ` of `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over
  `[t − δ, t + δ]`, `n^{1/3}(ŝₙ − t) ⇝ argmax_h {G(h) + ½p′(t)h² − xh}`.
* `weakConv_switchingArgmax_epanechnikov`: non-vacuity, for the Epanechnikov density at
  `t = 1/2` with exact maximizers (`exists_isMaxOn_switchingCrit`).

## Compared with the book

* The parameter set is `[t − δ, t + δ]` for `δ` below a threshold depending on `p` (the book:
  `s ≥ 0`). The book's global version needs consistency of `ŝₙ`, which it obtains from
  Theorem 3.2.5 with `d(g, 0) = √(−M(g))` and the concavity of `F` on `[0, ∞)`; the global
  version, with consistency proved directly, is in
  `EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal`.
* Only differentiability of `p` at `t` with `p′(t) < 0` is used.

## Not formalized

* Nothing further in this file. The switching relation, the Grenander estimator and the final
  Chernoff form are in `EmpiricalProcess.Statistics.ArgmaxGrenander`, Problem 3.2.5 in
  `EmpiricalProcess.Statistics.ArgmaxChernoffLaw`, and the Grenander estimator as the maximum
  likelihood estimator in `EmpiricalProcess.Statistics.ArgmaxGrenanderMLE`.
-/

namespace EmpiricalProcess

namespace MonotoneDensity

open MeasureTheory Set Filter Topology ProbabilityTheory IntervalIndicators WindowEstimator
open scoped ENNReal NNReal

/-- In Example 3.2.13 the variance parameter `p(θ₀ + α) + p(θ₀ + β)` is positive: a nonnegative
density vanishing at both ends would have zero derivatives there, contradicting
`p′(θ₀ + β) − p′(θ₀ + α) < 0`. -/
theorem pos_add_of_hasDerivAt_sub_neg {p : ℝ → ℝ} (hp0 : ∀ x, 0 ≤ p x) {c1 c2 d1 d2 : ℝ}
    (hd1 : HasDerivAt p d1 c1) (hd2 : HasDerivAt p d2 c2) (hV : d2 - d1 < 0) :
    0 < p c1 + p c2 := by
  by_contra h
  have h1 : p c1 = 0 := le_antisymm (by linarith [hp0 c2]) (hp0 c1)
  have h2 : p c2 = 0 := le_antisymm (by linarith [hp0 c1]) (hp0 c2)
  have m1 : IsLocalMin p c1 := Eventually.of_forall fun y => by rw [h1]; exact hp0 y
  have m2 : IsLocalMin p c2 := Eventually.of_forall fun y => by rw [h2]; exact hp0 y
  have := m1.hasDerivAt_eq_zero hd1
  have := m2.hasDerivAt_eq_zero hd2
  linarith

/-- `E*(T + c) ≤ E*T + c` on a probability space. -/
theorem outerLIntegral_add_const_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    outerLIntegral μ (fun ω => T ω + c) ≤ outerLIntegral μ T + c := by
  calc outerLIntegral μ (fun ω => T ω + c) ≤ ∫⁻ ω, (measurableCover μ T ω + c) ∂μ :=
        outerLIntegral_le_lintegral ((measurable_measurableCover μ T).add measurable_const)
          fun ω => add_le_add (le_measurableCover μ T ω) le_rfl
    _ = outerLIntegral μ T + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          outerLIntegral_eq_lintegral_measurableCover]

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **The modulus bound for the half-line classes** (Example 3.2.14, p. 405: "The bracketing
entropy integral of the class `{1_{[0,t+g]} − 1_{[0,t]} : |g| < δ}` is bounded uniformly in `δ`
and the envelopes satisfy `P M_δ² ≲ δ`"; Theorem 2.14.16): if `Φ` is `C`-Lipschitz on
`[t − w₀, t + w₀]`, then for `0 < w ≤ w₀`, `n ≥ 1` and every
`S ⊆ {1_{(−∞, s]} − 1_{(−∞, t]} : |s − t| ≤ w}`,
`E*‖𝔾ₙ‖_S ≤ 195 √(2C) B √w`, `B = ∫₀¹ √(1 + log(⌊8/u²⌋ + 1)) du`. -/
theorem outerLIntegral_empProcSup_halfLine_le (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t C w0 : ℝ} (hC : 0 < C)
    (hL : ∀ a b, |a - t| ≤ w0 → |b - t| ≤ w0 →
      |densityPrimitive p b - densityPrimitive p a| ≤ C * |b - a|)
    {w : ℝ} (hw : 0 < w) (hww : w ≤ w0) {n : ℕ} (hn : 0 < n) {S : Set (ℝ → ℝ)}
    (hS : S ⊆ (fun s => halfLine s - halfLine t) '' Icc (t - w) (t + w)) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P S) ≤
      ENNReal.ofReal (195 * √(2 * C) * (∫⁻ u in Ioc (0 : ℝ) 1,
        entropyIntegrand (((⌊8 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞))).toReal * √w) := by
  set B := ∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand (((⌊8 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) with hBdef
  have hB : B ≠ ⊤ := lintegral_entropyIntegrand_ne_top_of_le_inv_sq (by norm_num)
    fun _ _ _ => le_rfl
  set A := √(2 * C) with hAdef
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hρ : 0 < A * √w := mul_pos hA (Real.sqrt_pos.2 hw)
  have hV : P.real (Ioc (t - w) (t + w)) ≤ 2 * C * w := by
    have h := (measureReal_window_le (θ0 := t) (γ := 0) hpm hp0 hP
      (fun a b ha hb => hL a b (by simpa using ha) (by simpa using hb)) hw.le hww).1
    simpa using h
  have hG2 : eLpNorm ((Ioc (t - w) (t + w)).indicator (1 : ℝ → ℝ)) 2 P ≤
      ENNReal.ofReal (A * √w) := by
    refine (eLpNorm_two_le_of_integral_sq_le (memLp_indicator_one P measurableSet_Ioc)
      (B := 2 * C * w) ?_).trans (le_of_eq (by
        rw [hAdef, ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C by positivity), mul_assoc]))
    rw [integral_indicator_one_sq P measurableSet_Ioc]
    exact hV
  have h𝓕 : ∀ f ∈ S, Measurable f ∧ ∀ x, |f x| ≤ (Ioc (t - w) (t + w)).indicator 1 x := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := hS hf
    refine ⟨(measurable_halfLine _).sub (measurable_halfLine _), fun x => ?_⟩
    exact abs_halfLine_sub_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) x
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P S
    (measurable_indicator_one measurableSet_Ioc) hn hρ hG2 h𝓕).trans ?_
  have hJ : l2BracketingIntegral P (A * √w) S ≤ ENNReal.ofReal (A * √w) * B := by
    unfold l2BracketingIntegral bracketingIntegral
    rw [show A * √w = A * √w * 1 by ring, setLIntegral_Ioc_mul _ hρ, mul_one]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
    refine entropyIntegrand_mono ?_
    have h := l2BracketingNumber_halfLine_sub_le P t (show t - w ≤ t + w by linarith) hV
      (mul_pos hρ hu.1) hS
    have harg : 8 * (2 * C * w) / (A * √w * u) ^ 2 = 8 / u ^ 2 := by
      rw [mul_pow, mul_pow, hAdef, Real.sq_sqrt (by positivity), Real.sq_sqrt hw.le]
      have hu0 : u ≠ 0 := hu.1.ne'
      field_simp
    rwa [harg] at h
  calc 195 * l2BracketingIntegral P (A * √w) S ≤ 195 * (ENNReal.ofReal (A * √w) * B) :=
        mul_le_mul_right hJ _
    _ = ENNReal.ofReal (195 * A * B.toReal * √w) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hB]
        rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_ofNat 195,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- `√x / x^{1/3} = x^{1/6}` for `x > 0`. -/
theorem sqrt_div_rpow_one_third {x : ℝ} (hx : 0 < x) :
    √x / x ^ (1 / 3 : ℝ) = x ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx]; norm_num

/-- `x^{1/3} x^{1/6} = √x` for `x > 0`. -/
theorem rpow_one_third_mul_rpow_one_sixth {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = √x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num

/-- **The `n^{1/3}`-rate for the switching argmax on a localized window** (Example 3.2.14,
p. 405: Theorem 3.2.5 with `φₙ(δ) = √δ + δn^{1/6}`). Let `p` be differentiable at `t` with
`p′(t) = d < 0`. There is `δ₀ > 0` such that for `0 < δ ≤ δ₀` and every `ŝₙ ∈ [t − δ, t + δ]`
nearly maximizing `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over `[t − δ, t + δ]` up to
`o_P(n^{−2/3})`, `n^{1/3}|ŝₙ − t| = O*_P(1)`. -/
theorem boundedOuterProb_rate_switchingArgmax_Icc (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t d : ℝ}
    (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ) : ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 →
      ∀ sn : ∀ n, (Fin n → ℝ) → ℝ, (∀ n y, sn n y ∈ Icc (t - δ) (t + δ)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | ∃ s ∈ Icc (t - δ) (t + δ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
            (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0)) →
      MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
        fun n y => (n : ℝ) ^ (1 / 3 : ℝ) * |sn n y - t| := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  obtain ⟨δT, hδT, hT⟩ := abs_densityPrimitive_sub_le hpi hd (show 0 < -d / 4 by linarith)
  obtain ⟨C, w0, hC, hw0, hL⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hd.continuousAt
  refine ⟨min δT w0 / 2, by positivity, fun δ hδ hδ0 sn hsn hnear => ?_⟩
  have hδT' : δ < δT := by linarith [min_le_left δT w0]
  have hδw : δ ≤ w0 := by linarith [min_le_right δT w0]
  set Θ := Icc (t - δ) (t + δ) with hΘdef
  have htΘ : t ∈ Θ := ⟨by linarith, by linarith⟩
  set K := 195 * √(2 * C) * (∫⁻ u in Ioc (0 : ℝ) 1,
    entropyIntegrand (((⌊8 / u ^ 2⌋₊ + 1 : ℕ) : ℕ∞))).toReal with hKdef
  have hK : 0 ≤ K := by positivity
  set Cm := 2 * max K |x| with hCmdef
  set Mn : ∀ n, (Fin n → ℝ) → Θ → ℝ := fun n y θ =>
    (n : ℝ)⁻¹ * ∑ i, halfLine θ (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * θ with hMndef
  set Mb : ∀ n, (Fin n → ℝ) → Θ → ℝ := fun _ _ θ => ∫ z, halfLine θ z ∂P - p t * θ
    with hMbdef
  have hr : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => rpow_one_third_pos hn
  have h := MEstimators.boundedOuterProb_rate_mul_dist_general
    (fun n => Measure.pi fun _ : Fin n => P) Mn Mb (fun _ _ θ => |(θ : ℝ) - t|)
    (fun _ => ⟨t, htΘ⟩) (Eventually.of_forall fun _ _ _ => abs_nonneg _)
    (fun n y => ⟨sn n y, hsn n y⟩) (fun n => (n : ℝ) ^ (1 / 3 : ℝ)) (fun n => √(n : ℝ))
    (fun n δ' => (√δ' + δ' * (n : ℝ) ^ (1 / 6 : ℝ)) / 2) (α := 1) (c := -d / 4) (C := Cm)
    (η0 := ⊤) (by norm_num) (by linarith) (by positivity) hr
    ((eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)) ?_ ?_ ?_ ?_
    ?_ ?_
  · exact h
  · -- the drift
    refine Eventually.of_forall fun _ _ θ _ => ?_
    have hθ := θ.2
    have hk : |(θ : ℝ) - t| < δT := by
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    have e := hT ((θ : ℝ) - t) hk
    rw [add_sub_cancel] at e
    simp only [hMbdef]
    have hI := integral_halfLine_sub hpm hp0 hP (θ : ℝ) t
    rw [sq_abs]
    have e' := le_abs_self (densityPrimitive p θ - densityPrimitive p t - p t * ((θ : ℝ) - t) -
      d / 2 * ((θ : ℝ) - t) ^ 2)
    nlinarith [sq_nonneg ((θ : ℝ) - t)]
  · -- the modulus
    filter_upwards [eventually_gt_atTop 0] with n hn δ' hδ' _
    have hrpos := rpow_one_third_pos hn
    have hδ'0 : 0 < δ' := lt_trans (one_div_pos.2 hrpos) hδ'
    set w := min δ' δ with hwdef
    have hw : 0 < w := lt_min hδ'0 hδ
    set S : Set (ℝ → ℝ) := (fun θ : Θ => halfLine θ - halfLine t) '' {θ | |(θ : ℝ) - t| < δ'}
      with hSdef
    have hS : S ⊆ (fun s => halfLine s - halfLine t) '' Icc (t - w) (t + w) := by
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 : |(θ : ℝ) - t| < δ' := hθ
      have h2 := θ.2
      refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
      · have := (abs_lt.1 h1).1
        rcases min_cases δ' δ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hwdef, hm] <;> linarith [h2.1]
      · have := (abs_lt.1 h1).2
        rcases min_cases δ' δ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hwdef, hm] <;> linarith [h2.2]
    have hE := outerLIntegral_empProcSup_halfLine_le hpm hp0 hP hC hL hw
      ((min_le_right _ _).trans hδw) hn hS
    have hsn6 := sqrt_div_rpow_one_third (show (0 : ℝ) < n by exact_mod_cast hn)
    set b := |x| * (n : ℝ) ^ (1 / 6 : ℝ) * δ' with hbdef
    have hpt : ∀ y : Fin n → ℝ, ENNReal.ofReal √(n : ℝ) *
        MEstimators.locSup (fun θ => Mn n y θ - Mb n y θ) (fun θ : Θ => |(θ : ℝ) - t|)
          ⟨t, htΘ⟩ δ' ≤ empProcSup P S y + ENNReal.ofReal b := by
      intro y
      unfold MEstimators.locSup
      rw [ENNReal.mul_iSup]
      refine iSup_le fun θ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hθ => ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      have hemp : empProc P (halfLine θ - halfLine t) y = √(n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i, halfLine θ (y i) - ∫ z, halfLine θ z ∂P) -
            ((n : ℝ)⁻¹ * ∑ i, halfLine t (y i) - ∫ z, halfLine t z ∂P)) := by
        rw [empProc_eq_sqrt_mul]
        simp only [Pi.sub_apply]
        rw [integral_sub (integrable_halfLine P _) (integrable_halfLine P _),
          Finset.sum_sub_distrib]
        ring
      have hW : Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩) =
          (((n : ℝ)⁻¹ * ∑ i, halfLine θ (y i) - ∫ z, halfLine θ z ∂P) -
            ((n : ℝ)⁻¹ * ∑ i, halfLine t (y i) - ∫ z, halfLine t z ∂P)) -
          x / (n : ℝ) ^ (1 / 3 : ℝ) * ((θ : ℝ) - t) := by
        simp only [hMndef, hMbdef]; ring
      have hθ' : |(θ : ℝ) - t| < δ' := hθ
      have hreal : √(n : ℝ) * |Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩)| ≤
          |empProc P (halfLine θ - halfLine t) y| + b := by
        rw [hW, hemp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := abs_sub (((n : ℝ)⁻¹ * ∑ i, halfLine θ (y i) - ∫ z, halfLine θ z ∂P) -
            ((n : ℝ)⁻¹ * ∑ i, halfLine t (y i) - ∫ z, halfLine t z ∂P))
          (x / (n : ℝ) ^ (1 / 3 : ℝ) * ((θ : ℝ) - t))
        have h2 : √(n : ℝ) * |x / (n : ℝ) ^ (1 / 3 : ℝ) * ((θ : ℝ) - t)| ≤ b := by
          rw [abs_mul, abs_div, abs_of_pos hrpos, hbdef, ← hsn6]
          have : √(n : ℝ) * (|x| / (n : ℝ) ^ (1 / 3 : ℝ) * |(θ : ℝ) - t|) =
              |x| * (√(n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * |(θ : ℝ) - t| := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hθ'.le (by positivity)
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      calc ENNReal.ofReal (√(n : ℝ) *
            |Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩)|)
          ≤ ENNReal.ofReal (|empProc P (halfLine θ - halfLine t) y| + b) :=
            ENNReal.ofReal_le_ofReal hreal
        _ ≤ ENNReal.ofReal |empProc P (halfLine θ - halfLine t) y| + ENNReal.ofReal b :=
            ENNReal.ofReal_add_le
        _ ≤ empProcSup P S y + ENNReal.ofReal b := by
            gcongr
            exact le_iSup₂_of_le (f := fun f (_ : f ∈ S) => ENNReal.ofReal |empProc P f y|)
              (halfLine θ - halfLine t) ⟨θ, hθ, rfl⟩ le_rfl
    have hwδ' : √w ≤ √δ' := Real.sqrt_le_sqrt (min_le_left _ _)
    calc _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P)
          (fun y => empProcSup P S y + ENNReal.ofReal b) := outerLIntegral_mono hpt
      _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P S) +
          ENNReal.ofReal b := outerLIntegral_add_const_le _ _ _
      _ ≤ ENNReal.ofReal (K * √w) + ENNReal.ofReal b := by gcongr
      _ = ENNReal.ofReal (K * √w + b) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (Cm * ((√δ' + δ' * (n : ℝ) ^ (1 / 6 : ℝ)) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hm1 : K ≤ max K |x| := le_max_left _ _
          have hm2 : |x| ≤ max K |x| := le_max_right _ _
          have h6 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
          have e1 : K * √w ≤ max K |x| * √δ' :=
            mul_le_mul hm1 hwδ' (Real.sqrt_nonneg _) (le_trans hK hm1)
          have e2 : b ≤ max K |x| * (δ' * (n : ℝ) ^ (1 / 6 : ℝ)) := by
            rw [hbdef, show |x| * (n : ℝ) ^ (1 / 6 : ℝ) * δ' = |x| * (δ' * (n : ℝ) ^ (1 / 6 : ℝ))
              by ring]
            exact mul_le_mul_of_nonneg_right hm2 (by positivity)
          rw [hCmdef]
          linarith
  · -- scaling
    filter_upwards [hr] with n hn s hs
    rw [Real.rpow_one, Real.sqrt_mul (by linarith)]
    have h1 : √s ≤ s := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : 0 ≤ √(1 / (n : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 0 ≤ 1 / (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2
    nlinarith
  · -- `rₙ² φₙ(1/rₙ) = √n`
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hrpos := rpow_one_third_pos hn
    have e1 := rpow_one_third_sq_mul_sqrt hx
    have e2 := rpow_one_third_mul_rpow_one_sixth hx
    have e3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (1 / (n : ℝ) ^ (1 / 3 : ℝ) *
        (n : ℝ) ^ (1 / 6 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      field_simp
    have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((√(1 / (n : ℝ) ^ (1 / 3 : ℝ)) +
        1 / (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) / 2) = √(n : ℝ) := by
      rw [mul_div_assoc', mul_add, e1, e3, e2]; ring
    exact this.le
  · -- near maximization
    intro e he
    refine ⟨1, ?_⟩
    filter_upwards [MEstimators.eventually_le_ofReal_of_tendsto (hnear 1 one_pos) he, hr]
      with n hn hrn
    refine le_trans (measure_mono fun y hy => ?_) hn
    simp only [mem_ofPred_eq] at hy ⊢
    rw [abs_of_nonneg (le_max_left _ _), lt_max_iff] at hy
    rcases hy with hy | hy
    · linarith
    refine ⟨t, htΘ, ?_⟩
    have hr2 : 0 < ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    have : 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n y ⟨t, htΘ⟩ - Mn n y ⟨sn n y, hsn n y⟩ := by
      rw [div_lt_iff₀ hr2]; linarith
    simp only [hMndef] at this
    linarith
  · -- no consistency is needed on the window
    intro e _
    refine Eventually.of_forall fun n => ?_
    have : {ω : Fin n → ℝ | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (4 * |sn n ω - t|)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, top_le_iff, ENNReal.ofReal_ne_top, mem_empty_iff_false]
    simp only at this ⊢
    rw [this, measure_empty]
    exact zero_le

/-- **Example 3.2.14 on a localized parameter set, with every step of the argmax argument
derived** (pp. 403–405; the switching relation and the Grenander estimator are in
`EmpiricalProcess.Statistics.ArgmaxGrenander`, Problem 3.2.5 in
`EmpiricalProcess.Statistics.ArgmaxChernoffLaw`; the global version over `s ≥ 0` is
`weakConv_switchingArgmax_of_antitoneOn_Ici`).
Let `X₁, X₂, …` be i.i.d. with a Lebesgue density `p` differentiable at `t` with `p′(t) = d < 0`,
and fix `x ∈ ℝ`. There is `δ₀ > 0` such that for every `0 < δ ≤ δ₀` and every
`ŝₙ ∈ [t − δ, t + δ]` maximizing `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over `[t − δ, t + δ]` up to
`o_P(n^{−2/3})`, `n^{1/3}(ŝₙ − t)` converges in distribution to a measurable point of maximum
`ĥ` of `h ↦ G(h) + ½dh² − xh` (almost surely; a.s. unique by Proposition A.2.25, not stated
here), `G` a two-sided Brownian motion with variance parameter `p(t)`. The tightness is
`boundedOuterProb_rate_switchingArgmax_Icc`; the rest is `weakConv_switchingArgmax`.

**Compared with the book**: the parameter set is the window `[t − δ, t + δ]` (the book: `s ≥ 0`,
for which see `weakConv_switchingArgmax_of_antitoneOn_Ici`). -/
theorem exists_pos_forall_weakConv_switchingArgmax_Icc (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {t d : ℝ}
    (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ) : ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 →
      ∀ sn : ∀ n, (Fin n → ℝ) → ℝ, (∀ n y, sn n y ∈ Icc (t - δ) (t + δ)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | ∃ s ∈ Icc (t - δ) (t + δ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
            (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0)) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
        IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
        IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (p t)) P' ∧
        Measurable hl ∧
        (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * d * h ^ 2 - x * h) ≤
          G ω (hl ω) + (1 / 2 * d * hl ω ^ 2 - x * hl ω)) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  obtain ⟨δ0, hδ0, h⟩ := boundedOuterProb_rate_switchingArgmax_Icc hpm hp0 hP hd hd0 x
  refine ⟨δ0, hδ0, fun δ hδ hδδ0 sn hsn hnear => ?_⟩
  have hrate := h δ hδ hδδ0 sn hsn hnear
  have hΘ : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  exact weakConv_switchingArgmax hpm hp0 hP hd hd0 x hΘ (Eventually.of_forall fun n y => hsn n y)
    hnear (fun ε hε => ArgmaxLimits.tight_smul_sub_of_boundedOuterProb
      ((eventually_gt_atTop 0).mono fun n hn => (rpow_one_third_pos hn).le)
      (by simpa only [Real.norm_eq_abs] using hrate) ε hε)

/-- The criterion `s ↦ 𝔽ₙ(s) − a s` attains its maximum on a nonempty compact set (it is upper
semicontinuous: `s ↦ 1{y ≤ s}` is the indicator of the closed set `[y, ∞)`). -/
theorem exists_isMaxOn_switchingCrit {n : ℕ} (y : Fin n → ℝ) (a : ℝ) {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) : ∃ s ∈ Θ, ∀ s' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, halfLine s' (y i) - a * s' ≤ (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - a * s := by
  have hu : UpperSemicontinuous fun s : ℝ => (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - a * s := by
    have e : (fun s : ℝ => (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - a * s) =
        fun s => (∑ i, (Ici (y i)).indicator (fun _ => (n : ℝ)⁻¹) s) + (-(a * s)) := by
      funext s
      rw [Finset.mul_sum, sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : y i ≤ s
      · simp [halfLine, h]
      · simp [halfLine, h]
    rw [e]
    exact (upperSemicontinuous_sum fun i _ => isClosed_Ici.upperSemicontinuous_indicator
      (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)).add
        (show Continuous fun s : ℝ => -(a * s) by fun_prop).upperSemicontinuous
  obtain ⟨s, hs, hmax⟩ := (hu.upperSemicontinuousOn Θ).exists_isMaxOn hne hΘ
  exact ⟨s, hs, fun s' hs' => hmax hs'⟩

/-- **Non-vacuity of `exists_pos_forall_weakConv_switchingArgmax_Icc`**: for the Epanechnikov law
at `t = 1/2` (`p(1/2) = 9/16`, `p′(1/2) = −3/4`), every `x`, and exact maximizers of
`s ↦ 𝔽ₙ(s) − (9/16 + xn^{−1/3})s` over the window `[1/2 − δ, 1/2 + δ]` given by the theorem,
`n^{1/3}(ŝₙ − 1/2)` converges to a maximizer of `G(h) − (3/8)h² − xh`. The Epanechnikov
density is neither decreasing on `[0, ∞)` nor supported there, so this example exercises the
generalization (differentiability at `t` with `p′(t) < 0`), not the book's monotone-density
setting; the standard exponential law, a decreasing density on `[0, ∞)`, is
`weakConv_switchingArgmax_exponential`. -/
theorem weakConv_switchingArgmax_epanechnikov (x : ℝ) : ∃ δ > 0,
    ∃ sn : ∀ n, (Fin n → ℝ) → ℝ, (∀ n y, sn n y ∈ Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (9 / 16)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * (-(3 / 4)) * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * (-(3 / 4)) * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => epanechnikovLaw)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - 1 / 2)) atTop (P'.map hl) := by
  have hd : HasDerivAt epanechnikov (-(3 / 4)) (1 / 2) := by
    have := hasDerivAt_epanechnikov (x := 1 / 2) (by norm_num)
    convert this using 1; norm_num
  have hp : epanechnikov (1 / 2) = 9 / 16 := by
    rw [epanechnikov_of_abs_le (by norm_num)]; norm_num
  obtain ⟨δ0, hδ0, h⟩ := exists_pos_forall_weakConv_switchingArgmax_Icc (P := epanechnikovLaw)
    continuous_epanechnikov.measurable epanechnikov_nonneg rfl hd (by norm_num) x
  have hΘ : IsCompact (Icc (1 / 2 - δ0) (1 / 2 + δ0)) := isCompact_Icc
  have hne : (Icc (1 / 2 - δ0) (1 / 2 + δ0)).Nonempty := nonempty_Icc.2 (by linarith)
  choose sn hsn hmax using fun (n : ℕ) (y : Fin n → ℝ) =>
    exists_isMaxOn_switchingCrit y (epanechnikov (1 / 2) + x / (n : ℝ) ^ (1 / 3 : ℝ)) hΘ hne
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi
      (fun _ : Fin n => epanechnikovLaw) {y | ∃ s ∈ Icc (1 / 2 - δ0) (1 / 2 + δ0),
        (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (epanechnikov (1 / 2) + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) -
          (epanechnikov (1 / 2) + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, hs, hlt⟩ := hy
    have h1 := hmax n y s hs
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hlt (not_lt.2 (by linarith))
  obtain ⟨Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩ := h δ0 hδ0 le_rfl sn hsn hnear
  rw [hp] at h3
  exact ⟨δ0, hδ0, sn, hsn, Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩

end MonotoneDensity

end EmpiricalProcess
