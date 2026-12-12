/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatus

/-!
# Example 3.2.15 with the tightness derived

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (current status, pp. 405–407). The book
(p. 407) obtains the tightness of the rescaled argmin from Theorem 3.2.5 with
`φₙ(δ) = √δ + xδn^{1/6}` and "a standard consistency proof". This file carries out both steps for
the general current status setting of `EmpiricalProcess.Statistics.ArgmaxCurrentStatus`, so that
no input of the argmax argument remains a hypothesis.

## Main declarations

* `outerLIntegral_empProcSup_weight_halfLine_le`: the modulus bound `E*‖𝔾ₙ‖ ≲ √v` over weighted
  half-line increments of radius `v` (Theorem 2.14.16).
* `boundedOuterProb_rate_currentStatusArgmax_Icc`: the `n^{1/3}` rate on a small window around
  `t` (Theorem 3.2.5, `MEstimators.boundedOuterProb_rate_mul_dist_general`).
* `tendsto_measure_exists_lt_abs_halfLine_comp`, `tendsto_measure_le_abs_currentStatusArgmax_sub`:
  the Glivenko–Cantelli theorem for a real statistic and the consistency of `ŝₙ` under a
  separation condition.
* `exists_pos_sep_of_monotoneOn`: the separation condition when `K(s) = H(s) − F₀G(s)` is monotone
  on each side of `t`.
* `weakConv_currentStatusArgmax_of_monotoneOn`: **Example 3.2.15 with every step of the argmax
  argument derived**.

## Compared with the book

* The book's `φₙ(δ) = √δ + xδn^{1/6}` is negative for large `δ` when `x < 0`; the bound used here
  is `√δ + |x|δn^{1/6}` (up to constants).
* The book's `𝕄(h) = P(1_A − F(t))(1_{ℝ×[0,t+h]} − 1_{ℝ×[0,t]})` is nonnegative with its minimum
  at `0`, and the estimator is a point of minimum; Theorem 3.2.5 applies to `−𝕄ₙ` (the book writes
  "the location of the maximum of `h ↦ 𝕄ₙ(h)`"). Here the criterion is maximized from the start.
* Consistency uses the monotonicity of `K` on each side of `t` (in the book's setting,
  `K(s) = ∫_{(−∞, s]} (F − F(t)) dG`, monotone because `F` is a distribution function); the
  consistency step is not spelled out in the book.
-/

namespace EmpiricalProcess

namespace CurrentStatus

open MeasureTheory Set Filter Topology ProbabilityTheory MonotoneDensity WindowEstimator
  IntervalIndicators
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The `n^{1/3}` rate on a window -/

section Rate

variable {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

theorem eLpNorm_two_le_of_integral_sq_le' {f : 𝒳 → ℝ} (hf : MemLp f 2 Q) {B : ℝ}
    (h : ∫ z, f z ^ 2 ∂Q ≤ B) : eLpNorm f 2 Q ≤ ENNReal.ofReal (√B) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt h

/-- **The modulus bound for weighted half-line classes** (Example 3.2.15, p. 407: the conditions
of Theorem 3.2.5 with `φₙ(δ) = √δ + |x|δn^{1/6}`, the book's `x` corrected to `|x|`;
Theorem 2.14.16): for a measurable weight `|w| ≤ B`, if `Q(T ∈ (t − v, t + v]) ≤ Cv`, then for
`n ≥ 1` and
`S ⊆ {w (1{T ≤ s} − 1{T ≤ t}) : |s − t| ≤ v}`,
`E*‖𝔾ₙ‖_S ≤ 195 B √C J √v`, `J = ∫₀¹ √(1 + log (⌊8/u²⌋ + 1)²) du`. -/
theorem outerLIntegral_empProcSup_weight_halfLine_le [IsProbabilityMeasure Q] (hT : Measurable T)
    {w : 𝒳 → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 < B) (hwB : ∀ z, |w z| ≤ B) {t C v : ℝ}
    (hC : 0 < C) (hv : 0 < v) (hV : Q.real (T ⁻¹' Ioc (t - v) (t + v)) ≤ C * v) {n : ℕ}
    (hn : 0 < n) {S : Set (𝒳 → ℝ)}
    (hS : S ⊆ (fun s z => w z * (halfLine s (T z) - halfLine t (T z))) '' Icc (t - v) (t + v)) :
    outerLIntegral (Measure.pi fun _ : Fin n => Q) (empProcSup Q S) ≤
      ENNReal.ofReal (195 * (B * √C) * (∫⁻ u in Ioc (0 : ℝ) 1,
        entropyIntegrand ((((⌊8 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞))).toReal * √v) := by
  set Bi := ∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊8 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞))
    with hBidef
  have hBi : Bi ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by norm_num) fun _ _ _ => le_rfl
  set Ac := B * √C with hAdef
  have hA : 0 < Ac := mul_pos hB (Real.sqrt_pos.2 hC)
  have hρ : 0 < Ac * √v := mul_pos hA (Real.sqrt_pos.2 hv)
  have hm : MeasurableSet (T ⁻¹' Ioc (t - v) (t + v)) := hT measurableSet_Ioc
  set env : 𝒳 → ℝ := fun z => B * (T ⁻¹' Ioc (t - v) (t + v)).indicator 1 z with henv
  have henvm : Measurable env := measurable_const.mul (measurable_indicator_one_set hm)
  have hind : ∀ z, 0 ≤ (T ⁻¹' Ioc (t - v) (t + v)).indicator (1 : 𝒳 → ℝ) z ∧
      (T ⁻¹' Ioc (t - v) (t + v)).indicator (1 : 𝒳 → ℝ) z ≤ 1 := fun z => by
    by_cases hz : z ∈ T ⁻¹' Ioc (t - v) (t + v) <;> simp [hz]
  have hG2 : eLpNorm env 2 Q ≤ ENNReal.ofReal (Ac * √v) := by
    refine (eLpNorm_two_le_of_integral_sq_le' (memLp_two_of_abs_le_const henvm (C := B)
      fun z => ?_) (B := B ^ 2 * (C * v)) ?_).trans (le_of_eq ?_)
    · rw [abs_mul, abs_of_pos hB, abs_of_nonneg (hind z).1]
      exact mul_le_of_le_one_right hB.le (hind z).2
    · have e : ∀ z, env z ^ 2 = B ^ 2 * (T ⁻¹' Ioc (t - v) (t + v)).indicator 1 z := fun z => by
        simp only [henv, mul_pow]
        congr 1
        by_cases hz : z ∈ T ⁻¹' Ioc (t - v) (t + v) <;> simp [hz]
      simp_rw [e]
      rw [integral_const_mul, integral_indicator_one hm]
      exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    · rw [hAdef, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, Real.sqrt_mul hC.le, mul_assoc]
  have h𝓕 : ∀ f ∈ S, Measurable f ∧ ∀ x, |f x| ≤ env x := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := hS hf
    refine ⟨hw.mul ((measurable_halfLine_comp hT _).sub (measurable_halfLine_comp hT _)),
      fun z => ?_⟩
    have hΔ := MonotoneDensity.abs_halfLine_sub_le (t := t) (s := s) (w := v)
      (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (T z)
    rw [← indicator_preimage_one_apply] at hΔ
    rw [abs_mul]
    exact mul_le_mul (hwB z) hΔ (abs_nonneg _) hB.le
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_one Q S henvm hn hρ hG2 h𝓕).trans ?_
  have hJ : l2BracketingIntegral Q (Ac * √v) S ≤ ENNReal.ofReal (Ac * √v) * Bi := by
    unfold l2BracketingIntegral bracketingIntegral
    rw [show Ac * √v = Ac * √v * 1 by ring, setLIntegral_Ioc_mul _ hρ, mul_one]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
    refine entropyIntegrand_mono ?_
    have h := l2BracketingNumber_weight_mul_halfLine_sub_le Q hT hw hwB t
      (show t - v ≤ t + v by linarith) (mul_le_mul_of_nonneg_left hV (sq_nonneg B))
      (mul_pos hρ hu.1) hS
    have harg : 8 * (B ^ 2 * (C * v)) / (Ac * √v * u) ^ 2 = 8 / u ^ 2 := by
      rw [mul_pow, mul_pow, hAdef, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hv.le]
      have hu0 : u ≠ 0 := hu.1.ne'
      field_simp
    rwa [harg] at h
  calc 195 * l2BracketingIntegral Q (Ac * √v) S ≤ 195 * (ENNReal.ofReal (Ac * √v) * Bi) :=
        mul_le_mul_right hJ _
    _ = ENNReal.ofReal (195 * Ac * Bi.toReal * √v) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hBi]
        rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_ofNat 195,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **The `n^{1/3}`-rate for current status data on a window** (Example 3.2.15, p. 407:
Theorem 3.2.5 with `φₙ(δ) = √δ + |x|δn^{1/6}`; the book prints `x`). Under the hypotheses of
`weakConv_currentStatusArgmax` (without `g > 0`), there is `δ₀ > 0` such that for every
`0 < δ ≤ δ₀` and every `ŝₙ ∈ [t − δ, t + δ]` nearly maximizing
`s ↦ ℙₙ (F₀ + c n^{−1/3} − 1_A) 1{T ≤ s}` over `[t − δ, t + δ]` up to `o_P(n^{−2/3})`,
`n^{1/3}|ŝₙ − t| = O*_P(1)`. -/
theorem boundedOuterProb_rate_currentStatusArgmax_Icc [IsProbabilityMeasure Q]
    (hA : MeasurableSet A) (hT : Measurable T) {t g F0 κ : ℝ} (hG : HasDerivAt (timeCdf Q T) g t)
    (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2)
    (c : ℝ) : ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 →
      ∀ sn : ∀ n, (Fin n → 𝒳) → ℝ, (∀ n y, sn n y ∈ Icc (t - δ) (t + δ)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
        {y | ∃ s ∈ Icc (t - δ) (t + δ), (n : ℝ)⁻¹ * ∑ i,
            statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y) (y i) +
              ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop
        (𝓝 0)) →
      MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => Q)
        fun n y => (n : ℝ) ^ (1 / 3 : ℝ) * |sn n y - t| := by
  obtain ⟨δT, hδT, hTx⟩ := hexp (κ / 4) (by positivity)
  obtain ⟨η1, hη1, hd1⟩ := exists_pos_abs_sub_sub_le_two_of_hasDerivAt hG one_pos
  refine ⟨min δT η1 / 2, by positivity, fun δ hδ hδ0 sn hsn hnear => ?_⟩
  have hδT' : δ < δT := by linarith [min_le_left δT η1]
  have hδη : δ ≤ η1 := by linarith [min_le_right δT η1]
  set Θ := Icc (t - δ) (t + δ) with hΘdef
  have htΘ : t ∈ Θ := ⟨by linarith, by linarith⟩
  set B := |F0| + |c| + 1 with hBdef
  have hB0 : 0 < B := by positivity
  set Cg := 2 * (|g| + 1) with hCgdef
  have hCg : 0 < Cg := by positivity
  -- the window measure and the Lipschitz bound of `G` near `t`
  have hwin : ∀ v : ℝ, 0 < v → v ≤ η1 → Q.real (T ⁻¹' Ioc (t - v) (t + v)) ≤ Cg * v := by
    intro v hv hvη
    rw [← timeCdf_sub hT (by linarith)]
    have h := hd1 v (-v) (by rw [abs_of_pos hv]; exact hvη)
      (by rw [abs_neg, abs_of_pos hv]; exact hvη)
    rw [show t - v = t + -v by ring]
    have h' := (abs_le.1 h).2
    rw [abs_neg, abs_of_pos hv] at h'
    nlinarith [le_abs_self g]
  have hlip : ∀ θ : ℝ, |θ - t| ≤ η1 →
      |timeCdf Q T θ - timeCdf Q T t| ≤ (|g| + 1) * |θ - t| := by
    intro θ hθ
    have h := hd1 (θ - t) 0 hθ (by simp; exact hη1.le)
    rw [add_sub_cancel, add_zero, sub_zero, abs_zero, add_zero, one_mul] at h
    have e : timeCdf Q T θ - timeCdf Q T t =
        (timeCdf Q T θ - timeCdf Q T t - g * (θ - t)) + g * (θ - t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith
  set K := 195 * (B * √Cg) * (∫⁻ u in Ioc (0 : ℝ) 1,
    entropyIntegrand ((((⌊8 / u ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞))).toReal with hKdef
  have hK : 0 ≤ K := by positivity
  set D := |c| * (|g| + 1) with hDdef
  set Cm := 2 * max K D with hCmdef
  set Mn : ∀ n, (Fin n → 𝒳) → Θ → ℝ := fun n y θ =>
    (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) θ (y i) with hMndef
  set Mb : ∀ n, (Fin n → 𝒳) → Θ → ℝ := fun _ _ θ => F0 * timeCdf Q T θ - eventCdf Q A T θ
    with hMbdef
  have hr : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => rpow_one_third_pos hn
  have h := MEstimators.boundedOuterProb_rate_mul_dist_general
    (fun n => Measure.pi fun _ : Fin n => Q) Mn Mb (fun _ _ θ => |(θ : ℝ) - t|)
    (fun _ => ⟨t, htΘ⟩) (Eventually.of_forall fun _ _ _ => abs_nonneg _)
    (fun n y => ⟨sn n y, hsn n y⟩) (fun n => (n : ℝ) ^ (1 / 3 : ℝ)) (fun n => √(n : ℝ))
    (fun n δ' => (√δ' + δ' * (n : ℝ) ^ (1 / 6 : ℝ)) / 2) (α := 1) (c := κ / 4) (C := Cm)
    (η0 := ⊤) (by norm_num) (by positivity) (by positivity) hr
    ((eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)) ?_ ?_ ?_ ?_
    ?_ ?_
  · exact h
  · -- the drift
    refine Eventually.of_forall fun _ _ θ _ => ?_
    have hθ := θ.2
    have hk : |(θ : ℝ) - t| < δT := by
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    have e := (abs_le.1 (hTx ((θ : ℝ) - t) hk)).2
    rw [add_sub_cancel] at e
    simp only [hMbdef]
    rw [sq_abs]
    nlinarith [sq_nonneg ((θ : ℝ) - t)]
  · -- the modulus
    filter_upwards [eventually_gt_atTop 0] with n hn δ' hδ' _
    have hrpos := rpow_one_third_pos hn
    have hδ'0 : 0 < δ' := lt_trans (one_div_pos.2 hrpos) hδ'
    set w := min δ' δ with hwdef
    have hw : 0 < w := lt_min hδ'0 hδ
    set bn := F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) with hbndef
    set S : Set (𝒳 → ℝ) := (fun θ : Θ => fun z => (bn - A.indicator 1 z) *
      (halfLine θ (T z) - halfLine t (T z))) '' {θ | |(θ : ℝ) - t| < δ'} with hSdef
    have hS : S ⊆ (fun s z => (bn - A.indicator 1 z) * (halfLine s (T z) - halfLine t (T z))) ''
        Icc (t - w) (t + w) := by
      rintro _ ⟨θ, hθ, rfl⟩
      have h1 : |(θ : ℝ) - t| < δ' := hθ
      have h2 := θ.2
      refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
      · have := (abs_lt.1 h1).1
        rcases min_cases δ' δ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hwdef, hm] <;> linarith [h2.1]
      · have := (abs_lt.1 h1).2
        rcases min_cases δ' δ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hwdef, hm] <;> linarith [h2.2]
    have hE := outerLIntegral_empProcSup_weight_halfLine_le (Q := Q) hT
      (measurable_statusWeight hA bn) hB0 (fun z => abs_statusWeight_le F0 c n z) hCg hw
      (hwin w hw ((min_le_right _ _).trans hδη)) hn hS
    have hsn6 := sqrt_div_rpow_one_third (show (0 : ℝ) < n by exact_mod_cast hn)
    set bd := D * (n : ℝ) ^ (1 / 6 : ℝ) * δ' with hbddef
    have hpt : ∀ y : Fin n → 𝒳, ENNReal.ofReal √(n : ℝ) *
        MEstimators.locSup (fun θ => Mn n y θ - Mb n y θ) (fun θ : Θ => |(θ : ℝ) - t|)
          ⟨t, htΘ⟩ δ' ≤ empProcSup Q S y + ENNReal.ofReal bd := by
      intro y
      unfold MEstimators.locSup
      rw [ENNReal.mul_iSup]
      refine iSup_le fun θ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hθ => ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      have hθ' : |(θ : ℝ) - t| < δ' := hθ
      have hθη : |(θ : ℝ) - t| ≤ η1 := by
        have := θ.2
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      have hemp : empProc Q (fun z => (bn - A.indicator 1 z) *
          (halfLine θ (T z) - halfLine t (T z))) y = √(n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn θ (y i) - ∫ z, statusCrit A T bn θ z ∂Q) -
            ((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn t (y i) - ∫ z, statusCrit A T bn t z ∂Q)) := by
        rw [empProc_eq_sqrt_mul]
        have e1 : ∀ z, (bn - A.indicator 1 z) * (halfLine θ (T z) - halfLine t (T z)) =
            statusCrit A T bn θ z - statusCrit A T bn t z := fun z => by
          simp only [statusCrit]; ring
        simp_rw [e1]
        rw [integral_sub (integrable_statusCrit hA hT _ _) (integrable_statusCrit hA hT _ _),
          Finset.sum_sub_distrib]
        ring
      have hW : Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩) =
          (((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn θ (y i) - ∫ z, statusCrit A T bn θ z ∂Q) -
            ((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn t (y i) - ∫ z, statusCrit A T bn t z ∂Q)) +
          c / (n : ℝ) ^ (1 / 3 : ℝ) * (timeCdf Q T θ - timeCdf Q T t) := by
        simp only [hMndef, hMbdef]
        rw [integral_statusCrit hA hT, integral_statusCrit hA hT, hbndef]
        ring
      have hreal : √(n : ℝ) * |Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩)| ≤
          |empProc Q (fun z => (bn - A.indicator 1 z) *
            (halfLine θ (T z) - halfLine t (T z))) y| + bd := by
        rw [hW, hemp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := abs_add_le (((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn θ (y i) -
            ∫ z, statusCrit A T bn θ z ∂Q) -
            ((n : ℝ)⁻¹ * ∑ i, statusCrit A T bn t (y i) - ∫ z, statusCrit A T bn t z ∂Q))
          (c / (n : ℝ) ^ (1 / 3 : ℝ) * (timeCdf Q T θ - timeCdf Q T t))
        have h2 : √(n : ℝ) * |c / (n : ℝ) ^ (1 / 3 : ℝ) * (timeCdf Q T θ - timeCdf Q T t)| ≤
            bd := by
          rw [abs_mul, abs_div, abs_of_pos hrpos, hbddef, ← hsn6]
          have : √(n : ℝ) * (|c| / (n : ℝ) ^ (1 / 3 : ℝ) * |timeCdf Q T θ - timeCdf Q T t|) =
              |c| * (√(n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * |timeCdf Q T θ - timeCdf Q T t| := by
            ring
          rw [this, hDdef]
          have h3 := hlip θ hθη
          have h4 : |timeCdf Q T θ - timeCdf Q T t| ≤ (|g| + 1) * δ' :=
            h3.trans (mul_le_mul_of_nonneg_left hθ'.le (by positivity))
          calc |c| * (√(n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * |timeCdf Q T θ - timeCdf Q T t|
              ≤ |c| * (√(n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * ((|g| + 1) * δ') :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = |c| * (|g| + 1) * (√(n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * δ' := by ring
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      calc ENNReal.ofReal (√(n : ℝ) *
            |Mn n y θ - Mb n y θ - (Mn n y ⟨t, htΘ⟩ - Mb n y ⟨t, htΘ⟩)|)
          ≤ ENNReal.ofReal (|empProc Q (fun z => (bn - A.indicator 1 z) *
            (halfLine θ (T z) - halfLine t (T z))) y| + bd) :=
            ENNReal.ofReal_le_ofReal hreal
        _ ≤ ENNReal.ofReal |empProc Q (fun z => (bn - A.indicator 1 z) *
            (halfLine θ (T z) - halfLine t (T z))) y| + ENNReal.ofReal bd :=
            ENNReal.ofReal_add_le
        _ ≤ empProcSup Q S y + ENNReal.ofReal bd := by
            gcongr
            exact le_iSup₂_of_le (f := fun f (_ : f ∈ S) => ENNReal.ofReal |empProc Q f y|)
              (fun z => (bn - A.indicator 1 z) * (halfLine θ (T z) - halfLine t (T z)))
              ⟨θ, hθ, rfl⟩ le_rfl
    have hwδ' : √w ≤ √δ' := Real.sqrt_le_sqrt (min_le_left _ _)
    calc _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => Q)
          (fun y => empProcSup Q S y + ENNReal.ofReal bd) := outerLIntegral_mono hpt
      _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => Q) (empProcSup Q S) +
          ENNReal.ofReal bd := MonotoneDensity.outerLIntegral_add_const_le _ _ _
      _ ≤ ENNReal.ofReal (K * √w) + ENNReal.ofReal bd := by gcongr
      _ = ENNReal.ofReal (K * √w + bd) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (Cm * ((√δ' + δ' * (n : ℝ) ^ (1 / 6 : ℝ)) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hm1 : K ≤ max K D := le_max_left _ _
          have hm2 : D ≤ max K D := le_max_right _ _
          have h6 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
          have e1 : K * √w ≤ max K D * √δ' :=
            mul_le_mul hm1 hwδ' (Real.sqrt_nonneg _) (le_trans hK hm1)
          have e2 : bd ≤ max K D * (δ' * (n : ℝ) ^ (1 / 6 : ℝ)) := by
            rw [hbddef, show D * (n : ℝ) ^ (1 / 6 : ℝ) * δ' = D * (δ' * (n : ℝ) ^ (1 / 6 : ℝ))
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
    have e1 := rpow_one_third_sq_mul_sqrt hx
    have e2 := rpow_one_third_mul_rpow_one_sixth hx
    have e3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (1 / (n : ℝ) ^ (1 / 3 : ℝ) *
        (n : ℝ) ^ (1 / 6 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have hrpos := rpow_one_third_pos hn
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
    have : {ω : Fin n → 𝒳 | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (4 * |sn n ω - t|)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, top_le_iff, ENNReal.ofReal_ne_top, mem_empty_iff_false]
    simp only at this ⊢
    rw [this, measure_empty]
    exact zero_le

end Rate

/-! ### Consistency and the global argmax limit -/

section Global

variable {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

/-- **The Glivenko–Cantelli theorem for a real statistic**, in outer probability: for measurable
`T′ : 𝒳 → ℝ`, `sup_s |ℙₙ 1{T′ ≤ s} − Q 1{T′ ≤ s}| → 0` (the classical theorem
`MonotoneDensity.tendsto_measure_exists_lt_abs_halfLine` for the law of `T′`). -/
theorem tendsto_measure_exists_lt_abs_halfLine_comp [IsProbabilityMeasure Q] {T' : 𝒳 → ℝ}
    (hT' : Measurable T') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q) {y | ∃ s,
      ε < |(n : ℝ)⁻¹ * ∑ i, halfLine s (T' (y i)) - ∫ z, halfLine s (T' z) ∂Q|}) atTop
      (𝓝 0) := by
  have : IsProbabilityMeasure (Q.map T') :=
    (Measure.isProbabilityMeasure_map_iff hT'.aemeasurable).2 inferInstance
  have h := MonotoneDensity.tendsto_measure_exists_lt_abs_halfLine (Q.map T') hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have hmap : (Measure.pi fun _ : Fin n => Q).map (fun y i => T' (y i)) =
      Measure.pi fun _ : Fin n => Q.map T' :=
    Measure.pi_map_pi (f := fun _ => T') fun _ => hT'.aemeasurable
  have hf : AEMeasurable (fun (y : Fin n → 𝒳) i => T' (y i)) (Measure.pi fun _ : Fin n => Q) :=
    (measurable_pi_iff.2 fun i => hT'.comp (measurable_pi_apply i)).aemeasurable
  refine le_trans (le_of_eq ?_) ((Measure.le_map_apply hf _).trans (le_of_eq (by rw [hmap])))
  congr 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage]
  refine exists_congr fun s => ?_
  rw [integral_map hT'.aemeasurable (measurable_halfLine s).aestronglyMeasurable]

omit [MeasurableSpace 𝒳] in
open Classical in
/-- The event-restricted half-lines as half-lines of a transformed statistic:
`1_A(z) 1{T(z) ≤ s} = 1{T′(z) ≤ arctan s}`, `T′ = arctan T` on `A` and `T′ = 2` off `A`. -/
theorem indicator_mul_halfLine_eq (A : Set 𝒳) (T : 𝒳 → ℝ) (s : ℝ) (z : 𝒳) :
    A.indicator 1 z * halfLine s (T z) =
      halfLine (Real.arctan s) (if z ∈ A then Real.arctan (T z) else 2) := by
  by_cases hz : z ∈ A
  · simp only [hz, indicator_of_mem, Pi.one_apply, one_mul, ite_true, halfLine]
    by_cases h : T z ≤ s
    · rw [indicator_of_mem (show T z ∈ Iic s from h),
        indicator_of_mem (show Real.arctan (T z) ∈ Iic (Real.arctan s) from
          Real.arctan_strictMono.monotone h)]
      rfl
    · rw [indicator_of_notMem (show T z ∉ Iic s from h),
        indicator_of_notMem (show Real.arctan (T z) ∉ Iic (Real.arctan s) from fun hm =>
          h (Real.arctan_strictMono.le_iff_le.1 hm))]
  · simp only [hz, not_false_eq_true, indicator_of_notMem, zero_mul, ite_false, halfLine]
    refine (indicator_of_notMem (fun hm => ?_) _).symm
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.pi_le_four
    have h3 : (2 : ℝ) ≤ Real.arctan s := hm
    linarith

open Classical in
/-- **Consistency of current status argmax estimators** (Example 3.2.15, p. 407: "The latter can
be shown by a standard consistency proof"), for every law `Q` and every parameter set `Θ ∋ t`:
under the separation condition `M(s) ≤ M(t) − η(δ)` for `s ∈ Θ`, `|s − t| ≥ δ`, where
`M(s) = F₀G(s) − H(s)`, near maximizers `ŝₙ ∈ Θ` of `s ↦ ℙₙ (F₀ + cn^{−1/3} − 1_A)1{T ≤ s}`
converge to `t` in outer probability (by the Glivenko–Cantelli theorem for `T` and for the
transformed statistic of `indicator_mul_halfLine_eq`). -/
theorem tendsto_measure_le_abs_currentStatusArgmax_sub [IsProbabilityMeasure Q]
    (hA : MeasurableSet A) (hT : Measurable T) {t F0 c : ℝ} {Θ : Set ℝ} (htΘ : t ∈ Θ)
    (hsep : ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∀ s ∈ Θ, δ ≤ |s - t| →
      F0 * timeCdf Q T s - eventCdf Q A T s - (F0 * timeCdf Q T t - eventCdf Q A T t) ≤ -η)
    {sn : ∀ n, (Fin n → 𝒳) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y)
          (y i) + 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q) {y | δ ≤ |sn n y - t|}) atTop
      (𝓝 0) := by
  obtain ⟨η, hη, hsepη⟩ := hsep δ hδ
  set B := |F0| + |c| + 1 with hBdef
  have hB : 0 < B := by positivity
  set T' : 𝒳 → ℝ := fun z => if z ∈ A then Real.arctan (T z) else 2 with hT'def
  have hT'm : Measurable T' := by
    simp only [hT'def]
    exact Measurable.ite hA (Real.continuous_arctan.measurable.comp hT) measurable_const
  have hr := tendsto_rpow_one_third
  have h1 : ∀ᶠ n : ℕ in atTop, |c| / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η / 8 := by
    have h := (tendsto_inv_atTop_zero.comp hr).const_mul |c|
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds (show (0 : ℝ) < η / 8 by positivity))).mono fun n hn => by
      simpa only [Function.comp, div_eq_mul_inv] using hn
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ η / 8 := by
    have h := (tendsto_inv_atTop_zero.comp hr).pow 2
    rw [zero_pow two_ne_zero] at h
    exact (h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η / 8))).mono fun n hn => by
      simpa only [Function.comp, one_div, inv_pow] using hn
  have hsum := (hnear.add (tendsto_measure_exists_lt_abs_halfLine_comp (Q := Q) hT
    (show 0 < η / (8 * B) by positivity))).add
    (tendsto_measure_exists_lt_abs_halfLine_comp (Q := Q) hT'm (show 0 < η / 8 by positivity))
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, h2, hsnΘ, eventually_gt_atTop 0] with n hn1 hn2 hnΘ hn0
  refine (measure_mono fun y hy => ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  simp only [mem_ofPred_eq] at hy
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨⟨hE1, hE2⟩, hE3⟩ := hcon
  set bn := F0 + c / (n : ℝ) ^ (1 / 3 : ℝ) with hbndef
  -- the empirical criterion is close to `M`
  have hclose : ∀ s, |(n : ℝ)⁻¹ * ∑ i, statusCrit A T bn s (y i) -
      (F0 * timeCdf Q T s - eventCdf Q A T s)| ≤ 3 * η / 8 := by
    intro s
    have e1 : (n : ℝ)⁻¹ * ∑ i, statusCrit A T bn s (y i) =
        bn * ((n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i))) -
          (n : ℝ)⁻¹ * ∑ i, halfLine (Real.arctan s) (T' (y i)) := by
      simp only [statusCrit, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT'def]
      simp_rw [← indicator_mul_halfLine_eq A T s]
      ring
    have e2 : ∫ z, halfLine (Real.arctan s) (T' z) ∂Q = eventCdf Q A T s := by
      simp_rw [hT'def, ← indicator_mul_halfLine_eq A T s]
      exact integral_indicator_mul_halfLine_comp hA hT s
    have g1 := abs_le.1 (hE2 s)
    have g2 := abs_le.1 (hE3 (Real.arctan s))
    rw [e2] at g2
    rw [integral_halfLine_comp hT] at g1
    have hG01 : 0 ≤ timeCdf Q T s ∧ timeCdf Q T s ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have hbB : |bn| ≤ B := by
      have := abs_div_rpow_one_third_le c n
      rw [hbndef]
      exact (abs_add_le _ _).trans (by linarith)
    have hcr : |c / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ η / 8 := by
      rw [abs_div, abs_of_pos (rpow_one_third_pos hn0)]; exact hn1
    rw [e1]
    have e3 : bn * ((n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i))) -
        (n : ℝ)⁻¹ * ∑ i, halfLine (Real.arctan s) (T' (y i)) -
          (F0 * timeCdf Q T s - eventCdf Q A T s) =
        bn * ((n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i)) - timeCdf Q T s) +
          c / (n : ℝ) ^ (1 / 3 : ℝ) * timeCdf Q T s -
          ((n : ℝ)⁻¹ * ∑ i, halfLine (Real.arctan s) (T' (y i)) - eventCdf Q A T s) := by
      rw [hbndef]; ring
    rw [e3]
    have f1 : |bn * ((n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i)) - timeCdf Q T s)| ≤ η / 8 := by
      rw [abs_mul]
      calc |bn| * |(n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i)) - timeCdf Q T s|
          ≤ B * (η / (8 * B)) := mul_le_mul hbB (abs_le.2 g1) (abs_nonneg _) hB.le
        _ = η / 8 := by field_simp
    have f2 : |c / (n : ℝ) ^ (1 / 3 : ℝ) * timeCdf Q T s| ≤ η / 8 := by
      rw [abs_mul, abs_of_nonneg hG01.1]
      calc |c / (n : ℝ) ^ (1 / 3 : ℝ)| * timeCdf Q T s ≤ η / 8 * 1 :=
            mul_le_mul hcr hG01.2 hG01.1 (by positivity)
        _ = η / 8 := mul_one _
    have f3 := abs_le.2 g2
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add f1 f2))
      f3).trans ?_)
    linarith
  have e1 := hE1 t htΘ
  have e2 := hsepη (sn n y) (hnΘ y) hy
  have c1 := abs_le.1 (hclose (sn n y))
  have c2 := abs_le.1 (hclose t)
  linarith

/-- **The separation condition** of `tendsto_measure_le_abs_currentStatusArgmax_sub` when
`K(s) = H(s) − F₀G(s)` is nondecreasing on `[t, ∞)` and nonincreasing on `(−∞, t]` (in the book's
setting, `F` nondecreasing) and has the expansion of `weakConv_currentStatusArgmax`. -/
theorem exists_pos_sep_of_monotoneOn {t F0 κ : ℝ} (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2)
    (hmono : MonotoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Ici t))
    (hanti : AntitoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Iic t))
    {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ s, δ ≤ |s - t| →
      F0 * timeCdf Q T s - eventCdf Q A T s - (F0 * timeCdf Q T t - eventCdf Q A T t) ≤ -η := by
  obtain ⟨δ1, hδ1, h⟩ := hexp (κ / 4) (by positivity)
  set d := min δ (δ1 / 2) with hddef
  have hd : 0 < d := lt_min hδ (by positivity)
  have hdδ : d ≤ δ := min_le_left _ _
  have hdδ1 : d < δ1 := by linarith [min_le_right δ (δ1 / 2)]
  refine ⟨κ / 4 * d ^ 2, by positivity, fun s hs => ?_⟩
  have hp := (abs_le.1 (h d (by rw [abs_of_pos hd]; exact hdδ1))).2
  have hm := (abs_le.1 (h (-d) (by rw [abs_neg, abs_of_pos hd]; exact hdδ1))).2
  rw [neg_sq] at hm
  rcases le_total t s with hts | hst
  · have hs' : t + d ≤ s := by
      rw [abs_of_nonneg (sub_nonneg.2 hts)] at hs; linarith
    have := hmono (show t + d ∈ Ici t from by simp only [mem_Ici]; linarith)
      (show s ∈ Ici t from hts) hs'
    simp only at this
    nlinarith
  · have hs' : s ≤ t + -d := by
      rw [abs_of_nonpos (sub_nonpos.2 hst)] at hs; linarith
    have := hanti (show s ∈ Iic t from hst)
      (show t + -d ∈ Iic t from by simp only [mem_Iic]; linarith) hs'
    simp only at this
    nlinarith

/-- **Example 3.2.15 with every step of the argmax argument derived** (current status data;
van der Vaart and Wellner (2023), pp. 405–407). Under the hypotheses of
`weakConv_currentStatusArgmax`, suppose moreover that `K(s) = H(s) − F₀G(s)` is nondecreasing on
`[t, ∞)` and nonincreasing on `(−∞, t]` (in the book's setting `K(s) = ∫_{(−∞, s]} (F − F(t)) dG`,
monotone on each side of `t` because `F` is a distribution function). Then for every
neighbourhood `Θ` of `t` and near maximizers `ŝₙ ∈ Θ` (eventually), up to `o_P(n^{−2/3})`, of
`s ↦ ℙₙ (F₀ + cn^{−1/3} − 1_A) 1{T ≤ s}`, `n^{1/3}(ŝₙ − t)` converges in distribution to a
measurable point of maximum `ĥ` of `h ↦ W(h) + cgh − ½κh²`, `W` a two-sided Brownian motion with
variance parameter `F₀(1 − F₀)g`.

The tightness (p. 407) is derived: consistency from
`tendsto_measure_le_abs_currentStatusArgmax_sub` and `exists_pos_sep_of_monotoneOn`, then the
rate `boundedOuterProb_rate_currentStatusArgmax_Icc` for the truncation of `ŝₙ` to a small
window around `t`. -/
theorem weakConv_currentStatusArgmax_of_monotoneOn [IsProbabilityMeasure Q]
    (hA : MeasurableSet A) (hT : Measurable T) {t g F0 κ : ℝ}
    (hG : HasDerivAt (timeCdf Q T) g t) (hg : 0 < g) (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2)
    (hmono : MonotoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Ici t))
    (hanti : AntitoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Iic t))
    (c : ℝ) {Θ : Set ℝ} (hΘ : Θ ∈ 𝓝 t)
    {sn : ∀ n, (Fin n → 𝒳) → ℝ} (hsnΘ : ∀ᶠ n in atTop, ∀ y, sn n y ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | ∃ s ∈ Θ, (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn n y)
          (y i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop
        (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (W ω)) ∧
      IsCenteredGaussianProcess (fun s ω => W ω s) (twoSidedBrownianCov (F0 * (1 - F0) * g)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, W ω h + (c * g * h - κ / 2 * h ^ 2) ≤
        W ω (hl ω) + (c * g * hl ω - κ / 2 * hl ω ^ 2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) := by
  classical
  have htΘ : t ∈ Θ := mem_of_mem_nhds hΘ
  -- consistency
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | δ ≤ |sn n y - t|}) atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_measure_le_abs_currentStatusArgmax_sub hA hT htΘ (fun δ' hδ' => ?_) hsnΘ
      (hnear 1 one_pos) hδ
    obtain ⟨η, hη, h⟩ := exists_pos_sep_of_monotoneOn hκ hexp hmono hanti hδ'
    exact ⟨η, hη, fun s _ hs => h s hs⟩
  -- the truncation to a small window
  obtain ⟨δ0, hδ0, hrate⟩ := boundedOuterProb_rate_currentStatusArgmax_Icc hA hT hG hκ hexp c
  obtain ⟨εΘ, hεΘ, hballΘ⟩ := Metric.mem_nhds_iff.1 hΘ
  set δ := min δ0 (εΘ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hδε : δ ≤ εΘ / 2 := min_le_right _ _
  have hIccΘ : Icc (t - δ) (t + δ) ⊆ Θ := fun s hs => hballΘ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  set sn' : ∀ n, (Fin n → 𝒳) → ℝ := fun n y =>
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
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | ∃ s ∈ Icc (t - δ) (t + δ), (n : ℝ)⁻¹ * ∑ i,
          statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) (sn' n y) (y i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + c / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop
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
  have hr : MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => Q)
      fun n y => (n : ℝ) ^ (1 / 3 : ℝ) * |sn n y - t| := by
    intro ε hε
    obtain ⟨K, hK⟩ := hr' (ε / 2) (half_pos hε)
    have hc := (hcons δ hδ).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))
    refine ⟨K, ?_⟩
    filter_upwards [hK, hc] with n hn1 hn2
    calc _ ≤ Measure.pi (fun _ : Fin n => Q)
          {y | K < |((n : ℝ) ^ (1 / 3 : ℝ) * |sn' n y - t|)|} +
          Measure.pi (fun _ : Fin n => Q) {y | δ ≤ |sn n y - t|} := by
          refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
          rcases hdich n y with h | h
          · left
            simp only [mem_ofPred_eq] at hy ⊢
            rw [h]; exact hy
          · right; exact h
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn1 hn2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  exact weakConv_currentStatusArgmax hA hT hG hg hκ hexp c hΘ hsnΘ hnear
    (fun ε hε => ArgmaxLimits.tight_smul_sub_of_boundedOuterProb
      ((eventually_gt_atTop 0).mono fun n hn => (rpow_one_third_pos hn).le)
      (by simpa only [Real.norm_eq_abs] using hr) ε hε)

end Global

end CurrentStatus

end EmpiricalProcess
