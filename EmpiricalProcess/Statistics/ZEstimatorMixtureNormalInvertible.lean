/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator
import EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet

/-!
# Continuous invertibility of `Ψ̇₀` for the normal location mixture (Example 3.3.10)

For the normal location mixture `x ↦ ∫ φ((x − z)/σ)/σ dη(z)` of Example 3.3.10 of van der
Vaart and Wellner (2023), with scale `θ = σ = √v` and mixing laws `η` concentrated on
`[−M, M]`, this file verifies the hypotheses `MixtureInvertibilityHyp` of the Fredholm argument
and concludes the continuous invertibility of the derivative `Ψ̇₀` (pp. 426–427), in the form
required by Theorem 3.3.1.

## Main results

* `mixtureInvertibilityHyp_gaussian`: for `v ≠ 0` and `η₀` a probability measure concentrated
  on `[−M, M]`, the kernel `φ_{z,v}(x)` with the scale score `ℓ̇₀` satisfies
  `MixtureInvertibilityHyp`, including `I₀ = P₀ℓ̇₀² > 0`.
* `IsGaussianMixtureScoreExt`, `IsGaussianMixtureDeriv`: an extension `ΨE` equals the book's
  `Ψ` at embedded parameters, and `L` equals the book's `Ψ̇₀` on parameter differences.
* `exists_pos_mul_norm_le_gaussianMixtureDeriv`: if `L` is additive, homogeneous and satisfies
  `IsGaussianMixtureDeriv`, then `c‖s(θ − θ')‖ ≤ ‖L(s(θ − θ'))‖` for some `c > 0`,
  all `s ∈ ℝ` and all embedded parameters `θ, θ'`.
* `frechetDirDiff_gaussianMixture_invertible`: the Fréchet directional derivative of
  `frechetDirDiff_gaussianMixture` together with that lower bound.
* `exists_invertibility_bound_gaussianMixture`: for `ΨE` equal to the book's `Ψ` and `L` its
  Fréchet directional derivative, equal to the book's `Ψ̇₀` on parameter differences, the
  invertibility hypothesis of the directional form of Theorem 3.3.1
  (`tendsto_measure_linearization_dirDiff`): `c‖θ − θ₀‖ ≤ ‖L(θ − θ₀)‖` for embedded `θ` near
  `θ₀`.

## Deviations from the book

* The lower bound is proved on the cone `ℝ(Θ − Θ)` of the embedded parameter set in
  `ℝ × ℓ^∞(H)`; Theorem 3.3.1 uses it only on `Θ − θ₀`. The book states it on `lin Θ`.
* The Fredholm step is carried out on `C([−M, M])` instead of `C¹(𝒵)`, and the condition
  `εH ⊆ (I + K)(H)` is obtained up to an additive constant; see
  `MixtureInvertibilityHyp.exists_mem_lipUnitClass_solution`.

## Not formalized

Consistency of the estimators. The assembly of Theorem 3.3.1 and the final asymptotic
normality for this model are in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter

open scoped NNReal ENNReal

section Gaussian

/-- The Gaussian-type envelope `x ↦ exp(−A x² + B|x|)`. -/
private noncomputable def gaussEnv (A B x : ℝ) : ℝ := Real.exp (-A * x ^ 2 + B * |x|)

private theorem gaussEnv_pos (A B x : ℝ) : 0 < gaussEnv A B x := Real.exp_pos _

private theorem continuous_gaussEnv (A B : ℝ) : Continuous (gaussEnv A B) := by
  unfold gaussEnv; fun_prop

private theorem integrable_gaussEnv {A : ℝ} (hA : 0 < A) (B : ℝ) : Integrable (gaussEnv A B) := by
  have hi := (integrable_exp_neg_mul_sq (half_pos hA)).const_mul (Real.exp (B ^ 2 / (2 * A)))
  refine hi.mono' (continuous_gaussEnv A B).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (gaussEnv_pos A B x).le, gaussEnv, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ (A * |x| - B) ^ 2 / (2 * A) := by positivity
  have e : B ^ 2 / (2 * A) + -(A / 2) * x ^ 2 - (-A * x ^ 2 + B * |x|) =
      (A * |x| - B) ^ 2 / (2 * A) := by
    rw [← sq_abs x]; field_simp; ring
  linarith

/-- `(1 + |x| + M)ⁿ exp(−A x² + B|x|)` is integrable for `A > 0`, `M ≥ 0`. -/
private theorem integrable_pow_mul_gaussEnv {A : ℝ} (hA : 0 < A) (B : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) : Integrable (fun x => (1 + |x| + M) ^ n * gaussEnv A B x) := by
  refine ((integrable_gaussEnv hA (B + n)).const_mul (Real.exp (n * M))).mono'
    (by unfold gaussEnv; fun_prop) (Eventually.of_forall fun x => ?_)
  have hQ : 0 ≤ 1 + |x| + M := by positivity
  have h1 : 1 + |x| + M ≤ Real.exp (|x| + M) := by
    have := Real.add_one_le_exp (|x| + M); linarith
  have h2 : (1 + |x| + M) ^ n ≤ Real.exp (n * M) * Real.exp (n * |x|) := by
    rw [← Real.exp_add, show (n : ℝ) * M + n * |x| = n * (|x| + M) by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hQ h1 n
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hQ n) (gaussEnv_pos A B x).le)]
  calc (1 + |x| + M) ^ n * gaussEnv A B x
      ≤ Real.exp (n * M) * Real.exp (n * |x|) * gaussEnv A B x :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (n * M) * gaussEnv A (B + n) x := by
        unfold gaussEnv; rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Domination by `K (1 + |x| + M)ⁿ exp(−A x² + B|x|)` gives integrability. -/
private theorem integrable_of_abs_le_gaussEnv {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume)
    {A : ℝ} (hA : 0 < A) (B : ℝ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (K : ℝ)
    (h : ∀ x, |F x| ≤ K * ((1 + |x| + M) ^ n * gaussEnv A B x)) : Integrable F :=
  ((integrable_pow_mul_gaussEnv hA B hM n).const_mul K).mono' hF
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

variable {v : ℝ≥0}

/-- `φ_{z,v}(x) ≤ (2πv)^{−1/2} exp(−x²/(2v) + M|x|/v)` for `|z| ≤ M`. -/
private theorem gaussianPDFReal_le_gaussEnv (hv : v ≠ 0) {M x z : ℝ} (hz : |z| ≤ M) :
    gaussianPDFReal z v x ≤ (√(2 * Real.pi * v))⁻¹ * gaussEnv (1 / (2 * v)) (M / v) x := by
  have hw : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hxz : x * z ≤ |x| * M := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg x))
  have e1 : -(x - z) ^ 2 / (2 * (v : ℝ)) = -(1 / (2 * v)) * (x - z) ^ 2 := by ring
  have e2 : M / (v : ℝ) = 2 * M * (1 / (2 * v)) := by field_simp
  rw [e1, e2]
  have hk : 0 < 1 / (2 * (v : ℝ)) := by positivity
  have : 0 ≤ (1 / (2 * (v : ℝ))) * ((x - z) ^ 2 - x ^ 2 + 2 * M * |x|) := by
    refine mul_nonneg hk.le ?_
    nlinarith [sq_nonneg z]
  nlinarith

private theorem hasDerivAt_gaussianPDFReal_center (hv : v ≠ 0) (x z : ℝ) :
    HasDerivAt (fun z => gaussianPDFReal z v x) (gaussianPDFReal z v x * ((x - z) / v)) z := by
  have hw : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have h1 : HasDerivAt (fun z : ℝ => -(x - z) ^ 2 / (2 * (v : ℝ))) ((x - z) / v) z := by
    refine ((((hasDerivAt_id' z).const_sub x).pow 2).neg.div_const (2 * (v : ℝ))).congr_deriv ?_
    push_cast
    field_simp
  refine ((h1.exp).const_mul (√(2 * Real.pi * v))⁻¹).congr_deriv ?_
  unfold gaussianPDFReal
  ring

/-- **The normal location mixture satisfies the hypotheses of the Fredholm argument.** For
`v ≠ 0` and a probability measure `η₀` concentrated on `[−M, M]`, the kernel `φ_{z,v}(x)` and
the scale score `ℓ̇₀` satisfy `MixtureInvertibilityHyp` with a Gaussian-type envelope. -/
theorem mixtureInvertibilityHyp_gaussian (hv : v ≠ 0) {η₀ : Measure ℝ} [IsProbabilityMeasure η₀]
    {M : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) :
    ∃ E : ℝ → ℝ, MixtureInvertibilityHyp volume (fun x z => gaussianPDFReal z v x) η₀ M E
      (gaussianScaleScore v η₀) := by
  have hw : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hη₀.exists
    exact (abs_nonneg z).trans hz
  set c := (√(2 * Real.pi * v))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set G := gaussEnv (1 / (2 * v)) (M / v) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => (Real.exp_pos _).le
  have hA : 0 < 1 / (2 * (v : ℝ)) := by positivity
  set κ := (1 / (v : ℝ) + 1) / √(v : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hGm : Measurable G := (continuous_gaussEnv _ _).measurable
  have hQ1 : ∀ x : ℝ, 1 ≤ 1 + |x| + M := fun x => by have := abs_nonneg x; linarith
  -- the score bound
  have hφm : ∀ x, Measurable fun z => gaussianPDFReal z v x := fun x => by
    simp only [gaussianPDFReal]; fun_prop
  have hφi : ∀ x, Integrable (fun z => gaussianPDFReal z v x) η₀ := fun x =>
    (integrable_const c).mono' (hφm x).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      refine mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ (x - z) ^ 2 / (2 * (v : ℝ)) := by positivity
      rw [neg_div]; linarith)
  have hsz : ∀ x z, |z| ≤ M → |((x - z) ^ 2 / v - 1) / √(v : ℝ)| ≤ κ * (1 + |x| + M) ^ 2 := by
    intro x z hz
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hw
    have h1 : (x - z) ^ 2 ≤ (1 + |x| + M) ^ 2 := by
      rw [← sq_abs]
      have : |x - z| ≤ 1 + |x| + M := by
        have := abs_sub x z; linarith
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : 1 ≤ (1 + |x| + M) ^ 2 := one_le_pow₀ (hQ1 x)
    rw [abs_div, abs_of_pos hs, hκ, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h3 : |(x - z) ^ 2 / v - 1| ≤ (x - z) ^ 2 / v + 1 := by
      rw [abs_le]; constructor <;> nlinarith [div_nonneg (sq_nonneg (x - z)) hw.le]
    calc |(x - z) ^ 2 / v - 1| ≤ (x - z) ^ 2 / v + 1 := h3
      _ ≤ (1 + |x| + M) ^ 2 / v + (1 + |x| + M) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right h1 hw.le) h2
      _ = (1 / v + 1) * (1 + |x| + M) ^ 2 := by ring
  have hℓ : ∀ x, |gaussianScaleScore v η₀ x| ≤ κ * (1 + |x| + M) ^ 2 := by
    intro x
    have hp := mixtureDensity_gaussianPDFReal_pos (η := η₀) hv x
    rw [gaussianScaleScore, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have : |∫ z, ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x ∂η₀| ≤
        ∫ z, κ * (1 + |x| + M) ^ 2 * gaussianPDFReal z v x ∂η₀ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hφi x).const_mul _) ?_
      filter_upwards [hη₀] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (hsz x z hz) (gaussianPDFReal_nonneg _ _ _)
    rwa [integral_const_mul] at this
  have hp0 : ∀ x, mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x ≤ c * G x := by
    intro x
    have : |mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x| ≤ ∫ _z, c * G x ∂η₀ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (integrable_const _) ?_
      filter_upwards [hη₀] with z hz
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_gaussEnv hv hz
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at this
    exact (le_abs_self _).trans this
  have hp0nn : ∀ x, 0 ≤ mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x := fun x =>
    (mixtureDensity_gaussianPDFReal_pos hv x).le
  have hℓm := measurable_gaussianScaleScore hv η₀
  have hpm : Measurable (mixtureDensity (fun x z => gaussianPDFReal z v x) η₀) :=
    (isDensityKernel_gaussianPDFReal hv).measurable_mixtureDensity
  have hEm : Measurable fun x : ℝ => c / v * ((1 + |x| + M) * G x) := by
    refine Measurable.const_mul (Measurable.mul (by fun_prop) hGm) _
  have hsq : Integrable (fun x => gaussianScaleScore v η₀ x ^ 2 *
      mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x) := by
    refine integrable_of_abs_le_gaussEnv (hℓm.pow_const 2 |>.mul hpm).aestronglyMeasurable hA
      (M / v) hM 4 (κ ^ 2 * c) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hp0nn x), abs_pow]
    have h1 : |gaussianScaleScore v η₀ x| ^ 2 ≤ (κ * (1 + |x| + M) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hℓ x) 2
    calc |gaussianScaleScore v η₀ x| ^ 2 * mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x
        ≤ (κ * (1 + |x| + M) ^ 2) ^ 2 * (c * G x) :=
          mul_le_mul h1 (hp0 x) (hp0nn x) (by positivity)
      _ = κ ^ 2 * c * ((1 + |x| + M) ^ 4 * G x) := by ring
  refine ⟨fun x => c / v * ((1 + |x| + M) * G x),
    { kernel := isDensityKernel_gaussianPDFReal hv
      support := hη₀
      pos := fun x => mixtureDensity_gaussianPDFReal_pos hv x
      integrable_env := ?_
      lipschitz := ?_
      measurable_score := hℓm
      integrable_score_sq := ?_
      integrable_score_env := ?_
      integrable_score_kernel := ?_
      mean_zero := integral_gaussianScaleScore_mul_eq_zero hv η₀
      info_pos := ?_ }⟩
  · refine integrable_of_abs_le_gaussEnv hEm.aestronglyMeasurable hA (M / v) hM 1 (c / v)
      fun x => ?_
    rw [pow_one, abs_of_nonneg (by have := hG0 x; have := hQ1 x; positivity)]
  · intro x z z' hz hz'
    have hd : ∀ w ∈ Icc (-M) M, HasDerivWithinAt (fun z => gaussianPDFReal z v x)
        (gaussianPDFReal w v x * ((x - w) / v)) (Icc (-M) M) w := fun w _ =>
      (hasDerivAt_gaussianPDFReal_center hv x w).hasDerivWithinAt
    have hb : ∀ w ∈ Icc (-M) M, ‖gaussianPDFReal w v x * ((x - w) / v)‖ ≤
        c / v * ((1 + |x| + M) * G x) := by
      intro w hw'
      have hwM : |w| ≤ M := abs_le.2 hw'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_div,
        abs_of_pos hw]
      have h1 := gaussianPDFReal_le_gaussEnv hv (x := x) hwM
      have h2 : |x - w| ≤ 1 + |x| + M := by have := abs_sub x w; linarith
      calc gaussianPDFReal w v x * (|x - w| / v) ≤ (c * G x) * ((1 + |x| + M) / v) :=
            mul_le_mul h1 (div_le_div_of_nonneg_right h2 hw.le) (by positivity)
              (by have := hG0 x; positivity)
        _ = c / v * ((1 + |x| + M) * G x) := by ring
    have := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (abs_le.1 hz') (abs_le.1 hz)
    simpa only [Real.norm_eq_abs] using this
  · exact hsq
  · refine integrable_of_abs_le_gaussEnv (hℓm.mul hEm).aestronglyMeasurable hA (M / v) hM 3
      (κ * (c / v)) fun x => ?_
    have hE0 : 0 ≤ c / v * ((1 + |x| + M) * G x) := by
      have := hG0 x; have := hQ1 x; positivity
    rw [abs_mul, abs_of_nonneg hE0]
    calc |gaussianScaleScore v η₀ x| * (c / v * ((1 + |x| + M) * G x))
        ≤ (κ * (1 + |x| + M) ^ 2) * (c / v * ((1 + |x| + M) * G x)) :=
          mul_le_mul_of_nonneg_right (hℓ x) (by have := hG0 x; have := hQ1 x; positivity)
      _ = κ * (c / v) * ((1 + |x| + M) ^ 3 * G x) := by ring
  · intro z hz
    have hφx : Measurable fun x => gaussianPDFReal z v x := by
      simp only [gaussianPDFReal]; fun_prop
    refine integrable_of_abs_le_gaussEnv (hℓm.mul hφx).aestronglyMeasurable
      hA (M / v) hM 2 (κ * c) fun x => ?_
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    calc |gaussianScaleScore v η₀ x| * gaussianPDFReal z v x
        ≤ (κ * (1 + |x| + M) ^ 2) * (c * G x) :=
          mul_le_mul (hℓ x) (gaussianPDFReal_le_gaussEnv hv hz) (gaussianPDFReal_nonneg _ _ _)
            (by positivity)
      _ = κ * c * ((1 + |x| + M) ^ 2 * G x) := by ring
  · rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (hp0nn x)) hsq]
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hw
    have hsub : Ioi (M + √(v : ℝ)) ⊆ Function.support (fun x => gaussianScaleScore v η₀ x ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x) := by
      intro x hx
      have hp := mixtureDensity_gaussianPDFReal_pos (η := η₀) hv x
      have hxM : √(v : ℝ) < x - M := by rw [mem_Ioi] at hx; linarith
      set a := ((x - M) ^ 2 / v - 1) / √(v : ℝ) with ha_def
      have ha : 0 < a := by
        have hsq' := Real.sq_sqrt hw.le
        have : (v : ℝ) < (x - M) ^ 2 := by nlinarith
        refine div_pos ?_ hs
        rw [sub_pos, one_lt_div hw]
        exact this
      have hφx : Measurable fun z => ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x := by
        simp only [gaussianPDFReal]; fun_prop
      have hgi : Integrable (fun z => ((x - z) ^ 2 / v - 1) / √(v : ℝ) *
          gaussianPDFReal z v x) η₀ := by
        refine (integrable_const (κ * (1 + |x| + M) ^ 2 * c)).mono' hφx.aestronglyMeasurable ?_
        filter_upwards [hη₀] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        refine mul_le_mul (hsz x z hz) ?_ (gaussianPDFReal_nonneg _ _ _) (by positivity)
        refine mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ (x - z) ^ 2 / (2 * (v : ℝ)) := by positivity
        rw [neg_div]; linarith
      have hnum : a * mixtureDensity (fun x z => gaussianPDFReal z v x) η₀ x ≤
          ∫ z, ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x ∂η₀ := by
        rw [mixtureDensity, ← integral_const_mul]
        refine integral_mono_ae ((hφi x).const_mul a) hgi ?_
        filter_upwards [hη₀] with z hz
        refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
        have h1 : (x - M) ^ 2 ≤ (x - z) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.1 hz).2]) 2
        exact div_le_div_of_nonneg_right (sub_le_sub_right
          (div_le_div_of_nonneg_right h1 hw.le) 1) hs.le
      have hℓpos : 0 < gaussianScaleScore v η₀ x := by
        rw [gaussianScaleScore]
        exact div_pos (lt_of_lt_of_le (mul_pos ha hp) hnum) hp
      exact (mul_pos (pow_pos hℓpos 2) hp).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top

end Gaussian

section NormalInvertible

/-- **The score map of the normal location mixture at embedded parameters** (p. 423):
`ΨE` agrees with the book's `(Ψ₁, Ψ₂)` at every embedded parameter `(√v, h ↦ ∫ h dη)`, where
`Ψ₁(θ, η) = P₀ℓ̇_{θ,η}` and `Ψ₂(θ, η)h = P₀(B_{θ,η}h + h) − P_{θ,η}(B_{θ,η}h + h)`. -/
def IsGaussianMixtureScoreExt {v₁ M : ℝ} (q₀ : gaussianMixtureParamSet v₁ M)
    (ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass) : Prop :=
  ∀ q : gaussianMixtureParamSet v₁ M,
    (ΨE (gaussianMixtureEmb q)).1 = ∫ x, gaussianScaleScore q.1.1 q.1.2 x *
      mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x ∧
    ∀ h : lipUnitClass, (ΨE (gaussianMixtureEmb q)).2 h =
      ∫ p, mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 p.1 *
          (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod q₀.1.2) -
        ∫ p, mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 p.1 *
          (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod q.1.2)

/-- **The derivative `Ψ̇₀` of the normal location mixture on parameter differences**
(p. 425): on `θ − θ₀` for embedded `θ`, `L` is given by the four blocks of the book's `Ψ̇₀`,
`Ψ̇₁₁t = −I₀t`, `Ψ̇₁₂(η − η₀) = −(η − η₀)B*₀ℓ̇₀`, `Ψ̇₂₁t h = −t P₀(A₀h ℓ̇₀)` and
`Ψ̇₂₂(η − η₀)h = −(η − η₀)(h + B*₀B₀h)`. -/
def IsGaussianMixtureDeriv {v₁ M : ℝ} (q₀ : gaussianMixtureParamSet v₁ M)
    (L : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass) : Prop :=
  ∀ q : gaussianMixtureParamSet v₁ M,
    (L (gaussianMixtureEmb q - gaussianMixtureEmb q₀)).1 =
      -((√(q.1.1 : ℝ) - √(q₀.1.1 : ℝ)) * ∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x) -
      (∫ z, (∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x * gaussianPDFReal z q₀.1.1 x)
          ∂q.1.2 -
        ∫ z, (∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x * gaussianPDFReal z q₀.1.1 x)
          ∂q₀.1.2) ∧
    ∀ h : lipUnitClass, (L (gaussianMixtureEmb q - gaussianMixtureEmb q₀)).2 h =
      -((√(q.1.1 : ℝ) - √(q₀.1.1 : ℝ)) *
        ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 h x *
          (gaussianScaleScore q₀.1.1 q₀.1.2 x *
            mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x)) -
      ((∫ z, (h : ℝ → ℝ) z ∂q.1.2 - ∫ z, (h : ℝ → ℝ) z ∂q₀.1.2) +
        (∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2
            h x * gaussianPDFReal z q₀.1.1 x) ∂q.1.2 -
          ∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2
            h x * gaussianPDFReal z q₀.1.1 x) ∂q₀.1.2))

/-- **Continuous invertibility of `Ψ̇₀` for the normal location mixture** (pp. 426–427). If
`L` is additive, homogeneous, and on differences of embedded parameters is given by the
formula for `Ψ̇₀`, then `c‖s(θ − θ')‖ ≤ ‖L(s(θ − θ'))‖` for some `c > 0`, all `s`, and all
embedded parameters `θ, θ'`. -/
theorem exists_pos_mul_norm_le_gaussianMixtureDeriv {v₁ M : ℝ}
    (q₀ : gaussianMixtureParamSet v₁ M) (hv₀ : q₀.1.1 ≠ 0)
    (L : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass)
    (hLsub : ∀ a b, L (a - b) = L a - L b) (hLsmul : ∀ (s : ℝ) a, L (s • a) = s • L a)
    (hL : IsGaussianMixtureDeriv q₀ L) :
    ∃ c > 0, ∀ (s : ℝ) (q q' : gaussianMixtureParamSet v₁ M),
      c * ‖s • (gaussianMixtureEmb q - gaussianMixtureEmb q')‖ ≤
        ‖L (s • (gaussianMixtureEmb q - gaussianMixtureEmb q'))‖ := by
  unfold IsGaussianMixtureDeriv at hL
  obtain ⟨⟨v₀, η₀⟩, hq₀⟩ := q₀
  have hP₀ : IsProbabilityMeasure η₀ := hq₀.2.1
  simp only at hv₀ hL
  obtain ⟨E, H⟩ := mixtureInvertibilityHyp_gaussian hv₀ hq₀.2.2
  obtain ⟨C, hC, hbd⟩ := H.exists_abs_le_mul_of_mixtureDeriv
  refine ⟨C⁻¹, inv_pos.2 hC, fun s q q' => ?_⟩
  have hP : IsProbabilityMeasure q.1.2 := q.2.2.1
  have hP' : IsProbabilityMeasure q'.1.2 := q'.2.2.1
  set e₀ := gaussianMixtureEmb (⟨(v₀, η₀), hq₀⟩ : gaussianMixtureParamSet v₁ M)
  set x := gaussianMixtureEmb q - gaussianMixtureEmb q' with hx
  have hxe : x = (gaussianMixtureEmb q - e₀) - (gaussianMixtureEmb q' - e₀) := by
    rw [hx]; abel
  have hLx : L x = L (gaussianMixtureEmb q - e₀) - L (gaussianMixtureEmb q' - e₀) := by
    rw [hxe, hLsub]
  obtain ⟨h1, h2⟩ := hL q
  obtain ⟨h1', h2'⟩ := hL q'
  have hfst : (L x).1 = mixtureDerivFst volume (fun x z => gaussianPDFReal z v₀ x) η₀
      (gaussianScaleScore v₀ η₀) (√(q.1.1 : ℝ) - √(q'.1.1 : ℝ)) q.1.2 q'.1.2 := by
    rw [hLx, Prod.fst_sub, h1, h1', mixtureDerivFst]
    simp only [mixtureAdjoint]
    ring
  have hsnd : ∀ h : lipUnitClass, (L x).2 h = mixtureDerivSnd volume
      (fun x z => gaussianPDFReal z v₀ x) η₀ (gaussianScaleScore v₀ η₀)
      (√(q.1.1 : ℝ) - √(q'.1.1 : ℝ)) q.1.2 q'.1.2 h := by
    intro h
    rw [hLx, Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply, h2, h2', mixtureDerivSnd]
    simp only [mixtureAdjoint]
    ring
  have hD1 : |mixtureDerivFst volume (fun x z => gaussianPDFReal z v₀ x) η₀
      (gaussianScaleScore v₀ η₀) (√(q.1.1 : ℝ) - √(q'.1.1 : ℝ)) q.1.2 q'.1.2| ≤ ‖L x‖ := by
    rw [← hfst, ← Real.norm_eq_abs]; exact norm_fst_le _
  have hD2 : ∀ h ∈ lipUnitClass, |mixtureDerivSnd volume (fun x z => gaussianPDFReal z v₀ x) η₀
      (gaussianScaleScore v₀ η₀) (√(q.1.1 : ℝ) - √(q'.1.1 : ℝ)) q.1.2 q'.1.2 h| ≤ ‖L x‖ := by
    intro h hh
    rw [← hsnd ⟨h, hh⟩]
    exact (abs_apply_le_norm _ _).trans (norm_snd_le _)
  obtain ⟨ht, hg⟩ := hbd _ q.1.2 q'.1.2 q.2.2.2 q'.2.2.2 _ hD1 hD2
  have hD0 : 0 ≤ ‖L x‖ := norm_nonneg _
  have hxn : ‖x‖ ≤ C * ‖L x‖ := by
    rw [norm_prod_le_iff]
    refine ⟨?_, ?_⟩
    · rw [hx, Prod.fst_sub, gaussianMixtureEmb_fst, gaussianMixtureEmb_fst, Real.norm_eq_abs]
      exact ht
    · refine lp.norm_le_of_forall_le (by positivity) fun h => ?_
      rw [hx, Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply, gaussianMixtureEmb_snd_apply,
        gaussianMixtureEmb_snd_apply, Real.norm_eq_abs]
      exact hg h h.2
  rw [hLsmul, norm_smul, norm_smul, ← mul_assoc, mul_comm C⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [inv_mul_le_iff₀ hC]
  exact hxn

/-- **Differentiability and continuous invertibility for the normal location mixture.**
The extension `ΨE` of the score map, its Fréchet directional derivative `L` from
`frechetDirDiff_gaussianMixture`, and the lower bound `c‖s(θ − θ')‖ ≤ ‖L(s(θ − θ'))‖` on
differences of embedded parameters. -/
theorem frechetDirDiff_gaussianMixture_invertible {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (q₀ : gaussianMixtureParamSet v₁ M) :
    ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
      IsGaussianMixtureScoreExt q₀ ΨE ∧
      ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
        FrechetDirDiff ΨE (range (gaussianMixtureEmb (v₁ := v₁) (M := M)))
          (gaussianMixtureEmb q₀) L ∧ IsGaussianMixtureDeriv q₀ L ∧
        ∃ c > 0, ∀ (s : ℝ) (q q' : gaussianMixtureParamSet v₁ M),
          c * ‖s • (gaussianMixtureEmb q - gaussianMixtureEmb q')‖ ≤
            ‖L (s • (gaussianMixtureEmb q - gaussianMixtureEmb q'))‖ := by
  obtain ⟨ΨE, hΨ, L, hL, hform⟩ := frechetDirDiff_gaussianMixture hv₁ q₀
  have hv₀ : q₀.1.1 ≠ 0 := fun h => by
    have := q₀.2.1
    rw [h, NNReal.coe_zero] at this
    linarith
  exact ⟨ΨE, hΨ, L, hL, hform, exists_pos_mul_norm_le_gaussianMixtureDeriv q₀ hv₀ L
    (fun a b => map_sub L a b) (fun s a => map_smul L s a) hform⟩

/-- **The differentiability and invertibility hypotheses of Theorem 3.3.1 (directional form)
for the normal location mixture.** There are `ΨE`, equal to the book's `Ψ` at every embedded
parameter (`IsGaussianMixtureScoreExt`), and a bounded linear `L`, the Fréchet directional
derivative of `ΨE` within the embedded parameter set at `θ₀` and equal to the book's `Ψ̇₀` on
parameter differences (`IsGaussianMixtureDeriv`), such that `c‖θ − θ₀‖ ≤ ‖L(θ − θ₀)‖` for
embedded `θ` within distance `ρ` of `θ₀`: the hypothesis `hinv` of
`tendsto_measure_linearization_dirDiff` with `Θ` the embedded parameter set and `Ψ' = L`. -/
theorem exists_invertibility_bound_gaussianMixture {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (q₀ : gaussianMixtureParamSet v₁ M) :
    ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass, IsGaussianMixtureScoreExt q₀ ΨE ∧
      ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
        FrechetDirDiff ΨE (range (gaussianMixtureEmb (v₁ := v₁) (M := M)))
          (gaussianMixtureEmb q₀) L ∧ IsGaussianMixtureDeriv q₀ L ∧
        ∃ c > 0, ∃ ρ > 0, ∀ θ ∈ range (gaussianMixtureEmb (v₁ := v₁) (M := M)),
          ‖θ - gaussianMixtureEmb q₀‖ < ρ →
            c * ‖θ - gaussianMixtureEmb q₀‖ ≤ ‖L (θ - gaussianMixtureEmb q₀)‖ := by
  obtain ⟨ΨE, hΨ, L, hL, hform, c, hc, hinv⟩ := frechetDirDiff_gaussianMixture_invertible hv₁ q₀
  refine ⟨ΨE, hΨ, L, hL, hform, c, hc, 1, one_pos, ?_⟩
  rintro _ ⟨q, rfl⟩ -
  simpa using hinv 1 q q₀

/-- A two-point mixing law `(δ₋₁ + δ₁)/2`. -/
private noncomputable def symmetricTwoPointLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure symmetricTwoPointLaw := by
  constructor
  simp only [symmetricTwoPointLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private theorem twoPointLaw_mem :
    ((1 : ℝ≥0), symmetricTwoPointLaw) ∈ gaussianMixtureParamSet (1 / 2) 1 := by
  refine ⟨by norm_num, inferInstance, ?_⟩
  have hs : MeasurableSet {z : ℝ | |z| ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · exact (ae_dirac_iff hs).2 (by norm_num)
  · exact (ae_dirac_iff hs).2 (by norm_num)

/-- Non-vacuity: at the two-component normal mixture `½N(−1, 1) + ½N(1, 1)`, inside the
parameter set of all variances `v ≥ 1/2` and all mixing laws on `[−1, 1]`. -/
example : ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
    IsGaussianMixtureScoreExt ⟨_, twoPointLaw_mem⟩ ΨE ∧
    ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
      FrechetDirDiff ΨE (range (gaussianMixtureEmb (v₁ := 1 / 2) (M := 1)))
        (gaussianMixtureEmb ⟨_, twoPointLaw_mem⟩) L ∧
      IsGaussianMixtureDeriv ⟨_, twoPointLaw_mem⟩ L ∧
      ∃ c > 0, ∃ ρ > 0, ∀ θ ∈ range (gaussianMixtureEmb (v₁ := 1 / 2) (M := 1)),
        ‖θ - gaussianMixtureEmb ⟨_, twoPointLaw_mem⟩‖ < ρ →
          c * ‖θ - gaussianMixtureEmb ⟨_, twoPointLaw_mem⟩‖ ≤
            ‖L (θ - gaussianMixtureEmb ⟨_, twoPointLaw_mem⟩)‖ :=
  exists_invertibility_bound_gaussianMixture (by norm_num) ⟨_, twoPointLaw_mem⟩

/-- Non-vacuity of `MixtureInvertibilityHyp` with a non-degenerate mixing law. -/
example : ∃ E : ℝ → ℝ, MixtureInvertibilityHyp volume (fun x z => gaussianPDFReal z 1 x)
    symmetricTwoPointLaw 1 E (gaussianScaleScore 1 symmetricTwoPointLaw) :=
  mixtureInvertibilityHyp_gaussian one_ne_zero twoPointLaw_mem.2.2

end NormalInvertible

end ZEstimator

end EmpiricalProcess
