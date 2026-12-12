/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootTriangularKernelHessian

/-!
# Varying signed-density bias for triangular kernel Hessians

Cattaneo, Jansson and Nagasawa (2020), Section 4.3, p. 2213, uses localization
weights depending on sample size. Supplemental Material, pp. 17-18 and 22,
relates the kernel Hessian to a signed conditional density. Here that density
may vary with sample size. A joint first-order expansion at the index boundary,
with an integrable envelope, supplies the bias limit without a rate condition
on the density's boundary value. The kernel's zero integral cancels that value
separately at each sample size.
-/

namespace EmpiricalProcess.CubeRoot

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

private theorem tendsto_slope_seq_of_firstOrder {φ : ℕ → ℝ → ℝ} {t0 d : ℝ}
    (hfirst : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |φ n t - φ n t0 - d * (t - t0)| ≤ ε * |t - t0|)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => (φ n (t0 + h n * s) - φ n t0) / h n) atTop (𝓝 (d * s)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (|s| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ρ, hρ, hN⟩ := hfirst δ hδ
  have hsmall : ∀ᶠ n in atTop, |h n * s| < ρ := by
    have hz := (hh.mul_const s).abs
    simpa using hz.eventually (gt_mem_nhds (by simpa using hρ : |0 * s| < ρ))
  filter_upwards [hN, hsmall] with n hn hns
  rw [Real.dist_eq]
  have hb := hn (t0 + h n * s) (by simpa using hns)
  have he : (φ n (t0 + h n * s) - φ n t0) / h n - d * s =
      (φ n (t0 + h n * s) - φ n t0 - d * ((t0 + h n * s) - t0)) / h n := by
    field_simp [(hh0 n).ne']
    ring
  rw [he, abs_div, abs_of_pos (hh0 n)]
  have hb' : |φ n (t0 + h n * s) - φ n t0 - d * ((t0 + h n * s) - t0)| ≤
      δ * (h n * |s|) := by
    simpa only [add_sub_cancel_left, abs_mul, abs_of_pos (hh0 n)] using hb
  calc _ ≤ δ * (h n * |s|) / h n := div_le_div_of_nonneg_right hb' (hh0 n).le
    _ = δ * |s| := by field_simp [(hh0 n).ne']
    _ < ε := by
      have heq : δ * (|s| + 1) = ε := by dsimp [δ]; field_simp
      nlinarith

private theorem abs_slope_seq_le {φ : ℕ → ℝ → ℝ} {t0 C : ℝ}
    (hinc : ∀ n t, |φ n t - φ n t0| ≤ C * |t - t0|)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (n : ℕ) (s : ℝ) :
    |(φ n (t0 + h n * s) - φ n t0) / h n| ≤ C * |s| := by
  rw [abs_div, abs_of_pos (hh0 n)]
  have hb := hinc n (t0 + h n * s)
  simp only [add_sub_cancel_left, abs_mul, abs_of_pos (hh0 n)] at hb
  calc _ ≤ C * (h n * |s|) / h n := div_le_div_of_nonneg_right hb (hh0 n).le
    _ = C * |s| := by field_simp [(hh0 n).ne']

private theorem abs_deriv_le_of_firstOrder {φ : ℕ → ℝ → ℝ} {t0 d C : ℝ}
    (hfirst : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |φ n t - φ n t0 - d * (t - t0)| ≤ ε * |t - t0|)
    (hinc : ∀ n t, |φ n t - φ n t0| ≤ C * |t - t0|)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) : |d| ≤ C := by
  have ht := (tendsto_slope_seq_of_firstOrder hfirst hh0 hh 1).abs
  have hb := fun n => abs_slope_seq_le hinc hh0 n 1
  simp only [mul_one, abs_one] at ht hb
  exact le_of_tendsto' ht hb

private theorem tendsto_integral_slope_mul_seq {φ : ℕ → ℝ → ℝ} {t0 d C : ℝ}
    (hφm : ∀ n, Measurable (φ n))
    (hfirst : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |φ n t - φ n t0 - d * (t - t0)| ≤ ε * |t - t0|)
    (hinc : ∀ n t, |φ n t - φ n t0| ≤ C * |t - t0|)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s, (φ n (t0 + h n * s) - φ n t0) / h n * Kd s)
      atTop (𝓝 (-d)) := by
  have hlim : ∫ s, d * (s * Kd s) = -d := by rw [integral_const_mul, hK1]; ring
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun s => C * |s * Kd s|) (fun n => ?_)
    (hKdu.abs.const_mul C) (fun n => ae_of_all _ fun s => ?_)
    (ae_of_all _ fun s => ?_)
  · exact ((((hφm n).comp (measurable_const.add (measurable_const.mul measurable_id))).sub
      measurable_const).div_const _ |>.mul hKdm).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_slope_seq_le hinc hh0 n s) (abs_nonneg _)
  · have ht := (tendsto_slope_seq_of_firstOrder hfirst hh0 hh s).mul_const (Kd s)
    convert ht using 1
    ring


private theorem firstOrder_of_derivative_seq {φ φ' : ℕ → ℝ → ℝ} {t0 d R : ℝ}
    (hR : 0 < R) (hd : ∀ n t, |t - t0| < R → HasDerivAt (φ n) (φ' n t) t)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |φ' n t - d| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |φ n t - φ n t0 - d * (t - t0)| ≤ ε * |t - t0| := by
  intro ε hε
  obtain ⟨ρ, hρ, hN⟩ := hu ε hε
  refine ⟨min ρ R, lt_min hρ hR, hN.mono fun n hn t ht => ?_⟩
  let g : ℝ → ℝ := fun t => φ n t - d * t
  have hgd : ∀ t ∈ ball t0 (min ρ R),
      HasDerivWithinAt g (φ' n t - d) (ball t0 (min ρ R)) t := by
    intro x hx
    have hx' : |x - t0| < min ρ R := by simpa only [mem_ball, Real.dist_eq] using hx
    have hd' : HasDerivAt (fun t : ℝ => φ n t - d * t) (φ' n x - d) x :=
      (hd n x (hx'.trans_le (min_le_right _ _))).fun_sub (hasDerivAt_const_mul d)
    exact hd'.hasDerivWithinAt
  have hgb : ∀ t ∈ ball t0 (min ρ R), ‖φ' n t - d‖ ≤ ε := by
    intro x hx
    have hx' : |x - t0| < min ρ R := by simpa only [mem_ball, Real.dist_eq] using hx
    rw [Real.norm_eq_abs]
    exact hn x (hx'.trans_le (min_le_left _ _))
  have hb := (convex_ball t0 (min ρ R)).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
    (mem_ball_self (lt_min hρ hR)) (show t ∈ ball t0 (min ρ R) by
      simpa only [mem_ball, Real.dist_eq] using ht)
  change |(φ n t - d * t) - (φ n t0 - d * t0)| ≤ ε * |t - t0| at hb
  convert hb using 1
  ring

private theorem firstOrder_mul_seq {m f : ℕ → ℝ → ℝ} {t0 dm f0 Bf : ℝ}
    (hfB : ∀ n t, |f n t| ≤ Bf)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |m n t - m n t0 - dm * (t - t0)| ≤ ε * |t - t0|)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |f n t - f0| ≤ ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |m n t0 * (f n t - f n t0)| ≤ ε * |t - t0|) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ →
        |m n t * f n t - m n t0 * f n t0 - (dm * f0) * (t - t0)| ≤ ε * |t - t0| := by
  intro ε hε
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfB 0 0)
  let δ := ε / (Bf + |dm| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ρm, hρm, hNm⟩ := hm δ hδ
  obtain ⟨ρf, hρf, hNf⟩ := hf δ hδ
  obtain ⟨ρb, hρb, hNb⟩ := hb δ hδ
  refine ⟨min ρm (min ρf ρb), lt_min hρm (lt_min hρf hρb), ?_⟩
  filter_upwards [hNm, hNf, hNb] with n hnM hnF hnB t ht
  have hM := hnM t (ht.trans_le (min_le_left _ _))
  have hF := hnF t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hB := hnB t (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let u := t - t0
  let A := (m n t - m n t0 - dm * u) * f n t
  let B := dm * u * (f n t - f0)
  let D := m n t0 * (f n t - f n t0)
  have hA : |A| ≤ δ * |u| * Bf := by
    dsimp only [A]
    rw [abs_mul]
    exact mul_le_mul hM (hfB n t) (abs_nonneg _) (by positivity)
  have hB' : |B| ≤ |dm| * |u| * δ := by
    dsimp only [B]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have he : m n t * f n t - m n t0 * f n t0 - (dm * f0) * (t - t0) = A + B + D := by
    dsimp [A, B, D, u]
    ring
  rw [he]
  have htri : |A + B + D| ≤ |A| + |B| + |D| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le A B) le_rfl)
  have heq : δ * (Bf + |dm| + 1) = ε := by dsimp [δ]; field_simp
  calc |A + B + D| ≤ δ * |u| * Bf + |dm| * |u| * δ + δ * |u| :=
        htri.trans (add_le_add (add_le_add hA hB') hB)
    _ = ε * |t - t0| := by rw [← heq]; dsimp [u]; ring

private theorem boundary_modulus_of_center_tendsto_zero {m f : ℕ → ℝ → ℝ} {t0 L : ℝ}
    (hm : Tendsto (fun n => m n t0) atTop (𝓝 0))
    (hf : ∀ n t, |f n t - f n t0| ≤ L * |t - t0|) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - t0| < ρ → |m n t0 * (f n t - f n t0)| ≤ ε * |t - t0| := by
  intro ε hε
  have ht : Tendsto (fun n => |m n t0| * L) atTop (𝓝 0) := by
    simpa using hm.abs.mul_const L
  have he : ∀ᶠ n in atTop, |m n t0| * L ≤ ε :=
    (ht.eventually (gt_mem_nhds hε)).mono fun _ hn => hn.le
  refine ⟨1, one_pos, he.mono fun n hn t _ => ?_⟩
  rw [abs_mul]
  calc |m n t0| * |f n t - f n t0| ≤ |m n t0| * (L * |t - t0|) :=
        mul_le_mul_of_nonneg_left (hf n t) (abs_nonneg _)
    _ ≤ ε * |t - t0| := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

section VaryingBias

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

private theorem indexHess_apply_of_integrable_dom {Q : Measure E} {d C : E → ℝ}
    (hdm : Measurable d) (hCi : Integrable (fun v => C v * ‖v‖ ^ 2) Q)
    (hbd : ∀ᵐ v ∂Q, |d v| * ‖v‖ ^ 2 ≤ C v * ‖v‖ ^ 2)
    (θ0 u u' : E) :
    indexHess Q (fun v _ => d v) θ0 u u' =
      -∫ v, d v * (⟪v, u⟫ * ⟪v, u'⟫) ∂Q := by
  have hint : Integrable (fun v => (-d v) • innerRankOne v) Q := by
    apply hCi.mono' (hdm.neg.aestronglyMeasurable.smul
      continuous_innerRankOne.aestronglyMeasurable)
    filter_upwards [hbd] with v hv
    change ‖(-d v) • innerRankOne v‖ ≤ C v * ‖v‖ ^ 2
    simpa only [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg] using hv
  have hint2 : Integrable (fun v => ((-d v) • innerRankOne v) u) Q :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).integrable_comp hint
  rw [indexHess, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hint2, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by simp [innerRankOne_apply]

/-- Kernel-Hessian bias with varying signed conditional densities. A joint
first-order expansion at each index boundary and an integrable center-increment
envelope replace a common signed density. The boundary value may vary arbitrarily;
`∫ Kd = 0` cancels it at each sample size. The assumptions are primitive local
regularity and moment bounds, not convergence of the kernel bias.

This is the varying-density version of the bias argument in Cattaneo, Jansson
and Nagasawa (2020), Supplemental Material, Lemma MS (i), pp. 17-18, for the
CMS Hessian of Section 4.3, p. 2213. Corollary CMS, supplement p. 22, omits precise
Hessian conditions. Here the global signed-density bound and explicit integrable
increment domination are sufficient conditions; full Condition CMS is not derived. -/
theorem tendsto_integral_indexKernelWeight_mul_seq_of_firstOrder
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ : ℕ → E → ℝ → ℝ} {d C : E → ℝ} {θ0 : E} {Bκ : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (κ n))
    (hκm : ∀ n, Measurable (Function.uncurry (κ n))) (hdm : Measurable d)
    (hκB : ∀ n v t, |κ n v t| ≤ Bκ)
    (hCi : Integrable (fun v => C v * ‖v‖ ^ 2) (P.map x2))
    (hinc : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ n t,
      |κ n v t - κ n v (-⟪v, θ0⟫)| ≤ C v * |t - -⟪v, θ0⟫|)
    (hfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |κ n v t - κ n v (-⟪v, θ0⟫) - d v * (t - -⟪v, θ0⟫)| ≤
          ε * |t - -⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u u' : E) :
    Tendsto (fun n => ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) atTop
      (𝓝 (indexHess (P.map x2) (fun v _ => d v) θ0 u u')) := by
  let Q := P.map x2
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono'
      ((hx2.norm.pow_const 2).aestronglyMeasurable)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  have hQ2 : Integrable (fun v : E => ‖v‖ ^ 2) Q :=
    (integrable_map_measure (by fun_prop) hx2.aemeasurable).mpr hx2i
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ :=
    (continuous_id.inner continuous_const).measurable
  set cuw : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, u'⟫ with hcuw
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖u'‖) := fun v => by
    simp only [hcuw, abs_mul]
    have h1 := abs_real_inner_le_norm v u
    have h2 := abs_real_inner_le_norm v u'
    calc |⟪v, u⟫| * |⟪v, u'⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖u'‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set A : ℕ → E → ℝ := fun n v =>
    ∫ s, (κ n v (-⟪v, θ0⟫ + h n * s) - κ n v (-⟪v, θ0⟫)) / h n * Kd s with hA
  have hAm : ∀ n, Measurable (A n) := by
    intro n
    have hj : Measurable (Function.uncurry fun v s =>
        (κ n v (-⟪v, θ0⟫ + h n * s) - κ n v (-⟪v, θ0⟫)) / h n * Kd s) := by
      refine ((((hκm n).comp (measurable_fst.prodMk ((hi0.comp measurable_fst).neg.add
        (measurable_const.mul measurable_snd)))).sub ((hκm n).comp (measurable_fst.prodMk
          (hi0.comp measurable_fst).neg))).div_const _).mul (hKdm.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have hstep1 : ∀ n, (∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) = ∫ v, A n v * cuw v ∂Q := by
    intro n
    have hn := hh0 n
    set g : E × ℝ → ℝ := fun p => cuw p.1 / h n ^ 2 * Kd ((p.2 + ⟪p.1, θ0⟫) / h n) with hg
    have hgm : Measurable g := (hcm.comp measurable_fst).div_const _ |>.mul
      (hKdm.comp ((measurable_snd.add (hi0.comp measurable_fst)).div_const _))
    have hlhs : ∀ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
        (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) = w n z * g (x2 z, x1 z) := fun z => by
      simp only [indexKernelWeight, hg, hcuw]
      ring
    have hgi : Integrable (fun z => w n z * g (x2 z, x1 z)) P := by
      have hi := (memLp_indexKernelWeight_mul_of_weightDensity (hwm n) hx1 hx2
        (hq n) hn (hψ n) hBψ (hψB n) hx4 hKdm hKd2 θ0 u u').1.integrable (by norm_num)
      exact hi.congr (ae_of_all _ hlhs)
    have hKt : ∀ a : ℝ, Integrable fun t => Kd ((t + a) / h n) := fun a =>
      (hKd1.comp_div hn.ne').comp_add_right a
    have hgκ : ∀ v : E, Integrable fun t => g (v, t) * κ n v t := by
      intro v
      refine (((hKt ⟪v, θ0⟫).const_mul (cuw v / h n ^ 2)).abs.mul_const Bκ).mono'
        ((hgm.comp (measurable_const.prodMk measurable_id)).mul
          ((hκm n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hκB n v t) (abs_nonneg _)
    have hint_abs : ∀ v : E, ∫ t, |g (v, t) * κ n v t| ≤
        |cuw v| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
      intro v
      have hb : ∫ t, |cuw v / h n ^ 2 * Kd ((t + ⟪v, θ0⟫) / h n)| * Bκ =
          |cuw v| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
        rw [integral_mul_const, integral_eq_mul_integral_affine _ hn (-⟪v, θ0⟫)]
        have e : ∀ s, |cuw v / h n ^ 2 * Kd ((-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n)| =
            |cuw v| / h n ^ 2 * |Kd s| := fun s => by
          rw [show (-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n = s by field_simp; ring, abs_mul,
            abs_div, abs_of_pos (by positivity : 0 < h n ^ 2)]
        simp_rw [e]
        rw [integral_const_mul]
        ring
      rw [← hb]
      refine integral_mono (hgκ v).abs (((hKt _).const_mul _).abs.mul_const _) fun t => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hκB n v t) (abs_nonneg _)
    have hgκi : Integrable (fun z : Z => ∫ t, |g (x2 z, t) * κ n (x2 z) t|) P := by
      have hjm : Measurable (Function.uncurry fun (z : Z) t =>
          |g (x2 z, t) * κ n (x2 z) t|) :=
        continuous_abs.measurable.comp
          ((hgm.comp ((hx2.comp measurable_fst).prodMk measurable_snd)).mul
            ((hκm n).comp ((hx2.comp measurable_fst).prodMk measurable_snd)))
      refine ((hx2i.mul_const (‖u‖ * ‖u'‖ / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|)))).mono'
        hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => abs_nonneg _)]
      refine (hint_abs _).trans (le_of_eq_of_le rfl ?_)
      have hBκ : 0 ≤ Bκ := (abs_nonneg _).trans (hκB 0 0 0)
      have hI : 0 ≤ h n * ∫ s, |Kd s| :=
        mul_nonneg hn.le (integral_nonneg fun s => abs_nonneg _)
      calc |cuw (x2 z)| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|)
          ≤ ‖x2 z‖ ^ 2 * (‖u‖ * ‖u'‖) / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
            gcongr; exact hcb _
        _ = _ := by ring
    have hext := HasSignedIndexDensity.integral_eq_of_weighted_integrable (hκ n)
      (hwm n) hx1 hx2 (hκm n) hgm hgi (ae_of_all _ fun z => hgκ (x2 z)) hgκi
    have hinner : ∀ v : E, ∫ t, g (v, t) * κ n v t = A n v * cuw v := by
      intro v
      have hKk : Integrable fun s => κ n v (-⟪v, θ0⟫ + h n * s) * Kd s := by
        refine (hKd1.abs.const_mul Bκ).mono' (((hκm n).comp (measurable_const.prodMk
          (measurable_const.add (measurable_const.mul measurable_id)))).mul
          hKdm).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hκB n _ _) (abs_nonneg _)
      rw [integral_eq_mul_integral_affine _ hn (-⟪v, θ0⟫)]
      have e1 : ∀ s, g (v, -⟪v, θ0⟫ + h n * s) * κ n v (-⟪v, θ0⟫ + h n * s) =
          cuw v / h n ^ 2 * (κ n v (-⟪v, θ0⟫ + h n * s) * Kd s) := fun s => by
        simp only [hg]
        rw [show (-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n = s by field_simp; ring]
        ring
      have e2 : ∀ s, (κ n v (-⟪v, θ0⟫ + h n * s) - κ n v (-⟪v, θ0⟫)) / h n * Kd s =
          (h n)⁻¹ * (κ n v (-⟪v, θ0⟫ + h n * s) * Kd s) - (h n)⁻¹ * κ n v (-⟪v, θ0⟫) * Kd s :=
        fun s => by ring
      simp_rw [e1]
      simp only [hA]
      simp_rw [e2]
      rw [integral_sub (hKk.const_mul _) (hKd1.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, hK0]
      field_simp
      ring
    rw [integral_congr_ae (ae_of_all _ hlhs), hext]
    simp_rw [hinner]
    change _ = ∫ v, A n v * cuw v ∂P.map x2
    exact (integral_map hx2.aemeasurable ((hAm n).mul hcm).aestronglyMeasurable).symm
  have hbd : ∀ᵐ v ∂Q, |d v| * ‖v‖ ^ 2 ≤ C v * ‖v‖ ^ 2 := by
    filter_upwards [hfirst, hinc] with v hv hi
    rcases eq_or_ne v 0 with rfl | hne
    · simp
    exact mul_le_mul_of_nonneg_right
      (abs_deriv_le_of_firstOrder (hv hne) (hi hne) hh0 hh) (sq_nonneg _)
  have hlim := indexHess_apply_of_integrable_dom hdm hCi hbd θ0 u u'
  have htarget : indexHess (P.map x2) (fun v _ => d v) θ0 u u' =
      ∫ v, -d v * cuw v ∂Q := by
    rw [hlim, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by dsimp [cuw]; ring
  rw [htarget]
  set I1 := ∫ s, |s * Kd s| with hI1
  have hI1n : 0 ≤ I1 := integral_nonneg fun s => abs_nonneg _
  refine (tendsto_integral_of_dominated_convergence (F := fun n v => A n v * cuw v)
    (f := fun v => -d v * cuw v)
    (fun v => (C v * ‖v‖ ^ 2) * I1 * (‖u‖ * ‖u'‖))
    (fun n => ((hAm n).mul hcm).aestronglyMeasurable)
    (hCi.mul_const I1 |>.mul_const (‖u‖ * ‖u'‖))
    (fun n => ?_) ?_).congr fun n => (hstep1 n).symm
  · filter_upwards [hinc] with v hv
    rcases eq_or_ne v 0 with rfl | hne
    · simp [hcuw]
    have hsl := abs_slope_seq_le (hv hne) hh0 n
    have hAb : |A n v| ≤ C v * I1 := by
      rw [hI1, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun s => abs_nonneg _) (hKdu.abs.const_mul _)
        (ae_of_all _ fun s => ?_))
      change |(κ n v (-⟪v, θ0⟫ + h n * s) - κ n v (-⟪v, θ0⟫)) / h n * Kd s| ≤
        C v * |s * Kd s|
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsl s) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |A n v| * |cuw v| ≤ (C v * I1) * (‖v‖ ^ 2 * (‖u‖ * ‖u'‖)) :=
          mul_le_mul hAb (hcb v) (abs_nonneg _) ((abs_nonneg _).trans hAb)
      _ = _ := by ring
  · filter_upwards [hfirst, hinc] with v hv hi
    rcases eq_or_ne v 0 with rfl | hne
    · simp [hcuw]
    have hκv : ∀ n, Measurable (κ n v) := fun n =>
      (hκm n).comp (measurable_const.prodMk measurable_id)
    have ht := tendsto_integral_slope_mul_seq hκv (hv hne) (hi hne)
      hKdm hKdu hK1 hh0 hh
    exact ht.mul_const (cuw v)

omit [FiniteDimensional ℝ E] in
private theorem exists_firstOrder_dom_of_band {Q : Measure E} [IsFiniteMeasure Q]
    (hQ2 : Integrable (fun v : E => ‖v‖ ^ 2) Q)
    {κ κ' : ℕ → E → ℝ → ℝ} {d : E → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ}
    (hη : 0 < η) (hκB : ∀ n v t, |κ n v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂Q, ∀ n t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ n v) (κ' n v t) t)
    (hbound : ∀ᵐ v ∂Q, ∀ n t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' n v t| ≤ Bκ')
    (hu : ∀ᵐ v ∂Q, v ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
      |t - -⟪v, θ0⟫| < ρ → |κ' n v t - d v| ≤ ε) :
    ∃ C : E → ℝ, Integrable (fun v => C v * ‖v‖ ^ 2) Q ∧
      (∀ᵐ v ∂Q, v ≠ 0 → ∀ n t,
        |κ n v t - κ n v (-⟪v, θ0⟫)| ≤ C v * |t - -⟪v, θ0⟫|) ∧
      (∀ᵐ v ∂Q, v ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t,
        |t - -⟪v, θ0⟫| < ρ →
          |κ n v t - κ n v (-⟪v, θ0⟫) - d v * (t - -⟪v, θ0⟫)| ≤
            ε * |t - -⟪v, θ0⟫|) := by
  let C : E → ℝ := fun v => Bκ' + 2 * Bκ / (η * ‖v‖)
  have he : ∀ v, C v * ‖v‖ ^ 2 = Bκ' * ‖v‖ ^ 2 + (2 * Bκ / η) * ‖v‖ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp [C]
    dsimp [C]
    field_simp [hη.ne', norm_ne_zero_iff.2 hv]
  have hQ1 := integrable_norm_of_integrable_norm_sq hQ2
  refine ⟨C, ((hQ2.const_mul Bκ').add (hQ1.const_mul (2 * Bκ / η))).congr
    (ae_of_all _ fun v => (he v).symm), ?_, ?_⟩
  · filter_upwards [hderiv, hbound] with v hd hb hv n t
    have hρ := mul_pos hη (norm_pos_iff.2 hv)
    have hs := abs_slope_le_of_band hρ (hκB n v)
      (fun t ht => hd n t (by rwa [sub_neg_eq_add] at ht))
      (fun t ht => hb n t (by rwa [sub_neg_eq_add] at ht)) one_pos (t - -⟪v, θ0⟫)
    simpa only [one_mul, div_one, add_sub_cancel] using hs
  · filter_upwards [hderiv, hu] with v hd hu hv
    exact firstOrder_of_derivative_seq (mul_pos hη (norm_pos_iff.2 hv))
      (fun n t ht => hd n t (by rwa [sub_neg_eq_add] at ht)) (hu hv)

/-- A sufficient derivative-band criterion for varying-density kernel bias.
Locally uniform convergence of derivatives supplies the first-order expansion.
This criterion is stronger than continuity of an index density times a response
mean differentiable only at its boundary; the product version below avoids that
extra differentiability requirement while retaining domination and a boundary
interaction condition.

The derivation adapts the dominated-convergence bias step of Cattaneo, Jansson
and Nagasawa (2020), Supplemental Material, Lemma MS (i), pp. 17-18, to the CMS
Hessian defined in Section 4.3, p. 2213. The uniform derivative-band assumptions
are additional sufficient conditions, not a consequence of every Condition CMS
case in supplement p. 22. No literature proposition is assumed. -/
theorem tendsto_integral_indexKernelWeight_mul_seq_of_derivative
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : ℕ → E → ℝ → ℝ} {d : E → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (κ n))
    (hκm : ∀ n, Measurable (Function.uncurry (κ n))) (hdm : Measurable d)
    (hκB : ∀ n v t, |κ n v t| ≤ Bκ)
    (hη : 0 < η)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ n t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ n v) (κ' n v t) t)
    (hbound : ∀ᵐ v ∂(P.map x2), ∀ n t,
      |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' n v t| ≤ Bκ')
    (hu : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ → |κ' n v t - d v| ≤ ε)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u u' : E) :
    Tendsto (fun n => ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) atTop
      (𝓝 (indexHess (P.map x2) (fun v _ => d v) θ0 u u')) := by
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono' (hx2.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  have hQ2 : Integrable (fun v : E => ‖v‖ ^ 2) (P.map x2) :=
    (integrable_map_measure (by fun_prop) hx2.aemeasurable).mpr hx2i
  obtain ⟨C, hCi, hinc, hfirst⟩ := exists_firstOrder_dom_of_band hQ2 hη hκB hderiv hbound hu
  exact tendsto_integral_indexKernelWeight_mul_seq_of_firstOrder P hwm hx1 hx2
    hq hψ hBψ hψB hx4 hκ hκm hdm hκB hCi hinc hfirst
    hKdm hKd1 hKdu hKd2 hK0 hK1 hh0 hh u u'

/-- Varying signed-density bias from a dominated product of a response mean and
an index density. A global product bound and integrable product center-increment
envelope are retained. First-order regularity of the response mean and joint
continuity of the index density suffice with the explicit `hboundary` condition.
The finite-sample boundary mean may be nonzero; a limit-zero boundary mean alone
does not discharge its interaction with the density increment.

This product argument refines the bias step of Cattaneo, Jansson and Nagasawa
(2020), Supplemental Material, Lemma MS (i), pp. 17-18, for the CMS Hessian in
Section 4.3, p. 2213. It avoids differentiability of the index density itself but
does not derive these domination and boundary conditions from all Condition CMS
cases of supplement p. 22. No literature proposition is assumed. -/
theorem tendsto_integral_indexKernelWeight_mul_seq_of_product
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {m f : ℕ → E → ℝ → ℝ} {dm f0 C : E → ℝ} {θ0 : E} {Bκ Bf : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (fun v t => m n v t * f n v t))
    (hmm : ∀ n, Measurable (Function.uncurry (m n)))
    (hfm : ∀ n, Measurable (Function.uncurry (f n)))
    (hdm : Measurable dm) (hf0m : Measurable f0)
    (hκB : ∀ n v t, |m n v t * f n v t| ≤ Bκ) (hfB : ∀ n v t, |f n v t| ≤ Bf)
    (hCi : Integrable (fun v => C v * ‖v‖ ^ 2) (P.map x2))
    (hinc : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ n t,
      |m n v t * f n v t - m n v (-⟪v, θ0⟫) * f n v (-⟪v, θ0⟫)| ≤
        C v * |t - -⟪v, θ0⟫|)
    (hmfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v t - m n v (-⟪v, θ0⟫) - dm v * (t - -⟪v, θ0⟫)| ≤
          ε * |t - -⟪v, θ0⟫|)
    (hfcont : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ → |f n v t - f0 v| ≤ ε)
    (hboundary : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v (-⟪v, θ0⟫) * (f n v t - f n v (-⟪v, θ0⟫))| ≤
          ε * |t - -⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u u' : E) :
    Tendsto (fun n => ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) atTop
      (𝓝 (indexHess (P.map x2) (fun v _ => dm v * f0 v) θ0 u u')) := by
  have hfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v t * f n v t - m n v (-⟪v, θ0⟫) * f n v (-⟪v, θ0⟫) -
          (dm v * f0 v) * (t - -⟪v, θ0⟫)| ≤ ε * |t - -⟪v, θ0⟫| := by
    filter_upwards [hmfirst, hfcont, hboundary] with v hm hf hb hv
    exact firstOrder_mul_seq (fun n t => hfB n v t) (hm hv) (hf hv) (hb hv)
  exact tendsto_integral_indexKernelWeight_mul_seq_of_firstOrder P hwm hx1 hx2
    hq hψ hBψ hψB hx4 hκ (fun n => (hmm n).mul (hfm n)) (hdm.mul hf0m)
    hκB hCi hinc hfirst hKdm hKd1 hKdu hKd2 hK0 hK1 hh0 hh u u'

private theorem tendsto_measure_of_remainder_center_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : ℕ → Ω → ℝ) (m : ℕ → ℝ) (H : ℝ)
    (hrem : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |A n ω - B n ω|}) atTop (𝓝 0))
    (hcen : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |B n ω - m n|}) atTop (𝓝 0))
    (hmean : Tendsto m atTop (𝓝 H)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < |A n ω - H|}) atTop (𝓝 0) := by
  have hthird : 0 < ε / 3 := by positivity
  have hsum : Tendsto (fun n => μ {ω | ε / 3 < |A n ω - B n ω|} +
      μ {ω | ε / 3 < |B n ω - m n|}) atTop (𝓝 0) := by
    simpa using (hrem (ε / 3) hthird).add (hcen (ε / 3) hthird)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  have hm : ∀ᶠ n in atTop, |m n - H| < ε / 3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hmean) (ε / 3) hthird
  filter_upwards [hm] with n hn
  have hsub : {ω | ε < |A n ω - H|} ⊆
      {ω | ε / 3 < |A n ω - B n ω|} ∪ {ω | ε / 3 < |B n ω - m n|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    have h1 := abs_sub_le (A n ω) (B n ω) H
    have h2 := abs_sub_le (B n ω) (m n) H
    change ε < |A n ω - H| at hω
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Operator-norm consistency of actual triangular empirical kernel Hessians
from primitive varying-density first-order regularity. The stochastic conditions
remain `n qₙ hₙ³ → ∞` and `rₙ hₙ^{5/2} → ∞`. No bias or curvature convergence
is assumed. The estimator may depend on the same observations.

This is a sufficient counterpart for the CMS Hessian of Cattaneo, Jansson and
Nagasawa (2020), Section 4.3, p. 2213; supplement p. 22 states a counterpart of
Lemma MS without precise joint-bandwidth conditions. The bias follows the
argument on supplement pp. 17-18, while the pathwise remainder retains a stronger
bandwidth restriction than the entropy argument there. Full primitive Condition
CMS identification and the weaker entropy bandwidth route are not asserted. -/
theorem tendstoOuterProb_indexKernelHess_seq_of_firstOrder
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ : ℕ → E → ℝ → ℝ} {d C : E → ℝ} {θ0 : E} {Bκ : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (κ n))
    (hκm : ∀ n, Measurable (Function.uncurry (κ n))) (hdm : Measurable d)
    (hκB : ∀ n v t, |κ n v t| ≤ Bκ)
    (hCi : Integrable (fun v => C v * ‖v‖ ^ 2) (P.map x2))
    (hinc : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ n t,
      |κ n v t - κ n v (-⟪v, θ0⟫)| ≤ C v * |t - -⟪v, θ0⟫|)
    (hfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |κ n v t - κ n v (-⟪v, θ0⟫) - d v * (t - -⟪v, θ0⟫)| ≤
          ε * |t - -⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {φ : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φ n))
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ) (hφB : ∀ n v t, φ n v t ≤ Bφ)
    (hw4i : ∀ n, Integrable (fun z => |w n z| * ‖x2 z‖ ^ 4) P)
    {A4 : ℝ} (hw4 : ∀ n, (∫ z, |w n z| * ‖x2 z‖ ^ 4 ∂P) ≤ A4)
    {Kbar : ℝ → ℝ}
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {r : ℕ → ℝ}
    (hnqh : Tendsto (fun n : ℕ => n * q n * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω)
      (fun i : Fin n => X i ω)) atTop (fun _ => -indexHess (P.map x2) (fun v _ => d v) θ0) := by
  have hKdm := (continuous_of_abs_sub_le_mul hKbar).measurable
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono'
      ((continuous_norm.measurable.comp hx2).pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  apply tendstoOuterProb_bilin_of_entries (stdOrthonormalBasis ℝ E)
  intro k l ε hε
  let u := (stdOrthonormalBasis ℝ E) k
  let u' := (stdOrthonormalBasis ℝ E) l
  let m : ℕ → ℝ := fun n => -(∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
    (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P)
  let H0 := -(indexHess (P.map x2) (fun v _ => d v) θ0 u u')
  have hbias := tendsto_integral_indexKernelWeight_mul_seq_of_firstOrder P hwm hx1 hx2
    hq hψ hBψ hψB hx4 hκ hκm hdm hκB hCi hinc hfirst hKdm hKd1 hKdu hKd2
    hK0 hK1 hh0 hh u u'
  have hmean : Tendsto m atTop (𝓝 H0) := hbias.neg
  have hrem : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ {ω | δ <
      |indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u' -
        indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u'|})
      atTop (𝓝 0) := fun δ hδ => tendsto_measure_indexKernelHess_remainder_seq P
    hwm hx1 hx2 hφ hBφ hφB hx2i hw4i hw4 hKbar hKbarm hKbar2 hh0 hrh hX hlawn hrate u u' hδ
  have hcenter : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ {ω | δ <
      |indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u' - m n|})
      atTop (𝓝 0) := by
    intro δ hδ
    let V := Bψ * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2
    have hreal : Tendsto (fun n : ℕ => V / (n * q n * h n ^ 3 * δ ^ 2)) atTop (𝓝 0) := by
      have hz := (tendsto_inv_atTop_zero.comp hnqh).const_mul (V / δ ^ 2)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hz
    have htail : Tendsto (fun n : ℕ => ENNReal.ofReal (V / (n * q n * h n ^ 3 * δ ^ 2)))
        atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hv := measure_indexKernelWeight_sub_ge_le_of_weightDensity (hwm n) hx1 hx2
      (hq n) (hh0 n) (hψ n) hBψ (hψB n) hx4 hKdm hKd2 θ0 u u' hX hlawn hδ hn
    apply le_trans (measure_mono (t := {ω | δ ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 (X i ω) *
          (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) -
        ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
          (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P|}) ?_) hv
    intro ω hω
    change δ < |indexKernelHess (w n) x1 x2 Kd (h n) θ0 _ u u' - m n| at hω
    simp only [indexKernelHess_apply, m] at hω
    have he : ∀ a b : ℝ, -a - -b = -(a - b) := by intros; ring
    rw [he, abs_neg] at hω
    exact hω.le
  have hfinal := tendsto_measure_of_remainder_center_mean μ
    (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) _ u u')
    (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) θ0 _ u u') m H0
    hrem hcenter hmean hε
  simpa only [_root_.neg_apply] using hfinal

/-- Actual empirical kernel-Hessian consistency under a varying-density
derivative-band sufficient criterion. The estimator uses the same observations;
its rate, square/absolute-weight densities and weighted feature moments are the
specified inputs. The joint bandwidths remain `n qₙ hₙ³ → ∞` and
`rₙ hₙ^{5/2} → ∞`.

This is a dominated triangular counterpart of the argument of Cattaneo, Jansson
and Nagasawa (2020), Supplemental Material, Lemma MS (i), pp. 17-18, for the CMS
Hessian in Section 4.3, p. 2213. Supplement p. 22 omits precise counterpart
conditions. The derivative-band and pathwise remainder assumptions here are
additional sufficient conditions; full Condition CMS is not derived. -/
theorem tendstoOuterProb_indexKernelHess_seq_of_derivative
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : ℕ → E → ℝ → ℝ} {d : E → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (κ n))
    (hκm : ∀ n, Measurable (Function.uncurry (κ n))) (hdm : Measurable d)
    (hκB : ∀ n v t, |κ n v t| ≤ Bκ)
    (hη : 0 < η)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ n t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ n v) (κ' n v t) t)
    (hbound : ∀ᵐ v ∂(P.map x2), ∀ n t,
      |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' n v t| ≤ Bκ')
    (hu : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ → |κ' n v t - d v| ≤ ε)
    {Kd : ℝ → ℝ} (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {φ : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φ n))
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ) (hφB : ∀ n v t, φ n v t ≤ Bφ)
    (hw4i : ∀ n, Integrable (fun z => |w n z| * ‖x2 z‖ ^ 4) P)
    {A4 : ℝ} (hw4 : ∀ n, (∫ z, |w n z| * ‖x2 z‖ ^ 4 ∂P) ≤ A4)
    {Kbar : ℝ → ℝ}
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {r : ℕ → ℝ}
    (hnqh : Tendsto (fun n : ℕ => n * q n * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω)
      (fun i : Fin n => X i ω)) atTop (fun _ => -indexHess (P.map x2) (fun v _ => d v) θ0) := by
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono' (hx2.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  have hQ2 : Integrable (fun v : E => ‖v‖ ^ 2) (P.map x2) :=
    (integrable_map_measure (by fun_prop) hx2.aemeasurable).mpr hx2i
  obtain ⟨C, hCi, hinc, hfirst⟩ := exists_firstOrder_dom_of_band hQ2 hη hκB hderiv hbound hu
  exact tendstoOuterProb_indexKernelHess_seq_of_firstOrder P hwm hx1 hx2 hq hψ hBψ hψB
    hx4 hκ hκm hdm hκB hCi hinc hfirst
    hKd1 hKdu hKd2 hK0 hK1 hh0 hh hφ hBφ hφB hw4i hw4
    hKbar hKbarm hKbar2 hnqh hrh hX hlawn hrate

/-- Actual empirical kernel-Hessian consistency for a varying product signed
density, from first-order regularity of the response mean and joint continuity
of the index density. Global product boundedness, an integrable product
center-increment envelope and the finite-sample boundary interaction condition
are explicitly retained. The estimator may depend on the same observations.

The dominated bias argument extends Cattaneo, Jansson and Nagasawa (2020),
Supplemental Material, Lemma MS (i), pp. 17-18, to the CMS Hessian of Section 4.3,
p. 2213. Corollary CMS on supplement p. 22 omits its precise Hessian conditions.
The stated domination and stronger pathwise bandwidth conditions are sufficient
for this theorem, not a derivation of all source primitive CMS cases. -/
theorem tendstoOuterProb_indexKernelHess_seq_of_product
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {m f : ℕ → E → ℝ → ℝ} {dm f0 C : E → ℝ} {θ0 : E} {Bκ Bf : ℝ}
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 (fun v t => m n v t * f n v t))
    (hmm : ∀ n, Measurable (Function.uncurry (m n)))
    (hfm : ∀ n, Measurable (Function.uncurry (f n)))
    (hdm : Measurable dm) (hf0m : Measurable f0)
    (hκB : ∀ n v t, |m n v t * f n v t| ≤ Bκ) (hfB : ∀ n v t, |f n v t| ≤ Bf)
    (hCi : Integrable (fun v => C v * ‖v‖ ^ 2) (P.map x2))
    (hinc : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ n t,
      |m n v t * f n v t - m n v (-⟪v, θ0⟫) * f n v (-⟪v, θ0⟫)| ≤
        C v * |t - -⟪v, θ0⟫|)
    (hmfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v t - m n v (-⟪v, θ0⟫) - dm v * (t - -⟪v, θ0⟫)| ≤
          ε * |t - -⟪v, θ0⟫|)
    (hfcont : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ → |f n v t - f0 v| ≤ ε)
    (hboundary : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v (-⟪v, θ0⟫) * (f n v t - f n v (-⟪v, θ0⟫))| ≤
          ε * |t - -⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {φ : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φ n))
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ) (hφB : ∀ n v t, φ n v t ≤ Bφ)
    (hw4i : ∀ n, Integrable (fun z => |w n z| * ‖x2 z‖ ^ 4) P)
    {A4 : ℝ} (hw4 : ∀ n, (∫ z, |w n z| * ‖x2 z‖ ^ 4 ∂P) ≤ A4)
    {Kbar : ℝ → ℝ}
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {r : ℕ → ℝ}
    (hnqh : Tendsto (fun n : ℕ => n * q n * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω)
      (fun i : Fin n => X i ω)) atTop
      (fun _ => -indexHess (P.map x2) (fun v _ => dm v * f0 v) θ0) := by
  have hfirst : ∀ᵐ v ∂(P.map x2), v ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, θ0⟫| < ρ →
        |m n v t * f n v t - m n v (-⟪v, θ0⟫) * f n v (-⟪v, θ0⟫) -
          (dm v * f0 v) * (t - -⟪v, θ0⟫)| ≤ ε * |t - -⟪v, θ0⟫| := by
    filter_upwards [hmfirst, hfcont, hboundary] with v hm hf hb hv
    exact firstOrder_mul_seq (fun n t => hfB n v t) (hm hv) (hf hv) (hb hv)
  exact tendstoOuterProb_indexKernelHess_seq_of_firstOrder P hwm hx1 hx2 hq hψ hBψ hψB
    hx4 hκ (fun n => (hmm n).mul (hfm n)) (hdm.mul hf0m) hκB hCi hinc hfirst
    hKd1 hKdu hKd2 hK0 hK1 hh0 hh hφ hBφ hφB hw4i hw4
    hKbar hKbarm hKbar2 hnqh hrh hX hlawn hrate

end VaryingBias

end

end EmpiricalProcess.CubeRoot
