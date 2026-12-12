/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootVaryingKernelHessian
import EmpiricalProcess.Literature.CubeRootKernelSecantEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Moving-center population kernel means at a median boundary

Cattaneo, Jansson and Nagasawa (2020), Supplemental Material, Lemma MS(i),
pp. 17–18. The signed index density is a product of a response mean and an
index density. The response mean vanishes at the boundary and is differentiable
there; the bounded index density need only be continuous at that boundary.
The smoothing bandwidth and the normalized displacement are separate sequences.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory Filter Topology Set Real
open scoped ENNReal RealInnerProductSpace

private theorem tendsto_boundary_slope_moving {m : ℝ → ℝ} {a d : ℝ}
    (hm : HasDerivAt m d a) (hm0 : m a = 0)
    {h z : ℕ → ℝ} (hhp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {s : ℝ} (hz : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n ↦ m (a + h n * z n) / h n) atTop (𝓝 (d * s)) := by
  classical
  let q : ℝ → ℝ := Function.update (fun x ↦ (m x - m a) / (x - a)) a d
  have hx : Tendsto (fun n ↦ a + h n * z n) atTop (𝓝 a) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hh.mul hz)
  have hq : Tendsto (fun n ↦ q (a + h n * z n)) atTop (𝓝 d) := by
    simpa only [q, Function.update_self, Function.comp_def] using
      hm.continuousAt_div.tendsto.comp hx
  have he : ∀ n, m (a + h n * z n) / h n = q (a + h n * z n) * z n := by
    intro n
    by_cases hz0 : z n = 0
    · simp [hz0, hm0]
    · have hne : a + h n * z n ≠ a := by
        intro heq
        have hp : h n * z n = 0 := by linarith
        exact (mul_ne_zero (hhp n).ne' hz0) hp
      simp only [q, Function.update_of_ne hne, hm0, sub_zero, add_sub_cancel_left]
      field_simp [(hhp n).ne', hz0]
  exact (hq.mul hz).congr fun n ↦ (he n).symm

private theorem abs_boundary_slope_le {m : ℝ → ℝ} {a L : ℝ}
    (hm0 : m a = 0) (hinc : ∀ t, |m t - m a| ≤ L * |t - a|)
    {h : ℝ} (hh : 0 < h) (s z : ℝ) :
    |m (a + h * (s - z)) / h| ≤ L * (|s| + |z|) := by
  have hb := hinc (a + h * (s - z))
  rw [hm0, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hh] at hb
  rw [abs_div, abs_of_pos hh]
  calc
    |m (a + h * (s - z))| / h ≤ L * (h * |s - z|) / h :=
      div_le_div_of_nonneg_right hb hh.le
    _ = L * |s - z| := by field_simp [hh.ne']
    _ ≤ L * (|s| + |z|) := by
      have hL : 0 ≤ L := by
        have hp := hinc (a + 1)
        simp only [add_sub_cancel_left, abs_one, mul_one] at hp
        exact (abs_nonneg _).trans hp
      exact mul_le_mul_of_nonneg_left (abs_sub s z) hL

/-- Proper integrability of a moving response-density kernel product.
The density derivative is not required. This is the properness step in the
population argument of Cattaneo–Jansson–Nagasawa (2020), supplement pp. 17–18. -/
theorem integrable_boundary_kernel_product {m f Kd : ℝ → ℝ} {a L B : ℝ}
    (hmm : Measurable m) (hfm : Measurable f) (hKm : Measurable Kd)
    (hm0 : m a = 0) (hL : 0 ≤ L) (_hB : 0 ≤ B)
    (hinc : ∀ t, |m t - m a| ≤ L * |t - a|) (hfB : ∀ t, |f t| ≤ B)
    (hK : Integrable Kd) (hKu : Integrable fun s ↦ s * Kd s)
    {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Integrable (fun s ↦ m (a + h * (s - z)) / h * f (a + h * (s - z)) * Kd s) := by
  have hmap : Measurable (fun s ↦ a + h * (s - z)) := by fun_prop
  refine ((hKu.abs.add (hK.abs.const_mul |z|)).const_mul (L * B)).mono'
    ((((hmm.comp hmap).div_const h).mul (hfm.comp hmap)).mul hKm).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hm := abs_boundary_slope_le hm0 hinc hh s z
  have hp := mul_le_mul hm (hfB (a + h * (s - z))) (abs_nonneg _) (by positivity)
  calc
    _ ≤ (L * (|s| + |z|) * B) * |Kd s| :=
      mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; rw [abs_mul]; ring

/-- A moving kernel mean at a zero response boundary needs the response derivative
and continuity of the index density only at that boundary. The normalized
shift tends to zero. This scalar proper dominated-convergence step is the
SF=1 product argument of Cattaneo–Jansson–Nagasawa (2020), supplement pp. 17–18;
no derivative of the product or neighboring-band density derivative is assumed. -/
theorem tendsto_integral_boundary_kernel_product {m f Kd : ℝ → ℝ} {a d L B : ℝ}
    (hmm : Measurable m) (hfm : Measurable f) (hKm : Measurable Kd)
    (hm : HasDerivAt m d a) (hm0 : m a = 0) (hf : ContinuousAt f a)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hinc : ∀ t, |m t - m a| ≤ L * |t - a|) (hfB : ∀ t, |f t| ≤ B)
    (hK : Integrable Kd) (hKu : Integrable fun s ↦ s * Kd s)
    (hK1 : ∫ s, s * Kd s = -1)
    {h z : ℕ → ℝ} (hhp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s, m (a + h n * (s - z n)) / h n *
      f (a + h n * (s - z n)) * Kd s) atTop (𝓝 (-d * f a)) := by
  have hlim : (∫ s, (d * s) * f a * Kd s) = -d * f a := by
    have he : (fun s ↦ (d * s) * f a * Kd s) =
        fun s ↦ (d * f a) * (s * Kd s) := by funext s; ring
    rw [he, integral_const_mul, hK1]
    ring
  rw [← hlim]
  have hz1 : ∀ᶠ n in atTop, |z n| ≤ 1 := by
    have ht := hz.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    exact ht.mono fun _ h ↦ h.le
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ (L * B) * (|s * Kd s| + |Kd s|))
  · exact Eventually.of_forall fun n ↦
      (integrable_boundary_kernel_product hmm hfm hKm hm0 hL hB hinc hfB hK hKu
        (hhp n) (z n)).aestronglyMeasurable
  · filter_upwards [hz1] with n hn
    filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hm := abs_boundary_slope_le hm0 hinc (hhp n) s (z n)
    have hp := mul_le_mul hm (hfB (a + h n * (s - z n))) (abs_nonneg _) (by positivity)
    have hK0 : 0 ≤ |Kd s| := abs_nonneg _
    calc
      _ ≤ (L * (|s| + |z n|) * B) * |Kd s| := mul_le_mul_of_nonneg_right hp hK0
      _ ≤ (L * (|s| + 1) * B) * |Kd s| := by gcongr
      _ = _ := by rw [abs_mul]; ring
  · exact (hKu.abs.add hK.abs).const_mul (L * B)
  · filter_upwards [] with s
    have hsz : Tendsto (fun n ↦ s - z n) atTop (𝓝 s) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hz
    have ht : Tendsto (fun n ↦ a + h n * (s - z n)) atTop (𝓝 a) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hh.mul hsz)
    exact ((tendsto_boundary_slope_moving hm hm0 hhp hh hsz).mul
      (hf.tendsto.comp ht)).mul_const (Kd s)

/-- The conditional median identity removes the index-direction derivative
at the boundary. Joint first differentiability of the error CDF then gives
response slope 2 times its error-coordinate derivative. This is the SF=1
boundary factor in CJN (2020), Condition MS(i) and Lemma MS(i), supplement
pp. 14–18; it assumes no neighboring product-density derivative. -/
theorem hasDerivAt_response_of_joint_cdf_median
    {F : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ} {a : ℝ}
    (hD : HasFDerivAt F D (0, a)) (hmed : ∀ t : ℝ, F (0, t) = 1 / 2) :
    HasDerivAt (fun t : ℝ ↦ 1 - 2 * F (-(t - a), t)) (2 * D (1, 0)) a := by
  have hline : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), t)) ((0 : ℝ), 1) a :=
    (hasDerivAt_const a (0 : ℝ)).prodMk (hasDerivAt_id a)
  have hx : HasDerivAt (fun t : ℝ ↦ F (0, t)) (D (0, 1)) a :=
    hD.comp_hasDerivAt a hline
  have hc : HasDerivAt (fun t : ℝ ↦ F (0, t)) 0 a := by
    convert hasDerivAt_const a (1 / 2 : ℝ) using 1
    exact funext hmed
  have hz : D (0, 1) = 0 := hx.unique hc
  have hg : HasDerivAt (fun t : ℝ ↦ (-(t - a), t)) (-1, 1) a :=
    ((hasDerivAt_id a).sub_const a).neg.prodMk (hasDerivAt_id a)
  have ht : HasDerivAt (fun t : ℝ ↦ F (-(t - a), t)) (D (-1, 1)) a := by
    apply HasFDerivAt.comp_hasDerivAt (x := a) ?_ hg
    simpa only [sub_self, neg_zero] using hD
  have he : D (-1, 1) = -D (1, 0) := by
    rw [show ((-1, 1) : ℝ × ℝ) = -(1, 0) + (0, 1) by ext <;> norm_num,
      map_add, map_neg, hz, add_zero]
  convert (ht.const_mul 2).const_sub 1 using 1
  rw [he]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Proper actual-law signed-density transfer of a kernel Hessian entry at
ANY center. The affine substitution retains the leading raw sign; the actual
Hessian estimator places a minus before its sample average. This is the
population representation in CJN (2020), supplement pp. 17–18. -/
theorem integral_kernelHessianEntry_eq_signed_kernel
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 2) P)
    {κ : E → ℝ → ℝ} {Bκ : ℝ}
    (hκ : HasSignedIndexDensity P (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) (hκB : ∀ v t, |κ v t| ≤ Bκ)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    {h : ℝ} (hh : 0 < h) (θ u w : E) :
    (∫ z, msKernelWeight Kd h θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) =
      ∫ v, (∫ s, κ v (-⟪v, θ⟫ + h * s) / h * Kd s) *
        (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2) := by
  set Q := P.map fun z : Bool × ℝ × E ↦ z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E ↦ z.2.2 := measurable_snd.comp measurable_snd
  have hi0 : Measurable fun v : E ↦ ⟪v, θ⟫ :=
    (continuous_id.inner continuous_const).measurable
  let cuw : E → ℝ := fun v ↦ ⟪v, u⟫ * ⟪v, w⟫
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := fun v ↦ by
    dsimp only [cuw]
    rw [abs_mul]
    calc
      |⟪v, u⟫| * |⟪v, w⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  let A : E → ℝ := fun v ↦ ∫ s, κ v (-⟪v, θ⟫ + h * s) / h * Kd s
  have hAm : Measurable A := by
    have hj : Measurable (Function.uncurry fun v s ↦
        κ v (-⟪v, θ⟫ + h * s) / h * Kd s) := by
      exact ((hκm.comp (measurable_fst.prodMk ((hi0.comp measurable_fst).neg.add
        (measurable_const.mul measurable_snd)))).div_const h).mul (hKdm.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  change _ = ∫ v, A v * cuw v ∂Q
  set g : E × ℝ → ℝ := fun p => cuw p.1 / h ^ 2 * Kd ((p.2 + ⟪p.1, θ⟫) / h) with hg
  have hgm : Measurable g := (hcm.comp measurable_fst).div_const _ |>.mul
    (hKdm.comp ((measurable_snd.add (hi0.comp measurable_fst)).div_const _))
  have hlhs : ∀ z : Bool × ℝ × E, msKernelWeight Kd (h) θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) =
      boolSign z.1 * g (z.2.2, z.2.1) := fun z => by
    simp only [msKernelWeight, hg, cuw]
    ring
  have hFi : Integrable (fun z : Bool × ℝ × E => cuw z.2.2 / h ^ 2) P := by
    refine ((hx2.mul_const (‖u‖ * ‖w‖)).div_const (h ^ 2)).mono'
      ((hcm.comp hx2m).div_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
    exact div_le_div_of_nonneg_right (hcb _) (by positivity)
  have hgi : Integrable (fun z : Bool × ℝ × E => g (z.2.2, z.2.1)) P :=
    integrable_kernel_mul hd hB hfB (hcm.div_const _) hFi hKdm hKd1 θ hh
  have hKt : ∀ a : ℝ, Integrable fun t => Kd ((t + a) / h) := fun a =>
    (hKd1.comp_div hh.ne').comp_add_right a
  have hgκ : ∀ v : E, Integrable fun t => g (v, t) * κ v t := by
    intro v
    refine (((hKt ⟪v, θ⟫).const_mul (cuw v / h ^ 2)).abs.mul_const Bκ).mono'
      ((hgm.comp (measurable_const.prodMk measurable_id)).mul
        (hκm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
  have hint_abs : ∀ v : E, ∫ t, |g (v, t) * κ v t| ≤
      |cuw v| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
    intro v
    have hb : ∫ t, |cuw v / h ^ 2 * Kd ((t + ⟪v, θ⟫) / h)| * Bκ =
        |cuw v| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
      rw [integral_mul_const, integral_eq_mul_integral_affine _ hh (-⟪v, θ⟫)]
      have e : ∀ s, |cuw v / h ^ 2 * Kd ((-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h)| =
          |cuw v| / h ^ 2 * |Kd s| := fun s => by
        rw [show (-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h = s by field_simp; ring, abs_mul,
          abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
      simp_rw [e]
      rw [integral_const_mul]
      ring
    rw [← hb]
    refine integral_mono (hgκ v).abs (((hKt _).const_mul _).abs.mul_const _) fun t => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
  have hgκi : Integrable (fun z : Bool × ℝ × E => ∫ t, |g (z.2.2, t) * κ z.2.2 t|) P := by
    have hjm : Measurable (Function.uncurry fun (z : Bool × ℝ × E) t =>
        |g (z.2.2, t) * κ z.2.2 t|) :=
      continuous_abs.measurable.comp
        ((hgm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)).mul
          (hκm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)))
    refine ((hx2.mul_const (‖u‖ * ‖w‖ / h ^ 2 * Bκ * (h * ∫ s, |Kd s|)))).mono'
      hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => abs_nonneg _)]
    refine (hint_abs _).trans (le_of_eq_of_le rfl ?_)
    have hBκ : 0 ≤ Bκ := (abs_nonneg _).trans (hκB 0 0)
    have hI : 0 ≤ h * ∫ s, |Kd s| :=
      mul_nonneg hh.le (integral_nonneg fun s => abs_nonneg _)
    calc |cuw z.2.2| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|)
        ≤ ‖z.2.2‖ ^ 2 * (‖u‖ * ‖w‖) / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
          gcongr; exact hcb _
      _ = _ := by ring
  have hext := HasSignedIndexDensity.integral_eq_of_integrable hκ
    ((measurable_of_countable boolSign).comp measurable_fst) (fun z => (abs_boolSign z.1).le)
    (measurable_fst.comp measurable_snd) hx2m hκm hgm hgi
    (Eventually.of_forall fun z => hgκ z.2.2) hgκi
  have hinner : ∀ v : E, ∫ t, g (v, t) * κ v t = A v * cuw v := by
    intro v
    rw [integral_eq_mul_integral_affine _ hh (-⟪v, θ⟫)]
    have e1 : ∀ s, g (v, -⟪v, θ⟫ + h * s) * κ v (-⟪v, θ⟫ + h * s) =
        cuw v / h ^ 2 * (κ v (-⟪v, θ⟫ + h * s) * Kd s) := fun s => by
      simp only [hg]
      rw [show (-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h = s by field_simp; ring]
      ring
    simp_rw [e1]
    dsimp only [A]
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, integral_const_mul, integral_div]
    field_simp [hh.ne']
  rw [integral_congr_ae (Eventually.of_forall hlhs), hext]
  simp_rw [hinner]
  rw [hQ]
  exact (integral_map hx2m.aemeasurable (hAm.mul hcm).aestronglyMeasurable).symm

private theorem abs_integral_boundary_kernel_product_le
    {m f Kd : ℝ → ℝ} {a L B : ℝ}
    (hmm : Measurable m) (hfm : Measurable f) (hKm : Measurable Kd)
    (hm0 : m a = 0) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hinc : ∀ t, |m t - m a| ≤ L * |t - a|) (hfB : ∀ t, |f t| ≤ B)
    (hK : Integrable Kd) (hKu : Integrable fun s ↦ s * Kd s)
    {h : ℝ} (hh : 0 < h) (z : ℝ) :
    |∫ s, m (a + h * (s - z)) / h * f (a + h * (s - z)) * Kd s| ≤
      L * B * ((∫ s, |s * Kd s|) + |z| * ∫ s, |Kd s|) := by
  have hi := integrable_boundary_kernel_product hmm hfm hKm hm0 hL hB hinc hfB hK hKu hh z
  have hdom := (hKu.abs.add (hK.abs.const_mul |z|)).const_mul (L * B)
  calc
    _ ≤ ∫ s, |m (a + h * (s - z)) / h * f (a + h * (s - z)) * Kd s| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ s, (L * B) * (|s * Kd s| + |z| * |Kd s|) := by
      apply integral_mono hi.abs hdom
      intro s
      change |m (a + h * (s - z)) / h * f (a + h * (s - z)) * Kd s| ≤
        (L * B) * (|s * Kd s| + |z| * |Kd s|)
      rw [abs_mul, abs_mul]
      have hm := abs_boundary_slope_le hm0 hinc hh s z
      have hp := mul_le_mul hm (hfB (a + h * (s - z))) (abs_nonneg _) (by positivity)
      calc
        _ ≤ (L * (|s| + |z|) * B) * |Kd s| :=
          mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ = _ := by rw [abs_mul]; ring
    _ = _ := by
      rw [integral_const_mul, integral_add hKu.abs (hK.abs.const_mul _), integral_const_mul]

/-- The proper product boundary argument integrated over actual feature values,
allowing deterministic moving centers whose displacement divided by h tends to
zero. Only the response derivative at the zero boundary and density continuity
there are needed. This is the SF=1 bias mechanism of CJN (2020), supplement
Lemma MS(i), pp. 17–18; no product derivative throughout a band is required. -/
theorem tendsto_integral_moving_boundary_product_features
    (Q : Measure E) [IsProbabilityMeasure Q]
    {m f : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {L B : ℝ}
    (hmm : Measurable (Function.uncurry m)) (hfm : Measurable (Function.uncurry f))
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hfB : ∀ v t, |f v t| ≤ B)
    (hm0 : ∀ᵐ v ∂Q, m v (-⟪v, θ0⟫) = 0)
    (hderiv : ∀ᵐ v ∂Q, HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hfcont : ∀ᵐ v ∂Q, ContinuousAt (f v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂Q, ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (hQ3 : Integrable (fun v : E ↦ ‖v‖ ^ 3) Q)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK : Integrable Kd)
    (hKu : Integrable fun s ↦ s * Kd s) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hhp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {z : ℕ → E} (hz : Tendsto z atTop (𝓝 0)) (u w : E) :
    Tendsto (fun n ↦ ∫ v, (∫ s, m v (-⟪v, θ0⟫ + h n * (s - ⟪v, z n⟫)) / h n *
      f v (-⟪v, θ0⟫ + h n * (s - ⟪v, z n⟫)) * Kd s) *
        (⟪v, u⟫ * ⟪v, w⟫) ∂Q) atTop
      (𝓝 (∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫) ∂Q)) := by
  let A : ℕ → E → ℝ := fun n v ↦ ∫ s,
    m v (-⟪v, θ0⟫ + h n * (s - ⟪v, z n⟫)) / h n *
      f v (-⟪v, θ0⟫ + h n * (s - ⟪v, z n⟫)) * Kd s
  let cuw : E → ℝ := fun v ↦ ⟪v, u⟫ * ⟪v, w⟫
  let I0 := ∫ s, |Kd s|
  let I1 := ∫ s, |s * Kd s|
  have hI0 : 0 ≤ I0 := integral_nonneg fun s ↦ abs_nonneg _
  have hI1 : 0 ≤ I1 := integral_nonneg fun s ↦ abs_nonneg _
  have hcm : Measurable cuw := by dsimp only [cuw]; fun_prop
  have hAm : ∀ n, Measurable (A n) := by
    intro n
    let q : E × ℝ → E × ℝ := fun p ↦
      (p.1, -⟪p.1, θ0⟫ + h n * (p.2 - ⟪p.1, z n⟫))
    have hq : Measurable q := by dsimp only [q]; fun_prop
    exact (((hmm.comp hq).div_const (h n)).mul (hfm.comp hq) |>.mul
      (hKm.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := by
    intro v
    dsimp only [cuw]
    rw [abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm v u) (abs_real_inner_le_norm v w)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hz1 : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 := by
    exact (hz.norm.eventually (gt_mem_nhds (by simp : ‖(0 : E)‖ < (1 : ℝ)))).mono
      fun n hn ↦ hn.le
  change Tendsto (fun n ↦ ∫ v, A n v * cuw v ∂Q) atTop _
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v ↦ (L * B * (‖u‖ * ‖w‖)) * (‖v‖ ^ 2 * I1 + ‖v‖ ^ 3 * I0))
  · exact Eventually.of_forall fun n ↦ ((hAm n).mul hcm).aestronglyMeasurable
  · filter_upwards [hz1] with n hn
    filter_upwards [hm0, hinc] with v hv hi
    have hi' : ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t - -⟪v, θ0⟫| := by
      simpa only [sub_neg_eq_add] using hi
    have ha := abs_integral_boundary_kernel_product_le
      (hmm.comp (measurable_const.prodMk measurable_id))
      (hfm.comp (measurable_const.prodMk measurable_id)) hKm hv hL hB hi'
      (hfB v) hK hKu (hhp n) ⟪v, z n⟫
    change |A n v| ≤ L * B * (I1 + |⟪v, z n⟫| * I0) at ha
    have hzv : |⟪v, z n⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg v])
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (L * B * (I1 + ‖v‖ * I0)) * (‖v‖ ^ 2 * (‖u‖ * ‖w‖)) := by
        apply mul_le_mul (ha.trans _) (hcb v) (abs_nonneg _) (by positivity)
        gcongr
      _ = _ := by ring
  · exact ((hQ2.mul_const I1).add (hQ3.mul_const I0)).const_mul _
  · filter_upwards [hm0, hderiv, hfcont, hinc] with v hv hd hf hi
    have hi' : ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t - -⟪v, θ0⟫| := by
      simpa only [sub_neg_eq_add] using hi
    have hzv : Tendsto (fun n ↦ ⟪v, z n⟫) atTop (𝓝 0) := by
      have hc : Continuous (fun x : E ↦ ⟪v, x⟫) := continuous_const.inner continuous_id
      have ht := hc.tendsto (0 : E) |>.comp hz
      simpa only [inner_zero_right, Function.comp_def] using ht
    exact (tendsto_integral_boundary_kernel_product
      (hmm.comp (measurable_const.prodMk measurable_id))
      (hfm.comp (measurable_const.prodMk measurable_id)) hKm hd hv hf hL hB hi'
      (hfB v) hK hKu hK1 hhp hh hzv).mul_const (cuw v)

/-- Actual-law moving-center kernel bias for SF=1 response-density products.
The normalized displacement tends to zero. Proper domination follows from the
source moments; no mean or curvature convergence is supplied as a hypothesis.
CJN (2020), supplement Lemma MS(i), pp. 17–18. -/
theorem tendsto_integral_kernelEntry_moving_of_boundary_product
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f m : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {B L Bκ : ℝ}
    (hd : HasMsCondDensity P f) (hB : 0 ≤ B) (hfB : ∀ v t, |f v t| ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    (hκ : HasSignedIndexDensity P (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun v t ↦ m v t * f v t))
    (hmm : Measurable (Function.uncurry m)) (hfm : Measurable (Function.uncurry f))
    (hκB : ∀ v t, |m v t * f v t| ≤ Bκ) (hL : 0 ≤ L)
    (hm0 : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), m v (-⟪v, θ0⟫) = 0)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hfcont : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK : Integrable Kd)
    (hKu : Integrable fun s ↦ s * Kd s) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {θ : ℕ → E} (hθ : Tendsto (fun n ↦ (h n)⁻¹ • (θ n - θ0)) atTop (𝓝 0))
    (u w : E) :
    Tendsto (fun n ↦ ∫ z, msKernelWeight Kd (h n) (θ n) z *
      (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) atTop
      (𝓝 (∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫)
        ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2))) := by
  let Q := P.map fun z : Bool × ℝ × E ↦ z.2.2
  have hx2m : Measurable fun z : Bool × ℝ × E ↦ z.2.2 := measurable_snd.comp measurable_snd
  have hQp : ∀ p : ℕ, p ≤ 6 → Integrable (fun v : E ↦ ‖v‖ ^ p) Q := by
    intro p hp
    exact (integrable_map_measure
      ((measurable_id.norm.pow_const p).aestronglyMeasurable) hx2m.aemeasurable).mpr
      (integrable_feature_norm_pow_of_six hx6 hp)
  have ht := tendsto_integral_moving_boundary_product_features Q hmm hfm hL hB hfB
    hm0 hderiv hfcont hinc (hQp 2 (by decide)) (hQp 3 (by decide)) hKm hK hKu hK1 hh hh0 hθ u w
  refine ht.congr (fun n ↦ ?_)
  rw [integral_kernelHessianEntry_eq_signed_kernel hd hB
    (fun v t ↦ (le_abs_self _).trans (hfB v t))
    (integrable_feature_norm_pow_of_six hx6 (by decide : 2 ≤ 6)) hκ (hmm.mul hfm) hκB
    hKm hK (hh n) (θ n) u w]
  apply integral_congr_ae
  filter_upwards [] with v
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  have hi : -⟪v, θ n⟫ + h n * s =
      -⟪v, θ0⟫ + h n * (s - ⟪v, (h n)⁻¹ • (θ n - θ0)⟫) := by
    rw [inner_smul_right, inner_sub_right]
    field_simp [(hh n).ne']
    ring
  rw [hi]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_uniform_mean_of_all_moving_sequences
    {a : ℕ → E → ℝ} {H : ℝ} {θ0 : E} {h R : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hR : ∀ n, 0 ≤ R n)
    (hRh : Tendsto (fun n ↦ R n / h n) atTop (𝓝 0))
    (hseq : ∀ θ : ℕ → E,
      Tendsto (fun n ↦ (h n)⁻¹ • (θ n - θ0)) atTop (𝓝 0) →
      Tendsto (fun n ↦ a n (θ n)) atTop (𝓝 H)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ θ : E, ‖θ - θ0‖ ≤ R n → |a n θ - H| ≤ ε := by
  classical
  let θ : ℕ → E := fun n ↦ if hb : ∃ t : E, ‖t - θ0‖ ≤ R n ∧ ε < |a n t - H|
    then hb.choose else θ0
  have hθ : ∀ n, ‖θ n - θ0‖ ≤ R n := by
    intro n
    dsimp only [θ]
    split_ifs with hb
    · exact hb.choose_spec.1
    · simpa only [sub_self, norm_zero] using hR n
  have ht : Tendsto (fun n ↦ (h n)⁻¹ • (θ n - θ0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hRh
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hh n)]
    exact (mul_le_mul_of_nonneg_left (hθ n) (inv_nonneg.mpr (hh n).le)).trans_eq (by ring)
  have hm := hseq θ ht
  have hev : ∀ᶠ n in atTop, |a n (θ n) - H| < ε := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hm) ε hε
  filter_upwards [hev] with n hn t ht
  by_contra! hc
  have hb : ∃ t : E, ‖t - θ0‖ ≤ R n ∧ ε < |a n t - H| := ⟨t, ht, hc⟩
  have hbad : ε < |a n (θ n) - H| := by
    dsimp only [θ]
    rw [dite_eq_left hb]
    exact hb.choose_spec.2
  exact (not_lt_of_ge hbad.le) hn

/-- Uniform local population kernel bias is derived from the proper actual-law
moving-sequence theorem by deterministic bad-center selection. It is not an
assumed uniform-bias or curvature conclusion. CJN (2020), supplement
Lemma MS(i), pp. 17–18, with the SF=1 response-density boundary argument. -/
theorem eventually_uniform_integral_kernelEntry_mean_of_boundary_product
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f m : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {B L Bκ : ℝ}
    (hd : HasMsCondDensity P f) (hB : 0 ≤ B) (hfB : ∀ v t, |f v t| ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    (hκ : HasSignedIndexDensity P (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun v t ↦ m v t * f v t))
    (hmm : Measurable (Function.uncurry m)) (hfm : Measurable (Function.uncurry f))
    (hκB : ∀ v t, |m v t * f v t| ≤ Bκ) (hL : 0 ≤ L)
    (hm0 : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), m v (-⟪v, θ0⟫) = 0)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hfcont : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK : Integrable Kd)
    (hKu : Integrable fun s ↦ s * Kd s) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n)
    (hRh : Tendsto (fun n ↦ R n / h n) atTop (𝓝 0)) (u w : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ θ : E, ‖θ - θ0‖ ≤ R n →
      |(∫ z, msKernelWeight Kd (h n) θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) -
        (∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫)
          ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2))| ≤ ε := by
  apply eventually_uniform_mean_of_all_moving_sequences hh hR hRh _ hε
  intro θ hθ
  exact tendsto_integral_kernelEntry_moving_of_boundary_product hd hB hfB hx6 hκ hmm hfm
    hκB hL hm0 hderiv hfcont hinc hKm hK hKu hK1 hh hh0 hθ u w

end EmpiricalProcess.CubeRoot
