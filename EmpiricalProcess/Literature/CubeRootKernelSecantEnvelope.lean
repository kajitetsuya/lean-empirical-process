/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian
import EmpiricalProcess.Bracketing.L2Defs

/-!
# Proper global-secant envelopes for moving kernel Hessians

Cattaneo, Jansson and Nagasawa (2020), *Bootstrap-Based Inference for Cube
Root Asymptotics*, Econometrica 88, p. 2212 and online appendix, Condition K,
p. 15, Lemma MS(i), pp. 16–18. A measurable extended nonnegative global
secant majorant may be infinite on a Lebesgue-null set. Its proper square
integrability is pulled through the actual conditional-density identity.
No finite-everywhere Lipschitz, bounded-variation or entropy premise is used.
-/

namespace EmpiricalProcess.CubeRoot

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- A global secant majorant in the extended nonnegative reals, as in
Condition K(iii) of Cattaneo–Jansson–Nagasawa (2020), online appendix p. 15.
The source envelope is the smallest such majorant. Finiteness is only AE
when its square has finite Lebesgue integral. -/
def HasKernelSecantEnvelope (Kd : ℝ → ℝ) (G : ℝ → ℝ≥0∞) : Prop :=
  ∀ s t, ENNReal.ofReal |Kd t - Kd s| ≤ G s * ENNReal.ofReal |t - s|

/-- At a finite base point, an extended global secant majorant gives the
ordinary real secant inequality. This is the pointwise step of Condition
K(iii), Cattaneo–Jansson–Nagasawa (2020), supplement pp. 15 and 18. -/
theorem HasKernelSecantEnvelope.real_bound {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hsec : HasKernelSecantEnvelope Kd G) {s : ℝ} (hs : G s ≠ ∞) (t : ℝ) :
    |Kd t - Kd s| ≤ (G s).toReal * |t - s| := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hs ENNReal.ofReal_ne_top) (hsec s t)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg (Kd t - Kd s)),
    ENNReal.toReal_ofReal (abs_nonneg (t - s))] using h

/-- Proper real square integrability of the finite version of an extended
secant majorant, from Condition K(iii), Cattaneo–Jansson–Nagasawa (2020),
supplement p. 15. Infinite values are replaced only on a null set. -/
theorem integrable_secant_toReal_sq {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞) :
    Integrable (fun s ↦ (G s).toReal ^ 2) volume := by
  simpa only [ENNReal.toReal_pow] using
    (integrable_toReal_of_lintegral_ne_top (hG.pow_const 2).aemeasurable hG2)

private theorem ae_secant_ne_top {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞) : ∀ᵐ s ∂volume, G s ≠ ∞ := by
  filter_upwards [ae_lt_top (hG.pow_const 2) hG2] with s hs
  intro h
  exact hs.ne (by simp only [h, ENNReal.top_pow (by decide : 2 ≠ 0)])

private theorem secant_sq_le_of_lt {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hsec : HasKernelSecantEnvelope Kd G) (hG : Measurable G)
    (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞) {s t : ℝ} (hst : s < t) :
    |Kd t - Kd s| ^ 2 ≤ (t - s) * ∫ x, (G x).toReal ^ 2 := by
  have hGi := integrable_secant_toReal_sq hG hG2
  have hmono := setIntegral_mono_on_ae
    (integrableOn_const (C := |Kd t - Kd s| ^ 2) (by simp [Real.volume_Ioc]))
    ((hGi.const_mul ((t - s) ^ 2)).integrableOn) measurableSet_Ioc
    (show ∀ᵐ x ∂volume, x ∈ Ioc s t →
      |Kd t - Kd s| ^ 2 ≤ (t - s) ^ 2 * (G x).toReal ^ 2 from by
      filter_upwards [ae_secant_ne_top hG hG2] with x hx hxt
      have hb : |Kd t - Kd s| ≤ (G x).toReal * (t - s) := by
        calc
          |Kd t - Kd s| ≤ |Kd t - Kd x| + |Kd x - Kd s| := abs_sub_le _ _ _
          _ = |Kd t - Kd x| + |Kd s - Kd x| := by rw [abs_sub_comm (Kd x)]
          _ ≤ (G x).toReal * |t - x| + (G x).toReal * |s - x| :=
            add_le_add (hsec.real_bound hx t) (hsec.real_bound hx s)
          _ = _ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hxt.2),
              abs_of_nonpos (sub_nonpos.mpr hxt.1.le)]
            ring
      have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hst.le, smul_eq_mul,
    integral_const_mul] at hmono
  have hsub := setIntegral_le_integral (s := Ioc s t) hGi
    (ae_of_all _ fun x ↦ sq_nonneg ((G x).toReal))
  have hm := mul_le_mul_of_nonneg_left hsub (sq_nonneg (t - s))
  have hd : 0 < t - s := sub_pos.mpr hst
  nlinarith

/-- The proper global secant condition gives a squared one-half-Hölder bound,
including at exceptional base points where the secant majorant is infinite.
This integrates Condition K(iii), Cattaneo–Jansson–Nagasawa (2020), supplement
p. 15, between the two arguments. No finite-everywhere Lipschitz premise is used. -/
theorem HasKernelSecantEnvelope.sq_sub_le {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hsec : HasKernelSecantEnvelope Kd G) (hG : Measurable G)
    (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞) (s t : ℝ) :
    |Kd t - Kd s| ^ 2 ≤ |t - s| * ∫ x, (G x).toReal ^ 2 := by
  rcases lt_trichotomy s t with h | rfl | h
  · simpa only [abs_of_pos (sub_pos.mpr h)] using secant_sq_le_of_lt hsec hG hG2 h
  · simp
  · have hp := secant_sq_le_of_lt hsec hG hG2 h
    simpa only [abs_sub_comm (Kd s), abs_sub_comm t s,
      abs_of_pos (sub_pos.mpr h)] using hp

/-- Global continuity follows from the square-integrable extended secant
majorant of Condition K(iii), Cattaneo–Jansson–Nagasawa (2020), supplement
p. 15. The proof repairs no kernel values and assumes no uniform-Q entropy. -/
theorem HasKernelSecantEnvelope.continuous {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hsec : HasKernelSecantEnvelope Kd G) (hG : Measurable G)
    (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞) : Continuous Kd := by
  let J : ℝ := ∫ x, (G x).toReal ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun x ↦ sq_nonneg _
  rw [continuous_iff_continuousAt]
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε ^ 2 / (J + 1), by positivity, ?_⟩
  intro t ht
  rw [Real.dist_eq] at ht ⊢
  have hs := hsec.sq_sub_le hG hG2 s t
  change |Kd t - Kd s| ^ 2 ≤ |t - s| * J at hs
  have hm : |t - s| * (J + 1) < ε ^ 2 := by
    exact (lt_div_iff₀ (by positivity : 0 < J + 1)).mp ht
  nlinarith [abs_nonneg (t - s), abs_nonneg (Kd t - Kd s)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurable_index_div (θ : E) (h : ℝ) :
    Measurable (fun z : Bool × ℝ × E ↦ (z.2.1 + ⟪z.2.2, θ⟫) / h) := by
  exact ((measurable_fst.comp measurable_snd).add
    ((continuous_id.inner continuous_const).measurable.comp
      (measurable_snd.comp measurable_snd))).div_const h

/-- A Lebesgue-null set of scaled index values pulls back to a null event
under the ACTUAL conditional density law. This is the measure-theoretic
null-set step underlying Lemma MS(i), Cattaneo–Jansson–Nagasawa (2020),
supplement pp. 17–18. No atomlessness conclusion is supplied as a premise. -/
theorem measure_kernel_index_preimage_null {P : Measure (Bool × ℝ × E)}
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {A : Set ℝ} (hA : MeasurableSet A) (hnull : volume A = 0)
    (θ : E) {h : ℝ} (hh : 0 < h) :
    P {z | (z.2.1 + ⟪z.2.2, θ⟫) / h ∈ A} = 0 := by
  let j : (Bool × ℝ × E) → ℝ := fun z ↦ (z.2.1 + ⟪z.2.2, θ⟫) / h
  have hm : Measurable j := measurable_index_div θ h
  let T : Set (Bool × ℝ × E) := j ⁻¹' A
  have hTm : MeasurableSet T := hA.preimage hm
  have hI := lintegral_kernel_le hd hB hfB (F := fun _ ↦ 1) measurable_const
    (G := A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hA) θ hh
  have heq : (fun z : Bool × ℝ × E ↦ A.indicator (1 : ℝ → ℝ≥0∞) (j z)) =
      T.indicator (1 : (Bool × ℝ × E) → ℝ≥0∞) := by
    funext z
    rfl
  simp only [one_mul] at hI
  change (∫⁻ z, A.indicator 1 (j z) ∂P) ≤ _ at hI
  rw [heq, lintegral_indicator_one hTm, lintegral_indicator_one hA, hnull,
    mul_zero, zero_mul] at hI
  exact le_antisymm hI bot_le

/-- Extended global secant envelopes are finite at the ACTUAL scaled index
almost surely. This uses proper L2 integrability and the conditional density
identity, as required in Condition K(iii)/Lemma MS(i), Cattaneo–Jansson–Nagasawa
(2020), supplement pp. 15 and 18, rather than finite-everywhere assumptions. -/
theorem ae_kernel_secant_ne_top {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (θ : E) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂P, G ((z.2.1 + ⟪z.2.2, θ⟫) / h) ≠ ∞ := by
  have hn : volume {s | G s = ∞} = 0 := by
    simpa only [ae_iff, not_not] using ae_secant_ne_top hG hG2
  have hnull := measure_kernel_index_preimage_null hd hB hfB
    (measurableSet_eq_fun hG measurable_const) hn θ hh
  simpa only [ae_iff, not_not, Set.mem_ofPred_eq] using hnull

/-- The unscaled center-gradient envelope `G(index/h)*||v||^3` for the
moving Hessian class. Cattaneo–Jansson–Nagasawa (2020), supplement p. 18.
The real finite version changes the extended majorant only on a proved null set. -/
noncomputable def kernelSecantEnvelope (G : ℝ → ℝ≥0∞) (h : ℝ) (θ : E)
    (z : Bool × ℝ × E) : ℝ := (G ((z.2.1 + ⟪z.2.2, θ⟫) / h)).toReal * ‖z.2.2‖ ^ 3

/-- A directional center-bracket half-width with parameter mesh `delta`.
Condition K(iii), Cattaneo–Jansson–Nagasawa (2020), supplement p. 18, gives
L2 size of order `delta*h^(-5/2)` under the sixth feature moment. -/
noncomputable def kernelSecantWidth (G : ℝ → ℝ≥0∞) (h : ℝ) (θ : E) (δ : ℝ)
    (u w : E) (z : Bool × ℝ × E) : ℝ :=
  δ / h ^ 3 * kernelSecantEnvelope G h θ z * (‖u‖ * ‖w‖)

/-- Proper L2 pullback and its true square-moment bound for the local
secant envelope. This derives `E Envelope^2 <= B*h*integral G^2*E||v||^6`
from the actual conditional-density law, the analytic Condition K(iii)
moment and the sixth feature moment; Cattaneo–Jansson–Nagasawa (2020),
Lemma MS(i), supplement p. 18. -/
theorem memLp_kernelSecantEnvelope_and_integral_sq_le
    {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (θ : E) {h : ℝ} (hh : 0 < h) :
    MemLp (kernelSecantEnvelope G h θ) 2 P ∧
      ∫ z, kernelSecantEnvelope G h θ z ^ 2 ∂P ≤
        B * h * (∫ s, (G s).toReal ^ 2) * ∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P := by
  have hgm : Measurable (kernelSecantEnvelope G h θ) :=
    (hG.ennreal_toReal.comp (measurable_index_div θ h)).mul
      ((measurable_snd.comp measurable_snd).norm.pow_const 3)
  have hreal := integrable_secant_toReal_sq hG hG2
  have hnorm : Measurable (fun v : E ↦ ‖v‖ ^ 6) := continuous_norm.measurable.pow_const 6
  have hi := integrable_kernel_mul hd hB hfB hnorm hx6
    (hG.ennreal_toReal.pow_const 2) hreal θ hh
  have heq : (fun z : Bool × ℝ × E ↦ kernelSecantEnvelope G h θ z ^ 2) =
      (fun z ↦ ‖z.2.2‖ ^ 6 * (G ((z.2.1 + ⟪z.2.2, θ⟫) / h)).toReal ^ 2) := by
    funext z
    simp only [kernelSecantEnvelope]
    ring
  have hsq : Integrable (fun z ↦ kernelSecantEnvelope G h θ z ^ 2) P := by
    rw [heq]
    exact hi
  refine ⟨(memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 hsq, ?_⟩
  rw [heq]
  exact integral_kernel_le hd hB hfB hnorm (fun _ ↦ by positivity) hx6
    (hG.ennreal_toReal.pow_const 2) (fun _ ↦ sq_nonneg _) hreal θ hh

/-- The proper center-width square bound of order `delta^2/h^5`, hence
`C^2/(r^2*h^5)` at local radius `delta=C/r`. This is the quantitative L2
discriminator for the source-rate Lemma MS(i), Cattaneo–Jansson–Nagasawa
(2020), supplement p. 18; it assumes no empirical-process conclusion. -/
theorem memLp_kernelSecantWidth_and_integral_sq_le
    {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (θ : E) {h : ℝ} (hh : 0 < h) (δ : ℝ) (u w : E) :
    MemLp (kernelSecantWidth G h θ δ u w) 2 P ∧
      ∫ z, kernelSecantWidth G h θ δ u w z ^ 2 ∂P ≤
        B * δ ^ 2 * (‖u‖ * ‖w‖) ^ 2 * (∫ s, (G s).toReal ^ 2) *
          (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P) / h ^ 5 := by
  obtain ⟨hm, hb⟩ := memLp_kernelSecantEnvelope_and_integral_sq_le hd hB hfB hx6 hG hG2 θ hh
  let c : ℝ := δ / h ^ 3 * (‖u‖ * ‖w‖)
  have heq : kernelSecantWidth G h θ δ u w =
      fun z ↦ c * kernelSecantEnvelope G h θ z := by
    funext z
    dsimp only [kernelSecantWidth, c]
    ring
  rw [heq]
  refine ⟨hm.const_mul _, ?_⟩
  have he : (∫ z, (c * kernelSecantEnvelope G h θ z) ^ 2 ∂P) =
      c ^ 2 * ∫ z, kernelSecantEnvelope G h θ z ^ 2 ∂P := by
    simp only [mul_pow, integral_const_mul]
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans (le_of_eq ?_)
  dsimp only [c]
  field_simp [hh.ne']

/-- An entry of the ACTUAL kernel-Hessian summand before the leading minus. The estimator
`msKernelHess` is the NEGATIVE sample average of these entries; the leading
minus is not changed. Cattaneo–Jansson–Nagasawa (2020), p. 2212. -/
noncomputable def kernelHessianEntry (Kd : ℝ → ℝ) (h : ℝ) (θ u w : E)
    (z : Bool × ℝ × E) : ℝ :=
  msKernelWeight Kd h θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem abs_kernelHessianEntry_sub_le {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hsec : HasKernelSecantEnvelope Kd G) {h : ℝ} (hh : 0 < h)
    (a θ u w : E) (z : Bool × ℝ × E)
    (hg : G ((z.2.1 + ⟪z.2.2, a⟫) / h) ≠ ∞) {δ : ℝ} (hθ : ‖θ - a‖ ≤ δ) :
    |kernelHessianEntry Kd h θ u w z - kernelHessianEntry Kd h a u w z| ≤
      kernelSecantWidth G h a δ u w z := by
  let v := z.2.2
  let x := z.2.1
  let c := (G ((x + ⟪v, a⟫) / h)).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hθ
  have hs : |(x + ⟪v, θ⟫) / h - (x + ⟪v, a⟫) / h| ≤ ‖v‖ * δ / h := by
    rw [← sub_div, abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    have he : x + ⟪v, θ⟫ - (x + ⟪v, a⟫) = ⟪v, θ - a⟫ := by
      rw [inner_sub_right]
      ring
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))
  have hk : |Kd ((x + ⟪v, θ⟫) / h) - Kd ((x + ⟪v, a⟫) / h)| ≤ c * (‖v‖ * δ / h) :=
    (hsec.real_bound hg _).trans (mul_le_mul_of_nonneg_left hs hc0)
  have hweight : |msKernelWeight Kd h θ z - msKernelWeight Kd h a z| ≤
      c * (‖v‖ * δ / h) / h ^ 2 := by
    simp only [msKernelWeight]
    rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    have hb : |boolSign z.1| ≤ 1 := (abs_boolSign _).le
    calc
      |boolSign z.1| * (|Kd ((x + ⟪v, θ⟫) / h) - Kd ((x + ⟪v, a⟫) / h)| / h ^ 2)
          ≤ 1 * (c * (‖v‖ * δ / h) / h ^ 2) := by gcongr
      _ = _ := one_mul _
  have hprod : |⟪v, u⟫ * ⟪v, w⟫| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := by
    rw [abs_mul]
    calc
      |⟪v, u⟫| * |⟪v, w⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change |msKernelWeight Kd h θ z * (⟪v, u⟫ * ⟪v, w⟫) -
      msKernelWeight Kd h a z * (⟪v, u⟫ * ⟪v, w⟫)| ≤ _
  rw [← sub_mul, abs_mul]
  refine (mul_le_mul hweight hprod (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  dsimp only [kernelSecantWidth, kernelSecantEnvelope, c, v, x]
  field_simp [hh.ne']

/-- Centerwise brackets cover ALL neighboring parameters on ONE fixed
center's full-measure event, including the source secant-envelope null set.
The event is derived from the actual conditional density and can later be
intersected over countable grids. Cattaneo–Jansson–Nagasawa (2020), Condition
K(iii)/Lemma MS(i), supplement pp. 15 and 18. No uniform-Q entropy is assumed. -/
theorem ae_kernelHessianEntry_center_bracket {P : Measure (Bool × ℝ × E)}
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (a u w : E) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    ∀ᵐ z ∂P, ∀ θ : E, ‖θ - a‖ ≤ δ →
      kernelHessianEntry Kd h a u w z - kernelSecantWidth G h a δ u w z ≤
        kernelHessianEntry Kd h θ u w z ∧
      kernelHessianEntry Kd h θ u w z ≤
        kernelHessianEntry Kd h a u w z + kernelSecantWidth G h a δ u w z := by
  filter_upwards [ae_kernel_secant_ne_top hd hB hfB hG hG2 a hh] with z hz
  intro θ hθ
  have hs := abs_le.1 (abs_kernelHessianEntry_sub_le hsec hh a θ u w z hz hθ)
  constructor <;> linarith

private theorem eLpNorm_two_of_memLp {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {F : Z → ℝ} (hF : MemLp F 2 P) :
    eLpNorm F 2 P = ENNReal.ofReal (Real.sqrt (∫ z, F z ^ 2 ∂P)) := by
  rw [hF.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

/-- Proper L2 center half-width bounded by the square root of the explicit
`delta²/h^5` moment bound. This is the centerwise bracket-size estimate for
Lemma MS(i), Cattaneo–Jansson–Nagasawa (2020), supplement p. 18; no bounded
feature or exponential-moment hypothesis replaces the source sixth moment. -/
theorem eLpNorm_kernelSecantWidth_le
    {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (a : E) {h : ℝ} (hh : 0 < h) (δ : ℝ) (u w : E) :
    eLpNorm (kernelSecantWidth G h a δ u w) 2 P ≤
      ENNReal.ofReal (Real.sqrt (B * δ ^ 2 * (‖u‖ * ‖w‖) ^ 2 *
        (∫ s, (G s).toReal ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P) / h ^ 5)) := by
  obtain ⟨hm, hb⟩ := memLp_kernelSecantWidth_and_integral_sq_le hd hB hfB hx6 hG hG2 a hh δ u w
  rw [eLpNorm_two_of_memLp hm]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hb)

omit [MeasurableSpace E] [BorelSpace E] in
/-- At any finite secant base, the pointwise center half-width controls every
neighboring Hessian entry. This explicit finite-base API supports countable-grid
repair without referring across modules to private helper names. -/
theorem abs_kernelHessianEntry_sub_le_of_secant_finite
    {Kd : ℝ → ℝ} {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    {h : ℝ} (hh : 0 < h) (a θ u w : E) (z : Bool × ℝ × E)
    (hz : G ((z.2.1 + ⟪z.2.2, a⟫) / h) ≠ ∞) {δ : ℝ} (hθ : ‖θ - a‖ ≤ δ) :
    |kernelHessianEntry Kd h θ u w z - kernelHessianEntry Kd h a u w z| ≤
      kernelSecantWidth G h a δ u w z :=
  abs_kernelHessianEntry_sub_le hsec hh a θ u w z hz hθ

omit [InnerProductSpace ℝ E] in
/-- Proper sixth moments imply the lower integer feature moments needed by
kernel brackets and bias domination. This retains the source moment assumption
rather than imposing bounded features. -/
theorem integrable_feature_norm_pow_of_six {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P]
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {p : ℕ} (hp : p ≤ 6) :
    Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ p) P := by
  apply (hx6.add (integrable_const 1)).mono'
    ((by fun_prop : Measurable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ p)).aestronglyMeasurable)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖z.2.2‖ ^ p ≤ ‖z.2.2‖ ^ 6 + 1
  rcases le_or_gt ‖z.2.2‖ 1 with hz | hz
  · have ht : ‖z.2.2‖ ^ p ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz p
    exact ht.trans (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 6))
  · exact (pow_le_pow_right₀ hz.le hp).trans (by linarith)

end EmpiricalProcess.CubeRoot
