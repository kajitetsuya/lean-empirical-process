/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CenteredL2Bracketing
import EmpiricalProcess.Statistics.CenteredLindeberg
import EmpiricalProcess.Donsker.UniformInPStdDev

/-!
# Corrected changing-law bracketing CLT without control of the means

Theorem 2.8.10 of van der Vaart and Wellner (2023), p. 265, with the
standard-deviation condition (2.8.5) and the necessary covariance convergence
(C). Population centering is rowwise on the common original index. Neither
mean equicontinuity (M) nor a uniform envelope second-moment bound is used.
All-row proper L2 envelopes and the library's strict-tail and
sqrt(1+log N)-bracketing conventions remain explicit.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]

private theorem integral_populationCenter (P : Measure X) [IsProbabilityMeasure P]
    {f : X → ℝ} (hi : Integrable f P) :
    (∫ x, f x - ∫ y, f y ∂P ∂P) = 0 := by
  rw [integral_sub hi (integrable_const _)]
  simp

private theorem centered_difference_sq (P : Measure X) [IsProbabilityMeasure P]
    {f g : X → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, ((f x - ∫ y, f y ∂P) - (g x - ∫ y, g y ∂P)) ^ 2 ∂P) =
      Var[f - g; P] := by
  rw [variance_eq_integral (hf.sub hg).aemeasurable]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)]
  congr 1
  ring

private theorem centered_local_secondMoments {P : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (P n)] {T : Type*} [PseudoMetricSpace T]
    (P₀ : Measure X) {f : T → X → ℝ} (hf2 : ∀ n t, MemLp (f t) 2 (P n))
    (hρ : ∀ s t, Real.sqrt Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |Real.sqrt Var[f s - f t; P n] - Real.sqrt Var[f s - f t; P₀]| < ε)
    (δ : ℕ → ℝ≥0) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
      (∫ x, ((f s x - ∫ y, f s y ∂P n) - (f t x - ∫ y, f t y ∂P n)) ^ 2 ∂P n))
        atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  let a : ℝ := Real.sqrt (ε / 5)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε / 5 := Real.sq_sqrt (by positivity)
  have hδ : ∀ᶠ n in atTop, (δ n : ℝ) < a :=
    (NNReal.tendsto_coe.2 hδ0).eventually (gt_mem_nhds ha)
  filter_upwards [hconv a ha, hδ] with n hn hδn
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
  rw [centered_difference_sq (P n) (hf2 n s) (hf2 n t)]
  have hsd : Real.sqrt Var[f s - f t; P n] < 2 * a := by
    have h := (abs_lt.1 (hn s t)).2
    linarith [hρ s t, hst.trans hδn]
  have h0 := Real.sqrt_nonneg (Var[f s - f t; P n])
  have hs := Real.sq_sqrt (variance_nonneg (f s - f t) (P n))
  nlinarith

/-- Corrected Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265)
without mean equicontinuity (M), and without P_n F²=O(1). The printed
standard-deviation condition (2.8.5) is retained, with necessary covariance
convergence added. The limiting covariance K is explicit; the corrected
population-bridge case (C) sets K to the covariance under P₀. All-row proper
L2 envelopes are explicit. Bracketing
uses strict widths and sqrt(1+log N), and Lindeberg uses strict tails.
The original empirical process converges on its original common index;
centering is only used inside the proof, not as a replacement statistic. -/
theorem exists_weakConv_seqLaws_of_bracketing_sd_centered
    {P : ℕ → Measure X} [∀ n, IsProbabilityMeasure (P n)]
    {T : Type*} [PseudoMetricSpace T] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure X) {f : T → X → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : X → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : ∀ n, MemLp F 2 (P n))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ x, {y : ℝ | η * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F x) ∂P n)
        atTop (𝓝 0))
    (hρ : ∀ s t, Real.sqrt Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |Real.sqrt Var[f s - f t; P n] - Real.sqrt Var[f s - f t; P₀]| < ε)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (P n) (δ n) (range f)) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ x, (f s x - ∫ y, f s y ∂P n) *
      (f t x - ∫ y, f t y ∂P n) ∂P n) atTop (𝓝 (K s t)))
    {Z : ∀ n, (Fin n → X) → LInf T}
    (hZ : ∀ n x t, Z n x t = (Real.sqrt n)⁻¹ * ∑ i,
      (f t (x i) - ∫ y, f t y ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : Set (LInf T), IsCompact A ∧ ENNReal.ofReal (1 - ε) ≤ ν A) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) Z atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  let fC : ℕ → T → X → ℝ := fun n t x => f t x - ∫ y, f t y ∂P n
  let G : ℕ → X → ℝ := fun n x => F x + ∫ y, F y ∂P n
  have hf2 : ∀ n t, MemLp (f t) 2 (P n) := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun x t => f t x) hfm (hF2 n)
      (fun x t => hfF t x) t
  have hf0 : ∀ n t, (∫ x, fC n t x ∂P n) = 0 := fun n t =>
    integral_populationCenter (P n) ((hf2 n t).integrable one_le_two)
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    (abs_nonneg (f (Classical.arbitrary T) x)).trans (hfF _ x)
  have hG : ∀ n t x, |fC n t x| ≤ G n x := by
    intro n t x
    have hi := (hf2 n t).integrable one_le_two
    have hFi := (hF2 n).integrable one_le_two
    have hm : |∫ y, f t y ∂P n| ≤ ∫ y, F y ∂P n := by
      calc |∫ y, f t y ∂P n| ≤ ∫ y, |f t y| ∂P n := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f t)
        _ ≤ ∫ y, F y ∂P n := integral_mono hi.abs hFi (hfF t)
    exact (abs_sub _ _).trans (add_le_add (hfF t x) hm)
  have hJC : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (P n) (δ n) (range (fC n))) atTop (𝓝 0) := by
    intro δ hδa hδp hδ0
    have hu := ENNReal.Tendsto.const_mul (hJ δ hδa hδp hδ0)
      (a := (2 : ℝ≥0∞)) (Or.inr (by norm_num))
    simp only [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro n
      exact zero_le
    · intro n
      change l2BracketingIntegral (P n) (δ n) (range (fC n)) ≤
        2 * l2BracketingIntegral (P n) (δ n) (range f)
      have he : range (fC n) = ((fun g : X → ℝ => fun x => g x - ∫ y, g y ∂P n) ''
          range f) := by ext g; simp [fC]
      rw [he]
      refine (l2BracketingIntegral_centeredClass_le (P n) (range f)
        (fun g hg => by obtain ⟨t, rfl⟩ := hg; exact hf2 n t) (δ n)).trans ?_
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact bracketingIntegral_mono_radius _
        (div_le_self (NNReal.coe_nonneg _) (by norm_num : (1 : ℝ) ≤ 2))
  apply exists_weakConv_changingLaws_of_bracketing (f := fC) (F := G) hT
    (fun n t => (hfm t).sub_const _) (fun n => hFm.add_const _) hG
    (fun n => (hF2 n).add (memLp_const _))
    (lindeberg_centeredEnvelope (fun _ => hFm) (fun _ => hF0) hF2 hLind)
    (fun δ _ _ hδ0 => centered_local_secondMoments P₀ hf2 hρ hconv δ hδ0) hJC
    (fun s t => (hK s t).congr fun n => by simp only [hf0, sub_zero]; rfl)
  intro n x t
  rw [hZ]
  simp only [hf0, sub_zero]
  rfl

end EmpiricalProcess
