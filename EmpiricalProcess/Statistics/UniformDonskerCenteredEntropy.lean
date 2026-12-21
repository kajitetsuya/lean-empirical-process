/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PopulationCenteringEntropyLimits
import EmpiricalProcess.Statistics.CenteredLindeberg
import EmpiricalProcess.Donsker.UniformInPStdDev
import EmpiricalProcess.Donsker.PreGaussianDonsker

/-!
# Corrected uniform-entropy changing-law CLT without mean equicontinuity

Theorem 2.8.9 of van der Vaart and Wellner (2023), p. 265, is stated here
with explicit covariance convergence, the original envelope scale bound,
and actual centered signed-sup measurability. Original entropy is passed to
centered entropy by a proved fixed-law product bound. No mean-equicontinuity
or independent bounded-mean premise is imposed. The actual common-index
empirical process, tight law, Gaussian marginals and continuous paths remain.
The library outside-sup packing convention and stronger measurable-input
interface are distinguished from the source inside-sup covering condition
and its raw-local/global-square P-measurability hypotheses.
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

private theorem centered_pointwise_separant (P : Measure X) [IsProbabilityMeasure P]
    {T : Type*} {f : T → X → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : X → ℝ} (hF2 : MemLp F 2 P) (hfF : ∀ t x, |f t x| ≤ F x)
    (hsep : ∃ A : Set (X → ℝ), A ⊆ range f ∧ A.Countable ∧ ∀ t,
      ∃ a : ℕ → X → ℝ, (∀ k, a k ∈ A) ∧ ∀ x, Tendsto (fun k => a k x) atTop (𝓝 (f t x))) :
    ∃ A : Set (X → ℝ), A ⊆ range (fun t x => f t x - ∫ y, f t y ∂P) ∧ A.Countable ∧
      ∀ t, ∃ a : ℕ → X → ℝ, (∀ k, a k ∈ A) ∧ ∀ x,
        Tendsto (fun k => a k x) atTop (𝓝 (f t x - ∫ y, f t y ∂P)) := by
  obtain ⟨A, hA, hAc, happrox⟩ := hsep
  let v : (X → ℝ) → X → ℝ := fun g x => g x - ∫ y, g y ∂P
  have hAm : ∀ g ∈ A, Measurable g := by
    rintro g hg
    obtain ⟨t, rfl⟩ := hA hg
    exact hfm t
  have hAF : ∀ g ∈ A, ∀ x, |g x| ≤ F x := by
    rintro g hg
    obtain ⟨t, rfl⟩ := hA hg
    exact hfF t
  refine ⟨v '' A, ?_, hAc.image v, fun t => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨s, rfl⟩ := hA hg
    exact mem_range_self s
  · obtain ⟨a, ha, hpt⟩ := happrox t
    have hInt : Tendsto (fun k => ∫ x, a k x ∂P) atTop (𝓝 (∫ x, f t x ∂P)) :=
      tendsto_integral_of_dominated_convergence F
        (fun k => (hAm _ (ha k)).aestronglyMeasurable) (hF2.integrable one_le_two)
        (fun k => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact hAF _ (ha k) x) (Eventually.of_forall hpt)
    exact ⟨fun k => v (a k), fun k => mem_image_of_mem v (ha k),
      fun x => (hpt x).sub hInt⟩

private theorem weak_squareTail_integrable (P : Measure X) {F : X → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) (a : ℝ) :
    Integrable (fun x => {y : ℝ | a ≤ y}.indicator (fun y => y ^ 2) (F x)) P := by
  have h := hF2.integrable_sq.indicator (measurableSet_le (measurable_const (a := a)) hFm)
  convert h using 1
  funext x
  by_cases hx : a ≤ F x <;> simp [Set.indicator, hx]

private theorem strict_squareTail_integrable (P : Measure X) {F : X → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) (a : ℝ) :
    Integrable (fun x => {y : ℝ | a < y}.indicator (fun y => y ^ 2) (F x)) P := by
  have h := hF2.integrable_sq.indicator (measurableSet_lt (measurable_const (a := a)) hFm)
  convert h using 1
  funext x
  by_cases hx : a < F x <;> simp [Set.indicator, hx]

private theorem strict_lindeberg_of_weak {P : ℕ → Measure X} {F : X → ℝ}
    (hFm : Measurable F) (hF2 : ∀ n, MemLp F 2 (P n))
    (hL : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫ x,
      {y : ℝ | η * Real.sqrt n ≤ y}.indicator (fun y => y ^ 2) (F x) ∂P n) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫ x,
      {y : ℝ | η * Real.sqrt n < y}.indicator (fun y => y ^ 2) (F x) ∂P n) atTop (𝓝 0) := by
  intro η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL η hη)
  · intro n
    exact integral_nonneg fun x => by simp only [Set.indicator]; split_ifs <;> positivity
  · intro n
    apply integral_mono (strict_squareTail_integrable _ hFm (hF2 n) _)
      (weak_squareTail_integrable _ hFm (hF2 n) _)
    intro x
    by_cases hx : η * Real.sqrt n < F x
    · simp [Set.indicator, hx, hx.le]
    · simp only [Set.indicator, mem_ofPred_eq, ite_eq_right hx]
      split_ifs <;> positivity

/-- Corrected M-free Theorem 2.8.9 (van der Vaart and Wellner (2023), p. 265)
in the library outside-sup packing convention. The original envelope has a
uniform L2 bound; bounded means and the centered bound are derived. Original
pointwise separability is passed to actual row-centered functions by DCT.
The ACTUAL centered localized signed-sup measurability is explicit and is
not asserted from the source raw-L2-local/global-square P-measurability.
The weak >= Lindeberg tail is accepted and its strict-tail bridge proved.
Covariance K is explicit; K=Cov(P_*) gives the corrected source bridge
when the reference-law and metric assumptions are supplied. P₀ is only
a geometry measure here; its probability and moment properties are not inferred.
An all-n scale bound is used instead of eventual O(1); proper finite initial
rows allow enlargement of the constant. No mean equicontinuity is assumed. -/
theorem exists_weakConv_seqLaws_of_uniformEntropy_sd_centered
    {P : ℕ → Measure X} [∀ n, IsProbabilityMeasure (P n)]
    {T : Type*} [PseudoMetricSpace T] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure X) {f : T → X → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : X → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hfF : ∀ t x, |f t x| ≤ F x)
    (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫ x,
      {y : ℝ | η * Real.sqrt n ≤ y}.indicator (fun y => y ^ 2) (F x) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, Real.sqrt Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |Real.sqrt Var[f s - f t; P n] - Real.sqrt Var[f s - f t; P₀]| < ε)
    (hJ : Tendsto (uniformEntropyIntegral (range f) F) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ A : Set (X → ℝ), A ⊆ range f ∧ A.Countable ∧ ∀ t,
      ∃ a : ℕ → X → ℝ, (∀ k, a k ∈ A) ∧ ∀ x, Tendsto (fun k => a k x) atTop (𝓝 (f t x)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr
        (changingClassArray (fun n t x => f t x - ∫ y, f t y ∂P n) n) δ) (x, e))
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
  obtain ⟨C, hFC⟩ := hFb
  have hF2 : ∀ n, MemLp F 2 (P n) := fun n =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hFC n).trans_lt ENNReal.coe_lt_top)
  have hf2 : ∀ n t, MemLp (f t) 2 (P n) := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun x t => f t x) hfm (hF2 n)
      (fun x t => hfF t x) t
  let fC : ℕ → T → X → ℝ := fun n t x => f t x - ∫ y, f t y ∂P n
  let G : ℕ → X → ℝ := fun n x => F x + ∫ y, F y ∂P n
  have hzero : ∀ n t, (∫ x, fC n t x ∂P n) = 0 := fun n t =>
    integral_populationCenter (P n) ((hf2 n t).integrable one_le_two)
  have hGdom : ∀ n t x, |fC n t x| ≤ G n x := by
    intro n t x
    have hm : |∫ y, f t y ∂P n| ≤ ∫ y, F y ∂P n := by
      calc |∫ y, f t y ∂P n| ≤ ∫ y, |f t y| ∂P n := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f t)
        _ ≤ ∫ y, F y ∂P n := integral_mono ((hf2 n t).integrable one_le_two).abs
          ((hF2 n).integrable one_le_two) (hfF t)
    exact (abs_sub _ _).trans (add_le_add (hfF t x) hm)
  have hGscale : ∃ D : ℝ≥0, ∀ n, eLpNorm (G n) 2 (P n) ≤ D := by
    refine ⟨2 * C, fun n => ?_⟩
    have hm : ‖∫ y, F y ∂P n‖ₑ ≤ eLpNorm F 2 (P n) := by
      have hz : F - (fun _ : X => (0 : ℝ)) = F := by
        funext x
        simp only [Pi.sub_apply, sub_zero]
      simpa only [integral_zero, sub_zero, hz] using
        enorm_integral_sub_le_eLpNorm (hF2 n)
          (memLp_const (0 : ℝ) : MemLp (0 : X → ℝ) 2 (P n))
    have hconst : eLpNorm (fun _ : X => ∫ y, F y ∂P n) 2 (P n) = ‖∫ y, F y ∂P n‖ₑ := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one]
    calc eLpNorm (G n) 2 (P n) ≤ eLpNorm F 2 (P n) +
        eLpNorm (fun _ : X => ∫ y, F y ∂P n) 2 (P n) := eLpNorm_add_le one_le_two
      _ ≤ (C : ℝ≥0∞) + C := add_le_add (hFC n) (hconst.le.trans (hm.trans (hFC n)))
      _ = _ := by simp only [two_mul, ENNReal.coe_add]
  have hJC : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (fC n)) (G n) (δ n)) atTop (𝓝 0) := by
    intro δ _ha hp hδ
    have h := tendsto_uniformEntropyIntegral_centeredClass
      (P := P) (A := range f) (fun g hg => by obtain ⟨t, rfl⟩ := hg; exact hfm t)
      hFm hF0 (fun g hg => by obtain ⟨t, rfl⟩ := hg; exact hfF t) hF2 hJ δ hp hδ
    have he : ∀ n, range (fC n) =
        ((fun g : X → ℝ => fun x => g x - ∫ y, g y ∂P n) '' range f) := by
      intro n
      ext g
      simp [fC]
    simpa only [he] using h
  apply exists_weakConv_changingLaws_of_uniformEntropy (f := fC) (F := G) hT
    (fun n t => (hfm t).sub_const _) (fun n => hFm.add_const _) hGdom hGscale
    (lindeberg_centeredEnvelope (fun _ => hFm) (fun _ => hF0) hF2
      (strict_lindeberg_of_weak hFm hF2 hLind))
    (fun δ _ha _hp hδ => centered_local_secondMoments P₀ hf2 hρ hconv δ hδ) hJC
    (fun n => centered_pointwise_separant (P n) hfm (hF2 n) hfF hsep) hmeas
    (fun s t => (hK s t).congr fun n => by simp only [hzero, sub_zero]; rfl)
  intro n x t
  rw [hZ]
  simp only [hzero, sub_zero]
  rfl

end EmpiricalProcess
