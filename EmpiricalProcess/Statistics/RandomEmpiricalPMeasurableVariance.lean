/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurable

/-!
# Variance-sensitive bounds for arbitrary P-measurable classes

Theorem 2.14.2 and its proof (van der Vaart and Wellner (2023), pp. 331–332)
use the class and its squared image as distinct auxiliary measurable classes.
The results here keep these hypotheses and the literal centered outer mean,
with the library's strict packing integral and explicit base-point term.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem outerLIntegral_empProcSup_sq_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓕))
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => empProcSup P ((fun f z => f z ^ 2) '' 𝓕) y) ≤
      4 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 P +
          (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
            ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ)) := by
  let G := (fun f z => f z ^ 2) '' 𝓕
  have hsmall : ∀ f ∈ 𝓕, ∀ z, |f z ^ 2| ≤ |f z| := by
    intro f hf z
    rw [abs_pow]
    nlinarith [hb f hf z, abs_nonneg (f z)]
  have hGF : ∀ g ∈ G, ∀ z, |g z| ≤ F z := by
    rintro g ⟨f, hf, rfl⟩ z
    exact (hsmall f hf z).trans (h𝓕F f hf z)
  have hi : ∀ g ∈ G, Integrable g P := by
    rintro g ⟨f, hf, rfl⟩
    exact (integrable_const (1 : ℝ)).mono' ((hm f hf).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (hsmall f hf z).trans (hb f hf z))
  have hσ := aemeasurable_iSup_eLpNorm_empiricalMeasure_of_pMeasurable_sq hm hSq n
  have hσG : ∀ y : Fin n → 𝒳,
      (⨆ g ∈ G, eLpNorm g 2 (empiricalMeasure y)) ≤
        ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y) := by
    intro y
    simp only [G, iSup_image]
    refine iSup₂_mono fun f hf => eLpNorm_mono
      ((hm f hf).pow_const 2).aestronglyMeasurable fun z => ?_
    simp only [Real.norm_eq_abs]
    exact hsmall f hf z
  have hJ : uniformEntropyIntegral G F (2 * τ) ≤
      2 * uniformEntropyIntegral 𝓕 F τ := by
    refine iSup_le fun m => iSup_le fun y => iSup_le fun hy => ?_
    calc sampleEntropyIntegral G F y (2 * τ) ≤
        2 * sampleEntropyIntegral 𝓕 F y τ := by
          simpa only [G, mul_div_cancel_left₀ τ two_ne_zero] using
            sampleEntropyIntegral_sqImage_le hm hb F y (2 * τ)
      _ ≤ 2 * uniformEntropyIntegral 𝓕 F τ := by
          gcongr
          exact sampleEntropyIntegral_le_uniform 𝓕 F y hy τ
  have h := outerLIntegral_empProcSup_le_of_radius_majorant P hSq hi hFm hGF hn
    hσ hσG hτ
  refine h.trans ?_
  have hJ' : uniformEntropyIntegral G F (2 * τ) ≤
      2 * uniformEntropyIntegral 𝓕 F (2 * τ) :=
    hJ.trans (mul_le_mul_right (uniformEntropyIntegral_mono 𝓕 F
      (by linarith : τ ≤ 2 * τ)) 2)
  have hφ : ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral G F (2 * τ) ≤
      2 * (ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) := by
    calc ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral G F (2 * τ)
        ≤ ENNReal.ofReal τ + rademacherConst *
          (2 * uniformEntropyIntegral 𝓕 F (2 * τ)) :=
          add_le_add le_rfl (mul_le_mul_right hJ' _)
      _ = ENNReal.ofReal τ + 2 *
          (rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) := by ring
      _ ≤ 2 * ENNReal.ofReal τ + 2 *
          (rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) :=
          add_le_add (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)) le_rfl
      _ = _ := by ring
  let T := eLpNorm F 2 P +
    (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
      ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ
  calc 2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral G F (2 * τ)) * T)
      ≤ 2 * ((2 * (ENNReal.ofReal τ +
        rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ))) * T) :=
          mul_le_mul_right (mul_le_mul_left hφ T) 2
    _ = _ := by ring

private theorem lintegral_radius_sq_le_outer (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1) {B : ℝ≥0∞}
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      B ^ (2 : ℝ) + (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        outerLIntegral (Measure.pi fun _ : Fin n => P)
          (fun y => empProcSup P ((fun f z => f z ^ 2) '' 𝓕) y) := by
  refine (lintegral_sq_supNorm_empirical_le P hm hb hvar hn).trans ?_
  gcongr
  simp_rw [← empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P _ hn]
  exact lintegral_le_outerLIntegral _ _

/-- Theorem 2.14.2 (van der Vaart and Wellner (2023), pp. 331–332), for arbitrary
P-measurable classes and P-measurable squared images. The centered literal supremum
retains its outer mean. The bounded envelope has positive population L2 norm; the
library's strict packing integral contributes the explicit base-point term. -/
theorem outerLIntegral_empProcSup_le_of_pMeasurable_uniformEntropy_variance (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕 : IsPMeasurableClass P 𝓕)
    (hSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓕))
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF1 : ∀ z, |F z| ≤ 1) (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => empProcSup P 𝓕 y) ≤
      4 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) *
        (1 + 8 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P)) * eLpNorm F 2 P := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set J := uniformEntropyIntegral 𝓕 F with hJdef
  set Φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t + K * J (2 * t) with hΦdef
  set Pn := Measure.pi fun _ : Fin n => P
  set A := eLpNorm F 2 P with hAdef
  change outerLIntegral Pn (fun y => empProcSup P 𝓕 y) ≤
    4 * Φ δ * (1 + 8 * Φ δ / (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A)) * A
  have hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1 := fun f hf z =>
    (h𝓕F f hf z).trans ((le_abs_self _).trans (hF1 z))
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (integrable_const (1 : ℝ)).mono' (hm f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb f hf z)
  have hAt : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((eLpNorm_le_of_ae_bound
      hFm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hF1 z)).trans ?_)
    simp
  -- the trivial case `Φ(δ) = ∞`
  by_cases hΦδ : Φ δ = ⊤
  · rw [hΦδ, ENNReal.mul_top (by norm_num),
      ENNReal.top_mul (lt_of_lt_of_le zero_lt_one le_self_add).ne', ENNReal.top_mul hF0]
    exact le_top
  -- properties of `Φ`
  have hΦm : Monotone Φ := fun s t hst => by
    simp only [hΦdef]
    gcongr
    exact uniformEntropyIntegral_mono 𝓕 F (by linarith)
  have hΦs : ∀ C, 1 ≤ C → ∀ t, 0 ≤ t → Φ (C * t) ≤ ENNReal.ofReal C * Φ t := by
    intro C hC t ht
    simp only [hΦdef]
    rw [ENNReal.ofReal_mul (by linarith), show 2 * (C * t) = C * (2 * t) by ring, mul_add]
    refine add_le_add le_rfl ?_
    calc K * J (C * (2 * t)) ≤ K * (ENNReal.ofReal C * J (2 * t)) := by
          gcongr; exact uniformEntropyIntegral_mul_le 𝓕 F hC _
      _ = _ := by ring
  have hΦt : ∀ t, 0 ≤ t → Φ t ≠ ⊤ := by
    intro t ht
    rcases le_or_gt t δ with h | h
    · exact ne_top_of_le_ne_top hΦδ (hΦm h)
    · have := hΦs (t / δ) (by rw [le_div_iff₀ hδ]; linarith) δ hδ.le
      rw [div_mul_cancel₀ t hδ.ne'] at this
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΦδ) this
  -- the second moment of `σₙ`
  set I := ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn with hIdef
  set s := I ^ (2 : ℝ)⁻¹ with hsdef
  have hI1 : I ≤ 1 := by
    calc I ≤ ∫⁻ _, 1 ∂Pn := lintegral_mono fun y => by
          refine ENNReal.rpow_le_one ?_ (by norm_num)
          exact iSup₂_le fun f hf => (eLpNorm_mono_real (hm f hf).aestronglyMeasurable
            fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z).trans
              (eLpNorm_empiricalMeasure_le_one hFm hF1 hn y)
      _ = 1 := by simp
  have hs1 : s ≤ 1 := ENNReal.rpow_le_one hI1 (by norm_num)
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  have hIs : I = s ^ (2 : ℝ) := (ENNReal.rpow_inv_rpow two_ne_zero I).symm
  have hσm := aemeasurable_iSup_eLpNorm_empiricalMeasure_of_pMeasurable_sq hm hSq n
  have hEτ : ∀ τ, 0 < τ → outerLIntegral Pn (fun y => empProcSup P 𝓕 y) ≤
      2 * (Φ τ * (A + s / ENNReal.ofReal τ)) := fun τ hτ =>
    outerLIntegral_empProcSup_le_of_radius_majorant P h𝓕 hint hFm h𝓕F hn
      hσm (fun _ => le_rfl) hτ
  -- the degenerate case `E σₙ² = 0`
  by_cases hs0 : s = 0
  · have h := hEτ δ hδ
    rw [hs0, ENNReal.zero_div, add_zero] at h
    refine h.trans ?_
    calc 2 * (Φ δ * A) ≤ 4 * Φ δ * 1 * A := by
          rw [mul_one, ← mul_assoc]
          gcongr
          norm_num
      _ ≤ _ := by gcongr; exact le_self_add
  -- the main case
  set a := A.toReal with hadef
  set S := s.toReal with hSdef
  have ha : 0 < a := ENNReal.toReal_pos hF0 hAt
  have hS : 0 < S := ENNReal.toReal_pos hs0 hst
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  have hsS : s = ENNReal.ofReal S := (ENNReal.ofReal_toReal hst).symm
  set z := S / a with hzdef
  have hz : 0 < z := div_pos hS ha
  have hsz : s / ENNReal.ofReal z = A := by
    rw [hsS, hAa, ← ENNReal.ofReal_div_of_pos hz, hzdef]
    congr 1
    field_simp
  have hE := hEτ z hz
  rw [hsz] at hE
  have hE2 := outerLIntegral_empProcSup_sq_le P hSq hm hFm h𝓕F hb hn hz
  rw [← hIdef, ← hsdef, hsz] at hE2
  have hvar' := lintegral_radius_sq_le_outer P hm hb hvar hn
  rw [← hIdef] at hvar'
  -- real-valued `Φ`
  set φ : ℝ → ℝ := fun t => (Φ t).toReal with hφdef
  have hΦφ : ∀ t, 0 ≤ t → Φ t = ENNReal.ofReal (φ t) := fun t ht =>
    (ENNReal.ofReal_toReal (hΦt t ht)).symm
  have hφm : MonotoneOn φ (Ioi 0) := fun x _ y hy hxy =>
    ENNReal.toReal_mono (hΦt y (le_of_lt hy)) (hΦm hxy)
  have hφs : ∀ C, 1 ≤ C → ∀ t, 0 < t → φ (C * t) ≤ C * φ t := by
    intro C hC t ht
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΦt t ht.le))
      (hΦs C hC t ht.le)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hφ0 : ∀ t, 0 < t → 0 ≤ φ t := fun _ _ => ENNReal.toReal_nonneg
  have hφz0 := hφ0 z hz
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- the fixed-point inequality (2.14.5)
  have hfix : S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := by
    have h1 : s ^ (2 : ℝ) ≤ (ENNReal.ofReal δ * A) ^ (2 : ℝ) +
        (ENNReal.ofReal (Real.sqrt n))⁻¹ * (4 * (Φ z * (A + A))) := by
      rw [← hIs]
      exact hvar'.trans (by gcongr)
    rw [hsS, hAa, hΦφ z hz.le, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add ha.le ha.le,
      ← ENNReal.ofReal_mul hφz0, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos hsn,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hS.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_two, Real.rpow_two] at h1
    calc S ^ 2 ≤ _ := h1
      _ = δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := by field_simp; ring
  set B := Real.sqrt (8 / (Real.sqrt n * a)) with hBdef
  have hB2 : B ^ 2 = 8 / (Real.sqrt n * a) := Real.sq_sqrt (by positivity)
  have hz2 : z ^ 2 ≤ δ ^ 2 + B ^ 2 * φ z := by
    rw [hB2, hzdef, div_pow, div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := hfix
      _ = (δ ^ 2 + 8 / (Real.sqrt n * a) * φ z) * a ^ 2 := by field_simp
  have hfp := (le_of_sq_le_add_mul hφm hφs hφ0 hφm hφs hφ0 hz hδ hz2).2
  rw [div_pow, hB2] at hfp
  have hφδ0 := hφ0 δ hδ
  -- conclusion
  have hL : 2 * (Φ z * (A + A)) = ENNReal.ofReal (4 * φ z * a) := by
    rw [hΦφ z hz.le, hAa, ← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul hφz0,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hR : ENNReal.ofReal (4 * φ δ * (1 + 8 * φ δ / (δ ^ 2 * Real.sqrt n * a)) * a) =
      4 * Φ δ * (1 + 8 * Φ δ / (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A)) * A := by
    rw [hΦφ δ hδ.le, hAa, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hL] at hE
  refine hE.trans (hR ▸ ENNReal.ofReal_le_ofReal ?_)
  calc 4 * φ z * a ≤ 4 * (φ δ * (1 + φ δ * (8 / (Real.sqrt n * a) / δ ^ 2))) * a := by
        gcongr
    _ = 4 * φ δ * (1 + 8 * φ δ / (δ ^ 2 * Real.sqrt n * a)) * a := by
        field_simp

end EmpiricalProcess
