/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPMeasurablePairs

/-!
# Outer expected moduli under actual local P-measurability

The local symmetrization step of Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262) uses the actual raw-L2-localized
difference class. Its P-measurability permits Fubini for signed suprema.
The squared-pair deviation retains its measurable cover and outer mean.
No countable approximating subclass is supplied or inferred.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set RandomEmpirical
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem outerLIntegral_empModulus_le_affine
    (P : Measure X) [IsProbabilityMeasure P] {G : Set (X → ℝ)}
    (hm : ∀ f ∈ G, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) (hF2 : MemLp F 2 P)
    {δ : ℝ} (hδ : 0 < δ) (hPm : IsPMeasurableClass P (closeDiffs P G δ))
    {A B : ℝ≥0∞}
    (hper : ∀ {n : ℕ} (y : Fin n → X), 0 < n →
      ∀ (S : Set ((X → ℝ) × (X → ℝ))), (∀ p ∈ S, p.1 ∈ G ∧ p.2 ∈ G) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
        ∂rademacherMeasure n ≤ A * eLpNorm F 2 (empiricalMeasure y) + B * θ)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empModulus P G δ) ≤
      2 * (A * eLpNorm F 2 P + B * (ENNReal.ofReal δ +
        (outerLIntegral (Measure.pi fun _ : Fin n => P) (sqDev P G) /
          ENNReal.ofReal δ + ENNReal.ofReal δ) / 2)) := by
  let Pn := Measure.pi fun _ : Fin n => P
  let H := closeDiffs P G δ
  have hmemL2 : ∀ f ∈ G, MemLp f 2 P := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real (hm f hf).aestronglyMeasurable (hGF f hf)).trans_lt hF2.eLpNorm_lt_top
  have hmem : ∀ f ∈ G, ∀ g ∈ G, MemLp (f - g) 2 P :=
    fun f hf g hg => (hmemL2 f hf).sub (hmemL2 g hg)
  have hi : ∀ h ∈ H, Integrable h P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hmem _ hp.1 _ hp.2.1).integrable one_le_two
  have hsym := EmpiricalProcess.outerLIntegral_empiricalSup_le P hPm.1 hi n
  rw [hPm.outerLIntegral_symmetrizedSup_eq_lintegral_prod n] at hsym
  let c := ENNReal.ofReal δ
  let D := measurableCover Pn (sqDev P G)
  let N := fun y : Fin n → X => eLpNorm F 2 (empiricalMeasure y)
  have hDm : Measurable D := measurable_measurableCover _ _
  have hNm : Measurable N := measurable_eLpNorm_empiricalMeasure hFm n
  have hscale : outerLIntegral Pn (fun y => ENNReal.ofReal (Real.sqrt n) *
      empiricalSup P H n y) = ENNReal.ofReal (Real.sqrt n) *
        outerLIntegral Pn (empiricalSup P H n) :=
    outerLIntegral_const_mul (Real.sqrt n).toNNReal _
  calc _ ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (Real.sqrt n) *
        empiricalSup P H n y) := outerLIntegral_mono fun y => empModulus_le P G δ y
    _ ≤ ENNReal.ofReal (Real.sqrt n) * (2 * ∫⁻ y, ∫⁻ e,
        symmetrizedSup H n (y, e) ∂rademacherMeasure n ∂Pn) := by
      rw [hscale]
      gcongr
    _ = 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
        (∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n) ∂Pn := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring
    _ ≤ 2 * ∫⁻ y, A * N y + B * (c + (D y / c + c) / 2) ∂Pn := by
      gcongr with y
      refine (ofReal_sqrt_mul_lintegral_closeDiffs_le hmem hn y (hper y hn) hδ).trans ?_
      gcongr
      exact le_measurableCover Pn (sqDev P G) y
    _ = 2 * (A * ∫⁻ y, N y ∂Pn + B * (c + ((∫⁻ y, D y ∂Pn) / c + c) / 2)) := by
      have he : ∀ y, A * N y + B * (c + (D y / c + c) / 2) =
          (B * c + B * (c * 2⁻¹)) + B * (c⁻¹ * 2⁻¹) * D y + A * N y := by
        intro y
        simp only [div_eq_mul_inv]
        ring
      rw [lintegral_congr he, lintegral_add_right _ (hNm.const_mul _),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hDm, lintegral_const_mul _ hNm]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      change _ ≤ 2 * (A * eLpNorm F 2 P + B * (c + (_ / c + c) / 2))
      rw [← outerLIntegral_eq_lintegral_measurableCover]
      gcongr
      exact lintegral_eLpNorm_empiricalMeasure_le P hFm hn

private theorem empiricalSup_pairSq_eq_sqDev (P : Measure X) {G : Set (X → ℝ)}
    {n : ℕ} (hn : 0 < n) :
    empiricalSup P (image2 (fun f g x => (f x - g x) ^ 2) G G) n = sqDev P G := by
  funext y
  simp only [empiricalSup, sqDev, iSup_image2]
  refine iSup_congr fun f => iSup_congr fun hf => iSup_congr fun g => iSup_congr fun hg => ?_
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

variable {I : Type*} {P : I → Measure X} [∀ i, IsProbabilityMeasure (P i)]

private theorem uniform_sqDev_outerMean_tendsto {G : Set (X → ℝ)}
    (hm : ∀ f ∈ G, Measurable f)
    (hSq : ∀ i, IsPMeasurableClass (P i) (image2 (fun f g x => (f x - g x) ^ 2) G G))
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) (hSI : IsUniformlySqIntegrable P F)
    (hJ : uniformEntropyIntegral G F 1 ≠ ⊤) :
    Tendsto (fun n : ℕ => ⨆ i, outerLIntegral (Measure.pi fun _ : Fin n => P i)
      (sqDev (P i) G)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have he0 : 0 < min ε 1 := lt_min hε zero_lt_one
  have het : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hr : 0 < (min ε 1).toReal := ENNReal.toReal_pos he0.ne' het
  filter_upwards [eventually_outerLIntegral_empiricalSup_pairSq_le_uniform
    hm hSq hFm hF0 hGF hSI hJ hr, eventually_gt_atTop 0] with n hn hn0
  refine iSup_le fun i => ?_
  rw [← empiricalSup_pairSq_eq_sqDev (P i) hn0]
  exact (hn i).trans ((ENNReal.ofReal_toReal het).le.trans (min_le_left _ _))

/-- Uniform raw-L2 asymptotic equicontinuity in Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262), for genuine P-measurable
localized differences and global squared PAIRS. The original class and
its literal modulus are retained, with outer probabilities. Uniform square
integrability and original entropy derive the squared-pair uniform law;
no supplied ULLN, pointwise separant, or fourth moment is assumed.
The entropy is the library outside-sup packing convention. -/
theorem eventually_measure_empModulus_le_of_pMeasurable_uniformEntropy
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f)
    (hLocal : ∀ i (δ : ℝ), 0 < δ → IsPMeasurableClass (P i) (closeDiffs (P i) G δ))
    (hSq : ∀ i, IsPMeasurableClass (P i) (image2 (fun f g x => (f x - g x) ^ 2) G G))
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) (hSI : IsUniformlySqIntegrable P F)
    (hJ : Tendsto (uniformEntropyIntegral G F) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) G δ y} ≤
        η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n i => hηt ▸ le_top⟩
  let ε := η * ENNReal.ofReal x
  have hε0 : 0 < ε := ENNReal.mul_pos hη.ne' (ENNReal.ofReal_pos.2 hx).ne'
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε0.ne' (by norm_num)
  obtain ⟨B₀, _hB₀, hB₀⟩ := hSI.exists_integral_sq_le hFm hF0
  let C : ℝ≥0∞ := ENNReal.ofReal B₀ ^ (2 : ℝ)⁻¹
  have hCt : C ≠ ⊤ := by dsimp [C]; finiteness
  have hnorm : ∀ i, eLpNorm F 2 (P i) ≤ C := by
    intro i
    have hpow : eLpNorm F 2 (P i) ^ (2 : ℝ) ≤ ENNReal.ofReal B₀ := by
      rw [eLpNorm_rpow_two_eq_ofReal_integral hFm (hB₀ i).1.integrable_sq]
      exact ENNReal.ofReal_le_ofReal (hB₀ i).2
    have h := ENNReal.rpow_le_rpow hpow (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at h
    exact h
  have hU := uniform_sqDev_outerMean_tendsto hm hSq hFm hF0 hGF hSI
    (uniformEntropyIntegral_ne_top_of_tendsto hJ 1)
  let U (n : ℕ) := ⨆ i, outerLIntegral (Measure.pi fun _ : Fin n => P i) (sqDev (P i) G)
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_pairs_le_uniformEntropy (𝒳 := X)
  have h1 : Tendsto (fun τ => 2 * ((K : ℝ≥0∞) * uniformEntropyIntegral G F τ) * C)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (b := C) (ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) hJ (Or.inr ENNReal.coe_ne_top))
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hCt)
    simpa using h
  obtain ⟨τ, hτε, hτ01⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h1) (ε / 3) hε3).and (Ioo_mem_nhdsGT one_pos)).exists
  have hτ : 0 < τ := hτ01.1
  let B : ℝ≥0∞ := K * uniformEntropyIntegral G F 2 * (ENNReal.ofReal τ)⁻¹
  have hBt : B ≠ ⊤ := by
    dsimp [B]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (uniformEntropyIntegral_ne_top_of_tendsto hJ 2))
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hτ).ne')
  have hper : ∀ {n : ℕ} (y : Fin n → X), 0 < n →
      ∀ (S : Set ((X → ℝ) × (X → ℝ))), (∀ p ∈ S, p.1 ∈ G ∧ p.2 ∈ G) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ j, boolSign (e j) * (evalVec y p.1 j - evalVec y p.2 j)‖ₑ
        ∂rademacherMeasure n ≤ (K * uniformEntropyIntegral G F τ) *
          eLpNorm F 2 (empiricalMeasure y) + B * θ := by
    intro n y _hn S hS θ hθ
    exact (hK y G F hFm hm hGF S hS θ hθ hτ (by linarith [hτ01.2])).trans
      (le_of_eq (by dsimp [B]; simp only [div_eq_mul_inv]; ring))
  have h2 : Tendsto (fun δ : ℝ => 2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hδ0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (hδ0.add (ENNReal.Tendsto.div_const (b := 2) hδ0 (Or.inr two_ne_zero))) (Or.inr hBt))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa using h
  obtain ⟨δ, hδε, hδ0⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h2) (ε / 3) hε3).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ0
  have h3 : Tendsto (fun n => 2 * (B * (U n / ENNReal.ofReal δ / 2))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (ENNReal.Tendsto.div_const (b := 2) (ENNReal.Tendsto.div_const
        (b := ENNReal.ofReal δ) hU (Or.inr (ENNReal.ofReal_pos.2 hδ).ne'))
        (Or.inr two_ne_zero)) (Or.inr hBt)) (Or.inr ENNReal.ofNat_ne_top)
    simpa only [div_eq_mul_inv, zero_mul, mul_zero] using h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h3) (ε / 3) hε3,
    eventually_gt_atTop 0] with n hn hn0 i
  have hint : outerLIntegral (Measure.pi fun _ : Fin n => P i) (empModulus (P i) G δ) ≤ ε := by
    refine (outerLIntegral_empModulus_le_affine (P i) hm hFm hGF (hB₀ i).1
      hδ (hLocal i δ hδ) hper hn0).trans ?_
    calc _ ≤ 2 * ((K * uniformEntropyIntegral G F τ) * C +
        B * (ENNReal.ofReal δ + (U n / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2)) := by
          gcongr
          · exact hnorm i
          · exact le_iSup (fun i => outerLIntegral (Measure.pi fun _ : Fin n => P i)
              (sqDev (P i) G)) i
      _ = 2 * ((K : ℝ≥0∞) * uniformEntropyIntegral G F τ) * C +
          2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)) +
          2 * (B * (U n / ENNReal.ofReal δ / 2)) := by
        rw [ENNReal.add_div]
        ring
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hτε hδε) hn
      _ = ε := ENNReal.add_thirds ε
  calc _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P i) (empModulus (P i) G δ) /
      ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div _ _ (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ε / ENNReal.ofReal x := by gcongr
    _ = η := ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hx).ne'
      ENNReal.ofReal_ne_top

end EmpiricalProcess
