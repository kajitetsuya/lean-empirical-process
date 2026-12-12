/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPMeasurableSquares

/-!
# Actual squared pairs under genuine P-measurability

The global auxiliary squared-pair class in Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262) is retained literally.
Only that actual class is P-measurable. Its truncation is P-measurable by
indicator permanence; the fixed-sample comparison needs no such premise
on any larger class. Centered deviations keep outer expectations.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set RandomEmpirical
open scoped ENNReal NNReal
variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The squared-pair truncation step of Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262), in outer-mean form.
The ACTUAL squared-pair class is the sole P-measurability input; original
entropy is used, without requiring entropy of a supplied difference class.
The normalized packing integral is the library outside-sup convention. -/
theorem outerLIntegral_empiricalSup_pairSq_le_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f)
    (hSq : IsPMeasurableClass P (image2 (fun f g z => (f z - g z) ^ 2) 𝓕 𝓕)) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF2 : MemLp F 2 P)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {M : ℝ} (hM : 0 < M)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) 𝓕 𝓕) n) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) *
          uniformEntropyIntegral 𝓕 F 1) +
          rademacherConst * (2 * ENNReal.ofReal (16 * M) *
            uniformEntropyIntegral 𝓕 F 1) *
              ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
  classical
  let Pn := Measure.pi fun _ : Fin n => P
  let S : Set 𝒳 := {z | F z ≤ M}
  have hS : MeasurableSet S := measurableSet_le hFm measurable_const
  let H : Set (𝒳 → ℝ) :=
    (fun g => S.indicator g) '' (image2 (fun f g z => (f z - g z) ^ 2) 𝓕 𝓕)
  have hH : IsPMeasurableClass P H := hSq.indicator hS
  have he (f g : 𝒳 → ℝ) :
      S.indicator (fun z => (f z - g z) ^ 2) = sqTrunc F M f g := by
    ext z
    simp only [sqTrunc, S]
  have hiH : ∀ g ∈ H, Integrable g P := by
    rintro u ⟨k, ⟨f, hf, g, hg, rfl⟩, rfl⟩
    change Integrable (S.indicator (fun z => (f z - g z) ^ 2)) P
    rw [he]
    refine Integrable.of_bound (measurable_sqTrunc hFm M (hm f hf)
      (hm g hg)).aestronglyMeasurable (4 * M ^ 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sqTrunc_nonneg F M f g z)]
    exact sqTrunc_le M (h𝓕F f hf z) (h𝓕F g hg z)
  have hsub : H ⊆ sqTruncClass 𝓕 F M := by
    rintro u ⟨k, ⟨f, hf, g, hg, rfl⟩, rfl⟩
    exact ⟨f, hf, g, hg, (he f g).symm⟩
  let C : ℝ≥0∞ := rademacherConst * (2 * ENNReal.ofReal (16 * M) *
    uniformEntropyIntegral 𝓕 F 1)
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C + C * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
    intro y
    have hmono : ∀ e, symmetrizedSup H n (y, e) ≤
        symmetrizedSup (sqTruncClass 𝓕 F M) n (y, e) := fun e =>
      iSup₂_mono' fun g hg => ⟨g, hsub hg, le_rfl⟩
    calc _ ≤ ∫⁻ e, symmetrizedSup (sqTruncClass 𝓕 F M) n (y, e)
          ∂rademacherMeasure n := lintegral_mono hmono
      _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy hFm hm h𝓕F hM hn y
      _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * (C * eLpNorm F 2 (empiricalMeasure y)) := by
        dsimp [C]
        ring
      _ ≤ _ := by
        have h := eLpNorm_empiricalMeasure_le_one_add y hFm hF0
        calc _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ *
            (C * (1 + (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
              gcongr
          _ = _ := by ring
  let R : (Fin n → 𝒳) → ℝ≥0∞ := fun y =>
    (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (sqTail F M (y i)) +
      ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P
  have htm : Measurable fun z => ENNReal.ofReal (sqTail F M z) :=
    ENNReal.measurable_ofReal.comp (measurable_sqTail hFm M)
  have hRm : Measurable R :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      htm.comp (measurable_pi_apply i))).add measurable_const
  have hpt : ∀ y : Fin n → 𝒳,
      empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) 𝓕 𝓕) n y ≤
        empiricalSup P H n y + R y := by
    intro y
    simp only [empiricalSup, iSup_image2]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    have h' := enorm_mean_sq_sub_le P hFm hF2 M
      (hm f hf) (hm g hg) (h𝓕F f hf) (h𝓕F g hg) hn y
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmean : (n : ℝ)⁻¹ * ∑ i,
        ((f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P) =
        (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    rw [hmean]
    refine h'.trans (add_le_add ?_ le_rfl)
    exact le_iSup₂ (f := fun u (_ : u ∈ H) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (u (y i) - ∫ z, u z ∂P)‖ₑ)
        (sqTrunc F M f g) ⟨fun z => (f z - g z) ^ 2,
          ⟨f, hf, g, hg, rfl⟩, he f g⟩
  have hsym : outerLIntegral Pn (empiricalSup P H n) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (C + C * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) := by
    have h := EmpiricalProcess.outerLIntegral_empiricalSup_le P hH.1 hiH n
    rw [hH.outerLIntegral_symmetrizedSup_eq_lintegral_prod n] at h
    refine h.trans ?_
    have hGm : Measurable fun z => ENNReal.ofReal ((F z + 1) ^ 2) :=
      ((hFm.add_const 1).pow_const 2).ennreal_ofReal
    have hmean : Measurable fun y : Fin n → 𝒳 =>
        (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        hGm.comp (measurable_pi_apply i))
    calc _ ≤ 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C + C * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) ∂Pn := by
            gcongr with y
            exact hCy y
      _ = _ := by
        rw [lintegral_const_mul _ ((hmean.const_mul C).const_add C),
          lintegral_add_left measurable_const, lintegral_const_mul _ hmean,
          lintegral_pi_mean P hGm hn, lintegral_const, measure_univ, mul_one]
  have hRint : ∫⁻ y, R y ∂Pn = 2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
    dsimp only [R]
    rw [lintegral_add_right _ measurable_const, lintegral_pi_mean P htm hn,
      lintegral_const, measure_univ, mul_one, two_mul]
  calc outerLIntegral Pn (empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) 𝓕 𝓕) n)
      ≤ outerLIntegral Pn (fun y => empiricalSup P H n y + R y) := outerLIntegral_mono hpt
    _ ≤ outerLIntegral Pn (empiricalSup P H n) + outerLIntegral Pn R := outerLIntegral_add_le _ _
    _ = outerLIntegral Pn (empiricalSup P H n) + ∫⁻ y, R y ∂Pn := by
      rw [outerLIntegral_of_measurable hRm]
    _ ≤ _ := by
      rw [hRint]
      exact add_le_add hsym le_rfl

variable {I : Type*} {P : I → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]

/-- The actual squared-pair uniform law in the proof of Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262), with literal outer expectations.
Original uniform square integrability and finite library uniform entropy
give constants independent of the law. The global squared PAIRS, rather
than a supplied countable approximant or only the original member squares,
are assumed P-measurable. No fourth moments are used. -/
theorem eventually_outerLIntegral_empiricalSup_pairSq_le_uniform
    {A : Set (𝒳 → ℝ)} (hm : ∀ f ∈ A, Measurable f)
    (hSq : ∀ i, IsPMeasurableClass (P i) (image2 (fun f g x => (f x - g x) ^ 2) A A))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hSI : IsUniformlySqIntegrable P F)
    (hJ : uniformEntropyIntegral A F 1 ≠ ⊤) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      outerLIntegral (Measure.pi fun _ : Fin n => P i)
        (empiricalSup (P i) (image2 (fun f g x => (f x - g x) ^ 2) A A) n) ≤
          ENNReal.ofReal κ := by
  obtain ⟨M₀, hM₀⟩ := hSI (κ / 16) (by positivity)
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨H, hHt, hH⟩ := hSI.exists_lintegral_add_one_sq_le hF0
  obtain ⟨B, _hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  let K : ℝ≥0∞ := rademacherConst * (2 * ENNReal.ofReal (16 * M) *
    uniformEntropyIntegral A F 1)
  let C : ℝ≥0∞ := K * (1 + H)
  have hCt : C ≠ ⊤ := by dsimp [C, K]; finiteness
  have hrate : Tendsto (fun n : ℕ => 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hCt))
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h2
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) (ENNReal.ofReal (κ / 2))
    (ENNReal.ofReal_pos.2 (by positivity)), eventually_gt_atTop 0] with n hn1 hn i
  have htail : ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P i ≤ ENNReal.ofReal (κ / 4) := by
    simp_rw [ofReal_sqTail_eq]
    rw [lintegral_const_mul' _ _ (by norm_num)]
    calc 4 * ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i
        ≤ 4 * ENNReal.ofReal (κ / 16) := by
          gcongr
          exact (lintegral_mono fun z => ofReal_indicator_sq_anti (le_max_left _ _) z).trans
            (hM₀ i)
      _ = ENNReal.ofReal (κ / 4) := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hb := outerLIntegral_empiricalSup_pairSq_le_uniformEntropy (P i) hm (hSq i)
    hFm hF0 (hB i).1 hAF hM hn
  calc _ ≤ _ := hb
    _ ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C) + 2 * ENNReal.ofReal (κ / 4) := by
      have hCi : K + K * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P i ≤ C := by
        calc _ ≤ K + K * H := by gcongr; exact hH i
          _ = C := by dsimp [C]; ring
      exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hCi))
        (mul_le_mul' le_rfl htail)
    _ ≤ ENNReal.ofReal (κ / 2) + 2 * ENNReal.ofReal (κ / 4) := by gcongr
    _ = ENNReal.ofReal κ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end EmpiricalProcess
