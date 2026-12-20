/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurable

/-!
# A squared-class uniform law without countability

The centered square supremum keeps its outer expectation. Only the actual squared class is
required P-measurable. The larger pairwise truncated class is used solely in a fixed-sample
Rademacher comparison and is not assumed P-measurable. This separates the auxiliary classes
in the proof of van der Vaart and Wellner (2023), Theorem 3.13.5, pp. 570–571.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A single-square extension of the truncation/Glivenko–Cantelli step in the proof of
Theorem 3.13.5 (van der Vaart and Wellner (2023), p. 571): the outer deviation bound used
in the changing-class uniform law.
The entropy on the right is for the original class with zero inserted, and the only
P-measurability assumption is on the original squared class. -/
theorem outerLIntegral_empiricalSup_sqImage_le_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f)
    (hSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓕)) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF2 : MemLp F 2 P)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {M : ℝ} (hM : 0 < M)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) *
          uniformEntropyIntegral (insert 0 𝓕) F 1) +
          rademacherConst * (2 * ENNReal.ofReal (16 * M) *
            uniformEntropyIntegral (insert 0 𝓕) F 1) *
              ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
  classical
  let Pn := Measure.pi fun _ : Fin n => P
  let S : Set 𝒳 := {z | F z ≤ M}
  have hS : MeasurableSet S := measurableSet_le hFm measurable_const
  let H : Set (𝒳 → ℝ) := (fun g => S.indicator g) '' ((fun f z => f z ^ 2) '' 𝓕)
  have hH : IsPMeasurableClass P H := hSq.indicator hS
  have hmG : ∀ f ∈ insert 0 𝓕, Measurable f := by
    intro f hf
    rcases hf with rfl | hf
    · exact measurable_const
    · exact hm f hf
  have hGF : ∀ f ∈ insert 0 𝓕, ∀ z, |f z| ≤ F z := by
    intro f hf z
    rcases hf with rfl | hf
    · simpa only [Pi.zero_apply, abs_zero] using hF0 z
    · exact h𝓕F f hf z
  have he (f : 𝒳 → ℝ) : S.indicator (fun z => f z ^ 2) = sqTrunc F M f 0 := by
    ext z
    simp only [sqTrunc, S, Pi.zero_apply, sub_zero]
  have hiH : ∀ g ∈ H, Integrable g P := by
    rintro g ⟨k, ⟨f, hf, rfl⟩, rfl⟩
    change Integrable (S.indicator (fun z => f z ^ 2)) P
    rw [he]
    refine Integrable.of_bound (measurable_sqTrunc hFm M (hm f hf)
      measurable_const).aestronglyMeasurable (4 * M ^ 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sqTrunc_nonneg F M f 0 z)]
    exact sqTrunc_le M (h𝓕F f hf z) (by simpa only [Pi.zero_apply, abs_zero] using hF0 z)
  have hsub : H ⊆ sqTruncClass (insert 0 𝓕) F M := by
    rintro g ⟨k, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, mem_insert_of_mem 0 hf, 0, mem_insert 0 𝓕, (he f).symm⟩
  let C : ℝ≥0∞ := rademacherConst * (2 * ENNReal.ofReal (16 * M) *
    uniformEntropyIntegral (insert 0 𝓕) F 1)
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C + C * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
    intro y
    have hmono : ∀ e, symmetrizedSup H n (y, e) ≤
        symmetrizedSup (sqTruncClass (insert 0 𝓕) F M) n (y, e) := fun e =>
      iSup₂_mono' fun g hg => ⟨g, hsub hg, le_rfl⟩
    calc _ ≤ ∫⁻ e, symmetrizedSup (sqTruncClass (insert 0 𝓕) F M) n (y, e)
          ∂rademacherMeasure n := lintegral_mono hmono
      _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy hFm hmG hGF hM hn y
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
      empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y ≤ empiricalSup P H n y + R y := by
    intro y
    simp only [empiricalSup, iSup_image]
    refine iSup₂_le fun f hf => ?_
    have h' := enorm_mean_sq_sub_le P hFm hF2 M (g := (0 : 𝒳 → ℝ))
      (hm f hf) measurable_const
      (h𝓕F f hf) (fun z => by simpa only [Pi.zero_apply, abs_zero] using hF0 z) hn y
    simp only [Pi.zero_apply, sub_zero] at h'
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmean : (n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - ∫ z, f z ^ 2 ∂P) =
        (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ z, f z ^ 2 ∂P := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    rw [hmean]
    refine h'.trans (add_le_add ?_ le_rfl)
    exact le_iSup₂ (f := fun g (_ : g ∈ H) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ z, g z ∂P)‖ₑ)
        (sqTrunc F M f 0) ⟨fun z => f z ^ 2, ⟨f, hf, rfl⟩, he f⟩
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
  calc outerLIntegral Pn (empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n)
      ≤ outerLIntegral Pn (fun y => empiricalSup P H n y + R y) := outerLIntegral_mono hpt
    _ ≤ outerLIntegral Pn (empiricalSup P H n) + outerLIntegral Pn R := outerLIntegral_add_le _ _
    _ = outerLIntegral Pn (empiricalSup P H n) + ∫⁻ y, R y ∂Pn := by
      rw [outerLIntegral_of_measurable hRm]
    _ ≤ _ := by
      rw [hRint]
      exact add_le_add hsym le_rfl

/-- The changing-class square uniform law used in the proof of Theorem 3.13.5 (van der
Vaart and Wellner (2023), p. 571), extended to literal outer means and P-measurable squared
classes. It holds under Lindeberg envelopes
and bounded uniform entropy. The classes may depend on sample size and need no countable
approximants. Only the squared classes are P-measurable; centered deviations use outer means. -/
theorem tendsto_outerLIntegral_empiricalSup_sqImage_of_uniformEntropy_lindeberg (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓖 : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓖 n))
    (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (insert 0 (𝓖 n)) (F n) 1 ≤ B) :
    Tendsto (fun n : ℕ => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empiricalSup P ((fun f z => f z ^ 2) '' 𝓖 n) n)) atTop
      (𝓝 0) := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set A : ℝ≥0∞ := 2 * ENNReal.ofReal C ^ 2 + 2 with hA
  have hAt : A ≠ ⊤ := by finiteness
  set g : ℝ → ℝ≥0∞ := fun e => 2 * (K * (2 * ENNReal.ofReal (16 * e) * B) * (1 + A)) with hg
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (16 * e)) (𝓝[>] 0) (𝓝 0) := by
      have h1' : Tendsto (fun e : ℝ => ENNReal.ofReal (16 * e)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (16 * 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, ENNReal.ofReal_zero] at h1'
      exact h1'.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.mul_const
      (b := 1 + A) (ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.mul_const (b := B)
        (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hB))
        (Or.inr ENNReal.coe_ne_top)) (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hAt⟩)))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa [hg] using h2
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨e, hge, he⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 hg0) (ε / 2) hε2).and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  have hε8 : 0 < ε / 2 / 8 := ENNReal.div_pos hε2.ne' (by norm_num)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hLind e he)) (ε / 2 / 8) hε8, hJ1,
    eventually_gt_atTop 0] with n hnT hnJ hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hM : 0 < e * Real.sqrt n := mul_pos he hsn
  have hF2n : MemLp (F n) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hF2 n).trans_lt ENNReal.ofReal_lt_top)
  have hbound := outerLIntegral_empiricalSup_sqImage_le_uniformEntropy P (h𝓖m n) (hSq n)
    (hFm n) (hF0 n) hF2n (h𝓖F n) hM hn
  have hmul : ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (16 * (e * Real.sqrt n)) =
      ENNReal.ofReal (16 * e) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsn.le)]
    congr 1
    field_simp
  have hI : ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P ≤ A :=
    (lintegral_add_one_sq_le P (hFm n)).trans (by rw [hA]; gcongr; exact hF2 n)
  refine hbound.trans ?_
  rw [lintegral_sqTail_eq_four_mul]
  calc 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (K * (2 * ENNReal.ofReal (16 * (e * Real.sqrt n)) *
          uniformEntropyIntegral (insert 0 (𝓖 n)) (F n) 1) +
          K * (2 * ENNReal.ofReal (16 * (e * Real.sqrt n)) *
            uniformEntropyIntegral (insert 0 (𝓖 n)) (F n) 1) *
            ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) +
        2 * (4 * ∫⁻ z, {z | e * Real.sqrt n < F n z}.indicator
          (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
      = 2 * (K * (2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          ENNReal.ofReal (16 * (e * Real.sqrt n))) *
          uniformEntropyIntegral (insert 0 (𝓖 n)) (F n) 1) *
            (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) +
        8 * ∫⁻ z, {z | e * Real.sqrt n < F n z}.indicator
          (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P := by ring
    _ ≤ g e + 8 * (ε / 2 / 8) := by
        rw [hmul]
        simp only [hg]
        gcongr
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ = ε := ENNReal.add_halves ε

end EmpiricalProcess
