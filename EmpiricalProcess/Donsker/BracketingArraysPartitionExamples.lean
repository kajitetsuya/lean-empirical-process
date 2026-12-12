/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.BracketingArraysPartition
import EmpiricalProcess.Donsker.MonotoneProcessDonsker

/-!
# Examples for the partition forms of Theorem 2.11.9 and for Theorem 2.11.25

van der Vaart and Wellner (2023), §2.11.2–2.11.3, pp. 301–312. Non-vacuity examples, all for the
empirical distribution function on `[0, 1]`: `X₁, X₂, …` i.i.d. uniform on `[0, 1]`,
`f_t = 1{· ≤ t}` for `t ∈ [0, 1]`, and the array `Z_{ni}(y, t) = 1{y ≤ t}/√n` (the setting of
Example 2.11.16, p. 306, and of §2.11.3 with a class not depending on `n`).

## Main declarations

* `tendsto_setLIntegral_Ioc_of_tendsto_nnreal`, `lintegral_entropyIntegrand_ne_top_of_le_inv_sq`:
  an integrand with finite integral over `(0, 1]` has `∫₀^{δₙ} → 0`; integrands of bracketing
  numbers of order `η⁻²` are integrable on `(0, 1]`.
* `integral_sq_indicator_Iic_sub_le_uniform`: `P(1{· ≤ s} − 1{· ≤ t})² ≤ |s − t|` for the
  uniform law.
* `edfClass`, `edfProcess`: the class and the empirical process `𝔾ₙ 1{· ≤ t}` in `ℓ^∞[0, 1]`.
* `asymptoticallyEquicontinuous_edf_partition`: every hypothesis of
  `asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto` (Theorem 2.11.9 with the
  book's partition form of `N_[](ε, 𝓕, Lⁿ₂)`) holds; the partition entropy condition comes from
  the bracket one (`tendsto_partitionIntegral_of_l2BracketingIntegral`).
* `partitionCondition_edf_uniformPartitions`: every hypothesis of
  `partitionCondition_of_uniformPartitions` (the remark after Theorem 2.11.9, p. 302) holds with
  the fixed partitions of `[0, 1]` into `{0}` and the `K = ⌊ε⁻²⌋ + 1` intervals
  `((j − 1)/K, j/K]`: the oscillation of `1{y ≤ t}` over a cell is at most `1_{((j−1)/K, j/K]}`,
  so `∑ᵢ E* ≤ 1/K ≤ ε²`, and `∫₀¹ √(log(⌊ε⁻²⌋ + 2)) dε < ∞`.
* `exists_weakConv_changingClasses_of_normalizedBracketing_edf`: every hypothesis of
  `exists_weakConv_changingClasses_of_normalizedBracketing` (Theorem 2.11.25 under the book's
  normalized condition) holds for the infinite class `{1{· ≤ t} : t ∈ [0, 1]}` with envelope `1`;
  the conclusion is the classical Donsker theorem for the uniform empirical process.

## Relation to the book

* The bracketing numbers of `{1{· ≤ t}}` are bounded through Example 2.11.16
  (`l2BracketingNumber_monotoneOn_le`), not through the book's Example 2.5.4.
* For `exists_weakConv_of_partitionBracketing` the only hypothesis beyond those of
  `asymptoticallyEquicontinuous_edf_partition` is convergence of the marginals; for this array it
  is the multivariate central limit theorem, which is part of the conclusion of
  `exists_weakConv_changingClasses_of_normalizedBracketing_edf`. No separate instance is given.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Tools -/

/-- If `∫₀¹ g < ∞`, then `∫₀^{δₙ} g → 0` for every `δₙ → 0`. -/
theorem tendsto_setLIntegral_Ioc_of_tendsto_nnreal {g : ℝ → ℝ≥0∞} (hg : ∫⁻ ε in Ioc 0 1, g ε ≠ ⊤)
    {δ : ℕ → ℝ≥0} (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ), g ε) atTop (𝓝 0) := by
  have hδr : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
    simp_rw [ENNReal.ofReal_coe_nnreal]
    simpa using ENNReal.tendsto_coe.2 hδ0
  have hl : Tendsto ((volume.restrict (Ioc (0 : ℝ) 1)) ∘ fun n => Ioc 0 (δ n : ℝ)) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδr (fun _ => zero_le)
      fun n => (Measure.restrict_apply_le _ _).trans (by rw [Real.volume_Ioc, sub_zero])
  refine (tendsto_setLIntegral_zero (μ := volume.restrict (Ioc (0 : ℝ) 1)) hg hl).congr' ?_
  have hδ1 : ∀ᶠ n in atTop, δ n ≤ 1 := hδ0.eventually (ge_mem_nhds one_pos)
  filter_upwards [hδ1] with n hn
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc_right (by exact_mod_cast hn))]

/-- **Bracketing numbers of order `η⁻²` give an integrable entropy integrand**: if
`G(η) ≤ ⌊C/η²⌋ + 1` for `0 < η ≤ 1`, then `∫₀¹ √(1 + log G(η)) dη < ∞`. -/
theorem lintegral_entropyIntegrand_ne_top_of_le_inv_sq {G : ℝ → ℕ∞} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ η : ℝ, 0 < η → η ≤ 1 → G η ≤ ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) :
    ∫⁻ η in Ioc 0 1, entropyIntegrand (G η) ≠ ⊤ := by
  have hpt : ∀ η ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (G η) ≤
        ENNReal.ofReal √(1 + C) + ENNReal.ofReal √2 * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) := by
    rintro η ⟨hη0, hη1⟩
    refine (entropyIntegrand_mono (hG η hη0 hη1)).trans ?_
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    have hη2 : 0 < η ^ 2 := by positivity
    have hfl : ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (C + 1) / η ^ 2 := by
      push_cast
      have h1 := Nat.floor_le (div_nonneg hC hη2.le)
      have h2 : (1 : ℝ) ≤ 1 / η ^ 2 := by
        rw [le_div_iff₀ hη2]
        nlinarith
      calc (⌊C / η ^ 2⌋₊ : ℝ) + 1 ≤ C / η ^ 2 + 1 / η ^ 2 := by linarith
        _ = (C + 1) / η ^ 2 := by ring
    have hlog : Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ C + 2 / η := by
      have hpos : (0 : ℝ) < ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (C + 1) ≤ C := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < C + 1 by linarith)
        linarith
      have h2 : -Real.log η ≤ 1 / η := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hη0)
        rw [Real.log_inv, ← one_div] at this
        linarith
      calc Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log ((C + 1) / η ^ 2) :=
            Real.log_le_log hpos hfl
        _ = Real.log (C + 1) - 2 * Real.log η := by
            rw [Real.log_div (by linarith) hη2.ne', Real.log_pow]
            push_cast
            ring
        _ ≤ C + 2 / η := by
            have h3 : 2 / η = 2 * (1 / η) := by ring
            linarith
    have hrpow : η ^ (-(1 / 2 : ℝ)) = (√η)⁻¹ := by
      rw [Real.rpow_neg hη0.le, ← Real.sqrt_eq_rpow]
    rw [hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBη : √2 * (√η)⁻¹ = √(2 / η) := by
      rw [Real.sqrt_div' _ hη0.le, div_eq_mul_inv]
    rw [hBη]
    calc √(1 + Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ)) ≤ √((1 + C) + 2 / η) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ √(1 + C) + √(2 / η) := sqrt_add_le_add_sqrt (by linarith) (by positivity)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioc_rpow_neg_half zero_le_one]
  simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, Real.sqrt_one, mul_one,
    ENNReal.ofReal_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-! ### Indicators of half-lines under the uniform law -/

theorem sq_indicator_Iic_sub_of_le {s t : ℝ} (hst : s ≤ t) (y : ℝ) :
    ((Iic s).indicator (1 : ℝ → ℝ) y - (Iic t).indicator 1 y) ^ 2 =
      (Ioc s t).indicator 1 y := by
  by_cases h1 : y ≤ s
  · have h3 : y ∉ Ioc s t := fun hm => absurd h1 (not_le.2 hm.1)
    rw [indicator_of_mem (show y ∈ Iic s from h1),
      indicator_of_mem (show y ∈ Iic t from h1.trans hst), indicator_of_notMem h3]
    simp
  · by_cases h2 : y ≤ t
    · rw [indicator_of_notMem (show y ∉ Iic s from h1), indicator_of_mem (show y ∈ Iic t from h2),
        indicator_of_mem (show y ∈ Ioc s t from ⟨lt_of_not_ge h1, h2⟩)]
      simp
    · rw [indicator_of_notMem (show y ∉ Iic s from h1),
        indicator_of_notMem (show y ∉ Iic t from h2),
        indicator_of_notMem (show y ∉ Ioc s t from fun hm => h2 hm.2)]
      simp

/-- `(1{y ≤ s} − 1{y ≤ t})² = 1{min(s, t) < y ≤ max(s, t)}`. -/
theorem sq_indicator_Iic_sub (s t y : ℝ) :
    ((Iic s).indicator (1 : ℝ → ℝ) y - (Iic t).indicator 1 y) ^ 2 =
      (Ioc (min s t) (max s t)).indicator 1 y := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h, sq_indicator_Iic_sub_of_le h]
  · rw [min_eq_right h, max_eq_left h, ← sq_indicator_Iic_sub_of_le h y]
    ring

/-- `P(1{· ≤ s} − 1{· ≤ t})² ≤ |s − t|` for the uniform law `P` on `[0, 1]`. -/
theorem integral_sq_indicator_Iic_sub_le_uniform (s t : ℝ) :
    ∫ y, ((Iic s).indicator (1 : ℝ → ℝ) y - (Iic t).indicator 1 y) ^ 2
      ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ |s - t| := by
  simp_rw [sq_indicator_Iic_sub]
  rw [integral_indicator_one measurableSet_Ioc, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ?_
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]

/-- The class `{1{· ≤ t} : t ∈ [0, 1]}`, constant in `n`. -/
noncomputable def edfClass (_ : ℕ) (t : unitInterval) (y : ℝ) : ℝ :=
  (Iic (t : ℝ)).indicator 1 y

theorem edfClass_nonneg (n : ℕ) (t : unitInterval) (y : ℝ) : 0 ≤ edfClass n t y :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem edfClass_le_one (n : ℕ) (t : unitInterval) (y : ℝ) : edfClass n t y ≤ 1 := by
  unfold edfClass
  by_cases h : y ∈ Iic (t : ℝ)
  · rw [indicator_of_mem h, Pi.one_apply]
  · rw [indicator_of_notMem h]
    exact zero_le_one

theorem abs_edfClass_le (n : ℕ) (t : unitInterval) (y : ℝ) : |edfClass n t y| ≤ 1 := by
  rw [abs_of_nonneg (edfClass_nonneg n t y)]
  exact edfClass_le_one n t y

theorem measurable_edfClass (n : ℕ) (t : unitInterval) : Measurable (edfClass n t) :=
  measurable_one.indicator measurableSet_Iic

theorem memLp_edfClass (P : Measure ℝ) [IsFiniteMeasure P] (n : ℕ) (t : unitInterval) :
    MemLp (edfClass n t) 2 P :=
  MemLp.of_bound (measurable_edfClass n t).aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_edfClass_le n t y)

/-- `J_[](1, {1{· ≤ t} : t ∈ [0, 1]}, L₂(P)) < ∞` for every law `P` (Example 2.11.16, p. 306). -/
theorem l2BracketingIntegral_edfClass_ne_top (P : Measure ℝ) [IsProbabilityMeasure P]
    (n : ℕ) : l2BracketingIntegral P 1 (range (edfClass n)) ≠ ⊤ := by
  have hmono : ∀ y, MonotoneOn (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ) y) (Icc 0 1) := by
    intro y s _ t _ hst
    by_cases hy : y ≤ s
    · simp [Set.indicator_of_mem (show y ∈ Iic s from hy),
        Set.indicator_of_mem (show y ∈ Iic t from hy.trans hst)]
    · simp only [Set.indicator_of_notMem (show y ∉ Iic s from hy)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hbd : ∀ t : ℝ, MemLp (fun y : ℝ => (Iic t).indicator (1 : ℝ → ℝ) y) 2 P := fun t =>
    MemLp.of_bound ((measurable_one.indicator measurableSet_Iic).aestronglyMeasurable) 1
      (ae_of_all _ fun y => by by_cases hy : y ∈ Iic t <;> simp [hy])
  exact l2BracketingIntegral_one_ne_top_of_le_inv_sq (by positivity) fun η hη _ =>
    l2BracketingNumber_monotoneOn_le (Z := fun y t => (Iic t).indicator 1 y) zero_le_one
      (fun t => measurable_one.indicator measurableSet_Iic) hmono (hbd 0) (hbd 1) hη

theorem tendsto_l2BracketingIntegral_edfClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {δ : ℕ → ℝ≥0} (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral P (δ n) (range (edfClass n))) atTop (𝓝 0) :=
  tendsto_setLIntegral_Ioc_of_tendsto_nnreal (l2BracketingIntegral_edfClass_ne_top P 0) hδ0

/-- The uniform empirical process `𝔾ₙ 1{· ≤ t} = n^{-1/2} ∑ᵢ (1{xᵢ ≤ t} − t)`, `t ∈ [0, 1]`, as an
element of `ℓ^∞[0, 1]` (with `P 1{· ≤ t}` written as an integral). -/
noncomputable def edfProcess (n : ℕ) (x : Fin n → ℝ) : LInf unitInterval :=
  ⟨fun t => (Real.sqrt n)⁻¹ * ∑ i, (edfClass n t (x i) -
      ∫ z, edfClass n t z ∂(volume.restrict (Icc (0 : ℝ) 1))), by
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
    refine memℓp_infty ⟨(Real.sqrt n)⁻¹ * n, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hi : ∀ i, |edfClass n t (x i) -
        ∫ z, edfClass n t z ∂(volume.restrict (Icc (0 : ℝ) 1))| ≤ 1 := fun i => by
      have h1 := edfClass_nonneg n t (x i)
      have h2 := edfClass_le_one n t (x i)
      have h3 : 0 ≤ ∫ z, edfClass n t z ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
        integral_nonneg fun z => edfClass_nonneg n t z
      have h4 : ∫ z, edfClass n t z ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ 1 := by
        have := norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0 : ℝ) 1))
          (f := edfClass n t) (C := 1)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_edfClass_le n t z)
        rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
        exact (le_abs_self _).trans this
      rw [abs_le]
      constructor <;> linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |edfClass n t (x i) - ∫ z, edfClass n t z ∂(volume.restrict (Icc (0 : ℝ) 1))|
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ = n := by simp⟩

/-- The Lindeberg condition for the envelope `n^{-1/2}`: eventually it is below every `η`. -/
theorem tendsto_lindeberg_inv_sqrt {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {P : ∀ n, Fin n → Measure (𝒳 n)} {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∑ i, ∫⁻ y, ENNReal.ofReal
      ({x : ℝ | η < x}.indicator id ((fun n (_ : Fin n) (_ : 𝒳 n) => (Real.sqrt n)⁻¹) n i y))
        ∂P n i) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hdec : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hdec.eventually (ge_mem_nhds hη)] with n hn
  have h0 : {x : ℝ | η < x}.indicator id (Real.sqrt n)⁻¹ = 0 :=
    indicator_of_notMem (by simpa using hn) _
  simp only [h0, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]

/-- `sup_{|s − t| < δ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² ≤ δ` for the array `1{y ≤ t}/√n`. -/
theorem iSup_sum_lintegral_sq_edf_le (n : ℕ) (δ : ℝ) :
    ⨆ (s : unitInterval) (t : unitInterval) (_ : dist s t < δ),
      ∑ i, ∫⁻ y, ENNReal.ofReal ((changingClassArray edfClass n i y s -
        changingClassArray edfClass n i y t) ^ 2) ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal δ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  refine iSup₂_le fun s t => iSup_le fun hst => ?_
  refine (sum_lintegral_sq_changingClassArray_le _ edfClass n s t
    ((memLp_edfClass _ n s).sub (memLp_edfClass _ n t)).integrable_sq).trans ?_
  refine ENNReal.ofReal_le_ofReal ((integral_sq_indicator_Iic_sub_le_uniform s t).trans ?_)
  rw [← Real.dist_eq, ← Subtype.dist_eq]
  exact hst.le

/-! ### Theorem 2.11.9 in partition form -/

/-- **Non-vacuity of `asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto`**: for the
array `Z_{ni}(y, t) = 1{y ≤ t}/√n`, `t ∈ [0, 1]`, under the uniform law on `[0, 1]`, every
hypothesis holds (envelope `n^{-1/2}`; the `L₂` display from `P(f_s − f_t)² ≤ |s − t|`; the
partition entropy condition from the bracket one), so the uniform empirical process is
asymptotically uniformly equicontinuous in probability. -/
theorem asymptoticallyEquicontinuous_edf_partition :
    AsymptoticallyEquicontinuous
      (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)) edfProcess atTop := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  refine asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto (𝒳 := fun _ => ℝ)
    (m := fun n => n) (P := fun _ _ => U) (Z := changingClassArray edfClass)
    (fun n i t => (measurable_edfClass n t).const_mul _)
    (Eventually.of_forall fun n i t => (memLp_edfClass U n t).const_mul _)
    (fun n x t => (sum_changingClassArray_sub U edfClass n x t).symm)
    (fun n _ _ => (Real.sqrt n)⁻¹) (fun _ _ => measurable_const)
    (Eventually.of_forall fun _ _ => integrable_const _) (fun n i y t => ?_)
    (fun η hη => tendsto_lindeberg_inv_sqrt hη) (fun δ _ _ hδ0 => ?_)
    (tendsto_partitionIntegral_of_l2BracketingIntegral fun δ _ _ hδ0 => ?_)
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_edfClass_le n t y)
  · have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      simpa using ENNReal.tendsto_coe.2 hδ0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => iSup_sum_lintegral_sq_edf_le n (δ n)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_l2BracketingIntegral_edfClass U hδ0) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact l2BracketingIntegral_arrayClass_changingClassArray_le hn U edfClass _

/-! ### The remark after Theorem 2.11.9: fixed partitions of `[0, 1]` -/

/-- The number `K(ε) = ⌊ε⁻²⌋ + 1` of intervals of the fixed partition at level `ε`. -/
noncomputable def edfCells (ε : ℝ) : ℕ := ⌊(ε ^ 2)⁻¹⌋₊ + 1

/-- The cell of `t` in the fixed partition at level `ε`: `⌈t K(ε)⌉`, so that the cells are `{0}`
and `((j − 1)/K, j/K]`, `1 ≤ j ≤ K`. -/
noncomputable def edfCell (ε : ℝ) (t : unitInterval) : Fin (edfCells ε + 1) :=
  ⟨⌈(t : ℝ) * edfCells ε⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 (by
    have := t.2.2
    have h0 : (0 : ℝ) ≤ edfCells ε := Nat.cast_nonneg _
    nlinarith))⟩

/-- A point of the cell `j` lies in `((j − 1)/K, j/K]`. -/
theorem mem_Ioc_of_edfCell_eq {ε : ℝ} {t : unitInterval} {j : Fin (edfCells ε + 1)}
    (h : edfCell ε t = j) :
    (t : ℝ) ∈ Ioc (((j : ℕ) - 1 : ℝ) / edfCells ε) ((j : ℕ) / edfCells ε) := by
  have hK : (0 : ℝ) < edfCells ε := by unfold edfCells; positivity
  have hj : ⌈(t : ℝ) * edfCells ε⌉₊ = (j : ℕ) := congrArg Fin.val h
  have h0 : 0 ≤ (t : ℝ) * edfCells ε := mul_nonneg t.2.1 hK.le
  have h1 := Nat.le_ceil ((t : ℝ) * edfCells ε)
  have h2 := Nat.ceil_lt_add_one h0
  rw [hj] at h1 h2
  constructor
  · rw [div_lt_iff₀ hK]
    linarith
  · rw [le_div_iff₀ hK]
    exact h1

/-- **Non-vacuity of `partitionCondition_of_uniformPartitions`** (the remark after Theorem 2.11.9,
p. 302): for the array `Z_{ni}(y, t) = 1{y ≤ t}/√n`, `t ∈ [0, 1]`, under the uniform law, every
hypothesis holds with the partitions `edfCell ε` of `[0, 1]` into `⌊ε⁻²⌋ + 2` sets, independent
of `n`: on a cell `((j − 1)/K, j/K]` the oscillation of `1{y ≤ t}` is at most
`1_{((j−1)/K, j/K]}(y)`, so `∑ᵢ E* sup |Z_{ni}(s) − Z_{ni}(t)|² ≤ 1/K ≤ ε²`, and
`∫₀¹ √(log(⌊ε⁻²⌋ + 2)) dε < ∞`. No semimetric and no `L₂`-equicontinuity are used. -/
theorem partitionCondition_edf_uniformPartitions :
    PartitionCondition
      (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)) edfProcess atTop := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  refine partitionCondition_of_uniformPartitions (𝒳 := fun _ => ℝ)
    (m := fun n => n) (P := fun _ _ => U) (Z := changingClassArray edfClass)
    (fun n i t => (measurable_edfClass n t).const_mul _)
    (Eventually.of_forall fun n i t => (memLp_edfClass U n t).const_mul _)
    (fun n x t => (sum_changingClassArray_sub U edfClass n x t).symm)
    (fun n _ _ => (Real.sqrt n)⁻¹) (fun _ _ => measurable_const)
    (Eventually.of_forall fun _ _ => integrable_const _) (fun n i y t => ?_)
    (fun η hη => tendsto_lindeberg_inv_sqrt hη) (fun ε => edfCells ε + 1) edfCell
    (Eventually.of_forall fun n ε hε j => ?_) (fun δ _ _ hδ0 => ?_)
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_edfClass_le n t y)
  · -- the cells at level `ε`
    have hK : (0 : ℝ) < edfCells ε := by unfold edfCells; positivity
    set a : ℝ := (((j : ℕ) : ℝ) - 1) / edfCells ε
    set b : ℝ := ((j : ℕ) : ℝ) / edfCells ε
    have hab : b - a = (edfCells ε : ℝ)⁻¹ := by
      simp only [a, b]
      field_simp
      ring
    have hKε : (edfCells ε : ℝ)⁻¹ ≤ ε ^ 2 := by
      have h1 : (ε ^ 2)⁻¹ ≤ edfCells ε := by
        unfold edfCells
        push_cast
        exact (Nat.lt_floor_add_one _).le
      exact inv_le_of_inv_le₀ (by positivity) h1
    have hcell : ∀ i : Fin n, outerLIntegral U (arrayOscSq (changingClassArray edfClass n)
        (edfCell ε ⁻¹' {j}) i) ≤
          ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (edfCells ε : ℝ)⁻¹ := by
      intro i
      refine (outerLIntegral_le_lintegral (U := (Ioc a b).indicator
        fun _ => ENNReal.ofReal (n : ℝ)⁻¹) (measurable_const.indicator measurableSet_Ioc)
        fun y => ?_).trans ?_
      · refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
        have hs' := mem_Ioc_of_edfCell_eq (show edfCell ε s = j from hs)
        have ht' := mem_Ioc_of_edfCell_eq (show edfCell ε t = j from ht)
        have heq : (changingClassArray edfClass n i y s - changingClassArray edfClass n i y t) ^ 2
            = (n : ℝ)⁻¹ * (Ioc (min (s : ℝ) t) (max (s : ℝ) t)).indicator 1 y := by
          simp only [changingClassArray, edfClass]
          rw [← sq_indicator_Iic_sub, ← mul_sub, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [heq]
        by_cases hy : y ∈ Ioc (min (s : ℝ) t) (max (s : ℝ) t)
        · have hy' : y ∈ Ioc a b :=
            ⟨(lt_min hs'.1 ht'.1).trans hy.1, hy.2.trans (max_le hs'.2 ht'.2)⟩
          rw [indicator_of_mem hy, indicator_of_mem hy', Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hy, mul_zero, ENNReal.ofReal_zero]
          exact zero_le
      · rw [lintegral_indicator_const measurableSet_Ioc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine (Measure.restrict_apply_le _ _).trans ?_
        rw [Real.volume_Ioc, hab]
    calc ∑ i, outerLIntegral U (arrayOscSq (changingClassArray edfClass n)
          (edfCell ε ⁻¹' {j}) i)
        ≤ ∑ _i : Fin n, ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (edfCells ε : ℝ)⁻¹ :=
          Finset.sum_le_sum fun i _ => hcell i
      _ = ENNReal.ofReal ((n : ℝ) * (n : ℝ)⁻¹) * ENNReal.ofReal (edfCells ε : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ 1 * ENNReal.ofReal (ε ^ 2) := by
          refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal hKε)
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · rw [mul_inv_cancel₀ (by exact_mod_cast h0.ne')]
      _ = ENNReal.ofReal ε ^ 2 := by
          rw [one_mul, ENNReal.ofReal_pow hε.le]
  · -- the entropy condition: `⌊ε⁻²⌋ + 2 ≤ ⌊3/ε²⌋ + 1` on `(0, 1]`
    have hfin : ∫⁻ ε in Ioc 0 1, entropyIntegrand ((edfCells ε + 1 : ℕ) : ℕ∞) ≠ ⊤ := by
      refine lintegral_entropyIntegrand_ne_top_of_le_inv_sq (C := 3) (by norm_num)
        fun η hη hη1 => ?_
      have hη2 : η ^ 2 ≤ 1 := by nlinarith
      have hx : 1 ≤ (η ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 hη2
      have hle : ⌊(η ^ 2)⁻¹⌋₊ + 1 ≤ ⌊3 / η ^ 2⌋₊ := by
        refine Nat.le_floor ?_
        have := Nat.floor_le (show (0 : ℝ) ≤ (η ^ 2)⁻¹ by positivity)
        rw [div_eq_mul_inv]
        push_cast
        linarith
      unfold edfCells
      exact_mod_cast Nat.add_le_add_right hle 1
    exact tendsto_setLIntegral_Ioc_of_tendsto_nnreal (ne_top_of_le_ne_top hfin
      (lintegral_mono fun ε => sqrtLogIntegrand_le_entropyIntegrand _)) hδ0

/-! ### Theorem 2.11.25 under the normalized condition: an infinite class -/

/-- **Non-vacuity of `exists_weakConv_changingClasses_of_normalizedBracketing` for an infinite
class**: the class `{1{· ≤ t} : t ∈ [0, 1]}` with envelope `Fₙ = 1` under the uniform law on
`[0, 1]` satisfies every hypothesis (the normalized integral is bounded by the bracketing
integral since `‖1‖_{P,2} = 1`), and the conclusion is the classical Donsker theorem: the uniform
empirical process converges in `ℓ^∞[0, 1]` to a tight Gaussian process (a Brownian bridge). -/
theorem exists_weakConv_changingClasses_of_normalizedBracketing_edf :
    ∃ ν : Measure (LInf unitInterval), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf unitInterval), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
        edfProcess atTop ν ∧
      (∀ k (c : Fin k → unitInterval) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ z,
              (edfClass 0 (c j) z - ∫ z', edfClass 0 (c j) z' ∂(volume.restrict (Icc (0 : ℝ) 1))) *
              (edfClass 0 (c l) z - ∫ z', edfClass 0 (c l) z' ∂(volume.restrict (Icc (0 : ℝ) 1)))
                ∂(volume.restrict (Icc (0 : ℝ) 1))))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hone : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 U = 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero U)]
    simp
  refine exists_weakConv_changingClasses_of_normalizedBracketing (T := unitInterval)
    (f := edfClass) (F := fun _ _ => 1)
    (K := fun s t => ∫ z, (edfClass 0 s z - ∫ z', edfClass 0 s z' ∂U) *
      (edfClass 0 t z - ∫ z', edfClass 0 t z' ∂U) ∂U) (X := edfProcess)
    isCompact_univ.totallyBounded U measurable_edfClass (fun _ => measurable_const)
    (fun n t z => abs_edfClass_le n t z) (fun _ => memLp_const 1)
    ⟨1, Eventually.of_forall fun _ => by rw [hone]; simp⟩ (fun η hη => ?_)
    (fun δ _ _ hδ0 => ?_) (fun δ _ _ hδ0 => ?_) (fun _ _ => tendsto_const_nhds)
    (fun _ _ _ => rfl)
  · refine tendsto_const_nhds.congr' ?_
    have hgrow : Tendsto (fun n : ℕ => η * Real.sqrt n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
    filter_upwards [hgrow.eventually_ge_atTop 1] with n hn
    have h0 : {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (1 : ℝ) = 0 :=
      indicator_of_notMem (by simpa using hn) _
    rw [h0, integral_zero]
  · have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      simpa using ENNReal.tendsto_coe.2 hδ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => iSup₂_le fun s t => iSup_le fun hst => ?_
    refine ENNReal.ofReal_le_ofReal ((integral_sq_indicator_Iic_sub_le_uniform s t).trans ?_)
    rw [← Real.dist_eq, ← Subtype.dist_eq]
    exact hst.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_l2BracketingIntegral_edfClass U hδ0) (fun _ => zero_le) fun n => ?_
    refine lintegral_mono fun ε => ?_
    rw [hone, mul_one]
    exact sqrtLogIntegrand_le_entropyIntegrand _

end EmpiricalProcess
