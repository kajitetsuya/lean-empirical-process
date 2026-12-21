/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalUniform
import EmpiricalProcess.Symmetrization.PMeasurable

/-!
# Uniform-entropy bounds for arbitrary P-measurable classes

The auxiliary measurability conditions in van der Vaart and Wellner (2023), Theorem 2.14.2
(p. 331) and Lemma 3.13.13 (p. 574), are expressed by `IsPMeasurableClass`, without a
countable pointwise approximating subclass. Deterministic indicator truncation preserves
this property, and measurability of the squared class gives the completed-measure empirical
radius needed by the integrated local-entropy argument. Centered suprema retain outer
integrals and literal exceedance events.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A closure consequence of Definition 2.3.3 (van der Vaart and Wellner (2023), p. 173):
deterministic indicator truncation preserves P-measurability. A sample has one of
finitely many membership masks, so all coefficients used by the defining supremum are
fixed on each measurable mask region. No envelope or countable subclass is required. -/
theorem IsPMeasurableClass.indicator {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : IsPMeasurableClass P 𝓕) {S : Set 𝒳} (hS : MeasurableSet S) :
    IsPMeasurableClass P ((fun f => S.indicator f) '' 𝓕) := by
  classical
  refine ⟨?_, fun n e => ?_⟩
  · rintro g ⟨f, hf, rfl⟩
    exact (h𝓕.1 f hf).indicator hS
  let A (p : Fin n → Bool) : Set (Fin n → 𝒳) :=
    ⋂ i, if p i then {x | x i ∈ S} else {x | x i ∉ S}
  have hA : ∀ p, MeasurableSet (A p) := by
    intro p
    refine MeasurableSet.iInter fun i => ?_
    cases hp : p i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact ((measurable_pi_apply i) hS).compl
    · exact (measurable_pi_apply i) hS
  let G (x : Fin n → 𝒳) : ℝ≥0∞ := ⨆ f ∈ 𝓕, ‖∑ i, e i * S.indicator f (x i)‖ₑ
  let H (p : Fin n → Bool) (x : Fin n → 𝒳) : ℝ≥0∞ :=
    ⨆ f ∈ 𝓕, ‖∑ i, (if p i then e i else 0) * f (x i)‖ₑ
  have hH : ∀ p, AEMeasurable (H p) (Measure.pi fun _ : Fin n => P) := fun p =>
    h𝓕.2 n (fun i => if p i then e i else 0)
  have heq (p : Fin n → Bool) (x : Fin n → 𝒳) (hx : x ∈ A p) : H p x = G x := by
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := mem_iInter.1 hx i
    cases hp : p i
    · have hix : x i ∉ S := by
        simpa only [hp, Bool.false_eq_true, ite_false, mem_ofPred_eq] using hi
      simp only [Bool.false_eq_true, ite_false, zero_mul, indicator_of_notMem hix, mul_zero]
    · have hix : x i ∈ S := by simpa only [hp, ite_true, mem_ofPred_eq] using hi
      simp only [ite_true, indicator_of_mem hix]
  have hsup : ∀ x, (⨆ p : Fin n → Bool, (A p).indicator (H p) x) = G x := by
    intro x
    refine le_antisymm (iSup_le fun p => ?_) ?_
    · by_cases hx : x ∈ A p
      · rw [indicator_of_mem hx, heq p x hx]
      · rw [indicator_of_notMem hx]
        exact zero_le
    · let p : Fin n → Bool := fun i => decide (x i ∈ S)
      have hp : x ∈ A p := by
        refine mem_iInter.2 fun i => ?_
        by_cases hi : x i ∈ S <;> simp [p, hi]
      refine le_iSup_of_le p ?_
      rw [indicator_of_mem hp, heq p x hp]
  have hG : AEMeasurable G (Measure.pi fun _ : Fin n => P) := by
    have hm : AEMeasurable (fun x => ⨆ p : Fin n → Bool, (A p).indicator (H p) x)
        (Measure.pi fun _ : Fin n => P) :=
      AEMeasurable.iSup fun p => (hH p).indicator (hA p)
    exact hm.congr (Eventually.of_forall hsup)
  simpa only [G, iSup_image] using hG

omit [MeasurableSpace 𝒳] in
private theorem enorm_average_sq {n : ℕ} (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    ‖∑ i, (n : ℝ)⁻¹ * f (y i) ^ 2‖ₑ =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2) := by
  rw [← Finset.mul_sum, Real.eNorm_eq_ofReal]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The empirical-radius measurability step in the proof of Theorem 2.14.2 (van der Vaart
and Wellner (2023), p. 331), extended to completed sample measures: P-measurability of the
squared class makes the supremal empirical L₂ radius almost
everywhere measurable for the completed product sample measure. This applies to arbitrary
classes and includes the empty sample and empty class. -/
theorem aemeasurable_iSup_eLpNorm_empiricalMeasure_of_pMeasurable_sq
    {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓕)) (n : ℕ) :
    AEMeasurable (fun y : Fin n → 𝒳 => ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y))
      (Measure.pi fun _ : Fin n => P) := by
  have hu : AEMeasurable (fun y : Fin n → 𝒳 =>
      ⨆ f ∈ 𝓕, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2))
      (Measure.pi fun _ : Fin n => P) := by
    have h := hSq.2 n (fun _ => (n : ℝ)⁻¹)
    simpa only [iSup_image, enorm_average_sq] using h
  have he (y : Fin n → 𝒳) :
      (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) =
        ⨆ f ∈ 𝓕, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2) := by
    have h := map_iSup₂ (ENNReal.orderIsoRpow 2 (by norm_num))
      (fun f (_ : f ∈ 𝓕) => eLpNorm f 2 (empiricalMeasure y))
    change (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) =
      ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y) ^ (2 : ℝ) at h
    rw [h]
    refine iSup_congr fun f => iSup_congr fun hf => ?_
    rw [eLpNorm_rpow_two_eq_ofReal_integral (hm f hf)
      (integrable_empiricalMeasure y ((hm f hf).pow_const 2)),
      integral_empiricalMeasure y ((hm f hf).pow_const 2)]
  have hσ : AEMeasurable (fun y : Fin n → 𝒳 =>
      (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ))
      (Measure.pi fun _ : Fin n => P) :=
    hu.congr (Eventually.of_forall fun y => (he y).symm)
  have h := hσ.pow_const (1 / 2 : ℝ)
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] using h

/-- The sample form of the `p = 1` uniform-entropy maximal inequality for a P-measurable
class (van der Vaart and Wellner (2023), Theorem 2.14.1, p. 330). The centered supremum
keeps its outer integral. The right sample entropy expression need not be measurable. -/
theorem outerLIntegral_empProcSup_le_sampleEntropy_of_pMeasurable
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (h𝓕 : IsPMeasurableClass P 𝓕) (hi : ∀ f ∈ 𝓕, Integrable f P)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => empProcSup P 𝓕 y) ≤
      2 * ∫⁻ y, ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
        rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
          (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal))) ∂(Measure.pi fun _ : Fin n => P) := by
  let Pn := Measure.pi fun _ : Fin n => P
  have hs := EmpiricalProcess.outerLIntegral_empiricalSup_le P h𝓕.1 hi n
  rw [h𝓕.outerLIntegral_symmetrizedSup_eq_lintegral_prod n] at hs
  have he : outerLIntegral Pn (fun y => empProcSup P 𝓕 y) =
      ENNReal.ofReal (Real.sqrt n) * outerLIntegral Pn (empiricalSup P 𝓕 n) := by
    simp_rw [empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P 𝓕 hn]
    exact outerLIntegral_const_mul (Real.sqrt n).toNNReal _
  rw [he]
  calc ENNReal.ofReal (Real.sqrt n) * outerLIntegral Pn (empiricalSup P 𝓕 n)
      ≤ ENNReal.ofReal (Real.sqrt n) *
        (2 * ∫⁻ y, ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂rademacherMeasure n ∂Pn) := by
          gcongr
    _ = 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
        (∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂rademacherMeasure n) ∂Pn := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring
    _ ≤ _ := by
      gcongr with y
      exact lintegral_symmetrizedSup_le_sampleEntropy hn 𝓕 y hFm h𝓕.1 h𝓕F

/-- The global uniform-entropy outer-mean bound for an arbitrary P-measurable class.
Only the uncentered class is required P-measurable; no squared-class hypothesis is used
in this global bound (Theorem 2.14.1, p. 330, with the library entropy conventions). -/
theorem outerLIntegral_empProcSup_le_uniformEntropy_of_pMeasurable
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (h𝓕 : IsPMeasurableClass P 𝓕) (hFm : Measurable F)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => empProcSup P 𝓕 y) ≤
      2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P := by
  by_cases hFt : eLpNorm F 2 P = ∞
  · rw [hFt, ENNReal.mul_top (by positivity)]
    exact le_top
  have hF1 : Integrable F P :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hFt)).integrable one_le_two
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hF1.mono' (h𝓕.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  refine (outerLIntegral_empProcSup_le_sampleEntropy_of_pMeasurable P h𝓕 hi hFm h𝓕F hn).trans ?_
  have hpt : ∀ y : Fin n → 𝒳,
      (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
      rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
        (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
          eLpNorm F 2 (empiricalMeasure y)).toReal)) ≤
        (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) *
          eLpNorm F 2 (empiricalMeasure y) := by
    intro y
    let σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
    let c := eLpNorm F 2 (empiricalMeasure y)
    have hσc : σ ≤ c := iSup₂_le fun f hf =>
      eLpNorm_mono_real (h𝓕.1 f hf).aestronglyMeasurable fun z => by
        rw [Real.norm_eq_abs]; exact h𝓕F f hf z
    by_cases hc0 : c = 0
    · have hσ0 : σ = 0 := le_antisymm (hc0 ▸ hσc) bot_le
      change σ + rademacherConst * (c * sampleEntropyIntegral 𝓕 F y _) ≤ _ * c
      rw [hσ0, hc0]
      simp
    have hθ : (σ / c).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one]
      exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have hJ : sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal) ≤
        uniformEntropyIntegral 𝓕 F 2 :=
      (sampleEntropyIntegral_mono 𝓕 F y (by linarith)).trans
        (sampleEntropyIntegral_le_uniform 𝓕 F y hc0 2)
    change σ + rademacherConst * (c * sampleEntropyIntegral 𝓕 F y _) ≤ _
    calc _ ≤ c + rademacherConst * (c * uniformEntropyIntegral 𝓕 F 2) := by gcongr
      _ = _ := by ring
  calc 2 * ∫⁻ y, _ ∂(Measure.pi fun _ : Fin n => P)
      ≤ 2 * ∫⁻ y, (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) *
        eLpNorm F 2 (empiricalMeasure y) ∂(Measure.pi fun _ : Fin n => P) := by
          gcongr with y
          exact hpt y
    _ = 2 * ((1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) *
        ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ∂(Measure.pi fun _ : Fin n => P)) := by
      rw [lintegral_const_mul _ (measurable_eLpNorm_empiricalMeasure hFm n)]
    _ ≤ _ := by
      have h := lintegral_eLpNorm_empiricalMeasure_le P hFm hn
      calc _ ≤ 2 * ((1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P) := by
              gcongr
        _ = _ := by ring

private theorem lintegral_le_sqrt_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
  have h := rpow_lintegral_rpow_le_two (μ := μ) hf.measurable_mk one_pos one_le_two
  simp only [ENNReal.rpow_one, inv_one] at h
  have he : (∫⁻ x, hf.mk f x ^ (2 : ℝ) ∂μ) = ∫⁻ x, f x ^ (2 : ℝ) ∂μ :=
    lintegral_congr_ae (hf.ae_eq_mk.symm.fun_comp fun t => t ^ (2 : ℝ))
  rw [he] at h
  exact (le_of_eq (lintegral_congr_ae hf.ae_eq_mk)).trans h

/-- A radius-majorant extension of the integrated maximal step in Theorem 2.14.1 and the
proof of Theorem 2.14.2 (van der Vaart and Wellner (2023), pp. 330–332). This local outer-mean
bound has an explicitly measurable radius majorant. This form
allows a localized P-measurable class to use a majorant constructed from a larger squared
class, without assuming measurability of the localized squared class. -/
theorem outerLIntegral_empProcSup_le_of_radius_majorant
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (h𝓕 : IsPMeasurableClass P 𝓕) (hi : ∀ f ∈ 𝓕, Integrable f P)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n)
    {ρ : (Fin n → 𝒳) → ℝ≥0∞} (hρ : AEMeasurable ρ (Measure.pi fun _ : Fin n => P))
    (hσρ : ∀ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ≤ ρ y)
    {τ : ℝ} (hτ : 0 < τ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => empProcSup P 𝓕 y) ≤
      2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 P + (∫⁻ y, ρ y ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin n => P)) ^
          (2 : ℝ)⁻¹ / ENNReal.ofReal τ)) := by
  let Φ : ℝ≥0∞ := ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)
  let Pn := Measure.pi fun _ : Fin n => P
  have hc : Measurable fun y : Fin n → 𝒳 => eLpNorm F 2 (empiricalMeasure y) :=
    measurable_eLpNorm_empiricalMeasure hFm n
  have hlocal := outerLIntegral_empProcSup_le_sampleEntropy_of_pMeasurable P h𝓕 hi hFm h𝓕F hn
  refine hlocal.trans ?_
  calc 2 * ∫⁻ y, _ ∂Pn
      ≤ 2 * ∫⁻ y, Φ * (eLpNorm F 2 (empiricalMeasure y) + ρ y / ENNReal.ofReal τ) ∂Pn := by
        gcongr with y
        refine (sampleBound_le_mul_add_div hFm h𝓕.1 h𝓕F y hτ).trans ?_
        change Φ * (_ + _ / ENNReal.ofReal τ) ≤ Φ * (_ + ρ y / ENNReal.ofReal τ)
        gcongr
        exact hσρ y
    _ = 2 * (Φ * ((∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ∂Pn) +
        (∫⁻ y, ρ y ∂Pn) / ENNReal.ofReal τ)) := by
      simp_rw [div_eq_mul_inv]
      rw [lintegral_const_mul'' (f := fun y : Fin n → 𝒳 =>
        eLpNorm F 2 (empiricalMeasure y) + ρ y * (ENNReal.ofReal τ)⁻¹)
        _ (hc.aemeasurable.add (hρ.mul_const _)),
        lintegral_add_left' hc.aemeasurable, lintegral_mul_const'' _ hρ]
    _ ≤ _ := by
      have he := lintegral_eLpNorm_empiricalMeasure_le P hFm hn
      have hmean := lintegral_le_sqrt_lintegral_sq hρ
      gcongr

end EmpiricalProcess
