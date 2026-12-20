/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.AllLawGlobalULLN
import EmpiricalProcess.Statistics.PairedGaussianCovariance
import EmpiricalProcess.Outer.Transform

/-!
# Outer control of pooled variance errors

For the all-law uniform pre-Gaussian remark of van der Vaart and Wellner
(2023), p. 262, global mean and squared-pair deviations control the pooled
variance error. The variance supremum is literal and need not be measurable.
The product argument uses outer expectations, without a measurable selection
of a function or a Gaussian law.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

/-- Literal pooled variance error for the all-law comparison on p. 262 of
van der Vaart and Wellner (2023). No supremum measurability is asserted. -/
noncomputable def pooledVarianceDeviation (P : Measure X) (G : Set (X → ℝ))
    (n : ℕ) (p : (Fin n → X) × (Fin n → X)) : ℝ≥0∞ :=
  ⨆ f ∈ G, ⨆ g ∈ G, ‖Var[f - g; pooledEmpiricalMeasure p.1 p.2] - Var[f - g; P]‖ₑ

private theorem integral_pooled_half {n : ℕ} (hn : 0 < n) (x y : Fin n → X)
    {v : X → ℝ} (hv : Measurable v) :
    (∫ z, v z ∂pooledEmpiricalMeasure x y) =
      ((∫ z, v z ∂empiricalMeasure x) + ∫ z, v z ∂empiricalMeasure y) / 2 := by
  simp only [pooledEmpiricalMeasure, integral_empiricalMeasure _ hv, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Nat.cast_add]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem empirical_mean_error_le (P : Measure X) {H : Set (X → ℝ)}
    {v : X → ℝ} (hv : Measurable v) (hvH : v ∈ H) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) :
    ‖(∫ z, v z ∂empiricalMeasure x) - ∫ z, v z ∂P‖ₑ ≤ empiricalSup P H n x := by
  have he : (∫ z, v z ∂empiricalMeasure x) - ∫ z, v z ∂P =
      (n : ℝ)⁻¹ * ∑ i, (v (x i) - ∫ z, v z ∂P) := by
    rw [integral_empiricalMeasure x hv, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he]
  exact le_iSup_of_le v (le_iSup_of_le hvH le_rfl)

private theorem pooled_mean_error_le (P : Measure X) {H : Set (X → ℝ)}
    {v : X → ℝ} (hv : Measurable v) (hvH : v ∈ H) {n : ℕ} (hn : 0 < n)
    (x y : Fin n → X) :
    ‖(∫ z, v z ∂pooledEmpiricalMeasure x y) - ∫ z, v z ∂P‖ₑ ≤
      empiricalSup P H n x + empiricalSup P H n y := by
  rw [integral_pooled_half hn x y hv]
  have hr : ∀ a b c : ℝ, |(a + b) / 2 - c| ≤ |a - c| + |b - c| := by
    intro a b c
    have h := abs_add_le (a - c) (b - c)
    rw [show (a + b) / 2 - c = ((a - c) + (b - c)) / 2 by ring, abs_div]
    norm_num
    linarith [abs_nonneg (a - c), abs_nonneg (b - c)]
  calc _ ≤ ‖(∫ z, v z ∂empiricalMeasure x) - ∫ z, v z ∂P‖ₑ +
        ‖(∫ z, v z ∂empiricalMeasure y) - ∫ z, v z ∂P‖ₑ := by
          simpa only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add
            (abs_nonneg _) (abs_nonneg _)] using ENNReal.ofReal_le_ofReal (hr _ _ _)
    _ ≤ _ := add_le_add (empirical_mean_error_le P hv hvH hn x)
      (empirical_mean_error_le P hv hvH hn y)

private theorem variance_error_le (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {v : X → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |v x| ≤ 2 * M) :
    ‖Var[v; Q] - Var[v; P]‖ₑ ≤
      ‖(∫ x, v x ^ 2 ∂Q) - ∫ x, v x ^ 2 ∂P‖ₑ +
        ENNReal.ofReal (4 * M) * ‖(∫ x, v x ∂Q) - ∫ x, v x ∂P‖ₑ := by
  have h2 (R : Measure X) [IsProbabilityMeasure R] : MemLp v 2 R :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real hv.aestronglyMeasurable hb).trans_lt (memLp_const (2 * M)).eLpNorm_lt_top
  have hi (R : Measure X) [IsProbabilityMeasure R] : |∫ x, v x ∂R| ≤ 2 * M := by
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      using norm_integral_le_of_norm_le_const (μ := R) (f := v) (C := 2 * M)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hs : ∀ a b : ℝ, |a| ≤ 2 * M → |b| ≤ 2 * M →
      |a ^ 2 - b ^ 2| ≤ (4 * M) * |a - b| := by
    intro a b ha hb'
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
    have hab : |a + b| ≤ 4 * M := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (a - b)]
  have he := (abs_sub ((∫ x, v x ^ 2 ∂Q) - ∫ x, v x ^ 2 ∂P)
    ((∫ x, v x ∂Q) ^ 2 - (∫ x, v x ∂P) ^ 2)).trans
      (add_le_add_right (hs _ _ (hi Q) (hi P)) _)
  rw [variance_eq_sub (h2 Q), variance_eq_sub (h2 P)]
  simp only [Pi.pow_apply]
  have hr : ((∫ x, v x ^ 2 ∂Q) - (∫ x, v x ∂Q) ^ 2) -
      ((∫ x, v x ^ 2 ∂P) - (∫ x, v x ∂P) ^ 2) =
        ((∫ x, v x ^ 2 ∂Q) - ∫ x, v x ^ 2 ∂P) -
          ((∫ x, v x ∂Q) ^ 2 - (∫ x, v x ∂P) ^ 2) := by ring
  rw [hr]
  simp only [Real.eNorm_eq_ofReal_abs]
  calc _ ≤ ENNReal.ofReal (|(∫ x, v x ^ 2 ∂Q) - ∫ x, v x ^ 2 ∂P| +
        (4 * M) * |(∫ x, v x ∂Q) - ∫ x, v x ∂P|) := ENNReal.ofReal_le_ofReal he
    _ ≤ ENNReal.ofReal |(∫ x, v x ^ 2 ∂Q) - ∫ x, v x ^ 2 ∂P| +
        ENNReal.ofReal ((4 * M) * |(∫ x, v x ∂Q) - ∫ x, v x ∂P|) :=
      ENNReal.ofReal_add_le
    _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hM)]

/-- Pointwise variance-error majorization used in the all-law remark of
van der Vaart and Wellner (2023), p. 262. Only global mean and squared-PAIR
suprema occur; no localized squared-class measurability is assumed. -/
theorem pooledVarianceDeviation_le (P : Measure X) [IsProbabilityMeasure P]
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M) {n : ℕ} (hn : 0 < n)
    (x y : Fin n → X) :
    pooledVarianceDeviation P G n (x, y) ≤
      empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n x +
      empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n y +
      ENNReal.ofReal (4 * M) *
        (empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n x +
          empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n y) := by
  let : NeZero n := ⟨hn.ne'⟩
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun g => iSup_le fun hg => ?_
  have hd := (hm f hf).sub (hm g hg)
  have hb : ∀ z, |(f - g) z| ≤ 2 * M := fun z =>
    (abs_sub _ _).trans (by linarith [hGM f hf z, hGM g hg z])
  have hs : ‖(∫ z, ((f - g) z) ^ 2 ∂pooledEmpiricalMeasure x y) -
      ∫ z, ((f - g) z) ^ 2 ∂P‖ₑ ≤
      empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n x +
        empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n y :=
    pooled_mean_error_le P (H := image2 (fun f g z => (f z - g z) ^ 2) G G)
      (v := fun z => ((f - g) z) ^ 2) (hd.pow_const 2) ⟨f, hf, g, hg, rfl⟩ hn x y
  have he : ‖(∫ z, (f - g) z ∂pooledEmpiricalMeasure x y) - ∫ z, (f - g) z ∂P‖ₑ ≤
      empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n x +
        empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n y :=
    pooled_mean_error_le P (H := image2 (fun f g : X → ℝ => f - g) G G)
      (v := f - g) hd ⟨f, hf, g, hg, rfl⟩ hn x y
  exact (variance_error_le P (pooledEmpiricalMeasure x y) hd hM hb).trans
    (add_le_add hs (mul_le_mul' le_rfl he))

private theorem outer_comp_snd {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (T : Y → ℝ≥0∞) :
    outerLIntegral (μ.prod μ) (T ∘ Prod.snd) = outerLIntegral μ T := by
  have h := outerLIntegral_comp_measurableEquiv (MeasurableEquiv.prodComm : Y × Y ≃ᵐ Y × Y)
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)) (T ∘ Prod.fst)
  change outerLIntegral (μ.prod μ) (T ∘ Prod.snd) =
    outerLIntegral (μ.prod μ) (T ∘ Prod.fst) at h
  exact h.trans (outerLIntegral_comp_fst T)

/-- Outer expectation bound for pooled variance errors, derived from the
global deviations in the all-law remark of van der Vaart and Wellner
(2023), p. 262. It does not assert measurability of the variance-error event. -/
theorem outerLIntegral_pooledVarianceDeviation_le (P : Measure X) [IsProbabilityMeasure P]
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M) {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
        (pooledVarianceDeviation P G n) ≤
      2 * outerLIntegral (Measure.pi fun _ : Fin n => P)
        (empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n) +
      (2 * ENNReal.ofReal (4 * M)) * outerLIntegral (Measure.pi fun _ : Fin n => P)
        (empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n) := by
  let μ := Measure.pi fun _ : Fin n => P
  let A := empiricalSup P (image2 (fun f g z => (f z - g z) ^ 2) G G) n
  let D := empiricalSup P (image2 (fun f g : X → ℝ => f - g) G G) n
  calc outerLIntegral (μ.prod μ) (pooledVarianceDeviation P G n) ≤
      outerLIntegral (μ.prod μ) (fun p => A p.1 + A p.2 +
        ENNReal.ofReal (4 * M) * (D p.1 + D p.2)) :=
      outerLIntegral_mono fun p => pooledVarianceDeviation_le P hm hM hGM hn p.1 p.2
    _ ≤ outerLIntegral (μ.prod μ) (fun p => A p.1 + A p.2) +
      outerLIntegral (μ.prod μ) (fun p => ENNReal.ofReal (4 * M) * (D p.1 + D p.2)) :=
        outerLIntegral_add_le _ _
    _ ≤ (outerLIntegral (μ.prod μ) (A ∘ Prod.fst) +
        outerLIntegral (μ.prod μ) (A ∘ Prod.snd)) +
      ENNReal.ofReal (4 * M) * (outerLIntegral (μ.prod μ) (D ∘ Prod.fst) +
        outerLIntegral (μ.prod μ) (D ∘ Prod.snd)) :=
      add_le_add (outerLIntegral_add_le _ _)
        ((outerLIntegral_const_mul_le _ _).trans
          (mul_le_mul' le_rfl (outerLIntegral_add_le _ _)))
    _ = _ := by
      rw [outerLIntegral_comp_fst A, outer_comp_snd μ A,
        outerLIntegral_comp_fst D, outer_comp_snd μ D]
      dsimp only [A, D, μ]
      ring

end EmpiricalProcess
