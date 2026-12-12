/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianMSE
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A strict-CDF representation of the biweight derivative

The kernel Hessian in Cattaneo, Jansson and Nagasawa (2020), Section 4.1,
p. 2212, and the proof of supplemental Lemma MS, pp. 17–18, admits a direct
CDF bound for the biweight kernel. Its compact a.e. derivative representative has
zero integral and an integrable absolute value. The representation uses
closed upper tails, hence complements of STRICT lower CDFs, including atoms.
This is a kernel-specific sufficient route, not a proof of the generic
Condition K (iii) entropy implication or an optimal bandwidth claim.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- A compact a.e. derivative representative of `biweightDeriv`, used for a strict-CDF bound
on the kernel Hessian of Cattaneo, Jansson and Nagasawa (2020), p. 2212 and
supplemental Lemma MS, pp. 15–18. Values at the two endpoints do not affect
Lebesgue integration. The ordinary derivative fails at the endpoints,
where this representative chooses 15/2; the primitive vanishes there. -/
noncomputable def biweightSecond (s : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun t => 15 / 4 * (3 * t ^ 2 - 1)) s

private theorem continuous_biweight_polynomial :
    Continuous (fun t : ℝ => 15 / 4 * (3 * t ^ 2 - 1)) := by fun_prop

private theorem integrable_biweightSecond : Integrable biweightSecond := by
  exact continuous_biweight_polynomial.integrableOn_Icc.integrable_indicator measurableSet_Icc

private theorem interval_integral_biweight_polynomial (u : ℝ) :
    (∫ s in (-1 : ℝ)..u, 15 / 4 * (3 * s ^ 2 - 1)) = 15 / 4 * (u ^ 3 - u) := by
  have hi : IntervalIntegrable (fun s : ℝ => 3 * s ^ 2) volume (-1) u :=
    (show Continuous (fun s : ℝ => 3 * s ^ 2) by fun_prop).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) u :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi h1,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

private theorem integral_biweightSecond : ∫ s, biweightSecond s = 0 := by
  simp only [biweightSecond]
  rw [integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    interval_integral_biweight_polynomial]
  norm_num

/-- Primitive representation for the actual biweight derivative in the
kernel Hessian of Cattaneo, Jansson and Nagasawa (2020), p. 2212; a direct
biweight specialization supplementing Lemma MS, pp. 17–18. The use of Iic
is exact and later gives complements of strict lower CDFs, also at atoms. -/
theorem integral_biweightSecond_Iic (u : ℝ) :
    (∫ s in Iic u, biweightSecond s) = biweightDeriv u := by
  by_cases hlo : u < -1
  · have he : Iic u ∩ Icc (-1 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro s ⟨hsu, hs1, _⟩
      have hsu' : s ≤ u := hsu
      linarith
    simp only [biweightSecond]
    rw [setIntegral_indicator measurableSet_Icc, he, setIntegral_empty,
      biweightDeriv_eq_zero (by intro hu; linarith [hu.1])]
  · by_cases hhi : 1 < u
    · have he : Iic u ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
        ext s
        constructor
        · exact fun hs => hs.2
        · exact fun hs => ⟨hs.2.trans hhi.le, hs⟩
      simp only [biweightSecond]
      rw [setIntegral_indicator measurableSet_Icc, he,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        interval_integral_biweight_polynomial,
        biweightDeriv_eq_zero (by intro hu; linarith [hu.2])]
      norm_num
    · have hu : u ∈ Icc (-1 : ℝ) 1 := ⟨not_lt.1 hlo, not_lt.1 hhi⟩
      have he : Iic u ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) u := by
        ext s
        constructor
        · exact fun hs => ⟨hs.2.1, hs.1⟩
        · exact fun hs => ⟨hs.2, hs.1, hs.2.trans hu.2⟩
      simp only [biweightSecond]
      rw [setIntegral_indicator measurableSet_Icc, he,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1,
        interval_integral_biweight_polynomial, biweightDeriv_eq_indicator,
        indicator_of_mem hu]

private theorem abs_biweightSecond_le (s : ℝ) :
    |biweightSecond s| ≤ (Icc (-1 : ℝ) 1).indicator (fun _ => (15 : ℝ)) s := by
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · rw [biweightSecond, indicator_of_mem hs, indicator_of_mem hs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have hs2 : s ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (by linarith [hs.1] : 0 ≤ 1 + s)]
    have habs : |3 * s ^ 2 - 1| ≤ 4 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg s]
    nlinarith
  · simp [biweightSecond, indicator_of_notMem hs]

/-- An explicit integrable domination constant for the CDF representation
of the biweight kernel Hessian (Cattaneo, Jansson and Nagasawa (2020),
p. 2212, supplement pp. 15–18). The loose constant 30 is sufficient and
is not claimed sharp. Proper integrability precedes this real bound. -/
theorem integral_abs_biweightSecond_le : (∫ s, |biweightSecond s|) ≤ 30 := by
  have hi : Integrable ((Icc (-1 : ℝ) 1).indicator fun _ => (15 : ℝ)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc
    _ ≤ ∫ s, (Icc (-1 : ℝ) 1).indicator (fun _ => (15 : ℝ)) s :=
      integral_mono integrable_biweightSecond.abs hi abs_biweightSecond_le
    _ = 30 := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const]
      norm_num

private theorem measurable_biweightSecond : Measurable biweightSecond :=
  continuous_biweight_polynomial.measurable.indicator measurableSet_Icc

private noncomputable def biweightTailIntegrand (h a s x : ℝ) : ℝ :=
  if h * s - a ≤ x then biweightSecond s else 0

private theorem integrable_biweightTailIntegrand (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h a : ℝ) :
    Integrable (fun p : ℝ × ℝ => biweightTailIntegrand h a p.1 p.2) (volume.prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => biweightTailIntegrand h a p.1 p.2) := by
    exact (measurable_biweightSecond.comp measurable_fst).ite
      (measurableSet_le ((measurable_fst.const_mul h).sub_const a) measurable_snd)
      measurable_const
  have hi : Integrable (fun p : ℝ × ℝ => |biweightSecond p.1| * (1 : ℝ))
      (volume.prod μ) := integrable_biweightSecond.abs.mul_prod (integrable_const 1)
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  dsimp [biweightTailIntegrand]
  split_ifs <;> simp

private theorem integral_biweightTailIntegrand_left {h : ℝ} (hh : 0 < h) (a x : ℝ) :
    (∫ s, biweightTailIntegrand h a s x) = biweightDeriv ((x + a) / h) := by
  rw [← integral_biweightSecond_Iic, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    have he : h * s - a ≤ x ↔ s ≤ (x + a) / h := by
      rw [le_div_iff₀ hh]
      constructor <;> intro hs <;> nlinarith
    simp [biweightTailIntegrand, indicator, he]

private theorem integral_biweightTailIntegrand_right (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h a s : ℝ) :
    (∫ x, biweightTailIntegrand h a s x ∂μ) = biweightSecond s * μ.real (Ici (h * s - a)) := by
  have he : (fun x => biweightTailIntegrand h a s x) =
      fun x => biweightSecond s * (Ici (h * s - a)).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : h * s - a ≤ x <;> simp [biweightTailIntegrand, indicator, hx]
  rw [he, integral_const_mul, integral_indicator measurableSet_Ici, integral_const]
  simp

private theorem integral_biweightDeriv_eq_tail (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (a : ℝ) :
    (∫ x, biweightDeriv ((x + a) / h) ∂μ) =
      ∫ s, biweightSecond s * μ.real (Ici (h * s - a)) := by
  have hi := integrable_biweightTailIntegrand μ h a
  calc
    _ = ∫ x, ∫ s, biweightTailIntegrand h a s x ∂volume ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_biweightTailIntegrand_left hh a x).symm
    _ = ∫ s, ∫ x, biweightTailIntegrand h a s x ∂μ :=
      (integral_integral_swap hi).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun s =>
      integral_biweightTailIntegrand_right μ h a s)

private theorem integrable_biweight_tailMean (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h a : ℝ) :
    Integrable (fun s => biweightSecond s * μ.real (Ici (h * s - a))) := by
  exact (integrable_biweightTailIntegrand μ h a).integral_prod_left.congr
    (Eventually.of_forall fun s => integral_biweightTailIntegrand_right μ h a s)

private theorem integral_biweightDeriv_sub_le (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h D : ℝ} (hh : 0 < h) (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, |μ.real (Iio t) - ν.real (Iio t)| ≤ D) (a : ℝ) :
    |(∫ x, biweightDeriv ((x + a) / h) ∂μ) -
      ∫ x, biweightDeriv ((x + a) / h) ∂ν| ≤ 30 * D := by
  have hμ := integrable_biweight_tailMean μ h a
  have hν := integrable_biweight_tailMean ν h a
  let c := μ.real univ - ν.real univ
  let f : ℝ → ℝ := fun s => biweightSecond s * μ.real (Ici (h * s - a)) -
    biweightSecond s * ν.real (Ici (h * s - a)) - biweightSecond s * c
  have hf : Integrable f := (hμ.sub hν).sub (integrable_biweightSecond.mul_const c)
  have he : (∫ s, f s) = (∫ x, biweightDeriv ((x + a) / h) ∂μ) -
      ∫ x, biweightDeriv ((x + a) / h) ∂ν := by
    rw [integral_biweightDeriv_eq_tail μ hh a, integral_biweightDeriv_eq_tail ν hh a]
    have his : (∫ s, biweightSecond s * μ.real (Ici (h * s - a)) -
        biweightSecond s * ν.real (Ici (h * s - a))) =
        (∫ s, biweightSecond s * μ.real (Ici (h * s - a))) -
          ∫ s, biweightSecond s * ν.real (Ici (h * s - a)) := by
      simpa only [Pi.sub_apply] using integral_sub hμ hν
    calc
      _ = (∫ s, biweightSecond s * μ.real (Ici (h * s - a)) -
          biweightSecond s * ν.real (Ici (h * s - a))) -
          ∫ s, biweightSecond s * c := by
        simpa only [f, Pi.sub_apply] using
          integral_sub (hμ.sub hν) (integrable_biweightSecond.mul_const c)
      _ = _ := by
        rw [his, integral_mul_const, integral_biweightSecond, zero_mul, sub_zero]
  have ht : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ),
      ρ.real (Ici t) = ρ.real univ - ρ.real (Iio t) := by
    intro ρ _ t
    rw [← compl_Iio, measureReal_compl measurableSet_Iio]
  have hnorm : ∀ s, ‖f s‖ ≤ |biweightSecond s| * D := by
    intro s
    have hv : f s = -(biweightSecond s *
        (μ.real (Iio (h * s - a)) - ν.real (Iio (h * s - a)))) := by
      dsimp only [f, c]
      rw [ht μ, ht ν]
      ring
    rw [hv, Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  rw [← he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s, |biweightSecond s| * D :=
      norm_integral_le_of_norm_le (integrable_biweightSecond.abs.mul_const D)
        (Eventually.of_forall hnorm)
    _ = (∫ s, |biweightSecond s|) * D := integral_mul_const D _
    _ ≤ 30 * D := mul_le_mul_of_nonneg_right integral_abs_biweightSecond_le hD0

/-- A shift-uniform strict-CDF bound for the actual biweight kernel
Hessian weight in Cattaneo, Jansson and Nagasawa (2020), p. 2212 and
supplemental Lemma MS, pp. 17–18. This direct kernel-specific sufficient
bound is valid for arbitrary finite measures, including atoms and unequal
total masses. Proper product integrability precedes Fubini; the total-mass
difference cancels by the compact derivative's zero integral. It does not
establish the generic Condition K (iii) entropy bound or source nh^3 rate. -/
theorem abs_integral_biweightDeriv_sub_le_strictCDF (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h D : ℝ} (hh : 0 < h) (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, |μ.real (Iio t) - ν.real (Iio t)| ≤ D) (a : ℝ) :
    |(∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂μ) -
      ∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂ν| ≤ 30 * D / h ^ 2 := by
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  exact div_le_div_of_nonneg_right (integral_biweightDeriv_sub_le μ ν hh hD0 hD a)
    (sq_nonneg h)

end EmpiricalProcess.CubeRoot
