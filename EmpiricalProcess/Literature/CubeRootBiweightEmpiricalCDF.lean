/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBiweightCDF
import EmpiricalProcess.Donsker.LipschitzPointwise
import EmpiricalProcess.Statistics.ContiguousAlternatives
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Weak.Portmanteau

/-!
# Empirical strict-CDF control of the biweight kernel

The lower half-line Donsker theorem under arbitrary real probability laws
(van der Vaart and Wellner (2023), Theorem 2.5.6, p. 194) controls the
shift-uniform biweight fluctuation by n^(-1/2) h^(-2). This is a concrete
sufficient route for the kernel Hessian in Cattaneo, Jansson and Nagasawa
(2020), p. 2212, supplement pp. 17–18. Atoms are allowed throughout.
The source's general n h^3 route is not asserted here.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem lowerHalfLine_bound :
    ∀ f ∈ realLowerHalfLineClass, ∀ x, |f x| ≤ (1 : ℝ) := by
  rintro f ⟨t, rfl⟩ x
  by_cases hx : x < t <;> simp [indicator, hx]

/-- The actual full lower-half-line empirical-process norm, normalized by
sqrt(n), in the CDF control of the biweight Hessian (Cattaneo, Jansson and
Nagasawa (2020), p. 2212, supplement pp. 17–18). The underlying Donsker
theorem is van der Vaart and Wellner (2023), p. 194; atoms are permitted. -/
noncomputable def strictCDFEmpiricalNorm (P : Measure ℝ) [IsProbabilityMeasure P]
    (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ‖empProcLInf P (integrable_const (1 : ℝ)) lowerHalfLine_bound y‖

private theorem boundedOuterProb_norm_of_weakConv
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C)
    (hw : WeakConv μ X atTop ν) :
    MEstimators.BoundedOuterProb μ (fun n ω => ‖X n ω‖) := by
  intro ε hε
  obtain ⟨C, hC, hνC⟩ := ht (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  let A : Set E := {z | B + 1 ≤ ‖z‖}
  have hA : IsClosed A := isClosed_le continuous_const continuous_norm
  have hAC : A ⊆ Cᶜ := by
    intro z hz hzC
    have hb := hB z hzC
    change B + 1 ≤ ‖z‖ at hz
    linarith
  have hνA : ν A ≤ ENNReal.ofReal (ε / 2) :=
    (measure_mono hAC).trans
      (measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hνC)
  have hev : ∀ᶠ n in atTop, μ n {ω | X n ω ∈ A} < ENNReal.ofReal ε :=
    eventually_lt_of_limsup_lt ((hw.limsup_measure_le_of_isClosed hA).trans_lt
      (hνA.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))))
  refine ⟨B + 1, hev.mono fun n hn => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans hn.le
  simp only [mem_ofPred_eq, abs_of_nonneg (norm_nonneg _)] at hω
  exact hω.le

/-- The full strict lower-CDF empirical norm is bounded in outer
probability under EVERY fixed real probability law, including atomic
laws. This consequence of the half-line Donsker theorem (van der Vaart and
Wellner (2023), p. 194) supplies the stochastic input to the biweight
Hessian bound of Cattaneo, Jansson and Nagasawa (2020), p. 2212 and
supplement pp. 17–18; no DKW inequality is assumed. -/
theorem boundedOuterProb_strictCDFEmpiricalNorm (P : Measure ℝ) [IsProbabilityMeasure P] :
    MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      (strictCDFEmpiricalNorm P) := by
  have : Nonempty realLowerHalfLineClass :=
    ⟨⟨(Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)), ⟨0, rfl⟩⟩⟩
  obtain ⟨ν, hν, ht, hw, -⟩ := (isDonskerL2_realLowerHalfLineClass P).exists_weakConv
    isPointwiseMeasurable_realLowerHalfLineClass.1 (integrable_const (1 : ℝ))
    lowerHalfLine_bound
  have : IsProbabilityMeasure ν := hν
  have hr : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => empProcLInf P (integrable_const (1 : ℝ)) lowerHalfLine_bound y)
      atTop ν := (weakConv_canonLaw_seqTake_iff P).1 hw
  exact boundedOuterProb_norm_of_weakConv _ ht hr

private theorem strictCDF_gap_le_norm (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (t : ℝ) :
    |(empiricalMeasure y).real (Iio t) - P.real (Iio t)| ≤
      strictCDFEmpiricalNorm P n y / Real.sqrt n := by
  let f : ℝ → ℝ := (Iio t).indicator fun _ => 1
  have hm : Measurable f := measurable_const.indicator measurableSet_Iio
  have hi (ρ : Measure ℝ) : (∫ x, f x ∂ρ) = ρ.real (Iio t) := by
    simp [f, integral_indicator measurableSet_Iio]
  have he : empProc P f y = Real.sqrt n *
      ((empiricalMeasure y).real (Iio t) - P.real (Iio t)) := by
    rw [empProc, ← hi P, ← hi (empiricalMeasure y), integral_empiricalMeasure y hm]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨r, hr, hrn, hrs⟩ :
        ∃ r : ℝ, 0 < r ∧ (n : ℝ) = r * r ∧ Real.sqrt n = r :=
      ⟨Real.sqrt n, Real.sqrt_pos.2 hnR, (Real.mul_self_sqrt hnR.le).symm, rfl⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hrs, hrn]
    field_simp
  have hb : |empProc P f y| ≤ strictCDFEmpiricalNorm P n y :=
    abs_apply_le_norm (empProcLInf P (integrable_const (1 : ℝ)) lowerHalfLine_bound y)
      ⟨f, ⟨t, rfl⟩⟩
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [he, abs_mul, abs_of_pos hs] at hb
  exact (le_div_iff₀ hs).2 (by nlinarith)

/-- Uniform-in-shift biweight fluctuation controlled by the actual full
strict-CDF empirical-process norm, for the kernel Hessian of Cattaneo,
Jansson and Nagasawa (2020), p. 2212 and supplement pp. 17–18. This gives
the concrete n^(-1/2)h^(-2) sufficient route; it does not assert the paper's
general n h^3 condition or an optimal bandwidth. Atomic laws are allowed. -/
theorem abs_empirical_integral_biweightDeriv_sub_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    |(∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂empiricalMeasure y) -
      ∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂P| ≤
        30 * strictCDFEmpiricalNorm P n y / (Real.sqrt n * h ^ 2) := by
  have : IsProbabilityMeasure (empiricalMeasure y) := isProbabilityMeasure_empiricalMeasure y hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hd : 0 ≤ strictCDFEmpiricalNorm P n y / Real.sqrt n :=
    div_nonneg (norm_nonneg _) hs.le
  calc
    _ ≤ 30 * (strictCDFEmpiricalNorm P n y / Real.sqrt n) / h ^ 2 :=
      abs_integral_biweightDeriv_sub_le_strictCDF (empiricalMeasure y) P hh hd
        (strictCDF_gap_le_norm P hn y) a
    _ = _ := by field_simp

end EmpiricalProcess.CubeRoot
