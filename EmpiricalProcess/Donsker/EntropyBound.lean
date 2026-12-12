/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Exponential
import EmpiricalProcess.Maximal.Chaining
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# An explicit bound on the `ψ₂` covering integral

For the proof of Theorem 2.5.2 (van der Vaart and Wellner 2023, p. 193): if the packing numbers
of a set satisfy a polynomial bound `D(u N) ≤ K u^{-c}` for `0 < u < 1` (as the uniform entropy
bound of Theorem 2.6.7 gives with `N = ‖F‖_{Q,2}`), then
`∫₀^θ ψ₂⁻¹(D(ε)) dε ≤ √(log(1 + K) + 2c) θ + 2 √(c N θ)`.
The rate is crude but sufficient: the bound tends to `0` with `θ`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

/-- `∫₀^θ ε^{-1/2} dε = 2 √θ`. -/
theorem lintegral_Ioc_rpow_neg_half {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ε in Ioc (0 : ℝ) θ, ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (2 * Real.sqrt θ) := by
  have hint : IntegrableOn (fun ε : ℝ => ε ^ (-(1 / 2 : ℝ))) (Ioc 0 θ) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := θ) (by norm_num)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
          using Real.rpow_nonneg hε.1.le _),
    ← intervalIntegral.integral_of_le hθ, integral_rpow (Or.inl (by norm_num))]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- `√(x + y) ≤ √x + √y` for `x, y ≥ 0`. -/
theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by positivity)] at this

/-- The pointwise bound: `ψ₂⁻¹(K y^c) ≤ √(log(1 + K) + 2c) + √(cN) ε^{-1/2}` for `y = 2 + N/ε`. -/
theorem youngInv_psiExp_two_le {N K c ε : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hε : 0 < ε) :
    youngInv (psiExp 2) (ENNReal.ofReal (K * (2 + N / ε) ^ c)) ≤
      ENNReal.ofReal (Real.sqrt (Real.log (1 + K) + 2 * c) +
        Real.sqrt (c * N) * ε ^ (-(1 / 2 : ℝ))) := by
  set y := 2 + N / ε with hy
  have hy1 : 1 ≤ y := by rw [hy]; have : 0 ≤ N / ε := by positivity
                         linarith
  have hy0 : 0 < y := by linarith
  rw [youngInv_psiExp one_le_two ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hyc : 1 ≤ y ^ c := Real.one_le_rpow hy1 hc
  -- `log(1 + K y^c) ≤ log(1 + K) + 2c + cN/ε`
  have hlog : Real.log (1 + K * y ^ c) ≤ (Real.log (1 + K) + 2 * c) + c * N / ε := by
    have h1 : 1 + K * y ^ c ≤ (1 + K) * y ^ c := by nlinarith
    have h2 : Real.log (1 + K * y ^ c) ≤ Real.log ((1 + K) * y ^ c) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hy0] at h2
    have h3 : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have h4 : c * Real.log y ≤ c * y := mul_le_mul_of_nonneg_left h3 hc
    have h5 : c * y = 2 * c + c * N / ε := by rw [hy]; ring
    linarith
  have hlog0 : 0 ≤ Real.log (1 + K * y ^ c) := Real.log_nonneg (by nlinarith)
  rw [← Real.sqrt_eq_rpow]
  calc Real.sqrt (Real.log (1 + K * y ^ c))
      ≤ Real.sqrt ((Real.log (1 + K) + 2 * c) + c * N / ε) := Real.sqrt_le_sqrt hlog
    _ ≤ Real.sqrt (Real.log (1 + K) + 2 * c) + Real.sqrt (c * N / ε) :=
        sqrt_add_le_add_sqrt (by have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + K by linarith)
                                 linarith) (by positivity)
    _ = Real.sqrt (Real.log (1 + K) + 2 * c) + Real.sqrt (c * N) * ε ^ (-(1 / 2 : ℝ)) := by
        congr 1
        rw [Real.sqrt_div' _ hε.le, div_eq_mul_inv, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]

/-- **The covering-integral bound used in the proof of Theorem 2.5.2** (p. 193). If
`D(u N, A) ≤ K u^{-c}` for `0 < u < 1`, then for every `θ`,
`∫₀^θ ψ₂⁻¹(D(ε, A)) dε ≤ √(log(1 + K) + 2c) θ + 2 √(cN) √θ`. -/
theorem coveringIntegral_psiExp_two_le {T : Type*} [PseudoEMetricSpace T] {A : Set T}
    {N K c : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hD : ∀ u : ℝ, 0 < u → u < 1 →
      (packingNumber (u * N).toNNReal A : ℝ≥0∞) ≤ ENNReal.ofReal (K * (1 / u) ^ c))
    (θ : ℝ≥0) :
    coveringIntegral (psiExp 2) A θ ≤
      ENNReal.ofReal (Real.sqrt (Real.log (1 + K) + 2 * c) * θ +
        2 * Real.sqrt (c * N) * Real.sqrt θ) := by
  set a := Real.sqrt (Real.log (1 + K) + 2 * c)
  set b := Real.sqrt (c * N)
  -- the packing numbers at every scale
  have hDε : ∀ ε : ℝ, 0 < ε →
      (packingNumber ε.toNNReal A : ℝ≥0∞) ≤ ENNReal.ofReal (K * (2 + N / ε) ^ c) := by
    intro ε hε
    rcases lt_or_ge ε (N / 2) with h | h
    · have hu1 : ε / N < 1 := by rw [div_lt_one hN]; linarith
      have := hD (ε / N) (div_pos hε hN) hu1
      rw [div_mul_cancel₀ _ hN.ne'] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hc) hK
      rw [one_div_div]
      have : 0 ≤ (2 : ℝ) := by norm_num
      linarith
    · have hmono : (packingNumber ε.toNNReal A : ℝ≥0∞) ≤
          (packingNumber ((1 / 2 : ℝ) * N).toNNReal A : ℝ≥0∞) := by
        exact_mod_cast packingNumber_anti (Real.toNNReal_le_toNNReal (by linarith))
      have := hD (1 / 2) (by norm_num) (by norm_num)
      refine hmono.trans (this.trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) ?_ hc) hK
      have : 0 ≤ N / ε := div_nonneg hN.le hε.le
      norm_num
      linarith
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (packingNumber ε.toNNReal A) ≤
      ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    intro ε hε
    refine (youngInv_mono _ (hDε ε hε.1)).trans ?_
    refine (youngInv_psiExp_two_le hN hK hc hε.1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc coveringIntegral (psiExp 2) A θ
      ≤ ∫⁻ ε in Ioc (0 : ℝ) θ,
          ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal a * ENNReal.ofReal θ +
          ENNReal.ofReal b * ENNReal.ofReal (2 * Real.sqrt θ) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg_half θ.coe_nonneg]
    _ = ENNReal.ofReal (a * θ + 2 * b * Real.sqrt θ) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end EmpiricalProcess
