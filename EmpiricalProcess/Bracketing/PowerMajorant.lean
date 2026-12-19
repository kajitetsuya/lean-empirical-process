/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Parametric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating power-law bracket bounds

Generalizes the discriminator argument in Adversarial.ParamBracketing to
arbitrary positive real exponents and preordered codomains.
-/

namespace EmpiricalProcess
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- A local quantitative form of the polynomial bracketing argument in
van der Vaart and Wellner (2023), Theorem 2.7.17, p. 246. The count is
needed only up to δ. The powers 1 and 2 correspond to linear and square
root width bounds. -/
theorem bracketingIntegral_le_powerMajorant {𝒳 β : Type*} [Preorder β]
    (adm : (𝒳 → β) → (𝒳 → β) → Prop) (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞)
    {𝒞 : Set (𝒳 → β)} {s : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ η ∈ Ioc (0 : ℝ) δ, bracketingNumber adm size (ENNReal.ofReal η) 𝒞 ≤
      ((⌈a / η ^ p⌉₊ + 1) ^ s : ℕ)) :
    bracketingIntegral adm size δ 𝒞 ≤ ENNReal.ofReal ((δ * (Real.sqrt (1 + s * Real.log (a / δ ^ p + 2)) + Real.sqrt (p * s)))) := by
  set φ : ℝ → ℝ := fun t => Real.sqrt (1 + s * Real.log (a / t ^ p + 2)) with hφ
  set c := Real.sqrt (p * (s : ℝ)) with hc
  set g : ℝ → ℝ := fun ε => φ δ + c / 2 * (1 + Real.log δ) - c / 2 * Real.log ε with hg
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  -- `φ(ε) ≤ φ(δ) + √(ps)(1 + log(δ/ε))/2` on `(0, δ]`
  have hφg : ∀ ε ∈ Ioc 0 δ, φ ε ≤ g ε := by
    rintro ε ⟨hε, hεδ⟩
    set L := Real.log δ - Real.log ε with hL
    have hL0 : 0 ≤ L := sub_nonneg.2 (Real.log_le_log hε hεδ)
    have hq : 1 ≤ δ / ε := (one_le_div hε).2 hεδ
    have hlog : Real.log (a / ε ^ p + 2) ≤ Real.log (a / δ ^ p + 2) + p * L := by
      have hle : a / ε ^ p + 2 ≤ (δ / ε) ^ p * (a / δ ^ p + 2) := by
        rw [show (δ / ε) ^ p * (a / δ ^ p + 2) = a / ε ^ p + 2 * (δ / ε) ^ p by
          rw [mul_add, Real.div_rpow hδ.le hε.le, mul_comm _ (2 : ℝ)]
          have hδp := Real.rpow_pos_of_pos hδ p
          field_simp]
        linarith [Real.one_le_rpow hq hp.le]
      calc Real.log (a / ε ^ p + 2) ≤ Real.log ((δ / ε) ^ p * (a / δ ^ p + 2)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log (a / δ ^ p + 2) + p * L := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (div_pos hδ hε),
              Real.log_div hδ.ne' hε.ne', hL]
            ring
    set A := 1 + s * Real.log (a / δ ^ p + 2) with hA
    have hA0 : 0 ≤ A := by
      have : 0 ≤ Real.log (a / δ ^ p + 2) := Real.log_nonneg (by
        have : 0 ≤ a / δ ^ p := by positivity
        linarith)
      positivity
    have hsA := Real.sq_sqrt hA0
    have hsc : c ^ 2 = p * s := Real.sq_sqrt (by positivity)
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hA1 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
    calc φ ε ≤ Real.sqrt (A + p * s * L) := by
          refine Real.sqrt_le_sqrt ?_
          rw [hA]
          nlinarith [mul_le_mul_of_nonneg_left hlog hs0]
      _ ≤ Real.sqrt ((Real.sqrt A + c * (1 + L) / 2) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [mul_nonneg (mul_nonneg hp.le hs0) (sq_nonneg (1 - L)), mul_nonneg (mul_nonneg hA1 hc0) hL0]
      _ = g ε := by
          rw [Real.sqrt_sq (by positivity), hg, hL]
          ring
  -- the integrand is at most `φ(ε) ≤ g(ε)`
  have hpt : ∀ ε ∈ Ioc 0 δ, entropyIntegrand
      (bracketingNumber adm size (ENNReal.ofReal ε) 𝒞) ≤
      ENNReal.ofReal (g ε) := by
    intro ε hε
    refine (entropyIntegrand_mono (hN ε hε)).trans ?_
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hφg ε hε))
    have he := hε.1
    have hx0 : 0 ≤ a / ε ^ p := by positivity
    show Real.sqrt _ ≤ Real.sqrt (1 + s * Real.log (a / ε ^ p + 2))
    refine Real.sqrt_le_sqrt ?_
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    have hce : (⌈a / ε ^ p⌉₊ : ℝ) + 1 ≤ a / ε ^ p + 2 := by
      linarith [Nat.ceil_lt_add_one hx0]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hce) hs0]
  have hint : IntegrableOn g (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1
      (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_log'.const_mul _))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 δ)] g :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun ε hε =>
      (Real.sqrt_nonneg _).trans (hφg ε hε))
  rw [bracketingIntegral]
  calc ∫⁻ ε in Ioc 0 δ, entropyIntegrand
        (bracketingNumber adm size (ENNReal.ofReal ε) 𝒞)
      ≤ ∫⁻ ε in Ioc 0 δ, ENNReal.ofReal (g ε) := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (∫ ε in Ioc 0 δ, g ε) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal ((δ * (Real.sqrt (1 + s * Real.log (a / δ ^ p + 2)) + Real.sqrt (p * s)))) := by
        congr 1
        rw [← intervalIntegral.integral_of_le hδ.le]
        show ∫ x in (0 : ℝ)..δ, (φ δ + c / 2 * (1 + Real.log δ) - c / 2 * Real.log x) = _
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_log'.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_log]
        simp only [smul_eq_mul, hφ, hc]
        ring

end EmpiricalProcess
