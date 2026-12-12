/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Orlicz
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential Orlicz norms

van der Vaart and Wellner (2023), §2.2.1, pp. 144–146. The exponential Young functions
`ψ_p(x) = exp (x ^ p) - 1`, `p ≥ 1` (p. 144), their inverse `ψ_p⁻¹(m) = (log (1 + m)) ^ (1 / p)`
(p. 146), and Lemma 2.2.1 (p. 145): an exponential tail bound `P(|X| > x) ≤ K e^{-C x^p}` gives
`‖X‖_{ψ_p} ≤ ((1 + K) / C) ^ (1 / p)`.

## Main declarations

* `psiExp p`, the function `ψ_p`; `isYoung_psiExp`, `growthCondition_psiExp`.
* `youngInv_psiExp`: the inverse of p. 146.
* `orliczNorm_psiExp_le_of_tail`: Lemma 2.2.1.
-/

namespace EmpiricalProcess

open MeasureTheory Set Real
open scoped ENNReal NNReal

/-- The exponential Young function `ψ_p(x) = exp (x ^ p) - 1` (p. 144), with the real power
`x ^ p` (`Real.rpow`). It is a Young function for `p ≥ 1` (`isYoung_psiExp`). -/
noncomputable def psiExp (p : ℝ) (x : ℝ) : ℝ := Real.exp (x ^ p) - 1

theorem psiExp_nonneg {p x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiExp p x := by
  unfold psiExp
  have := Real.one_le_exp (Real.rpow_nonneg hx p)
  linarith

/-- `ψ_p` is a Young function for `p ≥ 1` (p. 144). -/
theorem isYoung_psiExp {p : ℝ} (hp : 1 ≤ p) : IsYoung (psiExp p) where
  convexOn := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := (convexOn_rpow hp).2 hx hy ha hb hab
    have h2 := convexOn_exp.2 (mem_univ (x ^ p)) (mem_univ (y ^ p)) ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    unfold psiExp
    calc Real.exp ((a * x + b * y) ^ p) - 1 ≤ Real.exp (a * x ^ p + b * y ^ p) - 1 := by
          gcongr
      _ ≤ a * Real.exp (x ^ p) + b * Real.exp (y ^ p) - 1 := by linarith
      _ = a * (Real.exp (x ^ p) - 1) + b * (Real.exp (y ^ p) - 1) := by linear_combination hab
  map_zero := by
    simp [psiExp, Real.zero_rpow (by linarith : p ≠ 0)]
  nonneg := fun _ hx => psiExp_nonneg hx
  exists_ne_zero := ⟨1, zero_le_one, by
    simp only [psiExp, Real.one_rpow, sub_ne_zero]
    exact (Real.one_lt_exp_iff.2 one_pos).ne'⟩

/-- `ψ_p` satisfies the growth condition of Lemma 2.2.2 (p. 146), with `c = 2`, `M = 2` and
`x₀ = 1`: `ψ_p(x) ψ_p(y) ≤ exp (x^p + y^p) ≤ exp ((2 x y)^p) ≤ 2 ψ_p(2 x y)` for `x, y ≥ 1`. -/
theorem growthCondition_psiExp {p : ℝ} (hp : 1 ≤ p) : GrowthCondition (psiExp p) := by
  refine ⟨2, two_pos, 2, 1, fun x y hx hy => ?_⟩
  have hp0 : 0 ≤ p := by linarith
  have hxp : 1 ≤ x ^ p := Real.one_le_rpow hx hp0
  have hyp : 1 ≤ y ^ p := Real.one_le_rpow hy hp0
  have h2p : 2 ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have hpow : (2 * x * y) ^ p = 2 ^ p * x ^ p * y ^ p := by
    rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by linarith)]
  have hsum : x ^ p + y ^ p ≤ (2 * x * y) ^ p := by
    rw [hpow]
    have ha0 : 0 ≤ x ^ p := by linarith
    have hb0 : 0 ≤ y ^ p := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h2p) (mul_nonneg ha0 hb0),
      mul_nonneg ha0 (sub_nonneg.2 hyp), mul_nonneg hb0 (sub_nonneg.2 hxp)]
  have hz : 1 ≤ (2 * x * y) ^ p := le_trans (by linarith) hsum
  set z := (2 * x * y) ^ p
  have hez : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have ha := Real.one_le_exp (by linarith : 0 ≤ x ^ p)
  have hb := Real.one_le_exp (by linarith : 0 ≤ y ^ p)
  have hexp : Real.exp (x ^ p) * Real.exp (y ^ p) ≤ Real.exp z := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hsum
  unfold psiExp
  nlinarith

/-- `exp (y ^ p) - 1 ≤ t` iff `y ≤ (log (1 + t)) ^ (1 / p)`, for `y, t ≥ 0` and `p > 0`. -/
theorem psiExp_le_iff {p : ℝ} (hp : 0 < p) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    psiExp p y ≤ t ↔ y ≤ Real.log (1 + t) ^ (1 / p) := by
  have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  rw [one_div, Real.le_rpow_inv_iff_of_pos hy hlog hp, Real.le_log_iff_exp_le (by linarith),
    psiExp]
  constructor <;> intro h <;> linarith

/-- The inverse of `ψ_p` (p. 146): `ψ_p⁻¹(m) = (log (1 + m)) ^ (1 / p)` for finite `m`. -/
theorem youngInv_psiExp {p : ℝ} (hp : 1 ≤ p) {m : ℝ≥0∞} (hm : m ≠ ⊤) :
    youngInv (psiExp p) m = ENNReal.ofReal (Real.log (1 + m.toReal) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  set L : ℝ := Real.log (1 + m.toReal) ^ (1 / p)
  have hL : 0 ≤ L :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := m)])) _
  have hiff : ∀ x : ℝ≥0, youngExt (psiExp p) x ≤ m ↔ (x : ℝ) ≤ L := by
    intro x
    rw [youngExt_coe, ENNReal.ofReal_le_iff_le_toReal hm]
    exact psiExp_le_iff hp0 x.coe_nonneg ENNReal.toReal_nonneg
  refine le_antisymm (youngInv_le_iff.2 fun x hx => ?_) ?_
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hiff x).1 hx)
  · have := le_youngInv (ψ := psiExp p) (x := L.toNNReal) (m := m)
      ((hiff _).2 (by rw [Real.coe_toNNReal _ hL]))
    exact this

/-- `∫₀^y D e^{D s} ds = e^{D y} - 1`, the identity behind Fubini's theorem in the proof of
Lemma 2.2.1 (p. 145). -/
theorem integral_mul_exp_mul (D y : ℝ) :
    ∫ s in (0 : ℝ)..y, D * Real.exp (D * s) = Real.exp (D * y) - 1 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (f := fun s => Real.exp (D * s)) (f' := fun s => D * Real.exp (D * s))
    (fun s _ => by
      have := ((hasDerivAt_id s).const_mul D).exp
      simpa [mul_comm] using this)
    ((by fun_prop : Continuous fun s => D * Real.exp (D * s)).intervalIntegrable _ _)
  rw [this]
  simp

/-- **Lemma 2.2.1** (p. 145). If `P(|X| > x) ≤ K e^{-C x^p}` for every `x > 0`, with `K ≥ 0`,
`C > 0` and `p ≥ 1`, then `‖X‖_{ψ_p} ≤ ((1 + K) / C) ^ (1 / p)`. The book says only
"constants `K` and `C`"; `C > 0` is needed for the bound to make sense and `K ≥ 0` is
automatic for a tail bound.

The proof is the book's: with `D = C / (1 + K)`, the layer-cake formula gives
`E(e^{D|X|^p} - 1) = ∫₀^∞ P(|X|^p > s) D e^{Ds} ds ≤ K D / (C - D) = 1`. -/
theorem orliczNorm_psiExp_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p K C : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (hC : 0 < C)
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (htail : ∀ x : ℝ, 0 < x → μ {ω | x < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-C * x ^ p))) :
    orliczNorm (psiExp p) X μ ≤ ENNReal.ofReal (((1 + K) / C) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hK1 : 0 < 1 + K := by linarith
  set D : ℝ := C / (1 + K) with hDdef
  have hD : 0 < D := div_pos hC hK1
  set r : ℝ := ((1 + K) / C) ^ (1 / p) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hK1 hC) _
  -- `(y / r) ^ p = D y ^ p`
  have hkey : ∀ y : ℝ, 0 ≤ y → (y / r) ^ p = D * y ^ p := by
    intro y hy
    rw [Real.div_rpow hy hr.le, hrdef, ← Real.rpow_mul (div_pos hK1 hC).le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, hDdef]
    field_simp
  -- the integrand, as an interval integral
  have hpt : ∀ ω, youngExt (psiExp p) (‖X ω‖ₑ / (r.toNNReal : ℝ≥0∞)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..|X ω| ^ p, D * Real.exp (D * s)) := by
    intro ω
    have h1 : ‖X ω‖ₑ / (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal (|X ω| / r) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_div_of_pos hr]
      rfl
    rw [h1, youngExt_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hr.le), integral_mul_exp_mul, psiExp,
      hkey _ (abs_nonneg _)]
  unfold orliczNorm
  refine orliczNormENN_le (Real.toNNReal_pos.2 hr) ?_
  simp_rw [hpt]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (X ω)) p)
    (by fun_prop)
    (fun t _ => (by fun_prop : Continuous fun s => D * Real.exp (D * s)).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => by positivity)]
  -- insert the tail bound
  have hmeas : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < |X a| ^ p} ≤
      ENNReal.ofReal (K * Real.exp (-C * t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hset : {a | t < |X a| ^ p} = {a | t ^ p⁻¹ < |X a|} := by
      ext a
      simp only [mem_ofPred_eq]
      rw [Real.rpow_inv_lt_iff_of_pos ht0.le (abs_nonneg _) hp0]
    rw [hset]
    refine (htail _ (Real.rpow_pos_of_pos ht0 _)).trans_eq ?_
    rw [Real.rpow_inv_rpow ht0.le hp0.ne']
  calc ∫⁻ t in Ioi 0, μ {a | t < |X a| ^ p} * ENNReal.ofReal (D * Real.exp (D * t))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (K * Real.exp (-C * t)) *
          ENNReal.ofReal (D * Real.exp (D * t)) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_left (hmeas t ht) _
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (K * D * Real.exp ((D - C) * t)) := by
        refine lintegral_congr fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (D - C) * t = -C * t + D * t by ring, Real.exp_add]
        ring
    _ ≤ 1 := by
        rcases hK.eq_or_lt with hK0 | hKpos
        · simp [← hK0]
        have hDC : D - C < 0 := by
          rw [hDdef, sub_neg, div_lt_iff₀ hK1]
          nlinarith
        rw [← ofReal_integral_eq_lintegral_ofReal
          (((integrableOn_exp_mul_Ioi hDC 0).const_mul (K * D)))
          (Filter.Eventually.of_forall fun t => by positivity),
          integral_const_mul, integral_exp_mul_Ioi hDC 0]
        refine ENNReal.ofReal_le_one.2 (le_of_eq ?_)
        have hden : D - C = -(C * K) / (1 + K) := by
          rw [hDdef]
          field_simp
          ring
        rw [mul_zero, Real.exp_zero, hden, hDdef]
        field_simp

end EmpiricalProcess
