/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.LindebergFeller
import Mathlib.Probability.Independence.InfinitePi

/-!
# Feller's converse to the Lindeberg–Feller theorem

For a triangular array of centered real random variables `Z_{ni}` (`i` in a finite type `κ n`)
with finite variances `σ²_{ni} = E Z_{ni}²`, suppose that

* the variances are uniformly asymptotically negligible: `maxᵢ σ²_{ni} → 0`;
* the total variance converges: `∑ᵢ σ²_{ni} → v`;
* `∏ᵢ E e^{i t Z_{ni}} → e^{−v t²/2}` for every `t` (for independent rows: the characteristic
  function of `∑ᵢ Z_{ni}` converges to that of `N(0, v)`).

Then the Lindeberg condition holds: `∑ᵢ E Z_{ni}² 1{|Z_{ni}| > ε} → 0` for every `ε > 0`.
This is Feller's converse of the Lindeberg–Feller theorem (Feller (1935), "Über den
zentralen Grenzwertsatz der Wahrscheinlichkeitsrechnung", Math. Z. 40, 521–559).

## Main results

* `tendsto_lindeberg_of_tendsto_prod_integral_cexp`: the analytic form above (no independence
  is used; the hypothesis is on the product of the characteristic functions).
* `tendsto_lindeberg_of_tendstoInDistribution`: the probabilistic form, for rows of independent
  variables whose sums converge in distribution to `N(0, v)`.
* `tendsto_lindeberg_iid_of_tendstoInDistribution`, `tendsto_lindeberg_gaussian_coords`:
  non-vacuity (the i.i.d. case, and a concrete Gaussian instance).

## Proof

With `φ_{ni} = E e^{i t Z_{ni}}` and `z_{ni} = φ_{ni} − 1`, one has `|z_{ni}| ≤ 5 t² σ²_{ni}`,
so `|∏ φ_{ni} − exp(∑ z_{ni})| ≤ ∑ |z_{ni}|² → 0` by negligibility. Taking moduli,
`exp(−∑ᵢ E(1 − cos t Z_{ni})) → e^{−v t²/2}`, hence `∑ᵢ E(1 − cos t Z_{ni}) → v t²/2`. With
`t = 3/ε`, the pointwise inequality
`(5/(2ε²)) x² 1{|x| > ε} ≤ t² x²/2 − (1 − cos t x)`
(`mul_indicator_sq_le_sq_div_two_sub_one_sub_cos`) gives
`(5/(2ε²)) ∑ᵢ E Z_{ni}² 1{|Z_{ni}| > ε} ≤ t² ∑ᵢ σ²_{ni}/2 − ∑ᵢ E(1 − cos t Z_{ni}) → 0`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Complex

section Pointwise

/-- Second-order bound `|e^{ix} − 1 − ix| ≤ 5 x²` for every real `x`. -/
private theorem norm_cexp_mul_I_sub_one_sub_le (x : ℝ) :
    ‖exp (x * I) - 1 - x * I‖ ≤ 5 * x ^ 2 := by
  have h := norm_cexp_mul_I_sub_taylor_le_four_mul_sq x
  have h2 : ‖((x : ℂ) ^ 2 / 2)‖ = x ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  calc ‖exp (x * I) - 1 - x * I‖
      = ‖(exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2) - (x : ℂ) ^ 2 / 2‖ := by
        congr 1; ring
    _ ≤ ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ + ‖(x : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
    _ ≤ 5 * x ^ 2 := by rw [h2]; nlinarith [sq_nonneg x]

/-- **Feller's pointwise inequality**: for `ε > 0` and `t = 3/ε`,
`(5/(2ε²)) x² 1{|x| > ε} ≤ (t x)²/2 − (1 − cos (t x))`. -/
theorem mul_indicator_sq_le_sq_div_two_sub_one_sub_cos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    5 / (2 * ε ^ 2) * {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) x ≤
      (3 / ε * x) ^ 2 / 2 - (1 - Real.cos (3 / ε * x)) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  by_cases hx : ε < |x|
  · rw [indicator_of_mem (by exact hx)]
    have hc : 1 - Real.cos (3 / ε * x) ≤ 2 := by linarith [Real.neg_one_le_cos (3 / ε * x)]
    have hx2 : ε ^ 2 < x ^ 2 := by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ hx hε.le two_ne_zero
    have e : (3 / ε * x) ^ 2 / 2 - 5 / (2 * ε ^ 2) * x ^ 2 = 2 * x ^ 2 / ε ^ 2 := by
      field_simp; ring
    have h2 : 2 ≤ 2 * x ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ hε2]; linarith
    linarith
  · rw [indicator_of_notMem (by exact hx), mul_zero]
    have := Real.one_sub_sq_div_two_le_cos (x := 3 / ε * x)
    linarith

end Pointwise

section OneSummand

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a centered `Z` with `E Z² < ∞`: `|E e^{i t Z} − 1| ≤ 5 t² E Z²`. -/
private theorem norm_integral_cexp_sub_one_le {Z : Ω → ℝ} (h2 : MemLp Z 2 P)
    (h0 : ∫ ω, Z ω ∂P = 0) (t : ℝ) :
    ‖∫ ω, exp ((t * Z ω : ℝ) * I) ∂P - 1‖ ≤ 5 * t ^ 2 * ∫ ω, Z ω ^ 2 ∂P := by
  have hZm : AEStronglyMeasurable (fun ω => t * Z ω) P :=
    h2.aestronglyMeasurable.const_mul t
  have hexp := integrable_cexp_mul_I hZm
  have hZ1 : Integrable Z P := h2.integrable one_le_two
  have hZI : Integrable (fun ω => ((t * Z ω : ℝ) : ℂ) * I) P :=
    (hZ1.const_mul t).ofReal.mul_const I
  have key : ∫ ω, exp ((t * Z ω : ℝ) * I) ∂P - 1 =
      ∫ ω, (exp ((t * Z ω : ℝ) * I) - 1 - (t * Z ω : ℝ) * I) ∂P := by
    rw [integral_sub (f := fun ω => exp ((t * Z ω : ℝ) * I) - 1)
        (g := fun ω => ((t * Z ω : ℝ) : ℂ) * I) (hexp.sub (integrable_const 1)) hZI,
      integral_sub (f := fun ω => exp ((t * Z ω : ℝ) * I)) (g := fun _ => (1 : ℂ)) hexp
        (integrable_const 1), integral_mul_const, integral_complex_ofReal, integral_const_mul, h0]
    simp
  rw [key]
  have hbd : Integrable (fun ω => 5 * (t * Z ω) ^ 2) P := by
    have : (fun ω => 5 * (t * Z ω) ^ 2) = fun ω => (5 * t ^ 2) * Z ω ^ 2 := by
      funext ω; ring
    rw [this]; exact h2.integrable_sq.const_mul _
  refine (norm_integral_le_of_norm_le hbd
    (ae_of_all _ fun ω => norm_cexp_mul_I_sub_one_sub_le (t * Z ω))).trans_eq ?_
  rw [← integral_const_mul]
  congr 1; funext ω; ring

/-- `Re E e^{i t Z} = E cos (t Z)`. -/
private theorem re_integral_cexp_mul_I_eq {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) (t : ℝ) :
    (∫ ω, exp ((t * Z ω : ℝ) * I) ∂P).re = ∫ ω, Real.cos (t * Z ω) ∂P := by
  have h := integral_re (integrable_cexp_mul_I (P := P) (hZ.const_mul t))
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  exact h.symm

end OneSummand

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {κ : ι → Type*}
  [∀ n, Fintype (κ n)]

/-- **Feller's converse of the Lindeberg–Feller theorem** (analytic form): let `Z n i`
(`i ∈ κ n`, a finite type) be centered real variables on `(Ω n, P n)` with `E Z² < ∞`, such that
the variances are uniformly asymptotically negligible (`∀ δ > 0`, eventually
`E Z_{ni}² ≤ δ` for all `i`), `∑ᵢ E Z_{ni}² → v`, and `∏ᵢ E e^{i t Z_{ni}} → e^{−v t²/2}` for
every `t`. Then `∑ᵢ E Z_{ni}² 1{|Z_{ni}| > ε} → 0` for every `ε > 0`.

The rows are indexed along an arbitrary filter, and no independence is assumed; for
independent rows the product is the characteristic function of `∑ᵢ Z_{ni}`
(`tendsto_lindeberg_of_tendstoInDistribution`). -/
theorem tendsto_lindeberg_of_tendsto_prod_integral_cexp {Z : ∀ n, κ n → Ω n → ℝ}
    (h2 : ∀ n i, MemLp (Z n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Z n i ω ∂P n = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∑ i, ∫ ω, Z n i ω ^ 2 ∂P n) l (𝓝 v))
    (huan : ∀ δ > 0, ∀ᶠ n in l, ∀ i, ∫ ω, Z n i ω ^ 2 ∂P n ≤ δ)
    (hφ : ∀ t : ℝ, Tendsto (fun n => ∏ i, ∫ ω, exp ((t * Z n i ω : ℝ) * I) ∂P n) l
      (𝓝 (Real.exp (-(v * t ^ 2 / 2)) : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z n i ω) ∂P n)
      l (𝓝 0) := by
  set t : ℝ := 3 / ε with ht
  set φ : ∀ n, κ n → ℂ := fun n i => ∫ ω, exp ((t * Z n i ω : ℝ) * I) ∂P n with hφdef
  set σ2 : ∀ n, κ n → ℝ := fun n i => ∫ ω, Z n i ω ^ 2 ∂P n with hσ2
  set R : ι → ℝ := fun n => ∑ i, (1 - (φ n i).re) with hR
  set L : ι → ℝ := fun n =>
    ∑ i, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z n i ω) ∂P n with hL
  have hσ0 : ∀ n i, 0 ≤ σ2 n i := fun n i => integral_nonneg fun ω => sq_nonneg _
  have hz : ∀ n i, ‖φ n i - 1‖ ≤ 5 * t ^ 2 * σ2 n i := fun n i =>
    norm_integral_cexp_sub_one_le (h2 n i) (h0 n i) t
  have hφ1 : ∀ n i, ‖φ n i‖ ≤ 1 := fun n i => norm_integral_cexp_mul_I_le_one
  have hexp1 : ∀ n i, ‖exp (φ n i - 1)‖ ≤ 1 := by
    intro n i
    rw [Complex.norm_exp, Real.exp_le_one_iff, sub_re, one_re]
    linarith [(re_le_norm (φ n i)).trans (hφ1 n i)]
  -- Step 1: the product is close to `exp (∑ z)`.
  have hprod : Tendsto (fun n => ‖∏ i, φ n i - ∏ i, exp (φ n i - 1)‖) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    set C : ℝ := 25 * t ^ 4 * (|v| + 1) + 1 with hC
    have hC0 : 0 < C := by positivity
    have ht2 : 0 < t ^ 2 := by positivity
    have htne : t ≠ 0 := by positivity
    set δ : ℝ := min (γ / (2 * C)) (1 / (5 * t ^ 2)) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [huan δ hδ0, hv.eventually (gt_mem_nhds (lt_add_one v))] with n hn hvn
    rw [dist_zero_right, norm_norm]
    have hzi : ∀ i, ‖φ n i - 1‖ ≤ 5 * t ^ 2 * δ := fun i =>
      (hz n i).trans (by gcongr; exact hn i)
    have h5 : 5 * t ^ 2 * δ ≤ 1 := by
      have : δ ≤ 1 / (5 * t ^ 2) := min_le_right _ _
      calc 5 * t ^ 2 * δ ≤ 5 * t ^ 2 * (1 / (5 * t ^ 2)) := by gcongr
        _ = 1 := by field_simp
    have hterm : ∀ i, ‖φ n i - exp (φ n i - 1)‖ ≤ 5 * t ^ 2 * δ * (5 * t ^ 2 * σ2 n i) := by
      intro i
      have h1 := Complex.norm_exp_sub_one_sub_id_le ((hzi i).trans h5)
      have e : φ n i - exp (φ n i - 1) = -(exp (φ n i - 1) - 1 - (φ n i - 1)) := by ring
      rw [e, norm_neg]
      refine h1.trans ?_
      rw [sq]
      exact mul_le_mul (hzi i) (hz n i) (norm_nonneg _) (by positivity)
    calc ‖∏ i, φ n i - ∏ i, exp (φ n i - 1)‖
        ≤ ∑ i, ‖φ n i - exp (φ n i - 1)‖ :=
          norm_prod_sub_prod_le_sum_of_norm_le_one _ (fun i _ => hφ1 n i)
            (fun i _ => hexp1 n i)
      _ ≤ ∑ i, 5 * t ^ 2 * δ * (5 * t ^ 2 * σ2 n i) := Finset.sum_le_sum fun i _ => hterm i
      _ = 25 * t ^ 4 * δ * ∑ i, σ2 n i := by rw [Finset.mul_sum]; congr 1; funext i; ring
      _ ≤ 25 * t ^ 4 * δ * (|v| + 1) := by
          gcongr
          exact hvn.le.trans (by linarith [le_abs_self v])
      _ ≤ C * δ := by rw [hC]; nlinarith [hδ0.le]
      _ ≤ C * (γ / (2 * C)) := by gcongr; exact min_le_left _ _
      _ < γ := by field_simp; linarith
  -- Step 2: the modulus of `exp (∑ z)` is `exp (−R)`.
  have hnorm : ∀ n, ‖∏ i, exp (φ n i - 1)‖ = Real.exp (-R n) := by
    intro n
    rw [norm_prod]
    simp only [Complex.norm_exp, sub_re, one_re]
    rw [← Real.exp_sum, hR]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hexpR : Tendsto (fun n => Real.exp (-R n)) l (𝓝 (Real.exp (-(v * t ^ 2 / 2)))) := by
    have h1 : Tendsto (fun n => ‖∏ i, φ n i‖) l (𝓝 (Real.exp (-(v * t ^ 2 / 2)))) := by
      have := (hφ t).norm
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    have hdiff : Tendsto (fun n => ‖∏ i, exp (φ n i - 1)‖ - ‖∏ i, φ n i‖) l (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hprod
      rw [Real.norm_eq_abs, norm_sub_rev (∏ i, φ n i)]
      exact abs_norm_sub_norm_le _ _
    have := h1.add hdiff
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [← hnorm n]
    ring
  -- Step 3: `R n → v t²/2`.
  have hRlim : Tendsto R l (𝓝 (v * t ^ 2 / 2)) := by
    have h := (Real.continuousAt_log (Real.exp_pos (-(v * t ^ 2 / 2))).ne').tendsto.comp hexpR
    simp only [Function.comp_def, Real.log_exp] at h
    simpa using h.neg
  -- Step 4: the pointwise inequality, integrated and summed.
  have hK : ∀ n, 5 / (2 * ε ^ 2) * L n ≤ t ^ 2 / 2 * ∑ i, σ2 n i - R n := by
    intro n
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hZm := (h2 n i).aestronglyMeasurable
    have hind := integrable_indicator_abs_lt_sq (h2 n i) ε
    have hcos : Integrable (fun ω => Real.cos (t * Z n i ω)) (P n) := by
      refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun ω => ?_)
      · exact Real.continuous_cos.comp_aestronglyMeasurable (hZm.const_mul t)
      · simpa using Real.abs_cos_le_one _
    have hre : (φ n i).re = ∫ ω, Real.cos (t * Z n i ω) ∂P n := re_integral_cexp_mul_I_eq hZm t
    rw [hre, ← integral_const_mul]
    have hA : ∫ ω, (t * Z n i ω) ^ 2 / 2 ∂P n = t ^ 2 / 2 * σ2 n i := by
      rw [hσ2, ← integral_const_mul]
      congr 1; funext ω; ring
    have hI : Integrable (fun ω => (t * Z n i ω) ^ 2 / 2) (P n) :=
      (((h2 n i).integrable_sq.const_mul (t ^ 2)).div_const 2).congr
        (ae_of_all _ fun ω => by simp only; ring)
    have hrhs : t ^ 2 / 2 * σ2 n i - (1 - ∫ ω, Real.cos (t * Z n i ω) ∂P n) =
        ∫ ω, ((t * Z n i ω) ^ 2 / 2 - (1 - Real.cos (t * Z n i ω))) ∂P n := by
      rw [integral_sub (f := fun ω => (t * Z n i ω) ^ 2 / 2)
          (g := fun ω => 1 - Real.cos (t * Z n i ω)) hI ((integrable_const 1).sub hcos),
        integral_sub (f := fun _ => (1 : ℝ)) (g := fun ω => Real.cos (t * Z n i ω))
          (integrable_const 1) hcos, hA, integral_const]
      simp
    rw [hrhs]
    refine integral_mono (hind.const_mul _) ?_ fun ω =>
      mul_indicator_sq_le_sq_div_two_sub_one_sub_cos hε (Z n i ω)
    exact hI.sub ((integrable_const 1).sub hcos)
  -- Step 5: conclude.
  have hK0 : 0 < 5 / (2 * ε ^ 2) := by positivity
  have hup : Tendsto (fun n => (t ^ 2 / 2 * ∑ i, σ2 n i - R n) / (5 / (2 * ε ^ 2))) l
      (𝓝 0) := by
    have := ((hv.const_mul (t ^ 2 / 2)).sub hRlim).div_const (5 / (2 * ε ^ 2))
    refine this.trans_eq ?_
    rw [show t ^ 2 / 2 * v - v * t ^ 2 / 2 = 0 by ring, zero_div]
  refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun ω => indicator_nonneg (fun y _ => sq_nonneg y) _) (fun n => ?_) hup
  rw [le_div_iff₀ hK0, mul_comm]
  exact hK n

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- **Feller's converse of the Lindeberg–Feller theorem** (probabilistic form): let
`Y n i` (`i ∈ κ n`) be independent centered real variables on `(Ω n, P n)` with finite variances,
uniformly asymptotically negligible (`∀ δ > 0`, eventually `E Y_{ni}² ≤ δ` for all `i`), with
`∑ᵢ E Y_{ni}² → v`. If `∑ᵢ Y_{ni}` converges in distribution to `N(0, v)`, then the Lindeberg
condition `∑ᵢ E Y_{ni}² 1{|Y_{ni}| > ε} → 0` holds for every `ε > 0`. -/
theorem tendsto_lindeberg_of_tendstoInDistribution [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, κ n → Ω n → ℝ} (hind : ∀ n, iIndepFun (Y n) (P n))
    (h2 : ∀ n i, MemLp (Y n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) {v : NNReal}
    (hv : Tendsto (fun n => ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) l (𝓝 (v : ℝ)))
    (huan : ∀ δ > 0, ∀ᶠ n in l, ∀ i, ∫ ω, Y n i ω ^ 2 ∂P n ≤ δ)
    (hconv : TendstoInDistribution (fun n ω => ∑ i, Y n i ω) l id P (gaussianReal 0 v))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Y n i ω) ∂P n)
      l (𝓝 0) := by
  refine tendsto_lindeberg_of_tendsto_prod_integral_cexp h2 h0 hv huan (fun t => ?_) hε
  have hm : ∀ n i, AEMeasurable (Y n i) (P n) := fun n i =>
    (h2 n i).aestronglyMeasurable.aemeasurable
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
    hconv.tendsto (BoundedContinuousFunction.innerProbChar t)
  simp only [Measure.coe_toProbabilityMeasure, ← charFun_eq_integral_innerProbChar] at hc
  have heq : ∀ n, charFun ((P n).map fun ω => ∑ i, Y n i ω) t =
      ∏ i, ∫ ω, exp ((t * Y n i ω : ℝ) * I) ∂P n := by
    intro n
    rw [(hind n).charFun_map_fun_sum_eq_prod (hm n), Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply_real, integral_map (hm n i) (by fun_prop)]
    push_cast; rfl
  have hlim : charFun ((gaussianReal 0 v).map id) t = (Real.exp (-(v * t ^ 2 / 2)) : ℂ) := by
    rw [Measure.map_id, charFun_gaussianReal]
    push_cast
    congr 1
    ring
  rw [hlim] at hc
  exact hc.congr heq

end Array

section Example

/-- **Non-vacuity of the Feller converse**: for an i.i.d. sequence `X` with mean zero and
variance `1` on a probability space, the rows `Y_{ni} = X_i/√n` (`i < n`) are independent,
centered, uniformly asymptotically negligible, and their sums converge in distribution to
`N(0, 1)` (classical central limit theorem, `tendstoInDistribution_inv_sqrt_mul_sum_of_lindeberg`);
the Feller converse then returns the Lindeberg condition
`n⁻¹ ∑_{i<n} E X_i² 1{|X_i| > ε √n} → 0`. -/
theorem tendsto_lindeberg_iid_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h2 : MemLp (X 0) 2 μ) (h0 : ∫ ω, X 0 ω ∂μ = 0) (h1 : ∫ ω, X 0 ω ^ 2 ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ i : Fin n,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ((√(n : ℝ))⁻¹ * X i ω) ∂μ)
      atTop (𝓝 0) := by
  have h2i : ∀ i, MemLp (X i) 2 μ := fun i => (hident i).memLp_iff.2 h2
  have hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1 := fun i => by
    rw [← h1]; exact (hident i).comp (measurable_id.pow_const 2) |>.integral_eq
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_of_lindeberg hind hident h2 h0
  rw [h1, Real.toNNReal_one] at hclt
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i => by rw [← h0]; exact (hident i).integral_eq
  have hvar : ∀ n : ℕ, ∀ i : Fin n,
      ∫ ω, ((√(n : ℝ))⁻¹ * X i ω) ^ 2 ∂μ = (n : ℝ)⁻¹ := by
    intro n i
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp_rw [mul_pow]
    rw [integral_const_mul, hsq, mul_one, inv_pow, Real.sq_sqrt hn]
  refine tendsto_lindeberg_of_tendstoInDistribution (Ω := fun _ => Ω) (P := fun _ => μ)
    (Y := fun n (i : Fin n) ω => (√(n : ℝ))⁻¹ * X i ω) (v := 1)
    (fun n => ?_) (fun n i => (h2i i).const_mul _)
    (fun n i => by rw [integral_const_mul, hmean, mul_zero]) ?_ ?_ hclt hε
  · exact (hind.precomp Fin.val_injective).comp (fun _ x => (√(n : ℝ))⁻¹ * x)
      fun _ => measurable_const.mul measurable_id
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    simp
  · intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n hn hn1 i
    rw [hvar]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [inv_le_comm₀ hpos hδ]
    exact hm.le.trans (by exact_mod_cast hn)

/-- **A concrete instance**: the coordinates of `ℝ^ℕ` under the product of standard Gaussian
laws are i.i.d. `N(0, 1)`, so `tendsto_lindeberg_iid_of_tendstoInDistribution` applies with
every hypothesis discharged. -/
theorem tendsto_lindeberg_gaussian_coords {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ i : Fin n,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ((√(n : ℝ))⁻¹ * ω i)
        ∂Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      atTop (𝓝 0) := by
  set μ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) id μ (gaussianReal 0 1) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
      rw [Measure.map_id]; exact Measure.infinitePi_map_eval _ i⟩
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_of_integral_eq_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
      aemeasurable_id integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal] at h
    rw [← h]; simp
  refine tendsto_lindeberg_iid_of_tendstoInDistribution (μ := μ) (X := fun i ω => ω i)
    (iIndepFun_infinitePi (P := fun _ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id)
    (fun i => (hid i).trans (hid 0).symm)
    ((hid 0).memLp_iff.2 (memLp_id_gaussianReal' 2 (by simp)))
    (by rw [(hid 0).integral_eq]; exact integral_id_gaussianReal) ?_ hε
  have h := ((hid 0).comp (measurable_id.pow_const 2)).integral_eq
  simp only [Function.comp_def, id] at h
  rw [h, hsq]

end Example

end EmpiricalProcess
