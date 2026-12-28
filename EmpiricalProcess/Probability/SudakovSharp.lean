/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianConvexLevel
import EmpiricalProcess.GaussianApproximation.ComparisonMax
import EmpiricalProcess.BernoulliProcess.Basic

/-!
# Sudakov's inequality with the constant `√(2π log 2)`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Proposition A.2.6 (p. 607), first assertion, with the book's constant, for finitely many
points. As in `EmpiricalProcess.Probability.GaussianComparison`, a centered Gaussian vector indexed
by `Fin N` is represented as `X = Aξ` with `A : Matrix (Fin N) κ ℝ` and `ξ ~ gaussPi κ`, so that
`E(Xᵢ − Xⱼ)² = ∑ₖ (Aᵢₖ − Aⱼₖ)²`; every centered Gaussian vector has this form.

## Main results

* `sqrt_log_le_integral_vmax_gaussPi`: for i.i.d. `Z₁, …, Z_N ~ N(0, 1)` and every `N ≥ 1`,
  `E maxᵢ Zᵢ ≥ c_N := (π log 2)^{−1/2} (log N)^{1/2}`.
* `sudakov_minoration_sharp`: **Proposition A.2.6 with the book's constant** for `N` points: if
  `E(Xᵢ − Xⱼ)² ≥ ε²` for `i ≠ j`, then `ε √(log N) ≤ √(2π log 2) E maxᵢ Xᵢ`. With a maximal
  `ε`-separated set of `N = D(ε)` points of `T` this is the book's bound
  `ε √(log N(ε, T, σ)) ≤ √(2π log 2) E sup_t X_t`.
* `stdGaussianQuantile_le_integral_vmax`: `E maxᵢ Zᵢ ≥ Φ⁻¹(2^{−1/N})`, the median of `maxᵢ Zᵢ`
  (Corollary A.2.9, last assertion, applied to the convex function `z ↦ maxᵢ zᵢ`).
* `mul_gaussianPDFReal_le_one_sub_cdf`: the Mills-ratio bound `1 − Φ(c) ≥ c φ(c)/(1 + c²)` for
  every real `c`, and `cdf_stdGaussian_le_taylor`: `Φ(c) ≤ 1/2 + φ(0)(c − c³/6 + c⁵/40)` for
  `c ≥ 0`.

## Route

The proof is the book's: Slepian's inequality (`GaussianComparison.sudakov_reduction`) reduces
the claim to `E max_{i ≤ N} Zᵢ ≥ c_N`. For `N = 1` this is `E Z₁ = 0`. For `N = 2` it holds with
equality, `E max(Z₁, Z₂) = 1/√π`; here the lower bound is obtained by comparing `(Z₁, Z₂)` with
`(W/√2, −W/√2)` through the Sudakov–Fernique inequality and `E|W| = √(2/π)`. For `N ≥ 3` the
median bound of Corollary A.2.9 gives `E max Zᵢ ≥ Φ⁻¹(2^{−1/N})`, and it remains to verify
`Φ(c_N)^N ≤ 1/2`, the non-strict form of the book's `P(Z₁ ≥ c_N) > 1 − 2^{−1/N}`, which the
book leaves to the reader.
It is verified here as follows: for `3 ≤ N ≤ 4`, `c_N ≤ 0.8` and `Φ(0.8)³ ≤ 1/2`; for
`5 ≤ N ≤ 7`, `c_N ≤ 0.98` and `Φ(0.98)⁵ ≤ 1/2`, both by the Taylor bound on `Φ`; for `N ≥ 8`,
`c_N² ≥ 3/π`, `Φ(c_N)^N ≤ exp(−N(1 − Φ(c_N)))` and the Mills-ratio bound gives
`N(1 − Φ(c_N)) ≥ log 2`.

## Deviations from the book

* Finitely many points, as in `GaussianComparison.sudakov_minoration`; the passage to a
  separable process on an infinite `T` is the choice of a maximal `ε`-separated set. The
  covering-number form for Gaussian laws on `ℓ^∞(T)` with the book's constant is in
  `EmpiricalProcess.Probability.SudakovEntropySharp` (with the library's weaker constants and
  the functional `E sup |𝔾ₛ − 𝔾ₜ|`, in `EmpiricalProcess.Donsker.SudakovEntropy`).
-/

namespace EmpiricalProcess
namespace SudakovSharp

open MeasureTheory ProbabilityTheory Real Set Filter GaussianComparison GaussianApprox
open scoped ENNReal NNReal Topology Matrix

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

/-! ### Bounds on `Φ` -/

/-- `e^{−u} ≤ 1 − u + u²/2` for `u ≥ 0`. -/
lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hB : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpos : 0 < exp (-u) := exp_pos _
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have hBpos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  have h1 : exp (-u) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB hpos.le).trans he.le
  have h2 : 1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    nlinarith [pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5]
  by_contra hcon
  push Not at hcon
  have := mul_lt_mul_of_pos_right hcon hBpos
  linarith

/-- **Taylor bound for `Φ`**: `Φ(c) ≤ 1/2 + (2π)^{−1/2} (c − c³/6 + c⁵/40)` for `c ≥ 0`. -/
lemma cdf_stdGaussian_le_taylor {c : ℝ} (hc : 0 ≤ c) :
    Φ c ≤ 1 / 2 + (√(2 * π))⁻¹ * (c - c ^ 3 / 6 + c ^ 5 / 40) := by
  have h0 := GaussianIsoperimetry.cdf_stdGaussian_sub_cdf_zero c
  rw [GaussianIsoperimetry.cdf_stdGaussian_zero] at h0
  set K := (√(2 * π))⁻¹ with hK
  have hKpos : 0 ≤ K := by positivity
  have hF : ∀ x, HasDerivAt (fun s => K * (s - s ^ 3 / 6 + s ^ 5 / 40))
      (K * (1 - x ^ 2 / 2 + x ^ 4 / 8)) x := by
    intro x
    have h := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 40)
    exact (h.const_mul K).congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
  have hint : ∫ x in (0 : ℝ)..c, K * (1 - x ^ 2 / 2 + x ^ 4 / 8) =
      K * (c - c ^ 3 / 6 + c ^ 5 / 40) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hmono : ∫ x in (0 : ℝ)..c, φ x ≤ ∫ x in (0 : ℝ)..c, K * (1 - x ^ 2 / 2 + x ^ 4 / 8) := by
    refine intervalIntegral.integral_mono_on hc
      (GaussianIsoperimetry.continuous_gaussianPDFReal_zero_one.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
    rw [GaussianIsoperimetry.gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left ?_ hKpos
    have h := exp_neg_le_quadratic (u := x ^ 2 / 2) (by positivity)
    rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]
    calc exp (-(x ^ 2 / 2)) ≤ 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 := h
      _ = 1 - x ^ 2 / 2 + x ^ 4 / 8 := by ring
  linarith

/-- `(2π)^{−1/2} ≤ 0.399`. -/
lemma inv_sqrt_two_pi_le : (√(2 * π))⁻¹ ≤ 0.399 := by
  have h : (2.5063 : ℝ) ≤ √(2 * π) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d4])
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  exact le_trans (by norm_num) h

/-- `0.398 ≤ (2π)^{−1/2}`. -/
lemma le_inv_sqrt_two_pi : 0.398 ≤ (√(2 * π))⁻¹ := by
  have h : √(2 * π) ≤ 2.5067 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  exact h.trans (by norm_num)

/-- `Φ(c) ≤ 0.7885` for `c ≤ 0.8`. -/
lemma cdf_stdGaussian_le_of_le_eight_tenths {c : ℝ} (hc : c ≤ 0.8) : Φ c ≤ 0.7885 := by
  refine (GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone hc).trans ?_
  refine (cdf_stdGaussian_le_taylor (by norm_num)).trans ?_
  have hP : (0 : ℝ) ≤ 0.8 - 0.8 ^ 3 / 6 + 0.8 ^ 5 / 40 := by norm_num
  have := mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hP
  norm_num at this ⊢
  linarith

/-- `Φ(c) ≤ 0.8375` for `c ≤ 0.98`. -/
lemma cdf_stdGaussian_le_of_le_ninetyeight_hundredths {c : ℝ} (hc : c ≤ 0.98) :
    Φ c ≤ 0.8375 := by
  refine (GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone hc).trans ?_
  refine (cdf_stdGaussian_le_taylor (by norm_num)).trans ?_
  have hP : (0 : ℝ) ≤ 0.98 - 0.98 ^ 3 / 6 + 0.98 ^ 5 / 40 := by norm_num
  have := mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hP
  norm_num at this ⊢
  linarith

/-- `∫_c^∞ φ = 1 − Φ(c)`. -/
lemma integral_Ioi_gaussianPDFReal (c : ℝ) : ∫ x in Ioi c, φ x = 1 - Φ c := by
  rw [← GaussianIsoperimetry.gaussianReal_zero_one_real_Ioi, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      gaussianPDFReal_nonneg 0 1 x)]

/-- `φ(s) → 0` as `s → ∞`. -/
lemma tendsto_gaussianPDFReal_atTop : Tendsto φ atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => (√(2 * π))⁻¹ * exp (-s ^ 2 / 2)) atTop
      (𝓝 ((√(2 * π))⁻¹ * 0)) := by
    refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
    have : Tendsto (fun s : ℝ => s ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    refine (tendsto_neg_atTop_atBot.comp this).congr fun s => ?_
    show -(s ^ 2 / 2) = -s ^ 2 / 2
    ring
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  rw [GaussianIsoperimetry.gaussianPDFReal_zero_one]

/-- **Mills-ratio lower bound** (Gordon's inequality): `1 − Φ(c) ≥ c φ(c)/(1 + c²)` for every
real `c` (informative for `c > 0`). Proof: `−(s/(1 + s²)) φ(s)` has derivative
`φ(s)(1 − 2/(1 + s²)²) ≤ φ(s)` and tends to `0` at `∞`. -/
theorem mul_gaussianPDFReal_le_one_sub_cdf (c : ℝ) :
    c / (1 + c ^ 2) * φ c ≤ 1 - Φ c := by
  set F : ℝ → ℝ := fun s => -(s / (1 + s ^ 2) * φ s) with hFdef
  set F' : ℝ → ℝ := fun s => φ s * (1 - 2 / (1 + s ^ 2) ^ 2) with hF'def
  have hderiv : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    have hpos : (1 + s ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2))
        ((1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) s := by
      have h := (hasDerivAt_id s).div ((hasDerivAt_pow 2 s).const_add 1) hpos
      exact h.congr_deriv (by simp only [id, Nat.reduceSub, Nat.cast_ofNat, pow_one])
    have h2 := GaussianComparison.hasDerivAt_gaussianPDFReal_std s
    have h := (h1.mul h2).neg
    convert h using 1
    rw [hF'def]
    field_simp
    ring
  have hcont : Continuous F' := by
    refine GaussianIsoperimetry.continuous_gaussianPDFReal_zero_one.mul
      (continuous_const.sub (continuous_const.div
        (show Continuous (fun s : ℝ => (1 + s ^ 2) ^ 2) by fun_prop)
          fun x => (show 0 < (1 + x ^ 2) ^ 2 by positivity).ne'))
  have hbound : ∀ x, ‖F' x‖ ≤ φ x := by
    intro x
    have hφ : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
    have hq : 0 < 2 / (1 + x ^ 2) ^ 2 := by positivity
    have hq2 : 2 / (1 + x ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x, pow_nonneg (sq_nonneg x) 2]
    rw [Real.norm_eq_abs, hF'def, abs_mul, abs_of_nonneg hφ]
    refine mul_le_of_le_one_right hφ ?_
    rw [abs_le]; constructor <;> linarith
  have hint : IntegrableOn F' (Ioi c) :=
    ((integrable_gaussianPDFReal 0 1).mono' hcont.aestronglyMeasurable
      (ae_of_all _ hbound)).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_gaussianPDFReal_atTop
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hφ : 0 ≤ φ s := gaussianPDFReal_nonneg 0 1 s
    have hq : s / (1 + s ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (s - 1)]
    have hq0 : 0 ≤ s / (1 + s ^ 2) := by positivity
    rw [hFdef, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hφ]
    exact mul_le_of_le_one_left hφ hq
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv c).continuousAt.continuousWithinAt
    (fun x _ => hderiv x) hint hlim
  have hle : ∫ x in Ioi c, F' x ≤ ∫ x in Ioi c, φ x :=
    setIntegral_mono_on hint (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioi
      fun x _ => (le_abs_self _).trans (hbound x)
  rw [hFTC, integral_Ioi_gaussianPDFReal] at hle
  simpa [hFdef] using hle

/-- For `c > 0` with `c² ≥ 3/π`, `e^{π log 2 · c²} (1 − Φ(c)) ≥ log 2`. -/
lemma log_two_le_exp_mul_one_sub_cdf {c : ℝ} (hc : 0 < c) (hc2 : 3 / π ≤ c ^ 2) :
    log 2 ≤ exp (π * log 2 * c ^ 2) * (1 - Φ c) := by
  set K := (√(2 * π))⁻¹ with hK
  set x := c ^ 2 with hx
  set x₀ := 3 / π with hx₀
  set a := π * log 2 - 1 / 2 with ha
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hKpos : 0 < K := by positivity
  have hx₀pos : 0 < x₀ := by positivity
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  -- Gordon's inequality
  have hG := mul_gaussianPDFReal_le_one_sub_cdf c
  rw [GaussianIsoperimetry.gaussianPDFReal_zero_one] at hG
  have hexp : exp (π * log 2 * x) * exp (-c ^ 2 / 2) = exp (a * x) := by
    rw [← exp_add]; congr 1; rw [ha, hx]; ring
  have hstep1 : K * c * (exp (a * x) / (1 + x)) ≤ exp (π * log 2 * x) * (1 - Φ c) := by
    have hepos : 0 ≤ exp (π * log 2 * x) := (exp_pos _).le
    calc K * c * (exp (a * x) / (1 + x))
        = exp (π * log 2 * x) * (c / (1 + c ^ 2) * (K * exp (-c ^ 2 / 2))) := by
          rw [← hexp, hx]; field_simp
      _ ≤ exp (π * log 2 * x) * (1 - Φ c) := mul_le_mul_of_nonneg_left hG hepos
  -- monotonicity in `x`
  have hstep2 : exp (a * x₀) / (1 + x₀) ≤ exp (a * x) / (1 + x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : exp (a * x) = exp (a * x₀) * exp (a * (x - x₀)) := by
      rw [← exp_add]; ring_nf
    have h1 : 1 + a * (x - x₀) ≤ exp (a * (x - x₀)) := by
      have := Real.add_one_le_exp (a * (x - x₀)); linarith
    have hxx : x₀ ≤ x := hc2
    have h2 : 1 + x ≤ (1 + a * (x - x₀)) * (1 + x₀) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hxx) (sub_nonneg.2 ha1),
        mul_nonneg (sub_nonneg.2 hxx) hx₀pos.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hxx) (sub_nonneg.2 ha1)) hx₀pos.le]
    have hE : 0 < exp (a * x₀) := exp_pos _
    rw [he]
    calc exp (a * x₀) * (1 + x) ≤ exp (a * x₀) * ((1 + a * (x - x₀)) * (1 + x₀)) :=
          mul_le_mul_of_nonneg_left h2 hE.le
      _ ≤ exp (a * x₀) * (exp (a * (x - x₀)) * (1 + x₀)) := by
          gcongr
      _ = exp (a * x₀) * exp (a * (x - x₀)) * (1 + x₀) := by ring
  -- the value at `x₀`
  have hax₀ : exp (a * x₀) = 8 * exp (-(3 / (2 * π))) := by
    have : a * x₀ = 3 * log 2 + -(3 / (2 * π)) := by
      rw [ha, hx₀]; field_simp; ring
    rw [this, exp_add, show (3 : ℝ) * log 2 = ((3 : ℕ) : ℝ) * log 2 by norm_num, exp_natCast_mul,
      exp_log two_pos]
    norm_num
  have he3 : 0.5222 ≤ exp (-(3 / (2 * π))) := by
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have hcx : 0.975 ≤ c := by
    have h1 : (0.975 : ℝ) ^ 2 ≤ x₀ := by
      rw [hx₀, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hx₀1 : 1 + x₀ ≤ 1.9555 := by
    rw [hx₀]
    have : 3 / π ≤ 0.9555 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hK0 := le_inv_sqrt_two_pi
  -- assemble
  have hval : (0.6932 : ℝ) ≤ K * c * (exp (a * x₀) / (1 + x₀)) := by
    rw [hax₀]
    have h8 : 8 * 0.5222 ≤ 8 * exp (-(3 / (2 * π))) := by linarith
    have hq : (8 * 0.5222 : ℝ) / 1.9555 ≤ 8 * exp (-(3 / (2 * π))) / (1 + x₀) :=
      div_le_div₀ (by positivity) h8 (by positivity) hx₀1
    have hKc : (0.398 : ℝ) * 0.975 ≤ K * c := mul_le_mul hK0 hcx (by norm_num) hKpos.le
    calc (0.6932 : ℝ) ≤ 0.398 * 0.975 * ((8 * 0.5222) / 1.9555) := by norm_num
      _ ≤ K * c * (8 * exp (-(3 / (2 * π))) / (1 + x₀)) :=
          mul_le_mul hKc hq (by norm_num) (by positivity)
  calc log 2 ≤ 0.6932 := by linarith
    _ ≤ K * c * (exp (a * x₀) / (1 + x₀)) := hval
    _ ≤ K * c * (exp (a * x) / (1 + x)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ exp (π * log 2 * x) * (1 - Φ c) := hstep1

/-- **The book's normal-quantile estimate**: for `N ≥ 3`, `Φ(c_N)^N ≤ 1/2` with
`c_N = √(log N/(π log 2))`; equivalently `Φ⁻¹(2^{−1/N}) ≥ c_N` (van der Vaart and Wellner
(2023), proof of Proposition A.2.6, p. 607, which leaves the verification to the reader). -/
theorem cdf_sqrt_log_pow_le_half {N : ℕ} (hN : 3 ≤ N) :
    Φ (√(log N / (π * log 2))) ^ N ≤ 1 / 2 := by
  set c := √(log N / (π * log 2)) with hcdef
  have hpi := Real.pi_gt_d2
  have hl2 := Real.log_two_gt_d9
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = log N / (π * log 2) := Real.sq_sqrt (by positivity)
  have hΦ0 : 0 ≤ Φ c := cdf_nonneg _ _
  have hΦ1 : Φ c ≤ 1 := cdf_le_one _ _
  have hlog2pos : 0 < π * log 2 := by positivity
  rcases le_or_gt N 4 with hN4 | hN4
  · -- `3 ≤ N ≤ 4`: `c ≤ 0.8`
    have hcle : c ≤ 0.8 := by
      rw [hcdef, Real.sqrt_le_left (by norm_num), div_le_iff₀ hlog2pos]
      have h4 : log N ≤ log 4 := Real.log_le_log hNpos (by exact_mod_cast hN4)
      have h4' : log (4 : ℝ) = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      nlinarith
    have hΦ := cdf_stdGaussian_le_of_le_eight_tenths hcle
    calc Φ c ^ N ≤ Φ c ^ 3 := pow_le_pow_of_le_one hΦ0 hΦ1 hN
      _ ≤ 0.7885 ^ 3 := pow_le_pow_left₀ hΦ0 hΦ 3
      _ ≤ 1 / 2 := by norm_num
  rcases le_or_gt N 7 with hN7 | hN7
  · -- `5 ≤ N ≤ 7`: `c ≤ 0.98`
    have hcle : c ≤ 0.98 := by
      rw [hcdef, Real.sqrt_le_left (by norm_num), div_le_iff₀ hlog2pos]
      have h8 : log N ≤ log 8 := Real.log_le_log hNpos (by exact_mod_cast (by omega : N ≤ 8))
      have h8' : log (8 : ℝ) = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      nlinarith
    have hΦ := cdf_stdGaussian_le_of_le_ninetyeight_hundredths hcle
    calc Φ c ^ N ≤ Φ c ^ 5 := pow_le_pow_of_le_one hΦ0 hΦ1 (by omega)
      _ ≤ 0.8375 ^ 5 := pow_le_pow_left₀ hΦ0 hΦ 5
      _ ≤ 1 / 2 := by norm_num
  -- `N ≥ 8`
  have hc2' : 3 / π ≤ c ^ 2 := by
    rw [hc2, div_le_div_iff₀ Real.pi_pos hlog2pos]
    have h8 : log 8 ≤ log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN7)
    have h8' : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    nlinarith
  have hcpos : 0 < c := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h] at hc2'; norm_num at hc2'; linarith [Real.pi_pos.le, div_pos three_pos Real.pi_pos]
    · exact h
  have hkey := log_two_le_exp_mul_one_sub_cdf hcpos hc2'
  have hexpN : exp (π * log 2 * c ^ 2) = N := by
    rw [hc2, show π * log 2 * (log N / (π * log 2)) = log N by field_simp, exp_log hNpos]
  rw [hexpN] at hkey
  -- `Φ^N ≤ exp(−N(1 − Φ)) ≤ 1/2`
  have h1 : Φ c ≤ exp (-(1 - Φ c)) := by
    have := Real.add_one_le_exp (-(1 - Φ c)); linarith
  calc Φ c ^ N ≤ exp (-(1 - Φ c)) ^ N := pow_le_pow_left₀ hΦ0 h1 N
    _ = exp (-(N * (1 - Φ c))) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (-log 2) := exp_le_exp.2 (by linarith)
    _ = 1 / 2 := by rw [exp_neg, exp_log two_pos, one_div]

/-! ### The expected maximum of i.i.d. normals -/

variable {N : ℕ}

/-- `x ↦ maxᵢ xᵢ` is convex. -/
lemma convexOn_vmax [NeZero N] : ConvexOn ℝ univ (vmax : (Fin N → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [smul_eq_mul]
  unfold vmax
  refine Finset.sup'_le _ _ fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_vmax x i) ha)
    (mul_le_mul_of_nonneg_left (le_vmax y i) hb)

/-- `maxᵢ Zᵢ` is integrable. -/
lemma integrable_vmax [NeZero N] : Integrable (vmax : (Fin N → ℝ) → ℝ) (gaussPi (Fin N)) := by
  have h := integrable_vmax_mulVec (κ := Fin N) (1 : Matrix (Fin N) (Fin N) ℝ)
  simpa only [Matrix.one_mulVec] using h

/-- `P(maxᵢ Zᵢ ≤ t) = Φ(t)^N`. -/
lemma measureReal_vmax_le [NeZero N] (t : ℝ) :
    (gaussPi (Fin N)).real {z | vmax z ≤ t} = Φ t ^ N := by
  have hset : {z : Fin N → ℝ | vmax z ≤ t} = Set.pi univ (fun _ => Iic t) := by
    ext z; simp [vmax, Finset.sup'_le_iff, Pi.le_def]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, ← GaussianIsoperimetry.cdf_stdGaussian_eq_real]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `P(maxᵢ Zᵢ < t) = Φ(t)^N`. -/
lemma measureReal_vmax_lt [NeZero N] (t : ℝ) :
    (gaussPi (Fin N)).real {z | vmax z < t} = Φ t ^ N := by
  have hset : {z : Fin N → ℝ | vmax z < t} = Set.pi univ (fun _ => Iio t) := by
    ext z; simp [vmax, Finset.sup'_lt_iff]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, GaussianIsoperimetry.gaussianReal_zero_one_real_Iio]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The median bound** (van der Vaart and Wellner (2023), proof of Proposition A.2.6, p. 607):
`E maxᵢ Zᵢ ≥ Φ⁻¹(2^{−1/N})`, the median of `maxᵢ Zᵢ`, by Corollary A.2.9 (median at most mean)
applied to the convex function `z ↦ maxᵢ zᵢ` and the Gaussian measure `N(0, I_N)`. -/
theorem stdGaussianQuantile_le_integral_vmax [NeZero N] :
    GaussianIsoperimetry.stdGaussianQuantile ((1 / 2) ^ (1 / (N : ℝ))) ≤
      ∫ z, vmax z ∂gaussPi (Fin N) := by
  have := GaussianComparisonMax.isGaussian_gaussPi (κ := Fin N)
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set p : ℝ := (1 / 2) ^ (1 / (N : ℝ)) with hpdef
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp1 : p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (one_div_pos.2 (by positivity))
  have hpN : p ^ N = 1 / 2 := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hN,
      Real.rpow_one]
  set m := GaussianIsoperimetry.stdGaussianQuantile p
  have hΦm : Φ m = p := GaussianIsoperimetry.cdf_stdGaussianQuantile hp0 hp1
  refine GaussianConvexLevel.median_le_integral (μ := gaussPi (Fin N)) continuous_vmax.measurable
    convexOn_vmax integrable_vmax ?_ ?_
  · rw [measureReal_vmax_lt, hΦm, hpN]
  · rw [measureReal_vmax_le, hΦm, hpN]

/-- If `Φ(c)^N ≤ 1/2` then `c ≤ E maxᵢ Zᵢ`. -/
lemma le_integral_vmax_of_cdf_pow_le [NeZero N] {c : ℝ} (hc : Φ c ^ N ≤ 1 / 2) :
    c ≤ ∫ z, vmax z ∂gaussPi (Fin N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set p : ℝ := (1 / 2) ^ (1 / (N : ℝ)) with hpdef
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp1 : p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (one_div_pos.2 (by positivity))
  have hpN : p ^ N = 1 / 2 := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hN,
      Real.rpow_one]
  have hle : Φ c ≤ p := by
    rw [← pow_le_pow_iff_left₀ (cdf_nonneg _ _) hp0.le (NeZero.ne N), hpN]
    exact hc
  exact (GaussianConvexLevel.le_stdGaussianQuantile_of_cdf_le hp0 hp1 hle).trans
    stdGaussianQuantile_le_integral_vmax

/-- `E maxᵢ Zᵢ ≥ E Z₀ = 0`. -/
lemma integral_vmax_nonneg [NeZero N] : 0 ≤ ∫ z, vmax z ∂gaussPi (Fin N) := by
  have h0 : ∫ z, z 0 ∂gaussPi (Fin N) = 0 :=
    (integral_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := 0) (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  rw [← h0]
  exact integral_mono (integrable_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := 0)
    IsGaussian.integrable_id) integrable_vmax fun z => le_vmax z 0

/-- **`N = 2`**: `E max(Z₀, Z₁) ≥ 1/√π` (in fact equality holds), by the Sudakov–Fernique
inequality applied to `(W/√2, −W/√2)` and `(Z₀, Z₁)`, which have the same increment variance. -/
lemma inv_sqrt_pi_le_integral_vmax_two : (√π)⁻¹ ≤ ∫ z, vmax z ∂gaussPi (Fin 2) := by
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then (√2)⁻¹ else -(√2)⁻¹
    with hBdef
  have hs2 : (√2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinc : ∀ i j, ∑ k, (B i k - B j k) ^ 2 ≤
      ∑ k, ((1 : Matrix (Fin 2) (Fin 2) ℝ) i k - (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) ^ 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hBdef, Fin.sum_univ_two, Matrix.one_apply] <;> nlinarith [hs2]
  have hcmp := integral_vmax_mulVec_le B (1 : Matrix (Fin 2) (Fin 2) ℝ) hinc
  simp only [Matrix.one_mulVec] at hcmp
  have hvB : ∀ η : Fin 1 → ℝ, vmax (B *ᵥ η) = (√2)⁻¹ * |η 0| := by
    intro η
    have h0 : (B *ᵥ η) 0 = (√2)⁻¹ * η 0 := by
      simp [hBdef, Matrix.mulVec, dotProduct]
    have h1 : (B *ᵥ η) 1 = -((√2)⁻¹ * η 0) := by
      simp [hBdef, Matrix.mulVec, dotProduct]
    have hpos : 0 ≤ (√2)⁻¹ := by positivity
    refine le_antisymm ?_ ?_
    · unfold vmax
      refine Finset.sup'_le _ _ fun i _ => ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, h0]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hpos
      · simp only [Fin.mk_one, Fin.isValue, h1]
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hpos
    · rcases le_total 0 (η 0) with h | h
      · rw [abs_of_nonneg h, ← h0]; exact le_vmax _ 0
      · rw [abs_of_nonpos h, mul_neg, ← h1]; exact le_vmax _ 1
  have hE : ∫ η, vmax (B *ᵥ η) ∂gaussPi (Fin 1) = (√2)⁻¹ * √(2 / π) := by
    simp only [hvB]
    rw [integral_const_mul]
    congr 1
    exact (integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := 0)
      (f := fun x : ℝ => |x|) continuous_abs.measurable.aestronglyMeasurable).trans
      BernoulliProcess.integral_abs_gaussianReal
  have hval : (√2)⁻¹ * √(2 / π) = (√π)⁻¹ := by
    rw [Real.sqrt_div (by norm_num), div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.2 two_pos).ne', one_mul]
  rw [← hval, ← hE]
  exact hcmp

/-- **`E max_{i ≤ N} Zᵢ ≥ (π log 2)^{−1/2} (log N)^{1/2}`** for every `N ≥ 1` and i.i.d.
`Z₁, …, Z_N ~ N(0, 1)` (van der Vaart and Wellner (2023), proof of Proposition A.2.6, p. 607).
Here `N = n + 1`. -/
theorem sqrt_log_le_integral_vmax_gaussPi (n : ℕ) :
    √(log ((n : ℝ) + 1) / (π * log 2)) ≤ ∫ z, vmax z ∂gaussPi (Fin (n + 1)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp only [Nat.cast_zero, zero_add, Real.log_one, zero_div, Real.sqrt_zero]
      exact integral_vmax_nonneg
    · have : √(log ((1 : ℕ) + 1 : ℝ) / (π * log 2)) = (√π)⁻¹ := by
        have hl : log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        norm_num
        rw [show log 2 / (π * log 2) = 1 / π by field_simp, one_div, Real.sqrt_inv]
      rw [this]
      exact inv_sqrt_pi_le_integral_vmax_two
  · have h := cdf_sqrt_log_pow_le_half (N := n + 1) (by omega)
    push_cast at h
    exact le_integral_vmax_of_cdf_pow_le h

/-! ### Sudakov's inequality -/

/-- **Sudakov's inequality with the book's constant** (van der Vaart and Wellner (2023),
Proposition A.2.6, p. 607, first assertion, for `N = n + 1` points). Let `X = Aξ` be a centered
Gaussian vector whose `N` coordinates are `ε`-separated in the standard-deviation semimetric,
`E(Xᵢ − Xⱼ)² = ∑ₖ (Aᵢₖ − Aⱼₖ)² ≥ ε²` for `i ≠ j`. Then
`ε √(log N) ≤ √(2π log 2) E maxᵢ Xᵢ`. Applied to a maximal `ε`-separated subset of the index set
of a separable process this is the book's bound `ε √(log N(ε, T, σ)) ≤ √(2π log 2) E sup X`.
Non-vacuity: `sudakov_minoration_sharp_id`. -/
theorem sudakov_minoration_sharp {n : ℕ} {κ : Type*} [Fintype κ]
    (A : Matrix (Fin (n + 1)) κ ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → ε ^ 2 ≤ ∑ k, (A i k - A j k) ^ 2) :
    ε * √(log ((n : ℝ) + 1)) ≤ √(2 * π * log 2) * ∫ x, vmax (A *ᵥ x) ∂gaussPi κ := by
  have hred := sudakov_reduction A hε hsep
  have hZ := sqrt_log_le_integral_vmax_gaussPi n
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hpl : 0 < π * log 2 := by positivity
  have hlogN : 0 ≤ log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hspl : 0 < √(π * log 2) := Real.sqrt_pos.2 hpl
  have hsplit : √(2 * π * log 2) = √2 * √(π * log 2) := by
    rw [mul_assoc]; exact Real.sqrt_mul (by norm_num) _
  have hdiv : √(log ((n : ℝ) + 1) / (π * log 2)) = √(log ((n : ℝ) + 1)) / √(π * log 2) :=
    Real.sqrt_div hlogN _
  rw [hdiv] at hZ
  have h1 : ε / √2 * (√(log ((n : ℝ) + 1)) / √(π * log 2)) ≤
      ∫ x, vmax (A *ᵥ x) ∂gaussPi κ :=
    (mul_le_mul_of_nonneg_left hZ (by positivity)).trans hred
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 * π * log 2))
  have heq : √(2 * π * log 2) * (ε / √2 * (√(log ((n : ℝ) + 1)) / √(π * log 2))) =
      ε * √(log ((n : ℝ) + 1)) := by
    rw [hsplit]; field_simp
  linarith

/-- **Non-vacuity of `sudakov_minoration_sharp`**: for `X = ξ` itself (i.i.d. `N(0, 1)`
coordinates, `A = I`), the `N = n + 1` coordinates are `√2`-separated, and the conclusion is
`√2 √(log N) ≤ √(2π log 2) E maxᵢ Zᵢ`. -/
theorem sudakov_minoration_sharp_id (n : ℕ) :
    √2 * √(log ((n : ℝ) + 1)) ≤
      √(2 * π * log 2) * ∫ x, vmax ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
        ∂gaussPi (Fin (n + 1)) := by
  refine sudakov_minoration_sharp _ (Real.sqrt_nonneg 2) fun i j hij => ?_
  rw [Real.sq_sqrt (by norm_num)]
  have h : ∑ k, ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i k -
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j k) ^ 2 = 2 := by
    have hk : ∀ k, ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i k -
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j k) ^ 2 =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      intro k
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hki : k = i
      · subst hki
        simp [hij, Ne.symm hij]
      · by_cases hkj : k = j
        · subst hkj
          simp [hki, Ne.symm hki]
        · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num
  rw [h]

end SudakovSharp
end EmpiricalProcess
