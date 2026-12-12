/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators

/-!
# The bias–variance form (3.4.2) of the sieve rate theorem

van der Vaart and Wellner (2023), §3.4.1, display (3.4.2) (p. 431): applied with `δ̄ₙ = 0`,
Theorem 3.4.1 gives
`dₙ²(θ̂ₙ, θₙ,₀) = O*_P(δₙ² + M̄ₙ(θₙ,₀) − M̄ₙ(θₙ))` for `δₙ` solving `φₙ(δₙ) ≲ √n δₙ²`: the
"variance" term `δₙ²` from the modulus and the "square bias" term from the discrepancy between
the sieve point `θₙ` and the maximizer `θₙ,₀`.

## Main result

* `boundedOuterProb_sieve_rate_biasVariance`: (3.4.2), in the form
  `dₙ(θ̂ₙ, θₙ,₀) / (δₙ² + Dₙ)^{1/2} = O*_P(1)` for any bound `Dₙ ≥ 0` on the discrepancy.
* Non-vacuity: `sieve_rate_biasVariance_nonvacuous` (a biased sieve point in a toy model).

## Generality relative to the book

As for the library's Theorem 3.4.1 (`boundedOuterProb_sieve_rate`): random criteria and
discrepancies, non-measurable estimators, eventual hypotheses, a general normalizer `sₙ`, the
scaling bound `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` in place of the book's monotonicity of `φₙ(δ)/δ^α`, and any
`δ̄ₙ ≤ δₙ` (the book: `δ̄ₙ = 0`). The near-maximization is required only up to
`O*_P(δₙ² + Dₙ)`, weaker than the book's `O_P(δₙ²)`.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)

variable {Θ : Type*}

/-- **Display (3.4.2)** (p. 431): under the hypotheses of Theorem 3.4.1 at the "variance" rate
`δₙ` (the modulus for `δ > δₙ`, `φₙ(tδₙ) ≤ t^α φₙ(δₙ)`, `φₙ(δₙ) ≤ C sₙ δₙ²`), with the
discrepancy bounded by `M̄ₙ(θₙ,₀) − M̄ₙ(θₙ) ≤ Dₙ`, `Dₙ ≥ 0`, any `θ̂ₙ ∈ Sₙ` with
`Mₙ(θ̂ₙ) ≥ Mₙ(θₙ) − O*_P(δₙ² + Dₙ)` satisfies `dₙ(θ̂ₙ, θₙ,₀) = O*_P((δₙ² + Dₙ)^{1/2})`, that is,
`dₙ²(θ̂ₙ, θₙ,₀) = O*_P(δₙ² + Dₙ)`.

The proof applies Theorem 3.4.1 at the rate `(δₙ² + Dₙ)^{1/2}` with the modulus
`δ ↦ (δ/δₙ)^α φₙ(δₙ)`, which dominates `φₙ` above `δₙ` by the scaling bound and satisfies the
rate equation there because `α < 2` (the argument of p. 431). -/
theorem boundedOuterProb_sieve_rate_biasVariance {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (θh : ∀ n, Ω n → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (Mn Mbar d : ∀ n, Ω n → Θ → ℝ)
    (hd : ∀ n ω θ, 0 ≤ d n ω θ) (δbar δ s D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (φ : ℕ → ℝ → ℝ)
    {α C : ℝ} (hα : α < 2) (hC : 0 ≤ C) (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ S n, δbar n < d n ω θ →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -d n ω θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∀ ω, Mbar n ω (θ0 n) - Mbar n ω (θ1 n) ≤ D n)
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      ENNReal.ofReal (s n) * penLocSup (S n) (d n ω) (fun _ => 0) 0
        (fun θ => Mn n ω θ - Mbar n ω θ) (θ0 n) δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω =>
      max 0 ((Mn n ω (θ1 n) - Mn n ω (θh n ω)) / (δ n ^ 2 + D n))) :
    BoundedOuterProb μ fun n ω => d n ω (θh n ω) / Real.sqrt (δ n ^ 2 + D n) := by
  set δn : ℕ → ℝ := fun n => Real.sqrt (δ n ^ 2 + D n) with hδn
  have hδle : ∀ n, 0 < δ n → δ n ≤ δn n := fun n h => by
    rw [hδn]; exact Real.le_sqrt_of_sq_le (by linarith [hD n])
  have hsq : ∀ n, δn n ^ 2 = δ n ^ 2 + D n := fun n =>
    Real.sq_sqrt (by nlinarith [hD n, sq_nonneg (δ n)])
  refine boundedOuterProb_sieve_rate μ S θ0 θ1 θh hθh Mn Mbar d hd δbar δn s
    (fun n x => (x / δ n) ^ α * φ n (δ n)) hα hC h1 ?_ hs ?_ hdrift ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hδ] with n hn
    exact lt_of_lt_of_le hn (hδle n hn)
  · filter_upwards [hδ, hδbar] with n hn hb
    exact hb.trans (hδle n hn)
  · filter_upwards [hdisc] with n hn ω
    rw [hsq]; linarith [hn ω, sq_nonneg (δ n)]
  · filter_upwards [hmod, hφ, hδ] with n hm hp hdn δ' hδ'
    have hlt : δ n < δ' := lt_of_le_of_lt (hδle n hdn) hδ'
    refine (hm δ' hlt).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := hp (δ' / δ n) ((one_lt_div hdn).2 hlt)
    rwa [div_mul_cancel₀ δ' hdn.ne'] at h
  · filter_upwards [hδ] with n hn t ht
    have ht0 : 0 ≤ t := by linarith
    have hq : 0 ≤ δn n / δ n := div_nonneg (Real.sqrt_nonneg _) hn.le
    rw [mul_div_assoc, Real.mul_rpow ht0 hq, mul_assoc]
  · filter_upwards [hrate, hδ, hs] with n hr hdn hsn
    have hr1 : 1 ≤ δn n / δ n := (one_le_div hdn).2 (hδle n hdn)
    have hpow : (δn n / δ n) ^ α ≤ (δn n / δ n) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 hα.le
    rw [Real.rpow_two] at hpow
    have hp0 : 0 ≤ (δn n / δ n) ^ α := Real.rpow_nonneg (by linarith) _
    have hsq' : (δn n / δ n) ^ 2 * δ n ^ 2 = δn n ^ 2 := by
      field_simp
    calc (δn n / δ n) ^ α * φ n (δ n) ≤ (δn n / δ n) ^ α * (C * s n * δ n ^ 2) :=
          mul_le_mul_of_nonneg_left hr hp0
      _ ≤ (δn n / δ n) ^ 2 * (C * s n * δ n ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = C * s n * δn n ^ 2 := by rw [← hsq']; ring
  · refine hnear.of_abs_le_mul zero_le_one fun n ω => ?_
    rw [one_mul, hsq]


/-- **Non-vacuity of (3.4.2)** (`boundedOuterProb_sieve_rate_biasVariance`): the toy model of
`sieve_rate_nonvacuous`, `Mₙ(θ) = −θ² + 2θZ/√n`, `M̄ₙ(θ) = −θ²`, `|Z| ≤ 1`, `θₙ,₀ = 0`, compared
restricted to the one-point sieve `Sₙ = {b}` (discrepancy `Dₙ = b²`), so that the sieved
maximizer is `θ̂ₙ = θₙ = b`; `δₙ = 1/√n`, `φₙ(δ) = 2δ`. The conclusion is
`|b| = O*_P((1/n + b²)^{1/2})`: the rate is driven by the bias term `b²`. -/
theorem sieve_rate_biasVariance_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1) (b : ℝ) :
    BoundedOuterProb (fun _ => Pr) fun n (_ : Ω) =>
      |b| / Real.sqrt ((1 / Real.sqrt n) ^ 2 + b ^ 2) := by
  refine boundedOuterProb_sieve_rate_biasVariance (fun _ => Pr) (fun _ => ({b} : Set ℝ))
    (fun _ => 0) (fun _ => b) (fun _ _ => b) (fun _ _ => mem_singleton _)
    (fun n ω θ => -θ ^ 2 + 2 * θ * (Z ω / Real.sqrt n)) (fun _ _ θ => -θ ^ 2)
    (fun _ _ θ => |θ|) (fun _ _ _ => abs_nonneg _) (fun _ => 0) (fun n => 1 / Real.sqrt n)
    (fun n => Real.sqrt n) (fun _ => b ^ 2) (fun _ => sq_nonneg b) (fun _ δ' => 2 * δ')
    (α := 1) (C := 2) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => mem_singleton _)
    ?_ ?_ ?_ (Eventually.of_forall fun n ω θ _ _ => by simp [sq_abs])
    (Eventually.of_forall fun n ω => by simp) ?_
    (Eventually.of_forall fun n t _ => by rw [Real.rpow_one]; ring_nf; rfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    unfold penLocSup
    rw [ENNReal.mul_iSup]
    refine iSup_le fun θ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hθ => ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
      ← abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), toy_increment hn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_two]
    have := hZ ω
    have h2 := hθ.2.1
    nlinarith [abs_nonneg θ, abs_nonneg (Z ω)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_assoc, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    simp

end EmpiricalProcess.SievedMEstimators
