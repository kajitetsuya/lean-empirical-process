/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKEmpiricalBootstrapCoupling

/-!
# Rates for the multiplier and empirical bootstrap couplings of suprema

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: the complexity `Kₙ` (p. 3636), Theorems 2.2 and
  2.3 with the rates `δₙ⁽²⁾`, `δₙ⁽³⁾` (p. 3637), Step 4 of the proofs of Theorems 2.2 and 2.3
  (pp. 3643 and 3646).

## Main results

For a countable class `f : T → S → ℝ` with `|f_t| ≤ b`, VC type with the constant envelope `b`
and constants `(A, v)`, and a net `τ : Fin p → T` of `L₂(μ)` radius `b n^{-1/2}`, write
`L = rateComplexity p n A v`
`  = 2 max(1, log p) + log 2 + (2v + 2) log n + log (1 + A^v) + log (1 + (2A)^{2v})`
`    + log (1 + (4A)^{2v}) + 8v`.
For `A ≥ e` and `v ≥ 1`, `L ≤ C (log p + v log (A n))`, so `L` is of the order of the
complexity `Kₙ = log N + v (log n ∨ log (Ab/σ))` of [CCK16] with `σ = b` (the net of [CCK16] has
`log N ≲ Kₙ`).

1. `vcModulusDeviation_le_rate`: the Bousquet deviation level of the modulus class is at most
   `devConst (δ₀ √L + L/√n)`.
2. `exists_multiplierSup_coupled_rate` ([CCK16], Theorem 2.2, bounded classes, with the rate):
   if `etaConst · L ≤ n` and `γ > 0`, there is `W`, independent of the data, with the law of
   `Z̃ = sup_t (c t + G t)` and
   `P(|Zᵉ − W| > 2ε + r₂ + multRateConst · (b L/√n + b √(L √(L/n)/γ))) ≤ γ + 4/n + ρ₂`.
3. `exists_efronSup_coupled_rate` ([CCK16], Theorem 2.3, bounded classes, with the rate): if
   `etaConst · L ≤ n` and `γ > 0`, there is `W` as above with
   `P(|Z* − W| > 4ε + r₂ + efronRateConst · efronRate b L γ n) ≤ 3γ + 7/n + ρ₂`, where
   `efronRate b L γ n = b L/√n + b √(L √(L/n)/γ) + b (L²/(γ √n))^{1/3} + b (L⁵/(γ n))^{1/4}`.

The constants `devConst`, `etaConst`, `deltaConst`, `multRateConst`, `efronRateConst` are
universal: explicit expressions in the library's constants `rademacherConst` (Theorem 2.14.2 of
van der Vaart and Wellner 2023), `subGaussianConst` (Dudley's bound), `gaussCompConst`
(Gaussian comparison, [CCK16] Theorem 3.2) and `steinConst` ([CCK16] Theorem 3.1), whose values
are not computed.

## Relation to [CCK16]

With `q = ∞` and `σ = b`, the rate of Theorem 2.2 is
`δₙ⁽²⁾ = b Kₙ/(γ n^{1/2}) + b Kₙ^{3/4}/(γ n^{1/4})`, with probability `C (γ + n^{-1})`.
Item 2 gives the error `b L/√n + b L^{3/4}/(γ^{1/2} n^{1/4})` with probability `γ + 4/n + ρ₂`:
the same powers of `L` and `n` and a smaller power of `1/γ` (the bounded class gives exponential
tails for the data events, so `γ` enters only through the comparison level `δ`). The term
`ρ₂` is the probability that the Gaussian modulus along the net exceeds `r₂` (Step 1 of the
proof of Theorem 2.2, which bounds it by `2n^{-1}` with `r₂ ≍ σ √(Kₙ/n)`);
here `r₂`, `ρ₂` and the net are inputs.

With `q = ∞` and `σ = b`, the rate of Theorem 2.3 is
`δₙ⁽³⁾ = b Kₙ/(γ n^{1/2}) + b Kₙ^{2/3}/(γ^{1/3} n^{1/6}) + b Kₙ^{3/4}/(γ n^{1/4})`.
For `γ ≤ 1` and `L ≲ Kₙ`, the first three terms of item 3, `b L/√n`,
`b L^{3/4}/(γ^{1/2} n^{1/4})` and `b L^{2/3}/(γ^{1/3} n^{1/6})`, are at most the three terms of
`δₙ⁽³⁾` up to the constant; there is an additional term `b L^{5/4}/(γ^{1/4} n^{1/4})`, at
most the third one when `γ L⁷ ≤ n`. It comes from the truncated fourth moment of the Gaussian
maximum in the library's form of Theorem 3.1 (`CCKStein`), where [CCK16] use the exponential
tail of the Gaussian maximum and Lemma 6.6. Because of this term, the bound of item 3 tends
to `0` only if `L⁵ ≪ γ n`, whereas the slowest term of `δₙ⁽³⁾`, `b Kₙ^{2/3}/(γ^{1/3} n^{1/6})`,
needs only `Kₙ⁴ ≪ γ² n`.
The condition `etaConst · L ≤ n` is the analogue of `Kₙ ≤ n` (Theorem 2.2); Theorem 2.3
assumes `Kₙ³ ≤ n`, which is not needed here.

## Deviations

* Bounded classes `|f_t| ≤ b` (in [CCK16], envelopes in `L^q`, `q ≥ 4`; the `L^q` versions,
  which rely on [CCK16] Lemmas 6.1–6.5, are not formalized here).
* The net of `L₂(μ)` radius `b n^{-1/2}`, the Gaussian process `G` with the law of the net and
  the modulus bound `(r₂, ρ₂)` are inputs.
* The complexity `L` uses the size `p` of the given net in place of `log N_B(ε)` and the
  covering numbers of the class at scale `σ n^{-1/2}`.
* Only `σ = b` is covered: the rates are stated in terms of the envelope bound `b`, and no
  variance-sensitive rate is given (the rates of [CCK16] depend on `σ ≤ b` through
  `sup_f P|f|^k ≤ σ² b^{k−2}` and `Kₙ`). Theorem 2.2 with envelopes in `L^q` and its
  variance-sensitive rate is in `EmpiricalProcess.Literature.CCKEnvelopeRates`.
-/

namespace EmpiricalProcess
namespace CCKBootstrapRates

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKBootstrap
  CCKBootstrapModulus StrassenCoupling CCKConditionalStrassen CCKMultiplierCoupling
  CCKDataEvents CCKStein CCKEmpiricalBootstrapCoupling
open scoped ENNReal NNReal Matrix unitInterval

/-! ### The complexity parameter and the constants -/

section Constants

/-- The complexity parameter
`L = 2 max(1, log p) + log 2 + (2v + 2) log n + log (1 + A^v) + log (1 + (2A)^{2v})`
`  + log (1 + (4A)^{2v}) + 8v`, of the order of `Kₙ` of [CCK16], p. 3636, with `σ = b`
(for `A ≥ e`, `v ≥ 1`), with `p` the size of the net. -/
noncomputable def rateComplexity (p n : ℕ) (A v : ℝ) : ℝ :=
  2 * max 1 (Real.log p) + Real.log 2 + (2 * v + 2) * Real.log n + Real.log (1 + A ^ v)
    + Real.log (1 + (2 * A) ^ (2 * v)) + Real.log (1 + (4 * A) ^ (2 * v)) + 8 * v

/-- The constant `1/2 + 3K` bounding `Φ(δ)/(δ √L)`, `K = rademacherConst`. -/
noncomputable def phiConst : ℝ := 1 / 2 + 3 * (rademacherConst : ℝ)

/-- The constant `4a + 128a²` (`a = phiConst`) of the bound on `vcModulusBound`. -/
noncomputable def boundConst : ℝ := 4 * phiConst + 128 * phiConst ^ 2

/-- The constant `9 (4a + 128a²) + 2` of `vcModulusDeviation_le_rate`. -/
noncomputable def devConst : ℝ := 9 * boundConst + 2

/-- The constant `1 + 8 devConst` of the net-radius level `η = b √(etaConst L/n)`. -/
noncomputable def etaConst : ℝ := 1 + 8 * devConst

/-- The constant `5 C + 1` (`C = gaussCompConst`) of the comparison level
`δ = b √(deltaConst L √(L/n)/γ)`. -/
noncomputable def deltaConst : ℝ := 5 * gaussCompConst + 1

lemma phiConst_pos : 0 < phiConst := by
  unfold phiConst
  have : (0 : ℝ) ≤ rademacherConst := NNReal.coe_nonneg _
  linarith

lemma boundConst_nonneg : 0 ≤ boundConst := by
  unfold boundConst
  have := phiConst_pos
  positivity

lemma devConst_nonneg : 0 ≤ devConst := by
  unfold devConst
  have := boundConst_nonneg
  linarith

lemma one_le_etaConst : 1 ≤ etaConst := by
  unfold etaConst
  have := devConst_nonneg
  linarith

lemma one_le_deltaConst : 1 ≤ deltaConst := by
  unfold deltaConst
  have := gaussCompConst_nonneg
  linarith

variable {p n : ℕ} {A v : ℝ}

/-- The pieces of `rateComplexity` are nonnegative. -/
lemma rateComplexity_parts (hA : 0 ≤ A) :
    0 ≤ Real.log 2 ∧ 0 ≤ Real.log n ∧ 0 ≤ Real.log (1 + A ^ v) ∧
      0 ≤ Real.log (1 + (2 * A) ^ (2 * v)) ∧ 0 ≤ Real.log (1 + (4 * A) ^ (2 * v)) ∧
      1 ≤ max 1 (Real.log p) ∧ Real.log p ≤ max 1 (Real.log p) ∧ 0 ≤ Real.log p := by
  have h1 : ∀ X : ℝ, 0 ≤ X → 0 ≤ Real.log (1 + X) := fun X hX =>
    Real.log_nonneg (by linarith)
  exact ⟨Real.log_nonneg one_le_two, Real.log_natCast_nonneg n,
    h1 _ (Real.rpow_nonneg hA _), h1 _ (Real.rpow_nonneg (by positivity) _),
    h1 _ (Real.rpow_nonneg (by positivity) _), le_max_left _ _, le_max_right _ _,
    Real.log_natCast_nonneg p⟩

lemma two_le_rateComplexity (hA : 0 ≤ A) (hv : 0 ≤ v) : 2 ≤ rateComplexity p n A v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := rateComplexity_parts (p := p) (n := n) (v := v) hA
  unfold rateComplexity
  have : 0 ≤ (2 * v + 2) * Real.log n := by positivity
  have : 0 ≤ 8 * v := by positivity
  nlinarith

lemma one_le_rateComplexity (hA : 0 ≤ A) (hv : 0 ≤ v) : 1 ≤ rateComplexity p n A v :=
  le_trans one_le_two (two_le_rateComplexity hA hv)

end Constants

/-! ### The Bousquet deviation level of the modulus class -/

section Deviation

/-- **The deviation level of the modulus class at the rate scale**: with `L ≥ 1` dominating
`log (1 + (2A')^{2v})`, `2v log (1/δ₀)`, `8v` and `s ≥ 0`,
`vcModulusDeviation A' v δ₀ 1 n s ≤ devConst (δ₀ √L + L/√n)`
(`vcModulusDeviation` is the level `B + √(2 s w) + 2s/(3√n)` of Bousquet's inequality for the
modulus class of a VC-type class with constants `(A', v)`, `CCKConcentration`). This is the
computation behind the bounds `E ‖𝔾ₙ‖_{𝓕·𝓕} ≲ bσKₙ^{1/2} + b²Kₙ n^{-1/2+2/q}` used in [CCK16],
proof of Theorem 2.2, (17), p. 3642, for bounded classes. -/
theorem vcModulusDeviation_le_rate {A' v δ₀ s L : ℝ} {n : ℕ} (hn : 0 < n) (hv : 0 ≤ v)
    (hδ₀ : 0 < δ₀) (hL1 : 1 ≤ L) (hsL : s ≤ L)
    (hA'L : Real.log (1 + (2 * A') ^ (2 * v)) ≤ L) (hδL : 2 * v * Real.log (1 / δ₀) ≤ L)
    (hvL : 8 * v ≤ L) :
    vcModulusDeviation A' v δ₀ 1 n s ≤ devConst * (δ₀ * √L + L / √(n : ℝ)) := by
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsL1 : 1 ≤ √L := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hL1
  have hL0 : 0 ≤ L := by linarith
  set a := phiConst with ha
  have ha0 : 0 < a := phiConst_pos
  set R : ℝ := (rademacherConst : ℝ) with hR
  have hR0 : 0 ≤ R := NNReal.coe_nonneg _
  set X := δ₀ * √L + L / √(n : ℝ) with hX
  have hX1 : δ₀ * √L ≤ X := by
    have : 0 ≤ L / √(n : ℝ) := by positivity
    linarith
  have hX2 : L / √(n : ℝ) ≤ X := by
    have : 0 ≤ δ₀ * √L := by positivity
    linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hX2
  -- the entropy bound
  have hE : vcEntropyBound (2 * A') (2 * v) δ₀ ≤ 3 * δ₀ * √L := by
    unfold vcEntropyBound
    have e1 : √(Real.log (1 + (2 * A') ^ (2 * v))) ≤ √L := Real.sqrt_le_sqrt hA'L
    have e2 : √(2 * v * Real.log (1 / δ₀)) ≤ √L := Real.sqrt_le_sqrt hδL
    have e3 : 2 * √(2 * v) ≤ √L := by
      rw [Real.le_sqrt (by positivity) hL0, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith
  have hΦ : vcModulusPhi A' v δ₀ ≤ a * δ₀ * √L := by
    unfold vcModulusPhi
    rw [ha, phiConst]
    have h1 : δ₀ / 2 ≤ δ₀ * √L / 2 := by nlinarith
    have h2 : (rademacherConst : ℝ) * vcEntropyBound (2 * A') (2 * v) δ₀ ≤
        R * (3 * δ₀ * √L) := mul_le_mul_of_nonneg_left hE hR0
    rw [← hR]
    nlinarith
  have hΦ0 : 0 ≤ vcModulusPhi A' v δ₀ := vcModulusPhi_nonneg A' v hδ₀.le
  set Φ := vcModulusPhi A' v δ₀ with hΦdef
  -- the bound `B`
  have hBeq : vcModulusBound A' v δ₀ 1 n = 4 * Φ + 128 * Φ ^ 2 / (δ₀ ^ 2 * √(n : ℝ)) := by
    unfold vcModulusBound
    rw [← hΦdef]
    field_simp
    ring
  have hΦ2 : Φ ^ 2 ≤ a ^ 2 * δ₀ ^ 2 * L := by
    have : Φ ^ 2 ≤ (a * δ₀ * √L) ^ 2 := pow_le_pow_left₀ hΦ0 hΦ 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hL0] at this
  have hB : vcModulusBound A' v δ₀ 1 n ≤ boundConst * X := by
    rw [hBeq]
    have h1 : 128 * Φ ^ 2 / (δ₀ ^ 2 * √(n : ℝ)) ≤ 128 * a ^ 2 * (L / √(n : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have : 128 * a ^ 2 * (L / √(n : ℝ)) * (δ₀ ^ 2 * √(n : ℝ)) = 128 * (a ^ 2 * δ₀ ^ 2 * L) := by
        field_simp
      rw [this]
      linarith
    have h2 : 4 * Φ ≤ 4 * a * (δ₀ * √L) := by nlinarith
    have h3 : 4 * a * (δ₀ * √L) ≤ 4 * a * X := mul_le_mul_of_nonneg_left hX1 (by positivity)
    have h4 : 128 * a ^ 2 * (L / √(n : ℝ)) ≤ 128 * a ^ 2 * X :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    rw [boundConst, ← ha]
    nlinarith
  have hB0 : 0 ≤ vcModulusBound A' v δ₀ 1 n := vcModulusBound_nonneg A' v hδ₀.le zero_le_one n
  set Bd := vcModulusBound A' v δ₀ 1 n with hBd
  set cB := boundConst with hcB
  have hcB0 : 0 ≤ cB := boundConst_nonneg
  -- the variance proxy
  have hw : vcModulusVarProxy A' v δ₀ 1 n ≤ δ₀ ^ 2 / 4 + 4 * cB * (X / √(n : ℝ)) := by
    unfold vcModulusVarProxy
    rw [← hBd]
    have : 2 * 2 * (√(n : ℝ))⁻¹ * Bd ≤ 4 * cB * (X / √(n : ℝ)) := by
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * (√(n : ℝ))⁻¹)
      nlinarith
    nlinarith
  have hw0 : 0 ≤ vcModulusVarProxy A' v δ₀ 1 n := by
    unfold vcModulusVarProxy; rw [← hBd]; positivity
  have hLX : L * (X / √(n : ℝ)) ≤ X ^ 2 := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, sq]
    exact mul_le_mul_of_nonneg_left hX2 hX0
  have hLd : L * δ₀ ^ 2 ≤ X ^ 2 := by
    have : (δ₀ * √L) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX1 2
    rwa [mul_pow, Real.sq_sqrt hL0, mul_comm] at this
  have hsw : 2 * s * vcModulusVarProxy A' v δ₀ 1 n ≤ ((1 + 8 * cB) * X) ^ 2 := by
    have h1 : 2 * s * vcModulusVarProxy A' v δ₀ 1 n ≤
        2 * L * (δ₀ ^ 2 / 4 + 4 * cB * (X / √(n : ℝ))) := by
      have : 2 * s ≤ 2 * L := by linarith
      exact mul_le_mul this hw hw0 (by linarith)
    have h2 : 2 * L * (δ₀ ^ 2 / 4 + 4 * cB * (X / √(n : ℝ))) ≤ (1 / 2 + 8 * cB) * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hLX (by positivity : (0 : ℝ) ≤ 8 * cB)
      have e : 2 * L * (δ₀ ^ 2 / 4 + 4 * cB * (X / √(n : ℝ)))
          = L * δ₀ ^ 2 / 2 + 8 * cB * (L * (X / √(n : ℝ))) := by ring
      have e' : (1 / 2 + 8 * cB) * X ^ 2 = X ^ 2 / 2 + 8 * cB * X ^ 2 := by ring
      rw [e, e']
      linarith
    have h3 : (1 / 2 + 8 * cB) * X ^ 2 ≤ ((1 + 8 * cB) * X) ^ 2 := by
      rw [mul_pow]
      have : 1 / 2 + 8 * cB ≤ (1 + 8 * cB) ^ 2 := by
        have : 0 ≤ (8 * cB) ^ 2 := sq_nonneg _
        have e : (1 + 8 * cB) ^ 2 = 1 + 2 * (8 * cB) + (8 * cB) ^ 2 := by ring
        rw [e]; linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  have hsq : √(2 * s * vcModulusVarProxy A' v δ₀ 1 n) ≤ (1 + 8 * cB) * X := by
    calc √(2 * s * vcModulusVarProxy A' v δ₀ 1 n) ≤ √(((1 + 8 * cB) * X) ^ 2) :=
          Real.sqrt_le_sqrt hsw
      _ = (1 + 8 * cB) * X := Real.sqrt_sq (by positivity)
  have hlin : 2 * s / (3 * √(n : ℝ)) ≤ X := by
    refine le_trans ?_ hX2
    rw [div_le_div_iff₀ (by positivity) hsqn]
    have : 2 * s ≤ 3 * L := by linarith
    have := mul_le_mul_of_nonneg_right this hsqn.le
    linarith
  unfold vcModulusDeviation
  rw [← hBd, devConst, ← hcB]
  have e : (9 * cB + 2) * X = cB * X + (1 + 8 * cB) * X + X := by ring
  rw [e]
  linarith

end Deviation

/-! ### Parameter choices -/

section Params

variable {p n : ℕ} {A v : ℝ}

/-- `exp (−log y) = y⁻¹` for `y > 0`. -/
lemma exp_neg_log_eq_inv {y : ℝ} (hy : 0 < y) : Real.exp (-Real.log y) = y⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hy]

/-- `√L ≤ L` for `L ≥ 1` (a local copy of `EmpiricalProcess.sqrt_le_self_of_one_le`, which
lives in a module this file does not import). -/
lemma sqrt_le_self_rate {L : ℝ} (hL : 1 ≤ L) : √L ≤ L := by
  have h1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h2 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- The pieces of `rateComplexity` used in the parameter choices. -/
lemma rateComplexity_bounds (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) :
    Real.log n ≤ rateComplexity p n A v ∧ 2 * Real.log n ≤ rateComplexity p n A v ∧
      v * Real.log n ≤ rateComplexity p n A v ∧
      Real.log (1 + A ^ v) ≤ rateComplexity p n A v ∧
      Real.log (1 + (2 * A) ^ (2 * v)) ≤ rateComplexity p n A v ∧
      Real.log (1 + (4 * A) ^ (2 * v)) ≤ rateComplexity p n A v ∧
      8 * v ≤ rateComplexity p n A v ∧ max 1 (Real.log p) ≤ rateComplexity p n A v ∧
      Real.log (2 * (p : ℝ) ^ 2 * n) ≤ rateComplexity p n A v ∧
      Real.log (2 * (p : ℝ) * n) ≤ rateComplexity p n A v := by
  obtain ⟨l2, lnn, l3, l4, l5, l6, l7, lp⟩ := rateComplexity_parts (p := p) (n := n) (v := v) hA
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvl : 0 ≤ v * Real.log n := mul_nonneg hv lnn
  have e : (2 * v + 2) * Real.log n = 2 * (v * Real.log n) + 2 * Real.log n := by ring
  have h8 : 0 ≤ 8 * v := by positivity
  have hL : rateComplexity p n A v = 2 * max 1 (Real.log p) + Real.log 2
      + (2 * (v * Real.log n) + 2 * Real.log n) + Real.log (1 + A ^ v)
      + Real.log (1 + (2 * A) ^ (2 * v)) + Real.log (1 + (4 * A) ^ (2 * v)) + 8 * v := by
    unfold rateComplexity; rw [e]
  have hlog1 : Real.log (2 * (p : ℝ) ^ 2 * n) = Real.log 2 + 2 * Real.log p + Real.log n := by
    rw [Real.log_mul (by positivity) hn'.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; ring
  have hlog2 : Real.log (2 * (p : ℝ) * n) = Real.log 2 + Real.log p + Real.log n := by
    rw [Real.log_mul (by positivity) hn'.ne', Real.log_mul (by norm_num) hp'.ne']
  rw [hlog1, hlog2, hL]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **The net-radius level at the rate scale**: for the net radius `b n^{-1/2}` and
`η = b √(etaConst L/n)`, the condition of
`CCKDataEvents.exists_multiplierSup_coupled_of_isVCType` holds with `s = log n`. -/
lemma netRadius_condition_rate (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) {b : ℝ} :
    b ^ 2 * (((√(n : ℝ))⁻¹) ^ 2 + 4 * (√(n : ℝ))⁻¹ *
        vcModulusDeviation (2 * A) v (√(n : ℝ))⁻¹ 1 n (Real.log n))
      ≤ (b * √(etaConst * rateComplexity p n A v / n)) ^ 2 := by
  set L := rateComplexity p n A v with hLdef
  obtain ⟨b1, -, b3, -, -, b6, b7, -, -, -⟩ := rateComplexity_bounds hA hv hp hn
  have hL1 : 1 ≤ L := one_le_rateComplexity hA hv
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have he1 : 1 ≤ etaConst := one_le_etaConst
  have hd0 : 0 ≤ devConst := devConst_nonneg
  have hdev := vcModulusDeviation_le_rate (A' := 2 * A) (s := Real.log n) (L := L) hn hv
    (inv_pos.2 hsqn) hL1 b1
    (by rw [show 2 * (2 * A) = 4 * A by ring]; exact b6)
    (by
      rw [one_div, inv_inv, Real.log_sqrt hn'.le]
      linarith)
    b7
  have hsL : √L ≤ L := sqrt_le_self_rate hL1
  have h1 : (√(n : ℝ))⁻¹ * √L + L / √(n : ℝ) ≤ 2 * L / √(n : ℝ) := by
    rw [inv_mul_eq_div]
    have : √L / √(n : ℝ) ≤ L / √(n : ℝ) := div_le_div_of_nonneg_right hsL hsqn.le
    have e : 2 * L / √(n : ℝ) = L / √(n : ℝ) + L / √(n : ℝ) := by ring
    linarith
  have hdev' : vcModulusDeviation (2 * A) v (√(n : ℝ))⁻¹ 1 n (Real.log n) ≤
      devConst * (2 * L / √(n : ℝ)) :=
    hdev.trans (mul_le_mul_of_nonneg_left h1 hd0)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
  have e1 : ((√(n : ℝ))⁻¹) ^ 2 = 1 / n := by
    rw [inv_pow, Real.sq_sqrt hn'.le, one_div]
  have e2 : 4 * (√(n : ℝ))⁻¹ * (devConst * (2 * L / √(n : ℝ))) = 8 * devConst * L / n := by
    have : 4 * (√(n : ℝ))⁻¹ * (devConst * (2 * L / √(n : ℝ)))
        = 8 * devConst * L / (√(n : ℝ) * √(n : ℝ)) := by field_simp; ring
    rw [this, hss]
  have h4 : 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v (√(n : ℝ))⁻¹ 1 n (Real.log n) ≤
      8 * devConst * L / n := by
    rw [← e2]
    exact mul_le_mul_of_nonneg_left hdev' (by positivity)
  rw [e1]
  have : 1 / (n : ℝ) + 8 * devConst * L / n ≤ etaConst * L / n := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [etaConst]
    nlinarith
  linarith

/-- The level `η = b √(etaConst L/n)` satisfies `0 < η ≤ b` when `etaConst L ≤ n`. -/
lemma eta_rate_mem (hA : 0 ≤ A) (hv : 0 ≤ v) (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (hnL : etaConst * rateComplexity p n A v ≤ n) :
    0 < b * √(etaConst * rateComplexity p n A v / n) ∧
      b * √(etaConst * rateComplexity p n A v / n) ≤ b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA hv
  have he1 : 1 ≤ etaConst := one_le_etaConst
  refine ⟨mul_pos hb (Real.sqrt_pos.2 (by positivity)), ?_⟩
  have : √(etaConst * rateComplexity p n A v / n) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hn').2 hnL)
  nlinarith

/-- **The multiplier modulus level at the rate scale**: with `η = b √(etaConst L/n)` and
`x = η √(2 log n)`, `K₀ η (√(log (1 + A^v)) + √(v log (b/η)) + 2√v) + x`
`≤ (3 K₀ + 1) √etaConst · b L/√n` for every `K₀ ≥ 0`. -/
lemma multiplierModulus_le_rate (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) {b : ℝ}
    (hb : 0 < b) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    K₀ * (b * √(etaConst * rateComplexity p n A v / n) *
        (√(Real.log (1 + A ^ v)) +
          √(v * Real.log (b / (b * √(etaConst * rateComplexity p n A v / n))))
          + 2 * √v))
      + b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n)
      ≤ (3 * K₀ + 1) * √etaConst * (b * rateComplexity p n A v / √(n : ℝ)) := by
  set L := rateComplexity p n A v with hLdef
  obtain ⟨-, b2, b3, b4, -, -, b7, -, -, -⟩ := rateComplexity_bounds hA hv hp hn
  have hL1 : 1 ≤ L := one_le_rateComplexity hA hv
  have hL0 : 0 ≤ L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have he1 : 1 ≤ etaConst := one_le_etaConst
  set e := etaConst with he
  set r := √(e * L / n) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  -- the logarithm `log (b/η) ≤ log n / 2`
  have hlog : v * Real.log (b / (b * r)) ≤ L := by
    rw [div_mul_cancel_left₀ hb.ne', Real.log_inv]
    have hr1 : 1 / √(n : ℝ) ≤ r := by
      rw [hr, div_le_iff₀ hsqn, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have : -Real.log r ≤ Real.log n / 2 := by
      have := Real.log_le_log (by positivity) hr1
      rw [one_div, Real.log_inv, Real.log_sqrt hn'.le] at this
      linarith
    have : v * -Real.log r ≤ v * (Real.log n / 2) := mul_le_mul_of_nonneg_left this hv
    nlinarith
  have s1 : √(Real.log (1 + A ^ v)) ≤ √L := Real.sqrt_le_sqrt b4
  have s2 : √(v * Real.log (b / (b * r))) ≤ √L := Real.sqrt_le_sqrt hlog
  have s3 : 2 * √v ≤ √L := by
    rw [Real.le_sqrt (by positivity) hL0, mul_pow, Real.sq_sqrt hv]
    linarith
  have s4 : √(2 * Real.log n) ≤ √L := Real.sqrt_le_sqrt b2
  have hbr : 0 ≤ b * r := by positivity
  have hkey : b * r * √L = √e * (b * L / √(n : ℝ)) := by
    rw [hr, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    field_simp
    exact Real.sq_sqrt hL0
  have hsum : √(Real.log (1 + A ^ v)) + √(v * Real.log (b / (b * r))) + 2 * √v ≤ 3 * √L := by
    linarith
  have t1 : K₀ * (b * r * (√(Real.log (1 + A ^ v)) + √(v * Real.log (b / (b * r)))
      + 2 * √v)) ≤ K₀ * (b * r * (3 * √L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hbr) hK₀
  have t2 : b * r * √(2 * Real.log n) ≤ b * r * √L := mul_le_mul_of_nonneg_left s4 hbr
  have e3 : K₀ * (b * r * (3 * √L)) + b * r * √L = (3 * K₀ + 1) * (b * r * √L) := by ring
  rw [hkey] at e3
  have e4 : (3 * K₀ + 1) * (√e * (b * L / √(n : ℝ)))
      = (3 * K₀ + 1) * √e * (b * L / √(n : ℝ)) := by ring
  linarith

/-- **The Gaussian comparison term at the rate scale**: with
`u₁ = b² √(2 log (2p²n)/n)`, `u₂ = b √(2 log (2pn)/n)` and
`δ = b √(deltaConst L √(L/n)/γ)`, `C ℓ (u₁ + 2b u₂)/δ² ≤ γ` (`C = gaussCompConst`). -/
lemma comparison_term_le_rate (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) {b : ℝ}
    (hb : 0 < b) {γ : ℝ} (hγ : 0 < γ) :
    gaussCompConst * max 1 (Real.log p) *
        (b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n)
          + 2 * b * (b * √(2 * Real.log (2 * (p : ℝ) * n) / n)))
        / (b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ)) ^ 2
      ≤ γ := by
  set L := rateComplexity p n A v with hLdef
  obtain ⟨-, -, -, -, -, -, -, b8, b9, b10⟩ := rateComplexity_bounds hA hv hp hn
  have hL1 : 1 ≤ L := one_le_rateComplexity hA hv
  have hL0 : 0 ≤ L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : 0 ≤ gaussCompConst := gaussCompConst_nonneg
  have hd1 : 1 ≤ deltaConst := one_le_deltaConst
  set q := √(L / n) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hsq2 : √2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hu : ∀ y : ℝ, y ≤ L → √(2 * y / n) ≤ √2 * q := by
    intro y hy
    rw [hq, ← Real.sqrt_mul (by norm_num), ← mul_div_assoc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn'.le)
  have hu1 := hu _ b9
  have hu2 := hu _ b10
  have hnum : b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n)
      + 2 * b * (b * √(2 * Real.log (2 * (p : ℝ) * n) / n)) ≤ 5 * b ^ 2 * q := by
    have h1 := mul_le_mul_of_nonneg_left hu1 (sq_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 2 * b * b)
    have h3 : 3 * √2 * (b ^ 2 * q) ≤ 5 * (b ^ 2 * q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hδ2 : (b * √(deltaConst * L * q / γ)) ^ 2 = b ^ 2 * (deltaConst * L * q) / γ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hδ2, div_le_iff₀ (by positivity)]
  have hnum0 : 0 ≤ b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n)
      + 2 * b * (b * √(2 * Real.log (2 * (p : ℝ) * n) / n)) := by positivity
  have hm : gaussCompConst * max 1 (Real.log p) ≤ gaussCompConst * L :=
    mul_le_mul_of_nonneg_left b8 hC0
  calc gaussCompConst * max 1 (Real.log p) *
        (b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n)
          + 2 * b * (b * √(2 * Real.log (2 * (p : ℝ) * n) / n)))
      ≤ gaussCompConst * L * (5 * b ^ 2 * q) :=
        mul_le_mul hm hnum hnum0 (by positivity)
    _ ≤ deltaConst * L * q * b ^ 2 := by
        rw [deltaConst]
        have : 0 ≤ L * q * b ^ 2 := by positivity
        nlinarith
    _ = γ * (b ^ 2 * (deltaConst * L * q) / γ) := by field_simp

/-- `exp (−n (bᵏ √(2 log y/n))²/(2 (bᵏ)²)) = y⁻¹` for `y ≥ 1`. -/
lemma exp_tail_eq {b y : ℝ} (hb : 0 < b) (hy : 1 ≤ y) (hn : 0 < n) (k : ℕ) :
    Real.exp (-((n : ℝ) * (b ^ k * √(2 * Real.log y / n)) ^ 2) / (2 * (b ^ k) ^ 2)) = y⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hbk : 0 < b ^ k := pow_pos hb k
  have : -((n : ℝ) * (b ^ k * √(2 * Real.log y / n)) ^ 2) / (2 * (b ^ k) ^ 2)
      = -Real.log y := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [this, exp_neg_log_eq_inv (by linarith)]

end Params

/-! ### Theorem 2.2 with the rate -/

section MultiplierRate

universe w

/-- The rate `b L/√n + b √(L √(L/n)/γ)` (`= b L/√n + b L^{3/4}/(γ^{1/2} n^{1/4})`) of the
multiplier bootstrap coupling, the analogue of `δₙ⁽²⁾` of [CCK16], Theorem 2.2, for bounded
classes. -/
noncomputable def multRate (b L γ : ℝ) (n : ℕ) : ℝ :=
  b * L / √(n : ℝ) + b * √(L * √(L / n) / γ)

/-- The universal constant `(3 K₀ + 1) √etaConst + √deltaConst` of
`exists_multiplierSup_coupled_rate` (`K₀ = subGaussianConst`). -/
noncomputable def multRateConst : ℝ :=
  (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst + √deltaConst

lemma multRate_parts_nonneg {b L γ : ℝ} {n : ℕ} (hb : 0 ≤ b) (hL : 0 ≤ L) :
    0 ≤ b * L / √(n : ℝ) ∧ 0 ≤ b * √(L * √(L / n) / γ) :=
  ⟨by positivity, by positivity⟩

/-- `δ = b √(deltaConst L √(L/n)/γ) = √deltaConst · b √(L √(L/n)/γ)`. -/
lemma delta_rate_eq {b L γ : ℝ} {n : ℕ} :
    b * √(deltaConst * L * √(L / n) / γ) = √deltaConst * (b * √(L * √(L / n) / γ)) := by
  have hd : 0 ≤ deltaConst := le_trans zero_le_one one_le_deltaConst
  rw [show deltaConst * L * √(L / n) / γ = deltaConst * (L * √(L / n) / γ) by ring,
    Real.sqrt_mul hd]
  ring

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the multiplier bootstrap process with the rate, bounded
VC-type classes** ([CCK16], Theorem 2.2, p. 3637, with Step 4 of its proof, p. 3643). On the
canonical space `multiplierSpace μ n` (data `y ∼ μⁿ`, multipliers `e ∼ N(0, Iₙ)`, a uniform `U`,
independent), let `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)` for a countable class of measurable functions
with `|f_t| ≤ b`, `b > 0`, VC type with the constant envelope `b` and constants `A, v ≥ 0`. Let
the net `τ : Fin p → T` (projection `pr`) have `L₂(μ)` radius `b n^{-1/2}`, with
`|c t − c (τ (pr t))| ≤ ε`, and let `G`, `B`, `D'`, `r₂`, `ρ₂` be as in
`CCKDataEvents.exists_multiplierSup_coupled_of_isVCType` (`G` has the law of the net under
the covariance of `μ`; `D'` bounds the Gaussian modulus along the net, `Q(D' > r₂) ≤ ρ₂`).
Let `L = rateComplexity p n A v` with `etaConst · L ≤ n` (the analogue of `Kₙ ≤ n`). Then for
every `γ > 0` there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`
(so `W` is independent of the data and `W =ᵈ|X₁ⁿ Z̃`), and
`P(|Zᵉ − W| > 2ε + r₂ + multRateConst · (b L/√n + b √(L √(L/n)/γ))) ≤ γ + 4/n + ρ₂`.

This is the free-parameter bound of `CCKDataEvents.exists_multiplierSup_coupled_of_isVCType`
at `η₀ = n^{-1/2}`, `η = b √(etaConst L/n)`, `s = log n`, `x = η √(2 log n)`,
`u₁ = b² √(2 log (2p²n)/n)`, `u₂ = b √(2 log (2pn)/n)`, `δ = b √(deltaConst L √(L/n)/γ)`.

Comparison with [CCK16] (`q = ∞`, `σ = b`): the error `b L/√n + b L^{3/4}/(γ^{1/2} n^{1/4})`
is at most `δₙ⁽²⁾ = b Kₙ/(γ n^{1/2}) + b Kₙ^{3/4}/(γ n^{1/4})` up to the constant (for
`γ ≤ 1` and `L ≲ Kₙ`), and the probability `γ + 4/n + ρ₂` matches `C (γ + n^{-1})` once the
Gaussian modulus term is bounded as in Step 1 of the proof. Deviations: bounded classes; the
net, its radius `b n^{-1/2}` and the Gaussian modulus bound `(r₂, ρ₂)` are inputs.
Non-vacuity: `CCKBootstrapRateExample.exists_multiplierSup_coupled_rate_example`. -/
theorem exists_multiplierSup_coupled_rate [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b) (hb : ∀ t x, |f t x| ≤ b)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => b) A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (hn : 0 < n)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε + r₂
          + multRateConst.{w} * multRate b (rateComplexity p n A v) γ n
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ γ + 4 / n + ρ₂ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA hv
  obtain ⟨hη, hηb⟩ := eta_rate_mem (p := p) hA hv hn hb0 hnL
  have hη₀ : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 hsqn
  have hη₀1 : (√(n : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  have hd1 : 1 ≤ deltaConst := one_le_deltaConst
  have hδ : 0 < b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ) :=
    mul_pos hb0 (Real.sqrt_pos.2 (by
      have : 0 < √(rateComplexity p n A v / n) := Real.sqrt_pos.2 (by positivity)
      positivity))
  have hy1 : (1 : ℝ) ≤ 2 * (p : ℝ) ^ 2 * n := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hy2 : (1 : ℝ) ≤ 2 * (p : ℝ) * n := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_of_isVCType (μ := μ) hfm hb0 hb hA
    hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hη₀ hη₀1 hnet (Real.log_natCast_nonneg n) hη hηb
    (netRadius_condition_rate (p := p) hA hv hp hn)
    (x := b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n)) (by positivity) hn
    (u₁ := b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n))
    (u₂ := b * √(2 * Real.log (2 * (p : ℝ) * n) / n)) (by positivity) (by positivity) hδ
  refine ⟨W, hW, hlaw, ?_⟩
  -- the probability terms
  have e1 : Real.exp (-((b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n)) ^ 2
      / (2 * (b * √(etaConst * rateComplexity p n A v / n)) ^ 2))) = (n : ℝ)⁻¹ := by
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hr : √(etaConst * rateComplexity p n A v / n) ≠ 0 :=
      (Real.sqrt_pos.2 (by have := one_le_etaConst; positivity)).ne'
    rw [mul_pow (b * _), Real.sq_sqrt (by positivity)]
    rw [show (b * √(etaConst * rateComplexity p n A v / n)) ^ 2 * (2 * Real.log n)
        / (2 * (b * √(etaConst * rateComplexity p n A v / n)) ^ 2) = Real.log n by
      field_simp]
    exact exp_neg_log_eq_inv hn'
  have e2 := exp_tail_eq (n := n) hb0 hy1 hn 2
  have e3 := exp_tail_eq (n := n) hb0 hy2 hn 1
  simp only [pow_one] at e3
  have e4 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := exp_neg_log_eq_inv hn'
  have hcmp := comparison_term_le_rate (p := p) hA hv hp hn hb0 hγ
  have hsum : (p : ℝ) ^ 2 * (2 * (2 * (p : ℝ) ^ 2 * n)⁻¹) + p * (2 * (2 * (p : ℝ) * n)⁻¹)
      + (n : ℝ)⁻¹ = 3 / n := by
    field_simp; ring
  -- the error terms
  have hmod := multiplierModulus_le_rate (p := p) hA hv hp hn hb0
    (NNReal.coe_nonneg subGaussianConst.{0, w})
  have hδeq := delta_rate_eq (b := b) (L := rateComplexity p n A v) (γ := γ) (n := n)
  obtain ⟨m1, m2⟩ := multRate_parts_nonneg (n := n) (γ := γ) hb0.le
    (le_trans zero_le_one hL1)
  have he0 : 0 ≤ (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst := by positivity
  have hd0 : 0 ≤ √deltaConst := Real.sqrt_nonneg _
  have herr : 2 * ε + ((subGaussianConst.{0, w} : ℝ)
        * (b * √(etaConst * rateComplexity p n A v / n)
          * (√(Real.log (1 + A ^ v))
            + √(v * Real.log (b / (b * √(etaConst * rateComplexity p n A v / n))))
            + 2 * √v))
        + b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n))
      + r₂ + b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ)
      ≤ 2 * ε + r₂ + multRateConst.{w} * multRate b (rateComplexity p n A v) γ n := by
    rw [hδeq]
    unfold multRateConst multRate
    have c1 := mul_nonneg he0 m2
    have c2 := mul_nonneg hd0 m1
    nlinarith
  calc (multiplierSpace μ n).real {ω | 2 * ε + r₂
          + multRateConst.{w} * multRate b (rateComplexity p n A v) γ n
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
      ≤ (multiplierSpace μ n).real {ω | 2 * ε + ((subGaussianConst.{0, w} : ℝ)
            * (b * √(etaConst * rateComplexity p n A v / n)
              * (√(Real.log (1 + A ^ v))
                + √(v * Real.log (b / (b * √(etaConst * rateComplexity p n A v / n))))
                + 2 * √v))
            + b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n))
          + r₂ + b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ)
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|} :=
        measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt herr hω
    _ ≤ _ := hbad
    _ ≤ γ + 4 / n + ρ₂ := by
        rw [e1, e2, e3, e4]
        have : (4 : ℝ) / n = (n : ℝ)⁻¹ + 3 / n := by field_simp; norm_num
        linarith

end MultiplierRate

/-! ### Theorem 2.3 with the rate -/

section EfronRate

universe w

/-- The constant `208 C₈ + 1` (`C₈ = steinConst`) of the cube-root part of the comparison
level of Theorem 3.1 at the rate scale. -/
noncomputable def steinCubeConst : ℝ := 208 * steinConst + 1

/-- The constant `55296 C₈ + 1` of the fourth-root part. -/
noncomputable def steinQuartConst : ℝ := 55296 * steinConst + 1

/-- The comparison level `δ = b ((σ₁ L²/(γ √n))^{1/3} + (σ₂ L⁵/(γ n))^{1/4})` of Theorem 3.1
(`σ₁ = steinCubeConst`, `σ₂ = steinQuartConst`). -/
noncomputable def steinLevel (b L γ : ℝ) (n : ℕ) : ℝ :=
  b * ((steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
    + (steinQuartConst * L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ))

/-- The rate `b L/√n + b √(L √(L/n)/γ) + b (L²/(γ √n))^{1/3} + b (L⁵/(γ n))^{1/4}` of the
empirical bootstrap coupling, the analogue of `δₙ⁽³⁾` of [CCK16], Theorem 2.3, for bounded
classes. -/
noncomputable def efronRate (b L γ : ℝ) (n : ℕ) : ℝ :=
  b * L / √(n : ℝ) + b * √(L * √(L / n) / γ) + b * (L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
    + b * (L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)

/-- The universal constant of `exists_efronSup_coupled_rate`. -/
noncomputable def efronRateConst : ℝ :=
  2 * ((3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst) + 2 * devConst * (√etaConst + 1)
    + √deltaConst + 4 * steinCubeConst ^ (3⁻¹ : ℝ) + 4 * steinQuartConst ^ (4⁻¹ : ℝ)

lemma one_le_steinCubeConst : 1 ≤ steinCubeConst := by
  unfold steinCubeConst; have := steinConst_nonneg; linarith

lemma one_le_steinQuartConst : 1 ≤ steinQuartConst := by
  unfold steinQuartConst; have := steinConst_nonneg; linarith

lemma rpow_inv_three_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (3⁻¹ : ℝ)) ^ 3 = x := by
  have := Real.rpow_inv_natCast_pow hx (n := 3) (by norm_num)
  simpa using this

lemma rpow_inv_four_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (4⁻¹ : ℝ)) ^ 4 = x := by
  have := Real.rpow_inv_natCast_pow hx (n := 4) (by norm_num)
  simpa using this

variable {p n : ℕ} {A v : ℝ}

/-- The fourth power of the Gaussian maximal bound `√6 (2b √a + 2b)` is at most
`9216 b⁴ ℓ²` for `0 ≤ a ≤ ℓ`, `1 ≤ ℓ`. -/
lemma gaussMaxBound_pow_four_le {a b ℓ : ℝ} (ha : 0 ≤ a) (haℓ : a ≤ ℓ) (hℓ : 1 ≤ ℓ) :
    (√(4 + 2) * (2 * b * √a + 2 * b)) ^ 4 ≤ 9216 * b ^ 4 * ℓ ^ 2 := by
  have h6 : (√(4 + 2 : ℝ)) ^ 2 = 6 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (√a + 1) ^ 2 ≤ 4 * ℓ := by
    have hla : (√a) ^ 2 = a := Real.sq_sqrt ha
    have : 2 * √a ≤ a + 1 := by nlinarith [sq_nonneg (√a - 1)]
    nlinarith
  have hs4 : (√a + 1) ^ 4 ≤ 16 * ℓ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hs 2
    rw [← pow_mul] at this
    nlinarith
  have e : (√(4 + 2) * (2 * b * √a + 2 * b)) ^ 4 = 576 * b ^ 4 * (√a + 1) ^ 4 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h6]
    ring
  rw [e]
  have hb4 : 0 ≤ b ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ 576 * b ^ 4)
  linarith

/-- The algebraic form of the Stein error term:
`C ℓ²/(D³√n) (c b³ + 2X⁴/(D√n/(3ℓ))) = C ℓ² (c b³)/(D³√n) + 6 C ℓ³ X⁴/(D⁴ n)`. -/
lemma stein_term_split {C ℓ D b X c : ℝ} {n : ℕ} (hn : 0 < n) (hD : 0 < D) (hℓ : 0 < ℓ) :
    C * ℓ ^ 2 / (D ^ 3 * √(n : ℝ)) * (c * b ^ 3 + 2 * X / (D * √(n : ℝ) / (3 * ℓ)))
      = C * ℓ ^ 2 * (c * b ^ 3) / (D ^ 3 * √(n : ℝ)) + 6 * C * ℓ ^ 3 * X / (D ^ 4 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : D ^ 4 * (n : ℝ) = D ^ 4 * (√(n : ℝ) * √(n : ℝ)) := by
    rw [Real.mul_self_sqrt hn'.le]
  rw [hss]
  field_simp
  ring

/-- The cube-root part: `C ℓ² (c b³)/(D³ √n) ≤ γ` when `c ≤ 208`, `ℓ ≤ L` and
`D³ ≥ b³ steinCubeConst L²/(γ √n)`. -/
lemma stein_cube_le {ℓ L D b c γ : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 < b) (hγ : 0 < γ)
    (hD : 0 < D) (hℓ : 0 ≤ ℓ) (hℓL : ℓ ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ 208)
    (hD3 : b ^ 3 * (steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ≤ D ^ 3) :
    steinConst * ℓ ^ 2 * (c * b ^ 3) / (D ^ 3 * √(n : ℝ)) ≤ γ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hC : 0 ≤ steinConst := steinConst_nonneg
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb.le 3
  rw [div_le_iff₀ (mul_pos (pow_pos hD 3) hsqn)]
  have hℓ2 : ℓ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hℓ hℓL 2
  have h1 : steinConst * ℓ ^ 2 * (c * b ^ 3) ≤ steinCubeConst * L ^ 2 * b ^ 3 := by
    unfold steinCubeConst
    have : steinConst * ℓ ^ 2 * (c * b ^ 3) ≤ steinConst * L ^ 2 * (208 * b ^ 3) := by
      gcongr
    have hL2 : 0 ≤ L ^ 2 * b ^ 3 := mul_nonneg (sq_nonneg L) hb3
    have e : (208 * steinConst + 1) * L ^ 2 * b ^ 3
        = steinConst * L ^ 2 * (208 * b ^ 3) + L ^ 2 * b ^ 3 := by ring
    linarith
  have h2 : steinCubeConst * L ^ 2 * b ^ 3
      = γ * (b ^ 3 * (steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) * √(n : ℝ)) := by
    field_simp
  have h3 : γ * (b ^ 3 * (steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) * √(n : ℝ))
      ≤ γ * (D ^ 3 * √(n : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD3 hsqn.le) hγ.le
  linarith

/-- The fourth-root part: `6 C ℓ³ X⁴/(D⁴ n) ≤ γ` when `X⁴ ≤ 9216 b⁴ ℓ²`, `ℓ ≤ L` and
`D⁴ ≥ b⁴ steinQuartConst L⁵/(γ n)`. -/
lemma stein_quart_le {ℓ L D b X γ : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 < b) (hγ : 0 < γ)
    (hD : 0 < D) (hℓ : 0 ≤ ℓ) (hℓL : ℓ ≤ L) (hX : X ≤ 9216 * b ^ 4 * ℓ ^ 2)
    (hD4 : b ^ 4 * (steinQuartConst * L ^ 5 / (γ * n)) ≤ D ^ 4) :
    6 * steinConst * ℓ ^ 3 * X / (D ^ 4 * n) ≤ γ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ steinConst := steinConst_nonneg
  have hL0 : 0 ≤ L := le_trans hℓ hℓL
  rw [div_le_iff₀ (mul_pos (pow_pos hD 4) hn')]
  have hℓ5 : ℓ ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hℓ hℓL 5
  have hb4 : 0 ≤ b ^ 4 := pow_nonneg hb.le 4
  have h1 : 6 * steinConst * ℓ ^ 3 * X ≤ steinQuartConst * L ^ 5 * b ^ 4 := by
    unfold steinQuartConst
    have a1 : 6 * steinConst * ℓ ^ 3 * X ≤ 6 * steinConst * ℓ ^ 3 * (9216 * b ^ 4 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have a2 : 6 * steinConst * ℓ ^ 3 * (9216 * b ^ 4 * ℓ ^ 2)
        = 55296 * steinConst * b ^ 4 * ℓ ^ 5 := by ring
    have a3 : 55296 * steinConst * b ^ 4 * ℓ ^ 5 ≤ 55296 * steinConst * b ^ 4 * L ^ 5 :=
      mul_le_mul_of_nonneg_left hℓ5 (by positivity)
    have hL5 : 0 ≤ L ^ 5 * b ^ 4 := mul_nonneg (pow_nonneg hL0 5) hb4
    have e : (55296 * steinConst + 1) * L ^ 5 * b ^ 4
        = 55296 * steinConst * b ^ 4 * L ^ 5 + L ^ 5 * b ^ 4 := by ring
    linarith
  have h2 : steinQuartConst * L ^ 5 * b ^ 4
      = γ * (b ^ 4 * (steinQuartConst * L ^ 5 / (γ * n)) * n) := by
    field_simp
  have h3 : γ * (b ^ 4 * (steinQuartConst * L ^ 5 / (γ * n)) * n) ≤ γ * (D ^ 4 * n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD4 hn'.le) hγ.le
  linarith

/-- The comparison level `δ = steinLevel b L γ n` satisfies `δ > 0`,
`δ³ ≥ b³ σ₁ L²/(γ √n)` and `δ⁴ ≥ b⁴ σ₂ L⁵/(γ n)`. -/
lemma steinLevel_bounds {b L γ : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 < b) (hL : 0 < L)
    (hγ : 0 < γ) :
    0 < steinLevel b L γ n ∧
      b ^ 3 * (steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ≤ steinLevel b L γ n ^ 3 ∧
      b ^ 4 * (steinQuartConst * L ^ 5 / (γ * n)) ≤ steinLevel b L γ n ^ 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 := one_le_steinCubeConst
  have h2 := one_le_steinQuartConst
  have hY₁0 : 0 < steinCubeConst * L ^ 2 / (γ * √(n : ℝ)) := by positivity
  have hY₂0 : 0 < steinQuartConst * L ^ 5 / (γ * n) := by positivity
  have hr1 := Real.rpow_pos_of_pos hY₁0 (3⁻¹ : ℝ)
  have hr2 := Real.rpow_pos_of_pos hY₂0 (4⁻¹ : ℝ)
  unfold steinLevel
  refine ⟨by positivity, ?_, ?_⟩
  · have : b * (steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) ≤
        b * ((steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
          + (steinQuartConst * L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    have := pow_le_pow_left₀ (by positivity) this 3
    rwa [mul_pow, rpow_inv_three_pow hY₁0.le] at this
  · have : b * (steinQuartConst * L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ) ≤
        b * ((steinCubeConst * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
          + (steinQuartConst * L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    have := pow_le_pow_left₀ (by positivity) this 4
    rwa [mul_pow, rpow_inv_four_pow hY₂0.le] at this

/-- **The Stein term at the rate scale**: with `δ = steinLevel b L γ n` the error term of the
library's Theorem 3.1 given the data (`CCKEmpiricalBootstrapCoupling.exists_efronSup_coupled`)
is at most `2γ`. -/
lemma stein_term_le_rate (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) {b : ℝ}
    (hb : 0 < b) {γ : ℝ} (hγ : 0 < γ) :
    steinConst * max 1 (Real.log p) ^ 2
        / (steinLevel b (rateComplexity p n A v) γ n ^ 3 * √(n : ℝ))
        * ((1 + 12 * √3) * (2 * b) ^ 3 + (2 * b) ^ 3
          + 2 * (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ (4 : ℝ)
            / (steinLevel b (rateComplexity p n A v) γ n * √(n : ℝ)
              / (3 * max 1 (Real.log p))))
      ≤ 2 * γ := by
  obtain ⟨-, -, -, -, -, -, -, b8, -, -⟩ := rateComplexity_bounds hA hv hp hn
  obtain ⟨-, -, -, -, -, l6, l7, lp⟩ := rateComplexity_parts (p := p) (n := n) (v := v) hA
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA hv
  obtain ⟨hD0, hD3, hD4⟩ := steinLevel_bounds hn hb (by linarith : 0 < rateComplexity p n A v) hγ
  have hX4 : (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ (4 : ℝ)
      = (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXb := gaussMaxBound_pow_four_le (b := b) lp l7 l6
  have hc : (1 + 12 * √3) * (2 * b) ^ 3 + (2 * b) ^ 3 = ((1 + 12 * √3) * 8 + 8) * b ^ 3 := by
    ring
  have hsq3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [hX4, hc, stein_term_split hn hD0 (by linarith)]
  have t1 := stein_cube_le (c := (1 + 12 * √3) * 8 + 8) hn hb hγ hD0 (by linarith) b8
    (by positivity) (by linarith) hD3
  have t2 := stein_quart_le hn hb hγ hD0 (by linarith) b8 hXb hD4
  linarith


/-- **The bootstrap modulus level at the rate scale**: with `η = b √(etaConst L/n)`,
`2 b vcModulusDeviation A v (η/b) 1 n (log n) ≤ 2 devConst (√etaConst + 1) · b L/√n`. -/
lemma bootstrapModulus_le_rate (hA : 0 ≤ A) (hv : 0 ≤ v) (hp : 0 < p) (hn : 0 < n) {b : ℝ}
    (hb : 0 < b) :
    2 * (b * vcModulusDeviation A v (b * √(etaConst * rateComplexity p n A v / n) / b) 1 n
        (Real.log n))
      ≤ 2 * devConst * (√etaConst + 1) * (b * rateComplexity p n A v / √(n : ℝ)) := by
  set L := rateComplexity p n A v with hLdef
  obtain ⟨b1, -, b3, -, b5, -, b7, -, -, -⟩ := rateComplexity_bounds hA hv hp hn
  have hL1 : 1 ≤ L := one_le_rateComplexity hA hv
  have hL0 : 0 ≤ L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have he1 : 1 ≤ etaConst := one_le_etaConst
  set e := etaConst with he
  set r := √(e * L / n) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  rw [mul_div_cancel_left₀ _ hb.ne']
  have hlogr : 2 * v * Real.log (1 / r) ≤ L := by
    have hr1 : 1 / √(n : ℝ) ≤ r := by
      rw [hr, div_le_iff₀ hsqn, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have : Real.log (1 / r) ≤ Real.log n / 2 := by
      have := Real.log_le_log (by positivity) hr1
      rw [one_div, Real.log_inv, Real.log_sqrt hn'.le] at this
      rw [one_div, Real.log_inv]
      linarith
    have : 2 * v * Real.log (1 / r) ≤ 2 * v * (Real.log n / 2) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hdev := vcModulusDeviation_le_rate (A' := A) (s := Real.log n) (L := L) hn hv hr0 hL1
    b1 b5 hlogr b7
  have hkey : r * √L = √e * (L / √(n : ℝ)) := by
    rw [hr, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    field_simp
    exact Real.sq_sqrt hL0
  rw [hkey] at hdev
  have hd0 : 0 ≤ devConst := devConst_nonneg
  have : devConst * (√e * (L / √(n : ℝ)) + L / √(n : ℝ))
      = devConst * (√e + 1) * (L / √(n : ℝ)) := by ring
  rw [this] at hdev
  have h2 := mul_le_mul_of_nonneg_left hdev (by positivity : (0 : ℝ) ≤ 2 * b)
  calc 2 * (b * vcModulusDeviation A v r 1 n (Real.log n))
      = 2 * b * vcModulusDeviation A v r 1 n (Real.log n) := by ring
    _ ≤ 2 * b * (devConst * (√e + 1) * (L / √(n : ℝ))) := h2
    _ = 2 * devConst * (√e + 1) * (b * L / √(n : ℝ)) := by ring

/-- `4 δ ≤ 4 σ₁^{1/3} b (L²/(γ √n))^{1/3} + 4 σ₂^{1/4} b (L⁵/(γ n))^{1/4}` for
`δ = steinLevel b L γ n`. -/
lemma four_steinLevel_eq {b L γ : ℝ} {n : ℕ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    4 * steinLevel b L γ n = 4 * steinCubeConst ^ (3⁻¹ : ℝ)
        * (b * (L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ))
      + 4 * steinQuartConst ^ (4⁻¹ : ℝ) * (b * (L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)) := by
  have h1 := le_trans zero_le_one one_le_steinCubeConst
  have h2 := le_trans zero_le_one one_le_steinQuartConst
  unfold steinLevel
  rw [show steinCubeConst * L ^ 2 / (γ * √(n : ℝ)) = steinCubeConst * (L ^ 2 / (γ * √(n : ℝ)))
      by ring, Real.mul_rpow h1 (by positivity),
    show steinQuartConst * L ^ 5 / (γ * n) = steinQuartConst * (L ^ 5 / (γ * n)) by ring,
    Real.mul_rpow h2 (by positivity)]
  ring

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the empirical bootstrap process with the rate, bounded
VC-type classes** ([CCK16], Theorem 2.3, p. 3637, with Step 4 of its proof, p. 3646). On the
canonical space `efronSpace μ n` (data `y ∼ μⁿ`, bootstrap indices, a uniform `U`,
independent), let `Z* = sup_t (c t + 𝔾ₙ* f_t)` (`efronSupMap`) for a countable class of
measurable functions with `|f_t| ≤ b`, `b > 0`, VC type with the constant envelope `b` and
constants `A, v ≥ 0`, and let the net, `G`, `B`, `D'`, `r₂`, `ρ₂` be as in
`exists_multiplierSup_coupled_rate` (net of `L₂(μ)` radius `b n^{-1/2}`). Let
`L = rateComplexity p n A v` with `etaConst · L ≤ n`. Then for every `γ > 0` there is a
measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`, and
`P(|Z* − W| > 4ε + r₂ + efronRateConst · efronRate b L γ n) ≤ 3γ + 7/n + ρ₂`, where
`efronRate b L γ n = b L/√n + b √(L √(L/n)/γ) + b (L²/(γ √n))^{1/3} + b (L⁵/(γ n))^{1/4}`.

This is the free-parameter bound of `CCKEmpiricalBootstrapCoupling.exists_efronSup_coupled` at
the parameters of `exists_multiplierSup_coupled_rate`, with `s' = log n` and
`δ = steinLevel b L γ n` in the comparison (22) of [CCK16].

Comparison with [CCK16] (`q = ∞`, `σ = b`): `δₙ⁽³⁾ = b Kₙ/(γ n^{1/2})`
`+ b Kₙ^{2/3}/(γ^{1/3} n^{1/6}) + b Kₙ^{3/4}/(γ n^{1/4})`. The first three terms of
`efronRate` are at most these up to the constant (for `γ ≤ 1` and `L ≲ Kₙ`); the fourth term
`b L^{5/4}/(γ^{1/4} n^{1/4})` is additional. It comes from the truncated fourth
moment of the Gaussian maximum in the library's Theorem 3.1, where [CCK16] use the exponential
tail of the Gaussian maximum (Lemma 6.6); it is at most the third term when `γ L⁷ ≤ n`.
Because of it, the bound tends to `0` only if `L⁵ ≪ γ n`, whereas the slowest term of
`δₙ⁽³⁾` needs only `Kₙ⁴ ≪ γ² n`. The condition `Kₙ³ ≤ n` of [CCK16] is replaced by
`etaConst · L ≤ n`.
Deviations: bounded classes; the net, its radius `b n^{-1/2}` and the Gaussian modulus bound
`(r₂, ρ₂)` are inputs.
Non-vacuity: `CCKBootstrapRateExample.exists_efronSup_coupled_rate_example`. -/
theorem exists_efronSup_coupled_rate [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b) (hb : ∀ t x, |f t x| ≤ b)
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => b) A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + efronRateConst.{w} * efronRate b (rateComplexity p n A v) γ n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ 3 * γ + 7 / n + ρ₂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA hv
  have hL0 : 0 ≤ rateComplexity p n A v := by linarith
  obtain ⟨hη, hηb⟩ := eta_rate_mem (p := p) hA hv hn hb0 hnL
  have hη₀ : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 hsqn
  have hη₀1 : (√(n : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  have hd1 : 1 ≤ deltaConst := one_le_deltaConst
  have hδ' : 0 < b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ) :=
    mul_pos hb0 (Real.sqrt_pos.2 (by
      have : 0 < √(rateComplexity p n A v / n) := Real.sqrt_pos.2 (by positivity)
      positivity))
  have hδ : 0 < steinLevel b (rateComplexity p n A v) γ n := by
    unfold steinLevel
    have := one_le_steinCubeConst
    have := one_le_steinQuartConst
    have h1 : 0 < (steinCubeConst * rateComplexity p n A v ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (steinQuartConst * rateComplexity p n A v ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hy1 : (1 : ℝ) ≤ 2 * (p : ℝ) ^ 2 * n := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hy2 : (1 : ℝ) ≤ 2 * (p : ℝ) * n := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled (μ := μ) hfm hb0 hb hA hv hVC hc B hB
    hGm hGlaw hZ hD' hr₂ hρ₂ hη₀ hη₀1 hnet (Real.log_natCast_nonneg n) hη hηb
    (netRadius_condition_rate (p := p) hA hv hp hn)
    (x := b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n)) (by positivity)
    (Real.log_natCast_nonneg n)
    (u₁ := b ^ 2 * √(2 * Real.log (2 * (p : ℝ) ^ 2 * n) / n))
    (u₂ := b * √(2 * Real.log (2 * (p : ℝ) * n) / n)) (by positivity) (by positivity) hδ hδ'
  refine ⟨W, hW, hlaw, ?_⟩
  -- the probability terms
  have e1 : Real.exp (-((b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n)) ^ 2
      / (2 * (b * √(etaConst * rateComplexity p n A v / n)) ^ 2))) = (n : ℝ)⁻¹ := by
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hr : √(etaConst * rateComplexity p n A v / n) ≠ 0 :=
      (Real.sqrt_pos.2 (by have := one_le_etaConst; positivity)).ne'
    rw [mul_pow (b * _), Real.sq_sqrt (by positivity)]
    rw [show (b * √(etaConst * rateComplexity p n A v / n)) ^ 2 * (2 * Real.log n)
        / (2 * (b * √(etaConst * rateComplexity p n A v / n)) ^ 2) = Real.log n by
      field_simp]
    exact exp_neg_log_eq_inv hn'
  have e2 := exp_tail_eq (n := n) hb0 hy1 hn 2
  have e3 := exp_tail_eq (n := n) hb0 hy2 hn 1
  simp only [pow_one] at e3
  have e4 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := exp_neg_log_eq_inv hn'
  have hcmp := comparison_term_le_rate (p := p) hA hv hp hn hb0 hγ
  have hst := stein_term_le_rate (p := p) hA hv hp hn hb0 hγ
  have hsum : (p : ℝ) ^ 2 * (2 * (2 * (p : ℝ) ^ 2 * n)⁻¹) + p * (2 * (2 * (p : ℝ) * n)⁻¹)
      = 2 / n := by
    field_simp; ring
  -- the error terms
  have hmod := multiplierModulus_le_rate (p := p) hA hv hp hn hb0
    (NNReal.coe_nonneg subGaussianConst.{0, w})
  have hbm := bootstrapModulus_le_rate (p := p) hA hv hp hn hb0
  have hδeq := delta_rate_eq (b := b) (L := rateComplexity p n A v) (γ := γ) (n := n)
  have h4δ := four_steinLevel_eq (b := b) (n := n) hL0 hγ
  have hq1 : 0 ≤ b * (rateComplexity p n A v ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) := by
    have : 0 ≤ (rateComplexity p n A v ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have hq2 : 0 ≤ b * (rateComplexity p n A v ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ) := by
    have : 0 ≤ (rateComplexity p n A v ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  obtain ⟨m1, m2⟩ := multRate_parts_nonneg (n := n) (γ := γ) hb0.le hL0
  have hK : 0 ≤ (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst := by positivity
  have hdc : 0 ≤ 2 * devConst * (√etaConst + 1) := by
    have := devConst_nonneg; positivity
  have hd0 : 0 ≤ √deltaConst := Real.sqrt_nonneg _
  have hc3 : 0 ≤ 4 * steinCubeConst ^ (3⁻¹ : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (le_trans zero_le_one one_le_steinCubeConst) _)
  have hc4 : 0 ≤ 4 * steinQuartConst ^ (4⁻¹ : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (le_trans zero_le_one one_le_steinQuartConst) _)
  set rM := (subGaussianConst.{0, w} : ℝ)
        * (b * √(etaConst * rateComplexity p n A v / n)
          * (√(Real.log (1 + A ^ v))
            + √(v * Real.log (b / (b * √(etaConst * rateComplexity p n A v / n))))
            + 2 * √v))
        + b * √(etaConst * rateComplexity p n A v / n) * √(2 * Real.log n) with hrM
  set E₀ := (2 * ε + rM + r₂
        + b * √(deltaConst * rateComplexity p n A v * √(rateComplexity p n A v / n) / γ))
      + (2 * ε + 2 * (b * vcModulusDeviation A v
          (b * √(etaConst * rateComplexity p n A v / n) / b) 1 n (Real.log n))
        + rM + 4 * steinLevel b (rateComplexity p n A v) γ n) with hE₀
  have herr : E₀ ≤ 4 * ε + r₂ + efronRateConst.{w} * efronRate b (rateComplexity p n A v) γ n := by
    rw [hE₀, hδeq, h4δ]
    unfold efronRateConst efronRate
    set a1 := b * rateComplexity p n A v / √(n : ℝ)
    set a2 := b * √(rateComplexity p n A v * √(rateComplexity p n A v / n) / γ)
    set a3 := b * (rateComplexity p n A v ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
    set a4 := b * (rateComplexity p n A v ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)
    set k1 := (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst
    set k2 := 2 * devConst * (√etaConst + 1)
    set k3 := √deltaConst
    set k4 := 4 * steinCubeConst ^ (3⁻¹ : ℝ)
    set k5 := 4 * steinQuartConst ^ (4⁻¹ : ℝ)
    have hexp : (2 * k1 + k2 + k3 + k4 + k5) * (a1 + a2 + a3 + a4)
        = 2 * k1 * a1 + k2 * a1 + k3 * a2 + k4 * a3 + k5 * a4
          + (2 * k1 * (a2 + a3 + a4) + k2 * (a2 + a3 + a4) + k3 * (a1 + a3 + a4)
            + k4 * (a1 + a2 + a4) + k5 * (a1 + a2 + a3)) := by ring
    have hrest : 0 ≤ 2 * k1 * (a2 + a3 + a4) + k2 * (a2 + a3 + a4) + k3 * (a1 + a3 + a4)
        + k4 * (a1 + a2 + a4) + k5 * (a1 + a2 + a3) := by positivity
    rw [hexp]
    linarith
  calc (efronSpace μ n).real {ω | 4 * ε + r₂
          + efronRateConst.{w} * efronRate b (rateComplexity p n A v) γ n
          < |efronSupMap c f ω.1 - W ω|}
      ≤ (efronSpace μ n).real {ω | E₀ < |efronSupMap c f ω.1 - W ω|} :=
        measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt herr hω
    _ ≤ _ := hbad
    _ ≤ 3 * γ + 7 / n + ρ₂ := by
        rw [e1, e2, e3, e4]
        have : (7 : ℝ) / n = (n : ℝ)⁻¹ + (n : ℝ)⁻¹ + (n : ℝ)⁻¹ + 2 / n + 2 * (n : ℝ)⁻¹ := by
          field_simp; norm_num
        linarith

end EfronRate

end CCKBootstrapRates
end EmpiricalProcess
