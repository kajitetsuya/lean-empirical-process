/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Real
import EmpiricalProcess.Bracketing.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Model selection

van der Vaart and Wellner (2023), §3.5 "Model Selection" (printed pp. 476–486).

Given models `Θₖ` (`k` in a countable set `K`), the penalized model-selection estimator
`θ̂ = θ̂_{k̂}` minimizes `ℙₙ m_θ + J(k)` over `θ ∈ Θₖ`, `k ∈ K` (p. 477). The section proves that
with a suitable penalty it does nearly as well as the best model (oracle inequality), and
analyses structural risk minimization.

## Main results

* `oracle_inequality_tail`, `oracle_inequality`: **Theorem 3.5.4** (p. 478), with explicit
  constants: `P*(P(m_θ̂ − m_θ*) > 3 P(m_θ − m_θ*) + 4J(k) + 2ε + 4e^{ξ/2}/n) ≤ 2e^{−ξ}` and
  `E*(P(m_θ̂ − m_θ*) − 3 P(m_θ − m_θ*) − 4J(k) − 2ε)⁺ ≤ 12/n` for every `k` and `θ ∈ Θₖ`,
  under `J(k) ≥ 200000 (δₖ²(Cₖ Dₖ² + Cₖ⁻¹) + (Bₖ + Cₖ)(xₖ + log⁺(Bₖ + Cₖ) + 1)/n)`.
  `oracle_inequality_excessRisk` is the book's form: `E* P(m_θ̂ − m_θ*) ≤ 3 P(m_θ − m_θ*) + 4J(k)
  + 12/n` for a deterministic penalty and exact minimization.
* `peeling_ratio`: **Lemma 3.5.9** (p. 480), constants `20`, `60`; `lintegral_iSup_ratio_le` is
  the peeling bound in its proof (constant `8`).
* `srm_tail`, `srm_outerLIntegral`: **Theorem 3.5.11** (p. 483) on an abstract probability space,
  with the concentration step as a hypothesis; `structural_risk_minimization` is the book's
  setting (conclusion in excess form), `srm_conc_of_boundedDifference` its concentration step.
* `basic_ineq`: the basic inequality **(3.5.10)** (p. 481); `IsPenalizedSelector` the estimator,
  `isPenalizedSelector_of_twoStep` its two-step definition.
* `mul_le_exp_add_mul_log_sub`, `mul_le_exp_half_add_two_mul_mul_log`: **Problem 3.5.2**
  (p. 486).
* Tail integration for outer expectations: `outerLIntegral_ofReal_le_lintegral_measure_lt`
  (layer cake), `outerLIntegral_ofReal_le_of_tail_sqrt`,
  `outerLIntegral_ofReal_le_of_tail_exp_half`.
* Non-vacuity: `talagrandSimplifiedBound_dirac`, `boundedDifferenceSupBound_dirac` (consistency
  of the hypotheses); an `example` applying `oracle_inequality_excessRisk` to a quadratic contrast
  on finite grids under an arbitrary law on `ℝ` (only Lemma 2.15.10 assumed), with an exact
  penalized minimizer; an `example` instantiating `srm_tail`; and a point-mass `example`.

## Hypotheses from §2.15

`TalagrandSimplifiedBound P n` is Lemma 2.15.10 (p. 368) and `BoundedDifferenceSupBound P n` the
one-sided Theorem 2.15.1 (p. 365, via Proposition 2.15.3), each stated for every class and
entering here as a hypothesis. `TalagrandSimplifiedBound P n` is proved for every `P` and `n`
as `EmpiricalProcess.TalagrandProof.talagrandSimplifiedBound` (from Theorem 2.15.5,
`TalagrandProof.bousquetBound`), so the hypothesis `hT` can always be discharged.
`EmpiricalProcess.Statistics.ModelSelectionConcentration` also derives it from
`Talagrand.BousquetBound` (`talagrandSimplifiedBound_of_bousquetBound`);
`boundedDifferenceSupBound_countable`
proves `BoundedDifferenceSupBound` for countable classes (Proposition 2.15.3 is proved in
`EmpiricalProcess.Probability.BoundedDifference`); and `structural_risk_minimization_countable`
and `oracle_inequality_excessRisk_of_bousquetBound` are the corresponding variants of the main
theorems.

## Generality relative to the book

* Near minimizers: the selector has an arbitrary (random) slack `ε`; the penalty may be random.
* The comparison point is any `θ ∈ Θₖ` (no minimizer `θₖ*` needed); `θ*` need not minimize
  `P m_θ` (only (3.5.7) is used); `Θ` is a pseudometric space; (3.5.5) is required on the models
  only.
* Theorem 3.5.11 (abstract form): any normalization `s`, any numbers `eₖ` in place of
  `E* sup 𝔾ₙ(−m_θ)`, no sign condition on `C` in the tail form.
* Lemma 3.5.9: general functions `g_θ` with `P g_θ² ≤ r(θ)²` in place of `m_θ − m_θ₀`.

## Encodings and constants (the library's own)

* Separability of the processes is encoded by countable models (the book reduces to this).
* Modulus (3.5.8) and the modulus of Lemma 3.5.9: `E sup (𝔾ₙ ·)⁺` as a lower Lebesgue integral of
  a countable supremum, over `{d < δ}`, for `δ ≥ δₖ`; `φₖ ≥ 0` there (no loss: `max(φ, 0)` also
  qualifies).
* `log⁺ y = log (max y 1)` (`logPos`).
* All constants (`8`, `20`, `60`, `η = 1/162`, `200000`, `3`, `4`, `12`) are the library's; the
  book does not track constants (p. 476).

## Corrections to the book

* Lemma 3.5.9 as printed assumes `φ(δₙ) ≤ D²√n δₙ²` and concludes with `δₙ² D/η`; its proof
  (and its use in Theorem 3.5.4) needs `φ(δₙ) ≤ D√n δₙ²` and `δₙ² D²/η`, which is proved here.
* In the proof of Theorem 3.5.4 Lemma 3.5.9 is applied with `η/Cₖ` in place of `η`, which needs
  `η/Cₖ ≤ Dₖ`; this is not checked in the book. Here `Dₖ` is replaced by `max(Dₖ, η/Cₖ)`, which
  costs the term `Cₖ⁻¹ δₖ²` in the penalty (dominated by `Cₖ Dₖ² δₖ²` when `Cₖ Dₖ ≥ 1`).
* The peeling sum in the proof of Lemma 3.5.9 is written with `E*`; the library uses countable
  index sets, where the suprema are measurable.

* The book's `log(Bₖ + Cₖ)` in the penalty of Theorem 3.5.4 can be negative (for
  `Bₖ + Cₖ < 1`), and then its penalty need not dominate the terms charged to `k̂`; it is
  replaced by `log⁺(Bₖ + Cₖ) + 1`, the `+1` also covering `(Bₖ + Cₖ) log(1/η)/n`.
* The printed proof of Lemma 2.15.10 applies (2.15.9) to `f/M`, for which only `f − Pf ≤ 2`
  holds; with `f/(2M)` the constant is `8/3` rather than `2`. The lemma itself is true (via
  Bousquet's inequality with `b = M + min(σ, M)`): see `Talagrand.talagrand_simplified`, which
  proves it from Theorem 2.15.5.

## Elsewhere

* The tail form of Theorem 3.5.4 simultaneously in `k` (the book's last display, p. 482) is
  `EmpiricalProcess.ModelSelectionOracleUniform.oracle_inequality_tail_uniform`; here it is for
  each fixed `(k, θ)`, which suffices for the expectation bound.
* The book's display of Theorem 3.5.11 with `E J(k)` is
  `EmpiricalProcess.ModelSelectionPenalties.structural_risk_minimization_expectation`, with the
  deterministic penalties of p. 484 and Example 3.5.13 for indicators in the same file.
* Example 3.5.12 (Rademacher penalty) is in `EmpiricalProcess.ModelSelectionRademacher`;
  Example 3.5.13 for VC-subgraph classes in `EmpiricalProcess.ModelSelectionVC`; its
  data-dependent and `Δ₂ₙ` penalties in `EmpiricalProcess.ModelSelectionMassart` and
  `EmpiricalProcess.ModelSelectionEntropyPenalty`.
* Problem 3.5.1 is in `EmpiricalProcess.Statistics.ExponentialTailMaximal`.
* The bounded difference inequality for every class with outer expectations (via
  Problem 2.15.1) is `EmpiricalProcess.BoundedDifferenceOuter.boundedDifferenceSupBound`, so the
  hypothesis `BoundedDifferenceSupBound` can always be discharged. For the single-function
  (Bernstein) step of Theorem 3.5.4, Lemma 2.15.10 with a one-element class is used, as in the
  book, rather than the library's Bernstein inequality.

## Not formalized

* The adaptation discussion (pp. 477–479) and the comparison of Theorem 3.5.11 with 3.5.4 (p. 483).
-/

namespace EmpiricalProcess.ModelSelection

open MeasureTheory Set Real
open scoped ENNReal

/-! ### Problem 3.5.2: Young's inequality for `x ↦ eˣ` -/

/-- **Problem 3.5.2** (p. 486), first inequality: `xy ≤ eˣ + y log y − y` for `x ∈ ℝ`, `y ≥ 0`
(with `0 log 0 = 0`; the book takes `y > 0`). -/
theorem mul_le_exp_add_mul_log_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    x * y ≤ exp x + y * log y - y := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa using (exp_pos x).le
  have h := add_one_le_exp (x - log y)
  rw [exp_sub, exp_log hy] at h
  have h2 : y * (x - log y + 1) ≤ exp x := by
    calc y * (x - log y + 1) ≤ y * (exp x / y) := by gcongr
      _ = exp x := by field_simp
  nlinarith

/-- **Problem 3.5.2** (p. 486), second inequality: `xy ≤ e^{x/2} + 2y log y` for `x ∈ ℝ`,
`y ≥ 0`. In the proof of Theorem 3.5.4 it is used as `Bξ ≤ 2B log B + e^{ξ/2}`. -/
theorem mul_le_exp_half_add_two_mul_mul_log (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    x * y ≤ exp (x / 2) + 2 * y * log y := by
  rcases hy.eq_or_lt with rfl | hy'
  · simpa using (exp_pos _).le
  have h := mul_le_exp_add_mul_log_sub (x / 2) (by positivity : 0 ≤ 2 * y)
  rw [log_mul two_ne_zero hy'.ne'] at h
  have hl : log 2 < 1 := by
    have h2 : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
    simpa using log_lt_log (by norm_num) h2
  have h3 : 0 ≤ y * (1 - log 2) := mul_nonneg hy (by linarith)
  nlinarith

/-- `log⁺ y = log (max y 1)`, the positive part of the logarithm (for `y ≥ 0`). -/
noncomputable def logPos (y : ℝ) : ℝ := log (max y 1)

theorem logPos_nonneg (y : ℝ) : 0 ≤ logPos y := log_nonneg (le_max_right _ _)

theorem log_le_logPos {y : ℝ} (hy : 0 < y) : log y ≤ logPos y :=
  log_le_log hy (le_max_left _ _)

theorem logPos_mono {y z : ℝ} (h : y ≤ z) : logPos y ≤ logPos z :=
  log_le_log (by positivity) (max_le_max h le_rfl)

/-- The form of Problem 3.5.2 used here: `a ξ ≤ 2 a log⁺ a + e^{ξ/2}` for `a ≥ 0`. -/
theorem mul_le_two_mul_logPos_add_exp_half {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    a * ξ ≤ 2 * a * logPos a + exp (ξ / 2) := by
  have h := mul_le_exp_half_add_two_mul_mul_log ξ ha
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using (exp_pos _).le
  have := log_le_logPos ha'
  nlinarith

/-! ### The penalized model-selection estimator (pp. 476–477) -/

variable {Θ K : Type*}

/-- The model-selection estimator of p. 477, with an additive slack `ε` (the book: `ε = 0`,
remarking that the results extend to near minimizers): `θ̂ ∈ Θ_{k̂}` and
`Rₙ(θ̂) + J(k̂) ≤ Rₙ(θ) + J(k) + ε` for every `k` and `θ ∈ Θₖ`, where `Rₙ = ℙₙ m_·` is the
empirical contrast. This is the book's `θ̂ = argmin_{θ ∈ ∪ₖ Θₖ} (ℙₙ m_θ + ∑ₖ J(k) 1_{θ ∈ Θₖ})`. -/
structure IsPenalizedSelector (Θk : K → Set Θ) (Rn : Θ → ℝ) (J : K → ℝ) (ε : ℝ) (kh : K)
    (θh : Θ) : Prop where
  mem : θh ∈ Θk kh
  le : ∀ k, ∀ θ ∈ Θk k, Rn θh + J kh ≤ Rn θ + J k + ε

/-- The two-step definition of p. 477 (`θ̂ₖ` a near minimizer of `Rₙ` over `Θₖ`, then `k̂` a near
minimizer of `Rₙ(θ̂ₖ) + J(k)`) gives a penalized selector, with slack `ε₁ + ε₂`. -/
theorem isPenalizedSelector_of_twoStep {Θk : K → Set Θ} {Rn : Θ → ℝ} {J : K → ℝ}
    {θk : K → Θ} {kh : K} {ε₁ ε₂ : ℝ} (hθk : ∀ k, θk k ∈ Θk k)
    (hmin : ∀ k, ∀ θ ∈ Θk k, Rn (θk k) ≤ Rn θ + ε₁)
    (hk : ∀ k, Rn (θk kh) + J kh ≤ Rn (θk k) + J k + ε₂) :
    IsPenalizedSelector Θk Rn J (ε₁ + ε₂) kh (θk kh) where
  mem := hθk kh
  le k θ hθ := by linarith [hk k, hmin k θ hθ]

/-- The basic inequality **(3.5.10)** (p. 481), for an arbitrary comparison point `θ ∈ Θₖ`
(the book: `θ = θₖ*`): with `Rₙ = R + Z/s` (in the book `R = P m_·`, `Z = 𝔾ₙ m_·`, `s = √n`),
`R(θ̂) ≤ R(θ) + J(k) − J(k̂) + ε + (Z(θ) − Z(θ̂))/s`. The book's further splitting of
`Z(θ) − Z(θ̂)` through `θ̄_{k̂}` is an identity. -/
theorem basic_ineq {Θk : K → Set Θ} {R : Θ → ℝ} {Z : Θ → ℝ} {s : ℝ} {J : K → ℝ} {ε : ℝ}
    {kh : K} {θh : Θ} (h : IsPenalizedSelector Θk (fun θ => R θ + Z θ / s) J ε kh θh) {k : K}
    {θ : Θ} (hθ : θ ∈ Θk k) :
    R θh ≤ R θ + J k - J kh + ε + (Z θ - Z θh) / s := by
  have := h.le k θ hθ
  rw [sub_div]
  linarith

/-! ### Integrating tail bounds for outer expectations -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The layer-cake bound for outer integrals: `E* Y⁺ ≤ ∫₀^∞ P*(Y > t) dt` for an arbitrary
(not necessarily measurable) `Y : Ω → ℝ`. -/
theorem outerLIntegral_ofReal_le_lintegral_measure_lt [IsFiniteMeasure μ] (Y : Ω → ℝ) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (Y ω)) ≤
      ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω} := by
  have hU : Measurable (measurableCover μ fun ω => ENNReal.ofReal (Y ω)) :=
    measurable_measurableCover μ _
  have htail : ∀ t ∈ Ioi (0 : ℝ), μ {ω | ENNReal.ofReal t <
      measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω} = μ {ω | t < Y ω} := by
    intro t ht
    rw [← measure_lt_eq_measure_lt_measurableCover]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, lt_trans (mem_Ioi.1 ht) h⟩⟩
  rw [outerLIntegral_eq_lintegral_measurableCover]
  by_cases htop : μ {ω | measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω = ⊤} = 0
  · have hne : ∀ᵐ ω ∂μ, measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω ≠ ⊤ := by
      rw [ae_iff]; simpa using htop
    have hae : ∀ᵐ ω ∂μ, measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω =
        ENNReal.ofReal (measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω).toReal := by
      filter_upwards [hne] with ω hω
      rw [ENNReal.ofReal_toReal hω]
    rw [lintegral_congr_ae hae, lintegral_eq_lintegral_meas_lt μ
      (Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
      hU.ennreal_toReal.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [← htail t ht]
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases hω' : measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω = ⊤
    · rw [hω'] at hω
      simp only [ENNReal.toReal_top] at hω
      exact absurd hω (not_lt.2 (mem_Ioi.1 ht).le)
    · exact (ENNReal.ofReal_lt_iff_lt_toReal (mem_Ioi.1 ht).le hω').2 hω
  · have hpos : 0 < μ {ω | measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω = ⊤} :=
      pos_iff_ne_zero.2 htop
    have : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω} = ⊤ := by
      refine top_le_iff.1 ?_
      calc (⊤ : ℝ≥0∞) = μ {ω | measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω = ⊤} *
            volume (Ioi (0 : ℝ)) := by rw [Real.volume_Ioi, ENNReal.mul_top hpos.ne']
        _ = ∫⁻ _ in Ioi (0 : ℝ),
            μ {ω | measurableCover μ (fun ω => ENNReal.ofReal (Y ω)) ω = ⊤} :=
          (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun t ht => by
            rw [← htail t ht]
            exact measure_mono fun ω hω => by
              simp only [mem_ofPred_eq] at hω ⊢
              rw [hω]; exact ENNReal.ofReal_lt_top
    rw [this]
    exact le_top

/-- A sub-Gaussian tail integrates to a `1/√n`-type bound: if `P*(Y > a√ξ) ≤ c e^{−ξ}` for every
`ξ > 0`, then `E* Y⁺ ≤ c a √π / 2`. With `a = (B + C)√(2/n)` and `c = 2` this is the last step of
the proof of Theorem 3.5.11 (p. 483). -/
theorem outerLIntegral_ofReal_le_of_tail_sqrt [IsFiniteMeasure μ] (Y : Ω → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c)
    (h : ∀ ξ : ℝ, 0 < ξ → μ {ω | a * √ξ < Y ω} ≤ ENNReal.ofReal (c * exp (-ξ))) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (Y ω)) ≤ ENNReal.ofReal (c * a * √π / 2) := by
  refine (outerLIntegral_ofReal_le_lintegral_measure_lt Y).trans ?_
  have hb : 0 < (a ^ 2)⁻¹ := by positivity
  have hpt : ∀ t ∈ Ioi (0 : ℝ), μ {ω | t < Y ω} ≤
      ENNReal.ofReal (c * exp (-(a ^ 2)⁻¹ * t ^ 2)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hξ : 0 < t ^ 2 / a ^ 2 := by positivity
    have hsq : a * √(t ^ 2 / a ^ 2) = t := by
      rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ a ^ 2), Real.sqrt_sq ht0.le,
        Real.sqrt_sq ha.le]
      field_simp
    have := h _ hξ
    rw [hsq] at this
    convert this using 3
    ring_nf
  have hint : Integrable (fun t : ℝ => c * exp (-(a ^ 2)⁻¹ * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul c
  calc ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω}
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c * exp (-(a ^ 2)⁻¹ * t ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), c * exp (-(a ^ 2)⁻¹ * t ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (Filter.Eventually.of_forall fun t => by positivity)).symm
    _ = ENNReal.ofReal (c * a * √π / 2) := by
        rw [integral_const_mul, integral_gaussian_Ioi, div_inv_eq_mul,
          Real.sqrt_mul pi_pos.le, Real.sqrt_sq ha.le]
        ring_nf

/-- A tail of the form `P*(Y > K e^{ξ/2}) ≤ c e^{−ξ}` (`ξ > 0`) integrates to `E* Y⁺ ≤ (1 + c) K`
(probability measures). With `K = 4/n`, `c = 2` this is the last step of the proof of
Theorem 3.5.4 (p. 482). -/
theorem outerLIntegral_ofReal_le_of_tail_exp_half [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    {Kc c : ℝ} (hK : 0 < Kc) (hc : 0 ≤ c)
    (h : ∀ ξ : ℝ, 0 < ξ → μ {ω | Kc * exp (ξ / 2) < Y ω} ≤ ENNReal.ofReal (c * exp (-ξ))) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (Y ω)) ≤ ENNReal.ofReal ((1 + c) * Kc) := by
  refine (outerLIntegral_ofReal_le_lintegral_measure_lt Y).trans ?_
  have hpt : ∀ t ∈ Ioi Kc, μ {ω | t < Y ω} ≤ ENNReal.ofReal (c * Kc ^ 2 * t ^ (-2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := hK.trans ht
    have hu : 1 < t / Kc := (one_lt_div hK).2 ht
    have hξ : 0 < 2 * log (t / Kc) := by have := log_pos hu; linarith
    have := h _ hξ
    have e1 : Kc * exp (2 * log (t / Kc) / 2) = t := by
      rw [show 2 * log (t / Kc) / 2 = log (t / Kc) by ring, exp_log (by positivity)]
      field_simp
    have e2 : c * exp (-(2 * log (t / Kc))) = c * Kc ^ 2 * t ^ (-2 : ℝ) := by
      rw [exp_neg, show 2 * log (t / Kc) = ((2 : ℕ) : ℝ) * log (t / Kc) by norm_num,
        Real.exp_natCast_mul, exp_log (by positivity), Real.rpow_neg ht0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e1, e2] at this
    exact this
  have hsplit : Ioi (0 : ℝ) = Ioc 0 Kc ∪ Ioi Kc := (Ioc_union_Ioi_eq_Ioi hK.le).symm
  have hint : IntegrableOn (fun t : ℝ => c * Kc ^ 2 * t ^ (-2 : ℝ)) (Ioi Kc) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hK).const_mul _
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Ioc 0 Kc, μ {ω | t < Y ω} ≤ ENNReal.ofReal Kc := by
    calc ∫⁻ t in Ioc 0 Kc, μ {ω | t < Y ω} ≤ ∫⁻ _ in Ioc 0 Kc, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun t _ => prob_le_one
      _ = ENNReal.ofReal Kc := by rw [setLIntegral_const, Real.volume_Ioc, one_mul, sub_zero]
  have h2 : ∫⁻ t in Ioi Kc, μ {ω | t < Y ω} ≤ ENNReal.ofReal (c * Kc) := by
    calc ∫⁻ t in Ioi Kc, μ {ω | t < Y ω}
        ≤ ∫⁻ t in Ioi Kc, ENNReal.ofReal (c * Kc ^ 2 * t ^ (-2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ t in Ioi Kc, c * Kc ^ 2 * t ^ (-2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
              fun t ht => by
                have : 0 < t := hK.trans ht
                positivity))).symm
      _ = ENNReal.ofReal (c * Kc) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hK]
          congr 1
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          field_simp
  calc (∫⁻ t in Ioc 0 Kc, μ {ω | t < Y ω}) + ∫⁻ t in Ioi Kc, μ {ω | t < Y ω}
      ≤ ENNReal.ofReal Kc + ENNReal.ofReal (c * Kc) := add_le_add h1 h2
    _ = ENNReal.ofReal ((1 + c) * Kc) := by
        rw [← ENNReal.ofReal_add hK.le (by positivity)]
        ring_nf

/-- The union bound over a countable family of pairs of events with probabilities at most
`e^{−xₖ−ξ}`, when `∑ₖ e^{−xₖ} ≤ 1`: the union has probability at most `2e^{−ξ}`. -/
theorem measure_iUnion_union_le [Countable K] {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {ξ : ℝ} (A B : K → Set Ω)
    (hA : ∀ k, μ (A k) ≤ ENNReal.ofReal (exp (-(x k + ξ))))
    (hB : ∀ k, μ (B k) ≤ ENNReal.ofReal (exp (-(x k + ξ)))) :
    μ (⋃ k, (A k ∪ B k)) ≤ ENNReal.ofReal (2 * exp (-ξ)) := by
  have he : ∀ k, ENNReal.ofReal (exp (-(x k + ξ))) =
      ENNReal.ofReal (exp (-x k)) * ENNReal.ofReal (exp (-ξ)) := by
    intro k
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  calc μ (⋃ k, (A k ∪ B k)) ≤ ∑' k, μ (A k ∪ B k) := measure_iUnion_le _
    _ ≤ ∑' k, 2 * (ENNReal.ofReal (exp (-x k)) * ENNReal.ofReal (exp (-ξ))) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc μ (A k ∪ B k) ≤ μ (A k) + μ (B k) := measure_union_le _ _
          _ ≤ _ := by rw [two_mul, ← he]; exact add_le_add (hA k) (hB k)
    _ = 2 * ((∑' k, ENNReal.ofReal (exp (-x k))) * ENNReal.ofReal (exp (-ξ))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ 2 * (1 * ENNReal.ofReal (exp (-ξ))) := by gcongr
    _ = ENNReal.ofReal (2 * exp (-ξ)) := by
        rw [one_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- `∑ₖ e^{−xₖ} ≤ 1` forces every `xₖ ≥ 0`. -/
theorem nonneg_of_tsum_exp_neg_le_one {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) (k : K) : 0 ≤ x k := by
  have h1 : ENNReal.ofReal (exp (-x k)) ≤ 1 := (ENNReal.le_tsum k).trans hx
  rw [ENNReal.ofReal_le_one] at h1
  have := (exp_le_one_iff).1 h1
  linarith

end Tail

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a)
      (Real.sqrt_nonneg b)]⟩

/-- A penalized selector for `Rₙ` is one for any `Rₙ'` agreeing with `Rₙ` on the models. -/
theorem IsPenalizedSelector.congr {Θk : K → Set Θ} {Rn Rn' : Θ → ℝ} {J : K → ℝ} {ε : ℝ}
    {kh : K} {θh : Θ} (h : IsPenalizedSelector Θk Rn J ε kh θh)
    (he : ∀ k, ∀ θ ∈ Θk k, Rn θ = Rn' θ) : IsPenalizedSelector Θk Rn' J ε kh θh where
  mem := h.mem
  le k θ hθ := by
    rw [← he _ _ h.mem, ← he _ _ hθ]
    exact h.le k θ hθ

/-! ### Empirical-process helpers -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {n : ℕ}

private theorem ms_empProc_sub {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (y : Fin n → 𝒳) : empProc P (fun x => f x - g x) y = empProc P f y - empProc P g y := by
  simp only [empProc, integral_sub hf hg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem ms_empProc_neg (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    empProc P (fun x => -f x) y = -empProc P f y := by
  simp only [empProc, integral_neg]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem ms_empProc_div (f : 𝒳 → ℝ) (c : ℝ) (y : Fin n → 𝒳) :
    empProc P (fun x => f x / c) y = empProc P f y / c := by
  simp only [empProc, integral_div]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem ms_measurable_empProc {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun y : Fin n → 𝒳 => empProc P f y := by
  unfold empProc
  have hsum : Measurable fun y : Fin n → 𝒳 => ∑ i, (f (y i) - ∫ z, f z ∂P) :=
    Finset.measurable_fun_sum _ fun i _ => (hf.comp (measurable_pi_apply i)).sub_const _
  exact hsum.const_mul (√(n : ℝ))⁻¹

private theorem ms_abs_integral_le [IsProbabilityMeasure P] {f : 𝒳 → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) : |∫ x, f x ∂P| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := P)
    (Filter.Eventually.of_forall fun x => (by simpa [Real.norm_eq_abs] using hf x : ‖f x‖ ≤ B))
  simpa [Real.norm_eq_abs] using this

private theorem ms_integrable_of_abs_le [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem ms_empProc_le [IsProbabilityMeasure P] {f : 𝒳 → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) (y : Fin n → 𝒳) : empProc P f y ≤ √n * (2 * B) := by
  have hint := abs_le.1 (ms_abs_integral_le (P := P) hf)
  unfold empProc
  have hs : ∑ i, (f (y i) - ∫ x, f x ∂P) ≤ n * (2 * B) := by
    calc ∑ i, (f (y i) - ∫ x, f x ∂P) ≤ ∑ _i : Fin n, 2 * B :=
          Finset.sum_le_sum fun i _ => by have := abs_le.1 (hf (y i)); linarith
      _ = n * (2 * B) := by simp
  calc (√n)⁻¹ * ∑ i, (f (y i) - ∫ x, f x ∂P) ≤ (√n)⁻¹ * (n * (2 * B)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = √n * (2 * B) := by
        rcases Nat.eq_zero_or_pos n with rfl | _
        · simp
        rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

private theorem ms_integral_empProc [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Integrable f P) :
    ∫ y, empProc P f y ∂(Measure.pi fun _ : Fin n => P) = 0 := by
  have hmp := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => P) i
  have hii : ∀ i : Fin n, Integrable (fun y : Fin n → 𝒳 => f (y i))
      (Measure.pi fun _ : Fin n => P) := fun i => (hmp i).integrable_comp_of_integrable hf
  have hgi : ∀ i : Fin n, ∫ y, f (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫ x, f x ∂P :=
    fun i => by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [(hmp i).map_eq]; exact hf.aestronglyMeasurable), (hmp i).map_eq]
  unfold empProc
  rw [integral_const_mul, integral_finsetSum]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [integral_sub (hii i) (integrable_const _), hgi i, integral_const]
    simp
  · intro i _
    exact (hii i).sub (integrable_const _)

/-- `ℙₙ f = P f + 𝔾ₙ f / √n` (for `n ≥ 1`). -/
private theorem ms_mean_eq (hn : 0 < n) (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    (n : ℝ)⁻¹ * ∑ i, f (y i) = ∫ x, f x ∂P + empProc P f y / √n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [empProc_eq_sqrt_mul P f y, mul_div_cancel_left₀ _ hs.ne']
  ring

end EmpProc

/-! ### Concentration inequalities of §2.15, as hypotheses

The proofs of §3.5 use §2.15 only through the two statements below, which are stated in full
generality (every class, every `n`) and enter the theorems of this file as explicit hypotheses.
`EmpiricalProcess.Statistics.ModelSelectionConcentration` derives the first from Theorem 2.15.5
(`Talagrand.BousquetBound`) and proves the second for countable classes. -/

section Hypotheses

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Lemma 2.15.10** (p. 368, the simplified form of Talagrand's inequality (2.15.9)) as a
statement about `P` and `n`: for every countable class `F` of measurable functions with
`‖f‖_∞ ≤ M` and `P f² ≤ σ²`, and every `t > 0`,
`Pⁿ(∃ f ∈ F: ½ 𝔾ₙ f > E sup_F 𝔾ₙ + M t/√n + σ√t) ≤ e^{−t}`. The expectation is the Bochner
integral of the (measurable, bounded) supremum. The book derives the lemma from Bousquet's form
of Talagrand's inequality (Theorem 2.15.5); the library states that theorem as the hypothesis
`Talagrand.BousquetBound`, from which `talagrandSimplifiedBound_of_bousquetBound` (in
`ModelSelectionConcentration`) derives this statement; `TalagrandProof.talagrandSimplifiedBound`
proves it for every `P` and `n`. -/
def TalagrandSimplifiedBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) : Prop :=
  ∀ (F : Set (𝒳 → ℝ)) (M σ t : ℝ), F.Countable → (∀ f ∈ F, Measurable f) → 0 ≤ M → 0 ≤ σ →
    0 < t → (∀ f ∈ F, ∀ x, |f x| ≤ M) → (∀ f ∈ F, ∫ x, f x ^ 2 ∂P ≤ σ ^ 2) →
    (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ F, (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P))
          + M * t / √n + σ * √t < empProc P f y / 2} ≤ ENNReal.ofReal (exp (-t))

/-- **Theorem 2.15.1** (p. 365) in its one-sided form (Proposition 2.15.3 applied to the
measurable cover, Problem 2.15.1), as a statement about `P` and `n`: for every class `F` of
measurable functions with range at most `c` (`f x − f x' ≤ c`) and every `t ≥ 0`,
`Pⁿ*(sup_F 𝔾ₙ > E* sup_F 𝔾ₙ + c t) ≤ e^{−2t²}`. The supremum is bounded (by `√n c`), so the
library's `outerExp` is the book's `E*`. For countable `F` this is proved as
`boundedDifferenceSupBound_countable` (in `ModelSelectionConcentration`); for every class it is
proved as `BoundedDifferenceOuter.boundedDifferenceSupBound` (via Problem 2.15.1). -/
def BoundedDifferenceSupBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) : Prop :=
  ∀ (F : Set (𝒳 → ℝ)) (c t : ℝ), (∀ f ∈ F, Measurable f) → 0 ≤ c →
    (∀ f ∈ F, ∀ x x', f x - f x' ≤ c) → 0 ≤ t →
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
          (fun y' => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y') + c * t <
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤ ENNReal.ofReal (exp (-2 * t ^ 2))

end Hypotheses

/-! ### §3.5.2: structural risk minimization (Theorem 3.5.11) -/

section SRM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable K]

/-- **Theorem 3.5.11** (p. 483), abstract tail form. On a probability space, let the empirical
contrast be `Rₙ = R + Z/s` (`R = P m_·`, `Z = 𝔾ₙ m_·`, `s = √n` in the book) and `θ̂ ∈ Θ_{k̂}`
a penalized selector with slack `ε` and (possibly random) penalty `J`. Assume, for numbers `eₖ`
(the book: `eₖ = E* sup_{Θₖ} 𝔾ₙ(−m_θ)`), the concentration bound
`P*(∃ θ ∈ Θₖ: −Z(θ) > eₖ + B√(2xₖ + 2ξ)) ≤ e^{−xₖ−ξ}` (the book derives it from the bounded
difference inequality, `srm_conc_of_boundedDifference`) and the penalty condition
`P*(s J(k) < eₖ + B√(2xₖ) − C√(2ξ)) ≤ e^{−xₖ−ξ}`, with `∑ₖ e^{−xₖ} ≤ 1`. Then for every `k`,
`θ ∈ Θₖ` and `ξ > 0`, `P*(R(θ̂) > R(θ) + J(k) + ε + Z(θ)/s + (B + C)√(2ξ)/s) ≤ 2e^{−ξ}`.
No sign condition on `C` is needed here. -/
theorem srm_tail [IsProbabilityMeasure μ] (Θk : K → Set Θ) (R : Θ → ℝ) (Z : Ω → Θ → ℝ)
    {s : ℝ} (hs : 0 < s) (J : Ω → K → ℝ) (ε : Ω → ℝ) (kh : Ω → K) (θh : Ω → Θ)
    (hsel : ∀ ω, IsPenalizedSelector Θk (fun θ => R θ + Z ω θ / s) (J ω) (ε ω) (kh ω) (θh ω))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) (e : K → ℝ) {B C : ℝ}
    (hB : 0 ≤ B)
    (hconc : ∀ k ξ, 0 < ξ → μ {ω | ∃ θ ∈ Θk k, e k + B * √(2 * x k + 2 * ξ) < -Z ω θ} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    (hpen : ∀ k ξ, 0 < ξ → μ {ω | s * J ω k < e k + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) {ξ : ℝ} (hξ : 0 < ξ) :
    μ {ω | R θ + J ω k + ε ω + Z ω θ / s + (B + C) * √(2 * ξ) / s < R (θh ω)} ≤
      ENNReal.ofReal (2 * exp (-ξ)) := by
  refine le_trans (measure_mono ?_) (measure_iUnion_union_le hx (ξ := ξ) _ _
    (fun k' => hconc k' ξ hξ) (fun k' => hpen k' ξ hξ))
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  by_contra hcon
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon (kh ω)
  have hz := not_lt.1 fun h => h1 (θh ω) ⟨(hsel ω).mem, h⟩
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx (kh ω)
  have hsq := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ 2 * x (kh ω))
    (by positivity : 0 ≤ 2 * ξ)
  have hb := basic_ineq (hsel ω) hθ
  have key : -Z ω (θh ω) ≤ s * J ω (kh ω) + (B + C) * √(2 * ξ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hB]
  have h3 : -Z ω (θh ω) / s ≤ J ω (kh ω) + (B + C) * √(2 * ξ) / s := by
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  have h4 : (Z ω θ - Z ω (θh ω)) / s = Z ω θ / s + -Z ω (θh ω) / s := by ring
  linarith

/-- **Theorem 3.5.11** (p. 483), abstract expectation form: under the hypotheses of `srm_tail`
with `B + C > 0`, `E*(R(θ̂) − R(θ) − J(k) − ε − Z(θ)/s)⁺ ≤ √(2π)(B + C)/s`. The book's
display `E* P(m_θ̂ − m_θ*) ≤ inf_k (P(m_{θₖ*} − m_θ*) + E J(k)) + √(2π)(B + C)/√n` would follow by
taking expectations (`E Z(θ) = E 𝔾ₙ m_θ = 0`, `ε = 0`, integrable `J(k)`); that step, which
needs `E*` of a sum with a possibly unbounded random penalty, is
`ModelSelectionPenalties.structural_risk_minimization_expectation` (countable models, measurable
integrable penalty). -/
theorem srm_outerLIntegral [IsProbabilityMeasure μ] (Θk : K → Set Θ) (R : Θ → ℝ)
    (Z : Ω → Θ → ℝ) {s : ℝ} (hs : 0 < s) (J : Ω → K → ℝ) (ε : Ω → ℝ) (kh : Ω → K)
    (θh : Ω → Θ)
    (hsel : ∀ ω, IsPenalizedSelector Θk (fun θ => R θ + Z ω θ / s) (J ω) (ε ω) (kh ω) (θh ω))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) (e : K → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hBC : 0 < B + C)
    (hconc : ∀ k ξ, 0 < ξ → μ {ω | ∃ θ ∈ Θk k, e k + B * √(2 * x k + 2 * ξ) < -Z ω θ} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    (hpen : ∀ k ξ, 0 < ξ → μ {ω | s * J ω k < e k + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (R (θh ω) - (R θ + J ω k + ε ω + Z ω θ / s))) ≤
      ENNReal.ofReal (√(2 * π) * (B + C) / s) := by
  have ha : 0 < (B + C) * √2 / s := by positivity
  have h := outerLIntegral_ofReal_le_of_tail_sqrt
    (fun ω => R (θh ω) - (R θ + J ω k + ε ω + Z ω θ / s)) ha (by norm_num : (0 : ℝ) ≤ 2)
    (fun ξ hξ => by
      refine le_trans (measure_mono fun ω hω => ?_)
        (srm_tail Θk R Z hs J ε kh θh hsel hx e hB hconc hpen hθ hξ)
      simp only [mem_ofPred_eq] at hω ⊢
      have : (B + C) * √2 / s * √ξ = (B + C) * √(2 * ξ) / s := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      linarith)
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Real.sqrt_mul (by norm_num) π]
  field_simp

/-- The outer mean `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ)` of Theorem 3.5.11, with the supremum written over
the class `{−m_θ : θ ∈ S}`. -/
noncomputable def negContrastSupMean {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (n : ℕ) (S : Set Θ) (m : Θ → 𝒳 → ℝ) : ℝ :=
  outerExp (Measure.pi fun _ : Fin n => P)
    (fun y => ⨆ g : ((fun θ x => -m θ x) '' S), empProc P (g : 𝒳 → ℝ) y)

/-- The concentration hypothesis of `srm_tail` from the bounded difference inequality
(proof of Theorem 3.5.11, p. 483): for `|m_θ| ≤ B` on `S`, with probability at least
`1 − e^{−x−ξ}`, `−𝔾ₙ m_θ ≤ E* sup_S 𝔾ₙ(−m_θ) + B√(2x + 2ξ)` for all `θ ∈ S`. -/
theorem srm_conc_of_boundedDifference {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {n : ℕ} (hBD : BoundedDifferenceSupBound P n) (S : Set Θ)
    {m : Θ → 𝒳 → ℝ} (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) {x ξ : ℝ} (hxξ : 0 ≤ x + ξ) :
    (Measure.pi fun _ : Fin n => P) {y | ∃ θ ∈ S,
      negContrastSupMean P n S m + B * √(2 * x + 2 * ξ) < -empProc P (m θ) y} ≤
      ENNReal.ofReal (exp (-(x + ξ))) := by
  have ht : 0 ≤ √((x + ξ) / 2) := Real.sqrt_nonneg _
  have h := hBD ((fun θ z => -m θ z) '' S) (2 * B) (√((x + ξ) / 2))
    (by rintro f ⟨θ, hθ, rfl⟩; exact (hm θ hθ).neg) (by positivity)
    (by
      rintro f ⟨θ, hθ, rfl⟩ z z'
      have := abs_le.1 (hmB θ hθ z); have := abs_le.1 (hmB θ hθ z')
      simp only; linarith) ht
  have e1 : 2 * B * √((x + ξ) / 2) = B * √(2 * x + 2 * ξ) := by
    rw [show 2 * x + 2 * ξ = 2 ^ 2 * ((x + ξ) / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have e2 : -2 * √((x + ξ) / 2) ^ 2 = -(x + ξ) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [e1, e2] at h
  refine le_trans (measure_mono fun y hy => ?_) h
  obtain ⟨θ, hθ, hlt⟩ := hy
  simp only [mem_ofPred_eq]
  have hbdd : BddAbove (range fun g : ((fun θ z => -m θ z) '' S) =>
      empProc P (g : 𝒳 → ℝ) y) := by
    refine ⟨√n * (2 * B), ?_⟩
    rintro _ ⟨⟨g, θ', hθ', rfl⟩, rfl⟩
    exact ms_empProc_le (fun z => by simpa using hmB θ' hθ' z) y
  have hle : empProc P (fun z => -m θ z) y ≤
      ⨆ g : ((fun θ z => -m θ z) '' S), empProc P (g : 𝒳 → ℝ) y :=
    le_ciSup (f := fun g : ((fun θ z => -m θ z) '' S) => empProc P (g : 𝒳 → ℝ) y) hbdd
      ⟨_, mem_image_of_mem _ hθ⟩
  rw [ms_empProc_neg] at hle
  exact lt_of_lt_of_le hlt hle

/-- **Theorem 3.5.11** (p. 483), the book's setting: `θ̂` a penalized selector for the empirical
contrast `ℙₙ m_θ` over countably many models `Θₖ`, `|m_θ| ≤ B` on the models, and a (possibly
random) penalty `J` with, for some `C > 0` and every `ξ > 0`,
`Pⁿ*(√n J(k) < E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ) − C√(2ξ)) ≤ e^{−xₖ−ξ}`, `∑ₖ e^{−xₖ} ≤ 1`.
Assuming the bounded difference inequality (`BoundedDifferenceSupBound`), for every `k` and every
`θ ∈ Θₖ`, `E*(P m_θ̂ − P m_θ − J(k) − ε − 𝔾ₙ m_θ/√n)⁺ ≤ √(2π)(B + C)/√n`. This is the book's
setting with the conclusion in excess form; the book's display (with `E J(k)`) would follow by
taking expectations (`E 𝔾ₙ m_θ = 0`); this is
`ModelSelectionPenalties.structural_risk_minimization_expectation`. -/
theorem structural_risk_minimization {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (hBD : BoundedDifferenceSupBound P n)
    (Θk : K → Set Θ) (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ}
    (hB : 0 ≤ B) (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B)
    (J : (Fin n → 𝒳) → K → ℝ) (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K)
    (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {C : ℝ} (hC : 0 < C)
    (hpen : ∀ k ξ, 0 < ξ → (Measure.pi fun _ : Fin n => P)
      {y | √n * J y k < negContrastSupMean P n (Θk k) m + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
      (∫ z, m (θh y) z ∂P - (∫ z, m θ z ∂P + J y k + ε y + empProc P (m θ) y / √n))) ≤
      ENNReal.ofReal (√(2 * π) * (B + C) / √n) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine srm_outerLIntegral Θk (fun θ => ∫ z, m θ z ∂P) (fun y θ => empProc P (m θ) y) hs J ε
    kh θh (fun y => (hsel y).congr fun k' θ' _ => ms_mean_eq hn (m θ') y) hx
    (fun k => negContrastSupMean P n (Θk k) m) hB (by linarith) (fun k ξ hξ => ?_) hpen hθ
  exact srm_conc_of_boundedDifference hBD (Θk k) (hm k) hB (hmB k)
    (by linarith [nonneg_of_tsum_exp_neg_le_one hx k])

end SRM

/-! ### §3.5.1: the peeling device (Lemma 3.5.9) -/

section Peeling

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- The peeling bound in the first display of the proof of **Lemma 3.5.9** (p. 480), with the
library's constant `8` (the book: `5`; here the shell `{d < δ}` is weighted like the others):
for a countable index set `S`, `r ≥ 0`, a modulus `φ ≥ 0` on `[δ₀, ∞)` with `φ(δ)/δ`
nonincreasing there, and `E sup_{θ ∈ S, r(θ) < δ} (𝔾ₙ g_θ)⁺ ≤ φ(δ)` for `δ ≥ δ₀`,
`E sup_{θ ∈ S} (𝔾ₙ g_θ)⁺/(r(θ)² + δ²) ≤ 8 φ(δ)/δ²` for every `δ ≥ δ₀`. -/
theorem lintegral_iSup_ratio_le {S : Set Θ} (hS : S.Countable) {g : Θ → 𝒳 → ℝ}
    (hg : ∀ θ ∈ S, Measurable (g θ)) {r : Θ → ℝ} {φ : ℝ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hφ0 : ∀ δ, δ₀ ≤ δ → 0 ≤ φ δ)
    (hφ : ∀ δ δ', δ₀ ≤ δ → δ ≤ δ' → φ δ' / δ' ≤ φ δ / δ)
    (hmod : ∀ δ, δ₀ ≤ δ → ∫⁻ y, ⨆ θ ∈ S ∩ {θ | r θ < δ}, ENNReal.ofReal (empProc P (g θ) y)
      ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ δ))
    {δ : ℝ} (hδ : δ₀ ≤ δ) :
    ∫⁻ y, ⨆ θ ∈ S, ENNReal.ofReal (empProc P (g θ) y / (r θ ^ 2 + δ ^ 2))
      ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (8 * φ δ / δ ^ 2) := by
  have hδ0 : 0 < δ := hδ₀.trans_le hδ
  have hUm : ∀ j : ℕ, Measurable fun y : Fin n → 𝒳 =>
      ⨆ θ ∈ S ∩ {θ | r θ < 2 ^ j * δ}, ENNReal.ofReal (empProc P (g θ) y) := fun j =>
    Measurable.biSup _ (hS.mono inter_subset_left) fun θ hθ =>
      ENNReal.measurable_ofReal.comp (ms_measurable_empProc (hg θ hθ.1))
  have hw0 : ∀ j : ℕ, 0 ≤ 4 / δ ^ 2 * (1 / 4 : ℝ) ^ j := fun j => by positivity
  -- the pointwise peeling inequality
  have hpt : ∀ y : Fin n → 𝒳,
      ⨆ θ ∈ S, ENNReal.ofReal (empProc P (g θ) y / (r θ ^ 2 + δ ^ 2)) ≤
      ∑' j : ℕ, ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j) *
        ⨆ θ ∈ S ∩ {θ | r θ < 2 ^ j * δ}, ENNReal.ofReal (empProc P (g θ) y) := by
    intro y
    refine iSup₂_le fun θ hθ => ?_
    have hex : ∃ j : ℕ, r θ < 2 ^ j * δ := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r θ / δ) (by norm_num : (1 : ℝ) < 2)
      exact ⟨j, by rwa [div_lt_iff₀ hδ0] at hj⟩
    classical
    have hjr : r θ < 2 ^ Nat.find hex * δ := Nat.find_spec hex
    have hc : 0 < r θ ^ 2 + δ ^ 2 := by positivity
    have hw : 1 / (r θ ^ 2 + δ ^ 2) ≤ 4 / δ ^ 2 * (1 / 4 : ℝ) ^ Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, pow_zero, mul_one, div_le_div_iff₀ hc (by positivity)]
        nlinarith [sq_nonneg (r θ), sq_nonneg δ]
      · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
        have hmin : ¬ r θ < 2 ^ i * δ := Nat.find_min hex (by omega)
        have h4 : (2 : ℝ) ^ i * δ ≤ r θ := not_lt.1 hmin
        have h5 : ((2 : ℝ) ^ i * δ) ^ 2 ≤ r θ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        have h6 : (1 / 4 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm i 2, pow_mul, ← mul_pow]; norm_num
        have h7 : 0 ≤ (1 / 4 : ℝ) ^ i := by positivity
        have h8 : (1 / 4 : ℝ) ^ i * (((2 : ℝ) ^ i * δ) ^ 2) = δ ^ 2 := by
          rw [mul_pow, ← mul_assoc, h6, one_mul]
        have h9 := mul_le_mul_of_nonneg_left h5 h7
        have key : δ ^ 2 ≤ (1 / 4 : ℝ) ^ i * (r θ ^ 2 + δ ^ 2) := by
          nlinarith [mul_nonneg h7 (sq_nonneg δ)]
        rw [hi]
        calc 1 / (r θ ^ 2 + δ ^ 2) ≤ (1 / 4 : ℝ) ^ i / δ ^ 2 := by
              rw [div_le_div_iff₀ hc (by positivity)]; linarith
          _ = 4 / δ ^ 2 * (1 / 4 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
    refine le_trans ?_ (ENNReal.le_tsum (Nat.find hex))
    by_cases hG : empProc P (g θ) y ≤ 0
    · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hG hc.le)]
      exact zero_le
    rw [not_le] at hG
    calc ENNReal.ofReal (empProc P (g θ) y / (r θ ^ 2 + δ ^ 2))
        ≤ ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ Nat.find hex * empProc P (g θ) y) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_eq_mul_one_div, mul_comm]
          exact mul_le_mul_of_nonneg_right hw hG.le
      _ = ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ Nat.find hex) *
          ENNReal.ofReal (empProc P (g θ) y) := ENNReal.ofReal_mul (hw0 _)
      _ ≤ _ := by gcongr; exact le_iSup₂_of_le θ ⟨hθ, hjr⟩ le_rfl
  -- integrate
  have hterm : ∀ j : ℕ, ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j) *
      ∫⁻ y, ⨆ θ ∈ S ∩ {θ | r θ < 2 ^ j * δ}, ENNReal.ofReal (empProc P (g θ) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (4 * φ δ / δ ^ 2 * (1 / 2 : ℝ) ^ j) := by
    intro j
    have hj1 : δ ≤ 2 ^ j * δ := le_mul_of_one_le_left hδ0.le (one_le_pow₀ (by norm_num))
    have hφj : φ (2 ^ j * δ) ≤ 2 ^ j * φ δ := by
      have h := hφ δ (2 ^ j * δ) hδ hj1
      rw [div_le_div_iff₀ (by positivity) hδ0] at h
      nlinarith
    calc _ ≤ ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j) * ENNReal.ofReal (φ (2 ^ j * δ)) :=
          by gcongr; exact hmod _ (hδ.trans hj1)
      _ = ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j * φ (2 ^ j * δ)) :=
          (ENNReal.ofReal_mul (hw0 j)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 4 / δ ^ 2 * (1 / 4 : ℝ) ^ j * φ (2 ^ j * δ)
              ≤ 4 / δ ^ 2 * (1 / 4 : ℝ) ^ j * (2 ^ j * φ δ) :=
                mul_le_mul_of_nonneg_left hφj (hw0 j)
            _ = 4 * φ δ / δ ^ 2 * ((1 / 4 : ℝ) ^ j * 2 ^ j) := by ring
            _ = 4 * φ δ / δ ^ 2 * (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hφδ := hφ0 δ hδ
  calc _ ≤ ∫⁻ y, ∑' j : ℕ, ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j) *
        ⨆ θ ∈ S ∩ {θ | r θ < 2 ^ j * δ}, ENNReal.ofReal (empProc P (g θ) y)
        ∂(Measure.pi fun _ : Fin n => P) := lintegral_mono hpt
    _ = ∑' j : ℕ, ENNReal.ofReal (4 / δ ^ 2 * (1 / 4 : ℝ) ^ j) *
        ∫⁻ y, ⨆ θ ∈ S ∩ {θ | r θ < 2 ^ j * δ}, ENNReal.ofReal (empProc P (g θ) y)
          ∂(Measure.pi fun _ : Fin n => P) := by
        rw [lintegral_tsum fun j => ((hUm j).const_mul _).aemeasurable]
        congr 1
        funext j
        exact lintegral_const_mul _ (hUm j)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (4 * φ δ / δ ^ 2 * (1 / 2 : ℝ) ^ j) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (8 * φ δ / δ ^ 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        ring_nf

private theorem ms_ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- **Lemma 3.5.9** (p. 480), the ratio form of the peeling device, in the library's general form
and with explicit constants. Let `S` be countable (the book: separable processes), `g_θ`
measurable with `|g_θ| ≤ b` and `P g_θ² ≤ r(θ)²`, `r ≥ 0` (the book: `g_θ = m_θ − m_θ₀`,
`b = 2B`, `r(θ) = d(θ, θ₀)`). Let `φ ≥ 0` on `[δ₀, ∞)` with `φ(δ)/δ` nonincreasing there and
`E sup_{θ ∈ S, r(θ) < δ} (𝔾ₙ g_θ)⁺ ≤ φ(δ)` for `δ ≥ δ₀`, and let `φ(δ₀) ≤ D √n δ₀²` and
`0 < η ≤ D`. Assuming Lemma 2.15.10 (`TalagrandSimplifiedBound`), for every `t > 0`, with
probability at least `1 − e^{−t}`, for all `θ ∈ S`,
`n^{−1/2} 𝔾ₙ g_θ ≤ 20 η r(θ)² + 60 (δ₀² D²/η + (b + 1/η) t/n)`.

The book's display has `φ(δₙ) ≤ D² √n δₙ²` and the term `δₙ² D/η`; with these the last step of
its proof (`φ(δ)/δ² ≤ √n η` for `δ > δₙ D/η`) fails unless `D ≤ 1`. The form used in the proof
of Theorem 3.5.4 (with `δ²_{n,k} C_k D_k²/η`, after (3.5.1)) is the one proved here; for
`D ≤ 1` the printed form follows from it up to constants. The book's `η < D` is relaxed to
`η ≤ D`. The book's constant `1/135` becomes `20` and `60` (the library's constants). -/
theorem peeling_ratio (hT : TalagrandSimplifiedBound P n) (hn : 0 < n) {S : Set Θ}
    (hS : S.Countable) {g : Θ → 𝒳 → ℝ} (hg : ∀ θ ∈ S, Measurable (g θ)) {b : ℝ} (hb : 0 ≤ b)
    (hgb : ∀ θ ∈ S, ∀ z, |g θ z| ≤ b) {r : Θ → ℝ}
    (hgr : ∀ θ ∈ S, ∫ z, g θ z ^ 2 ∂P ≤ r θ ^ 2) {φ : ℝ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hφ0 : ∀ δ, δ₀ ≤ δ → 0 ≤ φ δ) (hφ : ∀ δ δ', δ₀ ≤ δ → δ ≤ δ' → φ δ' / δ' ≤ φ δ / δ)
    (hmod : ∀ δ, δ₀ ≤ δ → ∫⁻ y, ⨆ θ ∈ S ∩ {θ | r θ < δ}, ENNReal.ofReal (empProc P (g θ) y)
      ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ δ))
    {D η t : ℝ} (hD : φ δ₀ ≤ D * √n * δ₀ ^ 2) (hη : 0 < η) (hηD : η ≤ D) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => P) {y | ∃ θ ∈ S, 20 * η * r θ ^ 2 +
      60 * (δ₀ ^ 2 * D ^ 2 / η + (b + 1 / η) * t / n) < empProc P (g θ) y / √n} ≤
      ENNReal.ofReal (exp (-t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hD0 : 0 < D := hη.trans_le hηD
  -- the radius `δ = δ₀ D/η + √(bt/(nη)) + √t/(√n η)`
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = δ₀ * D / η := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = √(b * t / (n * η)) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = √t / (√n * η) := ⟨_, rfl⟩
  have ha1pos : 0 < a1 := by rw [ha1]; positivity
  have ha2nn : 0 ≤ a2 := by rw [ha2]; exact Real.sqrt_nonneg _
  have ha3pos : 0 < a3 := by rw [ha3]; have := Real.sqrt_pos.2 ht; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = a1 + a2 + a3 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hδ₀δ : δ₀ ≤ δ := by
    have : δ₀ ≤ a1 := by
      rw [ha1, le_div_iff₀ hη]; exact mul_le_mul_of_nonneg_left hηD hδ₀.le
    rw [hδdef]; linarith
  -- (i) `φ(δ) ≤ √n η δ²`
  have hφδ : φ δ ≤ √n * η * δ ^ 2 := by
    have h1 := hφ δ₀ δ le_rfl hδ₀δ
    have h2 : φ δ₀ / δ₀ ≤ D * √n * δ₀ := by rw [div_le_iff₀ hδ₀]; nlinarith
    have h3 : φ δ ≤ δ * (D * √n * δ₀) := by
      have := h1.trans h2; rwa [div_le_iff₀ hδpos, mul_comm] at this
    have h4 : D * δ₀ ≤ η * δ := by
      have e : D * δ₀ = η * a1 := by rw [ha1]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left (by rw [hδdef]; linarith) hη.le
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ δ * √n)
    linarith
  -- (ii) `b t ≤ n η δ²`
  have hbt : b * t ≤ n * η * δ ^ 2 := by
    have h1 : a2 ^ 2 = b * t / (n * η) := by rw [ha2, Real.sq_sqrt (by positivity)]
    have h2 : a2 ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ ha2nn (by rw [hδdef]; linarith) 2
    rw [h1, div_le_iff₀ (by positivity)] at h2
    linarith
  -- (iii) `√t ≤ √n η δ`
  have hst : √t ≤ √n * η * δ := by
    have h1 : a3 ≤ δ := by rw [hδdef]; linarith
    rw [ha3, div_le_iff₀ (by positivity)] at h1
    linarith
  -- the expected supremum of the normalized class
  have hE : (∫ y', (⨆ f : ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S),
      empProc P (f : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) ≤ 8 * φ δ / δ ^ 2 := by
    have hpe := lintegral_iSup_ratio_le (P := P) (n := n) hS hg hδ₀ hφ0 hφ hmod hδ₀δ
    have h8 : 0 ≤ 8 * φ δ / δ ^ 2 := by have := hφ0 δ hδ₀δ; positivity
    have hpt : ∀ y' : Fin n → 𝒳, ENNReal.ofReal
        (max (⨆ f : ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S),
        empProc P (f : 𝒳 → ℝ) y') 0) ≤
        ⨆ θ ∈ S, ENNReal.ofReal (empProc P (g θ) y' / (r θ ^ 2 + δ ^ 2)) := by
      intro y'
      rw [ms_ofReal_max_zero]
      by_cases hX : (⨆ θ ∈ S, ENNReal.ofReal (empProc P (g θ) y' / (r θ ^ 2 + δ ^ 2))) = ⊤
      · rw [hX]; exact le_top
      rcases isEmpty_or_nonempty ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S) with hFe | hFe
      · rw [Real.iSup_of_isEmpty, ENNReal.ofReal_zero]; exact zero_le
      · rw [← ENNReal.ofReal_toReal hX]
        refine ENNReal.ofReal_le_ofReal (ciSup_le fun f => ?_)
        obtain ⟨f, θ, hθ, rfl⟩ := f
        rw [ms_empProc_div]
        calc empProc P (g θ) y' / (r θ ^ 2 + δ ^ 2)
            ≤ (ENNReal.ofReal (empProc P (g θ) y' / (r θ ^ 2 + δ ^ 2))).toReal := by
              rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
          _ ≤ _ := ENNReal.toReal_mono hX (le_iSup₂_of_le θ hθ le_rfl)
    by_cases hint : Integrable (fun y' => ⨆ f : ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S),
        empProc P (f : 𝒳 → ℝ) y') (Measure.pi fun _ : Fin n => P)
    · calc _ ≤ ∫ y', max (⨆ f : ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S),
            empProc P (f : 𝒳 → ℝ) y') 0 ∂(Measure.pi fun _ : Fin n => P) :=
            integral_mono hint hint.pos_part fun y' => le_max_left _ _
        _ = (∫⁻ y', ENNReal.ofReal (max (⨆ f : ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S),
            empProc P (f : 𝒳 → ℝ) y') 0) ∂(Measure.pi fun _ : Fin n => P)).toReal :=
            integral_eq_lintegral_of_nonneg_ae
              (Filter.Eventually.of_forall fun y' => le_max_right _ _)
              hint.pos_part.aestronglyMeasurable
        _ ≤ (ENNReal.ofReal (8 * φ δ / δ ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lintegral_mono hpt).trans hpe)
        _ = 8 * φ δ / δ ^ 2 := ENNReal.toReal_ofReal h8
    · rw [integral_undef hint]; exact h8
  -- apply Lemma 2.15.10 to `{g_θ / (r(θ)² + δ²)}` with `M = b/δ²`, `σ = 1/δ`
  have hTal := hT ((fun θ z => g θ z / (r θ ^ 2 + δ ^ 2)) '' S) (b / δ ^ 2) (1 / δ) t
    (hS.image _) (by rintro f ⟨θ, hθ, rfl⟩; exact (hg θ hθ).div_const _) (by positivity)
    (by positivity) ht
    (by
      rintro f ⟨θ, hθ, rfl⟩ z
      have hc : 0 < r θ ^ 2 + δ ^ 2 := by positivity
      rw [abs_div, abs_of_pos hc]
      exact div_le_div₀ hb (hgb θ hθ z) (by positivity) (by nlinarith [sq_nonneg (r θ)]))
    (by
      rintro f ⟨θ, hθ, rfl⟩
      have hc : 0 < r θ ^ 2 + δ ^ 2 := by positivity
      simp_rw [div_pow]
      rw [integral_div]
      calc (∫ z, g θ z ^ 2 ∂P) / (r θ ^ 2 + δ ^ 2) ^ 2 ≤ r θ ^ 2 / (r θ ^ 2 + δ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right (hgr θ hθ) (by positivity)
        _ ≤ 1 / δ ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (r θ ^ 2), sq_nonneg (δ ^ 2),
              mul_nonneg (sq_nonneg (r θ)) (sq_nonneg δ)]
        _ = 1 ^ 2 / δ ^ 2 := by ring)
  refine le_trans (measure_mono fun y hy => ?_) hTal
  obtain ⟨θ, hθ, hlt⟩ := hy
  refine ⟨fun z => g θ z / (r θ ^ 2 + δ ^ 2), mem_image_of_mem _ hθ, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  rw [ms_empProc_div] at hcon
  have hc : 0 < r θ ^ 2 + δ ^ 2 := by positivity
  have h1 : 8 * φ δ / δ ^ 2 ≤ 8 * (√n * η) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hφδ]
  have h2 : b / δ ^ 2 * t / √n ≤ √n * η := by
    have e : b / δ ^ 2 * t / √n = b * t / (δ ^ 2 * √n) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    calc b * t ≤ n * η * δ ^ 2 := hbt
      _ = √n * η * (δ ^ 2 * √n) := by linear_combination -(η * δ ^ 2) * hsn2
  have h3 : 1 / δ * √t ≤ √n * η := by
    rw [one_div_mul_eq_div, div_le_iff₀ hδpos]; linarith
  have h4 : empProc P (g θ) y / (r θ ^ 2 + δ ^ 2) ≤ 20 * (√n * η) := by linarith
  rw [div_le_iff₀ hc] at h4
  have h5 : empProc P (g θ) y / √n ≤ 20 * η * (r θ ^ 2 + δ ^ 2) := by
    rw [div_le_iff₀ hsn]; linarith
  -- `δ² ≤ 3(a1² + a2² + a3²)` and the final constants
  have hδsq : δ ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    rw [hδdef]; nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a1 - a3)]
  have he : 20 * η * (3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) =
      60 * (δ₀ ^ 2 * D ^ 2 / η + (b + 1 / η) * t / n) := by
    rw [ha1, ha2, ha3]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ b * t / (n * η) by positivity), Real.sq_sqrt ht.le,
      Real.sq_sqrt hn'.le]
    field_simp
    ring
  have h6 := mul_le_mul_of_nonneg_left hδsq (by positivity : (0 : ℝ) ≤ 20 * η)
  linarith

end Peeling

/-! ### §3.5.1: the oracle inequality (Theorem 3.5.4) -/

section Oracle

private theorem ms_log_le_ten : log 9882 ≤ 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h10 : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h10]
  have : (2.7 : ℝ) ^ 10 ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  norm_num at this ⊢
  linarith

private theorem ms_logPos_mul_le (y : ℝ) : logPos (9882 * y) ≤ 10 + logPos y := by
  unfold logPos
  have h1 : max (9882 * y) 1 ≤ 9882 * max y 1 :=
    max_le (by nlinarith [le_max_left y 1]) (by nlinarith [le_max_right y 1])
  calc log (max (9882 * y) 1) ≤ log (9882 * max y 1) :=
        log_le_log (lt_max_of_lt_right one_pos) h1
    _ = log 9882 + log (max y 1) :=
        log_mul (by norm_num) (lt_max_of_lt_right one_pos).ne'
    _ ≤ 10 + log (max y 1) := by linarith [ms_log_le_ten]

/-- The penalty arithmetic at the end of the proof of Theorem 3.5.4 (p. 482), with the library's
constants: the terms charged to one model are at most `200000` times the penalty scale. -/
private theorem ms_pen_le {B C D δ x n : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 0 < C)
    (hx : 0 ≤ x) :
    9720 * δ ^ 2 * (C * D ^ 2 + C⁻¹) + ((124 * B + 10044 * C) * x
      + 2 * (122 * B + 9882 * C) * logPos (122 * B + 9882 * C)) / n ≤
    200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹) + (B + C) * (x + logPos (B + C) + 1) / n) := by
  have hBC : 0 ≤ B + C := by linarith
  have ha : 122 * B + 9882 * C ≤ 9882 * (B + C) := by linarith
  have hlp := logPos_mono ha
  have hlp2 := ms_logPos_mul_le (B + C)
  have hl0 := logPos_nonneg (122 * B + 9882 * C)
  have hl1 := logPos_nonneg (B + C)
  have h1 : (122 * B + 9882 * C) * logPos (122 * B + 9882 * C) ≤
      9882 * (B + C) * (10 + logPos (B + C)) :=
    mul_le_mul ha (hlp.trans hlp2) hl0 (by positivity)
  have h2 : (124 * B + 10044 * C) * x ≤ 200000 * ((B + C) * x) := by nlinarith
  have h3 : 0 ≤ δ ^ 2 * (C * D ^ 2 + C⁻¹) := by positivity
  have h4 : (124 * B + 10044 * C) * x + 2 * (122 * B + 9882 * C) * logPos (122 * B + 9882 * C)
      ≤ 200000 * ((B + C) * (x + logPos (B + C) + 1)) := by
    nlinarith [mul_nonneg hBC hl1]
  have h5 := div_le_div_of_nonneg_right h4 hn.le
  have e : 200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹) + (B + C) * (x + logPos (B + C) + 1) / n) =
      200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹)) +
        200000 * ((B + C) * (x + logPos (B + C) + 1)) / n := by ring
  rw [e]
  nlinarith [h3]

private theorem ms_two_mul_le (a v : ℝ) {c : ℝ} (hc : 0 < c) :
    2 * a * v ≤ a ^ 2 / c + c * v ^ 2 := by
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  nlinarith [sq_nonneg (a - c * v)]

private theorem ms_max_sq_le (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg a]
  · rw [max_eq_left h]; nlinarith [sq_nonneg b]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace Θ] [Countable K]

/-- **Theorem 3.5.4** (oracle inequality, p. 478), tail form with explicit constants.

Setting: `Θ` a pseudometric space, countably many countable models `Θₖ ⊆ Θ` (the book: separable
processes), measurable `m_θ`, a point `θ*` (the book: the minimizer of `P m_θ`; only (3.5.7) is
used) and projections `θ̄ₖ ∈ Θₖ` of `θ*` onto `Θₖ` (3.5.3). Hypotheses: (3.5.5)
`P(m_θ − m_θ')² ≤ d²(θ, θ')` on the models; (3.5.6) `|m_θ| ≤ Bₖ` on `Θₖ`; (3.5.7)
`d²(θ, θ*) ≤ Cₖ P(m_θ − m_θ*)` on `Θₖ`; (3.5.8)
`E sup_{θ ∈ Θₖ, d(θ, θ̄ₖ) < δ} (𝔾ₙ(m_θ̄ₖ − m_θ))⁺ ≤ φₖ(δ)` for `δ ≥ δₖ`, with `φₖ ≥ 0` and
`φₖ(δ)/δ` nonincreasing on `[δₖ, ∞)`; (3.5.1) `φₖ(δₖ) ≤ Dₖ √n δₖ²`; `∑ₖ e^{−xₖ} ≤ 1` with
`(xₖ, Bₖ)` and `(xₖ, Cₖ)` co-monotone; and a (possibly random) penalty
`J(k) ≥ 200000 (δₖ² (Cₖ Dₖ² + Cₖ⁻¹) + (Bₖ + Cₖ)(xₖ + log⁺(Bₖ + Cₖ) + 1)/n)`.
Assuming Lemma 2.15.10 (`TalagrandSimplifiedBound`), for every penalized selector `θ̂` with
slack `ε`, every `k`, every `θ ∈ Θₖ` (the book: `θ = θₖ*`) and every `ξ > 0`,
`Pⁿ*(P(m_θ̂ − m_θ*) > 3 P(m_θ − m_θ*) + 4 J(k) + 2ε + 4 e^{ξ/2}/n) ≤ 2 e^{−ξ}`.

The constants `200000`, `3`, `4`, `2` are the library's (the book's `≲`); `η = 1/162` in the
proof. The penalty contains `Cₖ⁻¹ δₖ²` besides the book's `Cₖ Dₖ² δₖ²`: the book applies
Lemma 3.5.9 with `η/Cₖ` in place of `η`, which needs `η/Cₖ < Dₖ` (here `≤`), not checked
there; here `Dₖ` is replaced by `max(Dₖ, η/Cₖ)`. For `Cₖ Dₖ ≥ 1` the extra term is at most the
book's. The book's `log(Bₖ + Cₖ)` is replaced by `log⁺(Bₖ + Cₖ) + 1`: `log(Bₖ + Cₖ)` is negative
when `Bₖ + Cₖ < 1`, and then the book's penalty need not dominate the terms
`(Bₖ + Cₖ/η) log(Bₖ + Cₖ/η)/n` of its proof; the `+1` also covers `(Bₖ + Cₖ) log(1/η)/n`.

The bound holds for each fixed `(k, θ)`; the book's last display states it on one event of
probability `1 − 2e^{−ξ}` simultaneously for all `k`; that form is
`ModelSelectionOracleUniform.oracle_inequality_tail_uniform` (the expectation bound needs only
the fixed-`(k, θ)` form). -/
theorem oracle_inequality_tail (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hT : TalagrandSimplifiedBound P n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : (Fin n → 𝒳) → K → ℝ)
    (hJ : ∀ y k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J y k)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {k : K} {θc : Θ} (hθc : θc ∈ Θk k) {ξ : ℝ} (hξ : 0 < ξ) :
    (Measure.pi fun _ : Fin n => P) {y | 3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J y k +
      2 * ε y + 4 * exp (ξ / 2) / n < ∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P} ≤
      ENNReal.ofReal (2 * exp (-ξ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx
  have hint : ∀ k', ∀ θ ∈ Θk k', Integrable (m θ) P := fun k' θ hθ =>
    ms_integrable_of_abs_le (hm k' θ hθ) (hmB k' θ hθ)
  -- the exceptional events: Bernstein (Lemma 2.15.10 for one function) and Lemma 3.5.9
  obtain ⟨Aset, hAset⟩ : ∃ A : K → Set (Fin n → 𝒳), A = fun k' =>
      {y | ∃ f ∈ ({fun z => m θc z - m (θb k') z} : Set (𝒳 → ℝ)),
        (∫ y', (⨆ g : ({fun z => m θc z - m (θb k') z} : Set (𝒳 → ℝ)),
          empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) +
        (B k + B k') * (x k' + ξ) / √n + (dist θc θs + dist (θb k') θs) * √(x k' + ξ) <
        empProc P f y / 2} := ⟨_, rfl⟩
  obtain ⟨Bset, hBset⟩ : ∃ A : K → Set (Fin n → 𝒳), A = fun k' =>
      {y | ∃ θ ∈ Θk k', 20 * (1 / 162 / C k') * dist θ (θb k') ^ 2 +
        60 * (δ k' ^ 2 * max (D k') (1 / 162 / C k') ^ 2 / (1 / 162 / C k') +
          (2 * B k' + 1 / (1 / 162 / C k')) * (x k' + ξ) / n) <
        empProc P (fun z => m (θb k') z - m θ z) y / √n} := ⟨_, rfl⟩
  have hA : ∀ k', (Measure.pi fun _ : Fin n => P) (Aset k') ≤
      ENNReal.ofReal (exp (-(x k' + ξ))) := by
    intro k'
    rw [hAset]
    refine hT _ _ _ _ (countable_singleton _) ?_ (by linarith [hB0 k, hB0 k']) (by positivity)
      (by linarith [hx0 k']) ?_ ?_
    · rintro f rfl; exact (hm k θc hθc).sub (hm k' _ (hθb k'))
    · rintro f rfl z
      calc |m θc z - m (θb k') z| ≤ |m θc z| + |m (θb k') z| := abs_sub _ _
        _ ≤ B k + B k' := add_le_add (hmB k θc hθc z) (hmB k' _ (hθb k') z)
    · rintro f rfl
      calc ∫ z, (m θc z - m (θb k') z) ^ 2 ∂P ≤ dist θc (θb k') ^ 2 :=
            hL2 k k' θc hθc _ (hθb k')
        _ ≤ (dist θc θs + dist (θb k') θs) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 2
  have hBs : ∀ k', (Measure.pi fun _ : Fin n => P) (Bset k') ≤
      ENNReal.ofReal (exp (-(x k' + ξ))) := by
    intro k'
    rw [hBset]
    have hC := hC0 k'
    exact peeling_ratio hT hn (hΘc k') (g := fun θ z => m (θb k') z - m θ z)
      (fun θ hθ => (hm k' _ (hθb k')).sub (hm k' θ hθ)) (by linarith [hB0 k'] : 0 ≤ 2 * B k')
      (fun θ hθ z => by
        calc |m (θb k') z - m θ z| ≤ |m (θb k') z| + |m θ z| := abs_sub _ _
          _ ≤ 2 * B k' := by linarith [hmB k' _ (hθb k') z, hmB k' θ hθ z])
      (fun θ hθ => by
        calc ∫ z, (m (θb k') z - m θ z) ^ 2 ∂P ≤ dist (θb k') θ ^ 2 :=
              hL2 k' k' _ (hθb k') θ hθ
          _ = dist θ (θb k') ^ 2 := by rw [dist_comm])
      (hδ0 k') (hφ0 k') (hφ k') (hmod k')
      (le_trans (hrate k') (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left (D k') (1 / 162 / C k')) (Real.sqrt_nonneg _)) (sq_nonneg _)))
      (by positivity) (le_max_right _ _) (by linarith [hx0 k'])
  refine le_trans (measure_mono ?_) (measure_iUnion_union_le hx Aset Bset hA hBs)
  intro y hy
  simp only [mem_ofPred_eq] at hy
  by_contra hcon
  have hyA : y ∉ Aset (kh y) := fun h => hcon (mem_iUnion.2 ⟨kh y, Or.inl h⟩)
  have hyB : y ∉ Bset (kh y) := fun h => hcon (mem_iUnion.2 ⟨kh y, Or.inr h⟩)
  rw [hAset] at hyA
  rw [hBset] at hyB
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hyA hyB
  have hthm : θh y ∈ Θk (kh y) := (hsel y).mem
  have hA1 := hyA _ (mem_singleton _)
  have hB1 := hyB _ hthm
  -- `E 𝔾ₙ f = 0` for the single function
  have hE0 : (∫ y', (⨆ g : ({fun z => m θc z - m (θb (kh y)) z} : Set (𝒳 → ℝ)),
      empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) = 0 := by
    have e : (fun y' : Fin n → 𝒳 => ⨆ g : ({fun z => m θc z - m (θb (kh y)) z} :
        Set (𝒳 → ℝ)),
        empProc P (g : 𝒳 → ℝ) y') =
        fun y' : Fin n → 𝒳 => empProc P (fun z => m θc z - m (θb (kh y)) z) y' :=
      funext fun y' => ciSup_unique
    rw [e]
    exact ms_integral_empProc ((hint k θc hθc).sub (hint _ _ (hθb (kh y))))
  rw [hE0, zero_add] at hA1
  -- the basic inequality (3.5.10)
  have hsel' : IsPenalizedSelector Θk (fun θ => (∫ z, m θ z ∂P) + empProc P (m θ) y / √n)
      (J y) (ε y) (kh y) (θh y) :=
    (hsel y).congr fun k' θ' _ => ms_mean_eq hn (m θ') y
  have hb := basic_ineq (R := fun θ => ∫ z, m θ z ∂P) (Z := fun θ => empProc P (m θ) y)
    (s := √n) hsel' hθc
  have e1 := ms_empProc_sub (n := n) (hint k θc hθc) (hint _ _ (hθb (kh y))) y
  have e2 := ms_empProc_sub (n := n) (hint _ _ (hθb (kh y))) (hint _ _ hthm) y
  have hsplit : (empProc P (m θc) y - empProc P (m (θh y)) y) / √n =
      empProc P (fun z => m θc z - m (θb (kh y)) z) y / √n +
        empProc P (fun z => m (θb (kh y)) z - m (θh y) z) y / √n := by
    rw [e1, e2]; ring
  -- abbreviations
  set kk := kh y with hkk
  set th := θh y with hth
  set L := ∫ z, m th z ∂P - ∫ z, m θs z ∂P with hL
  set L0 := ∫ z, m θc z ∂P - ∫ z, m θs z ∂P with hL0
  set W := (x kk + ξ) / n with hW
  set v := √(x kk + ξ) / √n with hv
  have hxk := hx0 kk
  have hxk' := hx0 k
  have hCk' := hC0 k
  have hCh := hC0 kk
  have hBk := hB0 k
  have hBh := hB0 kk
  have hv2 : v ^ 2 = W := by
    rw [hv, hW, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn'.le]
  have hd0 : dist θc θs ^ 2 ≤ C k * L0 := hCk k θc hθc
  have hdh : dist th θs ^ 2 ≤ C kk * L := hCk kk th hthm
  have hdb : dist (θb kk) θs ≤ dist th θs := hproj kk th hthm
  have hL0nn : 0 ≤ L0 := by
    have := sq_nonneg (dist θc θs)
    by_contra h
    rw [not_le] at h
    linarith [mul_neg_of_pos_of_neg hCk' h]
  -- the Bernstein term
  have hT1 : empProc P (fun z => m θc z - m (θb kk) z) y / √n ≤
      2 * (B k + B kk) * W + 2 * (dist θc θs + dist (θb kk) θs) * v := by
    calc empProc P (fun z => m θc z - m (θb kk) z) y / √n
        = empProc P (fun z => m θc z - m (θb kk) z) y / 2 * 2 / √n := by ring
      _ ≤ ((B k + B kk) * (x kk + ξ) / √n + (dist θc θs + dist (θb kk) θs) * √(x kk + ξ))
          * 2 / √n := by
          refine div_le_div_of_nonneg_right ?_ hsn.le
          linarith
      _ = 2 * (B k + B kk) * (x kk + ξ) / (√n * √n) +
          2 * (dist θc θs + dist (θb kk) θs) * (√(x kk + ξ) / √n) := by ring
      _ = _ := by rw [hsn2, hW, hv]; ring
  have s1 : 2 * dist θc θs * v ≤ L0 / 162 + 162 * C k * W := by
    have h := ms_two_mul_le (dist θc θs) v (by positivity : (0 : ℝ) < 162 * C k)
    have h' : dist θc θs ^ 2 / (162 * C k) ≤ L0 / 162 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show L0 / 162 * (162 * C k) = C k * L0 by ring]
    rw [hv2] at h
    linarith
  have s2 : 2 * dist (θb kk) θs * v ≤ L / 162 + 162 * C kk * W := by
    have h := ms_two_mul_le (dist (θb kk) θs) v (by positivity : (0 : ℝ) < 162 * C kk)
    have hdb2 : dist (θb kk) θs ^ 2 ≤ dist th θs ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdb 2
    have h' : dist (θb kk) θs ^ 2 / (162 * C kk) ≤ L / 162 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show L / 162 * (162 * C kk) = C kk * L by ring]
    rw [hv2] at h
    linarith
  -- the modulus term
  have s3 : 20 * (1 / 162 / C kk) * dist th (θb kk) ^ 2 ≤ 80 / 162 * L := by
    have hr : dist th (θb kk) ≤ 2 * dist th θs := by
      have := dist_triangle_right th (θb kk) θs
      linarith
    have hr2 : dist th (θb kk) ^ 2 ≤ 4 * dist th θs ^ 2 :=
      calc dist th (θb kk) ^ 2 ≤ (2 * dist th θs) ^ 2 := pow_le_pow_left₀ dist_nonneg hr 2
        _ = 4 * dist th θs ^ 2 := by ring
    have e : 20 * (1 / 162 / C kk) * dist th (θb kk) ^ 2 =
        20 / 162 * (dist th (θb kk) ^ 2 / C kk) := by ring
    have h : dist th (θb kk) ^ 2 / C kk ≤ 4 * L := by
      rw [div_le_iff₀ hCh]
      linarith [show 4 * L * C kk = 4 * (C kk * L) by ring]
    rw [e]
    linarith
  have s4 : δ kk ^ 2 * max (D kk) (1 / 162 / C kk) ^ 2 / (1 / 162 / C kk) ≤
      162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹)) := by
    have hm2 := ms_max_sq_le (D kk) (1 / 162 / C kk)
    have hc2 : (1 / 162 / C kk) ^ 2 ≤ ((C kk)⁻¹) ^ 2 := by
      have h0 : 0 ≤ 1 / 162 / C kk := by positivity
      have h1 : 1 / 162 / C kk ≤ (C kk)⁻¹ := by
        rw [div_le_iff₀ hCh, inv_mul_cancel₀ hCh.ne']; norm_num
      exact pow_le_pow_left₀ h0 h1 2
    rw [div_le_iff₀ (by positivity)]
    have e : 162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹)) * (1 / 162 / C kk) =
        δ kk ^ 2 * (D kk ^ 2 + ((C kk)⁻¹) ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hm2.trans (by linarith)) (sq_nonneg _)
  have s5 : (2 * B kk + 1 / (1 / 162 / C kk)) * (x kk + ξ) / n = (2 * B kk + 162 * C kk) * W := by
    rw [hW]; field_simp
  have hT2 : empProc P (fun z => m (θb kk) z - m th z) y / √n ≤
      80 / 162 * L + 60 * (162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹))) +
        60 * ((2 * B kk + 162 * C kk) * W) := by
    rw [← s5]
    linarith
  -- co-monotonicity, Problem 3.5.2 and the penalty
  have hco : (2 * B k + 162 * C k) * x kk ≤
      (2 * B k + 162 * C k) * x k + (2 * B kk + 162 * C kk) * x kk := by
    have h1 := (hcoB kk k).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have h2 := (hcoC kk k).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    linarith
  have hco' := div_le_div_of_nonneg_right hco hn'.le
  have hYk := div_le_div_of_nonneg_right
    (mul_le_two_mul_logPos_add_exp_half (by positivity : 0 ≤ 2 * B k + 162 * C k) ξ) hn'.le
  have hYh := div_le_div_of_nonneg_right
    (mul_le_two_mul_logPos_add_exp_half (by positivity : 0 ≤ 122 * B kk + 9882 * C kk) ξ)
    hn'.le
  have hPh := (ms_pen_le (D := D kk) (δ := δ kk) hn' hBh hCh hxk).trans (hJ y kk)
  have hPk : ((2 * B k + 162 * C k) * x k +
      2 * (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k)) / n ≤ J y k := by
    refine le_trans ?_ ((ms_pen_le (D := D k) (δ := δ k) hn' hBk hCk' hxk').trans (hJ y k))
    have h0 : 0 ≤ 9720 * δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) := by positivity
    have h1 : (2 * B k + 162 * C k) * x k ≤ (124 * B k + 10044 * C k) * x k :=
      mul_le_mul_of_nonneg_right (by linarith) hxk'
    have h2 : (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k) ≤
        (122 * B k + 9882 * C k) * logPos (122 * B k + 9882 * C k) :=
      mul_le_mul (by linarith) (logPos_mono (by linarith)) (logPos_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (add_le_add h1 (by linarith : 2 *
      (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k) ≤ 2 * (122 * B k + 9882 * C k) *
        logPos (122 * B k + 9882 * C k))) hn'.le
    linarith
  -- combine
  have hWx : W = x kk / n + ξ / n := by rw [hW, add_div]
  rw [hWx] at hT1 hT2 s1 s2
  have hL' : L ≤ L0 + J y k - J y kk + ε y +
      (empProc P (fun z => m θc z - m (θb kk) z) y / √n +
        empProc P (fun z => m (θb kk) z - m th z) y / √n) := by
    rw [← hsplit, hL, hL0]; linarith
  clear_value L L0 v W
  have hfin : L ≤ 3 * L0 + 4 * J y k + 2 * ε y + 4 * exp (ξ / 2) / n := by
    simp only [div_eq_mul_inv] at hL' hT1 hT2 s1 s2 hco' hYk hYh hPh hPk ⊢
    linarith only [hL', hT1, hT2, s1, s2, hco', hYk, hYh, hPh, hPk, hL0nn]
  rw [hL, hL0] at hfin
  linarith

/-- **Theorem 3.5.4** (oracle inequality, p. 479), expectation form: under the hypotheses of
`oracle_inequality_tail`, for every `k` and `θ ∈ Θₖ`,
`E*(P(m_θ̂ − m_θ*) − 3 P(m_θ − m_θ*) − 4 J(k) − 2ε)⁺ ≤ 12/n`. For a deterministic penalty and
`ε = 0` the book's form is `oracle_inequality_excessRisk`. -/
theorem oracle_inequality (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hT : TalagrandSimplifiedBound P n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : (Fin n → 𝒳) → K → ℝ)
    (hJ : ∀ y k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J y k)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {k : K} {θc : Θ} (hθc : θc ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
      ((∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P) -
        (3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J y k + 2 * ε y))) ≤
      ENNReal.ofReal (12 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := outerLIntegral_ofReal_le_of_tail_exp_half (μ := Measure.pi fun _ : Fin n => P)
    (fun y => (∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P) -
        (3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J y k + 2 * ε y))
    (by positivity : (0 : ℝ) < 4 / n) (by norm_num : (0 : ℝ) ≤ 2) (fun ξ hξ => by
      refine le_trans (measure_mono fun y hy => ?_) (oracle_inequality_tail P hn hT Θk hΘc m
        hm θs θb hθb hproj B C D δ x φ hB0 hC0 hδ0 hL2 hmB hCk hφ0 hφ hmod hrate hx hcoB hcoC
        J hJ ε kh θh hsel hθc hξ)
      simp only [mem_ofPred_eq] at hy ⊢
      have : 4 / (n : ℝ) * exp (ξ / 2) = 4 * exp (ξ / 2) / n := by ring
      linarith)
  refine h.trans (le_of_eq ?_)
  congr 1
  ring


omit [PseudoMetricSpace Θ] [Countable K] in
/-- `E*(T + a) ≤ E* T + a` for outer integrals under a probability measure. -/
private theorem ms_outerLIntegral_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (T : Ω → ℝ≥0∞) (a : ℝ≥0∞) :
    outerLIntegral μ (fun ω => T ω + a) ≤ outerLIntegral μ T + a := by
  refine (outerLIntegral_le_lintegral ((measurable_measurableCover μ T).add measurable_const)
    fun ω => by
      show T ω + a ≤ measurableCover μ T ω + a
      gcongr
      exact le_measurableCover μ T ω).trans ?_
  show ∫⁻ ω, (measurableCover μ T ω + a) ∂μ ≤ outerLIntegral μ T + a
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    outerLIntegral_eq_lintegral_measurableCover T]

/-- **Theorem 3.5.4** (p. 479) in the book's form, for a deterministic penalty and exact
penalized minimization (`ε = 0`): for every `k` and every `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ*) ≤ 3 P(m_θ − m_θ*) + 4 J(k) + 12/n`, the book's
`E* P(m_θ̂ − m_θ*) ≲ inf_k (P(m_{θₖ*} − m_θ*) + J(k) + 1/n)` with explicit constants and the
infimum also over `θ ∈ Θₖ`. The outer expectation is that of the nonnegative map
`(P(m_θ̂ − m_θ*))⁺` (which is `P(m_θ̂ − m_θ*)` when `θ*` minimizes `P m_·` on the models; (3.5.7)
gives this). Hypotheses as in `oracle_inequality_tail`. -/
theorem oracle_inequality_excessRisk (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (hT : TalagrandSimplifiedBound P n) (Θk : K → Set Θ)
    (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : K → ℝ)
    (hJ : ∀ k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J k)
    (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) J 0
      (kh y) (θh y))
    {k : K} {θc : Θ} (hθc : θc ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => ENNReal.ofReal (∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P)) ≤
      ENNReal.ofReal (3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J k + 12 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := oracle_inequality P hn hT Θk hΘc m hm θs θb hθb hproj B C D δ x φ hB0 hC0 hδ0 hL2
    hmB hCk hφ0 hφ hmod hrate hx hcoB hcoC (fun _ => J) (fun _ k => hJ k) (fun _ => 0) kh θh
    hsel hθc
  have hL0 : 0 ≤ ∫ z, m θc z ∂P - ∫ z, m θs z ∂P := by
    have h1 := hCk k θc hθc
    have h2 := hC0 k
    by_contra hneg
    rw [not_le] at hneg
    linarith [mul_neg_of_pos_of_neg h2 hneg, sq_nonneg (dist θc θs)]
  have hJk : 0 ≤ J k := by
    refine le_trans ?_ (hJ k)
    have := hC0 k; have := hB0 k; have := hδ0 k
    have := nonneg_of_tsum_exp_neg_le_one hx k
    have := logPos_nonneg (B k + C k)
    positivity
  set c := 3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J k with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  calc outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => ENNReal.ofReal (∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P))
      ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
          ((∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P) - (c + 2 * 0)) + ENNReal.ofReal c) := by
        refine outerLIntegral_mono fun y => ?_
        calc ENNReal.ofReal (∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P)
            = ENNReal.ofReal (((∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P) - (c + 2 * 0)) + c) := by
              congr 1; ring
          _ ≤ _ := ENNReal.ofReal_add_le
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
          ((∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P) - (c + 2 * 0))) + ENNReal.ofReal c :=
        ms_outerLIntegral_add_const _ _
    _ ≤ ENNReal.ofReal (12 / n) + ENNReal.ofReal c := add_le_add h le_rfl
    _ = ENNReal.ofReal (c + 12 / n) := by
        rw [ENNReal.ofReal_add hc0 (by positivity), add_comm]

end Oracle

/-! ### The hypotheses are consistent: point masses -/

section Dirac

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]

omit [MeasurableSingletonClass 𝒳] in
private theorem ms_pi_dirac (x₀ : 𝒳) (n : ℕ) :
    Measure.pi (fun _ : Fin n => Measure.dirac x₀) = Measure.dirac fun _ => x₀ := by
  refine Measure.pi_eq (μ := fun _ : Fin n => Measure.dirac x₀) fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, x₀ ∈ s i
  · rw [indicator_of_mem (mem_univ_pi.2 h)]
    simp [indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [indicator_of_notMem (fun h' => hi (mem_univ_pi.1 h' i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]

private theorem ms_empProc_dirac (x₀ : 𝒳) {n : ℕ} (f : 𝒳 → ℝ) :
    empProc (Measure.dirac x₀) f (fun _ : Fin n => x₀) = 0 := by
  simp [empProc, integral_dirac]

/-- Lemma 2.15.10 (`TalagrandSimplifiedBound`) holds for a point mass. This is subsumed by
`EmpiricalProcess.TalagrandProof.talagrandSimplifiedBound`, which proves it for every `P` (from
Theorem 2.15.5 via (2.15.9) with a repaired scaling; the printed one-line proof via `f/M` needs
`f − Pf ≤ 1` and with that scaling gives the constant `8/3` in place of `2`). -/
theorem talagrandSimplifiedBound_dirac (x₀ : 𝒳) (n : ℕ) :
    TalagrandSimplifiedBound (Measure.dirac x₀) n := by
  intro F M σ t _ _ hM hσ ht _ _
  rw [ms_pi_dirac, Measure.dirac_apply, indicator_of_notMem]
  · exact zero_le
  rintro ⟨f, _, hlt⟩
  rw [integral_dirac] at hlt
  simp only [ms_empProc_dirac, Real.iSup_const_zero, zero_div] at hlt
  have : 0 ≤ M * t / √n + σ * √t := by positivity
  linarith

/-- The one-sided bounded difference inequality (`BoundedDifferenceSupBound`) holds for a point
mass. This only shows that the hypothesis is consistent; its truth for general `P` rests on
Proposition 2.15.3 applied to the measurable cover (Problem 2.15.1). -/
theorem boundedDifferenceSupBound_dirac (x₀ : 𝒳) (n : ℕ) :
    BoundedDifferenceSupBound (Measure.dirac x₀) n := by
  intro F c t _ hc _ ht
  rw [ms_pi_dirac, Measure.dirac_apply, indicator_of_notMem]
  · exact zero_le
  intro hlt
  simp only [mem_ofPred_eq, ms_empProc_dirac, Real.iSup_const_zero] at hlt
  have h0 : 0 ≤ outerExp (Measure.dirac fun _ : Fin n => x₀)
      (fun y' => ⨆ g : F, empProc (Measure.dirac x₀) (g : 𝒳 → ℝ) y') := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨U, ⟨_, _, hTU⟩, rfl⟩
    show 0 ≤ ∫ ω, U ω ∂(Measure.dirac fun _ : Fin n => x₀)
    rw [integral_dirac]
    have := hTU fun _ => x₀
    simp only [ms_empProc_dirac, Real.iSup_const_zero] at this
    exact this
  have : 0 ≤ c * t := mul_nonneg hc ht
  linarith

end Dirac

/-! ### Non-vacuity -/

/-- Non-vacuity of Theorem 3.5.4: every hypothesis of `oracle_inequality` is met by a point
mass and a single one-point model (with the hypothesis of Lemma 2.15.10 discharged by
`talagrandSimplifiedBound_dirac`). -/
example : outerLIntegral (Measure.pi fun _ : Fin 1 => Measure.dirac ())
    (fun _y => ENNReal.ofReal (((∫ _z, (0 : ℝ) ∂Measure.dirac ()) - ∫ _z, (0 : ℝ) ∂Measure.dirac ())
      - (3 * ((∫ _z, (0 : ℝ) ∂Measure.dirac ()) - ∫ _z, (0 : ℝ) ∂Measure.dirac ()) +
        4 * (10 ^ 7 : ℝ) + 2 * 0))) ≤ ENNReal.ofReal (12 / (1 : ℕ)) := by
  refine oracle_inequality (K := Unit) (Θ := Unit) (k := ()) (Measure.dirac ()) one_pos
    (talagrandSimplifiedBound_dirac () 1) (fun _ => univ) (fun _ => countable_univ)
    (fun _ _ => 0) (fun _ _ _ => measurable_const) () (fun _ => ()) (fun _ => mem_univ _)
    (fun _ _ _ => le_rfl) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ δ' => δ') (fun _ => le_rfl) (fun _ => one_pos) (fun _ => one_pos)
    (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ δ' h => by linarith) (fun _ δ' δ'' h1 h2 => by
      rw [div_self (by linarith), div_self (by linarith)])
    (fun _ δ' h => by simp [empProc]) (fun _ => by simp) (by simp) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => 10 ^ 7) (fun _ _ => ?_) (fun _ => 0) (fun _ => ())
    (fun _ => ()) (fun _ => ⟨mem_univ _, fun _ _ _ => by simp⟩) (mem_univ ())
  simp only [one_pow, mul_one, inv_one, zero_add, Nat.cast_one, div_one]
  have : logPos 1 = 0 := by simp [logPos]
  rw [this]
  norm_num

/-! ### A nondegenerate instance of Theorem 3.5.4

Any law `P` on `ℝ`, the quadratic contrast `m_θ(z) = (c(z) − θ/8)²` of the clipped observation
`c(z) = max(0, min(z, 1))`, three finite grids `Θₖ ⊆ [0, 8]`, `θ* = 8 E c(Z)`, `Cₖ = 64`, `Bₖ = 1`,
`φₖ(δ) = √n δ/2` (from `|𝔾ₙ g| ≤ 2√n ‖g‖_∞`), `δₖ = 1`, `Dₖ = 1/2`, `xₖ = log 3`. Every
hypothesis of `oracle_inequality` except Lemma 2.15.10 is verified, and an exact penalized
minimizer exists. -/

private noncomputable def nvClamp (z : ℝ) : ℝ := max 0 (min z 1)

private noncomputable def nvM (θ z : ℝ) : ℝ := (nvClamp z - θ / 8) ^ 2

private noncomputable def nvGrid (k : Fin 3) : Finset ℝ :=
  (Finset.range ((k : ℕ) + 2)).image fun i : ℕ => 8 * (i : ℝ) / (((k : ℕ) : ℝ) + 1)

private theorem nvClamp_mem (z : ℝ) : 0 ≤ nvClamp z ∧ nvClamp z ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem nvClamp_measurable : Measurable nvClamp :=
  (show Continuous nvClamp by unfold nvClamp; fun_prop).measurable

private theorem nvM_measurable (θ : ℝ) : Measurable (nvM θ) :=
  (show Continuous (nvM θ) by unfold nvM nvClamp; fun_prop).measurable

private theorem nvGrid_mem {k : Fin 3} {θ : ℝ} (h : θ ∈ nvGrid k) : 0 ≤ θ ∧ θ ≤ 8 := by
  simp only [nvGrid, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  have hk : (0 : ℝ) < (k : ℕ) + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hk]
  have hi' : i ≤ (k : ℕ) + 1 := by omega
  have : (i : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast hi'
  linarith

private theorem nvM_abs_le {θ : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ 8) (z : ℝ) : |nvM θ z| ≤ 1 := by
  have hc := nvClamp_mem z
  rw [abs_of_nonneg (sq_nonneg _), nvM]
  nlinarith

private theorem nvM_sub_abs_le {θ θ' : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ 8) (hθ' : 0 ≤ θ' ∧ θ' ≤ 8)
    (z : ℝ) : |nvM θ z - nvM θ' z| ≤ |θ - θ'| / 4 := by
  have hc := nvClamp_mem z
  have e : nvM θ z - nvM θ' z = (θ' - θ) / 8 * (2 * nvClamp z - θ / 8 - θ' / 8) := by
    unfold nvM; ring
  rw [e, abs_mul, abs_div, abs_sub_comm θ' θ, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h2 : |2 * nvClamp z - θ / 8 - θ' / 8| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := abs_nonneg (θ - θ')
  calc |θ - θ'| / 8 * |2 * nvClamp z - θ / 8 - θ' / 8| ≤ |θ - θ'| / 8 * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |θ - θ'| / 4 := by ring

private noncomputable def nvJ (n : ℕ) : ℝ :=
  200000 * ((1 : ℝ) ^ 2 * (64 * (1 / 2) ^ 2 + (64 : ℝ)⁻¹) +
    (1 + 64) * (log 3 + logPos (1 + 64) + 1) / n)

private noncomputable def nvTs (P : Measure ℝ) : ℝ := 8 * ∫ z, nvClamp z ∂P

private theorem nv_zero_mem (k : Fin 3) : (0 : ℝ) ∈ nvGrid k :=
  Finset.mem_image.2 ⟨0, by simp, by simp⟩

/-- Non-vacuity of Theorem 3.5.4 in a nondegenerate model (any law `P` on `ℝ`; see the section
comment): an exact penalized minimizer exists, and `oracle_inequality_excessRisk` applies to
it. Only Lemma 2.15.10 (`TalagrandSimplifiedBound P n`) is assumed, and it is supplied by
`EmpiricalProcess.TalagrandProof.talagrandSimplifiedBound`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hT : TalagrandSimplifiedBound P n) :
    ∃ (kh : (Fin n → ℝ) → Fin 3) (θh : (Fin n → ℝ) → ℝ),
      (∀ y, IsPenalizedSelector (fun k => (nvGrid k : Set ℝ))
        (fun θ => (n : ℝ)⁻¹ * ∑ i, nvM θ (y i)) (fun _ => nvJ n) 0 (kh y) (θh y)) ∧
      ∀ k, ∀ θ ∈ (nvGrid k : Set ℝ), outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => ENNReal.ofReal (∫ z, nvM (θh y) z ∂P - ∫ z, nvM (nvTs P) z ∂P)) ≤
        ENNReal.ofReal (3 * (∫ z, nvM θ z ∂P - ∫ z, nvM (nvTs P) z ∂P) + 4 * nvJ n +
          12 / n) := by
  -- an exact penalized minimizer over the finite set of pairs `(k, θ)`
  have hne : ((Finset.univ : Finset (Fin 3)).sigma nvGrid).Nonempty :=
    ⟨⟨0, 0⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, nv_zero_mem 0⟩⟩
  have hex : ∀ y : Fin n → ℝ, ∃ p ∈ (Finset.univ : Finset (Fin 3)).sigma nvGrid,
      ∀ q ∈ (Finset.univ : Finset (Fin 3)).sigma nvGrid,
        (n : ℝ)⁻¹ * ∑ i, nvM p.2 (y i) + nvJ n ≤ (n : ℝ)⁻¹ * ∑ i, nvM q.2 (y i) + nvJ n :=
    fun y => Finset.exists_min_image _ _ hne
  choose p hp hmin using hex
  have hsel : ∀ y, IsPenalizedSelector (fun k => (nvGrid k : Set ℝ))
      (fun θ => (n : ℝ)⁻¹ * ∑ i, nvM θ (y i)) (fun _ => nvJ n) 0 (p y).1 (p y).2 := fun y =>
    ⟨Finset.mem_coe.2 (Finset.mem_sigma.1 (hp y)).2, fun k θ hθ => by
      have := hmin y ⟨k, θ⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_coe.1 hθ⟩)
      simpa using this⟩
  refine ⟨fun y => (p y).1, fun y => (p y).2, hsel, fun k θ hθ => ?_⟩
  -- the population quantities
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∫ z, nvClamp z ∂P := ⟨_, rfl⟩
  have hts : nvTs P = 8 * μ := by rw [hμ]; rfl
  have hcint : Integrable nvClamp P := ms_integrable_of_abs_le nvClamp_measurable
    (fun z => by rw [abs_of_nonneg (nvClamp_mem z).1]; exact (nvClamp_mem z).2)
  have hμ0 : 0 ≤ μ := by rw [hμ]; exact integral_nonneg fun z => (nvClamp_mem z).1
  have hμ1 : μ ≤ 1 := by
    rw [hμ]
    exact (integral_mono hcint (integrable_const 1) fun z => (nvClamp_mem z).2).trans
      (by simp)
  have hs : 0 ≤ nvTs P ∧ nvTs P ≤ 8 := by rw [hts]; constructor <;> linarith
  have hint : ∀ θ, 0 ≤ θ ∧ θ ≤ 8 → Integrable (nvM θ) P := fun θ h =>
    ms_integrable_of_abs_le (nvM_measurable θ) (nvM_abs_le h)
  have key : ∀ θ, 0 ≤ θ ∧ θ ≤ 8 →
      ∫ z, nvM θ z ∂P - ∫ z, nvM (nvTs P) z ∂P = (θ / 8 - μ) ^ 2 := by
    intro θ h
    rw [← integral_sub (hint θ h) (hint _ hs)]
    have e : (fun z => nvM θ z - nvM (nvTs P) z) =
        fun z => (μ - θ / 8) * (2 * nvClamp z) - (μ - θ / 8) * (θ / 8 + μ) := by
      funext z; unfold nvM; rw [hts]; ring
    rw [e, integral_sub ((hcint.const_mul 2).const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, ← hμ]
    have hu : P.real univ = 1 := by simp
    rw [hu, one_smul]
    ring
  -- the projections `θ̄ₖ`
  have hproj' : ∀ k : Fin 3, ∃ t ∈ nvGrid k, ∀ t' ∈ nvGrid k, |t - nvTs P| ≤ |t' - nvTs P| :=
    fun k => Finset.exists_min_image _ _ ⟨0, nv_zero_mem k⟩
  choose θb hθb hpm using hproj'
  refine oracle_inequality_excessRisk P hn hT (fun k => (nvGrid k : Set ℝ))
    (fun k => (nvGrid k).countable_toSet) nvM (fun _ θ _ => nvM_measurable θ) (nvTs P) θb
    (fun k => Finset.mem_coe.2 (hθb k))
    (fun k θ hθ => by rw [Real.dist_eq, Real.dist_eq]; exact hpm k θ (Finset.mem_coe.1 hθ))
    (fun _ => 1) (fun _ => 64) (fun _ => 1 / 2) (fun _ => 1) (fun _ => log 3)
    (fun _ δ' => √(n : ℝ) * δ' / 2) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => one_pos) ?_ (fun k θ hθ z => nvM_abs_le (nvGrid_mem (Finset.mem_coe.1 hθ)) z)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _)
    (fun _ => nvJ n) (fun _ => le_rfl) (fun y => (p y).1) (fun y => (p y).2) hsel hθ
  · -- (3.5.5)
    intro k k' θ hθ θ' hθ'
    have h1 := nvGrid_mem (Finset.mem_coe.1 hθ)
    have h2 := nvGrid_mem (Finset.mem_coe.1 hθ')
    have hpt : ∀ z, (nvM θ z - nvM θ' z) ^ 2 ≤ dist θ θ' ^ 2 := fun z => by
      have h3 := nvM_sub_abs_le h1 h2 z
      have h4 := abs_nonneg (nvM θ z - nvM θ' z)
      have h5 := abs_nonneg (θ - θ')
      rw [Real.dist_eq, ← sq_abs (nvM θ z - nvM θ' z)]
      nlinarith
    calc ∫ z, (nvM θ z - nvM θ' z) ^ 2 ∂P ≤ ∫ _z, dist θ θ' ^ 2 ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = dist θ θ' ^ 2 := by simp
  · -- (3.5.7) with `C = 64`
    intro k θ hθ
    have h1 := nvGrid_mem (Finset.mem_coe.1 hθ)
    show dist θ (nvTs P) ^ 2 ≤ 64 * (∫ z, nvM θ z ∂P - ∫ z, nvM (nvTs P) z ∂P)
    rw [key θ h1, Real.dist_eq, sq_abs, hts]
    exact le_of_eq (by ring)
  · intro _ δ' h
    have h1 : (1 : ℝ) ≤ δ' := h
    show 0 ≤ √(n : ℝ) * δ' / 2
    have : 0 ≤ δ' := by linarith
    positivity
  · intro _ δ' δ'' h1 h2
    have h1' : (1 : ℝ) ≤ δ' := h1
    show √(n : ℝ) * δ'' / 2 / δ'' ≤ √(n : ℝ) * δ' / 2 / δ'
    have h2' : δ' ≤ δ'' := h2
    have hd' : δ' ≠ 0 := (by linarith : (0 : ℝ) < δ').ne'
    have hd'' : δ'' ≠ 0 := (by linarith : (0 : ℝ) < δ'').ne'
    have e1 : √(n : ℝ) * δ'' / 2 / δ'' = √(n : ℝ) / 2 := by
      field_simp
    have e2 : √(n : ℝ) * δ' / 2 / δ' = √(n : ℝ) / 2 := by
      field_simp
    rw [e1, e2]
  · -- (3.5.8): `|𝔾ₙ g| ≤ 2√n ‖g‖_∞`
    intro k δ' h
    have h1 : (1 : ℝ) ≤ δ' := h
    have hb := nvGrid_mem (hθb k)
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (√(n : ℝ) * δ' / 2))
      fun y => iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_) ?_
    · have hg := nvGrid_mem (Finset.mem_coe.1 hθ.1)
      have hd : dist θ (θb k) < δ' := hθ.2
      rw [Real.dist_eq] at hd
      have hle := ms_empProc_le (P := P) (n := n) (B := δ' / 4)
        (f := fun z => nvM (θb k) z - nvM θ z) (fun z => by
          have := nvM_sub_abs_le hb hg z
          rw [abs_sub_comm (θb k) θ] at this
          show |nvM (θb k) z - nvM θ z| ≤ δ' / 4
          linarith) y
      linarith
    · rw [lintegral_const, measure_univ, mul_one]
  · intro k
    show √(n : ℝ) * 1 / 2 ≤ 1 / 2 * √(n : ℝ) * 1 ^ 2
    exact le_of_eq (by ring)
  · show ∑' _k : Fin 3, ENNReal.ofReal (exp (-log 3)) ≤ 1
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, exp_neg,
      exp_log (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ≥0∞) = 3 by norm_num, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num)]

/-- Non-vacuity of the abstract Theorem 3.5.11 (`srm_tail`): two nested models with a strictly
increasing penalty `J(k) = √(2 log 2) + k`, the contrast `R(θ) = θ` and an exact penalized
minimizer; the concentration and penalty hypotheses hold. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {ξ : ℝ}
    (hξ : 0 < ξ) : True := by
  have hx : ∑' _k : Fin 2, ENNReal.ofReal (exp (-log 2)) ≤ 1 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, exp_neg,
      exp_log (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      nsmul_eq_mul]
    rw [show ((2 : ℕ) : ℝ≥0∞) = 2 by norm_num, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num)]
  have _h := srm_tail (μ := μ) (K := Fin 2) (Θ := ℕ) (fun k => {((k : ℕ))})
    (fun θ => (θ : ℝ)) (fun _ _ => 0) one_pos (fun _ k => √(2 * log 2) + ((k : ℕ) : ℝ))
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => ⟨rfl, fun k θ hθ => by
      rw [mem_singleton_iff] at hθ
      subst hθ
      simp only [zero_div, add_zero, Fin.val_zero, CharP.cast_eq_zero]
      have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith⟩) (x := fun _ => log 2) hx (fun _ => 0) (B := 1) (C := 0) zero_le_one
    (fun k ξ' _ => le_trans (measure_mono (t := ∅) fun ω hω => by
      obtain ⟨θ, _, hlt⟩ := hω
      have := Real.sqrt_nonneg (2 * log 2 + 2 * ξ')
      simp only [neg_zero] at hlt
      linarith) (by simp))
    (fun k ξ' _ => le_trans (measure_mono (t := ∅) fun ω hω => by
      have hω' : 1 * (√(2 * log 2) + ((k : ℕ) : ℝ)) < 0 + 1 * √(2 * log 2) - 0 * √(2 * ξ') :=
        hω
      have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith) (by simp)) (k := 0) (θ := 0) rfl hξ
  trivial

end EmpiricalProcess.ModelSelection
