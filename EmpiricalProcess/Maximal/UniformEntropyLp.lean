/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.RademacherChainingLp
import EmpiricalProcess.Maximal.UniformEntropyVariance

/-!
# The uniform-entropy maximal inequality in `L_p`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.1,
Theorem 2.14.1 (pp. 330–331) for every `1 ≤ p < ∞`:
`‖‖𝔾ₙ‖*_𝓕‖_{P,p} ≲ ‖J(θₙ, 𝓕) ‖F‖ₙ‖_{P,p} ≲ J(1, 𝓕) ‖F‖_{P,2∨p}`.

## Main results

* `lintegral_rpow_empiricalSup_le_symmetrizedSup`: Lemma 2.3.1 (p. 172) in `L_p` form for a
  countable class, `E ‖ℙₙ − P‖_𝓕^p ≤ 2^p E_X E_ε ‖ℙₙ°‖_𝓕^p`, `p ≥ 1`.
* `lintegral_rpow_empiricalSup_le_sampleEntropy`: Theorem 2.14.1, **left inequality**, for every
  `p ≥ 1`: `E ‖𝔾ₙ‖_𝓕^p ≤ 2^p · 2 (p/(2e))^{p/2} · E (√6 σₙ + K ‖F‖ₙ J_X(2θₙ))^p`.
* `lintegral_rpow_eLpNorm_empiricalMeasure_le`: `E ‖F‖ₙ^p ≤ ‖F‖_{P,2∨p}^p` for `p > 0`.
* `lintegral_rpow_empiricalSup_le_uniformEntropy`,
  `rpow_lintegral_rpow_empiricalSup_le_uniformEntropy`: Theorem 2.14.1, **right inequality**
  with `θ = 1`, for every `p ≥ 1`, with a constant not depending on `n`:
  `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≤ 2 (2 (p/(2e))^{p/2})^{1/p} (√6 + K J(2, 𝓕 | F)) ‖F‖_{P,2∨p}`.
* `exists_lintegral_rpow_empiricalSup_le_of_vcSubgraph`,
  `exists_lintegral_rpow_empiricalSup_singleton_le`: non-vacuity: for VC-subgraph classes (in
  particular a single function) with envelope in `L_{2∨p}(P)`, `sup_n E ‖𝔾ₙ‖_𝓕^p < ∞`.

`K = rademacherPsiConst` is a single universal constant (from the library's `ψ₂` chaining for the
Rademacher process, `exists_lintegral_rademacher_sup_rpow_le`); it depends on nothing, not even
on `p`, and its value is not computed.

## Proof

As in the book: `L_p` symmetrization (Lemma 2.3.1 for `Φ(t) = t^p`, from the library's general
convex form `outerLIntegral_map_empiricalSup_le_symmetrizedSup`), Fubini, and at a fixed sample
the conditional `ψ₂` bound of the Rademacher process
(`lintegral_symmetrizedSup_rpow_le_sampleEntropy`) turned into a `p`-th moment bound. For the
right inequality, `σₙ ≤ ‖F‖ₙ`, `J_X(2θₙ) ≤ J(2)`, and
`E ‖F‖ₙ^p ≤ ‖F‖_{P,2∨p}^p` by Lyapunov's inequality for `p ≤ 2` and Jensen's inequality for the
average `n⁻¹ ∑ F(Xᵢ)²` for `p ≥ 2`.

## Deviations from the book

* **Entropy integral and upper limits** are those of `EmpiricalProcess.Maximal.UniformEntropy`
  (packing numbers, `ψ₂⁻¹(m) = √(log(1 + m))`, supremum over empirical measures; upper limit
  `2θₙ` and `2` in place of `θₙ` and `1`; the base-point term `√6 σₙ` kept separate). The
  comparison with the book's covering-number `J` is not formalized.
* **Measurability.** The class is countable, so all suprema are measurable and outer expectations
  are expectations; the book's `P`-measurable classes are not covered. The right side of the left
  inequality need not be measurable, so its `∫⁻` is a lower integral (at most `E*`).
* **Constants** are explicit up to the universal `K`; the book's are unspecified. The book's
  outer `L_p` norm of the left inequality is written as the `p`-th power form, and its
  `‖F‖_{P,2∨p}` as `eLpNorm F (2 ∨ p) P`.
* `‖𝔾ₙ‖_𝓕` is `√n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`.

## Not formalized

`P`-measurable (non-countable) classes; the comparison of the library's entropy integral with the
book's; the book's form with `J(θₙ)` (rather than `J(2θₙ)` and a separate `σₙ`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### `L_p` symmetrization -/

/-- **Lemma 2.3.1** (symmetrization, van der Vaart and Wellner 2023, p. 172) in `L_p` form for a
countable class, as used in the proof of Theorem 2.14.1 (p. 330): for every `p ≥ 1`,
`E ‖ℙₙ − P‖_𝓕^p ≤ 2^p E_X E_ε ‖ℙₙ°‖_𝓕^p`. It is the case `Φ(t) = t^p` of the library's
general convex form (`outerLIntegral_map_empiricalSup_le_symmetrizedSup`) with Fubini; for a
countable class the outer expectations are expectations. -/
theorem lintegral_rpow_empiricalSup_le_symmetrizedSup (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y, empiricalSup P 𝓕 n y ^ p ∂(Measure.pi fun _ : Fin n => P) ≤
      2 ^ p * ∫⁻ y, ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hp0 : 0 ≤ p := by linarith
  have hSm := measurable_symmetrizedSup h𝓕c h𝓕m n
  have hSp : Measurable fun q => symmetrizedSup 𝓕 n q ^ p := hSm.pow_const p
  have h := outerLIntegral_map_empiricalSup_le_symmetrizedSup P (isNondecConvex_rpow hp) h𝓕m
    h𝓕i n
  beta_reduce at h
  have hS2 : Measurable fun q => (2 * symmetrizedSup 𝓕 n q) ^ p :=
    (measurable_const.mul hSm).pow_const p
  rw [outerLIntegral_of_measurable hS2] at h
  calc ∫⁻ y, empiricalSup P 𝓕 n y ^ p ∂Pn
      ≤ outerLIntegral Pn (fun y => empiricalSup P 𝓕 n y ^ p) := lintegral_le_outerLIntegral _ _
    _ ≤ ∫⁻ q, (2 * symmetrizedSup 𝓕 n q) ^ p ∂(Pn.prod (rademacherMeasure n)) := h
    _ = ∫⁻ q, 2 ^ p * symmetrizedSup 𝓕 n q ^ p ∂(Pn.prod (rademacherMeasure n)) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    _ = 2 ^ p * ∫⁻ q, symmetrizedSup 𝓕 n q ^ p ∂(Pn.prod (rademacherMeasure n)) :=
        lintegral_const_mul _ hSp
    _ = _ := by rw [lintegral_prod _ hSp.aemeasurable]

/-! ### Theorem 2.14.1, left inequality -/

/-- **Theorem 2.14.1**, left inequality, for every `p ≥ 1` (van der Vaart and Wellner 2023,
p. 330, `‖‖𝔾ₙ‖*_𝓕‖_{P,p} ≲ ‖J(θₙ, 𝓕) ‖F‖ₙ‖_{P,p}`), in the library's sample form, for a
countable class, with the universal constant `K = rademacherPsiConst`: for every probability `P`,
every countable class `𝓕` of measurable `P`-integrable functions with measurable envelope `F`,
every `n ≥ 1` and every `p ≥ 1`,
`E ‖𝔾ₙ‖_𝓕^p ≤ 2^p · 2 (p/(2e))^{p/2} · E (√6 σₙ + K ‖F‖ₙ J_X(2θₙ))^p`,
with `σₙ = sup_f ‖f‖ₙ`, `θₙ = σₙ / ‖F‖ₙ` when `‖F‖ₙ > 0`,
`‖·‖ₙ` the `L₂(ℙₙ)` seminorm and `J_X` the entropy
integral at the sample (`sampleEntropyIntegral`, at most the library's
`J(·, 𝓕 | F, L₂)`). Deviations from the book: `J_X(2θₙ)` in place of `J(θₙ)`, the separate
term `√6 σₙ = √6 θₙ ‖F‖ₙ`, the library's entropy integral, countable classes; see the module
docstring. The right-hand integrand need not be measurable; its `∫⁻` is a lower integral. -/
theorem lintegral_rpow_empiricalSup_le_sampleEntropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y, (ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y) ^ p
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 ^ p * (2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2))) *
        ∫⁻ y, (ENNReal.ofReal (Real.sqrt 6) * (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
          rademacherPsiConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
            (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
              eLpNorm F 2 (empiricalMeasure y)).toReal))) ^ p
          ∂(Measure.pi fun _ : Fin n => P) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set a := ENNReal.ofReal (Real.sqrt n)
  set k := 2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2))
  have hp0 : 0 < p := by linarith
  have hap : a ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have hSm := measurable_symmetrizedSup h𝓕c h𝓕m n
  have hSy : Measurable fun y => ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n) :=
    (hSm.pow_const p).lintegral_prod_right'
  have hcond := @lintegral_symmetrizedSup_rpow_le_sampleEntropy 𝒳 _
  calc ∫⁻ y, (a * empiricalSup P 𝓕 n y) ^ p ∂Pn
      = a ^ p * ∫⁻ y, empiricalSup P 𝓕 n y ^ p ∂Pn := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ hap]
    _ ≤ a ^ p * (2 ^ p * ∫⁻ y, ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n)
          ∂Pn) := by
        gcongr
        exact lintegral_rpow_empiricalSup_le_symmetrizedSup P h𝓕c h𝓕m h𝓕i n hp
    _ = 2 ^ p * ∫⁻ y, a ^ p * ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n)
          ∂Pn := by
        rw [lintegral_const_mul _ hSy]
        ring
    _ ≤ 2 ^ p * ∫⁻ y, k * (ENNReal.ofReal (Real.sqrt 6) *
          (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
          rademacherPsiConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
            (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
              eLpNorm F 2 (empiricalMeasure y)).toReal))) ^ p ∂Pn := by
        exact mul_le_mul' le_rfl (lintegral_mono fun y => hcond hn 𝓕 y hFm h𝓕m h𝓕F hp0)
    _ = _ := by
        rw [lintegral_const_mul' _ _ hkt]
        ring

/-! ### Moments of the empirical envelope norm -/

/-- `E ‖F‖_{ℙₙ,2}^p ≤ ‖F‖_{P,2∨p}^p` for every `p > 0` and `n ≥ 1`: by Lyapunov's inequality and
`E ‖F‖ₙ² = ‖F‖_{P,2}²` for `p ≤ 2`, and by Jensen's inequality for the average
`‖F‖ₙ² = n⁻¹ ∑ F(Xᵢ)²` and the convex `t ↦ t^{p/2}` for `p ≥ 2`. This is the step
`‖ ‖F‖ₙ ‖_{P,p} ≤ ‖F‖_{P,2∨p}` in the proof of Theorem 2.14.1 (p. 331). -/
theorem lintegral_rpow_eLpNorm_empiricalMeasure_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hF : Measurable F) {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ p ∂(Measure.pi fun _ : Fin n => P) ≤
      eLpNorm F (ENNReal.ofReal (max 2 p)) P ^ p := by
  set Pn := Measure.pi fun _ : Fin n => P
  set q : 𝒳 → ℝ≥0∞ := fun z => ‖F z‖ₑ ^ (2 : ℝ)
  have hq : Measurable q := hF.eNorm.pow_const _
  have hc : ∀ y : Fin n → 𝒳, eLpNorm F 2 (empiricalMeasure y) =
      ((n : ℝ≥0∞)⁻¹ * ∑ i, q (y i)) ^ (1 / 2 : ℝ) := fun y => eLpNorm_empiricalMeasure_eq y hF
  rcases le_total p 2 with hp2 | hp2
  · -- Lyapunov
    rw [max_eq_left hp2, ENNReal.ofReal_ofNat]
    have hL := rpow_lintegral_rpow_le_two (μ := Pn) (measurable_eLpNorm_empiricalMeasure hF n)
      hp hp2
    have hsq : ∀ y : Fin n → 𝒳, eLpNorm F 2 (empiricalMeasure y) ^ (2 : ℝ) =
        (n : ℝ≥0∞)⁻¹ * ∑ i, q (y i) := fun y => by
      rw [hc y, ← ENNReal.rpow_mul]; norm_num
    simp_rw [hsq] at hL
    rw [lintegral_pi_mean P hq hn] at hL
    have hF2 : (∫⁻ z, q z ∂P) ^ (2 : ℝ)⁻¹ = eLpNorm F 2 P := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hF.aestronglyMeasurable]
      simp [q]
    rw [hF2] at hL
    calc ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ p ∂Pn
        = ((∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ p ∂Pn) ^ p⁻¹) ^ p :=
          (ENNReal.rpow_inv_rpow hp.ne' _).symm
      _ ≤ eLpNorm F 2 P ^ p := ENNReal.rpow_le_rpow hL hp.le
  · -- Jensen
    rw [max_eq_right hp2]
    have hp2' : 1 ≤ p / 2 := by rw [le_div_iff₀ two_pos]; linarith
    have hw : ∑ _i : Fin n, (n : ℝ≥0∞)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)]
    set r : 𝒳 → ℝ≥0∞ := fun z => ‖F z‖ₑ ^ p
    have hr : Measurable r := hF.eNorm.pow_const _
    have hqr : ∀ z, q z ^ (p / 2) = r z := fun z => by
      simp only [q, r, ← ENNReal.rpow_mul]; congr 1; ring
    have hpt : ∀ y : Fin n → 𝒳, eLpNorm F 2 (empiricalMeasure y) ^ p ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i, r (y i) := fun y => by
      rw [hc y, ← ENNReal.rpow_mul, Finset.mul_sum, Finset.mul_sum]
      have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
        (fun _ : Fin n => (n : ℝ≥0∞)⁻¹) (fun i => q (y i)) hw hp2'
      simp only [hqr] at h
      convert h using 2
      ring
    have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
    calc ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ p ∂Pn
        ≤ ∫⁻ y, (n : ℝ≥0∞)⁻¹ * ∑ i, r (y i) ∂Pn := lintegral_mono hpt
      _ = ∫⁻ z, r z ∂P := lintegral_pi_mean P hr hn
      _ = eLpNorm F (ENNReal.ofReal p) P ^ p := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
            hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
            ENNReal.rpow_inv_rpow hp.ne']

/-! ### Theorem 2.14.1, right inequality -/

/-- **Theorem 2.14.1** with `θ = 1`, `p`-th power form, for every `p ≥ 1` (van der Vaart and
Wellner 2023, p. 330, right inequality `‖‖𝔾ₙ‖*_𝓕‖_{P,p} ≲ J(1, 𝓕) ‖F‖_{P,2∨p}`), for a countable
class, with the library's uniform entropy integral and the universal constant
`K = rademacherPsiConst`: for every probability `P`, every countable class `𝓕` of measurable
functions with a measurable envelope `F` (`|f| ≤ F`), every `n ≥ 1` and every `p ≥ 1`,
`E ‖𝔾ₙ‖_𝓕^p ≤ 2^p · 2 (p/(2e))^{p/2} · ((√6 + K J(2, 𝓕 | F)) ‖F‖_{P,2∨p})^p`.
The constant does not depend on `n`. No integrability is assumed: if `‖F‖_{P,2∨p} = ∞` the bound
is trivial. The upper limit `2` replaces the book's `1` (see
`lintegral_empiricalSup_le_uniformEntropy`). -/
theorem lintegral_rpow_empiricalSup_le_uniformEntropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ y, (ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y) ^ p
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 ^ p * (2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2))) *
        ((ENNReal.ofReal (Real.sqrt 6) + rademacherPsiConst * uniformEntropyIntegral 𝓕 F 2) *
          eLpNorm F (ENNReal.ofReal (max 2 p)) P) ^ p := by
  set Pn := Measure.pi fun _ : Fin n => P
  set K : ℝ≥0 := rademacherPsiConst
  set J := uniformEntropyIntegral 𝓕 F 2
  set k := 2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2))
  set b := ENNReal.ofReal (Real.sqrt 6) + K * J
  have hp0 : 0 < p := by linarith
  have hpα : 0 < p / 2 := by linarith
  have hk0 : k ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hb0 : b ≠ 0 := by
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt 6) := ENNReal.ofReal_pos.2 (by positivity)
    exact (lt_of_lt_of_le this le_self_add).ne'
  have h2p : (2 : ℝ≥0∞) ^ p ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  by_cases hFt : eLpNorm F (ENNReal.ofReal (max 2 p)) P = ⊤
  · rw [hFt, ENNReal.mul_top hb0, ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (mul_ne_zero h2p hk0)]
    exact le_top
  have hF2 : MemLp F 2 P := by
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (max 2 p) := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hlt : eLpNorm F 2 P < ⊤ :=
      lt_of_le_of_lt (eLpNorm_le_eLpNorm_of_exponent_le h2le) (lt_top_iff_ne_top.2 hFt)
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt
  have hF1 : Integrable F P := hF2.integrable one_le_two
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hF1.mono' (h𝓕m f hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  refine (lintegral_rpow_empiricalSup_le_sampleEntropy P h𝓕c h𝓕m h𝓕i hFm h𝓕F hn hp).trans ?_
  have hpt : ∀ y : Fin n → 𝒳, (ENNReal.ofReal (Real.sqrt 6) *
      (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
      K * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
        (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
          eLpNorm F 2 (empiricalMeasure y)).toReal))) ^ p ≤
      b ^ p * eLpNorm F 2 (empiricalMeasure y) ^ p := by
    intro y
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
    set c := eLpNorm F 2 (empiricalMeasure y)
    have hσc : σ ≤ c := iSup₂_le fun f hf =>
      eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
        rw [Real.norm_eq_abs]; exact h𝓕F f hf z
    by_cases hc0 : c = 0
    · have hσ0 : σ = 0 := le_antisymm (hc0 ▸ hσc) bot_le
      simp [hσ0, hc0]
    have hθ : (σ / c).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one]
      exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have hJy : sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal) ≤ J :=
      (sampleEntropyIntegral_mono 𝓕 F y (by linarith)).trans
        (sampleEntropyIntegral_le_uniform 𝓕 F y hc0 2)
    calc ENNReal.ofReal (Real.sqrt 6) * σ + K * (c * sampleEntropyIntegral 𝓕 F y
          (2 * (σ / c).toReal))
        ≤ ENNReal.ofReal (Real.sqrt 6) * c + K * (c * J) := by gcongr
      _ = b * c := by ring
  calc 2 ^ p * k * ∫⁻ y, (ENNReal.ofReal (Real.sqrt 6) *
        (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
        K * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
          (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal))) ^ p ∂Pn
      ≤ 2 ^ p * k * ∫⁻ y, b ^ p * eLpNorm F 2 (empiricalMeasure y) ^ p ∂Pn := by
        gcongr with y
        exact hpt y
    _ = 2 ^ p * k * (b ^ p * ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ p ∂Pn) := by
        rw [lintegral_const_mul _ ((measurable_eLpNorm_empiricalMeasure hFm n).pow_const p)]
    _ ≤ 2 ^ p * k * (b ^ p * eLpNorm F (ENNReal.ofReal (max 2 p)) P ^ p) := by
        gcongr
        exact lintegral_rpow_eLpNorm_empiricalMeasure_le P hFm hn hp0
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]

/-- **Theorem 2.14.1** with `θ = 1`, in the book's norm form, for every `p ≥ 1` (van der Vaart
and Wellner 2023, p. 330, right inequality `‖‖𝔾ₙ‖*_𝓕‖_{P,p} ≲ J(1, 𝓕) ‖F‖_{P,2∨p}`), for a
countable class, with the library's uniform entropy integral and `K = rademacherPsiConst`:
`‖‖𝔾ₙ‖_𝓕‖_{P,p} ≤ 2 (2 (p/(2e))^{p/2})^{1/p} (√6 + K J(2, 𝓕 | F)) ‖F‖_{P,2∨p}`,
uniformly in `n ≥ 1`. This is the `p`-th root of
`lintegral_rpow_empiricalSup_le_uniformEntropy`. Compared with
`rpow_lintegral_empProcSup_le_uniformEntropy` (through Hoffmann-Jørgensen's inequality), the
constant here is free of `n` and grows like `√p` rather than `3^p`, and the envelope enters only
through `‖F‖_{P,2∨p}`, as in the book; the older bound's factor `n^{1/p−1/2}` is at most `1` for
`p ≥ 2`. -/
theorem rpow_lintegral_rpow_empiricalSup_le_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ y, (ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y) ^ p
        ∂(Measure.pi fun _ : Fin n => P)) ^ p⁻¹ ≤
      2 * (2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2))) ^ p⁻¹ *
        ((ENNReal.ofReal (Real.sqrt 6) + rademacherPsiConst * uniformEntropyIntegral 𝓕 F 2) *
          eLpNorm F (ENNReal.ofReal (max 2 p)) P) := by
  have hp0 : 0 < p := by linarith
  refine (ENNReal.rpow_le_rpow (lintegral_rpow_empiricalSup_le_uniformEntropy P h𝓕c h𝓕m hFm
    h𝓕F hn hp) (inv_nonneg.2 hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
    ENNReal.rpow_rpow_inv hp0.ne']

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem 2.14.1 in `L_p`** for VC-subgraph classes (van der Vaart and
Wellner 2023, p. 330, "`J(1, 𝓕, L₂) < ∞` if `𝓕` satisfies the uniform entropy condition"): for
a countable class `𝓕` of measurable functions whose subgraphs shatter no set of more than `V`
points, with a measurable envelope `F ≥ 0` in `L_{2∨p}(P)` and `p ≥ 1`, the moments
`E ‖𝔾ₙ‖_𝓕^p` are bounded uniformly in `n ≥ 1` by a finite constant. -/
theorem exists_lintegral_rpow_empiricalSup_le_of_vcSubgraph (V : ℕ) (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) {p : ℝ} (hp : 1 ≤ p)
    (hFp : eLpNorm F (ENNReal.ofReal (max 2 p)) P ≠ ⊤) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ n : ℕ, 0 < n →
      ∫⁻ y, (ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y) ^ p
        ∂(Measure.pi fun _ : Fin n => P) ≤ B := by
  have hp0 : 0 < p := by linarith
  have hJ := uniformEntropyIntegral_lt_top_of_vcSubgraph V hFm hF0 h𝓕m h𝓕F hV 2
  refine ⟨_, ?_, fun n hn => lintegral_rpow_empiricalSup_le_uniformEntropy P h𝓕c h𝓕m hFm h𝓕F
    hn hp⟩
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (ENNReal.rpow_lt_top_of_nonneg hp0.le ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
  · exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top
  · refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩) hFp
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hJ.ne

/-- **A concrete instance** of `exists_lintegral_rpow_empiricalSup_le_of_vcSubgraph`: for a single
measurable function `g ∈ L_{2∨p}(P)` and `p ≥ 1`, all hypotheses hold (with `F = |g|` and
`V = 0`), so `sup_n E |𝔾ₙ g|^p < ∞`. -/
theorem exists_lintegral_rpow_empiricalSup_singleton_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → ℝ} (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p)
    (hgp : eLpNorm g (ENNReal.ofReal (max 2 p)) P ≠ ⊤) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ n : ℕ, 0 < n →
      ∫⁻ y, (ENNReal.ofReal (Real.sqrt n) * empiricalSup P {g} n y) ^ p
        ∂(Measure.pi fun _ : Fin n => P) ≤ B := by
  have hm : ∀ f ∈ ({g} : Set (𝒳 → ℝ)), Measurable f := by
    rintro _ rfl
    exact hg
  have henv : ∀ f ∈ ({g} : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ |g z| := by
    rintro _ rfl z
    exact le_rfl
  have habs : eLpNorm (fun x => |g x|) (ENNReal.ofReal (max 2 p)) P ≠ ⊤ := by
    have : eLpNorm (fun x => |g x|) (ENNReal.ofReal (max 2 p)) P =
        eLpNorm g (ENNReal.ofReal (max 2 p)) P := by
      simpa [Real.norm_eq_abs] using eLpNorm_norm g hg.aestronglyMeasurable
    rwa [this]
  exact exists_lintegral_rpow_empiricalSup_le_of_vcSubgraph 0 P (countable_singleton g) hm
    (continuous_abs.measurable.comp hg) (fun x => abs_nonneg _) henv
    (fun s hs => card_le_zero_of_shatters_subgraph_singleton g s hs) hp habs

end EmpiricalProcess
