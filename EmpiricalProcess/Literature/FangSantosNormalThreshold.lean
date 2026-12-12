/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosEfronPretest

/-!
# Fang and Santos (2019): the pre-test threshold `κ_n = Φ⁻¹(1 − α_n)`

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.1 (cont.), pp. 391–392: the pre-test estimator (26) of the
derivative of `max{·, 0}` satisfies Assumption 4 provided `κ_n ↑ ∞` and `κ_n/√n ↓ 0` (p. 391),
and the paper suggests `κ_n = Φ⁻¹(1 − α_n)`, `Φ` the standard normal cdf, "for … `α_n ↓ 0`"
(p. 392), reading the pre-test as a test of `θ₀ = 0` whose Type I error `α_n` tends to zero.

## Main results

* `stdNormalQuantile` — `Φ⁻¹(p)`, the generalized inverse of the standard normal cdf.
* `measureReal_gaussianReal_Ici_le` — the Chernoff bound `P(Z ≥ x) ≤ exp(−x²/2)`, `x ≥ 0`.
* `stdNormalQuantile_one_sub_le` — `Φ⁻¹(1 − α) ≤ √(2 log(1/α))` for `0 < α ≤ 1`.
* `tendsto_stdNormalQuantile_one_sub_atTop` — `α_n → 0` (`α_n > 0`) implies `κ_n → ∞`.
* `tendsto_stdNormalQuantile_one_sub_div_sqrt` — if moreover `log(1/α_n)/n → 0`, then
  `κ_n/√n → 0`.
* `stdNormalQuantile_one_sub_example_gap` — **the paper's condition `α_n ↓ 0` alone does not
  give `κ_n/√n → 0`**: for `α_n = 1 − Φ(n)`, `α_n` decreases to `0` but `κ_n = n`.
* `rejection_local_max_zero_efron_normalThreshold`,
  `limsup_rejection_local_max_zero_efron_normalThreshold` — Theorem 3.3 (display (32)) and
  Corollary 3.2 for Example 2.1 with the Efron bootstrap and the pre-test (26) at
  `κ_n = Φ⁻¹(1 − α_n)`, under `0 < α_n ≤ 1`, `α_n → 0` and `log(1/α_n)/n → 0`; every other
  hypothesis is discharged.
* Non-vacuity: `rejection_local_max_zero_efron_normalThreshold_example` (`α_n = 1/(n + 2)`).

## Paper finding

The condition `α_n ↓ 0` of p. 392 does not ensure the condition `κ_n/√n ↓ 0` of p. 391 under
which (26) satisfies Assumption 4: `α_n` may decrease so fast that `κ_n` grows faster than `√n`
(`stdNormalQuantile_one_sub_example_gap`). A sufficient additional condition is
`log(1/α_n) = o(n)`, which holds for every polynomially decreasing `α_n`. This is a gap in a
suggestion, not an error in a theorem.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- The standard normal quantile `Φ⁻¹(p) = inf {x : p ≤ Φ(x)}` (the generalized inverse of the
standard normal cdf). -/
noncomputable def stdNormalQuantile (p : ℝ) : ℝ :=
  genInv (fun x => (gaussianReal 0 1).real (Iic x)) p

/-- **Chernoff bound for the standard normal**: `P(Z ≥ x) ≤ exp(−x²/2)` for `x ≥ 0`. -/
theorem measureReal_gaussianReal_Ici_le {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real (Ici x) ≤ Real.exp (-(x ^ 2 / 2)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) x hx
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) x)
  rw [mgf_id_gaussianReal] at h
  calc (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real {ω | x ≤ id ω} := rfl
    _ ≤ _ := h
    _ = Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
        ring

/-- At `x = √(2 log(1/α))`, `Φ(x) ≥ 1 − α` (`0 < α ≤ 1`). -/
theorem one_sub_le_measureReal_gaussianReal_Iic_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ (gaussianReal 0 1).real (Iic (Real.sqrt (2 * Real.log α⁻¹))) := by
  set x := Real.sqrt (2 * Real.log α⁻¹) with hxdef
  have hlog : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (one_le_inv₀ hα0 |>.2 hα1)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 2 * Real.log α⁻¹ := Real.sq_sqrt (by positivity)
  have htail : (gaussianReal 0 1).real (Ioi x) ≤ α := by
    calc (gaussianReal 0 1).real (Ioi x) ≤ (gaussianReal 0 1).real (Ici x) :=
          measureReal_mono Ioi_subset_Ici_self
      _ ≤ Real.exp (-(x ^ 2 / 2)) := measureReal_gaussianReal_Ici_le hx
      _ = α := by
          rw [hx2, show -(2 * Real.log α⁻¹ / 2) = Real.log α by rw [Real.log_inv]; ring,
            Real.exp_log hα0]
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith

/-- **`Φ⁻¹(1 − α) ≤ √(2 log(1/α))`** for `0 < α ≤ 1`. -/
theorem stdNormalQuantile_one_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdNormalQuantile (1 - α) ≤ Real.sqrt (2 * Real.log α⁻¹) := by
  unfold stdNormalQuantile genInv
  by_cases hb : BddBelow {x | 1 - α ≤ (gaussianReal 0 1).real (Iic x)}
  · exact csInf_le hb (one_sub_le_measureReal_gaussianReal_Iic_sqrt hα0 hα1)
  · rw [Real.sInf_of_not_bddBelow hb]
    exact Real.sqrt_nonneg _

/-- **`α_n → 0` implies `Φ⁻¹(1 − α_n) → ∞`** (for `α_n > 0`): the pre-test threshold of
Fang and Santos (2019), p. 392, satisfies `κ_n → ∞`. -/
theorem tendsto_stdNormalQuantile_one_sub_atTop {α : ℕ → ℝ} (hpos : ∀ n, 0 < α n)
    (hα : Tendsto α atTop (𝓝 0)) :
    Tendsto (fun n => stdNormalQuantile (1 - α n)) atTop atTop := by
  rw [tendsto_atTop]
  intro m
  have hlt : (gaussianReal 0 1).real (Iic m) < 1 := by
    refine (measureReal_gaussianReal_Iic_lt (lt_add_one m)).trans_le ?_
    calc (gaussianReal 0 1).real (Iic (m + 1)) ≤ (gaussianReal 0 1).real univ :=
          measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  filter_upwards [hα.eventually (gt_mem_nhds (sub_pos.2 hlt)),
    hα.eventually (gt_mem_nhds one_pos)] with n hn hn1
  unfold stdNormalQuantile
  refine le_genInv ⟨_, one_sub_le_measureReal_gaussianReal_Iic_sqrt (hpos n) hn1.le⟩
    fun x hx => ?_
  calc (gaussianReal 0 1).real (Iic x) ≤ (gaussianReal 0 1).real (Iic m) :=
        measureReal_mono (Iic_subset_Iic.2 hx.le)
    _ < 1 - α n := by linarith

/-- **`κ_n/√n → 0` for `κ_n = Φ⁻¹(1 − α_n)`** when `0 < α_n ≤ 1`, `α_n → 0` and
`log(1/α_n)/n → 0`: by `κ_n ≤ √(2 log(1/α_n))`. -/
theorem tendsto_stdNormalQuantile_one_sub_div_sqrt {α : ℕ → ℝ} (hpos : ∀ n, 0 < α n)
    (hle : ∀ n, α n ≤ 1) (hα : Tendsto α atTop (𝓝 0))
    (hlog : Tendsto (fun n => Real.log (α n)⁻¹ / n) atTop (𝓝 0)) :
    Tendsto (fun n => stdNormalQuantile (1 - α n) / Real.sqrt n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => Real.sqrt (2 * (Real.log (α n)⁻¹ / n))) atTop (𝓝 0) := by
    have := ((hlog.const_mul 2).sqrt)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [(tendsto_stdNormalQuantile_one_sub_atTop hpos hα).eventually_ge_atTop 0]
      with n hn
    exact div_nonneg hn (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn0), ← Real.sqrt_mul (by
      have : 0 ≤ Real.log (α n)⁻¹ := Real.log_nonneg (one_le_inv₀ (hpos n) |>.2 (hle n))
      positivity), mul_assoc, div_mul_cancel₀ _ hn0.ne']
    exact stdNormalQuantile_one_sub_le (hpos n) (hle n)

/-- **The paper's condition `α_n ↓ 0` does not give `κ_n/√n → 0`** (Fang and Santos (2019),
p. 392, against the requirement `κ_n/√n ↓ 0` of p. 391): for `α_n = 1 − Φ(n)`, `α_n > 0`,
`α_n` is decreasing with limit `0`, and `Φ⁻¹(1 − α_n) = n`, so `κ_n/√n = √n → ∞`. -/
theorem stdNormalQuantile_one_sub_example_gap :
    (∀ n : ℕ, 0 < 1 - (gaussianReal 0 1).real (Iic (n : ℝ))) ∧
      Antitone (fun n : ℕ => 1 - (gaussianReal 0 1).real (Iic (n : ℝ))) ∧
      Tendsto (fun n : ℕ => 1 - (gaussianReal 0 1).real (Iic (n : ℝ))) atTop (𝓝 0) ∧
      (∀ n : ℕ, stdNormalQuantile (1 - (1 - (gaussianReal 0 1).real (Iic (n : ℝ)))) = n) ∧
      Tendsto (fun n : ℕ =>
        stdNormalQuantile (1 - (1 - (gaussianReal 0 1).real (Iic (n : ℝ)))) / Real.sqrt n)
        atTop atTop := by
  have hq : ∀ n : ℕ, stdNormalQuantile (1 - (1 - (gaussianReal 0 1).real (Iic (n : ℝ)))) = n := by
    intro n
    unfold stdNormalQuantile
    rw [sub_sub_cancel]
    exact genInv_eq_of le_rfl fun x hx => measureReal_gaussianReal_Iic_lt hx
  refine ⟨fun n => ?_, fun m n hmn => ?_, ?_, hq, ?_⟩
  · have h := measureReal_gaussianReal_Iic_lt (lt_add_one (n : ℝ))
    have h1 : (gaussianReal 0 1).real (Iic ((n : ℝ) + 1)) ≤ 1 := by
      calc _ ≤ (gaussianReal 0 1).real univ := measureReal_mono (subset_univ _)
        _ = 1 := probReal_univ
    linarith
  · have : (gaussianReal 0 1).real (Iic (m : ℝ)) ≤ (gaussianReal 0 1).real (Iic (n : ℝ)) :=
      measureReal_mono (Iic_subset_Iic.2 (by exact_mod_cast hmn))
    simp only
    linarith
  · have h := tendsto_measure_Iic_atTop (gaussianReal 0 1)
    rw [measure_univ] at h
    have h2 : Tendsto (fun n : ℕ => (gaussianReal 0 1).real (Iic (n : ℝ))) atTop (𝓝 1) := by
      have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (h.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def, Measure.real] using this
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  · simp_rw [hq]
    refine (tendsto_sqrt_natCast_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [eq_div_iff (Real.sqrt_pos.2 hn0).ne', Real.mul_self_sqrt hn0.le]

/-- `log(n + 2)/n → 0`. -/
theorem tendsto_log_natCast_add_two_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp

/-- `α_n = 1/(n + 2)` satisfies the threshold conditions: `0 < α_n ≤ 1`, `α_n → 0` and
`log(1/α_n)/n → 0`. -/
theorem inv_natCast_add_two_threshold :
    (∀ n : ℕ, 0 < ((n : ℝ) + 2)⁻¹) ∧ (∀ n : ℕ, ((n : ℝ) + 2)⁻¹ ≤ 1) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 2)⁻¹)⁻¹ / n) atTop (𝓝 0) := by
  refine ⟨fun n => by positivity,
    fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg' (α := ℝ)]),
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop),
    ?_⟩
  simpa only [inv_inv] using tendsto_log_natCast_add_two_div

/-- **Theorem 3.3 of Fang and Santos (2019) for Example 2.1 with the threshold
`κ_n = Φ⁻¹(1 − α_n)`** (pp. 391–392, 394–395): the conclusion of
`rejection_local_max_zero_efron_pretest` for the pre-test (26) at `κ_n = Φ⁻¹(1 − α_n)`, for any
`0 < α_n ≤ 1` with `α_n → 0` and `log(1/α_n)/n → 0`. The paper asks only `α_n ↓ 0`, which does
not suffice (`stdNormalQuantile_one_sub_example_gap`); monotonicity is not needed. -/
theorem rejection_local_max_zero_efron_normalThreshold {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) {αn : ℕ → ℝ}
    (hpos : ∀ n, 0 < αn n) (hle : ∀ n, αn n ≤ 1) (hαn : Tendsto αn atTop (𝓝 0))
    (hlog : Tendsto (fun n => Real.log (αn n)⁻¹ / n) atTop (𝓝 0)) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα) ≤ liminf (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (stdNormalQuantile (1 - αn n)) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ∧
    limsup (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (stdNormalQuantile (1 - αn n)) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ≤
      ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ici cα) :=
  rejection_local_max_zero_efron_pretest hc hα c
    (tendsto_stdNormalQuantile_one_sub_atTop hpos hαn)
    (tendsto_stdNormalQuantile_one_sub_div_sqrt hpos hle hαn hlog)

/-- **Corollary 3.2 of Fang and Santos (2019)** (p. 396) for the test of
`rejection_local_max_zero_efron_normalThreshold`: along the null paths `N(λ/√n, 1)`, `λ ≤ 0`,
the asymptotic rejection probability is at most `α`. -/
theorem limsup_rejection_local_max_zero_efron_normalThreshold {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {c : ℝ} (hc0 : c ≤ 0) {αn : ℕ → ℝ}
    (hpos : ∀ n, 0 < αn n) (hle : ∀ n, αn n ≤ 1) (hαn : Tendsto αn atTop (𝓝 0))
    (hlog : Tendsto (fun n => Real.log (αn n)⁻¹ / n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (stdNormalQuantile (1 - αn n)) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ≤ ENNReal.ofReal α :=
  limsup_rejection_local_max_zero_efron_pretest hc hα hc0
    (tendsto_stdNormalQuantile_one_sub_atTop hpos hαn)
    (tendsto_stdNormalQuantile_one_sub_div_sqrt hpos hle hαn hlog)

/-- **Non-vacuity of `rejection_local_max_zero_efron_normalThreshold`**: with
`α_n = 1/(n + 2)` (so `κ_n = Φ⁻¹(1 − 1/(n + 2))`) and `α = 1 − Φ(1)` (`cα = 1`), Theorem 3.3
holds for every local parameter `λ`. -/
theorem rejection_local_max_zero_efron_normalThreshold_example (c : ℝ) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi 1) ≤ liminf (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (stdNormalQuantile (1 - ((n : ℝ) + 2)⁻¹)) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * max (finMean y) 0}) atTop := by
  obtain ⟨h1, h2, h3, h4⟩ := inv_natCast_add_two_threshold
  exact (rejection_local_max_zero_efron_normalThreshold one_pos (by ring) c h1 h2 h3 h4).1

end EmpiricalProcess
