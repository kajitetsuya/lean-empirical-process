/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyVariational

/-!
# Attainment in the variational formulas for entropy (Problem 2.15.3 (i), (i'))

van der Vaart and Wellner (2023), §2.15, Problem 2.15.3 (printed p. 375). For a nonnegative
random variable `Y` with `E|Y log Y| < ∞`, the entropy `Ent(Y) = E φ(Y) − φ(EY)`,
`φ(y) = y log y`, satisfies (i) `Ent(Y) = sup {E YU : E eᵁ = 1}` and
(i') `Ent(Y) = sup {E Y log(V/EV) : V > 0}`. The book asserts that the supremum in (i) is
attained at `U = log Y − log EY` and the one in (i') at `V = cY`. These maximizers are
admissible (real-valued, respectively positive) only when `Y > 0` a.s. This file shows that
when `0 < P(Y = 0) < 1` the suprema over real-valued `U` and positive `V` are not attained.
(When `Y = 0` a.s. they are attained trivially.)

## Main results

* `integral_mul_lt_entropy`: if `EY > 0` and `P(Y = 0) > 0`, then `E YU < Ent(Y)` for every
  real-valued `U` with `E eᵁ = 1` (no measurability or integrability of `U` assumed).
* `exists_integral_mul_eq_entropy_iff`: the supremum in (i) is attained by some real-valued `U`
  if and only if `Y > 0` a.s. or `Y = 0` a.s.
* `not_exists_integral_mul_eq_entropy`: in the book's terms, for `0 < P(Y = 0) < 1` the
  supremum in (i) is not attained.
* `integral_mul_log_div_lt_entropy`, `not_exists_integral_mul_log_div_eq_entropy`: the same for
  (i') over `V > 0` a.s.
* `entropy_pos_of_measure_eq_zero_ne_zero`: `Ent(Y) > 0` in this situation.
* `exists_entropy_not_attained_example`: non-vacuity, a two-point variable with
  `P(Y = 0) = 1/2` for which both suprema equal `log 2` and neither is attained.

## Proof idea

Young's inequality `yw ≤ y log y − y + e^w` (`y ≥ 0`), applied with `w = U + log EY`, gives a
nonnegative integrand `f` with `E f = Ent(Y) − E YU`. On `{Y = 0}` the integrand equals
`EY · eᵁ > 0`, so `E f > 0` as soon as `P(Y = 0) > 0`.

## Conventions

As in the rest of the library, `E|Y log Y| < ∞` is assumed (the book allows `Ent(Y) = +∞`).
Lean's Bochner integral is `0` for non-integrable functions; the strict inequalities cover
those cases too, since `Ent(Y) > 0` here. The non-attainment does not depend on this convention:
if `YU` is not integrable, its positive part is still integrable by Young's inequality
`YU ≤ Y log Y − Y log EY − Y + EY · eᵁ`, so the book's `E YU` equals `−∞`.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set Filter

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → ℝ}

/-- Strict inequality in **Problem 2.15.3(i)** when `YU` is integrable. -/
private theorem integral_mul_lt_entropy_of_integrable (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ)
    (hm0 : 0 < ∫ x, Y x ∂μ) (hz : μ {x | Y x = 0} ≠ 0) {U : α → ℝ}
    (hU : ∫ x, exp (U x) ∂μ = 1) (hYU : Integrable (fun x => Y x * U x) μ) :
    ∫ x, Y x * U x ∂μ < entropy μ Y := by
  have hYi := integrable_of_integrable_mul_log hY hYl
  have hEi := integrable_exp_of_integral_eq_one hU
  set m := ∫ x, Y x ∂μ with hm
  set f : α → ℝ := fun x =>
    Y x * log (Y x) - Y x * log m - Y x + m * exp (U x) - Y x * U x with hf
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [hY0] with x hx
    simp only [hf, Pi.zero_apply]
    rcases hx.eq_or_lt with h | h
    · rw [← h]; simp; exact (mul_pos hm0 (exp_pos _)).le
    · have := mul_le_mul_log_sub_add_exp (w := U x + log m) h
      rw [exp_add, exp_log hm0] at this
      nlinarith [mul_comm (exp (U x)) m]
  have h1 : Integrable (fun x => Y x * log (Y x) - Y x * log m) μ := hYl.sub (hYi.mul_const _)
  have h2 : Integrable (fun x => Y x * log (Y x) - Y x * log m - Y x) μ := h1.sub hYi
  have h3 : Integrable (fun x => m * exp (U x)) μ := hEi.const_mul m
  have h4 : Integrable (fun x => Y x * log m) μ := hYi.mul_const _
  have h5 : Integrable (fun x => Y x * log (Y x) - Y x * log m - Y x + m * exp (U x)) μ :=
    h2.add h3
  have hfi : Integrable f μ := h5.sub hYU
  have hsupp : {x | Y x = 0} ⊆ Function.support f := fun x hx => by
    have hx' : Y x = 0 := hx
    simp only [Function.mem_support, hf, hx']
    simp only [zero_mul, sub_zero, zero_add, ne_eq]
    exact (mul_pos hm0 (exp_pos _)).ne'
  have hpos : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hf0 hfi]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 hz) (measure_mono hsupp)
  have hval : ∫ x, f x ∂μ = entropy μ Y - ∫ x, Y x * U x ∂μ := by
    simp only [hf]
    rw [integral_sub h5 hYU, integral_add h2 h3, integral_sub h1 hYi,
      integral_sub hYl h4, integral_mul_const, integral_const_mul, hU]
    unfold entropy
    rw [← hm]
    ring
  linarith

/-- `Ent(Y) > 0` when `EY > 0` and `P(Y = 0) > 0` (`Y ≥ 0` a.e., `Y log Y` integrable). -/
theorem entropy_pos_of_measure_eq_zero_ne_zero (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ)
    (hm0 : 0 < ∫ x, Y x ∂μ) (hz : μ {x | Y x = 0} ≠ 0) : 0 < entropy μ Y := by
  have := integral_mul_lt_entropy_of_integrable hY hY0 hYl hm0 hz (U := fun _ => 0)
    (by simp) (by simp)
  simpa using this

/-- Strict form of the upper bound in **Problem 2.15.3(i)** (p. 375): if `Y ≥ 0` a.e. with
`Y log Y` integrable, `EY > 0` and `P(Y = 0) > 0`, then `E YU < Ent(Y)` for every real-valued `U`
with `E eᵁ = 1`. No measurability or integrability of `U` or `YU` is assumed. -/
theorem integral_mul_lt_entropy (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (hm0 : 0 < ∫ x, Y x ∂μ)
    (hz : μ {x | Y x = 0} ≠ 0) {U : α → ℝ} (hU : ∫ x, exp (U x) ∂μ = 1) :
    ∫ x, Y x * U x ∂μ < entropy μ Y := by
  by_cases hYU : Integrable (fun x => Y x * U x) μ
  · exact integral_mul_lt_entropy_of_integrable hY hY0 hYl hm0 hz hU hYU
  · rw [integral_undef hYU]
    exact entropy_pos_of_measure_eq_zero_ne_zero hY hY0 hYl hm0 hz

omit [IsProbabilityMeasure μ] in
/-- `Ent(Y) = 0` when `Y = 0` a.e. -/
private theorem entropy_eq_zero_of_ae_eq_zero (hz : Y =ᵐ[μ] 0) : entropy μ Y = 0 := by
  have h1 : ∫ x, Y x * log (Y x) ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hz.mono fun x hx => by simp [hx])]
    simp
  have h2 : ∫ x, Y x ∂μ = 0 := by
    rw [integral_congr_ae hz]; simp
  unfold entropy
  rw [h1, h2]
  simp

/-- If `Y ≥ 0` a.e., `Y > 0` fails on a non-null set and `Y = 0` a.e. fails, then `EY > 0` and
`P(Y = 0) > 0`. -/
private theorem integral_pos_and_measure_ne_zero (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ)
    (hpos : ¬ ∀ᵐ x ∂μ, 0 < Y x) (hzero : ¬ Y =ᵐ[μ] 0) :
    0 < ∫ x, Y x ∂μ ∧ μ {x | Y x = 0} ≠ 0 := by
  refine ⟨?_, fun h => hpos ?_⟩
  · rcases (integral_nonneg_of_ae hY0).eq_or_lt with h0 | h0
    · exact absurd (ae_eq_zero_of_integral_eq_zero hY hY0 hYl h0.symm) hzero
    · exact h0
  · have hz : ∀ᵐ x ∂μ, Y x ≠ 0 := by
      rw [ae_iff]; simpa using h
    filter_upwards [hz, hY0] with x h1 h2
    exact lt_of_le_of_ne h2 (Ne.symm h1)

/-- **Attainment in Problem 2.15.3(i)** (p. 375), characterized: for `Y ≥ 0` a.e. with
`Y log Y` integrable, some real-valued `U` with `E eᵁ = 1` satisfies `E YU = Ent(Y)` if and only
if `Y > 0` a.e. or `Y = 0` a.e. -/
theorem exists_integral_mul_eq_entropy_iff (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    (∃ U : α → ℝ, ∫ x, exp (U x) ∂μ = 1 ∧ ∫ x, Y x * U x ∂μ = entropy μ Y) ↔
      (∀ᵐ x ∂μ, 0 < Y x) ∨ Y =ᵐ[μ] 0 := by
  constructor
  · rintro ⟨U, hU, heq⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hm0, hz⟩ := integral_pos_and_measure_ne_zero hY hY0 hYl hcon.1 hcon.2
    exact (integral_mul_lt_entropy hY hY0 hYl hm0 hz hU).ne heq
  · rintro (hpos | hzero)
    · exact ⟨_, integral_mul_log_sub_log_eq_entropy hY hpos hYl⟩
    · exact ⟨fun _ => 0, by simp, by simp [entropy_eq_zero_of_ae_eq_zero hzero]⟩

/-- `P(Y = 0) < 1` forces `EY > 0` (for `Y ≥ 0` a.e. with `Y log Y` integrable). -/
private theorem integral_pos_of_measure_lt_one (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ)
    (h1 : μ {x | Y x = 0} < 1) : 0 < ∫ x, Y x ∂μ := by
  rcases (integral_nonneg_of_ae hY0).eq_or_lt with h0 | h0
  · have hz := ae_eq_zero_of_integral_eq_zero hY hY0 hYl h0.symm
    have hc : μ {x | Y x = 0}ᶜ = 0 := by
      rw [← ae_iff.mp (hz.mono fun x hx => (hx : Y x = 0))]
      rfl
    have := measure_univ_le_add_compl (μ := μ) {x | Y x = 0}
    rw [hc, add_zero, measure_univ] at this
    exact absurd h1 (not_lt.2 this)
  · exact h0

/-- **Non-attainment in Problem 2.15.3(i)** (p. 375), in the book's terms: if
`0 < P(Y = 0) < 1` (with `Y ≥ 0` a.e. and `Y log Y` integrable), no real-valued `U` with
`E eᵁ = 1` attains `E YU = Ent(Y)`, although `Ent(Y)` is the supremum
(`isLUB_entropy_integral_mul`). The book's maximizer `log Y − log EY` takes the value `−∞` on
`{Y = 0}`. -/
theorem not_exists_integral_mul_eq_entropy (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (hz0 : 0 < μ {x | Y x = 0})
    (hz1 : μ {x | Y x = 0} < 1) :
    ¬ ∃ U : α → ℝ, ∫ x, exp (U x) ∂μ = 1 ∧ ∫ x, Y x * U x ∂μ = entropy μ Y := by
  rintro ⟨U, hU, heq⟩
  exact (integral_mul_lt_entropy hY hY0 hYl (integral_pos_of_measure_lt_one hY hY0 hYl hz1)
    hz0.ne' hU).ne heq

/-- Strict form of the upper bound in **Problem 2.15.3(i')** (p. 375): if `Y ≥ 0` a.e. with
`Y log Y` integrable, `EY > 0` and `P(Y = 0) > 0`, then `E Y log(V/EV) < Ent(Y)` for every `V`
with `V > 0` a.e. (If `V` is not integrable, the left side is `0` in Lean.) -/
theorem integral_mul_log_div_lt_entropy (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (hm0 : 0 < ∫ x, Y x ∂μ)
    (hz : μ {x | Y x = 0} ≠ 0) {V : α → ℝ} (hV0 : ∀ᵐ x ∂μ, 0 < V x) :
    ∫ x, Y x * log (V x / ∫ z, V z ∂μ) ∂μ < entropy μ Y := by
  by_cases hV : Integrable V μ
  · have hpos : 0 < ∫ z, V z ∂μ := integral_pos_of_ae_pos hV hV0
    refine integral_mul_lt_entropy hY hY0 hYl hm0 hz ?_
    have : ∀ᵐ x ∂μ, exp (log (V x / ∫ z, V z ∂μ)) = V x / ∫ z, V z ∂μ :=
      hV0.mono fun x hx => exp_log (div_pos hx hpos)
    rw [integral_congr_ae this, integral_div, div_self hpos.ne']
  · rw [integral_undef hV]
    simp only [div_zero, log_zero, mul_zero, integral_zero]
    exact entropy_pos_of_measure_eq_zero_ne_zero hY hY0 hYl hm0 hz

/-- **Non-attainment in Problem 2.15.3(i')** (p. 375): if `0 < P(Y = 0) < 1` (with `Y ≥ 0` a.e.
and `Y log Y` integrable), no `V > 0` a.e. attains `E Y log(V/EV) = Ent(Y)`, although `Ent(Y)` is
the supremum (`isLUB_entropy_integral_mul_log_div`). -/
theorem not_exists_integral_mul_log_div_eq_entropy (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ)
    (hz0 : 0 < μ {x | Y x = 0}) (hz1 : μ {x | Y x = 0} < 1) :
    ¬ ∃ V : α → ℝ, (∀ᵐ x ∂μ, 0 < V x) ∧
      ∫ x, Y x * log (V x / ∫ z, V z ∂μ) ∂μ = entropy μ Y := by
  rintro ⟨V, hV, heq⟩
  exact (integral_mul_log_div_lt_entropy hY hY0 hYl
    (integral_pos_of_measure_lt_one hY hY0 hYl hz1) hz0.ne' hV).ne heq

/-- Non-vacuity: on `Bool` with `Q{true} = Q{false} = 1/2`, `Y = 2·1{true}` has
`P(Y = 0) = 1/2`, `Ent(Y) = log 2 > 0`, the suprema in (i) and (i') both equal `log 2`, and
neither is attained. -/
theorem exists_entropy_not_attained_example :
    ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧
      Q {b | (if b then (2 : ℝ) else 0) = 0} = 1 / 2 ∧
      entropy Q (fun b => if b then (2 : ℝ) else 0) = log 2 ∧ 0 < log 2 ∧
      IsLUB {s | ∃ U : Bool → ℝ, ∫ b, exp (U b) ∂Q = 1 ∧
        ∫ b, (if b then (2 : ℝ) else 0) * U b ∂Q = s} (log 2) ∧
      (¬ ∃ U : Bool → ℝ, ∫ b, exp (U b) ∂Q = 1 ∧
        ∫ b, (if b then (2 : ℝ) else 0) * U b ∂Q = log 2) ∧
      IsLUB {s | ∃ V : Bool → ℝ, (∀ᵐ b ∂Q, 0 < V b) ∧
        ∫ b, (if b then (2 : ℝ) else 0) * log (V b / ∫ z, V z ∂Q) ∂Q = s} (log 2) ∧
      (¬ ∃ V : Bool → ℝ, (∀ᵐ b ∂Q, 0 < V b) ∧
        ∫ b, (if b then (2 : ℝ) else 0) * log (V b / ∫ z, V z ∂Q) ∂Q = log 2) := by
  obtain ⟨Q, hQ, hQ0, hE, hEnt, hlog, -, hLUB, hLUB'⟩ := exists_entropy_variational_example
  set Y : Bool → ℝ := fun b => if b then (2 : ℝ) else 0 with hYdef
  have hset : {b : Bool | Y b = 0} = {false} := by
    ext b; cases b <;> simp [hYdef]
  have hQf : Q {false} = 1 / 2 := by
    have h := hQ0
    rw [measureReal_def] at h
    have hne : Q {false} ≠ ⊤ := measure_ne_top Q _
    rw [← ENNReal.ofReal_toReal hne, h]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hz : Q {b | Y b = 0} = 1 / 2 := by rw [hset, hQf]
  have hYm : AEStronglyMeasurable Y Q := (measurable_of_countable _).aestronglyMeasurable
  have hY0 : 0 ≤ᵐ[Q] Y := Eventually.of_forall fun b => by
    simp only [hYdef, Pi.zero_apply]; split_ifs <;> norm_num
  have hYl : Integrable (fun b => Y b * log (Y b)) Q := Integrable.of_finite
  have hz0 : 0 < Q {b | Y b = 0} := by rw [hz]; norm_num
  have hz1 : Q {b | Y b = 0} < 1 := by
    rw [hz]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  refine ⟨Q, hQ, hz, hEnt, hlog, hLUB, ?_, hLUB', ?_⟩
  · rw [← hEnt]; exact not_exists_integral_mul_eq_entropy hYm hY0 hYl hz0 hz1
  · rw [← hEnt]; exact not_exists_integral_mul_log_div_eq_entropy hYm hY0 hYl hz0 hz1

end EmpiricalProcess.EntropyMethod
