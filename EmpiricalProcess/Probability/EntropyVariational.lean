/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyProblems

/-!
# Variational formulas for entropy for unbounded variables (Problem 2.15.3 (i), (i'), (ii))

van der Vaart and Wellner (2023), §2.15, Problem 2.15.3 (printed p. 375). For a nonnegative
random variable `Y` with `E|Y log Y| < ∞`, the entropy `Ent(Y) = E φ(Y) − φ(EY)`,
`φ(y) = y log y`, satisfies

* (ii) `Ent(Y) = inf_{r > 0} E(φ(Y) − (1 + log r)Y + r) = inf_{r > 0} r E h(Y/r)`, with
  `h(y) = y(log y − 1) + 1`, the infimum being attained at `r = EY` when `EY > 0`;
* (i) `Ent(Y) = sup {E YU : E eᵁ = 1}`, attained at `U = log Y − log EY` when `Y > 0` a.s.;
* (i') `Ent(Y) = sup {E Y log(V/EV) : V > 0}`, attained at `V = cY`, `c > 0`, when `Y > 0` a.s.

No boundedness is assumed: `Y` is only a.e. measurable, a.e. nonnegative, with `Y log Y`
integrable (integrability of `Y` itself follows, `integrable_of_integrable_mul_log`), and `U`,
`V` are arbitrary.

## Main results

* `entropy_le_integral_mul_log_sub`, `integral_mul_log_sub_at_integral`,
  `isLeast_entropy_variational`, `isGLB_entropy_variational`, `entropy_eq_sInf_variational`:
  **Problem 2.15.3(ii)**; `mul_integral_bennettH_div`, `entropy_eq_sInf_mul_integral_bennettH`:
  its second form `Ent(Y) = inf_{r > 0} r E h(Y/r)`;
  `entropy_lt_integral_mul_log_sub_of_integral_eq_zero`: the infimum is not attained when
  `EY = 0`.
* `integral_mul_le_entropy_of_nonneg`: the upper bound of **Problem 2.15.3(i)** for an arbitrary
  `U` with `E eᵁ = 1`; `integral_mul_log_sub_log_eq_entropy`: attainment for `Y > 0` a.s.;
  `exists_integral_exp_eq_one_and_entropy_sub_le`: near-maximizers `U = log(Y + δ) − log(EY + δ)`
  in general; `isLUB_entropy_integral_mul`: the supremum formula.
* `integral_mul_log_div_le_entropy_of_nonneg`, `integral_mul_log_div_const_mul_eq_entropy`,
  `isLUB_entropy_integral_mul_log_div`: the same for **Problem 2.15.3(i')**.
* `entropy_nonneg_of_nonneg`: `Ent(Y) ≥ 0`.

## Deviations from the book

* `E|Y log Y| < ∞` is assumed throughout (the book allows any nonnegative `Y`, with `Ent(Y)`
  possibly `+∞`).
* In (ii) the infimum is over `r > 0`, so for `EY = 0` (that is, `Y = 0` a.s.) it is not
  attained: `E(φ(Y) − (1 + log r)Y + r) = Ent(Y) + r`. The attainment at `r = EY` needs `EY > 0`.
* In (i) the stated maximizer `U = log Y − log EY` is real-valued only when `Y > 0` a.s.; with
  `U = −∞` allowed on `{Y = 0}` the claim holds (a reading issue). When `EY = 0` the book's
  `U = log 0 − log 0` is undefined, although then every `U` with `E eᵁ = 1` attains
  (`E YU = 0 = Ent(Y)`).
* In (i') the claim that the supremum over `V > 0` is attained at `V = cY` is a minor error when
  `P(Y = 0) > 0`: then `cY` violates `V > 0` (only the relaxation `V ≥ 0` rescues it). Attainment
  is proved here for `Y > 0` a.s.
* For general nonnegative `Y` the supremum formulas are proved through near-maximizers. A
  real-valued `U` does not attain the supremum in (i) when `0 < P(Y = 0) < 1`: equality in Young's
  inequality, integrated against `E eᵁ = 1`, forces `eᵁ = 0` a.s. on `{Y = 0}`, which is
  impossible. When `Y = 0` a.s. it is attained trivially. The non-attainment (also for (i')) is
  proved in `EmpiricalProcess.Statistics.EntropyVariationalAttainment`.
* Lean's Bochner integral is `0` for non-integrable functions. In the upper bounds of (i) and
  (i') no integrability of `YU` or `V` is assumed; in the non-integrable cases the left side is
  `0 ≤ Ent(Y)`.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set Filter

section Scalar

/-- `|y| ≤ e + |y log y|` for every real `y`. -/
theorem abs_le_exp_one_add_abs_mul_log (y : ℝ) : |y| ≤ exp 1 + |y * log y| := by
  rcases le_or_gt |y| (exp 1) with h | h
  · have := abs_nonneg (y * log y); linarith
  · have h1 : 1 ≤ log |y| := by
      rw [← log_exp 1]; exact log_le_log (exp_pos 1) h.le
    rw [abs_mul, ← log_abs, abs_of_nonneg (zero_le_one.trans h1)]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
    have := exp_pos 1
    linarith

/-- The scalar inequality behind Problem 2.15.3(ii): `(1 + log r)m − r ≤ m log m` for `m ≥ 0`,
`r > 0`. -/
theorem one_add_log_mul_sub_le_mul_log {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) :
    (1 + log r) * m - r ≤ m * log m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp; exact hr.le
  · have := mul_le_mul_log_sub_add_exp (w := log r) hm
    rw [exp_log hr] at this
    linarith

/-- `y log y ≤ y log(y + δ)` for `y ≥ 0`, `δ ≥ 0`. -/
theorem mul_log_le_mul_log_add {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) :
    y * log y ≤ y * log (y + δ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · exact mul_le_mul_of_nonneg_left (log_le_log hy (by linarith)) hy.le

/-- `y log(y + δ) ≤ y log y + δ` for `y ≥ 0`, `δ ≥ 0`. -/
theorem mul_log_add_le {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) :
    y * log (y + δ) ≤ y * log y + δ := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa using hδ
  · have h1 : log (y + δ) - log y ≤ (y + δ) / y - 1 := by
      rw [← log_div (by linarith) hy.ne']
      exact log_le_sub_one_of_pos (div_pos (by linarith) hy)
    have h2 : y * ((y + δ) / y - 1) = δ := by field_simp; ring
    have := mul_le_mul_of_nonneg_left h1 hy.le
    nlinarith

/-- The pointwise identity behind the second form of Problem 2.15.3(ii):
`r h(y/r) = y log y − (1 + log r)y + r` for `r > 0` and every real `y`. -/
theorem mul_bennettH_div (y : ℝ) {r : ℝ} (hr : 0 < r) :
    r * Talagrand.bennettH (y / r) = y * log y - (1 + log r) * y + r := by
  unfold Talagrand.bennettH
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [log_div hy hr.ne']
    field_simp
    ring

end Scalar

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ}

/-- If `Y log Y` is integrable for a finite measure, so is `Y`. -/
theorem integrable_of_integrable_mul_log [IsFiniteMeasure μ] (hY : AEStronglyMeasurable Y μ)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) : Integrable Y μ := by
  refine Integrable.mono' ((integrable_const (exp 1)).add hYl.abs) hY
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_exp_one_add_abs_mul_log (Y x)

variable [IsProbabilityMeasure μ]

/-- `E(φ(Y) − (1 + log r)Y + r) = Eφ(Y) − (1 + log r)EY + r`. -/
theorem integral_mul_log_sub (hY : Integrable Y μ)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (r : ℝ) :
    ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ =
      ∫ x, Y x * log (Y x) ∂μ - (1 + log r) * ∫ x, Y x ∂μ + r := by
  have h1 : Integrable (fun x => Y x * log (Y x) - (1 + log r) * Y x) μ :=
    hYl.sub (hY.const_mul _)
  rw [integral_add h1 (integrable_const r), integral_sub hYl (hY.const_mul _),
    integral_const_mul]
  simp

/-! ### Problem 2.15.3(ii) -/

/-- The upper bound in **Problem 2.15.3(ii)** (p. 375), without boundedness: for `Y ≥ 0` a.e.
with `Y log Y` integrable and every `r > 0`, `Ent(Y) ≤ E(φ(Y) − (1 + log r)Y + r)`. -/
theorem entropy_le_integral_mul_log_sub (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) {r : ℝ} (hr : 0 < r) :
    entropy μ Y ≤ ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ := by
  have hYi := integrable_of_integrable_mul_log hY hYl
  rw [integral_mul_log_sub hYi hYl]
  unfold entropy
  have := one_add_log_mul_sub_le_mul_log (integral_nonneg_of_ae hY0) hr
  linarith

/-- The attainment in **Problem 2.15.3(ii)**: at `r = EY` the variational expression equals
`Ent(Y)` (for every a.e. strongly measurable `Y` with `Y log Y` integrable; no sign condition). -/
theorem integral_mul_log_sub_at_integral (hY : AEStronglyMeasurable Y μ)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    ∫ x, (Y x * log (Y x) - (1 + log (∫ z, Y z ∂μ)) * Y x + ∫ z, Y z ∂μ) ∂μ =
      entropy μ Y := by
  rw [integral_mul_log_sub (integrable_of_integrable_mul_log hY hYl) hYl]
  unfold entropy
  ring

/-- **Problem 2.15.3(ii)** (p. 375) with attainment: if `Y ≥ 0` a.e., `Y log Y` is integrable and
`EY > 0`, then `Ent(Y)` is the least value of `r ↦ E(φ(Y) − (1 + log r)Y + r)` on `r > 0`,
attained at `r = EY`. -/
theorem isLeast_entropy_variational (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (hpos : 0 < ∫ x, Y x ∂μ) :
    IsLeast ((fun r => ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ) '' Ioi 0)
      (entropy μ Y) :=
  ⟨⟨∫ x, Y x ∂μ, hpos, integral_mul_log_sub_at_integral hY hYl⟩, by
    rintro _ ⟨r, hr, rfl⟩
    exact entropy_le_integral_mul_log_sub hY hY0 hYl hr⟩

/-- **Problem 2.15.3(ii)** (p. 375) as an infimum, for every `Y ≥ 0` a.e. with `Y log Y`
integrable (including `EY = 0`): `Ent(Y)` is the greatest lower bound of
`r ↦ E(φ(Y) − (1 + log r)Y + r)` over `r > 0`. -/
theorem isGLB_entropy_variational (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    IsGLB ((fun r => ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ) '' Ioi 0)
      (entropy μ Y) := by
  have hm0 := integral_nonneg_of_ae hY0
  rcases hm0.eq_or_lt with hm | hm
  · refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact entropy_le_integral_mul_log_sub hY hY0 hYl hr
    · -- the values are `Ent(Y) + r`
      have hval : ∀ r, ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ = entropy μ Y + r :=
        fun r => by
          rw [integral_mul_log_sub (integrable_of_integrable_mul_log hY hYl) hYl, ← hm]
          unfold entropy; rw [← hm]; ring
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := hb ⟨ε / 2, half_pos hε, rfl⟩
      simp only [hval] at this
      linarith
  · exact (isLeast_entropy_variational hY hY0 hYl hm).isGLB

/-- **Problem 2.15.3(ii)** (p. 375): `Ent(Y) = inf_{r > 0} E(φ(Y) − (1 + log r)Y + r)` for every
`Y ≥ 0` a.e. with `Y log Y` integrable. -/
theorem entropy_eq_sInf_variational (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    entropy μ Y =
      sInf ((fun r => ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ) '' Ioi 0) :=
  ((isGLB_entropy_variational hY hY0 hYl).csInf_eq ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩).symm

omit [IsProbabilityMeasure μ] in
/-- The second form of **Problem 2.15.3(ii)**: `r E h(Y/r) = E(φ(Y) − (1 + log r)Y + r)` for
`r > 0`, `h(y) = y(log y − 1) + 1` (no integrability needed). -/
theorem mul_integral_bennettH_div (Y : α → ℝ) {r : ℝ} (hr : 0 < r) :
    r * ∫ x, Talagrand.bennettH (Y x / r) ∂μ =
      ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ := by
  rw [← integral_const_mul]
  simp_rw [mul_bennettH_div _ hr]

/-- **Problem 2.15.3(ii)**, second form: `Ent(Y) = inf_{r > 0} r E h(Y/r)`. -/
theorem entropy_eq_sInf_mul_integral_bennettH (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    entropy μ Y = sInf ((fun r => r * ∫ x, Talagrand.bennettH (Y x / r) ∂μ) '' Ioi 0) := by
  rw [entropy_eq_sInf_variational hY hY0 hYl]
  congr 1
  exact image_congr fun r hr => (mul_integral_bennettH_div Y hr).symm

/-- The infimum of **Problem 2.15.3(ii)** is not attained when `EY = 0`: then
`Ent(Y) < E(φ(Y) − (1 + log r)Y + r)` for every `r > 0`. (The book's attainment at `r = EY`
requires `EY > 0`.) -/
theorem entropy_lt_integral_mul_log_sub_of_integral_eq_zero (hY : AEStronglyMeasurable Y μ)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (h0 : ∫ x, Y x ∂μ = 0) {r : ℝ}
    (hr : 0 < r) : entropy μ Y < ∫ x, (Y x * log (Y x) - (1 + log r) * Y x + r) ∂μ := by
  rw [integral_mul_log_sub (integrable_of_integrable_mul_log hY hYl) hYl, h0]
  unfold entropy
  rw [h0]
  simp
  exact hr

/-! ### Problem 2.15.3(i) -/

/-- If `Y ≥ 0` a.e. (with `Y log Y` integrable) and `EY = 0`, then `Y = 0` a.e. -/
theorem ae_eq_zero_of_integral_eq_zero (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (h0 : ∫ x, Y x ∂μ = 0) :
    Y =ᵐ[μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hY0 (integrable_of_integrable_mul_log hY hYl)).1 h0

omit [IsProbabilityMeasure μ] in
/-- `E eᵁ = 1` forces `eᵁ` to be integrable. -/
theorem integrable_exp_of_integral_eq_one {U : α → ℝ} (hU : ∫ x, exp (U x) ∂μ = 1) :
    Integrable (fun x => exp (U x)) μ := by
  by_contra h
  rw [integral_undef h] at hU
  exact zero_ne_one hU

/-- A function that is a.e. positive and integrable has positive integral. -/
theorem integral_pos_of_ae_pos {f : α → ℝ} (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rcases (integral_nonneg_of_ae (h.mono fun x hx => hx.le)).eq_or_lt with h0 | h0
  · have hz := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun x hx => hx.le) hf).1 h0.symm
    have : ∀ᵐ x ∂μ, False := (hz.and h).mono fun x ⟨h1, h2⟩ => by
      simp only [Pi.zero_apply] at h1; linarith
    rw [ae_iff] at this
    simp at this
  · exact h0

/-- The upper bound of **Problem 2.15.3(i)** when `YU` is integrable. -/
theorem integral_mul_le_entropy_of_integrable (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) {U : α → ℝ}
    (hU : ∫ x, exp (U x) ∂μ = 1) (hYU : Integrable (fun x => Y x * U x) μ) :
    ∫ x, Y x * U x ∂μ ≤ entropy μ Y := by
  have hYi := integrable_of_integrable_mul_log hY hYl
  have hEi := integrable_exp_of_integral_eq_one hU
  set m := ∫ x, Y x ∂μ with hm
  rcases (integral_nonneg_of_ae hY0).eq_or_lt with hm0 | hm0
  · have hz := ae_eq_zero_of_integral_eq_zero hY hY0 hYl hm0.symm
    have h1 : ∫ x, Y x * U x ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hz.mono fun x hx => by simp [hx])]
      simp
    have h2 : ∫ x, Y x * log (Y x) ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hz.mono fun x hx => by simp [hx])]
      simp
    unfold entropy
    rw [h1, h2, ← hm0]
    simp
  · have hpt : ∀ᵐ x ∂μ, Y x * U x ≤ Y x * log (Y x) - Y x * log m - Y x + m * exp (U x) := by
      filter_upwards [hY0] with x hx
      rcases hx.eq_or_lt with h | h
      · rw [← h]; simp; exact (mul_pos hm0 (exp_pos _)).le
      · have := mul_le_mul_log_sub_add_exp (w := U x + log m) h
        rw [exp_add, exp_log hm0] at this
        linarith [mul_comm (exp (U x)) m]
    have hR : Integrable (fun x => Y x * log (Y x) - Y x * log m - Y x + m * exp (U x)) μ :=
      ((hYl.sub (hYi.mul_const _)).sub hYi).add (hEi.const_mul m)
    have := integral_mono_ae hYU hR hpt
    have h1 : Integrable (fun x => Y x * log (Y x) - Y x * log m) μ := hYl.sub (hYi.mul_const _)
    have h2 : Integrable (fun x => Y x * log (Y x) - Y x * log m - Y x) μ := h1.sub hYi
    have h3 : Integrable (fun x => m * exp (U x)) μ := hEi.const_mul m
    have h4 : Integrable (fun x => Y x * log m) μ := hYi.mul_const _
    rw [integral_add h2 h3, integral_sub h1 hYi, integral_sub hYl h4,
      integral_mul_const, integral_const_mul, hU] at this
    unfold entropy
    rw [← hm]
    linarith

/-- `Ent(Y) ≥ 0` for `Y ≥ 0` a.e. with `Y log Y` integrable. -/
theorem entropy_nonneg_of_nonneg (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) : 0 ≤ entropy μ Y := by
  have := integral_mul_le_entropy_of_integrable hY hY0 hYl (U := fun _ => 0) (by simp)
    (by simp)
  simpa using this

/-- The upper bound of **Problem 2.15.3(i)** (p. 375) for an arbitrary `U` with `E eᵁ = 1`: for
`Y ≥ 0` a.e. with `Y log Y` integrable, `E YU ≤ Ent(Y)`. No measurability or integrability of `U`
or `YU` is assumed (if `YU` is not integrable, the left side is `0`). -/
theorem integral_mul_le_entropy_of_nonneg (hY : AEStronglyMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) {U : α → ℝ}
    (hU : ∫ x, exp (U x) ∂μ = 1) : ∫ x, Y x * U x ∂μ ≤ entropy μ Y := by
  by_cases hYU : Integrable (fun x => Y x * U x) μ
  · exact integral_mul_le_entropy_of_integrable hY hY0 hYl hU hYU
  · rw [integral_undef hYU]
    exact entropy_nonneg_of_nonneg hY hY0 hYl

/-- The attainment in **Problem 2.15.3(i)** (p. 375): if `Y > 0` a.e. and `Y log Y` is
integrable, then `U = log Y − log EY` satisfies `E eᵁ = 1` and `E YU = Ent(Y)`. -/
theorem integral_mul_log_sub_log_eq_entropy (hY : AEStronglyMeasurable Y μ)
    (hY0 : ∀ᵐ x ∂μ, 0 < Y x) (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    ∫ x, exp (log (Y x) - log (∫ z, Y z ∂μ)) ∂μ = 1 ∧
      ∫ x, Y x * (log (Y x) - log (∫ z, Y z ∂μ)) ∂μ = entropy μ Y := by
  have hYi := integrable_of_integrable_mul_log hY hYl
  set m := ∫ z, Y z ∂μ with hm
  have hm0 : 0 < m := integral_pos_of_ae_pos hYi hY0
  constructor
  · have : ∀ᵐ x ∂μ, exp (log (Y x) - log m) = Y x / m := hY0.mono fun x hx => by
      rw [exp_sub, exp_log hx, exp_log hm0]
    rw [integral_congr_ae this, integral_div, ← hm, div_self hm0.ne']
  · have : ∀ x, Y x * (log (Y x) - log m) = Y x * log (Y x) - Y x * log m := fun x => by ring
    simp_rw [this]
    rw [integral_sub hYl (hYi.mul_const _), integral_mul_const]
    rfl

/-- Near-maximizers in **Problem 2.15.3(i)** for general nonnegative `Y`: for every `δ > 0`,
`U = log(Y + δ) − log(EY + δ)` is a.e. measurable, `YU` is integrable, `E eᵁ = 1`, and
`Ent(Y) − δ ≤ E YU`. -/
theorem entropy_sub_le_integral_mul_log_add (hY : AEMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ) {δ : ℝ} (hδ : 0 < δ) :
    AEMeasurable (fun x => log (Y x + δ) - log (∫ z, Y z ∂μ + δ)) μ ∧
      Integrable (fun x => Y x * (log (Y x + δ) - log (∫ z, Y z ∂μ + δ))) μ ∧
      ∫ x, exp (log (Y x + δ) - log (∫ z, Y z ∂μ + δ)) ∂μ = 1 ∧
      entropy μ Y - δ ≤ ∫ x, Y x * (log (Y x + δ) - log (∫ z, Y z ∂μ + δ)) ∂μ := by
  have hYi := integrable_of_integrable_mul_log hY.aestronglyMeasurable hYl
  set m := ∫ z, Y z ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hY0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hY.add_const δ).log.sub_const _
  · -- `Y log(Y + δ)` lies between `Y log Y` and `Y log Y + δ`
    have hmeas : AEStronglyMeasurable (fun x => Y x * log (Y x + δ)) μ :=
      (hY.mul (hY.add_const δ).log).aestronglyMeasurable
    have hA : Integrable (fun x => Y x * log (Y x + δ)) μ := by
      refine Integrable.mono' (hYl.abs.add (integrable_const δ)) hmeas ?_
      filter_upwards [hY0] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have h1 := mul_log_le_mul_log_add hx hδ.le
      have h2 := mul_log_add_le hx hδ.le
      have h3 := abs_nonneg (Y x * log (Y x))
      have h4 := neg_abs_le (Y x * log (Y x))
      have h5 := le_abs_self (Y x * log (Y x))
      constructor <;> simp only [Pi.add_apply] <;> linarith
    have : (fun x => Y x * (log (Y x + δ) - log (m + δ))) =
        fun x => Y x * log (Y x + δ) - Y x * log (m + δ) := funext fun x => by ring
    rw [this]
    exact hA.sub (hYi.mul_const _)
  · have hpos : 0 < m + δ := by linarith
    have : ∀ᵐ x ∂μ, exp (log (Y x + δ) - log (m + δ)) = (Y x + δ) / (m + δ) :=
      hY0.mono fun x hx => by
        have hx' : (0 : ℝ) ≤ Y x := hx
        rw [exp_sub, exp_log (by linarith), exp_log hpos]
    rw [integral_congr_ae this, integral_div, integral_add hYi (integrable_const δ)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hm, div_self hpos.ne']
  · have hmeas : AEStronglyMeasurable (fun x => Y x * log (Y x + δ)) μ :=
      (hY.mul (hY.add_const δ).log).aestronglyMeasurable
    have hA : Integrable (fun x => Y x * log (Y x + δ)) μ := by
      refine Integrable.mono' (hYl.abs.add (integrable_const δ)) hmeas ?_
      filter_upwards [hY0] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have h1 := mul_log_le_mul_log_add hx hδ.le
      have h2 := mul_log_add_le hx hδ.le
      have h3 := abs_nonneg (Y x * log (Y x))
      have h4 := neg_abs_le (Y x * log (Y x))
      have h5 := le_abs_self (Y x * log (Y x))
      constructor <;> simp only [Pi.add_apply] <;> linarith
    have e : (fun x => Y x * (log (Y x + δ) - log (m + δ))) =
        fun x => Y x * log (Y x + δ) - Y x * log (m + δ) := funext fun x => by ring
    simp only [e]
    rw [integral_sub hA (hYi.mul_const _), integral_mul_const, ← hm]
    have h1 : ∫ x, Y x * log (Y x) ∂μ ≤ ∫ x, Y x * log (Y x + δ) ∂μ :=
      integral_mono_ae hYl hA (hY0.mono fun x hx => mul_log_le_mul_log_add hx hδ.le)
    have h2 := mul_log_add_le hm0 hδ.le
    unfold entropy
    rw [← hm]
    linarith

/-- Near-maximizers in **Problem 2.15.3(i)**, existential form. -/
theorem exists_integral_exp_eq_one_and_entropy_sub_le (hY : AEMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : α → ℝ, AEMeasurable U μ ∧ Integrable (fun x => Y x * U x) μ ∧
      ∫ x, exp (U x) ∂μ = 1 ∧ entropy μ Y - δ ≤ ∫ x, Y x * U x ∂μ :=
  ⟨_, entropy_sub_le_integral_mul_log_add hY hY0 hYl hδ⟩

/-- **Problem 2.15.3(i)** (p. 375) for unbounded `Y` and `U`: for `Y ≥ 0` a.e. with `Y log Y`
integrable, `Ent(Y) = sup {E YU : E eᵁ = 1}`, the supremum over all functions `U`. -/
theorem isLUB_entropy_integral_mul (hY : AEMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    IsLUB {s | ∃ U : α → ℝ, ∫ x, exp (U x) ∂μ = 1 ∧ ∫ x, Y x * U x ∂μ = s}
      (entropy μ Y) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact integral_mul_le_entropy_of_nonneg hY.aestronglyMeasurable hY0 hYl hU
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨U, -, -, hU, hle⟩ :=
      exists_integral_exp_eq_one_and_entropy_sub_le hY hY0 hYl (half_pos hε)
    have := hb ⟨U, hU, rfl⟩
    linarith

/-! ### Problem 2.15.3(i') -/

/-- The upper bound of **Problem 2.15.3(i')** (p. 375) for an arbitrary `V > 0` a.e.: for
`Y ≥ 0` a.e. with `Y log Y` integrable, `E Y log(V/EV) ≤ Ent(Y)`. (If `V` is not integrable,
the left side is `0` in Lean.) -/
theorem integral_mul_log_div_le_entropy_of_nonneg (hY : AEStronglyMeasurable Y μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYl : Integrable (fun x => Y x * log (Y x)) μ) {V : α → ℝ}
    (hV0 : ∀ᵐ x ∂μ, 0 < V x) :
    ∫ x, Y x * log (V x / ∫ z, V z ∂μ) ∂μ ≤ entropy μ Y := by
  by_cases hV : Integrable V μ
  · have hpos : 0 < ∫ z, V z ∂μ := integral_pos_of_ae_pos hV hV0
    refine integral_mul_le_entropy_of_nonneg hY hY0 hYl ?_
    have : ∀ᵐ x ∂μ, exp (log (V x / ∫ z, V z ∂μ)) = V x / ∫ z, V z ∂μ :=
      hV0.mono fun x hx => exp_log (div_pos hx hpos)
    rw [integral_congr_ae this, integral_div, div_self hpos.ne']
  · rw [integral_undef hV]
    simp only [div_zero, log_zero, mul_zero, integral_zero]
    exact entropy_nonneg_of_nonneg hY hY0 hYl

/-- The attainment in **Problem 2.15.3(i')** (p. 375): if `Y > 0` a.e., `Y log Y` is integrable
and `c > 0`, then `E Y log(cY/E(cY)) = Ent(Y)`. -/
theorem integral_mul_log_div_const_mul_eq_entropy (hY : AEStronglyMeasurable Y μ)
    (hY0 : ∀ᵐ x ∂μ, 0 < Y x) (hYl : Integrable (fun x => Y x * log (Y x)) μ) {c : ℝ}
    (hc : 0 < c) :
    ∫ x, Y x * log (c * Y x / ∫ z, c * Y z ∂μ) ∂μ = entropy μ Y := by
  have h := (integral_mul_log_sub_log_eq_entropy hY hY0 hYl).2
  rw [← h]
  refine integral_congr_ae (hY0.mono fun x hx => ?_)
  have hm : ∫ z, c * Y z ∂μ = c * ∫ z, Y z ∂μ := integral_const_mul c _
  beta_reduce
  rw [hm, mul_div_mul_left _ _ hc.ne']
  rw [log_div hx.ne' (integral_pos_of_ae_pos
    (integrable_of_integrable_mul_log hY hYl) hY0).ne']

/-- **Problem 2.15.3(i')** (p. 375) for unbounded `Y` and `V`: for `Y ≥ 0` a.e. with `Y log Y`
integrable, `Ent(Y) = sup {E Y log(V/EV) : V > 0 a.e.}`. -/
theorem isLUB_entropy_integral_mul_log_div (hY : AEMeasurable Y μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) :
    IsLUB {s | ∃ V : α → ℝ, (∀ᵐ x ∂μ, 0 < V x) ∧
      ∫ x, Y x * log (V x / ∫ z, V z ∂μ) ∂μ = s} (entropy μ Y) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact integral_mul_log_div_le_entropy_of_nonneg hY.aestronglyMeasurable hY0 hYl hV
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨-, -, -, hle⟩ :=
      entropy_sub_le_integral_mul_log_add hY hY0 hYl (half_pos hε)
    -- `U = log(Y + δ) − log(EY + δ) = log(V/EV)` for `V = Y + δ`
    have hYi := integrable_of_integrable_mul_log hY.aestronglyMeasurable hYl
    have hV0 : ∀ᵐ x ∂μ, 0 < Y x + ε / 2 := hY0.mono fun x hx => by
      simp only [Pi.zero_apply] at hx; linarith
    have := hb ⟨fun x => Y x + ε / 2, hV0, rfl⟩
    have hEV : ∫ z, (Y z + ε / 2) ∂μ = ∫ z, Y z ∂μ + ε / 2 := by
      rw [integral_add hYi (integrable_const _)]; simp
    have hpos : 0 < ∫ z, Y z ∂μ + ε / 2 := by
      have := integral_nonneg_of_ae hY0; linarith
    have heq : ∫ x, Y x * log ((Y x + ε / 2) / ∫ z, (Y z + ε / 2) ∂μ) ∂μ =
        ∫ x, Y x * (log (Y x + ε / 2) - log (∫ z, Y z ∂μ + ε / 2)) ∂μ := by
      refine integral_congr_ae (hV0.mono fun x hx => ?_)
      beta_reduce
      rw [hEV, log_div hx.ne' hpos.ne']
    rw [heq] at this
    linarith

/-! ### Non-vacuity -/

/-- For every `q ∈ [0, 1]` there is a probability measure on `Bool` with `Q{true} = q` and
`Q{false} = 1 − q`. -/
theorem exists_isProbabilityMeasure_bool {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q.real {true} = q ∧ Q.real {false} = 1 - q := by
  refine ⟨ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false,
    ⟨?_⟩, ?_, ?_⟩
  · simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    simp
  · simp [measureReal_def, hq0]
  · simp [measureReal_def, hq1]

/-- Non-vacuity of Problem 2.15.3 (i), (i'), (ii) for a variable with an atom at `0`: on `Bool`
with `Q{true} = Q{false} = 1/2`, `Y = 2·1{true}` satisfies every hypothesis, `EY = 1` and
`Ent(Y) = log 2 > 0`; the infimum in (ii) is attained at `r = 1`, and the suprema in (i) and (i')
equal `log 2` (here `P(Y = 0) = 1/2`, so the book's maximizers are not real-valued). -/
theorem exists_entropy_variational_example :
    ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q.real {false} = 1 / 2 ∧
      ∫ b, (if b then (2 : ℝ) else 0) ∂Q = 1 ∧
      entropy Q (fun b => if b then (2 : ℝ) else 0) = log 2 ∧ 0 < log 2 ∧
      IsLeast ((fun r => ∫ b, ((if b then (2 : ℝ) else 0) * log (if b then (2 : ℝ) else 0) -
        (1 + log r) * (if b then (2 : ℝ) else 0) + r) ∂Q) '' Ioi 0) (log 2) ∧
      IsLUB {s | ∃ U : Bool → ℝ, ∫ b, exp (U b) ∂Q = 1 ∧
        ∫ b, (if b then (2 : ℝ) else 0) * U b ∂Q = s} (log 2) ∧
      IsLUB {s | ∃ V : Bool → ℝ, (∀ᵐ b ∂Q, 0 < V b) ∧
        ∫ b, (if b then (2 : ℝ) else 0) * log (V b / ∫ z, V z ∂Q) ∂Q = s} (log 2) := by
  obtain ⟨Q, hQ, ht, hf⟩ := exists_isProbabilityMeasure_bool (q := 1 / 2) (by norm_num)
    (by norm_num)
  set Y : Bool → ℝ := fun b => if b then (2 : ℝ) else 0 with hYdef
  have hYm : AEMeasurable Y Q := (measurable_of_countable _).aemeasurable
  have hY0 : 0 ≤ᵐ[Q] Y := Eventually.of_forall fun b => by
    simp only [hYdef, Pi.zero_apply]; split_ifs <;> norm_num
  have hYl : Integrable (fun b => Y b * log (Y b)) Q := Integrable.of_finite
  have hE : ∫ b, Y b ∂Q = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [hYdef, ht]
  have hEnt : entropy Q Y = log 2 := by
    unfold entropy
    rw [hE, integral_fintype Integrable.of_finite]
    simp [hYdef, ht]
  refine ⟨Q, hQ, by rw [hf]; norm_num, hE, hEnt, log_pos one_lt_two, ?_, ?_, ?_⟩
  · rw [← hEnt]
    exact isLeast_entropy_variational hYm.aestronglyMeasurable hY0 hYl (by rw [hE]; exact one_pos)
  · rw [← hEnt]; exact isLUB_entropy_integral_mul hYm hY0 hYl
  · rw [← hEnt]; exact isLUB_entropy_integral_mul_log_div hYm hY0 hYl

/-- Non-vacuity of the non-attainment for `EY = 0`: for `Y = 0` on any probability space,
`Ent(Y) = 0 < r = E(φ(Y) − (1 + log r)Y + r)` for every `r > 0`. -/
theorem entropy_zero_lt_integral (r : ℝ) (hr : 0 < r) :
    entropy μ (fun _ => (0 : ℝ)) <
      ∫ x, ((fun _ => (0 : ℝ)) x * log ((fun _ => (0 : ℝ)) x) -
        (1 + log r) * (fun _ => (0 : ℝ)) x + r) ∂μ :=
  entropy_lt_integral_mul_log_sub_of_integral_eq_zero aestronglyMeasurable_const
    (by simp) (by simp) hr

end EmpiricalProcess.EntropyMethod
