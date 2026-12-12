/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyMethod

/-!
# Properties of entropy and the Herbst argument (Problems 2.15.3, 2.15.4, 2.15.10)

van der Vaart and Wellner (2023), §2.15, Problems and Complements 3, 4 and 10 (printed
pp. 375–376), and the special case of Proposition 2.15.12 for sums of nonnegative variables
(p. 371).

## Main results

* `entropy_const_mul`: **Problem 2.15.3(iii)**, `Ent(γY) = γ Ent(Y)` for every real `γ`
  (with Lean's `log`, `log x = log |x|`, the identity holds for negative `γ` as well).
* `entropy_eq_integral_mul_log_div`: the attainment statement of **Problem 2.15.3(i)**,
  `Ent(Y) = E Y log(Y/EY)`; `integral_mul_log_div_le_entropy`: **Problem 2.15.3(i')**,
  `E Y log(V/EV) ≤ Ent(Y)` for every `V > 0`.
* `entropy_sum_le`: **Problem 2.15.3(iv)** in Jensen form, `Ent(∑ₖ wₖYₖ) ≤ ∑ₖ wₖ Ent(Yₖ)` for
  `wₖ ≥ 0`; `entropy_convex_comb_le`: the two-point convexity.
* `entropy_exp_le`: **Problem 2.15.3(v)**, `Ent(e^{λX}) ≤ E X² · e^λ(e^{−λ} − 1 + λ)` for
  `X ≤ 1`, `λ ≥ 0` (with `X ≥ −K` for some `K`, the library's boundedness convention);
  `exp_mul_le_bennett`: the companion inequality
  `e^{λx} ≤ 1 + λx + x²(e^λ − 1 − λ)` for `x ≤ 1`, `λ ≥ 0` (Bennett's bound).
* `entropy_le_entropy_add`: **Problem 2.15.3(vi)**, `Ent(Y) ≤ Ent(Z) + E(Y − Z) log(Y/EY)`.
* `mgf_sub_le_of_entropy_le`: **Problem 2.15.4** (Herbst argument): if
  `Ent(e^{λX}) ≤ ½σ²λ² E e^{λX}` for every `λ`, then `E e^{λ(X − EX)} ≤ e^{σ²λ²/2}`.
* `integral_exp_mul_le_cosh`: **Problem 2.15.10**, `E e^{λX} ≤ cosh λ` when `EX = 0` and
  `|X| ≤ 1` (for every real `λ`; the book: `λ ≥ 0`).
* `measureReal_ge_le_of_sub_nonneg`: the special case of Proposition 2.15.12 for sums of
  nonnegative variables (`Sᵢ = 0`, p. 371), `P(T − ET ≥ t) ≤ exp(−ET h(1 + t/ET))`.

## Conventions (the library's own)

As in `EmpiricalProcess.Probability.EntropyMethod`, entropies are taken of functions with values
in an interval `[c, C]` with `c > 0` (the book allows any nonnegative variable), except in
`entropy_const_mul`, which needs only integrability. In Problem 2.15.4 the variable `X` is
assumed bounded here; the book's generality (finite Laplace transform, `X` possibly unbounded)
is proved in `EmpiricalProcess.Statistics.HerbstUnbounded`.

## Related files

The variational formula of Problem 2.15.3(ii) as an infimum with its attainment, and the
supremum formulas in (i) and (i') for unbounded `Y`, `U`, `V`, are in
`EmpiricalProcess.Probability.EntropyVariational`; the non-attainment of those suprema when
`0 < P(Y = 0) < 1` is in `EmpiricalProcess.Statistics.EntropyVariationalAttainment`, and
Problem 2.15.4 for possibly unbounded `X` is in `EmpiricalProcess.Statistics.HerbstUnbounded`.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set

section Basic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The pointwise identity behind Problem 2.15.3(iii): `γz log(γz) = γz log γ + γ(z log z)` for
all real `γ`, `z` (Lean's `log` is even and `log 0 = 0`). -/
theorem mul_log_mul_eq (γ z : ℝ) :
    γ * z * log (γ * z) = γ * z * log γ + γ * (z * log z) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [log_mul hγ hz]; ring

/-- **Problem 2.15.3(iii)** (p. 375): `Ent(γY) = γ Ent(Y)` for every real `γ`, for `Y` with `Y`
and `Y log Y` integrable. -/
theorem entropy_const_mul {Y : α → ℝ} (hY : Integrable Y μ)
    (hYl : Integrable (fun x => Y x * log (Y x)) μ) (γ : ℝ) :
    entropy μ (fun x => γ * Y x) = γ * entropy μ Y := by
  unfold entropy
  simp_rw [mul_log_mul_eq γ]
  rw [integral_const_mul, integral_add ((hY.const_mul γ).mul_const _) (hYl.const_mul γ),
    integral_mul_const, integral_const_mul, integral_const_mul, mul_log_mul_eq γ]
  ring

variable [IsProbabilityMeasure μ]

/-- A measurable function with values in `[c, C]` is integrable. -/
theorem integrable_of_mem_Icc {Y : α → ℝ} (hY : Measurable Y) {c C : ℝ}
    (hYc : ∀ x, Y x ∈ Icc c C) : Integrable Y μ :=
  integrable_of_measurable_abs_le hY (C := |c| + |C|) fun x => by
    rcases hYc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith

/-- `Y log Y` is integrable when `Y` is measurable with values in `[c, C]`, `c > 0`. -/
theorem integrable_mul_log_of_mem_Icc {Y : α → ℝ} (hY : Measurable Y) {c C : ℝ} (hc : 0 < c)
    (hYc : ∀ x, Y x ∈ Icc c C) : Integrable (fun x => Y x * log (Y x)) μ :=
  integrable_of_measurable_abs_le (measurable_mul_log hY) fun x => abs_mul_log_le hc (hYc x)

/-- The attainment statement of **Problem 2.15.3(i)** (p. 375): `Ent(Y) = E Y log(Y/EY)`,
i.e. the supremum in (i) is attained at `U = log Y − log EY`. -/
theorem entropy_eq_integral_mul_log_div {Y : α → ℝ} (hY : Measurable Y) {c C : ℝ} (hc : 0 < c)
    (hYc : ∀ x, Y x ∈ Icc c C) :
    entropy μ Y = ∫ x, Y x * log (Y x / ∫ z, Y z ∂μ) ∂μ := by
  have hm := integral_mem_Icc (μ := μ) hY hYc
  have hm0 : 0 < ∫ z, Y z ∂μ := hc.trans_le hm.1
  have e : ∀ x, Y x * log (Y x / ∫ z, Y z ∂μ) = Y x * log (Y x) - Y x * log (∫ z, Y z ∂μ) :=
    fun x => by rw [log_div (hc.trans_le (hYc x).1).ne' hm0.ne']; ring
  simp_rw [e]
  rw [integral_sub (integrable_mul_log_of_mem_Icc hY hc hYc)
    ((integrable_of_mem_Icc hY hYc).mul_const _), integral_mul_const]
  rfl

/-- The duality bound with the weight `log(V/EV)`, **Problem 2.15.3(i')** (p. 375): for `V` with
values in `[c', C']`, `c' > 0`, `E Y log(V/EV) ≤ Ent(Y)`. -/
theorem integral_mul_log_div_le_entropy {Y V : α → ℝ} (hY : Measurable Y) {c C : ℝ}
    (hc : 0 < c) (hYc : ∀ x, Y x ∈ Icc c C) (hV : Measurable V) {c' C' : ℝ} (hc' : 0 < c')
    (hVc : ∀ x, V x ∈ Icc c' C') :
    ∫ x, Y x * log (V x / ∫ z, V z ∂μ) ∂μ ≤ entropy μ Y := by
  have hm := integral_mem_Icc (μ := μ) hV hVc
  have hm0 : 0 < ∫ z, V z ∂μ := hc'.trans_le hm.1
  refine integral_mul_le_entropy hY hc hYc ((hV.div_const _).log)
    (K := |log c'| + |log C'| + |log (∫ z, V z ∂μ)|) (fun x => ?_) ?_
  · rw [log_div (hc'.trans_le (hVc x).1).ne' hm0.ne']
    exact (abs_sub _ _).trans (add_le_add (abs_log_le hc' (hVc x)) le_rfl)
  · have : ∀ x, exp (log (V x / ∫ z, V z ∂μ)) = V x / ∫ z, V z ∂μ := fun x =>
      exp_log (div_pos (hc'.trans_le (hVc x).1) hm0)
    simp_rw [this]
    rw [integral_div, div_self hm0.ne']

/-- **Problem 2.15.3(vi)** (p. 375): for `Y`, `Z` with values in `[c, C]`, `c > 0`,
`Ent(Y) ≤ Ent(Z) + E(Y − Z) log(Y/EY)`. -/
theorem entropy_le_entropy_add {Y Z : α → ℝ} (hY : Measurable Y) (hZ : Measurable Z) {c C : ℝ}
    (hc : 0 < c) (hYc : ∀ x, Y x ∈ Icc c C) (hZc : ∀ x, Z x ∈ Icc c C) :
    entropy μ Y ≤ entropy μ Z + ∫ x, (Y x - Z x) * log (Y x / ∫ z, Y z ∂μ) ∂μ := by
  have hm := integral_mem_Icc (μ := μ) hY hYc
  have hm0 : 0 < ∫ z, Y z ∂μ := hc.trans_le hm.1
  set W : α → ℝ := fun x => log (Y x / ∫ z, Y z ∂μ) with hW
  have hWm : Measurable W := (hY.div_const _).log
  have hWb : ∀ x, |W x| ≤ |log c| + |log C| + |log (∫ z, Y z ∂μ)| := fun x => by
    simp only [hW]
    rw [log_div (hc.trans_le (hYc x).1).ne' hm0.ne']
    exact (abs_sub _ _).trans (add_le_add (abs_log_le hc (hYc x)) le_rfl)
  have hWi : ∀ {f : α → ℝ}, Measurable f → (∀ x, f x ∈ Icc c C) →
      Integrable (fun x => f x * W x) μ := fun {f} hf hfc =>
    integrable_of_measurable_abs_le (hf.mul hWm)
      (C := (|c| + |C|) * (|log c| + |log C| + |log (∫ z, Y z ∂μ)|)) fun x => by
        rw [abs_mul]
        refine mul_le_mul ?_ (hWb x) (abs_nonneg _) (by positivity)
        rcases hfc x with ⟨h1, h2⟩
        rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have h1 := integral_mul_log_div_le_entropy (μ := μ) hZ hc hZc hY hc hYc
  rw [entropy_eq_integral_mul_log_div hY hc hYc]
  have e : ∀ x, Y x * W x = Z x * W x + (Y x - Z x) * W x := fun x => by ring
  have : ∫ x, Y x * W x ∂μ = ∫ x, Z x * W x ∂μ + ∫ x, (Y x - Z x) * W x ∂μ := by
    simp_rw [e]
    refine integral_add (hWi hZ hZc) ?_
    simp_rw [sub_mul]
    exact (hWi hY hYc).sub (hWi hZ hZc)
  change ∫ x, Y x * W x ∂μ ≤ _
  rw [this]
  linarith

/-- **Problem 2.15.3(iv)** (p. 375) in Jensen form: for `wₖ ≥ 0` and measurable `Yₖ` with
values in `[c, C]`, `c > 0`, `Ent(∑ₖ wₖYₖ) ≤ ∑ₖ wₖ Ent(Yₖ)` (convexity combined with the
homogeneity (iii)). -/
theorem entropy_sum_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    {Y : ι → α → ℝ} (hY : ∀ k ∈ s, Measurable (Y k)) {c C : ℝ} (hc : 0 < c)
    (hYc : ∀ k ∈ s, ∀ x, Y k x ∈ Icc c C) :
    entropy μ (fun x => ∑ k ∈ s, w k * Y k x) ≤ ∑ k ∈ s, w k * entropy μ (Y k) := by
  set ws := ∑ k ∈ s, w k with hws
  have hws0 : 0 ≤ ws := Finset.sum_nonneg hw
  rcases hws0.eq_or_lt with h0 | hpos
  · have hz : ∀ k ∈ s, w k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h0.symm
    have : (fun x => ∑ k ∈ s, w k * Y k x) = fun _ => 0 := funext fun x =>
      Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
    rw [this, Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]]
    simp [entropy]
  set Z : α → ℝ := fun x => ∑ k ∈ s, w k * Y k x with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun k hk => (hY k hk).const_mul _
  have hZc : ∀ x, Z x ∈ Icc (c * ws) (C * ws) := fun x => by
    constructor
    · rw [hws, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hYc k hk x).1 (hw k hk)
    · rw [hws, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hYc k hk x).2 (hw k hk)
  have hcw : 0 < c * ws := mul_pos hc hpos
  have hm := integral_mem_Icc (μ := μ) hZm hZc
  have hm0 : 0 < ∫ z, Z z ∂μ := hcw.trans_le hm.1
  set W : α → ℝ := fun x => log (Z x / ∫ z, Z z ∂μ) with hW
  have hWm : Measurable W := (hZm.div_const _).log
  set KW := |log (c * ws)| + |log (C * ws)| + |log (∫ z, Z z ∂μ)| with hKW
  have hWb : ∀ x, |W x| ≤ KW := fun x => by
    simp only [hW]
    rw [log_div (hcw.trans_le (hZc x).1).ne' hm0.ne']
    exact (abs_sub _ _).trans (add_le_add (abs_log_le hcw (hZc x)) le_rfl)
  have hW1 : ∫ x, exp (W x) ∂μ = 1 := by
    have : ∀ x, exp (W x) = Z x / ∫ z, Z z ∂μ := fun x =>
      exp_log (div_pos (hcw.trans_le (hZc x).1) hm0)
    simp_rw [this]
    rw [integral_div, div_self hm0.ne']
  have hYWi : ∀ k ∈ s, Integrable (fun x => Y k x * W x) μ := fun k hk =>
    integrable_of_measurable_abs_le ((hY k hk).mul hWm) (C := (|c| + |C|) * KW) fun x => by
      rw [abs_mul]
      refine mul_le_mul ?_ (hWb x) (abs_nonneg _) (by positivity)
      rcases hYc k hk x with ⟨h1, h2⟩
      rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  rw [entropy_eq_integral_mul_log_div hZm hcw hZc]
  change ∫ x, Z x * W x ∂μ ≤ _
  have e : ∀ x, Z x * W x = ∑ k ∈ s, w k * (Y k x * W x) := fun x => by
    simp only [hZ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k hk => (hYWi k hk).const_mul _]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mul_le_entropy (hY k hk) hc (hYc k hk) hWm hWb hW1) (hw k hk)

/-- **Problem 2.15.3(iv)** (p. 375): entropy is convex, `Ent(tY + (1 − t)Z) ≤ t Ent(Y) +
(1 − t) Ent(Z)` for `t ∈ [0, 1]` and `Y`, `Z` with values in `[c, C]`, `c > 0`. -/
theorem entropy_convex_comb_le {Y Z : α → ℝ} (hY : Measurable Y) (hZ : Measurable Z) {c C : ℝ}
    (hc : 0 < c) (hYc : ∀ x, Y x ∈ Icc c C) (hZc : ∀ x, Z x ∈ Icc c C) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    entropy μ (fun x => t * Y x + (1 - t) * Z x) ≤ t * entropy μ Y + (1 - t) * entropy μ Z := by
  have h := entropy_sum_le (μ := μ) (Finset.univ : Finset Bool)
    (w := fun b => if b then t else 1 - t) (Y := fun b => if b then Y else Z)
    (by intro k _; cases k <;> simp <;> linarith) (by intro k _; cases k <;> simpa) hc
    (C := C) (by intro k _ x; cases k
                 · exact hZc x
                 · exact hYc x)
  simpa [Fintype.sum_bool, add_comm] using h

end Basic

/-! ### Problem 2.15.3(v) and Bennett's inequality -/

section Bennett

/-- A function with nonnegative derivative on `[0, ∞)` and value `0` at `0` is nonnegative
there. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) (h0 : f 0 = 0) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
      fun x hx => hf' x (interior_subset hx)
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  rwa [h0] at this

/-- `p(u) = (u − 2)eᵘ + u + 2 ≥ 0` for `u ≥ 0` (the numerator of the derivative of
`(eᵘ − 1 − u)/u²`). -/
theorem bennettNum_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ (u - 2) * exp u + u + 2 := by
  refine nonneg_of_hasDerivAt_nonneg (f := fun u => (u - 2) * exp u + u + 2)
    (f' := fun x => (x - 1) * exp x + 1) (fun x => ?_)
    (fun x _ => by have := one_sub_exp_add_mul_exp_nonneg x; linarith)
    (by norm_num) hu
  have h1 : HasDerivAt (fun u : ℝ => (u - 2) * exp u) (1 * exp x + (x - 2) * exp x) x :=
    ((hasDerivAt_id' x).sub_const 2).mul (hasDerivAt_exp x)
  have h2 := (h1.add (hasDerivAt_id' x)).add_const (2 : ℝ)
  convert h2 using 1; ring

/-- `q(u) = eᵘ(u² − 2u + 2) − 2 ≥ 0` for `u ≥ 0` (the numerator of the derivative of
`(1 − eᵘ + ueᵘ)/u²`). -/
theorem entropyNum_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ exp u * (u ^ 2 - 2 * u + 2) - 2 := by
  refine nonneg_of_hasDerivAt_nonneg (f := fun u => exp u * (u ^ 2 - 2 * u + 2) - 2)
    (f' := fun x => x ^ 2 * exp x) (fun x => ?_)
    (fun x _ => by positivity) (by norm_num) hu
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 2 * u + 2) (2 * x - 2) x := by
    have := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const (2 : ℝ))
    convert this using 1; simp
  have h2 := ((hasDerivAt_exp x).mul h1).sub_const (2 : ℝ)
  convert h2 using 1; ring

/-- `(eᵘ − 1 − u)/u²` is nondecreasing on `(0, ∞)`, in cross-multiplied form:
`(eᵘ − 1 − u)v² ≤ (eᵛ − 1 − v)u²` for `0 ≤ u ≤ v`. -/
theorem bennett_ratio_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (exp u - 1 - u) * v ^ 2 ≤ (exp v - 1 - v) * u ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have hv : 0 < v := hu.trans_le huv
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun u : ℝ => (exp u - 1 - u) / u ^ 2)
      (((exp x - 1) * x ^ 2 - (exp x - 1 - x) * (2 * x)) / (x ^ 2) ^ 2) x := fun x hx => by
    have h1 : HasDerivAt (fun u : ℝ => exp u - 1 - u) (exp x - 1) x :=
      ((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact h1.div h2 (pow_ne_zero 2 hx.ne')
  have hmono : MonotoneOn (fun u : ℝ => (exp u - 1 - u) / u ^ 2) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun x => ((exp x - 1) * x ^ 2 - (exp x - 1 - x) * (2 * x)) / (x ^ 2) ^ 2)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioi] at hx; exact (hd x hx).hasDerivWithinAt
    · rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      refine div_nonneg ?_ (by positivity)
      have hp := bennettNum_nonneg hx0.le
      have e : (exp x - 1) * x ^ 2 - (exp x - 1 - x) * (2 * x) =
          x * ((x - 2) * exp x + x + 2) := by ring
      rw [e]; positivity
  have := hmono (mem_Ioi.2 hu) (mem_Ioi.2 hv) huv
  simp only at this
  rwa [div_le_div_iff₀ (by positivity) (by positivity)] at this

/-- `(1 − eᵘ + ueᵘ)/u²` is nondecreasing on `(0, ∞)`, in cross-multiplied form. -/
theorem entropy_ratio_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 - exp u + u * exp u) * v ^ 2 ≤ (1 - exp v + v * exp v) * u ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have hv : 0 < v := hu.trans_le huv
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun u : ℝ => (1 - exp u + u * exp u) / u ^ 2)
      ((x * exp x * x ^ 2 - (1 - exp x + x * exp x) * (2 * x)) / (x ^ 2) ^ 2) x :=
    fun x hx => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - exp u + u * exp u) (x * exp x) x := by
        have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp x)).add
          ((hasDerivAt_id' x).mul (hasDerivAt_exp x))
        convert this using 1; ring
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact h1.div h2 (pow_ne_zero 2 hx.ne')
  have hmono : MonotoneOn (fun u : ℝ => (1 - exp u + u * exp u) / u ^ 2) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun x => (x * exp x * x ^ 2 - (1 - exp x + x * exp x) * (2 * x)) / (x ^ 2) ^ 2)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioi] at hx; exact (hd x hx).hasDerivWithinAt
    · rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      refine div_nonneg ?_ (by positivity)
      have hq := entropyNum_nonneg hx0.le
      have e : x * exp x * x ^ 2 - (1 - exp x + x * exp x) * (2 * x) =
          x * (exp x * (x ^ 2 - 2 * x + 2) - 2) := by ring
      rw [e]; positivity
  have := hmono (mem_Ioi.2 hu) (mem_Ioi.2 hv) huv
  simp only at this
  rwa [div_le_div_iff₀ (by positivity) (by positivity)] at this

/-- `eᵘ − 1 − u ≤ u²/2` for `u ≤ 0`. -/
theorem exp_sub_one_sub_le_sq_half {u : ℝ} (hu : u ≤ 0) : exp u - 1 - u ≤ u ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun v => (-v) ^ 2 / 2 - (exp (-v) - 1 - (-v)))
    (f' := fun v => exp (-v) - 1 + v) (fun x => ?_)
    (fun x _ => by have := Real.add_one_le_exp (-x); linarith) (by simp)
    (neg_nonneg.2 hu)
  · simp only [neg_neg] at h; linarith
  have h1 : HasDerivAt (fun v : ℝ => exp (-v)) (-exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h2 : HasDerivAt (fun v : ℝ => (-v) ^ 2 / 2) x x := by
    have := ((hasDerivAt_neg x).pow 2).div_const 2
    convert this using 1; simp
  have h3 := h2.sub ((h1.sub_const 1).sub (hasDerivAt_neg x))
  convert h3 using 1; ring

/-- `eᵘ − 1 − u ≥ u²/2` for `u ≥ 0`. -/
theorem sq_half_le_exp_sub_one_sub {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ exp u - 1 - u := by
  have := Real.quadratic_le_exp_of_nonneg hu
  linarith

/-- `1 − eᵘ + ueᵘ ≤ u²/2` for `u ≤ 0`. -/
theorem entropyFun_le_sq_half {u : ℝ} (hu : u ≤ 0) : 1 - exp u + u * exp u ≤ u ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun v => (-v) ^ 2 / 2 - (1 - exp (-v) + (-v) * exp (-v)))
    (f' := fun v => v * (1 - exp (-v))) (fun x => ?_) (fun x hx => mul_nonneg hx (by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hx); linarith)) (by simp) (neg_nonneg.2 hu)
  · simp only [neg_neg] at h; linarith
  have h1 : HasDerivAt (fun v : ℝ => exp (-v)) (-exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h2 : HasDerivAt (fun v : ℝ => (-v) ^ 2 / 2) x x := by
    have := ((hasDerivAt_neg x).pow 2).div_const 2
    convert this using 1; simp
  have h3 := h2.sub (((hasDerivAt_const x (1 : ℝ)).sub h1).add ((hasDerivAt_neg x).mul h1))
  convert h3 using 1; ring

/-- `1 − eᵘ + ueᵘ ≥ u²/2` for `u ≥ 0`. -/
theorem sq_half_le_entropyFun {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ 1 - exp u + u * exp u := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun v => 1 - exp v + v * exp v - v ^ 2 / 2)
    (f' := fun v => v * (exp v - 1)) (fun x => ?_) (fun x hx => mul_nonneg hx (by
      have := Real.one_le_exp hx; linarith)) (by simp) hu
  · linarith
  have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) x x := by
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1; simp
  have h3 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp x)).add
    ((hasDerivAt_id' x).mul (hasDerivAt_exp x))).sub h2
  convert h3 using 1; ring

/-- Bennett's pointwise bound: for `x ≤ 1` and `λ ≥ 0`,
`e^{λx} − 1 − λx ≤ x²(e^λ − 1 − λ)`. -/
theorem exp_mul_sub_le_bennett {x l : ℝ} (hx : x ≤ 1) (hl : 0 ≤ l) :
    exp (l * x) - 1 - l * x ≤ x ^ 2 * (exp l - 1 - l) := by
  rcases le_total 0 x with hx0 | hx0
  · have h := bennett_ratio_le (mul_nonneg hl hx0) (by nlinarith : l * x ≤ l)
    rcases hl.eq_or_lt with rfl | hl'
    · simp
    have : (exp (l * x) - 1 - l * x) * l ^ 2 ≤ x ^ 2 * (exp l - 1 - l) * l ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  · have h1 := exp_sub_one_sub_le_sq_half (mul_nonpos_of_nonneg_of_nonpos hl hx0)
    have h2 := sq_half_le_exp_sub_one_sub hl
    have : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith

/-- Bennett's bound in exponential form: `e^{λx} ≤ 1 + λx + x²(e^λ − 1 − λ)` for `x ≤ 1`,
`λ ≥ 0`. -/
theorem exp_mul_le_bennett {x l : ℝ} (hx : x ≤ 1) (hl : 0 ≤ l) :
    exp (l * x) ≤ 1 + l * x + x ^ 2 * (exp l - 1 - l) := by
  have := exp_mul_sub_le_bennett hx hl; linarith

/-- The pointwise bound behind **Problem 2.15.3(v)**: for `x ≤ 1` and `λ ≥ 0`,
`h(e^{λx}) ≤ x² h(e^λ)` with `h(y) = y(log y − 1) + 1`, i.e.
`1 − e^{λx} + λx e^{λx} ≤ x²(1 − e^λ + λe^λ)`. -/
theorem entropyFun_mul_le {x l : ℝ} (hx : x ≤ 1) (hl : 0 ≤ l) :
    1 - exp (l * x) + l * x * exp (l * x) ≤ x ^ 2 * (1 - exp l + l * exp l) := by
  rcases le_total 0 x with hx0 | hx0
  · have h := entropy_ratio_le (mul_nonneg hl hx0) (by nlinarith : l * x ≤ l)
    rcases hl.eq_or_lt with rfl | hl'
    · simp
    have : (1 - exp (l * x) + l * x * exp (l * x)) * l ^ 2 ≤
        x ^ 2 * (1 - exp l + l * exp l) * l ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  · have h1 := entropyFun_le_sq_half (mul_nonpos_of_nonneg_of_nonpos hl hx0)
    have h2 := sq_half_le_entropyFun hl
    have : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Problem 2.15.3(v)** (p. 375): if `X ≤ 1` (and `X ≥ −K`, the library's boundedness
convention), then `Ent(e^{λX}) ≤ E X² · e^λ(e^{−λ} − 1 + λ)` for every `λ ≥ 0`; here
`e^λ(e^{−λ} − 1 + λ) = 1 − e^λ + λe^λ`. -/
theorem entropy_exp_le {X : α → ℝ} (hX : Measurable X) {K : ℝ} (hXb : ∀ x, X x ∈ Icc (-K) 1)
    {l : ℝ} (hl : 0 ≤ l) :
    entropy μ (fun x => exp (l * X x)) ≤
      (∫ x, X x ^ 2 ∂μ) * (1 - exp l + l * exp l) := by
  have hc : ∀ x, exp (l * X x) ∈ Icc (exp (-(l * K))) (exp l) := fun x => by
    obtain ⟨h1, h2⟩ := hXb x
    constructor <;> refine exp_le_exp.2 ?_ <;> nlinarith
  have hm : Measurable fun x => exp (l * X x) := (hX.const_mul l).exp
  have h := entropy_le_integral (μ := μ) hm (exp_pos _) hc one_pos
  have hX2 : Integrable (fun x => X x ^ 2) μ :=
    integrable_of_measurable_abs_le (hX.pow_const 2) (C := (|K| + 1) ^ 2) fun x => by
      obtain ⟨h1, h2⟩ := hXb x
      rw [abs_of_nonneg (sq_nonneg _)]
      have : |X x| ≤ |K| + 1 := by
        rw [abs_le]; constructor <;> cases abs_cases K <;> linarith
      calc X x ^ 2 = |X x| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hint : Integrable (fun x => exp (l * X x) * log (exp (l * X x)) - exp (l * X x) * log 1 -
      exp (l * X x) + 1) μ := by
    have h1 : Integrable (fun x => exp (l * X x)) μ := integrable_of_mem_Icc hm hc
    have h2 : Integrable (fun x => exp (l * X x) * log (exp (l * X x))) μ :=
      integrable_mul_log_of_mem_Icc hm (exp_pos _) hc
    exact ((h2.sub (h1.mul_const _)).sub h1).add (integrable_const _)
  refine h.trans ?_
  rw [← integral_mul_const]
  refine integral_mono hint (hX2.mul_const _) fun x => ?_
  simp only [log_exp, log_one, mul_zero, sub_zero]
  have := entropyFun_mul_le (hXb x).2 hl
  nlinarith

end Bennett

/-! ### Problem 2.15.10 -/

section Cosh

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Problem 2.15.10** (p. 376): if `EX = 0` and `|X| ≤ 1`, then `E e^{λX} ≤ cosh λ`, for every
real `λ` (the book: `λ ≥ 0`). By convexity, `e^{λx} ≤ ½(1 − x)e^{−λ} + ½(1 + x)e^λ` on
`[−1, 1]`. -/
theorem integral_exp_mul_le_cosh {X : α → ℝ} (hX : Measurable X) (hX1 : ∀ x, |X x| ≤ 1)
    (hX0 : ∫ x, X x ∂μ = 0) (l : ℝ) : ∫ x, exp (l * X x) ∂μ ≤ cosh l := by
  have hpt : ∀ x, exp (l * X x) ≤ (1 - X x) / 2 * exp (-l) + (1 + X x) / 2 * exp l := by
    intro x
    obtain ⟨h1, h2⟩ := abs_le.1 (hX1 x)
    have hc := convexOn_exp.2 (mem_univ (-l)) (mem_univ l)
      (show (0 : ℝ) ≤ (1 - X x) / 2 by linarith) (show (0 : ℝ) ≤ (1 + X x) / 2 by linarith)
      (by ring)
    simp only [smul_eq_mul] at hc
    have e : (1 - X x) / 2 * -l + (1 + X x) / 2 * l = l * X x := by ring
    rw [e] at hc
    exact hc
  have hXi : Integrable X μ := integrable_of_measurable_abs_le hX hX1
  have hEi : Integrable (fun x => exp (l * X x)) μ :=
    integrable_of_measurable_abs_le (hX.const_mul l).exp (C := exp |l|) fun x => by
      rw [abs_of_pos (exp_pos _)]
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      calc |l| * |X x| ≤ |l| * 1 := mul_le_mul_of_nonneg_left (hX1 x) (abs_nonneg _)
        _ = |l| := mul_one _
  have e : ∀ x, (1 - X x) / 2 * exp (-l) + (1 + X x) / 2 * exp l = cosh l + sinh l * X x :=
    fun x => by rw [cosh_eq, sinh_eq]; ring
  have hRi : Integrable (fun x => cosh l + sinh l * X x) μ :=
    (integrable_const _).add (hXi.const_mul _)
  refine (integral_mono hEi hRi fun x => (hpt x).trans_eq (e x)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (hXi.const_mul _), integral_const_mul, hX0]
  simp

end Cosh

/-! ### Problem 2.15.4 (Herbst's argument) -/

section Herbst

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Herbst's argument for `λ > 0` (the core of **Problem 2.15.4**). -/
theorem log_mgf_le_of_entropy_le_pos {X : α → ℝ} (hX : IsBoundedMeasurable X) {σ2 : ℝ}
    (h : ∀ l : ℝ, 0 < l →
      entropy μ (fun x => exp (l * X x)) ≤ σ2 / 2 * l ^ 2 * mgf X μ l)
    {l : ℝ} (hl : 0 < l) :
    log (mgf X μ l) ≤ l * ∫ x, X x ∂μ + σ2 * l ^ 2 / 2 := by
  have hXb := hX
  obtain ⟨hXm, B, hB⟩ := hX
  have hint : ∀ t : ℝ, Integrable (fun x => exp (t * X x)) μ := fun t =>
    ((IsBoundedMeasurable.const t).mul hXb).exp.integrable
  have hset : integrableExpSet X μ = univ := by
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]; exact hint t
  have hF : ∀ t, HasDerivAt (mgf X μ) (∫ x, X x * exp (t * X x) ∂μ) t := fun t =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; exact mem_univ t)
  have hFpos : ∀ t, 0 < mgf X μ t := fun t => mgf_pos (hint t)
  set G : ℝ → ℝ := fun t => ∫ x, X x * exp (t * X x) ∂μ with hG
  -- `Ent(e^{tX}) = tG(t) − F(t) log F(t)`
  have hEnt : ∀ t, entropy μ (fun x => exp (t * X x)) =
      t * G t - mgf X μ t * log (mgf X μ t) := fun t => by
    unfold entropy
    simp only [log_exp]
    have : ∀ x, exp (t * X x) * (t * X x) = t * (X x * exp (t * X x)) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul]
    rfl
  -- `Φ(t) = log F(t)/t − σ²t/2` is nonincreasing on `(0, ∞)`
  set Φ : ℝ → ℝ := fun t => log (mgf X μ t) / t - σ2 * t / 2 with hΦ
  have hΦd : ∀ t, 0 < t → HasDerivAt Φ
      (((G t / mgf X μ t) * t - log (mgf X μ t) * 1) / t ^ 2 - σ2 * 1 / 2) t := fun t ht => by
    have h1 := ((hF t).log (hFpos t).ne').div (hasDerivAt_id' t) ht.ne'
    have h2 := ((hasDerivAt_id' t).const_mul σ2).div_const 2
    exact h1.sub h2
  have hanti : AntitoneOn Φ (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Ioi] at ht; exact (hΦd t ht).hasDerivWithinAt)
      fun t ht => ?_
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := ht
    have hE := h t ht0
    rw [hEnt t] at hE
    have hF0 := hFpos t
    have : (G t / mgf X μ t) * t - log (mgf X μ t) * 1 ≤ σ2 / 2 * t ^ 2 := by
      rw [div_mul_eq_mul_div, mul_one, div_sub' hF0.ne', div_le_iff₀ hF0]
      nlinarith
    have h2 : ((G t / mgf X μ t) * t - log (mgf X μ t) * 1) / t ^ 2 ≤ σ2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- behaviour near `0` (Hoeffding's lemma)
  have hXc : ∀ x, X x ∈ Icc (-B) B := fun x => abs_le.1 (hB x)
  have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ) hXm.aemeasurable
    (Filter.Eventually.of_forall hXc)
  set K : ℝ := (((‖B - -B‖₊ / 2) ^ 2 : NNReal) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  set m := ∫ x, X x ∂μ with hm
  have hsmall : ∀ ε, 0 < ε → Φ ε ≤ m + (K + |σ2|) * ε := fun ε hε => by
    have h1 : mgf X μ ε = exp (ε * m) * mgf (fun x => X x - m) μ ε := by
      unfold mgf
      rw [← integral_const_mul]
      congr 1; funext x; rw [← exp_add]; ring_nf
    have h2 : mgf (fun x => X x - m) μ ε ≤ exp (K * ε ^ 2 / 2) := hH.mgf_le ε
    have h3 : log (mgf X μ ε) ≤ ε * m + K * ε ^ 2 / 2 := by
      have hi : Integrable (fun x => exp (ε * (X x - m))) μ :=
        ((IsBoundedMeasurable.const ε).mul (hXb.sub (IsBoundedMeasurable.const m))).exp.integrable
      rw [h1, log_mul (exp_pos _).ne' (mgf_pos hi).ne', log_exp]
      have := log_le_log (mgf_pos hi) h2
      rw [log_exp] at this
      linarith
    simp only [hΦ]
    have : log (mgf X μ ε) / ε ≤ m + K * ε / 2 := by
      rw [div_le_iff₀ hε]; nlinarith
    have : -(σ2 * ε / 2) ≤ |σ2| * ε := by
      have := neg_abs_le σ2; nlinarith [abs_nonneg σ2]
    nlinarith
  -- conclude `Φ(λ) ≤ m`
  have hΦl : Φ l ≤ m := by
    by_contra hcon
    push Not at hcon
    set ε := min (l / 2) ((Φ l - m) / (2 * (K + |σ2| + 1))) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hεl : ε ≤ l := (min_le_left _ _).trans (by linarith)
    have h1 := hanti (mem_Ioi.2 hε0) (mem_Ioi.2 hl) hεl
    have h2 := hsmall ε hε0
    have h3 : (K + |σ2|) * ε < Φ l - m := by
      have h4 : ε ≤ (Φ l - m) / (2 * (K + |σ2| + 1)) := min_le_right _ _
      have h5 : (K + |σ2|) * ε ≤ (K + |σ2|) * ((Φ l - m) / (2 * (K + |σ2| + 1))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (K + |σ2|) * ((Φ l - m) / (2 * (K + |σ2| + 1))) < Φ l - m := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg σ2]
      linarith
    linarith
  simp only [hΦ] at hΦl
  rw [sub_le_iff_le_add, div_le_iff₀ hl] at hΦl
  nlinarith

/-- **Problem 2.15.4** (Herbst argument, p. 375): if a bounded measurable `X` satisfies
`Ent(e^{λX}) ≤ ½σ²λ² E e^{λX}` for every `λ ∈ ℝ`, then `X − EX` is sub-Gaussian:
`E e^{λ(X − EX)} ≤ e^{σ²λ²/2}` for every `λ ∈ ℝ`. (The library assumes `X` bounded.) -/
theorem mgf_sub_le_of_entropy_le {X : α → ℝ} (hX : IsBoundedMeasurable X) {σ2 : ℝ}
    (h : ∀ l : ℝ, entropy μ (fun x => exp (l * X x)) ≤ σ2 / 2 * l ^ 2 * mgf X μ l)
    (l : ℝ) : mgf (fun x => X x - ∫ y, X y ∂μ) μ l ≤ exp (σ2 * l ^ 2 / 2) := by
  have hsplit : ∀ (Y : α → ℝ) (t : ℝ), mgf (fun x => Y x - ∫ y, Y y ∂μ) μ t =
      exp (-(t * ∫ y, Y y ∂μ)) * mgf Y μ t := fun Y t => by
    unfold mgf
    rw [← integral_const_mul]
    congr 1; funext x; rw [← exp_add]; ring_nf
  have hpos : ∀ (Y : α → ℝ), IsBoundedMeasurable Y → ∀ t, 0 < mgf Y μ t := fun Y hY t =>
    mgf_pos ((IsBoundedMeasurable.const t).mul hY).exp.integrable
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · -- apply the positive case to `−X` at `−λ`
    have hX' : IsBoundedMeasurable fun x => -X x := hX.neg
    have h' : ∀ t : ℝ, 0 < t → entropy μ (fun x => exp (t * -X x)) ≤
        σ2 / 2 * t ^ 2 * mgf (fun x => -X x) μ t := fun t ht => by
      have := h (-t)
      have e1 : (fun x => exp (-t * X x)) = fun x => exp (t * -X x) := by
        funext x; ring_nf
      have e2 : mgf X μ (-t) = mgf (fun x => -X x) μ t := by
        unfold mgf; simp only [neg_mul, mul_neg]
      rw [e1, e2, neg_sq] at this
      exact this
    have hpos' := log_mgf_le_of_entropy_le_pos hX' h' (neg_pos.2 hl)
    rw [integral_neg] at hpos'
    have e3 : mgf (fun x => X x - ∫ y, X y ∂μ) μ l =
        mgf (fun x => -X x - ∫ y, -X y ∂μ) μ (-l) := by
      unfold mgf; congr 1; funext x; rw [integral_neg]; ring_nf
    rw [e3, hsplit, integral_neg, ← exp_log (hpos _ hX' (-l)), ← exp_add]
    refine exp_le_exp.2 ?_
    have : (-l) ^ 2 = l ^ 2 := neg_sq l
    rw [this] at hpos'
    linarith
  · simp
  · have hpos' := log_mgf_le_of_entropy_le_pos hX (fun t _ => h t) hl
    rw [hsplit, ← exp_log (hpos _ hX l), ← exp_add]
    exact exp_le_exp.2 (by linarith)

end Herbst

/-! ### Sums of nonnegative variables (p. 371) -/

section NonnegSums

universe u

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

/-- The special case of **Proposition 2.15.12** noted after its proof (p. 371), with every
`Sᵢ = 0`, so that `u = σ² = 0`: if `T`, `Tᵢ` are bounded measurable, `Tᵢ` does not depend on the
`i`-th coordinate, `0 ≤ T − Tᵢ ≤ 1` and `∑ᵢ (T − Tᵢ) ≤ T`, then for every `t ≥ 0`,
`P(T − ET ≥ t) ≤ exp(−ET h(1 + t/ET))`. -/
theorem measureReal_ge_le_of_sub_nonneg {T : (∀ i, E i) → ℝ} {Ti : Fin n → (∀ i, E i) → ℝ}
    (hT : IsBoundedMeasurable T) (hTi : ∀ i, IsBoundedMeasurable (Ti i))
    (hupd : ∀ i x a, Ti i (Function.update x i a) = Ti i x) (h0 : ∀ i x, 0 ≤ T x - Ti i x)
    (h1 : ∀ i x, T x - Ti i x ≤ 1) (hsum : ∀ x, ∑ i, (T x - Ti i x) ≤ T x) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (∫ y, T y ∂Measure.pi P) + t ≤ T x} ≤
      exp (-(∫ y, T y ∂Measure.pi P) *
        Talagrand.bennettH (1 + t / ∫ y, T y ∂Measure.pi P)) := by
  have h : SelfBoundingHyp P T Ti (fun _ _ => 0) 0 0 :=
    { bm_T := hT
      bm_Ti := hTi
      bm_S := fun _ => IsBoundedMeasurable.const 0
      Ti_update := hupd
      S_le := h0
      sub_le_one := h1
      coordInt_S_nonneg := fun i x => by simp [coordInt]
      S_le_u := fun _ _ => le_rfl
      u_nonneg := le_rfl
      sum_le := hsum
      sum_coordInt_sq_le := fun x => by simp [coordInt] }
  have := h.measureReal_ge_le ht
  simpa using this

end NonnegSums

end EmpiricalProcess.EntropyMethod
