/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Hulls
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# Maurey's lemma in `L_r(Q)` and Lemma 2.6.11 for every `r ≥ 1`

van der Vaart and Wellner (2023), Lemma 2.6.11 (pp. 209–210), for every `r ≥ 1`.

The proof of Lemma 2.6.11 draws `Y₁, …, Y_k` i.i.d. from a convex combination `∑ⱼ λⱼ fⱼ` and
bounds `E ‖k⁻¹ ∑ᵢ Yᵢ − ∑ⱼ λⱼ fⱼ‖_{Q,r}^r` by Marcinkiewicz' inequality (Proposition A.1.9, p. 623)
followed by subadditivity (`r ≤ 2`) or Hölder's inequality (`r ≥ 2`). The library bounds the
same mean, written as a finite sum over the index tuples `σ : Fin k → ι` with weights
`∏ⱼ λ_{σ j}`, by an elementary recursion in `k` instead of Marcinkiewicz' inequality:

* `abs_add_rpow_le`, `abs_add_rpow_le_of_le_two`: second-order bounds for `t ↦ |t|^r`,
  `|t + b|^r ≤ |t|^r + r |t|^{r−2} t b + r² |t|^{r−2} b² + K_r |b|^r` (and without the quadratic
  term for `r ≤ 2`). The linear term vanishes on averaging over a centered increment.
* `sum_weight_abs_sum_rpow_le`: for real `aᵢ` with `∑ λᵢ aᵢ = 0`,
  `∑_σ (∏ⱼ λ_{σ j}) |∑ⱼ a_{σ j}|^r ≤ A_r k^{max(1, r/2)} ∑ᵢ λᵢ |aᵢ|^r`, the moment bound that the
  book obtains from Marcinkiewicz' inequality (constant `A_r = maureyConst r`).

## Main results

* `exists_sum_sub_lintegral_rpow_le`: Maurey's lemma in `L_r(Q)`, `1 ≤ r < ∞`, lower-integral
  form, any measure, no integrability.
* `exists_avg_eLpNorm_le`: some average of `k` of the `fᵢ` is within
  `A_r^{1/r} k^{−1/r₀} R` of `∑ λᵢ fᵢ` in `L_r(Q)` when every `fᵢ` is within `R`, with
  `1/r₀ = min(1 − 1/r, 1/2)` (`hullRateExp r`), the book's rate.
* `exists_net_convexHull_card_le_multichoose_rpow`: **Lemma 2.6.11** (covering form, every
  `r ≥ 1`): the convex hull of `n` functions of `L_r(Q)`-diameter at most `R` has an
  `A_r^{1/r} k^{−1/r₀} R`-net of at most `multichoose n k = (n+k−1 choose k)` points. The book
  simplifies the count to `(e + e n ε^{r₀}/b_r)^{b_r/ε^{r₀}}`; the library keeps the exact count.

The book states Lemma 2.6.11 for `r > 1`; `r = 1` is included (with no decay in `k`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

/-! ### Scalar second-order bounds for `|t|^r` -/

/-- The constant `K_r = (2r + 1)^r + r (2r)^{r−1}` of the large-increment bound (library's). -/
noncomputable def rpowIncrConst (r : ℝ) : ℝ := (2 * r + 1) ^ r + r * (2 * r) ^ (r - 1)

theorem one_le_rpowIncrConst {r : ℝ} (hr : 1 ≤ r) : 1 ≤ rpowIncrConst r := by
  unfold rpowIncrConst
  have h1 : 1 ≤ (2 * r + 1) ^ r := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : 0 ≤ r * (2 * r) ^ (r - 1) := by positivity
  linarith

/-- Small increments: `|1 + u|^r ≤ 1 + r u + r² u²` for `|u| ≤ 1/(2r)`, `r ≥ 1`. -/
theorem abs_one_add_rpow_le_small {r u : ℝ} (hr : 1 ≤ r) (hu : |u| ≤ 1 / (2 * r)) :
    |1 + u| ^ r ≤ 1 + r * u + r ^ 2 * u ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu2 : |u| ≤ 1 / 2 := hu.trans (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith)
  have hpos : 0 < 1 + u := by have := neg_abs_le u; linarith
  rw [abs_of_pos hpos]
  have h1 : (1 + u) ^ r ≤ exp (r * u) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm (log (1 + u)) r]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr0.le)
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hru : |r * u| ≤ 1 := by
    rw [abs_mul, abs_of_pos hr0]
    calc r * |u| ≤ r * (1 / (2 * r)) := mul_le_mul_of_nonneg_left hu hr0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le hru
  have h3 := le_abs_self (exp (r * u) - 1 - r * u)
  nlinarith [h1, h2, h3]

/-- Large increments: `|1 + u|^r ≤ 1 + r u + K_r |u|^r` for `|u| ≥ 1/(2r)`, `r ≥ 1`. -/
theorem abs_one_add_rpow_le_large {r u : ℝ} (hr : 1 ≤ r) (hu : 1 / (2 * r) ≤ |u|) :
    |1 + u| ^ r ≤ 1 + r * u + rpowIncrConst r * |u| ^ r := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < |u| := lt_of_lt_of_le (by positivity) hu
  have h2ru : 1 ≤ 2 * r * |u| := by
    rw [div_le_iff₀ (by positivity)] at hu; linarith
  -- `|1 + u| ≤ (2r + 1)|u|`
  have h1 : |1 + u| ≤ (2 * r + 1) * |u| := by
    calc |1 + u| ≤ |1| + |u| := abs_add_le _ _
      _ = 1 + |u| := by rw [abs_one]
      _ ≤ 2 * r * |u| + |u| := by linarith
      _ = (2 * r + 1) * |u| := by ring
  have h1' : |1 + u| ^ r ≤ (2 * r + 1) ^ r * |u| ^ r := by
    rw [← Real.mul_rpow (by positivity) hu0.le]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
  -- `|u| ≤ (2r)^{r−1} |u|^r`
  have h2 : |u| ≤ (2 * r) ^ (r - 1) * |u| ^ r := by
    have hge : 1 ≤ (2 * r * |u|) ^ (r - 1) := Real.one_le_rpow h2ru (by linarith)
    calc |u| = |u| * 1 := (mul_one _).symm
      _ ≤ |u| * (2 * r * |u|) ^ (r - 1) := mul_le_mul_of_nonneg_left hge hu0.le
      _ = (2 * r) ^ (r - 1) * |u| ^ r := by
          rw [Real.mul_rpow (by positivity) hu0.le]
          have : |u| ^ r = |u| * |u| ^ (r - 1) := by
            conv_lhs => rw [show r = 1 + (r - 1) by ring]
            rw [Real.rpow_add hu0, Real.rpow_one]
          rw [this]; ring
  have h3 : -(r * u) ≤ r * |u| := by
    have := neg_abs_le u
    nlinarith
  unfold rpowIncrConst
  nlinarith [h1', h2, h3]

/-- `|1 + u|^r ≤ 1 + r u + r² u² + K_r |u|^r` for every `u`, `r ≥ 1`. -/
theorem abs_one_add_rpow_le {r u : ℝ} (hr : 1 ≤ r) :
    |1 + u| ^ r ≤ 1 + r * u + r ^ 2 * u ^ 2 + rpowIncrConst r * |u| ^ r := by
  have hK : 0 ≤ rpowIncrConst r * |u| ^ r := by
    have := one_le_rpowIncrConst hr; positivity
  rcases le_or_gt |u| (1 / (2 * r)) with hu | hu
  · linarith [abs_one_add_rpow_le_small hr hu]
  · have := abs_one_add_rpow_le_large hr hu.le
    nlinarith [sq_nonneg u, sq_nonneg r]

/-- For `1 ≤ r ≤ 2`: `|1 + u|^r ≤ 1 + r u + (r² + K_r) |u|^r` for every `u`. -/
theorem abs_one_add_rpow_le_of_le_two {r u : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) :
    |1 + u| ^ r ≤ 1 + r * u + (r ^ 2 + rpowIncrConst r) * |u| ^ r := by
  have hK := one_le_rpowIncrConst hr
  have hur : 0 ≤ |u| ^ r := by positivity
  rcases le_or_gt |u| (1 / (2 * r)) with hu | hu
  · have h := abs_one_add_rpow_le_small hr hu
    have hu1 : |u| ≤ 1 := hu.trans (by rw [div_le_one (by positivity)]; linarith)
    have hsq : u ^ 2 ≤ |u| ^ r := by
      rw [← sq_abs, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hu1 (by linarith) hr2
    nlinarith [sq_nonneg r]
  · have := abs_one_add_rpow_le_large hr hu.le
    nlinarith [sq_nonneg r]

/-- `|t|^r = |t|^{r−2} t²` for `t ≠ 0`. -/
theorem abs_rpow_eq_mul_sq {r t : ℝ} (ht : t ≠ 0) : |t| ^ r = |t| ^ (r - 2) * t ^ 2 := by
  have ht0 : 0 < |t| := abs_pos.2 ht
  conv_lhs => rw [show r = (r - 2) + 2 by ring]
  rw [Real.rpow_add ht0, Real.rpow_two, sq_abs]

/-- **Second-order bound for `|t|^r`, `r ≥ 1`** (library's replacement for Marcinkiewicz'
inequality in the proof of Lemma 2.6.11):
`|t + b|^r ≤ |t|^r + r |t|^{r−2} t b + r² |t|^{r−2} b² + K_r |b|^r`. -/
theorem abs_add_rpow_le {r : ℝ} (hr : 1 ≤ r) (t b : ℝ) :
    |t + b| ^ r ≤ |t| ^ r + r * (|t| ^ (r - 2) * t) * b + r ^ 2 * |t| ^ (r - 2) * b ^ 2 +
      rpowIncrConst r * |b| ^ r := by
  have hK := one_le_rpowIncrConst hr
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : 0 ≤ r ^ 2 * |(0 : ℝ)| ^ (r - 2) * b ^ 2 := by positivity
    have hb : 0 ≤ |b| ^ r := by positivity
    simp only [zero_add, abs_zero, mul_zero, zero_mul, add_zero] at h0 ⊢
    rw [Real.zero_rpow (by linarith), zero_add]
    nlinarith
  have ht0 : 0 < |t| := abs_pos.2 ht
  have hu := abs_one_add_rpow_le (u := b / t) hr
  have htr : 0 < |t| ^ r := Real.rpow_pos_of_pos ht0 r
  have key : |t + b| ^ r = |t| ^ r * |1 + b / t| ^ r := by
    rw [← Real.mul_rpow ht0.le (abs_nonneg _), ← abs_mul]
    congr 2
    field_simp
  rw [key]
  have e1 : |t| ^ r * (r * (b / t)) = r * (|t| ^ (r - 2) * t) * b := by
    rw [abs_rpow_eq_mul_sq ht]; field_simp
  have e2 : |t| ^ r * (r ^ 2 * (b / t) ^ 2) = r ^ 2 * |t| ^ (r - 2) * b ^ 2 := by
    rw [abs_rpow_eq_mul_sq ht]; field_simp
  have e3 : |t| ^ r * |b / t| ^ r = |b| ^ r := by
    rw [abs_div, Real.div_rpow (abs_nonneg _) ht0.le]; field_simp
  calc |t| ^ r * |1 + b / t| ^ r
      ≤ |t| ^ r * (1 + r * (b / t) + r ^ 2 * (b / t) ^ 2 + rpowIncrConst r * |b / t| ^ r) :=
        mul_le_mul_of_nonneg_left hu htr.le
    _ = |t| ^ r + |t| ^ r * (r * (b / t)) + |t| ^ r * (r ^ 2 * (b / t) ^ 2) +
          rpowIncrConst r * (|t| ^ r * |b / t| ^ r) := by ring
    _ = _ := by rw [e1, e2, e3]

/-- **Second-order bound for `|t|^r`, `1 ≤ r ≤ 2`**:
`|t + b|^r ≤ |t|^r + r |t|^{r−2} t b + (r² + K_r) |b|^r`. -/
theorem abs_add_rpow_le_of_le_two {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (t b : ℝ) :
    |t + b| ^ r ≤ |t| ^ r + r * (|t| ^ (r - 2) * t) * b + (r ^ 2 + rpowIncrConst r) * |b| ^ r := by
  have hK := one_le_rpowIncrConst hr
  rcases eq_or_ne t 0 with rfl | ht
  · have hb : 0 ≤ |b| ^ r := by positivity
    simp only [zero_add, abs_zero, mul_zero, zero_mul, add_zero]
    rw [Real.zero_rpow (by linarith), zero_add]
    nlinarith [sq_nonneg r]
  have ht0 : 0 < |t| := abs_pos.2 ht
  have hu := abs_one_add_rpow_le_of_le_two (u := b / t) hr hr2
  have htr : 0 < |t| ^ r := Real.rpow_pos_of_pos ht0 r
  have key : |t + b| ^ r = |t| ^ r * |1 + b / t| ^ r := by
    rw [← Real.mul_rpow ht0.le (abs_nonneg _), ← abs_mul]
    congr 2
    field_simp
  rw [key]
  have e1 : |t| ^ r * (r * (b / t)) = r * (|t| ^ (r - 2) * t) * b := by
    rw [abs_rpow_eq_mul_sq ht]; field_simp
  have e3 : |t| ^ r * |b / t| ^ r = |b| ^ r := by
    rw [abs_div, Real.div_rpow (abs_nonneg _) ht0.le]; field_simp
  calc |t| ^ r * |1 + b / t| ^ r
      ≤ |t| ^ r * (1 + r * (b / t) + (r ^ 2 + rpowIncrConst r) * |b / t| ^ r) :=
        mul_le_mul_of_nonneg_left hu htr.le
    _ = |t| ^ r + |t| ^ r * (r * (b / t)) +
          (r ^ 2 + rpowIncrConst r) * (|t| ^ r * |b / t| ^ r) := by ring
    _ = _ := by rw [e1, e3]

/-! ### Moments of sums of draws, as finite sums over index tuples -/

section Tuples

variable {ι : Type*} [Fintype ι]

/-- The `r`-th moment of `∑ⱼ a_{σ j}` for `σ j` drawn i.i.d. from the weights `w`, written as the
finite sum `∑_σ (∏ⱼ w_{σ j}) |∑ⱼ a_{σ j}|^r` over `σ : Fin k → ι`. -/
noncomputable def tupleMoment (w a : ι → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ∑ σ : Fin k → ι, (∏ j, w (σ j)) * |∑ j, a (σ j)| ^ r

/-- Splitting off the first index of a tuple. -/
theorem sum_fin_succ_fun {β : Type*} [AddCommMonoid β] {k : ℕ} (F : (Fin (k + 1) → ι) → β) :
    ∑ σ, F σ = ∑ i, ∑ τ : Fin k → ι, F (Fin.cons i τ) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The tuple weights sum to `1`. -/
theorem sum_prod_weight_eq_one (w : ι → ℝ) (hw1 : ∑ i, w i = 1) (k : ℕ) :
    ∑ σ : Fin k → ι, ∏ j, w (σ j) = 1 := by
  classical
  have := Fintype.prod_sum (fun (_ : Fin k) (i : ι) => w i)
  simp only [hw1, Finset.prod_const_one] at this
  exact this.symm

omit [Fintype ι] in
theorem prod_weight_nonneg {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) {k : ℕ} (σ : Fin k → ι) :
    0 ≤ ∏ j, w (σ j) := Finset.prod_nonneg fun j _ => hw0 (σ j)

/-- One step of the recursion, written with the first draw split off. -/
theorem tupleMoment_succ (w a : ι → ℝ) (r : ℝ) (k : ℕ) :
    tupleMoment w a r (k + 1) = ∑ τ : Fin k → ι, (∏ j, w (τ j)) *
      ∑ i, w i * |∑ j, a (τ j) + a i| ^ r := by
  unfold tupleMoment
  rw [sum_fin_succ_fun, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_comm (a i)]
  ring

theorem tupleMoment_zero (w a : ι → ℝ) {r : ℝ} (hr : r ≠ 0) : tupleMoment w a r 0 = 0 := by
  simp [tupleMoment, Real.zero_rpow hr]

theorem tupleMoment_nonneg {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (a : ι → ℝ) (r : ℝ) (k : ℕ) :
    0 ≤ tupleMoment w a r k :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (prod_weight_nonneg hw0 σ) (by positivity)

/-- The recursion for `r ≥ 1`: with `∑ wᵢ aᵢ = 0`, `v = ∑ wᵢ aᵢ²` and `m = ∑ wᵢ |aᵢ|^r`,
`M_{k+1} ≤ M_k + r² (∑_σ W_σ |S_σ|^{r−2}) v + K_r m`. -/
theorem tupleMoment_succ_le (w a : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∑ i, w i * a i = 0) {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    tupleMoment w a r (k + 1) ≤ tupleMoment w a r k +
      r ^ 2 * (∑ τ : Fin k → ι, (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2)) *
        (∑ i, w i * a i ^ 2) + rpowIncrConst r * ∑ i, w i * |a i| ^ r := by
  rw [tupleMoment_succ]
  set m := ∑ i, w i * |a i| ^ r
  set v := ∑ i, w i * a i ^ 2
  have hstep : ∀ τ : Fin k → ι, (∏ j, w (τ j)) * ∑ i, w i * |∑ j, a (τ j) + a i| ^ r ≤
      (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ r +
        r ^ 2 * ((∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2)) * v +
          rpowIncrConst r * m * (∏ j, w (τ j)) := by
    intro τ
    set S := ∑ j, a (τ j)
    have hin : ∑ i, w i * |S + a i| ^ r ≤ |S| ^ r + r ^ 2 * |S| ^ (r - 2) * v +
        rpowIncrConst r * m := by
      calc ∑ i, w i * |S + a i| ^ r
          ≤ ∑ i, w i * (|S| ^ r + r * (|S| ^ (r - 2) * S) * a i +
              r ^ 2 * |S| ^ (r - 2) * a i ^ 2 + rpowIncrConst r * |a i| ^ r) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (abs_add_rpow_le hr S (a i)) (hw0 i)
        _ = |S| ^ r * ∑ i, w i + r * (|S| ^ (r - 2) * S) * ∑ i, w i * a i +
              r ^ 2 * |S| ^ (r - 2) * v + rpowIncrConst r * m := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, v, m]
            congr 1; congr 1; congr 1
            all_goals refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hw1, ha]; ring
    have hW := prod_weight_nonneg hw0 τ
    calc (∏ j, w (τ j)) * ∑ i, w i * |S + a i| ^ r
        ≤ (∏ j, w (τ j)) * (|S| ^ r + r ^ 2 * |S| ^ (r - 2) * v + rpowIncrConst r * m) :=
          mul_le_mul_of_nonneg_left hin hW
      _ = _ := by ring
  calc ∑ τ : Fin k → ι, (∏ j, w (τ j)) * ∑ i, w i * |∑ j, a (τ j) + a i| ^ r
      ≤ ∑ τ : Fin k → ι, ((∏ j, w (τ j)) * |∑ j, a (τ j)| ^ r +
          r ^ 2 * ((∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2)) * v +
            rpowIncrConst r * m * (∏ j, w (τ j))) := Finset.sum_le_sum fun τ _ => hstep τ
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_prod_weight_eq_one w hw1, tupleMoment]
        ring

/-- The recursion for `1 ≤ r ≤ 2`: `M_{k+1} ≤ M_k + (r² + K_r) m`. -/
theorem tupleMoment_succ_le_of_le_two (w a : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (ha : ∑ i, w i * a i = 0) {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (k : ℕ) :
    tupleMoment w a r (k + 1) ≤ tupleMoment w a r k +
      (r ^ 2 + rpowIncrConst r) * ∑ i, w i * |a i| ^ r := by
  rw [tupleMoment_succ]
  set m := ∑ i, w i * |a i| ^ r
  set K := r ^ 2 + rpowIncrConst r
  have hstep : ∀ τ : Fin k → ι, (∏ j, w (τ j)) * ∑ i, w i * |∑ j, a (τ j) + a i| ^ r ≤
      (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ r + K * m * (∏ j, w (τ j)) := by
    intro τ
    set S := ∑ j, a (τ j)
    have hin : ∑ i, w i * |S + a i| ^ r ≤ |S| ^ r + K * m := by
      calc ∑ i, w i * |S + a i| ^ r
          ≤ ∑ i, w i * (|S| ^ r + r * (|S| ^ (r - 2) * S) * a i + K * |a i| ^ r) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (abs_add_rpow_le_of_le_two hr hr2 S (a i)) (hw0 i)
        _ = |S| ^ r * ∑ i, w i + r * (|S| ^ (r - 2) * S) * ∑ i, w i * a i + K * m := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, m]
            congr 1; congr 1
            all_goals refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hw1, ha]; ring
    have hW := prod_weight_nonneg hw0 τ
    calc (∏ j, w (τ j)) * ∑ i, w i * |S + a i| ^ r
        ≤ (∏ j, w (τ j)) * (|S| ^ r + K * m) := mul_le_mul_of_nonneg_left hin hW
      _ = _ := by ring
  calc ∑ τ : Fin k → ι, (∏ j, w (τ j)) * ∑ i, w i * |∑ j, a (τ j) + a i| ^ r
      ≤ ∑ τ : Fin k → ι, ((∏ j, w (τ j)) * |∑ j, a (τ j)| ^ r + K * m * (∏ j, w (τ j))) :=
        Finset.sum_le_sum fun τ _ => hstep τ
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_prod_weight_eq_one w hw1,
          tupleMoment]
        ring

/-- Weighted Jensen: `∑ wᵢ xᵢ^s ≤ (∑ wᵢ xᵢ)^s` for probability weights, `xᵢ ≥ 0`, `0 < s ≤ 1`. -/
theorem sum_weight_rpow_le_rpow_sum {κ : Type*} [Fintype κ] {W x : κ → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∑ i, W i * x i ^ s ≤ (∑ i, W i * x i) ^ s := by
  have h := inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := s⁻¹) (one_le_inv_iff₀.2 ⟨hs0, hs1⟩)
    W (fun i => x i ^ s) hW0 (fun i => by have := hx i; positivity)
  rw [hW1, Real.one_rpow, one_mul, inv_inv] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  funext i
  rw [← Real.rpow_mul (hx i), mul_inv_cancel₀ hs0.ne', Real.rpow_one]

/-- `k^p + (k^{p−1} + 1)/2 ≤ (k + 1)^p` for `p > 1` and natural `k`. -/
theorem rpow_add_half_le_succ_rpow {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (k : ℝ) ^ p + ((k : ℝ) ^ (p - 1) + 1) / 2 ≤ ((k : ℝ) + 1) ^ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    norm_num
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := 1 / (k : ℝ)) (by
    have : (0 : ℝ) ≤ 1 / k := by positivity
    linarith) hp.le
  have hkp : (k : ℝ) ^ p = k * (k : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hk0, Real.rpow_one]
  have h1 : (k : ℝ) ^ p + p * (k : ℝ) ^ (p - 1) ≤ ((k : ℝ) + 1) ^ p := by
    have : ((k : ℝ) + 1) ^ p = (k : ℝ) ^ p * (1 + 1 / k) ^ p := by
      rw [← Real.mul_rpow hk0.le (by positivity)]
      congr 1; field_simp
    rw [this]
    calc (k : ℝ) ^ p + p * (k : ℝ) ^ (p - 1) = (k : ℝ) ^ p * (1 + p * (1 / k)) := by
          rw [hkp]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : 1 ≤ (k : ℝ) ^ (p - 1) := Real.one_le_rpow hkR (by linarith)
  nlinarith

/-- The constant `A_r` of the moment bound (library's): `r² + (2r²)^{r/2} + 2 K_r`. -/
noncomputable def maureyConst (r : ℝ) : ℝ := r ^ 2 + (2 * r ^ 2) ^ (r / 2) + 2 * rpowIncrConst r

theorem one_le_maureyConst {r : ℝ} (hr : 1 ≤ r) : 1 ≤ maureyConst r := by
  have := one_le_rpowIncrConst hr
  have : 0 ≤ (2 * r ^ 2) ^ (r / 2) := by positivity
  unfold maureyConst
  nlinarith

/-- The real recursion for `r > 2`: if `M 0 = 0` and
`M (k+1) ≤ M k + r² (M k)^{1−2/r} m^{2/r} + K m`, then `M k ≤ ((2r²)^{r/2} + 2K) k^{r/2} m`. -/
theorem le_of_rpow_recursion {r m K : ℝ} (hr : 2 < r) (hm : 0 ≤ m) (hK : 0 ≤ K) {M : ℕ → ℝ}
    (hM0 : M 0 = 0) (hMnn : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, M (k + 1) ≤ M k + r ^ 2 * (M k) ^ (1 - 2 / r) * m ^ (2 / r) + K * m)
    (k : ℕ) : M k ≤ ((2 * r ^ 2) ^ (r / 2) + 2 * K) * (k : ℝ) ^ (r / 2) * m := by
  set A := (2 * r ^ 2) ^ (r / 2) + 2 * K with hAdef
  have hr0 : 0 < r := by linarith
  have hB0 : 0 < (2 * r ^ 2) ^ (r / 2) := by positivity
  have hA0 : 0 < A := by rw [hAdef]; linarith
  -- `r² A^{1−2/r} ≤ A/2`
  have hA2r : 2 * r ^ 2 ≤ A ^ (2 / r) := by
    have h1 : ((2 * r ^ 2) ^ (r / 2)) ^ (2 / r) = 2 * r ^ 2 := by
      rw [← Real.rpow_mul (by positivity), show r / 2 * (2 / r) = 1 by field_simp,
        Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow hB0.le (by rw [hAdef]; linarith) (by positivity)
  have hApow : A ^ (1 - 2 / r) = A / A ^ (2 / r) := by
    rw [Real.rpow_sub hA0, Real.rpow_one]
  have hcoef : r ^ 2 * A ^ (1 - 2 / r) ≤ A / 2 := by
    rw [hApow, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    have : 0 < A ^ (2 / r) := by positivity
    nlinarith
  induction k with
  | zero => rw [hM0, Nat.cast_zero, Real.zero_rpow (by positivity)]; simp
  | succ k ih =>
    have hkp : (0 : ℝ) ≤ (k : ℝ) ^ (r / 2) := by positivity
    have hpow : (M k) ^ (1 - 2 / r) ≤ (A * (k : ℝ) ^ (r / 2) * m) ^ (1 - 2 / r) :=
      Real.rpow_le_rpow (hMnn k) ih (by rw [sub_nonneg, div_le_one hr0]; linarith)
    have hid : (A * (k : ℝ) ^ (r / 2) * m) ^ (1 - 2 / r) * m ^ (2 / r) =
        A ^ (1 - 2 / r) * (k : ℝ) ^ (r / 2 - 1) * m := by
      rw [Real.mul_rpow (by positivity) hm, Real.mul_rpow hA0.le hkp, ← Real.rpow_mul
        (Nat.cast_nonneg k), show r / 2 * (1 - 2 / r) = r / 2 - 1 by field_simp,
        mul_assoc, ← Real.rpow_add' hm (by norm_num), show 1 - 2 / r + 2 / r = 1 by ring,
        Real.rpow_one]
    have hmr : 0 ≤ m ^ (2 / r) := by positivity
    have hkey := rpow_add_half_le_succ_rpow (p := r / 2) (by linarith) k
    have hk1 : (0 : ℝ) ≤ (k : ℝ) ^ (r / 2 - 1) := by positivity
    calc M (k + 1) ≤ M k + r ^ 2 * (M k) ^ (1 - 2 / r) * m ^ (2 / r) + K * m := hstep k
      _ ≤ A * (k : ℝ) ^ (r / 2) * m +
            r ^ 2 * (A * (k : ℝ) ^ (r / 2) * m) ^ (1 - 2 / r) * m ^ (2 / r) + K * m := by
          gcongr
      _ = A * (k : ℝ) ^ (r / 2) * m + r ^ 2 * A ^ (1 - 2 / r) * (k : ℝ) ^ (r / 2 - 1) * m +
            K * m := by rw [mul_assoc (r ^ 2), hid]; ring
      _ ≤ A * (k : ℝ) ^ (r / 2) * m + A / 2 * (k : ℝ) ^ (r / 2 - 1) * m + A / 2 * m := by
          gcongr
          rw [hAdef]; linarith
      _ = A * ((k : ℝ) ^ (r / 2) + ((k : ℝ) ^ (r / 2 - 1) + 1) / 2) * m := by ring
      _ ≤ A * (((k : ℝ) + 1) ^ (r / 2)) * m := by gcongr
      _ = A * (((k + 1 : ℕ) : ℝ) ^ (r / 2)) * m := by push_cast; ring

/-- **Moment bound** (library's replacement for Marcinkiewicz' inequality in the proof of
Lemma 2.6.11, p. 210). For weights `wᵢ ≥ 0` with `∑ wᵢ = 1` and reals `aᵢ` with `∑ wᵢ aᵢ = 0`,
and `r ≥ 1`,
`∑_{σ : Fin k → ι} (∏ⱼ w_{σ j}) |∑ⱼ a_{σ j}|^r ≤ A_r k^{max(1, r/2)} ∑ᵢ wᵢ |aᵢ|^r`.
This is `E|∑ⱼ Yⱼ|^r ≲ k^{max(1, r/2)} E|Y₁|^r` for i.i.d. centered `Yⱼ` with finitely many values,
which the book derives from Marcinkiewicz' inequality and subadditivity or Hölder. -/
theorem sum_weight_abs_sum_rpow_le (w a : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∑ i, w i * a i = 0) {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    tupleMoment w a r k ≤ maureyConst r * (k : ℝ) ^ (max 1 (r / 2)) * ∑ i, w i * |a i| ^ r := by
  set m := ∑ i, w i * |a i| ^ r with hmdef
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (by positivity)
  have hK := one_le_rpowIncrConst hr
  rcases le_or_gt r 2 with hr2 | hr2
  · -- `r ≤ 2`: linear growth
    have hmax : max 1 (r / 2) = 1 := max_eq_left (by linarith)
    rw [hmax, Real.rpow_one]
    have hlin : ∀ k : ℕ, tupleMoment w a r k ≤ (r ^ 2 + rpowIncrConst r) * k * m := by
      intro k
      induction k with
      | zero => rw [tupleMoment_zero w a (by linarith)]; simp
      | succ k ih =>
        calc tupleMoment w a r (k + 1) ≤ tupleMoment w a r k + (r ^ 2 + rpowIncrConst r) * m :=
              tupleMoment_succ_le_of_le_two w a hw0 hw1 ha hr hr2 k
          _ ≤ (r ^ 2 + rpowIncrConst r) * k * m + (r ^ 2 + rpowIncrConst r) * m := by gcongr
          _ = _ := by push_cast; ring
    refine (hlin k).trans ?_
    have hc : r ^ 2 + rpowIncrConst r ≤ maureyConst r := by
      unfold maureyConst
      have : 0 ≤ (2 * r ^ 2) ^ (r / 2) := by positivity
      linarith
    gcongr
  · -- `r > 2`: growth `k^{r/2}`
    have hmax : max 1 (r / 2) = r / 2 := max_eq_right (by linarith)
    rw [hmax]
    have hr0 : 0 < r := by linarith
    -- Hölder for the two averaged factors
    have hS : ∀ k : ℕ, ∑ τ : Fin k → ι, (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2) ≤
        (tupleMoment w a r k) ^ (1 - 2 / r) := by
      intro k
      have h := sum_weight_rpow_le_rpow_sum (W := fun τ : Fin k → ι => ∏ j, w (τ j))
        (x := fun τ => |∑ j, a (τ j)| ^ r) (prod_weight_nonneg hw0)
        (sum_prod_weight_eq_one w hw1 k) (fun τ => by positivity) (s := 1 - 2 / r)
        (by rw [sub_pos, div_lt_one hr0]; linarith) (by
          have : 0 < 2 / r := by positivity
          linarith)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun τ _ => ?_) h
      rw [← Real.rpow_mul (abs_nonneg _), show r * (1 - 2 / r) = r - 2 by field_simp]
    have hv : ∑ i, w i * a i ^ 2 ≤ m ^ (2 / r) := by
      have h := sum_weight_rpow_le_rpow_sum (W := w) (x := fun i => |a i| ^ r) hw0 hw1
        (fun i => by positivity) (s := 2 / r) (by positivity) (by rw [div_le_one hr0]; linarith)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
      rw [← Real.rpow_mul (abs_nonneg _), show r * (2 / r) = 2 by field_simp, Real.rpow_two,
        sq_abs]
    have hrec := le_of_rpow_recursion (M := tupleMoment w a r) (m := m)
      (K := rpowIncrConst r) hr2 hm (by linarith) (tupleMoment_zero w a hr0.ne')
      (tupleMoment_nonneg hw0 a r) (fun k => by
        refine (tupleMoment_succ_le w a hw0 hw1 ha hr k).trans ?_
        have h1 := hS k
        have hv0 : 0 ≤ ∑ i, w i * a i ^ 2 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
        have hs0 : 0 ≤ ∑ τ : Fin k → ι, (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2) :=
          Finset.sum_nonneg fun τ _ => mul_nonneg (prod_weight_nonneg hw0 τ) (by positivity)
        have : r ^ 2 * (∑ τ : Fin k → ι, (∏ j, w (τ j)) * |∑ j, a (τ j)| ^ (r - 2)) *
            (∑ i, w i * a i ^ 2) ≤ r ^ 2 * (tupleMoment w a r k) ^ (1 - 2 / r) * m ^ (2 / r) := by
          have : 0 ≤ (tupleMoment w a r k) ^ (1 - 2 / r) :=
            Real.rpow_nonneg (tupleMoment_nonneg hw0 a r k) _
          gcongr
        linarith) k
    refine hrec.trans ?_
    have hc : (2 * r ^ 2) ^ (r / 2) + 2 * rpowIncrConst r ≤ maureyConst r := by
      unfold maureyConst; nlinarith [sq_nonneg r]
    gcongr

end Tuples

/-! ### Maurey's lemma in `L_r(Q)` -/

/-- If probability weights average `F` below `B`, some `F i` is at most `B`. -/
theorem exists_le_of_sum_weight_le {κ : Type*} [Fintype κ] {W : κ → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) {F : κ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∑ i, ENNReal.ofReal (W i) * F i ≤ B) : ∃ i, F i ≤ B := by
  classical
  have hpos : (Finset.univ.filter fun i => 0 < W i).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : ∑ i, W i = 0 := Finset.sum_eq_zero fun i hi =>
      le_antisymm (not_lt.1 (hne hi)) (hW0 i)
    linarith
  have hfilt : ∀ c : κ → ℝ≥0∞, ∑ i ∈ Finset.univ.filter (fun i => 0 < W i),
      ENNReal.ofReal (W i) * c i = ∑ i, ENNReal.ofReal (W i) * c i := fun c =>
    Finset.sum_filter_of_ne fun i _ hne =>
      ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hne))
  obtain ⟨i, hi, hle⟩ := ENNReal.exists_le_of_sum_le hpos
    (f := fun i => ENNReal.ofReal (W i) * F i) (g := fun i => ENNReal.ofReal (W i) * B) (by
      rw [hfilt, hfilt (fun _ => B), ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => hW0 i, hW1, ENNReal.ofReal_one, one_mul]
      exact h)
  have hWi : 0 < W i := (Finset.mem_filter.1 hi).2
  exact ⟨i, (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hWi).ne'
    ENNReal.ofReal_ne_top).1 hle⟩

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-- `‖u‖_{Q,r}^r` as a lower integral, `r > 0`. -/
theorem eLpNorm_ofReal_rpow_eq_lintegral {r : ℝ} (hr : 0 < r) {u : α → ℝ}
    (hu : AEStronglyMeasurable u Q) :
    eLpNorm u (ENNReal.ofReal r) Q ^ r = ∫⁻ x, ENNReal.ofReal (|u x| ^ r) ∂Q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

/-- **Maurey's lemma in `L_r(Q)`, `r ≥ 1`, lower-integral form (library's form of the core of
Lemma 2.6.11, pp. 209–210).** Let `g = ∑ᵢ wᵢ fᵢ` be a convex combination of finitely many
a.e.-measurable functions. For every `k` there are indices `σ 1, …, σ k` with
`∫ |∑ⱼ f_{σ j} − k g|^r dQ ≤ A_r k^{max(1, r/2)} ∑ᵢ wᵢ ∫ |fᵢ − g|^r dQ`. `Q` is any measure; no
integrability is needed (both sides may be infinite). The mean over i.i.d. draws, which the book
bounds by Marcinkiewicz' inequality, is bounded by `sum_weight_abs_sum_rpow_le` pointwise. -/
theorem exists_sum_sub_lintegral_rpow_le {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ σ : Fin k → ι, ∫⁻ x, ENNReal.ofReal (|∑ j, f (σ j) x - k * ∑ i, w i * f i x| ^ r) ∂Q ≤
      ENNReal.ofReal (maureyConst r * (k : ℝ) ^ (max 1 (r / 2))) * ∑ i, ENNReal.ofReal (w i) *
        ∫⁻ x, ENNReal.ofReal (|f i x - ∑ l, w l * f l x| ^ r) ∂Q := by
  set g : α → ℝ := fun x => ∑ i, w i * f i x with hg
  have hgm : AEMeasurable g Q := Finset.aemeasurable_fun_sum _ fun i _ => (hf i).const_mul _
  set C := maureyConst r * (k : ℝ) ^ (max 1 (r / 2)) with hC
  have hC0 : 0 ≤ C := by have := one_le_maureyConst hr; positivity
  set W : (Fin k → ι) → ℝ := fun σ => ∏ j, w (σ j)
  have hW0 : ∀ σ, 0 ≤ W σ := prod_weight_nonneg hw0
  have hW1 : ∑ σ, W σ = 1 := sum_prod_weight_eq_one w hw1 k
  -- the centered values at `x`
  have hcent : ∀ x, ∑ i, w i * (f i x - g x) = 0 := fun x => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hg, sub_self]
  have hsum : ∀ (σ : Fin k → ι) x, ∑ j, f (σ j) x - k * g x = ∑ j, (f (σ j) x - g x) := by
    intro σ x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hmS : ∀ σ : Fin k → ι, AEMeasurable (fun x => ENNReal.ofReal (W σ) *
      ENNReal.ofReal (|∑ j, f (σ j) x - k * g x| ^ r)) Q := fun σ =>
    (((continuous_abs.measurable.comp_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun j _ => hf (σ j)).sub
        (hgm.const_mul _))).pow_const r).ennreal_ofReal).const_mul _
  have hmI : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (w i) *
      ENNReal.ofReal (|f i x - g x| ^ r)) Q := fun i =>
    (((continuous_abs.measurable.comp_aemeasurable ((hf i).sub hgm)).pow_const
      r).ennreal_ofReal).const_mul _
  refine exists_le_of_sum_weight_le hW0 hW1 ?_
  calc ∑ σ, ENNReal.ofReal (W σ) * ∫⁻ x, ENNReal.ofReal (|∑ j, f (σ j) x - k * g x| ^ r) ∂Q
      = ∫⁻ x, ∑ σ, ENNReal.ofReal (W σ) * ENNReal.ofReal (|∑ j, f (σ j) x - k * g x| ^ r) ∂Q := by
        rw [lintegral_finsetSum' _ fun σ _ => hmS σ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal C * (ENNReal.ofReal (w i) *
          ENNReal.ofReal (|f i x - g x| ^ r)) ∂Q := by
        refine lintegral_mono fun x => ?_
        simp_rw [← ENNReal.ofReal_mul (hW0 _), ← ENNReal.ofReal_mul (hw0 _),
          ← ENNReal.ofReal_mul hC0]
        rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => by have := hW0 σ; positivity,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw0 i; positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := sum_weight_abs_sum_rpow_le w (fun i => f i x - g x) hw0 hw1 (hcent x) hr k
        simp only [tupleMoment] at h
        rw [← Finset.mul_sum]
        refine le_of_eq_of_le (Finset.sum_congr rfl fun σ _ => ?_) h
        rw [hsum]
    _ = ENNReal.ofReal C * ∑ i, ENNReal.ofReal (w i) *
          ∫⁻ x, ENNReal.ofReal (|f i x - g x| ^ r) ∂Q := by
        rw [lintegral_finsetSum' _ fun i _ => (hmI i).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The book's rate exponent `1/r₀ = min(1 − 1/r, 1/2)` (Theorem 2.6.9 and Lemma 2.6.11,
pp. 207–209). -/
noncomputable def hullRateExp (r : ℝ) : ℝ := min (1 - 1 / r) (1 / 2)

theorem hullRateExp_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ hullRateExp r := by
  unfold hullRateExp
  have : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
  exact le_min (by linarith) (by norm_num)

theorem hullRateExp_pos {r : ℝ} (hr : 1 < r) : 0 < hullRateExp r := by
  unfold hullRateExp
  have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
  exact lt_min (by linarith) (by norm_num)

theorem hullRateExp_le_half (r : ℝ) : hullRateExp r ≤ 1 / 2 := min_le_right _ _

/-- `max(1, r/2)/r − 1 = −min(1 − 1/r, 1/2)` for `r > 0`. -/
theorem max_div_sub_one_eq {r : ℝ} (hr : 0 < r) : max 1 (r / 2) / r - 1 = -hullRateExp r := by
  unfold hullRateExp
  rcases le_total 1 (r / 2) with h | h
  · rw [max_eq_right h, min_eq_right (by
      have : 1 / r ≤ 1 / 2 := by rw [div_le_div_iff₀ hr two_pos]; linarith
      linarith)]
    field_simp; ring
  · rw [max_eq_left h, min_eq_left (by
      have : 1 / 2 ≤ 1 / r := by rw [div_le_div_iff₀ two_pos hr]; linarith
      linarith)]
    ring

/-- **Maurey's lemma in `L_r(Q)`, `r ≥ 1`, weighted form.** If `g = ∑ᵢ wᵢ fᵢ` is a convex
combination of a.e.-measurable functions with `∑ᵢ wᵢ ‖fᵢ − g‖_{Q,r}^r ≤ R^r`, then for every
`k ≥ 1` some average of `k` of the `fᵢ` (with repetition) is within
`A_r^{1/r} k^{−1/r₀} R` of `g` in `L_r(Q)`, `1/r₀ = min(1 − 1/r, 1/2)`. Any measure `Q`. -/
theorem exists_avg_eLpNorm_le_of_weighted {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {r : ℝ} (hr : 1 ≤ r) {R : ℝ≥0∞}
    (hR : ∑ i, ENNReal.ofReal (w i) * eLpNorm (f i - ∑ l, w l • f l) (ENNReal.ofReal r) Q ^ r ≤
      R ^ r)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ σ : Fin k → ι, eLpNorm ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) (ENNReal.ofReal r) Q ≤
      ENNReal.ofReal (maureyConst r ^ (1 / r) * (k : ℝ) ^ (-hullRateExp r)) * R := by
  have hr0 : 0 < r := by linarith
  obtain ⟨σ, hσ⟩ := exists_sum_sub_lintegral_rpow_le f hf w hw0 hw1 hr k
  refine ⟨σ, ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hgm : AEMeasurable (∑ l, w l • f l) Q :=
    Finset.aemeasurable_sum _ fun l _ => (hf l).const_smul _
  have hgx : ∀ x, (∑ l, w l • f l) x = ∑ l, w l * f l x := fun x => by
    simp [Finset.sum_apply]
  have hum : AEMeasurable ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) Q :=
    ((Finset.aemeasurable_sum _ fun j _ => hf (σ j)).const_smul _).sub hgm
  -- the variance term is at most `R^r`
  have hDR : ∑ i, ENNReal.ofReal (w i) *
      ∫⁻ x, ENNReal.ofReal (|f i x - ∑ l, w l * f l x| ^ r) ∂Q ≤ R ^ r := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hR
    have := eLpNorm_ofReal_rpow_eq_lintegral hr0 (((hf i).sub hgm).aestronglyMeasurable)
    simp only [Pi.sub_apply, hgx] at this
    rw [← this]
  set M := maureyConst r with hM
  have hM1 : 1 ≤ M := one_le_maureyConst hr
  set c := M ^ (1 / r) * (k : ℝ) ^ (-hullRateExp r) with hc
  have hc0 : 0 ≤ c := by positivity
  rw [← ENNReal.rpow_le_rpow_iff hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    eLpNorm_ofReal_rpow_eq_lintegral hr0 hum.aestronglyMeasurable,
    ENNReal.ofReal_rpow_of_nonneg hc0 hr0.le]
  have hpt : ∀ x, ENNReal.ofReal (|(((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) x)| ^ r) =
      ENNReal.ofReal (((k : ℝ)⁻¹) ^ r) *
        ENNReal.ofReal (|∑ j, f (σ j) x - k * ∑ i, w i * f i x| ^ r) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _),
      ← abs_of_pos (inv_pos.2 hkR), ← abs_mul, abs_of_pos (inv_pos.2 hkR)]
    congr 3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgx, Finset.sum_apply]
    field_simp
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcr : c ^ r = ((k : ℝ)⁻¹) ^ r * (M * (k : ℝ) ^ (max 1 (r / 2))) := by
    rw [hc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hr0.ne', Real.rpow_one, ← Real.rpow_mul hkR.le,
      Real.inv_rpow hkR.le, ← max_div_sub_one_eq hr0]
    have : (k : ℝ) ^ ((max 1 (r / 2) / r - 1) * r) =
        ((k : ℝ) ^ r)⁻¹ * (k : ℝ) ^ (max 1 (r / 2)) := by
      rw [show (max 1 (r / 2) / r - 1) * r = -r + max 1 (r / 2) by field_simp; ring,
        Real.rpow_add hkR, Real.rpow_neg hkR.le]
    rw [this]; ring
  calc ENNReal.ofReal (((k : ℝ)⁻¹) ^ r) *
        ∫⁻ x, ENNReal.ofReal (|∑ j, f (σ j) x - k * ∑ i, w i * f i x| ^ r) ∂Q
      ≤ ENNReal.ofReal (((k : ℝ)⁻¹) ^ r) *
          (ENNReal.ofReal (M * (k : ℝ) ^ (max 1 (r / 2))) * R ^ r) :=
        mul_le_mul_right (hσ.trans (mul_le_mul_right hDR _)) _
    _ = ENNReal.ofReal (c ^ r) * R ^ r := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcr]

/-- **Maurey's lemma in `L_r(Q)`, `r ≥ 1`, uniform form.** If each `fᵢ` is within `R` of
`g = ∑ᵢ wᵢ fᵢ` in `L_r(Q)`, then for every `k ≥ 1` some average of `k` of the `fᵢ` is within
`A_r^{1/r} k^{−1/r₀} R` of `g`. -/
theorem exists_avg_eLpNorm_le {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {r : ℝ} (hr : 1 ≤ r) {R : ℝ≥0∞}
    (hR : ∀ i, eLpNorm (f i - ∑ l, w l • f l) (ENNReal.ofReal r) Q ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ σ : Fin k → ι, eLpNorm ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) (ENNReal.ofReal r) Q ≤
      ENNReal.ofReal (maureyConst r ^ (1 / r) * (k : ℝ) ^ (-hullRateExp r)) * R := by
  refine exists_avg_eLpNorm_le_of_weighted f hf w hw0 hw1 hr ?_ hk
  calc _ ≤ ∑ i, ENNReal.ofReal (w i) * R ^ r :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_right (ENNReal.rpow_le_rpow (hR i) (by linarith)) _
    _ = R ^ r := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1,
          ENNReal.ofReal_one, one_mul]

/-! ### Lemma 2.6.11 for `r ≥ 1` -/

/-- **Lemma 2.6.11, every `r ≥ 1`, covering form (pp. 209–210).** Let `𝓕` be a finite set of `n`
a.e.-measurable functions of `L_r(Q)`-diameter at most `R`. For every `k ≥ 1`, the averages
`k⁻¹ ∑ⱼ fⱼ` of `k` members of `𝓕` (with repetition) form a set of at most
`multichoose n k = (n + k − 1 choose k)` functions such that every member of `conv 𝓕` is within
`A_r^{1/r} k^{−1/r₀} R` of one of them, `1/r₀ = min(1 − 1/r, 1/2)`. This is the book's net
before its last simplification `(n+k−1 choose k) ≤ (e + e n/k)^k` (the book takes the smallest `k`
with `B_r^{1/r} k^{−1/r₀} ≤ ε`). Any measure; the book's `r > 1` is relaxed to `r ≥ 1`. -/
theorem exists_net_convexHull_card_le_multichoose_rpow (𝓕 : Finset (α → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, AEMeasurable f Q) {r : ℝ} (hr : 1 ≤ r) {R : ℝ≥0∞}
    (hR : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) (ENNReal.ofReal r) Q ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : Finset (α → ℝ), N.card ≤ Nat.multichoose 𝓕.card k ∧
      ∀ h ∈ convexHull ℝ (𝓕 : Set (α → ℝ)), ∃ c ∈ N, eLpNorm (h - c) (ENNReal.ofReal r) Q ≤
        ENNReal.ofReal (maureyConst r ^ (1 / r) * (k : ℝ) ^ (-hullRateExp r)) * R := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  let avg : Sym 𝓕 k → α → ℝ := fun m => (k : ℝ)⁻¹ • (m.1.map Subtype.val).sum
  refine ⟨Finset.univ.image avg, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_coe]
  intro h hh
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hh
  have hw1' : ∑ i : 𝓕, w i = 1 := by rw [Finset.sum_coe_sort 𝓕 w]; exact hw1
  have hg : ∑ i : 𝓕, w i • (i : α → ℝ) = ∑ y ∈ 𝓕, w y • y :=
    Finset.sum_coe_sort 𝓕 fun y => w y • y
  have hRi : ∀ i : 𝓕, eLpNorm ((i : α → ℝ) - ∑ l : 𝓕, w l • (l : α → ℝ))
      (ENNReal.ofReal r) Q ≤ R := by
    intro i
    have hrepr : (i : α → ℝ) - ∑ l : 𝓕, w l • (l : α → ℝ) =
        ∑ l : 𝓕, w l • ((i : α → ℝ) - (l : α → ℝ)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1', one_smul]
    rw [hrepr]
    calc eLpNorm (∑ l : 𝓕, w l • ((i : α → ℝ) - (l : α → ℝ))) (ENNReal.ofReal r) Q
        ≤ ∑ l : 𝓕, eLpNorm (w l • ((i : α → ℝ) - (l : α → ℝ))) (ENNReal.ofReal r) Q :=
          eLpNorm_sum_le hp1
      _ ≤ ∑ l : 𝓕, ENNReal.ofReal (w l) * R := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw0 l l.2)]
          exact mul_le_mul_right (hR i i.2 l l.2) _
      _ = R := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun (l : 𝓕) _ => hw0 l l.2, hw1',
            ENNReal.ofReal_one, one_mul]
  obtain ⟨σ, hσ⟩ := exists_avg_eLpNorm_le (fun i : 𝓕 => (i : α → ℝ))
    (fun i => h𝓕 i i.2) (fun i => w i) (fun i => hw0 i i.2) hw1' hr hRi hk
  let m : Sym 𝓕 k := ⟨Finset.univ.val.map σ, by simp⟩
  refine ⟨avg m, Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
  have havg : avg m = (k : ℝ)⁻¹ • ∑ j, ((σ j : 𝓕) : α → ℝ) := by
    simp only [avg, m, Multiset.map_map]
    rfl
  rw [havg, eLpNorm_sub_comm, ← hg]
  exact hσ

end EmpiricalProcess
