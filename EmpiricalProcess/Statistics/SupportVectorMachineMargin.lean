/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachines

/-!
# Support vector machines: the margin bound of Lemma 3.4.29 and Lemma 3.4.30

van der Vaart and Wellner (2023), §3.4.12 "Support Vector Machines", Lemmas 3.4.29 and 3.4.30
(pp. 464–466). The setting is that of `SupportVectorMachines.lean`: inputs in a measurable space
`𝒳` with law `μ`, labels in `{−1, 1}` (encoded by `Bool`) drawn from a Markov kernel `κ`, so that
the joint law is `P = μ ⊗ κ`; `η(x) = κ(x){1}`, the hinge loss `m_θ(x, y) = (1 − yθ(x))⁺` and the
Bayes classifier `θ₀ = 2·1_{η > 1/2} − 1`. Write `d²(θ, θ₀) = P(m_θ − m_θ₀)` for the excess hinge
risk.

## Main results

* `integral_sq_hingeLoss_sub_le_margin`: **Lemma 3.4.29, margin bound** (p. 464). If
  `μ(|η − 1/2| ≤ t) ≤ C t^ϰ` for every `t > 0` and `|θ − θ₀| ≤ B`, then
  `‖m_θ − m_θ₀‖²_{P,2} ≤ 5 B d² + 18 C^{1/(ϰ+1)} (d²)^{ϰ/(ϰ+1)}`.
* `sqrt_integral_sq_hingeLoss_sub_le_margin`: the same in the book's form
  `‖m_θ − m_θ₀‖_{P,2} ≤ √(5B) d + √18 C^{1/(2ϰ+2)} d^{ϰ/(ϰ+1)}`.
* `integral_sq_hingeLoss_sub_le_of_bounded_away`: the case "`η` bounded away from `1/2`"
  (`ϰ = ∞`): `‖m_θ − m_θ₀‖²_{P,2} ≤ (5B + 9/(2c)) d²` if `|1 − 2η| ≥ c > 0`.
* `integral_abs_le_hingeExcess`, `hingeExcess_le_integral_abs`: **Lemma 3.4.29 (i)**.
* `integral_sq_le_sq_hingeLoss_sub`, `integral_sq_hingeLoss_sub_le_sq`: **Lemma 3.4.29 (ii)**.
* `eLpNorm_le_eLpNorm_hingeLoss_sub`, `eLpNorm_left_le_hingeLoss_sub_add`,
  `eLpNorm_left_le_hingeLoss_sub_add_bound`: **Lemma 3.4.30** (p. 464).
* `integral_le_of_margin`: the margin inequality `P H ≤ 2 (M K)^{1/(ϰ+1)} (P H g)^{ϰ/(ϰ+1)}` for
  `0 ≤ H ≤ M` under `μ(g ≤ s) ≤ K s^ϰ` (the step "as in the proof of Lemma 3.4.22", p. 465).

The pointwise inequalities behind these (conditional on `X = x`) are `hingeExcess_nonneg`,
`hingeExcess_le_abs`, `hingeSq_le_margin`, `marginPart_mul_le`, `min_mul_sq_le_hingeSq`,
`hingeSq_le_sq` and `min_mul_abs_le_hingeExcess`.

## Generality and deviations relative to the book

* The book's `≲` are explicit constants (`5`, `18`, `9/(2c)`); the book's
  `‖θ − θ₀‖_∞` is any bound `B` on `|θ − θ₀|`. The margin exponent is called `ϰ` (`kap` in the
  code) because `κ` is the kernel. `C > 0` is required (a margin condition with `C = 0` implies
  the one with any `C > 0`).
* The book proves the margin bound by splitting into three regions of `θ` and using
  `P(m_θ − m_θ₀)² ≤ 2 P|θ − θ₀|²[…]`; here the single pointwise inequality
  `E[(m_θ − m_θ₀)² | X] ≤ 5 |θ − θ₀| E[m_θ − m_θ₀ | X] + 3 H` with
  `H = |θ − θ₀| 1{−2 ≤ θ₀θ ≤ 1}` and `H |1 − 2η| ≤ (3/2) E[m_θ − m_θ₀ | X]` is used.
* Lemma 3.4.29 (i), (ii): the two-sided comparisons are stated with the explicit constants
  `min(η, 1 − η, |1 − 2η|) ≥ c` resp. `min(η, 1 − η) ≥ c` and `1` (the book: `≍`).
* Lemma 3.4.30 is proved with constant `1` (the book: `≲`) and for an arbitrary decomposition
  `θ = b + h`: no linear structure is needed. In fact `‖θ − θ₀‖_{Q,2} ≤ ‖m_θ − m_θ₀‖_{P,2}`
  holds for every `θ` (`eLpNorm_le_eLpNorm_hingeLoss_sub`), so the set `A` in the book's proof
  is not needed; the triangle inequality then gives
  `‖b‖_{Q,2} ≤ ‖m_θ − m_θ₀‖_{P,2} + ‖h‖_{Q,2} + ‖θ₀‖_{Q,2}`, and the book's form with
  `‖h‖_∞ + 1` follows for a probability `μ`.
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Pointwise inequalities (conditionally on `X = x`) -/

section MarginPointwise

/-- The conditional excess hinge risk `E[m_θ − m_θ₀ | X = x]` with `η = P(Y = 1 | X = x)`. -/
noncomputable def hingeExcess (η θ : ℝ) : ℝ := hingeRisk η θ - hingeRisk η (bayesSign η)

/-- The "margin part" `|θ − θ₀| 1{−2 ≤ θ₀θ ≤ 1}`, `θ₀ = bayesSign η`: the part of
`E[(m_θ − m_θ₀)² | X = x]` that is not controlled by `|θ − θ₀|` times the excess hinge risk. -/
noncomputable def marginPart (η θ : ℝ) : ℝ :=
  if -2 ≤ bayesSign η * θ ∧ bayesSign η * θ ≤ 1 then |θ - bayesSign η| else 0

theorem hingeRisk_symm (η θ : ℝ) : hingeRisk η θ = hingeRisk (1 - η) (-θ) := by
  unfold hingeRisk
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem hingeSq_symm (η θ u : ℝ) : hingeSq η θ u = hingeSq (1 - η) (-θ) (-u) := by
  unfold hingeSq
  rw [sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  ring

theorem hingeRisk_of_le_neg_one (η : ℝ) {t : ℝ} (ht : t ≤ -1) : hingeRisk η t = η * (1 - t) := by
  unfold hingeRisk
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_left (by linarith : 1 + t ≤ 0)]
  ring

theorem hingeRisk_of_one_le (η : ℝ) {t : ℝ} (ht : 1 ≤ t) : hingeRisk η t = (1 - η) * (1 + t) := by
  unfold hingeRisk
  rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t)]
  ring

theorem hingeRisk_one (η : ℝ) : hingeRisk η 1 = 2 * (1 - η) := by
  rw [hingeRisk_of_one_le η le_rfl]; ring

theorem hingeSq_one_of_le_neg_one (η : ℝ) {t : ℝ} (ht : t ≤ -1) :
    hingeSq η t 1 = η * (1 - t) ^ 2 + 4 * (1 - η) := by
  unfold hingeSq
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_left (by linarith : 1 + t ≤ 0),
    show max (0 : ℝ) (1 - 1) = 0 by norm_num, show max (0 : ℝ) (1 + 1) = 2 by norm_num]
  ring

theorem hingeSq_one_of_mem (η : ℝ) {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    hingeSq η t 1 = (1 - t) ^ 2 := by
  unfold hingeSq
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t),
    show max (0 : ℝ) (1 - 1) = 0 by norm_num, show max (0 : ℝ) (1 + 1) = 2 by norm_num]
  ring

theorem hingeSq_one_of_one_le (η : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    hingeSq η t 1 = (1 - η) * (t - 1) ^ 2 := by
  unfold hingeSq
  rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t),
    show max (0 : ℝ) (1 - 1) = 0 by norm_num, show max (0 : ℝ) (1 + 1) = 2 by norm_num]
  ring

/-- All pointwise inequalities in the case `η ≥ 1/2`, `θ₀ = 1`. -/
theorem hinge_core {η : ℝ} (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1) (t : ℝ) :
    0 ≤ hingeRisk η t - hingeRisk η 1 ∧
    hingeRisk η t - hingeRisk η 1 ≤ |t - 1| ∧
    hingeSq η t 1 ≤ 5 * |t - 1| * (hingeRisk η t - hingeRisk η 1) +
      3 * (if -2 ≤ t ∧ t ≤ 1 then |t - 1| else 0) ∧
    (if -2 ≤ t ∧ t ≤ 1 then |t - 1| else 0) * (2 * η - 1) ≤
      3 / 2 * (hingeRisk η t - hingeRisk η 1) ∧
    min η (1 - η) * |t - 1| ^ 2 ≤ hingeSq η t 1 ∧
    hingeSq η t 1 ≤ |t - 1| ^ 2 ∧
    min (min η (1 - η)) (2 * η - 1) * |t - 1| ≤ hingeRisk η t - hingeRisk η 1 := by
  rw [hingeRisk_one]
  have hm1 : min (min η (1 - η)) (2 * η - 1) ≤ η :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min η (1 - η)) (2 * η - 1) ≤ 1 - η :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : min (min η (1 - η)) (2 * η - 1) ≤ 2 * η - 1 := min_le_right _ _
  have hn1 : min η (1 - η) ≤ η := min_le_left _ _
  have hn2 : min η (1 - η) ≤ 1 - η := min_le_right _ _
  have hn0 : 0 ≤ min η (1 - η) := le_min (by linarith) (by linarith)
  rcases le_total t (-1) with ht | ht
  · rw [hingeRisk_of_le_neg_one η ht, hingeSq_one_of_le_neg_one η ht,
      abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    have hE0 : 0 ≤ η * (1 - t) - 2 * (1 - η) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ η) (by linarith : 0 ≤ -1 - t)]
    have hS : η * (1 - t) ^ 2 + 4 * (1 - η) ≤ (1 - t) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - η) (by nlinarith : 0 ≤ (1 - t) ^ 2 - 4)]
    have hDE : 0 ≤ -(t - 1) * (η * (1 - t) - 2 * (1 - η)) :=
      mul_nonneg (by linarith) hE0
    refine ⟨hE0, by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - η) (by linarith : 0 ≤ 1 - t)],
      ?_, ?_, ?_, by nlinarith, ?_⟩
    · split_ifs with hH
      · nlinarith
      · push Not at hH
        have ht2 : t < -2 := by
          by_contra h; push Not at h; exact absurd (hH h) (by linarith)
        have hEge : (1 - t) / 2 - 1 ≤ η * (1 - t) - 2 * (1 - η) := by
          nlinarith [mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ 1 - t)]
        have hq : 0 ≤ 2 * (1 - t) ^ 2 - 5 * (1 - t) - 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hEge (by linarith : (0 : ℝ) ≤ -(t - 1)),
          mul_nonneg (by linarith : 0 ≤ η - 1 / 2) (by linarith : (0 : ℝ) ≤ 3 - t)]
    · split_ifs with hH
      · nlinarith [mul_nonneg (by linarith : 0 ≤ η) (by linarith : 0 ≤ -1 - t),
          mul_nonneg (by linarith : 0 ≤ 2 * η - 1) (by linarith : 0 ≤ 3 - (1 - t))]
      · linarith
    · nlinarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg (-(t - 1)))]
    · nlinarith [mul_le_mul_of_nonneg_right hm1 (by linarith : (0 : ℝ) ≤ -1 - t),
        mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 2)]
  rcases le_total t 1 with ht' | ht'
  · rw [hingeRisk_eq_of_abs_le_one η (abs_le.2 ⟨ht, ht'⟩), hingeSq_one_of_mem η ht ht',
      abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    simp only [show (-2 ≤ t ∧ t ≤ 1) = True from eq_true ⟨by linarith, ht'⟩, ite_true]
    have hE : 1 + t * (1 - 2 * η) - 2 * (1 - η) = (1 - t) * (2 * η - 1) := by ring
    rw [hE]
    have hD0 : 0 ≤ 1 - t := by linarith
    refine ⟨mul_nonneg hD0 (by linarith), by nlinarith, ?_, by nlinarith, ?_, by nlinarith, ?_⟩
    · nlinarith [mul_nonneg hD0 (mul_nonneg hD0 (by linarith : 0 ≤ 2 * η - 1))]
    · nlinarith [mul_le_mul_of_nonneg_right (hn1.trans h1) (sq_nonneg (-(t - 1)))]
    · nlinarith [mul_le_mul_of_nonneg_left hm3 hD0]
  · rw [hingeRisk_of_one_le η ht', hingeSq_one_of_one_le η ht',
      abs_of_nonneg (by linarith : 0 ≤ t - 1)]
    have hE : (1 - η) * (1 + t) - 2 * (1 - η) = (1 - η) * (t - 1) := by ring
    rw [hE]
    have hD0 : 0 ≤ t - 1 := by linarith
    have hE0 : 0 ≤ (1 - η) * (t - 1) := mul_nonneg (by linarith) hD0
    refine ⟨hE0, by nlinarith, ?_, ?_, ?_, by nlinarith, ?_⟩
    · split_ifs with hH
      · nlinarith [mul_nonneg hD0 hE0]
      · nlinarith [mul_nonneg hD0 hE0]
    · split_ifs with hH
      · have : t = 1 := le_antisymm hH.2 ht'
        subst this; simp
      · linarith
    · nlinarith [mul_le_mul_of_nonneg_right hn2 (sq_nonneg (t - 1))]
    · nlinarith [mul_le_mul_of_nonneg_left hm2 hD0]

/-- Reduction to the case `η ≥ 1/2`, `θ₀ = 1` by the symmetry `(η, θ) ↦ (1 − η, −θ)`. -/
theorem hinge_reduce {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (t : ℝ) :
    ∃ η' t', 1 / 2 ≤ η' ∧ η' ≤ 1 ∧
      hingeExcess η t = hingeRisk η' t' - hingeRisk η' 1 ∧
      hingeSq η t (bayesSign η) = hingeSq η' t' 1 ∧
      |t - bayesSign η| = |t' - 1| ∧
      marginPart η t = (if -2 ≤ t' ∧ t' ≤ 1 then |t' - 1| else 0) ∧
      |1 - 2 * η| = 2 * η' - 1 ∧ min η (1 - η) = min η' (1 - η') := by
  by_cases hη : 1 / 2 < η
  · have hs : bayesSign η = 1 := by
      unfold bayesSign; split_ifs with h
      · rfl
      · exact absurd hη h
    refine ⟨η, t, hη.le, h1, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hingeExcess, hs]
    · rw [hs]
    · rw [hs]
    · rw [marginPart, hs, one_mul]
    · rw [abs_of_nonpos (by linarith)]; ring
  · push Not at hη
    have hs : bayesSign η = -1 := by
      unfold bayesSign; split_ifs with h
      · exact absurd hη (not_le.2 h)
      · rfl
    refine ⟨1 - η, -t, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hingeExcess, hs, hingeRisk_symm η t, hingeRisk_symm η (-1), neg_neg]
    · rw [hs, hingeSq_symm, neg_neg]
    · rw [hs, ← abs_neg]; congr 1; ring
    · rw [marginPart, hs]
      have : |t - -1| = |-t - 1| := by rw [← abs_neg]; congr 1; ring
      rw [this, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [sub_sub_cancel, min_comm]

variable {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (t : ℝ)
include h0 h1

/-- The conditional excess hinge risk is nonnegative (Lemma 3.4.29, p. 464). -/
theorem hingeExcess_nonneg : 0 ≤ hingeExcess η t := by
  obtain ⟨η', t', a, b, hE, -, -, -, -, -⟩ := hinge_reduce h0 h1 t
  rw [hE]; exact (hinge_core a b t').1

/-- `θ ↦ m_θ` is `1`-Lipschitz: `E[m_θ − m_θ₀ | X] ≤ |θ − θ₀|` (p. 467). -/
theorem hingeExcess_le_abs : hingeExcess η t ≤ |t - bayesSign η| := by
  obtain ⟨η', t', a, b, hE, -, hD, -, -, -⟩ := hinge_reduce h0 h1 t
  rw [hE, hD]; exact (hinge_core a b t').2.1

/-- The pointwise form of the margin bound: `E[(m_θ − m_θ₀)² | X] ≤
5 |θ − θ₀| E[m_θ − m_θ₀ | X] + 3 H`, `H = marginPart η θ`. -/
theorem hingeSq_le_margin : hingeSq η t (bayesSign η) ≤
    5 * |t - bayesSign η| * hingeExcess η t + 3 * marginPart η t := by
  obtain ⟨η', t', a, b, hE, hS, hD, hH, -, -⟩ := hinge_reduce h0 h1 t
  rw [hE, hS, hD, hH]; exact (hinge_core a b t').2.2.1

/-- `H |1 − 2η| ≤ (3/2) E[m_θ − m_θ₀ | X]`. -/
theorem marginPart_mul_le : marginPart η t * |1 - 2 * η| ≤ 3 / 2 * hingeExcess η t := by
  obtain ⟨η', t', a, b, hE, -, -, hH, hg, -⟩ := hinge_reduce h0 h1 t
  rw [hE, hH, hg]; exact (hinge_core a b t').2.2.2.1

/-- Lemma 3.4.29 (ii), pointwise: `min(η, 1 − η) |θ − θ₀|² ≤ E[(m_θ − m_θ₀)² | X]`. -/
theorem min_mul_sq_le_hingeSq :
    min η (1 - η) * |t - bayesSign η| ^ 2 ≤ hingeSq η t (bayesSign η) := by
  obtain ⟨η', t', a, b, -, hS, hD, -, -, hm⟩ := hinge_reduce h0 h1 t
  rw [hS, hD, hm]; exact (hinge_core a b t').2.2.2.2.1

/-- Lemma 3.4.29 (ii), pointwise: `E[(m_θ − m_θ₀)² | X] ≤ |θ − θ₀|²`. -/
theorem hingeSq_le_sq : hingeSq η t (bayesSign η) ≤ |t - bayesSign η| ^ 2 := by
  obtain ⟨η', t', a, b, -, hS, hD, -, -, -⟩ := hinge_reduce h0 h1 t
  rw [hS, hD]; exact (hinge_core a b t').2.2.2.2.2.1

/-- Lemma 3.4.29 (i), pointwise:
`min(η, 1 − η, |1 − 2η|) |θ − θ₀| ≤ E[m_θ − m_θ₀ | X]`. -/
theorem min_mul_abs_le_hingeExcess :
    min (min η (1 - η)) |1 - 2 * η| * |t - bayesSign η| ≤ hingeExcess η t := by
  obtain ⟨η', t', a, b, hE, -, hD, -, hg, hm⟩ := hinge_reduce h0 h1 t
  rw [hE, hD, hg, hm]; exact (hinge_core a b t').2.2.2.2.2.2

omit h0 h1 in
theorem marginPart_nonneg : 0 ≤ marginPart η t := by
  unfold marginPart; split_ifs <;> simp

omit h0 h1 in
theorem marginPart_le_three : marginPart η t ≤ 3 := by
  unfold marginPart
  split_ifs with h
  · have hs := abs_bayesSign η
    rcases abs_eq (zero_le_one) |>.1 hs with hs1 | hs1 <;> rw [hs1] at h ⊢
    · rw [one_mul] at h; rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · norm_num

end MarginPointwise

/-! ### The margin inequality and a real optimization -/

section MarginInequality

theorem one_div_add_div_self {kap : ℝ} (hk : 0 < kap) : 1 / (kap + 1) + kap / (kap + 1) = 1 := by
  rw [← add_div, add_comm 1 kap, div_self (by linarith)]

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
          mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    _ = _ := Real.sqrt_sq (by positivity)

/-- If `X ≤ A/s + B s^ϰ` for every `s > 0` (`A, B ≥ 0`, `ϰ > 0`), then
`X ≤ 2 B^{1/(ϰ+1)} A^{ϰ/(ϰ+1)}` (optimization over `s`). -/
theorem le_of_forall_le_div_add_rpow {X A B kap : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : 0 < kap)
    (h : ∀ s, 0 < s → X ≤ A / s + B * s ^ kap) :
    X ≤ 2 * B ^ (1 / (kap + 1)) * A ^ (kap / (kap + 1)) := by
  have hk1 : 0 < kap + 1 := by linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    rw [Real.zero_rpow (by positivity), mul_zero]
    by_contra hX; push Not at hX
    rcases hB.eq_or_lt with hB0 | hBpos
    · have := h 1 one_pos; rw [← hB0] at this; simp at this; linarith
    · set s := (X / (2 * B)) ^ (1 / kap) with hs_def
      have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
      have hsk : s ^ kap = X / (2 * B) := by
        rw [hs_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk.ne', Real.rpow_one]
      have := h s hs
      rw [zero_div, zero_add, hsk] at this
      have : B * (X / (2 * B)) = X / 2 := by field_simp
      linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    rw [Real.zero_rpow (by positivity), mul_zero, zero_mul]
    by_contra hX; push Not at hX
    have := h (2 * A / X) (by positivity)
    rw [zero_mul, add_zero] at this
    have : A / (2 * A / X) = X / 2 := by field_simp
    linarith
  set s := (A / B) ^ (1 / (kap + 1)) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hsk1 : s ^ (kap + 1) = A / B := by
    rw [hs_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk1.ne', Real.rpow_one]
  have hsk : s ^ kap * s = A / B := by
    rw [← hsk1, Real.rpow_add hs, Real.rpow_one]
  have hAs : A / s = B * s ^ kap := by
    rw [div_eq_iff hs.ne']
    calc A = B * (s ^ kap * s) := by rw [hsk]; field_simp
      _ = B * s ^ kap * s := by ring
  have hBs : B * s ^ kap = B ^ (1 / (kap + 1)) * A ^ (kap / (kap + 1)) := by
    rw [hs_def, ← Real.rpow_mul (by positivity), Real.div_rpow hApos.le hBpos.le]
    have e1 : 1 / (kap + 1) * kap = kap / (kap + 1) := by field_simp
    rw [e1]
    have e2 : B ^ (1 / (kap + 1)) * B ^ (kap / (kap + 1)) = B := by
      rw [← Real.rpow_add hBpos]
      have : 1 / (kap + 1) + kap / (kap + 1) = 1 := one_div_add_div_self hk
      rw [this, Real.rpow_one]
    have hBk : 0 < B ^ (kap / (kap + 1)) := Real.rpow_pos_of_pos hBpos _
    calc B * (A ^ (kap / (kap + 1)) / B ^ (kap / (kap + 1)))
        = B ^ (1 / (kap + 1)) * B ^ (kap / (kap + 1)) *
          (A ^ (kap / (kap + 1)) / B ^ (kap / (kap + 1))) := by rw [e2]
      _ = _ := by field_simp
  have := h s hs
  rw [hAs, hBs] at this
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- **The margin inequality** (the step "as in the proof of Lemma 3.4.22" in the proof of
Lemma 3.4.29, p. 465): if `0 ≤ H ≤ M`, `g ≥ 0` and `μ(g ≤ s) ≤ K s^ϰ` for every `s > 0`, then
`∫ H dμ ≤ 2 (M K)^{1/(ϰ+1)} (∫ H g dμ)^{ϰ/(ϰ+1)}`. -/
theorem integral_le_of_margin (μ : Measure X) [IsFiniteMeasure μ] {H g : X → ℝ}
    (hH : Measurable H) (hg : Measurable g) (hH0 : ∀ x, 0 ≤ H x) {M : ℝ} (hM : 0 ≤ M)
    (hHM : ∀ x, H x ≤ M) (hg0 : ∀ x, 0 ≤ g x) (hHg : Integrable (fun x => H x * g x) μ)
    {K kap : ℝ} (hK : 0 ≤ K) (hk : 0 < kap)
    (hm : ∀ s, 0 < s → μ.real {x | g x ≤ s} ≤ K * s ^ kap) :
    ∫ x, H x ∂μ ≤ 2 * (M * K) ^ (1 / (kap + 1)) * (∫ x, H x * g x ∂μ) ^ (kap / (kap + 1)) := by
  refine le_of_forall_le_div_add_rpow (integral_nonneg fun x => mul_nonneg (hH0 x) (hg0 x))
    (mul_nonneg hM hK) hk fun s hs => ?_
  have hS : MeasurableSet {x | g x ≤ s} := measurableSet_le hg measurable_const
  have hHi : Integrable H μ := (integrable_const M).mono' hH.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hH0 x)]; exact hHM x)
  have hpt : ∀ x, H x ≤ H x * g x / s + M * {x | g x ≤ s}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : g x ≤ s
    · rw [indicator_of_mem (show x ∈ {x | g x ≤ s} from hx), mul_one]
      have : 0 ≤ H x * g x / s := div_nonneg (mul_nonneg (hH0 x) (hg0 x)) hs.le
      linarith [hHM x]
    · rw [indicator_of_notMem (show x ∉ {x | g x ≤ s} from hx), mul_zero, add_zero, le_div_iff₀ hs]
      push Not at hx
      exact mul_le_mul_of_nonneg_left hx.le (hH0 x)
  have hint2 : Integrable (fun x => M * {x | g x ≤ s}.indicator (fun _ => (1 : ℝ)) x) μ :=
    ((integrable_const (1 : ℝ)).indicator hS).const_mul M
  calc ∫ x, H x ∂μ ≤ ∫ x, (H x * g x / s + M * {x | g x ≤ s}.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
        integral_mono hHi ((hHg.div_const s).add hint2) hpt
    _ = (∫ x, H x * g x ∂μ) / s + M * μ.real {x | g x ≤ s} := by
        rw [integral_add (hHg.div_const s) hint2, integral_div, integral_const_mul,
          integral_indicator_const _ hS, smul_eq_mul, mul_one]
    _ ≤ (∫ x, H x * g x ∂μ) / s + M * K * s ^ kap := by
        have := mul_le_mul_of_nonneg_left (hm s hs) hM
        linarith

end MarginInequality

/-! ### Lemma 3.4.29 integrated: the margin bound -/

section Integrated

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
theorem abs_hingeLoss_sub_le (θ θ' : 𝒳 → ℝ) (x : 𝒳) (y : Bool) :
    |hingeLoss θ (x, y) - hingeLoss θ' (x, y)| ≤ |θ x - θ' x| := by
  unfold hingeLoss
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have : 1 - sgnB y * θ x - (1 - sgnB y * θ' x) = -(sgnB y * (θ x - θ' x)) := by ring
  rw [this, abs_neg, abs_mul]
  cases y <;> simp [sgnB]

theorem measurable_hingeExcess_comp (κ : Kernel 𝒳 Bool) {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Measurable fun x => hingeExcess (condProb κ x) (θ x) := by
  have hη := measurable_condProb κ
  have hR : ∀ {f : 𝒳 → ℝ}, Measurable f → Measurable fun x => hingeRisk (condProb κ x) (f x) :=
    fun {f} hf => (hη.mul (measurable_const.max (measurable_const.sub hf))).add
      ((measurable_const.sub hη).mul (measurable_const.max (measurable_const.add hf)))
  exact (hR hθ).sub (hR (measurable_bayesRule κ))

theorem measurable_marginPart_comp (κ : Kernel 𝒳 Bool) {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Measurable fun x => marginPart (condProb κ x) (θ x) := by
  have hb := measurable_bayesRule κ
  have hp : Measurable fun x => bayesRule κ x * θ x := hb.mul hθ
  exact Measurable.ite ((measurableSet_le measurable_const hp).inter
    (measurableSet_le hp measurable_const)) (continuous_abs.measurable.comp (hθ.sub hb))
    measurable_const

theorem measurable_hingeSq_comp (κ : Kernel 𝒳 Bool) {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Measurable fun x => hingeSq (condProb κ x) (θ x) (bayesRule κ x) := by
  have hη := measurable_condProb κ
  have hb := measurable_bayesRule κ
  unfold hingeSq
  exact (hη.mul (((measurable_const.max (measurable_const.sub hθ)).sub
    (measurable_const.max (measurable_const.sub hb))).pow_const 2)).add
    ((measurable_const.sub hη).mul (((measurable_const.max (measurable_const.add hθ)).sub
    (measurable_const.max (measurable_const.add hb))).pow_const 2))

/-- The excess hinge risk is the integral of the conditional excess risk:
`P(m_θ − m_θ₀) = ∫ E[m_θ − m_θ₀ | X = x] dμ(x)`. -/
theorem integral_hingeLoss_sub_eq (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) =
      ∫ x, hingeExcess (condProb κ x) (θ x) ∂μ := by
  rw [integral_hingeLoss μ κ hθ hθi,
    integral_hingeLoss μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ),
    ← integral_sub (integrable_hingeRisk μ κ hθ hθi)
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))]
  rfl

/-- The second moment of `m_θ − m_θ₀` is the integral of the conditional second moment, for
`θ − θ₀ ∈ L₂(μ)`. -/
theorem integral_sq_hingeLoss_sub_eq (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hD : Integrable (fun x => (θ x - bayesRule κ x) ^ 2) μ) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) =
      ∫ x, hingeSq (condProb κ x) (θ x) (bayesRule κ x) ∂μ := by
  have hm : Measurable fun z => (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 :=
    ((measurable_hingeLoss hθ).sub (measurable_hingeLoss (measurable_bayesRule κ))).pow_const 2
  rw [integral_compProd_bool μ κ (integrable_compProd_of_le μ κ hm hD fun x y => ?_)]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hingeSq, hingeLoss, sgnB, ite_true, Bool.false_eq_true, ite_false, one_mul,
      neg_one_mul, sub_neg_eq_add]
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (θ x - bayesRule κ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_hingeLoss_sub_le θ (bayesRule κ) x y) 2

theorem integrable_of_abs_sub_bayesRule_le (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ}
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) : Integrable θ μ :=
  (integrable_const (B + 1)).mono' hθ.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    have h1 : |bayesRule κ x| = 1 := abs_bayesSign _
    have := abs_sub_abs_le_abs_sub (θ x) (bayesRule κ x)
    linarith [hB x])

theorem integrable_sq_of_abs_sub_bayesRule_le (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ}
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) :
    Integrable (fun x => (θ x - bayesRule κ x) ^ 2) μ :=
  (integrable_const (B ^ 2)).mono'
    ((hθ.sub (measurable_bayesRule κ)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)

/-- The two integrated ingredients of the margin bound: with `H = marginPart η θ`,
`‖m_θ − m_θ₀‖²_{P,2} ≤ 5 B d² + 3 P H` and `P[H |1 − 2η|] ≤ (3/2) d²`. -/
theorem integral_sq_hingeLoss_sub_le_marginPart (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ}
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
      5 * B * (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) +
        3 * ∫ x, marginPart (condProb κ x) (θ x) ∂μ ∧
    ∫ x, marginPart (condProb κ x) (θ x) * |1 - 2 * condProb κ x| ∂μ ≤
      3 / 2 * (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) := by
  have hθi := integrable_of_abs_sub_bayesRule_le μ κ hθ hB
  have hE : Integrable (fun x => hingeExcess (condProb κ x) (θ x)) μ :=
    integrable_hingeRisk μ κ hθ hθi |>.sub
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))
  have hHm := measurable_marginPart_comp κ hθ
  have hHi : Integrable (fun x => marginPart (condProb κ x) (θ x)) μ :=
    (integrable_const (3 : ℝ)).mono' hHm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (marginPart_nonneg _)]
      exact marginPart_le_three _)
  rw [integral_hingeLoss_sub_eq μ κ hθ hθi,
    integral_sq_hingeLoss_sub_eq μ κ hθ (integrable_sq_of_abs_sub_bayesRule_le μ κ hθ hB)]
  constructor
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hE.const_mul _)
      (hHi.const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((hE.const_mul _).add
      (hHi.const_mul _)) (ae_of_all _ fun x => ?_)
    · obtain ⟨a, b⟩ := condProb_mem κ x
      have := min_mul_sq_le_hingeSq a b (θ x)
      have hm0 : 0 ≤ min (condProb κ x) (1 - condProb κ x) := le_min a (by linarith)
      exact le_trans (mul_nonneg hm0 (sq_nonneg _)) this
    · obtain ⟨a, b⟩ := condProb_mem κ x
      have h := hingeSq_le_margin a b (θ x)
      have hx0 := hingeExcess_nonneg a b (θ x)
      have hBx : |θ x - bayesSign (condProb κ x)| ≤ B := hB x
      change hingeSq _ _ (bayesSign _) ≤ 5 * B * hingeExcess _ _ + 3 * marginPart _ _
      have : 5 * |θ x - bayesSign (condProb κ x)| * hingeExcess (condProb κ x) (θ x) ≤
          5 * B * hingeExcess (condProb κ x) (θ x) :=
        mul_le_mul_of_nonneg_right (by linarith) hx0
      linarith
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hE.const_mul _)
      (ae_of_all _ fun x => ?_)
    · exact mul_nonneg (marginPart_nonneg _) (abs_nonneg _)
    · obtain ⟨a, b⟩ := condProb_mem κ x
      exact marginPart_mul_le a b (θ x)

/-- **Lemma 3.4.29, margin bound** (p. 464), squared form with explicit constants. Under the
margin condition `μ(|η − 1/2| ≤ t) ≤ C t^ϰ` (`t > 0`), for measurable `θ` with
`|θ − θ₀| ≤ B`,
`‖m_θ − m_θ₀‖²_{P,2} ≤ 5 B d²(θ, θ₀) + 18 C^{1/(ϰ+1)} (d²(θ, θ₀))^{ϰ/(ϰ+1)}`, where
`d²(θ, θ₀) = P m_θ − P m_θ₀`. The book's `‖θ − θ₀‖_∞` is `B`; `ϰ` is `kap`. -/
theorem integral_sq_hingeLoss_sub_le_margin (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ}
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) {C kap : ℝ} (hC : 0 < C) (hk : 0 < kap)
    (hmargin : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| ≤ t} ≤ C * t ^ kap) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
      5 * B * (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) +
        18 * C ^ (1 / (kap + 1)) *
          (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) ^
            (kap / (kap + 1)) := by
  set d2 := ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)
    with hd2
  obtain ⟨h1, h2⟩ := integral_sq_hingeLoss_sub_le_marginPart μ κ hθ hB
  rw [← hd2] at h1 h2
  have hθi := integrable_of_abs_sub_bayesRule_le μ κ hθ hB
  have hd0 : 0 ≤ d2 := by
    rw [hd2, integral_hingeLoss_sub_eq μ κ hθ hθi]
    exact integral_nonneg fun x => hingeExcess_nonneg (condProb_mem κ x).1
      (condProb_mem κ x).2 _
  have hg : Measurable fun x => |1 - 2 * condProb κ x| :=
    continuous_abs.measurable.comp
      (measurable_const.sub (measurable_const.mul (measurable_condProb κ)))
  have hHm := measurable_marginPart_comp κ hθ
  have hHg : Integrable (fun x => marginPart (condProb κ x) (θ x) * |1 - 2 * condProb κ x|) μ :=
    (integrable_const (3 : ℝ)).mono' (hHm.mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
      obtain ⟨a, b⟩ := condProb_mem κ x
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (marginPart_nonneg _)]
      have : |1 - 2 * condProb κ x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [marginPart_le_three (η := condProb κ x) (θ x),
        marginPart_nonneg (η := condProb κ x) (θ x),
        abs_nonneg (1 - 2 * condProb κ x)])
  have hm : ∀ s, 0 < s → μ.real {x | |1 - 2 * condProb κ x| ≤ s} ≤ C * s ^ kap := by
    intro s hs
    refine le_trans (measureReal_mono fun x (hx : |1 - 2 * condProb κ x| ≤ s) => ?_)
      (hmargin s hs)
    show |condProb κ x - 1 / 2| ≤ s
    have : |condProb κ x - 1 / 2| = |1 - 2 * condProb κ x| / 2 := by
      rw [show 1 - 2 * condProb κ x = -(2 * (condProb κ x - 1 / 2)) by ring, abs_neg, abs_mul,
        abs_two]; ring
    rw [this]; linarith [abs_nonneg (1 - 2 * condProb κ x)]
  have hH := integral_le_of_margin μ hHm hg (fun x => marginPart_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 3)
    (fun x => marginPart_le_three _) (fun x => abs_nonneg _) hHg hC.le hk hm
  set A := ∫ x, marginPart (condProb κ x) (θ x) * |1 - 2 * condProb κ x| ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => mul_nonneg (marginPart_nonneg _) (abs_nonneg _)
  have ha : 0 ≤ 1 / (kap + 1) := by positivity
  have hb : 0 ≤ kap / (kap + 1) := by positivity
  have hAb : A ^ (kap / (kap + 1)) ≤ (3 * d2) ^ (kap / (kap + 1)) :=
    Real.rpow_le_rpow hA0 (by linarith) hb
  have h3 : (3 * C) ^ (1 / (kap + 1)) * (3 * d2) ^ (kap / (kap + 1)) =
      3 * (C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) := by
    rw [Real.mul_rpow (by norm_num) hC.le, Real.mul_rpow (by norm_num) hd0]
    have : (3 : ℝ) ^ (1 / (kap + 1)) * (3 : ℝ) ^ (kap / (kap + 1)) = 3 := by
      rw [← Real.rpow_add (by norm_num)]
      have : 1 / (kap + 1) + kap / (kap + 1) = 1 := one_div_add_div_self hk
      rw [this, Real.rpow_one]
    calc (3 : ℝ) ^ (1 / (kap + 1)) * C ^ (1 / (kap + 1)) *
          ((3 : ℝ) ^ (kap / (kap + 1)) * d2 ^ (kap / (kap + 1)))
        = ((3 : ℝ) ^ (1 / (kap + 1)) * (3 : ℝ) ^ (kap / (kap + 1))) *
          (C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) := by ring
      _ = _ := by rw [this]
  have hpos : 0 ≤ (3 * C) ^ (1 / (kap + 1)) := Real.rpow_nonneg (by positivity) _
  have : ∫ x, marginPart (condProb κ x) (θ x) ∂μ ≤
      6 * (C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) := by
    calc _ ≤ 2 * (3 * C) ^ (1 / (kap + 1)) * A ^ (kap / (kap + 1)) := hH
      _ ≤ 2 * (3 * C) ^ (1 / (kap + 1)) * (3 * d2) ^ (kap / (kap + 1)) := by gcongr
      _ = 6 * (C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) := by rw [mul_assoc, h3]; ring
  linarith

/-- **Lemma 3.4.29, margin bound** (p. 464) in the book's form:
`‖m_θ − m_θ₀‖_{P,2} ≤ √(5B) d(θ, θ₀) + √18 C^{1/(2ϰ+2)} d(θ, θ₀)^{ϰ/(ϰ+1)}`, with
`d(θ, θ₀) = (P m_θ − P m_θ₀)^{1/2}`. -/
theorem sqrt_integral_sq_hingeLoss_sub_le_margin (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) {C kap : ℝ} (hC : 0 < C) (hk : 0 < kap)
    (hmargin : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| ≤ t} ≤ C * t ^ kap) :
    Real.sqrt (∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ)) ≤
      Real.sqrt (5 * B) *
          Real.sqrt (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) +
        Real.sqrt 18 * C ^ (1 / (2 * kap + 2)) *
          Real.sqrt (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) -
            ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) ^ (kap / (kap + 1)) := by
  have h := integral_sq_hingeLoss_sub_le_margin μ κ hθ hB hC hk hmargin
  set d2 := ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)
  have hθi := integrable_of_abs_sub_bayesRule_le μ κ hθ hB
  have hd0 : 0 ≤ d2 := by
    show 0 ≤ ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)
    rw [integral_hingeLoss_sub_eq μ κ hθ hθi]
    exact integral_nonneg fun x => hingeExcess_nonneg (condProb_mem κ x).1
      (condProb_mem κ x).2 _
  have hB0' : 0 ≤ 5 * B := by linarith
  have ha : (0 : ℝ) ≤ C ^ (1 / (kap + 1)) := Real.rpow_nonneg hC.le _
  have hb : (0 : ℝ) ≤ d2 ^ (kap / (kap + 1)) := Real.rpow_nonneg hd0 _
  have e1 : Real.sqrt (C ^ (1 / (kap + 1))) = C ^ (1 / (2 * kap + 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hC.le]
    congr 1; field_simp
  have e2 : Real.sqrt (d2 ^ (kap / (kap + 1))) = Real.sqrt d2 ^ (kap / (kap + 1)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd0, ← Real.rpow_mul hd0,
      mul_comm]
  calc Real.sqrt (∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ))
      ≤ Real.sqrt (5 * B * d2 + 18 * C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) :=
        Real.sqrt_le_sqrt h
    _ ≤ Real.sqrt (5 * B * d2) + Real.sqrt (18 * C ^ (1 / (kap + 1)) * d2 ^ (kap / (kap + 1))) :=
        sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
    _ = _ := by
        rw [Real.sqrt_mul hB0', Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 18 * C ^ (1 / (kap + 1))),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 18), e1, e2]

/-- **Lemma 3.4.29, the case `ϰ = ∞`** (p. 464): if `η` is bounded away from `1/2`, in the form
`|1 − 2η| ≥ c > 0`, then `‖m_θ − m_θ₀‖²_{P,2} ≤ (5B + 9/(2c)) d²(θ, θ₀)` for measurable `θ`
with `|θ − θ₀| ≤ B`. -/
theorem integral_sq_hingeLoss_sub_le_of_bounded_away (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) {B : ℝ}
    (hB : ∀ x, |θ x - bayesRule κ x| ≤ B) {c : ℝ} (hc : 0 < c)
    (hη : ∀ x, c ≤ |1 - 2 * condProb κ x|) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
      (5 * B + 9 / (2 * c)) *
        (∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)) := by
  obtain ⟨h1, h2⟩ := integral_sq_hingeLoss_sub_le_marginPart μ κ hθ hB
  set d2 := ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)
  have hHm := measurable_marginPart_comp κ hθ
  have hg : Measurable fun x => |1 - 2 * condProb κ x| :=
    continuous_abs.measurable.comp
      (measurable_const.sub (measurable_const.mul (measurable_condProb κ)))
  have hHi : Integrable (fun x => marginPart (condProb κ x) (θ x)) μ :=
    (integrable_const (3 : ℝ)).mono' hHm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (marginPart_nonneg _)]
      exact marginPart_le_three _)
  have hHg : Integrable (fun x => marginPart (condProb κ x) (θ x) * |1 - 2 * condProb κ x|) μ :=
    (integrable_const (3 : ℝ)).mono' (hHm.mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
      obtain ⟨a, b⟩ := condProb_mem κ x
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (marginPart_nonneg _)]
      have : |1 - 2 * condProb κ x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [marginPart_le_three (η := condProb κ x) (θ x),
        marginPart_nonneg (η := condProb κ x) (θ x), abs_nonneg (1 - 2 * condProb κ x)])
  have hH : ∫ x, marginPart (condProb κ x) (θ x) ∂μ ≤
      (∫ x, marginPart (condProb κ x) (θ x) * |1 - 2 * condProb κ x| ∂μ) / c := by
    rw [← integral_div]
    refine integral_mono hHi (hHg.div_const c) fun x => ?_
    rw [le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (hη x) (marginPart_nonneg _)
  have : 3 * ∫ x, marginPart (condProb κ x) (θ x) ∂μ ≤ 9 / (2 * c) * d2 := by
    calc 3 * ∫ x, marginPart (condProb κ x) (θ x) ∂μ
        ≤ 3 * ((3 / 2 * d2) / c) := by
          gcongr
          exact hH.trans (div_le_div_of_nonneg_right h2 hc.le)
      _ = 9 / (2 * c) * d2 := by field_simp; ring
  linarith

/-- **Lemma 3.4.29 (i)**, lower bound (p. 464): if `min(η, 1 − η, |1 − 2η|) ≥ c` then
`c ‖θ − θ₀‖_{μ,1} ≤ P(m_θ − m_θ₀)`. -/
theorem integral_abs_le_hingeExcess (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) {c : ℝ}
    (hc : ∀ x, c ≤ min (min (condProb κ x) (1 - condProb κ x)) |1 - 2 * condProb κ x|) :
    c * ∫ x, |θ x - bayesRule κ x| ∂μ ≤
      ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_hingeLoss_sub_eq μ κ hθ hθi, ← integral_const_mul]
  have hE : Integrable (fun x => hingeExcess (condProb κ x) (θ x)) μ :=
    integrable_hingeRisk μ κ hθ hθi |>.sub
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))
  refine integral_mono ((hθi.sub (integrable_bayesRule μ κ)).abs.const_mul c) hE fun x => ?_
  obtain ⟨a, b⟩ := condProb_mem κ x
  exact (mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)).trans
    (min_mul_abs_le_hingeExcess a b (θ x))

/-- **Lemma 3.4.29 (i)**, upper bound (`θ ↦ m_θ` is `1`-Lipschitz, p. 467):
`P(m_θ − m_θ₀) ≤ ‖θ − θ₀‖_{μ,1}`. -/
theorem hingeExcess_le_integral_abs (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤
      ∫ x, |θ x - bayesRule κ x| ∂μ := by
  rw [integral_hingeLoss_sub_eq μ κ hθ hθi]
  have hE : Integrable (fun x => hingeExcess (condProb κ x) (θ x)) μ :=
    integrable_hingeRisk μ κ hθ hθi |>.sub
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))
  refine integral_mono hE (hθi.sub (integrable_bayesRule μ κ)).abs fun x => ?_
  obtain ⟨a, b⟩ := condProb_mem κ x
  exact hingeExcess_le_abs a b (θ x)

theorem integrable_hingeSq_comp (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hD : Integrable (fun x => (θ x - bayesRule κ x) ^ 2) μ) :
    Integrable (fun x => hingeSq (condProb κ x) (θ x) (bayesRule κ x)) μ :=
  hD.mono' (measurable_hingeSq_comp κ hθ).aestronglyMeasurable (ae_of_all _ fun x => by
    obtain ⟨a, b⟩ := condProb_mem κ x
    have h1 := hingeSq_le_sq a b (θ x)
    have h0 := le_trans (mul_nonneg (le_min a (by linarith)) (sq_nonneg _))
      (min_mul_sq_le_hingeSq a b (θ x))
    rw [sq_abs] at h1
    rw [Real.norm_eq_abs]
    change |hingeSq _ _ (bayesSign _)| ≤ (θ x - bayesSign (condProb κ x)) ^ 2
    rw [abs_of_nonneg h0]
    exact h1)

/-- **Lemma 3.4.29 (ii)**, lower bound (p. 464): if `min(η, 1 − η) ≥ c` then
`c ‖θ − θ₀‖²_{μ,2} ≤ ‖m_θ − m_θ₀‖²_{P,2}`, for `θ − θ₀ ∈ L₂(μ)`. -/
theorem integral_sq_le_sq_hingeLoss_sub (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hD : Integrable (fun x => (θ x - bayesRule κ x) ^ 2) μ) {c : ℝ}
    (hc : ∀ x, c ≤ min (condProb κ x) (1 - condProb κ x)) :
    c * ∫ x, (θ x - bayesRule κ x) ^ 2 ∂μ ≤
      ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) := by
  rw [integral_sq_hingeLoss_sub_eq μ κ hθ hD, ← integral_const_mul]
  refine integral_mono (hD.const_mul c) (integrable_hingeSq_comp μ κ hθ hD) fun x => ?_
  obtain ⟨a, b⟩ := condProb_mem κ x
  have := min_mul_sq_le_hingeSq a b (θ x)
  rw [sq_abs] at this
  exact (mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)).trans this

/-- **Lemma 3.4.29 (ii)**, upper bound (p. 464): `‖m_θ − m_θ₀‖²_{P,2} ≤ ‖θ − θ₀‖²_{μ,2}`. -/
theorem integral_sq_hingeLoss_sub_le_sq (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hD : Integrable (fun x => (θ x - bayesRule κ x) ^ 2) μ) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
      ∫ x, (θ x - bayesRule κ x) ^ 2 ∂μ := by
  rw [integral_sq_hingeLoss_sub_eq μ κ hθ hD]
  refine integral_mono (integrable_hingeSq_comp μ κ hθ hD) hD fun x => ?_
  obtain ⟨a, b⟩ := condProb_mem κ x
  have := hingeSq_le_sq a b (θ x)
  rwa [sq_abs] at this

/-! ### Lemma 3.4.30 -/

/-- The measure `dQ = (η ∧ (1 − η)) dμ` of Lemma 3.4.30. -/
noncomputable def marginWeightMeasure (μ : Measure 𝒳) (κ : Kernel 𝒳 Bool) : Measure 𝒳 :=
  μ.withDensity fun x => ENNReal.ofReal (min (condProb κ x) (1 - condProb κ x))

theorem measurable_marginWeight (κ : Kernel 𝒳 Bool) :
    Measurable fun x => ENNReal.ofReal (min (condProb κ x) (1 - condProb κ x)) :=
  ENNReal.measurable_ofReal.comp ((measurable_condProb κ).min
    (measurable_const.sub (measurable_condProb κ)))

omit [MeasurableSpace 𝒳] in
theorem enorm_rpow_two_eq (r : ℝ) : ‖r‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (r ^ 2) := by
  rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg r) (by norm_num), Real.rpow_two, sq_abs]

/-- The second moment of `m_θ − m_θ₀` as a lower integral of the conditional second moment
(no integrability needed). -/
theorem lintegral_sq_hingeLoss_sub_eq (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    ∫⁻ z, ENNReal.ofReal ((hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2) ∂(μ ⊗ₘ κ) =
      ∫⁻ x, ENNReal.ofReal (hingeSq (condProb κ x) (θ x) (bayesRule κ x)) ∂μ := by
  have hm : Measurable fun z =>
      ENNReal.ofReal ((hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_hingeLoss hθ).sub (measurable_hingeLoss (measurable_bayesRule κ))).pow_const 2)
  rw [Measure.lintegral_compProd hm]
  refine lintegral_congr fun x => ?_
  rw [lintegral_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  obtain ⟨a, b⟩ := condProb_mem κ x
  have ht : κ x {true} = ENNReal.ofReal (condProb κ x) := by
    rw [condProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hf : κ x {false} = ENNReal.ofReal (1 - condProb κ x) := by
    rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      prob_compl_eq_one_sub (measurableSet_singleton true), ht, ENNReal.ofReal_sub _ a,
      ENNReal.ofReal_one]
  rw [ht, hf, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg _) (by linarith))]
  congr 1
  simp only [hingeSq, hingeLoss, sgnB, ite_true, Bool.false_eq_true, ite_false, one_mul,
    neg_one_mul, sub_neg_eq_add]
  ring

/-- **The key inequality of Lemma 3.4.30** (p. 465), for every measurable `θ`:
`‖θ − θ₀‖_{Q,2} ≤ ‖m_θ − m_θ₀‖_{P,2}`, `dQ = (η ∧ (1 − η)) dμ`. (The book proves this on the
set `Aᶜ = {|b| > ‖h‖_∞ + 1}` only; it holds everywhere.) -/
theorem eLpNorm_le_eLpNorm_hingeLoss_sub (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    eLpNorm (fun x => θ x - bayesRule κ x) 2 (marginWeightMeasure μ κ) ≤
      eLpNorm (fun z => hingeLoss θ z - hingeLoss (bayesRule κ) z) 2 (μ ⊗ₘ κ) := by
  have hD : Measurable fun x => θ x - bayesRule κ x := hθ.sub (measurable_bayesRule κ)
  have hM : Measurable fun z => hingeLoss θ z - hingeLoss (bayesRule κ) z :=
    (measurable_hingeLoss hθ).sub (measurable_hingeLoss (measurable_bayesRule κ))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hD.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hM.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simp only [enorm_rpow_two_eq]
  have hw := lintegral_withDensity_eq_lintegral_mul μ (measurable_marginWeight κ)
    (g := fun x => ENNReal.ofReal ((θ x - bayesRule κ x) ^ 2))
    (ENNReal.measurable_ofReal.comp (hD.pow_const 2))
  beta_reduce at hw
  rw [marginWeightMeasure, hw, lintegral_sq_hingeLoss_sub_eq μ κ hθ]
  refine lintegral_mono fun x => ?_
  obtain ⟨a, b⟩ := condProb_mem κ x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (le_min a (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := min_mul_sq_le_hingeSq a b (θ x)
  rwa [sq_abs] at this

/-- **Lemma 3.4.30** (p. 464), with constant `1` and for an arbitrary decomposition
`θ = b + h` (the book: `Θ = B ⊕ ℍ`, a direct sum of linear spaces, and `≲`):
`‖b‖_{Q,2} ≤ ‖m_θ − m_θ₀‖_{P,2} + ‖h‖_{Q,2} + ‖θ₀‖_{Q,2}`, `dQ = (η ∧ (1 − η)) dμ`. -/
theorem eLpNorm_left_le_hingeLoss_sub_add (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {b h : 𝒳 → ℝ} (hb : Measurable b)
    (hh : Measurable h) :
    eLpNorm b 2 (marginWeightMeasure μ κ) ≤
      eLpNorm (fun z => hingeLoss (b + h) z - hingeLoss (bayesRule κ) z) 2 (μ ⊗ₘ κ) +
        eLpNorm h 2 (marginWeightMeasure μ κ) +
          eLpNorm (bayesRule κ) 2 (marginWeightMeasure μ κ) := by
  set Q := marginWeightMeasure μ κ
  have hD : Measurable fun x => (b + h) x - bayesRule κ x :=
    (hb.add hh).sub (measurable_bayesRule κ)
  have hb' : b = ((fun x => (b + h) x - bayesRule κ x) - h) + bayesRule κ := by
    funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  calc eLpNorm b 2 Q
      = eLpNorm (((fun x => (b + h) x - bayesRule κ x) - h) + bayesRule κ) 2 Q := by
        rw [← hb']
    _ ≤ eLpNorm ((fun x => (b + h) x - bayesRule κ x) - h) 2 Q +
          eLpNorm (bayesRule κ) 2 Q :=
        eLpNorm_add_le one_le_two
    _ ≤ eLpNorm (fun x => (b + h) x - bayesRule κ x) 2 Q + eLpNorm h 2 Q +
          eLpNorm (bayesRule κ) 2 Q := by
        gcongr; exact eLpNorm_sub_le one_le_two
    _ ≤ _ := by
        gcongr; exact eLpNorm_le_eLpNorm_hingeLoss_sub μ κ (hb.add hh)

/-- **Lemma 3.4.30** in the book's form (p. 464), for a probability law `μ` of the inputs and
`|h| ≤ M`: `‖b‖_{Q,2} ≤ ‖m_{b+h} − m_θ₀‖_{P,2} + M + 1`. -/
theorem eLpNorm_left_le_hingeLoss_sub_add_bound (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {b h : 𝒳 → ℝ} (hb : Measurable b)
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    eLpNorm b 2 (marginWeightMeasure μ κ) ≤
      eLpNorm (fun z => hingeLoss (b + h) z - hingeLoss (bayesRule κ) z) 2 (μ ⊗ₘ κ) +
        ENNReal.ofReal M + 1 := by
  have hQ : marginWeightMeasure μ κ univ ≤ 1 := by
    rw [marginWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (min (condProb κ x) (1 - condProb κ x)) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono fun x => ?_
          obtain ⟨a, b⟩ := condProb_mem κ x
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans b)
      _ = 1 := by simp
  have hQ' : marginWeightMeasure μ κ univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≤ 1 :=
    ENNReal.rpow_le_one hQ (by norm_num)
  have h1 : eLpNorm h 2 (marginWeightMeasure μ κ) ≤ ENNReal.ofReal M :=
    (eLpNorm_le_of_ae_bound hh.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hM x)).trans (by
        calc _ ≤ 1 * ENNReal.ofReal M := by gcongr
          _ = _ := one_mul _)
  have h2 : eLpNorm (bayesRule κ) 2 (marginWeightMeasure μ κ) ≤ 1 :=
    (eLpNorm_le_of_ae_bound (C := 1) (measurable_bayesRule κ).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (abs_bayesSign _).le)).trans (by
        calc _ ≤ 1 * ENNReal.ofReal 1 := by gcongr
          _ = 1 := by simp)
  calc _ ≤ _ := eLpNorm_left_le_hingeLoss_sub_add μ κ hb hh
    _ ≤ _ := by gcongr

/-! ### Non-vacuity -/

/-- The Markov kernel with `η ≡ 3/4` on one input. -/
noncomputable def threeQuarterKernel : Kernel Unit Bool :=
  Kernel.const Unit ((3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false)

instance : IsMarkovKernel threeQuarterKernel := by
  refine ⟨fun _ => ⟨?_⟩⟩
  simp only [threeQuarterKernel, Kernel.const_apply, Measure.coe_add, Measure.coe_smul,
    Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem condProb_threeQuarterKernel (x : Unit) : condProb threeQuarterKernel x = 3 / 4 := by
  simp only [condProb, threeQuarterKernel, Kernel.const_apply, Measure.coe_add, Measure.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp only [indicator, mem_singleton_iff, Bool.false_eq_true, ite_false, ite_true, mul_zero,
    add_zero, mul_one, Pi.one_apply]
  rw [ENNReal.toReal_div]; norm_num

theorem bayesRule_threeQuarterKernel (x : Unit) : bayesRule threeQuarterKernel x = 1 := by
  rw [bayesRule, condProb_threeQuarterKernel]; unfold bayesSign; norm_num

/-- **Non-vacuity of the margin bound**: one input, `η ≡ 3/4` (the margin condition holds with
`C = 4`, `ϰ = 1`, since `|η − 1/2| = 1/4 ≤ t` forces `1 ≤ 4t`) and `θ = 0` (`B = 1`): the
hypotheses of `integral_sq_hingeLoss_sub_le_margin` hold and its left side equals `1`. The same
kernel witnesses `integral_sq_hingeLoss_sub_le_of_bounded_away` (`|1 − 2η| = 1/2`, `c = 1/2`) and
gives `Q` of Lemma 3.4.30 the nonzero weight `η ∧ (1 − η) = 1/4`. -/
theorem margin_nonvacuous :
    (∀ t : ℝ, 0 < t → (Measure.dirac ()).real
      {x | |condProb threeQuarterKernel x - 1 / 2| ≤ t} ≤ 4 * t ^ (1 : ℝ)) ∧
    (∀ x, |(fun _ : Unit => (0 : ℝ)) x - bayesRule threeQuarterKernel x| ≤ 1) ∧
    ∫ z, (hingeLoss (fun _ : Unit => (0 : ℝ)) z - hingeLoss (bayesRule threeQuarterKernel) z) ^ 2
      ∂(Measure.dirac () ⊗ₘ threeQuarterKernel) = 1 := by
  refine ⟨fun t ht => ?_, fun x => by simp [bayesRule_threeQuarterKernel], ?_⟩
  · rw [Real.rpow_one]
    by_cases h : 1 / 4 ≤ t
    · calc _ ≤ (Measure.dirac ()).real (univ : Set Unit) := measureReal_mono (subset_univ _)
        _ = 1 := by simp
        _ ≤ 4 * t := by linarith
    · push Not at h
      have : {x : Unit | |condProb threeQuarterKernel x - 1 / 2| ≤ t} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have hx' : |condProb threeQuarterKernel x - 1 / 2| ≤ t := hx
        rw [condProb_threeQuarterKernel, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hx'
        linarith
      rw [this]; simp; linarith
  · rw [integral_sq_hingeLoss_sub_eq _ _ measurable_const
      ((integrable_const (4 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
        simp [bayesRule_threeQuarterKernel])), integral_dirac, condProb_threeQuarterKernel,
      bayesRule_threeQuarterKernel]
    simp only [hingeSq]
    norm_num

end Integrated

end EmpiricalProcess.SupportVectorMachines
