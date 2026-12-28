/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Building blocks of the Chernozhukov–Chetverikov–Kato Gaussian approximation

Literature target L4 (first pieces). Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [CCKo23] V. Chernozhukov, D. Chetverikov and Y. Koike (2023), Nearly optimal central limit
  theorem and bootstrap approximations in high dimensions, *Ann. Appl. Probab.* 33(3), 2374–2425.

## 1. The smooth maximum (proved)

For `β > 0` and `x ∈ ℝᵖ` let `F_β(x) = β⁻¹ log ∑ⱼ exp(β xⱼ)` ([CCK14], proof of Theorem 4.1,
Step 1, p. 1585; [CCK17], proof of Lemma 5.1, p. 2325, with the shift `y` taken to be `0`).

* `le_softMax`, `softMax_le`, `vmax_le_softMax`, `softMax_le_vmax_add`: inequality (17) of
  [CCK14], p. 1585, `max_j x_j ≤ F_β(x) ≤ max_j x_j + β⁻¹ log p` (also (21) of [CCK17], p. 2325).
* `softMaxWeight β x j = πⱼ(x) = exp(β xⱼ) / ∑ₖ exp(β xₖ)`, `softMaxW π j k = wⱼₖ` and
  `softMaxQ π j k l = qⱼₖₗ` are the functions in the proof of Lemma 4.3 of [CCK14], p. 1586.
* `fderiv_softMax_single`, `softMax_secondPartial`, `softMax_thirdPartial`: the identities
  `∂ⱼF_β = πⱼ`, `∂ⱼ∂ₖF_β = β wⱼₖ`, `∂ⱼ∂ₖ∂ₗF_β = β² qⱼₖₗ` ([CCK14], p. 1586). Partial derivatives
  are iterated Fréchet derivatives applied to the standard basis vectors `Pi.single j 1`.
* `softMaxWeight_nonneg`, `sum_softMaxWeight`, `sum_abs_softMaxW_le`, `sum_abs_softMaxQ_le`: the
  relations `πⱼ ≥ 0`, `∑ πⱼ = 1`, `∑ |wⱼₖ| ≤ 2`, `∑ |qⱼₖₗ| ≤ 6` ([CCK14], p. 1586).
* `sum_abs_softMax_firstPartial`, `sum_abs_softMax_secondPartial_le`,
  `sum_abs_softMax_thirdPartial_le`: `∑ⱼ |∂ⱼF_β| = 1`, `∑ⱼₖ |∂ⱼ∂ₖF_β| ≤ 2β`,
  `∑ⱼₖₗ |∂ⱼ∂ₖ∂ₗF_β| ≤ 6β²` (the case `g = id` of Lemma 4.3 (18)–(19)).
* `comp_secondPartial`, `comp_thirdPartial`, `sum_abs_comp_secondPartial_le`,
  `sum_abs_comp_thirdPartial_le`: Lemma 4.3 of [CCK14], p. 1586, inequalities (18) and (19), for
  `g ∘ F_β`. Deviation (more general): instead of `g ∈ C³(ℝ)` with sup norms, for (18) `g` and `g'`
  are assumed differentiable with derivatives `g₁`, `g₂` bounded by `M₁`, `M₂`; for (19),
  additionally `g''` is differentiable with derivative `g₃` bounded by `M₃`. No continuity of the
  top derivative is needed. (The paper prints `∂ⱼF_β(x) = πⱼ(z)` on p. 1586, a typo for `πⱼ(x)`.)
  The derivative formulas are symmetric in the indices, so the order of differentiation in the
  Lean statements is immaterial.
* `softMaxWeight_add_le`: `πⱼ(x + y) ≤ e² πⱼ(x)` when `|yₖ| ≤ β⁻¹` for all `k`, the "standard"
  fact asserted in the proof of Lemma 4.3 (20), [CCK14], p. 1586. Inequality (20) itself is not
  formalized.

## 2. Anti-concentration

Nazarov's inequality ([CCK17], Lemma A.1, p. 2323; [CCKo23], Lemma 11.3, p. 2422) is stated here
as the Prop `NazarovInequality`, the form in which the comparison results of
`GaussianApproximation.ComparisonMax` use it; `nazarov_max` derives from it the form for the
maximum. It is proved in `EmpiricalProcess.Probability.Nazarov` (`Nazarov.measureReal_rect_sub_le`,
with the explicit bound `(a / √b) (√(2 log p) + 2)` of Chernozhukov–Chetverikov–Kato–Koike (2023),
*Annu. Rev. Stat. Appl.* 10, Proposition 1, p. 433 (self-contained proof: Chernozhukov,
Chetverikov and Kato, arXiv:1711.10696), for every `p`, without centering) and discharged as
`NazarovCorollaries.nazarovInequality` in
`EmpiricalProcess.GaussianApproximation.NazarovCorollaries`, which also records the unconditional
consequences. This file also keeps the elementary dimension-dependent union bound
`gaussian_rectangle_increment_le` (and `gaussian_max_Ioc_le` for the maximum): the increment is at
most `p · a / √(2π b)`. Its proof uses only that each coordinate is Gaussian with variance at least
`b`; it is the library's own weaker bound, not a result of the papers.

## Gaussian comparison

The Slepian–Stein interpolation comparison for smooth functionals is in
`EmpiricalProcess.GaussianApproximation.ComparisonMax`: `abs_integral_comp_mulVec_sub_le` (general
test functions with bounded second partials) and `abs_integral_comp_softMax_sub_le` (the smooth
maximum, [CCK17], p. 2342). Its consequences for rectangles and maxima
(`abs_gaussian_rect_sub_le_rate`, `abs_gaussian_rect_sub_le_nazarov`) and for the Gaussian
multiplier bootstrap are there as well.

## Not done

The comparison in the form of [CCKo23], Lemma 2.1, p. 2379 (cited there to Fang–Koike 2021,
Theorem 1.1) is not formalized.
-/

namespace EmpiricalProcess
namespace GaussianApprox

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

variable {p : ℕ}

/-! ### The smooth maximum -/

/-- The smooth maximum `F_β(x) = β⁻¹ log ∑ⱼ exp(β xⱼ)` ([CCK14], p. 1585; [CCK17], p. 2325, with
`y = 0`). For `p = 0` it is `0` by the conventions `log 0 = 0`; all results about it assume
`β > 0` (or `β ≠ 0`) and, where needed, `p ≥ 1`. -/
noncomputable def softMax (β : ℝ) (x : Fin p → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j, Real.exp (β * x j))

/-- The weights `πⱼ(x) = exp(β xⱼ) / ∑ₖ exp(β xₖ)` ([CCK14], proof of Lemma 4.3, p. 1586). -/
noncomputable def softMaxWeight (β : ℝ) (x : Fin p → ℝ) (j : Fin p) : ℝ :=
  Real.exp (β * x j) / ∑ k, Real.exp (β * x k)

/-- `wⱼₖ = πⱼ δⱼₖ − πⱼ πₖ` for a weight vector `r` ([CCK14], p. 1586). -/
def softMaxW (r : Fin p → ℝ) (j k : Fin p) : ℝ :=
  (if j = k then r j else 0) - r j * r k

/-- `qⱼₖₗ = πⱼ δⱼₗ δⱼₖ − πⱼ πₗ δⱼₖ − πⱼ πₖ (δⱼₗ + δₖₗ) + 2 πⱼ πₖ πₗ` for a weight vector `r`
([CCK14], p. 1586). -/
def softMaxQ (r : Fin p → ℝ) (j k l : Fin p) : ℝ :=
  (if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)
    - (if j = l then r j * r k else 0) - (if k = l then r j * r k else 0)
    + 2 * (r j * r k * r l)

/-- `max_j x_j` for `p ≥ 1`. -/
noncomputable def vmax [NeZero p] (x : Fin p → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- The coordinate projection `x ↦ xₖ` as a continuous linear map. -/
abbrev coord (k : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k

lemma sum_exp_pos [NeZero p] (β : ℝ) (x : Fin p → ℝ) : 0 < ∑ k, Real.exp (β * x k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Lower half of [CCK14], (17), p. 1585: `xⱼ ≤ F_β(x)`. -/
theorem le_softMax {β : ℝ} (hβ : 0 < β) (x : Fin p → ℝ) (j : Fin p) : x j ≤ softMax β x := by
  unfold softMax
  have : NeZero p := ⟨by rintro rfl; exact j.elim0⟩
  have h1 : Real.exp (β * x j) ≤ ∑ k, Real.exp (β * x k) :=
    Finset.single_le_sum (f := fun k => Real.exp (β * x k)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ j)
  have h2 : β * x j ≤ Real.log (∑ k, Real.exp (β * x k)) := by
    rw [← Real.log_exp (β * x j)]
    exact Real.log_le_log (Real.exp_pos _) h1
  rw [le_inv_mul_iff₀ hβ]
  exact h2

/-- Upper half of [CCK14], (17), p. 1585: if `xⱼ ≤ c` for all `j` then
`F_β(x) ≤ c + β⁻¹ log p`. -/
theorem softMax_le {β : ℝ} (hβ : 0 < β) [NeZero p] (x : Fin p → ℝ) {c : ℝ}
    (hc : ∀ j, x j ≤ c) : softMax β x ≤ c + Real.log p / β := by
  unfold softMax
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h1 : ∑ k, Real.exp (β * x k) ≤ p * Real.exp (β * c) := by
    calc ∑ k, Real.exp (β * x k) ≤ ∑ _k : Fin p, Real.exp (β * c) :=
          Finset.sum_le_sum fun k _ => Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hc k) hβ.le)
      _ = p * Real.exp (β * c) := by simp
  have h2 : Real.log (∑ k, Real.exp (β * x k)) ≤ Real.log p + β * c := by
    calc Real.log (∑ k, Real.exp (β * x k)) ≤ Real.log (p * Real.exp (β * c)) :=
          Real.log_le_log (sum_exp_pos β x) h1
      _ = Real.log p + β * c := by
          rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [inv_mul_le_iff₀ hβ]
  calc Real.log (∑ k, Real.exp (β * x k)) ≤ Real.log p + β * c := h2
    _ = β * (c + Real.log p / β) := by field_simp; ring

/-- [CCK14], (17), p. 1585, lower bound: `max_j x_j ≤ F_β(x)`. -/
theorem vmax_le_softMax {β : ℝ} (hβ : 0 < β) [NeZero p] (x : Fin p → ℝ) :
    vmax x ≤ softMax β x :=
  Finset.sup'_le _ _ fun j _ => le_softMax hβ x j

/-- [CCK14], (17), p. 1585, upper bound: `F_β(x) ≤ max_j x_j + β⁻¹ log p`. -/
theorem softMax_le_vmax_add {β : ℝ} (hβ : 0 < β) [NeZero p] (x : Fin p → ℝ) :
    softMax β x ≤ vmax x + Real.log p / β :=
  softMax_le hβ x fun j => Finset.le_sup' x (Finset.mem_univ j)

theorem softMaxWeight_nonneg (β : ℝ) (x : Fin p → ℝ) (j : Fin p) : 0 ≤ softMaxWeight β x j :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_softMaxWeight [NeZero p] (β : ℝ) (x : Fin p → ℝ) : ∑ j, softMaxWeight β x j = 1 := by
  unfold softMaxWeight
  rw [← Finset.sum_div, div_self (sum_exp_pos β x).ne']

lemma softMaxWeight_eq_exp {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ) (j : Fin p) :
    softMaxWeight β x j = Real.exp (β * (x j - softMax β x)) := by
  unfold softMaxWeight softMax
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul, Real.exp_sub,
    Real.exp_log (sum_exp_pos β x)]

/-- The gradient of `F_β` is `(π₁, …, π_p)` ([CCK14], p. 1586). -/
theorem hasFDerivAt_softMax {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ) :
    HasFDerivAt (softMax β) (∑ k, softMaxWeight β x k • coord k) x := by
  have hS : HasFDerivAt (fun y : Fin p → ℝ => ∑ k, Real.exp (β * y k))
      (∑ k, Real.exp (β * x k) • (β • coord k)) x := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun k (y : Fin p → ℝ) => Real.exp (β * y k))
      (fun k _ => by simpa using ((hasFDerivAt_apply k x).const_mul β).exp)
  have h := (hS.log (sum_exp_pos β x).ne').const_mul β⁻¹
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, softMaxWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- `∇πⱼ = β πⱼ (eⱼ − π)`, from `πⱼ = exp(β (xⱼ − F_β(x)))`. -/
theorem hasFDerivAt_softMaxWeight {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j : Fin p) :
    HasFDerivAt (fun y => softMaxWeight β y j)
      ((β * softMaxWeight β x j) • (coord j - ∑ k, softMaxWeight β x k • coord k)) x := by
  have h := (((hasFDerivAt_apply j x).fun_sub (hasFDerivAt_softMax hβ x)).const_mul β).exp
  have heq : (fun y => softMaxWeight β y j) = fun y => Real.exp (β * (y j - softMax β y)) :=
    funext fun y => softMaxWeight_eq_exp hβ y j
  rw [heq]
  refine h.congr_fderiv ?_
  rw [← softMaxWeight_eq_exp hβ, smul_smul, mul_comm]

lemma differentiableAt_softMaxWeight {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j : Fin p) : DifferentiableAt ℝ (fun y => softMaxWeight β y j) x :=
  (hasFDerivAt_softMaxWeight hβ x j).differentiableAt

/-- `∂ⱼF_β = πⱼ` ([CCK14], p. 1586). -/
theorem fderiv_softMax_single {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ) (j : Fin p) :
    fderiv ℝ (softMax β) x (Pi.single j 1) = softMaxWeight β x j := by
  rw [(hasFDerivAt_softMax hβ x).fderiv]
  simp [Pi.single_apply]

/-- `∂ₖπⱼ = β wⱼₖ`. -/
theorem fderiv_softMaxWeight_single {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j k : Fin p) :
    fderiv ℝ (fun y => softMaxWeight β y j) x (Pi.single k 1)
      = β * softMaxW (softMaxWeight β x) j k := by
  rw [(hasFDerivAt_softMaxWeight hβ x j).fderiv]
  simp only [smul_apply, sub_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, softMaxW]
  split_ifs <;> ring

lemma differentiableAt_softMaxW {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j k : Fin p) : DifferentiableAt ℝ (fun y => softMaxW (softMaxWeight β y) j k) x := by
  have hj := differentiableAt_softMaxWeight hβ x j
  have hk := differentiableAt_softMaxWeight hβ x k
  unfold softMaxW
  by_cases hjk : j = k
  · simp only [hjk, ite_true]
    subst hjk
    exact hj.fun_sub (hj.fun_mul hj)
  · simp only [hjk, ite_false]
    exact (differentiableAt_const _).fun_sub (hj.fun_mul hk)

/-- `∂ₗwⱼₖ = β qⱼₖₗ` ([CCK14], p. 1586). -/
theorem fderiv_softMaxW_single {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j k l : Fin p) :
    fderiv ℝ (fun y => softMaxW (softMaxWeight β y) j k) x (Pi.single l 1)
      = β * softMaxQ (softMaxWeight β x) j k l := by
  have hj := (differentiableAt_softMaxWeight hβ x j).hasFDerivAt
  have hk := (differentiableAt_softMaxWeight hβ x k).hasFDerivAt
  have hl : ∀ m, fderiv ℝ (fun y => softMaxWeight β y m) x (Pi.single l 1)
      = β * softMaxW (softMaxWeight β x) m l := fun m => fderiv_softMaxWeight_single hβ x m l
  have hprod := hj.fun_mul hk
  unfold softMaxW
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    rw [(hj.fun_sub hprod).fderiv]
    simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul, hl, softMaxW, softMaxQ]
    clear hl hprod hj hk
    split_ifs <;> (try subst_vars) <;> first | ring1 | simp_all
  · simp only [hjk, ite_false]
    rw [((hasFDerivAt_const (0 : ℝ) x).fun_sub hprod).fderiv]
    simp only [sub_apply, add_apply,
      zero_apply, smul_apply, smul_eq_mul, hl,
      softMaxW, softMaxQ]
    clear hl hprod hj hk
    split_ifs <;> (try subst_vars) <;> first | ring1 | simp_all

/-- `∂ⱼ∂ₖF_β = β wⱼₖ` ([CCK14], p. 1586), written as `∂ₖ(∂ⱼF_β)`. -/
theorem softMax_secondPartial {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ) (j k : Fin p) :
    fderiv ℝ (fun y => fderiv ℝ (softMax β) y (Pi.single j 1)) x (Pi.single k 1)
      = β * softMaxW (softMaxWeight β x) j k := by
  have e : (fun y => fderiv ℝ (softMax β) y (Pi.single j 1)) = fun y => softMaxWeight β y j :=
    funext fun y => fderiv_softMax_single hβ y j
  rw [e, fderiv_softMaxWeight_single hβ]

/-- `∂ⱼ∂ₖ∂ₗF_β = β² qⱼₖₗ` ([CCK14], p. 1586), written as `∂ₗ(∂ₖ(∂ⱼF_β))`. -/
theorem softMax_thirdPartial {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ)
    (j k l : Fin p) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (softMax β) z (Pi.single j 1)) y
        (Pi.single k 1)) x (Pi.single l 1)
      = β ^ 2 * softMaxQ (softMaxWeight β x) j k l := by
  have e : (fun y => fderiv ℝ (fun z => fderiv ℝ (softMax β) z (Pi.single j 1)) y
      (Pi.single k 1)) = fun y => β * softMaxW (softMaxWeight β y) j k :=
    funext fun y => softMax_secondPartial hβ y j k
  rw [e, fderiv_const_mul (differentiableAt_softMaxW hβ x j k), smul_apply,
    fderiv_softMaxW_single hβ, smul_eq_mul]
  ring

/-! ### The combinatorial bounds of [CCK14], p. 1586 -/

/-- `∑ⱼₖ |wⱼₖ| ≤ 2` for a probability vector ([CCK14], p. 1586). -/
theorem sum_abs_softMaxW_le {r : Fin p → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) :
    ∑ j, ∑ k, |softMaxW r j k| ≤ 2 := by
  have hb : ∀ j k, |softMaxW r j k| ≤ (if j = k then r j else 0) + r j * r k := by
    intro j k
    unfold softMaxW
    refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · split_ifs <;> simp [abs_of_nonneg (h0 j)]
    · exact abs_of_nonneg (mul_nonneg (h0 j) (h0 k))
  calc ∑ j, ∑ k, |softMaxW r j k|
      ≤ ∑ j, ∑ k, ((if j = k then r j else 0) + r j * r k) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hb j k
    _ = 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ← Finset.mul_sum, h1, mul_one]
        norm_num

/-- `∑ⱼₖₗ |qⱼₖₗ| ≤ 6` for a probability vector ([CCK14], p. 1586). -/
theorem sum_abs_softMaxQ_le {r : Fin p → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) :
    ∑ j, ∑ k, ∑ l, |softMaxQ r j k l| ≤ 6 := by
  have hb : ∀ j k l, |softMaxQ r j k l| ≤
      (if j = l ∧ j = k then r j else 0) + (if j = k then r j * r l else 0)
        + (if j = l then r j * r k else 0) + (if k = l then r j * r k else 0)
        + 2 * (r j * r k * r l) := by
    intro j k l
    have e1 : |(if j = l ∧ j = k then r j else 0)| = (if j = l ∧ j = k then r j else 0) := by
      split_ifs <;> simp [abs_of_nonneg (h0 j)]
    have e2 : |(if j = k then r j * r l else 0)| = (if j = k then r j * r l else 0) := by
      split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 l))]
    have e3 : |(if j = l then r j * r k else 0)| = (if j = l then r j * r k else 0) := by
      split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
    have e4 : |(if k = l then r j * r k else 0)| = (if k = l then r j * r k else 0) := by
      split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
    have e5 : |2 * (r j * r k * r l)| = 2 * (r j * r k * r l) :=
      abs_of_nonneg (by have := h0 j; have := h0 k; have := h0 l; positivity)
    unfold softMaxQ
    calc _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)
              - (if j = l then r j * r k else 0) - (if k = l then r j * r k else 0)|
            + |2 * (r j * r k * r l)| := abs_add_le _ _
      _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)
              - (if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
            + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
      _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)|
            + |(if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
            + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
      _ ≤ |(if j = l ∧ j = k then r j else 0)| + |(if j = k then r j * r l else 0)|
            + |(if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
            + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
      _ = _ := by rw [e1, e2, e3, e4, e5]
  have hs : ∑ j, ∑ k, ∑ l, ((if j = l ∧ j = k then r j else 0)
      + (if j = k then r j * r l else 0) + (if j = l then r j * r k else 0)
      + (if k = l then r j * r k else 0) + 2 * (r j * r k * r l)) = 6 := by
    simp only [Finset.sum_add_distrib]
    have a1 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = l ∧ j = k then r j else 0) = 1 := by
      simp [ite_and, Finset.sum_ite_eq, h1]
    have a2 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = k then r j * r l else 0) = 1 := by
      simp [Finset.sum_ite_irrel, ← Finset.mul_sum, h1]
    have a3 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = l then r j * r k else 0) = 1 := by
      simp [← Finset.mul_sum, h1]
    have a4 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if k = l then r j * r k else 0) = 1 := by
      simp [← Finset.mul_sum, h1]
    have a5 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, 2 * (r j * r k * r l) = 2 := by
      simp [← Finset.mul_sum, h1]
    rw [a1, a2, a3, a4, a5]; norm_num
  calc _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum fun l _ => hb j k l
    _ = 6 := hs

/-- `∑ⱼ |∂ⱼF_β| = 1`: the gradient of `F_β` is a probability vector ([CCK14], p. 1586). -/
theorem sum_abs_softMax_firstPartial {β : ℝ} (hβ : β ≠ 0) [NeZero p] (x : Fin p → ℝ) :
    ∑ j, |fderiv ℝ (softMax β) x (Pi.single j 1)| = 1 := by
  simp only [fderiv_softMax_single hβ, abs_of_nonneg (softMaxWeight_nonneg β x _)]
  exact sum_softMaxWeight β x

/-- `∑ⱼₖ |∂ⱼ∂ₖF_β| ≤ 2β` ([CCK14], Lemma 4.3 (18), p. 1586, with `g = id`). -/
theorem sum_abs_softMax_secondPartial_le {β : ℝ} (hβ : 0 < β) [NeZero p] (x : Fin p → ℝ) :
    ∑ j, ∑ k, |fderiv ℝ (fun y => fderiv ℝ (softMax β) y (Pi.single j 1)) x (Pi.single k 1)|
      ≤ 2 * β := by
  simp only [softMax_secondPartial hβ.ne', abs_mul, abs_of_pos hβ, ← Finset.mul_sum]
  have := sum_abs_softMaxW_le (softMaxWeight_nonneg β x) (sum_softMaxWeight β x)
  nlinarith

/-- `∑ⱼₖₗ |∂ⱼ∂ₖ∂ₗF_β| ≤ 6β²` ([CCK14], Lemma 4.3 (19), p. 1586, with `g = id`). -/
theorem sum_abs_softMax_thirdPartial_le {β : ℝ} (hβ : 0 < β) [NeZero p] (x : Fin p → ℝ) :
    ∑ j, ∑ k, ∑ l, |fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (softMax β) z
        (Pi.single j 1)) y (Pi.single k 1)) x (Pi.single l 1)| ≤ 6 * β ^ 2 := by
  simp only [softMax_thirdPartial hβ.ne', abs_mul, abs_of_pos (pow_pos hβ 2), ← Finset.mul_sum]
  have := sum_abs_softMaxQ_le (softMaxWeight_nonneg β x) (sum_softMaxWeight β x)
  nlinarith [pow_pos hβ 2]

/-- Stability of the weights ([CCK14], proof of Lemma 4.3 (20), p. 1586): if `|yₖ| ≤ β⁻¹` for
all `k`, then `πⱼ(x + y) ≤ e² πⱼ(x)`. -/
theorem softMaxWeight_add_le {β : ℝ} (hβ : 0 < β) [NeZero p] (x y : Fin p → ℝ)
    (hy : ∀ k, |y k| ≤ β⁻¹) (j : Fin p) :
    softMaxWeight β (x + y) j ≤ Real.exp 2 * softMaxWeight β x j := by
  have hby : ∀ k, -1 ≤ β * y k ∧ β * y k ≤ 1 := by
    intro k
    have h := abs_le.1 (hy k)
    constructor
    · have := mul_le_mul_of_nonneg_left h.1 hβ.le
      rw [mul_neg, mul_inv_cancel₀ hβ.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h.2 hβ.le
      rwa [mul_inv_cancel₀ hβ.ne'] at this
  unfold softMaxWeight
  simp only [Pi.add_apply, mul_add]
  have hZ := sum_exp_pos β x
  have hnum : Real.exp (β * x j + β * y j) ≤ Real.exp 1 * Real.exp (β * x j) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(hby j).2])
  have hden : Real.exp (-1) * ∑ k, Real.exp (β * x k) ≤ ∑ k, Real.exp (β * x k + β * y k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(hby k).1])
  have hden_pos : 0 < Real.exp (-1) * ∑ k, Real.exp (β * x k) := mul_pos (Real.exp_pos _) hZ
  calc Real.exp (β * x j + β * y j) / ∑ k, Real.exp (β * x k + β * y k)
      ≤ (Real.exp 1 * Real.exp (β * x j)) / (Real.exp (-1) * ∑ k, Real.exp (β * x k)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = Real.exp 2 * (Real.exp (β * x j) / ∑ k, Real.exp (β * x k)) := by
        have e : Real.exp 2 = Real.exp 1 / Real.exp (-1) := by
          rw [← Real.exp_sub]; norm_num
        rw [e]; field_simp

/-! ### Lemma 4.3 of [CCK14] for `g ∘ F_β` -/

section Composite

variable {β : ℝ} [NeZero p] {g g₁ g₂ g₃ : ℝ → ℝ}

lemma fderiv_comp_softMax_single (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (x : Fin p → ℝ) (j : Fin p) :
    fderiv ℝ (fun y => g (softMax β y)) x (Pi.single j 1)
      = g₁ (softMax β x) * softMaxWeight β x j := by
  have h : HasFDerivAt (fun y => g (softMax β y))
      (g₁ (softMax β x) • fderiv ℝ (softMax β) x) x :=
    (hg _).comp_hasFDerivAt x (hasFDerivAt_softMax hβ x).differentiableAt.hasFDerivAt
  rw [h.fderiv, smul_apply, fderiv_softMax_single hβ, smul_eq_mul]

lemma differentiableAt_comp_softMax (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (x : Fin p → ℝ) : DifferentiableAt ℝ (fun y => g (softMax β y)) x :=
  ((hg _).comp_hasFDerivAt x (hasFDerivAt_softMax hβ x)).differentiableAt

/-- [CCK14], p. 1586: `∂ⱼ∂ₖ(g ∘ F_β) = g''(F_β) πⱼ πₖ + g'(F_β) β wⱼₖ`. -/
theorem comp_secondPartial (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (x : Fin p → ℝ) (j k : Fin p) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => g (softMax β z)) y (Pi.single j 1)) x
        (Pi.single k 1)
      = g₂ (softMax β x) * softMaxWeight β x j * softMaxWeight β x k
        + g₁ (softMax β x) * (β * softMaxW (softMaxWeight β x) j k) := by
  have e : (fun y => fderiv ℝ (fun z => g (softMax β z)) y (Pi.single j 1))
      = fun y => g₁ (softMax β y) * softMaxWeight β y j :=
    funext fun y => fderiv_comp_softMax_single hβ hg y j
  have hA := (differentiableAt_comp_softMax hβ hg₁ x).hasFDerivAt
  have hB := (differentiableAt_softMaxWeight hβ x j).hasFDerivAt
  rw [e, (hA.fun_mul hB).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_comp_softMax_single hβ hg₁, fderiv_softMaxWeight_single hβ]
  ring

/-- [CCK14], p. 1586: `∂ⱼ∂ₖ∂ₗ(g ∘ F_β) = g'''(F_β) πⱼπₖπₗ
+ g''(F_β) β (wⱼₖ πₗ + wⱼₗ πₖ + wₖₗ πⱼ) + g'(F_β) β² qⱼₖₗ`. -/
theorem comp_thirdPartial (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
    (x : Fin p → ℝ) (j k l : Fin p) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => g (softMax β w)) z
        (Pi.single j 1)) y (Pi.single k 1)) x (Pi.single l 1)
      = g₃ (softMax β x) * softMaxWeight β x j * softMaxWeight β x k * softMaxWeight β x l
        + g₂ (softMax β x) * β * (softMaxW (softMaxWeight β x) j k * softMaxWeight β x l
            + softMaxW (softMaxWeight β x) j l * softMaxWeight β x k
            + softMaxW (softMaxWeight β x) k l * softMaxWeight β x j)
        + g₁ (softMax β x) * (β ^ 2 * softMaxQ (softMaxWeight β x) j k l) := by
  have e : (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => g (softMax β w)) z
      (Pi.single j 1)) y (Pi.single k 1))
      = fun y => g₂ (softMax β y) * softMaxWeight β y j * softMaxWeight β y k
        + g₁ (softMax β y) * (β * softMaxW (softMaxWeight β y) j k) :=
    funext fun y => comp_secondPartial hβ hg hg₁ y j k
  have hA := (differentiableAt_comp_softMax hβ hg₂ x).hasFDerivAt
  have hD := (differentiableAt_comp_softMax hβ hg₁ x).hasFDerivAt
  have hj := (differentiableAt_softMaxWeight hβ x j).hasFDerivAt
  have hk := (differentiableAt_softMaxWeight hβ x k).hasFDerivAt
  have hW := ((differentiableAt_softMaxW hβ x j k).hasFDerivAt).const_mul β
  rw [e, (((hA.fun_mul hj).fun_mul hk).fun_add (hD.fun_mul hW)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_comp_softMax_single hβ hg₂, fderiv_comp_softMax_single hβ hg₁,
    fderiv_softMaxWeight_single hβ, fderiv_softMaxW_single hβ]
  ring

/-- [CCK14], Lemma 4.3, inequality (18), p. 1586: if `|g'| ≤ M₁` and `|g''| ≤ M₂` then
`∑ⱼₖ |∂ⱼ∂ₖ(g ∘ F_β)(x)| ≤ M₂ + 2 M₁ β`. -/
theorem sum_abs_comp_secondPartial_le (hβ : 0 < β) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) {M₁ M₂ : ℝ} (hM₁ : ∀ t, |g₁ t| ≤ M₁)
    (hM₂ : ∀ t, |g₂ t| ≤ M₂) (x : Fin p → ℝ) :
    ∑ j, ∑ k, |fderiv ℝ (fun y => fderiv ℝ (fun z => g (softMax β z)) y (Pi.single j 1)) x
        (Pi.single k 1)| ≤ M₂ + 2 * M₁ * β := by
  set r := softMaxWeight β x
  have h0 : ∀ j, 0 ≤ r j := softMaxWeight_nonneg β x
  have h1 : ∑ j, r j = 1 := sum_softMaxWeight β x
  set a := g₁ (softMax β x)
  set b := g₂ (softMax β x)
  have hb : ∀ j k, |b * r j * r k + a * (β * softMaxW r j k)|
      ≤ M₂ * (r j * r k) + M₁ * β * |softMaxW r j k| := by
    intro j k
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
      exact mul_le_mul_of_nonneg_right (hM₂ _) (mul_nonneg (h0 j) (h0 k))
    · rw [abs_mul, abs_mul, abs_of_pos hβ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₁ _) hβ.le)
        (abs_nonneg _)
  simp only [comp_secondPartial hβ.ne' hg hg₁]
  have hW := sum_abs_softMaxW_le h0 h1
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  calc _ ≤ ∑ j, ∑ k, (M₂ * (r j * r k) + M₁ * β * |softMaxW r j k|) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hb j k
    _ = M₂ * ((∑ j, r j) * ∑ k, r k) + M₁ * β * ∑ j, ∑ k, |softMaxW r j k| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul_sum]
    _ ≤ M₂ + 2 * M₁ * β := by
        rw [h1, mul_one, mul_one]
        nlinarith [mul_nonneg hM₁0 hβ.le]

/-- [CCK14], Lemma 4.3, inequality (19), p. 1586: if `|g'| ≤ M₁`, `|g''| ≤ M₂`, `|g'''| ≤ M₃`
then `∑ⱼₖₗ |∂ⱼ∂ₖ∂ₗ(g ∘ F_β)(x)| ≤ M₃ + 6 M₂ β + 6 M₁ β²`. -/
theorem sum_abs_comp_thirdPartial_le (hβ : 0 < β) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t) {M₁ M₂ M₃ : ℝ}
    (hM₁ : ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∀ t, |g₂ t| ≤ M₂) (hM₃ : ∀ t, |g₃ t| ≤ M₃)
    (x : Fin p → ℝ) :
    ∑ j, ∑ k, ∑ l, |fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => g (softMax β w)) z
        (Pi.single j 1)) y (Pi.single k 1)) x (Pi.single l 1)|
      ≤ M₃ + 6 * M₂ * β + 6 * M₁ * β ^ 2 := by
  set r := softMaxWeight β x
  have h0 : ∀ j, 0 ≤ r j := softMaxWeight_nonneg β x
  have h1 : ∑ j, r j = 1 := sum_softMaxWeight β x
  set a := g₁ (softMax β x)
  set b := g₂ (softMax β x)
  set c := g₃ (softMax β x)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hb : ∀ j k l, |c * r j * r k * r l + b * β * (softMaxW r j k * r l
        + softMaxW r j l * r k + softMaxW r k l * r j) + a * (β ^ 2 * softMaxQ r j k l)|
      ≤ M₃ * (r j * r k * r l) + M₂ * β * (|softMaxW r j k| * r l
        + |softMaxW r j l| * r k + |softMaxW r k l| * r j)
        + M₁ * β ^ 2 * |softMaxQ r j k l| := by
    intro j k l
    have hjkl : 0 ≤ r j * r k * r l := mul_nonneg (mul_nonneg (h0 j) (h0 k)) (h0 l)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [show c * r j * r k * r l = c * (r j * r k * r l) by ring, abs_mul,
        abs_of_nonneg hjkl]
      exact mul_le_mul_of_nonneg_right (hM₃ _) hjkl
    · rw [abs_mul, abs_mul, abs_of_pos hβ]
      have hin : |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j|
          ≤ |softMaxW r j k| * r l + |softMaxW r j l| * r k + |softMaxW r k l| * r j := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_))
        · rw [abs_mul, abs_of_nonneg (h0 l)]
        · rw [abs_mul, abs_of_nonneg (h0 k)]
        · rw [abs_mul, abs_of_nonneg (h0 j)]
      calc |b| * β * |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j|
          ≤ M₂ * β * |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ _) hβ.le)
              (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hin (mul_nonneg hM₂0 hβ.le)
    · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hβ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₁ _) (pow_pos hβ 2).le)
        (abs_nonneg _)
  simp only [comp_thirdPartial hβ.ne' hg hg₁ hg₂]
  have hW := sum_abs_softMaxW_le h0 h1
  have hQ := sum_abs_softMaxQ_le h0 h1
  have s1 : ∑ j, ∑ k, ∑ l, r j * r k * r l = 1 := by
    simp [← Finset.mul_sum, h1]
  have s2 : ∑ j, ∑ k, ∑ l, (|softMaxW r j k| * r l + |softMaxW r j l| * r k
      + |softMaxW r k l| * r j) = 3 * ∑ j, ∑ k, |softMaxW r j k| := by
    have t1 : ∑ j, ∑ k, ∑ l, |softMaxW r j k| * r l = ∑ j, ∑ k, |softMaxW r j k| := by
      simp [← Finset.mul_sum, h1]
    have t2 : ∑ j, ∑ k, ∑ l, |softMaxW r j l| * r k = ∑ j, ∑ k, |softMaxW r j k| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, h1]
    have t3 : ∑ j, ∑ k, ∑ l, |softMaxW r k l| * r j = ∑ j, ∑ k, |softMaxW r j k| := by
      simp only [← Finset.sum_mul]
      rw [← Finset.mul_sum, h1, mul_one]
    simp only [Finset.sum_add_distrib]
    rw [t1, t2, t3]
    ring
  calc _ ≤ ∑ j, ∑ k, ∑ l, (M₃ * (r j * r k * r l) + M₂ * β * (|softMaxW r j k| * r l
        + |softMaxW r j l| * r k + |softMaxW r k l| * r j)
        + M₁ * β ^ 2 * |softMaxQ r j k l|) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun l _ => hb j k l
    _ = M₃ * (∑ j, ∑ k, ∑ l, r j * r k * r l)
        + M₂ * β * (∑ j, ∑ k, ∑ l, (|softMaxW r j k| * r l + |softMaxW r j l| * r k
          + |softMaxW r k l| * r j))
        + M₁ * β ^ 2 * ∑ j, ∑ k, ∑ l, |softMaxQ r j k l| := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ ≤ M₃ + 6 * M₂ * β + 6 * M₁ * β ^ 2 := by
        rw [s1, s2]
        nlinarith [mul_nonneg hM₂0 hβ.le, mul_nonneg hM₁0 (pow_pos hβ 2).le]

end Composite

/-! ### Anti-concentration -/

/-- A Gaussian law with variance at least `b > 0` puts mass at most `(t − s) / √(2π b)` on
`(s, t]`: the density is bounded by `1 / √(2π v) ≤ 1 / √(2π b)`. -/
theorem gaussianReal_real_Ioc_le (m : ℝ) {v : ℝ≥0} {b : ℝ} (hb : 0 < b) (hv : b ≤ v)
    {s t : ℝ} (hst : s ≤ t) :
    (gaussianReal m v).real (Ioc s t) ≤ (t - s) / √(2 * π * b) := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv; simp at hv; linarith
  have hpdf : ∀ x, gaussianPDF m v x ≤ ENNReal.ofReal (√(2 * π * b))⁻¹ := by
    intro x
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    have hv' : (0 : ℝ) ≤ v := v.2
    have h1 : rexp (-(x - m) ^ 2 / (2 * v)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)])
        (by positivity))
    have h2 : (√(2 * π * v))⁻¹ ≤ (√(2 * π * b))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
    calc _ ≤ (√(2 * π * v))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact h2
  have hle : gaussianReal m v (Ioc s t) ≤ ENNReal.ofReal ((t - s) / √(2 * π * b)) := by
    rw [gaussianReal_apply m hv0]
    calc ∫⁻ x in Ioc s t, gaussianPDF m v x
        ≤ ∫⁻ _ in Ioc s t, ENNReal.ofReal (√(2 * π * b))⁻¹ :=
          setLIntegral_mono measurable_const fun x _ => hpdf x
      _ = ENNReal.ofReal (√(2 * π * b))⁻¹ * ENNReal.ofReal (t - s) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ = ENNReal.ofReal ((t - s) / √(2 * π * b)) := by
          rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_nonneg.2 hst) (by positivity)) hle

lemma real_coord_Ioc_le (μ : Measure (Fin p → ℝ)) [IsGaussian μ] {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (j : Fin p) {s t : ℝ} (hst : s ≤ t) :
    μ.real {x | x j ∈ Ioc s t} ≤ (t - s) / √(2 * π * b) := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) (coord j)
  have hc : ⇑(coord j) = fun x : Fin p → ℝ => x j := rfl
  have hset : {x : Fin p → ℝ | x j ∈ Ioc s t} = (coord j) ⁻¹' Ioc s t := rfl
  rw [hset, ← map_measureReal_apply (coord j).continuous.measurable measurableSet_Ioc, hmap]
  refine gaussianReal_real_Ioc_le _ hb ?_ hst
  rw [hc, Real.coe_toNNReal _ (hb.le.trans (hvar j))]
  exact hvar j

/-- Union-bound anti-concentration for Gaussian rectangles (the library's own weak substitute for
Nazarov's inequality, [CCK17], Lemma A.1, p. 2323): if every coordinate of a Gaussian vector has
variance at least `b > 0`, then for `y ∈ ℝᵖ` and `a ≥ 0`,
`P(X ≤ y + a) − P(X ≤ y) ≤ p · a / √(2π b)`. Centering is not needed. -/
theorem gaussian_rectangle_increment_le (μ : Measure (Fin p → ℝ)) [IsGaussian μ]
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (y : Fin p → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    μ.real {x | ∀ j, x j ≤ y j + a} - μ.real {x | ∀ j, x j ≤ y j}
      ≤ p * (a / √(2 * π * b)) := by
  have hsub : {x : Fin p → ℝ | ∀ j, x j ≤ y j + a}
      ⊆ {x | ∀ j, x j ≤ y j} ∪ ⋃ j, {x | x j ∈ Ioc (y j) (y j + a)} := by
    intro x hx
    by_cases h : ∀ j, x j ≤ y j
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := not_forall.1 h
      exact Or.inr (mem_iUnion.2 ⟨j, lt_of_not_ge hj, hx j⟩)
  have h1 := measureReal_mono (μ := μ) hsub
  have h2 := measureReal_union_le (μ := μ) {x : Fin p → ℝ | ∀ j, x j ≤ y j}
    (⋃ j, {x : Fin p → ℝ | x j ∈ Ioc (y j) (y j + a)})
  have h3 := measureReal_iUnion_fintype_le (μ := μ)
    (fun j => {x : Fin p → ℝ | x j ∈ Ioc (y j) (y j + a)})
  have h4 : ∑ j, μ.real {x : Fin p → ℝ | x j ∈ Ioc (y j) (y j + a)}
      ≤ ∑ _j : Fin p, a / √(2 * π * b) :=
    Finset.sum_le_sum fun j _ => by
      have := real_coord_Ioc_le μ hb hvar j (s := y j) (t := y j + a) (by linarith)
      simpa using this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  linarith

lemma measurableSet_le_all (y : Fin p → ℝ) : MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ y j} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const

/-- The event `{t < max_j xⱼ ≤ t + a}` is the rectangle increment at `y = (t, …, t)`. -/
lemma real_vmax_Ioc_le_increment [NeZero p] (μ : Measure (Fin p → ℝ)) [IsFiniteMeasure μ]
    (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | t < vmax x ∧ vmax x ≤ t + a}
      ≤ μ.real {x | ∀ j, x j ≤ t + a} - μ.real {x | ∀ j, x j ≤ t} := by
  have hBA : {x : Fin p → ℝ | ∀ j, x j ≤ t} ⊆ {x | ∀ j, x j ≤ t + a} :=
    fun x hx j => (hx j).trans (by linarith)
  have hsub : {x : Fin p → ℝ | t < vmax x ∧ vmax x ≤ t + a}
      ⊆ {x | ∀ j, x j ≤ t + a} \ {x | ∀ j, x j ≤ t} := by
    rintro x ⟨h1, h2⟩
    refine ⟨fun j => (Finset.le_sup' x (Finset.mem_univ j)).trans h2, fun h => ?_⟩
    exact absurd (Finset.sup'_le _ _ fun j _ => h j) (not_le.2 h1)
  calc _ ≤ μ.real ({x : Fin p → ℝ | ∀ j, x j ≤ t + a} \ {x | ∀ j, x j ≤ t}) :=
        measureReal_mono hsub
    _ = _ := measureReal_sdiff hBA (measurableSet_le_all fun _ => t)

/-- Union-bound anti-concentration for the maximum of a Gaussian vector (library's own weak
form): `P(t < max_j Xⱼ ≤ t + a) ≤ p · a / √(2π b)`. -/
theorem gaussian_max_Ioc_le [NeZero p] (μ : Measure (Fin p → ℝ)) [IsGaussian μ]
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | t < vmax x ∧ vmax x ≤ t + a} ≤ p * (a / √(2 * π * b)) :=
  (real_vmax_Ioc_le_increment μ t ha).trans
    (gaussian_rectangle_increment_le μ hb hvar (fun _ => t) ha)

/-- **Nazarov's inequality** as a hypothesis: [CCK17], Lemma A.1, pp. 2323–2324 (proof via
Theorem 20 of Klivans, O'Donnell and Servedio (2008), credited there to Nazarov (2003));
restated as [CCKo23], Lemma 11.3, p. 2422, with `d ≥ 3` and a universal constant when
`E Zⱼ² ≥ 1`. For every `b > 0` there is `C` such that for every centered Gaussian vector `Y` in
`ℝᵖ`, `p ≥ 3`, with `E Yⱼ² ≥ b` for all `j`, every `y ∈ ℝᵖ` and `a > 0`,
`P(Y ≤ y + a) − P(Y ≤ y) ≤ C a √(log p)`.

Conventions: the restriction `p ≥ 3` is the standing assumption of [CCK17] (§1, p. 2309) and is
explicit in [CCKo23]; without it the statement fails at `p = 1`, where `log p = 0` (the case `p = 2`
also holds; `p ≥ 3` follows [CCK17]'s convention). The law of
`Y` is a Gaussian measure `μ` on `Fin p → ℝ` (Mathlib's `IsGaussian`), centered coordinatewise.
Proved as `NazarovCorollaries.nazarovInequality` (with `C = (√2 + 2) / √b`), from
`Nazarov.measureReal_rect_sub_le` in `EmpiricalProcess.Probability.Nazarov`, which needs neither
centering nor `p ≥ 3`. -/
def NazarovInequality : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ (p : ℕ), 3 ≤ p → ∀ (μ : Measure (Fin p → ℝ)), IsGaussian μ →
    (∀ j, ∫ x, x j ∂μ = 0) → (∀ j, b ≤ Var[fun x => x j; μ]) →
    ∀ (y : Fin p → ℝ) (a : ℝ), 0 < a →
      μ.real {x | ∀ j, x j ≤ y j + a} - μ.real {x | ∀ j, x j ≤ y j}
        ≤ C * a * √(Real.log p)

/-- Nazarov's inequality for the maximum: under `NazarovInequality`, for every `b > 0` there is
`C` such that `P(t < max_j Yⱼ ≤ t + a) ≤ C a √(log p)` for centered Gaussian `Y` in `ℝᵖ`,
`p ≥ 3`, with `E Yⱼ² ≥ b` ([CCK17], Lemma A.1 with `y = (t, …, t)`). -/
theorem nazarov_max (hN : NazarovInequality) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], 3 ≤ p → ∀ (μ : Measure (Fin p → ℝ)) [IsGaussian μ],
      (∀ j, ∫ x, x j ∂μ = 0) → (∀ j, b ≤ Var[fun x => x j; μ]) →
      ∀ (t a : ℝ), 0 < a → μ.real {x | t < vmax x ∧ vmax x ≤ t + a} ≤ C * a * √(Real.log p) := by
  obtain ⟨C, hC⟩ := hN b hb
  exact ⟨C, fun p _ hp μ _ hmean hvar t a ha =>
    (real_vmax_Ioc_le_increment μ t ha.le).trans (hC p hp μ inferInstance hmean hvar _ a ha)⟩

end GaussianApprox
end EmpiricalProcess
