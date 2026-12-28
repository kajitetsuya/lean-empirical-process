/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianSlepian
import Mathlib.Analysis.Convex.Continuous

/-!
# Fernique's comparison inequality for convex nondecreasing functions

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Proposition A.2.5 (p. 606), second display, for finite index sets: if `X` and `Y` are
centered Gaussian vectors with `E(Xₛ − Xₜ)² ≤ E(Yₛ − Yₜ)²` for all `s, t`, then
`E Φ(maxₛₜ |Xₛ − Xₜ|) ≤ E Φ(maxₛₜ |Yₛ − Yₜ|)` for every convex nondecreasing
`Φ : [0, ∞) → [0, ∞)`. The book refers the proof to Fernique (1975, Saint-Flour lectures 1974,
Lecture Notes in Mathematics 480); Ledoux and Talagrand (1991), Theorem 3.15 (p. 78), state it
without proof.

As in `EmpiricalProcess.Probability.GaussianComparison`, a centered Gaussian vector indexed by
`Fin p` is represented as `X = Aξ` with `A : Matrix (Fin p) κ ℝ` and `ξ ~ gaussPi κ`, so that
`E(Xᵢ − Xⱼ)² = ∑ₖ (Aᵢₖ − Aⱼₖ)²`; every centered Gaussian vector has this form. The range is
`R(x) = maxₛ xₛ + maxₜ (−xₜ) = maxₛₜ |xₛ − xₜ|` (`rangeMax`).

## Main results

* `lintegral_comp_sup_abs_sub_mulVec_le`, `lintegral_comp_rangeMax_mulVec_le`: **Fernique's
  comparison inequality**: under the increment condition, for every `Φ` convex and
  nondecreasing on `[0, ∞)`, `E Φ(R(X)) ≤ E Φ(R(Y))` in `[0, ∞]` (for `Φ` of any sign this is
  the inequality for `Φ⁺`, so no integrability is needed).
* `integral_comp_rangeMax_mulVec_le`: the same for Bochner integrals when `Φ ≥ 0` on `[0, ∞)`
  and `Φ(R(Y))` is integrable; then `Φ(R(X))` is integrable.
* `integral_max_rangeMax_mulVec_le`, `integral_max_rangeMax_sub_mulVec_le`: the case
  `Φ(u) = max(u, c)`, i.e. `E (R(X) − c)⁺ ≤ E (R(Y) − c)⁺` for every real `c`.
* `lseBdd`, `lseD2_rangeCoef_nonpos`, `sum_mul_nonneg_of_offDiag_nonpos`: the smooth maximum
  `β⁻¹ log ∑ₐ exp(β ℓₐ)` of affine forms as a test function with bounded derivatives, the sign
  of its mixed partials for the forms `c` and `xₛ − xₜ`, and the reduction of the comparison
  condition to increments.
* `lintegral_sq_sup_abs_sub_le_example`: non-vacuity (`Y = 2X`, `Φ(u) = u²`).

## Route

1. *Hinges.* `H_β(x) = β⁻¹ log(e^{βc} + ∑ₛₜ e^{β(xₛ − xₜ)})` approximates `max(R(x), c)` within
   `β⁻¹ log(p² + 1)`. It is invariant under `x ↦ x + a𝟙`, so the rows of its Hessian sum to
   zero, and its mixed partials are nonpositive: with `Pₛ = e^{βxₛ}`, `Rₜ = e^{−βxₜ}` and
   `Q = e^{βc} + (∑P)(∑R)`, `Q² ∂ᵢ∂ⱼH_β / β = −(PᵢRⱼ + PⱼRᵢ)e^{βc} − PᵢPⱼ(∑R)² − RᵢRⱼ(∑P)²` for
   `i ≠ j`. For such a Hessian `h`, `∑ᵢⱼ (Σʸ − Σˣ)ᵢⱼ hᵢⱼ = −½ ∑ᵢⱼ (E(Yᵢ − Yⱼ)² − E(Xᵢ − Xⱼ)²) hᵢⱼ
   ≥ 0`, and the Gaussian interpolation inequality
   (`GaussianComparison.BddSecondDeriv.integral_comp_mulVec_le`) gives
   `E H_β(X) ≤ E H_β(Y)`; let `β → ∞`.
2. *General `Φ`.* With `h > 0`, slopes `sₖ = (Φ((k+1)h) − Φ(kh))/h` and increments
   `c₀ = s₀ ≥ 0`, `cₖ₊₁ = sₖ₊₁ − sₖ ≥ 0` (monotonicity and convexity), the hinge sum
   `L(u) = Φ(0) + ∑_{k ≤ n} cₖ (u − (k+1)h)⁺` is the chord interpolation of `Φ` on the grid,
   shifted right by `h` and continued linearly; `L ≤ Φ` on `[0, ∞)` (convexity beyond the last
   node), and `L(u) ≥ Φ(u − 2h)` when `2h ≤ u ≤ (n + 2)h`. By step 1 and linearity,
   `E L(R(X)) ≤ E L(R(Y)) ≤ E Φ(R(Y))`; letting `h ↓ 0`, `n h → ∞` and using the continuity of
   `Φ` on `(0, ∞)`, Fatou's lemma gives `E Φ(R(X)) ≤ E Φ(R(Y))`.

## Deviations

* Finitely many points (the book: separable processes on any `T`); the passage to separable
  processes by monotone limits along finite subsets is not formalized.
* The book gives no proof; the route above is not taken from the book. `Φ` need only be convex
  and nondecreasing on `[0, ∞)` (no sign condition: the `[0, ∞]`-valued form is the inequality
  for `Φ⁺`).

## Notes on the source

* The book's reference "Fernique (1974)" on p. 606 corresponds to the entry Fernique (1975) of
  its reference list (the 1974 Saint-Flour lectures).

## Not formalized

* The last assertion of Proposition A.2.5 (continuity of sample paths).
-/

namespace EmpiricalProcess
namespace FerniqueConvex

open MeasureTheory ProbabilityTheory Real Set Filter GaussianComparison GaussianApprox
open scoped ENNReal NNReal Topology Matrix

/-! ### Log-sum-exp of affine forms -/

section LogSumExp

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- The affine forms `ℓₐ(x) = ∑ᵢ vₐᵢ xᵢ + bₐ`, `a ∈ α`. -/
def affForm (v : α → ι → ℝ) (b : α → ℝ) (a : α) (x : ι → ℝ) : ℝ :=
  ∑ i, v a i * x i + b a

/-- The smooth maximum `β⁻¹ log ∑ₐ exp(β ℓₐ(x))` of the affine forms `ℓₐ`. -/
noncomputable def lse (β : ℝ) (v : α → ι → ℝ) (b : α → ℝ) (x : ι → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ a, Real.exp (β * affForm v b a x))

/-- The Gibbs weights `πₐ(x) = exp(β ℓₐ(x)) / ∑ₐ' exp(β ℓₐ'(x))`. -/
noncomputable def lseWeight (β : ℝ) (v : α → ι → ℝ) (b : α → ℝ) (x : ι → ℝ) (a : α) : ℝ :=
  Real.exp (β * affForm v b a x) / ∑ a', Real.exp (β * affForm v b a' x)

/-- The first partial derivatives `∂ᵢ lse = ∑ₐ πₐ vₐᵢ`. -/
noncomputable def lseD1 (β : ℝ) (v : α → ι → ℝ) (b : α → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, lseWeight β v b x a * v a i

/-- The second partial derivatives `∂ⱼ∂ᵢ lse = β (∑ₐ πₐ vₐᵢ vₐⱼ − (∑ₐ πₐ vₐᵢ)(∑ₐ πₐ vₐⱼ))`. -/
noncomputable def lseD2 (β : ℝ) (v : α → ι → ℝ) (b : α → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  β * (∑ a, lseWeight β v b x a * v a i * v a j - lseD1 β v b i x * lseD1 β v b j x)

omit [Fintype α] in
lemma hasFDerivAt_affForm (v : α → ι → ℝ) (b : α → ℝ) (a : α) (x : ι → ℝ) :
    HasFDerivAt (affForm v b a) (∑ i, v a i • prj i) x := by
  have h := ((∑ i, v a i • prj i).hasFDerivAt (x := x)).add_const (b a)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [affForm, sum_smul_prj_apply]

variable [Nonempty α] (β : ℝ) (v : α → ι → ℝ) (b : α → ℝ)

lemma sum_exp_affForm_pos (x : ι → ℝ) : 0 < ∑ a, Real.exp (β * affForm v b a x) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma lseWeight_nonneg (x : ι → ℝ) (a : α) : 0 ≤ lseWeight β v b x a :=
  div_nonneg (Real.exp_pos _).le (sum_exp_affForm_pos β v b x).le

lemma sum_lseWeight (x : ι → ℝ) : ∑ a, lseWeight β v b x a = 1 := by
  unfold lseWeight
  rw [← Finset.sum_div, div_self (sum_exp_affForm_pos β v b x).ne']

lemma lseWeight_le_one (x : ι → ℝ) (a : α) : lseWeight β v b x a ≤ 1 := by
  rw [← sum_lseWeight β v b x]
  exact Finset.single_le_sum (fun a' _ => lseWeight_nonneg β v b x a') (Finset.mem_univ a)

lemma hasFDerivAt_lse (hβ : β ≠ 0) (x : ι → ℝ) :
    HasFDerivAt (lse β v b) (∑ i, lseD1 β v b i x • prj i) x := by
  have hS : HasFDerivAt (fun y => ∑ a, Real.exp (β * affForm v b a y))
      (∑ a, Real.exp (β * affForm v b a x) • (β • ∑ i, v a i • prj i)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun a y => Real.exp (β * affForm v b a y))
      (fun a _ => by simpa using ((hasFDerivAt_affForm v b a x).const_mul β).exp)
  have h := (hS.log (sum_exp_affForm_pos β v b x).ne').const_mul β⁻¹
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ?_
  rw [sum_smul_prj_apply]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, sum_smul_prj_apply, smul_eq_mul, lseD1, lseWeight]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  field_simp

lemma lseWeight_eq_exp (hβ : β ≠ 0) (x : ι → ℝ) (a : α) :
    lseWeight β v b x a = Real.exp (β * (affForm v b a x - lse β v b x)) := by
  unfold lseWeight lse
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul, Real.exp_sub,
    Real.exp_log (sum_exp_affForm_pos β v b x)]

lemma hasFDerivAt_lseWeight (hβ : β ≠ 0) (x : ι → ℝ) (a : α) :
    HasFDerivAt (fun y => lseWeight β v b y a)
      ((β * lseWeight β v b x a) • (∑ i, v a i • prj i - ∑ i, lseD1 β v b i x • prj i)) x := by
  have h := (((hasFDerivAt_affForm v b a x).fun_sub (hasFDerivAt_lse β v b hβ x)).const_mul β).exp
  have heq : (fun y => lseWeight β v b y a) =
      fun y => Real.exp (β * (affForm v b a y - lse β v b y)) :=
    funext fun y => lseWeight_eq_exp β v b hβ y a
  rw [heq]
  refine h.congr_fderiv ?_
  rw [← lseWeight_eq_exp β v b hβ, smul_smul, mul_comm]

lemma hasFDerivAt_lseD1 (hβ : β ≠ 0) (i : ι) (x : ι → ℝ) :
    HasFDerivAt (lseD1 β v b i) (∑ j, lseD2 β v b i j x • prj j) x := by
  have h : HasFDerivAt (fun y => ∑ a, lseWeight β v b y a * v a i)
      (∑ a, v a i • ((β * lseWeight β v b x a) •
        (∑ j, v a j • prj j - ∑ j, lseD1 β v b j x • prj j))) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun a y => lseWeight β v b y a * v a i)
      (fun a _ => by simpa using (hasFDerivAt_lseWeight β v b hβ x a).mul_const (v a i))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ?_
  rw [sum_smul_prj_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    sub_apply, sum_smul_prj_apply, smul_eq_mul, lseD2]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∑ a, ∑ j, v a i * (β * lseWeight β v b x a * (v a j * u j)) =
      ∑ j, ∑ a, β * (lseWeight β v b x a * v a i * v a j) * u j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, ∑ j, v a i * (β * lseWeight β v b x a * (lseD1 β v b j x * u j)) =
      ∑ j, β * (lseD1 β v b i x * lseD1 β v b j x) * u j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show lseD1 β v b i x = ∑ a, lseWeight β v b x a * v a i from rfl, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2]

/-- `V = ∑ₐ ∑ᵢ |vₐᵢ|`, a bound for all coefficients. -/
def coefMass : ℝ := ∑ a, ∑ i, |v a i|

omit [Nonempty α] in
lemma abs_le_coefMass (a : α) (i : ι) : |v a i| ≤ coefMass v :=
  (Finset.single_le_sum (f := fun i => |v a i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun a => ∑ i, |v a i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))

lemma abs_lseD1_le (i : ι) (x : ι → ℝ) : |lseD1 β v b i x| ≤ coefMass v := by
  unfold lseD1
  calc |∑ a, lseWeight β v b x a * v a i| ≤ ∑ a, |lseWeight β v b x a * v a i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, lseWeight β v b x a * coefMass v := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (lseWeight_nonneg β v b x a)]
        exact mul_le_mul_of_nonneg_left (abs_le_coefMass v a i) (lseWeight_nonneg β v b x a)
    _ = coefMass v := by rw [← Finset.sum_mul, sum_lseWeight, one_mul]

lemma abs_lseD2_le (hβ : 0 ≤ β) (i j : ι) (x : ι → ℝ) :
    |lseD2 β v b i j x| ≤ β * (2 * coefMass v ^ 2) := by
  have h1 : |∑ a, lseWeight β v b x a * v a i * v a j| ≤ coefMass v ^ 2 := by
    calc |∑ a, lseWeight β v b x a * v a i * v a j|
        ≤ ∑ a, |lseWeight β v b x a * v a i * v a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, lseWeight β v b x a * coefMass v ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (lseWeight_nonneg β v b x a), mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_le_coefMass v a i)
            (abs_le_coefMass v a j) (abs_nonneg _) ((abs_nonneg _).trans
              (abs_le_coefMass v a i))) (lseWeight_nonneg β v b x a)
      _ = coefMass v ^ 2 := by rw [← Finset.sum_mul, sum_lseWeight, one_mul]
  have h2 : |lseD1 β v b i x * lseD1 β v b j x| ≤ coefMass v ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_lseD1_le β v b i x) (abs_lseD1_le β v b j x) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_lseD1_le β v b i x))
  unfold lseD2
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hβ
  linarith

/-- The smooth maximum of affine forms has bounded first and second partial derivatives. -/
noncomputable def lseBdd (hβ : 0 < β) : BddSecondDeriv (lse β v b) where
  D1 := lseD1 β v b
  D2 := lseD2 β v b
  C1 := coefMass v
  C2 := β * (2 * coefMass v ^ 2)
  hasFDerivAt z := hasFDerivAt_lse β v b hβ.ne' z
  hasFDerivAt_D1 i z := hasFDerivAt_lseD1 β v b hβ.ne' i z
  abs_D1_le i z := abs_lseD1_le β v b i z
  abs_D2_le i j z := abs_lseD2_le β v b hβ.le i j z

omit [Nonempty α] in
lemma affForm_le_lse (hβ : 0 < β) (x : ι → ℝ) (a : α) : affForm v b a x ≤ lse β v b x := by
  unfold lse
  have h1 : Real.exp (β * affForm v b a x) ≤ ∑ a', Real.exp (β * affForm v b a' x) :=
    Finset.single_le_sum (f := fun a' => Real.exp (β * affForm v b a' x))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
  have h2 : β * affForm v b a x ≤ Real.log (∑ a', Real.exp (β * affForm v b a' x)) := by
    rw [← Real.log_exp (β * affForm v b a x)]
    exact Real.log_le_log (Real.exp_pos _) h1
  rw [le_inv_mul_iff₀ hβ]
  exact h2

lemma lse_le (hβ : 0 < β) (x : ι → ℝ) {m : ℝ} (hm : ∀ a, affForm v b a x ≤ m) :
    lse β v b x ≤ m + Real.log (Fintype.card α) / β := by
  unfold lse
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ a, Real.exp (β * affForm v b a x) ≤ Fintype.card α * Real.exp (β * m) := by
    calc ∑ a, Real.exp (β * affForm v b a x) ≤ ∑ _a : α, Real.exp (β * m) :=
          Finset.sum_le_sum fun a _ => Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hm a) hβ.le)
      _ = Fintype.card α * Real.exp (β * m) := by simp
  have h2 : Real.log (∑ a, Real.exp (β * affForm v b a x)) ≤
      Real.log (Fintype.card α) + β * m := by
    calc Real.log (∑ a, Real.exp (β * affForm v b a x))
        ≤ Real.log (Fintype.card α * Real.exp (β * m)) :=
          Real.log_le_log (sum_exp_affForm_pos β v b x) h1
      _ = Real.log (Fintype.card α) + β * m := by
          rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [inv_mul_le_iff₀ hβ]
  calc Real.log (∑ a, Real.exp (β * affForm v b a x)) ≤ Real.log (Fintype.card α) + β * m := h2
    _ = β * (m + Real.log (Fintype.card α) / β) := by field_simp; ring

omit [Nonempty α] in
/-- The Hessian of `lse` is symmetric. -/
lemma lseD2_comm (i j : ι) (x : ι → ℝ) : lseD2 β v b i j x = lseD2 β v b j i x := by
  unfold lseD2
  congr 1
  rw [mul_comm (lseD1 β v b i x)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

omit [Nonempty α] in
/-- If every form `ℓₐ` is invariant under adding a constant to all coordinates
(`∑ᵢ vₐᵢ = 0`), the rows of the Hessian of `lse` sum to zero. -/
lemma sum_lseD2_eq_zero (hv : ∀ a, ∑ i, v a i = 0) (i : ι) (x : ι → ℝ) :
    ∑ j, lseD2 β v b i j x = 0 := by
  have hD1 : ∑ j, lseD1 β v b j x = 0 := by
    unfold lseD1
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hv]
  unfold lseD2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hD1, Finset.sum_comm]
  simp [mul_assoc, ← Finset.mul_sum, hv]

end LogSumExp

/-! ### Comparison for test functions with nonpositive mixed partials -/

/-- If `h` is symmetric with zero row sums and nonpositive off-diagonal entries, and
`Δᵢᵢ + Δⱼⱼ − Δᵢⱼ − Δⱼᵢ ≥ 0` for all `i, j`, then `∑ᵢⱼ Δᵢⱼ hᵢⱼ ≥ 0`: indeed
`2 ∑ᵢⱼ Δᵢⱼ hᵢⱼ = −∑ᵢⱼ (Δᵢᵢ + Δⱼⱼ − Δᵢⱼ − Δⱼᵢ) hᵢⱼ`. -/
lemma sum_mul_nonneg_of_offDiag_nonpos {ι : Type*} [Fintype ι] (Δ h : ι → ι → ℝ)
    (hsym : ∀ i j, h i j = h j i) (hrow : ∀ i, ∑ j, h i j = 0)
    (hoff : ∀ i j, i ≠ j → h i j ≤ 0) (hΔ : ∀ i j, 0 ≤ Δ i i + Δ j j - Δ i j - Δ j i) :
    0 ≤ ∑ i, ∑ j, Δ i j * h i j := by
  have e1 : ∑ i, ∑ j, Δ i i * h i j = 0 := by
    simp [← Finset.mul_sum, hrow]
  have e2 : ∑ i, ∑ j, Δ j j * h i j = 0 := by
    rw [Finset.sum_comm]
    simp_rw [fun i j => hsym j i]
    simp [← Finset.mul_sum, hrow]
  have e3 : ∑ i, ∑ j, Δ j i * h i j = ∑ i, ∑ j, Δ i j * h i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  have key : ∑ i, ∑ j, (Δ i i + Δ j j - Δ i j - Δ j i) * h i j =
      -2 * ∑ i, ∑ j, Δ i j * h i j := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [e1, e2, e3]; ring
  have hle : ∑ i, ∑ j, (Δ i i + Δ j j - Δ i j - Δ j i) * h i j ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => by
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hΔ i j) (hoff i j hij)
  linarith

/-! ### The smooth maximum of `c` and the increments `xₛ − xₜ` -/

section Range

variable {p : ℕ}

/-- Coefficients of the forms `ℓ_none = c` and `ℓ_(s,t)(x) = xₛ − xₜ`. -/
def rangeCoef : Option (Fin p × Fin p) → Fin p → ℝ
  | none, _ => 0
  | some st, i => (if st.1 = i then 1 else 0) - (if st.2 = i then 1 else 0)

/-- Constants of the forms `ℓ_none = c` and `ℓ_(s,t)(x) = xₛ − xₜ`. -/
def rangeConst (c : ℝ) : Option (Fin p × Fin p) → ℝ
  | none => c
  | some _ => 0

lemma affForm_rangeCoef_none (c : ℝ) (x : Fin p → ℝ) :
    affForm rangeCoef (rangeConst c) none x = c := by
  simp [affForm, rangeCoef, rangeConst]

lemma affForm_rangeCoef_some (c : ℝ) (st : Fin p × Fin p) (x : Fin p → ℝ) :
    affForm rangeCoef (rangeConst c) (some st) x = x st.1 - x st.2 := by
  simp [affForm, rangeCoef, rangeConst, sub_mul, Finset.sum_sub_distrib, ite_mul]

lemma sum_rangeCoef (a : Option (Fin p × Fin p)) : ∑ i, rangeCoef a i = 0 := by
  cases a <;> simp [rangeCoef, Finset.sum_sub_distrib]

lemma rangeCoef_mul_rangeCoef {i j : Fin p} (hij : i ≠ j) (s t : Fin p) :
    rangeCoef (some (s, t)) i * rangeCoef (some (s, t)) j =
      -((if s = i ∧ t = j then 1 else 0) + (if s = j ∧ t = i then 1 else 0)) := by
  simp only [rangeCoef]
  by_cases h1 : s = i <;> by_cases h2 : t = j <;> by_cases h3 : s = j <;>
    by_cases h4 : t = i <;> simp_all

lemma sum_sum_mul_ite_and (f : Fin p → Fin p → ℝ) (i j : Fin p) :
    ∑ s, ∑ t, f s t * (if s = i ∧ t = j then 1 else 0) = f i j := by
  rw [Finset.sum_eq_single i (fun s _ hs => Finset.sum_eq_zero fun t _ => by simp [hs])
    (by simp)]
  rw [Finset.sum_eq_single j (fun t _ ht => by simp [ht]) (by simp)]
  simp

/-- The mixed partials `∂ⱼ∂ᵢ` (`i ≠ j`) of the smooth maximum of `c` and the increments
`xₛ − xₜ` are nonpositive. With `Pₛ = e^{β xₛ}`, `Rₜ = e^{−β xₜ}` and
`Q = e^{β c} + (∑ P)(∑ R)`, one has `Q² ∂ⱼ∂ᵢ lse / β = −(Pᵢ Rⱼ + Pⱼ Rᵢ) e^{β c} − Pᵢ Pⱼ (∑ R)² −
Rᵢ Rⱼ (∑ P)²`. -/
lemma lseD2_rangeCoef_nonpos {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) (x : Fin p → ℝ) {i j : Fin p}
    (hij : i ≠ j) : lseD2 β rangeCoef (rangeConst c) i j x ≤ 0 := by
  set Q := ∑ a, Real.exp (β * affForm rangeCoef (rangeConst c) a x) with hQdef
  set P : Fin p → ℝ := fun s => Real.exp (β * x s) with hP
  set R : Fin p → ℝ := fun t => Real.exp (-(β * x t)) with hR
  have hPR : ∀ s t, Real.exp (β * (x s - x t)) = P s * R t := fun s t => by
    simp only [hP, hR]; rw [← Real.exp_add]; ring_nf
  have hQ : Q = Real.exp (β * c) + (∑ s, P s) * (∑ t, R t) := by
    rw [hQdef, Fintype.sum_option, affForm_rangeCoef_none, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
      rw [affForm_rangeCoef_some, hPR]
  have hQpos : 0 < Q := sum_exp_affForm_pos β rangeCoef (rangeConst c) x
  have hw : ∀ s t, lseWeight β rangeCoef (rangeConst c) x (some (s, t)) = P s * R t / Q :=
    fun s t => by
      simp only [lseWeight, affForm_rangeCoef_some]
      rw [hPR]
  have hD1 : ∀ k, lseD1 β rangeCoef (rangeConst c) k x =
      (P k * ∑ t, R t - (∑ s, P s) * R k) / Q := fun k => by
    simp only [lseD1, Fintype.sum_option, Fintype.sum_prod_type, hw, rangeCoef, mul_zero,
      zero_add, mul_sub, mul_ite, mul_one, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single k (fun s _ hs => by simp [hs]) (by simp)]
    rw [sub_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_div]
    simp only [ite_true]
  have hS : ∑ a, lseWeight β rangeCoef (rangeConst c) x a * rangeCoef a i * rangeCoef a j =
      -(P i * R j + P j * R i) / Q := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have h0 : rangeCoef (p := p) none i = 0 := rfl
    rw [h0, mul_zero, zero_mul, zero_add]
    simp_rw [mul_assoc, rangeCoef_mul_rangeCoef hij, hw]
    simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sum_sum_mul_ite_and]
    ring
  unfold lseD2
  rw [hS, hD1 i, hD1 j]
  refine mul_nonpos_of_nonneg_of_nonpos hβ ?_
  have key : (P i * R j + P j * R i) * Q
      + (P i * ∑ t, R t - (∑ s, P s) * R i) * (P j * ∑ t, R t - (∑ s, P s) * R j)
      = (P i * R j + P j * R i) * Real.exp (β * c) + P i * P j * (∑ t, R t) ^ 2
        + R i * R j * (∑ s, P s) ^ 2 := by
    rw [hQ]; ring
  have hnn : 0 ≤ (P i * R j + P j * R i) * Q
      + (P i * ∑ t, R t - (∑ s, P s) * R i) * (P j * ∑ t, R t - (∑ s, P s) * R j) := by
    rw [key]
    have := Real.exp_pos (β * c)
    have hPp : ∀ s, 0 < P s := fun s => Real.exp_pos _
    have hRp : ∀ s, 0 < R s := fun s => Real.exp_pos _
    have := hPp i; have := hPp j; have := hRp i; have := hRp j
    positivity
  rw [div_mul_div_comm, neg_div]
  rw [show -((P i * R j + P j * R i) / Q)
      - (P i * ∑ t, R t - (∑ s, P s) * R i) * (P j * ∑ t, R t - (∑ s, P s) * R j) / (Q * Q)
      = -(((P i * R j + P j * R i) * Q
      + (P i * ∑ t, R t - (∑ s, P s) * R i) * (P j * ∑ t, R t - (∑ s, P s) * R j))
        / (Q * Q)) by field_simp; ring]
  exact neg_nonpos.2 (div_nonneg hnn (mul_self_nonneg Q))

variable [NeZero p]

/-- The range `maxₛ xₛ + maxₜ (−xₜ)`, equal to `maxₛₜ |xₛ − xₜ|`
(`GaussianSlepian.sup_abs_sub_eq_vmax_add_vmax_neg`). -/
noncomputable def rangeMax (x : Fin p → ℝ) : ℝ := vmax x + vmax (-x)

lemma rangeMax_nonneg (x : Fin p → ℝ) : 0 ≤ rangeMax x := by
  have h1 := le_vmax x 0
  have h2 := le_vmax (-x) 0
  simp only [Pi.neg_apply] at h2
  unfold rangeMax; linarith

lemma continuous_rangeMax : Continuous (rangeMax (p := p)) :=
  continuous_vmax.add (continuous_vmax.comp continuous_neg)

lemma sub_le_rangeMax (x : Fin p → ℝ) (s t : Fin p) : x s - x t ≤ rangeMax x := by
  have h1 := le_vmax x s
  have h2 := le_vmax (-x) t
  simp only [Pi.neg_apply] at h2
  unfold rangeMax; linarith

lemma exists_sub_eq_rangeMax (x : Fin p → ℝ) : ∃ s t, x s - x t = rangeMax x := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (-x)
  refine ⟨s, t, ?_⟩
  unfold rangeMax vmax
  rw [hs, ht]; simp only [Pi.neg_apply]; ring

lemma max_rangeMax_le_lse {β : ℝ} (hβ : 0 < β) (c : ℝ) (x : Fin p → ℝ) :
    max (rangeMax x) c ≤ lse β rangeCoef (rangeConst c) x := by
  refine max_le ?_ ?_
  · obtain ⟨s, t, hst⟩ := exists_sub_eq_rangeMax x
    rw [← hst, ← affForm_rangeCoef_some c (s, t) x]
    exact affForm_le_lse β _ _ hβ x _
  · exact (affForm_rangeCoef_none c x).symm.le.trans
      (affForm_le_lse β rangeCoef (rangeConst c) hβ x none)

lemma lse_le_max_rangeMax {β : ℝ} (hβ : 0 < β) (c : ℝ) (x : Fin p → ℝ) :
    lse β rangeCoef (rangeConst c) x ≤
      max (rangeMax x) c + Real.log (Fintype.card (Option (Fin p × Fin p))) / β := by
  refine lse_le β _ _ hβ x fun a => ?_
  rcases a with _ | ⟨s, t⟩
  · rw [affForm_rangeCoef_none]; exact le_max_right _ _
  · rw [affForm_rangeCoef_some]; exact (sub_le_rangeMax x s t).trans (le_max_left _ _)

variable {κ κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ₁] [Fintype κ₂]

lemma integrable_rangeMax_mulVec (A : Matrix (Fin p) κ ℝ) :
    Integrable (fun x => rangeMax (A *ᵥ x)) (gaussPi κ) := by
  have h := (integrable_vmax_mulVec A).add (integrable_vmax_mulVec (-A))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [rangeMax, Matrix.neg_mulVec, Pi.add_apply]

/-- **Fernique's comparison for the functions `u ↦ max(u, c)`.** If
`E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`, then `E max(R(X), c) ≤ E max(R(Y), c)` for every
real `c`, where `R(x) = maxₛₜ |xₛ − xₜ|`. -/
theorem integral_max_rangeMax_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (c : ℝ) :
    ∫ x, max (rangeMax (A *ᵥ x)) c ∂gaussPi κ₁ ≤ ∫ x, max (rangeMax (B *ᵥ x)) c ∂gaussPi κ₂ := by
  classical
  have hsoft : ∀ β, 0 < β → ∫ x, lse β rangeCoef (rangeConst c) (A *ᵥ x) ∂gaussPi κ₁ ≤
      ∫ x, lse β rangeCoef (rangeConst c) (B *ᵥ x) ∂gaussPi κ₂ := by
    intro β hβ
    refine (lseBdd β rangeCoef (rangeConst c) hβ).integral_comp_mulVec_le A B fun z => ?_
    refine sum_mul_nonneg_of_offDiag_nonpos (B * B.transpose - A * A.transpose)
      (fun i j => lseD2 β rangeCoef (rangeConst c) i j z)
      (fun i j => lseD2_comm β _ _ i j z)
      (fun i => sum_lseD2_eq_zero β _ _ sum_rangeCoef i z)
      (fun i j hij => lseD2_rangeCoef_nonpos hβ.le c z hij) fun i j => ?_
    have h1 := mul_transpose_increment A i j
    have h2 := mul_transpose_increment B i j
    simp only [Matrix.sub_apply]
    linarith [hinc i j]
  have hintA : Integrable (fun x => max (rangeMax (A *ᵥ x)) c) (gaussPi κ₁) :=
    (integrable_rangeMax_mulVec A).sup (integrable_const c)
  have hintB : Integrable (fun x => max (rangeMax (B *ᵥ x)) c) (gaussPi κ₂) :=
    (integrable_rangeMax_mulVec B).sup (integrable_const c)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set L := Real.log (Fintype.card (Option (Fin p × Fin p)))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  set β := (L + 1) / ε with hβdef
  have hβ : 0 < β := by positivity
  have hLβ : L / β ≤ ε := by
    rw [hβdef, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ∫ x, max (rangeMax (A *ᵥ x)) c ∂gaussPi κ₁
      ≤ ∫ x, lse β rangeCoef (rangeConst c) (A *ᵥ x) ∂gaussPi κ₁ :=
        integral_mono hintA ((lseBdd β rangeCoef (rangeConst c) hβ).integrable_comp A)
          fun x => max_rangeMax_le_lse hβ c _
    _ ≤ ∫ x, lse β rangeCoef (rangeConst c) (B *ᵥ x) ∂gaussPi κ₂ := hsoft β hβ
    _ ≤ ∫ x, (max (rangeMax (B *ᵥ x)) c + L / β) ∂gaussPi κ₂ :=
        integral_mono ((lseBdd β rangeCoef (rangeConst c) hβ).integrable_comp B)
          (hintB.add (integrable_const _)) fun x => lse_le_max_rangeMax hβ c _
    _ = ∫ x, max (rangeMax (B *ᵥ x)) c ∂gaussPi κ₂ + L / β := by
        rw [integral_add hintB (integrable_const _), integral_const]
        simp
    _ ≤ ∫ x, max (rangeMax (B *ᵥ x)) c ∂gaussPi κ₂ + ε := by linarith

/-- The hinge form `E (R(X) − t)⁺ ≤ E (R(Y) − t)⁺` of `integral_max_rangeMax_mulVec_le`. -/
theorem integral_max_rangeMax_sub_mulVec_le (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (t : ℝ) :
    ∫ x, max (rangeMax (A *ᵥ x) - t) 0 ∂gaussPi κ₁ ≤
      ∫ x, max (rangeMax (B *ᵥ x) - t) 0 ∂gaussPi κ₂ := by
  have e : ∀ u : ℝ, max (u - t) 0 = max u t - t := fun u => by
    rw [← max_sub_sub_right, sub_self]
  simp_rw [e]
  have hA : Integrable (fun x => max (rangeMax (A *ᵥ x)) t) (gaussPi κ₁) :=
    (integrable_rangeMax_mulVec A).sup (integrable_const t)
  have hB : Integrable (fun x => max (rangeMax (B *ᵥ x)) t) (gaussPi κ₂) :=
    (integrable_rangeMax_mulVec B).sup (integrable_const t)
  rw [integral_sub hA (integrable_const t), integral_sub hB (integrable_const t)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [integral_max_rangeMax_mulVec_le A B hinc t]

end Range

/-! ### Approximation of a convex increasing function by sums of hinges -/

section Approx

variable (Φ : ℝ → ℝ) (h : ℝ)

/-- The secant slopes `sₖ = (Φ((k + 1) h) − Φ(k h)) / h` on the grid `h ℕ`. -/
noncomputable def gridSlope (k : ℕ) : ℝ := (Φ ((k + 1) * h) - Φ (k * h)) / h

/-- The slope increments `c₀ = s₀`, `cₖ₊₁ = sₖ₊₁ − sₖ`. -/
noncomputable def gridCoef : ℕ → ℝ
  | 0 => gridSlope Φ h 0
  | k + 1 => gridSlope Φ h (k + 1) - gridSlope Φ h k

/-- `wₖ(v) = (v − k h)⁺ − (v − (k + 1) h)⁺`, the length of `[k h, (k + 1) h] ∩ (−∞, v]`. -/
noncomputable def gridW (k : ℕ) (v : ℝ) : ℝ := max (v - k * h) 0 - max (v - (k + 1) * h) 0

/-- The chord interpolation `Φ(0) + ∑_{k < n} sₖ wₖ(v)` of `Φ` on `[0, n h]`, constant beyond. -/
noncomputable def gridChord (n : ℕ) (v : ℝ) : ℝ :=
  Φ 0 + ∑ k ∈ Finset.range n, gridSlope Φ h k * gridW h k v

/-- The hinge sum `Φ(0) + ∑_{k < n} cₖ (v − k h)⁺`. -/
noncomputable def hingeSum (n : ℕ) (v : ℝ) : ℝ :=
  Φ 0 + ∑ k ∈ Finset.range n, gridCoef Φ h k * max (v - k * h) 0

/-- `hingeSum` is the chord interpolation continued linearly beyond `(n + 1) h`. -/
lemma hingeSum_succ_eq (n : ℕ) (v : ℝ) :
    hingeSum Φ h (n + 1) v =
      gridChord Φ h (n + 1) v + gridSlope Φ h n * max (v - (n + 1) * h) 0 := by
  induction n with
  | zero => simp [hingeSum, gridChord, gridCoef, gridW]; ring
  | succ n ih =>
    unfold hingeSum gridChord at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n + 1)]
    rw [← add_assoc, ih]
    simp only [gridCoef, gridW]
    push_cast
    ring

variable {h}

lemma gridW_eq_zero {k : ℕ} {v : ℝ} (hh : 0 ≤ h) (hv : v ≤ k * h) : gridW h k v = 0 := by
  unfold gridW
  rw [max_eq_right (by linarith), max_eq_right (by nlinarith)]
  simp

lemma gridW_eq {k : ℕ} {v : ℝ} (hv : (k + 1) * h ≤ v) (hh : 0 ≤ h) : gridW h k v = h := by
  unfold gridW
  rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]
  ring

lemma gridW_nonneg (hh : 0 ≤ h) (k : ℕ) (v : ℝ) : 0 ≤ gridW h k v := by
  unfold gridW
  have : v - (k + 1) * h ≤ v - k * h := by nlinarith
  exact sub_nonneg.2 (max_le_max this le_rfl)

lemma gridW_le (hh : 0 ≤ h) (k : ℕ) (v : ℝ) : gridW h k v ≤ h := by
  unfold gridW
  rcases le_total (v - (k + 1) * h) 0 with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total (v - k * h) 0 with h2 | h2
    · rw [max_eq_right h2]; linarith
    · rw [max_eq_left h2]; linarith
  · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith

variable {Φ}

lemma gridSlope_nonneg (hmono : MonotoneOn Φ (Ici 0)) (hh : 0 < h) (k : ℕ) :
    0 ≤ gridSlope Φ h k := by
  unfold gridSlope
  refine div_nonneg (sub_nonneg.2 (hmono (by simp; positivity) (by simp; positivity)
    (by nlinarith))) hh.le

lemma gridCoef_nonneg (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0))
    (hh : 0 < h) (k : ℕ) : 0 ≤ gridCoef Φ h k := by
  cases k with
  | zero => exact gridSlope_nonneg hmono hh 0
  | succ k =>
    simp only [gridCoef, sub_nonneg, gridSlope]
    have h1 := hconv.slope_mono_adjacent (x := k * h) (y := (k + 1) * h) (z := (k + 2) * h)
      (by simp; positivity) (by simp; positivity) (by nlinarith) (by nlinarith)
    have e4 : (k + 1 : ℝ) * h - k * h = h := by ring
    have e5 : (k + 2 : ℝ) * h - (k + 1) * h = h := by ring
    rw [e4, e5] at h1
    push_cast
    convert h1 using 3
    ring_nf

/-- The chord equals `Φ(n h)` beyond `n h`. -/
lemma gridChord_eq (hh : 0 < h) {n : ℕ} {v : ℝ} (hv : n * h ≤ v) :
    gridChord Φ h n v = Φ (n * h) := by
  induction n with
  | zero => simp [gridChord]
  | succ n ih =>
    have hv' : (n : ℝ) * h ≤ v := le_trans (by push_cast; nlinarith) hv
    unfold gridChord at *
    rw [Finset.sum_range_succ, ← add_assoc, ih hv', gridW_eq (by push_cast at hv; linarith)
      hh.le]
    unfold gridSlope
    field_simp
    push_cast
    ring

lemma gridChord_zero (hh : 0 ≤ h) (n : ℕ) : gridChord Φ h n 0 = Φ 0 := by
  unfold gridChord
  rw [Finset.sum_eq_zero fun k _ => by rw [gridW_eq_zero hh (by positivity), mul_zero],
    add_zero]

lemma gridChord_le (hmono : MonotoneOn Φ (Ici 0)) (hh : 0 < h) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    gridChord Φ h n v ≤ Φ (v + h) := by
  induction n with
  | zero =>
    simp only [gridChord, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hmono (by simp) (by simp; linarith) (by linarith)
  | succ n ih =>
    rcases le_or_gt v (n * h) with hvn | hvn
    · unfold gridChord at *
      rw [Finset.sum_range_succ, gridW_eq_zero hh.le hvn, mul_zero, add_zero]
      exact ih
    · unfold gridChord at *
      rw [Finset.sum_range_succ, ← add_assoc]
      have hc : Φ 0 + ∑ k ∈ Finset.range n, gridSlope Φ h k * gridW h k v = Φ (n * h) :=
        gridChord_eq hh hvn.le
      rw [hc]
      have h1 : gridSlope Φ h n * gridW h n v ≤ gridSlope Φ h n * h :=
        mul_le_mul_of_nonneg_left (gridW_le hh.le n v) (gridSlope_nonneg hmono hh n)
      have h2 : Φ (n * h) + gridSlope Φ h n * h = Φ ((n + 1) * h) := by
        unfold gridSlope; field_simp; ring
      have h3 : Φ ((n + 1) * h) ≤ Φ (v + h) :=
        hmono (by simp; positivity) (by simp; linarith) (by nlinarith)
      linarith

lemma le_gridChord (hmono : MonotoneOn Φ (Ici 0)) (hh : 0 < h) {m n : ℕ} (hmn : m ≤ n)
    {v : ℝ} (hv : m * h ≤ v) : Φ (m * h) ≤ gridChord Φ h n v := by
  rw [← gridChord_eq (Φ := Φ) hh hv]
  unfold gridChord
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 hmn) fun k _ _ => ?_)
  exact mul_nonneg (gridSlope_nonneg hmono hh k) (gridW_nonneg hh.le k v)

/-- The approximant `Lₙ(u) = hingeSum (n + 1) ((u − h)⁺)` is at most `Φ(u)` for `u ≥ 0`. -/
lemma hingeSum_le (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) (hh : 0 < h)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : hingeSum Φ h (n + 1) (max (u - h) 0) ≤ Φ u := by
  rw [hingeSum_succ_eq]
  rcases le_total u h with huh | huh
  · have hv : max (u - h) 0 = 0 := max_eq_right (by linarith)
    rw [hv, gridChord_zero hh.le, max_eq_right (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]),
      mul_zero, add_zero]
    exact hmono (by simp) (by simpa using hu) hu
  have hv : max (u - h) 0 = u - h := max_eq_left (by linarith)
  rw [hv]
  have hv0 : 0 ≤ u - h := by linarith
  rcases le_or_gt (u - h) ((n + 1) * h) with hvn | hvn
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    have := gridChord_le hmono hh (n + 1) hv0
    simpa using this
  · rw [max_eq_left (by linarith), gridChord_eq hh (by push_cast; linarith)]
    have hsl := hconv.slope_mono_adjacent (x := n * h) (y := (n + 1) * h) (z := u - h)
      (by simp; positivity) (by simpa using hv0) (by nlinarith) hvn
    have e : ((n + 1) * h - n * h) = h := by ring
    rw [e] at hsl
    have hsl' : gridSlope Φ h n * (u - h - (n + 1) * h) ≤ Φ (u - h) - Φ ((n + 1) * h) := by
      have := (le_div_iff₀ (by linarith : 0 < u - h - (n + 1) * h)).1 hsl
      unfold gridSlope
      linarith
    have hΦv : Φ (u - h) ≤ Φ u := hmono (by simpa using hv0) (by simpa using hu) (by linarith)
    push_cast
    linarith

/-- Lower bound for the approximant: `Lₙ(u) ≥ Φ(u − 2h)` once `2h ≤ u ≤ (n + 2) h`. -/
lemma le_hingeSum (hmono : MonotoneOn Φ (Ici 0)) (hh : 0 < h)
    (n : ℕ) {u : ℝ} (hu : 2 * h ≤ u) (hun : u ≤ (n + 2) * h) :
    Φ (u - 2 * h) ≤ hingeSum Φ h (n + 1) (max (u - h) 0) := by
  rw [hingeSum_succ_eq]
  have hv : max (u - h) 0 = u - h := max_eq_left (by linarith)
  rw [hv]
  set m := ⌊(u - h) / h⌋₊ with hm
  have hmle : (m : ℝ) * h ≤ u - h := by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ u - h) hh.le)
    rw [← hm] at this
    exact (le_div_iff₀ hh).1 this
  have hmgt : u - h < (m + 1) * h := by
    have := Nat.lt_floor_add_one ((u - h) / h)
    rw [← hm] at this
    exact (div_lt_iff₀ hh).1 this
  have hmn : m ≤ n + 1 := by
    have h1 : (m : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hh
  have h1 := le_gridChord hmono hh hmn hmle
  have h2 : Φ (u - 2 * h) ≤ Φ (m * h) :=
    hmono (by simp; linarith) (by simp; positivity) (by linarith)
  have h3 : 0 ≤ gridSlope Φ h n * max (u - h - (n + 1) * h) 0 :=
    mul_nonneg (gridSlope_nonneg hmono hh n) (le_max_right _ _)
  linarith

/-- `(max (u − h) 0 − k h)⁺ = (u − (k + 1) h)⁺` for `h ≥ 0`. -/
lemma max_max_sub (hh : 0 ≤ h) (k : ℕ) (u : ℝ) :
    max (max (u - h) 0 - k * h) 0 = max (u - (k + 1) * h) 0 := by
  rcases le_total (u - h) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]),
      max_eq_right (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])]
  · rw [max_eq_left h1]; ring_nf

end Approx

/-! ### Fernique's comparison for convex increasing `Φ` -/

section Main

/-- The approximating sequence `L_N(u) = hingeSum Φ h_N ((N + 1)² + 1) ((u − h_N)⁺)` with
`h_N = 1/(N + 1)`; `L_N ≤ Φ` on `[0, ∞)` and `L_N(u) → Φ(u)`. -/
noncomputable def approxSeq (Φ : ℝ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  hingeSum Φ (1 / (N + 1)) ((N + 1) ^ 2 + 1) (max (u - 1 / (N + 1)) 0)

lemma approxSeq_eq (Φ : ℝ → ℝ) (N : ℕ) (u : ℝ) :
    approxSeq Φ N u = Φ 0 + ∑ k ∈ Finset.range ((N + 1) ^ 2 + 1),
      gridCoef Φ (1 / (N + 1)) k * max (u - (k + 1) * (1 / (N + 1))) 0 := by
  unfold approxSeq hingeSum
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [max_max_sub (by positivity)]

lemma continuous_approxSeq (Φ : ℝ → ℝ) (N : ℕ) : Continuous (approxSeq Φ N) := by
  simp_rw [funext (approxSeq_eq Φ N)]
  exact continuous_const.add (continuous_finsetSum (Finset.range ((N + 1) ^ 2 + 1)) fun k _ =>
    (continuous_const (y := gridCoef Φ (1 / (N + 1)) k)).mul
      ((continuous_id.sub (continuous_const (y := ((k : ℝ) + 1) * (1 / (N + 1))))).max
        continuous_const))

variable {Φ : ℝ → ℝ}

lemma approxSeq_le (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) (N : ℕ)
    {u : ℝ} (hu : 0 ≤ u) : approxSeq Φ N u ≤ Φ u :=
  hingeSum_le hconv hmono (by positivity) _ hu

lemma approxSeq_nonneg (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0))
    (hΦ0 : 0 ≤ Φ 0) (N : ℕ) (u : ℝ) : 0 ≤ approxSeq Φ N u := by
  rw [approxSeq_eq]
  exact add_nonneg hΦ0 (Finset.sum_nonneg fun k _ => mul_nonneg
    (gridCoef_nonneg hconv hmono (by positivity) k) (le_max_right _ _))

lemma ofReal_le_liminf_approxSeq (hconv : ConvexOn ℝ (Ici 0) Φ)
    (hmono : MonotoneOn Φ (Ici 0)) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (Φ u) ≤ liminf (fun N => ENNReal.ofReal (approxSeq Φ N u)) atTop := by
  rcases hu.eq_or_lt with rfl | hu
  · have h0 : ∀ N, approxSeq Φ N 0 = Φ 0 := fun N => by
      unfold approxSeq
      rw [hingeSum_succ_eq, show max (0 - 1 / ((N : ℝ) + 1)) 0 = 0 from
        max_eq_right (by have : (0 : ℝ) < 1 / (N + 1) := by positivity
                         linarith), gridChord_zero (by positivity),
        max_eq_right (by have : (0 : ℝ) < 1 / (N + 1) := by positivity
                         push_cast; nlinarith), mul_zero, add_zero]
    simp [h0]
  have hcont : ContinuousAt Φ u :=
    ((ConvexOn.continuousOn_interior hconv).mono (by simp)).continuousAt (Ioi_mem_nhds hu)
  have htend : Tendsto (fun N : ℕ => u - 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 u) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    rw [mul_zero] at h2
    simpa using (tendsto_const_nhds (x := u)).sub h2
  have hΦt : Tendsto (fun N : ℕ => ENNReal.ofReal (Φ (u - 2 * (1 / ((N : ℝ) + 1)))))
      atTop (𝓝 (ENNReal.ofReal (Φ u))) :=
    ENNReal.tendsto_ofReal (hcont.tendsto.comp htend)
  have hev : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (Φ (u - 2 * (1 / ((N : ℝ) + 1)))) ≤
      ENNReal.ofReal (approxSeq Φ N u) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 / u) u)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    refine ENNReal.ofReal_le_ofReal (le_hingeSum hmono (by positivity) _ ?_ ?_)
    · have h1 : 2 / u < N + 1 := by
        have := (le_max_left _ _).trans_lt hN₀
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      rw [div_lt_iff₀ hu] at h1
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    · have h1 : u < N + 1 := by
        have := (le_max_right _ _).trans_lt hN₀
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      rw [mul_one_div, le_div_iff₀ hN1]
      push_cast
      nlinarith
  exact hΦt.liminf_eq.symm.le.trans (liminf_le_liminf hev)

variable {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

lemma integral_approxSeq_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) (N : ℕ) :
    ∫ x, approxSeq Φ N (rangeMax (A *ᵥ x)) ∂gaussPi κ₁ ≤
      ∫ x, approxSeq Φ N (rangeMax (B *ᵥ x)) ∂gaussPi κ₂ := by
  simp_rw [approxSeq_eq]
  set h : ℝ := 1 / (N + 1)
  have hintA : ∀ k : ℕ,
      Integrable (fun x => gridCoef Φ h k * max (rangeMax (A *ᵥ x) - (k + 1) * h) 0)
        (gaussPi κ₁) := fun k =>
    (((integrable_rangeMax_mulVec A).sub (integrable_const _)).pos_part).const_mul _
  have hintB : ∀ k : ℕ,
      Integrable (fun x => gridCoef Φ h k * max (rangeMax (B *ᵥ x) - (k + 1) * h) 0)
        (gaussPi κ₂) := fun k =>
    (((integrable_rangeMax_mulVec B).sub (integrable_const _)).pos_part).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hintA k),
    integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hintB k),
    integral_finsetSum _ fun k _ => hintA k, integral_finsetSum _ fun k _ => hintB k]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_max_rangeMax_sub_mulVec_le A B hinc _)
    (gridCoef_nonneg hconv hmono (by positivity) k)

private lemma integrable_approxSeq_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (Φ : ℝ → ℝ) (N : ℕ) :
    Integrable (fun x => approxSeq Φ N (f x)) μ := by
  simp_rw [approxSeq_eq]
  exact (integrable_const (Φ 0)).add
    (integrable_finsetSum (Finset.range ((N + 1) ^ 2 + 1)) fun k _ =>
      ((hf.sub (integrable_const (((k : ℝ) + 1) * (1 / (N + 1))))).pos_part).const_mul
        (gridCoef Φ (1 / (N + 1)) k))

lemma lintegral_approxSeq_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) (hΦ0 : 0 ≤ Φ 0) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (approxSeq Φ N (rangeMax (A *ᵥ x))) ∂gaussPi κ₁ ≤
      ∫⁻ x, ENNReal.ofReal (approxSeq Φ N (rangeMax (B *ᵥ x))) ∂gaussPi κ₂ := by
  have hintA : Integrable (fun x => approxSeq Φ N (rangeMax (A *ᵥ x))) (gaussPi κ₁) := by
    exact integrable_approxSeq_comp (integrable_rangeMax_mulVec A) Φ N
  have hintB : Integrable (fun x => approxSeq Φ N (rangeMax (B *ᵥ x))) (gaussPi κ₂) := by
    exact integrable_approxSeq_comp (integrable_rangeMax_mulVec B) Φ N
  rw [← ofReal_integral_eq_lintegral_ofReal hintA
      (Eventually.of_forall fun x => approxSeq_nonneg hconv hmono hΦ0 N _),
    ← ofReal_integral_eq_lintegral_ofReal hintB
      (Eventually.of_forall fun x => approxSeq_nonneg hconv hmono hΦ0 N _)]
  exact ENNReal.ofReal_le_ofReal (integral_approxSeq_le A B hinc hconv hmono N)

lemma lintegral_comp_rangeMax_mulVec_le_of_nonneg (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) (hΦ0 : 0 ≤ Φ 0) :
    ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (A *ᵥ x))) ∂gaussPi κ₁ ≤
      ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (B *ᵥ x))) ∂gaussPi κ₂ := by
  have hmeas : ∀ N, AEMeasurable (fun x => ENNReal.ofReal (approxSeq Φ N (rangeMax (A *ᵥ x))))
      (gaussPi κ₁) := fun N =>
    (ENNReal.measurable_ofReal.comp ((continuous_approxSeq Φ N).comp
      (continuous_rangeMax.comp (continuous_mulVec A))).measurable).aemeasurable
  calc ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (A *ᵥ x))) ∂gaussPi κ₁
      ≤ ∫⁻ x, liminf (fun N => ENNReal.ofReal (approxSeq Φ N (rangeMax (A *ᵥ x)))) atTop
          ∂gaussPi κ₁ :=
        lintegral_mono fun x => ofReal_le_liminf_approxSeq hconv hmono (rangeMax_nonneg _)
    _ ≤ liminf (fun N => ∫⁻ x, ENNReal.ofReal (approxSeq Φ N (rangeMax (A *ᵥ x)))
          ∂gaussPi κ₁) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf (fun N => ∫⁻ x, ENNReal.ofReal (approxSeq Φ N (rangeMax (B *ᵥ x)))
          ∂gaussPi κ₂) atTop :=
        liminf_le_liminf (Eventually.of_forall fun N =>
          lintegral_approxSeq_le A B hinc hconv hmono hΦ0 N)
    _ ≤ liminf (fun _ : ℕ => ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (B *ᵥ x))) ∂gaussPi κ₂)
          atTop :=
        liminf_le_liminf (Eventually.of_forall fun N => lintegral_mono fun x =>
          ENNReal.ofReal_le_ofReal (approxSeq_le hconv hmono N (rangeMax_nonneg _)))
    _ = ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (B *ᵥ x))) ∂gaussPi κ₂ := liminf_const _

/-- **Fernique's comparison inequality** (van der Vaart and Wellner (2023), Proposition A.2.5,
second display, p. 606, for a finite index set; Fernique (1975); Ledoux and Talagrand (1991),
Theorem 3.15). Let `X = Aξ` and `Y = Bη` be centered Gaussian vectors indexed by `Fin p` with
`E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`. Then for every `Φ` convex and nondecreasing on
`[0, ∞)`, `E Φ(R(X)) ≤ E Φ(R(Y))` with `R(x) = maxₛ xₛ + maxₜ(−xₜ) = maxₛₜ |xₛ − xₜ|`, in
`[0, ∞]` (with `Φ` replaced by `Φ⁺`, no integrability is needed). -/
theorem lintegral_comp_rangeMax_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) :
    ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (A *ᵥ x))) ∂gaussPi κ₁ ≤
      ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (B *ᵥ x))) ∂gaussPi κ₂ := by
  set Ψ : ℝ → ℝ := fun u => max (Φ u) 0
  have hΨc : ConvexOn ℝ (Ici 0) Ψ := hconv.sup (convexOn_const 0 (convex_Ici 0))
  have hΨm : MonotoneOn Ψ (Ici 0) := fun a ha b hb hab => max_le_max (hmono ha hb hab) le_rfl
  have hΨ : ∀ u, ENNReal.ofReal (Ψ u) = ENNReal.ofReal (Φ u) := fun u => by
    simp [Ψ, ENNReal.ofReal_max]
  have := lintegral_comp_rangeMax_mulVec_le_of_nonneg A B hinc hΨc hΨm (le_max_right _ _)
  simpa only [hΨ] using this

/-- **Fernique's comparison inequality**, the book's form (van der Vaart and Wellner (2023),
Proposition A.2.5, second display, p. 606, finite index set): under
`E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²`, for every convex nondecreasing `Φ` on `[0, ∞)`,
`E Φ(maxₛₜ |Xₛ − Xₜ|) ≤ E Φ(maxₛₜ |Yₛ − Yₜ|)` in `[0, ∞]`. Non-vacuity:
`lintegral_sq_sup_abs_sub_le_example`. -/
theorem lintegral_comp_sup_abs_sub_mulVec_le (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0)) :
    ∫⁻ x, ENNReal.ofReal (Φ (Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin p × Fin p => |(A *ᵥ x) st.1 - (A *ᵥ x) st.2|))) ∂gaussPi κ₁ ≤
      ∫⁻ x, ENNReal.ofReal (Φ (Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin p × Fin p => |(B *ᵥ x) st.1 - (B *ᵥ x) st.2|))) ∂gaussPi κ₂ := by
  simp_rw [GaussianSlepian.sup_abs_sub_eq_vmax_add_vmax_neg]
  exact lintegral_comp_rangeMax_mulVec_le A B hinc hconv hmono

/-- **Fernique's comparison inequality, integral form**: if moreover `Φ ≥ 0` on `[0, ∞)` and
`Φ(R(Y))` is integrable, then so is `Φ(R(X))` and `E Φ(R(X)) ≤ E Φ(R(Y))`. -/
theorem integral_comp_rangeMax_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2)
    (hconv : ConvexOn ℝ (Ici 0) Φ) (hmono : MonotoneOn Φ (Ici 0))
    (hΦ : ∀ u, 0 ≤ u → 0 ≤ Φ u)
    (hY : Integrable (fun x => Φ (rangeMax (B *ᵥ x))) (gaussPi κ₂)) :
    Integrable (fun x => Φ (rangeMax (A *ᵥ x))) (gaussPi κ₁) ∧
      ∫ x, Φ (rangeMax (A *ᵥ x)) ∂gaussPi κ₁ ≤ ∫ x, Φ (rangeMax (B *ᵥ x)) ∂gaussPi κ₂ := by
  have hle := lintegral_comp_rangeMax_mulVec_le A B hinc hconv hmono
  -- measurability through the monotone extension `u ↦ Φ (max u 0)`
  have hmeasΨ : Measurable fun u : ℝ => Φ (max u 0) := by
    refine Monotone.measurable fun a b hab => hmono (by simp) (by simp)
      (max_le_max hab le_rfl)
  have hAm : AEStronglyMeasurable (fun x => Φ (rangeMax (A *ᵥ x))) (gaussPi κ₁) := by
    have : (fun x => Φ (rangeMax (A *ᵥ x))) =
        (fun u : ℝ => Φ (max u 0)) ∘ fun x => rangeMax (A *ᵥ x) := funext fun x => by
      simp [max_eq_left (rangeMax_nonneg (A *ᵥ x))]
    rw [this]
    exact Measurable.aestronglyMeasurable
      (hmeasΨ.comp (continuous_rangeMax.comp (continuous_mulVec A)).measurable)
  have hnnA : 0 ≤ᵐ[gaussPi κ₁] fun x => Φ (rangeMax (A *ᵥ x)) :=
    Eventually.of_forall fun x => hΦ _ (rangeMax_nonneg _)
  have hnnB : 0 ≤ᵐ[gaussPi κ₂] fun x => Φ (rangeMax (B *ᵥ x)) :=
    Eventually.of_forall fun x => hΦ _ (rangeMax_nonneg _)
  have hfinB : ∫⁻ x, ENNReal.ofReal (Φ (rangeMax (B *ᵥ x))) ∂gaussPi κ₂ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hY hnnB]; exact ENNReal.ofReal_ne_top
  have hXi : Integrable (fun x => Φ (rangeMax (A *ᵥ x))) (gaussPi κ₁) := by
    refine ⟨hAm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnnA]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hfinB)
  refine ⟨hXi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnnA hAm,
    integral_eq_lintegral_of_nonneg_ae hnnB hY.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfinB hle

/-- The matrix of the vector `X = (0, ξ/2, ξ)`, `ξ ~ N(0, 1)`. -/
noncomputable def exampleMatrix : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => (i : ℝ) / 2

/-- **Non-vacuity of `lintegral_comp_sup_abs_sub_mulVec_le`**: `X = (0, ξ/2, ξ)` with
`ξ ~ N(0, 1)` (a rank-one vector on `ℝ¹`) and `Y = (η₀, η₁, η₂)` i.i.d. `N(0, 1)` (on `ℝ³`)
satisfy `E(Xᵢ − Xⱼ)² ≤ 1 ≤ 2 = E(Yᵢ − Yⱼ)²` for `i ≠ j`, with no pointwise coupling between them;
with `Φ(u) = u²` the conclusion is `E (maxₛₜ |Xₛ − Xₜ|)² ≤ E (maxₛₜ |Yₛ − Yₜ|)²`. -/
theorem lintegral_sq_sup_abs_sub_le_example :
    ∫⁻ x, ENNReal.ofReal ((Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin 3 × Fin 3 => |(exampleMatrix *ᵥ x) st.1 - (exampleMatrix *ᵥ x) st.2|))
          ^ 2) ∂gaussPi (Fin 1) ≤
      ∫⁻ x, ENNReal.ofReal ((Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin 3 × Fin 3 =>
          |((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) st.1 -
            ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) st.2|))
          ^ 2) ∂gaussPi (Fin 3) := by
  refine lintegral_comp_sup_abs_sub_mulVec_le (Φ := fun u => u ^ 2) exampleMatrix 1
    (fun i j => ?_) (convexOn_pow 2) (fun a ha b _ hab => pow_le_pow_left₀ ha hab 2)
  fin_cases i <;> fin_cases j <;>
    simp [exampleMatrix, Matrix.one_apply, Fin.sum_univ_three] <;> norm_num

end Main

end FerniqueConvex
end EmpiricalProcess
