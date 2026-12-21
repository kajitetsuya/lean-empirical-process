/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import EmpiricalProcess.Bracketing.SobolevEntropyNonperiodic

/-!
# Interpolation in Sobolev balls on `[0, 1]` (§2.7.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.2:
the Sobolev norm (p. 228) and Theorem 2.7.4 (p. 232), for `d = 1`, `p = q = 2`, `τ = 2` and
integer smoothness `α = m ≥ 1` on `[0, 1]`. This file removes the two restrictions of the
non-periodic entropy bound for `sobolevJumpBall`: bounds on the intermediate derivatives (or on
the boundary jumps), and classical differentiability of the top derivative.

## Method

* **Interpolation.** If `D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m` with `‖D_m‖₂ ≤ B`, then
  `D_{m−1}` oscillates by at most `B`, and by the mean value inequality every `D_k` is within `B`
  of its Taylor polynomial at `0` on `[0, 1]`. The Taylor coefficients `D_k(0)/k!` are recovered
  from the moments `∫₀¹ x^i f` (within `B` of those of the Taylor polynomial) by inverting the
  Hilbert matrix `(1/(i + k + 1))_{i,k<m}`, which is nonsingular because the monomials are
  linearly independent in `L₂[0, 1]`. So `sup_{[0,1]} |D_k| ≤ C_m (‖f‖₂ + ‖D_m‖₂)`, `k < m`.
* **Weak derivatives.** A continuous `g` with `‖D_m − g‖₂ ≤ δ` (density of continuous functions
  in `L₂[0, 1]`) gives a chain of classical derivatives ending in `g` whose first member is
  within `δ` of `f` uniformly on `[0, 1]` (iterated primitives of `D_m − g`). Separated sets of
  the weak ball move to separated sets of the classical ball.

## Main results

* `abs_sub_taylorSum_le`: Taylor bound for chains of derivatives.
* `hilbertMatrix_det_ne_zero`, `abs_le_of_abs_hilbertMatrix_mulVec_le`.
* `abs_le_sobolevInterpConst_mul`, `eLpNorm_le_sobolevInterpConst_mul`: **interpolation
  inequality** `|D_k f| ≤ C_m (‖f‖₂ + ‖D_m f‖₂)` on `[0, 1]`, `k < m`, with the explicit constant
  `C_m = 1 + m · m! · ∑_{k,i} |(H_m⁻¹)_{ki}|` (`sobolevInterpConst`).
* `sobolevPairBall` (bounds on `‖f‖₂` and `‖D_m f‖₂` only), `sobolevPairBall_subset_sobolevBall`
  (equivalence of the norms), `card_le_of_separated_sobolevPairBall`,
  `lpPackingNumber_sobolevPairBall_le`, `log_card_le_of_separated_sobolevPairBall`:
  **Theorem 2.7.4** for this ball, `log D(ε) ≤ K_m (2C_m)^{1/m} (M/ε)^{1/m}`.
* `weakSobolevBall` (top derivative weak: `D_{m−1}` absolutely continuous with `D_m ∈ L₂`),
  `mem_weakSobolevBall_of_absolutelyContinuousOnInterval`,
  `exists_mem_sobolevPairBall_eLpNorm_sub_le`, `card_le_of_separated_weakSobolevBall`,
  `lpPackingNumber_weakSobolevBall_le`, `log_card_le_of_separated_weakSobolevBall`:
  **Theorem 2.7.4 for `weakSobolevBall`** (the `W^{m,2}[0, 1]` ball, up to the representative
  identification noted under Deviations), `log D(ε) ≤ K_m (6C_m)^{1/m} (M/ε)^{1/m}`.
* Non-vacuity: `sobolevPairBall_infinite`, `weakSobolevBall_infinite`, and
  `abs_sub_half_mem_weakSobolevBall` with `abs_sub_half_not_mem_sobolevPairBall` (a member of the
  weak ball without a classical derivative).

## Deviations from the book

* As in the non-periodic file: only `d = 1`, `p = q = 2`, `τ = 2` and integer smoothness; the book
  covers Besov balls on bounded Lipschitz domains in `ℝ^d` through wavelets. The book's Sobolev
  norm (p. 228) is `max_{j ≤ m} ‖D_j f‖₂`; the interpolation inequality proved here, which the
  book neither states nor proves, shows that bounding `‖f‖₂` and `‖D_m f‖₂` alone defines an
  equivalent norm.
* The balls are those of the norm `‖f‖₂ ∨ ‖D_m f‖₂`. The classical-derivative version of the
  book's max-norm ball (`sobolevBall`) of radius `M` is contained in the present ball of radius `M`
  (`sobolevBall_subset_sobolevPairBall`), which in turn lies in the book's ball of radius
  `2 C_m M` (`sobolevPairBall_subset_sobolevBall`).
* In `weakSobolevBall` the derivatives `D_1, …, D_{m−1}` are classical (two-sided at every point of
  `[0, 1]`, as for functions on `ℝ`) and only `D_m` is weak. Every `W^{m,2}(0, 1)` function has a
  representative of this kind after extension beyond `[0, 1]`; that identification is not
  formalized. The weak derivative is given by the integral representation
  `D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m`, which follows from absolute continuity of `D_{m−1}`
  (`mem_weakSobolevBall_of_absolutelyContinuousOnInterval`).
* The constants are explicit but not optimized (`C_m` involves the inverse Hilbert matrix);
  packing numbers are bounded, covering numbers are smaller (p. 147).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### Taylor sums -/

/-- The scaled monomial `x^k/k!`; its derivative is `x^{k−1}/(k − 1)!`. -/
noncomputable def powDivFactorial (k : ℕ) (x : ℝ) : ℝ := x ^ k / k.factorial

theorem hasDerivAt_powDivFactorial_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (powDivFactorial (k + 1)) (powDivFactorial k x) x := by
  have h := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
  have hf : powDivFactorial (k + 1) = fun x => x ^ (k + 1) / ((k + 1).factorial : ℝ) := rfl
  rw [hf]
  convert h using 1
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [powDivFactorial, Nat.factorial_succ, Nat.cast_mul, add_tsub_cancel_right]
  push_cast
  field_simp

theorem abs_powDivFactorial_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |powDivFactorial k x| ≤ 1 := by
  have h1 : |x ^ k| ≤ 1 := by
    rw [abs_pow, abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2
  have h2 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
  rw [powDivFactorial, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k.factorial)]
  exact (div_le_one (by positivity)).2 (h1.trans h2)

/-- The Taylor sum `∑_{i<n} c_i x^i/i!`. -/
noncomputable def taylorSum (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, c i * powDivFactorial i x

theorem hasDerivAt_taylorSum_succ (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorSum c (n + 1)) (taylorSum (fun i => c (i + 1)) n x) x := by
  have hf : taylorSum c (n + 1) = fun y =>
      (∑ i ∈ Finset.range n, c (i + 1) * powDivFactorial (i + 1) y) + c 0 := by
    funext y; simp [taylorSum, Finset.sum_range_succ', powDivFactorial]
  rw [hf]
  have h := HasDerivAt.fun_sum (u := Finset.range n) (x := x)
    fun i _ => (hasDerivAt_powDivFactorial_succ i x).const_mul (c (i + 1))
  exact h.add_const (c 0)

theorem taylorSum_succ_zero (c : ℕ → ℝ) (n : ℕ) : taylorSum c (n + 1) 0 = c 0 := by
  simp [taylorSum, Finset.sum_range_succ', powDivFactorial]

theorem abs_taylorSum_le (c : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |taylorSum c n x| ≤ ∑ i ∈ Finset.range n, |c i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_powDivFactorial_le_one i hx)

/-- **Taylor bound.** Let `g₀, …, g_n` be a chain of derivatives on `[0, 1]` (`g_j` has derivative
`g_{j+1}` at every point of `[0, 1]`, `j < n`) whose last member oscillates by at most `L` from its
value at `0`: `|g_n(x) − g_n(0)| ≤ L` on `[0, 1]`. Then `g₀` differs on `[0, 1]` from its Taylor
polynomial `∑_{i ≤ n} g_i(0) x^i/i!` by at most `L`. Proof: induction on `n` with the mean value
inequality, since the error vanishes at `0` and its derivative is the error of `g₁`. -/
theorem abs_sub_taylorSum_le (n : ℕ) {g : ℕ → ℝ → ℝ}
    (hd : ∀ j < n, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (g j) (g (j + 1) x) x) {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, |g n x - g n 0| ≤ L) :
    ∀ x ∈ Icc (0 : ℝ) 1, |g 0 x - taylorSum (fun i => g i 0) (n + 1) x| ≤ L := by
  induction n generalizing g with
  | zero =>
    intro x hx
    simpa [taylorSum, powDivFactorial] using hL x hx
  | succ n ih =>
    have ih' := ih (g := fun j => g (j + 1)) (fun j hj x hx => hd (j + 1) (by omega) x hx) hL
    intro x hx
    have hL0 : 0 ≤ L := by simpa using hL 0 (left_mem_Icc.2 zero_le_one)
    set E : ℝ → ℝ := fun y => g 0 y - taylorSum (fun i => g i 0) (n + 1 + 1) y with hE
    have hder : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E
        (g 1 y - taylorSum (fun i => g (i + 1) 0) (n + 1) y) (Icc 0 1) y :=
      fun y hy => ((hd 0 (by omega) y hy).sub
        (hasDerivAt_taylorSum_succ (fun i => g i 0) (n + 1) y)).hasDerivWithinAt
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := E) (C := L) hder
      (fun y hy => by rw [Real.norm_eq_abs]; exact ih' y hy) (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) hx
    have hE0 : E 0 = 0 := by simp only [hE, taylorSum_succ_zero, sub_self]
    rw [hE0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at h
    calc |g 0 x - taylorSum (fun i => g i 0) (n + 1 + 1) x| = |E x| := rfl
      _ ≤ L * x := h
      _ ≤ L := mul_le_of_le_one_right hL0 hx.2

/-! ### The Hilbert matrix -/

/-- The Hilbert matrix `(1/(i + k + 1))_{i,k<m}`, the Gram matrix of the monomials `x^i`, `i < m`,
in `L₂[0, 1]`. -/
noncomputable def hilbertMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k => 1 / ((i : ℝ) + k + 1)

theorem hilbertMatrix_mulVec (m : ℕ) (c : Fin m → ℝ) (i : Fin m) :
    (hilbertMatrix m).mulVec c i =
      ∫ x in (0 : ℝ)..1, x ^ (i : ℕ) * ∑ k, c k * x ^ (k : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, hilbertMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun x : ℝ => x ^ (i : ℕ) * (c k * x ^ (k : ℕ))).intervalIntegrable
      _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ x : ℝ, x ^ (i : ℕ) * (c k * x ^ (k : ℕ)) = c k * x ^ ((i : ℕ) + k) := by
    intro x; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp
  ring

theorem hilbertMatrix_det_ne_zero (m : ℕ) : (hilbertMatrix m).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hc0
  set q : ℝ → ℝ := fun x => ∑ k, c k * x ^ (k : ℕ) with hq
  have hqc : Continuous q := by fun_prop
  have hint : ∫ x in (0 : ℝ)..1, q x ^ 2 = 0 := by
    have h1 : ∫ x in (0 : ℝ)..1, q x ^ 2 =
        ∑ i, c i * (hilbertMatrix m).mulVec c i := by
      simp_rw [hilbertMatrix_mulVec, ← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum fun i _ =>
        (by fun_prop : Continuous fun x : ℝ =>
          c i * (x ^ (i : ℕ) * ∑ k, c k * x ^ (k : ℕ))).intervalIntegrable _ _]
      congr 1; funext x
      simp only [hq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hc]; simp
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1, q x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < ∫ x in (0 : ℝ)..1, q x ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one (hqc.pow 2).continuousOn
        (fun y _ => sq_nonneg _) ⟨x, hx, by positivity⟩
    linarith
  set P : Polynomial ℝ := ∑ k, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) with hP
  have hPeval : ∀ x, P.eval x = q x := by
    intro x; simp [hP, hq, Polynomial.eval_finsetSum]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hPeval, hzero x hx])
  funext k
  have := congrArg (fun p : Polynomial ℝ => p.coeff k) hP0
  simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this

/-- `∑_{k,i} |(H⁻¹)_{ki}|` for the Hilbert matrix `H` of order `m`. -/
noncomputable def hilbertInvBound (m : ℕ) : ℝ :=
  ∑ k, ∑ i, |(hilbertMatrix m)⁻¹ k i|

theorem hilbertInvBound_nonneg (m : ℕ) : 0 ≤ hilbertInvBound m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Coefficients from moments.** If the moments `∫₀¹ x^i p(x) dx`, `i < m`, of the polynomial
`p(x) = ∑_{k<m} c_k x^k` are bounded by `B`, then `|c_k| ≤ hilbertInvBound m · B`. -/
theorem abs_le_of_abs_hilbertMatrix_mulVec_le {m : ℕ} (c : Fin m → ℝ) {B : ℝ}
    (h : ∀ i, |(hilbertMatrix m).mulVec c i| ≤ B) (k : Fin m) :
    |c k| ≤ hilbertInvBound m * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h k)
  have hunit : IsUnit (hilbertMatrix m).det := (hilbertMatrix_det_ne_zero m).isUnit
  have hc : c = ((hilbertMatrix m)⁻¹).mulVec ((hilbertMatrix m).mulVec c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hc]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(hilbertMatrix m)⁻¹ k i * (hilbertMatrix m).mulVec c i|
      ≤ ∑ i, |(hilbertMatrix m)⁻¹ k i| * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = (∑ i, |(hilbertMatrix m)⁻¹ k i|) * B := by rw [Finset.sum_mul]
    _ ≤ hilbertInvBound m * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact Finset.single_le_sum (f := fun k => ∑ i, |(hilbertMatrix m)⁻¹ k i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)

/-! ### The interpolation inequality -/

/-- `|∫₀ˣ u| ≤ ‖u‖_{L₂[0,1]}` for `x ∈ [0, 1]`. -/
theorem abs_intervalIntegral_le_of_eLpNorm_le {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm u 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |∫ t in (0 : ℝ)..x, u t| ≤ M := by
  have hn : MemLp (fun t => ‖u t‖) 2 (volume.restrict (Icc (0 : ℝ) 1)) := hu.norm
  have hnb : eLpNorm (fun t => ‖u t‖) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal M := by rwa [eLpNorm_norm u hu.aestronglyMeasurable]
  have hint : IntervalIntegrable (fun t => ‖u t‖) volume 0 1 :=
    intervalIntegrable_of_memLp_Icc hn
  calc |∫ t in (0 : ℝ)..x, u t| ≤ ∫ t in (0 : ℝ)..x, |u t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ = ∫ t in (0 : ℝ)..x, ‖u t‖ := by simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun t => norm_nonneg _) hint
    _ ≤ |∫ t in (0 : ℝ)..1, ‖u t‖| := le_abs_self _
    _ ≤ M := abs_integral_zero_one_le_of_eLpNorm_le hn hM hnb

/-- The constant `C_m = 1 + m · m! · hilbertInvBound m` of the interpolation inequality
`abs_le_sobolevInterpConst_mul`. -/
noncomputable def sobolevInterpConst (m : ℕ) : ℝ := 1 + m * m.factorial * hilbertInvBound m

theorem one_le_sobolevInterpConst (m : ℕ) : 1 ≤ sobolevInterpConst m :=
  le_add_of_nonneg_right (by have := hilbertInvBound_nonneg m; positivity)

/-- In a chain `D₀, …, D_m` on `[0, 1]` (classical derivatives up to order `m − 1`, and
`D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m` with `D_m ∈ L₂[0, 1]`), the members `D_j`, `j < m`, are
continuous on `[0, 1]`. -/
theorem continuousOn_of_sobolevChain {m : ℕ} {D : ℕ → ℝ → ℝ}
    (hd : ∀ j, j + 1 < m → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hrep : ∀ x ∈ Icc (0 : ℝ) 1, D (m - 1) x = D (m - 1) 0 + ∫ t in (0 : ℝ)..x, D m t)
    (hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1))) {j : ℕ} (hj : j < m) :
    ContinuousOn (D j) (Icc (0 : ℝ) 1) := by
  by_cases h : j + 1 < m
  · exact fun x hx => (hd j h x hx).continuousAt.continuousWithinAt
  · have hj' : j = m - 1 := by omega
    subst hj'
    have hint : IntegrableOn (D m) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact hmem.integrable one_le_two
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) hint
    rw [uIcc_of_le zero_le_one] at hc
    exact (continuousOn_const.add hc).congr fun x hx => hrep x hx

/-- **Interpolation inequality on `[0, 1]`.** Let `D₀, …, D_m` be a chain of derivatives on
`[0, 1]`: `D_j` has derivative `D_{j+1}` at every point of `[0, 1]` for `j + 1 < m`, and
`D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m` on `[0, 1]` with `D_m ∈ L₂[0, 1]` (so `D_{m−1}` is
absolutely continuous with derivative `D_m` almost everywhere). If `‖D₀‖_{L₂[0,1]} ≤ A` and
`‖D_m‖_{L₂[0,1]} ≤ B`, then `sup_{[0,1]} |D_k| ≤ C_m (A + B)` for every `k < m`, with
`C_m = sobolevInterpConst m`.

The Sobolev norm of van der Vaart and Wellner (2023), p. 228, is `max_{j ≤ m} ‖D_j f‖₂`; this
inequality, which the book neither states nor proves, shows that bounding `‖f‖₂` and `‖D_m f‖₂`
alone defines an equivalent norm.

Proof: `D_{m−1}` oscillates by at most `B` on `[0, 1]`, so each `D_k` is within `B` of its Taylor
polynomial at `0` (`abs_sub_taylorSum_le`). For `k = 0`, the moments `∫₀¹ x^i p(x) dx` of the
Taylor polynomial `p` are within `B` of those of `D₀`, hence bounded by `A + B`; inverting the
Hilbert matrix (`abs_le_of_abs_hilbertMatrix_mulVec_le`) bounds `|D_k(0)| ≤ m! H_m (A + B)`,
`H_m = hilbertInvBound m`, and the Taylor bound gives the claim. -/
theorem abs_le_sobolevInterpConst_mul {m : ℕ} {D : ℕ → ℝ → ℝ}
    (hd : ∀ j, j + 1 < m → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hrep : ∀ x ∈ Icc (0 : ℝ) 1, D (m - 1) x = D (m - 1) 0 + ∫ t in (0 : ℝ)..x, D m t)
    (hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1))) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h0 : eLpNorm (D 0) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal A)
    (hmB : eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal B)
    {k : ℕ} (hk : k < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |D k x| ≤ sobolevInterpConst m * (A + B) := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hosc : ∀ y ∈ Icc (0 : ℝ) 1, |D (m - 1) y - D (m - 1) 0| ≤ B := by
    intro y hy
    rw [hrep y hy, add_sub_cancel_left]
    exact abs_intervalIntegral_le_of_eLpNorm_le hmem hB hmB hy
  -- every `D k` is within `B` of its Taylor polynomial at `0`
  have htay : ∀ k < m, ∀ y ∈ Icc (0 : ℝ) 1,
      |D k y - taylorSum (fun i => D (k + i) 0) (m - k) y| ≤ B := by
    intro k hk y hy
    have hn : m - k = (m - 1 - k) + 1 := by omega
    have he : k + (m - 1 - k) = m - 1 := by omega
    rw [hn]
    have h := abs_sub_taylorSum_le (m - 1 - k) (g := fun j => D (k + j))
      (fun j hj z hz => by
        have := hd (k + j) (by omega) z hz
        simpa [add_assoc] using this)
      (L := B) (fun z hz => by simp only [he]; exact hosc z hz) y hy
    simpa using h
  -- the Taylor coefficients at `0`
  have hm : 0 < m := by omega
  set c : Fin m → ℝ := fun k => D k 0 / (k : ℕ).factorial with hc
  set p : ℝ → ℝ := taylorSum (fun i => D i 0) m with hp
  have hpc : ∀ y, p y = ∑ k, c k * y ^ (k : ℕ) := by
    intro y
    simp only [hp, taylorSum, hc, powDivFactorial]
    rw [← Fin.sum_univ_eq_sum_range (fun i => D i 0 * (y ^ i / (i.factorial : ℝ))) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hp0 : ∀ y ∈ Icc (0 : ℝ) 1, |p y - D 0 y| ≤ B := by
    intro y hy
    have := htay 0 hm y hy
    rw [abs_sub_comm]; simpa using this
  have hD0c : ContinuousOn (D 0) (Icc (0 : ℝ) 1) := continuousOn_of_sobolevChain hd hrep hmem hm
  have hD0m : AEStronglyMeasurable (D 0) μ := hD0c.aestronglyMeasurable measurableSet_Icc
  -- the moments of `p` are bounded by `A + B`
  have hmom : ∀ i : Fin m, |(hilbertMatrix m).mulVec c i| ≤ A + B := by
    intro i
    rw [hilbertMatrix_mulVec]
    simp_rw [← hpc]
    set u : ℝ → ℝ := fun y => y ^ (i : ℕ) * D 0 y with hu
    have hum : AEStronglyMeasurable u μ := (continuous_pow _).aestronglyMeasurable.mul hD0m
    have hule : eLpNorm u 2 μ ≤ ENNReal.ofReal A := by
      refine (eLpNorm_mono_ae hum
        (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)).trans h0
      simp only [hu, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)
    have humem : MemLp u 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hule.trans_lt ENNReal.ofReal_lt_top)
    have h1 : |∫ y in (0 : ℝ)..1, u y| ≤ A := abs_integral_zero_one_le_of_eLpNorm_le humem hA hule
    have hpi : IntervalIntegrable (fun y => y ^ (i : ℕ) * p y) volume 0 1 := by
      have : Continuous p := by
        show Continuous fun y => ∑ i ∈ Finset.range m, D i 0 * powDivFactorial i y
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_pow i).div_const _)
      exact (by fun_prop : Continuous fun y => y ^ (i : ℕ) * p y).intervalIntegrable _ _
    have h2 : |∫ y in (0 : ℝ)..1, (y ^ (i : ℕ) * p y - u y)| ≤ B := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
        (f := fun y => y ^ (i : ℕ) * p y - u y) fun y hy => by
          rw [uIoc_of_le zero_le_one] at hy
          have hy' : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
          simp only [hu, ← mul_sub, norm_mul, norm_pow, Real.norm_eq_abs,
            abs_of_nonneg hy'.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy'.1 hy'.2)).trans (hp0 y hy')
      simpa using this
    rw [intervalIntegral.integral_sub hpi (intervalIntegrable_of_memLp_Icc humem)] at h2
    calc |∫ y in (0 : ℝ)..1, y ^ (i : ℕ) * p y|
        = |(∫ y in (0 : ℝ)..1, u y) + ((∫ y in (0 : ℝ)..1, y ^ (i : ℕ) * p y) -
            ∫ y in (0 : ℝ)..1, u y)| := by rw [add_sub_cancel]
      _ ≤ |∫ y in (0 : ℝ)..1, u y| + |(∫ y in (0 : ℝ)..1, y ^ (i : ℕ) * p y) -
            ∫ y in (0 : ℝ)..1, u y| := abs_add_le _ _
      _ ≤ A + B := add_le_add h1 h2
  -- the values `D k 0`
  have hval : ∀ k < m, |D k 0| ≤ m.factorial * hilbertInvBound m * (A + B) := by
    intro k hk
    have h := abs_le_of_abs_hilbertMatrix_mulVec_le c hmom ⟨k, hk⟩
    have hkf : (0 : ℝ) < k.factorial := by positivity
    have hck : |c ⟨k, hk⟩| = |D k 0| / k.factorial := by
      simp only [hc, abs_div, abs_of_pos hkf]
    rw [hck, div_le_iff₀ hkf] at h
    have hfac : (k.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hk.le
    have hHB : 0 ≤ hilbertInvBound m * (A + B) := by
      have := hilbertInvBound_nonneg m; positivity
    calc |D k 0| ≤ hilbertInvBound m * (A + B) * k.factorial := h
      _ ≤ hilbertInvBound m * (A + B) * m.factorial := mul_le_mul_of_nonneg_left hfac hHB
      _ = _ := by ring
  -- conclusion
  have hT : |taylorSum (fun i => D (k + i) 0) (m - k) x| ≤
      m * (m.factorial * hilbertInvBound m * (A + B)) := by
    refine (abs_taylorSum_le _ _ hx).trans ?_
    calc ∑ i ∈ Finset.range (m - k), |D (k + i) 0|
        ≤ ∑ _i ∈ Finset.range (m - k), (m.factorial * hilbertInvBound m * (A + B)) :=
          Finset.sum_le_sum fun i hi => hval (k + i) (by simp at hi; omega)
      _ = (m - k : ℕ) * (m.factorial * hilbertInvBound m * (A + B)) := by simp
      _ ≤ m * (m.factorial * hilbertInvBound m * (A + B)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k) ?_
          have := hilbertInvBound_nonneg m; positivity
  have h1 := htay k hk x hx
  calc |D k x| ≤ |D k x - taylorSum (fun i => D (k + i) 0) (m - k) x| +
        |taylorSum (fun i => D (k + i) 0) (m - k) x| := by
        have := abs_add_le (D k x - taylorSum (fun i => D (k + i) 0) (m - k) x)
          (taylorSum (fun i => D (k + i) 0) (m - k) x)
        simpa using this
    _ ≤ B + m * (m.factorial * hilbertInvBound m * (A + B)) := add_le_add h1 hT
    _ ≤ sobolevInterpConst m * (A + B) := by
        have := hilbertInvBound_nonneg m
        have hmf : (0 : ℝ) ≤ m * m.factorial * hilbertInvBound m := by positivity
        simp only [sobolevInterpConst]
        nlinarith

/-- A chain of classical derivatives `D₀, …, D_m` on `[0, 1]` with `D_m ∈ L₂[0, 1]` satisfies
`D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m` on `[0, 1]` (fundamental theorem of calculus). -/
theorem sobolevChain_integral_rep {m : ℕ} (hm : 0 < m) {D : ℕ → ℝ → ℝ}
    (hd : ∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ x ∈ Icc (0 : ℝ) 1, D (m - 1) x = D (m - 1) 0 + ∫ t in (0 : ℝ)..x, D m t := by
  intro x hx
  have hm1 : m - 1 + 1 = m := by omega
  have hint : IntervalIntegrable (D m) volume 0 x :=
    (intervalIntegrable_of_memLp_Icc hmem).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := D (m - 1)) (f' := D m)
    (fun y hy => by
      rw [uIcc_of_le hx.1] at hy
      have := hd (m - 1) (by omega) y ⟨hy.1, hy.2.trans hx.2⟩
      rwa [hm1] at this) hint
  rw [hftc]; ring

/-- **Interpolation inequality, `L₂` form** (classical derivatives): for a chain
`D₀, …, D_m` on `[0, 1]`, `m ≥ 1`, with `‖D₀‖₂ ≤ A` and `‖D_m‖₂ ≤ B`, every
`‖D_k‖_{L₂[0,1]}`, `k ≤ m`, is at most `C_m (A + B)`, `C_m = sobolevInterpConst m`. -/
theorem eLpNorm_le_sobolevInterpConst_mul {m : ℕ} (hm : 0 < m) {D : ℕ → ℝ → ℝ}
    (hd : ∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1))) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h0 : eLpNorm (D 0) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal A)
    (hmB : eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal B)
    {k : ℕ} (hk : k ≤ m) :
    eLpNorm (D k) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (sobolevInterpConst m * (A + B)) := by
  have hd' : ∀ j, j + 1 < m → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x :=
    fun j hj => hd j (by omega)
  have hrep := sobolevChain_integral_rep hm hd hmem
  rcases hk.lt_or_eq with hk | rfl
  · exact eLpNorm_restrict_Icc_zero_one_le_of_abs_le
      ((continuousOn_of_sobolevChain hd' hrep hmem hk).aestronglyMeasurable measurableSet_Icc)
      fun x hx => abs_le_sobolevInterpConst_mul hd' hrep hmem hA hB h0 hmB hk hx
  · refine hmB.trans (ENNReal.ofReal_le_ofReal ?_)
    have := one_le_sobolevInterpConst k
    nlinarith

/-! ### The ball bounding `‖f‖₂` and `‖D_m f‖₂` only -/

/-- The Sobolev ball of integer order `m` and radius `M` on `[0, 1]` defined by the two norms
`‖f‖_{L₂[0,1]} ≤ M` and `‖D_m f‖_{L₂[0,1]} ≤ M` alone (classical derivatives as in
`sobolevBall`: `D_j` has derivative `D_{j+1}` at every point of `[0, 1]`, `j < m`). It contains
`sobolevBall m M`, and for `m ≥ 1` it is contained in `sobolevBall m (2 C_m M)`
(`sobolevPairBall_subset_sobolevBall`), so the norms `max_{j ≤ m} ‖D_j f‖₂` and
`‖f‖₂ + ‖D_m f‖₂` define the same balls up to constants. -/
def sobolevPairBall (m : ℕ) (M : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) ∧
    eLpNorm f 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
    eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M}

theorem sobolevBall_subset_sobolevPairBall (m : ℕ) (M : ℝ) :
    sobolevBall m M ⊆ sobolevPairBall m M := by
  rintro f ⟨D, rfl, hd, -, hb⟩
  exact ⟨D, rfl, hd, hb 0 (Nat.zero_le _), hb m le_rfl⟩

/-- **Equivalence of Sobolev norms** (`m ≥ 1`, `M ≥ 0`): bounds on `‖f‖₂` and `‖D_m f‖₂` by `M`
bound every `‖D_j f‖₂`, `j ≤ m`, by `2 C_m M` (`eLpNorm_le_sobolevInterpConst_mul`). -/
theorem sobolevPairBall_subset_sobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M) :
    sobolevPairBall m M ⊆ sobolevBall m (2 * sobolevInterpConst m * M) := by
  rintro f ⟨D, rfl, hd, h0, hmM⟩
  have hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hmM.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨D, rfl, hd, hmem, fun j hj => ?_⟩
  have h := eLpNorm_le_sobolevInterpConst_mul hm hd hmem hM hM h0 hmM hj
  convert h using 2; ring

theorem sobolevPairBall_subset_sobolevJumpBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M) :
    sobolevPairBall m M ⊆ sobolevJumpBall m (2 * sobolevInterpConst m * M) :=
  (sobolevPairBall_subset_sobolevBall hm hM).trans
    (sobolevBall_subset_sobolevJumpBall m
      (by have := one_le_sobolevInterpConst m; positivity))

/-- **Separated sets in the ball bounding `‖f‖₂` and `‖D_m f‖₂`** (Theorem 2.7.4 of van der Vaart
and Wellner 2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, classical
derivatives): the bound of `card_le_of_separated_sobolevJumpBall` with radius
`M' = 2 C_m M`. -/
theorem card_le_of_separated_sobolevPairBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevPairBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤ ((⌊4 * m * (2 * sobolevInterpConst m * M) / ε⌋₊ + 1 : ℕ) : ℝ) ^ m *
      (2 * √2 * Real.exp m) ^
        ⌈(2 ^ (3 * m + 4) * ((m + 1) * (2 * sobolevInterpConst m * M)) / ε) ^
          (1 / (m : ℝ))⌉₊ :=
  card_le_of_separated_sobolevJumpBall hm
    (by have := one_le_sobolevInterpConst m; positivity) hε
    (ht.trans (sobolevPairBall_subset_sobolevJumpBall hm hM.le)) hsep

/-- **Theorem 2.7.4 for the ball bounding `‖f‖₂` and `‖D_m f‖₂`**, packing-number form (van der
Vaart and Wellner 2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, classical
derivatives). -/
theorem lpPackingNumber_sobolevPairBall_le {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 2 (volume.restrict (Icc (0 : ℝ) 1)) (ENNReal.ofReal ε)
        (sobolevPairBall m M) ≤
      (⌊((⌊4 * m * (2 * sobolevInterpConst m * M) / ε⌋₊ + 1 : ℕ) : ℝ) ^ m *
        (2 * √2 * Real.exp m) ^
          ⌈(2 ^ (3 * m + 4) * ((m + 1) * (2 * sobolevInterpConst m * M)) / ε) ^
            (1 / (m : ℝ))⌉₊⌋₊ : ℕ) := by
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  exact Nat.le_floor (card_le_of_separated_sobolevPairBall hm hM hε hS hsep)

/-- **The order `(M/ε)^{1/m}` for the ball bounding `‖f‖₂` and `‖D_m f‖₂`** (Theorem 2.7.4 of van
der Vaart and Wellner 2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, classical
derivatives): for `0 < ε ≤ M`, every `ε`-separated subset `t` of `sobolevPairBall m M` in
`L₂[0, 1]` has `log #t ≤ K_m (2 C_m)^{1/m} (M/ε)^{1/m}`, with `K_m` the constant of
`log_card_le_of_separated_sobolevJumpBall` and `C_m = sobolevInterpConst m`. -/
theorem log_card_le_of_separated_sobolevPairBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) {t : Finset (ℝ → ℝ)}
    (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevPairBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Real.log t.card ≤ ((m : ℝ) ^ 2 * (4 * m + 1) ^ (1 / (m : ℝ)) +
      (m + Real.log (2 * √2)) * ((2 ^ (3 * m + 4) * (m + 1)) ^ (1 / (m : ℝ)) + 1)) *
        (2 * sobolevInterpConst m) ^ (1 / (m : ℝ)) * (M / ε) ^ (1 / (m : ℝ)) := by
  have hC := one_le_sobolevInterpConst m
  have hεM' : ε ≤ 2 * sobolevInterpConst m * M := by nlinarith
  have h := log_card_le_of_separated_sobolevJumpBall hm (by positivity) hε hεM'
    (ht.trans (sobolevPairBall_subset_sobolevJumpBall hm hM.le)) hsep
  have he : (2 * sobolevInterpConst m * M / ε) ^ (1 / (m : ℝ)) =
      (2 * sobolevInterpConst m) ^ (1 / (m : ℝ)) * (M / ε) ^ (1 / (m : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [he] at h
  calc Real.log t.card ≤ _ := h
    _ = _ := by ring

/-- Non-vacuity: `sobolevPairBall m M` is infinite for `M > 0`; it contains the linear functions
`x ↦ a x`, `|a| ≤ M`, through `sobolevBall m M`. -/
theorem sobolevPairBall_infinite (m : ℕ) {M : ℝ} (hM : 0 < M) :
    (sobolevPairBall m M).Infinite :=
  (sobolevBall_infinite m hM).mono (sobolevBall_subset_sobolevPairBall m M)

/-! ### Weak derivatives -/

/-- The Sobolev ball of integer order `m ≥ 1` and radius `M` on `[0, 1]` with a weak derivative
of top order: functions `f = D₀` with classical derivatives `D₁, …, D_{m−1}` on `[0, 1]` (`D_j`
has derivative `D_{j+1}` at every point of `[0, 1]`, `j + 1 < m`) such that
`D_{m−1}(x) = D_{m−1}(0) + ∫₀ˣ D_m` on `[0, 1]` for some `D_m ∈ L₂[0, 1]`, and
`‖f‖_{L₂[0,1]} ≤ M`, `‖D_m‖_{L₂[0,1]} ≤ M`. The integral representation says that `D_{m−1}` is
absolutely continuous on `[0, 1]` with derivative `D_m` almost everywhere
(`mem_weakSobolevBall_of_absolutelyContinuousOnInterval`); it represents the ball of radius `M`
of `W^{m,2}[0, 1]` in the norm `‖f‖₂ ∨ ‖D_m f‖₂` (the identification with weak-derivative Sobolev
functions is not formalized; see the module docstring). It contains `sobolevPairBall m M`
(`sobolevPairBall_subset_weakSobolevBall`) and functions without a classical derivative of order
`m` (`abs_sub_half_mem_weakSobolevBall`). -/
def weakSobolevBall (m : ℕ) (M : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ j, j + 1 < m → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, D (m - 1) x = D (m - 1) 0 + ∫ t in (0 : ℝ)..x, D m t) ∧
    eLpNorm f 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
    eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M}

theorem sobolevPairBall_subset_weakSobolevBall {m : ℕ} (hm : 0 < m) (M : ℝ) :
    sobolevPairBall m M ⊆ weakSobolevBall m M := by
  rintro f ⟨D, rfl, hd, h0, hmM⟩
  exact ⟨D, rfl, fun j hj => hd j (by omega),
    sobolevChain_integral_rep hm hd ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hmM.trans_lt ENNReal.ofReal_lt_top)), h0, hmM⟩

/-- **Absolutely continuous top derivative.** If `D₀ = f, …, D_{m−1}` is a chain of classical
derivatives on `[0, 1]` (`j + 1 < m`), `D_{m−1}` is absolutely continuous on `[0, 1]`, and
`‖f‖₂ ≤ M`, `‖(D_{m−1})'‖₂ ≤ M` for the almost everywhere derivative `(D_{m−1})'`, then
`f ∈ weakSobolevBall m M`. -/
theorem mem_weakSobolevBall_of_absolutelyContinuousOnInterval {m : ℕ} (hm : 0 < m) {M : ℝ}
    {D : ℕ → ℝ → ℝ}
    (hd : ∀ j, j + 1 < m → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hac : AbsolutelyContinuousOnInterval (D (m - 1)) 0 1)
    (h0 : eLpNorm (D 0) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M)
    (hmM : eLpNorm (deriv (D (m - 1))) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal M) :
    D 0 ∈ weakSobolevBall m M := by
  set D' : ℕ → ℝ → ℝ := fun j => if j = m then deriv (D (m - 1)) else D j with hD'
  have hD'j : ∀ j, j < m → D' j = D j := fun j hj => by simp [hD', hj.ne]
  refine ⟨D', hD'j 0 hm, fun j hj x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hD'j j (by omega), hD'j (j + 1) hj]; exact hd j hj x hx
  · have hm1 := hD'j (m - 1) (by omega)
    have hmm : D' m = deriv (D (m - 1)) := by simp [hD']
    rw [hm1, hmm]
    have hsub : uIcc (0 : ℝ) x ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2
    rw [(hac.mono hsub).integral_deriv_eq_sub]; ring
  · exact h0
  · have hmm : D' m = deriv (D (m - 1)) := by simp [hD']
    rw [hmm]; exact hmM

/-- The iterated primitives `P₀(x) = ∫₀ˣ u`, `P_{n+1}(x) = ∫₀ˣ P_n`. -/
noncomputable def iteratedPrimitive (u : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => ∫ t in (0 : ℝ)..x, u t
  | n + 1 => fun x => ∫ t in (0 : ℝ)..x, iteratedPrimitive u n t

theorem continuous_iteratedPrimitive {u : ℝ → ℝ} (hu : Integrable u) (n : ℕ) :
    Continuous (iteratedPrimitive u n) := by
  induction n with
  | zero => exact intervalIntegral.continuous_primitive (fun a b => hu.intervalIntegrable) 0
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun a b => ih.intervalIntegrable a b) 0

theorem hasDerivAt_iteratedPrimitive_succ {u : ℝ → ℝ} (hu : Integrable u) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedPrimitive u (n + 1)) (iteratedPrimitive u n x) x :=
  ((continuous_iteratedPrimitive hu n).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem abs_iteratedPrimitive_le {u : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..x, u t| ≤ δ) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, |iteratedPrimitive u n x| ≤ δ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := δ)
      (f := iteratedPrimitive u n) fun y hy => by
        rw [uIoc_of_le hx.1] at hy
        rw [Real.norm_eq_abs]; exact ih y ⟨hy.1.le, hy.2.trans hx.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
    exact this.trans (mul_le_of_le_one_right hδ hx.2)

/-- **Approximation by classical derivatives.** For `m ≥ 1` and `δ > 0`, every member `f` of
`weakSobolevBall m M` lies within `δ` in `L₂[0, 1]` of a member of `sobolevPairBall m (M + δ)`.

Proof: approximate `D_m` in `L₂[0, 1]` by a continuous `g`, `‖D_m − g‖₂ ≤ δ`; replace
`D_{m−1}` by `D_{m−1}(0) + ∫₀ˣ g` and `D_j`, `j < m − 1`, by `D_j − P_{m−1−j}`, where `P_n` are
the iterated primitives of `h = (D_m − g) 1_{[0,1]}`. The new chain has classical derivatives,
and the difference `f − f̃ = P_{m−1}` on `[0, 1]` is bounded by `∫₀¹ |h| ≤ δ`. -/
theorem exists_mem_sobolevPairBall_eLpNorm_sub_le {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ}
    (hf : f ∈ weakSobolevBall m M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ sobolevPairBall m (M + δ),
      eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal δ := by
  obtain ⟨D, rfl, hd, hrep, h0, hmM⟩ := hf
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hmem : MemLp (D m) 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hmM.trans_lt ENNReal.ofReal_lt_top)
  have : μ.Regular := Measure.Regular.restrict_of_measure_ne_top (by simp [Real.volume_Icc])
  obtain ⟨g, -, hgD, hgc, hgmem⟩ := hmem.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hδ).ne'
  set h : ℝ → ℝ := D m - g with hh
  have hhmem : MemLp h 2 μ := hmem.sub hgmem
  set h' : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator h with hh'
  have hh'int : Integrable h' :=
    IntegrableOn.integrable_indicator (hhmem.integrable one_le_two) measurableSet_Icc
  -- integrals over `[0, x] ⊆ [0, 1]`
  have hsub : ∀ x ∈ Icc (0 : ℝ) 1, uIcc (0 : ℝ) x ⊆ Icc 0 1 := fun x hx => by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have hII : ∀ {u : ℝ → ℝ}, MemLp u 2 μ → ∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable u volume 0 x :=
    fun hu x hx => (intervalIntegrable_of_memLp_Icc hu).mono_set (by
      rw [uIcc_of_le zero_le_one]; exact hsub x hx)
  have hP0 : ∀ x ∈ Icc (0 : ℝ) 1, iteratedPrimitive h' 0 x = ∫ t in (0 : ℝ)..x, h t := by
    intro x hx
    exact intervalIntegral.integral_congr fun y hy => by
      simp only [indicator_of_mem (hsub x hx hy)]
  have hkey : ∀ x ∈ Icc (0 : ℝ) 1,
      D (m - 1) x = (D (m - 1) 0 + ∫ t in (0 : ℝ)..x, g t) + iteratedPrimitive h' 0 x := by
    intro x hx
    rw [hrep x hx, hP0 x hx, hh, Pi.sub_def,
      intervalIntegral.integral_sub (hII hmem x hx) (hII hgmem x hx)]
    ring
  have hbd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedPrimitive h' n x| ≤ δ := by
    refine abs_iteratedPrimitive_le hδ.le fun x hx => ?_
    have := hP0 x hx
    simp only [iteratedPrimitive] at this
    rw [this]
    exact abs_intervalIntegral_le_of_eLpNorm_le hhmem hδ.le hgD hx
  -- the new chain
  set F : ℕ → ℝ → ℝ := fun j => if j + 1 < m then D j - iteratedPrimitive h' (m - 1 - j)
    else if j + 1 = m then fun y => D (m - 1) 0 + ∫ t in (0 : ℝ)..y, g t else g with hF
  have hFm : F m = g := by simp [hF]
  have hFlast : F (m - 1) = fun y => D (m - 1) 0 + ∫ t in (0 : ℝ)..y, g t := by
    simp [hF, show m - 1 + 1 = m by omega]
  have hFlow : ∀ j, j + 1 < m → F j = D j - iteratedPrimitive h' (m - 1 - j) := fun j hj => by
    simp [hF, hj]
  have hchain : ∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (F j) (F (j + 1) x) x := by
    intro j hj x hx
    by_cases hj1 : j + 1 < m
    · rw [hFlow j hj1]
      have hn : m - 1 - j = (m - 1 - (j + 1)) + 1 := by omega
      have hder := (hd j hj1 x hx).sub
        (hn ▸ hasDerivAt_iteratedPrimitive_succ hh'int (m - 1 - (j + 1)) x)
      convert hder using 1
      by_cases hj2 : j + 1 + 1 < m
      · rw [hFlow (j + 1) hj2]; rfl
      · have hjm : j + 1 = m - 1 := by omega
        rw [hjm, hFlast, show m - 1 - (m - 1) = 0 by omega]
        have := hkey x hx
        linarith
    · have hjm : j = m - 1 := by omega
      subst hjm
      rw [hFlast, show m - 1 + 1 = m by omega, hFm]
      exact ((hgc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  -- the difference `f − F₀`
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, D 0 x - F 0 x = iteratedPrimitive h' (m - 1) x := by
    intro x hx
    by_cases h1 : 1 < m
    · rw [hFlow 0 h1]; simp
    · have hm1 : m = 1 := by omega
      have := hkey x hx
      have hF0 : F 0 = F (m - 1) := by rw [hm1]
      rw [hF0, hFlast]
      rw [hm1] at this ⊢
      simp only [Nat.sub_self] at this ⊢
      linarith
  have hdiffae : D 0 - F 0 =ᵐ[μ] iteratedPrimitive h' (m - 1) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
      simp only [Pi.sub_apply]; exact hdiff x hx
  have hdist : eLpNorm (D 0 - F 0) 2 μ ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_congr_ae hdiffae]
    exact eLpNorm_restrict_Icc_zero_one_le_of_abs_le
      (continuous_iteratedPrimitive hh'int _).aestronglyMeasurable (hbd _)
  have hsum : ENNReal.ofReal M + ENNReal.ofReal δ ≤ ENNReal.ofReal (M + δ) := by
    rw [ENNReal.ofReal_add hM hδ.le]
  refine ⟨F 0, ⟨F, rfl, hchain, ?_, ?_⟩, hdist⟩
  · have : F 0 = D 0 - (D 0 - F 0) := by abel
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans ((add_le_add h0 hdist).trans hsum)
  · have : F m = D m - (D m - g) := by rw [hFm]; abel
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans ((add_le_add hmM hgD).trans hsum)

/-- **Separated sets in the weak Sobolev ball** (Theorem 2.7.4 of van der Vaart and Wellner
2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, weak derivative of order `m`):
an `ε`-separated subset of `weakSobolevBall m M` in `L₂[0, 1]` has at most as many members as
the bound of `card_le_of_separated_sobolevPairBall` for radius `M + ε/4` and separation `ε/2`.
Proof: move each member within `ε/4` into `sobolevPairBall m (M + ε/4)`
(`exists_mem_sobolevPairBall_eLpNorm_sub_le`); the images are `ε/2`-separated. -/
theorem card_le_of_separated_weakSobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ weakSobolevBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤
      ((⌊4 * m * (2 * sobolevInterpConst m * (M + ε / 4)) / (ε / 2)⌋₊ + 1 : ℕ) : ℝ) ^ m *
      (2 * √2 * Real.exp m) ^
        ⌈(2 ^ (3 * m + 4) * ((m + 1) * (2 * sobolevInterpConst m * (M + ε / 4))) / (ε / 2)) ^
          (1 / (m : ℝ))⌉₊ := by
  classical
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hap : ∀ f ∈ t, ∃ g ∈ sobolevPairBall m (M + ε / 4),
      eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal (ε / 4) := fun f hf =>
    exists_mem_sobolevPairBall_eLpNorm_sub_le hm hM.le (ht hf) (by positivity)
  choose! φ hφ hφd using hap
  have hsep' : ∀ f ∈ t, ∀ f' ∈ t, f ≠ f' →
      ENNReal.ofReal (ε / 2) < eLpNorm (φ f - φ f') 2 μ := by
    intro f hf f' hf' hne
    by_contra hX
    rw [not_lt] at hX
    have hsplit : f - f' = (f - φ f) + ((φ f - φ f') + (φ f' - f')) := by abel
    have h1 : eLpNorm (f - f') 2 μ ≤ ENNReal.ofReal ε := by
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add le_rfl (eLpNorm_add_le one_le_two)).trans ?_
      rw [eLpNorm_sub_comm (φ f') f']
      calc eLpNorm (f - φ f) 2 μ + (eLpNorm (φ f - φ f') 2 μ + eLpNorm (f' - φ f') 2 μ)
          ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4)) :=
            add_le_add (hφd f hf) (add_le_add hX (hφd f' hf'))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact absurd (hsep hf hf' hne) (not_lt.2 h1)
  have hinj : Set.InjOn φ t := by
    intro f hf f' hf' he
    by_contra hne
    have := hsep' f hf f' hf' hne
    rw [he, sub_self, eLpNorm_zero] at this
    exact absurd this (not_lt.2 bot_le)
  have hG : ((t.image φ : Finset _) : Set (ℝ → ℝ)) ⊆ sobolevPairBall m (M + ε / 4) := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
    exact hφ f hf
  have hGsep : ((t.image φ : Finset _) : Set (ℝ → ℝ)).Pairwise fun u v =>
      ENNReal.ofReal (ε / 2) < eLpNorm (u - v) 2 μ := by
    intro u hu v hv huv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hv
    exact hsep' f hf f' hf' fun h => huv (h ▸ rfl)
  have hcard := card_le_of_separated_sobolevPairBall hm (by positivity) (half_pos hε) hG hGsep
  rwa [Finset.card_image_of_injOn hinj] at hcard

/-- **Theorem 2.7.4 for the weak Sobolev ball**, packing-number form (van der Vaart and Wellner
2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, weak derivative of order `m`). -/
theorem lpPackingNumber_weakSobolevBall_le {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 2 (volume.restrict (Icc (0 : ℝ) 1)) (ENNReal.ofReal ε)
        (weakSobolevBall m M) ≤
      (⌊((⌊4 * m * (2 * sobolevInterpConst m * (M + ε / 4)) / (ε / 2)⌋₊ + 1 : ℕ) : ℝ) ^ m *
        (2 * √2 * Real.exp m) ^
          ⌈(2 ^ (3 * m + 4) * ((m + 1) * (2 * sobolevInterpConst m * (M + ε / 4))) /
            (ε / 2)) ^ (1 / (m : ℝ))⌉₊⌋₊ : ℕ) := by
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  exact Nat.le_floor (card_le_of_separated_weakSobolevBall hm hM hε hS hsep)

/-- **The order `(M/ε)^{1/m}` for the weak Sobolev ball** (Theorem 2.7.4 of van der Vaart and
Wellner 2023, p. 232; `d = 1`, `p = q = 2`, `L₂`, integer `α = m ≥ 1`, weak derivative of order
`m`): for `0 < ε ≤ M`, every `ε`-separated subset `t` of `weakSobolevBall m M` in `L₂[0, 1]` has
`log #t ≤ K_m (6 C_m)^{1/m} (M/ε)^{1/m}`, with `K_m` the constant of
`log_card_le_of_separated_sobolevJumpBall` and `C_m = sobolevInterpConst m`. Hence
`log D(ε, weakSobolevBall m M, L₂[0, 1]) ≲ (M/ε)^{1/m}`, the book's `(1/ε)^{d/α}`. -/
theorem log_card_le_of_separated_weakSobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) {t : Finset (ℝ → ℝ)}
    (ht : (t : Set (ℝ → ℝ)) ⊆ weakSobolevBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Real.log t.card ≤ ((m : ℝ) ^ 2 * (4 * m + 1) ^ (1 / (m : ℝ)) +
      (m + Real.log (2 * √2)) * ((2 ^ (3 * m + 4) * (m + 1)) ^ (1 / (m : ℝ)) + 1)) *
        (6 * sobolevInterpConst m) ^ (1 / (m : ℝ)) * (M / ε) ^ (1 / (m : ℝ)) := by
  classical
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hap : ∀ f ∈ t, ∃ g ∈ sobolevPairBall m (M + ε / 4),
      eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal (ε / 4) := fun f hf =>
    exists_mem_sobolevPairBall_eLpNorm_sub_le hm hM.le (ht hf) (by positivity)
  choose! φ hφ hφd using hap
  -- the same reduction as in `card_le_of_separated_weakSobolevBall`
  have hsep' : ∀ f ∈ t, ∀ f' ∈ t, f ≠ f' →
      ENNReal.ofReal (ε / 2) < eLpNorm (φ f - φ f') 2 μ := by
    intro f hf f' hf' hne
    by_contra hX
    rw [not_lt] at hX
    have hsplit : f - f' = (f - φ f) + ((φ f - φ f') + (φ f' - f')) := by abel
    have h1 : eLpNorm (f - f') 2 μ ≤ ENNReal.ofReal ε := by
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add le_rfl (eLpNorm_add_le one_le_two)).trans ?_
      rw [eLpNorm_sub_comm (φ f') f']
      calc eLpNorm (f - φ f) 2 μ + (eLpNorm (φ f - φ f') 2 μ + eLpNorm (f' - φ f') 2 μ)
          ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4)) :=
            add_le_add (hφd f hf) (add_le_add hX (hφd f' hf'))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact absurd (hsep hf hf' hne) (not_lt.2 h1)
  have hinj : Set.InjOn φ t := by
    intro f hf f' hf' he
    by_contra hne
    have := hsep' f hf f' hf' hne
    rw [he, sub_self, eLpNorm_zero] at this
    exact absurd this (not_lt.2 bot_le)
  have hG : ((t.image φ : Finset _) : Set (ℝ → ℝ)) ⊆ sobolevPairBall m (M + ε / 4) := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
    exact hφ f hf
  have hGsep : ((t.image φ : Finset _) : Set (ℝ → ℝ)).Pairwise fun u v =>
      ENNReal.ofReal (ε / 2) < eLpNorm (u - v) 2 μ := by
    intro u hu v hv huv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hv
    exact hsep' f hf f' hf' fun h => huv (h ▸ rfl)
  have hlog := log_card_le_of_separated_sobolevPairBall hm (by positivity) (half_pos hε)
    (by linarith) hG hGsep
  rw [Finset.card_image_of_injOn hinj] at hlog
  refine hlog.trans ?_
  have hC := one_le_sobolevInterpConst m
  have hq : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have h2 : (1 : ℝ) ≤ 2 * √2 := by
    have : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hK : 0 ≤ (m : ℝ) ^ 2 * (4 * m + 1) ^ (1 / (m : ℝ)) +
      (m + Real.log (2 * √2)) * ((2 ^ (3 * m + 4) * (m + 1)) ^ (1 / (m : ℝ)) + 1) := by
    have := Real.log_nonneg h2; positivity
  have hratio : (M + ε / 4) / (ε / 2) ≤ 3 * (M / ε) := by
    rw [div_le_iff₀ (by positivity)]
    have : 3 * (M / ε) * (ε / 2) = 3 * M / 2 := by field_simp
    rw [this]; linarith
  have hr : ((M + ε / 4) / (ε / 2)) ^ (1 / (m : ℝ)) ≤ (3 * (M / ε)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hratio hq
  have h6 : (6 * sobolevInterpConst m) ^ (1 / (m : ℝ)) * (M / ε) ^ (1 / (m : ℝ)) =
      (2 * sobolevInterpConst m) ^ (1 / (m : ℝ)) * (3 * (M / ε)) ^ (1 / (m : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [mul_assoc _ ((6 * sobolevInterpConst m) ^ (1 / (m : ℝ))), h6, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr (by positivity)) hK

/-! ### Non-vacuity of the weak ball -/

/-- The sign function `−1` on `(−∞, 1/2]`, `1` on `(1/2, ∞)`, the weak derivative of
`x ↦ |x − 1/2|`. -/
noncomputable def signHalf (x : ℝ) : ℝ := if x ≤ 1 / 2 then -1 else 1

theorem monotone_signHalf : Monotone signHalf := by
  intro a b hab
  simp only [signHalf]
  split_ifs <;> linarith

theorem abs_sub_half_eq_integral_signHalf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - 1 / 2| = |(0 : ℝ) - 1 / 2| + ∫ t in (0 : ℝ)..x, signHalf t := by
  have hlow : ∀ y, y ≤ 1 / 2 → 0 ≤ y →
      ∫ t in (0 : ℝ)..y, signHalf t = ∫ _t in (0 : ℝ)..y, (-1 : ℝ) := fun y hy hy0 =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hy0] at ht
      rw [signHalf, ite_eq_left (ht.2.trans hy)]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [hlow x h hx.1, intervalIntegral.integral_const, abs_of_nonpos (by linarith),
      abs_of_nonpos (by norm_num)]
    simp; ring
  · have hi : ∀ a b : ℝ, IntervalIntegrable signHalf volume a b := fun a b =>
      monotone_signHalf.intervalIntegrable
    have hhigh : ∫ t in (1 / 2 : ℝ)..x, signHalf t = ∫ _t in (1 / 2 : ℝ)..x, (1 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
        rw [uIoc_of_le h.le] at ht
        rw [signHalf, ite_eq_right (not_le.2 ht.1)])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) x),
      hlow (1 / 2) le_rfl (by norm_num), hhigh, intervalIntegral.integral_const,
      intervalIntegral.integral_const, abs_of_pos (by linarith), abs_of_nonpos (by norm_num)]
    simp

/-- **Non-vacuity with a genuinely weak derivative**: `x ↦ |x − 1/2|` lies in
`weakSobolevBall 1 1`, with weak derivative `signHalf`, although it is not differentiable at
`1/2` (`abs_sub_half_not_mem_sobolevPairBall`). -/
theorem abs_sub_half_mem_weakSobolevBall : (fun x : ℝ => |x - 1 / 2|) ∈ weakSobolevBall 1 1 := by
  set D : ℕ → ℝ → ℝ := fun j => if j = 0 then fun x => |x - 1 / 2| else signHalf with hD
  refine ⟨D, by simp [hD], fun j hj => by omega, fun x hx => ?_, ?_, ?_⟩
  · simp only [hD, Nat.sub_self, ite_true, one_ne_zero, ite_false]
    exact abs_sub_half_eq_integral_signHalf hx
  · exact eLpNorm_restrict_Icc_zero_one_le_of_abs_le
      (by fun_prop : Continuous fun x : ℝ => |x - 1 / 2|).aestronglyMeasurable
      fun x hx => by
        rw [abs_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  · have hD1 : D 1 = signHalf := by simp [hD]
    rw [hD1]
    exact eLpNorm_restrict_Icc_zero_one_le_of_abs_le
      monotone_signHalf.measurable.aestronglyMeasurable fun x _ => by
        simp only [signHalf]; split_ifs <;> norm_num

theorem abs_sub_half_not_mem_sobolevPairBall (M : ℝ) :
    (fun x : ℝ => |x - 1 / 2|) ∉ sobolevPairBall 1 M := by
  rintro ⟨D, hD0, hd, -, -⟩
  have h := (hd 0 zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩).differentiableAt
  rw [hD0] at h
  have h' : DifferentiableAt ℝ (fun x : ℝ => |x - 1 / 2|) (0 + 1 / 2) := by simpa using h
  have hg : DifferentiableAt ℝ (fun x : ℝ => x + 1 / 2) 0 :=
    differentiableAt_id.add_const (1 / 2 : ℝ)
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using h'.comp (0 : ℝ) hg

/-- Non-vacuity: `weakSobolevBall m M` is infinite for `m ≥ 1`, `M > 0`. -/
theorem weakSobolevBall_infinite {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M) :
    (weakSobolevBall m M).Infinite :=
  (sobolevPairBall_infinite m hM).mono (sobolevPairBall_subset_weakSobolevBall hm M)

end EmpiricalProcess
