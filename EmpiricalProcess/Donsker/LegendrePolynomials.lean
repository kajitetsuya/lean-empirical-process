/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Legendre polynomials: orthogonality, normalization and the differential equation

The shifted Legendre polynomials `L̃ₙ` on `[0, 1]` (`Polynomial.shiftedLegendre`, with
`n! L̃ₙ = Dⁿ (Xⁿ (1 − X)ⁿ)`), viewed as real polynomials (`realShiftedLegendre`), and the
Legendre polynomials `Pₙ(u) = L̃ₙ((1 − u)/2)` on `[−1, 1]` (`realLegendre`). Background for
van der Vaart and Wellner (2023), Example 2.13.5 and Problem 2.13.1 (pp. 326–327).

## Main results

* `integral_eval_mul_eval_shiftedLegendre_of_degree_lt`: `∫₀¹ L̃ₙ q = 0` for every real
  polynomial `q` of degree `< n`.
* `integral_eval_mul_eval_shiftedLegendre`: `∫₀¹ L̃ₘ L̃ₙ = δₘₙ/(2n + 1)`; so the
  `√(2n + 1) L̃ₙ` are orthonormal in `L₂[0, 1]`.
* `integral_eval_mul_eval_legendre`: `∫₋₁¹ Pₘ Pₙ = 2 δₘₙ/(2n + 1)`; so the book's
  `pₙ = √((2n + 1)/2) Pₙ` are orthonormal in `L₂[−1, 1]`.
* `derivative_X_mul_one_sub_X_mul_derivative_shiftedLegendre`: the differential equation
  `(X (1 − X) L̃ₙ′)′ = −n (n + 1) L̃ₙ` on `[0, 1]`, over any commutative ring.
* **Problem 2.13.1** (p. 327): `derivative_one_sub_X_sq_mul_derivative_legendre`
  (`((1 − u²) Pₙ′)′ = −n (n + 1) Pₙ`) and its pointwise form
  `eval_legendre_differential_equation` (`Pₙ″(u)(1 − u²) − 2u Pₙ′(u) = −n (n + 1) Pₙ(u)`).
* `integral_X_mul_one_sub_X_mul_derivative_shiftedLegendre`:
  `∫₀¹ x (1 − x) L̃ₘ′ L̃ₙ′ = δₘₙ n (n + 1)/(2n + 1)`, the display of Example 2.13.5 (p. 326)
  written on `[0, 1]`.
* Tools: integration by parts for polynomials on `[0, 1]`, repeated integration by parts
  against Rodrigues' formula, and the Beta integral `∫₀¹ xᵃ (1 − x)ᵇ dx = a! b!/(a + b + 1)!`.

## Deviations from the book

* The book defines `pⱼ` by Gram–Schmidt applied to `1, u, u², …` in `L₂[−1, 1]`. Here the
  polynomials are given explicitly (by their coefficients, equivalently Rodrigues' formula) and
  orthogonality and normalization are proved. An orthonormal system with `deg pₙ = n` is the
  Gram–Schmidt system up to the sign of each `pₙ`; the normalization `Pₙ(1) = 1` matches the
  book's listed `p₀, …, p₃`, and only `pₙ²` and products `pₙ(s) pₙ(t)` enter Example 2.13.5.
* The book proves Problem 2.13.1 from orthogonality (its hint). Here the differential equation is
  proved by comparing coefficients, and orthogonality comes from Rodrigues' formula, so neither
  depends on the other. The equation is stated for `Pₙ`; it is linear, so it holds for
  `pₙ = √((2n + 1)/2) Pₙ`.
* Relation to the book's functions on `[0, 1]`: `Pⱼ(2t − 1) = (−1)ʲ L̃ⱼ(t)`
  (`eval_realLegendre_two_mul_sub_one`), so `√2 pⱼ(2t − 1) = (−1)ʲ √(2j + 1) L̃ⱼ(t)`.
-/

namespace EmpiricalProcess

open Polynomial MeasureTheory intervalIntegral Nat

/-! ### Integration of polynomials over `[0, 1]` -/

/-- `∫₀¹ p′ = p(1) − p(0)` for a real polynomial. -/
theorem integral_eval_derivative (p : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (derivative p).eval x = p.eval 1 - p.eval 0 :=
  integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)

/-- Integration by parts for polynomials on `[0, 1]`:
`∫₀¹ p′ q = p(1) q(1) − p(0) q(0) − ∫₀¹ p q′`. -/
theorem integral_eval_derivative_mul (p q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (derivative p * q).eval x =
      (p * q).eval 1 - (p * q).eval 0 - ∫ x in (0 : ℝ)..1, (p * derivative q).eval x := by
  rw [← integral_eval_derivative (p * q), derivative_mul]
  simp only [eval_add]
  rw [integral_add ((derivative p * q).continuous.intervalIntegrable _ _)
    ((p * derivative q).continuous.intervalIntegrable _ _)]
  simp only [eval_mul]
  ring

/-- `∫₀¹ (p + q) = ∫₀¹ p + ∫₀¹ q` for real polynomials. -/
theorem integral_eval_add (p q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (p + q).eval x =
      (∫ x in (0 : ℝ)..1, p.eval x) + ∫ x in (0 : ℝ)..1, q.eval x := by
  simp only [eval_add]
  exact integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)

/-- `∫₀¹ c p = c ∫₀¹ p` for a real polynomial. -/
theorem integral_eval_C_mul (c : ℝ) (p : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (C c * p).eval x = c * ∫ x in (0 : ℝ)..1, p.eval x := by
  simp only [eval_mul, eval_C]
  exact integral_const_mul c _

/-- **Repeated integration by parts.** If `R, R′, …, R^{(n-1)}` vanish at `0` and `1`, then
`∫₀¹ R^{(n)} q = (−1)ⁿ ∫₀¹ R q^{(n)}` for every real polynomial `q`. -/
theorem integral_eval_iterate_derivative_mul {R : ℝ[X]} {n : ℕ}
    (hR : ∀ k < n, (derivative^[k] R).eval 0 = 0 ∧ (derivative^[k] R).eval 1 = 0) (q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (derivative^[n] R * q).eval x =
      (-1) ^ n * ∫ x in (0 : ℝ)..1, (R * derivative^[n] q).eval x := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have hRn := hR n n.lt_succ_self
    rw [Function.iterate_succ_apply', integral_eval_derivative_mul, eval_mul, eval_mul, hRn.1,
      hRn.2, zero_mul, zero_mul, ih (fun k hk => hR k (hk.trans n.lt_succ_self)),
      Function.iterate_succ_apply]
    ring

/-- The Beta integral `∫₀¹ xᵃ (1 − x)ᵇ dx = a! b!/(a + b + 1)!`, in the form
`(a + b + 1)! ∫₀¹ xᵃ (1 − x)ᵇ dx = a! b!`. -/
theorem factorial_mul_integral_pow_mul_one_sub_pow (a b : ℕ) :
    ((a + b + 1)! : ℝ) * ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b = (a ! : ℝ) * b ! := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero, add_zero, factorial_zero,
      Nat.cast_one]
    rw [factorial_succ]
    push_cast
    field_simp
  | succ b ih =>
    have key := integral_eval_derivative_mul (X ^ (a + 1)) ((1 - X) ^ (b + 1))
    have e1 : ∀ x : ℝ, (derivative (X ^ (a + 1)) * (1 - X) ^ (b + 1) : ℝ[X]).eval x =
        ((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1)) := fun x => by
      simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
        add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
      ring
    have e2 : ∀ x : ℝ, (X ^ (a + 1) * derivative ((1 - X) ^ (b + 1)) : ℝ[X]).eval x =
        -(((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b)) := fun x => by
      simp only [derivative_pow, derivative_sub, derivative_one, derivative_X, eval_mul,
        eval_C, eval_pow, eval_X, eval_sub, eval_one, add_tsub_cancel_right, Nat.cast_add,
        Nat.cast_one, zero_sub, eval_neg]
      ring
    simp only [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      eval_mul, eval_pow, eval_X, eval_sub, eval_one, sub_self, one_pow, mul_one, ne_eq,
      add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero, sub_neg_eq_add] at key
    have ih' := ih (a + 1)
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring] at ih'
    have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hJ : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ((b : ℝ) + 1) / ((a : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      field_simp
      linarith
    rw [hJ, mul_left_comm, ih', factorial_succ a, factorial_succ b]
    push_cast
    field_simp

/-! ### The differential equation -/

/-- The coefficient identity behind the differential equation:
`(k+1)² C(n, k+1) C(n+k+1, n) = (n − k)(n + k + 1) C(n, k) C(n+k, n)` in `ℤ`. -/
theorem choose_identity_shiftedLegendre (n k : ℕ) :
    ((k : ℤ) + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose n) =
      ((n : ℤ) - k) * ((n : ℤ) + k + 1) * (n.choose k * (n + k).choose n) := by
  rcases le_or_gt k n with hk | hk
  · have hA := Nat.choose_succ_right_eq n k
    have hB := Nat.add_one_mul_choose_eq (n + k) k
    rw [← Nat.choose_symm_add (a := n) (b := k)] at hB
    rw [show n + k + 1 = n + (k + 1) by ring, ← Nat.choose_symm_add] at hB
    have hA' : ((n.choose (k + 1) : ℤ)) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) hA
      push_cast [Nat.cast_sub hk] at this
      exact this
    have hB' : ((n : ℤ) + k + 1) * ((n + k).choose n : ℤ) =
        ((n + (k + 1)).choose n : ℤ) * ((k : ℤ) + 1) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) hB
      push_cast at this
      exact this
    linear_combination ((n + (k + 1)).choose n : ℤ) * ((k : ℤ) + 1) * hA' -
      ((n.choose k : ℤ) * ((n : ℤ) - k)) * hB'
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- **The differential equation of the shifted Legendre polynomials** over `ℤ`:
`(X (1 − X) L̃ₙ′)′ = −n (n + 1) L̃ₙ`. -/
theorem derivative_X_mul_one_sub_X_mul_derivative_shiftedLegendre_int (n : ℕ) :
    derivative (X * (1 - X) * derivative (shiftedLegendre n)) =
      -(C ((n : ℤ) * (n + 1)) * shiftedLegendre n) := by
  ext k
  have hsplit : (X * (1 - X) * derivative (shiftedLegendre n) : ℤ[X]) =
      X * derivative (shiftedLegendre n) - X * (X * derivative (shiftedLegendre n)) := by ring
  have hXX : (X * (X * derivative (shiftedLegendre n))).coeff (k + 1) =
      (shiftedLegendre n).coeff k * k := by
    rw [coeff_X_mul]
    rcases k with _ | m
    · simp
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [coeff_derivative, hsplit, coeff_sub, coeff_X_mul, hXX, coeff_derivative, coeff_neg,
    coeff_C_mul, coeff_shiftedLegendre, coeff_shiftedLegendre]
  have h := choose_identity_shiftedLegendre n k
  linear_combination (-(-1 : ℤ) ^ k) * h

/-- **The differential equation of the shifted Legendre polynomials**, over any commutative
ring: `(X (1 − X) L̃ₙ′)′ = −n (n + 1) L̃ₙ`. -/
theorem derivative_X_mul_one_sub_X_mul_derivative_shiftedLegendre {R : Type*} [CommRing R]
    (n : ℕ) :
    derivative (X * (1 - X) * derivative ((shiftedLegendre n).map (Int.castRingHom R))) =
      -(C ((n : R) * (n + 1)) * (shiftedLegendre n).map (Int.castRingHom R)) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R))
    (derivative_X_mul_one_sub_X_mul_derivative_shiftedLegendre_int n)
  simpa [derivative_map, Polynomial.map_mul, Polynomial.map_sub] using h

/-! ### Orthogonality and normalization on `[0, 1]` -/

/-- The shifted Legendre polynomial `L̃ₙ` as a real polynomial. -/
noncomputable def realShiftedLegendre (n : ℕ) : ℝ[X] :=
  (shiftedLegendre n).map (Int.castRingHom ℝ)

/-- Rodrigues' formula over `ℝ`: `n! L̃ₙ = Dⁿ (Xⁿ (1 − X)ⁿ)`. -/
theorem factorial_mul_realShiftedLegendre (n : ℕ) :
    (n ! : ℝ[X]) * realShiftedLegendre n = derivative^[n] (X ^ n * (1 - X) ^ n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at h
  exact h

/-- The coefficients of `L̃ₙ`: `[Xᵏ] L̃ₙ = (−1)ᵏ C(n, k) C(n + k, n)`. -/
theorem coeff_realShiftedLegendre (n k : ℕ) :
    (realShiftedLegendre n).coeff k = (-1) ^ k * n.choose k * (n + k).choose n := by
  rw [realShiftedLegendre, coeff_map, coeff_shiftedLegendre]
  simp

/-- `L̃ₙ` has degree `n`. -/
theorem natDegree_realShiftedLegendre (n : ℕ) : (realShiftedLegendre n).natDegree = n := by
  rw [realShiftedLegendre, natDegree_map_eq_of_injective (RingHom.injective_int _),
    natDegree_shiftedLegendre]

/-- The derivatives `Dᵏ (Xⁿ (1 − X)ⁿ)`, `k < n`, vanish at `0` and `1`. -/
theorem eval_iterate_derivative_rodrigues {n k : ℕ} (hk : k < n) :
    (derivative^[k] (X ^ n * (1 - X) ^ n : ℝ[X])).eval 0 = 0 ∧
      (derivative^[k] (X ^ n * (1 - X) ^ n : ℝ[X])).eval 1 = 0 := by
  constructor
  · obtain ⟨r, hr⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd (q := (X : ℝ[X])) k
      (dvd_mul_right (X ^ n) ((1 - X) ^ n))
    rw [hr, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · obtain ⟨r, hr⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd (q := (1 - X : ℝ[X])) k
      (dvd_mul_left ((1 - X) ^ n) (X ^ n))
    rw [hr, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega),
      zero_mul]

/-- `n! ∫₀¹ L̃ₙ q = (−1)ⁿ ∫₀¹ Xⁿ (1 − X)ⁿ q⁽ⁿ⁾` for every real polynomial `q`. -/
theorem factorial_mul_integral_realShiftedLegendre_mul (n : ℕ) (q : ℝ[X]) :
    (n ! : ℝ) * ∫ x in (0 : ℝ)..1, (realShiftedLegendre n * q).eval x =
      (-1) ^ n * ∫ x in (0 : ℝ)..1, (X ^ n * (1 - X) ^ n * derivative^[n] q).eval x := by
  rw [← integral_eval_iterate_derivative_mul (fun k hk => eval_iterate_derivative_rodrigues hk),
    ← factorial_mul_realShiftedLegendre, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp [mul_assoc]

/-- **Orthogonality to lower degrees**: `∫₀¹ L̃ₙ q = 0` for every real polynomial `q` of degree
less than `n`. -/
theorem integral_eval_mul_eval_shiftedLegendre_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ x in (0 : ℝ)..1, (realShiftedLegendre n).eval x * q.eval x = 0 := by
  have h := factorial_mul_integral_realShiftedLegendre_mul n q
  rw [iterate_derivative_eq_zero_of_degree_lt hq, mul_zero] at h
  simp only [eval_mul, eval_zero, mul_zero, intervalIntegral.integral_zero] at h
  simpa [(n.factorial_pos).ne'] using h

/-- `Dⁿ L̃ₙ = n! (−1)ⁿ C(2n, n)`, the constant `n!` times the leading coefficient. -/
theorem iterate_derivative_realShiftedLegendre_self (n : ℕ) :
    derivative^[n] (realShiftedLegendre n) = C ((n ! : ℝ) * ((-1) ^ n * (2 * n).choose n)) := by
  rw [eq_C_of_natDegree_le_zero (p := derivative^[n] (realShiftedLegendre n))
    ((natDegree_iterate_derivative _ n).trans (by rw [natDegree_realShiftedLegendre]; simp)),
    coeff_iterate_derivative, zero_add, coeff_realShiftedLegendre, Nat.descFactorial_self,
    nsmul_eq_mul, Nat.choose_self, two_mul]
  simp

/-- **Normalization**: `∫₀¹ L̃ₙ² = 1/(2n + 1)`. -/
theorem integral_sq_eval_shiftedLegendre (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (realShiftedLegendre n).eval x ^ 2 = 1 / (2 * n + 1) := by
  have h := factorial_mul_integral_realShiftedLegendre_mul n (realShiftedLegendre n)
  rw [iterate_derivative_realShiftedLegendre_self] at h
  have hB := factorial_mul_integral_pow_mul_one_sub_pow n n
  have e : ∀ x : ℝ, (X ^ n * (1 - X) ^ n *
      C ((n ! : ℝ) * ((-1) ^ n * (2 * n).choose n))).eval x =
      ((n ! : ℝ) * ((-1) ^ n * (2 * n).choose n)) * (x ^ n * (1 - x) ^ n) := fun x => by
    simp; ring
  simp only [e, intervalIntegral.integral_const_mul, eval_mul] at h
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hc
  have hc' : ((2 * n).choose n : ℝ) * n ! * n ! = (2 * n)! := by exact_mod_cast hc
  have hf : ((n + n + 1)! : ℝ) = (2 * n + 1) * (2 * n)! := by
    rw [show n + n + 1 = 2 * n + 1 by ring, factorial_succ]; push_cast; ring
  rw [hf] at hB
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n)! : ℝ) ≠ 0 := by positivity
  have hsq : ∫ x in (0 : ℝ)..1, (realShiftedLegendre n).eval x ^ 2 =
      ∫ x in (0 : ℝ)..1, (realShiftedLegendre n).eval x * (realShiftedLegendre n).eval x := by
    simp_rw [sq]
  rw [hsq]
  have h1 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hC : ((2 * n).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n ≤ 2 * n by omega)).ne'
  have hJ : ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n =
      (n ! : ℝ) * n ! / ((2 * n + 1) * (2 * n)!) := by
    rw [eq_div_iff (by positivity)]; linarith
  apply mul_left_cancel₀ hn
  rw [h, hJ, ← hc']
  calc (-1 : ℝ) ^ n * (n ! * ((-1) ^ n * ((2 * n).choose n : ℝ)) *
        (n ! * n ! / ((2 * n + 1) * (((2 * n).choose n : ℝ) * n ! * n !))))
      = ((-1 : ℝ) ^ n * (-1) ^ n) * (n ! * ((2 * n).choose n : ℝ) *
        (n ! * n ! / ((2 * n + 1) * (((2 * n).choose n : ℝ) * n ! * n !)))) := by ring
    _ = n ! * (1 / (2 * n + 1)) := by
      rw [h1, one_mul]
      field_simp

/-- `L̃ₙ` has degree at most `n`, as a `WithBot ℕ`-valued degree. -/
theorem degree_realShiftedLegendre_le (n : ℕ) : (realShiftedLegendre n).degree ≤ n :=
  degree_le_natDegree.trans (by rw [natDegree_realShiftedLegendre])

/-- **Orthogonality and normalization on `[0, 1]`**: `∫₀¹ L̃ₘ L̃ₙ = δₘₙ/(2n + 1)`. -/
theorem integral_eval_mul_eval_shiftedLegendre (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, (realShiftedLegendre m).eval x * (realShiftedLegendre n).eval x =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  split_ifs with h
  · subst h; simp_rw [← sq]; exact integral_sq_eval_shiftedLegendre m
  rcases lt_or_gt_of_ne h with h | h
  · simp_rw [mul_comm ((realShiftedLegendre m).eval _)]
    exact integral_eval_mul_eval_shiftedLegendre_of_degree_lt
      ((degree_realShiftedLegendre_le m).trans_lt (by exact_mod_cast h))
  · exact integral_eval_mul_eval_shiftedLegendre_of_degree_lt
      ((degree_realShiftedLegendre_le n).trans_lt (by exact_mod_cast h))

/-- The differential equation for `L̃ₙ` over `ℝ`. -/
theorem derivative_X_mul_one_sub_X_mul_derivative_realShiftedLegendre (n : ℕ) :
    derivative (X * (1 - X) * derivative (realShiftedLegendre n)) =
      -(C ((n : ℝ) * (n + 1)) * realShiftedLegendre n) :=
  derivative_X_mul_one_sub_X_mul_derivative_shiftedLegendre n

/-- **The weighted orthogonality of the derivatives** (the computation in Example 2.13.5,
p. 326, written on `[0, 1]`): `∫₀¹ x (1 − x) L̃ₘ′(x) L̃ₙ′(x) dx = δₘₙ n (n + 1)/(2n + 1)`.
Integration by parts and the differential equation reduce it to `∫₀¹ L̃ₘ L̃ₙ`. -/
theorem integral_X_mul_one_sub_X_mul_derivative_shiftedLegendre (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (1 - x) * (derivative (realShiftedLegendre m)).eval x *
        (derivative (realShiftedLegendre n)).eval x =
      if m = n then (n : ℝ) * (n + 1) / (2 * n + 1) else 0 := by
  have key := integral_eval_derivative_mul (X * (1 - X) * derivative (realShiftedLegendre n))
    (realShiftedLegendre m)
  rw [derivative_X_mul_one_sub_X_mul_derivative_realShiftedLegendre] at key
  simp only [eval_mul, eval_neg, eval_C, eval_X, eval_sub, eval_one, sub_self, mul_zero,
    zero_mul, sub_zero, neg_mul, intervalIntegral.integral_neg] at key
  have e : ∀ x : ℝ, x * (1 - x) * (derivative (realShiftedLegendre m)).eval x *
      (derivative (realShiftedLegendre n)).eval x =
      x * (1 - x) * (derivative (realShiftedLegendre n)).eval x *
        (derivative (realShiftedLegendre m)).eval x := fun x => by ring
  have e2 : ∀ x : ℝ, (n : ℝ) * (n + 1) * (realShiftedLegendre n).eval x *
      (realShiftedLegendre m).eval x = (n : ℝ) * (n + 1) *
        ((realShiftedLegendre m).eval x * (realShiftedLegendre n).eval x) := fun x => by ring
  simp_rw [e]
  rw [show (∫ x in (0 : ℝ)..1, x * (1 - x) * (derivative (realShiftedLegendre n)).eval x *
      (derivative (realShiftedLegendre m)).eval x) =
      ∫ x in (0 : ℝ)..1, (n : ℝ) * (n + 1) * (realShiftedLegendre n).eval x *
        (realShiftedLegendre m).eval x by linarith, funext e2,
    intervalIntegral.integral_const_mul, integral_eval_mul_eval_shiftedLegendre]
  split_ifs
  · rw [mul_one_div]
  · rw [mul_zero]

/-- The reflection `L̃ₙ(1 − x) = (−1)ⁿ L̃ₙ(x)`. -/
theorem eval_realShiftedLegendre_one_sub (n : ℕ) (x : ℝ) :
    (realShiftedLegendre n).eval (1 - x) = (-1) ^ n * (realShiftedLegendre n).eval x := by
  have h := shiftedLegendre_eval_symm n x
  simp only [aeval_def, algebraMap_int_eq] at h
  simp only [realShiftedLegendre, eval_map]
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-! ### Legendre polynomials on `[−1, 1]` -/

/-- The Legendre polynomial `Pₙ(u) = L̃ₙ((1 − u)/2)` on `[−1, 1]` (so `Pₙ(1) = 1`). -/
noncomputable def realLegendre (n : ℕ) : ℝ[X] :=
  (realShiftedLegendre n).comp (C (1 / 2) * (1 - X))

/-- `Pₙ(2t − 1) = L̃ₙ(1 − t) = (−1)ⁿ L̃ₙ(t)`. -/
theorem eval_realLegendre_two_mul_sub_one (n : ℕ) (t : ℝ) :
    (realLegendre n).eval (2 * t - 1) = (-1) ^ n * (realShiftedLegendre n).eval t := by
  rw [realLegendre, eval_comp, ← eval_realShiftedLegendre_one_sub]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]
  ring

/-- `∫₋₁¹ g((1 − u)/2) du = 2 ∫₀¹ g`. -/
theorem integral_comp_one_sub_div_two (g : ℝ → ℝ) :
    ∫ u in (-1 : ℝ)..1, g ((1 - u) / 2) = 2 * ∫ t in (0 : ℝ)..1, g t := by
  have h := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) g
    (show (-1 / 2 : ℝ) ≠ 0 by norm_num) (1 / 2)
  have e : (fun u : ℝ => g ((1 - u) / 2)) = fun u => g (-1 / 2 * u + 1 / 2) := by
    funext u; congr 1; ring
  rw [e, h, intervalIntegral.integral_symm]
  norm_num

/-- **Orthogonality and normalization on `[−1, 1]`**: `∫₋₁¹ Pₘ Pₙ = 2 δₘₙ/(2n + 1)`, so the
`pₙ = √((2n + 1)/2) Pₙ` are orthonormal in `L₂[−1, 1]` (the system of Example 2.13.5, p. 326). -/
theorem integral_eval_mul_eval_legendre (m n : ℕ) :
    ∫ u in (-1 : ℝ)..1, (realLegendre m).eval u * (realLegendre n).eval u =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  have h := integral_comp_one_sub_div_two
    (fun t => (realShiftedLegendre m).eval t * (realShiftedLegendre n).eval t)
  have e : ∀ u : ℝ, (realLegendre m).eval u * (realLegendre n).eval u =
      (realShiftedLegendre m).eval ((1 - u) / 2) * (realShiftedLegendre n).eval ((1 - u) / 2) :=
    fun u => by
      simp only [realLegendre, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
      ring_nf
  simp_rw [e]
  rw [h, integral_eval_mul_eval_shiftedLegendre]
  split_ifs <;> ring

/-- **Problem 2.13.1** (p. 327): the Legendre polynomials satisfy
`((1 − u²) Pₙ′)′ = −n (n + 1) Pₙ`, i.e. `Pₙ″(u)(1 − u²) − 2u Pₙ′(u) = −n (n + 1) Pₙ(u)`. The
book states it for the orthonormalized `pₙ = √((2n + 1)/2) Pₙ`; the equation is linear, so it
holds for every multiple. -/
theorem derivative_one_sub_X_sq_mul_derivative_legendre (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (realLegendre n)) =
      -(C ((n : ℝ) * (n + 1)) * realLegendre n) := by
  set q : ℝ[X] := C (1 / 2) * (1 - X) with hq_def
  have hq : derivative q = C (-1 / 2) := by
    rw [hq_def, derivative_C_mul, derivative_sub, derivative_one, derivative_X]
    apply Polynomial.funext; intro x; simp; ring
  have h1 : (1 - X ^ 2) * derivative (realLegendre n) =
      C (-2) * (X * (1 - X) * derivative (realShiftedLegendre n)).comp q := by
    rw [realLegendre, derivative_comp, hq]
    apply Polynomial.funext; intro x
    simp only [hq_def, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_comp]
    ring
  rw [h1, derivative_C_mul, derivative_comp, hq,
    derivative_X_mul_one_sub_X_mul_derivative_realShiftedLegendre, realLegendre]
  apply Polynomial.funext; intro x
  simp only [hq_def, eval_mul, eval_neg, eval_C, eval_comp, eval_sub, eval_one, eval_X]
  ring

/-- Problem 2.13.1 (p. 327) in the book's pointwise form:
`Pₙ″(u)(1 − u²) − 2u Pₙ′(u) = −n (n + 1) Pₙ(u)`. -/
theorem eval_legendre_differential_equation (n : ℕ) (u : ℝ) :
    (derivative (derivative (realLegendre n))).eval u * (1 - u ^ 2) -
        2 * u * (derivative (realLegendre n)).eval u =
      -((n : ℝ) * (n + 1)) * (realLegendre n).eval u := by
  have h := congrArg (eval u) (derivative_one_sub_X_sq_mul_derivative_legendre n)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, eval_add,
    eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_neg, zero_sub] at h
  push_cast at h
  linear_combination h

end EmpiricalProcess
