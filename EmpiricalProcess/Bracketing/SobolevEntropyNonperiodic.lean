/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.ZetaValues
import EmpiricalProcess.Bracketing.SobolevEntropy

/-!
# Entropy of non-periodic Sobolev balls `W^{m,2}[0, 1]` (§2.7.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.2,
Theorem 2.7.4 (p. 232), for `d = 1`, `p = q = 2`, `τ = 2` (the `L_τ` norm of the book),
integer smoothness `α = m ≥ 1`, on the interval `[0, 1]` without periodic boundary conditions:
`log D(ε, W^{m,2}-ball, L₂[0, 1]) ≲ (M/ε)^{1/m}`.

## Method

For `f` with derivatives `D₀ = f, …, D_m` on `[0, 1]`, let `J_j = D_j(1) − D_j(0)`, `j < m`. The
function `P = ∑_{j<m} J_j B_{j+1}/(j + 1)!` (Bernoulli polynomials) has derivatives with the same
jumps, since `(B_k/k!)' = B_{k−1}/(k − 1)!` and `B_k(1) − B_k(0) = [k = 1]`; so `f − P` is in the
periodic Sobolev ball, whose entropy is `card_le_of_separated_periodicSobolevBall`. Since
`|B_k/k!| ≤ 1` on `[0, 1]`, `P` depends `1`-Lipschitz (in sup norm) on the jump vector
`J ∈ [−M, M]^m`; a grid on this box adds `m log(4mM/ε + 1)` to the entropy, which is of lower
order. The jumps are bounded by `|J_j| = |∫₀¹ D_{j+1}| ≤ ‖D_{j+1}‖₂`.

## Main results

* `abs_scaledBernoulliFun_le_one`: `|B_k(x)/k!| ≤ 1` on `[0, 1]`.
* `sub_periodicCorrection_mem_periodicSobolevBall`: periodization by Bernoulli polynomials.
* `sobolevBall` (the book's ball: `‖D_j f‖₂ ≤ M` for all `j ≤ m`), `sobolevJumpBall` (bounds on
  `‖f‖₂`, `‖D_m f‖₂` and the jumps only) and `sobolevBall_subset_sobolevJumpBall`.
* `card_le_of_separated_sobolevJumpBall`, `card_le_of_separated_sobolevBall`,
  `lpPackingNumber_sobolevJumpBall_le`: **Theorem 2.7.4 for non-periodic Sobolev balls**, with
  explicit constants: at most `(⌊4mM/ε⌋ + 1)^m (2√2 e^m)^K` points with pairwise `L₂[0, 1]`
  distances `> ε`, `K = ⌈(2^{3m+4} (m + 1) M/ε)^{1/m}⌉`.
* `log_card_le_of_separated_sobolevJumpBall`: the order, `log D(ε) ≤ C_m (M/ε)^{1/m}` for
  `0 < ε ≤ M`, with an explicit `C_m`.
* `linear_mem_sobolevBall`, `linear_not_mem_periodicSobolevBall`, `sobolevBall_infinite`:
  non-vacuity, with non-periodic members.

## Deviations from the book

* Only `d = 1`, the Hilbert case `p = q = 2`, `τ = 2` (the `L_τ` norm of the book) and integer
  smoothness; the book's Theorem 2.7.4 covers Besov spaces on bounded Lipschitz domains in
  `ℝ^d` through wavelets.
* The book states Theorem 2.7.4 for Besov balls; Sobolev balls enter through
  `W^α_2(X) = B^α_{2,2}(X)` with equivalent norms (p. 231), so the order `(1/ε)^{d/α}` applies
  to them.
* Classical derivatives: `D_{m−1}` is differentiable at every point of `[0, 1]` with derivative
  `D_m ∈ L₂[0, 1]`. The ball with a weak top derivative (`D_{m−1}` absolutely continuous) is
  treated in `Bracketing/SobolevInterpolation.lean` (`weakSobolevBall`), by approximation.
* `sobolevBall` bounds each `‖D_j f‖₂`, `j ≤ m`, by `M` (a `max`-norm ball; a sum-norm ball of
  radius `M` is contained in it). The theorem is proved for the larger `sobolevJumpBall`, which
  needs only the bounds on `‖f‖₂`, `‖D_m f‖₂` and the jumps `|D_j(1) − D_j(0)|`. The jump bounds
  are removed through the interpolation inequality `‖D_j f‖_∞ ≲ ‖f‖₂ + ‖D_m f‖₂` in
  `Bracketing/SobolevInterpolation.lean` (`sobolevPairBall`).
* Packing numbers are bounded; covering numbers are smaller (p. 147). The sharpness of the order
  is not formalized.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### Scaled Bernoulli polynomials -/

/-- The scaled Bernoulli polynomial `B_k(x)/k!`. Its derivative is `B_{k−1}(x)/(k − 1)!`, its
value at `1` minus its value at `0` is `1` for `k = 1` and `0` otherwise. -/
noncomputable def scaledBernoulliFun (k : ℕ) (x : ℝ) : ℝ := bernoulliFun k x / k.factorial

theorem continuous_scaledBernoulliFun (k : ℕ) : Continuous (scaledBernoulliFun k) :=
  (continuous_bernoulliFun k).div_const _

theorem scaledBernoulliFun_zero (x : ℝ) : scaledBernoulliFun 0 x = 1 := by
  simp [scaledBernoulliFun, bernoulliFun_zero]

theorem hasDerivAt_scaledBernoulliFun_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (scaledBernoulliFun (k + 1)) (scaledBernoulliFun k x) x := by
  have h := (hasDerivAt_bernoulliFun (k + 1) x).div_const ((k + 1).factorial : ℝ)
  have hf : scaledBernoulliFun (k + 1) =
      fun x => bernoulliFun (k + 1) x / ((k + 1).factorial : ℝ) := rfl
  rw [hf]
  convert h using 1
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [scaledBernoulliFun, Nat.factorial_succ, Nat.cast_mul, add_tsub_cancel_right]
  push_cast
  field_simp

theorem scaledBernoulliFun_one_sub_zero (k : ℕ) :
    scaledBernoulliFun k 1 - scaledBernoulliFun k 0 = if k = 1 then 1 else 0 := by
  simp only [scaledBernoulliFun, bernoulliFun_eval_one]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- `|B_k(x)/k!| ≤ 1` on `[0, 1]`, by induction: `B_{k+1}/(k + 1)!` has mean zero on `[0, 1]` and
derivative `B_k/k!`, bounded by `1`, so it is `1`-Lipschitz on `[0, 1]`. -/
theorem abs_scaledBernoulliFun_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |scaledBernoulliFun k x| ≤ 1 := by
  induction k generalizing x with
  | zero => simp [scaledBernoulliFun_zero]
  | succ k ih =>
    set g := scaledBernoulliFun (k + 1)
    have hint : ∫ y in (0 : ℝ)..1, g y = 0 := by
      simp only [g, scaledBernoulliFun]
      rw [intervalIntegral.integral_div, integral_bernoulliFun_eq_zero (Nat.succ_ne_zero k),
        zero_div]
    have hlip : ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ 1 := by
      intro y hy
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
        (f' := scaledBernoulliFun k) (C := 1)
        (fun z _ => (hasDerivAt_scaledBernoulliFun_succ k z).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs]; exact ih hz) (convex_Icc 0 1) hy hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
      refine h.trans ?_
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have heq : g x = ∫ y in (0 : ℝ)..1, (g x - g y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_scaledBernoulliFun _).intervalIntegrable 0 1), hint]
      simp
    rw [heq, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun y => g x - g y) fun y hy => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le zero_le_one] at hy
        exact hlip y (Ioc_subset_Icc_self hy)
    simpa using this

/-! ### The periodizing correction -/

/-- The periodizing correction with jumps `J`: its `i`-th derivative on `[0, 1]` is
`P_i(x) = ∑_{j<m} J_j B_{j+1−i}(x)/(j + 1 − i)!`, the terms with `i > j + 1` being zero. Its
derivatives of order `i < m` have jumps `P_i(1) − P_i(0) = J_i`
(`periodicCorrection_one_sub_zero`), so subtracting it from a function whose derivatives have
jumps `J_i` gives periodic boundary values. -/
noncomputable def periodicCorrection (m : ℕ) (J : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, J j * if i ≤ j + 1 then scaledBernoulliFun (j + 1 - i) x else 0

theorem hasDerivAt_ite_scaledBernoulliFun (k i : ℕ) (x : ℝ) :
    HasDerivAt (fun y => if i ≤ k then scaledBernoulliFun (k - i) y else 0)
      (if i + 1 ≤ k then scaledBernoulliFun (k - (i + 1)) x else 0) x := by
  by_cases h1 : i + 1 ≤ k
  · have h2 : i ≤ k := by omega
    simp only [h1, h2, ite_true]
    rw [show k - i = k - (i + 1) + 1 by omega]
    exact hasDerivAt_scaledBernoulliFun_succ _ x
  · simp only [h1, ite_false]
    by_cases h2 : i ≤ k
    · simp only [h2, ite_true, show k - i = 0 by omega, scaledBernoulliFun_zero]
      exact hasDerivAt_const x 1
    · simp only [h2, ite_false]
      exact hasDerivAt_const x 0

theorem hasDerivAt_periodicCorrection (m : ℕ) (J : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (periodicCorrection m J i) (periodicCorrection m J (i + 1) x) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range m) (x := x)
    fun j _ => (hasDerivAt_ite_scaledBernoulliFun (j + 1) i x).const_mul (J j)
  exact h

theorem continuous_periodicCorrection (m : ℕ) (J : ℕ → ℝ) (i : ℕ) :
    Continuous (periodicCorrection m J i) := by
  unfold periodicCorrection
  refine continuous_finsetSum (Finset.range m) fun j _ => (continuous_const (y := J j)).mul ?_
  split_ifs
  · exact continuous_scaledBernoulliFun _
  · exact continuous_const

theorem abs_periodicCorrection_le (m : ℕ) (J : ℕ → ℝ) (i : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |periodicCorrection m J i x| ≤ ∑ j ∈ Finset.range m, |J j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have : |(if i ≤ j + 1 then scaledBernoulliFun (j + 1 - i) x else 0)| ≤ 1 := by
    split_ifs
    · exact abs_scaledBernoulliFun_le_one _ hx
    · simp
  nlinarith [abs_nonneg (J j)]

theorem periodicCorrection_one_sub_zero (J : ℕ → ℝ) {m i : ℕ} (hi : i < m) :
    periodicCorrection m J i 1 - periodicCorrection m J i 0 = J i := by
  have hterm : ∀ j, J j * (if i ≤ j + 1 then scaledBernoulliFun (j + 1 - i) 1 else 0) -
      J j * (if i ≤ j + 1 then scaledBernoulliFun (j + 1 - i) 0 else 0) =
      if i = j then J j else 0 := by
    intro j
    by_cases h : i ≤ j + 1
    · simp only [h, ite_true]
      rw [← mul_sub, scaledBernoulliFun_one_sub_zero]
      by_cases hj : i = j
      · subst hj; simp
      · simp [show j + 1 - i ≠ 1 by omega, hj]
    · simp [h, show i ≠ j by omega]
  simp only [periodicCorrection]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range.2 hi]

/-- `L₂[0, 1]` norm of a function bounded by `C` on `[0, 1]`. -/
theorem eLpNorm_restrict_Icc_zero_one_le_of_abs_le {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C) :
    eLpNorm u 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal C := by
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  refine (eLpNorm_le_of_ae_bound (C := C) hu
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]; exact h x hx
  · rw [hvol, ENNReal.one_rpow, one_mul]

/-! ### Non-periodic Sobolev balls -/

/-- The non-periodic Sobolev ball of integer order `m` and radius `M` on `[0, 1]` with classical
derivatives: functions `f : ℝ → ℝ` with derivatives `D₀ = f, D₁, …, D_m` on `[0, 1]` (each
`D_j`, `j < m`, differentiable at every point of `[0, 1]` with derivative `D_{j+1}`),
`D_m ∈ L₂[0, 1]` and `‖D_j‖_{L₂[0,1]} ≤ M` for every `j ≤ m`. This is the ball of radius `M` in
the norm `max_{j ≤ m} ‖D_j f‖₂` of van der Vaart and Wellner (2023), p. 228, restricted to
functions whose derivative of order `m − 1` is differentiable at every point; the ball of a sum
norm `∑_{j ≤ m} ‖D_j f‖₂` is contained in it. -/
def sobolevBall (m : ℕ) (M : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) ∧
    MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ∀ j ≤ m, eLpNorm (D j) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M}

/-- The Sobolev ball with boundary jumps: as `sobolevBall`, but bounding only `‖f‖₂`,
`‖D_m f‖₂` and the jumps `|D_j(1) − D_j(0)|`, `j < m`, by `M`. It contains `sobolevBall m M`
(`sobolevBall_subset_sobolevJumpBall`), and the entropy bound of this file is proved for it. -/
def sobolevJumpBall (m : ℕ) (M : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x) ∧
    MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    eLpNorm f 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
    eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M ∧
    ∀ j < m, |D j 1 - D j 0| ≤ M}

/-- **Periodization.** Let `D₀, …, D_m` be a chain of derivatives on `[0, 1]` as in
`sobolevJumpBall m M`, `m ≥ 1`, with jumps `J_j = D_j(1) − D_j(0)`. Then
`D₀ − periodicCorrection m J 0` lies in the periodic Sobolev ball of radius `(m + 1) M`, with
derivatives `D_i − periodicCorrection m J i`. -/
theorem sub_periodicCorrection_mem_periodicSobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ}
    {D : ℕ → ℝ → ℝ} (hd : ∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hmem : MemLp (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h0 : eLpNorm (D 0) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M)
    (hmM : eLpNorm (D m) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M)
    (hJ : ∀ j < m, |D j 1 - D j 0| ≤ M) :
    D 0 - periodicCorrection m (fun j => D j 1 - D j 0) 0 ∈
      periodicSobolevBall m ((m + 1) * M) := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set J : ℕ → ℝ := fun j => D j 1 - D j 0 with hJdef
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hJ 0 hm)
  have hsumJ : ∑ j ∈ Finset.range m, |J j| ≤ m * M := by
    calc ∑ j ∈ Finset.range m, |J j| ≤ ∑ _j ∈ Finset.range m, M :=
          Finset.sum_le_sum fun j hj => hJ j (Finset.mem_range.1 hj)
      _ = m * M := by simp
  have hPbd : ∀ i, eLpNorm (periodicCorrection m J i) 2 μ ≤ ENNReal.ofReal (m * M) :=
    fun i => eLpNorm_restrict_Icc_zero_one_le_of_abs_le
      (continuous_periodicCorrection m J i).aestronglyMeasurable
      fun x hx => (abs_periodicCorrection_le m J i hx).trans hsumJ
  have hsum : ENNReal.ofReal M + ENNReal.ofReal (m * M) = ENNReal.ofReal ((m + 1) * M) := by
    rw [← ENNReal.ofReal_add hM0 (by positivity)]; ring_nf
  refine ⟨fun i => D i - periodicCorrection m J i, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj x hx
    exact (hd j hj x hx).sub (hasDerivAt_periodicCorrection m J j x)
  · intro j hj
    have h := periodicCorrection_one_sub_zero J hj
    simp only [Pi.sub_apply, hJdef] at h ⊢
    linarith
  · have hlt : eLpNorm (periodicCorrection m J m) 2 μ < ⊤ :=
      (hPbd m).trans_lt ENNReal.ofReal_lt_top
    exact hmem.sub ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt)
  · refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [← hsum]; exact add_le_add h0 (hPbd 0)
  · refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [← hsum]; exact add_le_add hmM (hPbd m)

theorem periodicCorrection_sub (m : ℕ) (J J' : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    periodicCorrection m J i x - periodicCorrection m J' i x =
      periodicCorrection m (J - J') i x := by
  simp only [periodicCorrection, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_mul]

/-- `|∫₀¹ u| ≤ ‖u‖_{L₂[0,1]}`. -/
theorem abs_integral_zero_one_le_of_eLpNorm_le {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm u 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M) :
    |∫ x in (0 : ℝ)..1, u x| ≤ M := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ :=
    ⟨by simp only [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have h1 : ∫ x in (0 : ℝ)..1, u x = ∫ x, u x ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have h2 : ‖∫ x, u x ∂μ‖ₑ ≤ ENNReal.ofReal M := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans h
  rw [h1]
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at h2

/-- The book's ball lies in the ball with boundary jumps: for `M ≥ 0`, a member of
`sobolevBall m M` has jumps `|D_j(1) − D_j(0)| = |∫₀¹ D_{j+1}| ≤ ‖D_{j+1}‖₂ ≤ M`. -/
theorem sobolevBall_subset_sobolevJumpBall (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    sobolevBall m M ⊆ sobolevJumpBall m M := by
  rintro f ⟨D, rfl, hd, hmem, hb⟩
  refine ⟨D, rfl, hd, hmem, hb 0 (Nat.zero_le _), hb m le_rfl, fun j hj => ?_⟩
  have hmemj : MemLp (D (j + 1)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hb (j + 1) hj).trans_lt ENNReal.ofReal_lt_top)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd j hj x (by rwa [uIcc_of_le zero_le_one] at hx))
    (intervalIntegrable_of_memLp_Icc hmemj)
  rw [← hftc]
  exact abs_integral_zero_one_le_of_eLpNorm_le hmemj hM (hb (j + 1) hj)

/-! ### Entropy of the non-periodic Sobolev balls -/

/-- **Separated sets in the non-periodic Sobolev ball** (Theorem 2.7.4 of van der Vaart and
Wellner 2023, p. 232, for `d = 1`, `p = q = 2`, the `L₂`-norm and integer smoothness `m ≥ 1`,
on `[0, 1]` without periodicity). For `M, ε > 0`, every subset of `sobolevJumpBall m M` whose
pairwise `L₂[0, 1]` distances exceed `ε` has at most `N^m (2√2 e^m)^K` members, with
`N = ⌊4mM/ε⌋ + 1` and `K = ⌈(2^{3m+4} (m + 1) M/ε)^{1/m}⌉`.

Proof: subtract from each member `f` the periodizing correction `P_f` matching the jumps
`J_j(f) = D_j(1) − D_j(0)`, `|J_j(f)| ≤ M`; `f − P_f` lies in the periodic ball of radius
`(m + 1) M` (`sub_periodicCorrection_mem_periodicSobolevBall`). Sort the members into the `N^m`
cells of a grid of mesh `δ = ε/(2m)` on the jump vectors `(J_j(f))_{j<m} ∈ [−M, M]^m`. In a cell,
`|P_f − P_g| ≤ ∑_j |J_j(f) − J_j(g)| < ε/2` on `[0, 1]` (`|B_k/k!| ≤ 1` there), so the
periodized members are `ε/2`-separated, and `card_le_of_separated_periodicSobolevBall` bounds
each cell. -/
theorem card_le_of_separated_sobolevJumpBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevJumpBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤ ((⌊4 * m * M / ε⌋₊ + 1 : ℕ) : ℝ) ^ m *
      (2 * √2 * Real.exp m) ^ ⌈(2 ^ (3 * m + 4) * ((m + 1) * M) / ε) ^ (1 / (m : ℝ))⌉₊ := by
  classical
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hmem : ∀ f ∈ t, f ∈ sobolevJumpBall m M := fun f hf => ht hf
  choose! D hD0 hd hDm h0 hmM hJ using hmem
  set J : (ℝ → ℝ) → ℕ → ℝ := fun f j => D f j 1 - D f j 0 with hJdef
  set P : (ℝ → ℝ) → ℝ → ℝ := fun f => periodicCorrection m (J f) 0 with hPdef
  set g : (ℝ → ℝ) → ℝ → ℝ := fun f => f - P f with hgdef
  set M' : ℝ := (m + 1) * M with hM'
  have hM'0 : 0 < M' := by positivity
  have hg : ∀ f ∈ t, g f ∈ periodicSobolevBall m M' := by
    intro f hf
    have h := sub_periodicCorrection_mem_periodicSobolevBall hm (hd f hf) (hDm f hf)
      (by rw [hD0 f hf]; exact h0 f hf) (hmM f hf) (hJ f hf)
    rwa [hD0 f hf] at h
  set δ : ℝ := ε / (2 * m) with hδ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ0 : 0 < δ := by positivity
  set N : ℕ := ⌊4 * m * M / ε⌋₊ + 1 with hN
  set idx : (ℝ → ℝ) → Fin m → ℕ := fun f j => ⌊(J f j + M) / δ⌋₊ with hidxdef
  have hJM : ∀ f ∈ t, ∀ j < m, 0 ≤ J f j + M ∧ J f j + M ≤ 2 * M := by
    intro f hf j hj
    have := abs_le.1 (hJ f hf j hj)
    constructor <;> linarith [this.1, this.2]
  have hidx : ∀ f ∈ t, idx f ∈ Fintype.piFinset fun _ : Fin m => Finset.range N := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range, hN, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have h2 : 2 * M / δ = 4 * m * M / ε := by rw [hδ]; field_simp; ring
    rw [← h2]
    exact div_le_div_of_nonneg_right (hJM f hf j j.2).2 hδ0.le
  have hclose : ∀ f ∈ t, ∀ f' ∈ t, idx f = idx f' → ∀ j < m, |J f j - J f' j| < δ := by
    intro f hf f' hf' he j hj
    have he' : ⌊(J f j + M) / δ⌋₊ = ⌊(J f' j + M) / δ⌋₊ := congrFun he ⟨j, hj⟩
    have ha := div_nonneg (hJM f hf j hj).1 hδ0.le
    have hb := div_nonneg (hJM f' hf' j hj).1 hδ0.le
    have h1 := Nat.lt_floor_add_one ((J f j + M) / δ)
    have h2 := Nat.lt_floor_add_one ((J f' j + M) / δ)
    have h3 := Nat.floor_le ha
    have h4 := Nat.floor_le hb
    rw [he'] at h1 h3
    have h5 : |(J f j + M) / δ - (J f' j + M) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ0, div_lt_one hδ0] at h5
    convert h5 using 2; ring
  -- each cell of the grid is bounded through the periodic ball
  set K : ℕ := ⌊(2 * √2 * Real.exp m) ^
    ⌈(2 ^ (3 * m + 3) * M' / (ε / 2)) ^ (1 / (m : ℝ))⌉₊⌋₊ with hK
  have hfib : ∀ b ∈ t.image idx, (t.filter fun f => idx f = b).card ≤ K := by
    intro b _
    set F := t.filter fun f => idx f = b with hF
    have hFt : ∀ f ∈ F, f ∈ t := fun f hf => (Finset.mem_filter.1 hf).1
    have hsep' : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' →
        ENNReal.ofReal (ε / 2) < eLpNorm (g f - g f') 2 μ := by
      intro f hf f' hf' hne
      have hft := hFt f hf
      have hft' := hFt f' hf'
      have hidxeq : idx f = idx f' := by
        rw [(Finset.mem_filter.1 hf).2, (Finset.mem_filter.1 hf').2]
      set s : ℝ := ∑ j ∈ Finset.range m, |(J f - J f') j| with hs
      have hs_lt : s < ε / 2 := by
        calc s < ∑ _j ∈ Finset.range m, δ := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hm.ne')
                fun j hj => ?_
              simpa using hclose f hft f' hft' hidxeq j (Finset.mem_range.1 hj)
          _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]; field_simp
      have hPd : eLpNorm (P f - P f') 2 μ ≤ ENNReal.ofReal s := by
        refine eLpNorm_restrict_Icc_zero_one_le_of_abs_le
          ((continuous_periodicCorrection m _ 0).sub
            (continuous_periodicCorrection m _ 0)).aestronglyMeasurable fun x hx => ?_
        simp only [Pi.sub_apply]
        rw [periodicCorrection_sub]
        exact abs_periodicCorrection_le m _ 0 hx
      have hsplit : f - f' = (g f - g f') + (P f - P f') := by
        simp only [hgdef]; abel
      have htri : ENNReal.ofReal ε < eLpNorm (g f - g f') 2 μ + ENNReal.ofReal s := by
        calc ENNReal.ofReal ε < eLpNorm (f - f') 2 μ := hsep hft hft' hne
          _ ≤ eLpNorm (g f - g f') 2 μ + eLpNorm (P f - P f') 2 μ := by
              rw [hsplit]; exact eLpNorm_add_le one_le_two
          _ ≤ eLpNorm (g f - g f') 2 μ + ENNReal.ofReal s := add_le_add le_rfl hPd
      by_contra hX
      rw [not_lt] at hX
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
      have : eLpNorm (g f - g f') 2 μ + ENNReal.ofReal s ≤ ENNReal.ofReal ε := by
        calc eLpNorm (g f - g f') 2 μ + ENNReal.ofReal s
            ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal s := add_le_add hX le_rfl
          _ = ENNReal.ofReal (ε / 2 + s) := (ENNReal.ofReal_add (by positivity) hs0).symm
          _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
      exact absurd htri (not_lt.2 this)
    have hinj : Set.InjOn g F := by
      intro f hf f' hf' he
      by_contra hne
      have := hsep' f hf f' hf' hne
      rw [he, sub_self, eLpNorm_zero] at this
      exact absurd this (not_lt.2 bot_le)
    have hG : ((F.image g : Finset _) : Set (ℝ → ℝ)) ⊆ periodicSobolevBall m M' := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
      exact hg f (hFt f hf)
    have hGsep : ((F.image g : Finset _) : Set (ℝ → ℝ)).Pairwise fun u v =>
        ENNReal.ofReal (ε / 2) < eLpNorm (u - v) 2 μ := by
      intro u hu v hv huv
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hv
      exact hsep' f hf f' hf' fun h => huv (h ▸ rfl)
    have hcard := card_le_of_separated_periodicSobolevBall hm hM'0 (half_pos hε) hG hGsep
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact Nat.le_floor hcard
  have hmain := Finset.card_le_mul_card_image t K hfib
  have himage : (t.image idx).card ≤ N ^ m := by
    calc (t.image idx).card ≤ (Fintype.piFinset fun _ : Fin m => Finset.range N).card :=
          Finset.card_le_card fun b hb => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hb
            exact hidx f hf
      _ = N ^ m := by simp
  have hexp : 2 ^ (3 * m + 3) * M' / (ε / 2) = 2 ^ (3 * m + 4) * ((m + 1) * M) / ε := by
    rw [hM']; field_simp; ring
  have hKle : (K : ℝ) ≤ (2 * √2 * Real.exp m) ^
      ⌈(2 ^ (3 * m + 4) * ((m + 1) * M) / ε) ^ (1 / (m : ℝ))⌉₊ := by
    rw [hK, ← hexp]; exact Nat.floor_le (by positivity)
  have hreal : (t.card : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ m := by
    have := hmain.trans (Nat.mul_le_mul_left K himage)
    exact_mod_cast this
  calc (t.card : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ m := hreal
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hKle (by positivity)

/-- **Separated sets in the Sobolev ball of the book** (Theorem 2.7.4 of van der Vaart and
Wellner 2023, p. 232; `d = 1`, `p = q = 2`, integer `α = m ≥ 1`, classical derivatives): the
bound of `card_le_of_separated_sobolevJumpBall` for `sobolevBall m M`. -/
theorem card_le_of_separated_sobolevBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤ ((⌊4 * m * M / ε⌋₊ + 1 : ℕ) : ℝ) ^ m *
      (2 * √2 * Real.exp m) ^ ⌈(2 ^ (3 * m + 4) * ((m + 1) * M) / ε) ^ (1 / (m : ℝ))⌉₊ :=
  card_le_of_separated_sobolevJumpBall hm hM hε
    (ht.trans (sobolevBall_subset_sobolevJumpBall m hM.le)) hsep

/-- **Theorem 2.7.4 for non-periodic Sobolev balls**, packing-number form (van der Vaart and
Wellner 2023, p. 232; `d = 1`, `p = q = 2`, in `L₂`, integer `α = m ≥ 1`, classical
derivatives): for `M, ε > 0`, `D(ε, sobolevJumpBall m M, L₂[0, 1]) ≤ N^m (2√2 e^m)^K` with
`N = ⌊4mM/ε⌋ + 1`, `K = ⌈(2^{3m+4} (m + 1) M/ε)^{1/m}⌉`. The same bound holds for the smaller
`sobolevBall m M` (`sobolevBall_subset_sobolevJumpBall`); covering numbers are smaller
(p. 147). See `log_card_le_of_separated_sobolevJumpBall` for the order `(M/ε)^{1/m}`. -/
theorem lpPackingNumber_sobolevJumpBall_le {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 2 (volume.restrict (Icc (0 : ℝ) 1)) (ENNReal.ofReal ε)
        (sobolevJumpBall m M) ≤
      (⌊((⌊4 * m * M / ε⌋₊ + 1 : ℕ) : ℝ) ^ m * (2 * √2 * Real.exp m) ^
        ⌈(2 ^ (3 * m + 4) * ((m + 1) * M) / ε) ^ (1 / (m : ℝ))⌉₊⌋₊ : ℕ) := by
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  exact Nat.le_floor (card_le_of_separated_sobolevJumpBall hm hM hε hS hsep)

/-- **The order `(M/ε)^{1/m}` for non-periodic Sobolev balls** (Theorem 2.7.4 of van der Vaart
and Wellner 2023, p. 232, `d = 1`, `p = q = 2`, in `L₂`, integer `α = m ≥ 1`): for `0 < ε ≤ M`,
every `ε`-separated subset of `sobolevJumpBall m M` in `L₂[0, 1]` (in particular of
`sobolevBall m M`) has `log #t ≤ C_m (M/ε)^{1/m}`, with the explicit constant
`C_m = m² (4m + 1)^{1/m} + (m + log(2√2)) ((2^{3m+4} (m + 1))^{1/m} + 1)`. Hence
`log D(ε, sobolevBall m M, L₂[0, 1]) ≤ C_m (M/ε)^{1/m}`, the book's `(1/ε)^{d/α}`.

Proof: `card_le_of_separated_sobolevJumpBall`; the grid factor contributes
`m log(4mM/ε + 1) ≤ m log((4m + 1) M/ε) ≤ m² ((4m + 1) M/ε)^{1/m}` (`log y ≤ m y^{1/m}`). -/
theorem log_card_le_of_separated_sobolevJumpBall {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) {t : Finset (ℝ → ℝ)}
    (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevJumpBall m M)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ε < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Real.log t.card ≤ ((m : ℝ) ^ 2 * (4 * m + 1) ^ (1 / (m : ℝ)) +
      (m + Real.log (2 * √2)) * ((2 ^ (3 * m + 4) * (m + 1)) ^ (1 / (m : ℝ)) + 1)) *
        (M / ε) ^ (1 / (m : ℝ)) := by
  set x : ℝ := M / ε with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hε]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hq : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hxq : 1 ≤ x ^ (1 / (m : ℝ)) := Real.one_le_rpow hx1 hq.le
  have h2 : (1 : ℝ) ≤ 2 * √2 := by
    have : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hL0 : 0 ≤ (m : ℝ) + Real.log (2 * √2) := by
    have := Real.log_nonneg h2; positivity
  set N : ℕ := ⌊4 * m * M / ε⌋₊ + 1 with hN
  set c : ℝ := 2 ^ (3 * m + 4) * (m + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  set v : ℝ := (2 ^ (3 * m + 4) * ((m + 1) * M) / ε) ^ (1 / (m : ℝ)) with hv
  have hv' : v = c ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ)) := by
    rw [hv, ← Real.mul_rpow hc0 hx0, hc, hx]; congr 1; field_simp
  have hv0 : 0 ≤ v := by positivity
  set X : ℝ := (2 * √2 * Real.exp m) ^ ⌈v⌉₊ with hX
  have hX0 : 0 < X := by positivity
  have hN0 : (0 : ℝ) < N := by positivity
  have hcard := card_le_of_separated_sobolevJumpBall hm hM hε ht hsep
  rw [← hN, ← hv, ← hX] at hcard
  -- the grid factor
  have hlogN : (m : ℝ) * Real.log N ≤
      (m : ℝ) ^ 2 * (4 * m + 1) ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ)) := by
    have hN1 : (N : ℝ) ≤ (4 * m + 1) * x := by
      have h1 : (N : ℝ) ≤ 4 * m * M / ε + 1 := by
        rw [hN]; push_cast; linarith [Nat.floor_le (show 0 ≤ 4 * m * M / ε by positivity)]
      have h2 : 4 * m * M / ε = 4 * m * x := by rw [hx]; ring
      nlinarith
    have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ (4 * m + 1) * x) hq
    rw [Real.mul_rpow (by positivity) hx0] at hlog
    have h3 : Real.log N ≤ Real.log ((4 * m + 1) * x) := Real.log_le_log hN0 hN1
    have h4 : (4 * m + 1) ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ)) / (1 / (m : ℝ)) =
        m * ((4 * m + 1) ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ))) := by field_simp
    rw [h4] at hlog
    have := mul_le_mul_of_nonneg_left (h3.trans hlog) hm'.le
    nlinarith
  -- the periodic factor
  have hlogX : Real.log X ≤ ((m : ℝ) + Real.log (2 * √2)) * (c ^ (1 / (m : ℝ)) + 1) *
      x ^ (1 / (m : ℝ)) := by
    have h := log_two_sqrt_two_mul_exp_pow_ceil_le (Nat.cast_nonneg m) hv0
    rw [← hX, hv'] at h
    refine h.trans ?_
    have : c ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ)) + 1 ≤
        (c ^ (1 / (m : ℝ)) + 1) * x ^ (1 / (m : ℝ)) := by nlinarith
    calc ((m : ℝ) + Real.log (2 * √2)) * (c ^ (1 / (m : ℝ)) * x ^ (1 / (m : ℝ)) + 1)
        ≤ ((m : ℝ) + Real.log (2 * √2)) * ((c ^ (1 / (m : ℝ)) + 1) * x ^ (1 / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left this hL0
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos t.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have hlog := Real.log_le_log (by exact_mod_cast hpos) hcard
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow] at hlog
    calc Real.log t.card ≤ m * Real.log N + Real.log X := hlog
      _ ≤ _ := by nlinarith [hlogN, hlogX]

/-! ### Non-vacuity -/

/-- **Non-periodic members**: for `|a| ≤ M`, the linear function `x ↦ a x` belongs to
`sobolevBall m M` for every `m`, with derivatives `D₁ = a`, `D_j = 0` for `j ≥ 2`. -/
theorem linear_mem_sobolevBall (m : ℕ) {M a : ℝ} (ha : |a| ≤ M) :
    (fun x : ℝ => a * x) ∈ sobolevBall m M := by
  set D : ℕ → ℝ → ℝ := fun j => if j = 0 then fun x => a * x else
    if j = 1 then fun _ => a else fun _ => 0 with hD
  have hcont : ∀ j, Continuous (D j) := by
    intro j
    simp only [hD]
    split_ifs
    · exact continuous_const.mul continuous_id
    · exact continuous_const
    · exact continuous_const
  have hbd : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |D j x| ≤ M := by
    intro j x hx
    have hM : 0 ≤ M := (abs_nonneg a).trans ha
    simp only [hD]
    split_ifs
    · rw [abs_mul, abs_of_nonneg hx.1]
      nlinarith [abs_nonneg a, hx.2]
    · exact ha
    · simpa using hM
  have hnorm : ∀ j, eLpNorm (D j) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M :=
    fun j => eLpNorm_restrict_Icc_zero_one_le_of_abs_le (hcont j).aestronglyMeasurable (hbd j)
  refine ⟨D, by simp [hD], ?_, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hnorm m).trans_lt ENNReal.ofReal_lt_top), fun j _ => hnorm j⟩
  intro j _ x _
  rcases Nat.lt_trichotomy j 1 with h | h | h
  · have hj : j = 0 := by omega
    subst hj
    simpa [hD] using (hasDerivAt_id x).const_mul a
  · subst h
    simpa [hD] using hasDerivAt_const x a
  · have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    have h3 : j + 1 ≠ 0 := by omega
    have h4 : j + 1 ≠ 1 := by omega
    simpa [hD, h1, h2, h3, h4] using hasDerivAt_const x (0 : ℝ)

/-- **Members with several jumps**: for `|a| ≤ M`, `x ↦ a x²/2` belongs to `sobolevBall m M`
for every `m`, with derivatives `D₁ = a x`, `D₂ = a`, `D_j = 0` for `j ≥ 3`; its jumps are
`J₀ = a/2` and `J₁ = a`, so for `m ≥ 2` the periodizing correction uses two Bernoulli terms. -/
theorem quadratic_mem_sobolevBall (m : ℕ) {M a : ℝ} (ha : |a| ≤ M) :
    (fun x : ℝ => a * x ^ 2 / 2) ∈ sobolevBall m M := by
  set D : ℕ → ℝ → ℝ := fun j => if j = 0 then fun x => a * x ^ 2 / 2 else
    if j = 1 then fun x => a * x else if j = 2 then fun _ => a else fun _ => 0 with hD
  have hcont : ∀ j, Continuous (D j) := by
    intro j
    simp only [hD]
    split_ifs <;> fun_prop
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hbd : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |D j x| ≤ M := by
    intro j x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    simp only [hD]
    split_ifs
    · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_two]
      nlinarith [abs_nonneg a, sq_nonneg x]
    · rw [abs_mul, abs_of_nonneg hx.1]
      nlinarith [abs_nonneg a, hx.2]
    · exact ha
    · simpa using hM
  have hnorm : ∀ j, eLpNorm (D j) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal M :=
    fun j => eLpNorm_restrict_Icc_zero_one_le_of_abs_le (hcont j).aestronglyMeasurable (hbd j)
  refine ⟨D, by simp [hD], ?_, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hnorm m).trans_lt ENNReal.ofReal_lt_top), fun j _ => hnorm j⟩
  intro j _ x _
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j
    · have h1 := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
      simp only [hD, ite_true]
      convert h1 using 1
      · simp; ring
    · simpa [hD] using (hasDerivAt_id x).const_mul a
    · simpa [hD] using hasDerivAt_const x a
  · simpa [hD, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
      using hasDerivAt_const x (0 : ℝ)

/-- **Non-periodicity**: for `a ≠ 0` and `m ≥ 1`, `x ↦ a x` is not in any periodic Sobolev
ball of order `m`, so `sobolevBall m M ⊄ periodicSobolevBall m M'` for `M > 0`. -/
theorem linear_not_mem_periodicSobolevBall {m : ℕ} (hm : 0 < m) (M : ℝ) {a : ℝ}
    (ha : a ≠ 0) : (fun x : ℝ => a * x) ∉ periodicSobolevBall m M := by
  rintro ⟨D, hD0, -, hp, -⟩
  have h := hp 0 hm
  rw [hD0] at h
  simp only [mul_zero, mul_one] at h
  exact ha h.symm

/-- **Non-vacuity**: for `M > 0`, `sobolevBall m M` (hence `sobolevJumpBall m M`) is infinite, so
the finite bounds of this file are not trivial. -/
theorem sobolevBall_infinite (m : ℕ) {M : ℝ} (hM : 0 < M) : (sobolevBall m M).Infinite := by
  have : Infinite (Icc (-M) M) := (Set.Icc_infinite (by linarith)).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun a : Icc (-M) M => fun x : ℝ => (a : ℝ) * x)
    (fun a b h => Subtype.ext (by simpa using congrFun h 1)) (fun a => ?_)
  exact linear_mem_sobolevBall m (abs_le.2 ⟨a.2.1, a.2.2⟩)

/-- **Non-vacuity of the entropy bound**: for `m = 1`, `M = ε = 1`, every `1`-separated subset
of `sobolevBall 1 1` in `L₂[0, 1]` has at most `5 (2√2 e)^{256}` members. -/
example {t : Finset (ℝ → ℝ)} (ht : (t : Set (ℝ → ℝ)) ⊆ sobolevBall 1 1)
    (hsep : (t : Set (ℝ → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal 1 < eLpNorm (f - g) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (t.card : ℝ) ≤ 5 * (2 * √2 * Real.exp 1) ^ 256 := by
  have h := card_le_of_separated_sobolevBall (m := 1) Nat.one_pos one_pos one_pos ht hsep
  refine h.trans (le_of_eq ?_)
  have hN : ((⌊4 * ((1 : ℕ) : ℝ) * 1 / 1⌋₊ + 1 : ℕ) : ℝ) ^ 1 = 5 := by norm_num
  have hK : ⌈((2 : ℝ) ^ (3 * 1 + 4) * ((((1 : ℕ) : ℝ) + 1) * 1) / 1) ^ (1 / ((1 : ℕ) : ℝ))⌉₊ =
      256 := by norm_num
  rw [hN, hK]
  norm_num

end EmpiricalProcess
