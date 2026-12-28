/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two remarks of §3.10: the Problem 3.10.18 remark and the rate condition of Theorem 3.10.15

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.

## Main declarations

* **The remark of Problem 3.10.18** (p. 548, "It is often not possible to choose `Ē = E`"):
  `not_exists_extension_norm_le`. For `D = ℝ³` with the maximum norm, the subspace
  `D₀ = {x : x₁ + x₂ + x₃ = 0}`, `E = D₀` (a Banach space, being finite-dimensional) and
  `T = id : D₀ → E` (of norm `1`), there is no continuous linear `T̄ : D → E` with
  `T̄ y = T y` on `D₀` and `‖T̄‖ ≤ ‖T‖`. So the norm-preserving extension of Problem 3.10.18 in
  general needs a larger space `Ē` (constructed in `exists_extension_dualBallLInf`,
  `Statistics/DeltaMethodCounterexamples.lean`).
* **The rate condition of Theorem 3.10.15** (p. 525, the discussion of display (3.10.14)):
  `tendsto_sqrt_mul_lilRate`. If `0 < b_n ≤ K √(log log n)` eventually (in particular if
  `b_n ≍ √(log log n)`), `c > 0` and `r > 1/2`, then `√n q(c b_n/√n) → 0` for
  `q(t) = t / (log log (1/t))^r` (`lilRate r`).

## Deviations

* The remark of Problem 3.10.18 is proved with a finite-dimensional example and with the book's
  requirement that `T̄` have the same norm as `T` (any continuous extension exists in finite
  dimension, so the norm requirement is the obstruction here).
* For the rate condition only the upper bound `b_n ≤ K √(log log n)` is used; `b_n → ∞` is not
  needed.
-/

namespace EmpiricalProcess

open Filter Topology Set

/-! ### The remark of Problem 3.10.18 -/

section Extension

/-- The coordinate sum `x ↦ x₁ + x₂ + x₃` on `ℝ³`. -/
noncomputable def coordSum3 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

theorem coordSum3_apply (x : Fin 3 → ℝ) : coordSum3 x = x 0 + x 1 + x 2 := by
  simp [coordSum3, Fin.sum_univ_three]

/-- **The remark of Problem 3.10.18** (p. 548): a continuous linear map `T : D₀ → E` into a Banach
space need not have a continuous linear extension `T̄ : D → E` of the same norm. Here
`D = ℝ³` (maximum norm), `D₀ = E = {x₁ + x₂ + x₃ = 0}` and `T = id`; `‖T‖ = 1`. -/
theorem not_exists_extension_norm_le :
    ‖ContinuousLinearMap.id ℝ (LinearMap.ker coordSum3)‖ = 1 ∧
    ¬∃ T' : (Fin 3 → ℝ) →L[ℝ] LinearMap.ker coordSum3,
      (∀ y : LinearMap.ker coordSum3, T' y = y) ∧
        ‖T'‖ ≤ ‖ContinuousLinearMap.id ℝ (LinearMap.ker coordSum3)‖ := by
  have hnt : Nontrivial (LinearMap.ker coordSum3) := by
    refine ⟨⟨0, ⟨![1, -1, 0], ?_⟩, fun h => ?_⟩⟩
    · rw [LinearMap.mem_ker, coordSum3_apply]; simp
    · have := congrArg (fun z : LinearMap.ker coordSum3 => (z : Fin 3 → ℝ) 0) h
      simp at this
  have hid : ‖ContinuousLinearMap.id ℝ (LinearMap.ker coordSum3)‖ = 1 :=
    ContinuousLinearMap.norm_id
  refine ⟨hid, ?_⟩
  rintro ⟨T', hT', hnorm⟩
  rw [hid] at hnorm
  set v : Fin 3 → ℝ := fun _ => 1
  set p : Fin 3 → ℝ := (T' v : Fin 3 → ℝ)
  have hp : p 0 + p 1 + p 2 = 0 := by
    rw [← coordSum3_apply]; exact (T' v).2
  -- for `x` with coordinate sum `1`, `T' x = x − v/3 + p/3`
  have hval : ∀ x : Fin 3 → ℝ, coordSum3 x = 1 → ∀ i,
      (T' x : Fin 3 → ℝ) i = x i - 1 / 3 + p i / 3 := by
    intro x hx i
    have hy : x - (1 / 3 : ℝ) • v ∈ LinearMap.ker coordSum3 := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hx, coordSum3_apply]; simp [v]; norm_num
    have hx' : x = (x - (1 / 3 : ℝ) • v) + (1 / 3 : ℝ) • v := by abel
    have := congrArg (fun z : LinearMap.ker coordSum3 => (z : Fin 3 → ℝ) i)
      (congrArg T' hx')
    rw [this, map_add, map_smul, hT' ⟨_, hy⟩]
    simp [v, p]
    ring
  -- the test vectors `(1, 1, 1) − 2 e_i` have norm `1`
  have hbound : ∀ x : Fin 3 → ℝ, ‖x‖ ≤ 1 → ∀ i, -1 ≤ (T' x : Fin 3 → ℝ) i := by
    intro x hx i
    have h1 : ‖(T' x : Fin 3 → ℝ)‖ ≤ 1 :=
      (T'.le_opNorm x).trans (by nlinarith [norm_nonneg x, norm_nonneg T'])
    have h2 := (norm_le_pi_norm (T' x : Fin 3 → ℝ) i).trans h1
    rw [Real.norm_eq_abs] at h2
    exact (abs_le.1 h2).1
  have htest : ∀ i : Fin 3, 1 ≤ p i := by
    intro i
    set x : Fin 3 → ℝ := fun j => if j = i then -1 else 1
    have hxs : coordSum3 x = 1 := by
      rw [coordSum3_apply]; fin_cases i <;> simp [x]
    have hxn : ‖x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases h : j = i <;> simp [x, h]
    have := hbound x hxn i
    rw [hval x hxs i] at this
    simp only [x, ↓reduceIte] at this
    linarith
  linarith [htest 0, htest 1, htest 2]

end Extension

/-! ### The rate condition of Theorem 3.10.15 -/

section LILRate

/-- The remainder rate `q(t) = t / (log log (1/t))^r` of the discussion before Theorem 3.10.15
(p. 525). -/
noncomputable def lilRate (r t : ℝ) : ℝ := t / (Real.log (Real.log (1 / t))) ^ r

/-- **The rate condition of Theorem 3.10.15** (p. 525): if `0 < b_n ≤ K √(log log n)` eventually,
`c > 0` and `r > 1/2`, then `√n q(c b_n/√n) → 0` for `q(t) = t / (log log (1/t))^r`. -/
theorem tendsto_sqrt_mul_lilRate {b : ℕ → ℝ} {K c r : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hr : 1 / 2 < r) (hb : ∀ᶠ n : ℕ in atTop, 0 < b n ∧
      b n ≤ K * √(Real.log (Real.log n))) :
    Tendsto (fun n : ℕ => √n * lilRate r (c * b n / √n)) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun n => Real.log (Real.log n) with hLdef
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hlogn
  -- `log log n ≤ (1/8) log n` eventually
  have hoL : ∀ᶠ n : ℕ in atTop, L n ≤ 1 / 8 * Real.log n := by
    have h := (Real.isLittleO_log_id_atTop.bound (c := 1 / 8) (by norm_num))
    filter_upwards [hlogn.eventually h, hlogn.eventually_ge_atTop 1] with n hn hn1
    simp only [Real.norm_eq_abs, id] at hn
    exact (le_abs_self _).trans (hn.trans (by rw [abs_of_nonneg (by linarith)]))
  set ρ := r - 1 / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hup : Tendsto (fun n : ℕ => c * K * 2 ^ r * L n ^ (-ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hρ0).comp hL).const_mul (c * K * 2 ^ r)
  have hmain : ∀ᶠ n : ℕ in atTop, 0 ≤ √n * lilRate r (c * b n / √n) ∧
      √n * lilRate r (c * b n / √n) ≤ c * K * 2 ^ r * L n ^ (-ρ) := by
    filter_upwards [hb, hoL, hlogn.eventually_ge_atTop (8 * |Real.log (c * K)| + 8),
      hL.eventually_ge_atTop (2 * Real.log 4 + 1)] with n hbn hLn hn hLge
    obtain ⟨hb0, hbK⟩ := hbn
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hLpos : 0 < L n := by linarith
    have hlogpos : 0 < Real.log n := by linarith [abs_nonneg (Real.log (c * K))]
    have hn1 : (1 : ℝ) < n := by
      by_contra h
      push Not at h
      have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) h
      linarith
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hsL : 0 < √(L n) := Real.sqrt_pos.2 hLpos
    set t := c * b n / √n with ht
    have ht0 : 0 < t := by positivity
    -- `log (1/t) ≥ (1/4) log n`
    have hA : Real.log (√n / (c * K * √(L n))) ≤ Real.log (1 / t) := by
      refine Real.log_le_log (by positivity) ?_
      rw [ht, one_div, inv_div]
      exact div_le_div_of_nonneg_left hsn.le (by positivity)
        (mul_le_mul_of_nonneg_left hbK hc.le |>.trans_eq (by ring))
    have hlogA : Real.log (√n / (c * K * √(L n))) =
        Real.log n / 2 - Real.log (c * K) - Real.log (L n) / 2 := by
      rw [Real.log_div hsn.ne' (by positivity), Real.log_mul (by positivity) hsL.ne',
        Real.log_sqrt (Nat.cast_nonneg n), Real.log_sqrt hLpos.le]
      ring
    have hlL : Real.log (L n) ≤ L n := Real.log_le_self hLpos.le
    have hcK : Real.log (c * K) ≤ Real.log n / 8 := by
      have := le_abs_self (Real.log (c * K)); linarith
    have h1t : Real.log n / 4 ≤ Real.log (1 / t) := by
      rw [hlogA] at hA; linarith
    -- `log log (1/t) ≥ L n / 2`
    have hD : L n / 2 ≤ Real.log (Real.log (1 / t)) := by
      have h := Real.log_le_log (by positivity) h1t
      rw [Real.log_div hlogpos.ne' (by norm_num)] at h
      have : Real.log (4 : ℝ) ≤ L n / 2 := by linarith
      simp only [hLdef] at this ⊢
      linarith
    have hDpos : 0 < Real.log (Real.log (1 / t)) := by linarith
    have heq : √n * lilRate r t = c * b n / Real.log (Real.log (1 / t)) ^ r := by
      rw [lilRate, ht]
      field_simp
    rw [heq]
    refine ⟨by positivity, ?_⟩
    have hDr : (L n / 2) ^ r ≤ Real.log (Real.log (1 / t)) ^ r :=
      Real.rpow_le_rpow (by positivity) hD (by linarith)
    calc c * b n / Real.log (Real.log (1 / t)) ^ r ≤ c * (K * √(L n)) / (L n / 2) ^ r :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbK hc.le) (by positivity)
            hDr
      _ = c * K * 2 ^ r * L n ^ (-ρ) := by
        rw [Real.div_rpow hLpos.le (by norm_num), Real.sqrt_eq_rpow, hρ, Real.rpow_neg hLpos.le,
          Real.rpow_sub hLpos]
        field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact hmain.mono fun n h => h.1
  · exact hmain.mono fun n h => h.2

/-- Non-vacuity of `tendsto_sqrt_mul_lilRate`: `b_n = √(log log n)`, `c = 2`, `r = 1`. -/
example : Tendsto (fun n : ℕ => √n * lilRate 1 (2 * √(Real.log (Real.log n)) / √n)) atTop
    (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_sqrt_mul_lilRate (K := 1) one_pos two_pos (by norm_num) ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  exact ⟨Real.sqrt_pos.2 hn, by rw [one_mul]⟩

end LILRate

end EmpiricalProcess
