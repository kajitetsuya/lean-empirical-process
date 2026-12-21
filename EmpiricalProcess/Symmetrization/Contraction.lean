/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic

/-!
# The contraction principle for Rademacher sums

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Proposition A.1.11 (contraction principle, p. 600) states
`E*‖∑ γᵢ ξᵢ Xᵢ‖ ≤ E*‖∑ ξᵢ Xᵢ‖` for arbitrary processes `Xᵢ`, random multipliers `0 ≤ γᵢ ≤ 1`
and independent mean-zero `ξᵢ` independent of `(Xᵢ, γᵢ)`. This file proves the special case of
Rademacher `ξᵢ` and deterministic `Xᵢ` and `γᵢ`, extended to multipliers `|γᵢ| ≤ 1`:
`E sup_{t ∈ T} |∑ ξᵢ γᵢ tᵢ| ≤ E sup_{t ∈ T} |∑ ξᵢ tᵢ|` for every index set `T` of vectors
`t ∈ ℝⁿ` (see the deviations below). In the Lean statements the multipliers are written `aᵢ`
and the signs `eᵢ`.

## Main results

* `sum_iSup_enorm_sum_boolSign_mul_le`: the contraction principle as a sum over all sign
  vectors `e ∈ {±1}ⁿ`, for an arbitrary family `t : ι → ℝⁿ` and multipliers `|aᵢ| ≤ 1`.
* `lintegral_iSup_enorm_sum_boolSign_mul_le`: the same against `rademacherMeasure n`, for
  multipliers `|aᵢ| ≤ c`, with the factor `c` on the right.

## Deviations from the book

* The book allows arbitrary processes `Xᵢ`, random multipliers `0 ≤ γᵢ ≤ 1`, arbitrary
  mean-zero `ξᵢ` independent of `(Xᵢ, γᵢ)`, and outer expectations. Here the `ξᵢ` are
  Rademacher signs and the processes and multipliers are deterministic (the random case with
  Rademacher `ξᵢ` follows by conditioning on `(Xᵢ, γᵢ)` when Fubini's theorem applies, which is
  not formalized); on the other hand the multipliers may be negative (`|γᵢ| ≤ 1` instead of
  `0 ≤ γᵢ ≤ 1`), and the supremum is over an arbitrary family with values in `[0, ∞]`, so that
  no integrability or measurability is needed.
* The proof is not the book's (triangle inequality and Jensen's inequality one multiplier at
  a time): it uses that `a ↦ ∑ₑ sup_t |∑ eᵢ aᵢ tᵢ|` is convex in each coordinate `aₖ` and is
  unchanged when `aₖ` is replaced by `−aₖ` (flip the sign `eₖ`), so its maximum over
  `aₖ ∈ [−1, 1]` is attained at `aₖ = 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

/-- `boolSign` of a flipped sign. -/
private theorem boolSign_bnot (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- The sign vector `e` with its `k`-th sign flipped, as an involution of `{±1}ⁿ`. -/
private def flipAtEquiv {n : ℕ} (k : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun e i := xor (e i) (decide (i = k))
  invFun e i := xor (e i) (decide (i = k))
  left_inv e := by funext i; simp
  right_inv e := by funext i; simp

/-- One step of the contraction principle: moving the multiplier `aₖ ∈ [−1, 1]` to `1` does not
decrease the sum over sign vectors. -/
private theorem sum_iSup_le_update_one {n : ℕ} {ι : Type*} (t : ι → Fin n → ℝ)
    (a : Fin n → ℝ) (k : Fin n) (hak : |a k| ≤ 1) :
    ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ ≤
      ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (Function.update a k 1 i * t j i)‖ₑ := by
  classical
  set ap := Function.update a k 1 with hap
  set am := Function.update a k (-1) with ham
  set l : ℝ := (1 + a k) / 2 with hl
  set r : ℝ := (1 - a k) / 2 with hr
  have hl0 : 0 ≤ l := by rw [hl]; linarith [(abs_le.1 hak).1]
  have hr0 : 0 ≤ r := by rw [hr]; linarith [(abs_le.1 hak).2]
  have hcomb : ∀ i, a i = l * ap i + r * am i := fun i => by
    by_cases hi : i = k
    · subst hi; simp only [hap, ham, Function.update_self, hl, hr]; ring
    · simp only [hap, ham, Function.update_of_ne hi, hl, hr]; ring
  -- the pointwise convexity bound
  have hpt : ∀ (e : Fin n → Bool) (j : ι), ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ ≤
      ENNReal.ofReal l * ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ +
        ENNReal.ofReal r * ‖∑ i, boolSign (e i) * (am i * t j i)‖ₑ := by
    intro e j
    have hsum : ∑ i, boolSign (e i) * (a i * t j i) =
        l * ∑ i, boolSign (e i) * (ap i * t j i) + r * ∑ i, boolSign (e i) * (am i * t j i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hcomb i]; ring
    rw [hsum, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (le_of_eq ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg hr0]
  -- flipping the `k`-th sign exchanges `am` and `ap`
  have hflip : ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (am i * t j i)‖ₑ =
      ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ := by
    rw [← (flipAtEquiv k).sum_comp]
    refine Finset.sum_congr rfl fun e _ => iSup_congr fun j => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flipAtEquiv, Equiv.coe_fn_mk]
    by_cases hi : i = k
    · subst hi
      simp only [ham, hap, Function.update_self, decide_true, Bool.xor_true, boolSign_bnot]
      ring
    · simp [ham, hap, hi]
  calc ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ
      ≤ ∑ e : Fin n → Bool,
          (ENNReal.ofReal l * (⨆ j, ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ) +
            ENNReal.ofReal r * ⨆ j, ‖∑ i, boolSign (e i) * (am i * t j i)‖ₑ) := by
        refine Finset.sum_le_sum fun e _ => iSup_le fun j => (hpt e j).trans ?_
        exact add_le_add
          (mul_le_mul' le_rfl (le_iSup (fun j => ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ) j))
          (mul_le_mul' le_rfl (le_iSup (fun j => ‖∑ i, boolSign (e i) * (am i * t j i)‖ₑ) j))
    _ = (ENNReal.ofReal l + ENNReal.ofReal r) *
          ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hflip, add_mul]
    _ = ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (ap i * t j i)‖ₑ := by
        rw [← ENNReal.ofReal_add hl0 hr0, show l + r = 1 by rw [hl, hr]; ring,
          ENNReal.ofReal_one, one_mul]

/-- **The contraction principle** (Proposition A.1.11, p. 600), as a sum over sign vectors: for
every family `t : ι → ℝⁿ` and multipliers `|aᵢ| ≤ 1`,
`∑_{e ∈ {±1}ⁿ} sup_j |∑ eᵢ aᵢ tⱼᵢ| ≤ ∑_{e ∈ {±1}ⁿ} sup_j |∑ eᵢ tⱼᵢ|`. -/
theorem sum_iSup_enorm_sum_boolSign_mul_le {n : ℕ} {ι : Type*} (t : ι → Fin n → ℝ)
    {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ ≤
      ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := by
  classical
  -- induction on the set of coordinates where the multiplier may differ from `1`
  suffices h : ∀ s : Finset (Fin n), ∀ a : Fin n → ℝ, (∀ i, |a i| ≤ 1) → (∀ i ∉ s, a i = 1) →
      ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ ≤
        ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ from
    h Finset.univ a ha fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro a _ ha1
      have : a = fun _ => 1 := funext fun i => ha1 i (Finset.notMem_empty i)
      subst this
      simp
  | insert k s hks ih =>
      intro a ha ha1
      refine (sum_iSup_le_update_one t a k (ha k)).trans (ih _ (fun i => ?_) fun i hi => ?_)
      · by_cases hi : i = k
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact ha i
      · by_cases hik : i = k
        · subst hik; simp
        · rw [Function.update_of_ne hik]
          exact ha1 i (by simp [hik, hi])

/-- Integrals against `rademacherMeasure n` are averages over the `2ⁿ` sign vectors. -/
theorem lintegral_rademacherMeasure_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ≥0∞) :
    ∫⁻ e, g e ∂(rademacherMeasure n) = ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ e, g e := by
  rw [rademacherMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

/-- **The contraction principle** (Proposition A.1.11, p. 600) against the Rademacher law: for
every family `t : ι → ℝⁿ` and multipliers with `|aᵢ| ≤ c`,
`E_ε sup_j |∑ εᵢ aᵢ tⱼᵢ| ≤ c E_ε sup_j |∑ εᵢ tⱼᵢ|`. -/
theorem lintegral_iSup_enorm_sum_boolSign_mul_le {n : ℕ} {ι : Type*} (t : ι → Fin n → ℝ)
    {a : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, |a i| ≤ c) :
    ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * (a i * t j i)‖ₑ ∂(rademacherMeasure n) ≤
      ENNReal.ofReal c * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂(rademacherMeasure n) := by
  rw [lintegral_rademacherMeasure_eq_sum, lintegral_rademacherMeasure_eq_sum, mul_left_comm]
  gcongr
  rcases hc.lt_or_eq with hc | hc
  · -- rescale the multipliers to `|aᵢ / c| ≤ 1`
    have h := sum_iSup_enorm_sum_boolSign_mul_le (fun j i => c * t j i) (a := fun i => a i / c)
      fun i => by rw [abs_div, abs_of_pos hc, div_le_one hc]; exact ha i
    have hl : ∀ e : Fin n → Bool, ∀ j,
        ∑ i, boolSign (e i) * (a i / c * (c * t j i)) = ∑ i, boolSign (e i) * (a i * t j i) :=
      fun e j => Finset.sum_congr rfl fun i _ => by field_simp
    have hr : ∀ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * (c * t j i)‖ₑ =
        ENNReal.ofReal c * ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := fun e => by
      rw [ENNReal.mul_iSup]
      refine iSup_congr fun j => ?_
      have : ∑ i, boolSign (e i) * (c * t j i) = c * ∑ i, boolSign (e i) * t j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, eNorm_mul, Real.eNorm_of_nonneg hc.le]
    simp only [hl, hr, ← Finset.mul_sum] at h
    exact h
  · -- `c = 0`: all multipliers vanish
    subst hc
    have ha0 : ∀ i, a i = 0 := fun i => abs_nonpos_iff.1 (ha i)
    simp [ha0]

end EmpiricalProcess
