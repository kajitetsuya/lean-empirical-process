/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.SupConcentrationLaplaceFour

/-!
# Corollary 2.9 and Proposition 2.10 with the concentration constant `4`

Corollary 2.9 (p. 1177) and Proposition 2.10 (pp. 1177–1178) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

with the explicit constants obtained from the concentration inequality of Theorem 2.5 in the
sub-Gaussian Laplace-transform form with constant `4` (`bernoulliConcentration_four`) and the
Sudakov-type minoration of Theorem 2.7 with `L₃ = 20000` (`bernoulliSudakovMinoration`).

## Main declarations

* `bernoulliMinorationBound_four`: **Proposition 2.8** (p. 1176) for arbitrary nonempty sets
  `Hₗ`, with `L₄ = 20000` and `L₅ = 4`.
* `exists_cover_bernoulliB_add_le_four`: **Corollary 2.9** with
  `L₆ = max(2, 2 L₄ (L₅ + 2)) = 240000`.
* `exists_bernoulliB_restrictCoords_sdiff_le_four`: **Proposition 2.10** with
  `L₇ = max(4 √L₁ + 1, 1/20000) = 9` and `L₃ = 20000`, where `L₁ = 4` is the
  Laplace-transform constant (not the paper's mean-centered tail constant `L₁`).

For comparison, `exists_cover_bernoulliB_add_le_explicit` and
`exists_bernoulliB_restrictCoords_sdiff_le_explicit`, which use the Laplace-transform constant
`8`, have `L₆ = max(2, 2 · 20000 · (2 √8 + 2))` and `L₇ = max(4 √8 + 1, 1/20000)`; here the
constants are `240000` and `9`.

## Deviations from [BL14]

As in the general forms (`exists_cover_bernoulliB_add_le`,
`exists_bernoulliB_restrictCoords_sdiff_le`): the coordinate set is `Fin n` (with constants
independent of `n`), `b` is defined by the finite-subset convention with values in `ℝ≥0∞`,
the set `T` of Proposition 2.10 must be nonempty, and all constants are explicit (the paper's
are unspecified universal constants).
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real

variable {n : ℕ}

private theorem sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Proposition 2.8** of [BL14] (p. 1176), as `BernoulliMinorationBound 20000 4`: for
`m ≥ 1` points `tₗ` with `‖tₗ − tₗ'‖₂ ≥ a` (`l ≠ l'`) and `‖tₗ‖_∞ ≤ b`, and nonempty sets
`Hₗ ⊆ B(tₗ, σ)`, `min(a √log m, a²/b)/20000 + minₗ b(Hₗ) ≤ b(⋃ₗ Hₗ) + 4 σ √log m`. -/
theorem bernoulliMinorationBound_four : BernoulliMinorationBound 20000 4 := by
  have h := bernoulliMinorationBound_of_concentration_of_sudakov bernoulliConcentration_four
    bernoulliSudakovMinoration (by norm_num)
  rwa [sqrt_four_eq_two, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- **Corollary 2.9** of [BL14] (p. 1177) with `L₆ = 240000`: if `‖t‖_∞ ≤ b` on `T`, `m ≥ 1`
and `b √log m ≤ σ`, there are sets `C₁, …, C_{m−1} ⊆ T` of `ℓ²`-diameter at most `240000 σ`
such that every nonempty `D ⊆ T \ ⋃ₖ Cₖ` of `ℓ²`-diameter at most `σ` has
`b(D) + σ √log m ≤ b(T)`. Here `240000 = max(2, 2 L₄ (L₅ + 2))` with `L₄ = 20000`, `L₅ = 4`. -/
theorem exists_cover_bernoulliB_add_le_four {T : Set (Fin n → ℝ)} {m : ℕ} (hm : 0 < m)
    {b σ : ℝ} (hb : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ k, C k ⊆ T) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (240000 * σ)) ∧
      ∀ D ⊆ T \ ⋃ k, C k, D.Nonempty → lTwoDiam D ≤ ENNReal.ofReal σ →
        bernoulliB D + ENNReal.ofReal (σ * √(Real.log m)) ≤ bernoulliB T := by
  have h := exists_cover_bernoulliB_add_le bernoulliMinorationBound_four (by norm_num)
    (by norm_num) hm hb hbσ
  rwa [show max (2 : ℝ) (2 * 20000 * (4 + 2)) = 240000 by norm_num] at h

/-- **Proposition 2.10** of [BL14] (pp. 1177–1178) with `L₇ = 9` and `L₃ = 20000`: let
`m ≥ 1`, `b, c, σ > 0`, `λ ≥ 1` with `b √log m ≤ λ σ`, `J ⊆ {1, …, n}`, and let `T ⊆ ℝⁿ` be
nonempty with `d_J(t, s) ≤ c` and `‖t − s‖_∞ ≤ b` on `T` (display (6)). Then there are
`t₁, …, t_m ∈ T` such that either `T ⊆ ⋃ₗ B(tₗ, σ)` or (display (7))
`b_J(T \ ⋃ₗ B(tₗ, σ)) ≤ b(T) − (σ/(4 λ · 20000) − 9 c) √log m`. Here
`9 = max(4 √L₁ + 1, 1/L₃)` with the Laplace-transform constant `L₁ = 4` (the
Laplace-transform constant, not the paper's mean-centered tail constant `L₁`). -/
theorem exists_bernoulliB_restrictCoords_sdiff_le_four {T : Set (Fin n → ℝ)}
    (hT : T.Nonempty) (J : Finset (Fin n)) {m : ℕ} (hm : 0 < m)
    {b c σ lam : ℝ} (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) (hlam : 1 ≤ lam)
    (hbσ : b * √(Real.log m) ≤ lam * σ)
    (hJ : ∀ t ∈ T, ∀ s ∈ T, lTwoDist (restrictCoords J t) (restrictCoords J s) ≤ c)
    (hinf : ∀ t ∈ T, ∀ s ∈ T, ∀ i, |t i - s i| ≤ b) :
    ∃ p : Fin m → Fin n → ℝ, (∀ l, p l ∈ T) ∧ (T ⊆ ⋃ l, lTwoBall (p l) σ ∨
      (bernoulliB (restrictCoords J '' (T \ ⋃ l, lTwoBall (p l) σ))).toReal ≤
        (bernoulliB T).toReal - (σ / (4 * lam * 20000) - 9 * c) * √(Real.log m)) := by
  have h := exists_bernoulliB_restrictCoords_sdiff_le bernoulliConcentration_four
    bernoulliSudakovMinoration (by norm_num) hT J hm hb hc hσ hlam hbσ hJ hinf
  rwa [sqrt_four_eq_two, show max (4 * 2 + 1 : ℝ) (20000 : ℝ)⁻¹ = 9 by norm_num] at h

/-! ### Non-vacuity -/

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

/-- Non-vacuity of `exists_cover_bernoulliB_add_le_four`: all hypotheses hold for the two-point
set `T = {0, 1} ⊆ ℝ¹`, `m = 2`, `b = 1` and `σ = 1` (`√log 2 ≤ 1`), with a positive gain
`σ √log m = √log 2 > 0`. -/
theorem exists_cover_bernoulliB_add_le_four_two_point :
    (∃ C : Fin (2 - 1) → Set (Fin 1 → ℝ), (∀ k, C k ⊆ {0, 1}) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (240000 * 1)) ∧
      ∀ D ⊆ ({0, 1} : Set (Fin 1 → ℝ)) \ ⋃ k, C k, D.Nonempty →
        lTwoDiam D ≤ ENNReal.ofReal 1 →
          bernoulliB D + ENNReal.ofReal (1 * √(Real.log (2 : ℕ))) ≤
            bernoulliB ({0, 1} : Set (Fin 1 → ℝ))) ∧
    0 < 1 * √(Real.log (2 : ℕ)) := by
  refine ⟨exists_cover_bernoulliB_add_le_four (b := 1) two_pos ?_ ?_, ?_⟩
  · rintro t (rfl | rfl) i <;> simp
  · rw [one_mul, Real.sqrt_le_one]
    exact_mod_cast log_two_lt_one.le
  · rw [one_mul, Real.sqrt_pos]
    exact Real.log_pos (by norm_num)

/-- Non-vacuity of `exists_bernoulliB_restrictCoords_sdiff_le_four`: all hypotheses hold for
`T = {0, 1} ⊆ ℝ¹`, `J = ∅`, `m = 2`, `b = σ = λ = 1` and `c = 10⁻⁶` (`√log 2 ≤ 1`;
`d_∅ ≡ 0`), and the gain `(σ/(4 λ · 20000) − 9 c) √log m` is positive. -/
theorem exists_bernoulliB_restrictCoords_sdiff_le_four_two_point :
    (∃ p : Fin 2 → Fin 1 → ℝ, (∀ l, p l ∈ ({0, 1} : Set (Fin 1 → ℝ))) ∧
      (({0, 1} : Set (Fin 1 → ℝ)) ⊆ ⋃ l, lTwoBall (p l) 1 ∨
        (bernoulliB (restrictCoords ∅ '' (({0, 1} : Set (Fin 1 → ℝ)) \
            ⋃ l, lTwoBall (p l) 1))).toReal ≤
          (bernoulliB ({0, 1} : Set (Fin 1 → ℝ))).toReal -
            (1 / (4 * 1 * 20000) - 9 * (1 / 1000000)) * √(Real.log (2 : ℕ)))) ∧
    0 < (1 / (4 * 1 * 20000) - 9 * (1 / 1000000 : ℝ)) * √(Real.log (2 : ℕ)) := by
  refine ⟨exists_bernoulliB_restrictCoords_sdiff_le_four ⟨0, Or.inl rfl⟩ ∅ two_pos one_pos
    (by norm_num) one_pos le_rfl ?_ ?_ ?_, ?_⟩
  · rw [one_mul, one_mul, Real.sqrt_le_one]
    exact_mod_cast log_two_lt_one.le
  · intro t _ s _
    have h0 : ∀ x : Fin 1 → ℝ, restrictCoords ∅ x = 0 := fun x ↦ by
      funext i; simp [restrictCoords]
    rw [h0, h0]
    simp [lTwoDist]
  · rintro t (rfl | rfl) s (rfl | rfl) i <;> simp
  · refine mul_pos (by norm_num) (Real.sqrt_pos.2 (Real.log_pos (by norm_num)))

end EmpiricalProcess.BernoulliProcess
