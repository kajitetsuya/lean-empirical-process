/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxGrenander

/-!
# The switching relation of the Grenander estimator fails with `≤`

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, p. 403). For the
Grenander estimator `f̂ₙ` (the left derivative of the least concave majorant of the empirical
distribution function `𝔽ₙ` on `[0, ∞)`) and the largest point of maximum `ŝₙ(a)` of
`s ↦ 𝔽ₙ(s) − as` over `s ≥ 0`, the book states the switching relation
`f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (proved for every sample, `t > 0` and `a > 0` in
`MonotoneDensity.grenanderEstimator_lt_iff`), and adds in a footnote that the relationship is
wrong if the two strict inequalities are replaced by `≤`. This file proves the footnote, in a
strong form: for **every** sample with at least one positive observation, **both** directions of
the `≤`-relation fail.

## Main declarations

* `MonotoneDensity.le_lastSwitchingArgmax`, `MonotoneDensity.lastSwitchingArgmax_le`: for a
  largest observation `y_{i₀} > 0` and `0 < a < 1/(n y_{i₀})`, `ŝₙ(a) = y_{i₀}`; always
  `ŝₙ(a) ≤ y_{i₀}` (for `y_{i₀} ≥ 0`).
* `MonotoneDensity.grenanderEstimator_pos_of_le_max`: `f̂ₙ(t) > 0` for `0 < t ≤ max_i yᵢ` when
  `max_i yᵢ > 0` (other observations may be nonpositive).
* `MonotoneDensity.lt_lastSwitchingArgmax_grenanderEstimator`: at every `t ∈ (0, max_i yᵢ]`
  that is not an observation (so `t < max_i yᵢ`), `a = f̂ₙ(t) > 0` has `f̂ₙ(t) ≤ a` but `ŝₙ(a) > t`.
* `MonotoneDensity.lastSwitchingArgmax_le_lt_grenanderEstimator`: at `t = max_i yᵢ` and
  `a = f̂ₙ(t)/2 > 0`, `ŝₙ(a) ≤ t` but `f̂ₙ(t) > a`.
* `MonotoneDensity.not_grenanderEstimator_le_iff`: **the footnote**: for every sample with a
  positive observation, both implications of `f̂ₙ(t) ≤ a ⟺ ŝₙ(a) ≤ t` fail for some `t, a > 0`;
  `MonotoneDensity.not_forall_grenanderEstimator_le_iff` states it as the negation of the
  `≤`-relation; `MonotoneDensity.not_forall_grenanderEstimator_le_iff_one` is the one-point
  sample `y₁ = 1`.

## Compared with the book

* The footnote is confirmed; the counterexamples are not exceptional: the first implication fails
  at every `t ∈ (0, max_i yᵢ]` that is not an observation, the second at the largest
  observation. Ties and nonpositive observations are allowed; only one positive observation is
  needed (with no positive observation `ŝₙ(a) = 0` and `f̂ₙ = 0` on `(0, ∞)`, and the relation
  holds trivially for `t, a > 0`; this case is not formalized).
-/

namespace EmpiricalProcess

namespace MonotoneDensity

open Set Filter Topology
open WindowEstimator IntervalIndicators

section SwitchingLe

variable {n : ℕ} (y : Fin n → ℝ)

/-- `𝔽ₙ(u) = 1` from the largest observation on. -/
private theorem empCdf_eq_one_of_le {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀) {u : ℝ}
    (hu : y i₀ ≤ u) : (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i₀).ne'
  have h1 : ∀ i, halfLine u (y i) = 1 := fun i => by
    simp [halfLine, indicator_of_mem (show y i ∈ Iic u from (hmax i).trans hu)]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hn

/-- `𝔽ₙ(u) ≤ 1 − 1/n` below an observation `y_{i₀}`. -/
private theorem empCdf_le_of_lt {i₀ : Fin n} {u : ℝ} (hu : u < y i₀) :
    (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) ≤ 1 - (n : ℝ)⁻¹ := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i₀
  have h0 : halfLine u (y i₀) = 0 := by
    simp [halfLine, indicator_of_notMem (show y i₀ ∉ Iic u from not_le.2 hu)]
  have hle : ∀ i, halfLine u (y i) ≤ 1 := fun i => by
    simp only [halfLine]
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0, zero_add]
  have hs : ∑ i ∈ Finset.univ.erase i₀, halfLine u (y i) ≤ (n : ℝ) - 1 := by
    calc ∑ i ∈ Finset.univ.erase i₀, halfLine u (y i)
        ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle i
      _ = (n : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Fin.pos i₀), Nat.cast_one]
  calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, halfLine u (y i)
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 - (n : ℝ)⁻¹ := by field_simp

/-- `ŝₙ(a)` is `0` or `max(yᵢ, 0)` for some `i`. -/
private theorem lastSwitchingArgmax_eq_zero_or (a : ℝ) :
    lastSwitchingArgmax y a = 0 ∨ ∃ i, max (y i) 0 = lastSwitchingArgmax y a := by
  have hmem := (Finset.mem_filter.1 (lastSwitchingArgmax_mem (a := a) y)).1
  simpa only [switchingCandidates, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] using hmem

/-- **`ŝₙ(a)` is the largest observation for small `a > 0`**: if `y_{i₀} > 0` is a largest
observation and `0 < a` with `a y_{i₀} < 1/n`, then `ŝₙ(a) ≥ y_{i₀}` (with
`lastSwitchingArgmax_le`, `ŝₙ(a) = y_{i₀}`). -/
theorem le_lastSwitchingArgmax {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀) (hy : 0 < y i₀) {a : ℝ}
    (ha : 0 < a) (hay : a * y i₀ < (n : ℝ)⁻¹) : y i₀ ≤ lastSwitchingArgmax y a := by
  by_contra hlt
  push Not at hlt
  have h1 := (lastSwitchingArgmax_spec y ha).1 (y i₀) hy.le
  rw [empCdf_eq_one_of_le y hmax le_rfl] at h1
  have h2 := empCdf_le_of_lt y hlt
  have h3 : 0 ≤ a * lastSwitchingArgmax y a := mul_nonneg ha.le (lastSwitchingArgmax_nonneg y)
  linarith

/-- `ŝₙ(a)` never exceeds a largest observation `y_{i₀} ≥ 0`. -/
theorem lastSwitchingArgmax_le {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀) (hy : 0 ≤ y i₀) (a : ℝ) :
    lastSwitchingArgmax y a ≤ y i₀ := by
  rcases lastSwitchingArgmax_eq_zero_or y a with h | ⟨i, h⟩
  · rw [h]; exact hy
  · rw [← h]; exact max_le (hmax i) hy

/-- `ŝₙ(a) ≠ t` for `t > 0` that is not an observation. -/
private theorem lastSwitchingArgmax_ne {t : ℝ} (ht : 0 < t) (hty : ∀ i, y i ≠ t) (a : ℝ) :
    lastSwitchingArgmax y a ≠ t := by
  rcases lastSwitchingArgmax_eq_zero_or y a with h | ⟨i, h⟩
  · rw [h]; exact ht.ne
  · rw [← h]
    intro he
    rcases le_total (y i) 0 with hi | hi
    · rw [max_eq_right hi] at he; exact ht.ne he
    · rw [max_eq_left hi] at he; exact hty i he

/-- **The Grenander estimator is positive up to the largest observation**: if `y_{i₀} > 0` is a
largest observation, then `f̂ₙ(t) > 0` for `0 < t ≤ y_{i₀}`. -/
theorem grenanderEstimator_pos_of_le_max {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀) (hy : 0 < y i₀)
    {t : ℝ} (ht : 0 < t) (hti : t ≤ y i₀) : 0 < grenanderEstimator y t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i₀
  set a : ℝ := (n : ℝ)⁻¹ / (2 * y i₀) with hadef
  have ha : 0 < a := by positivity
  have hay : a * y i₀ < (n : ℝ)⁻¹ := by
    have e : a * y i₀ = (n : ℝ)⁻¹ / 2 := by
      rw [hadef, div_mul_eq_mul_div, mul_div_mul_right _ _ hy.ne']
    rw [e]
    linarith [inv_pos.2 hn]
  refine ha.trans_le (not_lt.1 fun hlt => ?_)
  have h1 := (grenanderEstimator_lt_iff y ha ht).1 hlt
  have h2 := le_lastSwitchingArgmax y hmax hy ha hay
  linarith

/-- **First implication of the `≤`-relation fails** at every `t ∈ (0, max_i yᵢ]` that is not an
observation: with `a = f̂ₙ(t)` (which is `> 0`), `f̂ₙ(t) ≤ a` holds but `ŝₙ(a) > t`. -/
theorem lt_lastSwitchingArgmax_grenanderEstimator {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀)
    (hy : 0 < y i₀) {t : ℝ} (ht : 0 < t) (hti : t ≤ y i₀) (hty : ∀ i, y i ≠ t) :
    0 < grenanderEstimator y t ∧ t < lastSwitchingArgmax y (grenanderEstimator y t) := by
  have hpos := grenanderEstimator_pos_of_le_max y hmax hy ht hti
  refine ⟨hpos, lt_of_le_of_ne ?_ (lastSwitchingArgmax_ne y ht hty _).symm⟩
  exact not_lt.1 fun h => lt_irrefl _ ((grenanderEstimator_lt_iff y hpos ht).2 h)

/-- **Second implication of the `≤`-relation fails** at the largest observation `t = y_{i₀} > 0`:
with `a = f̂ₙ(t)/2` (which is `> 0`), `ŝₙ(a) ≤ t` holds but `f̂ₙ(t) > a`. -/
theorem lastSwitchingArgmax_le_lt_grenanderEstimator {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀)
    (hy : 0 < y i₀) :
    0 < grenanderEstimator y (y i₀) / 2 ∧
      lastSwitchingArgmax y (grenanderEstimator y (y i₀) / 2) ≤ y i₀ ∧
      grenanderEstimator y (y i₀) / 2 < grenanderEstimator y (y i₀) := by
  have hpos := grenanderEstimator_pos_of_le_max y hmax hy hy le_rfl
  exact ⟨by positivity, lastSwitchingArgmax_le y hmax hy.le _, by linarith⟩

/-- **The footnote to Example 3.2.14** (van der Vaart and Wellner (2023), p. 403): the switching
relation `f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (`grenanderEstimator_lt_iff`) is wrong with `≤` in place of
both `<`. For **every** sample with at least one positive observation, **both** implications of
`f̂ₙ(t) ≤ a ⟺ ŝₙ(a) ≤ t` fail for suitable `t > 0` and `a > 0`. -/
theorem not_grenanderEstimator_le_iff (hpos : ∃ i, 0 < y i) :
    (∃ t a : ℝ, 0 < t ∧ 0 < a ∧ grenanderEstimator y t ≤ a ∧ t < lastSwitchingArgmax y a) ∧
      ∃ t a : ℝ, 0 < t ∧ 0 < a ∧ lastSwitchingArgmax y a ≤ t ∧ a < grenanderEstimator y t := by
  obtain ⟨j, hj⟩ := hpos
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max y
  have hy : 0 < y i₀ := hj.trans_le (hmax j)
  obtain ⟨t, ⟨ht0, hty0⟩, htr⟩ := ((Set.Ioo_infinite hy).sdiff (Set.finite_range y)).nonempty
  have hty : ∀ i, y i ≠ t := fun i h => htr ⟨i, h⟩
  obtain ⟨h1, h2⟩ := lt_lastSwitchingArgmax_grenanderEstimator y hmax hy ht0 hty0.le hty
  obtain ⟨h3, h4, h5⟩ := lastSwitchingArgmax_le_lt_grenanderEstimator y hmax hy
  exact ⟨⟨t, _, ht0, h1, le_rfl, h2⟩, ⟨y i₀, _, hy, h3, h4, h5⟩⟩

/-- **The footnote to Example 3.2.14**, as the negation of the `≤`-relation: for every sample
with a positive observation, it is not true that `f̂ₙ(t) ≤ a ⟺ ŝₙ(a) ≤ t` for all `t, a > 0`. -/
theorem not_forall_grenanderEstimator_le_iff (hpos : ∃ i, 0 < y i) :
    ¬ ∀ t a : ℝ, 0 < t → 0 < a → (grenanderEstimator y t ≤ a ↔ lastSwitchingArgmax y a ≤ t) := by
  intro h
  obtain ⟨⟨t, a, ht, ha, h1, h2⟩, -⟩ := not_grenanderEstimator_le_iff y hpos
  exact absurd ((h t a ht ha).1 h1) (not_le.2 h2)

/-- The footnote for the one-point sample `y₁ = 1`. -/
theorem not_forall_grenanderEstimator_le_iff_one :
    ¬ ∀ t a : ℝ, 0 < t → 0 < a → (grenanderEstimator (fun _ : Fin 1 => (1 : ℝ)) t ≤ a ↔
      lastSwitchingArgmax (fun _ : Fin 1 => (1 : ℝ)) a ≤ t) :=
  not_forall_grenanderEstimator_le_iff _ ⟨0, one_pos⟩

end SwitchingLe

end MonotoneDensity

end EmpiricalProcess
