/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegression
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Kur, Gao, Guntuboyina and Sen (2024): the boundary step fails for irrational facets

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The proof of Theorem 4.11 in
the Supplement (p. 38) ends as follows: the set `Ω \ Ω₀` "can be decomposed into at most `2F`
pieces of width `δ`", and "by Khinchine's flatness theorem, the grid points in `Ω \ Ω₀` are
contained in `cF` hyperplanes for some constant `c`", after which the dimension is reduced by
induction. Here `Ω` is a polytope of the form (14) satisfying (3) and the grid is `δℤᵈ`
(display (15)), with `c` not depending on `δ`.

This file gives a counterexample to that step in `d = 2`. Let `φ` be the golden ratio,
`v = (1, φ)/√(1 + φ²)` and `Ω = {y ∈ ℝ² : |y₁| ≤ 1/4, |⟨v, y⟩| ≤ 1/4}` (`goldenParallelogram`),
a parallelogram satisfying (3) with `r = 1/4` (`isNormalizedBody_goldenParallelogram`) and of the
form (14) with `F = 2` slabs (`isSlabDomain_goldenParallelogram`). For its facet
`{⟨v, y⟩ = 1/4}` and every width `ηδ` with `1/√(1 + φ²) ≤ η ≤ 1`, the grid points of the layer
`{y ∈ Ω : ⟨v, y⟩ ≥ 1/4 − ηδ}` (`goldenLayer`) cannot be covered by `M` lines once
`δ ≤ 1/(4((5M + 4)² + 1))` (`not_subset_iUnion_lines_goldenLayer`).

The paper's layers (Supplement, Section C.7.2, p. 35): `mᵢ`, `nᵢ` are the smallest integers with
`2^{−mᵢ} aᵢ ≤ δ` and `2^{−nᵢ} bᵢ ≤ δ`, the slab offsets are measured from the John centre `θ₀`,
and the layer along the facet `{vᵢᵀ(x − θ₀) = bᵢ}` has width `2^{−nᵢ} bᵢ ∈ (δ/2, δ]`. For this
`Ω`, `θ₀ = 0` and `b = 1/4`, so the layer is `goldenLayer η δ` with `η = 2^{−n}/(4δ) ∈ (1/2, 1]`.
The theorem's range of `η` misses `(1/2, 1/√(1 + φ²))`, but at the dyadic spacings
`δ = 2^{−k}/4` one has `η = 1`, and this sequence `δ → 0` already refutes a bound `c F`
independent of `δ`. The layer here is closed (`⟨v, y⟩ ≥ 1/4 − ηδ`) where the paper's may be
strict; the two differ on one line, so `M` lines covering the paper's set give `M + 1` covering
`goldenLayer`, and `Ω \ Ω₀` contains the paper's layer.

## The argument

* `one_le_abs_add_mul_goldenRatio`: `φ` is badly approximable, `|m + kφ| (|m + kφ| + √5 |k|) ≥ 1`
  for integers `(m, k) ≠ 0` (the norm `m² + mk − k²` of `m + kφ` is a nonzero integer).
* `card_le_of_goldenStrip_line`: a set `P` of integer points `(a, b)` with `0 ≤ b ≤ B` and
  `a + bφ` in a window of length `w`, all on one line, has at most `√(B w (w + √5)) + w + 1`
  points. On a non-horizontal line, two points at vertical distance `g ≥ 1` have
  `|a − a' + (b − b')φ| = |θ| g` for the slope parameter `θ` of the line, so `1 ≤ |θ| g² (w + √5)`
  by the first item, while `|θ| g ≤ w`; hence consecutive points are `≥ (|θ| (w + √5))^{−1/2}`
  apart in a range of length `≤ min(B, w/|θ|)`.
* In the layer, every row `y₁ = δb`, `0 ≤ b ≤ ⌊1/(4δ)⌋`, contains a grid point (the window has
  length `η √(1 + φ²) ≥ 1`), so the layer has `≥ 1/(4δ)` grid points, while `M` lines contain at
  most `M (√(10/(4δ)) + 3)` of them.

## Scope

* This refutes the cited step, not Theorem 4.11 itself: the bound (52) near an irrational facet
  is neither proved nor disproved here (the decomposition of `ConvexRegressionBoundary.lean`
  would need pieces other than lattice hyperplanes there).
* The rational case of the step holds (`exists_finset_int_of_mem_slab`,
  `ConvexRegressionBoundary.lean`).
* Layers thinner than `δ/√(1 + φ²)` are not treated (the lower count would need an
  equidistribution argument); this covers the paper's layer widths `2^{−n} b ∈ (δ/2, δ]` only
  in part, but includes the dyadic spacings where the width is exactly `δ` (see above).
-/

namespace EmpiricalProcess.ConvexRegression

open Set Real
open scoped goldenRatio

/-! ### The golden ratio is badly approximable -/

theorem one_le_abs_mul_goldenConj (m k : ℤ) (h : m ≠ 0 ∨ k ≠ 0) :
    1 ≤ |(m : ℝ) + k * φ| * |(m : ℝ) + k * ψ| := by
  have hprod : ((m : ℝ) + k * φ) * ((m : ℝ) + k * ψ) = ((m ^ 2 + m * k - k ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination ((m : ℝ) * k) * goldenRatio_add_goldenConj +
      ((k : ℝ) ^ 2) * goldenRatio_mul_goldenConj
  have hne1 : (m : ℝ) + k * φ ≠ 0 := by
    rcases eq_or_ne k 0 with hk | hk
    · have hm : m ≠ 0 := h.resolve_right (not_not.2 hk)
      subst hk
      simpa using hm
    · exact ((goldenRatio_irrational.intCast_mul hk).intCast_add m).ne_zero
  have hne2 : (m : ℝ) + k * ψ ≠ 0 := by
    rcases eq_or_ne k 0 with hk | hk
    · have hm : m ≠ 0 := h.resolve_right (not_not.2 hk)
      subst hk
      simpa using hm
    · exact ((goldenConj_irrational.intCast_mul hk).intCast_add m).ne_zero
  have hz : (m ^ 2 + m * k - k ^ 2 : ℤ) ≠ 0 := by
    intro h0
    apply mul_ne_zero hne1 hne2
    rw [hprod, h0, Int.cast_zero]
  rw [← abs_mul, hprod]
  have := Int.one_le_abs hz
  have h' : ((1 : ℤ) : ℝ) ≤ ((|m ^ 2 + m * k - k ^ 2| : ℤ) : ℝ) := by exact_mod_cast this
  simpa using h'

/-- **The golden ratio is badly approximable**: for integers `(m, k) ≠ (0, 0)`,
`|m + kφ| (|m + kφ| + √5 |k|) ≥ 1`. In particular `|m + kφ| ≥ 1/((w + √5)|k|)` whenever
`|m + kφ| ≤ w` and `k ≠ 0`. -/
theorem one_le_abs_add_mul_goldenRatio (m k : ℤ) (h : m ≠ 0 ∨ k ≠ 0) :
    1 ≤ |(m : ℝ) + k * φ| * (|(m : ℝ) + k * φ| + √5 * |(k : ℝ)|) := by
  have h1 := one_le_abs_mul_goldenConj m k h
  have h2 : |(m : ℝ) + k * ψ| ≤ |(m : ℝ) + k * φ| + √5 * |(k : ℝ)| := by
    have e : (m : ℝ) + k * ψ = ((m : ℝ) + k * φ) - k * √5 := by
      rw [← goldenRatio_sub_goldenConj]
      ring
    rw [e]
    have hk : |(k : ℝ) * √5| = √5 * |(k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5), mul_comm]
    rw [abs_le]
    constructor <;> linarith [le_abs_self ((m : ℝ) + k * φ), neg_abs_le ((m : ℝ) + k * φ),
      le_abs_self ((k : ℝ) * √5), neg_abs_le ((k : ℝ) * √5)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-! ### Few strip points on a line -/

private theorem natCast_toNat_of_nonneg {z : ℤ} (hz : 0 ≤ z) : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
  have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
  exact_mod_cast this

/-- **A line meets a golden strip in few integer points.** Let `P` be a finite set of integer
points `(a, b)` with `0 ≤ b ≤ B` and `s ≤ a + bφ ≤ s + w` (`w ≥ 0`), all on one line
`u₀ a + u₁ b = c` with `(u₀, u₁) ≠ 0`. Then `#P ≤ √(B w (w + √5)) + w + 1`. -/
theorem card_le_of_goldenStrip_line {P : Finset (ℤ × ℤ)} {s w : ℝ} {B : ℕ} (hw : 0 ≤ w)
    (hP : ∀ p ∈ P, 0 ≤ p.2 ∧ p.2 ≤ B ∧ s ≤ (p.1 : ℝ) + p.2 * φ ∧ (p.1 : ℝ) + p.2 * φ ≤ s + w)
    {u₀ u₁ c : ℝ} (hu : u₀ ≠ 0 ∨ u₁ ≠ 0) (hline : ∀ p ∈ P, u₀ * p.1 + u₁ * p.2 = c) :
    (P.card : ℝ) ≤ √(B * w * (w + √5)) + w + 1 := by
  classical
  have hR0 : 0 ≤ √(B * w * (w + √5)) := Real.sqrt_nonneg _
  rcases P.eq_empty_or_nonempty with hPe | hne
  · rw [hPe, Finset.card_empty, Nat.cast_zero]
    linarith
  -- differences of strip values
  have hdiff : ∀ p ∈ P, ∀ q ∈ P,
      |((p.1 : ℝ) - q.1) + ((p.2 : ℝ) - q.2) * φ| ≤ w := by
    intro p hp q hq
    obtain ⟨-, -, h1, h2⟩ := hP p hp
    obtain ⟨-, -, h3, h4⟩ := hP q hq
    rw [abs_le]
    constructor <;> nlinarith
  rcases eq_or_ne u₀ 0 with h0 | h0
  · -- a horizontal line: all points share `b`
    have hu₁ : u₁ ≠ 0 := hu.resolve_left (not_not.2 h0)
    have hb : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 := by
      intro p hp q hq
      have h1 := hline p hp
      have h2 := hline q hq
      rw [h0, zero_mul, zero_add] at h1 h2
      have : (p.2 : ℝ) = q.2 := mul_left_cancel₀ hu₁ (h1.trans h2.symm)
      exact_mod_cast this
    obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image (fun p => p.1) hne
    have hcard : P.card ≤ (Finset.range (⌊w⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1 - p₀.1).toNat) (fun p hp => ?_)
        (fun p hp q hq hpq => ?_)
      · have hp' : p ∈ P := hp
        have hnn : 0 ≤ p.1 - p₀.1 := sub_nonneg.2 (hmin p hp')
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        refine Nat.le_floor ?_
        rw [natCast_toNat_of_nonneg hnn]
        have h := hdiff p hp' p₀ hp₀
        rw [hb p hp' p₀ hp₀, sub_self, zero_mul, add_zero] at h
        push_cast
        exact (le_abs_self _).trans h
      · have hp' : p ∈ P := hp
        have hq' : q ∈ P := hq
        have h1 : 0 ≤ p.1 - p₀.1 := sub_nonneg.2 (hmin p hp')
        have h2 : 0 ≤ q.1 - p₀.1 := sub_nonneg.2 (hmin q hq')
        simp only at hpq
        have : p.1 - p₀.1 = q.1 - p₀.1 := by
          rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, hpq]
        exact Prod.ext (by linarith) (hb p hp' q hq')
    rw [Finset.card_range] at hcard
    have : (P.card : ℝ) ≤ ⌊w⌋₊ + 1 := by exact_mod_cast hcard
    have := Nat.floor_le hw
    linarith
  · -- a non-horizontal line, with slope parameter `θ`
    set θ := φ - u₁ / u₀ with hθ
    have hslope : ∀ p ∈ P, ∀ q ∈ P,
        ((p.1 : ℝ) - q.1) + ((p.2 : ℝ) - q.2) * φ = ((p.2 : ℝ) - q.2) * θ := by
      intro p hp q hq
      have h1 := hline p hp
      have h2 := hline q hq
      have : ((p.1 : ℝ) - q.1) = -(u₁ / u₀) * ((p.2 : ℝ) - q.2) := by
        field_simp
        linarith
      rw [this, hθ]
      ring
    -- distinct points have distinct `b`, and the Diophantine bound
    have hkey : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        1 ≤ |θ| * ((p.2 : ℝ) - q.2) ^ 2 * (w + √5) := by
      intro p hp q hq hpq
      have hk : p.2 - q.2 ≠ 0 := by
        intro hk
        apply hpq
        have hk' : (p.2 : ℝ) - q.2 = 0 := by exact_mod_cast hk
        have h := hslope p hp q hq
        rw [hk', zero_mul, zero_mul, add_zero, sub_eq_zero] at h
        exact Prod.ext (by exact_mod_cast h) (by linarith)
      have hD := one_le_abs_add_mul_goldenRatio (p.1 - q.1) (p.2 - q.2) (Or.inr hk)
      push_cast at hD
      rw [hslope p hp q hq] at hD
      have hw' := hdiff p hp q hq
      rw [hslope p hp q hq] at hw'
      have hk1 : (1 : ℝ) ≤ |(p.2 : ℝ) - q.2| := by
        have : (1 : ℤ) ≤ |p.2 - q.2| := Int.one_le_abs hk
        exact_mod_cast this
      set g := |(p.2 : ℝ) - q.2| with hg
      have hsq : ((p.2 : ℝ) - q.2) ^ 2 = g ^ 2 := (sq_abs _).symm
      rw [hsq]
      rw [abs_mul] at hD
      have e1 : |((p.2 : ℝ) - q.2) * θ| = g * |θ| := abs_mul _ _
      calc (1 : ℝ) ≤ g * |θ| * (g * |θ| + √5 * g) := by rw [← e1]; simpa [abs_mul] using hD
        _ ≤ g * |θ| * (w * g + √5 * g) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : g * |θ| ≤ w := by rw [← e1]; exact hw'
          nlinarith
        _ = |θ| * g ^ 2 * (w + √5) := by ring
    rcases eq_or_ne θ 0 with hθ0 | hθ0
    · have hle : P.card ≤ 1 := by
        refine Finset.card_le_one.2 fun p hp q hq => ?_
        by_contra hpq
        have := hkey p hp q hq hpq
        rw [hθ0, abs_zero, zero_mul, zero_mul] at this
        linarith
      have : (P.card : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
    · have hθpos : 0 < |θ| := abs_pos.2 hθ0
      have hw5 : 0 < w + √5 := by positivity
      set h := √(1 / (|θ| * (w + √5))) with hh
      have hhpos : 0 < h := Real.sqrt_pos.2 (by positivity)
      have hh2 : h ^ 2 = 1 / (|θ| * (w + √5)) := Real.sq_sqrt (by positivity)
      -- distinct points are at vertical distance at least `h`
      have hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |(p.2 : ℝ) - q.2| := by
        intro p hp q hq hpq
        have h1 := hkey p hp q hq hpq
        have h2 : h ^ 2 ≤ |(p.2 : ℝ) - q.2| ^ 2 := by
          rw [hh2, sq_abs, div_le_iff₀ (by positivity)]
          linarith
        by_contra hlt
        push Not at hlt
        nlinarith [abs_nonneg ((p.2 : ℝ) - q.2)]
      obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image (fun p => p.2) hne
      set R := √(B * w * (w + √5)) with hR
      have hcard : P.card ≤ (Finset.range (⌊R⌋₊ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun p => ⌊((p.2 : ℝ) - p₀.2) / h⌋₊)
          (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        · have hp' : p ∈ P := hp
          rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
          refine Nat.floor_le_floor ?_
          have hx0 : (0 : ℝ) ≤ (p.2 : ℝ) - p₀.2 := by
            have := hmin p hp'
            have : ((p₀.2 : ℤ) : ℝ) ≤ p.2 := by exact_mod_cast this
            linarith
          have hxB : (p.2 : ℝ) - p₀.2 ≤ B := by
            obtain ⟨-, h2, -, -⟩ := hP p hp'
            obtain ⟨h3, -, -, -⟩ := hP p₀ hp₀
            have : (p.2 : ℝ) ≤ B := by exact_mod_cast h2
            have : (0 : ℝ) ≤ p₀.2 := by exact_mod_cast h3
            linarith
          have hxθ : |θ| * ((p.2 : ℝ) - p₀.2) ≤ w := by
            have := hdiff p hp' p₀ hp₀
            rw [hslope p hp' p₀ hp₀, abs_mul, abs_of_nonneg hx0, mul_comm] at this
            exact this
          rw [Real.le_sqrt (by positivity) (by positivity), div_pow, hh2]
          rw [div_div_eq_mul_div, div_one]
          calc ((p.2 : ℝ) - p₀.2) ^ 2 * (|θ| * (w + √5))
              = ((p.2 : ℝ) - p₀.2) * (|θ| * ((p.2 : ℝ) - p₀.2)) * (w + √5) := by ring
            _ ≤ B * w * (w + √5) := by
              refine mul_le_mul_of_nonneg_right ?_ hw5.le
              exact mul_le_mul hxB hxθ (by positivity) (by positivity)
        · have hp' : p ∈ P := hp
          have hq' : q ∈ P := hq
          by_contra hne'
          simp only at hpq
          set X := ((p.2 : ℝ) - p₀.2) / h
          set Y := ((q.2 : ℝ) - p₀.2) / h
          have hX0 : 0 ≤ X := by
            have := hmin p hp'
            have : ((p₀.2 : ℤ) : ℝ) ≤ p.2 := by exact_mod_cast this
            exact div_nonneg (by linarith) hhpos.le
          have hY0 : 0 ≤ Y := by
            have := hmin q hq'
            have : ((p₀.2 : ℤ) : ℝ) ≤ q.2 := by exact_mod_cast this
            exact div_nonneg (by linarith) hhpos.le
          have h1 := Nat.floor_le hX0
          have h2 := Nat.lt_floor_add_one X
          have h3 := Nat.floor_le hY0
          have h4 := Nat.lt_floor_add_one Y
          rw [hpq] at h1 h2
          have hXY : |X - Y| < 1 := by rw [abs_lt]; constructor <;> linarith
          have hdiffXY : X - Y = ((p.2 : ℝ) - q.2) / h := by
            simp only [X, Y]
            ring
          rw [hdiffXY, abs_div, abs_of_pos hhpos, div_lt_one hhpos] at hXY
          exact absurd (hgap p hp' q hq' hne') (not_le.2 hXY)
      rw [Finset.card_range] at hcard
      have : (P.card : ℝ) ≤ ⌊R⌋₊ + 1 := by exact_mod_cast hcard
      have := Nat.floor_le (Real.sqrt_nonneg (B * w * (w + √5)))
      linarith

/-! ### The counterexample -/

/-- `√(1 + φ²)`, the length of `(1, φ)`. -/
noncomputable def goldenNorm : ℝ := √(1 + φ ^ 2)

private theorem goldenRatio_lt : φ < 1.62 := by
  have h5 : √5 < 2.24 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [goldenRatio]
  linarith

theorem one_le_goldenNorm : 1 ≤ goldenNorm := by
  rw [goldenNorm, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg φ]

theorem goldenNorm_lt_two : goldenNorm < 2 := by
  rw [goldenNorm, Real.sqrt_lt' (by norm_num)]
  nlinarith [goldenRatio_lt, goldenRatio_pos]

theorem goldenNorm_sq : goldenNorm ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)

/-- The unit normal `v = (1, φ)/√(1 + φ²)` of golden-ratio slope. -/
noncomputable def goldenNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / goldenNorm, φ / goldenNorm]

private theorem inner_fin_two (u y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u y = u 0 * y 0 + u 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem inner_goldenNormal (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ goldenNormal y = (y 0 + φ * y 1) / goldenNorm := by
  rw [inner_fin_two]
  simp [goldenNormal]
  ring

theorem norm_goldenNormal : ‖goldenNormal‖ = 1 := by
  have h1 : ‖goldenNormal‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_goldenNormal]
    have hk : goldenNorm ≠ 0 := by linarith [one_le_goldenNorm]
    simp only [goldenNormal]
    simp
    field_simp
    rw [goldenNorm_sq]
    ring
  have h0 : 0 ≤ ‖goldenNormal‖ := norm_nonneg _
  nlinarith

/-- The unit vector `e₁ = (0, 1)`. -/
noncomputable def unitVecSecond : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem inner_unitVecSecond (y : EuclideanSpace ℝ (Fin 2)) : inner ℝ unitVecSecond y = y 1 := by
  rw [inner_fin_two]
  simp [unitVecSecond]

theorem norm_unitVecSecond : ‖unitVecSecond‖ = 1 := by
  have h1 : ‖unitVecSecond‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitVecSecond]
    simp [unitVecSecond]
  have h0 : 0 ≤ ‖unitVecSecond‖ := norm_nonneg _
  nlinarith

/-- The parallelogram `Ω = {y : |y₁| ≤ 1/4, |⟨v, y⟩| ≤ 1/4}`, `v = (1, φ)/√(1 + φ²)`: its facets
`{⟨v, y⟩ = ±1/4}` have the irrational normal `v`. -/
def goldenParallelogram : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |y 1| ≤ 1 / 4 ∧ |inner ℝ goldenNormal y| ≤ 1 / 4}

/-- **`Ω` is of the form (14) with `F = 2` slabs** (display (14), p. 2798). -/
theorem isSlabDomain_goldenParallelogram : IsSlabDomain 2 goldenParallelogram := by
  refine ⟨![unitVecSecond, goldenNormal], fun _ => -(1 / 4), fun _ => 1 / 4, fun i => ?_, ?_⟩
  · fin_cases i
    · exact norm_unitVecSecond
    · exact norm_goldenNormal
  · ext y
    simp only [goldenParallelogram, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_unitVecSecond, abs_le]

/-- **`Ω` satisfies the normalization (3)** (p. 2792) with `r = 1/4`: it is closed and convex,
contains the ball of radius `1/4` and lies in the unit ball. -/
theorem isNormalizedBody_goldenParallelogram :
    IsNormalizedBody (1 / 4) goldenParallelogram := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy z hz a b ha hb hab
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    rw [abs_le] at hy1 hy2 hz1 hz2
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [abs_le]
      constructor <;> nlinarith
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, abs_le]
      constructor <;> nlinarith
  · have h1 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |y 1| ≤ 1 / 4} :=
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        continuous_const
    have h2 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |inner ℝ goldenNormal y| ≤ 1 / 4} :=
      isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const
    exact h1.inter h2
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨?_, ?_⟩
    · rw [← inner_unitVecSecond]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_unitVecSecond, one_mul]
      exact hy
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_goldenNormal, one_mul]
      exact hy
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [inner_goldenNormal, abs_div,
      abs_of_pos (show 0 < goldenNorm by linarith [one_le_goldenNorm]),
      div_le_iff₀ (show 0 < goldenNorm by linarith [one_le_goldenNorm])] at hy2
    rw [abs_le] at hy1 hy2
    have hk := goldenNorm_lt_two
    have hφ := goldenRatio_lt
    have hφ0 := goldenRatio_pos
    have hy0 : |y 0| ≤ 0.91 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_le] at hy0
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin_two]
      nlinarith
    nlinarith [norm_nonneg y]

/-- The layer `{y ∈ Ω : ⟨v, y⟩ ≥ 1/4 − ηδ}` of width `ηδ` along the facet `{⟨v, y⟩ = 1/4}`.
It is closed; a strict version `⟨v, y⟩ > 1/4 − ηδ` differs from it on one line, so a covering of
either by `M` lines gives a covering of the other by `M + 1`. -/
def goldenLayer (η δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y ∈ goldenParallelogram ∧ 1 / 4 - η * δ ≤ inner ℝ goldenNormal y}

theorem goldenLayer_subset (η δ : ℝ) : goldenLayer η δ ⊆ goldenParallelogram := fun _ h => h.1

private theorem ne_zero_or_ne_zero_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- **The boundary step of the proof of Theorem 4.11 fails for an irrational facet** (Kur, Gao,
Guntuboyina and Sen (2024), Supplement, proof of Theorem 4.11, p. 38: "the grid points in
`Ω \ Ω₀` are contained in `cF` hyperplanes for some constant `c`", for pieces of width `δ`).
For the parallelogram `Ω = goldenParallelogram` (of the form (14) with `F = 2` and satisfying
(3) with `r = 1/4`) and its facet `{⟨v, y⟩ = 1/4}` with irrational normal
`v = (1, φ)/√(1 + φ²)`: for every `M`, every `δ ∈ (0, 1/(4((5M + 4)² + 1))]` and every width
`ηδ` with `1/√(1 + φ²) ≤ η ≤ 1`, the grid points `δℤ² ∩ {y ∈ Ω : ⟨v, y⟩ ≥ 1/4 − ηδ}` are not
contained in any `M` lines `{y : ⟨uᵢ, y⟩ = cᵢ}`, `uᵢ ≠ 0`. So the number of hyperplanes needed
grows without bound as `δ → 0` (at least of order `δ^{−1/2}`, by
`card_le_of_goldenStrip_line`). With `η = 2^{−n}/(4δ)` this is the paper's layer (Supplement,
Section C.7.2, p. 35) whenever `η ≥ 1/√(1 + φ²)`, in particular at `δ = 2^{−k}/4` (`η = 1`). -/
theorem not_subset_iUnion_lines_goldenLayer (M : ℕ) {δ η : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ 1 / (4 * ((5 * M + 4) ^ 2 + 1))) (hη : 1 / goldenNorm ≤ η) (hη1 : η ≤ 1)
    (u : Fin M → EuclideanSpace ℝ (Fin 2)) (c : Fin M → ℝ) (hu : ∀ i, u i ≠ 0) :
    ¬ (gridSet 2 δ ∩ goldenLayer η δ ⊆ ⋃ i, {y | inner ℝ (u i) y = c i}) := by
  classical
  intro hcov
  set κ := goldenNorm with hκ_def
  have hκ1 : 1 ≤ κ := one_le_goldenNorm
  have hκ2 : κ < 2 := goldenNorm_lt_two
  have hκ0 : 0 < κ := by linarith
  have hηκ : 1 ≤ η * κ := by
    have := mul_le_mul_of_nonneg_right hη hκ0.le
    rwa [one_div, inv_mul_cancel₀ hκ0.ne'] at this
  have hη0 : 0 < η := by
    have : 0 < 1 / κ := by positivity
    linarith
  have hφ := goldenRatio_pos
  -- the number of rows
  set B := ⌊1 / (4 * δ)⌋₊ with hB_def
  have hK : (0 : ℝ) < 4 * ((5 * M + 4) ^ 2 + 1) := by positivity
  have hx : ((5 * M + 4 : ℕ) ^ 2 : ℝ) + 1 ≤ 1 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hK] at hδM
    push_cast
    nlinarith
  have hBge : (((5 * M + 4) ^ 2 : ℕ) : ℝ) ≤ B := by
    have : (5 * M + 4) ^ 2 ≤ B := Nat.le_floor (by push_cast at hx ⊢; linarith)
    exact_mod_cast this
  have hBδ : (B : ℝ) * δ ≤ 1 / 4 := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 1 / (4 * δ) by positivity)
    calc (B : ℝ) * δ ≤ 1 / (4 * δ) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = 1 / 4 := by field_simp
  have hδ2 : δ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 4 * ((5 * M + 4) ^ 2 + 1) := by nlinarith
    calc δ ≤ 1 / (4 * ((5 * M + 4) ^ 2 + 1)) := hδM
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos this
  -- one grid point in every row
  set s := κ / (4 * δ) - η * κ with hs
  let a : ℕ → ℤ := fun b => ⌈s - b * φ⌉
  have ha1 : ∀ b : ℕ, s ≤ (a b : ℝ) + b * φ := fun b => by
    have := Int.le_ceil (s - b * φ)
    linarith
  have ha2 : ∀ b : ℕ, (a b : ℝ) + b * φ < s + 1 := fun b => by
    have := Int.ceil_lt_add_one (s - b * φ)
    linarith
  let pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun b => WithLp.toLp 2 ![δ * a b, δ * b]
  have hpt0 : ∀ b, pt b 0 = δ * a b := fun b => by simp [pt]
  have hpt1 : ∀ b, pt b 1 = δ * b := fun b => by simp [pt]
  have hinner : ∀ b, inner ℝ goldenNormal (pt b) = δ * ((a b : ℝ) + b * φ) / κ := fun b => by
    rw [inner_goldenNormal, hpt0, hpt1]
    ring
  have hmem : ∀ b ∈ Finset.range (B + 1), pt b ∈ gridSet 2 δ ∩ goldenLayer η δ := by
    intro b hb
    have hbB : (b : ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    have hlo : 1 / 4 - η * δ ≤ inner ℝ goldenNormal (pt b) := by
      rw [hinner, le_div_iff₀ hκ0]
      have := mul_le_mul_of_nonneg_left (ha1 b) hδ.le
      have e : δ * s = (1 / 4 - η * δ) * κ := by rw [hs]; field_simp
      linarith
    have hhi : inner ℝ goldenNormal (pt b) ≤ 1 / 4 := by
      rw [hinner, div_le_iff₀ hκ0]
      have := mul_le_mul_of_nonneg_left (ha2 b).le hδ.le
      have e : δ * (s + 1) = 1 / 4 * κ - η * δ * κ + δ := by rw [hs]; field_simp
      nlinarith
    refine ⟨fun i => ?_, ⟨?_, ?_⟩, hlo⟩
    · fin_cases i
      · exact ⟨a b, by simp [pt, mul_comm]⟩
      · exact ⟨b, by simp [pt, mul_comm]⟩
    · rw [hpt1, abs_of_nonneg (by positivity)]
      nlinarith
    · rw [abs_le]
      constructor <;> nlinarith
  -- choose a covering line for every row
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have := hcov (hmem 0 (by simp))
    simp at this
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hidx : ∀ b ∈ Finset.range (B + 1), ∃ i, inner ℝ (u i) (pt b) = c i := by
    intro b hb
    have := hcov (hmem b hb)
    simpa using this
  choose! idx hidx' using hidx
  -- count each fiber with the line bound
  set w := η * κ with hw
  have hw2 : w ≤ 2 := by nlinarith
  have hfib : ∀ i : Fin M, ((((Finset.range (B + 1)).filter fun b => idx b = i).card : ℕ) : ℝ) ≤
      √(B * w * (w + √5)) + w + 1 := by
    intro i
    set F := (Finset.range (B + 1)).filter fun b => idx b = i
    have hinj : Set.InjOn (fun b : ℕ => ((a b, (b : ℤ)) : ℤ × ℤ)) F := by
      intro b _ b' _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      exact h.2
    have hcnt := card_le_of_goldenStrip_line (P := F.image fun b => ((a b, (b : ℤ)) : ℤ × ℤ))
      (s := s) (w := w) (B := B) (by linarith) (fun p hp => ?_)
      (u₀ := u i 0) (u₁ := u i 1) (c := c i / δ) (ne_zero_or_ne_zero_of_ne_zero (hu i))
      (fun p hp => ?_)
    · rwa [Finset.card_image_of_injOn hinj] at hcnt
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
      have hb' := (Finset.mem_filter.1 hb).1
      have hbB : b ≤ B := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb')
      refine ⟨show (0 : ℤ) ≤ (b : ℤ) by positivity,
        show (b : ℤ) ≤ (B : ℤ) by exact_mod_cast hbB, ?_, ?_⟩
      · simpa using ha1 b
      · have := ha2 b
        simp only [Int.cast_natCast]
        linarith
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hb', hbi⟩ := Finset.mem_filter.1 hb
      have h := hidx' b hb'
      rw [hbi, inner_fin_two, hpt0, hpt1] at h
      simp only [Int.cast_natCast]
      rw [eq_div_iff hδ.ne', ← h]
      ring
  -- sum over the lines
  have hsum : (Finset.range (B + 1)).card =
      ∑ i : Fin M, ((Finset.range (B + 1)).filter fun b => idx b = i).card :=
    Finset.card_eq_sum_card_fiberwise fun b _ => Finset.mem_univ (idx b)
  rw [Finset.card_range] at hsum
  have htot : ((B + 1 : ℕ) : ℝ) ≤ M * (√(B * w * (w + √5)) + w + 1) := by
    rw [hsum, Nat.cast_sum]
    calc ∑ i : Fin M, ((((Finset.range (B + 1)).filter fun b => idx b = i).card : ℕ) : ℝ)
        ≤ ∑ _i : Fin M, (√(B * w * (w + √5)) + w + 1) := Finset.sum_le_sum fun i _ => hfib i
      _ = M * (√(B * w * (w + √5)) + w + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the contradiction for large `B`
  have h5 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  set r := √(B : ℝ) with hr
  have hr2 : r ^ 2 = B := Real.sq_sqrt hB0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrM : (5 * M + 4 : ℝ) ≤ r := by
    rw [hr, Real.le_sqrt (by positivity) hB0]
    have : (((5 * M + 4) ^ 2 : ℕ) : ℝ) = (5 * M + 4 : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hsq : √(B * w * (w + √5)) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (B : ℝ) * w * (w + √5) ≤ 16 * B := by
      have : w * (w + √5) ≤ 16 := by nlinarith
      nlinarith
    rw [mul_pow, hr2]
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  push_cast at htot
  have : (B : ℝ) + 1 ≤ M * (4 * r + 3) := by
    have := mul_le_mul_of_nonneg_left (show √(B * w * (w + √5)) + w + 1 ≤ 4 * r + 3 by linarith)
      hM0
    linarith
  rw [← hr2] at this
  nlinarith

end EmpiricalProcess.ConvexRegression
