/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.LowerRate

/-!
# Kur, Gao, Guntuboyina and Sen (2024): Theorem 3.6 in rate form, given (48)

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 3.6 (p. 2802): for
`d ≥ 5` there are `c_d, N_d > 0` such that for `n ≥ N_d` and
`1 ≤ k ≤ min(√n σ^{−d/4}, c_d n)` (display (24)), every unrestricted convex least squares
estimator on the grid design of Section 2.2 satisfies
`E_{f̃ₖ} ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f̃ₖ) ≥ c_d σ² (k/n)^{4/d} (log n)^{−4(d+1)/d}` (display (25)), where
`f̃ₖ` is the piecewise affine approximation of `‖·‖²` of Lemma 3.2. The proof (Supplement,
Section C.4, pp. 26–27) combines Lemma 4.9 (the lower bound (50)) with the entropy bound (48)
(p. 2807) and Theorem 4.1.

This file carries out the bookkeeping from the non-asymptotic lower bound
`ofReal_le_fixedDesignRisk_gridTangentMax` (Lemma 4.9 proved, (48) assumed) to the rate form
(25) on the whole range (24), with every constant and the threshold explicit.

## Main results

* `ofReal_le_fixedDesignRisk_gridTangentMax_rate`: **the rate form of Theorem 3.6 given (48)**.
  For `d ≥ 5`, convex `Ω` with `r B_d ⊆ Ω ⊆ B_d`, any `δ > 0`, the grid design `δℤ^d ∩ Ω` with
  `n ≥ adaptiveLowerThreshold d r` points, `σ > 0`, `m ≥ 1` with `k = (2m + 1)^d` satisfying
  `k ≤ min(√n σ^{−d/4}, n)`, and any least squares selection over `C(Ω)`: if
  `log N(ε, {f ∈ C(Ω) : ℓ_{Pₙ}(f, f̃ₘ) ≤ t}, ℓ_{Pₙ}) ≤ C₀ k (log n)^h (t/ε)^{d/2}`
  (for all `t > 0` and `0 < ε ≤ t`) at `f̃ₘ = gridTangentMax d m`, then
  `E ℓ²_{Pₙ}(f̂, f̃ₘ) ≥ c σ² (k/n)^{4/d} (log n)^{−4h/d}` with the explicit
  `c = adaptiveLowerConst d r C₀ > 0`. With `h = d + 1` this is (25).
* Non-vacuity: the cube `[−1/3, 1/3]⁵` with `(2·10¹⁰ + 1)⁵` grid points, `σ = 1`, `m = 1`, the
  crude entropy bound `hasLocalEntropy_of_pos` and a least squares selection discharge every
  hypothesis, and the conclusion is a strictly positive lower bound on the risk. The crude
  constant `C₀ = n (1 + log(√n + 2))` grows with `n`, so the example checks the consistency of
  the hypotheses only, not the rate.

## Relation to the paper, and deviations

* **The function.** The paper's `f̃ₖ` (Lemma 3.2) interpolates `‖·‖²` on a simplicial
  triangulation with at most `C_d k` simplices; here `f̃ₘ = gridTangentMax d m` (maximum of the
  tangent planes of `‖·‖²` at the points of `m⁻¹ℤ^d ∩ [−1, 1]^d`, `gridTangentMax_spec`), with
  `k = (2m + 1)^d` pieces. So `k` ranges over the values `(2m + 1)^d`, `m ≥ 1`, rather than over
  all integers `k ≥ 1`.
* **The range (24).** It is used with the constant `1` in both places:
  `k ≤ min(√n σ^{−d/4}, n)`. (The paper's `c_d n` is not specified; the range here contains the
  paper's whenever `c_d ≤ 1`.)
* **The hypothesis.** The entropy bound (48) at `f̃ₘ` is not proved and enters as the
  hypothesis `h48`, with an arbitrary exponent `h ≥ 0` of `log n`. The pieces of `f̃ₘ` are cubes
  of side `1/m` intersected with `Ω`, so for `Ω` of the form (14) with `F` slabs the paper's
  (48) would supply `h = d + F` (this membership of `f̃ₘ` in `𝔆_{k,d+F}(Ω)` is not formalized;
  it needs half-open cells, with ties on cell boundaries assigned to one cell, so that the
  pieces partition the grid), giving `(log n)^{−4(d+F)/d}`; the paper's exponent `4(d + 1)/d`
  corresponds to simplicial pieces. Section 3.2 of the paper, and hence (48) and Theorem 3.6,
  assumes `Ω` of the form (14); for other convex `Ω` with `r B_d ⊆ Ω ⊆ B_d` the paper does not
  supply `h48`. The paper derives (48) (Supplement, Section C.6) from Theorem 4.11, whose proof
  has a gap at the boundary step for irrational facet normals (Section C.7, p. 38; recorded in
  `ConvexRegression/IrrationalFacet.lean`), so (48) is not entered as a cited fact.
* **The grid spacing.** Only the lower count of (16) (`pow_div_le_card_of_isGridDesign`) is
  used; no smallness of `δ`, no slab form (14), and no closedness of `Ω` is needed.
* **The constants.** `c` depends on `d`, `r` and the entropy constant `C₀` only, and the
  threshold on `d` and `r` only (the paper's `N_d`; in the paper `r = r_d` in (3), p. 2793,
  depends on `d` alone),
  uniformly in `σ > 0`, `δ > 0` and `k` in the range (24).
-/

namespace EmpiricalProcess.ConvexRegression

open Set Real

section Theorem36Rate

/-- The constant `κ = r²/(4r² + 9d²)` of the lower bound `B ≥ κ σ k^{2/d} n^{−2/d}` on the scale
of the local supremum used for Theorem 3.6. -/
noncomputable def adaptiveSlopeConst (d : ℕ) (r : ℝ) : ℝ := r ^ 2 / (4 * r ^ 2 + 9 * d ^ 2)

theorem adaptiveSlopeConst_pos {d : ℕ} {r : ℝ} (hr : 0 < r) : 0 < adaptiveSlopeConst d r := by
  unfold adaptiveSlopeConst
  positivity

theorem adaptiveSlopeConst_le {d : ℕ} {r : ℝ} (hr : 0 < r) : adaptiveSlopeConst d r ≤ 1 / 4 :=
  by
  unfold adaptiveSlopeConst
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d : ℝ)]

/-- The constant of the rate form of Theorem 3.6:
`c = κ⁴/(512 · c_{d/2}² · (C₀^{2/d})²)`, `κ = adaptiveSlopeConst d r`, `c_{d/2}` the chaining
constant `entropyRateConst (d/2)`, `C₀` the constant of the entropy bound. -/
noncomputable def adaptiveLowerConst (d : ℕ) (r C₀ : ℝ) : ℝ :=
  adaptiveSlopeConst d r ^ 4 /
    (512 * entropyRateConst (d / 2) ^ 2 * (C₀ ^ (2 / d : ℝ)) ^ 2)

theorem adaptiveLowerConst_pos {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    0 < adaptiveLowerConst d r C₀ := by
  have h1 := adaptiveSlopeConst_pos (d := d) hr
  have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < entropyRateConst (d / 2) := entropyRateConst_pos (by linarith)
  have h3 : 0 < C₀ ^ (2 / d : ℝ) := Real.rpow_pos_of_pos hC₀ _
  unfold adaptiveLowerConst
  positivity

/-- The threshold `N_d` of Theorem 3.6: `⌈max(3, (2240/κ²)^d)⌉`, `κ = adaptiveSlopeConst d r`.
It depends on `d` and `r` only. -/
noncomputable def adaptiveLowerThreshold (d : ℕ) (r : ℝ) : ℕ :=
  ⌈max 3 ((2240 / adaptiveSlopeConst d r ^ 2) ^ d)⌉₊

/-- Both terms of `B = min(ρ + δ², b)` are at least `β = κ σ q²/p²`, where `q = 2M + 1`,
`ρ = D/(4M²)`, `b = lowerSlope σ δ² ρ`, given `q ≤ p`, `σ q⁴ ≤ p²` and `r² ≤ D δ² p²`. -/
private theorem beta_le_min_lowerSlope {D r κ σ M δ p : ℝ} (hD : 0 < D) (hκ0 : 0 < κ)
    (hκ4 : κ ≤ 1 / 4) (hκr : κ * (4 * r ^ 2 + 9 * D ^ 2) = r ^ 2) (hσ : 0 < σ) (hM : 1 ≤ M)
    (hδ : 0 < δ) (hp : 0 < p) (hqp : 2 * M + 1 ≤ p) (hσq : σ * (2 * M + 1) ^ 4 ≤ p ^ 2)
    (hδ2 : r ^ 2 ≤ D * (δ ^ 2 * p ^ 2)) (hD1 : 1 / 4 ≤ D) :
    κ * σ * (2 * M + 1) ^ 2 / p ^ 2 ≤
      min (D / (4 * M ^ 2) + δ ^ 2) (lowerSlope σ (δ ^ 2) (D / (4 * M ^ 2))) := by
  set q := 2 * M + 1 with hq
  set ρ := D / (4 * M ^ 2) with hρdef
  have hM0 : 0 < M := by linarith
  have hρ0 : 0 < ρ := by positivity
  have hρm : ρ * (4 * M ^ 2) = D := div_mul_cancel₀ _ (by positivity)
  have hqsq : q ^ 2 = 4 * M ^ 2 + 4 * M + 1 := by rw [hq]; ring
  have hq2m : 4 * M ^ 2 ≤ q ^ 2 := by rw [hqsq]; linarith
  have hq9m : q ^ 2 ≤ 9 * M ^ 2 := by
    rw [hqsq]
    have : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have : M ≤ M ^ 2 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_left hM hM0.le
        _ = M ^ 2 := (sq M).symm
    linarith
  have hq2p : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) hqp 2
  have hp2 : 0 < p ^ 2 := by positivity
  have hβq : κ * σ * q ^ 2 / p ^ 2 * q ^ 2 ≤ κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp2]
    calc κ * σ * q ^ 2 * q ^ 2 = κ * (σ * q ^ 4) := by ring
      _ ≤ κ * p ^ 2 := mul_le_mul_of_nonneg_left hσq hκ0.le
  have hβρ : κ * σ * q ^ 2 / p ^ 2 ≤ ρ := by
    have h1 : D ≤ ρ * q ^ 2 := by
      rw [← hρm]
      exact mul_le_mul_of_nonneg_left hq2m hρ0.le
    have h2 : κ * σ * q ^ 2 / p ^ 2 * q ^ 2 ≤ ρ * q ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hkey : 4 * κ * q ^ 2 * (ρ + δ ^ 2) ≤ δ ^ 2 * p ^ 2 := by
    have h0 : 4 * q ^ 2 * ρ ≤ 9 * D := by
      calc 4 * q ^ 2 * ρ ≤ 4 * (9 * M ^ 2) * ρ :=
            mul_le_mul_of_nonneg_right (by linarith) hρ0.le
        _ = 9 * (ρ * (4 * M ^ 2)) := by ring
        _ = 9 * D := by rw [hρm]
    have h1 : 4 * κ * q ^ 2 * ρ ≤ 9 * D * κ := by
      have := mul_le_mul_of_nonneg_left h0 hκ0.le
      linarith
    have h2 : 4 * κ * q ^ 2 * δ ^ 2 ≤ 4 * κ * (p ^ 2 * δ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hq2p (sq_nonneg δ)
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 4 * κ)
      linarith
    have h3 : D * (9 * D * κ) ≤ D * ((1 - 4 * κ) * (δ ^ 2 * p ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hδ2 (by linarith : (0 : ℝ) ≤ 1 - 4 * κ)
      linarith
    have h4 := le_of_mul_le_mul_left h3 hD
    linarith
  have hsq : 1 / 2 ≤ √(2 / π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  refine le_min (by linarith [sq_nonneg δ]) ?_
  unfold lowerSlope
  rw [le_div_iff₀ (by positivity)]
  have h1 : κ * σ * q ^ 2 / p ^ 2 * (2 * (ρ + δ ^ 2)) * (2 * p ^ 2) =
      σ * (4 * κ * q ^ 2 * (ρ + δ ^ 2)) := by
    rw [show κ * σ * q ^ 2 / p ^ 2 * (2 * (ρ + δ ^ 2)) * (2 * p ^ 2) =
      κ * σ * q ^ 2 * (2 * (ρ + δ ^ 2)) * 2 * (p ^ 2 / p ^ 2) by ring, div_self hp2.ne']
    ring
  have h2 : κ * σ * q ^ 2 / p ^ 2 * (2 * (ρ + δ ^ 2)) * (2 * p ^ 2) ≤
      δ ^ 2 * (σ * √(2 / π)) * (2 * p ^ 2) := by
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left hkey hσ.le
    have h4 : 0 ≤ δ ^ 2 * p ^ 2 * σ := by positivity
    have h5 := mul_le_mul_of_nonneg_left hsq h4
    have e : δ ^ 2 * (σ * √(2 / π)) * (2 * p ^ 2) = 2 * (δ ^ 2 * p ^ 2 * σ * √(2 / π)) := by
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- The exponential term of the lower bound is at most `1/2` once `p ≥ 2240/κ²`, `p⁵ ≤ N` and
`B ≥ κ σ q²/p²` with `q ≥ 1`. -/
private theorem half_le_one_sub_exp_of_le {κ σ p q N β B : ℝ} (hκ0 : 0 < κ) (hσ : 0 < σ)
    (hp1 : 1 ≤ p) (hpκ : 2240 / κ ^ 2 ≤ p) (hp5 : p ^ 5 ≤ N) (hq1 : 1 ≤ q)
    (hβ : β = κ * σ * q ^ 2 / p ^ 2) (hβB : β ≤ B) :
    1 / 2 ≤ 1 - 4 * Real.exp (-(N * B ^ 2 / (32 * π ^ 2 * σ ^ 2))) := by
  have hp0 : 0 < p := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hp5
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq1
  have hβp : β ^ 2 * p ^ 4 = κ ^ 2 * σ ^ 2 * q ^ 4 := by
    rw [hβ]
    field_simp
  have h1 : κ ^ 2 * σ ^ 2 * p * p ^ 4 ≤ N * β ^ 2 * p ^ 4 := by
    calc κ ^ 2 * σ ^ 2 * p * p ^ 4 = κ ^ 2 * σ ^ 2 * p ^ 5 := by ring
      _ ≤ κ ^ 2 * σ ^ 2 * N := mul_le_mul_of_nonneg_left hp5 (by positivity)
      _ ≤ κ ^ 2 * σ ^ 2 * N * q ^ 4 := le_mul_of_one_le_right (by positivity) hq4
      _ = N * (β ^ 2 * p ^ 4) := by rw [hβp]; ring
      _ = N * β ^ 2 * p ^ 4 := by ring
  have h2 : κ ^ 2 * σ ^ 2 * p ≤ N * β ^ 2 := le_of_mul_le_mul_right h1 (by positivity)
  have h3 : 2240 * σ ^ 2 ≤ κ ^ 2 * σ ^ 2 * p := by
    have := mul_le_mul_of_nonneg_left hpκ (by positivity : (0 : ℝ) ≤ κ ^ 2 * σ ^ 2)
    rwa [show κ ^ 2 * σ ^ 2 * (2240 / κ ^ 2) = 2240 * σ ^ 2 by field_simp] at this
  have h4 : N * β ^ 2 ≤ N * B ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hβB 2) hN0.le
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h5 : 7 * (32 * π ^ 2 * σ ^ 2) ≤ 2240 * σ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hπ2.le (by positivity : (0 : ℝ) ≤ 224 * σ ^ 2)
    linarith
  have hX : 7 ≤ N * B ^ 2 / (32 * π ^ 2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : Real.exp (-(N * B ^ 2 / (32 * π ^ 2 * σ ^ 2))) ≤ Real.exp (-7) :=
    Real.exp_le_exp.2 (by linarith)
  have h7 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have h8 : Real.exp (-7) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-- **Theorem 3.6 in rate form, given (48)** (Kur, Gao, Guntuboyina and Sen (2024), p. 2802,
displays (24)–(25); Supplement, Section C.4, pp. 26–27). Let `d ≥ 5`, `r > 0`, `Ω ⊆ ℝ^d` convex
with `r B_d ⊆ Ω ⊆ B_d`, `δ > 0`, `x` an enumeration of the grid `δℤ^d ∩ Ω` (`IsGridDesign`),
`σ > 0`, `n ≥ adaptiveLowerThreshold d r`, and `est` any least squares selection over `C(Ω)`. Let
`m ≥ 1` and `k = (2m + 1)^d` (the number of affine pieces of `f̃ₘ = gridTangentMax d m`) with
`k ≤ min(√n σ^{−d/4}, n)` (the range (24)). Suppose that for some `C₀ ≥ 1`, `h ≥ 0` the entropy
bound (48) holds at `f̃ₘ`:
`log N(ε, {f ∈ C(Ω) : ℓ_{Pₙ}(f, f̃ₘ) ≤ t}, ℓ_{Pₙ}) ≤ C₀ k (log n)^h (t/ε)^{d/2}` for all
`t > 0` and `0 < ε ≤ t`. Then
`E ℓ²_{Pₙ}(f̂, f̃ₘ) ≥ c σ² (k/n)^{4/d} (log n)^{−4h/d}`, `c = adaptiveLowerConst d r C₀ > 0`.
With `h = d + 1` this is the bound (25).

The proof: `ofReal_le_fixedDesignRisk_gridTangentMax` (Lemma 4.9 and Theorem 4.1), where both
terms of `B = min(ρ + δ², b)` are at least `κ σ k^{2/d} n^{−2/d}`: the first by
`k ≤ √n σ^{−d/4}`, the second by `k ≤ n` and the lower count of (16)
(`δ ≥ (r/√d) n^{−1/d}`); the threshold makes the exponential term at most `1/2`. -/
theorem ofReal_le_fixedDesignRisk_gridTangentMax_rate {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) (hrΩ : Metric.closedBall 0 r ⊆ Ω)
    (hΩ1 : Ω ⊆ Metric.closedBall 0 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x) {σ : ℝ} (hσ : 0 < σ)
    (hN : adaptiveLowerThreshold d r ≤ n) {m : ℕ} (hm : 0 < m)
    (hk : (2 * (m : ℝ) + 1) ^ d ≤ min (√n * σ ^ (-((d : ℝ) / 4))) n)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) {C₀ h : ℝ} (hC₀ : 1 ≤ C₀) (hh : 0 ≤ h)
    (h48 : ∀ t : ℝ, 0 < t →
      HasLocalEntropy (convexClass Ω) x (gridTangentMax d m) t t
        (C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) (d / 2)) :
    ENNReal.ofReal (adaptiveLowerConst d r C₀ * σ ^ 2 *
        (((2 * (m : ℝ) + 1) ^ d / n) ^ (4 / d : ℝ) * Real.log n ^ (-(4 * h / d))))
      ≤ fixedDesignRisk x σ est (gridTangentMax d m) := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  -- the threshold
  set κ := adaptiveSlopeConst d r with hκdef
  have hκ0 : 0 < κ := adaptiveSlopeConst_pos hr
  have hκ4 : κ ≤ 1 / 4 := adaptiveSlopeConst_le hr
  have hκr : κ * (4 * r ^ 2 + 9 * d ^ 2) = r ^ 2 := by
    rw [hκdef, adaptiveSlopeConst]
    field_simp
  have hN' : ⌈max 3 ((2240 / κ ^ 2) ^ d)⌉₊ ≤ n := hN
  have hNle : ∀ X : ℝ, X ≤ max 3 ((2240 / κ ^ 2) ^ d) → X ≤ n := fun X hX =>
    hX.trans ((Nat.le_ceil _).trans (by exact_mod_cast hN'))
  have hn3 : (3 : ℝ) ≤ n := hNle _ (le_max_left _ _)
  have hnR : (0 : ℝ) < n := by linarith
  have hn : 0 < n := Nat.cast_pos.1 hnR
  have hlog : 1 ≤ Real.log n := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hlog0 : 0 < Real.log n := by linarith
  -- the number of pieces
  set q : ℝ := 2 * (m : ℝ) + 1 with hq
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq1 : 1 ≤ q := by linarith
  have hA1 : 1 ≤ C₀ * q ^ d * Real.log n ^ h := by
    have h1 : 1 ≤ q ^ d := one_le_pow₀ hq1
    have h2 : 1 ≤ Real.log n ^ h := Real.one_le_rpow hlog hh
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ h1) h2
  -- the non-asymptotic lower bound
  have hmain := (ofReal_le_fixedDesignRisk_gridTangentMax hd hm hΩ hΩ1 hδ.ne' hx hlse hσ hn
    hA1 h48).2
  -- the `d`-th root `p` of `n`
  set p : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hnR _
  have hpn : p ^ d = n := Real.rpow_inv_natCast_pow hnR.le hd0.ne'
  have hroot : ∀ y : ℝ, 0 ≤ y → y ^ d ≤ n → y ≤ p := fun y hy hyn =>
    (pow_le_pow_iff_left₀ hy hp0.le hd0.ne').1 (hpn ▸ hyn)
  have hpκ : 2240 / κ ^ 2 ≤ p := hroot _ (by positivity) (hNle _ (le_max_right _ _))
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ 2240 / κ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  -- the range (24)
  have hk1 := (le_min_iff.1 hk).1
  have hk2 := (le_min_iff.1 hk).2
  have hqp : q ≤ p := hroot _ (by linarith) hk2
  have hσq : σ * q ^ 4 ≤ p ^ 2 := by
    have hs : σ ^ (-((d : ℝ) / 4)) * σ ^ ((d : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hσ]
      simp
    have h1 : q ^ d * σ ^ ((d : ℝ) / 4) ≤ √n := by
      have := mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg hσ.le ((d : ℝ) / 4))
      rwa [mul_assoc, hs, mul_one] at this
    have h4 : (σ ^ ((d : ℝ) / 4)) ^ 4 = σ ^ d := by
      rw [← Real.rpow_natCast (σ ^ _), ← Real.rpow_mul hσ.le,
        show (d : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h2 : (q ^ 4 * σ) ^ d ≤ (p ^ 2) ^ d := by
      have := pow_le_pow_left₀ (by positivity) h1 4
      calc (q ^ 4 * σ) ^ d = (q ^ d * σ ^ ((d : ℝ) / 4)) ^ 4 := by
            rw [mul_pow, mul_pow, h4, ← pow_mul, ← pow_mul, mul_comm 4 d]
        _ ≤ √n ^ 4 := this
        _ = (p ^ 2) ^ d := by
            rw [← pow_mul, mul_comm 2 d, pow_mul, hpn,
              show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hnR.le]
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd0.ne').1 h2
    linarith
  -- the spacing
  have hcount := pow_div_le_card_of_isGridDesign hr.le hδ hrΩ hx
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdpos
  have hδp : r ≤ √d * δ * p := by
    have := hroot _ (by positivity) hcount
    rw [div_le_iff₀ (by positivity)] at this
    linarith [show p * (√d * δ) = √d * δ * p by ring]
  have hδ2 : r ^ 2 ≤ d * (δ ^ 2 * p ^ 2) := by
    have := pow_le_pow_left₀ hr.le hδp 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hdpos.le] at this
    linarith
  -- the scale `β` and the exponential term
  set ρ : ℝ := d / (4 * (m : ℝ) ^ 2) with hρdef
  set β : ℝ := κ * σ * q ^ 2 / p ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  set B := min (ρ + δ ^ 2) (lowerSlope σ (δ ^ 2) ρ) with hB
  have hβB : β ≤ B := beta_le_min_lowerSlope hdpos hκ0 hκ4 hκr hσ hm1 hδ hp0 hqp hσq hδ2
    (by linarith)
  have hp5 : p ^ 5 ≤ n := hpn ▸ pow_le_pow_right₀ hp1 hd
  have hE := half_le_one_sub_exp_of_le hκ0 hσ hp1 hpκ hp5 hq1 hβ hβB
  -- the arithmetic
  set c := entropyRateConst ((d : ℝ) / 2) with hc
  have hc0 : 0 < c := entropyRateConst_pos (by linarith)
  set C₀' := C₀ ^ (2 / d : ℝ) with hC₀'
  have hC₀'0 : 0 < C₀' := Real.rpow_pos_of_pos (by linarith) _
  set ℓ := Real.log n ^ (2 * h / d) with hℓ
  have hℓ0 : 0 < ℓ := Real.rpow_pos_of_pos hlog0 _
  have hpow : ∀ e : ℕ, (q ^ d) ^ ((e : ℝ) / d) = q ^ e := fun e => by
    rw [← Real.rpow_natCast q d, ← Real.rpow_mul (by linarith),
      show (d : ℝ) * ((e : ℝ) / d) = (e : ℝ) by field_simp, Real.rpow_natCast]
  have hnpow : ∀ e : ℕ, (n : ℝ) ^ ((e : ℝ) / d) = p ^ e := fun e => by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    congr 1
    field_simp
  have hAn : (C₀ * q ^ d * Real.log n ^ h / n) ^ (2 / d : ℝ) = C₀' * q ^ 2 * ℓ / p ^ 2 := by
    rw [Real.div_rpow (by positivity) hnR.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have e1 := hpow 2
    have e3 := hnpow 2
    push_cast at e1 e3
    rw [e1, e3, ← Real.rpow_mul hlog0.le, hℓ]
    congr 3
    ring
  have hT : adaptiveLowerConst d r C₀ * σ ^ 2 *
      ((q ^ d / n) ^ (4 / d : ℝ) * Real.log n ^ (-(4 * h / d))) =
        (β ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2)))) ^ 2 / 2 := by
    have e1 := hpow 4
    have e3 := hnpow 4
    push_cast at e1 e3
    have e4 : Real.log n ^ (-(4 * h / d)) = (ℓ ^ 2)⁻¹ := by
      rw [hℓ, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le, ← Real.rpow_neg hlog0.le]
      congr 1
      push_cast
      ring
    rw [Real.div_rpow (by positivity) hnR.le, e1, e3, e4, adaptiveLowerConst, ← hκdef, ← hc, ← hC₀',
      hβ]
    field_simp
    ring
  apply le_trans (ENNReal.ofReal_le_ofReal _) hmain
  rw [hAn, hT]
  have hM0 : 0 < 8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2)) := by positivity
  have hβB2 : β ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2))) ≤
      B ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2))) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ0.le hβB 2) hM0.le
  calc (β ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2)))) ^ 2 / 2
      = (β ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2)))) ^ 2 * (1 / 2) := by ring
    _ ≤ (B ^ 2 / (8 * (2 * c * σ * (C₀' * q ^ 2 * ℓ / p ^ 2)))) ^ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hβB2 2) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)

end Theorem36Rate

/-! ### Non-vacuity -/

section Example

local notation "nBig" => Finset.card (rectGridPoints (fun _ : Fin 5 => 20000000000))

/-- The lattice map `z ↦ (z − 10¹⁰)/(3·10¹⁰)` of `ℝ⁵`, carrying `[0, 2·10¹⁰]⁵` onto
`[−1/3, 1/3]⁵`. -/
private noncomputable def bigCubeMap :
    EuclideanSpace ℝ (Fin 5) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  latticeAffineEquiv (mul_one (1 : Matrix (Fin 5) (Fin 5) ℤ)) (fun _ => -10000000000)
    (by norm_num : (1 / 30000000000 : ℝ) ≠ 0)

private theorem bigCubeMap_apply (w : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    bigCubeMap w i = (w i - 10000000000) / 30000000000 := by
  rw [bigCubeMap, latticeAffineEquiv_apply]
  simp [Matrix.one_apply]
  ring

private theorem closedBall_subset_bigCube :
    Metric.closedBall 0 (1 / 3) ⊆
      parallelepipedDomain (fun _ : Fin 5 => 20000000000) bigCubeMap := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 / 3 := mem_closedBall_zero_iff.1 hz
  refine ⟨WithLp.toLp 2 fun i => 30000000000 * z i + 10000000000, fun k => ?_, ?_⟩
  · have hk : |z k| ≤ 1 / 3 := by
      have := PiLp.norm_apply_le z k
      rw [Real.norm_eq_abs] at this
      linarith
    rw [abs_le] at hk
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  · ext i
    rw [bigCubeMap_apply]
    simp

private theorem bigCube_subset_closedBall :
    parallelepipedDomain (fun _ : Fin 5 => 20000000000) bigCubeMap ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  have hk : ∀ k, ‖bigCubeMap w k‖ ^ 2 ≤ 1 / 9 := by
    intro k
    have hwk : w k ∈ Icc (0 : ℝ) (20000000000) := by simpa using hw k
    rw [Real.norm_eq_abs, sq_abs, bigCubeMap_apply]
    rw [div_pow, div_le_iff₀ (by norm_num)]
    nlinarith [hwk.1, hwk.2]
  calc ∑ k, ‖bigCubeMap w k‖ ^ 2 ≤ ∑ _k : Fin 5, (1 / 9 : ℝ) :=
        Finset.sum_le_sum fun k _ => hk k
    _ ≤ 1 := by norm_num

/-- **Non-vacuity of `ofReal_le_fixedDesignRisk_gridTangentMax_rate`**: the cube
`Ω = [−1/3, 1/3]⁵` (`r = 1/3`, `Ω ⊆ B₅`) with the grid `δℤ⁵ ∩ Ω`, `δ = 1/(3·10¹⁰)`
(`n = (2·10¹⁰ + 1)⁵` points, above the threshold `adaptiveLowerThreshold 5 (1/3)`), `σ = 1`,
`m = 1` (`k = 3⁵`, inside the range (24)), a least squares selection over `C(Ω)`, and the
entropy hypothesis discharged by the crude bound `hasLocalEntropy_of_pos` with `h = 0` and
`C₀ = n (1 + log(√n + 2))`: every hypothesis holds and the risk at `f̃₁` has a strictly
positive lower bound. Since this `C₀` grows with `n`, the example checks consistency only. -/
example : ∃ est : (Fin (rectGridPoints (fun _ : Fin 5 => 20000000000)).card → ℝ) →
      EuclideanSpace ℝ (Fin 5) → ℝ,
    (∀ Y, IsLSE (convexClass (parallelepipedDomain (fun _ : Fin 5 => 20000000000) bigCubeMap))
      (parallelepipedEnum (fun _ : Fin 5 => 20000000000) bigCubeMap) Y (est Y)) ∧
    0 < fixedDesignRisk (parallelepipedEnum (fun _ : Fin 5 => 20000000000) bigCubeMap) 1 est
      (gridTangentMax 5 1) := by
  have hx := isGridDesign_parallelepipedEnum (N := fun _ : Fin 5 => 20000000000)
    (isGridEquiv_latticeAffineEquiv (mul_one (1 : Matrix (Fin 5) (Fin 5) ℤ))
      (fun _ => -10000000000) (by norm_num : (1 / 30000000000 : ℝ) ≠ 0))
  change IsGridDesign _ (1 / 30000000000) (parallelepipedEnum _ bigCubeMap) at hx
  obtain ⟨est, hest⟩ := exists_isLSE_selection_parallelepiped hx
  have hcard : nBig = (20000000000 + 1) ^ 5 := by
    rw [card_rectGridPoints, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnR : (nBig : ℝ) = (20000000000 + 1) ^ 5 := by
    rw [hcard]
    norm_num
  have hn0 : 0 < nBig := by
    rw [hcard]
    norm_num
  have hsq := Real.sqrt_nonneg (nBig : ℝ)
  have hlog0 : 0 ≤ Real.log (√(nBig : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hC₀ : 1 ≤ (nBig : ℝ) * (1 + Real.log (√(nBig : ℝ) + 2)) := by
    refine one_le_mul_of_one_le_of_one_le ?_ (by linarith)
    rw [hnR]
    norm_num
  have hκ : adaptiveSlopeConst 5 (1 / 3) = 1 / 2029 := by
    rw [adaptiveSlopeConst]
    norm_num
  have hN : adaptiveLowerThreshold 5 (1 / 3) ≤ nBig := by
    rw [adaptiveLowerThreshold, Nat.ceil_le, hκ, hnR]
    norm_num
  have hk : (2 * ((1 : ℕ) : ℝ) + 1) ^ (5 : ℕ) ≤
      min (√(nBig : ℝ) * (1 : ℝ) ^ (-(((5 : ℕ) : ℝ) / 4))) nBig := by
    rw [Real.one_rpow, mul_one]
    refine le_min ?_ ?_
    · rw [Real.le_sqrt (by norm_num) (by positivity), hnR]
      norm_num
    · rw [hnR]
      norm_num
  refine ⟨est, hest, lt_of_lt_of_le ?_ (ofReal_le_fixedDesignRisk_gridTangentMax_rate (d := 5)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (convex_parallelepipedDomain _ _)
    closedBall_subset_bigCube bigCube_subset_closedBall (by norm_num) hx one_pos hN one_pos hk
    hest hC₀ le_rfl fun t ht => ?_)⟩
  · have hlogn : 0 < Real.log (nBig : ℝ) := Real.log_pos (by rw [hnR]; norm_num)
    have := adaptiveLowerConst_pos (le_refl 5) (by norm_num : (0 : ℝ) < 1 / 3)
      (by linarith : (0 : ℝ) < (nBig : ℝ) * (1 + Real.log (√(nBig : ℝ) + 2)))
    refine ENNReal.ofReal_pos.2 ?_
    have h1 : 0 < ((2 * ((1 : ℕ) : ℝ) + 1) ^ (5 : ℕ) / nBig) ^ (4 / (5 : ℕ) : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < Real.log (nBig : ℝ) ^ (-(4 * 0 / (5 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hlogn _
    positivity
  · refine (hasLocalEntropy_of_pos _ _ _ hn0 ht.le le_rfl (by norm_num)).of_le_const ?_ ht.le
    rw [Real.rpow_zero, mul_one]
    have : (1 : ℝ) ≤ (2 * ((1 : ℕ) : ℝ) + 1) ^ (5 : ℕ) := by norm_num
    exact le_mul_of_one_le_right (by positivity) this

end Example

end EmpiricalProcess.ConvexRegression
