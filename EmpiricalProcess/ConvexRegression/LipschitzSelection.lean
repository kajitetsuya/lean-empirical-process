/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.MeasurableSelection
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measurable least squares selections over the Lipschitz convex class `C_L(Ω)`

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The least squares estimator
over a class `𝓕` is any minimizer of `∑ᵢ (Yᵢ − f(Xᵢ))²` over `f ∈ 𝓕` (display (2), p. 2791).
Theorem 3.1 (p. 2800), display (19), bounds from below the random-design risk of every least
squares estimator over `C^B_L(Ω)` (`B ≥ L`) and over `C_L(Ω)`, the convex functions that are
`L`-Lipschitz on `Ω` without a bound on their size. The random-design risk integrates the
estimator over design, responses and point, so the statement needs an estimator jointly
measurable in these; the paper takes its existence for granted.

This file constructs a jointly Borel least squares selection over `C_L(Ω)` for a compact convex
`Ω` in a second countable real normed space, for every design (repeated points and points off
`Ω` allowed). Hence the hypothesis `IsLSESelection (lipschitzConvexClass Ω L)` of the second
conjunct of `ExistsLipschitzLSELowerBound` can be met.

## Construction: a data-dependent cap

A competitor `g ∈ C_L(Ω)` that does at least as well as the zero function has each residual
`|Yⱼ − g(xⱼ)|` at most `√(∑ᵢ Yᵢ²)`, hence `|g(xⱼ)| ≤ ‖Y‖ + √(∑ᵢ Yᵢ²)`; if some design point
lies in `Ω`, the Lipschitz bound then gives `|g| ≤ lipschitzCap Ω L Y = ‖Y‖ + √(∑ᵢ Yᵢ²) +
L · diam Ω` on `Ω` (`mem_boundedLipschitzConvexClass_lipschitzCap`). If no design point lies in
`Ω`, `g` may be replaced by `0` on `Ω` without changing the criterion. So a least squares
estimator over `C^B_L(Ω)` with `B ≥ lipschitzCap Ω L Y` is one over `C_L(Ω)`
(`IsLSE.lipschitzConvexClass_of_le`). The estimator uses the measurable selection over
`C^N_L(Ω)` (from `ConvexRegression/MeasurableSelection.lean`) with the integer cap
`N = ⌈lipschitzCap Ω L Y⌉₊`, a measurable function of the responses; a countable piecewise
combination of measurable estimators is measurable
(`IsMeasurableEstimator.comp_nat_index`).

## Main results

* `IsLSE.lipschitzConvexClass_of_le`: a least squares estimator over `C^B_L(Ω)` is one over
  `C_L(Ω)` once `B ≥ lipschitzCap Ω L Y`.
* `exists_isLSESelection_lipschitzConvexClass`: a jointly measurable least squares selection
  over `C_L(Ω)` (`L ≥ 0`, `Ω` compact convex).
* `exists_isLSESelection_lipschitzConvexClass_of_isNormalizedBody` and
  `ExistsLipschitzLSELowerBound.exists_selection_lipschitzConvexClass`: in the setting of Theorem
  3.1 (normalized body, display (3), p. 2792), the second conjunct of display (19) is not vacuous
  in its selection.

## Scope

The selection is the library's own construction (the paper does not discuss measurability).
The unrestricted class `C(Ω)` is not treated here.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set

/-! ### Countable combinations of measurable estimators -/

section Combine

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

/-- **Countable piecewise combinations of measurable estimators are measurable**: if every
`est N` (`N ∈ ℕ`) is jointly measurable in (design, responses, point) and the index
`k(x, Y) ∈ ℕ` is measurable, then `(x, Y, z) ↦ est (k(x, Y)) x Y z` is jointly measurable. -/
theorem IsMeasurableEstimator.comp_nat_index {est : ℕ → (Fin n → E) → (Fin n → ℝ) → E → ℝ}
    (hest : ∀ N, IsMeasurableEstimator (est N)) {k : (Fin n → E) × (Fin n → ℝ) → ℕ}
    (hk : Measurable k) : IsMeasurableEstimator fun x Y z => est (k (x, Y)) x Y z := by
  have hF : Measurable fun q : ℕ × ((Fin n → E) × (Fin n → ℝ) × E) =>
      est q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    measurable_from_prod_countable_right fun N => hest N
  exact hF.comp ((hk.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    measurable_id)

end Combine

/-! ### The data-dependent cap -/

section Cap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {Ω : Set E} {L : ℝ}

/-- The cap `‖Y‖ + √(∑ᵢ Yᵢ²) + L · diam Ω` (`‖Y‖` the sup norm): on `Ω`, every member of
`C_L(Ω)` that fits a design with a point in `Ω` at least as well as the zero function is bounded
by it. -/
noncomputable def lipschitzCap (Ω : Set E) (L : ℝ) (Y : Fin n → ℝ) : ℝ :=
  ‖Y‖ + √(∑ i, Y i ^ 2) + L * Metric.diam Ω

omit [NormedSpace ℝ E] in
theorem continuous_lipschitzCap (Ω : Set E) (L : ℝ) :
    Continuous (lipschitzCap (n := n) Ω L) := by
  unfold lipschitzCap
  exact (continuous_norm.add (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).pow 2).sqrt).add continuous_const

/-- The class `C^B_L(Ω)` grows with `B`. -/
theorem boundedLipschitzConvexClass_mono {B B' : ℝ} (h : B ≤ B') :
    boundedLipschitzConvexClass Ω B L ⊆ boundedLipschitzConvexClass Ω B' L :=
  fun _ hf => ⟨⟨hf.1.1, fun z hz => (hf.1.2 z hz).trans h⟩, hf.2⟩

/-- **The a priori bound**: if `g ∈ C_L(Ω)` (`Ω` bounded, `L ≥ 0`) has
`∑ᵢ (Yᵢ − g(xᵢ))² ≤ ∑ᵢ Yᵢ²` and some design point `xⱼ` lies in `Ω`, then
`|g| ≤ lipschitzCap Ω L Y` on `Ω`. -/
theorem mem_boundedLipschitzConvexClass_lipschitzCap (hΩ : Bornology.IsBounded Ω)
    (hL : 0 ≤ L) {x : Fin n → E} {Y : Fin n → ℝ} {g : E → ℝ} (hg : g ∈ lipschitzConvexClass Ω L)
    (hle : sumSq x Y g ≤ ∑ i, Y i ^ 2) {j : Fin n} (hj : x j ∈ Ω) :
    g ∈ boundedLipschitzConvexClass Ω (lipschitzCap Ω L Y) L := by
  refine ⟨⟨hg.1, fun z hz => ?_⟩, hg⟩
  have hres : (Y j - g (x j)) ^ 2 ≤ ∑ i, Y i ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => (Y i - g (x i)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)) hle
  have h1 : |Y j - g (x j)| ≤ √(∑ i, Y i ^ 2) := Real.abs_le_sqrt hres
  have h2 : |Y j| ≤ ‖Y‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm Y j
  have h3 : |g z - g (x j)| ≤ L * Metric.diam Ω :=
    (hg.2 z hz (x j) hj).trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hΩ hz hj) hL)
  have h4 : |g z| ≤ |g z - g (x j)| + |g (x j)| := by
    simpa using abs_add_le (g z - g (x j)) (g (x j))
  have h5 : |g (x j)| ≤ |Y j| + |Y j - g (x j)| := by
    simpa using abs_sub (Y j) (Y j - g (x j))
  unfold lipschitzCap
  linarith

/-- **A least squares estimator over `C^B_L(Ω)` with a large cap is one over `C_L(Ω)`**: for a
bounded `Ω`, `L ≥ 0` and `B ≥ lipschitzCap Ω L Y`, every least squares estimator over
`C^B_L(Ω)` for the data `(x, Y)` is a least squares estimator over `C_L(Ω)`. Design points off
`Ω` are allowed. -/
theorem IsLSE.lipschitzConvexClass_of_le (hΩc : Convex ℝ Ω) (hΩ : Bornology.IsBounded Ω)
    (hL : 0 ≤ L) {x : Fin n → E} {Y : Fin n → ℝ} {B : ℝ} (hB : lipschitzCap Ω L Y ≤ B)
    {f : E → ℝ} (hf : IsLSE (boundedLipschitzConvexClass Ω B L) x Y f) :
    IsLSE (lipschitzConvexClass Ω L) x Y f := by
  classical
  refine ⟨hf.1.2, fun g hg => ?_⟩
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ hB
    unfold lipschitzCap
    have := Metric.diam_nonneg (s := Ω)
    positivity
  have h0 : (0 : E → ℝ) ∈ boundedLipschitzConvexClass Ω B L :=
    ⟨⟨convexOn_const 0 hΩc, fun z _ => by simpa using hB0⟩, convexOn_const 0 hΩc,
      fun y _ z _ => by simpa using mul_nonneg hL dist_nonneg⟩
  by_cases hle : sumSq x Y g ≤ ∑ i, Y i ^ 2
  · by_cases hin : ∃ j, x j ∈ Ω
    · obtain ⟨j, hj⟩ := hin
      exact hf.2 g (boundedLipschitzConvexClass_mono hB
        (mem_boundedLipschitzConvexClass_lipschitzCap hΩ hL hg hle hj))
    · push Not at hin
      set g' : E → ℝ := fun z => if z ∈ Ω then 0 else g z with hg'
      have hEq : EqOn g' 0 Ω := fun z hz => by simp [hg', hz]
      have hmem : g' ∈ boundedLipschitzConvexClass Ω B L :=
        ⟨⟨h0.1.1.congr hEq.symm, fun z hz => by rw [hEq hz]; exact h0.1.2 z hz⟩,
          h0.2.1.congr hEq.symm, fun y hy z hz => by
            rw [hEq hy, hEq hz]; exact h0.2.2 y hy z hz⟩
      have hs : sumSq x Y g' = sumSq x Y g := by
        unfold sumSq
        exact Finset.sum_congr rfl fun i _ => by simp [hg', hin i]
      exact (hf.2 g' hmem).trans hs.le
  · push Not at hle
    have hz : sumSq x Y (0 : E → ℝ) = ∑ i, Y i ^ 2 := by simp [sumSq]
    exact (hf.2 0 h0).trans (hz.trans_lt hle).le

end Cap

/-! ### The measurable selection over `C_L(Ω)` -/

section Selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {Ω : Set E} {L : ℝ}

/-- **A measurable least squares selection over `C_L(Ω)`** (display (2), p. 2791, with the
measurability that the random-design risks of p. 2793 need): for a compact convex `Ω` in a
second countable real normed space and `L ≥ 0`, some estimator `(x, Y, z) ↦ f̂(x, Y)(z)`,
jointly measurable in (design, responses, point), is a least squares estimator over `C_L(Ω)`
for every design and every response (`IsLSESelection`). Design points outside `Ω` and repeated
design points are allowed. The estimator is the measurable selection over `C^N_L(Ω)` with
`N = ⌈lipschitzCap Ω L Y⌉₊`. -/
theorem exists_isLSESelection_lipschitzConvexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hL : 0 ≤ L) :
    ∃ est : (Fin n → E) → (Fin n → ℝ) → E → ℝ, IsLSESelection (lipschitzConvexClass Ω L) est := by
  choose est hest using fun N : ℕ =>
    exists_isLSESelection_boundedLipschitzConvexClass (n := n) hΩc hΩ (Nat.cast_nonneg N) hL
  set k : (Fin n → E) × (Fin n → ℝ) → ℕ := fun w => ⌈lipschitzCap Ω L w.2⌉₊ with hk_def
  have hk : Measurable k :=
    ((continuous_lipschitzCap Ω L).measurable.comp measurable_snd).nat_ceil
  refine ⟨fun x Y z => est (k (x, Y)) x Y z,
    IsMeasurableEstimator.comp_nat_index (fun N => (hest N).1) hk, fun x Y => ?_⟩
  exact IsLSE.lipschitzConvexClass_of_le hΩc hΩ.isBounded hL (Nat.le_ceil _)
    ((hest (k (x, Y))).2 x Y)

end Selection

/-! ### The setting of Theorem 3.1 -/

section Paper

variable {d : ℕ} {r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Measurable least squares selections over `C_L(Ω)` exist in the setting of Theorem 3.1**
(p. 2800): on a normalized body `Ω ⊆ ℝᵈ` (display (3), p. 2792), for every sample size and
every `L ≥ 0`, `C_L(Ω)` has a least squares selection jointly measurable in (design,
responses, point). -/
theorem exists_isLSESelection_lipschitzConvexClass_of_isNormalizedBody
    (h : IsNormalizedBody r Ω) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (lipschitzConvexClass Ω L) est :=
  exists_isLSESelection_lipschitzConvexClass h.1 h.isCompact hL

/-- **The second conjunct of `ExistsLipschitzLSELowerBound` is not vacuous in its selection**: if
the statement holds, then in its setting (`d ≥ 5`, normalized body `Ω`, `n ≥ N(σ/L)`) some
measurable least squares selection over `C_L(Ω)` exists and satisfies the lower bound of
display (19), `sup_{f ∈ C_L(Ω)} E_f ℓ²_P(f̂ₙ, f) ≥ c σ L n^{−2/d} (log n)^{−4(d+1)/d}`. Together
with `ExistsLipschitzLSELowerBound.exists_selection` (the first conjunct), neither selection
hypothesis of `ExistsLipschitzLSELowerBound` is ever empty. -/
theorem ExistsLipschitzLSELowerBound.exists_selection_lipschitzConvexClass
    (h31 : ExistsLipschitzLSELowerBound)
    {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ → ℕ, ∀ σ L : ℝ, 0 < σ → 0 < L → ∀ n : ℕ, N (σ / L) ≤ n →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω →
      ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        IsLSESelection (lipschitzConvexClass Ω L) est ∧
        ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
          ⨆ f ∈ lipschitzConvexClass Ω L, randomDesignRisk (volume[|Ω]) σ est f := by
  obtain ⟨c, hc, N, hN⟩ := h31 d hd r hr
  refine ⟨c, hc, N, fun σ L hσ hL n hn Ω hΩ => ?_⟩
  obtain ⟨est, hest⟩ := exists_isLSESelection_lipschitzConvexClass_of_isNormalizedBody hΩ n hL.le
  exact ⟨est, hest, (hN σ L hσ hL n hn Ω hΩ).2 est hest⟩

/-- A concrete instance: the closed unit disc in `ℝ²` with three design points has a measurable
least squares selection over `C_L(Ω)` with `L = 1`. -/
example :
    ∃ est : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLSESelection (lipschitzConvexClass (Metric.closedBall 0 1) 1) est :=
  exists_isLSESelection_lipschitzConvexClass (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    zero_le_one

end Paper

end EmpiricalProcess.ConvexRegression
