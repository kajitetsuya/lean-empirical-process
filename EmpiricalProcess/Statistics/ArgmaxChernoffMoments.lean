/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxChernoffAtoms
import EmpiricalProcess.Probability.BorellTIS

/-!
# Chernoff's distribution: symmetry and moments

van der Vaart and Wellner (2023), §3.2.3, Examples 3.2.14 and 3.2.15 and Problem 3.2.5
(pp. 403–406, 416): the limit laws of the Grenander and current-status estimators are multiples
of Chernoff's distribution, the law of the point of maximum `ĝ` of `g ↦ ℤ(g) − g²` for a standard
two-sided Brownian motion `ℤ` (well defined by `BrownianArgmax.map_argmax_eq_map_argmax`). This
file proves that this law is symmetric about `0` and has finite moments of every order, indeed
finite exponential moments of every order of `|ĝ|`. The moment bounds, and the mean `−c/(2b)`,
are transferred to the point of maximum of `aℤ(h) − bh² − ch` for any `a, b > 0`, `c ∈ ℝ` and
variance parameter `v > 0` (its symmetry about `−c/(2b)` is not stated here).

## Main declarations

* `BrownianArgmax.map_neg_argmax_eq_map_argmax`: **time reversal**: for a two-sided Brownian
  motion with variance parameter `v > 0` and an even deterministic drift `q`, the point of
  maximum of `ℤ + q` and its negative have the same law (`h ↦ ℤ(−h)` is again a two-sided
  Brownian motion with the same variance parameter).
* `BrownianArgmax.map_neg_chernoff_eq`: **Chernoff's distribution is symmetric**: `−ĝ` and `ĝ`
  have the same law; `BrownianArgmax.measure_chernoff_neg_eq`: `P(ĝ < 0) = P(ĝ > 0) = 1/2`;
  `BrownianArgmax.integral_chernoff_eq_zero`: `E ĝ = 0`.
* `BrownianArgmax.memLp_chernoff`: `ĝ ∈ L^p` for every finite `p`;
  `BrownianArgmax.integrable_exp_mul_abs_chernoff`: `E exp(t|ĝ|) < ∞` for every real `t`.
* `BrownianArgmax.memLp_argmax_affine_drift`, `BrownianArgmax.integrable_exp_mul_abs_argmax`:
  the same for the point of maximum of `aℤ(h) − bh² − ch` (Problem 3.2.5's general form), and
  `BrownianArgmax.integral_argmax_affine_drift`: its mean is `−c/(2b)`.
* `BrownianArgmax.exists_chernoff_symm_memLp`: non-vacuity for the Chernoff case (`v = 1`,
  drift `q(g) = −g²`); the hypotheses of the affine-drift corollaries are met by
  `BrownianArgmax.exists_argmax_affine_drift`.

## Compared with the book

* The book states neither the symmetry nor the moments of Chernoff's distribution; these
  results go beyond the book. They are not used in the book's Examples 3.2.14–3.2.15.

## Method

Symmetry: `ℤ(−·)` is a two-sided Brownian motion and `−ĝ` maximizes `ℤ(−h) − h²`, so the
version-independence of the law of the maximizer applies. Moments: on a version with continuous
paths and linear growth, `S = sup_{r ∈ ℚ} |ℤ(r)|/(1 + |r|)` is the supremum of a centered Gaussian
process with variances `|r|/(1 + |r|)² ≤ 1`, so by Borell's inequality `S − E S` is
sub-Gaussian; and `ĝ² ≤ ℤ(ĝ) ≤ S(1 + |ĝ|)` (compare with `h = 0`) gives `|ĝ| ≤ 1 + 2S`. The
moment statements transfer to every version since they depend only on the law of `ĝ`.

## Not formalized

* A Lebesgue density of Chernoff's distribution (Groeneboom's Airy-function formula), and the
  sharper tail bound `P(|ĝ| > x) ≤ C exp(−c x³)`; only the sub-Gaussian bound implied by
  `|ĝ| ≤ 1 + 2S` is used, and only its consequences for moments are stated.
-/

namespace EmpiricalProcess

namespace BrownianArgmax

open MeasureTheory ProbabilityTheory Filter Topology Set
open GaussianConcentration BorellTIS
open scoped ENNReal NNReal Real

/-! ### Symmetry -/

section Symmetry

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Time reversal: `h ↦ X(−h)` is a two-sided Brownian motion with the same variance parameter. -/
private theorem isCenteredGaussianProcess_twoSidedBrownian_comp_neg {X : ℝ → Ω → ℝ} {v : ℝ}
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) :
    IsCenteredGaussianProcess (fun h ω => X (-h) ω) (twoSidedBrownianCov v) P := by
  have h := hX.comp_right (fun h : ℝ => -h)
  convert h using 1
  funext s t
  rw [WindowEstimator.twoSidedBrownianCov_eq_abs, WindowEstimator.twoSidedBrownianCov_eq_abs,
    abs_neg, abs_neg, show -s - -t = -(s - t) by ring, abs_neg]

/-- **Time reversal of the argmax.** Let `X` be a two-sided Brownian motion with variance
parameter `v > 0` and `q` an even deterministic function (`q(−h) = q(h)`) with `X + q` almost
surely continuous. If `ĝ` is measurable and almost surely a point of maximum of `X + q`, then
`−ĝ` and `ĝ` have the same law. -/
theorem map_neg_argmax_eq_map_argmax {v : ℝ} (hv : 0 < v) {X : ℝ → Ω → ℝ}
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) {q : ℝ → ℝ}
    (hq : ∀ h, q (-h) = q h) (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω + q t)
    {g : Ω → ℝ} (hg : Measurable g)
    (hmax : ∀ᵐ ω ∂P, ∀ t, X t ω + q t ≤ X (g ω) ω + q (g ω)) :
    P.map (fun ω => -g ω) = P.map g := by
  refine map_argmax_eq_map_argmax hv (isCenteredGaussianProcess_twoSidedBrownian_comp_neg hX)
    hX q ?_ hcont hg.neg hg ?_ hmax
  · filter_upwards [hcont] with ω hc
    refine (hc.comp continuous_neg).congr fun t => ?_
    simp [Function.comp, hq]
  · filter_upwards [hmax] with ω hω t
    have := hω (-t)
    simpa [hq] using this

/-- **Chernoff's distribution is symmetric**: for a standard two-sided Brownian motion `ℤ` with
almost surely continuous paths and a measurable `ĝ` that is almost surely a point of maximum of
`g ↦ ℤ(g) − g²`, `−ĝ` and `ĝ` have the same law. -/
theorem map_neg_chernoff_eq {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ} (hgm : Measurable gg)
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) :
    P.map (fun ω => -gg ω) = P.map gg :=
  map_neg_argmax_eq_map_argmax one_pos hZ (q := fun g => -g ^ 2) (fun h => by ring)
    (by filter_upwards [hZc] with ω hc; exact hc.add (continuous_pow 2).neg) hgm
    (by filter_upwards [hmax] with ω hω g; simpa only [← sub_eq_add_neg] using hω g)

/-- **Chernoff's distribution has median `0`**: `P(ĝ < 0) = P(ĝ > 0) = 1/2` (symmetry and the
absence of an atom at `0`, `measure_chernoff_eq_zero`). -/
theorem measure_chernoff_neg_eq {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ} (hgm : Measurable gg)
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) :
    P {ω | gg ω < 0} = 2⁻¹ ∧ P {ω | 0 < gg ω} = 2⁻¹ := by
  have := hZ.isGaussianProcess.isProbabilityMeasure
  have hsym := congrArg (fun μ : Measure ℝ => μ (Iio 0)) (map_neg_chernoff_eq hZ hZc hgm hmax)
  rw [Measure.map_apply (show Measurable fun ω => -gg ω from hgm.neg) measurableSet_Iio,
    Measure.map_apply hgm measurableSet_Iio] at hsym
  have e1 : (fun ω => -gg ω) ⁻¹' Iio 0 = {ω | 0 < gg ω} := by ext ω; simp
  have e2 : gg ⁻¹' Iio 0 = {ω | gg ω < 0} := rfl
  rw [e1, e2] at hsym
  have hm0 : MeasurableSet {ω | 0 < gg ω} := measurableSet_lt measurable_const hgm
  have hdisj : Disjoint {ω | gg ω < 0} {ω | 0 < gg ω} :=
    disjoint_left.2 fun ω h1 h2 => lt_asymm (show gg ω < 0 from h1) (show 0 < gg ω from h2)
  have hU : {ω | gg ω < 0} ∪ {ω | 0 < gg ω} = {ω | gg ω = 0}ᶜ := by
    ext ω
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
    exact ne_iff_lt_or_gt.symm
  have h1 : P {ω | gg ω < 0} + P {ω | 0 < gg ω} = 1 := by
    rw [← measure_union hdisj hm0, hU,
      prob_compl_eq_one_sub (show MeasurableSet {ω | gg ω = 0} from
        hgm (measurableSet_singleton (0 : ℝ))),
      measure_chernoff_eq_zero hZ hZc hmax 0, tsub_zero]
  have h2 : P {ω | gg ω < 0} = 2⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_two]
    rw [hsym] at h1
    exact h1
  exact ⟨h2, hsym ▸ h2⟩

/-- **Chernoff's distribution has mean `0`**: `E ĝ = 0` (`ĝ` is integrable by
`memLp_chernoff`; without integrability the Bochner integral would be `0` as well). -/
theorem integral_chernoff_eq_zero {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ} (hgm : Measurable gg)
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) :
    ∫ ω, gg ω ∂P = 0 := by
  have hsym := map_neg_chernoff_eq hZ hZc hgm hmax
  have h1 : ∫ x, x ∂(P.map gg) = ∫ ω, gg ω ∂P :=
    integral_map hgm.aemeasurable aestronglyMeasurable_id
  have h2 : ∫ x, x ∂(P.map fun ω => -gg ω) = ∫ ω, -gg ω ∂P :=
    integral_map hgm.neg.aemeasurable aestronglyMeasurable_id
  rw [hsym, h1, integral_neg] at h2
  linarith

end Symmetry

/-! ### Moments -/

section Moments

/-- Deterministic core: if `z(0) = 0`, `g` maximizes `h ↦ z(h) − h²` and
`|z(g)| ≤ S(1 + |g|)`, then `|g| ≤ 1 + 2S`. -/
private theorem abs_le_one_add_two_mul_of_isMax {z : ℝ → ℝ} {g S : ℝ} (h0 : z 0 = 0)
    (hmax : ∀ h, z h - h ^ 2 ≤ z g - g ^ 2) (hS : |z g| ≤ S * (1 + |g|)) : |g| ≤ 1 + 2 * S := by
  have h1 := hmax 0
  rw [h0] at h1
  have h2 : |g| ^ 2 ≤ |z g| := by
    rw [sq_abs]; have := le_abs_self (z g); nlinarith
  have hS0 : 0 ≤ S := by
    by_contra hneg
    push Not at hneg
    have : S * (1 + |g|) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith [abs_nonneg (z g)]
  rcases le_or_gt |g| 1 with hg | hg
  · linarith
  · have h3 := mul_nonneg hS0 (sub_nonneg.2 hg.le)
    nlinarith

/-- A continuous function bounded by `S` at the rationals is bounded by `S`. -/
private theorem le_of_forall_rat_le {φ : ℝ → ℝ} (hφ : Continuous φ) {S : ℝ}
    (h : ∀ r : ℚ, φ r ≤ S) (x : ℝ) : φ x ≤ S := by
  have hcl : IsClosed {x | φ x ≤ S} := isClosed_le hφ continuous_const
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {x | φ x ≤ S} := by
    rintro _ ⟨r, rfl⟩
    exact h r
  have := hcl.closure_subset_iff.2 hsub
  rw [Rat.denseRange_cast.closure_range] at this
  exact this (mem_univ x)

/-- On a version with continuous paths and linear growth there are a measurable point of maximum
`ĝ` of `ℤ(g) − g²` and a variable `S` with `|ĝ| ≤ 1 + 2S` almost surely and `S − E S`
sub-Gaussian. -/
private theorem exists_chernoff_abs_le_subgaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ)
      (S : Ω → ℝ) (c : ℝ≥0),
      IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P ∧
      (∀ ω, Continuous fun g => Z g ω) ∧ Measurable gg ∧
      (∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) ∧
      (∀ᵐ ω ∂P, |gg ω| ≤ 1 + 2 * S ω) ∧
      HasSubgaussianMGF (fun ω => S ω - ∫ ω', S ω' ∂P) c P := by
  obtain ⟨Ω, _, P, G, hP, hGm, hGc, hG0, hGg, hG⟩ := exists_twoSidedBrownianMotion 1 zero_le_one
  set F : Ω → ℝ → ℝ := fun ω h => G h ω - 1 * h ^ 2 with hF
  have hFc : ∀ ω, Continuous (F ω) := fun ω =>
    (hGc ω).sub (continuous_const.mul (continuous_pow 2))
  have hex : ∀ ω, ∃ x, ∀ h, F ω h ≤ F ω x := fun ω => by
    obtain ⟨M, hM⟩ := hGg ω
    exact exists_forall_sub_mul_sq_le (hGc ω) (hG0 ω) one_pos hM
  have huniq := GaussianArgmax.ae_eq_of_isMax_add' hG.isGaussianProcess
    (fun h => -(1 * h ^ 2)) (ae_of_all _ fun ω => by
      simpa only [hF, sub_eq_add_neg] using hFc ω)
    (fun s t hst => by
      rw [hG.variance_sub, twoSidedBrownianCov_incr]
      exact mul_ne_zero one_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 hst)))
  obtain ⟨gg, hgm, hgmax⟩ := ArgmaxMaximizer.exists_measurable_isMax (P := P) (Z := F)
    (fun h => ((hGm h).sub_const _).aemeasurable) (ae_of_all _ hFc) (ae_of_all _ hex) (by
      filter_upwards [huniq] with ω hω x y hx hy
      exact hω x y (fun t => by have := hx t; simp only [hF] at this; linarith)
        (fun t => by have := hy t; simp only [hF] at this; linarith))
  -- the normalized process `ℤ(r)/(1 + |r|)` on the rationals
  set Y : ℚ → Ω → ℝ := fun r ω => (1 + |(r : ℝ)|)⁻¹ * G r ω with hY
  have hYg : IsGaussianProcess Y P :=
    (hG.isGaussianProcess.comp_right (fun r : ℚ => (r : ℝ))).smul
      fun r : ℚ => (1 + |(r : ℝ)|)⁻¹
  have hYvar : ∀ r, Var[Y r; P] ≤ 1 ^ 2 := fun r => by
    have h1 : 0 < 1 + |(r : ℝ)| := by positivity
    rw [show Y r = fun ω => (1 + |(r : ℝ)|)⁻¹ * G r ω from rfl, variance_const_mul,
      variance_eq_of_twoSidedBrownian hG, inv_pow, one_mul, one_pow,
      inv_mul_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (r : ℝ)]
  have hYb : ∀ ω, BddAbove (range fun r => |Y r ω|) := fun ω => by
    obtain ⟨M, hM⟩ := hGg ω
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    have h1 : 0 < 1 + |(r : ℝ)| := by positivity
    simp only [hY, abs_mul, abs_inv, abs_of_pos h1]
    rw [inv_mul_le_iff₀ h1, mul_comm]
    exact hM r
  set S : Ω → ℝ := fun ω => ⨆ r, |Y r ω| with hS
  have hSint := integrable_iSup_abs_of_ae_bddAbove hYg hYvar (ae_of_all _ hYb)
  have hsub : HasSubgaussianMGF (fun ω => S ω - ∫ ω', S ω' ∂P)
      ⟨π ^ 2 * 1 ^ 2 / 4, by positivity⟩ P :=
    hasSubgaussianMGF_of_lintegral_exp_le (hSint.aemeasurable.sub aemeasurable_const) _
      fun r => by
        have h := lintegral_exp_mul_iSup_abs_sub_le_of_ae_bddAbove hYg hYvar
          (ae_of_all _ hYb) r
        convert h using 3
        show π ^ 2 * 1 ^ 2 / 4 * r ^ 2 / 2 = π ^ 2 * r ^ 2 * 1 ^ 2 / 8
        ring
  refine ⟨Ω, inferInstance, P, G, gg, S, _, hG, hGc, hgm, ?_, ?_, hsub⟩
  · filter_upwards [hgmax] with ω hω g
    have := hω g
    simp only [hF, one_mul] at this
    exact this
  · filter_upwards [hgmax] with ω hω
    refine abs_le_one_add_two_mul_of_isMax (z := fun h => G h ω) (hG0 ω) (fun h => by
      have := hω h; simp only [hF, one_mul] at this; exact this) ?_
    have h1 : 0 < 1 + |gg ω| := by positivity
    have hφ : Continuous fun h : ℝ => (1 + |h|)⁻¹ * |G h ω| :=
      ((continuous_const.add continuous_abs).inv₀ fun h =>
        (by positivity : (0 : ℝ) < 1 + |h|).ne').mul (hGc ω).abs
    have h2 := le_of_forall_rat_le hφ (S := S ω) (fun r => by
      have h3 : 0 < 1 + |(r : ℝ)| := by positivity
      have h4 : |Y r ω| ≤ S ω := le_ciSup (hYb ω) r
      have e : |Y r ω| = (1 + |(r : ℝ)|)⁻¹ * |G r ω| := by
        simp only [hY, abs_mul, abs_inv, abs_of_pos h3]
      rw [e] at h4
      exact h4) (gg ω)
    rw [inv_mul_le_iff₀ h1, mul_comm] at h2
    exact h2

/-- **Chernoff's distribution has finite moments of every order**: for a standard two-sided
Brownian motion `ℤ` with almost surely continuous paths and a measurable `ĝ` that is almost
surely a point of maximum of `g ↦ ℤ(g) − g²`, `ĝ ∈ L^p` for every finite `p`. -/
theorem memLp_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ} (hgm : Measurable gg)
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) (p : ℝ≥0) :
    MemLp gg p P := by
  obtain ⟨Ω₀, _, P₀, Z₀, g₀, S, c, hZ₀, hZ₀c, hg₀m, hmax₀, hle, hsub⟩ :=
    exists_chernoff_abs_le_subgaussian
  have := hZ₀.isGaussianProcess.isProbabilityMeasure
  have hlaw : P.map gg = P₀.map g₀ :=
    map_argmax_eq_map_argmax one_pos hZ hZ₀ (fun g => -g ^ 2)
      (by filter_upwards [hZc] with ω hc; exact hc.add (continuous_pow 2).neg)
      (ae_of_all _ fun ω => (hZ₀c ω).add (continuous_pow 2).neg) hgm hg₀m
      (by filter_upwards [hmax] with ω hω g; simpa only [← sub_eq_add_neg] using hω g)
      (by filter_upwards [hmax₀] with ω hω g; simpa only [← sub_eq_add_neg] using hω g)
  have hS : MemLp S p P₀ := by
    convert (hsub.memLp p).add (memLp_const (∫ ω', S ω' ∂P₀)) using 1
    funext ω
    simp
  have h₀ : MemLp g₀ p P₀ := by
    refine MemLp.of_le ((memLp_const 1).add (hS.const_mul 2)) hg₀m.aestronglyMeasurable ?_
    filter_upwards [hle] with ω h
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact h.trans (le_abs_self _)
  have h1 : MemLp id p (P₀.map g₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg₀m.aemeasurable).2 h₀
  rw [← hlaw] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id hgm.aemeasurable).1 h1

/-- **Chernoff's distribution has finite exponential moments of every order**:
`E exp(t|ĝ|) < ∞` for every real `t`, under the hypotheses of `memLp_chernoff`. -/
theorem integrable_exp_mul_abs_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ} (hgm : Measurable gg)
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * |gg ω|)) P := by
  obtain ⟨Ω₀, _, P₀, Z₀, g₀, S, c, hZ₀, hZ₀c, hg₀m, hmax₀, hle, hsub⟩ :=
    exists_chernoff_abs_le_subgaussian
  have := hZ₀.isGaussianProcess.isProbabilityMeasure
  have hlaw : P.map gg = P₀.map g₀ :=
    map_argmax_eq_map_argmax one_pos hZ hZ₀ (fun g => -g ^ 2)
      (by filter_upwards [hZc] with ω hc; exact hc.add (continuous_pow 2).neg)
      (ae_of_all _ fun ω => (hZ₀c ω).add (continuous_pow 2).neg) hgm hg₀m
      (by filter_upwards [hmax] with ω hω g; simpa only [← sub_eq_add_neg] using hω g)
      (by filter_upwards [hmax₀] with ω hω g; simpa only [← sub_eq_add_neg] using hω g)
  set E := ∫ ω', S ω' ∂P₀
  have hfm : Measurable fun x : ℝ => Real.exp (t * |x|) := by fun_prop
  have h₀ : Integrable (fun ω => Real.exp (t * |g₀ ω|)) P₀ := by
    refine Integrable.mono' ((hsub.integrable_exp_mul (2 * |t|)).const_mul
      (Real.exp (|t| * (1 + 2 * E)))) (hfm.comp hg₀m).aestronglyMeasurable ?_
    filter_upwards [hle] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : t * |g₀ ω| ≤ |t| * |g₀ ω| :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)
    have h2 : |t| * |g₀ ω| ≤ |t| * (1 + 2 * S ω) := mul_le_mul_of_nonneg_left h (abs_nonneg t)
    nlinarith
  have h1 : Integrable (fun x : ℝ => Real.exp (t * |x|)) (P₀.map g₀) :=
    (integrable_map_measure hfm.aestronglyMeasurable hg₀m.aemeasurable).2 h₀
  rw [← hlaw] at h1
  exact (integrable_map_measure hfm.aestronglyMeasurable hgm.aemeasurable).1 h1

/-- **Moments of the argmax in Problem 3.2.5.** Let `ℤ` be a two-sided Brownian motion with
variance parameter `v > 0` and almost surely continuous paths, `a, b > 0`, `c ∈ ℝ`, and `ĥ`
measurable and almost surely a point of maximum of `h ↦ aℤ(h) − bh² − ch`. Then `ĥ ∈ L^p` for
every finite `p`. -/
theorem memLp_argmax_affine_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ}
    (hv : 0 < v) {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov v) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun h => Z h ω) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {hh : Ω → ℝ} (hhm : Measurable hh)
    (hmax : ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤
      a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω) (p : ℝ≥0) :
    MemLp hh p P := by
  obtain ⟨Ω', _, P', Z', gg, hP', hZ', hZ'c, hgm, hmax'⟩ := exists_chernoff
  have hlaw := map_argmax_eq_map_rescale hv hZ hZc hZ' (ae_of_all _ hZ'c) ha hb hhm hmax hgm
    hmax'
  have hf : Measurable fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b) :=
    (measurable_const.mul hgm).sub_const _
  have h₀ : MemLp (fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) p P' :=
    ((memLp_chernoff hZ' (ae_of_all _ hZ'c) hgm hmax' p).const_mul _).sub (memLp_const _)
  have h1 : MemLp id p (P'.map fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).2 h₀
  rw [← hlaw] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id hhm.aemeasurable).1 h1

/-- **Exponential moments of the argmax in Problem 3.2.5**: under the hypotheses of
`memLp_argmax_affine_drift`, `E exp(t|ĥ|) < ∞` for every real `t`. -/
theorem integrable_exp_mul_abs_argmax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ}
    (hv : 0 < v) {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov v) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun h => Z h ω) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {hh : Ω → ℝ} (hhm : Measurable hh)
    (hmax : ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤
      a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * |hh ω|)) P := by
  obtain ⟨Ω', _, P', Z', gg, hP', hZ', hZ'c, hgm, hmax'⟩ := exists_chernoff
  have hlaw := map_argmax_eq_map_rescale hv hZ hZc hZ' (ae_of_all _ hZ'c) ha hb hhm hmax hgm
    hmax'
  set σ := (a * √v / b) ^ (2 / 3 : ℝ)
  set μ := c / (2 * b)
  have hf : Measurable fun ω => σ * gg ω - μ := (measurable_const.mul hgm).sub_const _
  have hfm : Measurable fun x : ℝ => Real.exp (t * |x|) := by fun_prop
  have h₀ : Integrable (fun ω => Real.exp (t * |σ * gg ω - μ|)) P' := by
    refine Integrable.mono' ((integrable_exp_mul_abs_chernoff hZ' (ae_of_all _ hZ'c) hgm hmax'
      (|t| * |σ|)).const_mul (Real.exp (|t| * |μ|))) (hfm.comp hf).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : t * |σ * gg ω - μ| ≤ |t| * |σ * gg ω - μ| :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)
    have h2 : |σ * gg ω - μ| ≤ |σ| * |gg ω| + |μ| := by
      rw [← abs_mul]; exact abs_sub _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    nlinarith
  have h1 : Integrable (fun x : ℝ => Real.exp (t * |x|)) (P'.map fun ω => σ * gg ω - μ) :=
    (integrable_map_measure hfm.aestronglyMeasurable hf.aemeasurable).2 h₀
  rw [← hlaw] at h1
  exact (integrable_map_measure hfm.aestronglyMeasurable hhm.aemeasurable).1 h1

/-- **The mean of the argmax in Problem 3.2.5**: under the hypotheses of
`memLp_argmax_affine_drift`, `E ĥ = −c/(2b)` (Problem 3.2.5 and `integral_chernoff_eq_zero`). -/
theorem integral_argmax_affine_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ}
    (hv : 0 < v) {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov v) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun h => Z h ω) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {hh : Ω → ℝ} (hhm : Measurable hh)
    (hmax : ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤
      a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω) :
    ∫ ω, hh ω ∂P = -(c / (2 * b)) := by
  obtain ⟨Ω', _, P', Z', gg, hP', hZ', hZ'c, hgm, hmax'⟩ := exists_chernoff
  have hlaw := map_argmax_eq_map_rescale hv hZ hZc hZ' (ae_of_all _ hZ'c) ha hb hhm hmax hgm
    hmax'
  have hf : Measurable fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b) :=
    (measurable_const.mul hgm).sub_const _
  have hgi : Integrable gg P' :=
    (memLp_chernoff hZ' (ae_of_all _ hZ'c) hgm hmax' 1).integrable le_rfl
  have h1 : ∫ x, x ∂(P.map hh) = ∫ ω, hh ω ∂P :=
    integral_map hhm.aemeasurable aestronglyMeasurable_id
  have h2 : ∫ x, x ∂(P'.map fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) =
      ∫ ω, ((a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) ∂P' :=
    integral_map hf.aemeasurable aestronglyMeasurable_id
  rw [← h1, hlaw, h2, integral_sub (hgi.const_mul _) (integrable_const _), integral_const_mul,
    integral_chernoff_eq_zero hZ' (ae_of_all _ hZ'c) hgm hmax', integral_const, probReal_univ,
    one_smul]
  ring

/-- **Non-vacuity**, Chernoff case (`v = 1`, drift `q(g) = −g²`): the hypotheses of the
Chernoff results of this file are met (`exists_chernoff`), and on such a version `ĝ` is
symmetric, has median `0`, mean `0` and finite moments of every order. The hypotheses of the
affine-drift corollaries (`memLp_argmax_affine_drift`, `integrable_exp_mul_abs_argmax`,
`integral_argmax_affine_drift`) are met by `exists_argmax_affine_drift`. -/
theorem exists_chernoff_symm_memLp :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ),
      IsProbabilityMeasure P ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P ∧
      (∀ ω, Continuous fun g => Z g ω) ∧ Measurable gg ∧
      (∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) ∧
      P.map (fun ω => -gg ω) = P.map gg ∧ P {ω | gg ω < 0} = 2⁻¹ ∧
      (∀ p : ℝ≥0, MemLp gg p P) ∧ ∫ ω, gg ω ∂P = 0 := by
  obtain ⟨Ω, _, P, Z, gg, hP, hZ, hZc, hgm, hmax⟩ := exists_chernoff
  exact ⟨Ω, inferInstance, P, Z, gg, hP, hZ, hZc, hgm, hmax,
    map_neg_chernoff_eq hZ (ae_of_all _ hZc) hgm hmax,
    (measure_chernoff_neg_eq hZ (ae_of_all _ hZc) hgm hmax).1,
    memLp_chernoff hZ (ae_of_all _ hZc) hgm hmax,
    integral_chernoff_eq_zero hZ (ae_of_all _ hZc) hgm hmax⟩

end Moments

end BrownianArgmax

end EmpiricalProcess
