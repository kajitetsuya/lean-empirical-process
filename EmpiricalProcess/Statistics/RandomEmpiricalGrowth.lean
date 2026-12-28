/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real


/-!
# Random empirical processes: Problem 3.13.5 for a derivative of polynomial growth

van der Vaart and Wellner (2023), §3.13, Problem 3.13.5 (p. 584), in the setting of
Lemma 3.13.16 (p. 576): Hadamard differentiability of the drift map `η ↦ Pθ∘η` tangentially to
`L_p(P)` for a single differentiable `θ : V → ℝ` whose derivative may be unbounded.

## Main results

* `tendsto_diffQuot_comp_of_growth`: for `1 < p < ∞` and `‖θ̇(u)‖ ≤ a + b‖u‖^{p−1}`,
  `η₀, h ∈ L_p(P)`, `tₙ → 0`, `hₙ → h` in `L_p(P)`:
  `P(θ(η₀ + tₙhₙ) − θ(η₀))/tₙ → P θ̇(η₀)h`.
* `tendsto_diffQuot_sq_gaussian`: non-vacuity with an unbounded derivative (`θ(u) = u²`,
  `P = N(0, 1)`).
* Elementary inequalities: `rpow_sub_one_mul_le` (`x^{p−1}y ≤ λx^p + λ^{1−p}y^p`),
  `rpow_add_le_two_rpow_mul_add`, and the mean value bound
  `abs_sub_le_of_norm_fderiv_le_growth`.

## Deviations from the book and what is not formalized

* This file's theorem uses the GLOBAL growth bound `‖θ̇(u)‖ ≤ a + b‖u‖^{p−1}` as a
  different sufficient interface. The source's local RAW outer-moment condition over
  ACTUAL measurable profiles in a true function `L_p(P)` ball is formalized directly for
  scalar `C1` functions on finite-dimensional value spaces in
  `EmpiricalProcess.Statistics.RandomEmpiricalLocalGradientMoments`, through
  `hadamardDiff_mean_of_rawLocalGradient`. No implication from that local condition to
  this global growth bound is asserted: the fair-Bool `exp(u²)` client in
  `RandomEmpiricalLocalGradientExample` proves the separation for the old `p = 2` bound.
* Only a single `θ` is treated. The uniform statement over a class `Θ` (into `ℓ^∞(Θ)`) fails
  for every `p`, even with `‖θ̇‖ ≤ 1` (fixed direction `h = 1`): the class `{sin(ku)/k}` is the
  library's own counterexample `sin_class_counterexample` to the uniform version of
  Lemma 3.13.16 (it is not taken from the book).
* The case `p = ∞` (`q = 1`, tangent directions in `L_∞(P)`) is not covered by this
  file's growth theorem; the scalar source endpoint is in the local-gradient frontend above.
* `V` is any real normed space (the book: `ℝ^d`); `P` is any finite measure; continuity of `θ̇`
  is not needed. The case `p = 1` (bounded derivative) is `tendsto_diffQuot_comp_of_hasFDerivAt`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### Elementary inequalities for real powers -/

/-- **A Young-type inequality**: for `p ≥ 1`, `x, y ≥ 0` and `λ > 0`,
`x^{p−1} y ≤ λ x^p + λ^{1−p} y^p`. -/
theorem rpow_sub_one_mul_le {p x y l : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 < l) : x ^ (p - 1) * y ≤ l * x ^ p + l ^ (1 - p) * y ^ p := by
  have h1 : 0 ≤ l * x ^ p := mul_nonneg hl.le (Real.rpow_nonneg hx _)
  have h2 : 0 ≤ l ^ (1 - p) * y ^ p :=
    mul_nonneg (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg hy _)
  rcases le_or_gt y (l * x) with hyx | hyx
  · rcases hx.eq_or_lt with rfl | hx0
    · have : y = 0 := le_antisymm (by simpa using hyx) hy
      subst this
      simp only [mul_zero]
      linarith
    · have : x ^ (p - 1) * y ≤ x ^ (p - 1) * (l * x) :=
        mul_le_mul_of_nonneg_left hyx (Real.rpow_nonneg hx _)
      have heq : x ^ (p - 1) * (l * x) = l * x ^ p := by
        rw [Real.rpow_sub_one hx0.ne']
        field_simp
      linarith
  · have hy0 : 0 < y := lt_of_le_of_lt (mul_nonneg hl.le hx) hyx
    have hxy : x ≤ y / l := by rw [le_div_iff₀ hl]; linarith
    have h3 : x ^ (p - 1) ≤ (y / l) ^ (p - 1) :=
      Real.rpow_le_rpow hx hxy (by linarith)
    have heq : (y / l) ^ (p - 1) * y = l ^ (1 - p) * y ^ p := by
      rw [Real.div_rpow hy hl.le, show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hl.le,
        Real.rpow_sub_one hy0.ne']
      field_simp
    have : x ^ (p - 1) * y ≤ (y / l) ^ (p - 1) * y := mul_le_mul_of_nonneg_right h3 hy
    linarith

/-- `(x + y)^p ≤ 2^p (x^p + y^p)` for `x, y, p ≥ 0`. -/
theorem rpow_add_le_two_rpow_mul_add {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by
    have := le_max_left x y; have := le_max_right x y; linarith
  calc (x + y) ^ p ≤ (2 * max x y) ^ p :=
        Real.rpow_le_rpow (add_nonneg hx hy) hm hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left hx)
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rcases max_choice x y with h | h <;> rw [h]
        · linarith [Real.rpow_nonneg hy p]
        · linarith [Real.rpow_nonneg hx p]

/-! ### Problem 3.13.5 for a single `θ` with derivative of polynomial growth -/

section Growth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The mean value bound under polynomial growth**: if `‖θ̇(u)‖ ≤ a + b‖u‖^{p−1}`, then
`|θ(u + w') − θ(u + w)| ≤ (a + b(‖u‖ + ‖w‖ + ‖w'‖)^{p−1}) ‖w' − w‖`. -/
theorem abs_sub_le_of_norm_fderiv_le_growth {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ u, HasFDerivAt θ (Dθ u) u) {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hg : ∀ u, ‖Dθ u‖ ≤ a + b * ‖u‖ ^ (p - 1)) (u w w' : V) :
    |θ (u + w') - θ (u + w)| ≤ (a + b * (‖u‖ + ‖w‖ + ‖w'‖) ^ (p - 1)) * ‖w' - w‖ := by
  set R := ‖u‖ + ‖w‖ + ‖w'‖ with hR
  have hbound : ∀ z ∈ closedBall (0 : V) R, ‖Dθ z‖ ≤ a + b * R ^ (p - 1) := by
    intro z hz
    refine (hg z).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hb) a)
    exact Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) (by linarith)
  have hx : u + w ∈ closedBall (0 : V) R := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg w'])
  have hy : u + w' ∈ closedBall (0 : V) R := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg w])
  have := (convex_closedBall (0 : V) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) hbound hx hy
  rwa [Real.norm_eq_abs, add_sub_add_left_eq_sub] at this

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsFiniteMeasure P]

/-- **Problem 3.13.5 for a single function `θ`, with unbounded derivative** (p. 584; the
setting of Lemma 3.13.16, p. 576). Let `1 < p < ∞` and let `θ : V → ℝ` on a normed space `V`
(the book: `ℝ^d`) be differentiable with derivative of polynomial growth
`‖θ̇(u)‖ ≤ a + b‖u‖^{p−1}` (continuity of `θ̇` is not needed). Let `η₀, h ∈ L_p(P; V)`,
`tₙ → 0` with `tₙ ≠ 0`, and `hₙ → h` in `L_p(P)`. Then
`P(θ(η₀ + tₙhₙ) − θ(η₀))/tₙ → P θ̇(η₀)h`: the map `η ↦ Pθ∘η` is Hadamard differentiable at
`η₀` tangentially to `L_p(P)` (in sequential form). Only increments are integrated, so `Pθ∘η₀`
itself need not exist.

Reading of the book's hypothesis. The problem assumes `P‖η₀‖^p < ∞` and
`P sup_η ‖θ̇(η)‖^q ≲ 1` (`1/p + 1/q = 1`), with the supremum over an `L_p(P)`-neighbourhood of
`η₀`. Read literally, a pointwise supremum over an `L_p`-neighbourhood is the supremum of
`‖θ̇‖` over all of `V` when `P` is atomless (members of the neighbourhood take any value on sets
of small probability), which reduces to bounded `θ̇`. Read as a bound `P‖θ̇(η)‖^q ≲ 1` for each
`η` in the neighbourhood, testing it with `η = η₀ + u 1_A` for sets `A` of small probability
suggests growth of `‖θ̇(u)‖` at most like `‖u‖^{p/q} = ‖u‖^{p − 1}` (a heuristic, not
formalized). The growth bound used here is this second reading. The uniform version over a
class `Θ` (into `ℓ^∞(Θ)`) is false even for `‖θ̇‖ ≤ 1`: the class `{sin(ku)/k}` is the
library's own counterexample (`sin_class_counterexample`) to the uniform version of
Lemma 3.13.16, not one from the book. The bounded-derivative case `p = 1` is the library's
`tendsto_diffQuot_comp_of_hasFDerivAt`; the case `p = ∞` (`q = 1`, tangent directions in
`L_∞(P)`) is not formalized.

The proof: `hₙ` is replaced by `h` at cost `P(a + b(‖η₀‖ + 2‖h‖ + ‖hₙ − h‖)^{p−1})‖hₙ − h‖`
(mean value bound), which tends to `0` by the Young-type bound `x^{p−1}y ≤ λx^p + λ^{1−p}y^p`;
then dominated convergence in the fixed direction `h`, with the integrable dominating function
`(a + b(‖η₀‖ + ‖h‖)^{p−1})‖h‖`. -/
theorem tendsto_diffQuot_comp_of_growth {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ u, HasFDerivAt θ (Dθ u) u) {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ u, ‖Dθ u‖ ≤ a + b * ‖u‖ ^ (p - 1)) {η₀ h : 𝒳 → V}
    (hη₀ : MemLp η₀ (ENNReal.ofReal p) P) (hh : MemLp h (ENNReal.ofReal p) P)
    {t : ℕ → ℝ} (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t atTop (𝓝 0))
    {hs : ℕ → 𝒳 → V} (hhs : ∀ n, MemLp (hs n) (ENNReal.ofReal p) P)
    (hLp : Tendsto (fun n => ∫ x, ‖hs n x - h x‖ ^ p ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, (θ (η₀ x + t n • hs n x) - θ (η₀ x)) ∂P) / t n) atTop
      (𝓝 (∫ x, Dθ (η₀ x) (h x) ∂P)) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 ≤ p := by linarith
  have hpE : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hmv := abs_sub_le_of_norm_fderiv_le_growth hd hp1 hb hg
  -- integrability of `p`-th powers
  have hint_pow : ∀ {f : 𝒳 → V}, MemLp f (ENNReal.ofReal p) P →
      Integrable (fun x => ‖f x‖ ^ p) P := fun hf => by
    simpa [hpE] using hf.integrable_norm_rpow'
  have hL1 : ∀ {f : 𝒳 → V}, MemLp f (ENNReal.ofReal p) P → Integrable f P := fun hf =>
    hf.integrable (by simpa using hp1)
  set S : 𝒳 → ℝ := fun x => ‖η₀ x‖ + 2 * ‖h x‖ with hS
  have hSm : MemLp S (ENNReal.ofReal p) P := hη₀.norm.add (hh.norm.const_mul 2)
  have hSint : Integrable (fun x => S x ^ p) P := by
    have := hSm.integrable_norm_rpow'
    rw [hpE] at this
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [hS, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hTle : ∀ᶠ n in atTop, |t n| ≤ 1 := by
    have := (ht0.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    exact this.mono fun n hn => hn.le
  -- the difference quotients in the fixed direction `h`
  set s : ℕ → 𝒳 → ℝ := fun n x => (θ (η₀ x + t n • h x) - θ (η₀ x)) / t n with hsdef
  set L : 𝒳 → ℝ := fun x => Dθ (η₀ x) (h x) with hLdef
  have hsm : ∀ n, AEStronglyMeasurable (s n) P := fun n =>
    (AEMeasurable.div_const ((hθc.comp_aestronglyMeasurable
      (hη₀.aestronglyMeasurable.add (hh.aestronglyMeasurable.const_smul (t n)))).sub
      (hθc.comp_aestronglyMeasurable hη₀.aestronglyMeasurable)).aemeasurable _).aestronglyMeasurable
  have hslim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (L x)) := by
    intro x
    have hline : HasDerivAt (fun r : ℝ => η₀ x + r • h x) (h x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (η₀ x)
    have hder : HasDerivAt (fun r : ℝ => θ (η₀ x + r • h x)) (Dθ (η₀ x) (h x)) 0 :=
      (hd (η₀ x)).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hder).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht⟩)
    refine hsl.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, hsdef]
    rw [div_eq_inv_mul]
  set g : 𝒳 → ℝ := fun x => a * ‖h x‖ + b * (S x ^ p + ‖h x‖ ^ p) with hgdef
  have hgint : Integrable g P :=
    ((hL1 hh).norm.const_mul a).add ((hSint.add (hint_pow hh)).const_mul b)
  have hsb : ∀ n, |t n| ≤ 1 → ∀ x, ‖s n x‖ ≤ g x := by
    intro n htn x
    have h1 := hmv (η₀ x) 0 (t n • h x)
    rw [add_zero, norm_zero, add_zero, sub_zero, norm_smul, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs, hsdef, abs_div]
    refine (div_le_iff₀ (abs_pos.2 (ht n))).2 (h1.trans ?_)
    have hR : ‖η₀ x‖ + |t n| * ‖h x‖ ≤ S x := by
      simp only [hS]; nlinarith [norm_nonneg (h x), abs_nonneg (t n)]
    have h2 : (‖η₀ x‖ + |t n| * ‖h x‖) ^ (p - 1) ≤ S x ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hR (by linarith)
    have h3 := rpow_sub_one_mul_le hp1 (show 0 ≤ S x by positivity) (norm_nonneg (h x))
      one_pos
    rw [one_mul, Real.one_rpow, one_mul] at h3
    have h4 : (a + b * (‖η₀ x‖ + |t n| * ‖h x‖) ^ (p - 1)) * ‖h x‖ ≤ g x := by
      simp only [hgdef]
      have := mul_le_mul_of_nonneg_left h2 hb
      nlinarith [norm_nonneg (h x), Real.rpow_nonneg (show 0 ≤ S x by positivity) (p - 1)]
    calc (a + b * (‖η₀ x‖ + |t n| * ‖h x‖) ^ (p - 1)) * (|t n| * ‖h x‖)
        = |t n| * ((a + b * (‖η₀ x‖ + |t n| * ‖h x‖) ^ (p - 1)) * ‖h x‖) := by ring
      _ ≤ |t n| * g x := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      _ = g x * |t n| := mul_comm _ _
  have hdom : Tendsto (fun n => ∫ x, s n x ∂P) atTop (𝓝 (∫ x, L x ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall hsm)
      (hTle.mono fun n hn => Eventually.of_forall (hsb n hn)) hgint
      (Eventually.of_forall hslim)
  -- replacing `hₙ` by `h`
  set e : ℕ → 𝒳 → ℝ := fun n x => (θ (η₀ x + t n • hs n x) - θ (η₀ x + t n • h x)) / t n
    with hedef
  have hem : ∀ n, AEStronglyMeasurable (e n) P := fun n =>
    (AEMeasurable.div_const ((hθc.comp_aestronglyMeasurable
      (hη₀.aestronglyMeasurable.add ((hhs n).aestronglyMeasurable.const_smul (t n)))).sub
      (hθc.comp_aestronglyMeasurable
        (hη₀.aestronglyMeasurable.add
          (hh.aestronglyMeasurable.const_smul (t n))))).aemeasurable _).aestronglyMeasurable
  set Δ : ℕ → 𝒳 → ℝ := fun n x => ‖hs n x - h x‖ with hΔ
  have hΔint : ∀ n, Integrable (fun x => Δ n x ^ p) P := fun n => hint_pow ((hhs n).sub hh)
  set G : ℝ → ℕ → 𝒳 → ℝ := fun l n x => a * l + b * l * 2 ^ p * (S x ^ p + Δ n x ^ p) +
    (a + b) * l ^ (1 - p) * Δ n x ^ p with hGdef
  have heb : ∀ n, |t n| ≤ 1 → ∀ l : ℝ, 0 < l → ∀ x, ‖e n x‖ ≤ G l n x := by
    intro n htn l hl x
    have hS0 : 0 ≤ S x := by positivity
    have hΔ0 : 0 ≤ Δ n x := norm_nonneg _
    have h1 := hmv (η₀ x) (t n • h x) (t n • hs n x)
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs] at h1
    have hhs' : ‖hs n x‖ ≤ ‖h x‖ + Δ n x := by
      simpa [hΔ] using norm_le_insert' (hs n x) (h x)
    have hR : ‖η₀ x‖ + |t n| * ‖h x‖ + |t n| * ‖hs n x‖ ≤ S x + Δ n x := by
      simp only [hS]
      nlinarith [norm_nonneg (h x), norm_nonneg (hs n x), abs_nonneg (t n)]
    have h2 : (‖η₀ x‖ + |t n| * ‖h x‖ + |t n| * ‖hs n x‖) ^ (p - 1) ≤
        (S x + Δ n x) ^ (p - 1) := Real.rpow_le_rpow (by positivity) hR (by linarith)
    have h3 : (a + b * (S x + Δ n x) ^ (p - 1)) * Δ n x ≤ G l n x := by
      have y1 := rpow_sub_one_mul_le hp1 zero_le_one hΔ0 hl
      rw [Real.one_rpow, Real.one_rpow, one_mul, mul_one] at y1
      have y2 := rpow_sub_one_mul_le hp1 (add_nonneg hS0 hΔ0) hΔ0 hl
      have y3 := rpow_add_le_two_rpow_mul_add hp0 hS0 hΔ0
      have y4 : l * (S x + Δ n x) ^ p ≤ l * (2 ^ p * (S x ^ p + Δ n x ^ p)) :=
        mul_le_mul_of_nonneg_left y3 hl.le
      have ha' := mul_le_mul_of_nonneg_left y1 ha
      have hb' := mul_le_mul_of_nonneg_left (y2.trans (add_le_add_left y4 _)) hb
      simp only [hGdef]
      nlinarith
    rw [Real.norm_eq_abs, hedef, abs_div]
    refine (div_le_iff₀ (abs_pos.2 (ht n))).2 (h1.trans ?_)
    calc (a + b * (‖η₀ x‖ + |t n| * ‖h x‖ + |t n| * ‖hs n x‖) ^ (p - 1)) *
          (|t n| * ‖hs n x - h x‖)
        ≤ (a + b * (S x + Δ n x) ^ (p - 1)) * (|t n| * Δ n x) :=
          mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left h2 hb) a)
            (by positivity)
      _ = |t n| * ((a + b * (S x + Δ n x) ^ (p - 1)) * Δ n x) := by ring
      _ ≤ |t n| * G l n x := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = G l n x * |t n| := mul_comm _ _
  have hGint : ∀ l n, Integrable (G l n) P := fun l n =>
    ((integrable_const _).add ((hSint.add (hΔint n)).const_mul _)).add
      ((hΔint n).const_mul _)
  have hGeq : ∀ l n, ∫ x, G l n x ∂P = a * l * P.real univ +
      b * l * 2 ^ p * ∫ x, S x ^ p ∂P +
      (b * l * 2 ^ p + (a + b) * l ^ (1 - p)) * ∫ x, Δ n x ^ p ∂P := by
    intro l n
    simp only [hGdef]
    have i0 : Integrable (fun x => S x ^ p + Δ n x ^ p) P := hSint.add (hΔint n)
    have i1 : Integrable (fun x => b * l * 2 ^ p * (S x ^ p + Δ n x ^ p)) P := i0.const_mul _
    have i2 : Integrable (fun x => (a + b) * l ^ (1 - p) * Δ n x ^ p) P := (hΔint n).const_mul _
    have i3 : Integrable (fun x => a * l + b * l * 2 ^ p * (S x ^ p + Δ n x ^ p)) P :=
      (integrable_const _).add i1
    rw [integral_add i3 i2, integral_add (integrable_const _) i1, integral_const,
      integral_const_mul, integral_const_mul, integral_add hSint (hΔint n), smul_eq_mul]
    ring
  have he0 : Tendsto (fun n => ∫ x, e n x ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := a * P.real univ + b * 2 ^ p * ∫ x, S x ^ p ∂P with hK
    have hK0 : 0 ≤ K := by
      have : 0 ≤ ∫ x, S x ^ p ∂P :=
        integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
      have : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg zero_le_two _
      positivity
    set l := ε / (2 * (K + 1)) with hl
    have hl0 : 0 < l := by positivity
    have hlK : l * K < ε / 2 := by
      rw [hl, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    set C := b * l * 2 ^ p + (a + b) * l ^ (1 - p) with hC
    have hCI : Tendsto (fun n => C * ∫ x, Δ n x ^ p ∂P) atTop (𝓝 0) := by
      simpa using hLp.const_mul C
    filter_upwards [hTle, hCI.eventually (gt_mem_nhds (half_pos hε))] with n htn hn
    rw [Real.dist_eq, sub_zero]
    have hei : Integrable (e n) P :=
      (hGint l n).mono' (hem n) (Eventually.of_forall (heb n htn l hl0))
    calc |∫ x, e n x ∂P| ≤ ∫ x, G l n x ∂P := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hGint l n)
            (Eventually.of_forall (heb n htn l hl0))
      _ = l * K + C * ∫ x, Δ n x ^ p ∂P := by rw [hGeq, hK, hC]; ring
      _ < ε := by linarith
  have hsum := he0.add hdom
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hTle] with n htn
  have hsi' : Integrable (s n) P := hgint.mono' (hsm n) (Eventually.of_forall (hsb n htn))
  have hei : Integrable (e n) P :=
    (hGint 1 n).mono' (hem n) (Eventually.of_forall (heb n htn 1 one_pos))
  rw [← integral_add hei hsi', eq_div_iff (ht n), mul_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hedef, hsdef]
  field_simp [ht n]
  ring

/-- **Non-vacuity of `tendsto_diffQuot_comp_of_growth`** with an unbounded derivative:
`θ(u) = u²` on `ℝ` (`θ̇(u) = 2u`, growth `‖θ̇(u)‖ ≤ 2|u|^{p−1}` with `p = 2`), `P = N(0, 1)`,
`η₀ = id`, `h = 1`, `hₙ = 1 + tₙ` and `tₙ = 1/(n + 1)`:
`P((X + tₙhₙ)² − X²)/tₙ → P(2X) = 0`. -/
theorem tendsto_diffQuot_sq_gaussian :
    Tendsto (fun n : ℕ => (∫ x, ((x + (1 / ((n : ℝ) + 1)) • (1 + 1 / ((n : ℝ) + 1))) ^ 2 -
      x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) / (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ x, 2 * x ∂(ProbabilityTheory.gaussianReal 0 1))) := by
  set γ := ProbabilityTheory.gaussianReal 0 1 with hγ
  set Dθ : ℝ → ℝ →L[ℝ] ℝ := fun u => ContinuousLinearMap.toSpanSingleton ℝ (2 * u)
    with hDθ
  have hd : ∀ u : ℝ, HasFDerivAt (fun u : ℝ => u ^ 2) (Dθ u) u := fun u => by
    simpa [hDθ] using (hasDerivAt_pow 2 u).hasFDerivAt
  have hg : ∀ u : ℝ, ‖Dθ u‖ ≤ 0 + 2 * ‖u‖ ^ ((2 : ℝ) - 1) := by
    intro u
    rw [zero_add, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hDθ,
      ContinuousLinearMap.norm_toSpanSingleton, norm_mul, Real.norm_two]
  have h2 : ENNReal.ofReal 2 = ((2 : NNReal) : ℝ≥0∞) := by simp
  have hid : MemLp (fun x : ℝ => x) (ENNReal.ofReal 2) γ := by
    rw [h2]; exact ProbabilityTheory.memLp_id_gaussianReal 2
  have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLp : Tendsto (fun n : ℕ => ∫ x, ‖(fun _ : ℝ => 1 + 1 / ((n : ℝ) + 1)) x -
      (fun _ : ℝ => (1 : ℝ)) x‖ ^ (2 : ℝ) ∂γ) atTop (𝓝 0) := by
    have : (fun n : ℕ => ∫ x, ‖(fun _ : ℝ => 1 + 1 / ((n : ℝ) + 1)) x -
        (fun _ : ℝ => (1 : ℝ)) x‖ ^ (2 : ℝ) ∂γ) = fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (2 : ℝ) := by
      funext n
      simp only [add_sub_cancel_left, integral_const, probReal_univ, one_smul,
        Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
    rw [this]
    simpa using ht0.rpow_const (p := (2 : ℝ)) (Or.inr zero_le_two)
  have h := tendsto_diffQuot_comp_of_growth (P := γ) hd one_lt_two le_rfl zero_le_two hg hid
    (memLp_const (1 : ℝ)) (t := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity) ht0
    (hs := fun n _ => 1 + 1 / ((n : ℝ) + 1)) (fun n => memLp_const _) hLp
  simpa [hDθ, mul_comm] using h

end Growth

end RandomEmpirical

end EmpiricalProcess
