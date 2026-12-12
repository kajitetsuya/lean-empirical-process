/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKappaExpansion

/-!
# The Taylor step for the maximum score third-order expansion

Cattaneo, Jansson and Nagasawa (2020, Econometrica 88, 2203-2219), Supplemental Material:
Condition MS, p. 14; the coefficients `F₀^{(i,j)}`, p. 15; Lemma MS (ii) with `S_F ≥ 3`, p. 16;
proof of Lemma MS (ii), pp. 18-19.

The median-product theorem `msKappaTaylorThree_of_median_product` assumes third- and
second-order expansions of `G(v, ·)` and `f(v, ·)` with measurable coefficients. Here these
expansions are derived from smoothness: if every `G(v, ·)` is `C³` and every `f(v, ·)` is `C²`,
with all derivatives up to those orders bounded by `B`, then Taylor's theorem with the
Lagrange remainder gives the global bounds, Taylor's theorem with the Peano remainder gives
the little-o bounds, and the coefficients are the derivatives at `t₀(v) = -⟪v, θ₀⟫`, which are
measurable in `v` because a jointly measurable family of everywhere differentiable functions
has a jointly measurable derivative (a pointwise limit of difference quotients).

## Main declarations

* `abs_sub_taylorTwo_le`, `abs_sub_taylorThree_le`: global Lagrange-type bounds `B w²` and
  `B |w|³` for second- and third-order expansions of a `C²` or `C³` real function whose top
  derivative is bounded by `B`.
* `taylorTwo_isLittleO`, `taylorThree_isLittleO`: the remainders are `o(w²)` and `o(w³)`.
* `measurable_uncurry_deriv`, `measurable_uncurry_iteratedDeriv`: joint measurability of
  derivatives of a jointly measurable family of smooth functions.
* `msKappaTaylorThree_of_contDiff`: `MsKappaTaylorThree` for `κ = G f` from smoothness and the
  median condition `G(v, t₀(v)) = 0`, with the Leibniz coefficients built from the derivatives.

## Scope

The hypotheses ask for smoothness and the derivative bounds for every `v` (not only for
`Q`-almost every `v`); this is what makes the derivative coefficients measurable without
further assumptions. The median condition is required only `Q`-almost everywhere. That
Condition MS of the paper yields this smoothness for its `G` and `f` is not formalized.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Asymptotics
open scoped RealInnerProductSpace

section Scalar

private theorem taylorWithinEval_eq_sum {f : ℝ → ℝ} {n : ℕ} {s : Set ℝ} {x0 x : ℝ}
    (h : ∀ k ≤ n, iteratedDerivWithin k f s x0 = iteratedDeriv k f x0) :
    taylorWithinEval f n s x0 x =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x0) ^ k) * iteratedDeriv k f x0 := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_eq_mul, h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

private theorem taylorWithinEval_uIcc_eq {f : ℝ → ℝ} {n : ℕ} {x0 x : ℝ} (hx : x0 ≠ x)
    (hf : ContDiff ℝ n f) :
    taylorWithinEval f n (uIcc x0 x) x0 x =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x0) ^ k) * iteratedDeriv k f x0 :=
  taylorWithinEval_eq_sum fun k hk =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      ((hf.of_le (by exact_mod_cast hk)).contDiffAt) left_mem_uIcc

private theorem taylorWithinEval_univ_eq {f : ℝ → ℝ} {n : ℕ} {x0 x : ℝ} :
    taylorWithinEval f n univ x0 x =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - x0) ^ k) * iteratedDeriv k f x0 :=
  taylorWithinEval_eq_sum fun k _ => by rw [iteratedDerivWithin_univ]

/-- **Second-order expansion, global bound**: if `f` is `C²` and `|f''| ≤ B` everywhere, the
second-order Taylor remainder at `t₀` is at most `B w²` (Lagrange form of the remainder). -/
theorem abs_sub_taylorTwo_le {f : ℝ → ℝ} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hB : ∀ t, |iteratedDeriv 2 f t| ≤ B) (t0 w : ℝ) :
    |f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2)|
      ≤ B * w ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hx : t0 ≠ t0 + w := fun h => hw (by linarith)
  obtain ⟨x', -, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx
    hf.contDiffOn
  rw [taylorWithinEval_uIcc_eq hx (hf.of_le (by norm_num))] at hx'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    inv_one, pow_zero, one_mul, iteratedDeriv_zero, zero_add, pow_one, add_sub_cancel_left,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, mul_one] at hx'
  have e : f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2) =
      (iteratedDeriv 2 f x' - iteratedDeriv 2 f t0) * w ^ 2 / 2 := by
    linear_combination hx'
  rw [e, abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg w)]
  have h1 : |iteratedDeriv 2 f x' - iteratedDeriv 2 f t0| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB x', hB t0])
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
  linarith

/-- **Third-order expansion, global bound**: if `f` is `C³` and `|f'''| ≤ B` everywhere, the
third-order Taylor remainder at `t₀` is at most `B |w|³` (Lagrange form of the remainder). -/
theorem abs_sub_taylorThree_le {f : ℝ → ℝ} {B : ℝ} (hf : ContDiff ℝ 3 f)
    (hB : ∀ t, |iteratedDeriv 3 f t| ≤ B) (t0 w : ℝ) :
    |f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2 +
      iteratedDeriv 3 f t0 * w ^ 3 / 6)| ≤ B * |w| ^ 3 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hx : t0 ≠ t0 + w := fun h => hw (by linarith)
  obtain ⟨x', -, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx
    hf.contDiffOn
  rw [taylorWithinEval_uIcc_eq hx (hf.of_le (by norm_num))] at hx'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    inv_one, pow_zero, one_mul, iteratedDeriv_zero, zero_add, pow_one, add_sub_cancel_left,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, mul_one] at hx'
  have e : f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2 +
      iteratedDeriv 3 f t0 * w ^ 3 / 6) =
      (iteratedDeriv 3 f x' - iteratedDeriv 3 f t0) * w ^ 3 / 6 := by
    linear_combination hx'
  rw [e, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h1 : |iteratedDeriv 3 f x' - iteratedDeriv 3 f t0| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB x', hB t0])
  have := mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg w) 3)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  nlinarith [pow_nonneg (abs_nonneg w) 3]

/-- **Second-order expansion, little-o**: for a `C²` function the second-order Taylor
remainder at `t₀` is `o(w²)` as `w → 0` (Peano form of the remainder). -/
theorem taylorTwo_isLittleO {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t0 : ℝ) :
    (fun w => f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2))
      =o[𝓝 0] fun w => w ^ 2 := by
  have h := (taylor_isLittleO_univ (x₀ := t0) hf).comp_tendsto
    (show Tendsto (fun w : ℝ => t0 + w) (𝓝 0) (𝓝 t0) by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add t0)
  refine h.congr (fun w => ?_) (fun w => by simp)
  simp only [Function.comp_apply, taylorWithinEval_univ_eq, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul,
    iteratedDeriv_zero, zero_add, pow_one, add_sub_cancel_left, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.cast_ofNat, mul_one]
  ring

/-- **Third-order expansion, little-o**: for a `C³` function the third-order Taylor
remainder at `t₀` is `o(w³)` as `w → 0` (Peano form of the remainder). -/
theorem taylorThree_isLittleO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (t0 : ℝ) :
    (fun w => f (t0 + w) - (f t0 + iteratedDeriv 1 f t0 * w + iteratedDeriv 2 f t0 * w ^ 2 / 2 +
      iteratedDeriv 3 f t0 * w ^ 3 / 6)) =o[𝓝 0] fun w => w ^ 3 := by
  have h := (taylor_isLittleO_univ (x₀ := t0) hf).comp_tendsto
    (show Tendsto (fun w : ℝ => t0 + w) (𝓝 0) (𝓝 t0) by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add t0)
  refine h.congr (fun w => ?_) (fun w => by simp)
  simp only [Function.comp_apply, taylorWithinEval_univ_eq, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul,
    iteratedDeriv_zero, zero_add, pow_one, add_sub_cancel_left, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.cast_ofNat, mul_one]
  ring

end Scalar

section Measurability

variable {E : Type*} [MeasurableSpace E]

/-- **Measurable derivatives**: if `(v, t) ↦ h v t` is jointly measurable and every `h v` is
differentiable, then `(v, t) ↦ (h v)'(t)` is jointly measurable, as the pointwise limit of the
difference quotients `(n + 1) (h v (t + 1/(n + 1)) - h v t)`. -/
theorem measurable_uncurry_deriv {h : E → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (hd : ∀ v, Differentiable ℝ (h v)) :
    Measurable (Function.uncurry fun v => deriv (h v)) := by
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : E × ℝ) =>
    (1 / ((n : ℝ) + 1))⁻¹ * (h p.1 (p.2 + 1 / ((n : ℝ) + 1)) - h p.1 p.2)) (fun n => ?_) ?_
  · exact ((hm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hm).const_mul _
  · rw [tendsto_pi_nhds]
    intro p
    exact ((hd p.1 p.2).hasDerivAt.tendsto_slope_zero_right).comp hseq

/-- **Measurable iterated derivatives**: if `(v, t) ↦ h v t` is jointly measurable and every
`h v` is `C^N`, then `(v, t) ↦ (h v)^{(k)}(t)` is jointly measurable for every `k ≤ N`. -/
theorem measurable_uncurry_iteratedDeriv {h : E → ℝ → ℝ} {N : ℕ}
    (hm : Measurable (Function.uncurry h)) (hd : ∀ v, ContDiff ℝ N (h v)) :
    ∀ k ≤ N, Measurable (Function.uncurry fun v => iteratedDeriv k (h v))
  | 0, _ => by simpa only [iteratedDeriv_zero] using hm
  | k + 1, hk => by
    simp only [iteratedDeriv_succ]
    exact measurable_uncurry_deriv (measurable_uncurry_iteratedDeriv hm hd k (by omega))
      fun v => (hd v).differentiable_iteratedDeriv k (by exact_mod_cast hk)

end Measurability

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private theorem measurable_iteratedDeriv_at {h : E → ℝ → ℝ} {N : ℕ} (θ0 : E)
    (hm : Measurable (Function.uncurry h)) (hd : ∀ v, ContDiff ℝ N (h v)) {k : ℕ}
    (hk : k ≤ N) : Measurable fun v => iteratedDeriv k (h v) (-⟪v, θ0⟫) :=
  (measurable_uncurry_iteratedDeriv hm hd k hk).comp
    (measurable_id.prodMk (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).measurable.neg)

/-- **The third-order expansion from smoothness**: if `κ(v, t) = G(v, t) f(v, t)` with `G` and
`f` jointly measurable, every `G(v, ·)` of class `C³` and every `f(v, ·)` of class `C²`, all
derivatives of `G(v, ·)` up to order three and of `f(v, ·)` up to order two bounded by `B`,
and `G(v, t₀(v)) = 0` at `t₀(v) = -⟪v, θ₀⟫` for `Q`-almost every `v` (the median condition),
then `MsKappaTaylorThree` holds with the Leibniz coefficients built from the derivatives at
`t₀(v)`, `a₁ = G'f`, `a₂ = 2G'f' + G''f`, `a₃ = 3G'f'' + 3G''f' + G'''f`, the bound `7B²`
and the modulus `msKappaModulus`. Supplemental Material of Cattaneo, Jansson and Nagasawa
(2020): Condition MS, p. 14; Lemma MS (ii) with `S_F ≥ 3`, p. 16; proof of Lemma MS (ii),
pp. 18-19. -/
theorem msKappaTaylorThree_of_contDiff {Q : Measure E} {G f : E → ℝ → ℝ} {θ0 : E} {B : ℝ}
    (hGm : Measurable (Function.uncurry G)) (hfm : Measurable (Function.uncurry f))
    (hGd : ∀ v, ContDiff ℝ 3 (G v)) (hfd : ∀ v, ContDiff ℝ 2 (f v))
    (hGb : ∀ k ≤ 3, ∀ v t, |iteratedDeriv k (G v) t| ≤ B)
    (hfb : ∀ k ≤ 2, ∀ v t, |iteratedDeriv k (f v) t| ≤ B)
    (hG0 : ∀ᵐ v ∂Q, G v (-⟪v, θ0⟫) = 0) :
    MsKappaTaylorThree Q (fun v t => G v t * f v t) θ0
      (fun v => iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫))
      (fun v => 2 * iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * iteratedDeriv 1 (f v) (-⟪v, θ0⟫) +
        iteratedDeriv 2 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫))
      (fun v => 3 * iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * iteratedDeriv 2 (f v) (-⟪v, θ0⟫) +
        3 * iteratedDeriv 2 (G v) (-⟪v, θ0⟫) * iteratedDeriv 1 (f v) (-⟪v, θ0⟫) +
        iteratedDeriv 3 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫))
      (msKappaModulus (fun v t => G v t * f v t) θ0
        (fun v => iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫))
        (fun v => 2 * iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * iteratedDeriv 1 (f v) (-⟪v, θ0⟫) +
          iteratedDeriv 2 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫))
        (fun v => 3 * iteratedDeriv 1 (G v) (-⟪v, θ0⟫) * iteratedDeriv 2 (f v) (-⟪v, θ0⟫) +
          3 * iteratedDeriv 2 (G v) (-⟪v, θ0⟫) * iteratedDeriv 1 (f v) (-⟪v, θ0⟫) +
          iteratedDeriv 3 (G v) (-⟪v, θ0⟫) * f v (-⟪v, θ0⟫)) (7 * B ^ 2))
      (7 * B ^ 2) := by
  have h0 : ∀ (h : ℝ → ℝ) (t : ℝ), iteratedDeriv 0 h t = h t := fun h t => by simp
  have hf0m : Measurable fun v => f v (-⟪v, θ0⟫) := by
    simpa only [h0] using measurable_iteratedDeriv_at θ0 hfm hfd (k := 0) (by norm_num)
  refine msKappaTaylorThree_of_median_product hGm hfm
    (measurable_iteratedDeriv_at θ0 hGm hGd (by norm_num))
    (measurable_iteratedDeriv_at θ0 hGm hGd (by norm_num))
    (measurable_iteratedDeriv_at θ0 hGm hGd (by norm_num)) hf0m
    (measurable_iteratedDeriv_at θ0 hfm hfd (by norm_num))
    (measurable_iteratedDeriv_at θ0 hfm hfd (by norm_num))
    (fun v t => by simpa only [h0] using hGb 0 (by norm_num) v t)
    (fun v t => by simpa only [h0] using hfb 0 (by norm_num) v t)
    (fun v => hGb 1 (by norm_num) v _) (fun v => hGb 2 (by norm_num) v _)
    (fun v => hGb 3 (by norm_num) v _)
    (fun v => by simpa only [h0] using hfb 0 (by norm_num) v _)
    (fun v => hfb 1 (by norm_num) v _) (fun v => hfb 2 (by norm_num) v _)
    (Eventually.of_forall fun v => ⟨(hGd v).continuous, (hfd v).continuous⟩) ?_ ?_
    (Eventually.of_forall fun v w => abs_sub_taylorTwo_le (hfd v) (hfb 2 le_rfl v) _ w)
    (Eventually.of_forall fun v => taylorTwo_isLittleO (hfd v) _)
  · filter_upwards [hG0] with v hv w
    have := abs_sub_taylorThree_le (hGd v) (hGb 3 le_rfl v) (-⟪v, θ0⟫) w
    rwa [hv, zero_add] at this
  · filter_upwards [hG0] with v hv
    have := taylorThree_isLittleO (hGd v) (-⟪v, θ0⟫)
    simpa only [hv, zero_add] using this

end Smooth

end CubeRoot

end EmpiricalProcess
