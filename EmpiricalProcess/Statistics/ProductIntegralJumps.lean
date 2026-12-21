/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralFormula
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The product integral with countably many jumps (van der Vaart and Wellner (2023), §3.10.5.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", p. 538: for `A ∈ D(0, b]` (of bounded variation, as needed
for the jump sum to converge), with
`ΔA(s) = A(s) − A(s−)` and `A^c(t) = A(t) − Σ_{0<s≤t} ΔA(s)`, the product integral is
`φ(A)(t) = ∏_{0<s≤t} (1 + ΔA(s)) exp(A^c(t))`. In the library `φ(A) = prodInt A` is the unique
bounded regulated solution of the Volterra equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)`
(`Statistics/ProductIntegral.lean`, Problem 3.10.5), and the formula is known for a continuous
part plus finitely many jumps (`prodInt_eq_exp_mul_prod`, `Statistics/ProductIntegralFormula.lean`).
This file proves the jump/continuous decomposition of an arbitrary function of bounded variation
on `ℝ` and the formula with countably many jumps.

## Main declarations

* **Pure-jump functions** `jumpSum d t = Σ_{s ≤ t} d(s)` (an unordered sum) for `d` with
  `Σ_s |d(s)| < ∞`: of bounded variation with `∫ |dJ| ≤ 2 Σ_s |d(s)|` (`eVariationOn_jumpSum_le`),
  right-continuous (`continuousWithinAt_jumpSum`), with left limits `J(x−) = J(x) − d(x)`
  (`leftLim_jumpSum`, by dominated convergence for sums), and uniformly approximated by the finite
  sums (`abs_jumpSum_sub_sum_le`: the error is at most `Σ_s |d(s)| − Σ_{s ∈ F} |d(s)|`).
* **The decomposition** of `A : ℝ → ℝ` of bounded variation: `jumpSize A s = A(s+) − A(s−)`,
  `jumpPart A = jumpSum (jumpSize A)`, `contPart A t = A(t+) − jumpPart A t`.
  `vectorMeasure_singleton_eq_jumpSize` (`ΔA(s)` is the Stieltjes mass of `{s}`);
  `sum_abs_jumpSize_le`, `summable_abs_jumpSize`, `tsum_abs_jumpSize_le` (`Σ_s |ΔA(s)| ≤ ∫ |dA|`);
  `countable_jumpSize_ne_zero` (the jump set is countable); `boundedVariationOn_jumpPart`,
  `eVariationOn_jumpPart_le`, `continuousWithinAt_jumpPart` (the jump part is of bounded variation
  and right-continuous), `leftLim_jumpPart` (it has the jumps of `A`);
  `boundedVariationOn_contPart` and `continuous_contPart` (the continuous part is continuous and of
  bounded variation); for right-continuous `A`, `jumpSize_eq_sub_leftLim` and
  `contPart_eq_sub_jumpPart` (`A = A^c + A^d`, the book's decomposition). **Uniqueness**:
  `jumpSize_add_jumpSum`, `contPart_add_jumpSum` (if `A = C + Σ_{s ≤ ·} d(s)` with `C`
  continuous and `Σ_s |d(s)| < ∞`, then `ΔA = d` and `A^c = C`).
* **The product-integral formula** (p. 538) for every `A` of bounded variation:
  `hasProd_prodInt`: the infinite product `∏_{s ≤ t} (1 + ΔA(s))` (over all `s ∈ ℝ`, factor `1`
  for `s > t`, converging along the finite sets in Mathlib's sense of `HasProd`) equals
  `φ(A)(t) / exp(A^c(t) − A^c(−∞))`; `prodInt_eq_exp_mul_tprod`:
  `φ(A)(t) = exp(A^c(t) − A^c(−∞)) ∏'_{s ≤ t} (1 + ΔA(s))`; `multipliable_one_add_jumpSize`;
  `prodInt_eq_exp_mul_tprod_of_rightCts` (right-continuous `A`, with `ΔA(s) = A(s) − A(s−)` and
  `A^c = A − A^d`); `prodInt_eq_exp_mul_tprod_of_add_jumpSum` (a given decomposition
  `A = C + Σ_{s ≤ ·} d(s)`, `C` continuous and of bounded variation:
  `φ(A)(t) = exp(C(t) − C(−∞)) ∏'_{s ≤ t} (1 + d(s))`, the countable analogue of
  `prodInt_eq_exp_mul_prod`); `prodInt_eq_tprod_of_jumpSum` (pure-jump `A = c + Σ_{s ≤ ·} d(s)`).
* `prodInt_eq_of_rightLim_eq`: `φ(A)` depends only on `A(·+)`.
* Non-vacuity: jumps of size `2^{-n}` at the points `2^{-n}`, a pure-jump integrator with
  infinitely many jumps, its product-integral formula, and its vanishing continuous part; the
  same jumps plus the continuous part `max(0, min(t, 1))`.

## Proof

Write `A_F = A^c + Σ_{s ∈ F, s ≤ ·} ΔA(s)` for a finite set `F`. The finite formula gives
`φ(A_F)(t) = exp(A^c(t) − A^c(−∞)) ∏_{s ∈ F, s ≤ t} (1 + ΔA(s))`. The `A_F` have total variation
bounded uniformly in `F` and converge uniformly to the right-continuous version `A(·+)` of `A`
(`abs_jumpSum_sub_sum_le`), whose product integral is `φ(A)`. The uniform Lipschitz continuity of
`φ` on `BV_M` (`exists_norm_prodInt_sub_le`, `Statistics/ProductIntegralMap.lean`) gives
`φ(A_F)(t) → φ(A)(t)` along the finite sets, which is the convergence of the infinite product.
Jumps of size `−1` need no special treatment: a zero factor makes the finite products eventually
`0`, and the formula then says `φ(A)(t) = 0`.

## Deviations and generality

* Functions live on `ℝ` and the product runs over `s ∈ (−∞, t]` (the book: `A ∈ D(0, b]` and
  `0 < s ≤ t`). The continuous part is normalized by its limit `A^c(−∞)`; the book's formula
  presumes `A(0) = 0`.
* No right-continuity is assumed: the jump is `ΔA(s) = A(s+) − A(s−)` and the continuous part is
  built from `A(·+)`, matching the Stieltjes measure used by `prodInt` (which sees only `A(·+)`).
  For right-continuous `A` these are the book's `A(s) − A(s−)` and `A − Σ ΔA`.
* The infinite product is Mathlib's unconditional product (`HasProd`, `tprod`) over `ℝ`, with
  factors `1` outside `(−∞, t]` and off the jump set. Absolute summability of the jumps is proved,
  but no logarithms are taken, so factors `1 + ΔA(s) ≤ 0` are allowed.

## Not formalized

* The product-limit representation `φ(A)(t) = lim ∏_i (1 + A(t_i) − A(t_{i−1}))` over partitions
  with mesh tending to zero (p. 538).
* The formula for the two-parameter product integral `φ(A)(s, t]` (`prodIntFrom` in
  `Statistics/ProductIntegralTwoParam.lean`) in terms of the jumps and the continuous part of `A`
  on `(s, t]`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function

section JumpSum

/-- **The pure-jump function** with jump sizes `d : ℝ → ℝ`: `t ↦ Σ_{s ≤ t} d(s)` (an unordered
sum, meaningful when `Σ_s |d(s)| < ∞`). -/
noncomputable def jumpSum (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' s, (Iic t).indicator d s

variable {d : ℝ → ℝ}

private theorem abs_indicator_le_abs (E : Set ℝ) (d : ℝ → ℝ) (s : ℝ) :
    |E.indicator d s| ≤ |d s| := by
  by_cases h : s ∈ E <;> simp [h]

private theorem summable_of_abs_le (hd : Summable fun s => |d s|) {g : ℝ → ℝ}
    (h : ∀ s, |g s| ≤ |d s|) : Summable g :=
  hd.of_norm_bounded fun s => by rw [Real.norm_eq_abs]; exact h s

private theorem abs_tsum_le_of_abs_le {b : ℝ → ℝ} (hb : Summable b) {g : ℝ → ℝ}
    (h : ∀ s, |g s| ≤ b s) : |∑' s, g s| ≤ ∑' s, b s := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hb.hasSum fun s => by rw [Real.norm_eq_abs]; exact h s

/-- The sum outside a finite set: `Σ_{s ∉ F} φ(s) = Σ_s φ(s) − Σ_{s ∈ F} φ(s)`. -/
private theorem tsum_indicator_compl_finset {φ : ℝ → ℝ} (hφ : Summable φ) (F : Finset ℝ) :
    ∑' s, (↑F : Set ℝ)ᶜ.indicator φ s = ∑' s, φ s - ∑ s ∈ F, φ s := by
  have h1 : ∑' s, (↑F : Set ℝ).indicator φ s = ∑ s ∈ F, φ s := by
    rw [tsum_eq_sum (s := F) fun b hb => indicator_of_notMem (by simpa using hb) _]
    exact Finset.sum_congr rfl fun s hs => indicator_of_mem (by simpa using hs) _
  have h2 := (hφ.indicator (↑F : Set ℝ)).tsum_add (hφ.indicator (↑F : Set ℝ)ᶜ)
  simp only [← Pi.add_apply (f := (↑F : Set ℝ).indicator φ), indicator_self_add_compl] at h2
  linarith

theorem abs_jumpSum_le (hd : Summable fun s => |d s|) (t : ℝ) :
    |jumpSum d t| ≤ ∑' s, |d s| :=
  abs_tsum_le_of_abs_le hd (abs_indicator_le_abs _ d)

/-- **Finite approximation of the pure-jump function**, uniformly in `t`:
`|Σ_{s ≤ t} d(s) − Σ_{s ∈ F, s ≤ t} d(s)| ≤ Σ_s |d(s)| − Σ_{s ∈ F} |d(s)|`. -/
theorem abs_jumpSum_sub_sum_le (hd : Summable fun s => |d s|) (F : Finset ℝ) (t : ℝ) :
    |jumpSum d t - ∑ s ∈ F with s ≤ t, d s| ≤ ∑' s, |d s| - ∑ s ∈ F, |d s| := by
  have hgs : Summable ((Iic t).indicator d) := summable_of_abs_le hd (abs_indicator_le_abs _ d)
  have e : ∑ s ∈ F with s ≤ t, d s = ∑ s ∈ F, (Iic t).indicator d s := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : s ≤ t <;> simp [h]
  have h1 := tsum_indicator_compl_finset hgs F
  have h2 := tsum_indicator_compl_finset hd F
  have h3 : |∑' s, (↑F : Set ℝ)ᶜ.indicator ((Iic t).indicator d) s| ≤
      ∑' s, (↑F : Set ℝ)ᶜ.indicator (fun s => |d s|) s := by
    refine abs_tsum_le_of_abs_le (hd.indicator _) fun s => ?_
    by_cases h : s ∈ (↑F : Set ℝ)ᶜ
    · rw [indicator_of_mem h, indicator_of_mem h]; exact abs_indicator_le_abs _ d s
    · rw [indicator_of_notMem h, indicator_of_notMem h, abs_zero]
  rw [e, jumpSum]
  rw [h1] at h3
  rw [h2] at h3
  exact h3

/-- The tail `Σ_s |d(s)| − Σ_{s ∈ F} |d(s)|` tends to `0` along the finite sets. -/
theorem tendsto_tsum_sub_sum (hd : Summable fun s => |d s|) :
    Tendsto (fun F : Finset ℝ => ∑' s, |d s| - ∑ s ∈ F, |d s|) atTop (𝓝 0) := by
  have h : Tendsto (fun F : Finset ℝ => ∑ s ∈ F, |d s|) atTop (𝓝 (∑' s, |d s|)) := hd.hasSum
  have := (tendsto_const_nhds (x := ∑' s, |d s|)).sub h
  rwa [sub_self] at this

/-- A pure-jump function with finitely many jumps is a `jumpSum`. -/
theorem jumpSum_indicator_finset (F : Finset ℝ) (d : ℝ → ℝ) (t : ℝ) :
    jumpSum ((↑F : Set ℝ).indicator d) t = ∑ s ∈ F with s ≤ t, d s := by
  rw [jumpSum, tsum_eq_sum (s := F) fun b hb => by
    simp [indicator_of_notMem (show b ∉ (↑F : Set ℝ) by simpa using hb)], Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h : s ≤ t
  · simp [h, indicator_of_mem (show s ∈ (↑F : Set ℝ) by simpa using hs)]
  · simp [h]

theorem jumpSum_sub {e : ℝ → ℝ} (hd : Summable fun s => |d s|) (he : Summable fun s => |e s|)
    (t : ℝ) : jumpSum (d - e) t = jumpSum d t - jumpSum e t := by
  rw [jumpSum, jumpSum, jumpSum, ← (summable_of_abs_le hd (abs_indicator_le_abs _ d)).tsum_sub
    (summable_of_abs_le he (abs_indicator_le_abs _ e))]
  exact tsum_congr fun s => by by_cases h : s ∈ Iic t <;> simp [h]

/-- With nonnegative jumps, the pure-jump function is nondecreasing. -/
theorem monotone_jumpSum (hd : Summable fun s => |d s|) (h0 : 0 ≤ d) : Monotone (jumpSum d) :=
  fun _ _ hxy => (summable_of_abs_le hd (abs_indicator_le_abs _ d)).tsum_le_tsum
    (fun s => indicator_le_indicator_of_subset (Iic_subset_Iic.2 hxy) h0 s)
    (summable_of_abs_le hd (abs_indicator_le_abs _ d))

/-- **The pure-jump function is of bounded variation**: `∫ |dJ| ≤ 2 Σ_s |d(s)|` (it is the
difference of the nondecreasing functions built from the positive and the negative jumps). -/
theorem eVariationOn_jumpSum_le (hd : Summable fun s => |d s|) :
    eVariationOn (jumpSum d) univ ≤ ENNReal.ofReal (2 * ∑' s, |d s|) := by
  set p : ℝ → ℝ := fun s => max (d s) 0 with hp
  set n : ℝ → ℝ := fun s => max (-d s) 0 with hn
  have hpa : ∀ s, |p s| ≤ |d s| := fun s => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hna : ∀ s, |n s| ≤ |d s| := fun s => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hps : Summable fun s => |p s| := summable_of_abs_le hd fun s => by
    rw [abs_abs]; exact hpa s
  have hns : Summable fun s => |n s| := summable_of_abs_le hd fun s => by
    rw [abs_abs]; exact hna s
  have hdpn : d = p - n := funext fun s => (max_zero_sub_max_neg_zero_eq_self (d s)).symm
  have hJ : jumpSum d = jumpSum p + -jumpSum n := funext fun t => by
    rw [hdpn, jumpSum_sub hps hns]; simp [sub_eq_add_neg]
  set T := ∑' s, |d s|
  have hbound : ∀ {q : ℝ → ℝ}, Summable (fun s => |q s|) → 0 ≤ q → (∀ s, |q s| ≤ |d s|) →
      eVariationOn (jumpSum q) univ ≤ ENNReal.ofReal T := fun {q} hq hq0 hqd => by
    have h := eVariationOn_univ_le_of_monotone (monotone_jumpSum hq hq0) (c := 0) (d := T)
      (fun t => tsum_nonneg fun s => indicator_nonneg (fun s _ => hq0 s) s)
      (fun t => (le_abs_self _).trans ((abs_jumpSum_le hq t).trans
        (hq.tsum_le_tsum hqd hd)))
    simpa using h
  rw [hJ]
  refine (eVariationOn_add_le _ _ _).trans ?_
  rw [eVariationOn_neg]
  have hT : 0 ≤ T := tsum_nonneg fun s => abs_nonneg _
  calc eVariationOn (jumpSum p) univ + eVariationOn (jumpSum n) univ
      ≤ ENNReal.ofReal T + ENNReal.ofReal T :=
        add_le_add (hbound hps (fun s => le_max_right _ _) hpa)
          (hbound hns (fun s => le_max_right _ _) hna)
    _ = ENNReal.ofReal (2 * T) := by rw [← ENNReal.ofReal_add hT hT]; ring_nf

theorem boundedVariationOn_jumpSum (hd : Summable fun s => |d s|) :
    BoundedVariationOn (jumpSum d) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_jumpSum_le hd)

/-- **The pure-jump function is right-continuous.** -/
theorem continuousWithinAt_jumpSum (hd : Summable fun s => |d s|) (x : ℝ) :
    ContinuousWithinAt (jumpSum d) (Ici x) x := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun s => |d s|) hd (fun s => ?_)
    (Eventually.of_forall fun y s => by rw [Real.norm_eq_abs]; exact abs_indicator_le_abs _ d s)
  by_cases hs : s ≤ x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x ≤ y)
    rw [indicator_of_mem (show s ∈ Iic x from hs),
      indicator_of_mem (show s ∈ Iic y from hs.trans hy)]
  · have hxs : x < s := not_le.1 hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsGE hxs] with y hy
    rw [indicator_of_notMem (show s ∉ Iic x from hs),
      indicator_of_notMem (show s ∉ Iic y from not_le.2 hy.2)]

/-- **The left limits of the pure-jump function**: `J(t) → Σ_{s < x} d(s)` as `t ↑ x`. -/
theorem tendsto_jumpSum_nhdsLT (hd : Summable fun s => |d s|) (x : ℝ) :
    Tendsto (jumpSum d) (𝓝[<] x) (𝓝 (∑' s, (Iio x).indicator d s)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun s => |d s|) hd (fun s => ?_)
    (Eventually.of_forall fun y s => by rw [Real.norm_eq_abs]; exact abs_indicator_le_abs _ d s)
  by_cases hs : s < x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with y hy
    rw [indicator_of_mem (show s ∈ Iio x from hs),
      indicator_of_mem (show s ∈ Iic y from hy.1.le)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    rw [indicator_of_notMem (show s ∉ Iio x from hs),
      indicator_of_notMem (show s ∉ Iic y from fun h => hs (lt_of_le_of_lt h hy))]

/-- `Σ_{s ≤ x} d(s) − Σ_{s < x} d(s) = d(x)`. -/
theorem jumpSum_sub_tsum_Iio (hd : Summable fun s => |d s|) (x : ℝ) :
    jumpSum d x - ∑' s, (Iio x).indicator d s = d x := by
  rw [jumpSum, ← (summable_of_abs_le hd (abs_indicator_le_abs _ d)).tsum_sub
    (summable_of_abs_le hd (abs_indicator_le_abs _ d))]
  rw [← tsum_ite_eq x d]
  refine tsum_congr fun s => ?_
  rcases lt_trichotomy s x with h | rfl | h
  · simp [indicator_of_mem (show s ∈ Iic x from h.le), indicator_of_mem (show s ∈ Iio x from h),
      h.ne]
  · simp
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

theorem rightLim_jumpSum (hd : Summable fun s => |d s|) (x : ℝ) :
    rightLim (jumpSum d) x = jumpSum d x :=
  (continuousWithinAt_jumpSum hd x).rightLim_eq

theorem leftLim_jumpSum (hd : Summable fun s => |d s|) (x : ℝ) :
    leftLim (jumpSum d) x = jumpSum d x - d x := by
  rw [leftLim_eq_of_tendsto (tendsto_jumpSum_nhdsLT hd x)]
  linarith [jumpSum_sub_tsum_Iio hd x]

end JumpSum

section Decomposition

/-- **The jump** `ΔA(s) = A(s+) − A(s−)` of a function `A : ℝ → ℝ`, through Mathlib's
`rightLim`/`leftLim`; it is the jump at every point where both one-sided limits exist (every
point, for `A` regulated, in particular of bounded variation). For right-continuous `A` it is
`A(s) − A(s−)` (`jumpSize_eq_sub_leftLim`). Its nonzero set lies in the set of discontinuities,
whose countability is Mathlib's `BoundedVariationOn.countable_not_continuousAt`;
`countable_jumpSize_ne_zero` proves it here from the summability of the jumps. -/
noncomputable def jumpSize (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  rightLim f s - leftLim f s

/-- **The jump part** `A^d(t) = Σ_{s ≤ t} ΔA(s)` of a function `A : ℝ → ℝ`. -/
noncomputable def jumpPart (f : ℝ → ℝ) : ℝ → ℝ :=
  jumpSum (jumpSize f)

/-- **The continuous part** `A^c(t) = A(t+) − Σ_{s ≤ t} ΔA(s)` of a function `A : ℝ → ℝ` (for
right-continuous `A`, `A(t) − Σ_{s ≤ t} ΔA(s)`: `contPart_eq_sub_jumpPart`). -/
noncomputable def contPart (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  rightLim f t - jumpPart f t

variable {f : ℝ → ℝ}

/-- The jump is the Stieltjes mass of the singleton: `dA({s}) = ΔA(s)`. -/
theorem vectorMeasure_singleton_eq_jumpSize (hf : BoundedVariationOn f univ) (s : ℝ) :
    hf.vectorMeasure {s} = jumpSize f s :=
  hf.vectorMeasure_singleton

/-- **The jumps are dominated by the total variation**: `Σ_{s ∈ F} |ΔA(s)| ≤ ∫ |dA|` for every
finite set `F`. -/
theorem sum_abs_jumpSize_le (hf : BoundedVariationOn f univ) (F : Finset ℝ) :
    ∑ s ∈ F, |jumpSize f s| ≤ (eVariationOn f univ).toReal := by
  have := isFiniteMeasure_variation hf
  calc ∑ s ∈ F, |jumpSize f s| ≤ ∑ s ∈ F, hf.vectorMeasure.variation.real {s} := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← vectorMeasure_singleton_eq_jumpSize hf, ← Real.norm_eq_abs]
        exact VectorMeasure.norm_measure_le_variation
    _ = hf.vectorMeasure.variation.real (↑F : Set ℝ) := sum_measureReal_singleton F
    _ ≤ _ := measureReal_variation_le hf _

/-- **The jumps are absolutely summable.** -/
theorem summable_abs_jumpSize (hf : BoundedVariationOn f univ) :
    Summable fun s => |jumpSize f s| :=
  summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_jumpSize_le hf)

/-- `Σ_s |ΔA(s)| ≤ ∫ |dA|`. -/
theorem tsum_abs_jumpSize_le (hf : BoundedVariationOn f univ) :
    ∑' s, |jumpSize f s| ≤ (eVariationOn f univ).toReal :=
  Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (sum_abs_jumpSize_le hf)

/-- **The jump set is countable.** -/
theorem countable_jumpSize_ne_zero (hf : BoundedVariationOn f univ) :
    {s | jumpSize f s ≠ 0}.Countable :=
  (summable_abs_jumpSize hf).of_abs.countable_support

/-- **The jump part is of bounded variation**, with `∫ |dA^d| ≤ 2 ∫ |dA|`. -/
theorem eVariationOn_jumpPart_le (hf : BoundedVariationOn f univ) :
    eVariationOn (jumpPart f) univ ≤ ENNReal.ofReal (2 * (eVariationOn f univ).toReal) :=
  (eVariationOn_jumpSum_le (summable_abs_jumpSize hf)).trans
    (ENNReal.ofReal_le_ofReal (by linarith [tsum_abs_jumpSize_le hf]))

theorem boundedVariationOn_jumpPart (hf : BoundedVariationOn f univ) :
    BoundedVariationOn (jumpPart f) univ :=
  boundedVariationOn_jumpSum (summable_abs_jumpSize hf)

/-- **The jump part is right-continuous.** -/
theorem continuousWithinAt_jumpPart (hf : BoundedVariationOn f univ) (x : ℝ) :
    ContinuousWithinAt (jumpPart f) (Ici x) x :=
  continuousWithinAt_jumpSum (summable_abs_jumpSize hf) x

/-- The jump part has the same jumps as the function: `A^d(x) − A^d(x−) = ΔA(x)`. -/
theorem leftLim_jumpPart (hf : BoundedVariationOn f univ) (x : ℝ) :
    leftLim (jumpPart f) x = jumpPart f x - jumpSize f x :=
  leftLim_jumpSum (summable_abs_jumpSize hf) x

/-- **The continuous part is of bounded variation.** -/
theorem boundedVariationOn_contPart (hf : BoundedVariationOn f univ) :
    BoundedVariationOn (contPart f) univ :=
  boundedVariationOn_sub hf.rightLim (boundedVariationOn_jumpPart hf)

/-- **The continuous part is continuous.** -/
theorem continuous_contPart (hf : BoundedVariationOn f univ) : Continuous (contPart f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hJr := continuousWithinAt_jumpPart hf x
  have hJl : Tendsto (jumpPart f) (𝓝[<] x) (𝓝 (jumpPart f x - jumpSize f x)) := by
    rw [← leftLim_jumpPart hf x]
    exact (boundedVariationOn_jumpPart hf).tendsto_leftLim x
  have hRr : ContinuousWithinAt (rightLim f) (Ici x) x := hf.continuousWithinAt_rightLim
  have hRl : Tendsto (rightLim f) (𝓝[<] x) (𝓝 (leftLim f x)) := by
    rw [← leftLim_rightLim (hf.tendsto_leftLim x)]
    exact hf.rightLim.tendsto_leftLim x
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have := hRl.sub hJl
    have e : leftLim f x - (jumpPart f x - jumpSize f x) = contPart f x := by
      simp only [contPart, jumpSize]; ring
    rw [e] at this
    exact this
  · exact (hRr.sub hJr).mono Ioi_subset_Ici_self

/-- `A(t+) = A^c(t) + A^d(t)`. -/
theorem rightLim_eq_contPart_add_jumpPart (t : ℝ) :
    rightLim f t = contPart f t + jumpPart f t := by
  simp [contPart]

/-- For right-continuous `A`, `ΔA(s) = A(s) − A(s−)`. -/
theorem jumpSize_eq_sub_leftLim (hfr : ∀ t, ContinuousWithinAt f (Ici t) t) (s : ℝ) :
    jumpSize f s = f s - leftLim f s := by
  rw [jumpSize, (hfr s).rightLim_eq]

/-- For right-continuous `A`, `A^c = A − A^d`, so `A = A^c + A^d`. -/
theorem contPart_eq_sub_jumpPart (hfr : ∀ t, ContinuousWithinAt f (Ici t) t) (t : ℝ) :
    contPart f t = f t - jumpPart f t := by
  rw [contPart, (hfr t).rightLim_eq]

end Decomposition

section PureJumpFunctions

variable {d : ℝ → ℝ}

/-- The jumps of the pure-jump function `t ↦ Σ_{s ≤ t} d(s)` are `d`. -/
theorem jumpSize_jumpSum (hd : Summable fun s => |d s|) : jumpSize (jumpSum d) = d :=
  funext fun s => by rw [jumpSize, rightLim_jumpSum hd, leftLim_jumpSum hd]; ring

/-- The continuous part of a pure-jump function vanishes. -/
theorem contPart_jumpSum (hd : Summable fun s => |d s|) : contPart (jumpSum d) = 0 :=
  funext fun t => by
    rw [contPart, jumpPart, jumpSize_jumpSum hd, rightLim_jumpSum hd, sub_self, Pi.zero_apply]

/-- **Uniqueness of the decomposition**, jumps: if `f = C + Σ_{s ≤ ·} d(s)` with `C` continuous
and `Σ_s |d(s)| < ∞`, then `Δf = d`. -/
theorem jumpSize_add_jumpSum {C : ℝ → ℝ} (hC : Continuous C) (hd : Summable fun s => |d s|) :
    jumpSize (C + jumpSum d) = d := by
  funext s
  have hr : rightLim (C + jumpSum d) s = C s + jumpSum d s :=
    ((hC.continuousAt.continuousWithinAt).add (continuousWithinAt_jumpSum hd s)).rightLim_eq
  have hl : leftLim (C + jumpSum d) s = C s + (jumpSum d s - d s) := by
    rw [← leftLim_jumpSum hd]
    exact leftLim_eq_of_tendsto (((hC.tendsto s).mono_left nhdsWithin_le_nhds).add
      ((boundedVariationOn_jumpSum hd).tendsto_leftLim s))
  rw [jumpSize, hr, hl]; ring

/-- **Uniqueness of the decomposition**, continuous part: if `f = C + Σ_{s ≤ ·} d(s)` with `C`
continuous and `Σ_s |d(s)| < ∞`, then `f^c = C` (and `f^d = Σ_{s ≤ ·} d(s)`). -/
theorem contPart_add_jumpSum {C : ℝ → ℝ} (hC : Continuous C) (hd : Summable fun s => |d s|) :
    contPart (C + jumpSum d) = C := by
  funext t
  have hr : rightLim (C + jumpSum d) t = C t + jumpSum d t :=
    ((hC.continuousAt.continuousWithinAt).add (continuousWithinAt_jumpSum hd t)).rightLim_eq
  rw [contPart, jumpPart, jumpSize_add_jumpSum hC hd, hr]; ring

end PureJumpFunctions

section ProductIntegral

/-- **The product integral depends only on the right limits** `A(·+)`: if `A(t+) = B(t+)` for
all `t`, then `φ(A) = φ(B)` (the two Stieltjes measures agree). -/
theorem prodInt_eq_of_rightLim_eq {A B : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ)
    (hB : BoundedVariationOn (⇑B) univ) (h : ∀ t, rightLim (⇑A) t = rightLim (⇑B) t) :
    prodInt A = prodInt B := by
  have hl : ∀ t, leftLim (⇑A) t = leftLim (⇑B) t := fun t => by
    rw [← leftLim_rightLim (hA.tendsto_leftLim t), ← leftLim_rightLim (hB.tendsto_leftLim t)]
    exact congrArg (fun g => leftLim g t) (funext h)
  have hμ : hA.vectorMeasure = hB.vectorMeasure :=
    VectorMeasure.ext_of_Icc _ _ fun a b hab => by
      rw [hA.vectorMeasure_Icc hab, hB.vectorMeasure_Icc hab, h b, hl a]
  have hS : ∀ (s : Set ℝ) (g : ℝ → ℝ), stieltjesInt s g A = stieltjesInt s g B := fun s g => by
    rw [stieltjesInt_of_bv hA, stieltjesInt_of_bv hB, hμ]
  exact eq_prodInt hB (prodInt_mem_regLInf hA) fun t => by
    rw [← hS]; exact prodInt_apply hA t

/-- **The product-integral formula with countably many jumps** (van der Vaart and Wellner (2023),
§3.10.5.5, p. 538), as a convergent infinite product: for `A` of bounded variation,
`∏_{s ≤ t} (1 + ΔA(s)) = φ(A)(t) / exp(A^c(t) − A^c(−∞))`, the product running over all `s ∈ ℝ`
(factors `1` off the countable jump set) and converging along the finite sets. -/
theorem hasProd_prodInt {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    HasProd (fun s => if s ≤ t then 1 + jumpSize (⇑A) s else 1)
      (prodInt A t / Real.exp (contPart (⇑A) t - limUnder atBot (contPart ⇑A))) := by
  set Δ := jumpSize ⇑A with hΔdef
  set Ac := contPart ⇑A with hAcdef
  have hΔ : Summable fun s => |Δ s| := summable_abs_jumpSize hA
  set T := ∑' s, |Δ s| with hTdef
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  have hAcbv : BoundedVariationOn Ac univ := boundedVariationOn_contPart hA
  have hAcc : Continuous Ac := continuous_contPart hA
  set E := Real.exp (Ac t - limUnder atBot Ac) with hE
  -- the approximants `A^c + Σ_{s ∈ F, s ≤ ·} ΔA(s)`
  set a : Finset ℝ → ℝ → ℝ := fun F u => Ac u + ∑ s ∈ F with s ≤ u, Δ s with ha
  have hFT : ∀ F : Finset ℝ, ∑ s ∈ F, |Δ s| ≤ T := fun F =>
    hΔ.sum_le_tsum F fun _ _ => abs_nonneg _
  have hsumF : ∀ (F : Finset ℝ) u, |∑ s ∈ F with s ≤ u, Δ s| ≤ T := fun F u =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ F) fun _ _ _ => abs_nonneg _).trans (hFT F))
  have hab : ∀ F u, |a F u| ≤ |Ac 0| + (eVariationOn Ac univ).toReal + T := fun F u =>
    (abs_add_le _ _).trans (add_le_add (abs_le_of_boundedVariationOn hAcbv u) (hsumF F u))
  set AF : Finset ℝ → LInf ℝ := fun F => linfOfFun (a F) with hAFdef
  have hAF : ∀ F u, AF F u = a F u := fun F => linfOfFun_apply (hab F)
  have hfin : ∀ F, prodInt (AF F) t = E * ∏ s ∈ F with s ≤ t, (1 + Δ s) := fun F =>
    prodInt_eq_exp_limUnder_mul_prod hAcbv hAcc (hAF F) t
  -- the right-continuous version of `A`
  have hRbv : BoundedVariationOn (rightLim ⇑A) univ := hA.rightLim
  set Ar := linfOfFun (rightLim ⇑A) with hArdef
  have hAr : ⇑Ar = rightLim ⇑A := funext (linfOfFun_apply (abs_le_of_boundedVariationOn hRbv))
  have hArbv : BoundedVariationOn (⇑Ar) univ := by rw [hAr]; exact hRbv
  have hpi : prodInt Ar = prodInt A := prodInt_eq_of_rightLim_eq hArbv hA fun u => by
    rw [hAr]; exact rightLim_rightLim (hA.tendsto_rightLim u)
  -- a common bound on the total variation
  set VAc := (eVariationOn Ac univ).toReal
  set VAr := (eVariationOn (⇑Ar) univ).toReal
  have hVAc : 0 ≤ VAc := ENNReal.toReal_nonneg
  have hVAr : 0 ≤ VAr := ENNReal.toReal_nonneg
  set M := VAc + 2 * T + VAr with hM
  obtain ⟨C, hC0, hC⟩ := exists_norm_prodInt_sub_le M
  have hArM : Ar ∈ bvDom M := by
    change eVariationOn _ _ ≤ _
    rw [← ENNReal.ofReal_toReal hArbv]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hAFM : ∀ F, AF F ∈ bvDom M := fun F => by
    have e : ⇑(AF F) = Ac + jumpSum ((↑F : Set ℝ).indicator Δ) := funext fun u => by
      rw [hAF, Pi.add_apply, jumpSum_indicator_finset]
    change eVariationOn _ _ ≤ _
    rw [e]
    have hFs : Summable fun s => |(↑F : Set ℝ).indicator Δ s| :=
      summable_of_abs_le hΔ fun s => by rw [abs_abs]; exact abs_indicator_le_abs _ _ s
    have hFT' : ∑' s, |(↑F : Set ℝ).indicator Δ s| ≤ T :=
      hFs.tsum_le_tsum (abs_indicator_le_abs _ _) hΔ
    refine (eVariationOn_add_le _ _ _).trans ?_
    calc _ ≤ ENNReal.ofReal VAc + ENNReal.ofReal (2 * T) :=
          add_le_add (ENNReal.ofReal_toReal hAcbv).ge
            ((eVariationOn_jumpSum_le hFs).trans (ENNReal.ofReal_le_ofReal (by linarith)))
      _ = ENNReal.ofReal (VAc + 2 * T) := (ENNReal.ofReal_add hVAc (by linarith)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith)
  -- the approximants converge uniformly to the right-continuous version
  have hdist : ∀ F, ‖AF F - Ar‖ ≤ T - ∑ s ∈ F, |Δ s| := fun F => by
    refine lp.norm_le_of_forall_le (by linarith [hFT F]) fun u => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, hAF, hAr]
    have e : a F u - rightLim (⇑A) u = -(jumpSum Δ u - ∑ s ∈ F with s ≤ u, Δ s) := by
      simp only [ha, hAcdef, contPart, jumpPart, hΔdef]; ring
    rw [e, abs_neg]
    exact abs_jumpSum_sub_sum_le hΔ F u
  have hconv : Tendsto (fun F => prodInt (AF F) t) atTop (𝓝 (prodInt A t)) := by
    rw [← hpi, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun F : Finset ℝ => C * (T - ∑ s ∈ F, |Δ s|)) atTop (𝓝 0) := by
      simpa using (tendsto_tsum_sub_sum hΔ).const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) h0
    calc ‖prodInt (AF F) t - prodInt Ar t‖ = |(prodInt (AF F) - prodInt Ar) t| := by
          rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply]
      _ ≤ ‖prodInt (AF F) - prodInt Ar‖ := abs_apply_le_norm _ _
      _ ≤ C * ‖AF F - Ar‖ := hC Ar hArM (AF F) (hAFM F)
      _ ≤ C * (T - ∑ s ∈ F, |Δ s|) := mul_le_mul_of_nonneg_left (hdist F) hC0
  have hEpos : 0 < E := Real.exp_pos _
  refine (hconv.div_const E).congr fun F => ?_
  rw [hfin, ← Finset.prod_filter]
  field_simp

/-- The infinite product `∏_{s ≤ t} (1 + ΔA(s))` converges for every `A` of bounded
variation. -/
theorem multipliable_one_add_jumpSize {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ)
    (t : ℝ) : Multipliable fun s => if s ≤ t then 1 + jumpSize (⇑A) s else 1 :=
  (hasProd_prodInt hA t).multipliable

/-- **The product-integral formula with countably many jumps** (van der Vaart and Wellner (2023),
§3.10.5.5, p. 538; the book takes `A ∈ D(0, b]`, of bounded variation as needed for the jump
sum to converge): for every `A` of bounded variation on `ℝ`,
`φ(A)(t) = exp(A^c(t) − A^c(−∞)) ∏_{s ≤ t} (1 + ΔA(s))`, with `ΔA(s) = A(s+) − A(s−)`,
`A^c(t) = A(t+) − Σ_{s ≤ t} ΔA(s)` (continuous and of bounded variation) and the infinite product
over the countable jump set. -/
theorem prodInt_eq_exp_mul_tprod {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    prodInt A t = Real.exp (contPart (⇑A) t - limUnder atBot (contPart ⇑A)) *
      ∏' s, (if s ≤ t then 1 + jumpSize (⇑A) s else 1) := by
  rw [(hasProd_prodInt hA t).tprod_eq]
  field_simp

/-- **The product-integral formula for right-continuous integrators** (the book's form, p. 538):
for `A` right-continuous and of bounded variation,
`φ(A)(t) = exp(A^c(t) − A^c(−∞)) ∏_{s ≤ t} (1 + A(s) − A(s−))` with
`A^c(t) = A(t) − Σ_{s ≤ t} (A(s) − A(s−))`. -/
theorem prodInt_eq_exp_mul_tprod_of_rightCts {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ)
    (hAr : ∀ t, ContinuousWithinAt (⇑A) (Ici t) t) (t : ℝ) :
    prodInt A t = Real.exp ((A t - jumpPart (⇑A) t) -
        limUnder atBot (fun u => A u - jumpPart (⇑A) u)) *
      ∏' s, (if s ≤ t then 1 + (A s - leftLim (⇑A) s) else 1) := by
  have e1 : contPart (⇑A) = fun u => A u - jumpPart (⇑A) u :=
    funext (contPart_eq_sub_jumpPart hAr)
  rw [prodInt_eq_exp_mul_tprod hA, e1]
  simp only [jumpSize_eq_sub_leftLim hAr]

/-- **The product-integral formula for a given decomposition** (p. 538; the countable analogue
of `prodInt_eq_exp_mul_prod`): if `A = C + Σ_{s ≤ ·} d(s)` with `C` continuous and of bounded
variation and `Σ_s |d(s)| < ∞`, then `φ(A)(t) = exp(C(t) − C(−∞)) ∏'_{s ≤ t} (1 + d(s))`. -/
theorem prodInt_eq_exp_mul_tprod_of_add_jumpSum {C d : ℝ → ℝ} (hCbv : BoundedVariationOn C univ)
    (hC : Continuous C) (hd : Summable fun s => |d s|) {A : LInf ℝ}
    (hA : ∀ t, A t = C t + jumpSum d t) (t : ℝ) :
    prodInt A t = Real.exp (C t - limUnder atBot C) * ∏' s, (if s ≤ t then 1 + d s else 1) := by
  have hAf : ⇑A = C + jumpSum d := funext fun u => by rw [hA, Pi.add_apply]
  have hAbv : BoundedVariationOn (⇑A) univ := by
    rw [hAf]; exact boundedVariationOn_add hCbv (boundedVariationOn_jumpSum hd)
  rw [prodInt_eq_exp_mul_tprod hAbv, hAf, contPart_add_jumpSum hC hd,
    jumpSize_add_jumpSum hC hd]

/-- **Pure-jump integrators with countably many jumps** (p. 538, the case `A^c` constant): if
`A(t) = c + Σ_{s ≤ t} d(s)` with `Σ_s |d(s)| < ∞`, then `φ(A)(t) = ∏_{s ≤ t} (1 + d(s))`. -/
theorem prodInt_eq_tprod_of_jumpSum {d : ℝ → ℝ} (hd : Summable fun s => |d s|) {c : ℝ}
    {A : LInf ℝ} (hA : ∀ t, A t = c + jumpSum d t) (t : ℝ) :
    prodInt A t = ∏' s, (if s ≤ t then 1 + d s else 1) := by
  rw [prodInt_eq_exp_mul_tprod_of_add_jumpSum (C := fun _ => c) (boundedVariationOn_const c)
    continuous_const hd hA, tendsto_const_nhds.limUnder_eq, sub_self, Real.exp_zero, one_mul]

end ProductIntegral

/-! ### Non-vacuity -/

section NonVacuity

/-- Jumps of size `2^{-n}` at the points `2^{-n}`, `n ∈ ℕ`. -/
private noncomputable def geomJumps : ℝ → ℝ :=
  (range fun n : ℕ => (1 / 2 : ℝ) ^ n).indicator id

private theorem injective_geom : Injective fun n : ℕ => (1 / 2 : ℝ) ^ n :=
  pow_right_injective₀ (by norm_num) (by norm_num)

private theorem summable_abs_geomJumps : Summable fun s => |geomJumps s| := by
  refine (injective_geom.summable_iff (f := fun s => |geomJumps s|) fun s hs => ?_).1 ?_
  · simp only [geomJumps, indicator_of_notMem hs, abs_zero]
  · refine (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).congr
      fun n => ?_
    simp [geomJumps, abs_of_pos]

/-- The pure-jump function `A(t) = Σ_{n : 2^{-n} ≤ t} 2^{-n}` has infinitely many jumps. -/
example : {s | jumpSize (jumpSum geomJumps) s ≠ 0}.Infinite := by
  rw [jumpSize_jumpSum summable_abs_geomJumps]
  refine (infinite_range_of_injective injective_geom).mono fun s hs => ?_
  obtain ⟨n, rfl⟩ := hs
  simp [geomJumps]

/-- The product-integral formula for that integrator: `φ(A)(t) = ∏_{n : 2^{-n} ≤ t} (1 + 2^{-n})`
(written over all `s ∈ ℝ`, with factor `1` off the jump points). -/
example (t : ℝ) : prodInt (linfOfFun (jumpSum geomJumps)) t =
    ∏' s, (if s ≤ t then 1 + geomJumps s else 1) :=
  prodInt_eq_tprod_of_jumpSum summable_abs_geomJumps (c := 0) (fun u => by
    rw [linfOfFun_apply (abs_jumpSum_le summable_abs_geomJumps), zero_add]) t

/-- The general formula at the same integrator: the continuous part vanishes. -/
example : contPart (jumpSum geomJumps) = 0 :=
  contPart_jumpSum summable_abs_geomJumps

/-- A continuous part and infinitely many jumps: for
`A(t) = max(0, min(t, 1)) + Σ_{n : 2^{-n} ≤ t} 2^{-n}`,
`φ(A)(t) = exp(max(0, min(t, 1))) ∏'_{s ≤ t} (1 + ΔA(s))`. -/
example (t : ℝ) : prodInt (linfOfFun fun u => max 0 (min u 1) + jumpSum geomJumps u) t =
    Real.exp (max 0 (min t 1)) * ∏' s, (if s ≤ t then 1 + geomJumps s else 1) := by
  have hCc : Continuous fun u : ℝ => max 0 (min u 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hCbv : BoundedVariationOn (fun u : ℝ => max 0 (min u 1)) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone (c := 0) (d := 1)
      (fun _ _ hxy => max_le_max le_rfl (min_le_min_right 1 hxy)) (fun _ => le_max_left _ _)
      (fun _ => max_le zero_le_one (min_le_right _ _)))
  have hL : Tendsto (fun u : ℝ => max 0 (min u 1)) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with u hu
    rw [min_eq_left (hu.trans zero_le_one), max_eq_left hu]
  have hb : ∀ u, |max 0 (min u 1) + jumpSum geomJumps u| ≤
      1 + ∑' s, |geomJumps s| := fun u => by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_jumpSum_le summable_abs_geomJumps u))
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  rw [prodInt_eq_exp_mul_tprod_of_add_jumpSum hCbv hCc summable_abs_geomJumps
    (linfOfFun_apply hb), hL.limUnder_eq, sub_zero]

end NonVacuity

end EmpiricalProcess
