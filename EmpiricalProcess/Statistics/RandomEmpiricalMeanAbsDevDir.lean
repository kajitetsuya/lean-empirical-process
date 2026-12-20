/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDev
import EmpiricalProcess.Weak.FiniteDimCLT
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Random empirical processes: the mean absolute deviation without differentiability of the norm

van der Vaart and Wellner (2023), §3.13, Problem 3.13.4 (p. 584), parts (ii) and (iii). For
i.i.d. `X₁, X₂, …` in a finite-dimensional real normed space with `E‖X₁‖² < ∞` and mean `μ₀`,
the mean absolute deviation `Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖` satisfies
`√n (Dₙ − E‖X₁ − μ₀‖) ⇝ G + ψ(Z)`,
where `(G, Z)` is the centred Gaussian vector in `ℝ × E` with the covariance of
`(‖X₁ − μ₀‖, X₁ − μ₀)` and `ψ(h) = E φ'(X₁ − μ₀; −h)` is the mean one-sided directional
derivative of the norm `φ = ‖·‖`. No differentiability of the norm at `X₁ − μ₀` is assumed. The
library's normal-limit theorems (`tendstoInDistribution_sqrt_mul_meanAbsDev_sub` and its `ℓ_p`
forms) assume the norm differentiable at `X₁ − μ₀` almost surely; then `ψ` is linear (that
`G + ψ(Z)` is then normal, and agrees with their limit, is not formalized here).

## Main results

* `normDirDeriv y v`: the one-sided directional derivative `φ'(y; v)` of the norm (an infimum
  of difference quotients, which are monotone by convexity): it is the limit of the quotients
  (`tendsto_normSlope_normDirDeriv`), positively homogeneous (`normDirDeriv_smul`),
  `1`-Lipschitz in `v` (`abs_normDirDeriv_sub_le`), measurable in `y`, and equal to the Fréchet
  derivative where the norm is differentiable (`normDirDeriv_eq_fderiv`).
* `normDirRemainder y v = ‖y − v‖ − ‖y‖ − φ'(y; −v)`: nonnegative, sub-homogeneous on `[0, 1]`,
  `2`-Lipschitz, and `o(ε)` along `εw` at every `y`.
* `meanNormDirDeriv μ Y h = E φ'(Y; −h)` (the map `ψ`), Lipschitz and positively homogeneous;
  `meanNormDirDeriv_eq_neg_integral_fderiv` (linear under almost sure differentiability).
* `tendsto_measure_le_abs_meanAbsDev_sub_dir`: the expansion
  `√n (Dₙ − δ) = 𝔾ₙ ‖· − μ₀‖ + ψ(√n (X̄ₙ − μ₀)) + o_P(1)`.
* `exists_isGaussian_charFunDual_normSub`: the Gaussian law of `(G, Z)` exists (it is unique).
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir`: **Problem 3.13.4 (ii)–(iii)** in any
  finite-dimensional normed space, any norm;
  `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_dir` for every `ℓ_p` norm, `1 ≤ p ≤ ∞`
  (including `p ∈ {1, ∞}`).
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real_dir`: on `ℝ`, the limit is
  `G − sZ + q|Z|` with `s = E sign(X₁ − μ₀)` and `q = P(X₁ = μ₀)` (`meanNormDirDeriv_real`).
* Non-vacuity with an atom at the mean: `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_threePoint`,
  the canonical sample from the uniform law on `{−1, 0, 1}`, where `√n (Dₙ − 2/3) ⇝ G + |Z|/3`.

## Deviations from the book and what is not formalized

* The book asks for a normal limit "under appropriate additional assumptions"; here the limit is
  identified with no assumption beyond `E‖X₁‖² < ∞`. Under almost sure differentiability of
  the norm at `X₁ − μ₀`, `ψ` is linear (`meanNormDirDeriv_eq_neg_integral_fderiv`); that the
  limit is then normal is not formalized here. That the three-point limit `G + |Z|/3` is not
  normal is not formalized.
* Arbitrary norms on finite-dimensional spaces, and `p = ∞`, go beyond the book, which takes
  `ℝ^d` with an `ℓ_p` norm, `d, p ∈ ℕ`.
* The limit law is specified through its characteristic functional on the dual of `ℝ × E`; the
  limit variable is the map `(g, z) ↦ g + ψ(z)` on `(ℝ × E, ν)`.
* The space is any finite-dimensional real normed space with its Borel σ-algebra; the variables
  are measurable, independent and identically distributed (`iIndepFun`).
-/
namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set ProbabilityTheory Metric Function
open scoped ENNReal

section DirDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-sided directional derivative of the norm at `y` in the direction `v`,
`φ'(y; v) = lim_{t ↓ 0} (‖y + t v‖ − ‖y‖)/t`, defined as the infimum of the difference
quotients over `t > 0` (the quotients are nondecreasing in `t` by convexity, see
`tendsto_normSlope_normDirDeriv`). -/
noncomputable def normDirDeriv (y v : E) : ℝ :=
  ⨅ t : Ioi (0 : ℝ), (‖y + (t : ℝ) • v‖ - ‖y‖) / t

private theorem neg_norm_le_normSlope (y v : E) {t : ℝ} (ht : 0 < t) :
    -‖v‖ ≤ (‖y + t • v‖ - ‖y‖) / t := by
  rw [le_div_iff₀ ht]
  have h := norm_sub_norm_le y (y + t • v)
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  linarith

private theorem normSlope_mono (y v : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (‖y + s • v‖ - ‖y‖) / s ≤ (‖y + t • v‖ - ‖y‖) / t := by
  have ht : 0 < t := hs.trans_le hst
  set a := s / t with ha
  have ha0 : 0 ≤ a := div_nonneg hs.le ht.le
  have ha1 : a ≤ 1 := (div_le_one ht).2 hst
  have hconv : ‖y + s • v‖ ≤ a * ‖y + t • v‖ + (1 - a) * ‖y‖ := by
    have : y + s • v = a • (y + t • v) + (1 - a) • y := by
      rw [smul_add, smul_smul, ha, div_mul_cancel₀ _ ht.ne', sub_smul, one_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
      abs_of_nonneg (by linarith)]
  rw [div_le_div_iff₀ hs ht]
  have h1 : (‖y + s • v‖ - ‖y‖) ≤ a * (‖y + t • v‖ - ‖y‖) := by linarith
  calc (‖y + s • v‖ - ‖y‖) * t ≤ a * (‖y + t • v‖ - ‖y‖) * t :=
        mul_le_mul_of_nonneg_right h1 ht.le
    _ = (‖y + t • v‖ - ‖y‖) * s := by rw [ha]; field_simp

private theorem bddBelow_normSlope (y v : E) :
    BddBelow (range fun t : Ioi (0 : ℝ) => (‖y + (t : ℝ) • v‖ - ‖y‖) / t) :=
  ⟨-‖v‖, by rintro _ ⟨t, rfl⟩; exact neg_norm_le_normSlope y v t.2⟩

theorem normDirDeriv_le_normSlope (y v : E) {t : ℝ} (ht : 0 < t) :
    normDirDeriv y v ≤ (‖y + t • v‖ - ‖y‖) / t :=
  ciInf_le (bddBelow_normSlope y v) (⟨t, ht⟩ : Ioi (0 : ℝ))

theorem neg_norm_le_normDirDeriv (y v : E) : -‖v‖ ≤ normDirDeriv y v := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  exact le_ciInf fun t => neg_norm_le_normSlope y v t.2

theorem normDirDeriv_le_norm (y v : E) : normDirDeriv y v ≤ ‖v‖ := by
  refine (normDirDeriv_le_normSlope y v one_pos).trans ?_
  rw [one_smul, div_one]
  have := norm_add_le y v
  linarith

theorem abs_normDirDeriv_le (y v : E) : |normDirDeriv y v| ≤ ‖v‖ :=
  abs_le.2 ⟨neg_norm_le_normDirDeriv y v, normDirDeriv_le_norm y v⟩

/-- The difference quotients of the norm converge to the directional derivative. -/
theorem tendsto_normSlope_normDirDeriv (y v : E) :
    Tendsto (fun t : ℝ => (‖y + t • v‖ - ‖y‖) / t) (𝓝[>] 0) (𝓝 (normDirDeriv y v)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ha.trans_le (normDirDeriv_le_normSlope y v ht)
  · obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [Ioo_mem_nhdsGT t₀.2] with t ht
    exact (normSlope_mono y v ht.1 ht.2.le).trans_lt ht₀

theorem normDirDeriv_zero_right (y : E) : normDirDeriv y 0 = 0 := by
  simp [normDirDeriv]

/-- Positive homogeneity of the directional derivative. -/
theorem normDirDeriv_smul (y v : E) {s : ℝ} (hs : 0 ≤ s) :
    normDirDeriv y (s • v) = s * normDirDeriv y v := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [normDirDeriv_zero_right]
  have h1 := tendsto_normSlope_normDirDeriv y (s • v)
  have hmul : Tendsto (fun t : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul s).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hs ht
  have h2 := ((tendsto_normSlope_normDirDeriv y v).comp hmul).const_mul s
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [comp_apply, smul_smul]
  rw [mul_comm t s]
  field_simp

/-- The directional derivative is `1`-Lipschitz in the direction. -/
theorem abs_normDirDeriv_sub_le (y a b : E) :
    |normDirDeriv y a - normDirDeriv y b| ≤ ‖a - b‖ := by
  have h := ((tendsto_normSlope_normDirDeriv y a).sub
    (tendsto_normSlope_normDirDeriv y b)).abs
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm]

theorem lipschitzWith_normDirDeriv (y : E) : LipschitzWith 1 (normDirDeriv y) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_normDirDeriv_sub_le y a b

/-- At a point of differentiability the directional derivative is the Fréchet derivative. -/
theorem normDirDeriv_eq_fderiv {y : E} (hy : DifferentiableAt ℝ (fun u : E => ‖u‖) y) (v : E) :
    normDirDeriv y v = fderiv ℝ (fun u : E => ‖u‖) y v := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hder : HasDerivAt (fun t : ℝ => ‖y + t • v‖) (fderiv ℝ (fun u : E => ‖u‖) y v) 0 :=
    hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hder).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht))
  refine tendsto_nhds_unique (tendsto_normSlope_normDirDeriv y v) (hsl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul]
  field_simp

theorem measurable_normDirDeriv [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable fun y : E => normDirDeriv y v := by
  have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) (y : E) =>
    (‖y + ((1 : ℝ) / ((k : ℝ) + 1)) • v‖ - ‖y‖) / ((1 : ℝ) / ((k : ℝ) + 1)))
    (fun k => by fun_prop) ?_
  exact tendsto_pi_nhds.2 fun y => (tendsto_normSlope_normDirDeriv y v).comp hseq

/-- The remainder of the directional (first-order) expansion of the norm at `y`:
`r(y, v) = ‖y − v‖ − ‖y‖ − φ'(y; −v)`. -/
noncomputable def normDirRemainder (y v : E) : ℝ :=
  ‖y - v‖ - ‖y‖ - normDirDeriv y (-v)

theorem normDirRemainder_nonneg (y v : E) : 0 ≤ normDirRemainder y v := by
  have := normDirDeriv_le_normSlope y (-v) one_pos
  rw [one_smul, div_one, ← sub_eq_add_neg] at this
  simp only [normDirRemainder]
  linarith

@[simp] theorem normDirRemainder_zero_right (y : E) : normDirRemainder y 0 = 0 := by
  simp [normDirRemainder, normDirDeriv_zero_right]

theorem abs_normDirRemainder_sub_le (y a b : E) :
    |normDirRemainder y a - normDirRemainder y b| ≤ 2 * ‖a - b‖ := by
  have h1 : |‖y - a‖ - ‖y - b‖| ≤ ‖a - b‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have h2 := abs_normDirDeriv_sub_le y (-a) (-b)
  rw [neg_sub_neg, norm_sub_rev] at h2
  have : normDirRemainder y a - normDirRemainder y b = (‖y - a‖ - ‖y - b‖) -
      (normDirDeriv y (-a) - normDirDeriv y (-b)) := by
    simp only [normDirRemainder]; ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  linarith

theorem normDirRemainder_le (y v : E) : normDirRemainder y v ≤ 2 * ‖v‖ := by
  simpa [abs_of_nonneg (normDirRemainder_nonneg y v)] using abs_normDirRemainder_sub_le y v 0

theorem normDirRemainder_smul_le (y a : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normDirRemainder y (t • a) ≤ t * normDirRemainder y a := by
  have h : ‖y - t • a‖ ≤ t * ‖y - a‖ + (1 - t) * ‖y‖ := by
    have : y - t • a = t • (y - a) + (1 - t) • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
      abs_of_nonneg (by linarith)]
  have hd : normDirDeriv y (-(t • a)) = t * normDirDeriv y (-a) := by
    rw [← smul_neg, normDirDeriv_smul y _ ht0]
  simp only [normDirRemainder, hd]
  nlinarith

theorem tendsto_normDirRemainder_smul_div (y w : E) :
    Tendsto (fun ε : ℝ => normDirRemainder y (ε • w) / ε) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_normSlope_normDirDeriv y (-w)).sub_const (normDirDeriv y (-w))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hd : normDirDeriv y (-(ε • w)) = ε * normDirDeriv y (-w) := by
    rw [← smul_neg, normDirDeriv_smul y _ hε.le]
  simp only [normDirRemainder, hd, smul_neg, ← sub_eq_add_neg]
  field_simp

theorem measurable_normDirRemainder [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable fun y : E => normDirRemainder y v :=
  ((measurable_id.sub_const v).norm.sub measurable_norm).sub (measurable_normDirDeriv (-v))

end DirDeriv

section Net

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positively homogeneous `L`-Lipschitz function is bounded by its values on a finite
`δ`-net `W` of the unit ball: `|g v| ≤ ‖v‖ (∑_{w ∈ W} |g w| + L δ)`. -/
private theorem abs_le_norm_mul_of_homogeneous {g : E → ℝ}
    (hg : ∀ (s : ℝ) (u : E), 0 ≤ s → g (s • u) = s * g u) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b, |g a - g b| ≤ L * ‖a - b‖) {W : Finset E} {δ : ℝ}
    (hW : ∀ u : E, ‖u‖ ≤ 1 → ∃ w ∈ W, ‖u - w‖ ≤ δ) (v : E) :
    |g v| ≤ ‖v‖ * (∑ w ∈ W, |g w| + L * δ) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have : g 0 = 0 := by simpa using hg 0 0 le_rfl
    simp [this]
  set s := ‖v‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hv0
  set u : E := s⁻¹ • v with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
  obtain ⟨w, hwW, hw⟩ := hW u hun
  have hveq : g v = s * g u := by
    rw [← hg s u hs0.le, hu, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have h1 : |g u| ≤ |g w| + L * δ := by
    have := hL u w
    have hLδ : L * ‖u - w‖ ≤ L * δ := mul_le_mul_of_nonneg_left hw hL0
    have := abs_sub_abs_le_abs_sub (g u) (g w)
    linarith
  have h2 : |g w| ≤ ∑ w ∈ W, |g w| :=
    Finset.single_le_sum (f := fun w => |g w|) (fun _ _ => abs_nonneg _) hwW
  rw [hveq, abs_mul, abs_of_pos hs0]
  exact mul_le_mul_of_nonneg_left (by linarith) hs0.le

/-- The finite-net bound for the directional remainder: for `0 < ε` and `‖v‖ ≤ ε`,
`r(y, v) ≤ ‖v‖ (ε⁻¹ ∑_{w ∈ W} r(y, εw) + 2δ)`. -/
theorem normDirRemainder_le_net {W : Finset E} {δ : ℝ}
    (hW : ∀ u : E, ‖u‖ ≤ 1 → ∃ w ∈ W, ‖u - w‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) (y : E) {v : E}
    (hv : ‖v‖ ≤ ε) :
    normDirRemainder y v ≤ ‖v‖ * (ε⁻¹ * ∑ w ∈ W, normDirRemainder y (ε • w) + 2 * δ) := by
  set S := ∑ w ∈ W, normDirRemainder y (ε • w) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => normDirRemainder_nonneg _ _
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  set s := ‖v‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hv0
  set u : E := s⁻¹ • v with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
  obtain ⟨w, hwW, hw⟩ := hW u hun
  have hveq : v = (s / ε) • (ε • u) := by
    rw [smul_smul, div_mul_cancel₀ _ hε.ne', hu, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have h1 : normDirRemainder y v ≤ (s / ε) * normDirRemainder y (ε • u) := by
    rw [hveq]
    exact normDirRemainder_smul_le y _ (div_nonneg hs0.le hε.le) ((div_le_one hε).2 hv)
  have h2 : normDirRemainder y (ε • u) ≤ normDirRemainder y (ε • w) + 2 * (ε * δ) := by
    have := abs_normDirRemainder_sub_le y (ε • u) (ε • w)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at this
    have h3 : ε * ‖u - w‖ ≤ ε * δ := mul_le_mul_of_nonneg_left hw hε.le
    have h4 := (abs_le.1 this).2
    linarith
  have h6 : normDirRemainder y (ε • w) ≤ S := by
    rw [hS]
    exact Finset.single_le_sum (f := fun w => normDirRemainder y (ε • w))
      (fun _ _ => normDirRemainder_nonneg _ _) hwW
  calc normDirRemainder y v ≤ (s / ε) * (S + 2 * (ε * δ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith))
          (div_nonneg hs0.le hε.le))
    _ = s * (ε⁻¹ * S + 2 * δ) := by field_simp

end Net

section MeanDir

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean directional derivative `ψ(h) = E φ'(Y; −h)` of `h ↦ E‖Y − h‖` at `h = 0`
(`φ = ‖·‖`). It is positively homogeneous and `1`-Lipschitz; it is linear when the norm is
differentiable at `Y` almost surely. -/
noncomputable def meanNormDirDeriv (μ : Measure Ω) (Y : Ω → E) (h : E) : ℝ :=
  ∫ ω, normDirDeriv (Y ω) (-h) ∂μ

omit [IsProbabilityMeasure μ] in
theorem integrable_normDirDeriv [IsFiniteMeasure μ] {Y : Ω → E} (hY : Measurable Y) (u : E) :
    Integrable (fun ω => normDirDeriv (Y ω) u) μ :=
  Integrable.of_bound ((measurable_normDirDeriv u).comp hY).aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_normDirDeriv_le _ _)

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] in
theorem meanNormDirDeriv_smul [IsFiniteMeasure μ] {Y : Ω → E} (h : E) {s : ℝ} (hs : 0 ≤ s) :
    meanNormDirDeriv μ Y (s • h) = s * meanNormDirDeriv μ Y h := by
  simp only [meanNormDirDeriv, ← smul_neg, normDirDeriv_smul _ _ hs, integral_const_mul]

theorem abs_meanNormDirDeriv_sub_le {Y : Ω → E} (hY : Measurable Y) (a b : E) :
    |meanNormDirDeriv μ Y a - meanNormDirDeriv μ Y b| ≤ ‖a - b‖ := by
  simp only [meanNormDirDeriv]
  rw [← integral_sub (integrable_normDirDeriv hY _) (integrable_normDirDeriv hY _)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |normDirDeriv (Y ω) (-a) - normDirDeriv (Y ω) (-b)| ∂μ ≤ ∫ _ω, ‖a - b‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun ω => ?_)
        have := abs_normDirDeriv_sub_le (Y ω) (-a) (-b)
        rwa [neg_sub_neg, norm_sub_rev] at this
    _ = ‖a - b‖ := by simp

theorem continuous_meanNormDirDeriv {Y : Ω → E} (hY : Measurable Y) :
    Continuous (meanNormDirDeriv μ Y) :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_meanNormDirDeriv_sub_le hY a b).continuous

/-- Under almost sure differentiability of the norm at `Y`, `ψ(h) = −c h` with
`c = E Dφ(Y)` the mean derivative: the limit of the general theorem is then normal. -/
theorem meanNormDirDeriv_eq_neg_integral_fderiv [FiniteDimensional ℝ E] {Y : Ω → E}
    (hY : Measurable Y)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u : E => ‖u‖) (Y ω)) (h : E) :
    meanNormDirDeriv μ Y h = -(μ[fun ω => fderiv ℝ (fun u : E => ‖u‖) (Y ω)] h) := by
  have hDint : Integrable (fun ω => fderiv ℝ (fun u : E => ‖u‖) (Y ω)) μ :=
    Integrable.of_bound ((measurable_fderiv ℝ (fun u : E => ‖u‖)).comp hY).aestronglyMeasurable
      1 (Eventually.of_forall fun ω => norm_fderiv_norm_le _)
  rw [ContinuousLinearMap.integral_apply hDint, ← integral_neg, meanNormDirDeriv]
  refine integral_congr_ae ?_
  filter_upwards [hdiff] with ω hω
  rw [normDirDeriv_eq_fderiv hω, map_neg]

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] in
theorem integrable_normDirRemainder [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure μ]
    {Y : Ω → E} (hY : Measurable Y) (v : E) :
    Integrable (fun ω => normDirRemainder (Y ω) v) μ :=
  Integrable.of_bound ((measurable_normDirRemainder v).comp hY).aestronglyMeasurable (2 * ‖v‖)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (normDirRemainder_nonneg _ _)]
      exact normDirRemainder_le _ _)

/-- Dominated convergence for the directional remainder: `ε⁻¹ E r(Y, εw) → 0` as `ε ↓ 0`, with
no differentiability hypothesis. -/
theorem tendsto_inv_mul_integral_normDirRemainder {Y : Ω → E} (hY : Measurable Y) (w : E) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ ω, normDirRemainder (Y ω) (ε • w) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hF : Tendsto (fun ε : ℝ => ∫ ω, normDirRemainder (Y ω) (ε • w) / ε ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖w‖)
      (Eventually.of_forall fun ε => ?_) ?_ (integrable_const _) ?_
    · exact (((measurable_normDirRemainder (ε • w)).comp hY).div_const ε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hε, div_le_iff₀ hε,
        abs_of_nonneg (normDirRemainder_nonneg _ _)]
      refine (normDirRemainder_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      ring
    · exact Eventually.of_forall fun ω => tendsto_normDirRemainder_smul_div (Y ω) w
  rw [integral_zero] at hF
  refine hF.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [div_eq_inv_mul]

end MeanDir

section Remainder

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The directional expansion of the mean absolute deviation.** For i.i.d. `X₁, X₂, …` in a
finite-dimensional normed space with `E‖X₁‖² < ∞`, `μ₀ = EX₁`, `δ = E‖X₁ − μ₀‖` and
`ψ = meanNormDirDeriv μ (X₁ − μ₀)`,
`√n (Dₙ − δ) − [n^{-1/2} ∑ₖ (‖Xₖ − μ₀‖ − δ) + ψ(n^{-1/2} ∑ₖ (Xₖ − μ₀))] → 0` in probability.
No differentiability of the norm is assumed. -/
theorem tendsto_measure_le_abs_meanAbsDev_sub_dir {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => μ {ω | κ ≤ |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]) -
      ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, ‖X k ω - μ[X 0]‖ -
        n * μ[fun ω => ‖X 0 ω - μ[X 0]‖]) + meanNormDirDeriv μ (fun ω => X 0 ω - μ[X 0])
          ((Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - μ[X 0])))|}) atTop (𝓝 0) := by
  set m := μ[X 0] with hm
  set δ := μ[fun ω => ‖X 0 ω - m‖] with hδ
  set Y : Ω → E := fun ω => X 0 ω - m with hYdef
  have hYm : Measurable Y := (hX 0).sub_const m
  set ψ := meanNormDirDeriv μ Y with hψ
  set v : ℕ → Ω → E := fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - m with hv
  have hint : Integrable (X 0) μ := hX2.integrable one_le_two
  have hpair : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun i j hij => hind.indepFun hij
  have hvm : ∀ n, Measurable (v n) := fun n =>
    ((Finset.measurable_sum _ fun i _ => hX i).const_smul _).sub_const _
  have hslln := strong_law_ae X hint hpair hid
  refine tendsto_measure_le_abs_of_le_mul (U := fun n ω => Real.sqrt n * ‖v n ω‖)
    (V := fun n ω => ‖v n ω‖) (fun n ω => by positivity)
    (fun η hη => exists_measure_lt_sqrt_mul_norm_le hX2 hind hid hη)
    (fun n => (hvm n).norm.aestronglyMeasurable) ?_ ?_ hκ
  · filter_upwards [hslln] with ω hω
    exact (tendsto_iff_norm_sub_tendsto_zero).1 hω
  intro ρ hρ
  set δ₀ := ρ / 8 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨t, htf, htcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : E) 1).totallyBounded δ₀ hδ₀0
  set W := htf.toFinset with hWdef
  have hW : ∀ u : E, ‖u‖ ≤ 1 → ∃ w ∈ W, ‖u - w‖ ≤ δ₀ := by
    intro u hu
    have : u ∈ closedBall (0 : E) 1 := by rwa [mem_closedBall, dist_zero_right]
    obtain ⟨w, hwt, hwu⟩ := mem_iUnion₂.1 (htcov this)
    exact ⟨w, htf.mem_toFinset.2 hwt, (by rw [← dist_eq_norm]; exact (mem_ball.1 hwu).le)⟩
  have hsumlim : Tendsto (fun ε : ℝ => ∑ w ∈ W,
      ε⁻¹ * ∫ ω, normDirRemainder (Y ω) (ε • w) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum W fun w _ =>
      tendsto_inv_mul_integral_normDirRemainder (μ := μ) hYm w
  obtain ⟨ε, hεsmall, hε⟩ := (((tendsto_order.1 hsumlim).2 (ρ / 2) (by positivity)).and
    self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  set r : E → E → ℝ := fun w y => normDirRemainder y (ε • w) with hr
  set G : ℕ → Ω → E → ℝ := fun n ω u =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, normDirDeriv (X i ω - m) u - ψ (-u) with hG
  set A : ℕ → Ω → ℝ := fun n ω => (∑ w ∈ W, |G n ω w| + 2 * δ₀) +
    (ε⁻¹ * ∑ w ∈ W, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r w (X i ω - m) + 2 * δ₀) with hA
  set a := (0 + 2 * δ₀) + (ε⁻¹ * ∑ w ∈ W, ∫ ω, r w (X 0 ω - m) ∂μ + 2 * δ₀) with ha
  have hψw : ∀ w, ψ (-w) = ∫ ω, normDirDeriv (X 0 ω - m) w ∂μ := fun w => by
    simp [hψ, meanNormDirDeriv, hYdef]
  refine ⟨ε, hε, A, a, ?_, ?_, ?_, ?_⟩
  · have : ε⁻¹ * ∑ w ∈ W, ∫ ω, r w (X 0 ω - m) ∂μ < ρ / 2 := by
      rw [Finset.mul_sum]
      exact hεsmall
    rw [ha, hδ₀]
    linarith
  · intro n
    have hDm : ∀ i u, Measurable fun ω => normDirDeriv (X i ω - m) u := fun i u =>
      (measurable_normDirDeriv u).comp ((hX i).sub_const m)
    have hrm : ∀ w i, Measurable fun ω => r w (X i ω - m) := fun w i =>
      (measurable_normDirRemainder (ε • w)).comp ((hX i).sub_const m)
    refine Measurable.aestronglyMeasurable ?_
    refine ((Finset.measurable_sum _ fun w _ => continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ => hDm i w)).sub_const _)).add_const
        _).add
      ((measurable_const.mul (Finset.measurable_sum _ fun w _ => measurable_const.mul
        (Finset.measurable_sum _ fun i _ => hrm w i))).add_const _)
  · have hGlim : ∀ w ∈ W, ∀ᵐ ω ∂μ, Tendsto (fun n => |G n ω w|) atTop (𝓝 0) := by
      intro w _
      have hDm : Measurable fun z : E => normDirDeriv (z - m) w :=
        (measurable_normDirDeriv w).comp (measurable_id.sub_const m)
      have hDint : Integrable (fun ω => normDirDeriv (X 0 ω - m) w) μ :=
        integrable_normDirDeriv ((hX 0).sub_const m) w
      have := strong_law_ae (fun i ω => normDirDeriv (X i ω - m) w) hDint
        (fun i j hij => (hpair hij).comp hDm hDm) (fun i => (hid i).comp hDm)
      filter_upwards [this] with ω hω
      have h' := (hω.sub_const (∫ ω, normDirDeriv (X 0 ω - m) w ∂μ)).abs
      rw [sub_self, abs_zero] at h'
      refine h'.congr fun n => ?_
      simp [hG, hψw, smul_eq_mul]
    have hrlim : ∀ w ∈ W, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, r w (X i ω - m)) atTop (𝓝 (∫ ω, r w (X 0 ω - m) ∂μ)) := by
      intro w _
      have hrm : Measurable fun z : E => r w (z - m) :=
        (measurable_normDirRemainder (ε • w)).comp (measurable_id.sub_const m)
      have hrint : Integrable (fun ω => r w (X 0 ω - m)) μ :=
        integrable_normDirRemainder ((hX 0).sub_const m) (ε • w)
      simpa [smul_eq_mul] using strong_law_ae (fun i ω => r w (X i ω - m)) hrint
        (fun i j hij => (hpair hij).comp hrm hrm) (fun i => (hid i).comp hrm)
    filter_upwards [(Filter.eventually_all_finset W).2 hGlim,
      (Filter.eventually_all_finset W).2 hrlim] with ω h1 h2
    have h1' := tendsto_finsetSum W h1
    have h2' := tendsto_finsetSum W h2
    simp only [Finset.sum_const_zero] at h1'
    exact (h1'.add_const (2 * δ₀)).add ((h2'.const_mul ε⁻¹).add_const (2 * δ₀))
  · intro n ω hn hvε
    set vv := v n ω with hvv
    set Z : ℕ → E := fun i => X i ω - m with hZ
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set s := Real.sqrt n with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hnpos
    have hn2 : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hnpos.le).symm
    have hF1 : ∀ i, X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω = Z i - vv := by
      intro i; simp only [hZ, hvv, hv]; abel
    have hsumZ : ∑ k ∈ Finset.range n, (X k ω - m) = (n : ℝ) • vv := by
      simp only [hvv, hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        smul_sub, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul, Nat.cast_smul_eq_nsmul]
    have hsv : (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - m) = s • vv := by
      rw [hsumZ, smul_smul]
      congr 1
      rw [inv_mul_eq_div, div_eq_iff hs0.ne', Real.mul_self_sqrt hnpos.le]
    have hψs : ψ (s • vv) = s * ψ vv := meanNormDirDeriv_smul vv hs0.le
    have hF2 : ∀ i, ‖Z i - vv‖ = ‖Z i‖ + normDirDeriv (Z i) (-vv) + normDirRemainder (Z i) vv :=
      fun i => by simp only [normDirRemainder]; ring
    set R := ∑ i ∈ Finset.range n, normDirRemainder (Z i) vv with hR
    have hT : s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - δ) -
        (s⁻¹ * (∑ k ∈ Finset.range n, ‖X k ω - m‖ - n * δ) +
          ψ ((Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - m))) =
        s * (G n ω (-vv) + (n : ℝ)⁻¹ * R) := by
      rw [hsv, hψs]
      simp_rw [hF1, hF2]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hR]
      simp only [hG, neg_neg]
      change s * ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖Z i‖ + _ + R) - δ) -
        (s⁻¹ * (∑ k ∈ Finset.range n, ‖Z k‖ - n * δ) + s * ψ vv) = _
      rw [hn2]
      field_simp
      ring
    -- the homogeneous part
    have hGhom : ∀ (c : ℝ) (u : E), 0 ≤ c → G n ω (c • u) = c * G n ω u := by
      intro c u hc
      simp only [hG, normDirDeriv_smul _ _ hc, ← smul_neg, meanNormDirDeriv_smul _ hc, hψ]
      rw [← Finset.mul_sum]
      ring
    have hGlip : ∀ a b, |G n ω a - G n ω b| ≤ 2 * ‖a - b‖ := by
      intro a b
      have h1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, normDirDeriv (Z i) a -
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, normDirDeriv (Z i) b| ≤ ‖a - b‖ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hnpos)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_pos.2 hnpos).le).trans ?_
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          abs_normDirDeriv_sub_le (Z i) a b) (inv_pos.2 hnpos).le).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      have h2 := abs_meanNormDirDeriv_sub_le (μ := μ) hYm (-a) (-b)
      rw [neg_sub_neg, norm_sub_rev] at h2
      have : G n ω a - G n ω b = ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, normDirDeriv (Z i) a -
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, normDirDeriv (Z i) b) - (ψ (-a) - ψ (-b)) := by
        simp only [hG, hZ]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      linarith
    have hGb := abs_le_norm_mul_of_homogeneous hGhom (by norm_num : (0 : ℝ) ≤ 2) hGlip hW (-vv)
    rw [norm_neg] at hGb
    -- the remainder part
    have hRb : (n : ℝ)⁻¹ * R ≤ ‖vv‖ * (ε⁻¹ * ∑ w ∈ W, (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, r w (Z i) + 2 * δ₀) := by
      have hb : ∀ i, normDirRemainder (Z i) vv ≤ ‖vv‖ * (ε⁻¹ * ∑ w ∈ W, r w (Z i) + 2 * δ₀) :=
        fun i => normDirRemainder_le_net hW hε (Z i) hvε
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hb i
      rw [← hR, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at this
      have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hnpos
      have h' := mul_le_mul_of_nonneg_left this hninv.le
      calc (n : ℝ)⁻¹ * R ≤ (n : ℝ)⁻¹ * (‖vv‖ * (ε⁻¹ * ∑ w ∈ W, ∑ i ∈ Finset.range n, r w (Z i) +
            n * (2 * δ₀))) := h'
        _ = _ := by
            rw [← Finset.mul_sum]
            field_simp
    have hR0 : 0 ≤ (n : ℝ)⁻¹ * R :=
      mul_nonneg (inv_pos.2 hnpos).le (Finset.sum_nonneg fun i _ => normDirRemainder_nonneg _ _)
    change |s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - δ) -
        (s⁻¹ * (∑ k ∈ Finset.range n, ‖X k ω - m‖ - n * δ) +
          ψ ((Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - m)))| ≤ s * ‖vv‖ * A n ω
    rw [hT, abs_mul, abs_of_pos hs0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    have hAeq : A n ω = (∑ w ∈ W, |G n ω w| + 2 * δ₀) +
        (ε⁻¹ * ∑ w ∈ W, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r w (Z i) + 2 * δ₀) := rfl
    rw [hAeq, mul_add]
    calc |G n ω (-vv) + (n : ℝ)⁻¹ * R| ≤ |G n ω (-vv)| + (n : ℝ)⁻¹ * R := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg hR0]
      _ ≤ _ := add_le_add hGb hRb

end Remainder

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convergence in distribution depends on the limit only through its law. -/
private theorem tendstoInDistribution_of_map_eq {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {Y : ℕ → Ω → F} {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Z₁ : Ω₁ → F} {Z₂ : Ω₂ → F}
    (h : TendstoInDistribution Y atTop Z₁ (fun _ => μ) P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (heq : P₂.map Z₂ = P₁.map Z₁) :
    TendstoInDistribution Y atTop Z₂ (fun _ => μ) P₂ where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ₂
  tendsto := by
    have : (P₂.map Z₂).toProbabilityMeasure =
        (P₁.map Z₁).toProbabilityMeasure := Subtype.ext heq
    rw [this]
    exact h.tendsto

/-- The coordinate functionals of the standard basis of `E`. -/
private noncomputable def coordFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((Module.finBasis ℝ E).equivFunL : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coordFun_apply (j : Fin (Module.finrank ℝ E)) (x : E) :
    coordFun E j x = (Module.finBasis ℝ E).repr x j := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem sum_coordFun_smul (x : E) :
    ∑ j, coordFun E j x • Module.finBasis ℝ E j = x := by
  simp only [coordFun_apply]
  exact (Module.finBasis ℝ E).sum_repr x

/-- The functions whose empirical process is the joint vector
`(𝔾ₙ ‖· − m‖, n^{-1/2} ∑ (Xᵢ − m))` in coordinates. -/
private noncomputable def madFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : E) (j : Fin (Module.finrank ℝ E + 1)) : E → ℝ :=
  Fin.cases (motive := fun _ => E → ℝ) (fun x => ‖x - m‖) (fun i x => coordFun E i (x - m)) j

/-- The linear map from coordinates back to `ℝ × E`. -/
private noncomputable def madMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)) →L[ℝ] ℝ × E :=
  (EuclideanSpace.proj 0).prod
    (∑ i : Fin (Module.finrank ℝ E), (EuclideanSpace.proj i.succ).smulRight
      (Module.finBasis ℝ E i))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem madMap_apply (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) :
    madMap E w = (w 0, ∑ i : Fin (Module.finrank ℝ E), w i.succ • Module.finBasis ℝ E i) := by
  simp [madMap]

private theorem measurable_madFun (m : E) (j : Fin (Module.finrank ℝ E + 1)) :
    Measurable (madFun E m j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (measurable_id.sub_const m).norm
  · exact (coordFun E i).continuous.measurable.comp (measurable_id.sub_const m)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem memLp_madFun {X : Ω → E} (hX2 : MemLp X 2 μ) (j : Fin (Module.finrank ℝ E + 1)) :
    MemLp (madFun E μ[X] j ∘ X) 2 μ := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (hX2.sub (memLp_const _)).norm
  · exact (coordFun E i).comp_memLp' (hX2.sub (memLp_const _))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The sum `∑ⱼ tⱼ fⱼ(x)` for `tⱼ = L(T eⱼ)` is `L(‖x − m‖, x − m)`. -/
private theorem sum_madMap_mul_madFun (L : StrongDual ℝ (ℝ × E)) (m x : E) :
    ∑ j, (L.comp (madMap E)) (EuclideanSpace.single j 1) * madFun E m j x =
      L (‖x - m‖, x - m) := by
  rw [Fin.sum_univ_succ]
  have h0 : madMap E (EuclideanSpace.single 0 (1 : ℝ)) = (1, 0) := by
    rw [madMap_apply]
    simp [Fin.succ_ne_zero]
  have hs : ∀ i : Fin (Module.finrank ℝ E),
      madMap E (EuclideanSpace.single i.succ (1 : ℝ)) = (0, Module.finBasis ℝ E i) := by
    intro i
    rw [madMap_apply]
    simp [(Fin.succ_ne_zero i).symm, Finset.sum_ite_eq', Fin.succ_inj]
  simp only [ContinuousLinearMap.comp_apply, h0, hs, madFun, Fin.cases_zero, Fin.cases_succ]
  have hx : (‖x - m‖, x - m) = ‖x - m‖ • ((1 : ℝ), (0 : E)) +
      ∑ i, coordFun E i (x - m) • ((0 : ℝ), Module.finBasis ℝ E i) := by
    have : ∑ i, coordFun E i (x - m) • ((0 : ℝ), Module.finBasis ℝ E i) = (0, x - m) := by
      rw [Prod.ext_iff]
      refine ⟨by simp [Prod.fst_sum], ?_⟩
      rw [Prod.snd_sum]
      simpa using sum_coordFun_smul (x - m)
    rw [this]
    ext <;> simp
  rw [hx, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The characteristic functional of the joint Gaussian limit. -/
private theorem charFunDual_map_madMap {X : Ω → E} (hX2 : MemLp X 2 μ)
    (L : StrongDual ℝ (ℝ × E)) :
    charFunDual ((multivariateGaussian 0 (empiricalCovMatrix μ (fun _ => X)
        (madFun E μ[X]))).map (madMap E)) L =
      Complex.exp (-(Var[fun ω => L (‖X ω - μ[X]‖, X ω - μ[X]); μ] : ℂ) / 2) := by
  have h2 : ∀ j, MemLp (madFun E μ[X] j ∘ (fun _ : ℕ => X) 0) 2 μ := memLp_madFun hX2
  have hS := posSemidef_empiricalCovMatrix (X := fun _ : ℕ => X) h2
  set t := (InnerProductSpace.toDual ℝ _).symm (L.comp (madMap E)) with ht
  rw [charFunDual_map, ← charFun_toDual_symm_eq_charFunDual, ← ht,
    charFun_multivariateGaussian hS, dotProduct_empiricalCovMatrix_mulVec (X := fun _ : ℕ => X) h2]
  have htj : ∀ j, t j = (L.comp (madMap E)) (EuclideanSpace.single j 1) := by
    intro j
    have h1 := EuclideanSpace.inner_single_right j (1 : ℝ) t
    have h' : inner ℝ t (EuclideanSpace.single j (1 : ℝ)) =
        (L.comp (madMap E)) (EuclideanSpace.single j 1) := by
      rw [ht]; exact InnerProductSpace.toDual_symm_apply
    rw [h'] at h1
    simp only [one_mul, conj_trivial] at h1
    exact h1.symm
  have hsum : ∀ ω, ∑ j, t j * madFun E μ[X] j (X ω) = L (‖X ω - μ[X]‖, X ω - μ[X]) := by
    intro ω
    simp_rw [htj]
    exact sum_madMap_mul_madFun L μ[X] (X ω)
  simp only [hsum, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- **Existence of the joint Gaussian law.** For `X ∈ L₂` in a finite-dimensional normed space
there is a (centred) Gaussian probability measure `ν` on `ℝ × E` with characteristic functional
`L ↦ exp(−Var(L(‖X − EX‖, X − EX))/2)`, i.e. the law of a centred Gaussian vector with the
covariance of `(‖X − EX‖, X − EX)`. It is unique (`Measure.ext_of_charFunDual`). -/
theorem exists_isGaussian_charFunDual_normSub {X : Ω → E} (hX2 : MemLp X 2 μ) :
    ∃ ν : Measure (ℝ × E), IsGaussian ν ∧ ∀ L : StrongDual ℝ (ℝ × E),
      charFunDual ν L = Complex.exp (-(Var[fun ω => L (‖X ω - μ[X]‖, X ω - μ[X]); μ] : ℂ) / 2) :=
  ⟨_, inferInstance, charFunDual_map_madMap hX2⟩

/-- **Problem 3.13.4 (ii)–(iii) without differentiability of the norm** (p. 584). Let
`X₁, X₂, …` be i.i.d. random vectors in a finite-dimensional real normed space `E` (any norm;
the book: `ℝ^d` with an `ℓ_p` norm, `d, p ∈ ℕ`) with `E‖X₁‖² < ∞`, mean
`μ₀ = EX₁`, and let `Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖`. Let `ν` be the centred Gaussian law on `ℝ × E`
with the covariance of `(‖X₁ − μ₀‖, X₁ − μ₀)` (given by its characteristic functional; it
exists by `exists_isGaussian_charFunDual_normSub`). Then
`√n (Dₙ − E‖X₁ − μ₀‖) ⇝ G + ψ(Z)`, `(G, Z) ~ ν`,
where `ψ(h) = E φ'(X₁ − μ₀; −h)` (`meanNormDirDeriv`) is built from the one-sided directional
derivative `φ'` of the norm (`normDirDeriv`). No differentiability of the norm at `X₁ − μ₀` is
assumed; `ψ` is positively homogeneous and Lipschitz, and linear when the norm is almost surely
differentiable at `X₁ − μ₀` (`meanNormDirDeriv_eq_neg_integral_fderiv`; that the limit is then
normal is not formalized here). -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ν : Measure (ℝ × E)} [IsProbabilityMeasure ν]
    (hν : ∀ L : StrongDual ℝ (ℝ × E), charFunDual ν L =
      Complex.exp (-(Var[fun ω => L (‖X 0 ω - μ[X 0]‖, X 0 ω - μ[X 0]); μ] : ℂ) / 2)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop (fun p : ℝ × E => p.1 + meanNormDirDeriv μ (fun ω => X 0 ω - μ[X 0]) p.2)
      (fun _ => μ) ν := by
  set m := μ[X 0] with hm
  set δ := μ[fun ω => ‖X 0 ω - m‖] with hδ
  set ψ := meanNormDirDeriv μ (fun ω => X 0 ω - m) with hψ
  have hYm : Measurable fun ω => X 0 ω - m := (hX 0).sub_const m
  set f := madFun E m with hf
  have hfm : ∀ j, Measurable (f j) := measurable_madFun m
  have h2 : ∀ j, MemLp (f j ∘ X 0) 2 μ := memLp_madFun hX2
  set S := empiricalCovMatrix μ X f with hS
  set Φ : ℝ × E → ℝ := fun p => p.1 + ψ p.2 with hΦ
  have hΦc : Continuous Φ := continuous_fst.add ((continuous_meanNormDirDeriv hYm).comp
    continuous_snd)
  have hclt := tendstoInDistribution_empiricalVec hfm h2 hind hid
  have h1 := hclt.continuous_comp (hΦc.comp (madMap E).continuous)
  -- identify the limit law
  have hνeq : ν = (multivariateGaussian 0 S).map (madMap E) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [hν L]
    exact (charFunDual_map_madMap (X := X 0) hX2 L).symm
  have h1' : TendstoInDistribution (fun n => (Φ ∘ madMap E) ∘ empiricalVec μ X f n) atTop Φ
      (fun _ => μ) ν := by
    refine tendstoInDistribution_of_map_eq h1 hΦc.measurable.aemeasurable ?_
    rw [hνeq, Measure.map_map hΦc.measurable (madMap E).continuous.measurable]
    rfl
  -- the empirical vector mapped back to `ℝ × E`
  have hcoord0 : ∀ i, μ[fun ω => coordFun E i (X 0 ω - m)] = 0 := by
    intro i
    show ∫ ω, coordFun E i (X 0 ω - m) ∂μ = 0
    rw [(coordFun E i).integral_comp_comm (φ := fun ω => X 0 ω - m)
      ((hX2.sub (memLp_const m)).integrable one_le_two),
      integral_sub (hX2.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self, map_zero]
  have hvec : ∀ n ω, madMap E (empiricalVec μ X f n ω) =
      ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, ‖X k ω - m‖ - n * δ),
        (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - m)) := by
    intro n ω
    rw [madMap_apply]
    simp only [empiricalVec, PiLp.toLp_apply, hf, madFun, Fin.cases_zero, Fin.cases_succ,
      Function.comp_def]
    refine Prod.ext rfl ?_
    simp only [hcoord0, mul_zero, sub_zero]
    calc ∑ i, ((Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, coordFun E i (X k ω - m)) •
          Module.finBasis ℝ E i
        = ∑ i, (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n,
            coordFun E i (X k ω - m) • Module.finBasis ℝ E i :=
          Finset.sum_congr rfl fun i _ => by rw [mul_smul, Finset.sum_smul]
      _ = (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n,
            ∑ i, coordFun E i (X k ω - m) • Module.finBasis ℝ E i := by
          rw [← Finset.smul_sum, Finset.sum_comm]
      _ = _ := by simp_rw [sum_coordFun_smul]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Φ h1' ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_norm]
    intro κ hκ
    have := tendsto_measure_le_abs_meanAbsDev_sub_dir hX hX2 hind hid hκ
    refine this.congr fun n => ?_
    congr 1
    ext ω
    simp only [Pi.sub_apply, Function.comp_apply, hvec, Real.norm_eq_abs, hΦ, hψ, Pi.zero_apply,
      sub_zero, mem_ofPred_eq]
    exact Iff.rfl
  · refine Measurable.aemeasurable ?_
    refine measurable_const.mul ((measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ =>
      ((hX i).sub ((Finset.measurable_sum (Finset.range n) fun k _ => hX k).const_smul (n : ℝ)⁻¹)).norm)).sub
      measurable_const)

end Limit

section RealLine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_signType_real : Measurable fun x : ℝ => (SignType.sign x : ℝ) := by
  have : (fun x : ℝ => (SignType.sign x : ℝ)) = fun x => fderiv ℝ (fun u : ℝ => ‖u‖) x 1 :=
    funext fun x => by rw [fderiv_norm_real_apply, mul_one]
  rw [this]
  exact measurable_fderiv_apply_const ℝ _ 1

/-- The directional derivative of `|·|` on `ℝ`: `φ'(y; v) = sign(y) v` for `y ≠ 0` and
`φ'(0; v) = |v|`. -/
theorem normDirDeriv_real (y v : ℝ) :
    normDirDeriv y v = (SignType.sign y : ℝ) * v + ({0} : Set ℝ).indicator (fun _ => |v|) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h := tendsto_normSlope_normDirDeriv (0 : ℝ) v
    have hc : Tendsto (fun t : ℝ => (‖(0 : ℝ) + t • v‖ - ‖(0 : ℝ)‖) / t) (𝓝[>] 0) (𝓝 |v|) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, norm_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      field_simp
    rw [tendsto_nhds_unique h hc]
    simp
  · have hd : DifferentiableAt ℝ (fun u : ℝ => ‖u‖) y := by
      have habs : (fun u : ℝ => ‖u‖) = fun u => |u| := funext fun u => Real.norm_eq_abs u
      rw [habs]
      exact differentiableAt_abs hy
    rw [normDirDeriv_eq_fderiv hd, fderiv_norm_real_apply,
      Set.indicator_of_notMem (by simpa using hy), add_zero]

/-- On `ℝ`, `ψ(h) = −s h + q |h|` with `s = E sign(Y)` and `q = P(Y = 0)`. -/
theorem meanNormDirDeriv_real {Y : Ω → ℝ} (hY : Measurable Y) (h : ℝ) :
    meanNormDirDeriv μ Y h = -(μ[fun ω => (SignType.sign (Y ω) : ℝ)] * h) +
      μ.real {ω | Y ω = 0} * |h| := by
  have hsm : Measurable fun ω => (SignType.sign (Y ω) : ℝ) := measurable_signType_real.comp hY
  have hsi : Integrable (fun ω => (SignType.sign (Y ω) : ℝ)) μ :=
    Integrable.of_bound hsm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rcases lt_trichotomy (Y ω) 0 with h | h | h <;> simp [h])
  have hset : MeasurableSet {ω | Y ω = 0} := hY (measurableSet_singleton 0)
  have hind : Integrable (fun ω => ({0} : Set ℝ).indicator (fun _ => |-h|) (Y ω)) μ := by
    have : (fun ω => ({0} : Set ℝ).indicator (fun _ => |-h|) (Y ω)) =
        {ω | Y ω = 0}.indicator (fun _ => |h|) := by
      ext ω; by_cases hω : Y ω = 0 <;> simp [hω, Set.indicator]
    rw [this]
    exact (integrable_const _).indicator hset
  simp only [meanNormDirDeriv, normDirDeriv_real]
  rw [integral_add (hsi.mul_const _) hind, integral_mul_const]
  have : (fun ω => ({0} : Set ℝ).indicator (fun _ => |-h|) (Y ω)) =
      {ω | Y ω = 0}.indicator (fun _ => |h|) := by
    ext ω; by_cases hω : Y ω = 0 <;> simp [hω, Set.indicator]
  rw [this, integral_indicator_const _ hset, smul_eq_mul]
  ring

/-- **Problem 3.13.4 (ii) with an atom at the mean** (`d = p = 1`, p. 584). For i.i.d. real
`X₁, X₂, …` with `EX₁² < ∞` and no further assumption,
`√n (Dₙ − E|X₁ − μ₀|) ⇝ G − sZ + q|Z|`, `(G, Z) ~ ν`,
where `ν` is the centred Gaussian law on `ℝ²` with the covariance of `(|X₁ − μ₀|, X₁ − μ₀)`,
`s = E sign(X₁ − μ₀)` and `q = P(X₁ = μ₀)`. When `q > 0` (an atom at the mean) the term
`q|Z|` makes the limit non-normal in general (not formalized); when `q = 0` the normal limit is
`tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real` (the identification of the two limits is not
formalized). -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real_dir {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ L : StrongDual ℝ (ℝ × ℝ), charFunDual ν L =
      Complex.exp (-(Var[fun ω => L (|X 0 ω - μ[X 0]|, X 0 ω - μ[X 0]); μ] : ℂ) / 2)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |X i ω - (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω| - μ[fun ω => |X 0 ω - μ[X 0]|]))
      atTop (fun p : ℝ × ℝ => p.1 - μ[fun ω => (SignType.sign (X 0 ω - μ[X 0]) : ℝ)] * p.2 +
        μ.real {ω | X 0 ω = μ[X 0]} * |p.2|) (fun _ => μ) ν := by
  have hν' : ∀ L : StrongDual ℝ (ℝ × ℝ), charFunDual ν L =
      Complex.exp (-(Var[fun ω => L (‖X 0 ω - μ[X 0]‖, X 0 ω - μ[X 0]); μ] : ℂ) / 2) := by
    intro L; simp only [Real.norm_eq_abs]; exact hν L
  have h := tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir hX hX2 hind hid hν'
  have hfun : (fun p : ℝ × ℝ => p.1 + meanNormDirDeriv μ (fun ω => X 0 ω - μ[X 0]) p.2) =
      fun p : ℝ × ℝ => p.1 - μ[fun ω => (SignType.sign (X 0 ω - μ[X 0]) : ℝ)] * p.2 +
        μ.real {ω | X 0 ω = μ[X 0]} * |p.2| := by
    funext p
    rw [meanNormDirDeriv_real ((hX 0).sub_const _)]
    have : {ω | X 0 ω - μ[X 0] = 0} = {ω | X 0 ω = μ[X 0]} := by
      ext ω; simp [sub_eq_zero]
    rw [this]
    ring
  rw [hfun] at h
  simpa [Real.norm_eq_abs, smul_eq_mul] using h

end RealLine

section ThreePoint

/-- The uniform law on `{−1, 0, 1}`. -/
noncomputable def threePointLaw : Measure ℝ :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure threePointLaw := by
  constructor
  simp only [threePointLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_threePointLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂threePointLaw = (f (-1) + f 0 + f 1) / 3 := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (by simp)
  rw [threePointLaw, integral_smul_measure, integral_add_measure ((hi _).add_measure (hi _))
    (hi _), integral_add_measure (hi _) (hi _), integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, smul_eq_mul]
  norm_num
  ring

theorem threePointLaw_singleton_zero : threePointLaw.real {0} = 1 / 3 := by
  simp only [measureReal_def, threePointLaw, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  simp [Set.indicator]

theorem memLp_id_threePointLaw : MemLp id 2 threePointLaw := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  have hset : MeasurableSet {x : ℝ | ¬ ‖id x‖ ≤ 1} :=
    (measurableSet_le measurable_id.norm measurable_const).compl
  rw [ae_iff]
  simp only [threePointLaw, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hset,
    smul_eq_mul]
  simp [Set.indicator]

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real_dir` with an atom at
the mean.** For the canonical i.i.d. sample `Xᵢ(ω) = ωᵢ` from the uniform law on `{−1, 0, 1}`
(mean `0`, `E|X₁| = 2/3`, `P(X₁ = 0) = 1/3`, so the norm is not almost surely differentiable at
`X₁ − μ₀`), there is a centred Gaussian `ν` on `ℝ²` with the covariance of `(|X₁|, X₁)`, and
`√n (Dₙ − 2/3) ⇝ G + |Z|/3` with `(G, Z) ~ ν`. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_threePoint :
    ∃ ν : Measure (ℝ × ℝ), ∃ _ : IsGaussian ν, (∀ L : StrongDual ℝ (ℝ × ℝ), charFunDual ν L =
      Complex.exp (-(Var[fun ω : ℕ → ℝ => L (|ω 0|, ω 0);
        Measure.infinitePi fun _ : ℕ => threePointLaw] : ℂ) / 2)) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ω i - (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k| -
          2 / 3)) atTop (fun p : ℝ × ℝ => p.1 + |p.2| / 3)
        (fun _ => Measure.infinitePi fun _ : ℕ => threePointLaw) ν := by
  set P := Measure.infinitePi fun _ : ℕ => threePointLaw with hP
  have hmap : ∀ i, P.map (fun ω : ℕ → ℝ => ω i) = threePointLaw := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => threePointLaw) i).map_eq
  have hXm : ∀ i, Measurable fun ω : ℕ → ℝ => ω i := fun i => measurable_pi_apply i
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) P P := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hmap, hmap]⟩
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => threePointLaw) (X := fun _ x => x)
      fun _ => measurable_id
  have hX2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 P := by
    have := memLp_id_threePointLaw
    rw [← hmap 0] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hXm 0).aemeasurable).1 this
  have hint : ∀ g : ℝ → ℝ, Measurable g → ∫ ω, g (ω 0) ∂P = (g (-1) + g 0 + g 1) / 3 := by
    intro g hg
    rw [← integral_threePointLaw, ← hmap 0,
      integral_map (hXm 0).aemeasurable hg.aestronglyMeasurable]
  have hmean : P[fun ω : ℕ → ℝ => ω 0] = 0 := by
    show ∫ ω, id (ω 0) ∂P = 0
    rw [hint id measurable_id]; norm_num
  have habs : P[fun ω : ℕ → ℝ => |ω 0 - 0|] = 2 / 3 := by
    rw [hint (fun x => |x - 0|) (by fun_prop)]; norm_num
  have hsign : P[fun ω : ℕ → ℝ => (SignType.sign (ω 0 - 0) : ℝ)] = 0 := by
    have hsm : Measurable fun x : ℝ => (SignType.sign (x - 0) : ℝ) := by
      simp only [sub_zero]
      exact measurable_signType_real
    rw [hint _ hsm]; norm_num
  have hatom : P.real {ω : ℕ → ℝ | ω 0 = 0} = 1 / 3 := by
    rw [← threePointLaw_singleton_zero, ← hmap 0,
      map_measureReal_apply (hXm 0) (measurableSet_singleton 0)]
    rfl
  obtain ⟨ν, hνG, hν⟩ := exists_isGaussian_charFunDual_normSub (μ := P) hX2
  have : IsProbabilityMeasure ν := hνG.toIsProbabilityMeasure
  refine ⟨ν, hνG, fun L => ?_, ?_⟩
  · rw [hν L, hmean]
    simp only [Real.norm_eq_abs, sub_zero]
    rfl
  have hν' : ∀ L : StrongDual ℝ (ℝ × ℝ), charFunDual ν L = Complex.exp
      (-(Var[fun ω : ℕ → ℝ => L (|ω 0 - P[fun ω : ℕ → ℝ => ω 0]|,
        ω 0 - P[fun ω : ℕ → ℝ => ω 0]); P] : ℂ) / 2) := by
    intro L; rw [hν L]; simp only [Real.norm_eq_abs]
  have h := tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real_dir
    (X := fun i (ω : ℕ → ℝ) => ω i) hXm hX2 hind hid hν'
  simp only [hmean] at h
  rw [habs, hsign, hatom] at h
  have hfun : (fun p : ℝ × ℝ => p.1 - 0 * p.2 + 1 / 3 * |p.2|) = fun p => p.1 + |p.2| / 3 :=
    funext fun p => by ring
  rw [hfun] at h
  exact h

end ThreePoint

section PiLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, NormedSpace ℝ (β i)] [∀ i, FiniteDimensional ℝ (β i)]
  [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Problem 3.13.4 (iii) for every `ℓ_p` norm, `1 ≤ p ≤ ∞`, without differentiability**
(p. 584): `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir` on `PiLp p β` (the book: `ℝ^d`
with the `ℓ_p` norm, `p ∈ ℕ`; `p = ∞` goes beyond the book). This covers `p = 1` and
`p = ∞`, where the norm fails to be differentiable on coordinate hyperplanes, respectively on
ties among the largest absolute coordinates, and no condition on the law of `X₁ − μ₀`
relative to these sets is needed. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_dir {X : ℕ → Ω → PiLp p β}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ν : Measure (ℝ × PiLp p β)}
    [IsProbabilityMeasure ν]
    (hν : ∀ L : StrongDual ℝ (ℝ × PiLp p β), charFunDual ν L =
      Complex.exp (-(Var[fun ω => L (‖X 0 ω - μ[X 0]‖, X 0 ω - μ[X 0]); μ] : ℂ) / 2)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop (fun q : ℝ × PiLp p β => q.1 + meanNormDirDeriv μ (fun ω => X 0 ω - μ[X 0]) q.2)
      (fun _ => μ) ν :=
  tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir hX hX2 hind hid hν

end PiLp

end RandomEmpirical

end EmpiricalProcess
