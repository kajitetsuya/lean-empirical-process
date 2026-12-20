/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.QuasiHadamardRiskKusuoka

/-!
# Quasi-Hadamard derivative of risk functionals with a compact Kusuoka family: kinks that sweep

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15).
Encodings as in `Literature/QuasiHadamardRiskKusuoka.lean`: `distortionFunctional ν g b F =
∫ (g(F(x)) − b(x)) dν(x)`, increments `weightedEmbedOf w e`, `h ↦ w e(h)`, along a bounded
measurable evaluation `e` (`IsBoundedEval`), `concaveDirDeriv g a v = g′(a+) v⁺ − g′(a−) v⁻`, and
`supDirDeriv x w = lim_{ε ↓ 0} sup {w_i | x_i ≥ sup x − ε}`.

## The source

KSZ15, Theorem 2.4 (p. 28): under Assumptions 2.1 and 2.3, `R_ρ = sup_{g ∈ 𝒢_ρ} R_g` (compact
Kusuoka set `𝒢_ρ`, Theorem 2.2) is quasi-Hadamard differentiable at `F₀` with derivative (7)
`v ↦ lim_{ε ↓ 0} sup_{g ∈ 𝒢_ρ(F₀, ε)} ∫ g′(F₀(x)) v(x) dx` and, under an extra integrability
condition, (8) `v ↦ sup_{g ∈ 𝒢_ρ(F₀)} ∫ g′(F₀(x)) v(x) dx`. Assumption 2.3 (a) (p. 28): `F₀` is
continuously differentiable with strictly positive derivative on `(F₀^→(0), F₀^←(1))` outside a
finite set. The proof (Section 4.3, pp. 36–41) shows that the difference quotients of
`g ↦ R_g` converge uniformly over `𝒢_ρ` (formula (24)), splitting `g = g_k + (g − g_k)` with
`g_k′ = g′ 1_{[t_k, 1 − t_k]}` (Steps 1–4): Step 2 writes the `g_k` part through quantile
functions and uses the Hadamard differentiability of the quantile map (A. W. van der Vaart,
*Asymptotic Statistics*, 1998, Lemma 21.4 (i), p. 307), Steps 3–4 bound the remainder with the
change of variables `y = F₀⁻¹(s)`. Assumption 2.3 (a) is what lets the kinks of the `g ∈ 𝒢_ρ`
sweep an interval of levels, as for `g_c(u) = min(u/c, 1)`, `c ∈ [α, β]`.

## Main declarations

* `countable_setOf_distortionLeftDeriv_ne_rightDeriv`: a concave nondecreasing `g` on `[0, 1]`
  has at most countably many kinks in `(0, 1)`.
* `exists_eventually_slope_near_of_tendsto`, `tendsto_distortionDerivs_of_tendsto`,
  `tendsto_quot_sub_concaveDirDeriv_of_tendsto`: if `G_n → g` pointwise on `[0, 1]` (concave,
  nondecreasing) and `a ∈ (0, 1)` is not a kink of the limit `g`, then the slopes of `G_n` near
  `a`, the one-sided derivatives `G_n′(a±)` and the directional difference quotients of `G_n` at
  `a` converge to `g′(a)`, although the kinks of the `G_n` may approach `a` (KSZ15, (19)–(21),
  pp. 35–36, made uniform over slopes and sequences).
* `ae_lt_one_and_smooth_of_level`: the **level-set condition**
  `ν {x | F x = s, w x ≠ 0} = 0` for every `s ∈ (0, 1]` makes `0 < F < 1` and `F` a non-kink of
  any fixed concave `g`, a.e. on `{w ≠ 0}`.
  `volume_setOf_eq_and_ne_zero_of_hasDerivAt_pos`: **KSZ15, Assumption 2.3 (a), implies the
  level-set condition** on any interval `I` off which `w` vanishes, bounded or not (even with a
  countable exceptional set and without continuity of the derivative;
  `strictMonoOn_of_hasDerivAt_pos`), and `measure_setOf_eq_and_ne_zero_of_injOn` for
  any measure without atoms and `F` injective where `w ≠ 0`.
* `tendsto_quot_sub_integral_concaveDirDeriv_of_tendsto` and
  `tendstoUniformly_quot_distortionFunctional_concave_of_level`: under the level-set condition,
  the difference quotients of `R_{g_i}` converge uniformly over a sequentially compact family
  (the analogue of KSZ15, (24)–(25)).
* `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_of_level` (**KSZ15, Theorem 2.4,
  (7)**) and `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax_of_level`
  (**(8)**), for compact families, with the level-set condition in place of Assumption 2.3 (a).
* Non-vacuity: `quasiHadamardDirDiff_iSup_tentDistortion_uniformCDF`: the AVaR-type family
  `g_c(u) = u + (1/4) min(u/c, (1 − u)/(1 − c))`, `c ∈ [1/2, 3/4]` (a mixture of the mean and
  `AV@R` at level `c`, kink at `c`), at the uniform distribution function, where every index is
  active (`distortionOfCDF_tentDistortion_uniformCDF`), with the non-linear derivative
  `h ↦ max(7h/8, 13h/16)` along `h · 1_{(−∞, 5/8]}`; for `h > 0` it is attained only at the
  interior index `c = 5/8` (`tentDistortion_fiveEighths_lt`), whose kink is the endpoint of the
  support `(0, 5/8]` of the direction, while the kinks of `g_c`, `c ∈ (1/2, 5/8)`, lie inside it.
  `not_continuous_distortionRightDeriv_tentDistortion` and
  `not_ae_continuous_distortionDerivs_tentDistortion`: the continuity of `c ↦ g_c′(x±)` assumed by
  `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval` fails for every
  `x ∈ (1/2, 3/4)`, so its hypothesis fails and this family is outside that theorem.

## Generality relative to the source, and deviations

* **Route.** The uniformity over the family is not proved by KSZ15's quantile route (Steps 2–4).
  Instead, along any sequence of indices, sequential compactness gives a subsequence along which
  `g_{i_n} → g_{i*}` pointwise; at every `x` with `F(x)` not a kink of the limit `g_{i*}` the
  difference quotients converge to the right limit by the monotonicity of slopes of concave
  functions (KSZ15's own argument for Lemma 4.1 (i), (19)–(21)), and dominated convergence with
  the slope bound finishes. The level-set condition makes the exceptional `x` null, since `g_{i*}`
  has countably many kinks. No quantile functions, change of variables, truncation `g_k` or
  continuity of the increments is used.
* **Hypotheses.** KSZ15's Assumption 2.3 (a) is replaced by the level-set condition, which it
  implies (`volume_setOf_eq_and_ne_zero_of_hasDerivAt_pos`), and which allows any measure space,
  weight and reference function `b`, distribution functions with jumps or with vanishing
  derivative, increments with jumps (bounded measurable evaluations), arbitrary tangent sets, and
  no differentiability of the `g_i` (one-sided derivatives; under the level-set condition the
  derivative integrand is `g_i′(F(x)) v(x)` a.e. for each `i`, so the derivatives are KSZ15's (7)
  and (8)). It excludes `F` flat at a level `s ∈ (0, 1)` on a set of positive `|w| ν`-measure,
  which the theorems of `Literature/QuasiHadamardRiskKusuoka.lean` allow under continuity in `i`
  of the one-sided derivatives; neither set of hypotheses implies the other. Mass of `|w| ν` at
  `F = 1` is excluded (KSZ15: the weight vanishes there).
* The index set is a sequentially compact space for (7) and a compact first countable space for
  (8) (KSZ15: compact in the uniform metric, Theorem 2.2 (i)), with `i ↦ g_i(u)` continuous for
  each `u ∈ [0, 1]`. As in `Literature/QuasiHadamardRiskKusuoka.lean`, the Kusuoka representation
  (KSZ15, Theorem 2.2) and Assumption 2.1 are not formalized, the domination
  `|w| distortionSlope g_i γ ∘ F ≤ Φ` stands for Assumption 2.3 (b) with Theorem 2.2 (ii), and the
  supremum-map step (KSZ15 cite W. Römisch, 2004, Proposition 1) is the proved
  `QuasiHadamardDirDiff.iSup`. In (8), the continuity of
  `i ↦ ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν` (KSZ15, Lemma 4.1 (i), p. 35) is proved from
  the level-set condition.
* The witness has a one-dimensional direction space, so its derivative is that of the
  two-element family `{g_{1/2}, g_{5/8}}`; a witness whose derivative is not that of any finite
  subfamily is not formalized.

## Source issues in KSZ15, Section 4.3, Step 2 (p. 39), checked on the rendered pages

* **Sign misprint.** The display `a_{n,k}(g) = ∫_0^1 ((F₀ + h_n v_n)^←(t) − F₀^←(t))/h_n dg_k(t)`
  has the wrong sign: for the left-continuous inverse (KSZ15, p. 27),
  `∫ (g(F₁(x)) − g(F₂(x))) dx = ∫_0^1 (F₂^←(t) − F₁^←(t)) dg(t)` (check: `F₁ = 1_{[0,∞)}`,
  `F₂ = 1_{[1,∞)}`, `g = id` give `1` on the left and `−1` with KSZ15's order). The same reversed
  order is used in the bound that follows, and
  `(F₀^←(t) − (F₀ + h v)^←(t))/h → v(F₀^←(t))/F₀′(F₀^←(t))` (van der Vaart, Lemma 21.4,
  derivative `h ↦ −(h/f) ∘ F⁻¹`), so the argument is consistent once both differences are
  reversed. The cited identity is KSZ15's reference [6] (Belomestny and
  Krätschmer, 2012), Lemma A.1, of which no copy was consulted.
* **Gap.** After the reduction to `r = 0` (p. 38), the distribution functions
  `F₀,ᵢ = F₀ 1_{[aᵢ, aᵢ₊₁)} + 1_{[aᵢ₊₁, ∞)}` have an atom of mass `F₀(aᵢ)` at the lower end `aᵢ`
  for `i ≥ 1` and a jump to `1` at the upper end `aᵢ₊₁` for `i < r`, and `vᵢ = v 1_{[aᵢ, aᵢ₊₁)}`
  jumps at `aᵢ`; already for `r = 0`, `F₀` may have atoms at `F₀^→(0)` and `F₀^←(1)`. Van der
  Vaart's Lemma 21.4 (i) (checked on p. 307) needs `F` continuously differentiable with positive
  derivative on `[F⁻¹(p₁) − ε, F⁻¹(p₂) + ε]` and continuous limits, which fails once
  `[t_k, 1 − t_k]` meets the level of an atom, and the claimed uniform convergence on
  `[t_k, 1 − t_k]` is then false. With `F₀` continuously differentiable with positive derivative
  `f` near `aᵢ`, `F₀` (hence `v`) continuous at `aᵢ` and `v(aᵢ) = 1`: on `[t_k, F₀(aᵢ))` both
  quantiles of `F₀,ᵢ` and `F₀,ᵢ + h vᵢ` equal `aᵢ` for small `h`, so the quotient is `0` while
  the claimed limit `v(aᵢ)/F₀′(aᵢ) = 1/f` is not; and for `t ∈ (F₀(aᵢ), F₀(aᵢ) + h)` the
  perturbed quantile is still `aᵢ`, so the quotient at `t = F₀(aᵢ) + h/2` is about `1/(2f)`.
  Likewise the change of variables `t := F₀(x)` used for `b_k(g)` on p. 39 is wrong at an atom
  (the levels in `[0, F₀(aᵢ))` are not values of `F₀,ᵢ` on the integration range). This is a
  gap in the proof; the statement of Theorem 2.4 is not affected: the theorems here prove it
  under weaker hypotheses by another route.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

section OneSidedOrder

variable {g : ℝ → ℝ} {a : ℝ}

/-- For `g` concave on `[0, 1]` and `0 ≤ y < a < 1`, `g′(a+) ≤ slope g a y`. -/
theorem distortionRightDeriv_le_slope_of_lt (hg : ConcaveOn ℝ (Icc 0 1) g) (ha : 0 < a)
    (ha1 : a < 1) {y : ℝ} (hy : y < a) (hy0 : 0 ≤ y) :
    distortionRightDeriv g a ≤ slope g a y := by
  have hanti := hg.slope_anti ⟨ha.le, ha1.le⟩
  refine le_of_tendsto (tendsto_slope_distortionRightDeriv hg ha ha1) ?_
  filter_upwards [Ioo_mem_nhdsGT ha1] with y' hy'
  exact hanti ⟨⟨hy0, by linarith⟩, ne_of_lt hy⟩
    ⟨⟨by linarith [hy'.1], hy'.2.le⟩, ne_of_gt hy'.1⟩ (by linarith [hy'.1])

/-- For `g` concave and nondecreasing on `[0, 1]` and `0 < a < y ≤ 1`,
`slope g a y ≤ g′(a−)`. -/
theorem slope_le_distortionLeftDeriv_of_lt (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (ha : 0 < a) (ha1 : a ≤ 1) {y : ℝ} (hy : a < y)
    (hy1 : y ≤ 1) : slope g a y ≤ distortionLeftDeriv g a := by
  have hanti := hg.slope_anti ⟨ha.le, ha1⟩
  refine ge_of_tendsto (tendsto_slope_distortionLeftDeriv hg hm ha ha1) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with y' hy'
  exact hanti ⟨⟨hy'.1.le, by linarith [hy'.2]⟩, ne_of_lt hy'.2⟩
    ⟨⟨by linarith, hy1⟩, ne_of_gt hy⟩ (by linarith [hy'.2])

/-- `g′(a+) ≤ g′(a−)` for `g` concave and nondecreasing on `[0, 1]`, `a ∈ (0, 1)`. -/
theorem distortionRightDeriv_le_distortionLeftDeriv (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (ha : 0 < a) (ha1 : a < 1) :
    distortionRightDeriv g a ≤ distortionLeftDeriv g a := by
  refine ge_of_tendsto (tendsto_slope_distortionLeftDeriv hg hm ha ha1.le) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with y hy
  exact distortionRightDeriv_le_slope_of_lt hg ha ha1 hy.2 hy.1.le

/-- `g′(b−) ≤ g′(a+)` for `g` concave and nondecreasing on `[0, 1]` and `0 < a < b < 1`. -/
theorem distortionLeftDeriv_le_distortionRightDeriv_of_lt (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) :
    distortionLeftDeriv g b ≤ distortionRightDeriv g a := by
  have h1 := distortionLeftDeriv_le_slope hg hm (ha.trans hab) hb1.le hab ha.le
  have h2 := slope_le_distortionRightDeriv hg ha (hab.trans hb1) hab hb1.le
  rw [slope_comm] at h1
  linarith

/-- **A concave function has at most countably many kinks**: for `g` concave and nondecreasing
on `[0, 1]`, the set of `a ∈ (0, 1)` with `g′(a−) ≠ g′(a+)` is countable. -/
theorem countable_setOf_distortionLeftDeriv_ne_rightDeriv (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) :
    {a | a ∈ Ioo (0 : ℝ) 1 ∧ distortionLeftDeriv g a ≠ distortionRightDeriv g a}.Countable := by
  set S := {a | a ∈ Ioo (0 : ℝ) 1 ∧ distortionLeftDeriv g a ≠ distortionRightDeriv g a}
  have hlt : ∀ a ∈ S, distortionRightDeriv g a < distortionLeftDeriv g a := fun a ha =>
    lt_of_le_of_ne (distortionRightDeriv_le_distortionLeftDeriv hg hm ha.1.1 ha.1.2) ha.2.symm
  choose q hq using fun a : S => exists_rat_btwn (hlt a a.2)
  have hinj : Function.Injective q := by
    have key : ∀ a b : S, (a : ℝ) < b → q b < q a := by
      intro a b hab
      have h := distortionLeftDeriv_le_distortionRightDeriv_of_lt hg hm a.2.1.1 hab b.2.1.2
      have h1 := (hq a).1
      have h2 := (hq b).2
      exact_mod_cast (h2.trans_le h).trans h1
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with h | h
    · exact (key a b h).ne' hab
    · exact (key b a h).ne hab
  exact Set.countable_coe_iff.1 hinj.countable

end OneSidedOrder

section SeqLimit

variable {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}

/-- **Slopes of a pointwise convergent sequence of concave functions at a smooth point of the
limit.** If `G_n → g` pointwise on `[0, 1]` (all concave and nondecreasing there), `a ∈ (0, 1)`
and `g′(a−) = g′(a+)`, then for every `ε > 0` there is `δ > 0` such that eventually all slopes
`slope G_n a y` (`y ∈ [0, 1]`, `0 < |y − a| < δ`) and both one-sided derivatives `G_n′(a±)` are
within `ε` of `g′(a+)`. No uniformity of the convergence is assumed. -/
theorem exists_eventually_slope_near_of_tendsto (hG : ∀ n, ConcaveOn ℝ (Icc 0 1) (G n))
    (hGm : ∀ n, MonotoneOn (G n) (Icc 0 1)) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hgm : MonotoneOn g (Icc 0 1))
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n u) atTop (𝓝 (g u)))
    (ha : 0 < a) (ha1 : a < 1) (hd : distortionLeftDeriv g a = distortionRightDeriv g a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      (∀ y ∈ Icc (0 : ℝ) 1, y ≠ a → |y - a| < δ →
        |slope (G n) a y - distortionRightDeriv g a| < ε) ∧
      |distortionRightDeriv (G n) a - distortionRightDeriv g a| < ε ∧
      |distortionLeftDeriv (G n) a - distortionRightDeriv g a| < ε := by
  set d := distortionRightDeriv g a
  have hR := (tendsto_slope_distortionRightDeriv hg ha ha1).eventually
    (lt_mem_nhds (show d - ε / 2 < d by linarith))
  have hL := (tendsto_slope_distortionLeftDeriv hg hgm ha ha1.le).eventually
    (gt_mem_nhds (show distortionLeftDeriv g a < d + ε / 2 by rw [hd]; linarith))
  obtain ⟨u, hu, hRu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hR
  obtain ⟨l, hl, hLl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hL
  set η := min (min ((u - a) / 2) ((a - l) / 2)) (min (a / 2) ((1 - a) / 2)) with hηdef
  have hu' : a < u := hu
  have hl' : l < a := hl
  have hη : 0 < η := by
    simp only [hηdef, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hη1 : η ≤ (u - a) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (a - l) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ (1 - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hp : a + η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hn : a - η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsR : d - ε / 2 < slope g a (a + η) := hRu (show a + η ∈ Ioo a u from ⟨by linarith, by linarith⟩)
  have hsL : slope g a (a - η) < d + ε / 2 := hLl (show a - η ∈ Ioo l a from ⟨by linarith, by linarith⟩)
  have hcs : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun n => slope (G n) a y) atTop (𝓝 (slope g a y)) := by
    intro y hy
    simp only [slope_def_field]
    exact ((hconv y hy).sub (hconv a ⟨ha.le, ha1.le⟩)).div_const _
  refine ⟨η, hη, ?_⟩
  filter_upwards [(hcs _ hp).eventually (lt_mem_nhds (show d - ε < slope g a (a + η) by
    linarith)), (hcs _ hn).eventually (gt_mem_nhds (show slope g a (a - η) < d + ε by
    linarith))] with n hnR hnL
  have hanti := (hG n).slope_anti ⟨ha.le, ha1.le⟩
  have hpm : a + η ∈ Icc (0 : ℝ) 1 \ {a} := ⟨hp, by
    simp only [mem_singleton_iff]; linarith⟩
  have hnm : a - η ∈ Icc (0 : ℝ) 1 \ {a} := ⟨hn, by
    simp only [mem_singleton_iff]; linarith⟩
  refine ⟨fun y hy hya hyd => ?_, ?_, ?_⟩
  · have hym : y ∈ Icc (0 : ℝ) 1 \ {a} := ⟨hy, hya⟩
    rw [abs_lt] at hyd
    have h1 : slope (G n) a (a + η) ≤ slope (G n) a y := hanti hym hpm (by linarith)
    have h2 : slope (G n) a y ≤ slope (G n) a (a - η) := hanti hnm hym (by linarith)
    rw [abs_lt]
    constructor <;> linarith
  · have h1 := slope_le_distortionRightDeriv (hG n) ha ha1 (show a < a + η by linarith) hp.2
    have h2 := distortionRightDeriv_le_slope_of_lt (hG n) ha ha1 (show a - η < a by linarith)
      hn.1
    rw [abs_lt]
    constructor <;> linarith
  · have h1 := slope_le_distortionLeftDeriv_of_lt (hG n) (hGm n) ha ha1.le
      (show a < a + η by linarith) hp.2
    have h2 := distortionLeftDeriv_le_slope (hG n) (hGm n) ha ha1.le
      (show a - η < a by linarith) hn.1
    rw [abs_lt]
    constructor <;> linarith

end SeqLimit

section SeqQuot

variable {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}

/-- The one-sided derivatives of a pointwise convergent sequence of concave functions converge
at every point `a ∈ (0, 1)` where the limit has no kink. -/
theorem tendsto_distortionDerivs_of_tendsto (hG : ∀ n, ConcaveOn ℝ (Icc 0 1) (G n))
    (hGm : ∀ n, MonotoneOn (G n) (Icc 0 1)) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hgm : MonotoneOn g (Icc 0 1))
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n u) atTop (𝓝 (g u)))
    (ha : 0 < a) (ha1 : a < 1) (hd : distortionLeftDeriv g a = distortionRightDeriv g a) :
    Tendsto (fun n => distortionRightDeriv (G n) a) atTop (𝓝 (distortionRightDeriv g a)) ∧
      Tendsto (fun n => distortionLeftDeriv (G n) a) atTop (𝓝 (distortionRightDeriv g a)) := by
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, -, hev⟩ := exists_eventually_slope_near_of_tendsto hG hGm hg hgm hconv ha ha1 hd hε
    filter_upwards [hev] with n hn
    rw [Real.dist_eq]
    exact hn.2.1
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, -, hev⟩ := exists_eventually_slope_near_of_tendsto hG hGm hg hgm hconv ha ha1 hd hε
    filter_upwards [hev] with n hn
    rw [Real.dist_eq]
    exact hn.2.2

/-- **Pointwise directional limit along a convergent sequence of concave distortions.** If
`G_n → g` pointwise on `[0, 1]` (all concave and nondecreasing), `a ∈ (0, 1)` is not a kink of the
limit `g`, `t_n > 0`, `t_n → 0`, `v_n → v₀` and `a + t_n v_n ∈ [0, 1]`, then
`(G_n(a + t_n v_n) − G_n(a))/t_n − concaveDirDeriv G_n a v₀ → 0`. The kinks of the `G_n`
themselves may approach `a`. -/
theorem tendsto_quot_sub_concaveDirDeriv_of_tendsto (hG : ∀ n, ConcaveOn ℝ (Icc 0 1) (G n))
    (hGm : ∀ n, MonotoneOn (G n) (Icc 0 1)) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hgm : MonotoneOn g (Icc 0 1))
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n u) atTop (𝓝 (g u)))
    (ha : 0 < a) (ha1 : a < 1) (hd : distortionLeftDeriv g a = distortionRightDeriv g a)
    {t v : ℕ → ℝ} {v₀ : ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 v₀)) (hdom : ∀ n, a + t n * v n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (t n)⁻¹ * (G n (a + t n * v n) - G n a) - concaveDirDeriv (G n) a v₀)
      atTop (𝓝 0) := by
  set d := distortionRightDeriv g a
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set ε := η / (4 * (|v₀| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_slope_near_of_tendsto hG hGm hg hgm hconv ha ha1 hd hε
  have htv : Tendsto (fun n => t n * v n) atTop (𝓝 0) := by simpa using ht0.mul hv
  have hρ : 0 < min 1 (η / (4 * (|d| + 1))) := lt_min one_pos (by positivity)
  filter_upwards [hev, htv.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ),
    (Metric.tendsto_nhds.1 hv) _ hρ] with n hn htvn hvn
  obtain ⟨hS, hRn, hLn⟩ := hn
  rw [Real.dist_eq] at hvn
  rw [Real.dist_eq, sub_zero]
  have hvn1 : |v n - v₀| < 1 := hvn.trans_le (min_le_left _ _)
  have hvn2 : |v n - v₀| < η / (4 * (|d| + 1)) := hvn.trans_le (min_le_right _ _)
  have hvb : |v n| ≤ |v₀| + 1 := by
    have := abs_sub_abs_le_abs_sub (v n) v₀
    linarith
  have hfirst : |(t n)⁻¹ * (G n (a + t n * v n) - G n a) - d * v n| ≤ |v n| * ε := by
    rcases eq_or_ne (v n) 0 with h0 | h0
    · simp [h0]
    have hq : (t n)⁻¹ * (G n (a + t n * v n) - G n a) =
        v n * slope (G n) a (a + t n * v n) := by
      rw [slope_def_field, add_sub_cancel_left]
      field_simp [(ht n).ne', h0]
    have hne : a + t n * v n ≠ a := by
      intro h
      exact mul_ne_zero (ht n).ne' h0 (by linarith)
    have hlt : |a + t n * v n - a| < δ := by
      rw [add_sub_cancel_left, abs_lt]
      exact htvn
    rw [hq, show v n * slope (G n) a (a + t n * v n) - d * v n =
      v n * (slope (G n) a (a + t n * v n) - d) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hS _ (hdom n) hne hlt).le (abs_nonneg _)
  have hsecond : |d * v n - d * v₀| ≤ η / 4 := by
    rw [← mul_sub, abs_mul]
    calc |d| * |v n - v₀| ≤ (|d| + 1) * |v n - v₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (|d| + 1) * (η / (4 * (|d| + 1))) :=
          mul_le_mul_of_nonneg_left hvn2.le (by positivity)
      _ = η / 4 := by field_simp
  have hthird : |d * v₀ - concaveDirDeriv (G n) a v₀| ≤ ε * |v₀| := by
    rcases le_total 0 v₀ with h0 | h0
    · rw [concaveDirDeriv_of_nonneg h0, ← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hRn.le (abs_nonneg _)
    · rw [concaveDirDeriv_of_nonpos h0, ← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hLn.le (abs_nonneg _)
  have hε1 : (|v₀| + 1) * ε = η / 4 := by rw [hεdef]; field_simp
  have h1 : |v n| * ε ≤ η / 4 := by
    rw [← hε1]; exact mul_le_mul_of_nonneg_right hvb hε.le
  have h3 : ε * |v₀| ≤ η / 4 := by
    rw [← hε1, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  calc |(t n)⁻¹ * (G n (a + t n * v n) - G n a) - concaveDirDeriv (G n) a v₀|
      ≤ |(t n)⁻¹ * (G n (a + t n * v n) - G n a) - d * v n| + |d * v n - d * v₀| +
        |d * v₀ - concaveDirDeriv (G n) a v₀| := by
        have := abs_sub_le ((t n)⁻¹ * (G n (a + t n * v n) - G n a)) (d * v n) (d * v₀)
        have := abs_sub_le ((t n)⁻¹ * (G n (a + t n * v n) - G n a)) (d * v₀)
          (concaveDirDeriv (G n) a v₀)
        linarith
    _ < η := by linarith

end SeqQuot

section LevelSets

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F w : α → ℝ}

/-- **The level-set condition gives smoothness a.e.** If `ν {F = s, w ≠ 0} = 0` for every
`s ∈ (0, 1]`, `F ∈ [0, 1]` a.e. and `w = 0` a.e. on `{F = 0}`, then for every `g` concave and
nondecreasing on `[0, 1]`, a.e. on `{w ≠ 0}` one has `0 < F < 1` and `g′(F−) = g′(F+)`
(the kinks of `g` are countable, `countable_setOf_distortionLeftDeriv_ne_rightDeriv`). -/
theorem ae_lt_one_and_smooth_of_level {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1)
    (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hlev : ∀ s ∈ Ioc (0 : ℝ) 1, ν {x | F x = s ∧ w x ≠ 0} = 0) :
    ∀ᵐ x ∂ν, w x ≠ 0 → 0 < F x ∧ F x < 1 ∧
      distortionLeftDeriv g (F x) = distortionRightDeriv g (F x) := by
  set S := insert (1 : ℝ)
    {a | a ∈ Ioo (0 : ℝ) 1 ∧ distortionLeftDeriv g a ≠ distortionRightDeriv g a}
  have hS : S.Countable := (countable_setOf_distortionLeftDeriv_ne_rightDeriv hg hm).insert 1
  have hSI : S ⊆ Ioc (0 : ℝ) 1 := by
    rintro s (rfl | hs)
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨hs.1.1, hs.1.2.le⟩
  have hnull : ν (⋃ s ∈ S, {x | F x = s ∧ w x ≠ 0}) = 0 :=
    (measure_biUnion_null_iff hS).2 fun s hs => hlev s (hSI hs)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hF01, hw0] with x hx hx01 hx0 hwx
  have hmem : F x ∉ S := fun h => hx (mem_biUnion h ⟨rfl, hwx⟩)
  have hpos : 0 < F x := lt_of_le_of_ne hx01.1 fun h => hwx (hx0 h.symm)
  have h1 : F x < 1 := lt_of_le_of_ne hx01.2 fun h => hmem (h ▸ mem_insert _ _)
  refine ⟨hpos, h1, ?_⟩
  by_contra hne
  exact hmem (mem_insert_of_mem _ ⟨⟨hpos, h1⟩, hne⟩)

/-- The level-set condition holds when `F` is injective on a set off which `w` vanishes, for a
measure without atoms. -/
theorem measure_setOf_eq_and_ne_zero_of_injOn [NullSingletonClass ν] {T : Set α} (hF : InjOn F T)
    (hw : ∀ x ∉ T, w x = 0) (s : ℝ) : ν {x | F x = s ∧ w x ≠ 0} = 0 := by
  refine measure_mono_null (t := {x | x ∈ T ∧ F x = s}) ?_ ?_
  · rintro x ⟨hxs, hwx⟩
    exact ⟨by_contra fun h => hwx (hw x h), hxs⟩
  · refine Set.Subsingleton.measure_zero ?_ ν
    rintro x ⟨hx, hxs⟩ y ⟨hy, hys⟩
    exact hF hx hy (hxs.trans hys.symm)

/-- **KSZ15, Assumption 2.3 (a), gives strict monotonicity**: a nondecreasing `F` with a
positive derivative at every point of an order-connected set `I` (an interval, possibly
unbounded) outside a countable set is strictly increasing on `I`. (KSZ15 take
`I = (F₀^→(0), F₀^←(1))`, a finite exceptional set and a continuous derivative.) -/
theorem strictMonoOn_of_hasDerivAt_pos {F F' : ℝ → ℝ} {I D : Set ℝ} (hI : I.OrdConnected)
    (hD : D.Countable) (hFm : Monotone F)
    (hd : ∀ x ∈ I \ D, HasDerivAt F (F' x) x ∧ 0 < F' x) :
    StrictMonoOn F I := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hFm hxy.le) fun hxy' => ?_
  have hne : (Ioo x y \ D).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null (hD.measure_zero volume), Real.volume_Ioo]
    simp [hxy]
  obtain ⟨z, hz, hzD⟩ := hne
  have hconst : F =ᶠ[𝓝 z] fun _ => F x := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
    exact le_antisymm (hxy' ▸ hFm hu.2.le) (hFm hu.1.le)
  obtain ⟨hdz, hpos⟩ := hd z ⟨hI.out hx hy ⟨hz.1.le, hz.2.le⟩, hzD⟩
  have h0 := hdz.unique ((hasDerivAt_const z (F x)).congr_of_eventuallyEq hconst)
  linarith

/-- **KSZ15, Assumption 2.3 (a), implies the level-set condition** for Lebesgue measure: if `F`
is nondecreasing with a positive derivative on an order-connected set `I` (possibly unbounded)
outside a countable set and `w` vanishes off `I` (KSZ15: `I = (F₀^→(0), F₀^←(1))`, which may be
infinite, e.g. for normal or exponential laws, and `w = 1/ϕ` there), then
`volume {F = s, w ≠ 0} = 0` for every `s`. -/
theorem volume_setOf_eq_and_ne_zero_of_hasDerivAt_pos {F F' w : ℝ → ℝ} {I D : Set ℝ}
    (hI : I.OrdConnected) (hD : D.Countable) (hFm : Monotone F)
    (hd : ∀ x ∈ I \ D, HasDerivAt F (F' x) x ∧ 0 < F' x) (hw : ∀ x ∉ I, w x = 0)
    (s : ℝ) : volume {x | F x = s ∧ w x ≠ 0} = 0 :=
  measure_setOf_eq_and_ne_zero_of_injOn (strictMonoOn_of_hasDerivAt_pos hI hD hFm hd).injOn hw s

end LevelSets

section LevelFamily

variable {α E₀ ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {γ : ℝ} {w F b Φ : α → ℝ}

/-- **Difference quotients along a convergent sequence of concave distortions.** Let
`G_n → g` pointwise on `[0, 1]` (all concave and nondecreasing there), with
`|w| distortionSlope G_n γ ∘ F ≤ Φ` for one integrable `Φ`, and assume that a.e. on `{w ≠ 0}`,
`0 < F < 1` and `F` is not a kink of the limit `g`. Then along every admissible
`(t_n, h_n → h₀)`, `(R_{G_n}(F + t_n w e(h_n)) − R_{G_n}(F))/t_n −
∫ concaveDirDeriv G_n (F x) (w e(h₀)(x)) dν → 0`. -/
theorem tendsto_quot_sub_integral_concaveDirDeriv_of_tendsto {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (he : IsBoundedEval ν e) (hG : ∀ n, ConcaveOn ℝ (Icc 0 1) (G n))
    (hGm : ∀ n, MonotoneOn (G n) (Icc 0 1)) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hgm : MonotoneOn g (Icc 0 1))
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n u) atTop (𝓝 (g u)))
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ n, Integrable (fun x => |w x| * distortionSlope (G n) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ n, ∀ᵐ x ∂ν, |w x| * distortionSlope (G n) γ (F x) ≤ Φ x)
    (hsm : ∀ᵐ x ∂ν, w x ≠ 0 → 0 < F x ∧ F x < 1 ∧
      distortionLeftDeriv g (F x) = distortionRightDeriv g (F x))
    (hF : ∀ n, Integrable (fun x => G n (F x) - b x) ν) {t : ℕ → ℝ} {h : ℕ → E₀} {h₀ : E₀}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hGd : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (t n)⁻¹ * (distortionFunctional ν (G n) b
        (F + t n • weightedEmbedOf w e (h n)) - distortionFunctional ν (G n) b F) -
        ∫ x, concaveDirDeriv (G n) (F x) (w x * e h₀ x) ∂ν) atTop (𝓝 0) := by
  have hG' : ∀ᵐ x ∂ν, ∀ n, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := ae_all_iff.2 hGd
  have hΦj : ∀ᵐ x ∂ν, ∀ n, |w x| * distortionSlope (G n) γ (F x) ≤ Φ x := ae_all_iff.2 hΦb
  set Q : ℕ → α → ℝ := fun n x =>
    (t n)⁻¹ * (G n (F x + t n * (w x * e (h n) x)) - G n (F x)) with hQ
  set D : ℕ → α → ℝ := fun n x => concaveDirDeriv (G n) (F x) (w x * e h₀ x) with hD
  have hQm : ∀ n, AEStronglyMeasurable (Q n) ν := fun n =>
    aestronglyMeasurable_quot_concave_eval he (hGm n) hF01 hFm hw (hGd n)
  have hQb : ∀ n, ∀ᵐ x ∂ν, |Q n x| ≤ |w x| * distortionSlope (G n) γ (F x) *
      ‖h n‖ / (1 - γ) := fun n => by
    filter_upwards [hF01, hw0, hGd n] with x hx hx0 hxG
    refine (abs_quot_le_distortionSlope (hG n) (hGm n) hγ0 hγ1 hx hx0 (ht n).ne' hxG).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left (he.abs_le (h n) x)
      (abs_mul_distortionSlope_nonneg (hGm n) hγ0 hγ1 hx hx0)
  have hQi : ∀ n, Integrable (Q n) ν := fun n =>
    Integrable.mono' (((hint n).mul_const ‖h n‖).div_const (1 - γ)) (hQm n)
      ((hQb n).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  have hDi : ∀ n, Integrable (D n) ν := fun n =>
    integrable_concaveDirDeriv he (hG n) (hGm n) hγ0 hγ1 hF01 hFm hw hw0 (hint n) h₀
  have hrw : ∀ n, (t n)⁻¹ * (distortionFunctional ν (G n) b
      (F + t n • weightedEmbedOf w e (h n)) - distortionFunctional ν (G n) b F) -
      ∫ x, D n x ∂ν = ∫ x, (Q n x - D n x) ∂ν := by
    intro n
    rw [integral_sub (hQi n) (hDi n)]
    congr 1
    simpa only [smul_eq_mul] using inv_smul_distortionFunctional_sub_concave_eval he (hG n)
      (hGm n) hγ0 hγ1 hF01 hFm hw hw0 (hint n) (hF n) (ht n).ne' (hGd n)
  refine (show Tendsto (fun n => ∫ x, (Q n x - D n x) ∂ν) atTop (𝓝 0) from ?_).congr
    fun n => (hrw n).symm
  rw [show (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂ν by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * ((‖h₀‖ + 1) * Φ x / (1 - γ)))
    (Eventually.of_forall fun n => (hQm n).sub
      (aestronglyMeasurable_concaveDirDeriv he (hG n) (hGm n) hF01 hFm hw hw0 h₀)) ?_
    (((hΦ.const_mul _).div_const _).const_mul 2) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    filter_upwards [hQb n, hΦj, hF01, hw0, abs_concaveDirDeriv_le_distortionSlope he (hG n)
      (hGm n) hγ0 hγ1 hF01 hw0 h₀] with x hQx hΦx hx hx0 hDx
    have hnn := abs_mul_distortionSlope_nonneg (hGm n) hγ0 hγ1 hx hx0 (γ := γ)
    have h1γ : 0 < 1 - γ := by linarith
    have hS := hΦx n
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have e1 : |Q n x| ≤ (‖h₀‖ + 1) * Φ x / (1 - γ) := by
      refine hQx.trans (div_le_div_of_nonneg_right ?_ h1γ.le)
      rw [mul_comm (‖h₀‖ + 1)]
      exact mul_le_mul hS hn.le (norm_nonneg _) (hnn.trans hS)
    have e2 : |D n x| ≤ (‖h₀‖ + 1) * Φ x / (1 - γ) := by
      refine hDx.trans ?_
      rw [div_mul_eq_mul_div, mul_comm (‖h₀‖ + 1)]
      refine div_le_div_of_nonneg_right ?_ h1γ.le
      rw [mul_div_assoc] at *
      exact mul_le_mul hS (by linarith [norm_nonneg h₀]) (norm_nonneg _) (hnn.trans hS)
    linarith
  · filter_upwards [hG', hsm] with x hxG hxs
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hQ, hD, hwx, zero_mul, mul_zero, add_zero, sub_self, concaveDirDeriv_zero]
      exact tendsto_const_nhds
    obtain ⟨hpos, h1, hd⟩ := hxs hwx
    exact tendsto_quot_sub_concaveDirDeriv_of_tendsto hG hGm hg hgm hconv hpos h1 hd ht ht0
      ((((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x)) hxG

variable [TopologicalSpace ι] {g : ι → ℝ → ℝ}

/-- **Uniform convergence over a sequentially compact family of the difference quotients of
concave distortion functionals under the level-set condition** (the analogue of Krätschmer,
Schied and Zähle (2015), (24)–(25), Section 4.3, pp. 37–41): if `i ↦ g_i(u)` is continuous for
every `u ∈ [0, 1]`, `ι` is sequentially compact, and `ν {F = s, w ≠ 0} = 0` for every
`s ∈ (0, 1]`, then along every admissible `(t_n, h_n → h₀)`,
`(R_{g_i}(F + t_n w e(h_n)) − R_{g_i}(F))/t_n → ∫ concaveDirDeriv g_i (F x) (w e(h₀)(x)) dν`
uniformly in `i`. -/
theorem tendstoUniformly_quot_distortionFunctional_concave_of_level [SeqCompactSpace ι]
    (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hlev : ∀ s ∈ Ioc (0 : ℝ) 1, ν {x | F x = s ∧ w x ≠ 0} = 0)
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν) {t : ℕ → ℝ} {h : ℕ → E₀} {h₀ : E₀}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hGd : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1) :
    TendstoUniformly (fun n i => (t n)⁻¹ * (distortionFunctional ν (g i) b
        (F + t n • weightedEmbedOf w e (h n)) - distortionFunctional ν (g i) b F))
      (fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h₀ x) ∂ν) atTop := by
  refine tendstoUniformly_of_forall_seq fun j => ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨i, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun n => j (ns n))
  refine ⟨φ, ?_⟩
  have hN : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  exact tendsto_quot_sub_integral_concaveDirDeriv_of_tendsto (G := fun k => g (j (ns (φ k))))
    he (fun k => hg _) (fun k => hm _) (hg i) (hm i)
    (fun u hu => ((hgc u hu).tendsto i).comp hlim) hγ0 hγ1 hF01 hFm hw hw0 (fun k => hint _)
    hΦ (fun k => hΦb _) (ae_lt_one_and_smooth_of_level (hg i) (hm i) hF01 hw0 hlev)
    (fun k => hF _) (fun k => ht _) (ht0.comp hN) (hh.comp hN) (fun k => hGd _)

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.4, formula (7), under the level-set
condition** (p. 28). Let `ι` be a nonempty sequentially compact space and `g_i`, `i ∈ ι`,
concave and nondecreasing on `[0, 1]` with `i ↦ g_i(u)` continuous for each `u ∈ [0, 1]`.
Assume, with one `γ ∈ (0, 1)`: `F` a.e. strongly measurable with values in `[0, 1]`, `w` a.e.
strongly measurable, `w = 0` a.e. on `{F = 0}`; each `|w| · distortionSlope g_i γ ∘ F` integrable
and dominated by one integrable `Φ`; each `g_i ∘ F − b` integrable and `i ↦ R_{g_i}(F)` bounded
above; and the **level-set condition** `ν {x | F x = s, w x ≠ 0} = 0` for every `s ∈ (0, 1]`
(implied by KSZ15, Assumption 2.3 (a), `volume_setOf_eq_and_ne_zero_of_hasDerivAt_pos`). Then
`G ↦ sup_i R_{g_i}(G)` is quasi-Hadamard directionally differentiable at `F` along `w e` (any
bounded measurable evaluation `e`, any tangent set `C₀`), with derivative
`h ↦ lim_{ε ↓ 0} sup {∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν | R_{g_i}(F) ≥ sup R − ε}`.
The level-set condition makes `concaveDirDeriv g_i (F x) v = g_i′(F(x)) v` for a.e. `x` with
`w(x) ≠ 0` for each `i` (`ae_lt_one_and_smooth_of_level`), so the derivative is KSZ15, (7).
No continuity in `i` of the one-sided derivatives is needed: families such as
`g_c(u) = min(u/c, 1)`, `c ∈ [α, β]`, whose kinks sweep an interval of levels, are covered. -/
theorem quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_of_level
    [SeqCompactSpace ι] [Nonempty ι] (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hlev : ∀ s ∈ Ioc (0 : ℝ) 1, ν {x | F x = s ∧ w x ≠ 0} = 0)
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν)
    (hbdd : BddAbove (range fun i => distortionFunctional ν (g i) b F)) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (fun G => ⨆ i, distortionFunctional ν (g i) b G) Vφ F
      (weightedEmbedOf w e) C₀
      (fun h => supDirDeriv (fun i => distortionFunctional ν (g i) b F)
        (fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hbound : ∀ (h : E₀) i, |∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν| ≤
      ∫ x, Φ x / (1 - γ) * ‖h‖ ∂ν := by
    intro h i
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hΦ.div_const _).mul_const _) ?_
    filter_upwards [abs_concaveDirDeriv_le_distortionSlope he (hg i) (hm i) hγ0 hγ1 hF01 hw0 h,
      hΦb i] with x hx hΦx
    rw [Real.norm_eq_abs]
    refine hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1γ.le)
      (norm_nonneg _))
    rw [mul_div_assoc] at *
    exact hΦx
  refine QuasiHadamardDirDiff.iSup hbdd (fun h _ => ⟨_, hbound h⟩) (fun h₀ _ => ?_)
    (fun t h h₀ _ ht ht0 hh hdom => ?_)
  · refine Metric.tendstoUniformly_iff.2 fun η hη => ?_
    set K := ∫ x, 2 * (Φ x / (1 - γ)) ∂ν
    have hK : Tendsto (fun h : E₀ => K * ‖h - h₀‖) (𝓝[C₀] h₀) (𝓝 0) := by
      have : Tendsto (fun h : E₀ => ‖h - h₀‖) (𝓝 h₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
      simpa using (this.const_mul K).mono_left nhdsWithin_le_nhds
    filter_upwards [hK.eventually (gt_mem_nhds hη)] with h hh i
    rw [Real.dist_eq, ← integral_sub (integrable_concaveDirDeriv he (hg i) (hm i) hγ0 hγ1 hF01
      hFm hw hw0 (hint i) h₀) (integrable_concaveDirDeriv he (hg i) (hm i) hγ0 hγ1 hF01 hFm hw
      hw0 (hint i) h), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((hΦ.div_const (1 - γ)).const_mul 2).mul_const ‖h - h₀‖)
      ?_).trans_lt ?_
    · filter_upwards [abs_concaveDirDeriv_sub_le_distortionSlope he (hg i) (hm i) hγ0 hγ1 hF01
        hw0 h h₀, hΦb i] with x hx hΦx
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hΦx h1γ.le) zero_le_two) (norm_nonneg _))
    · rw [integral_mul_const]
      linarith
  · have hGd : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := fun n => by
      simpa [weightedEmbedOf_apply] using hV _ (hdom n)
    exact tendstoUniformly_quot_distortionFunctional_concave_of_level he hg hm hγ0 hγ1 hgc hF01
      hFm hw hw0 hint hΦ hΦb hlev hF ht ht0 hh hGd

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.4, formula (8), under the level-set
condition** (p. 28). Under the hypotheses of
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_of_level` with `ι` compact and first
countable (as for a family compact in the uniform metric), and with `|g_i ∘ F − b| ≤ Ψ` a.e. for
all `i` and an integrable `Ψ` (the analogue of KSZ15's condition
`∫_{−∞}^0 g_ρ(δ F₀(x)) dx < ∞`, giving the continuity of `i ↦ R_{g_i}(F)`, KSZ15, Theorem 2.2
(v)), the set of maximizing indices is nonempty and the derivative is
`h ↦ sup_{i ∈ 𝒢(F)} ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν`. The continuity of
`i ↦ ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν` (KSZ15, Lemma 4.1 (i), p. 35) is proved from the
level-set condition by the argument of KSZ15, (19)–(21). -/
theorem quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax_of_level
    [CompactSpace ι] [FirstCountableTopology ι] [Nonempty ι] {Ψ : α → ℝ}
    (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hlev : ∀ s ∈ Ioc (0 : ℝ) 1, ν {x | F x = s ∧ w x ≠ 0} = 0)
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν)
    (hΨ : Integrable Ψ ν) (hΨb : ∀ i, ∀ᵐ x ∂ν, |g i (F x) - b x| ≤ Ψ x)
    {Vφ : Set (α → ℝ)} (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    {i | ∀ k, distortionFunctional ν (g k) b F ≤ distortionFunctional ν (g i) b F}.Nonempty ∧
    QuasiHadamardDirDiff (fun G => ⨆ i, distortionFunctional ν (g i) b G) Vφ F
      (weightedEmbedOf w e) C₀
      (fun h => sSup ((fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν) ''
        {i | ∀ k, distortionFunctional ν (g k) b F ≤ distortionFunctional ν (g i) b F})) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hRc : Continuous fun i => distortionFunctional ν (g i) b F := by
    refine continuous_of_dominated (bound := Ψ) (fun i => (hF i).aestronglyMeasurable)
      (fun i => (hΨb i).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx) hΨ ?_
    filter_upwards [hF01] with x hx
    exact (hgc _ hx).sub continuous_const
  have hDc : ∀ h : E₀, Continuous fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν := by
    intro h
    refine continuous_iff_seqContinuous.2 fun {js i} hjs => ?_
    refine tendsto_integral_of_dominated_convergence (fun x => Φ x / (1 - γ) * ‖h‖)
      (fun n => aestronglyMeasurable_concaveDirDeriv he (hg _) (hm _) hF01 hFm hw hw0 h)
      ((hΦ.div_const _).mul_const _) (fun n => ?_) ?_
    · filter_upwards [abs_concaveDirDeriv_le_distortionSlope he (hg (js n)) (hm (js n)) hγ0 hγ1
        hF01 hw0 h, hΦb (js n)] with x hx hΦx
      rw [Real.norm_eq_abs]
      refine hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1γ.le)
        (norm_nonneg _))
      rw [mul_div_assoc] at *
      exact hΦx
    · filter_upwards [ae_lt_one_and_smooth_of_level (hg i) (hm i) hF01 hw0 hlev] with x hx
      rcases eq_or_ne (w x) 0 with hwx | hwx
      · simp only [hwx, zero_mul, concaveDirDeriv_zero]
        exact tendsto_const_nhds
      obtain ⟨hpos, h1, hd⟩ := hx hwx
      obtain ⟨hR, hL⟩ := tendsto_distortionDerivs_of_tendsto (G := fun n => g (js n))
        (fun n => hg _) (fun n => hm _) (hg i) (hm i)
        (fun u hu => ((hgc u hu).tendsto i).comp hjs) hpos h1 hd
      have hlimit : concaveDirDeriv (g i) (F x) (w x * e h x) =
          distortionRightDeriv (g i) (F x) * max (w x * e h x) 0 +
            distortionRightDeriv (g i) (F x) * min (w x * e h x) 0 := by
        rw [concaveDirDeriv, hd]
      rw [hlimit]
      exact (hR.mul_const _).add (hL.mul_const _)
  have hbd : ∀ h : E₀, ∃ M, ∀ i, |∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν| ≤ M :=
    fun h => by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hDc h).continuousOn
      exact ⟨M, fun i => hM i (mem_univ i)⟩
  have hbdd : BddAbove (range fun i => distortionFunctional ν (g i) b F) :=
    isCompact_range hRc |>.bddAbove
  have key := quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_of_level he hg hm hγ0
    hγ1 hgc hF01 hFm hw hw0 hint hΦ hΦb hlev hF hbdd hV C₀
  refine ⟨(supDirDeriv_eq_sSup_argmax hRc.upperSemicontinuous (hDc 0).upperSemicontinuous
    (hbd 0).choose_spec).1, ?_⟩
  convert key using 1
  funext h
  exact ((supDirDeriv_eq_sSup_argmax hRc.upperSemicontinuous (hDc h).upperSemicontinuous
    (hbd h).choose_spec).2).symm

end LevelFamily

section TentWitness

/-- An affine function is concave on every convex set. -/
theorem concaveOn_affine {s : Set ℝ} (hs : Convex ℝ s) (A B : ℝ) :
    ConcaveOn ℝ s fun u => A * u + B := by
  refine ⟨hs, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination B * hpq

/-- The AVaR-type distortion with a kink at `c`:
`g_c(u) = u + (1/4) min(u/c, (1 − u)/(1 − c))`, written as the minimum of its two affine pieces
`(1 + 1/(4c)) u` and `(1 − 1/(4(1 − c))) u + 1/(4(1 − c))`. It is the mixture
`(1 − λ_c) u + λ_c min(u/c, 1)`, `λ_c = 1/(4(1 − c))`, of the mean and the Average Value at Risk
distortion `min(u/c, 1)`. -/
noncomputable def tentDistortion (c u : ℝ) : ℝ :=
  min ((1 + 1 / (4 * c)) * u) ((1 - 1 / (4 * (1 - c))) * u + 1 / (4 * (1 - c)))

/-- The right derivative of `tentDistortion c`. -/
noncomputable def tentDeriv (c x : ℝ) : ℝ :=
  if x < c then 1 + 1 / (4 * c) else 1 - 1 / (4 * (1 - c))

variable {c : ℝ}

theorem tentDistortion_of_le (hc0 : 0 < c) (hc1 : c < 1) {u : ℝ} (hu : u ≤ c) :
    tentDistortion c u = (1 + 1 / (4 * c)) * u := by
  refine min_eq_left ?_
  have h1 : 0 < 1 - c := by linarith
  have key : (1 - 1 / (4 * (1 - c))) * u + 1 / (4 * (1 - c)) - (1 + 1 / (4 * c)) * u =
      (c - u) / (4 * c * (1 - c)) := by
    field_simp
    ring
  have : 0 ≤ (c - u) / (4 * c * (1 - c)) := div_nonneg (by linarith) (by positivity)
  linarith

theorem tentDistortion_of_ge (hc0 : 0 < c) (hc1 : c < 1) {u : ℝ} (hu : c ≤ u) :
    tentDistortion c u = (1 - 1 / (4 * (1 - c))) * u + 1 / (4 * (1 - c)) := by
  refine min_eq_right ?_
  have h1 : 0 < 1 - c := by linarith
  have key : (1 + 1 / (4 * c)) * u - ((1 - 1 / (4 * (1 - c))) * u + 1 / (4 * (1 - c))) =
      (u - c) / (4 * c * (1 - c)) := by
    field_simp
    ring
  have : 0 ≤ (u - c) / (4 * c * (1 - c)) := div_nonneg (by linarith) (by positivity)
  linarith

theorem continuous_tentDistortion (c : ℝ) : Continuous (tentDistortion c) := by
  unfold tentDistortion
  fun_prop

theorem concaveOn_tentDistortion (c : ℝ) : ConcaveOn ℝ (Icc 0 1) (tentDistortion c) := by
  have h1 := concaveOn_affine (convex_Icc (0 : ℝ) 1) (1 + 1 / (4 * c)) 0
  have h2 := concaveOn_affine (convex_Icc (0 : ℝ) 1) (1 - 1 / (4 * (1 - c))) (1 / (4 * (1 - c)))
  have h := h1.inf h2
  refine h.congr fun u _ => ?_
  simp [tentDistortion]

theorem monotoneOn_tentDistortion (hc0 : 0 < c) (hc : c ≤ 3 / 4) :
    MonotoneOn (tentDistortion c) (Icc 0 1) := by
  have hA : 0 ≤ 1 + 1 / (4 * c) := by positivity
  have hB : 0 ≤ 1 - 1 / (4 * (1 - c)) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  intro x _ y _ hxy
  exact min_le_min (mul_le_mul_of_nonneg_left hxy hA)
    (add_le_add_left (mul_le_mul_of_nonneg_left hxy hB) _)

theorem tentDistortion_zero (hc0 : 0 < c) (hc1 : c < 1) : tentDistortion c 0 = 0 := by
  rw [tentDistortion_of_le hc0 hc1 hc0.le, mul_zero]

theorem tentDistortion_one (hc0 : 0 < c) (hc1 : c < 1) : tentDistortion c 1 = 1 := by
  rw [tentDistortion_of_ge hc0 hc1 hc1.le]
  ring

/-- The right derivative of `tentDistortion c` at every point (the kink is at `c`). -/
theorem hasDerivWithinAt_tentDistortion (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    HasDerivWithinAt (tentDistortion c) (tentDeriv c x) (Ioi x) x := by
  by_cases hx : x < c
  · rw [show tentDeriv c x = 1 + 1 / (4 * c) by simp [tentDeriv, hx]]
    have hd := ((hasDerivAt_id x).const_mul (1 + 1 / (4 * c))).congr_of_eventuallyEq
      (show tentDistortion c =ᶠ[𝓝 x] fun u => (1 + 1 / (4 * c)) * id u by
        filter_upwards [Iio_mem_nhds hx] with u hu
        exact tentDistortion_of_le hc0 hc1 (le_of_lt hu))
    simpa using hd.hasDerivWithinAt
  · push Not at hx
    rw [show tentDeriv c x = 1 - 1 / (4 * (1 - c)) by simp [tentDeriv, not_lt.2 hx]]
    have hd := (((hasDerivAt_id x).const_mul (1 - 1 / (4 * (1 - c)))).add_const
      (1 / (4 * (1 - c)))).hasDerivWithinAt (s := Ioi x)
    simp only [mul_one, id] at hd
    exact hd.congr (fun u hu => tentDistortion_of_ge hc0 hc1 (hx.trans (le_of_lt hu)))
      (tentDistortion_of_ge hc0 hc1 hx)

/-- Away from the kink, `tentDistortion c` is differentiable with derivative `tentDeriv c`. -/
theorem hasDerivAt_tentDistortion (hc0 : 0 < c) (hc1 : c < 1) {x : ℝ} (hx : x ≠ c) :
    HasDerivAt (tentDistortion c) (tentDeriv c x) x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [show tentDeriv c x = 1 + 1 / (4 * c) by simp [tentDeriv, hx]]
    have hd := ((hasDerivAt_id x).const_mul (1 + 1 / (4 * c))).congr_of_eventuallyEq
      (show tentDistortion c =ᶠ[𝓝 x] fun u => (1 + 1 / (4 * c)) * id u by
        filter_upwards [Iio_mem_nhds hx] with u hu
        exact tentDistortion_of_le hc0 hc1 (le_of_lt hu))
    simpa using hd
  · rw [show tentDeriv c x = 1 - 1 / (4 * (1 - c)) by simp [tentDeriv, not_lt.2 hx.le]]
    have hd := (((hasDerivAt_id x).const_mul (1 - 1 / (4 * (1 - c)))).add_const
      (1 / (4 * (1 - c)))).congr_of_eventuallyEq
      (show tentDistortion c =ᶠ[𝓝 x]
          fun u => (1 - 1 / (4 * (1 - c))) * id u + 1 / (4 * (1 - c)) by
        filter_upwards [Ioi_mem_nhds hx] with u hu
        exact tentDistortion_of_ge hc0 hc1 (le_of_lt hu))
    simpa using hd

theorem antitone_tentDeriv (hc0 : 0 < c) (hc1 : c < 1) : Antitone (tentDeriv c) := by
  intro x y hxy
  have h1 : 0 ≤ 1 / (4 * c) := by positivity
  have h2 : 0 ≤ 1 / (4 * (1 - c)) := div_nonneg zero_le_one (by linarith)
  unfold tentDeriv
  split_ifs <;> linarith

/-- The bounded evaluation `h ↦ h · 1_{(−∞, s]}` on `E₀ = ℝ`. -/
noncomputable def iicIndicatorEval (s : ℝ) : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun h x := h * (Iic s).indicator (fun _ => 1) x
  map_add' h h' := by funext x; simp [add_mul]
  map_smul' c h := by funext x; simp [mul_assoc]

theorem iicIndicatorEval_apply (s h x : ℝ) :
    iicIndicatorEval s h x = h * (Iic s).indicator (fun _ => 1) x := rfl

theorem isBoundedEval_iicIndicatorEval (s : ℝ) : IsBoundedEval volume (iicIndicatorEval s) where
  abs_le h x := by
    rw [iicIndicatorEval_apply, abs_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    by_cases hx : x ∈ Iic s
    · rw [indicator_of_mem hx, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  aestronglyMeasurable h :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable

/-- The derivative integrand of `tentDistortion c` at the uniform distribution function along
`1_{(0,1)} · h 1_{(−∞, s]}` integrates to `h · g_c(s)`, also when the kink `c` lies in
`(0, s)`. -/
theorem integral_concaveDirDeriv_tent_iicIndicatorEval (hc0 : 0 < c) (hc1 : c < 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (h : ℝ) :
    ∫ x, concaveDirDeriv (tentDistortion c) (uniformCDF x)
      (unitIntervalWeight x * iicIndicatorEval s h x) = h * tentDistortion c s := by
  have hpt : ∀ᵐ x ∂volume, concaveDirDeriv (tentDistortion c) (uniformCDF x)
      (unitIntervalWeight x * iicIndicatorEval s h x) =
      (Ioc (0 : ℝ) s).indicator (tentDeriv c) x * h := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)] with x hxc
    have hxc' : x ≠ c := hxc
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hw : unitIntervalWeight x = 1 := indicator_of_mem hx _
      rw [hw, one_mul, uniformCDF_of_mem ⟨hx.1.le, hx.2.le⟩,
        concaveDirDeriv_of_hasDerivAt hx.1 hx.2 (hasDerivAt_tentDistortion hc0 hc1 hxc'),
        iicIndicatorEval_apply]
      by_cases hq : x ≤ s
      · rw [indicator_of_mem (show x ∈ Iic s from hq),
          indicator_of_mem (show x ∈ Ioc (0 : ℝ) s from ⟨hx.1, hq⟩)]
        ring
      · rw [indicator_of_notMem (show x ∉ Iic s from hq),
          indicator_of_notMem (show x ∉ Ioc (0 : ℝ) s from fun h => hq h.2)]
        ring
    · have hw : unitIntervalWeight x = 0 := indicator_of_notMem hx _
      rw [hw, zero_mul, concaveDirDeriv_zero,
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) s from fun h =>
          hx ⟨h.1, by linarith [h.2]⟩), zero_mul]
  rw [integral_congr_ae hpt, integral_mul_const, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hs0,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs0
      (continuous_tentDistortion c).continuousOn
      (fun x _ => hasDerivWithinAt_tentDistortion hc0 hc1 x)
      (antitone_tentDeriv hc0 hc1).intervalIntegrable,
    tentDistortion_zero hc0 hc1, sub_zero, mul_comm]

/-- **All `g_c` have the same risk at the uniform distribution function**:
`R_{g_c}(F) = ∫_0^1 (g_c(t) − 1) dt = −3/8` for every `c ∈ (0, 1)`. -/
theorem distortionOfCDF_tentDistortion_uniformCDF (hc0 : 0 < c) (hc1 : c < 1) :
    distortionOfCDF (tentDistortion c) uniformCDF = -3 / 8 := by
  have h1c : 0 < 1 - c := by linarith
  unfold distortionOfCDF distortionFunctional
  simp_rw [comp_uniformCDF_sub_eq_indicator (tentDistortion_zero hc0 hc1)
    (tentDistortion_one hc0 hc1)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => tentDistortion c t - 1) volume a b :=
    fun a b => ((continuous_tentDistortion c).sub continuous_const).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c 1)]
  have e1 : ∫ t in (0 : ℝ)..c, (tentDistortion c t - 1) =
      ∫ t in (0 : ℝ)..c, ((1 + 1 / (4 * c)) * t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc0.le] at ht
    simp only [tentDistortion_of_le hc0 hc1 ht.2]
  have e2 : ∫ t in c..1, (tentDistortion c t - 1) =
      ∫ t in c..1, ((1 - 1 / (4 * (1 - c))) * t + 1 / (4 * (1 - c)) - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc1.le] at ht
    simp only [tentDistortion_of_ge hc0 hc1 ht.1]
  have hl : ∀ A a b : ℝ, IntervalIntegrable (fun t : ℝ => A * t) volume a b := fun A a b =>
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hl2 : ∀ A C a b : ℝ, IntervalIntegrable (fun t : ℝ => A * t + C) volume a b :=
    fun A C a b =>
      ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  rw [e1, e2, intervalIntegral.integral_sub (hl _ _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (hl2 _ _ _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (hl _ _ _) intervalIntegrable_const]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem tentDistortion_fiveEighths_le {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    tentDistortion c (5 / 8) ≤ 7 / 8 := by
  obtain ⟨hc1, hc2⟩ := hc
  rcases le_total c (5 / 8) with h | h
  · refine (min_le_right _ _).trans ?_
    have : 1 / (4 * (1 - c)) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · refine (min_le_left _ _).trans ?_
    have : 1 / (4 * c) ≤ 2 / 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith

theorem le_tentDistortion_fiveEighths {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    13 / 16 ≤ tentDistortion c (5 / 8) := by
  obtain ⟨hc1, hc2⟩ := hc
  refine le_min ?_ ?_
  · have : 1 / 3 ≤ 1 / (4 * c) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have : 1 / 2 ≤ 1 / (4 * (1 - c)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith

theorem tentDistortion_fiveEighths_self : tentDistortion (5 / 8) (5 / 8) = 7 / 8 := by
  rw [tentDistortion_of_le (by norm_num) (by norm_num) le_rfl]
  norm_num

theorem tentDistortion_half_fiveEighths : tentDistortion (1 / 2) (5 / 8) = 13 / 16 := by
  rw [tentDistortion_of_ge (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The index set `[1/2, 3/4]` of the witness family. -/
abbrev TentIndex : Type := Icc (1 / 2 : ℝ) (3 / 4)

instance : Nonempty TentIndex := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

theorem tentIndex_pos (c : TentIndex) : 0 < (c : ℝ) := by linarith [c.2.1]

theorem tentIndex_lt_one (c : TentIndex) : (c : ℝ) < 1 := by linarith [c.2.2]

theorem continuous_tentDistortion_index (u : ℝ) :
    Continuous fun c : TentIndex => tentDistortion c u := by
  have h0 : ∀ c : TentIndex, 4 * (c : ℝ) ≠ 0 := fun c => by linarith [tentIndex_pos c]
  have h1 : ∀ c : TentIndex, 4 * (1 - (c : ℝ)) ≠ 0 := fun c => by linarith [tentIndex_lt_one c]
  have hA : Continuous fun c : TentIndex => 1 / (4 * (c : ℝ)) :=
    continuous_const.div (continuous_const.mul continuous_subtypeVal) h0
  have hB : Continuous fun c : TentIndex => 1 / (4 * (1 - (c : ℝ))) :=
    continuous_const.div (continuous_const.mul (continuous_const.sub continuous_subtypeVal)) h1
  unfold tentDistortion
  exact ((continuous_const.add hA).mul continuous_const).min
    (((continuous_const.sub hB).mul continuous_const).add hB)

theorem distortionSlope_tentDistortion_le {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) {a : ℝ}
    (ha : 0 < a) : distortionSlope (tentDistortion c) (1 / 2) a ≤ 3 / 2 := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : c < 1 := by linarith [hc.2]
  rw [distortionSlope, tentDistortion_zero hc0 hc1, sub_zero, div_le_iff₀ (by positivity)]
  refine (min_le_left _ _).trans ?_
  have : 1 / (4 * c) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [hc.1]
  nlinarith

theorem abs_unitIntervalWeight_mul_distortionSlope_tent_le {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) (x : ℝ) :
    |unitIntervalWeight x| * distortionSlope (tentDistortion c) (1 / 2) (uniformCDF x) ≤
      3 / 2 * unitIntervalWeight x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hw : unitIntervalWeight x = 1 := indicator_of_mem hx _
    rw [hw, abs_one, one_mul, mul_one, uniformCDF_of_mem ⟨hx.1.le, hx.2.le⟩]
    exact distortionSlope_tentDistortion_le hc hx.1
  · have hw : unitIntervalWeight x = 0 := indicator_of_notMem hx _
    simp [hw]

theorem integrable_abs_unitIntervalWeight_mul_distortionSlope_tent {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    Integrable fun x => |unitIntervalWeight x| *
      distortionSlope (tentDistortion c) (1 / 2) (uniformCDF x) := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hmeas : Measurable fun x =>
      distortionSlope (tentDistortion c) (1 / 2) (uniformCDF x) := by
    unfold distortionSlope
    exact (((continuous_tentDistortion c).comp (continuous_const.mul continuous_uniformCDF)).sub
      continuous_const).measurable.div (continuous_const.mul continuous_uniformCDF).measurable
  refine Integrable.mono' (integrable_unitIntervalWeight.const_mul (3 / 2))
    ((continuous_abs.measurable.comp measurable_unitIntervalWeight).mul hmeas).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ |unitIntervalWeight x| *
      distortionSlope (tentDistortion c) (1 / 2) (uniformCDF x) :=
    abs_mul_distortionSlope_nonneg (monotoneOn_tentDistortion hc0 hc.2) (by norm_num)
      (by norm_num) (uniformCDF_mem x) (unitIntervalWeight_eq_zero_of_uniformCDF_eq_zero x)
      (w := unitIntervalWeight) (F := uniformCDF)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact abs_unitIntervalWeight_mul_distortionSlope_tent_le hc x

/-- The level-set condition at the uniform distribution function with weight `1_{(0,1)}`. -/
theorem volume_setOf_uniformCDF_eq_and_ne_zero (s : ℝ) :
    volume {x | uniformCDF x = s ∧ unitIntervalWeight x ≠ 0} = 0 := by
  refine measure_setOf_eq_and_ne_zero_of_injOn (T := Ioo (0 : ℝ) 1) ?_
    (fun x hx => indicator_of_notMem hx _) s
  intro x hx y hy hxy
  rwa [uniformCDF_of_mem ⟨hx.1.le, hx.2.le⟩, uniformCDF_of_mem ⟨hy.1.le, hy.2.le⟩] at hxy

/-- **Non-vacuity of `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax_of_level`
(KSZ15, Theorem 2.4, (8)) with an AVaR-type family whose kinks sweep an interval of levels.**
The family `g_c(u) = u + (1/4) min(u/c, (1 − u)/(1 − c))`, `c ∈ [1/2, 3/4]`, of concave
distortions (each a mixture of the mean and `AV@R` at level `c`, with its kink at `c`), at the
uniform distribution function on `[0, 1]`, where all `R_{g_c}(F)` equal `−3/8`. With the weight
`1_{(0,1)}`, `γ = 1/2` and increments `h · 1_{(−∞, 5/8]}`, `h ∈ ℝ`, the risk functional
`G ↦ sup_c R_{g_c}(G)` has the quasi-Hadamard directional derivative
`h ↦ sup_c g_c(5/8) h = max(7h/8, 13h/16)`, not linear. For `h > 0` the supremum is attained
only at the interior index `c = 5/8`, whose kink is the endpoint of the support `(0, 5/8]` of
the direction (`tentDistortion_fiveEighths_lt`); for `h < 0` only at `c = 1/2`. The kinks of
`g_c`, `c ∈ (1/2, 5/8)`, lie inside that support. The continuity of `c ↦ g_c′(x±)`, required by
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax`, fails at every
`x ∈ (1/2, 3/4)`, so its hypothesis fails (`not_ae_continuous_distortionDerivs_tentDistortion`)
and that theorem does not apply. Since the direction space is one-dimensional, the derivative
coincides with that of the two-element family `{g_{1/2}, g_{5/8}}`; a witness whose derivative is
not that of any finite subfamily is not formalized. -/
theorem quasiHadamardDirDiff_iSup_tentDistortion_uniformCDF :
    QuasiHadamardDirDiff (fun G => ⨆ c : TentIndex, distortionOfCDF (tentDistortion c) G)
      {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1} uniformCDF
      (weightedEmbedOf unitIntervalWeight (iicIndicatorEval (5 / 8))) univ
      (fun h => max (7 / 8 * h) (13 / 16 * h)) := by
  have hc0 : ∀ c : TentIndex, 0 < (c : ℝ) := tentIndex_pos
  have hc1 : ∀ c : TentIndex, (c : ℝ) < 1 := tentIndex_lt_one
  obtain ⟨-, key⟩ := quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax_of_level
    (ι := TentIndex) (g := fun c => tentDistortion c) (γ := 1 / 2)
    (Φ := fun x => 3 / 2 * unitIntervalWeight x)
    (Ψ := fun x => (Icc (0 : ℝ) 1).indicator (fun _ => 1) x)
    (b := fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (Vφ := {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1})
    (isBoundedEval_iicIndicatorEval (5 / 8)) (fun c => concaveOn_tentDistortion c)
    (fun c => monotoneOn_tentDistortion (hc0 c) c.2.2) (by norm_num) (by norm_num)
    (fun u _ => continuous_tentDistortion_index u)
    (Eventually.of_forall uniformCDF_mem) continuous_uniformCDF.aestronglyMeasurable
    measurable_unitIntervalWeight.aestronglyMeasurable
    (Eventually.of_forall unitIntervalWeight_eq_zero_of_uniformCDF_eq_zero)
    (fun c => integrable_abs_unitIntervalWeight_mul_distortionSlope_tent c.2)
    (integrable_unitIntervalWeight.const_mul (3 / 2))
    (fun c => Eventually.of_forall (abs_unitIntervalWeight_mul_distortionSlope_tent_le c.2))
    (fun s _ => volume_setOf_uniformCDF_eq_and_ne_zero s)
    (fun c => integrable_comp_uniformCDF_sub (continuous_tentDistortion c)
      (tentDistortion_zero (hc0 c) (hc1 c)) (tentDistortion_one (hc0 c) (hc1 c)))
    ((integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc)
    (fun c => Eventually.of_forall fun x => by
      rw [comp_uniformCDF_sub_eq_indicator (tentDistortion_zero (hc0 c) (hc1 c))
        (tentDistortion_one (hc0 c) (hc1 c))]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hm := monotoneOn_tentDistortion (hc0 c) c.2.2
        have h0 := hm ⟨le_rfl, zero_le_one⟩ hx hx.1
        have h1 := hm hx ⟨zero_le_one, le_rfl⟩ hx.2
        rw [tentDistortion_zero (hc0 c) (hc1 c)] at h0
        rw [tentDistortion_one (hc0 c) (hc1 c)] at h1
        rw [abs_le]
        constructor <;> linarith
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero])
    (fun G hG => Eventually.of_forall hG) univ
  convert key using 2 with G h
  · rfl
  · have hA : {i : TentIndex | ∀ k : TentIndex,
        distortionFunctional volume (tentDistortion k) (fun t => (Ici (0 : ℝ)).indicator
          (fun _ => 1) t) uniformCDF ≤ distortionFunctional volume (tentDistortion i)
          (fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t) uniformCDF} = univ := by
      refine eq_univ_of_forall fun i k => ?_
      have h1 := distortionOfCDF_tentDistortion_uniformCDF (hc0 k) (hc1 k)
      have h2 := distortionOfCDF_tentDistortion_uniformCDF (hc0 i) (hc1 i)
      unfold distortionOfCDF at h1 h2
      rw [h1, h2]
    rw [hA, image_univ]
    simp only [integral_concaveDirDeriv_tent_iicIndicatorEval (hc0 _) (hc1 _)
      (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1)]
    have hle : ∀ c : TentIndex, h * tentDistortion c (5 / 8) ≤ max (7 / 8 * h) (13 / 16 * h) := by
      intro c
      have h1 := tentDistortion_fiveEighths_le c.2
      have h2 := le_tentDistortion_fiveEighths c.2
      rcases le_total 0 h with hh | hh
      · exact (by nlinarith : h * tentDistortion c (5 / 8) ≤ 7 / 8 * h).trans (le_max_left _ _)
      · exact (by nlinarith : h * tentDistortion c (5 / 8) ≤ 13 / 16 * h).trans
          (le_max_right _ _)
    have hbd : BddAbove (range fun c : TentIndex => h * tentDistortion c (5 / 8)) :=
      ⟨_, by rintro _ ⟨c, rfl⟩; exact hle c⟩
    refine le_antisymm (max_le ?_ ?_) (csSup_le (range_nonempty _) ?_)
    · refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨⟨5 / 8, by norm_num, by norm_num⟩, rfl⟩)
      simp only [tentDistortion_fiveEighths_self]
      ring
    · refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩)
      simp only [tentDistortion_half_fiveEighths]
      ring
    · rintro _ ⟨c, rfl⟩
      exact hle c

/-- The derivative of the witness is not linear. -/
theorem tent_deriv_not_linear :
    max (7 / 8 * (1 : ℝ)) (13 / 16 * 1) + max (7 / 8 * (-1 : ℝ)) (13 / 16 * (-1)) = 1 / 16 := by
  norm_num

/-- For `h > 0` the supremum over the witness family is attained only at the interior index
`c = 5/8`: `g_c(5/8) < 7/8` for every other `c ∈ [1/2, 3/4]`. -/
theorem tentDistortion_fiveEighths_lt {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4))
    (hne : c ≠ 5 / 8) : tentDistortion c (5 / 8) < 7 / 8 := by
  obtain ⟨hc1, hc2⟩ := hc
  rcases lt_or_gt_of_ne hne with h | h
  · refine (min_le_right _ _).trans_lt ?_
    have : 1 / (4 * (1 - c)) < 2 / 3 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith
  · refine (min_le_left _ _).trans_lt ?_
    have : 1 / (4 * c) < 2 / 5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith

/-- The right derivative of `tentDistortion c` at `x ∈ (0, 1)` is `tentDeriv c x`. -/
theorem distortionRightDeriv_tentDistortion (hc0 : 0 < c) (hc1 : c < 1) {x : ℝ}
    (hx1 : x < 1) : distortionRightDeriv (tentDistortion c) x = tentDeriv c x :=
  ((hasDerivWithinAt_tentDistortion hc0 hc1 x).Ici_of_Ioi.mono
    (Icc_subset_Ici_self : Icc x 1 ⊆ Ici x)).derivWithin
    (uniqueDiffOn_Icc hx1 x (left_mem_Icc.2 hx1.le))

/-- **The kinks of the witness family sweep `(1/2, 3/4)`**: for every `x ∈ (1/2, 3/4)` the map
`c ↦ g_c′(x+)` is discontinuous at `c = x`, so the continuity hypothesis of
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax` fails on a set of `x` of
positive Lebesgue measure on which the weight `1_{(0,1)}` is nonzero. -/
theorem not_continuous_distortionRightDeriv_tentDistortion {x : ℝ}
    (hx : x ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ¬ Continuous fun c : TentIndex => distortionRightDeriv (tentDistortion c) x := by
  intro hcont
  have hx1 : x < 1 := by linarith [hx.2]
  set x₀ : TentIndex := ⟨x, hx.1.le, hx.2.le⟩
  have hval : distortionRightDeriv (tentDistortion (x₀ : ℝ)) x < 1 := by
    rw [distortionRightDeriv_tentDistortion (tentIndex_pos x₀) (tentIndex_lt_one x₀) hx1]
    simp only [x₀, tentDeriv, lt_irrefl, ↓reduceIte]
    have : 0 < 1 / (4 * (1 - x)) := div_pos one_pos (by linarith)
    linarith
  have hδ : ∀ k : ℕ, 0 < (3 / 4 - x) / ((k : ℝ) + 2) := fun k =>
    div_pos (by linarith [hx.2]) (by positivity)
  have hδle : ∀ k : ℕ, (3 / 4 - x) / ((k : ℝ) + 2) ≤ 3 / 4 - x := fun k =>
    div_le_self (by linarith [hx.2]) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  let s : ℕ → TentIndex := fun k =>
    ⟨x + (3 / 4 - x) / ((k : ℝ) + 2), by linarith [hx.1, hδ k], by linarith [hδle k]⟩
  have hs : Tendsto s atTop (𝓝 x₀) := by
    refine tendsto_subtype_rng.2 ?_
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_add_two (3 / 4 - x))
  obtain ⟨k, hk⟩ := (((hcont.tendsto x₀).comp hs).eventually (gt_mem_nhds hval)).exists
  have hsk : x < (s k : ℝ) := by
    show x < x + (3 / 4 - x) / ((k : ℝ) + 2)
    linarith [hδ k]
  have : distortionRightDeriv (tentDistortion (s k : ℝ)) x < 1 := hk
  rw [distortionRightDeriv_tentDistortion (tentIndex_pos (s k)) (tentIndex_lt_one (s k)) hx1]
    at this
  simp only [tentDeriv, hsk, ↓reduceIte] at this
  have : 0 < 1 / (4 * (s k : ℝ)) := div_pos one_pos (by linarith [tentIndex_pos (s k)])
  linarith

/-- **The continuity hypothesis of the earlier compact-family theorems fails for the witness**:
the statement that for a.e. `x` with `1_{(0,1)}(x) ≠ 0` the maps `c ↦ g_c′(F(x)+)` and
`c ↦ g_c′(F(x)−)` are continuous, assumed by
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval` and
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax`, is false for the family
`tentDistortion c`, `c ∈ [1/2, 3/4]`, at the uniform distribution function. -/
theorem not_ae_continuous_distortionDerivs_tentDistortion :
    ¬ ∀ᵐ x ∂(volume : Measure ℝ), unitIntervalWeight x ≠ 0 →
      Continuous (fun c : TentIndex => distortionRightDeriv (tentDistortion c) (uniformCDF x)) ∧
      Continuous (fun c : TentIndex => distortionLeftDeriv (tentDistortion c) (uniformCDF x)) := by
  intro h
  have hne : (volume : Measure ℝ).restrict (Ioo (1 / 2 : ℝ) (3 / 4)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    norm_num
  have := ae_neBot.2 hne
  obtain ⟨x, hxI, hx⟩ := ((ae_restrict_mem (measurableSet_Ioo (a := (1 / 2 : ℝ)) (b := 3 / 4))).and
    (ae_restrict_of_ae h)).exists
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  have hw : unitIntervalWeight x = 1 := indicator_of_mem hx01 _
  have hc := (hx (by rw [hw]; exact one_ne_zero)).1
  rw [uniformCDF_of_mem ⟨hx01.1.le, hx01.2.le⟩] at hc
  exact not_continuous_distortionRightDeriv_tentDistortion hxI hc

end TentWitness

end EmpiricalProcess
