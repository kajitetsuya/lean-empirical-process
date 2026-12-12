/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxChernoffAtoms

/-!
# Least concave majorants, the Grenander estimator and the switching relation

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405). The
maximum likelihood estimator `f̂ₙ` of a nonincreasing density on `[0, ∞)` is the left derivative
of the least concave majorant of the empirical distribution function `𝔽ₙ`. With `ŝₙ(a)` the
largest point of maximum of `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0`, the switching relation
`f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (p. 403; the book refers to Lemma 4.1 of van der Laan and van der Vaart
(2006) for a proof) reduces the limit law of `n^{1/3}(f̂ₙ(t) − f(t))` to that of a rescaled
argmax. This file defines the least concave majorant and the Grenander estimator, proves the
switching relation, and states Example 3.2.14 with no assumption on the estimator.

## Main declarations

* `leastConcaveMajorant S F`: the infimum of the affine majorants of `F` on `S`.
  `concaveOn_leastConcaveMajorant`, `le_leastConcaveMajorant`: it is a concave majorant of `F`
  on a convex `S`; `leastConcaveMajorant_le_of_concaveOn`: it lies below every concave majorant
  of `F` on `S` at every interior point of `S`, so it agrees with the least concave majorant
  there. At boundary points of `S` it is the upper semicontinuous concave hull and may be larger
  (for `S = [0, ∞)`, `F(0) = −1` and `F = 0` on `(0, ∞)` its value at `0` is `0`); outside `S`
  its value is not meaningful.
* `leftDeriv_leastConcaveMajorant_lt_iff`: **the switching relation for a step function**. If
  `K ⊆ [0, ∞)` is finite and for every `u ≥ 0` some `k ∈ K` has `k ≤ u` and `F(k) = F(u)` (e.g. a
  right-continuous step function with jumps in `K`), `a > 0`, and `s ≥ 0` is the largest point of
  maximum of `u ↦ F(u) − au` over `u ≥ 0`, then for every `t > 0` the left derivative at `t` of
  the least concave majorant of `F` on `[0, ∞)` is `< a` if and only if `s < t`.
* `MonotoneDensity.grenanderEstimator`: the left derivative of the least concave majorant of
  `𝔽ₙ` on `[0, ∞)`. `MonotoneDensity.lastSwitchingArgmax y a`: the largest point of maximum of
  `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0`.
* `MonotoneDensity.grenanderEstimator_lt_iff`: **the book's switching relation**
  `f̂ₙ(t) < a ⟺ ŝₙ(a) < t`, for every sample, `t > 0` and `a > 0`.
* `MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff`: **Example 3.2.14 for the
  Grenander estimator**: `P(n^{1/3}(f̂ₙ(t) − p(t)) < x) → P(|4p′(t)p(t)|^{1/3} ĝ < x)` for every
  `x`, `ĝ` the point of maximum of `ℤ(g) − g²` for a standard two-sided Brownian motion `ℤ`.
* `MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff_exponential`: non-vacuity,
  for the standard exponential law at `t = 1`.

## Compared with the book

* The book writes `ŝₙ(a) = argmax_s {𝔽ₙ(s) − as}` with no range for `s`; over all of `ℝ` the
  criterion is unbounded above for `a > 0` (`𝔽ₙ(s) − as → ∞` as `s → −∞`). The range here is
  `s ≥ 0`, the support of the density, as in the book's Figure 3.2.1.
* The book defines `ŝₙ(a)` for `a > 0` and fixes `t > 0`, so its "for every `t` and `a`" refers
  to these ranges; the relation is proved for all such `t` and `a` and every sample (observations
  may be negative or tied). For `a ≤ 0` the estimator is never `< a`
  (`grenanderEstimator_nonneg`). The caption of the book's Figure 3.2.1 uses `≤` heuristically.
* The sample law need not be supported on `[0, ∞)`; only the density's behaviour on `[0, ∞)`
  and at `t` enters, as in `MonotoneDensity.tendsto_measure_grenander_lt_chernoff`.
* The book's footnote that the relation fails with `≤` in place of `<` is proved in
  `EmpiricalProcess.Statistics.ArgmaxGrenanderSwitchingLe`
  (`MonotoneDensity.not_grenanderEstimator_le_iff`).

## Not formalized

* Nothing further in this file. That the Grenander estimator is the maximum likelihood estimator
  over nonincreasing densities is `MonotoneDensity.grenanderEstimator_isMLE` in
  `EmpiricalProcess.Statistics.ArgmaxGrenanderMLE`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

section ConcaveMajorant

/-- **The least concave majorant** of `F` on `S`: the infimum over all affine functions
`u ↦ q₁ + q₂u` with `F ≤ q₁ + q₂u` on `S` of `q₁ + q₂s`. On a convex `S` it is a concave majorant
of `F` (`concaveOn_leastConcaveMajorant`, `le_leastConcaveMajorant`) and at interior points it
lies below every concave majorant (`leastConcaveMajorant_le_of_concaveOn`), so there it agrees
with the least concave majorant. At boundary points of `S` it is the upper semicontinuous concave
hull and may be larger than the least concave majorant: for `S = [0, ∞)`, `F(0) = −1` and `F = 0`
on `(0, ∞)`, its value at `0` is `0`. Outside `S` the value is not meaningful (typically `0`), and
if `F` has no affine majorant on `S`, the value is the junk value `0`. -/
noncomputable def leastConcaveMajorant (S : Set ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ⨅ q : {q : ℝ × ℝ // ∀ u ∈ S, F u ≤ q.1 + q.2 * u}, (q.1.1 + q.1.2 * s)

variable {S : Set ℝ} {F : ℝ → ℝ}

private theorem bddBelow_range_affineMajorant {s : ℝ} (hs : s ∈ S) :
    BddBelow (range fun q : {q : ℝ × ℝ // ∀ u ∈ S, F u ≤ q.1 + q.2 * u} =>
      q.1.1 + q.1.2 * s) :=
  ⟨F s, by rintro _ ⟨q, rfl⟩; exact q.2 s hs⟩

/-- The least concave majorant lies below every affine majorant on `S`, at points of `S`. -/
theorem leastConcaveMajorant_le {s : ℝ} (hs : s ∈ S) {q : ℝ × ℝ}
    (hq : ∀ u ∈ S, F u ≤ q.1 + q.2 * u) : leastConcaveMajorant S F s ≤ q.1 + q.2 * s :=
  ciInf_le (bddBelow_range_affineMajorant hs) ⟨q, hq⟩

/-- The least concave majorant is a majorant, if `F` has some affine majorant on `S`. -/
theorem le_leastConcaveMajorant (hne : ∃ q : ℝ × ℝ, ∀ u ∈ S, F u ≤ q.1 + q.2 * u) {s : ℝ}
    (hs : s ∈ S) : F s ≤ leastConcaveMajorant S F s := by
  obtain ⟨q, hq⟩ := hne
  have : Nonempty {q : ℝ × ℝ // ∀ u ∈ S, F u ≤ q.1 + q.2 * u} := ⟨⟨q, hq⟩⟩
  exact le_ciInf fun q' => q'.2 s hs

/-- The least concave majorant is concave on a convex `S`, if `F` has some affine majorant. -/
theorem concaveOn_leastConcaveMajorant (hS : Convex ℝ S)
    (hne : ∃ q : ℝ × ℝ, ∀ u ∈ S, F u ≤ q.1 + q.2 * u) :
    ConcaveOn ℝ S (leastConcaveMajorant S F) := by
  refine ⟨hS, fun x hx y hy α β hα hβ hαβ => ?_⟩
  obtain ⟨q, hq⟩ := hne
  have : Nonempty {q : ℝ × ℝ // ∀ u ∈ S, F u ≤ q.1 + q.2 * u} := ⟨⟨q, hq⟩⟩
  refine le_ciInf fun q' => ?_
  have h1 := leastConcaveMajorant_le hx q'.2
  have h2 := leastConcaveMajorant_le hy q'.2
  simp only [smul_eq_mul]
  calc α * leastConcaveMajorant S F x + β * leastConcaveMajorant S F y
      ≤ α * (q'.1.1 + q'.1.2 * x) + β * (q'.1.1 + q'.1.2 * y) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
    _ = q'.1.1 + q'.1.2 * (α * x + β * y) := by linear_combination q'.1.1 * hαβ

/-- **Minimality**: at interior points of `S`, the least concave majorant lies below every
concave function `g ≥ F` on `S` (a supporting line of `g` is an affine majorant of `F`). This
fails at boundary points: for `S = [0, ∞)`, `F(0) = −1`, `F = 0` on `(0, ∞)`, the concave
majorant `g = F` has `g(0) = −1 < 0 = leastConcaveMajorant S F 0`. -/
theorem leastConcaveMajorant_le_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g)
    (hFg : ∀ u ∈ S, F u ≤ g u) {s : ℝ} (hs : s ∈ interior S) :
    leastConcaveMajorant S F s ≤ g s := by
  have hc : ConvexOn ℝ S (-g) := hg.neg
  set β := derivWithin (-g) (Iio s) s with hβ
  have hmaj : ∀ u ∈ S, F u ≤ (g s + β * s) + (-β) * u := by
    intro u hu
    refine (hFg u hu).trans ?_
    rcases lt_trichotomy u s with h | h | h
    · have h1 := hc.slope_le_leftDeriv_of_mem_interior hu hs h
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      simp only [Pi.neg_apply] at h1
      linarith
    · rw [h]; linarith
    · have h1 := hc.rightDeriv_le_slope_of_mem_interior hs hu h
      have h2 := hc.leftDeriv_le_rightDeriv_of_mem_interior hs
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      simp only [Pi.neg_apply] at h1
      have h3 : β * (u - s) ≤ derivWithin (-g) (Ioi s) s * (u - s) :=
        mul_le_mul_of_nonneg_right h2 (sub_pos.2 h).le
      linarith
  have := leastConcaveMajorant_le (q := (g s + β * s, -β)) (interior_subset hs) hmaj
  linarith

/-- A function concave on `[0, ∞)` has a left derivative at every `t > 0`. -/
private theorem differentiableWithinAt_Iio_of_concaveOn_Ici {C : ℝ → ℝ}
    (hC : ConcaveOn ℝ (Ici 0) C) {t : ℝ} (ht : 0 < t) : DifferentiableWithinAt ℝ C (Iio t) t := by
  have h := hC.neg.differentiableWithinAt_Iio_of_mem_interior (by rwa [interior_Ici])
  simpa using h.neg

/-- For `C` concave on `[0, ∞)` and `t > 0`: if `C(t) − C(r) ≥ a(t − r)` for all `r ∈ [0, t)`,
then the left derivative of `C` at `t` is at least `a`. -/
private theorem le_leftDeriv_of_concaveOn_Ici {C : ℝ → ℝ} (hC : ConcaveOn ℝ (Ici 0) C)
    {t a : ℝ} (ht : 0 < t) (h : ∀ r, 0 ≤ r → r < t → a * (t - r) ≤ C t - C r) :
    a ≤ derivWithin C (Iio t) t := by
  have hd := (differentiableWithinAt_Iio_of_concaveOn_Ici hC ht).hasDerivWithinAt
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hd
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  rw [slope_comm, slope_def_field, le_div_iff₀ (sub_pos.2 hr.2)]
  exact h r hr.1.le hr.2

/-- **The switching relation for a step function.** Let `K ⊆ [0, ∞)` be finite and suppose that
for every `u ≥ 0` some `k ∈ K` has `k ≤ u` and `F(k) = F(u)` (e.g. a right-continuous step
function with jumps in `K` only, such as an empirical distribution function). Let `a > 0` and let
`s ≥ 0` be the largest point of maximum of `u ↦ F(u) − au` over `u ≥ 0`. Then for every `t > 0`
the left derivative at `t` of the least concave majorant of `F` on `[0, ∞)` is `< a` if and only
if `s < t`. -/
theorem leftDeriv_leastConcaveMajorant_lt_iff {K : Finset ℝ} (hK0 : ∀ k ∈ K, 0 ≤ k)
    (hK : ∀ u, 0 ≤ u → ∃ k ∈ K, k ≤ u ∧ F k = F u) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hmax : ∀ u, 0 ≤ u → F u - a * u ≤ F s - a * s)
    (hlast : ∀ u, s < u → F u - a * u < F s - a * s) {t : ℝ} (ht : 0 < t) :
    derivWithin (leastConcaveMajorant (Ici 0) F) (Iio t) t < a ↔ s < t := by
  set C := leastConcaveMajorant (Ici 0) F with hCdef
  set M := F s - a * s with hM
  have hq0 : ∀ u ∈ Ici (0 : ℝ), F u ≤ (M, a).1 + (M, a).2 * u := fun u hu => by
    have := hmax u hu; simp only; linarith
  have hne : ∃ q : ℝ × ℝ, ∀ u ∈ Ici (0 : ℝ), F u ≤ q.1 + q.2 * u := ⟨_, hq0⟩
  have hconc : ConcaveOn ℝ (Ici 0) C := concaveOn_leastConcaveMajorant (convex_Ici 0) hne
  have hCle : ∀ u, 0 ≤ u → C u ≤ M + a * u := fun u hu => leastConcaveMajorant_le hu hq0
  have hCs : C s = M + a * s := by
    refine le_antisymm (hCle s hs) ?_
    have := le_leastConcaveMajorant hne (show s ∈ Ici 0 from hs)
    rw [hM]; linarith
  -- strictly below the line of slope `a` to the right of `s`
  have hstrict : ∀ u, s < u → C u < M + a * u := by
    intro u hsu
    have hu0 : 0 ≤ u := hs.trans hsu.le
    obtain ⟨k0, hk0K, -, -⟩ := hK 0 le_rfl
    have hKne : K.Nonempty := ⟨k0, hk0K⟩
    have h1 : ∀ᶠ b in 𝓝[<] a, 0 < b :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT ha) fun b hb => hb.1
    have h2 : ∀ᶠ b in 𝓝[<] a, ∀ k ∈ K, F k - b * k + b * u < M + a * u := by
      rw [eventually_all_finset]
      intro k hk
      rcases lt_or_ge k u with hku | hku
      · filter_upwards [self_mem_nhdsWithin] with b (hb : b < a)
        have h3 := hmax k (hK0 k hk)
        have h4 : 0 < (a - b) * (u - k) := mul_pos (sub_pos.2 hb) (sub_pos.2 hku)
        linarith
      · have h3 := hlast k (hsu.trans_le hku)
        have hcont : Continuous fun b : ℝ => F k - b * k + b * u := by fun_prop
        have h4 : F k - a * k + a * u < M + a * u := by linarith
        exact nhdsWithin_le_nhds ((hcont.tendsto a).eventually (eventually_lt_nhds h4))
    obtain ⟨b, hb0, hbK⟩ := (h1.and h2).exists
    set Mb := K.sup' hKne (fun k => F k - b * k) with hMb
    have hmaj : ∀ v ∈ Ici (0 : ℝ), F v ≤ (Mb, b).1 + (Mb, b).2 * v := by
      intro v hv
      obtain ⟨k, hkK, hkv, hFk⟩ := hK v hv
      have h3 : F k - b * k ≤ Mb := Finset.le_sup' (fun k => F k - b * k) hkK
      have h4 : b * k ≤ b * v := mul_le_mul_of_nonneg_left hkv hb0.le
      simp only
      linarith
    have hlt : Mb < M + a * u - b * u :=
      (Finset.sup'_lt_iff hKne).2 fun k hk => by have := hbK k hk; linarith
    have : C u ≤ Mb + b * u := leastConcaveMajorant_le (q := (Mb, b)) hu0 hmaj
    linarith
  have hdiff := differentiableWithinAt_Iio_of_concaveOn_Ici hconc ht
  constructor
  · intro hlt
    by_contra hst
    push Not at hst
    have hge : a ≤ derivWithin C (Iio t) t := by
      refine le_leftDeriv_of_concaveOn_Ici hconc ht fun r hr0 hrt => ?_
      have hCr := hCle r hr0
      rcases hst.eq_or_lt with heq | hts
      · rw [heq, hCs]; linarith
      · have hsl := hconc.slope_anti_adjacent (show r ∈ Ici 0 from hr0)
          (show s ∈ Ici 0 from hs) hrt hts
        have hCt := hCle t ht.le
        have h5 : a ≤ (C s - C t) / (s - t) := by
          rw [le_div_iff₀ (sub_pos.2 hts)]; rw [hCs]; linarith
        have h6 := h5.trans hsl
        rwa [le_div_iff₀ (sub_pos.2 hrt)] at h6
    linarith
  · intro hst
    have h1 := hconc.leftDeriv_le_slope (show s ∈ Ici 0 from hs) (show t ∈ Ici 0 from ht.le)
      hst hdiff
    have h2 : slope C s t < a := by
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hst), hCs]
      have := hstrict t hst
      linarith
    exact h1.trans_lt h2

/-- If `F ≥ 0` on `[0, ∞)`, every affine majorant has nonnegative slope, so the least concave
majorant is nondecreasing and its left derivative at every `t > 0` is nonnegative. -/
theorem leftDeriv_leastConcaveMajorant_nonneg (hF0 : ∀ u, 0 ≤ u → 0 ≤ F u)
    (hne : ∃ q : ℝ × ℝ, ∀ u ∈ Ici (0 : ℝ), F u ≤ q.1 + q.2 * u) {t : ℝ} (ht : 0 < t) :
    0 ≤ derivWithin (leastConcaveMajorant (Ici 0) F) (Iio t) t := by
  have hconc := concaveOn_leastConcaveMajorant (convex_Ici 0) hne
  refine le_leftDeriv_of_concaveOn_Ici hconc ht fun r hr0 hrt => ?_
  obtain ⟨q, hq⟩ := hne
  have : Nonempty {q : ℝ × ℝ // ∀ u ∈ Ici (0 : ℝ), F u ≤ q.1 + q.2 * u} := ⟨⟨q, hq⟩⟩
  have hslope : ∀ q : {q : ℝ × ℝ // ∀ u ∈ Ici (0 : ℝ), F u ≤ q.1 + q.2 * u}, 0 ≤ q.1.2 := by
    intro q
    by_contra hneg
    push Not at hneg
    set u := max 0 (q.1.1 / -q.1.2) + 1 with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 := q.2 u hu0
    have h2 := hF0 u hu0
    have h3 : q.1.1 / -q.1.2 ≤ max 0 (q.1.1 / -q.1.2) := le_max_right _ _
    have h4 : q.1.1 ≤ -q.1.2 * max 0 (q.1.1 / -q.1.2) := by
      rw [div_le_iff₀ (neg_pos.2 hneg)] at h3; linarith
    have h5 : q.1.1 + q.1.2 * u = q.1.1 + q.1.2 * max 0 (q.1.1 / -q.1.2) + q.1.2 := by
      rw [hu]; ring
    linarith
  have hmono : leastConcaveMajorant (Ici 0) F r ≤ leastConcaveMajorant (Ici 0) F t :=
    le_ciInf fun q => (leastConcaveMajorant_le (show r ∈ Ici 0 from hr0) q.2).trans
      (by have := hslope q; nlinarith)
  simp only [zero_mul]
  linarith

end ConcaveMajorant

namespace MonotoneDensity

open WindowEstimator IntervalIndicators

section Switching

/-- **The Grenander estimator** at `t` for a sample `y₁, …, yₙ`: the left derivative at `t` of
the least concave majorant on `[0, ∞)` of the empirical distribution function
`𝔽ₙ(s) = n⁻¹ #{i : yᵢ ≤ s}`. -/
noncomputable def grenanderEstimator {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  derivWithin (leastConcaveMajorant (Ici 0) fun s => (n : ℝ)⁻¹ * ∑ i, halfLine s (y i))
    (Iio t) t

/-- The points `0` and `max(yᵢ, 0)`: the possible points of maximum of `s ↦ 𝔽ₙ(s) − as` over
`s ≥ 0` for `a > 0`. -/
noncomputable def switchingCandidates {n : ℕ} (y : Fin n → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image fun i => max (y i) 0)

theorem switchingCandidates_nonempty {n : ℕ} (y : Fin n → ℝ) :
    (switchingCandidates y).Nonempty :=
  Finset.insert_nonempty _ _

/-- **The largest point of maximum** of `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0` (the book's `ŝₙ(a)`, for
`a > 0`: `lastSwitchingArgmax_spec`): the largest candidate point attaining the maximum
over the candidates `switchingCandidates y`. -/
noncomputable def lastSwitchingArgmax {n : ℕ} (y : Fin n → ℝ) (a : ℝ) : ℝ :=
  ((switchingCandidates y).filter fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k =
    (switchingCandidates y).sup' (switchingCandidates_nonempty y)
      (fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k)).max' (by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' (switchingCandidates_nonempty y)
      (fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k)
    exact ⟨k, Finset.mem_filter.2 ⟨hk, he.symm⟩⟩)

private theorem nonneg_of_mem_switchingCandidates {n : ℕ} {y : Fin n → ℝ} {k : ℝ}
    (hk : k ∈ switchingCandidates y) : 0 ≤ k := by
  simp only [switchingCandidates, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hk
  rcases hk with rfl | ⟨i, rfl⟩
  · exact le_rfl
  · exact le_max_right _ _

/-- `𝔽ₙ` is constant between consecutive candidate points. -/
private theorem exists_switchingCandidates_eq {n : ℕ} (y : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ k ∈ switchingCandidates y, k ≤ u ∧
      (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) = (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) := by
  classical
  set K := switchingCandidates y
  have hne : (K.filter (· ≤ u)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hu⟩⟩
  set k := (K.filter (· ≤ u)).max' hne with hk
  have hkmem := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  refine ⟨k, hkmem.1, hkmem.2, ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y i ≤ u
  · have hmem : max (y i) 0 ∈ K.filter (· ≤ u) :=
      Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ i)), max_le hi hu⟩
    have h1 : max (y i) 0 ≤ k := Finset.le_max' _ _ hmem
    have h2 : y i ≤ k := (le_max_left _ _).trans h1
    simp [halfLine, indicator_of_mem (show y i ∈ Iic k from h2),
      indicator_of_mem (show y i ∈ Iic u from hi)]
  · push Not at hi
    have h2 : k < y i := hkmem.2.trans_lt hi
    simp [halfLine, indicator_of_notMem (show y i ∉ Iic k from not_le.2 h2),
      indicator_of_notMem (show y i ∉ Iic u from not_le.2 hi)]

variable {n : ℕ} (y : Fin n → ℝ) {a : ℝ}

theorem lastSwitchingArgmax_mem : lastSwitchingArgmax y a ∈ (switchingCandidates y).filter
    fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k =
      (switchingCandidates y).sup' (switchingCandidates_nonempty y)
        (fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k) :=
  Finset.max'_mem _ _

theorem lastSwitchingArgmax_nonneg : 0 ≤ lastSwitchingArgmax y a :=
  nonneg_of_mem_switchingCandidates (Finset.mem_filter.1 (lastSwitchingArgmax_mem y)).1

/-- For `a > 0`, `lastSwitchingArgmax y a` maximizes `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0`, and every
larger `s` gives a strictly smaller value. -/
theorem lastSwitchingArgmax_spec (ha : 0 < a) :
    (∀ u, 0 ≤ u → (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) - a * u ≤
      (n : ℝ)⁻¹ * ∑ i, halfLine (lastSwitchingArgmax y a) (y i) - a * lastSwitchingArgmax y a) ∧
    ∀ u, lastSwitchingArgmax y a < u → (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) - a * u <
      (n : ℝ)⁻¹ * ∑ i, halfLine (lastSwitchingArgmax y a) (y i) - a * lastSwitchingArgmax y a := by
  set K := switchingCandidates y
  set g : ℝ → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i, halfLine k (y i) - a * k with hg
  set s := lastSwitchingArgmax y a
  have hs := Finset.mem_filter.1 (lastSwitchingArgmax_mem (a := a) y)
  have hgs : g s = K.sup' (switchingCandidates_nonempty y) g := hs.2
  have hle : ∀ k ∈ K, g k ≤ g s := fun k hk => hgs ▸ Finset.le_sup' g hk
  have hu : ∀ u, 0 ≤ u → ∃ k ∈ K, k ≤ u ∧ g u ≤ g k ∧ (k < u → g u < g k) := by
    intro u hu0
    obtain ⟨k, hkK, hku, he⟩ := exists_switchingCandidates_eq y hu0
    refine ⟨k, hkK, hku, ?_, fun hlt => ?_⟩
    · simp only [hg, he]
      nlinarith
    · simp only [hg, he]
      nlinarith
  refine ⟨fun u hu0 => ?_, fun u hsu => ?_⟩
  · obtain ⟨k, hkK, -, h1, -⟩ := hu u hu0
    exact h1.trans (hle k hkK)
  · have hs0 : 0 ≤ s := nonneg_of_mem_switchingCandidates hs.1
    obtain ⟨k, hkK, hku, h1, h2⟩ := hu u (hs0.trans hsu.le)
    rcases le_or_gt k s with hks | hks
    · exact (h2 (hks.trans_lt hsu)).trans_le (hle k hkK)
    · have hne : g k ≠ g s := by
        intro he
        have hmem : k ∈ K.filter fun k => g k = K.sup' (switchingCandidates_nonempty y) g :=
          Finset.mem_filter.2 ⟨hkK, he.trans hgs⟩
        exact absurd (Finset.le_max' _ _ hmem) (not_le.2 hks)
      exact h1.trans_lt ((hle k hkK).lt_of_ne hne)

/-- **The switching relation** (van der Vaart and Wellner (2023), p. 403): for every sample,
every `t > 0` and every `a > 0`, the Grenander estimator satisfies `f̂ₙ(t) < a` if and only if the
largest point of maximum `ŝₙ(a)` of `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0` is `< t`. -/
theorem grenanderEstimator_lt_iff (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    grenanderEstimator y t < a ↔ lastSwitchingArgmax y a < t :=
  leftDeriv_leastConcaveMajorant_lt_iff (K := switchingCandidates y)
    (fun _ hk => nonneg_of_mem_switchingCandidates hk)
    (fun _ hu => exists_switchingCandidates_eq y hu) ha (lastSwitchingArgmax_nonneg y)
    (lastSwitchingArgmax_spec y ha).1 (lastSwitchingArgmax_spec y ha).2 ht

/-- The Grenander estimator is nonnegative at every `t > 0`. -/
theorem grenanderEstimator_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ grenanderEstimator y t := by
  refine leftDeriv_leastConcaveMajorant_nonneg (fun u _ => ?_) ⟨(1, 0), fun u _ => ?_⟩ ht
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ => by
        simp only [halfLine]; exact indicator_nonneg (fun _ _ => zero_le_one) _)
  · have h1 : ∑ i, halfLine u (y i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      simp only [halfLine]
      exact indicator_le_self' (fun _ _ => zero_le_one) _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    simp only [zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · calc (n : ℝ)⁻¹ * ∑ i, halfLine u (y i) ≤ (n : ℝ)⁻¹ * n :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')

end Switching

section Limit

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Example 3.2.14 for the Grenander estimator** (monotone densities; van der Vaart and Wellner
(2023), pp. 403–405). Let `X₁, X₂, …` be i.i.d. with a Lebesgue density `p` nonincreasing on
`[0, ∞)`, differentiable at `t > 0` with `p′(t) = d < 0`, and let `f̂ₙ` be the Grenander estimator
(`grenanderEstimator`). Then for every `x ∈ ℝ`,
`P(n^{1/3}(f̂ₙ(t) − p(t)) < x) → P(|4p′(t)p(t)|^{1/3} ĝ < x)`, where `ĝ` is the point of maximum
of `g ↦ ℤ(g) − g²` for a standard two-sided Brownian motion `ℤ` on any probability space: the
book's `n^{1/3}(f̂ₙ(t) − f(t)) ⇝ |4f′(t)f(t)|^{1/3} argmax_h {ℤ(h) − h²}`, as convergence of the
distribution functions at every point (the limit law has no atoms).

**Compared with `tendsto_measure_grenander_lt_chernoff`**: the switching relation is proved
(`grenanderEstimator_lt_iff`), and the rescaled argmax is the largest exact maximizer
`lastSwitchingArgmax`; no hypothesis on the estimator remains. The measures are outer measures:
no measurability of `f̂ₙ` is claimed.

**Non-vacuity**: `tendsto_measure_grenanderEstimator_lt_chernoff_exponential`. -/
theorem tendsto_measure_grenanderEstimator_lt_chernoff (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (hanti : AntitoneOn p (Ici 0))
    {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} {Z : ℝ → Ω'' → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'')
    (hZc : ∀ᵐ ω ∂P'', Continuous fun g => Z g ω) {gg : Ω'' → ℝ} (hgm : Measurable gg)
    (hmax' : ∀ᵐ ω ∂P'', ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) * (grenanderEstimator y t - p t) < x}) atTop
      (𝓝 (P'' {ω | (4 * p t * |d|) ^ (1 / 3 : ℝ) * gg ω < x})) := by
  classical
  have hpt : 0 < p t := pos_of_hasDerivAt_neg hp0 hd hd0
  set a : ℕ → ℝ := fun n => p t + x / (n : ℝ) ^ (1 / 3 : ℝ) with hadef
  have hapos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    have h0 : Tendsto (fun n : ℕ => x / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_rpow_one_third
    have h1 : Tendsto a atTop (𝓝 (p t + 0)) := tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact h1.eventually_const_lt hpt
  let sn : ∀ n, (Fin n → ℝ) → ℝ := fun n y =>
    if 0 < a n then lastSwitchingArgmax y (a n) else t
  have hsn : ∀ n y, sn n y ∈ Ici (0 : ℝ) := by
    intro n y
    simp only [sn]
    split_ifs
    · exact lastSwitchingArgmax_nonneg y
    · exact ht.le
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Ici (0 : ℝ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hapos] with n hn
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, hs, hlt⟩ := hy
    have h1 := (lastSwitchingArgmax_spec y hn).1 s hs
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    have e : sn n y = lastSwitchingArgmax y (a n) := by simp [sn, hn]
    rw [e] at hlt
    exact absurd hlt (not_lt.2 (by simp only [hadef] at h1; linarith))
  have hswitch : ∀ n (y : Fin n → ℝ),
      grenanderEstimator y t < p t + x / (n : ℝ) ^ (1 / 3 : ℝ) ↔ sn n y < t := by
    intro n y
    by_cases hn : 0 < a n
    · have e : sn n y = lastSwitchingArgmax y (a n) := by simp [sn, hn]
      rw [e]
      exact grenanderEstimator_lt_iff y hn ht
    · have e : sn n y = t := by simp [sn, hn]
      rw [e]
      push Not at hn
      have := grenanderEstimator_nonneg y ht
      constructor
      · intro h; simp only [hadef] at hn; linarith
      · intro h; exact absurd h (lt_irrefl t)
  exact tendsto_measure_grenander_lt_chernoff (fhat := fun n y => grenanderEstimator y t)
    hpm hp0 hP hanti ht hd hd0 x hsn hnear hswitch hZ hZc hgm hmax'

/-- **Non-vacuity of `tendsto_measure_grenanderEstimator_lt_chernoff`**: for the standard
exponential law at `t = 1` (`p(1) = e^{−1}`, `p′(1) = −e^{−1}`) and every `x`, there are a
standard two-sided Brownian motion `ℤ` and a measurable point of maximum `ĝ` of `ℤ(g) − g²` with
`P(n^{1/3}(f̂ₙ(1) − e^{−1}) < x) → P((4e^{−2})^{1/3} ĝ < x)` for the Grenander estimator `f̂ₙ`. -/
theorem tendsto_measure_grenanderEstimator_lt_chernoff_exponential (x : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P'' : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ),
      IsProbabilityMeasure P'' ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'' ∧
      (∀ ω, Continuous fun g => Z g ω) ∧ Measurable gg ∧
      (∀ᵐ ω ∂P'', ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) ∧
      Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => expMeasure 1)
          {y | (n : ℝ) ^ (1 / 3 : ℝ) * (grenanderEstimator y 1 - Real.exp (-1)) < x}) atTop
        (𝓝 (P'' {ω | (4 * Real.exp (-1) * Real.exp (-1)) ^ (1 / 3 : ℝ) * gg ω < x})) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hp1 : exponentialPDFReal 1 1 = Real.exp (-1) := by
    rw [exponentialPDFReal_one_eq, ite_eq_left zero_le_one]
  obtain ⟨Ω, m, P'', Z, gg, hP'', hZ, hZc, hgm, hmax⟩ := BrownianArgmax.exists_chernoff
  refine ⟨Ω, m, P'', Z, gg, hP'', hZ, hZc, hgm, hmax, ?_⟩
  have h := tendsto_measure_grenanderEstimator_lt_chernoff (P := expMeasure 1)
    (measurable_exponentialPDFReal 1) (exponentialPDFReal_nonneg one_pos) rfl
    antitoneOn_exponentialPDFReal_one one_pos (hasDerivAt_exponentialPDFReal_one one_pos)
    (neg_neg_of_pos (Real.exp_pos _)) x hZ (ae_of_all _ hZc) hgm hmax
  rw [hp1, abs_neg, abs_of_pos (Real.exp_pos _)] at h
  exact h

end Limit

end MonotoneDensity

end EmpiricalProcess
