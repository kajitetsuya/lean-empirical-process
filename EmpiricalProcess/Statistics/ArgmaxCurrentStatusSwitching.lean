/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxGrenander
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusProduct

/-!
# Greatest convex minorants, the current status estimator and Example 3.2.15 in final form

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (current status, pp. 405–407). Onset
times `X ~ F` are observed only through `Δ = 1{X ≤ T}` at an independent inspection time
`T ~ G`. With `Gₙ(s) = n⁻¹ #{i : Tᵢ ≤ s}` and `Vₙ(s) = n⁻¹ #{i : Δᵢ = 1, Tᵢ ≤ s}`, the book
represents the estimator `F̂ₙ` as the slope of the greatest convex minorant of the
cumulative-sum diagram, derives the switching relation
`F̂ₙ(Tᵢ) < a ⟺ argmin_s {Vₙ(s) − aGₙ(s)} ≥ Tᵢ` (p. 406; smallest point of minimum), and
concludes `n^{1/3}(F̂ₙ(t) − F(t)) ⇝ (4F(1 − F)f(t)/g(t))^{1/3} argmin_h {ℤ(h) + h²}`. This file
defines the greatest convex minorant and the estimator, proves the switching relation for every
sample, and states Example 3.2.15 with no assumption on the estimator.

## Main declarations

* `greatestConvexMinorant X Y`: the supremum of the affine minorants of the point set
  `{(X i, Y i)}`. `convexOn_greatestConvexMinorant`, `greatestConvexMinorant_le`,
  `le_greatestConvexMinorant`: it is a convex minorant above every affine minorant.
* `differentiableWithinAt_greatestConvexMinorant`: for a point set with finitely many values, the
  left derivative exists at every point of `(min X, max X]`, the right end point included.
* `leftDeriv_greatestConvexMinorant_lt_iff`: **the switching relation for a finite point set**:
  if `j` minimizes `Y − aX` with the smallest abscissa among the points of minimum, the left
  derivative at `u ∈ (min X, max X]` is `< a` if and only if `u ≤ X j`, for every `a ∈ ℝ`.
* `CurrentStatus.empTimeCdf`, `CurrentStatus.empEventCdf`: `Gₙ` and `Vₙ` for a sample in a general
  space `𝒳` with an observation time `T : 𝒳 → ℝ` and an observed event `A ⊆ 𝒳`.
* `CurrentStatus.gcmEstimator`: **the current status estimator**, the left derivative at `Gₙ(t)`
  of the greatest convex minorant of the cumulative-sum diagram `{(Gₙ(s), Vₙ(s)) : s ∈ ℝ}`.
* `CurrentStatus.firstStatusArgmin`: the smallest point of minimum of `s ↦ Vₙ(s) − aGₙ(s)`.
* `CurrentStatus.gcmEstimator_lt_iff`: `F̂ₙ(t) < a ⟺ Gₙ(t) ≤ Gₙ(ŝₙ(a))` whenever `Gₙ(t) > 0`;
  `CurrentStatus.gcmEstimator_lt_iff_le_firstStatusArgmin`: the book's form `F̂ₙ(t) < a ⟺
  ŝₙ(a) ≥ τ` for the largest observation time `τ ≤ t`.
* `CurrentStatus.statusArgminAt`, `CurrentStatus.gcmEstimator_lt_iff_le_statusArgminAt`: a point
  of minimum with `F̂ₙ(t) < a ⟺ statusArgminAt ≥ t` exactly.
* `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff`: **Example 3.2.15 in final form**:
  `P*(n^{1/3}(F̂ₙ(t) − F(t)) < x) → P((4F(t)(1 − F(t))f/g)^{1/3} ĝ < x)` for every `x`, `ĝ` the
  point of minimum of `ℤ(h) + h²` for a standard two-sided Brownian motion `ℤ`.
* `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff_uniform`: non-vacuity, for uniform
  onset and inspection times at `t = 1/2`.

## Compared with the book

* The cumulative-sum diagram is the point set `{(Gₙ(s), Vₙ(s)) : s ∈ ℝ}` in the time scale; it
  contains `(0, 0)`, and for distinct observation times its other points are the book's
  `n⁻¹(i, Σ_{j ≤ i} Δ₍ⱼ₎)`. Tied observation times are allowed (the book orders the times).
* The estimator is the slope of the greatest convex minorant itself. The book obtains it as the
  maximum likelihood estimator through Theorems 1.5.1 and 1.2.1 of Robertson, Wright and
  Dykstra (1988); that identification is not used here. It is proved directly, for every
  sample, as `CurrentStatus.gcmEstimator_isMLE` in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusMLE`.
* The switching relation holds for every sample and every `a ∈ ℝ`; the point of minimum is
  taken over all of `ℝ`, with a point left of all observation times standing for the half-line
  where `Gₙ = Vₙ = 0`. The right end point `Gₙ(t) = 1` (`t` at or beyond the largest observation
  time) is included.
* The book's sentence "`F̂ₙ(t) < a` if and only if the argmin appearing in the display is larger
  than the observation time `Tᵢ` that is just left of `t`" needs "at least" (as in the display
  above it): for `n = 1`, `Δ₁ = 1`, `T₁ ≤ t` and `a > 1`, `F̂ₙ(t) = 1 < a` while the argmin is
  `T₁`. This is a slip of wording.
* The book then uses `n^{1/3}(t − T₍ᵢ₎) → 0` to replace the observation time just left of `t` by
  `t`. Here that step is replaced by an exact relation: `statusArgminAt` is a point of minimum
  equal to `t` when `t` lies in the first block of minimizers, so only the event `Gₙ(t) = 0`,
  of probability `(1 − G(t))ⁿ → 0`, is discarded.
* `μ` and `ν` are arbitrary laws on `ℝ` (the book: on `[0, ∞)`, `t > 0`), and "derivatives
  `f(t)` and `g(t) > 0`" is read as `f(t) > 0` and `g(t) > 0`, as in
  `CurrentStatus.weakConv_currentStatusArgmax_prod`.
* The limit is identified through Problem 3.2.5 (`BrownianArgmax.map_argmax_eq_map_rescale`,
  with `c = −xg` of either sign) and the reflection `h ↦ −ℤ(−h)`, which turns the point of
  maximum of `ℤ(h) − h²` into the book's point of minimum of `ℤ(h) + h²`.

## Not formalized

* Nothing further in this file. That `gcmEstimator` maximizes the current status likelihood is
  `CurrentStatus.gcmEstimator_isMLE` in `EmpiricalProcess.Statistics.ArgmaxCurrentStatusMLE`;
  the final form in the general setting `(𝒳, Q, A, T)` of
  `CurrentStatus.weakConv_currentStatusArgmax_of_monotoneOn` is
  `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff_general` in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusGeneral`.
-/


namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

section ConvexMinorant

variable {ι : Type*} {X Y : ι → ℝ}

/-- **The greatest convex minorant** of the point set `{(X i, Y i) : i ∈ ι}`: the supremum over
all affine functions `u ↦ q₁ + q₂u` with `q₁ + q₂ X i ≤ Y i` for every `i` of `q₁ + q₂u`. For a
function `F` on `S ⊆ ℝ` take `ι = S`, `X = (↑)`, `Y = F ∘ (↑)` (the mirror image of
`leastConcaveMajorant`). On `[X i, X j]` it is a convex minorant of the points
(`convexOn_greatestConvexMinorant`, `greatestConvexMinorant_le`) lying above every affine
minorant (`le_greatestConvexMinorant`); at the end points it is the lower semicontinuous convex
hull. Outside `[min X, max X]` the supremum is unbounded for finitely many points, and the value
is the junk value `0`; if no affine minorant exists, the value is also `0`. -/
noncomputable def greatestConvexMinorant (X Y : ι → ℝ) (u : ℝ) : ℝ :=
  ⨆ q : {q : ℝ × ℝ // ∀ i, q.1 + q.2 * X i ≤ Y i}, (q.1.1 + q.1.2 * u)

private theorem affine_le_max_of_le_of_le {q : ℝ × ℝ} (hq : ∀ i, q.1 + q.2 * X i ≤ Y i)
    {i j : ι} {u : ℝ} (hiu : X i ≤ u) (huj : u ≤ X j) : q.1 + q.2 * u ≤ max (Y i) (Y j) := by
  have h1 := hq i
  have h2 := hq j
  rcases le_total 0 q.2 with h | h
  · have : q.2 * u ≤ q.2 * X j := mul_le_mul_of_nonneg_left huj h
    exact le_max_of_le_right (by linarith)
  · have : q.2 * u ≤ q.2 * X i := mul_le_mul_of_nonpos_left hiu h
    exact le_max_of_le_left (by linarith)

private theorem bddAbove_range_affineMinorant {i j : ι} {u : ℝ} (hiu : X i ≤ u) (huj : u ≤ X j) :
    BddAbove (range fun q : {q : ℝ × ℝ // ∀ i, q.1 + q.2 * X i ≤ Y i} =>
      q.1.1 + q.1.2 * u) :=
  ⟨max (Y i) (Y j), by rintro _ ⟨q, rfl⟩; exact affine_le_max_of_le_of_le q.2 hiu huj⟩

/-- Every affine minorant lies below the greatest convex minorant on `[X i, X j]`. -/
theorem le_greatestConvexMinorant {q : ℝ × ℝ} (hq : ∀ i, q.1 + q.2 * X i ≤ Y i) {i j : ι}
    {u : ℝ} (hiu : X i ≤ u) (huj : u ≤ X j) : q.1 + q.2 * u ≤ greatestConvexMinorant X Y u :=
  le_ciSup (f := fun q : {q : ℝ × ℝ // ∀ i, q.1 + q.2 * X i ≤ Y i} => q.1.1 + q.1.2 * u)
    (bddAbove_range_affineMinorant hiu huj) ⟨q, hq⟩

/-- The greatest convex minorant lies below every point `(X i, Y i)`, if some affine minorant
exists. -/
theorem greatestConvexMinorant_le (hne : ∃ q : ℝ × ℝ, ∀ i, q.1 + q.2 * X i ≤ Y i) (i : ι) :
    greatestConvexMinorant X Y (X i) ≤ Y i := by
  obtain ⟨q, hq⟩ := hne
  have : Nonempty {q : ℝ × ℝ // ∀ i, q.1 + q.2 * X i ≤ Y i} := ⟨⟨q, hq⟩⟩
  exact ciSup_le fun q' => q'.2 i

/-- The greatest convex minorant is convex on `[X i, X j]`, if some affine minorant exists. -/
theorem convexOn_greatestConvexMinorant (hne : ∃ q : ℝ × ℝ, ∀ i, q.1 + q.2 * X i ≤ Y i)
    (i j : ι) : ConvexOn ℝ (Icc (X i) (X j)) (greatestConvexMinorant X Y) := by
  refine ⟨convex_Icc _ _, fun x hx z hz α β hα hβ hαβ => ?_⟩
  obtain ⟨q, hq⟩ := hne
  have : Nonempty {q : ℝ × ℝ // ∀ i, q.1 + q.2 * X i ≤ Y i} := ⟨⟨q, hq⟩⟩
  simp only [smul_eq_mul]
  refine ciSup_le fun q' => ?_
  have h1 := le_greatestConvexMinorant q'.2 hx.1 hx.2
  have h2 := le_greatestConvexMinorant q'.2 hz.1 hz.2
  calc q'.1.1 + q'.1.2 * (α * x + β * z)
      = α * (q'.1.1 + q'.1.2 * x) + β * (q'.1.1 + q'.1.2 * z) := by
        linear_combination (-q'.1.1) * hαβ
    _ ≤ α * greatestConvexMinorant X Y x + β * greatestConvexMinorant X Y z :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)

variable {K : Finset ι}

/-- At the right end `X ihi` of a finite point set, some line through the minorant's value is an
affine minorant. -/
private theorem exists_minorant_through_right (hK : ∀ i, ∃ k ∈ K, X k = X i ∧ Y k = Y i)
    {ihi : ι} (hhi : ∀ i, X i ≤ X ihi) (hne : ∃ q : ℝ × ℝ, ∀ i, q.1 + q.2 * X i ≤ Y i) :
    ∃ B : ℝ, ∀ i, greatestConvexMinorant X Y (X ihi) + B * (X i - X ihi) ≤ Y i := by
  set c := greatestConvexMinorant X Y (X ihi) with hc
  have hev : ∀ᶠ B in atTop, ∀ k ∈ K, c + B * (X k - X ihi) ≤ Y k := by
    rw [eventually_all_finset]
    intro k _
    rcases (hhi k).lt_or_eq with hlt | heq
    · filter_upwards [eventually_ge_atTop ((c - Y k) / (X ihi - X k))] with B hB
      rw [div_le_iff₀ (sub_pos.2 hlt)] at hB
      linarith
    · refine Eventually.of_forall fun B => ?_
      have h := greatestConvexMinorant_le hne k
      rw [heq] at h
      rw [heq, sub_self, mul_zero, add_zero]
      exact h
  obtain ⟨B, hB⟩ := hev.exists
  refine ⟨B, fun i => ?_⟩
  obtain ⟨k, hk, hx, hy⟩ := hK i
  rw [← hx, ← hy]
  exact hB k hk

/-- **The greatest convex minorant of a finite point set has a left derivative** at every point
of `(X ilo, X ihi]`, where `X ilo` and `X ihi` are the smallest and largest abscissae; in
particular at the right end point `X ihi`. -/
theorem differentiableWithinAt_greatestConvexMinorant
    (hK : ∀ i, ∃ k ∈ K, X k = X i ∧ Y k = Y i) {ilo ihi : ι} (hlo : ∀ i, X ilo ≤ X i)
    (hhi : ∀ i, X i ≤ X ihi) (hne : ∃ q : ℝ × ℝ, ∀ i, q.1 + q.2 * X i ≤ Y i) {u : ℝ}
    (hu : X ilo < u) (hu' : u ≤ X ihi) :
    DifferentiableWithinAt ℝ (greatestConvexMinorant X Y) (Iio u) u := by
  set C := greatestConvexMinorant X Y with hC
  have hconv := convexOn_greatestConvexMinorant hne ilo ihi
  obtain ⟨B, hB⟩ := exists_minorant_through_right hK hhi hne
  have huI : u ∈ Icc (X ilo) (X ihi) := ⟨hu.le, hu'⟩
  have hmono : MonotoneOn (slope C u) (Ioo (X ilo) u) := by
    intro r hr r' hr' hrr'
    simp only [slope_def_field]
    exact hconv.secant_mono huI ⟨hr.1.le, hr.2.le.trans hu'⟩ ⟨hr'.1.le, hr'.2.le.trans hu'⟩
      hr.2.ne hr'.2.ne hrr'
  have hbdd : BddAbove (slope C u '' Ioo (X ilo) u) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : r ∈ Icc (X ilo) (X ihi) := ⟨hr.1.le, hr.2.le.trans hu'⟩
    rw [slope_comm, slope_def_field]
    have h1 := hconv.secant_mono hr0 huI ⟨hlo ihi, le_rfl⟩ hr.2.ne' (hr.2.trans_le hu').ne' hu'
    have h2 := le_greatestConvexMinorant (q := (C (X ihi) - B * X ihi, B))
      (fun i => by have := hB i; simp only; linarith) hr0.1 hr0.2
    simp only at h2
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith [hr.2.trans_le hu'])]
    linarith
  have hlim := hmono.tendsto_nhdsWithin_Ioo_left ⟨(X ilo + u) / 2, by constructor <;> linarith⟩
    hbdd
  exact ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).2 hlim).differentiableWithinAt

/-- **The switching relation for the greatest convex minorant of a finite point set.** Let the
point set `{(X i, Y i)}` take finitely many values (`hK`), with smallest abscissa `X ilo` and
largest `X ihi`. Let `a ∈ ℝ` and let `j` be a point of minimum of `i ↦ Y i − aX i` with the
smallest abscissa among all points of minimum. Then for every `u ∈ (X ilo, X ihi]` the left
derivative at `u` of the greatest convex minorant is `< a` if and only if `u ≤ X j`. -/
theorem leftDeriv_greatestConvexMinorant_lt_iff (hK : ∀ i, ∃ k ∈ K, X k = X i ∧ Y k = Y i)
    {ilo ihi : ι} (hlo : ∀ i, X ilo ≤ X i) (hhi : ∀ i, X i ≤ X ihi) {a : ℝ} {j : ι}
    (hmin : ∀ i, Y j - a * X j ≤ Y i - a * X i)
    (hfirst : ∀ i, X i < X j → Y j - a * X j < Y i - a * X i) {u : ℝ} (hu : X ilo < u)
    (hu' : u ≤ X ihi) :
    derivWithin (greatestConvexMinorant X Y) (Iio u) u < a ↔ u ≤ X j := by
  set m := Y j - a * X j with hm
  have hq : ∀ i, (m, a).1 + (m, a).2 * X i ≤ Y i := fun i => by
    have := hmin i; simp only; linarith
  have hne : ∃ q : ℝ × ℝ, ∀ i, q.1 + q.2 * X i ≤ Y i := ⟨_, hq⟩
  have hconv := convexOn_greatestConvexMinorant hne ilo ihi
  have hCge : ∀ r, X ilo ≤ r → r ≤ X ihi → m + a * r ≤ greatestConvexMinorant X Y r :=
    fun r h1 h2 => le_greatestConvexMinorant hq h1 h2
  have hjI : X j ∈ Icc (X ilo) (X ihi) := ⟨hlo j, hhi j⟩
  have huI : u ∈ Icc (X ilo) (X ihi) := ⟨hu.le, hu'⟩
  have hCj : greatestConvexMinorant X Y (X j) = m + a * X j :=
    le_antisymm (by have := greatestConvexMinorant_le hne j; linarith) (hCge _ hjI.1 hjI.2)
  -- a line of slope `b < a` through `(X j, greatestConvexMinorant X Y (X j))` is still a minorant
  obtain ⟨b, hba, hb⟩ : ∃ b < a, ∀ i, m + a * X j + b * (X i - X j) ≤ Y i := by
    have hev : ∀ᶠ b in 𝓝[<] a, ∀ k ∈ K, m + a * X j + b * (X k - X j) ≤ Y k := by
      rw [eventually_all_finset]
      intro k _
      rcases lt_or_ge (X k) (X j) with hlt | hge
      · have hcont : Continuous fun b : ℝ => m + a * X j + b * (X k - X j) := by fun_prop
        have h0 : m + a * X j + a * (X k - X j) < Y k := by have := hfirst k hlt; linarith
        exact (((hcont.tendsto a).eventually (eventually_lt_nhds h0)).filter_mono
          nhdsWithin_le_nhds).mono fun b hb => hb.le
      · filter_upwards [self_mem_nhdsWithin] with b (hb : b < a)
        have h1 := hmin k
        have h2 : b * (X k - X j) ≤ a * (X k - X j) :=
          mul_le_mul_of_nonneg_right hb.le (sub_nonneg.2 hge)
        linarith
    obtain ⟨b, hb, hbK⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ b in 𝓝[<] a, b ∈ Iio a).and hev).exists
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨k, hk, hx, hy⟩ := hK i
    rw [← hx, ← hy]
    exact hbK k hk
  have hdiff := differentiableWithinAt_greatestConvexMinorant hK hlo hhi hne hu hu'
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hdiff.hasDerivWithinAt
  constructor
  · intro hlt
    by_contra hcon
    push Not at hcon
    have hge : a ≤ derivWithin (greatestConvexMinorant X Y) (Iio u) u := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hcon] with r hr
      have hr0 : r ∈ Icc (X ilo) (X ihi) := ⟨hjI.1.trans hr.1.le, hr.2.le.trans hu'⟩
      have h1 := hconv.secant_mono huI hjI hr0 hcon.ne hr.2.ne hr.1.le
      rw [slope_def_field]
      refine le_trans ?_ h1
      rw [hCj, le_div_iff_of_neg (sub_neg.2 hcon)]
      have := hCge u hu.le hu'
      linarith
    linarith
  · intro hle
    have hle' : derivWithin (greatestConvexMinorant X Y) (Iio u) u ≤ b := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hu] with r hr
      have hr0 : r ∈ Icc (X ilo) (X ihi) := ⟨hr.1.le, hr.2.le.trans hu'⟩
      rw [slope_comm, slope_def_field]
      have h1 := hconv.secant_mono hr0 huI hjI hr.2.ne' (hr.2.trans_le hle).ne' hle
      refine h1.trans ?_
      have h2 := le_greatestConvexMinorant (q := (m + a * X j - b * X j, b))
        (fun i => by have := hb i; simp only; linarith) hr0.1 hr0.2
      simp only at h2
      rw [div_le_iff₀ (by linarith [hr.2.trans_le hle]), hCj]
      linarith
    linarith

end ConvexMinorant

namespace CurrentStatus

open MonotoneDensity

section Switching

variable {𝒳 : Type*} {n : ℕ}

/-- The empirical distribution function `Gₙ(s) = n⁻¹ #{i : T(zᵢ) ≤ s}` of the observation
times. -/
noncomputable def empTimeCdf (T : 𝒳 → ℝ) (y : Fin n → 𝒳) (s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, halfLine s (T (y i))

/-- The empirical sub-distribution function `Vₙ(s) = n⁻¹ #{i : zᵢ ∈ A, T(zᵢ) ≤ s}` of the
observed event `A`. -/
noncomputable def empEventCdf (A : Set 𝒳) (T : 𝒳 → ℝ) (y : Fin n → 𝒳) (s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, A.indicator 1 (y i) * halfLine s (T (y i))

/-- **The current status estimator** at `t`: the left derivative at `Gₙ(t)` of the greatest
convex minorant of the cumulative-sum diagram `{(Gₙ(s), Vₙ(s)) : s ∈ ℝ}`. Meaningful when
`Gₙ(t) > 0`, that is, when some observation time is `≤ t`. -/
noncomputable def gcmEstimator (A : Set 𝒳) (T : 𝒳 → ℝ) (y : Fin n → 𝒳) (t : ℝ) : ℝ :=
  derivWithin (greatestConvexMinorant (empTimeCdf T y) (empEventCdf A T y))
    (Iio (empTimeCdf T y t)) (empTimeCdf T y t)

/-- A point strictly to the left of all observation times. -/
noncomputable def statusBase (T : 𝒳 → ℝ) (y : Fin n → 𝒳) : ℝ := -1 - ∑ i, |T (y i)|

/-- The observation times together with `statusBase`: the possible points of minimum of
`s ↦ Vₙ(s) − aGₙ(s)`. -/
noncomputable def statusCandidates (T : 𝒳 → ℝ) (y : Fin n → 𝒳) : Finset ℝ :=
  insert (statusBase T y) (Finset.univ.image fun i => T (y i))

theorem statusCandidates_nonempty (T : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    (statusCandidates T y).Nonempty :=
  Finset.insert_nonempty _ _

/-- **The smallest point of minimum** of `s ↦ Vₙ(s) − aGₙ(s)` over `s ∈ ℝ` (the book's
`argmin_s {Vₙ(s) − aGₙ(s)}`, "in case of multiple points of minimum, take the smallest"), with
`statusBase` standing for the half-line to the left of all observation times
(`firstStatusArgmin_le`, `firstStatusArgmin_lt`). -/
noncomputable def firstStatusArgmin (A : Set 𝒳) (T : 𝒳 → ℝ) (y : Fin n → 𝒳) (a : ℝ) : ℝ :=
  ((statusCandidates T y).filter fun k => empEventCdf A T y k - a * empTimeCdf T y k =
    (statusCandidates T y).inf' (statusCandidates_nonempty T y)
      (fun k => empEventCdf A T y k - a * empTimeCdf T y k)).min' (by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_inf' (statusCandidates_nonempty T y)
      (fun k => empEventCdf A T y k - a * empTimeCdf T y k)
    exact ⟨k, Finset.mem_filter.2 ⟨hk, he.symm⟩⟩)

variable {A : Set 𝒳} {T : 𝒳 → ℝ} (y : Fin n → 𝒳)

private theorem halfLine_eq_one {s x : ℝ} (h : x ≤ s) : halfLine s x = 1 := by
  simp [halfLine, h]

private theorem halfLine_eq_zero {s x : ℝ} (h : ¬x ≤ s) : halfLine s x = 0 := by
  simp [halfLine, h]

theorem statusBase_lt (i : Fin n) : statusBase T y < T (y i) := by
  have h1 : |T (y i)| ≤ ∑ j, |T (y j)| :=
    Finset.single_le_sum (f := fun j => |T (y j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (T (y i))
  simp only [statusBase]
  linarith

theorem empTimeCdf_mono {s s' : ℝ} (h : s ≤ s') : empTimeCdf T y s ≤ empTimeCdf T y s' :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => CurrentStatus.halfLine_mono h _)
    (inv_nonneg.2 (Nat.cast_nonneg n))

theorem empTimeCdf_nonneg (s : ℝ) : 0 ≤ empTimeCdf T y s :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ => by
    simp only [halfLine]; exact indicator_nonneg (fun _ _ => zero_le_one) _)

/-- An observation time in `(s, s']` makes `Gₙ` jump between `s` and `s'`. -/
theorem empTimeCdf_lt {s s' : ℝ} (h : s ≤ s') {i : Fin n} (hi : s < T (y i))
    (hi' : T (y i) ≤ s') : empTimeCdf T y s < empTimeCdf T y s' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun _ _ => CurrentStatus.halfLine_mono h _)
    ⟨i, Finset.mem_univ i, ?_⟩) (inv_pos.2 hn)
  rw [halfLine_eq_zero (not_le.2 hi), halfLine_eq_one hi']
  norm_num

theorem empTimeCdf_statusBase : empTimeCdf T y (statusBase T y) = 0 := by
  simp only [empTimeCdf]
  rw [Finset.sum_eq_zero fun i _ => halfLine_eq_zero (not_le.2 (statusBase_lt y i)), mul_zero]

theorem empTimeCdf_le_max' (s : ℝ) :
    empTimeCdf T y s ≤ empTimeCdf T y ((statusCandidates T y).max'
      (statusCandidates_nonempty T y)) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  have hmem : T (y i) ∈ statusCandidates T y :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [halfLine_eq_one (Finset.le_max' _ _ hmem)]
  exact indicator_le_self' (fun _ _ => zero_le_one) _

/-- Every `s ∈ ℝ` has a candidate point with the same half-line indicators. -/
theorem exists_mem_statusCandidates_halfLine_eq (s : ℝ) :
    ∃ k ∈ statusCandidates T y, ∀ i, halfLine k (T (y i)) = halfLine s (T (y i)) := by
  classical
  set K := statusCandidates T y
  set b := statusBase T y
  have hne : (K.filter (· ≤ max s b)).Nonempty :=
    ⟨b, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, le_max_right _ _⟩⟩
  set k := (K.filter (· ≤ max s b)).max' hne with hk
  have hkmem := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  refine ⟨k, hkmem.1, fun i => ?_⟩
  by_cases hi : T (y i) ≤ s
  · have hmem : T (y i) ∈ K.filter (· ≤ max s b) :=
      Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ i)), hi.trans (le_max_left _ _)⟩
    have h1 : T (y i) ≤ k := Finset.le_max' _ _ hmem
    rw [halfLine_eq_one h1, halfLine_eq_one hi]
  · push Not at hi
    have h2 : k < T (y i) := by
      rcases le_or_gt k s with hks | hks
      · exact hks.trans_lt hi
      · have h3 : k ≤ max s b := hkmem.2
        have h4 : k ≤ b := by
          rcases le_total s b with h | h
          · rwa [max_eq_right h] at h3
          · rw [max_eq_left h] at h3; linarith
        exact h4.trans_lt (statusBase_lt y i)
    rw [halfLine_eq_zero (not_le.2 h2), halfLine_eq_zero (not_le.2 hi)]

theorem empTimeCdf_congr {k s : ℝ} (h : ∀ i, halfLine k (T (y i)) = halfLine s (T (y i))) :
    empTimeCdf T y k = empTimeCdf T y s := by
  simp only [empTimeCdf, h]

theorem empEventCdf_congr {k s : ℝ} (h : ∀ i, halfLine k (T (y i)) = halfLine s (T (y i))) :
    empEventCdf A T y k = empEventCdf A T y s := by
  simp only [empEventCdf, h]

/-- If `Gₙ(s) = Gₙ(s')` with `s ≤ s'`, no observation time lies in `(s, s']`. -/
theorem halfLine_eq_of_empTimeCdf_eq {s s' : ℝ} (h : s ≤ s')
    (he : empTimeCdf T y s' ≤ empTimeCdf T y s) (i : Fin n) :
    halfLine s' (T (y i)) = halfLine s (T (y i)) := by
  by_cases h1 : T (y i) ≤ s
  · rw [halfLine_eq_one (h1.trans h), halfLine_eq_one h1]
  · by_cases h2 : T (y i) ≤ s'
    · exact absurd he (not_le.2 (empTimeCdf_lt y h (not_le.1 h1) h2))
    · rw [halfLine_eq_zero h2, halfLine_eq_zero h1]

theorem firstStatusArgmin_mem (a : ℝ) : firstStatusArgmin A T y a ∈
    (statusCandidates T y).filter fun k => empEventCdf A T y k - a * empTimeCdf T y k =
      (statusCandidates T y).inf' (statusCandidates_nonempty T y)
        (fun k => empEventCdf A T y k - a * empTimeCdf T y k) :=
  Finset.min'_mem _ _

/-- `firstStatusArgmin` is a point of minimum of `s ↦ Vₙ(s) − aGₙ(s)` over `s ∈ ℝ`. -/
theorem firstStatusArgmin_le (a s : ℝ) :
    empEventCdf A T y (firstStatusArgmin A T y a) - a * empTimeCdf T y (firstStatusArgmin A T y a)
      ≤ empEventCdf A T y s - a * empTimeCdf T y s := by
  have hs := Finset.mem_filter.1 (firstStatusArgmin_mem (A := A) (T := T) y a)
  obtain ⟨k, hk, he⟩ := exists_mem_statusCandidates_halfLine_eq y s
  rw [hs.2, ← empEventCdf_congr (A := A) y he, ← empTimeCdf_congr y he]
  exact Finset.inf'_le (fun k => empEventCdf A T y k - a * empTimeCdf T y k) hk

/-- Every `s` with `Gₙ(s) < Gₙ(ŝ)` gives a strictly larger value than the smallest point of
minimum `ŝ`. -/
theorem firstStatusArgmin_lt (a : ℝ) {s : ℝ}
    (hs : empTimeCdf T y s < empTimeCdf T y (firstStatusArgmin A T y a)) :
    empEventCdf A T y (firstStatusArgmin A T y a) - a * empTimeCdf T y (firstStatusArgmin A T y a)
      < empEventCdf A T y s - a * empTimeCdf T y s := by
  set ŝ := firstStatusArgmin A T y a with hŝ
  have hmem := Finset.mem_filter.1 (firstStatusArgmin_mem (A := A) (T := T) y a)
  obtain ⟨k, hk, he⟩ := exists_mem_statusCandidates_halfLine_eq y s
  have hG := empTimeCdf_congr y he
  have hV := empEventCdf_congr (A := A) y he
  rw [← hG] at hs
  rw [← hG, ← hV]
  have hkŝ : k < ŝ := by
    by_contra hcon
    exact absurd (empTimeCdf_mono y (not_lt.1 hcon)) (not_le.2 hs)
  refine (firstStatusArgmin_le y a k).lt_of_ne fun heq => ?_
  have hkf : k ∈ (statusCandidates T y).filter fun k => empEventCdf A T y k -
      a * empTimeCdf T y k = (statusCandidates T y).inf' (statusCandidates_nonempty T y)
        (fun k => empEventCdf A T y k - a * empTimeCdf T y k) :=
    Finset.mem_filter.2 ⟨hk, heq.symm.trans hmem.2⟩
  exact absurd (Finset.min'_le _ _ hkf) (not_le.2 hkŝ)

/-- **The switching relation for the current status estimator** (van der Vaart and Wellner
(2023), p. 406, in the time scale): for every sample, every `a ∈ ℝ` and every `t` with
`Gₙ(t) > 0`, `F̂ₙ(t) < a` if and only if `Gₙ(t) ≤ Gₙ(ŝₙ(a))` for the smallest point of minimum
`ŝₙ(a)` of `s ↦ Vₙ(s) − aGₙ(s)`. -/
theorem gcmEstimator_lt_iff (a : ℝ) {t : ℝ} (ht : 0 < empTimeCdf T y t) :
    gcmEstimator A T y t < a ↔ empTimeCdf T y t ≤ empTimeCdf T y (firstStatusArgmin A T y a) :=
  leftDeriv_greatestConvexMinorant_lt_iff (K := statusCandidates T y)
    (fun s => by
      obtain ⟨k, hk, he⟩ := exists_mem_statusCandidates_halfLine_eq y s
      exact ⟨k, hk, empTimeCdf_congr y he, empEventCdf_congr y he⟩)
    (ilo := statusBase T y) (fun s => by rw [empTimeCdf_statusBase]; exact empTimeCdf_nonneg y s)
    (empTimeCdf_le_max' y) (firstStatusArgmin_le y a) (fun s hs => firstStatusArgmin_lt y a hs)
    (by rwa [empTimeCdf_statusBase]) (empTimeCdf_le_max' y t)

/-- **The book's form of the switching relation** (p. 406): if `τ` is the largest observation
time `≤ t`, then `F̂ₙ(t) < a ⟺ ŝₙ(a) ≥ τ`. -/
theorem gcmEstimator_lt_iff_le_firstStatusArgmin (a : ℝ) {t τ : ℝ} {i₀ : Fin n}
    (hτ : T (y i₀) = τ) (hτt : τ ≤ t) (hgap : ∀ i, T (y i) ≤ t → T (y i) ≤ τ) :
    gcmEstimator A T y t < a ↔ τ ≤ firstStatusArgmin A T y a := by
  have he : ∀ i, halfLine t (T (y i)) = halfLine τ (T (y i)) := fun i => by
    by_cases h : T (y i) ≤ t
    · rw [halfLine_eq_one h, halfLine_eq_one (hgap i h)]
    · rw [halfLine_eq_zero h, halfLine_eq_zero fun h' => h (h'.trans hτt)]
  have ht : 0 < empTimeCdf T y t := by
    have h1 : T (y i₀) ≤ t := by rw [hτ]; exact hτt
    rw [← empTimeCdf_statusBase (T := T) y]
    exact empTimeCdf_lt y ((statusBase_lt y i₀).trans_le h1).le (statusBase_lt y i₀) h1
  rw [gcmEstimator_lt_iff y a ht, empTimeCdf_congr y he]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact absurd h (not_le.2 (empTimeCdf_lt y hcon.le (hτ ▸ hcon) hτ.le))
  · exact fun h => empTimeCdf_mono y h

/-- The point of minimum `ŝₙ(a)` moved to `t` when `t` lies in the first block of minimizers:
`t` if `Gₙ(t) ≤ Gₙ(ŝₙ(a))` and `ŝₙ(a) < t`, and `ŝₙ(a)` otherwise. -/
noncomputable def statusArgminAt (A : Set 𝒳) (T : 𝒳 → ℝ) (y : Fin n → 𝒳) (a t : ℝ) : ℝ :=
  if empTimeCdf T y t ≤ empTimeCdf T y (firstStatusArgmin A T y a) then
    max (firstStatusArgmin A T y a) t
  else firstStatusArgmin A T y a

/-- `statusArgminAt` is again a point of minimum of `s ↦ Vₙ(s) − aGₙ(s)` over `s ∈ ℝ`. -/
theorem statusArgminAt_le (a t s : ℝ) :
    empEventCdf A T y (statusArgminAt A T y a t) - a * empTimeCdf T y (statusArgminAt A T y a t)
      ≤ empEventCdf A T y s - a * empTimeCdf T y s := by
  set ŝ := firstStatusArgmin A T y a
  have h0 := firstStatusArgmin_le (A := A) (T := T) y a s
  simp only [statusArgminAt]
  split_ifs with h
  · rcases le_total t ŝ with hts | hts
    · rw [max_eq_left hts]; exact h0
    · rw [max_eq_right hts]
      have he := halfLine_eq_of_empTimeCdf_eq y hts h
      rw [empEventCdf_congr (A := A) y he, empTimeCdf_congr y he]
      exact h0
  · exact h0

/-- **The switching relation with the minimizer moved to `t`**: for `Gₙ(t) > 0`,
`F̂ₙ(t) < a ⟺ statusArgminAt ≥ t`. -/
theorem gcmEstimator_lt_iff_le_statusArgminAt (a : ℝ) {t : ℝ} (ht : 0 < empTimeCdf T y t) :
    gcmEstimator A T y t < a ↔ t ≤ statusArgminAt A T y a t := by
  rw [gcmEstimator_lt_iff y a ht]
  simp only [statusArgminAt]
  split_ifs with h
  · exact ⟨fun _ => le_max_right _ _, fun _ => h⟩
  · exact ⟨fun h' => absurd h' h, fun h' => absurd (empTimeCdf_mono y h') h⟩

/-- The empirical current status criterion: `ℙₙ (b − 1_A)1{T ≤ s} = bGₙ(s) − Vₙ(s)`. -/
theorem sum_statusCrit_eq (b s : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, statusCrit A T b s (y i) = b * empTimeCdf T y s - empEventCdf A T y s := by
  simp only [statusCrit, empTimeCdf, empEventCdf, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

end Switching

end CurrentStatus

section StatusPortmanteau

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Upper tails converge at continuity points** (the portmanteau theorem for the closed set
`[c, ∞)` and the open set `(c, ∞)`): if the real statistics `Xₙ ⇝ L` and `L{c} = 0`, then
`P*(Xₙ ≥ c) → L(c, ∞)`. The statistics need not be measurable. -/
theorem WeakConv.tendsto_measure_ge_of_measure_singleton_eq_zero {X : ∀ n, Ω n → ℝ}
    {L : Measure ℝ} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L) {c : ℝ}
    (hc : L {c} = 0) :
    Tendsto (fun n => μ n {ω | c ≤ X n ω}) atTop (𝓝 (L (Ioi c))) := by
  have hup : limsup (fun n => μ n {ω | c ≤ X n ω}) atTop ≤ L (Ioi c) := by
    calc limsup (fun n => μ n {ω | c ≤ X n ω}) atTop
        = limsup (fun n => μ n {ω | X n ω ∈ Ici c}) atTop := rfl
      _ ≤ L (Ici c) := h.limsup_measure_le_of_isClosed isClosed_Ici
      _ ≤ L {c} + L (Ioi c) := by rw [← Set.insert_Ioi, insert_eq]; exact measure_union_le _ _
      _ = L (Ioi c) := by rw [hc, zero_add]
  have hlow : L (Ioi c) ≤ liminf (fun n => μ n {ω | c ≤ X n ω}) atTop := by
    refine (h.le_liminf_one_sub_measure_of_isOpen isOpen_Ioi).trans
      (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    have h1 := measure_univ_le_add_compl (μ := μ n) {ω | X n ω ∉ Ioi c}
    rw [measure_univ] at h1
    refine tsub_le_iff_right.2 (h1.trans ((add_le_add le_rfl (measure_mono fun ω hω => ?_)).trans
      (add_comm _ _).le))
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioi, not_not] at hω
    exact hω.le
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end StatusPortmanteau

namespace CurrentStatus

open MonotoneDensity WindowEstimator

section Limit

/-- **Reflection of a two-sided Brownian motion**: `h ↦ −ℤ(−h)` is again a two-sided Brownian
motion with the same variance parameter. -/
theorem isCenteredGaussianProcess_neg_comp_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {v : ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov v) P) :
    IsCenteredGaussianProcess (fun h ω => -Z (-h) ω) (twoSidedBrownianCov v) P := by
  have := hZ.isGaussianProcess.isProbabilityMeasure
  have h := hZ.linComb (fun _ => ![-1]) (fun u => ![-u]) (C' := twoSidedBrownianCov v)
    (fun u u' => by
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, twoSidedBrownianCov_eq_abs]
      rw [abs_neg, abs_neg, show -u - -u' = -(u - u') by ring, abs_neg]
      ring)
  convert h using 1
  funext u ω
  simp

/-- A distribution function with a nonzero derivative at `t` takes a value in `(0, 1)` at `t`. -/
theorem measureReal_Iic_pos_and_lt_one_of_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t f : ℝ} (hF : HasDerivAt (fun s => μ.real (Iic s)) f t) (hf : f ≠ 0) :
    0 < μ.real (Iic t) ∧ μ.real (Iic t) < 1 := by
  constructor
  · rcases (measureReal_nonneg (μ := μ) (s := Iic t)).eq_or_lt with h | h
    · have hmin : IsLocalMin (fun s => μ.real (Iic s)) t :=
        Eventually.of_forall fun s => by
          show μ.real (Iic t) ≤ μ.real (Iic s)
          rw [← h]; exact measureReal_nonneg
      exact absurd (hmin.hasDerivAt_eq_zero hF) hf
    · exact h
  · rcases (measureReal_le_one (μ := μ) (s := Iic t)).lt_or_eq with h | h
    · exact h
    · have hmax : IsLocalMax (fun s => μ.real (Iic s)) t :=
        Eventually.of_forall fun s => by
          show μ.real (Iic s) ≤ μ.real (Iic t)
          rw [h]; exact measureReal_le_one
      exact absurd (hmax.hasDerivAt_eq_zero hF) hf

/-- `σf = (4F(1 − F)f/g)^{1/3}` for `σ = (√(F(1 − F)g)/(fg/2))^{2/3}`. -/
private theorem rpow_two_thirds_mul_eq {F f g : ℝ} (hF0 : 0 < F) (hF1 : F < 1) (hf : 0 < f)
    (hg : 0 < g) :
    (1 * √(F * (1 - F) * g) / (f * g / 2)) ^ (2 / 3 : ℝ) * f =
      (4 * F * (1 - F) * f / g) ^ (1 / 3 : ℝ) := by
  have hv : 0 < F * (1 - F) * g := mul_pos (mul_pos hF0 (sub_pos.2 hF1)) hg
  set q := 1 * √(F * (1 - F) * g) / (f * g / 2) with hq
  have hq0 : 0 < q := by positivity
  have h1 : 0 ≤ q ^ (2 / 3 : ℝ) * f := by positivity
  have h2 : 0 ≤ (4 * F * (1 - F) * f / g) ^ (1 / 3 : ℝ) := by
    have : 0 < 4 * F * (1 - F) * f / g := by
      have := sub_pos.2 hF1; positivity
    positivity
  refine (pow_left_inj₀ h1 h2 (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  have h4 : 0 ≤ 4 * F * (1 - F) * f / g := by have := sub_pos.2 hF1; positivity
  rw [mul_pow, ← Real.rpow_natCast (q ^ (2 / 3 : ℝ)), ← Real.rpow_mul hq0.le,
    ← Real.rpow_natCast ((4 * F * (1 - F) * f / g) ^ (1 / 3 : ℝ)), ← Real.rpow_mul h4]
  norm_num
  rw [hq, div_pow, one_mul, Real.sq_sqrt hv.le]
  field_simp
  ring

/-- **Example 3.2.15 in final form** (current status data; van der Vaart and Wellner (2023),
pp. 405–407). Let `(X₁, T₁), (X₂, T₂), …` be i.i.d. with `X ~ μ` and `T ~ ν` independent, observed
through `Δ = 1{X ≤ T}` and `T`, and let the distribution functions `F` of `μ` and `G` of `ν` be
differentiable at `t` with derivatives `f > 0` and `g > 0`. Let `F̂ₙ` be the current status
estimator `gcmEstimator`: the left derivative at `Gₙ(t)` of the greatest convex minorant of the
cumulative-sum diagram `{(Gₙ(s), Vₙ(s))}`. Then for every `x ∈ ℝ`,
`P*(n^{1/3}(F̂ₙ(t) − F(t)) < x) → P((4F(t)(1 − F(t))f/g)^{1/3} ĝ < x)`, where `ĝ` is the point of
minimum of `h ↦ ℤ(h) + h²` for a standard two-sided Brownian motion `ℤ` on any probability space:
the book's `n^{1/3}(F̂ₙ(t) − F(t)) ⇝ (4F(1 − F)f(t)/g(t))^{1/3} argmin_h {ℤ(h) + h²}`, as
convergence of the distribution functions at every point.

No hypothesis on the estimator remains: the switching relation is proved
(`gcmEstimator_lt_iff_le_statusArgminAt`), the argmin limit is
`weakConv_currentStatusArgmax_prod`, the limit has no atom at `0`
(`BrownianArgmax.measure_argmax_eq_zero`), and the law is identified through Problem 3.2.5
(`BrownianArgmax.map_argmax_eq_map_rescale` with `c = −xg` of either sign) and the reflection
`h ↦ −ℤ(−h)`. The measures are outer measures: no measurability of `F̂ₙ` is claimed.

**Compared with the book**: `μ`, `ν` are arbitrary laws on `ℝ` (the book: on `[0, ∞)`, `t > 0`),
and the book's "derivatives `f(t)` and `g(t) > 0`" is read as `f(t) > 0` and `g(t) > 0`. The
estimator is the slope of the greatest convex minorant itself; that it is the maximum
likelihood estimator is `gcmEstimator_isMLE` (a separate file). The book's passage from
`F̂ₙ(t)` to the observation time just left of `t` (which needs `n^{1/3}(t − T₍ᵢ₎) → 0`) is
replaced by an exact switching relation for the point of minimum `statusArgminAt`, which
equals `t` when `t` lies in the first block of minimizers; only the event `Gₙ(t) = 0`, of
probability `(1 − G(t))ⁿ → 0`, is discarded.

**Non-vacuity**: `tendsto_measure_gcmEstimator_lt_chernoff_uniform`. -/
theorem tendsto_measure_gcmEstimator_lt_chernoff {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t f g : ℝ} (hF : HasDerivAt (fun s => μ.real (Iic s)) f t)
    (hf : 0 < f) (hG : HasDerivAt (fun s => ν.real (Iic s)) g t) (hg : 0 < g) (x : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} {Z : ℝ → Ω'' → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'')
    (hZc : ∀ᵐ ω ∂P'', Continuous fun h => Z h ω) {gg : Ω'' → ℝ} (hgm : Measurable gg)
    (hmin' : ∀ᵐ ω ∂P'', ∀ h, Z (gg ω) ω + gg ω ^ 2 ≤ Z h ω + h ^ 2) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ.prod ν)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) *
          (gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y t - μ.real (Iic t)) < x}) atTop
      (𝓝 (P'' {ω | (4 * μ.real (Iic t) * (1 - μ.real (Iic t)) * f / g) ^ (1 / 3 : ℝ) * gg ω <
        x})) := by
  classical
  obtain ⟨hF0, hF1⟩ := measureReal_Iic_pos_and_lt_one_of_hasDerivAt hF hf.ne'
  obtain ⟨hG0, -⟩ := measureReal_Iic_pos_and_lt_one_of_hasDerivAt hG hg.ne'
  -- the exact points of minimum, moved to `t` when possible
  have hmaxs : ∀ (n : ℕ) (y : Fin n → ℝ × ℝ) s,
      (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
        (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i) ≤
      (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
        (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ))
        (statusArgminAt {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y
          (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) t) (y i) := by
    intro n y s
    rw [sum_statusCrit_eq, sum_statusCrit_eq]
    have := statusArgminAt_le (A := {z : ℝ × ℝ | z.1 ≤ z.2}) (T := Prod.snd) y
      (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) t s
    linarith
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ.prod ν)
      {y | ∃ s ∈ (univ : Set ℝ), (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ))
          (statusArgminAt {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y
            (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) t) (y i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd
          (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, -, hlt⟩ := hy
    have h1 := hmaxs n y s
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hlt (not_lt.2 (by linarith))
  obtain ⟨Ω', m', P', W, hl, hP', hWc, hW, hlm, hmax, hw⟩ :=
    weakConv_currentStatusArgmax_prod hF hf hG hg x univ_mem
      (Eventually.of_forall fun n y => mem_univ _) hnear
  have hv : 0 < μ.real (Iic t) * (1 - μ.real (Iic t)) * g :=
    mul_pos (mul_pos hF0 (sub_pos.2 hF1)) hg
  -- no atom at `0`
  have h0 : P' {ω | hl ω = 0} = 0 := by
    refine BrownianArgmax.measure_argmax_eq_zero hv hW
      (q := fun h => x * g * h - f * g / 2 * h ^ 2) (m := 0) (C := |x * g| + f * g / 2) one_pos
      (fun h hh => ?_) (ae_of_all _ fun ω => (hWc ω).continuousAt) hmax
    have h2 : h ^ 2 ≤ h := by nlinarith [hh.1, hh.2]
    have h3 : -|x * g| * h ≤ x * g * h := mul_le_mul_of_nonneg_right (neg_abs_le _) hh.1.le
    have h4 : f * g / 2 * h ^ 2 ≤ f * g / 2 * h :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    simp only [zero_add]
    linarith
  have hL : IsProbabilityMeasure (P'.map hl) :=
    (Measure.isProbabilityMeasure_map_iff hlm.aemeasurable).2 inferInstance
  have hsing : (P'.map hl) {0} = 0 := by
    rw [Measure.map_apply hlm (measurableSet_singleton 0)]
    exact h0
  have hlim := hw.tendsto_measure_ge_of_measure_singleton_eq_zero hsing
  -- the event that no observation time is `≤ t`
  set N : ∀ n : ℕ, Set (Fin n → ℝ × ℝ) := fun n => {y | ∀ i, t < (y i).2} with hNdef
  have hN : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ.prod ν) (N n)) atTop (𝓝 0) := by
    have hlt : (μ.prod ν) {z : ℝ × ℝ | t < z.2} < 1 := by
      have e : {z : ℝ × ℝ | t < z.2} = univ ×ˢ Ioi t := by ext z; simp
      rw [e, Measure.prod_prod, measure_univ, one_mul, ← ofReal_measureReal,
        ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ENNReal.ofReal_lt_one]
      linarith
    refine (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).congr fun n => ?_
    have e : N n = univ.pi fun _ : Fin n => {z : ℝ × ℝ | t < z.2} := by
      ext y; simp [hNdef]
    rw [e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the switching relation, off `N`
  have hEH : ∀ (n : ℕ) (y : Fin n → ℝ × ℝ), y ∉ N n →
      ((n : ℝ) ^ (1 / 3 : ℝ) *
        (gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y t - μ.real (Iic t)) < x ↔
      0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) • (statusArgminAt {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y
          (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) t - t)) := by
    intro n y hy
    simp only [hNdef, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    have hr := rpow_one_third_pos i.pos
    have hGt : 0 < empTimeCdf Prod.snd y t := by
      rw [← empTimeCdf_statusBase (T := Prod.snd) y]
      exact empTimeCdf_lt y ((statusBase_lt y i).trans_le hi).le (statusBase_lt y i) hi
    have hsw := gcmEstimator_lt_iff_le_statusArgminAt (A := {z : ℝ × ℝ | z.1 ≤ z.2}) y
      (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) hGt
    rw [smul_eq_mul]
    constructor
    · intro h
      have h1 : gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y t - μ.real (Iic t) <
          x / (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [lt_div_iff₀ hr]; linarith
      exact mul_nonneg hr.le (sub_nonneg.2 (hsw.1 (by linarith)))
    · intro h
      have h1 : t ≤ statusArgminAt {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y
          (μ.real (Iic t) + x / (n : ℝ) ^ (1 / 3 : ℝ)) t := by
        by_contra hc
        push Not at hc
        have := mul_neg_of_pos_of_neg hr (sub_neg.2 hc)
        linarith
      have h2 : gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y t - μ.real (Iic t) <
          x / (n : ℝ) ^ (1 / 3 : ℝ) := by
        have := hsw.2 h1; linarith
      rw [lt_div_iff₀ hr] at h2
      linarith
  -- squeeze
  have hlim' : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ.prod ν)
      {y | (n : ℝ) ^ (1 / 3 : ℝ) *
        (gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y t - μ.real (Iic t)) < x}) atTop
      (𝓝 ((P'.map hl) (Ioi 0))) := by
    have hlow := ENNReal.Tendsto.sub hlim hN (Or.inr ENNReal.zero_ne_top)
    have hup := hlim.add hN
    rw [tsub_zero] at hlow
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
    · refine tsub_le_iff_right.2 ((measure_mono fun y hy => ?_).trans (measure_union_le _ _))
      by_cases hyN : y ∈ N n
      · exact Or.inr hyN
      · exact Or.inl ((hEH n y hyN).2 hy)
    · refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
      by_cases hyN : y ∈ N n
      · exact Or.inr hyN
      · exact Or.inl ((hEH n y hyN).1 hy)
  -- identify the limit through Problem 3.2.5 and the reflection `h ↦ −ℤ(−h)`
  have hZ' := isCenteredGaussianProcess_neg_comp_neg hZ
  have hZ'c : ∀ᵐ ω ∂P'', Continuous fun h => -Z (-h) ω := by
    filter_upwards [hZc] with ω hc
    exact (hc.comp continuous_neg).neg
  have hlaw := BrownianArgmax.map_argmax_eq_map_rescale (v := μ.real (Iic t) *
      (1 - μ.real (Iic t)) * g) hv hW (ae_of_all _ hWc) hZ' hZ'c (a := 1) (b := f * g / 2)
    (c := -(x * g)) one_pos (by positivity) hlm (by
      filter_upwards [hmax] with ω hω h
      have := hω h
      linarith) hgm.neg (by
      filter_upwards [hmin'] with ω hω h
      have := hω (-h)
      simp only [Pi.neg_apply, neg_neg]
      nlinarith)
  have hκ := rpow_two_thirds_mul_eq hF0 hF1 hf hg
  set σ := (1 * √(μ.real (Iic t) * (1 - μ.real (Iic t)) * g) / (f * g / 2)) ^ (2 / 3 : ℝ)
    with hσ
  have hφ : Measurable fun ω => σ * (-gg) ω - -(x * g) / (2 * (f * g / 2)) :=
    (measurable_const.mul hgm.neg).sub_const _
  have hlimeq : (P'.map hl) (Ioi 0) =
      P'' {ω | (4 * μ.real (Iic t) * (1 - μ.real (Iic t)) * f / g) ^ (1 / 3 : ℝ) * gg ω < x} := by
    rw [hlaw, Measure.map_apply hφ measurableSet_Ioi]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, Pi.neg_apply]
    rw [← hκ]
    have e : -(x * g) / (2 * (f * g / 2)) = -(x / f) := by field_simp
    rw [e]
    constructor
    · intro h
      have h1 : σ * gg ω < x / f := by linarith
      rw [lt_div_iff₀ hf] at h1
      linarith
    · intro h
      have h1 : σ * gg ω < x / f := by rw [lt_div_iff₀ hf]; linarith
      linarith
  rw [← hlimeq]
  exact hlim'

/-- **Non-vacuity of `tendsto_measure_gcmEstimator_lt_chernoff`**: for `X` and `T` independent
and uniform on `[0, 1]` at `t = 1/2` (`F(t) = 1/2`, `f = g = 1`, so the scale is
`(4 · ½ · ½ · 1/1)^{1/3} = 1`) and every `x`, there are a standard two-sided Brownian motion `ℤ`
and a measurable point of minimum `ĝ` of `ℤ(h) + h²` with
`P(n^{1/3}(F̂ₙ(1/2) − 1/2) < x) → P(ĝ < x)` for the current status estimator `F̂ₙ`. -/
theorem tendsto_measure_gcmEstimator_lt_chernoff_uniform (x : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P'' : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ),
      IsProbabilityMeasure P'' ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'' ∧
      (∀ ω, Continuous fun h => Z h ω) ∧ Measurable gg ∧
      (∀ᵐ ω ∂P'', ∀ h, Z (gg ω) ω + gg ω ^ 2 ≤ Z h ω + h ^ 2) ∧
      Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n =>
          (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
          {y | (n : ℝ) ^ (1 / 3 : ℝ) *
            (gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y (1 / 2) - 1 / 2) < x}) atTop
        (𝓝 (P'' {ω | gg ω < x})) := by
  have := isProbabilityMeasure_uniformIcc
  obtain ⟨Ω, m, P'', Z, gg, hP'', hZ, hZc, hgm, hmax⟩ := BrownianArgmax.exists_chernoff
  refine ⟨Ω, m, P'', fun h ω => -Z (-h) ω, fun ω => -gg ω, hP'',
    isCenteredGaussianProcess_neg_comp_neg hZ, fun ω => ((hZc ω).comp continuous_neg).neg,
    hgm.neg, ?_, ?_⟩
  · filter_upwards [hmax] with ω hω h
    have := hω (-h)
    rw [neg_neg]
    nlinarith
  have hd := hasDerivAt_uniformIcc_real_Iic (t := 1 / 2) (by norm_num) (by norm_num)
  have hF : (volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / 2)) = 1 / 2 :=
    uniformIcc_real_Iic (by norm_num) (by norm_num)
  have h := tendsto_measure_gcmEstimator_lt_chernoff hd one_pos hd one_pos x
    (isCenteredGaussianProcess_neg_comp_neg hZ)
    (ae_of_all _ fun ω => ((hZc ω).comp continuous_neg).neg) (gg := fun ω => -gg ω)
    (hgm.neg : Measurable fun ω => -gg ω) (by
      filter_upwards [hmax] with ω hω h
      have := hω (-h)
      rw [neg_neg]
      nlinarith)
  have e : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) * 1 / 1) ^ (1 / 3 : ℝ) = 1 := by
    norm_num
  rw [hF, e] at h
  simpa only [one_mul] using h

end Limit

end CurrentStatus

end EmpiricalProcess
