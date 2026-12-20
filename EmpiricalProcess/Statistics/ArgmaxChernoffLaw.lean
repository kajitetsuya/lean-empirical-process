/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensitySwitching
import EmpiricalProcess.Statistics.ArgmaxIntegralMode
import EmpiricalProcess.Probability.GaussianLimits
import EmpiricalProcess.Donsker.SequentialProblems

/-!
# Problem 3.2.5: the law of the argmax of Brownian motion with a parabolic drift

van der Vaart and Wellner (2023), §3.2, **Problem 3.2.5** (p. 416, with its hint): for a standard
two-sided Brownian motion `ℤ` and positive constants `a, b, c`,
`argmax_h {aℤ(h) − bh² − ch}` is equal in distribution to
`(a/b)^{2/3} argmax_g {ℤ(g) − g²} − c/(2b)`. The book uses it in Examples 3.2.14 and 3.2.15
(pp. 404, 406) to identify the limit laws of the Grenander and current-status estimators.

"Equal in distribution" requires the law of a maximizer to be well defined, independently of
the version of the Brownian motion and of the choice of a maximizer. This file proves that
first, then the problem.

## Main declarations

* `lt_iff_mem_ratMaxRightSet`, `measure_lt_eq_map_ratMaxRightSet`,
  `map_eq_map_of_map_ratPath_eq`: for processes with almost surely continuous paths, a unique
  point of maximum and no ties between suprema over separated half-lines, the law of the point
  of maximum is a function of the law of the process on the rationals.
* `map_path_eq_of_isCenteredGaussianProcess`: centred Gaussian processes with the same kernel,
  indexed by a countable set, have the same law on the product space.
* `isCenteredGaussianProcess_affine`: `u ↦ k(X(m + σu) − X(m))` is a two-sided Brownian motion
  with variance parameter `k²σv` when `X` has variance parameter `v`.
* `ae_not_tieEvent`: the no-tie condition for a two-sided Brownian motion with any deterministic
  drift (Proposition A.2.25's independence argument).
* `map_argmax_eq_map_argmax`: **the law of the point of maximum of a two-sided Brownian motion
  plus a deterministic drift `q` (with `X + q` a.s. continuous) is the same for every version
  and every a.s. maximizer**; in particular Chernoff's law of `argmax_g {ℤ(g) − g²}` is well
  defined.
* `map_argmax_eq_map_rescale`: **Problem 3.2.5** for a Brownian motion with any variance
  parameter `v > 0`, any `a, b > 0` and any real `c`;
  `map_argmax_eq_map_rescale_standard` is the book's `v = 1`.
* `variance_comp_affine_ne_sqrt_mul_sub`: the book's hint, as printed, is false.

## Compared with the book

* `c` may be any real number (the book: `c > 0`). The book's application in Example 3.2.14
  needs `c = x` of either sign, so the generality is used.
* The two maximizers may live on different probability spaces; each is required to be
  measurable and almost surely a point of maximum. Their existence is not assumed in the
  statement; it is shown in `Statistics/ArgmaxChernoffAtoms.lean` (`exists_chernoff`,
  `exists_argmax_affine_drift`), together with uniqueness from Proposition A.2.25.
* **Error in the hint (p. 416).** The hint states that `h ↦ ℤ(σh − μ)` is equal in distribution
  to `h ↦ √σ ℤ(h) − ℤ(μ)`. This is false: at `σ = 4`, `μ = 1`, `h = 1` the variances are `3`
  and `1` (and `5` if `ℤ(μ)` on the right were read as an independent copy, still `≠ 3`), so
  the claim fails under either reading. The correct statement, used here, is that
  `h ↦ ℤ(σh − μ) − ℤ(−μ)` is equal in distribution to `h ↦ √σ ℤ(h)`; the book's change of
  variables then goes through. The slip is harmless for the argmax: equality in law up to a
  vertical shift independent of `h` suffices for the location of the maximum.

## Not formalized

* A density of Chernoff's distribution. Its symmetry and its moments are proved in
  `EmpiricalProcess.Statistics.ArgmaxChernoffMoments` (`map_neg_chernoff_eq`,
  `memLp_chernoff`, `integrable_exp_mul_abs_chernoff`).
-/

namespace EmpiricalProcess

namespace BrownianArgmax

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### The deterministic core: maxima over rational points -/

section Deterministic

/-- The set of paths `f : ℚ → ℝ` for which some rational `r > x` beats every rational `r' ≤ x`
by a fixed margin, for the criterion `f + q`. For a continuous path with a unique point of
maximum `ĝ`, it is the event `ĝ > x` up to a tie event (`lt_iff_mem_ratMaxRightSet`). -/
def ratMaxRightSet (q : ℝ → ℝ) (x : ℝ) : Set (ℚ → ℝ) :=
  {f | ∃ r : ℚ, x < r ∧ ∃ n : ℕ, ∀ r' : ℚ, (r' : ℝ) ≤ x →
    f r' + q r' + 1 / ((n : ℝ) + 1) ≤ f r + q r}

theorem measurableSet_ratMaxRightSet (q : ℝ → ℝ) (x : ℝ) :
    MeasurableSet (ratMaxRightSet q x) := by
  have h : ratMaxRightSet q x = ⋃ r : ℚ, ⋃ n : ℕ, ⋂ r' : ℚ,
      {f : ℚ → ℝ | x < r ∧ ((r' : ℝ) ≤ x → f r' + q r' + 1 / ((n : ℝ) + 1) ≤ f r + q r)} := by
    ext f
    simp only [ratMaxRightSet, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨r, hr, n, hn⟩
      exact ⟨r, n, fun r' => ⟨hr, hn r'⟩⟩
    · rintro ⟨r, n, h⟩
      obtain ⟨hr, -⟩ := h 0
      exact ⟨r, hr, n, fun r' => (h r').2⟩
  rw [h]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n => MeasurableSet.iInter
    fun r' => ?_
  change MeasurableSet ({_f : ℚ → ℝ | x < r} ∩
    {f | (r' : ℝ) ≤ x → f r' + q r' + 1 / ((n : ℝ) + 1) ≤ f r + q r})
  refine (MeasurableSet.const (x < (r : ℝ))).inter ?_
  by_cases hr' : (r' : ℝ) ≤ x
  · simp only [hr', true_implies]
    exact measurableSet_le (((measurable_pi_apply r').add_const _).add_const _)
      ((measurable_pi_apply r).add_const _)
  · simp only [hr', false_implies]
    exact MeasurableSet.univ

/-- Rational points approach any real point from the left inside every neighbourhood: for
continuous `F`, `F(g) < F(r') + ε` for some rational `r' < g`. -/
private theorem exists_rat_lt_lt_add {F : ℝ → ℝ} {g : ℝ} (hF : ContinuousAt F g) {ε : ℝ}
    (hε : 0 < ε) (lo : ℝ) (hlo : lo < g) : ∃ r' : ℚ, lo < r' ∧ (r' : ℝ) < g ∧ F g < F r' + ε := by
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hF ε hε
  obtain ⟨r', h1, h2⟩ := exists_rat_btwn (max_lt hlo (sub_lt_self g hδ))
  refine ⟨r', (le_max_left _ _).trans_lt h1, h2, ?_⟩
  have hd : dist (r' : ℝ) g < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right lo (g - δ)]
  have := hδF hd
  rw [Real.dist_eq, abs_sub_lt_iff] at this
  linarith

/-- **The event `ĝ > x` through rational points.** Let `F` be continuous with a unique point of
maximum `g₀`, and suppose there is no tie between the suprema of `F` over the rationals
`< x − 1` and over the rationals `> x`. Then `x < g₀` iff the rational path of `F` lies in
`ratMaxRightSet`. -/
theorem lt_iff_mem_ratMaxRightSet {X q : ℝ → ℝ} (hF : Continuous fun t => X t + q t) {g₀ : ℝ}
    (hmax : ∀ t, X t + q t ≤ X g₀ + q g₀) (huniq : ∀ t, X t + q t = X g₀ + q g₀ → t = g₀)
    (x : ℝ)
    (htie : ¬ (BddAbove ((fun r : ℚ => X r + q r) '' {r | (r : ℝ) < x - 1}) ∧
      BddAbove ((fun r : ℚ => X r + q r) '' {r | x - 1 + 1 < r}) ∧
      sSup ((fun r : ℚ => X r + q r) '' {r | (r : ℝ) < x - 1}) =
        sSup ((fun r : ℚ => X r + q r) '' {r | x - 1 + 1 < r}))) :
    x < g₀ ↔ (fun r : ℚ => X r) ∈ ratMaxRightSet q x := by
  set F : ℝ → ℝ := fun t => X t + q t with hFdef
  constructor
  · intro hx
    by_contra hnot
    simp only [ratMaxRightSet, mem_ofPred_eq, not_exists, not_and, not_forall, not_le] at hnot
    -- `hnot : ∀ r, x < r → ∀ n, ∃ r' ≤ x, F r + 1/(n+1) < F r'` (up to rearrangement)
    -- the maximum of `F` over `[x − 1, x]`
    obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : x - 1 ≤ x))
      hF.continuousOn
    have hpg : F p < F g₀ := by
      refine lt_of_le_of_ne (hmax p) fun h => ?_
      have := huniq p h
      linarith [hp.2]
    -- the two suprema both equal `F g₀`
    have hlub : ∀ S : Set ℚ, (∀ ε : ℝ, 0 < ε → ∃ r ∈ S, F g₀ - ε < F r) →
        IsLUB ((fun r : ℚ => F r) '' S) (F g₀) := by
      intro S hS
      refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨r, -, rfl⟩
        exact hmax r
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, hr, hr'⟩ := hS _ (sub_pos.2 hlt)
        have := hb ⟨r, hr, rfl⟩
        simp only at this
        linarith
    have hV : IsLUB ((fun r : ℚ => F r) '' {r | x - 1 + 1 < r}) (F g₀) := by
      refine hlub _ fun ε hε => ?_
      obtain ⟨r, h1, -, h3⟩ := exists_rat_lt_lt_add hF.continuousAt hε x hx
      exact ⟨r, by simp only [mem_ofPred_eq]; linarith, by linarith⟩
    have hU : IsLUB ((fun r : ℚ => F r) '' {r | (r : ℝ) < x - 1}) (F g₀) := by
      refine hlub _ fun ε hε => ?_
      set ε' := min ε (F g₀ - F p) / 2 with hε'
      have hε'pos : 0 < ε' := by
        have : 0 < min ε (F g₀ - F p) := lt_min hε (sub_pos.2 hpg)
        positivity
      obtain ⟨r, h1, -, h3⟩ := exists_rat_lt_lt_add hF.continuousAt hε'pos x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε'pos
      obtain ⟨r', hr'x, hr'⟩ := hnot r h1 n
      have hmin1 : min ε (F g₀ - F p) ≤ ε := min_le_left _ _
      have hmin2 : min ε (F g₀ - F p) ≤ F g₀ - F p := min_le_right _ _
      have hFr' : F g₀ - 2 * ε' < F r' := by
        simp only [hFdef] at hr' h3 ⊢
        linarith
      refine ⟨r', ?_, by linarith⟩
      simp only [mem_ofPred_eq]
      by_contra hge
      push Not at hge
      have := hpmax ⟨hge, hr'x⟩
      simp only [mem_ofPred_eq] at this
      linarith
    exact htie ⟨⟨_, hU.1⟩, ⟨_, hV.1⟩, (hU.csSup_eq hU.nonempty).trans
      (hV.csSup_eq hV.nonempty).symm⟩
  · rintro ⟨r, hr, n, hn⟩
    by_contra hle
    push Not at hle
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r', -, hr'g, hr'⟩ :=
      exists_rat_lt_lt_add (hF.continuousAt (x := g₀)) hε (g₀ - 1) (by linarith)
    have h1 := hn r' (hr'g.le.trans hle)
    have h2 := hmax r
    simp only [hFdef] at hr' h1
    linarith

end Deterministic

/-! ### The law of the point of maximum is a function of the law on the rationals -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The tie event between the suprema of `X + q` over the rationals `< y` and over the rationals
`> y + 1`. -/
def TieEvent (X : ℝ → ℝ) (q : ℝ → ℝ) (y : ℝ) : Prop :=
  BddAbove ((fun r : ℚ => X r + q r) '' {r | (r : ℝ) < y}) ∧
    BddAbove ((fun r : ℚ => X r + q r) '' {r | y + 1 < r}) ∧
    sSup ((fun r : ℚ => X r + q r) '' {r | (r : ℝ) < y}) =
      sSup ((fun r : ℚ => X r + q r) '' {r | y + 1 < r})

/-- The probability that the point of maximum `ĝ` of `X + q` exceeds `x` is the law of the
rational path `(X_r)_{r ∈ ℚ}` evaluated at `ratMaxRightSet q x`, when almost surely `X + q` is
continuous with a unique point of maximum `ĝ` and there is no tie at level `x − 1`. -/
theorem measure_lt_eq_map_ratMaxRightSet {X : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (hXm : ∀ r : ℚ, AEMeasurable (X r) P) {g : Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω + q t)
    (hmax : ∀ᵐ ω ∂P, ∀ t, X t ω + q t ≤ X (g ω) ω + q (g ω))
    (huniq : ∀ᵐ ω ∂P, ∀ t₀ t₁, (∀ t, X t ω + q t ≤ X t₀ ω + q t₀) →
      (∀ t, X t ω + q t ≤ X t₁ ω + q t₁) → t₀ = t₁)
    (x : ℝ) (htie : ∀ᵐ ω ∂P, ¬ TieEvent (fun t => X t ω) q (x - 1)) :
    P {ω | x < g ω} = (P.map fun ω (r : ℚ) => X r ω) (ratMaxRightSet q x) := by
  have hpath : AEMeasurable (fun ω (r : ℚ) => X r ω) P := AEMeasurable.of_eval hXm
  rw [Measure.map_apply_of_aemeasurable hpath (measurableSet_ratMaxRightSet q x)]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hcont, hmax, huniq, htie] with ω hc hm hu ht
  refine lt_iff_mem_ratMaxRightSet (X := fun t => X t ω) hc hm (fun t h => ?_) x ht
  refine hu t (g ω) (fun t' => ?_) hm
  rw [h]
  exact hm t'

/-- **The law of a unique point of maximum is determined by the law on the rationals.** Let
`X₁`, `X₂` be real processes on `ℝ` whose rational paths `(X_r)_{r ∈ ℚ}` have the same law, and
let `q` be deterministic. If, almost surely, `X_i + q` is continuous, has a unique point of
maximum `ĝ_i` (measurable) and has no tie between its suprema over `(−∞, y)` and `(y + 1, ∞)`
for each `y`, then `ĝ₁` and `ĝ₂` have the same law. -/
theorem map_eq_map_of_map_ratPath_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : ℝ → Ω₁ → ℝ} {X₂ : ℝ → Ω₂ → ℝ} {q : ℝ → ℝ}
    (hX₁m : ∀ r : ℚ, AEMeasurable (X₁ r) P₁) (hX₂m : ∀ r : ℚ, AEMeasurable (X₂ r) P₂)
    (hlaw : P₁.map (fun ω (r : ℚ) => X₁ r ω) = P₂.map (fun ω (r : ℚ) => X₂ r ω))
    {g₁ : Ω₁ → ℝ} {g₂ : Ω₂ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hcont₁ : ∀ᵐ ω ∂P₁, Continuous fun t => X₁ t ω + q t)
    (hcont₂ : ∀ᵐ ω ∂P₂, Continuous fun t => X₂ t ω + q t)
    (hmax₁ : ∀ᵐ ω ∂P₁, ∀ t, X₁ t ω + q t ≤ X₁ (g₁ ω) ω + q (g₁ ω))
    (hmax₂ : ∀ᵐ ω ∂P₂, ∀ t, X₂ t ω + q t ≤ X₂ (g₂ ω) ω + q (g₂ ω))
    (huniq₁ : ∀ᵐ ω ∂P₁, ∀ t₀ t₁, (∀ t, X₁ t ω + q t ≤ X₁ t₀ ω + q t₀) →
      (∀ t, X₁ t ω + q t ≤ X₁ t₁ ω + q t₁) → t₀ = t₁)
    (huniq₂ : ∀ᵐ ω ∂P₂, ∀ t₀ t₁, (∀ t, X₂ t ω + q t ≤ X₂ t₀ ω + q t₀) →
      (∀ t, X₂ t ω + q t ≤ X₂ t₁ ω + q t₁) → t₀ = t₁)
    (htie₁ : ∀ y, ∀ᵐ ω ∂P₁, ¬ TieEvent (fun t => X₁ t ω) q y)
    (htie₂ : ∀ y, ∀ᵐ ω ∂P₂, ¬ TieEvent (fun t => X₂ t ω) q y) :
    P₁.map g₁ = P₂.map g₂ := by
  have : IsProbabilityMeasure (P₁.map g₁) :=
    (Measure.isProbabilityMeasure_map_iff hg₁.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hg₁ measurableSet_Iic, Measure.map_apply hg₂ measurableSet_Iic]
  have hc₁ : g₁ ⁻¹' Iic a = {ω | a < g₁ ω}ᶜ := by ext ω; simp
  have hc₂ : g₂ ⁻¹' Iic a = {ω | a < g₂ ω}ᶜ := by ext ω; simp
  rw [hc₁, hc₂, prob_compl_eq_one_sub (measurableSet_lt measurable_const hg₁),
    prob_compl_eq_one_sub (measurableSet_lt measurable_const hg₂),
    measure_lt_eq_map_ratMaxRightSet hX₁m hcont₁ hmax₁ huniq₁ a (htie₁ _),
    measure_lt_eq_map_ratMaxRightSet hX₂m hcont₂ hmax₂ huniq₂ a (htie₂ _), hlaw]

end Law

/-! ### Centred Gaussian processes: the law on the product space -/

section GaussianLaw

/-- **Equal kernels give equal laws.** Two centred Gaussian processes with the same covariance
kernel `K`, indexed by a countable set `D`, have the same law on the product space `D → ℝ`. -/
theorem map_path_eq_of_isCenteredGaussianProcess {D Ω₁ Ω₂ : Type*} [Countable D]
    [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {K : D → D → ℝ}
    {X₁ : D → Ω₁ → ℝ} {X₂ : D → Ω₂ → ℝ} (hX₁ : IsCenteredGaussianProcess X₁ K P₁)
    (hX₂ : IsCenteredGaussianProcess X₂ K P₂) :
    P₁.map (fun ω d => X₁ d ω) = P₂.map (fun ω d => X₂ d ω) := by
  classical
  have := hX₁.isGaussianProcess.isProbabilityMeasure
  have := hX₂.isGaussianProcess.isProbabilityMeasure
  have hp₁ : AEMeasurable (fun ω d => X₁ d ω) P₁ :=
    AEMeasurable.of_eval hX₁.isGaussianProcess.aemeasurable
  have hp₂ : AEMeasurable (fun ω d => X₂ d ω) P₂ :=
    AEMeasurable.of_eval hX₂.isGaussianProcess.aemeasurable
  have : IsProbabilityMeasure (P₁.map fun ω d => X₁ d ω) :=
    (Measure.isProbabilityMeasure_map_iff hp₁).2 inferInstance
  -- the finite-dimensional laws agree
  have hfin : ∀ I : Finset D, P₁.map (fun ω => I.restrict fun d => X₁ d ω) =
      P₂.map (fun ω => I.restrict fun d => X₂ d ω) := by
    intro I
    set e := I.equivFin
    set c : Fin I.card → D := fun j => (e.symm j : D)
    let Φ : EuclideanSpace ℝ (Fin I.card) → (I → ℝ) := fun v i => v (e i)
    have hΦ : Measurable Φ :=
      (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e i)).continuous).measurable
    have hR₁ : (fun ω => I.restrict fun d => X₁ d ω) =
        Φ ∘ fun ω => (WithLp.toLp 2 fun j => X₁ (c j) ω : EuclideanSpace ℝ (Fin I.card)) := by
      funext ω i
      simp [Φ, c, Finset.restrict]
    have hR₂ : (fun ω => I.restrict fun d => X₂ d ω) =
        Φ ∘ fun ω => (WithLp.toLp 2 fun j => X₂ (c j) ω : EuclideanSpace ℝ (Fin I.card)) := by
      funext ω i
      simp [Φ, c, Finset.restrict]
    have hV₁ := (hasGaussianLaw_toLp_of_isGaussianProcess hX₁.isGaussianProcess c).aemeasurable
    have hV₂ := (hasGaussianLaw_toLp_of_isGaussianProcess hX₂.isGaussianProcess c).aemeasurable
    rw [hR₁, hR₂, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hV₁,
      ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hV₂, hX₁.map_toLp_eq c,
      hX₂.map_toLp_eq c]
  refine ext_of_generate_finite (measurableCylinders fun _ : D => ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) ?_
  · obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
    have hcyl : MeasurableSet (cylinder I S) :=
      MeasurableSet.cylinder (α := fun _ : D => ℝ) I hS
    rw [Measure.map_apply_of_aemeasurable hp₁ hcyl, Measure.map_apply_of_aemeasurable hp₂ hcyl]
    have h₁ := congrArg (fun μ : Measure (I → ℝ) => μ S) (hfin I)
    have hr₁ : AEMeasurable (fun ω => I.restrict fun d => X₁ d ω) P₁ :=
      (Finset.measurable_restrict I).comp_aemeasurable hp₁
    have hr₂ : AEMeasurable (fun ω => I.restrict fun d => X₂ d ω) P₂ :=
      (Finset.measurable_restrict I).comp_aemeasurable hp₂
    rw [Measure.map_apply_of_aemeasurable hr₁ hS,
      Measure.map_apply_of_aemeasurable hr₂ hS] at h₁
    exact h₁
  · rw [measure_univ, Measure.map_apply_of_aemeasurable hp₂ MeasurableSet.univ, preimage_univ,
      measure_univ]

end GaussianLaw

/-! ### Two-sided Brownian motion: affine reparametrizations and the absence of ties -/

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `|t| + s − |t − s| = 2 min(t⁺, s)` for `s > 0`. -/
private theorem abs_add_sub_abs_sub_eq {s : ℝ} (hs : 0 < s) (t : ℝ) :
    |t| + s - |t - s| = 2 * min (max t 0) s := by
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith), max_eq_right ht, min_eq_left hs.le]
    ring
  · rw [abs_of_nonneg ht, max_eq_left ht]
    rcases le_total t s with hts | hts
    · rw [abs_of_nonpos (by linarith), min_eq_left hts]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hts]; ring

/-- **Affine reparametrizations of a two-sided Brownian motion.** If `X` is a two-sided Brownian
motion with variance parameter `v` (a centred Gaussian process with kernel
`twoSidedBrownianCov v`), then for `m ∈ ℝ`, `σ ≥ 0` and `k ∈ ℝ` the process
`u ↦ k (X(m + σu) − X(m))` is a two-sided Brownian motion with variance parameter `k² σ v`. -/
theorem isCenteredGaussianProcess_affine {X : ℝ → Ω → ℝ} {v : ℝ}
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) (m : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (k : ℝ) :
    IsCenteredGaussianProcess (fun u ω => k * (X (m + σ * u) ω - X m ω))
      (twoSidedBrownianCov (k ^ 2 * σ * v)) P := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have h := hX.linComb (fun _ => ![k, -k]) (fun u => ![m + σ * u, m])
    (C' := twoSidedBrownianCov (k ^ 2 * σ * v)) (fun u u' => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        WindowEstimator.twoSidedBrownianCov_eq_abs]
      have e1 : m + σ * u - (m + σ * u') = σ * (u - u') := by ring
      have e2 : m + σ * u - m = σ * u := by ring
      have e3 : m - (m + σ * u') = -(σ * u') := by ring
      rw [e1, e2, e3, sub_self, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ, abs_zero]
      ring)
  convert h using 1
  funext u ω
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The variance of a two-sided Brownian motion: `var X_s = v |s|`. -/
theorem variance_eq_of_twoSidedBrownian {X : ℝ → Ω → ℝ} {v : ℝ}
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) (s : ℝ) :
    Var[X s; P] = v * |s| := by
  rw [← covariance_self (hX.isGaussianProcess.aemeasurable s), hX.covariance_eq,
    WindowEstimator.twoSidedBrownianCov_eq_abs, sub_self, abs_zero]
  ring

/-- **No ties for a two-sided Brownian motion with drift.** If `X` is a two-sided Brownian
motion with variance parameter `v > 0` and `q` is any deterministic function, then for every `y`,
almost surely the suprema of `X + q` over the rationals `< y` and over the rationals `> y + 1`
are not finite and equal. This is an instance of the independence argument of Proposition A.2.25
(`GaussianArgmax.measure_sSup_eq_eq_zero`), with the regression coefficient on `X_s` for a
suitable `s` strictly separating the two half-lines. -/
theorem ae_not_tieEvent {X : ℝ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) (q : ℝ → ℝ) (y : ℝ) :
    ∀ᵐ ω ∂P, ¬ TieEvent (fun t => X t ω) q y := by
  have hβ : ∀ s, s ≠ 0 → ∀ t, cov[X t, X s; P] / Var[X s; P] =
      (|t| + |s| - |t - s|) / (2 * |s|) := by
    intro s hs t
    rw [variance_eq_of_twoSidedBrownian hX, hX.covariance_eq,
      WindowEstimator.twoSidedBrownianCov_eq_abs]
    have : 0 < |s| := abs_pos.2 hs
    field_simp
  set S : ℝ := |y| + 2 with hSdef
  have hS : 0 < S := by positivity
  have hyS : y + 1 < S := by linarith [le_abs_self y]
  have hyS' : -y < S := by linarith [neg_le_abs y]
  set U : Set ℚ := {r | (r : ℝ) < y}
  set V : Set ℚ := {r | y + 1 < r}
  have hU : U.Nonempty := by
    obtain ⟨r, hr⟩ := exists_rat_lt y
    exact ⟨r, hr⟩
  have hV : V.Nonempty := by
    obtain ⟨r, hr⟩ := exists_rat_gt (y + 1)
    exact ⟨r, hr⟩
  rw [ae_iff]
  simp only [not_not, TieEvent]
  rcases lt_or_ge 0 (y + 1) with hy | hy
  · -- `s = S > 0`: the coefficient is `min(t⁺, S)/S`
    have hs : Var[X S; P] ≠ 0 := by
      rw [variance_eq_of_twoSidedBrownian hX, abs_of_pos hS]; positivity
    have hβS : ∀ t, cov[X t, X S; P] / Var[X S; P] = min (max t 0) S / S := by
      intro t
      rw [hβ S hS.ne' t, abs_of_pos hS, abs_add_sub_abs_sub_eq hS]
      field_simp
    refine GaussianArgmax.measure_sSup_eq_eq_zero hX.isGaussianProcess (fun r : ℚ => (r : ℝ))
      (fun r => q r) hs hU hV (a := max y 0 / S) (b := (y + 1) / S)
      (div_lt_div_of_pos_right (max_lt (by linarith) hy) hS) (fun r hr => ?_) (fun r hr => ?_)
    · rw [hβS]
      exact div_le_div_of_nonneg_right ((min_le_left _ _).trans
        (max_le_max (le_of_lt hr) le_rfl)) hS.le
    · rw [hβS]
      have hr' : y + 1 < (r : ℝ) := hr
      refine div_le_div_of_nonneg_right ?_ hS.le
      rw [max_eq_left (by linarith)]
      exact le_min hr'.le hyS.le
  · -- `s = −S < 0`: the coefficient is `min((−t)⁺, S)/S`
    have hs : Var[X (-S); P] ≠ 0 := by
      rw [variance_eq_of_twoSidedBrownian hX, abs_neg, abs_of_pos hS]; positivity
    have hβS : ∀ t, cov[X t, X (-S); P] / Var[X (-S); P] = min (max (-t) 0) S / S := by
      intro t
      rw [hβ (-S) (neg_ne_zero.2 hS.ne') t, abs_neg, abs_of_pos hS,
        show |t - -S| = |-t - S| by rw [← abs_neg]; ring_nf, ← abs_neg t,
        abs_add_sub_abs_sub_eq hS]
      field_simp
    have h0 := GaussianArgmax.measure_sSup_eq_eq_zero hX.isGaussianProcess
      (fun r : ℚ => (r : ℝ)) (fun r => q r) hs hV hU (a := -(y + 1) / S) (b := -y / S)
      (div_lt_div_of_pos_right (by linarith) hS) (fun r hr => ?_) (fun r hr => ?_)
    · refine measure_mono_null (fun ω hω => ?_) h0
      exact ⟨hω.2.1, hω.1, hω.2.2.symm⟩
    · rw [hβS]
      have hr' : y + 1 < (r : ℝ) := hr
      refine div_le_div_of_nonneg_right ((min_le_left _ _).trans ?_) hS.le
      exact max_le (by linarith) (by linarith)
    · rw [hβS]
      have hr' : (r : ℝ) < y := hr
      refine div_le_div_of_nonneg_right ?_ hS.le
      rw [max_eq_left (by linarith)]
      exact le_min (by linarith) hyS'.le

/-- **The law of the point of maximum of a two-sided Brownian motion with drift.** Let `X₁` and
`X₂` be two-sided Brownian motions with the same variance parameter `v > 0`, on possibly
different probability spaces, and let `q` be a deterministic function such that `X_i + q` is
almost surely continuous. If `ĝ_i` is measurable and almost surely a point of maximum of
`X_i + q`, then `ĝ₁` and `ĝ₂` have the same law. In particular the law of
`argmax_h {ℤ(h) − h²}` (Chernoff's distribution) is well defined, independently of the version
of the Brownian motion and of the choice of the maximizer. -/
theorem map_argmax_eq_map_argmax {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {v : ℝ} (hv : 0 < v) {X₁ : ℝ → Ω₁ → ℝ}
    {X₂ : ℝ → Ω₂ → ℝ} (hX₁ : IsCenteredGaussianProcess X₁ (twoSidedBrownianCov v) P₁)
    (hX₂ : IsCenteredGaussianProcess X₂ (twoSidedBrownianCov v) P₂) (q : ℝ → ℝ)
    (hcont₁ : ∀ᵐ ω ∂P₁, Continuous fun t => X₁ t ω + q t)
    (hcont₂ : ∀ᵐ ω ∂P₂, Continuous fun t => X₂ t ω + q t)
    {g₁ : Ω₁ → ℝ} {g₂ : Ω₂ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hmax₁ : ∀ᵐ ω ∂P₁, ∀ t, X₁ t ω + q t ≤ X₁ (g₁ ω) ω + q (g₁ ω))
    (hmax₂ : ∀ᵐ ω ∂P₂, ∀ t, X₂ t ω + q t ≤ X₂ (g₂ ω) ω + q (g₂ ω)) :
    P₁.map g₁ = P₂.map g₂ := by
  have := hX₁.isGaussianProcess.isProbabilityMeasure
  have := hX₂.isGaussianProcess.isProbabilityMeasure
  have hvar₁ : ∀ s t, s ≠ t → Var[X₁ s - X₁ t; P₁] ≠ 0 := fun s t hst => by
    rw [hX₁.variance_sub, twoSidedBrownianCov_incr]
    exact mul_ne_zero hv.ne' (abs_ne_zero.2 (sub_ne_zero.2 hst))
  have hvar₂ : ∀ s t, s ≠ t → Var[X₂ s - X₂ t; P₂] ≠ 0 := fun s t hst => by
    rw [hX₂.variance_sub, twoSidedBrownianCov_incr]
    exact mul_ne_zero hv.ne' (abs_ne_zero.2 (sub_ne_zero.2 hst))
  refine map_eq_map_of_map_ratPath_eq (fun r => hX₁.isGaussianProcess.aemeasurable _)
    (fun r => hX₂.isGaussianProcess.aemeasurable _)
    (map_path_eq_of_isCenteredGaussianProcess (hX₁.comp_right ((↑) : ℚ → ℝ))
      (hX₂.comp_right ((↑) : ℚ → ℝ))) hg₁ hg₂ hcont₁ hcont₂ hmax₁ hmax₂
    (GaussianArgmax.ae_eq_of_isMax_add' hX₁.isGaussianProcess q hcont₁ hvar₁)
    (GaussianArgmax.ae_eq_of_isMax_add' hX₂.isGaussianProcess q hcont₂ hvar₂)
    (ae_not_tieEvent hv hX₁ q) (ae_not_tieEvent hv hX₂ q)

end Brownian

/-! ### Problem 3.2.5 -/

section Problem325

/-- **The change of variables of Problem 3.2.5, pathwise.** For `b > 0`, `σ > 0`, any `a`, `c`,
`μ = c/(2b)` and any path `z`, put `w(g) = a/(bσ²) (z(−μ + σg) − z(−μ))`. Then `h₀` is a point
of maximum of `h ↦ a z(h) − bh² − ch` iff `(h₀ + μ)/σ` is a point of maximum of
`g ↦ w(g) − g²`: indeed `a z(−μ + σg) − b(−μ + σg)² − c(−μ + σg) = bσ²(w(g) − g²) + const`. -/
theorem isMax_iff_isMax_rescale (z : ℝ → ℝ) {a b c σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (h₀ : ℝ) :
    (∀ h, a * z h - b * h ^ 2 - c * h ≤ a * z h₀ - b * h₀ ^ 2 - c * h₀) ↔
      (∀ g, a / (b * σ ^ 2) * (z (-(c / (2 * b)) + σ * g) - z (-(c / (2 * b)))) - g ^ 2 ≤
        a / (b * σ ^ 2) * (z (-(c / (2 * b)) + σ * ((h₀ + c / (2 * b)) / σ)) -
          z (-(c / (2 * b)))) - ((h₀ + c / (2 * b)) / σ) ^ 2) := by
  set μ := c / (2 * b) with hμ
  have hbσ : 0 < b * σ ^ 2 := by positivity
  have key : ∀ g, a * z (-μ + σ * g) - b * (-μ + σ * g) ^ 2 - c * (-μ + σ * g) =
      b * σ ^ 2 * (a / (b * σ ^ 2) * (z (-μ + σ * g) - z (-μ)) - g ^ 2) +
        (a * z (-μ) + b * μ ^ 2) := by
    intro g
    rw [hμ]
    field_simp
    ring
  have hh₀ : -μ + σ * ((h₀ + μ) / σ) = h₀ := by field_simp; ring
  constructor
  · intro H g
    have h1 := H (-μ + σ * g)
    rw [key g] at h1
    have h2 := key ((h₀ + μ) / σ)
    rw [hh₀] at h2
    rw [h2] at h1
    have := le_of_add_le_add_right h1
    rw [hh₀]
    exact le_of_mul_le_mul_left this hbσ
  · intro H h
    have h1 := H ((h + μ) / σ)
    have hh : -μ + σ * ((h + μ) / σ) = h := by field_simp; ring
    have k1 := key ((h + μ) / σ)
    have k0 := key ((h₀ + μ) / σ)
    rw [hh] at k1
    rw [hh₀] at k0 h1
    rw [k1, k0]
    rw [hh] at h1
    have := mul_le_mul_of_nonneg_left h1 hbσ.le
    linarith

/-- `((a√v/b)^{2/3})³ = (a√v/b)²` and the variance normalization `(a/(bσ²))² σ v = 1` for
`σ = (a√v/b)^{2/3}`. -/
private theorem sq_div_mul_rpow_two_thirds {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    (a / (b * ((a * √v / b) ^ (2 / 3 : ℝ)) ^ 2)) ^ 2 * (a * √v / b) ^ (2 / 3 : ℝ) * v = 1 := by
  set x := a * √v / b with hx
  have hx0 : 0 < x := by positivity
  set σ := x ^ (2 / 3 : ℝ) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hx0 _
  have h3 : σ ^ 3 = x ^ 2 := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hxv : x ^ 2 = a ^ 2 * v / b ^ 2 := by
    rw [hx, div_pow, mul_pow, Real.sq_sqrt hv.le]
  have : (a / (b * σ ^ 2)) ^ 2 * σ * v = a ^ 2 * v / (b ^ 2 * σ ^ 3) := by
    field_simp
  rw [this, h3, hxv]
  field_simp

/-- **Problem 3.2.5** (van der Vaart and Wellner (2023), p. 416), in a general form. Let `ℤ` be a
two-sided Brownian motion with variance parameter `v > 0` (the book: `v = 1`) with almost surely
continuous paths, let `a, b > 0` and `c ∈ ℝ` (the book: `c > 0`), and let `ĥ` be measurable and
almost surely a point of maximum of `h ↦ aℤ(h) − bh² − ch`. Let `ℤ'` be a standard two-sided
Brownian motion (`v = 1`), on any probability space, with almost surely continuous paths, and
`ĝ` measurable and almost surely a point of maximum of `g ↦ ℤ'(g) − g²`. Then
`ĥ` is equal in law to `(a√v/b)^{2/3} ĝ − c/(2b)`.

The proof follows the book's hint, corrected (see `variance_comp_affine_ne_sqrt_mul_sub`): the
process `g ↦ (a/(bσ²))(ℤ(σg − μ) − ℤ(−μ))`, `σ = (a√v/b)^{2/3}`, `μ = c/(2b)`, is a standard
two-sided Brownian motion on the same space (`isCenteredGaussianProcess_affine`), the point
`(ĥ + μ)/σ` maximizes it minus `g²` (`isMax_iff_isMax_rescale`), and the law of such a maximizer
does not depend on the version (`map_argmax_eq_map_argmax`). -/
theorem map_argmax_eq_map_rescale {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {v : ℝ} (hv : 0 < v) {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov v) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun h => Z h ω) {Z' : ℝ → Ω' → ℝ}
    (hZ' : IsCenteredGaussianProcess Z' (twoSidedBrownianCov 1) P')
    (hZ'c : ∀ᵐ ω ∂P', Continuous fun g => Z' g ω) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {hh : Ω → ℝ} (hhm : Measurable hh)
    (hmax : ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤
      a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω)
    {gg : Ω' → ℝ} (hgm : Measurable gg)
    (hmax' : ∀ᵐ ω ∂P', ∀ g, Z' g ω - g ^ 2 ≤ Z' (gg ω) ω - gg ω ^ 2) :
    P.map hh = P'.map (fun ω => (a * √v / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) := by
  set σ := (a * √v / b) ^ (2 / 3 : ℝ) with hσdef
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  set μ := c / (2 * b) with hμ
  set k := a / (b * σ ^ 2) with hk
  set W : ℝ → Ω → ℝ := fun u ω => k * (Z (-μ + σ * u) ω - Z (-μ) ω) with hW
  have hWg : IsCenteredGaussianProcess W (twoSidedBrownianCov 1) P := by
    have h := isCenteredGaussianProcess_affine hZ (-μ) hσ.le k
    rwa [hk, hσdef, sq_div_mul_rpow_two_thirds ha hb hv] at h
  have hWc : ∀ᵐ ω ∂P, Continuous fun u => W u ω + -u ^ 2 := by
    filter_upwards [hZc] with ω hc
    exact (continuous_const.mul ((hc.comp (continuous_const.add
      (continuous_const.mul continuous_id))).sub continuous_const)).add
      (continuous_pow 2).neg
  set g₀ : Ω → ℝ := fun ω => (hh ω + μ) / σ with hg₀
  have hg₀m : Measurable g₀ := (hhm.add_const _).div_const _
  have hmax₀ : ∀ᵐ ω ∂P, ∀ u, W u ω + -u ^ 2 ≤ W (g₀ ω) ω + -g₀ ω ^ 2 := by
    filter_upwards [hmax] with ω hω u
    have := (isMax_iff_isMax_rescale (fun h => Z h ω) hb hσ (hh ω)).1 hω u
    simpa only [hW, hg₀, ← sub_eq_add_neg] using this
  have hmax'' : ∀ᵐ ω ∂P', ∀ u, Z' u ω + -u ^ 2 ≤ Z' (gg ω) ω + -gg ω ^ 2 := by
    filter_upwards [hmax'] with ω hω u
    simpa only [← sub_eq_add_neg] using hω u
  have hZ'c' : ∀ᵐ ω ∂P', Continuous fun u => Z' u ω + -u ^ 2 := by
    filter_upwards [hZ'c] with ω hc
    exact hc.add (continuous_pow 2).neg
  have hlaw := map_argmax_eq_map_argmax one_pos hWg hZ' (fun u => -u ^ 2) hWc hZ'c' hg₀m hgm
    hmax₀ hmax''
  have hhe : hh = (fun x => σ * x - μ) ∘ g₀ := by
    funext ω
    simp only [Function.comp, hg₀]
    field_simp
    ring
  have hφ : Measurable fun x : ℝ => σ * x - μ := (measurable_const.mul measurable_id).sub_const _
  rw [hhe, ← Measure.map_map hφ hg₀m, hlaw, Measure.map_map hφ hgm]
  rfl

/-- **The book's form of Problem 3.2.5** (`v = 1`): `argmax_h {aℤ(h) − bh² − ch}` is equal in law
to `(a/b)^{2/3} argmax_g {ℤ'(g) − g²} − c/(2b)`, for `a, b > 0` and any real `c`. -/
theorem map_argmax_eq_map_rescale_standard {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun h => Z h ω) {Z' : ℝ → Ω' → ℝ}
    (hZ' : IsCenteredGaussianProcess Z' (twoSidedBrownianCov 1) P')
    (hZ'c : ∀ᵐ ω ∂P', Continuous fun g => Z' g ω) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {hh : Ω → ℝ} (hhm : Measurable hh)
    (hmax : ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤
      a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω)
    {gg : Ω' → ℝ} (hgm : Measurable gg)
    (hmax' : ∀ᵐ ω ∂P', ∀ g, Z' g ω - g ^ 2 ≤ Z' (gg ω) ω - gg ω ^ 2) :
    P.map hh = P'.map (fun ω => (a / b) ^ (2 / 3 : ℝ) * gg ω - c / (2 * b)) := by
  have h := map_argmax_eq_map_rescale one_pos hZ hZc hZ' hZ'c ha hb hhm hmax hgm hmax'
  simpa only [Real.sqrt_one, mul_one] using h

/-- **The hint to Problem 3.2.5 as printed is false.** The book's hint (p. 416) asserts that
`h ↦ ℤ(σh − μ)` is equal in distribution to `h ↦ √σ ℤ(h) − ℤ(μ)`. For `σ = 4`, `μ = 1`,
`h = 1` the two coordinates have variances `var ℤ(3) = 3` and `var(2ℤ(1) − ℤ(1)) = 1`; if
`ℤ(μ)` on the right were an independent copy the variance would be `4 + 1 = 5`, still `≠ 3`, so
the claim fails under either reading. The correct statement is that `h ↦ ℤ(σh − μ) − ℤ(−μ)` is
equal in distribution to `√σ ℤ` (`isCenteredGaussianProcess_affine` with `k = 1`: variance
parameter `σ`). The slip is harmless for the argmax, since equality in law up to an
`h`-independent vertical shift suffices. -/
theorem variance_comp_affine_ne_sqrt_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P) :
    Var[Z (4 * 1 - 1); P] = 3 ∧ Var[fun ω => √4 * Z 1 ω - Z 1 ω; P] = 1 ∧
      Var[Z (4 * 1 - 1); P] ≠ Var[fun ω => √4 * Z 1 ω - Z 1 ω; P] := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : (fun ω => √4 * Z 1 ω - Z 1 ω) = Z 1 := by
    funext ω; rw [h4]; ring
  have h3 : Var[Z (4 * 1 - 1); P] = 3 := by
    rw [variance_eq_of_twoSidedBrownian hZ]; norm_num
  have h1 : Var[fun ω => √4 * Z 1 ω - Z 1 ω; P] = 1 := by
    rw [e, variance_eq_of_twoSidedBrownian hZ]; norm_num
  exact ⟨h3, h1, by rw [h3, h1]; norm_num⟩

end Problem325

end BrownianArgmax

end EmpiricalProcess
