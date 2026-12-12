/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianBanachIsoperimetry
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Distribution of a convex function of a Gaussian element

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Corollary A.2.9 (p. 609) and Corollary A.2.10 (p. 610), for a Gaussian measure `μ`
(Mathlib's `IsGaussian`, any mean) on a separable real Banach space `E`. Throughout `Φ` is the
distribution function of `N(0, 1)` and `Φ⁻¹` its quantile function on `(0, 1)`
(`GaussianIsoperimetry.stdGaussianQuantile`).

For `f : E → [-∞, ∞]` write `G(t) = μ{f ≤ t}`, `t ∈ ℝ`, for the distribution function of `f(X)`,
`X ~ μ` (`sublevelProb μ f t`).

## Main results

* `cdf_le_sublevelProb_convex`: the inequality behind everything below. If `f` is convex, then
  `Φ(a) ≤ G(s)` and `Φ(b) ≤ G(t)` imply `Φ(θa + (1 − θ)b) ≤ G(θs + (1 − θ)t)` for `0 < θ < 1`.
  By Proposition A.2.7 applied to the sublevel sets `{f ≤ s}` and `{f ≤ t}`.
* `concaveOn_stdGaussianQuantile_sublevelProb`: **Corollary A.2.9, first assertion**: the
  function `h = Φ⁻¹ ∘ G` is concave on the interval where `0 < G < 1`, the set where `h` is
  finite. (With `Φ⁻¹(0) = −∞` and `Φ⁻¹(1) = ∞` the book's statement on all of `ℝ` is the
  `Φ`-form `cdf_le_sublevelProb_convex`.)
* `sublevelProb_lt_one`, `sublevelProb_lt_sublevelProb`: **Corollary A.2.9, second assertion,
  strict increase**: unless `f(X)` is almost surely constant, `G < 1` everywhere and `G` is
  strictly increasing on the support of `f(X)`: `G(s) < G(t)` whenever `s < t` and `G(t) > 0`.
  (So the support is `[m, ∞)` or `ℝ`, `m = inf{t : G(t) > 0}`; this is not stated separately.)
* `measure_eq_eq_zero_of_lt`, `eq_of_measure_eq_pos`: **Corollary A.2.9, second assertion, at
  most one jump**: `μ{f = t} = 0` as soon as `G(s) > 0` for some `s < t`, so `G` jumps at most
  once, at the left endpoint of the support. No non-degeneracy is needed for this part.
* `median_le_integral`: **Corollary A.2.9, last assertion**: for a real convex `g` with `g(X)`
  integrable, every median `m` of `g(X)` satisfies `m ≤ E g(X)`.
* `measure_norm_eq_eq_zero_and_strictMonoOn`: **Corollary A.2.10** with the book's hypotheses
  (support of `μ` containing `0`, `μ ≠ δ₀`): the distribution function of `‖X‖` is
  continuous on `ℝ` and strictly increasing on `ℝ₊`, by the book's route through
  Corollary A.2.9.

## Deviations from the book

* **Convexity of an extended-real function.** For `f : E → [-∞, ∞]` convexity is taken in
  epigraph form (`EpiConvex`): `f(x) ≤ s` and `f(y) ≤ t` imply
  `f(θx + (1 − θ)y) ≤ θs + (1 − θ)t` for real `s, t` and `0 < θ < 1`. For `f` with values in
  `[-∞, ∞)`, the book's class, this is convexity; real convex functions qualify
  (`ConvexOn.epiConvex`). Where the book uses that `f(X)` is a finite random variable the
  hypothesis is `f(X) < ∞` almost surely.
* **Degeneracy.** "`f(X)` degenerate" is read as `f(X) = c` almost surely for some
  `c ∈ [-∞, ∞]`.
* **Median and mean.** The last assertion is stated for real `g` with `g(X)` integrable (the
  book: "if the latter exists"). A median is any `m` with `P(g(X) < m) ≤ 1/2 ≤ P(g(X) ≤ m)`. The
  proof follows the book: `h(λ) ≤ b(λ − m)` for a supergradient `b` of `h` at `m`, so `g(X)` is
  stochastically larger than `N(m, b⁻²)`; the comparison of means is done by the layer-cake
  formula for the positive and negative parts of `g(X) − m`.
* **`Φ⁻¹`-form.** Concavity is stated on the set where `0 < G < 1`; the inequality
  `cdf_le_sublevelProb_convex` is the form with the conventions `Φ⁻¹(0) = −∞`, `Φ⁻¹(1) = ∞`.

Non-vacuity on `E = ℝ`, `μ = N(0, 1)`: `sublevelProb_lt_sublevelProb_gaussianReal`,
`median_le_integral_gaussianReal`, `measure_norm_eq_eq_zero_and_strictMonoOn_gaussianReal`.
-/

namespace EmpiricalProcess
namespace GaussianConvexLevel

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-! ### The normal quantile -/

/-- For every `p > 0` some `a` has `Φ(a) ≤ p`. -/
private lemma exists_stdGaussianCdf_le {p : ℝ} (hp : 0 < p) : ∃ a : ℝ, Φ a ≤ p := by
  have h0 : 0 < min p (1 / 2) := lt_min hp (by norm_num)
  have h1 : min p (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨GaussianIsoperimetry.stdGaussianQuantile (min p (1 / 2)), by
    rw [GaussianIsoperimetry.cdf_stdGaussianQuantile h0 h1]; exact min_le_left _ _⟩

/-- `Φ(z) ≤ u` implies `z ≤ Φ⁻¹(u)` for `u ∈ (0, 1)`. -/
lemma le_stdGaussianQuantile_of_cdf_le {u z : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (h : Φ z ≤ u) :
    z ≤ GaussianIsoperimetry.stdGaussianQuantile u := by
  by_contra hlt
  push Not at hlt
  exact (not_lt.2 h) ((GaussianIsoperimetry.stdGaussianQuantile_lt_iff hu0 hu1 z).1 hlt)

/-! ### Convexity in epigraph form -/

section Convexity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convexity of an extended-real function `f : E → [-∞, ∞]` in epigraph form: `f(x) ≤ s` and
`f(y) ≤ t` imply `f(θx + (1 − θ)y) ≤ θs + (1 − θ)t` for real `s, t` and `0 < θ < 1`. For `f` with
values in `[-∞, ∞)` this is convexity of `f` (convexity of its epigraph in `E × ℝ`). -/
def EpiConvex (f : E → EReal) : Prop :=
  ∀ ⦃x y : E⦄ ⦃s t θ : ℝ⦄, 0 < θ → θ < 1 → f x ≤ s → f y ≤ t →
    f (θ • x + (1 - θ) • y) ≤ ((θ * s + (1 - θ) * t : ℝ) : EReal)

/-- A real convex function is convex in epigraph form. -/
theorem _root_.ConvexOn.epiConvex {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    EpiConvex (fun x => (g x : EReal)) := by
  intro x y s t θ h0 h1 hx hy
  rw [EReal.coe_le_coe_iff] at hx hy ⊢
  have h := hg.2 (mem_univ x) (mem_univ y) h0.le (by linarith : (0 : ℝ) ≤ 1 - θ)
    (by ring)
  simp only [smul_eq_mul] at h
  calc g (θ • x + (1 - θ) • y) ≤ θ * g x + (1 - θ) * g y := h
    _ ≤ θ * s + (1 - θ) * t := by
        have : 0 ≤ 1 - θ := by linarith
        gcongr

end Convexity

/-! ### The distribution function of `f(X)` -/

section Sublevel

variable {E : Type*} [MeasurableSpace E]

/-- The distribution function `G(t) = μ{f ≤ t}` of `f` under `μ`, for `f : E → [-∞, ∞]` and
real `t`. -/
noncomputable def sublevelProb (μ : Measure E) (f : E → EReal) (t : ℝ) : ℝ :=
  μ.real {x | f x ≤ (t : EReal)}

variable {μ : Measure E} [IsProbabilityMeasure μ] {f : E → EReal}

lemma measurableSet_sublevel (hf : Measurable f) (t : ℝ) :
    MeasurableSet {x | f x ≤ (t : EReal)} :=
  hf measurableSet_Iic

lemma monotone_sublevelProb : Monotone (sublevelProb μ f) := fun s t hst =>
  measureReal_mono fun x (hx : f x ≤ (s : EReal)) =>
    (show f x ≤ (t : EReal) from hx.trans (EReal.coe_le_coe_iff.2 hst))

omit [IsProbabilityMeasure μ] in
lemma sublevelProb_nonneg (t : ℝ) : 0 ≤ sublevelProb μ f t := measureReal_nonneg

lemma sublevelProb_le_one (t : ℝ) : sublevelProb μ f t ≤ 1 := by
  rw [sublevelProb, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `μ{f > t} = 1 − G(t)`. -/
lemma measureReal_lt_eq_one_sub (hf : Measurable f) (t : ℝ) :
    μ.real {x | (t : EReal) < f x} = 1 - sublevelProb μ f t := by
  have : {x | (t : EReal) < f x} = {x | f x ≤ (t : EReal)}ᶜ := by
    ext x; simp [not_le]
  rw [this, probReal_compl_eq_one_sub (measurableSet_sublevel hf t), sublevelProb]

/-- If `G(t) = 1` then `μ{f > t} = 0`. -/
lemma measure_lt_eq_zero_of_sublevelProb_eq_one (hf : Measurable f) {t : ℝ}
    (ht : sublevelProb μ f t = 1) : μ {x | (t : EReal) < f x} = 0 := by
  have h := measureReal_lt_eq_one_sub (μ := μ) hf t
  rw [ht, sub_self] at h
  exact (measureReal_eq_zero_iff).1 h

/-- If `G(t) = 0` then `μ{f ≤ t} = 0`. -/
lemma measure_le_eq_zero_of_sublevelProb_eq_zero {t : ℝ} (ht : sublevelProb μ f t = 0) :
    μ {x | f x ≤ (t : EReal)} = 0 :=
  (measureReal_eq_zero_iff).1 ht

/-- If `f < ∞` almost surely, then `G(n) > p` for some `n` whenever `p < 1`. -/
lemma exists_sublevelProb_gt (hf : Measurable f) (htop : ∀ᵐ x ∂μ, f x ≠ ⊤) {p : ℝ}
    (hp : p < 1) : ∃ n : ℕ, p < sublevelProb μ f n := by
  set S : ℕ → Set E := fun n => {x | f x ≤ ((n : ℝ) : EReal)} with hSdef
  have hSmono : Monotone S := fun m n hmn x (hx : f x ≤ ((m : ℝ) : EReal)) =>
    (show f x ≤ ((n : ℝ) : EReal) from
      hx.trans (EReal.coe_le_coe_iff.2 (by exact_mod_cast hmn)))
  have hU : μ (⋃ n, S n) = 1 := by
    have hsub : {x | f x ≠ ⊤} ⊆ ⋃ n, S n := by
      intro x hx
      obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hx)
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, show f x ≤ ((n : ℝ) : EReal) from
        hr.le.trans (EReal.coe_le_coe_iff.2 hn)⟩
    have h1 : μ {x | f x ≠ ⊤} = 1 := by
      have hm : MeasurableSet {x | f x ≠ ⊤} := (hf (measurableSet_singleton ⊤)).compl
      rw [← prob_compl_eq_zero_iff hm]
      have : ({x | f x ≠ ⊤}ᶜ : Set E) = {x | ¬ f x ≠ ⊤} := by ext; simp
      rw [this, ← ae_iff]
      exact htop
    exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hSmono
  rw [hU] at hlim
  have hp' : ENNReal.ofReal (max p 0) < 1 :=
    (ENNReal.ofReal_lt_one).2 (max_lt hp zero_lt_one)
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hp')).exists
  refine ⟨n, (le_max_left p 0).trans_lt ?_⟩
  rw [sublevelProb, measureReal_def]
  exact (ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _) (measure_ne_top _ _)).1 hn

/-- A distribution function with values in `{0, 1}` belongs to an almost surely constant
variable. -/
theorem exists_ae_eq_const_of_sublevelProb (hf : Measurable f)
    (h01 : ∀ u, sublevelProb μ f u = 0 ∨ sublevelProb μ f u = 1) :
    ∃ c : EReal, ∀ᵐ x ∂μ, f x = c := by
  set S : Set ℝ := {t | (sublevelProb μ f) t = 1}
  set c : EReal := sInf ((fun t : ℝ => (t : EReal)) '' S) with hcdef
  refine ⟨c, ?_⟩
  have hup : ∀ᵐ x ∂μ, f x ≤ c := by
    rw [ae_iff]
    have hsub : {x | ¬ f x ≤ c} ⊆
        ⋃ q : ℚ, {x | (sublevelProb μ f) q = 1 ∧ ((q : ℝ) : EReal) < f x} := by
      intro x hx
      rw [mem_ofPred_eq, not_le] at hx
      obtain ⟨q, hcq, hqf⟩ := EReal.lt_iff_exists_rat_btwn.1 hx
      obtain ⟨_, ⟨t, htS, rfl⟩, htq⟩ := sInf_lt_iff.1 hcq
      have hq : (sublevelProb μ f) q = 1 := le_antisymm (sublevelProb_le_one _)
        (htS ▸ monotone_sublevelProb (EReal.coe_le_coe_iff.1 htq.le))
      exact mem_iUnion.2 ⟨q, hq, hqf⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
    by_cases hq : (sublevelProb μ f) q = 1
    · exact measure_mono_null (fun x hx => hx.2)
        (measure_lt_eq_zero_of_sublevelProb_eq_one hf hq)
    · have : {x | (sublevelProb μ f) q = 1 ∧ ((q : ℝ) : EReal) < f x} = ∅ := by
        ext x; simp [hq]
      rw [this, measure_empty]
  have hlow : ∀ᵐ x ∂μ, c ≤ f x := by
    rw [ae_iff]
    have hsub : {x | ¬ c ≤ f x} ⊆
        ⋃ q : ℚ, {x | ((q : ℝ) : EReal) < c ∧ f x ≤ ((q : ℝ) : EReal)} := by
      intro x hx
      rw [mem_ofPred_eq, not_le] at hx
      obtain ⟨q, hfq, hqc⟩ := EReal.lt_iff_exists_rat_btwn.1 hx
      exact mem_iUnion.2 ⟨q, hqc, hfq.le⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
    by_cases hq : ((q : ℝ) : EReal) < c
    · have hG : (sublevelProb μ f) q = 0 := by
        rcases h01 q with h | h
        · exact h
        · exact absurd (sInf_le (mem_image_of_mem (fun t : ℝ => (t : EReal))
            (show (q : ℝ) ∈ S from h))) (not_le.2 hq)
      exact measure_mono_null (fun x hx => hx.2)
        (measure_le_eq_zero_of_sublevelProb_eq_zero hG)
    · have : {x | ((q : ℝ) : EReal) < c ∧ f x ≤ ((q : ℝ) : EReal)} = ∅ := by
        ext x; simp [hq]
      rw [this, measure_empty]
  filter_upwards [hup, hlow] with x h1 h2 using le_antisymm h1 h2

end Sublevel

/-! ### Corollary A.2.9 -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {f : E → EReal}

/-- **The Ehrhard step of Corollary A.2.9** (van der Vaart and Wellner (2023), proof of
Corollary A.2.9, p. 610). For a Gaussian measure `μ` on a separable real Banach space and a
measurable `f : E → [-∞, ∞]` convex in epigraph form, `Φ(a) ≤ G(s)` and `Φ(b) ≤ G(t)` imply
`Φ(θa + (1 − θ)b) ≤ G(θs + (1 − θ)t)` for `0 < θ < 1`, where `G(t) = μ{f ≤ t}`. This is the
concavity of `Φ⁻¹ ∘ G` with the conventions `Φ⁻¹(0) = −∞`, `Φ⁻¹(1) = ∞`. -/
theorem cdf_le_sublevelProb_convex (hf : Measurable f) (hc : EpiConvex f) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) {s t a b : ℝ} (ha : Φ a ≤ sublevelProb μ f s) (hb : Φ b ≤ sublevelProb μ f t) :
    Φ (θ * a + (1 - θ) * b) ≤ sublevelProb μ f (θ * s + (1 - θ) * t) := by
  obtain ⟨K, -, hKsub, hKμ⟩ := GaussianBanach.exists_sigmaCompact_subset_add_of_isGaussian μ
    (measurableSet_sublevel hf s) (measurableSet_sublevel hf t) h0 h1 ha hb
  refine hKμ.trans (measureReal_mono (hKsub.trans ?_))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact hc h0 h1 hu hv

/-- **Corollary A.2.9, first assertion** (van der Vaart and Wellner (2023), p. 609): for a
Gaussian measure `μ` on a separable real Banach space and a measurable `f : E → [-∞, ∞]`, convex
in epigraph form, the function `h = Φ⁻¹ ∘ G`, `G(t) = μ{f ≤ t}`, is concave on the interval
`{t : 0 < G(t) < 1}` where it is finite. With the book's conventions `Φ⁻¹(0) = −∞` and
`Φ⁻¹(1) = ∞` the concavity on all of `ℝ` is `cdf_le_sublevelProb_convex`. -/
theorem concaveOn_stdGaussianQuantile_sublevelProb (hf : Measurable f) (hc : EpiConvex f) :
    ConcaveOn ℝ {t | 0 < sublevelProb μ f t ∧ sublevelProb μ f t < 1}
      (fun t => GaussianIsoperimetry.stdGaussianQuantile (sublevelProb μ f t)) := by
  have hmono : Monotone (sublevelProb μ f) := monotone_sublevelProb
  have hconv : Convex ℝ {t | 0 < (sublevelProb μ f) t ∧ (sublevelProb μ f) t < 1} :=
    Set.OrdConnected.convex ⟨fun x hx y hy z hz =>
      ⟨hx.1.trans_le (hmono hz.1), (hmono hz.2).trans_lt hy.2⟩⟩
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simp
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    subst this; simp
  have hb1 : b = 1 - a := by linarith
  have ha1 : a < 1 := by linarith
  have hz := hconv hx hy ha hb hab
  simp only [smul_eq_mul] at hz
  refine le_stdGaussianQuantile_of_cdf_le hz.1 hz.2 ?_
  rw [hb1] at hz ⊢
  exact cdf_le_sublevelProb_convex hf hc ha' ha1
    (GaussianIsoperimetry.cdf_stdGaussianQuantile hx.1 hx.2).le
    (GaussianIsoperimetry.cdf_stdGaussianQuantile hy.1 hy.2).le

/-- If `G(s) > 0` and `G(t) = 1` for some `t > s`, then `G(s) = 1` (proof of Corollary A.2.9,
p. 610, first paragraph). -/
theorem sublevelProb_eq_one_of_lt (hf : Measurable f) (hc : EpiConvex f) {s t : ℝ}
    (hst : s < t) (hs : 0 < sublevelProb μ f s) (ht : sublevelProb μ f t = 1) :
    sublevelProb μ f s = 1 := by
  by_cases hs1 : (sublevelProb μ f) s = 1
  · exact hs1
  have hs1' : (sublevelProb μ f) s < 1 := lt_of_le_of_ne (sublevelProb_le_one s) hs1
  set a := GaussianIsoperimetry.stdGaussianQuantile ((sublevelProb μ f) s)
  have hΦa : Φ a = (sublevelProb μ f) s := GaussianIsoperimetry.cdf_stdGaussianQuantile hs hs1'
  -- `G = 1` on `(s, t)`
  have hmid : ∀ u, s < u → u < t → (sublevelProb μ f) u = 1 := by
    intro u hsu hut
    by_contra hne
    have hu1 : (sublevelProb μ f) u < 1 := lt_of_le_of_ne (sublevelProb_le_one u) hne
    set θ := (t - u) / (t - s) with hθ
    have hts : 0 < t - s := by linarith
    have hθ0 : 0 < θ := div_pos (by linarith) hts
    have hθ1 : θ < 1 := (div_lt_one hts).2 (by linarith)
    have hθu : θ * s + (1 - θ) * t = u := by
      rw [hθ]; field_simp; ring
    set p := ((sublevelProb μ f) u + 1) / 2 with hpdef
    have hp0 : 0 < p := by have := sublevelProb_nonneg (μ := μ) (f := f) u; positivity
    have hp1 : p < 1 := by rw [hpdef]; linarith
    set y := GaussianIsoperimetry.stdGaussianQuantile p
    have hΦy : Φ y = p := GaussianIsoperimetry.cdf_stdGaussianQuantile hp0 hp1
    set b := (y - θ * a) / (1 - θ) with hbdef
    have hb : Φ b ≤ (sublevelProb μ f) t := by rw [ht]; exact cdf_le_one _ _
    have h := cdf_le_sublevelProb_convex hf hc hθ0 hθ1 hΦa.le hb
    have hyb : θ * a + (1 - θ) * b = y := by
      have : 1 - θ ≠ 0 := by linarith
      rw [hbdef]; field_simp; ring
    rw [hyb, hθu, hΦy] at h
    linarith
  -- `μ{f > s} = 0`
  have hnull : μ {x | (s : EReal) < f x} = 0 := by
    have hsub : {x | (s : EReal) < f x} ⊆
        ⋃ n : ℕ, {x | ((s + (t - s) / ((n : ℝ) + 2) : ℝ) : EReal) < f x} := by
      intro x hx
      obtain ⟨r, hsr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hx
      have hsr' : s < r := EReal.coe_lt_coe_iff.1 hsr
      obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / (r - s))
      refine mem_iUnion.2 ⟨n, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) hr⟩
      have hrs : 0 < r - s := by linarith
      have hn2 : (t - s) / (r - s) < (n : ℝ) + 2 := by linarith
      have : (t - s) / ((n : ℝ) + 2) < r - s := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hrs] at hn2
        linarith
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    refine measure_lt_eq_zero_of_sublevelProb_eq_one hf (hmid _ ?_ ?_)
    · have : 0 < (t - s) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith
    · have : (t - s) / ((n : ℝ) + 2) < t - s := by
        rw [div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith
  have h := measureReal_lt_eq_one_sub (μ := μ) hf s
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at h
  linarith

/-- If `G(t) = 1` for some `t`, then `G` takes only the values `0` and `1`. -/
theorem sublevelProb_eq_zero_or_eq_one (hf : Measurable f) (hc : EpiConvex f) {t : ℝ}
    (ht : sublevelProb μ f t = 1) (u : ℝ) : sublevelProb μ f u = 0 ∨ sublevelProb μ f u = 1 := by
  rcases (sublevelProb_nonneg (μ := μ) (f := f) u).eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  rcases lt_or_ge u t with hut | htu
  · exact sublevelProb_eq_one_of_lt hf hc hut h ht
  · exact le_antisymm (sublevelProb_le_one u) (ht ▸ monotone_sublevelProb htu)

/-- **Corollary A.2.9, non-degenerate case: `G < 1`** (van der Vaart and Wellner (2023),
p. 609). Unless `f(X)` is almost surely constant, `μ{f ≤ t} < 1` for every real `t`. -/
theorem sublevelProb_lt_one (hf : Measurable f) (hc : EpiConvex f)
    (hnd : ∀ c : EReal, ¬ ∀ᵐ x ∂μ, f x = c) (t : ℝ) : sublevelProb μ f t < 1 := by
  refine lt_of_le_of_ne (sublevelProb_le_one t) fun ht => ?_
  obtain ⟨c, hc'⟩ := exists_ae_eq_const_of_sublevelProb hf (sublevelProb_eq_zero_or_eq_one hf hc ht)
  exact hnd c hc'

/-- **Corollary A.2.9, second assertion, strict increase** (van der Vaart and Wellner (2023),
p. 609). Let `μ` be a Gaussian measure on a separable real Banach space and `f : E → [-∞, ∞]`
measurable and convex in epigraph form, with `f < ∞` `μ`-almost surely. Unless `f(X)` is almost
surely constant, its distribution function `G` is strictly increasing on the support of `f(X)`:
`G(s) < G(t)` whenever `s < t` and `G(t) > 0`. Non-vacuity:
`sublevelProb_lt_sublevelProb_gaussianReal`. -/
theorem sublevelProb_lt_sublevelProb (hf : Measurable f) (hc : EpiConvex f)
    (htop : ∀ᵐ x ∂μ, f x ≠ ⊤) (hnd : ∀ c : EReal, ¬ ∀ᵐ x ∂μ, f x = c) {s t : ℝ} (hst : s < t)
    (ht : 0 < sublevelProb μ f t) : sublevelProb μ f s < sublevelProb μ f t := by
  rcases (sublevelProb_nonneg (μ := μ) (f := f) s).eq_or_lt with hs | hs
  · rw [← hs]; exact ht
  refine lt_of_le_of_ne (monotone_sublevelProb hst.le) fun heq => ?_
  have hs1 : (sublevelProb μ f) s < 1 := sublevelProb_lt_one hf hc hnd s
  set a := GaussianIsoperimetry.stdGaussianQuantile ((sublevelProb μ f) s)
  have hΦa : Φ a = (sublevelProb μ f) s := GaussianIsoperimetry.cdf_stdGaussianQuantile hs hs1
  -- `G(u) ≤ G(s)` for all `u > t`
  have hflat : ∀ u, t < u → (sublevelProb μ f) u ≤ (sublevelProb μ f) s := by
    intro u htu
    have hu0 : 0 < (sublevelProb μ f) u := hs.trans_le (monotone_sublevelProb (hst.trans htu).le)
    have hu1 : (sublevelProb μ f) u < 1 := sublevelProb_lt_one hf hc hnd u
    set b := GaussianIsoperimetry.stdGaussianQuantile ((sublevelProb μ f) u)
    have hΦb : Φ b = (sublevelProb μ f) u := GaussianIsoperimetry.cdf_stdGaussianQuantile hu0 hu1
    set θ := (u - t) / (u - s) with hθ
    have hus : 0 < u - s := by linarith
    have hθ0 : 0 < θ := div_pos (by linarith) hus
    have hθ1 : θ < 1 := (div_lt_one hus).2 (by linarith)
    have hθt : θ * s + (1 - θ) * u = t := by
      rw [hθ]; field_simp; ring
    have h := cdf_le_sublevelProb_convex hf hc hθ0 hθ1 hΦa.le hΦb.le
    rw [hθt, ← heq, ← hΦa] at h
    have h' : θ * a + (1 - θ) * b ≤ a :=
      GaussianIsoperimetry.strictMono_cdf_stdGaussian.le_iff_le.1 h
    have hba : b ≤ a := by nlinarith
    rw [← hΦb, ← hΦa]
    exact GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone hba
  obtain ⟨n, hn⟩ := exists_sublevelProb_gt hf htop hs1
  obtain ⟨k, hk⟩ := exists_nat_gt (max t n)
  have h1 := hflat k ((le_max_left _ _).trans_lt hk)
  have h2 : (sublevelProb μ f) n ≤ (sublevelProb μ f) k :=
    monotone_sublevelProb ((le_max_right _ _).trans hk.le)
  linarith

/-- **Corollary A.2.9, second assertion, at most one jump** (van der Vaart and Wellner (2023),
p. 609). For a Gaussian measure `μ` on a separable real Banach space and `f : E → [-∞, ∞]`
measurable and convex in epigraph form, `μ{f = t} = 0` whenever `G(s) > 0` for some `s < t`:
the distribution function of `f(X)` can jump only at the left endpoint of the support. No
non-degeneracy or finiteness hypothesis is needed. -/
theorem measure_eq_eq_zero_of_lt (hf : Measurable f) (hc : EpiConvex f) {s t : ℝ} (hst : s < t)
    (hs : 0 < sublevelProb μ f s) : μ {x | f x = (t : EReal)} = 0 := by
  set q := μ.real {x | f x < (t : EReal)} with hqdef
  have hlt_meas : MeasurableSet {x | f x < (t : EReal)} := hf measurableSet_Iio
  have heq_meas : MeasurableSet {x | f x = (t : EReal)} := hf (measurableSet_singleton _)
  have hsplit : {x | f x ≤ (t : EReal)} = {x | f x < (t : EReal)} ∪ {x | f x = (t : EReal)} := by
    ext x; simp only [mem_ofPred_eq, mem_union]; exact le_iff_lt_or_eq
  have hdisj : Disjoint {x | f x < (t : EReal)} {x | f x = (t : EReal)} := by
    rw [Set.disjoint_left]; intro x hx hx'; exact (ne_of_lt hx) hx'
  have hGt : (sublevelProb μ f) t = q + μ.real {x | f x = (t : EReal)} := by
    rw [sublevelProb, hsplit, measureReal_union hdisj heq_meas]
  suffices hle : (sublevelProb μ f) t ≤ q by
    have h0 : μ.real {x | f x = (t : EReal)} = 0 :=
      le_antisymm (by linarith) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  by_contra hcon
  push Not at hcon
  have hq0 : 0 ≤ q := measureReal_nonneg
  set p := (q + (sublevelProb μ f) t) / 2 with hpdef
  have hp0 : 0 < p := by rw [hpdef]; linarith
  have hp1 : p < 1 := by have := sublevelProb_le_one (μ := μ) (f := f) t; rw [hpdef]; linarith
  set a := GaussianIsoperimetry.stdGaussianQuantile p
  have hΦa : Φ a = p := GaussianIsoperimetry.cdf_stdGaussianQuantile hp0 hp1
  have ha : Φ a ≤ (sublevelProb μ f) t := by rw [hΦa, hpdef]; linarith
  obtain ⟨b, hb⟩ := exists_stdGaussianCdf_le hs
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 → Φ (θ * a + (1 - θ) * b) ≤ q := by
    intro θ h0 h1
    refine (cdf_le_sublevelProb_convex hf hc h0 h1 ha hb).trans (measureReal_mono ?_)
    intro x (hx : f x ≤ ((θ * t + (1 - θ) * s : ℝ) : EReal))
    show f x < (t : EReal)
    refine hx.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    nlinarith
  have hcont : Continuous fun θ : ℝ => Φ (θ * a + (1 - θ) * b) :=
    GaussianIsoperimetry.continuous_cdf_stdGaussian.comp (by fun_prop)
  have hlim : Tendsto (fun θ : ℝ => Φ (θ * a + (1 - θ) * b)) (𝓝[<] 1) (𝓝 (Φ a)) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ θ in 𝓝[<] (1 : ℝ), Φ (θ * a + (1 - θ) * b) ≤ q := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    exact key θ hθ.1 hθ.2
  have hle := le_of_tendsto hlim hev
  rw [hΦa, hpdef] at hle
  linarith

/-- **Corollary A.2.9: at most a single jump** (van der Vaart and Wellner (2023), p. 609): the
law of `f(X)` has at most one atom in `ℝ`. -/
theorem eq_of_measure_eq_pos (hf : Measurable f) (hc : EpiConvex f) {t₁ t₂ : ℝ}
    (h₁ : 0 < μ {x | f x = (t₁ : EReal)}) (h₂ : 0 < μ {x | f x = (t₂ : EReal)}) : t₁ = t₂ := by
  have hpos : ∀ {s t : ℝ}, s < t → 0 < μ {x | f x = (s : EReal)} →
      μ {x | f x = (t : EReal)} = 0 := by
    intro s t hst hs
    refine measure_eq_eq_zero_of_lt hf hc hst ?_
    refine ENNReal.toReal_pos (ne_of_gt (hs.trans_le (measure_mono fun x hx => ?_)))
      (measure_ne_top _ _)
    exact (show f x = (s : EReal) from hx).le
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd (hpos h h₁) h₂.ne'
  · exact h
  · exact absurd (hpos h h₂) h₁.ne'

/-! ### Real-valued convex functions: median and mean -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [BorelSpace E] [IsGaussian μ] in
/-- Layer-cake formula `∫ (φ)₊ dμ = ∫₀^∞ μ{φ > t} dt` for a measurable real `φ`. -/
lemma lintegral_ofReal_eq_lintegral_meas_lt {φ : E → ℝ} (hφ : Measurable φ) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ∫⁻ t in Ioi 0, μ {x | t < φ x} := by
  have h := lintegral_eq_lintegral_meas_lt μ (f := fun x => max (φ x) 0)
    (ae_of_all _ fun x => le_max_right _ _) (hφ.max measurable_const).aemeasurable
  have hl : ∀ x, ENNReal.ofReal (max (φ x) 0) = ENNReal.ofReal (φ x) := fun x => by
    rcases le_total (φ x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  simp only [hl] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq, lt_max_iff]
  exact ⟨fun h => h.resolve_right (not_lt.2 (le_of_lt ht)), Or.inl⟩

/-- **Corollary A.2.9, last assertion: the median is at most the mean** (van der Vaart and
Wellner (2023), p. 609). Let `μ` be a Gaussian measure on a separable real Banach space and
`g : E → ℝ` measurable and convex with `g(X)` integrable, `X ~ μ`. Every median `m` of `g(X)`,
`P(g(X) < m) ≤ 1/2 ≤ P(g(X) ≤ m)`, satisfies `m ≤ E g(X)`. The book states it whenever the mean
exists; here `g` is real and `g(X)` integrable. Non-vacuity: `median_le_integral_gaussianReal`. -/
theorem median_le_integral {g : E → ℝ} (hg : Measurable g) (hconv : ConvexOn ℝ univ g)
    (hint : Integrable g μ) {m : ℝ} (hm1 : μ.real {x | g x < m} ≤ 1 / 2)
    (hm2 : 1 / 2 ≤ μ.real {x | g x ≤ m}) : m ≤ ∫ x, g x ∂μ := by
  set f : E → EReal := fun x => (g x : EReal) with hfdef
  have hf : Measurable f := measurable_coe_real_ereal.comp hg
  have hc : EpiConvex f := hconv.epiConvex
  have hG : ∀ t, sublevelProb μ f t = μ.real {x | g x ≤ t} := fun t => by
    simp only [hfdef, sublevelProb, EReal.coe_le_coe_iff]
  by_cases h0 : μ {x | g x < m} = 0
  · have hae : ∀ᵐ x ∂μ, m ≤ g x := by
      rw [ae_iff]; simpa only [not_le] using h0
    have := integral_mono_ae (integrable_const m) hint hae
    simpa using this
  -- some `s < m` with `G(s) > 0`
  obtain ⟨s, hsm, hs⟩ : ∃ s, s < m ∧ 0 < sublevelProb μ f s := by
    by_contra hcon
    push Not at hcon
    apply h0
    have hsub : {x | g x < m} ⊆ ⋃ n : ℕ, {x | g x ≤ m - 1 / ((n : ℝ) + 1)} := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show g x < m from hx))
      exact mem_iUnion.2 ⟨n, show g x ≤ m - 1 / ((n : ℝ) + 1) by linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h := hcon (m - 1 / ((n : ℝ) + 1)) (by linarith)
    rw [hG] at h
    exact (measureReal_eq_zero_iff).1 (le_antisymm h measureReal_nonneg)
  -- `G(m) = 1/2`
  have hatom : μ {x | g x = m} = 0 := by
    have h := measure_eq_eq_zero_of_lt hf hc hsm hs
    simpa only [hfdef, EReal.coe_eq_coe_iff] using h
  have hGm : sublevelProb μ f m = 1 / 2 := by
    have hsplit : {x | g x ≤ m} = {x | g x < m} ∪ {x | g x = m} := by
      ext x; simp only [mem_ofPred_eq, mem_union]; exact le_iff_lt_or_eq
    have hdisj : Disjoint {x | g x < m} {x | g x = m} := by
      rw [Set.disjoint_left]; intro x hx hx'; exact (ne_of_lt hx) hx'
    have hmeas : MeasurableSet {x | g x = m} := measurableSet_eq_fun hg measurable_const
    have hval : μ.real {x | g x ≤ m} = μ.real {x | g x < m} := by
      rw [hsplit, measureReal_union hdisj hmeas, measureReal_def μ {x | g x = m}, hatom,
        ENNReal.toReal_zero, add_zero]
    rw [hG]
    linarith
  have hGpos : ∀ u, 0 < sublevelProb μ f u → sublevelProb μ f u < 1 := by
    intro u hu
    rcases le_or_gt u m with hum | hmu
    · have := monotone_sublevelProb (μ := μ) (f := f) hum
      linarith
    · refine lt_of_le_of_ne (sublevelProb_le_one u) fun h1 => ?_
      have := sublevelProb_eq_one_of_lt hf hc hmu (by linarith) h1
      linarith
  set h : ℝ → ℝ := fun u => GaussianIsoperimetry.stdGaussianQuantile (sublevelProb μ f u)
    with hhdef
  have hΦh : ∀ u, 0 < sublevelProb μ f u → Φ (h u) = sublevelProb μ f u := fun u hu =>
    GaussianIsoperimetry.cdf_stdGaussianQuantile hu (hGpos u hu)
  -- three-slope inequality at `m`
  have key : ∀ l u, l < m → m < u → 0 < sublevelProb μ f l →
      (u - m) * h l + (m - l) * h u ≤ 0 := by
    intro l u hlm hmu hl
    have hu : 0 < sublevelProb μ f u := hs.trans_le (monotone_sublevelProb (hsm.trans hmu).le)
    set θ := (u - m) / (u - l) with hθ
    have hul : 0 < u - l := by linarith
    have hθ0 : 0 < θ := div_pos (by linarith) hul
    have hθ1 : θ < 1 := (div_lt_one hul).2 (by linarith)
    have hθm : θ * l + (1 - θ) * u = m := by
      rw [hθ]; field_simp; ring
    have hc' := cdf_le_sublevelProb_convex hf hc hθ0 hθ1 (hΦh l hl).le (hΦh u hu).le
    rw [hθm, hGm, ← inv_eq_one_div, ← GaussianIsoperimetry.cdf_stdGaussian_zero] at hc'
    have hle : θ * h l + (1 - θ) * h u ≤ 0 :=
      GaussianIsoperimetry.strictMono_cdf_stdGaussian.le_iff_le.1 hc'
    have he : (u - m) * h l + (m - l) * h u = (u - l) * (θ * h l + (1 - θ) * h u) := by
      rw [hθ]; field_simp; ring
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hul.le hle
  -- a supergradient `b` of `h` at `m`
  set b := sSup ((fun u => h u / (u - m)) '' Ioi m) with hbdef
  have hbdd : BddAbove ((fun u => h u / (u - m)) '' Ioi m) := by
    refine ⟨-h s / (m - s), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu' : 0 < u - m := sub_pos.2 hu
    have hms : 0 < m - s := sub_pos.2 hsm
    rw [div_le_div_iff₀ hu' hms]
    have := key s u hsm hu hs
    linarith
  have hne : ((fun u => h u / (u - m)) '' Ioi m).Nonempty :=
    ⟨_, mem_image_of_mem _ (show m + 1 ∈ Ioi m by simp)⟩
  have hdom : ∀ l, sublevelProb μ f l ≤ Φ (b * (l - m)) := by
    intro l
    rcases (sublevelProb_nonneg (μ := μ) (f := f) l).eq_or_lt with hl0 | hl0
    · rw [← hl0]; exact cdf_nonneg _ _
    rw [← hΦh l hl0]
    refine GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone ?_
    rcases lt_trichotomy l m with hlm | rfl | hml
    · have hml' : 0 < m - l := sub_pos.2 hlm
      have hb : b ≤ -h l / (m - l) := by
        refine csSup_le hne ?_
        rintro _ ⟨u, hu, rfl⟩
        have hu' : 0 < u - l := by have : l < u := hlm.trans hu; linarith
        have hu'' : 0 < u - m := sub_pos.2 hu
        rw [div_le_div_iff₀ hu'' hml']
        have := key l u hlm hu hl0
        linarith
      rw [le_div_iff₀ hml'] at hb
      linarith
    · have : h l = 0 := by
        rw [hhdef]; simp only
        rw [hGm, ← inv_eq_one_div, ← GaussianIsoperimetry.cdf_stdGaussian_zero,
          GaussianIsoperimetry.stdGaussianQuantile_cdf]
      rw [this, sub_self, mul_zero]
    · have hu' : 0 < l - m := sub_pos.2 hml
      have := le_csSup hbdd (mem_image_of_mem (fun u => h u / (u - m)) (show l ∈ Ioi m from hml))
      rw [div_le_iff₀ hu'] at this
      exact this
  -- comparison of the positive and negative parts by the layer-cake formula
  have hgm : Measurable fun x => g x - m := hg.sub measurable_const
  have hmg : Measurable fun x => -(g x - m) := hgm.neg
  have hpos := lintegral_ofReal_eq_lintegral_meas_lt (μ := μ) hgm
  have hneg := lintegral_ofReal_eq_lintegral_meas_lt (μ := μ) hmg
  have hcmp : ∫⁻ x, ENNReal.ofReal (-(g x - m)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x - m) ∂μ := by
    rw [hpos, hneg]
    calc ∫⁻ t in Ioi 0, μ {x | t < -(g x - m)}
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Φ (-(b * t))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
          have hsub : {x | t < -(g x - m)} ⊆ {x | g x ≤ m - t} := by
            intro x hx
            have : t < -(g x - m) := hx
            show g x ≤ m - t
            linarith
          refine (measure_mono hsub).trans ?_
          rw [← ofReal_measureReal (μ := μ) (s := {x | g x ≤ m - t}), ← hG]
          refine ENNReal.ofReal_le_ofReal ((hdom (m - t)).trans_eq ?_)
          congr 1; ring
      _ ≤ ∫⁻ t in Ioi 0, μ {x | t < g x - m} := by
          refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
          have hset : {x | t < g x - m} = {x | g x ≤ m + t}ᶜ := by
            ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
            constructor <;> intro hx <;> linarith
          rw [hset, ← ofReal_measureReal (μ := μ),
            probReal_compl_eq_one_sub (measurableSet_le hg measurable_const), ← hG,
            GaussianIsoperimetry.cdf_stdGaussian_neg]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hdom (m + t)
          rw [show m + t - m = t by ring] at this
          linarith
  have htop : ∫⁻ x, ENNReal.ofReal (g x - m) ∂μ ≠ ⊤ :=
    ((hint.sub (integrable_const m)).lintegral_lt_top).ne
  have hint' : Integrable (fun x => g x - m) μ := hint.sub (integrable_const m)
  have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint'
  have h2 : 0 ≤ ∫ x, (g x - m) ∂μ := by
    rw [h1]
    exact sub_nonneg.2 (ENNReal.toReal_mono htop hcmp)
  rw [integral_sub hint (integrable_const m), integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  linarith

/-! ### Corollary A.2.10 -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [BorelSpace E] [IsGaussian μ] in
/-- A real variable without atoms is not almost surely constant, even in `[-∞, ∞]`. -/
lemma not_ae_eq_coe_of_measure_eq_zero [IsProbabilityMeasure μ] {g : E → ℝ}
    (hg : ∀ r : ℝ, μ {x | g x = r} = 0) (c : EReal) : ¬ ∀ᵐ x ∂μ, (g x : EReal) = c := by
  intro hc
  have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀⟩ := hc.exists
  have hae : ∀ᵐ x ∂μ, g x = g x₀ := by
    filter_upwards [hc] with x hx
    exact EReal.coe_eq_coe_iff.1 (hx.trans hx₀.symm)
  have hnull : μ {x | ¬ g x = g x₀} = 0 := ae_iff.1 hae
  have huniv : (univ : Set E) ⊆ {x | g x = g x₀} ∪ {x | ¬ g x = g x₀} := by
    intro x _
    by_cases hx : g x = g x₀
    · exact Or.inl hx
    · exact Or.inr hx
  have h1 : μ univ ≤ 0 := by
    calc μ univ ≤ μ ({x | g x = g x₀} ∪ {x | ¬ g x = g x₀}) := measure_mono huniv
      _ ≤ μ {x | g x = g x₀} + μ {x | ¬ g x = g x₀} := measure_union_le _ _
      _ = 0 := by rw [hg, hnull, add_zero]
  rw [measure_univ] at h1
  exact absurd h1 (by norm_num)

/-- **Corollary A.2.10** (van der Vaart and Wellner (2023), p. 610), with the book's
hypotheses and by the book's route through Corollary A.2.9. For a Gaussian measure `μ` (any mean)
on a separable real Banach space whose support contains `0` (`μ(B̄(0, r)) > 0` for every
`r > 0`) and with `μ ≠ δ₀`, the distribution function `t ↦ μ{‖x‖ ≤ t}` of the norm is
continuous on `ℝ` (no atoms: `μ{‖x‖ = c} = 0` for every real `c`) and strictly increasing on
`ℝ₊`. The book assumes non-degeneracy (`μ` not a point mass); under the support condition the
only point mass left is `δ₀`, so `μ ≠ δ₀` is equivalent. Non-vacuity:
`measure_norm_eq_eq_zero_and_strictMonoOn_gaussianReal`. -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn
    (hsupp : ∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall 0 r))
    (hne : μ ≠ Measure.dirac 0) :
    (∀ c : ℝ, μ {x | ‖x‖ = c} = 0) ∧
      StrictMonoOn (fun t => μ.real {x | ‖x‖ ≤ t}) (Ici 0) := by
  have hnd : ∀ y : E, μ ≠ Measure.dirac y := by
    intro y hy
    have hy0 : y = 0 := by
      refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun r hr => ?_)
        (norm_nonneg y))
      classical
      have h := hsupp r hr
      rw [hy, Measure.dirac_apply' _ measurableSet_closedBall, indicator_apply] at h
      split_ifs at h with hm
      · rw [mem_closedBall_zero_iff] at hm; linarith
      · simp at h
    exact hne (hy0 ▸ hy)
  set f : E → EReal := fun x => ((‖x‖ : ℝ) : EReal) with hfdef
  have hf : Measurable f := measurable_coe_real_ereal.comp measurable_norm
  have hc : EpiConvex f := (convexOn_norm convex_univ).epiConvex
  have hG : ∀ t, sublevelProb μ f t = μ.real {x | ‖x‖ ≤ t} := fun t => by
    simp only [hfdef, sublevelProb, EReal.coe_le_coe_iff]
  have hpos : ∀ t : ℝ, 0 < t → 0 < sublevelProb μ f t := by
    intro t ht
    rw [hG]
    have : {x : E | ‖x‖ ≤ t} = Metric.closedBall 0 t := by
      ext x; simp
    rw [this]
    exact ENNReal.toReal_pos (hsupp t ht).ne' (measure_ne_top _ _)
  have hcont : ∀ c : ℝ, μ {x | ‖x‖ = c} = 0 := by
    intro c
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · have : {x : E | ‖x‖ = c} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => absurd (norm_nonneg x) (by rw [h]; exact not_le.2 hc0)
      rw [this, measure_empty]
    · have : {x : E | ‖x‖ = 0} = {0} := by ext x; simp
      rw [this]
      have := IsGaussian.nullSingletonClass hnd
      exact measure_singleton 0
    · have h := measure_eq_eq_zero_of_lt hf hc (half_lt_self hc0) (hpos _ (half_pos hc0))
      simpa only [hfdef, EReal.coe_eq_coe_iff] using h
  refine ⟨hcont, ?_⟩
  intro s hs t ht hst
  have hnd' : ∀ c : EReal, ¬ ∀ᵐ x ∂μ, f x = c :=
    not_ae_eq_coe_of_measure_eq_zero (g := fun x => ‖x‖) hcont
  have h := sublevelProb_lt_sublevelProb hf hc (ae_of_all _ fun x => EReal.coe_ne_top _) hnd'
    hst (hpos t (lt_of_le_of_lt hs hst))
  simpa only [hG] using h

end Gaussian

/-! ### Non-vacuity on `ℝ` with `μ = N(0, 1)` -/

section Examples

/-- `N(0, 1)` has no atoms. -/
lemma gaussianReal_zero_one_eq_eq_zero (r : ℝ) : gaussianReal 0 1 {x : ℝ | x = r} = 0 := by
  have : {x : ℝ | x = r} = {r} := by ext; simp
  rw [this]
  exact GaussianIsoperimetry.gaussianReal_zero_one_singleton r

/-- `N(0, 1)` is not a point mass. -/
lemma gaussianReal_zero_one_ne_dirac (y : ℝ) : gaussianReal 0 1 ≠ Measure.dirac y := by
  intro h
  have h1 := congrArg (fun m : Measure ℝ => m {y}) h
  simp only [Measure.dirac_apply_of_mem (mem_singleton y),
    GaussianIsoperimetry.gaussianReal_zero_one_singleton] at h1
  exact zero_ne_one h1

/-- **Non-vacuity of Corollary A.2.9, strict increase.** On `ℝ` with `μ = N(0, 1)` and
`f(x) = x`, every hypothesis of `sublevelProb_lt_sublevelProb` holds and the conclusion is the
strict increase of `Φ` on `ℝ`. -/
theorem sublevelProb_lt_sublevelProb_gaussianReal {s t : ℝ} (hst : s < t) :
    (gaussianReal 0 1).real {x : ℝ | x ≤ s} < (gaussianReal 0 1).real {x : ℝ | x ≤ t} := by
  have hc : EpiConvex (fun x : ℝ => (x : EReal)) := (convexOn_id convex_univ).epiConvex
  have hnd := not_ae_eq_coe_of_measure_eq_zero (μ := gaussianReal 0 1) (g := fun x : ℝ => x)
    gaussianReal_zero_one_eq_eq_zero
  have hG : ∀ u, sublevelProb (gaussianReal 0 1) (fun x : ℝ => (x : EReal)) u =
      (gaussianReal 0 1).real {x : ℝ | x ≤ u} := fun u => by
    simp only [sublevelProb, EReal.coe_le_coe_iff]
  have ht : 0 < sublevelProb (gaussianReal 0 1) (fun x : ℝ => (x : EReal)) t := by
    rw [hG, show {x : ℝ | x ≤ t} = Iic t from rfl,
      ← GaussianIsoperimetry.cdf_stdGaussian_eq_real]
    exact GaussianIsoperimetry.cdf_stdGaussian_pos t
  have h := sublevelProb_lt_sublevelProb measurable_coe_real_ereal hc
    (ae_of_all _ fun x => EReal.coe_ne_top x) hnd hst ht
  simpa only [hG] using h

/-- **Non-vacuity of Corollary A.2.9, median and mean.** On `ℝ` with `μ = N(0, 1)` and the
convex function `g(x) = |x|`, the median `m = Φ⁻¹(3/4)` of `|Z|` satisfies the hypotheses of
`median_le_integral` (`P(|Z| < m) = P(|Z| ≤ m) = 1/2`), and the conclusion is
`Φ⁻¹(3/4) ≤ E|Z|`. -/
theorem median_le_integral_gaussianReal :
    GaussianIsoperimetry.stdGaussianQuantile (3 / 4) ≤ ∫ x, |x| ∂(gaussianReal 0 1) := by
  set m := GaussianIsoperimetry.stdGaussianQuantile (3 / 4) with hmdef
  have hΦm : Φ m = 3 / 4 := GaussianIsoperimetry.cdf_stdGaussianQuantile (by norm_num)
    (by norm_num)
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have := GaussianIsoperimetry.strictMono_cdf_stdGaussian.monotone h
    rw [hΦm, GaussianIsoperimetry.cdf_stdGaussian_zero] at this
    norm_num at this
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hIoc : (gaussianReal 0 1).real (Ioc (-m) m) = 1 / 2 := by
    rw [← GaussianIsoperimetry.cdf_stdGaussian_sub_eq (by linarith),
      GaussianIsoperimetry.cdf_stdGaussian_neg, hΦm]
    norm_num
  have hlt : (gaussianReal 0 1).real {x : ℝ | |x| < m} = 1 / 2 := by
    have : {x : ℝ | |x| < m} = Ioo (-m) m := by ext x; simp [abs_lt]
    rw [this, measureReal_congr Ioo_ae_eq_Ioc, hIoc]
  have hle : (gaussianReal 0 1).real {x : ℝ | |x| ≤ m} = 1 / 2 := by
    have : {x : ℝ | |x| ≤ m} = Icc (-m) m := by ext x; simp [abs_le]
    rw [this, measureReal_congr Ioc_ae_eq_Icc.symm, hIoc]
  have hconv : ConvexOn ℝ univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact median_le_integral continuous_abs.measurable hconv
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs hlt.le hle.ge

/-- **Non-vacuity of Corollary A.2.10.** On `ℝ` with `μ = N(0, 1)` the support contains `0` and
`μ ≠ δ₀`, so the distribution function of `|Z|` is continuous and strictly
increasing on `ℝ₊`. -/
theorem measure_norm_eq_eq_zero_and_strictMonoOn_gaussianReal :
    (∀ c : ℝ, gaussianReal 0 1 {x : ℝ | ‖x‖ = c} = 0) ∧
      StrictMonoOn (fun t => (gaussianReal 0 1).real {x : ℝ | ‖x‖ ≤ t}) (Ici 0) := by
  refine measure_norm_eq_eq_zero_and_strictMonoOn (fun r hr => ?_)
    (gaussianReal_zero_one_ne_dirac 0)
  have hsub : Ioc (-r) r ⊆ Metric.closedBall (0 : ℝ) r := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  have hpos : 0 < (gaussianReal 0 1).real (Ioc (-r) r) := by
    rw [← GaussianIsoperimetry.cdf_stdGaussian_sub_eq (by linarith)]
    linarith [GaussianIsoperimetry.cdf_stdGaussian_lt_cdf (show -r < r by linarith)]
  exact (ENNReal.toReal_pos_iff.1 hpos).1.trans_le (measure_mono hsub)

/-- `x ↦ |x|` is convex on `ℝ`. -/
private lemma convexOn_abs_real : ConvexOn ℝ univ (fun x : ℝ => |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [smul_eq_mul]
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `x ↦ max(x, 0)` is convex on `ℝ`. -/
private lemma convexOn_max_zero : ConvexOn ℝ univ (fun x : ℝ => max x 0) :=
  (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

private lemma measurable_max_zero_ereal : Measurable (fun x : ℝ => ((max x 0 : ℝ) : EReal)) :=
  measurable_coe_real_ereal.comp (measurable_id.max measurable_const)

/-- For `f(x) = max(x, 0)` under `N(0, 1)`, `G(t) = Φ(t)` for `t ≥ 0`. -/
private lemma sublevelProb_max_zero {t : ℝ} (ht : 0 ≤ t) :
    sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((max x 0 : ℝ) : EReal)) t = Φ t := by
  have : {x : ℝ | ((max x 0 : ℝ) : EReal) ≤ (t : EReal)} = Iic t := by
    ext x; simp [EReal.coe_le_coe_iff, ht]
  rw [sublevelProb, this, ← GaussianIsoperimetry.cdf_stdGaussian_eq_real]

/-- **Non-vacuity of `cdf_le_sublevelProb_convex`.** On `ℝ` with `μ = N(0, 1)` and the convex
function `f(x) = max(x, 0)`, the hypotheses hold with `θ = 1/2`, `s = a = 0`, `t = b = 2`, and the
conclusion `Φ(1) ≤ G(1) = Φ(1)` is attained with equality. -/
theorem cdf_le_sublevelProb_convex_max_zero :
    Φ 1 ≤ sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((max x 0 : ℝ) : EReal)) 1 := by
  have h := cdf_le_sublevelProb_convex (μ := gaussianReal 0 1) measurable_max_zero_ereal
    convexOn_max_zero.epiConvex (θ := 1 / 2) (by norm_num) (by norm_num) (s := 0) (t := 2)
    (a := 0) (b := 2) (sublevelProb_max_zero le_rfl).ge
    (sublevelProb_max_zero (by norm_num)).ge
  norm_num at h
  exact h

/-- **Non-vacuity of `concaveOn_stdGaussianQuantile_sublevelProb`.** On `ℝ` with `μ = N(0, 1)`
and the convex function `f(x) = |x|`, every hypothesis is discharged; here `0 < G < 1` on
`(0, ∞)`, where `Φ⁻¹ ∘ G` is concave. -/
theorem concaveOn_stdGaussianQuantile_sublevelProb_abs :
    ConcaveOn ℝ {t | 0 < sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((|x| : ℝ) : EReal)) t ∧
        sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((|x| : ℝ) : EReal)) t < 1}
      (fun t => GaussianIsoperimetry.stdGaussianQuantile
        (sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((|x| : ℝ) : EReal)) t)) :=
  concaveOn_stdGaussianQuantile_sublevelProb
    (measurable_coe_real_ereal.comp continuous_abs.measurable) convexOn_abs_real.epiConvex

/-- **Non-vacuity of `measure_eq_eq_zero_of_lt` and `eq_of_measure_eq_pos`.** On `ℝ` with
`μ = N(0, 1)` and `f(x) = max(x, 0)`, the law of `f(X)` has an atom at `0` (of mass `1/2`), it
has no atom at any `t > 0`, and `0` is its only atom. -/
theorem measure_max_zero_eq_gaussianReal :
    0 < gaussianReal 0 1 {x : ℝ | ((max x 0 : ℝ) : EReal) = ((0 : ℝ) : EReal)} ∧
      (∀ t : ℝ, 0 < t → gaussianReal 0 1 {x : ℝ | ((max x 0 : ℝ) : EReal) = (t : EReal)} = 0) ∧
      ∀ t : ℝ, 0 < gaussianReal 0 1 {x : ℝ | ((max x 0 : ℝ) : EReal) = (t : EReal)} → t = 0 := by
  have hc := convexOn_max_zero.epiConvex
  have hG0 : 0 < sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((max x 0 : ℝ) : EReal)) 0 := by
    rw [sublevelProb_max_zero le_rfl]; exact GaussianIsoperimetry.cdf_stdGaussian_pos 0
  have hatom : 0 < gaussianReal 0 1 {x : ℝ | ((max x 0 : ℝ) : EReal) = ((0 : ℝ) : EReal)} := by
    have : {x : ℝ | ((max x 0 : ℝ) : EReal) = ((0 : ℝ) : EReal)} = Iic 0 := by
      ext x; simp
    rw [this]
    have h : 0 < (gaussianReal 0 1).real (Iic 0) := by
      rw [← GaussianIsoperimetry.cdf_stdGaussian_eq_real]
      exact GaussianIsoperimetry.cdf_stdGaussian_pos 0
    exact (ENNReal.toReal_pos_iff.1 h).1
  refine ⟨hatom, fun t ht => measure_eq_eq_zero_of_lt measurable_max_zero_ereal hc ht hG0,
    fun t ht => (eq_of_measure_eq_pos measurable_max_zero_ereal hc ht hatom)⟩

/-- **Non-vacuity of `sublevelProb_lt_one`.** On `ℝ` with `μ = N(0, 1)` and `f(x) = max(x, 0)`
(not almost surely constant, although its law has an atom), `G(t) < 1` for every real `t`. -/
theorem sublevelProb_max_zero_lt_one (t : ℝ) :
    sublevelProb (gaussianReal 0 1) (fun x : ℝ => ((max x 0 : ℝ) : EReal)) t < 1 := by
  refine sublevelProb_lt_one measurable_max_zero_ereal convexOn_max_zero.epiConvex
    (fun c hc => ?_) t
  have h12 := sublevelProb_max_zero (le_refl (0 : ℝ))
  rw [GaussianIsoperimetry.cdf_stdGaussian_zero] at h12
  have heq : {x : ℝ | ((max x 0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)} =ᵐ[gaussianReal 0 1]
      {x : ℝ | c ≤ ((0 : ℝ) : EReal)} := by
    filter_upwards [hc] with x hx
    rw [hx]
  rw [sublevelProb, measureReal_congr heq] at h12
  by_cases hc0 : c ≤ ((0 : ℝ) : EReal)
  · have : {x : ℝ | c ≤ ((0 : ℝ) : EReal)} = univ := eq_univ_of_forall fun _ => hc0
    rw [this, probReal_univ] at h12
    norm_num at h12
  · have : {x : ℝ | c ≤ ((0 : ℝ) : EReal)} = ∅ := eq_empty_of_forall_notMem fun _ => hc0
    rw [this, measureReal_empty] at h12
    norm_num at h12

end Examples


end GaussianConvexLevel
end EmpiricalProcess
