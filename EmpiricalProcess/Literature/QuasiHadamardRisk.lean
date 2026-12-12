/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DistortionFunctional
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Quasi-Hadamard differentiability of concave distortion risk functionals

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15),
Theorem 2.7 (p. 29), for distortion risk measures with a continuous concave distortion `g` whose
derivative may be unbounded near `0` (so that `g` need not be Lipschitz, unlike in
`Statistics/DistortionFunctional.lean`). Definitions and encodings as in
`Statistics/DistortionFunctional.lean`: `distortionFunctional ν g b F = ∫ (g(F(x)) − b(x)) dν(x)`
on a measure space `α` with a topology, increments `weightedEmbed w h = w h` with
`h ∈ (α →ᵇ ℝ, ‖·‖_∞)`, and `distortionOfCDF g F` for `α = ℝ`, Lebesgue measure and
`b = 1_{[0,∞)}` (KSZ15, (3), p. 27).

## The source

KSZ15, Assumption 2.6 (p. 29): `g : [0, 1] → [0, 1]` is a continuous concave distortion
function (nondecreasing, `g(0) = 0`, `g(1) = 1`), `F₀` a distribution function, `ϕ ≥ 1` a weight
function (continuous, nondecreasing on `(−∞, 0]`, nonincreasing on `[0, ∞)`; p. 28; the source
prints the monotonicity this way, apparently a misprint: with `ϕ ≥ 1` such a weight is bounded,
while KSZ15, Remark 2.13 (iv), p. 31, needs `∫ 1/ϕ < ∞`; `Literature/WeightedEmpiricalDF.lean`
uses the reverse shape), and
(a) the set of `x ∈ (F₀^→(0), F₀^←(1))` at which `g` is not differentiable at `F₀(x)` is
Lebesgue-null; (b) `∫_{F₀^→(0)}^{F₀^←(1)} g(γ F₀(x))/(F₀(x) ϕ(x)) dx < ∞` for some
`γ ∈ (0, 1)` (Assumption 2.3 (b), p. 28). Theorem 2.7: `R_g` is quasi-Hadamard differentiable at
`F₀` tangentially to `C_{ϕ,F₀}⟨D_{ϕ,F₀}⟩` (increments `v` with `‖v ϕ‖_∞ < ∞` vanishing outside
`[F₀^→(0), F₀^←(1)]`; `C_{ϕ,F₀}`: discontinuities only at those of `F₀`) with derivative
`v ↦ ∫ g′(F₀(x)) v(x) dx`, `g′` the right derivative. The definition used there is KSZ15,
Definition A.1 (p. 43): increments `h_n > 0`, i.e. `QuasiHadamardDirDiff`.

## Main declarations

* `distortionSlope g γ a = (g(γ a) − g(0))/(γ a)`, the secant slope of `g` on `[0, γ a]`, and
  `abs_sub_le_distortionSlope`: for `g` concave and nondecreasing on `[0, 1]`, `0 < a ≤ 1`,
  `a + δ ∈ [0, 1]` and `γ ∈ (0, 1)`, `|g(a + δ) − g(a)| ≤ |δ| (g(γ a) − g(0))/(γ a)/(1 − γ)`.
  This is the domination behind KSZ15, Assumption 2.3 (b).
* `quasiHadamardDiff_distortionFunctional_concave` — the general theorem: if `g` is concave and
  nondecreasing on `[0, 1]`, `F` takes values in `[0, 1]` a.e., the weight `w` vanishes a.e. on
  `{F = 0}`, `|w| (g(γ F) − g(0))/(γ F)` is integrable for some `γ ∈ (0, 1)`, `g ∘ F − b` is
  integrable, and `g` has a derivative `d(x)` at `F(x)` within `[0, 1]` for a.e. `x` with
  `w(x) ≠ 0`, then `distortionFunctional ν g b` is `QuasiHadamardDiff` (two-sided, linear
  derivative) at `F` along `weightedEmbed w`, for every domain `V_φ` of functions with values
  in `[0, 1]` a.e., tangentially to every `C₀`, with derivative `h ↦ ∫ d(x) w(x) h(x) dν(x)`.
* `quasiHadamardDiff_distortionOfCDF_concave` — the case of distribution functions on `ℝ`
  (KSZ15, Theorem 2.7, with `w = 1_{0 < F < 1}/ϕ`, i.e. `1/ϕ` on `(F₀^→(0), F₀^←(1))`).
* `distortionFunctional_concave_deltaMethod` — the delta method (KSZ15, Theorem 3.1, p. 31)
  through `QuasiHadamardDirDiff.deltaMethod_sub`, weighted weak convergence of the input taken as
  a hypothesis.
* Non-vacuity: `quasiHadamardDiff_distortionOfCDF_sqrt_uniformCDF` — the power distortion
  `g = √·` (unbounded derivative at `0`, `not_lipschitzOnWith_sqrt`) at the uniform distribution
  function on `[0, 1]`, weight `1_{(0,1)}`, with derivative `h ↦ ∫_0^1 h(x)/(2√x) dx`.

## Generality relative to the source

* `g` is concave and nondecreasing on `[0, 1]` only (its values off `[0, 1]` are irrelevant).
  Concavity and monotonicity already give continuity on `(0, 1]`, so dropping KSZ15's continuity
  only allows a jump of `g` at `0` (which the integrability condition then must absorb). The
  difference `g(γ a) − g(0)` replaces `g(γ a)`. The normalization `g(0) = 0`, `g(1) = 1` and the
  range condition `g([0, 1]) ⊆ [0, 1]` are genuinely not needed in the general theorem
  (arbitrary `b`, `ν`); in the distribution-function corollary
  `quasiHadamardDiff_distortionOfCDF_concave`, integrability of `g ∘ F − 1_{[0,∞)}` forces
  `g(1) = 1` when `F → 1` at `+∞`, `g(0) = 0` when `F = 0` on a half-line, and `g(0+) = 0` when
  `F → 0` at `−∞` with `F > 0` on `ℝ`.
* The measure space, the reference function `b` and the measure `ν` are arbitrary; the weight
  `w` is any a.e. strongly measurable function (no continuity or monotonicity of `ϕ = 1/w`, and
  `ϕ ≥ 1` is not needed). KSZ15's restriction of increments to `[F₀^→(0), F₀^←(1)]`, i.e.
  `w = 1_{0 < F < 1}/ϕ` (up to the endpoints, a null set unless `F₀` has atoms there), is
  replaced by `w = 0` a.e. on `{F = 0}`; `w` may be nonzero where `F = 1` (the derivative there
  is the left derivative within `[0, 1]`), at the price of adding `∫_{F = 1} |w| < ∞` to the
  integrability condition. With KSZ15's `w = 1_{0 < F < 1}/ϕ` that term vanishes, so e.g. the
  uniform `F` with `ϕ = 1` (KSZ15, Remark 2.12, p. 30) is covered.
* KSZ15's condition (a) is assumed in the form "`g` has a derivative within `[0, 1]` at `F(x)`
  for a.e. `x` with `w(x) ≠ 0`"; for `F(x) ∈ (0, 1)` this is differentiability of `g` at `F(x)`.
* The result is two-sided (`QuasiHadamardDiff`), stronger than KSZ15's `h_n > 0` in this
  respect; the tangent space here contains only increments `w h` with `h` continuous, while
  KSZ15's `C_{ϕ,F₀}` allows jumps at those of `F₀`. The version along bounded measurable
  increments, `quasiHadamardDiff_distortionFunctional_concave_eval` in
  `Literature/WeightedEmpiricalDF.lean`, contains KSZ15's tangent space.

## Deviations and what is not formalized

* Increments `w h` have `h` bounded and *continuous* (as in `Statistics/DistortionFunctional.lean`):
  KSZ15's `D_{ϕ,F₀}` contains càdlàg increments and `C_{ϕ,F₀}` allows jumps at those of `F₀`.
  In the differentiability proof, continuity of `h` is used only for measurability.
* `distortionFunctional_concave_deltaMethod` here needs `r_n(T_n − F) = w Z_n` with `Z_n`
  bounded and continuous, so it does not apply to the empirical distribution function. KSZ15,
  Theorem 3.1 with jumping increments, at `𝔽ₙ`, is
  `distortionOfCDF_empiricalCDF_concave_deltaMethod` in `Literature/WeightedEmpiricalDF.lean`
  (from `distortionFunctional_concave_deltaMethod_eval`).
* KSZ15, Theorem 2.4 (general law-invariant coherent risk measures through the Kusuoka
  representation, with derivative (7)–(8)) is formalized only for finite Kusuoka families
  (`quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval` in
  `Literature/QuasiHadamardRiskDirectional.lean`); not formalized are the compact case, the
  identification of `distortionOfCDF g F` with `ρ_g(X)` for `X` with distribution function `F`,
  and the strong laws (KSZ15, Theorem 3.6). The weighted Donsker theorem (KSZ15, Example 3.3) is
  `isDonsker_weightedIndicatorClass_of_integrable_sq` in `Literature/WeightedEmpiricalDF.lean`.
* Without condition (a), concave `g` still has one-sided derivatives on `(0, 1)`, and the
  functional has a directional (possibly nonlinear) derivative built from them:
  `quasiHadamardDirDiff_distortionFunctional_concave_eval` in
  `Literature/QuasiHadamardRiskDirectional.lean` (for Lipschitz `g` also
  `quasiHadamardDirDiff_distortionFunctional_of_oneSided`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

section Slope

/-- The secant slope `(g(γ a) − g(0))/(γ a)` of `g` on `[0, γ a]`. With `g(0) = 0`, `γ ∈ (0, 1)`
and `a = F₀(x)`, `|w| · distortionSlope g γ ∘ F₀` with `w = 1/ϕ` is `γ⁻¹` times the integrand
`g(γ F₀)/(F₀ ϕ)` of Krätschmer, Schied and Zähle (2015), Assumption 2.3 (b), p. 28, on
`{0 < F₀ < 1}` (KSZ15's weight is `w = 1_{0 < F₀ < 1}/ϕ`). -/
noncomputable def distortionSlope (g : ℝ → ℝ) (γ a : ℝ) : ℝ :=
  (g (γ * a) - g 0) / (γ * a)

variable {g : ℝ → ℝ}

/-- Chord slopes of a function concave on `[0, 1]`: for `0 < c ≤ y < z ≤ 1`,
`(g(z) − g(y))/(z − y) ≤ (g(c) − g(0))/c`. -/
theorem slope_le_of_concaveOn (hg : ConcaveOn ℝ (Icc 0 1) g) {c y z : ℝ} (hc : 0 < c)
    (hcy : c ≤ y) (hyz : y < z) (hz : z ≤ 1) :
    (g z - g y) / (z - y) ≤ (g c - g 0) / c := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hz⟩
  rcases hcy.lt_or_eq with hcy | rfl
  · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := hg.slope_anti_adjacent (x := c) (y := y) (z := z) ⟨hc.le, by linarith⟩ hz' hcy
      hyz
    have h2 := hg.slope_anti_adjacent (x := 0) (y := c) (z := y) h0 hy' hc hcy
    rw [sub_zero] at h2
    linarith
  · have := hg.slope_anti_adjacent (x := 0) (y := c) (z := z) h0 hz' hc hyz
    rwa [sub_zero] at this

/-- `distortionSlope g γ a ≥ 0` for `g` nondecreasing on `[0, 1]` and `0 < γ a ≤ 1`. -/
theorem distortionSlope_nonneg (hm : MonotoneOn g (Icc 0 1)) {γ a : ℝ} (hγa : 0 < γ * a)
    (hγa1 : γ * a ≤ 1) : 0 ≤ distortionSlope g γ a :=
  div_nonneg (sub_nonneg.2 (hm ⟨le_rfl, zero_le_one⟩ ⟨hγa.le, hγa1⟩ hγa.le)) hγa.le

/-- **The domination bound** for concave nondecreasing `g` (the estimate behind Krätschmer,
Schied and Zähle (2015), Assumption 2.3 (b)): for `γ ∈ (0, 1)`, `0 < a ≤ 1` and
`a + δ ∈ [0, 1]`, `|g(a + δ) − g(a)| ≤ |δ| · distortionSlope g γ a / (1 − γ)`. Upward and small
downward increments are bounded by chord slopes; a downward increment `δ < −(1 − γ) a` is
bounded by `g(a) − g(0) ≤ a · distortionSlope g γ a < |δ| · distortionSlope g γ a/(1 − γ)`. -/
theorem abs_sub_le_distortionSlope (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {a δ : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (h0 : 0 ≤ a + δ) (h1 : a + δ ≤ 1) :
    |g (a + δ) - g a| ≤ |δ| * distortionSlope g γ a / (1 - γ) := by
  have hca : 0 < γ * a := mul_pos hγ0 ha
  have hcle : γ * a < a := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  set S := distortionSlope g γ a with hSdef
  have hS : 0 ≤ S := distortionSlope_nonneg hm hca (by linarith)
  have hSS : ∀ r : ℝ, 0 ≤ r → r * S ≤ r * S / (1 - γ) := fun r hr => by
    rw [le_div_iff₀ h1γ]; nlinarith [mul_nonneg hr hS]
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1⟩
  have hb' : a + δ ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · have hmon : g (a + δ) ≤ g a := hm hb' ha' (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_neg hδ, neg_sub]
    by_cases hb : γ * a ≤ a + δ
    · have := slope_le_of_concaveOn hg hca hb (by linarith : a + δ < a) ha1
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < a - (a + δ))] at this
      refine le_trans ?_ (hSS (-δ) (by linarith))
      replace this : g a - g (a + δ) ≤ S * (a - (a + δ)) := this
      nlinarith
    · push Not at hb
      have hg0 : g 0 ≤ g (a + δ) := hm ⟨le_rfl, zero_le_one⟩ hb' h0
      have hch := slope_le_of_concaveOn hg hca le_rfl hcle ha1
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < a - γ * a)] at hch
      have hfirst : g (γ * a) - g 0 = S * (γ * a) := by
        rw [hSdef, distortionSlope, div_mul_cancel₀ _ hca.ne']
      have hga : g a - g 0 ≤ a * S := by
        have : g a - g (γ * a) ≤ S * (a - γ * a) := hch
        nlinarith
      have hak : a * S ≤ -δ * S / (1 - γ) := by
        rw [le_div_iff₀ h1γ]
        have : a * (1 - γ) ≤ -δ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hS]
      linarith
  · simp
  · have hmon : g a ≤ g (a + δ) := hm ha' hb' (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_pos hδ]
    have := slope_le_of_concaveOn hg hca hcle.le (by linarith : a < a + δ) h1
    rw [add_sub_cancel_left, div_le_iff₀ hδ] at this
    refine le_trans ?_ (hSS δ hδ.le)
    replace this : g (a + δ) - g a ≤ S * δ := this
    linarith

end Slope

section General

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {ν : Measure α} {g : ℝ → ℝ} {γ : ℝ} {w F b d : α → ℝ}

/-- `g` extended from `[0, 1]` by constants: `y ↦ g(proj_{[0,1]} y)`. Monotone, hence
measurable, when `g` is nondecreasing on `[0, 1]`. -/
noncomputable def distortionClamp (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  g (projIcc (0 : ℝ) 1 zero_le_one y)

theorem distortionClamp_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : distortionClamp g y = g y := by
  rw [distortionClamp, projIcc_of_mem _ hy]

theorem measurable_distortionClamp (hm : MonotoneOn g (Icc 0 1)) :
    Measurable (distortionClamp g) :=
  Monotone.measurable fun _ _ hxy =>
    hm (projIcc _ _ _ _).2 (projIcc _ _ _ _).2 (monotone_projIcc zero_le_one hxy)

omit [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] in
/-- The pointwise bound on difference quotients: a.e., for `t ≠ 0` and `F(x) + t w(x) u ∈ [0, 1]`,
`|t⁻¹ (g(F(x) + t w(x) u) − g(F(x)))| ≤ |w(x)| · distortionSlope g γ (F(x)) · |u| / (1 − γ)`. -/
theorem abs_quot_le_distortionSlope (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : α}
    (hF01 : F x ∈ Icc (0 : ℝ) 1) (hw0 : F x = 0 → w x = 0) {t u : ℝ} (ht : t ≠ 0)
    (hdom : F x + t * (w x * u) ∈ Icc (0 : ℝ) 1) :
    |t⁻¹ * (g (F x + t * (w x * u)) - g (F x))| ≤
      |w x| * distortionSlope g γ (F x) * |u| / (1 - γ) := by
  rcases eq_or_ne (w x) 0 with hw | hw
  · simp [hw]
  have hFpos : 0 < F x := lt_of_le_of_ne hF01.1 fun h => hw (hw0 h.symm)
  have := abs_sub_le_distortionSlope hg hm hγ0 hγ1 hFpos hF01.2 hdom.1 hdom.2
  rw [abs_mul t, abs_mul (w x)] at this
  rw [abs_mul, abs_inv]
  have htp : 0 < |t| := abs_pos.2 ht
  calc |t|⁻¹ * |g (F x + t * (w x * u)) - g (F x)|
      ≤ |t|⁻¹ * (|t| * (|w x| * |u|) * distortionSlope g γ (F x) / (1 - γ)) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 htp.le)
    _ = |w x| * distortionSlope g γ (F x) * |u| / (1 - γ) := by
        field_simp

/-- The derivative within `[0, 1]` as a limit of slopes along `y_k = F(x)(k + 1)/(k + 2) ↑ F(x)`,
for `0 < F(x) ≤ 1`. -/
theorem tendsto_slope_distortion {a e : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hd : HasDerivWithinAt g e (Icc 0 1) a) :
    Tendsto (fun k : ℕ => slope g a (a - a / ((k : ℝ) + 2))) atTop (𝓝 e) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  refine hd.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
  · have h1 : Tendsto (fun k : ℕ => a / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul a
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      rw [mul_one_div]
      ring_nf
    simpa using (tendsto_const_nhds (x := a)).sub h1
  · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpos : 0 < a / ((k : ℝ) + 2) := div_pos ha hk
    have hle : a / ((k : ℝ) + 2) ≤ a := div_le_self ha.le (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [mem_singleton_iff]
    linarith

/-- The derivative within `[0, 1]` at `a ∈ (0, 1]` is bounded by the slope bound:
`|e| ≤ distortionSlope g γ a / (1 − γ)`. -/
theorem abs_deriv_le_distortionSlope (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {a e : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hd : HasDerivWithinAt g e (Icc 0 1) a) :
    |e| ≤ distortionSlope g γ a / (1 - γ) := by
  refine le_of_tendsto' (tendsto_slope_distortion ha ha1 hd).abs fun k => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hpos : 0 < a / ((k : ℝ) + 2) := div_pos ha hk
  have hle : a / ((k : ℝ) + 2) ≤ a := div_le_self ha.le (by linarith)
  have := abs_sub_le_distortionSlope hg hm hγ0 hγ1 (δ := -(a / ((k : ℝ) + 2))) ha ha1
    (by linarith) (by linarith)
  rw [← sub_eq_add_neg, abs_neg, abs_of_pos hpos] at this
  rw [slope_def_field, abs_div, show a - a / ((k : ℝ) + 2) - a = -(a / ((k : ℝ) + 2)) by ring,
    abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |g (a - a / ((k : ℝ) + 2)) - g a| ≤ a / ((k : ℝ) + 2) * distortionSlope g γ a / (1 - γ) :=
        this
    _ = distortionSlope g γ a / (1 - γ) * (a / ((k : ℝ) + 2)) := by ring

omit [TopologicalSpace α] [OpensMeasurableSpace α] in
/-- Integrability of `d w` (the weight of the derivative). Measurability: `d w` is the a.e.
limit of `w · slope g F (F(k + 1)/(k + 2))`; bound: `|d| ≤ distortionSlope g γ ∘ F/(1 − γ)`
where `w ≠ 0`. -/
theorem integrable_deriv_mul_weight_concave (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hd : ∀ᵐ x ∂ν, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x)) :
    Integrable (fun x => d x * w x) ν := by
  have hgc := measurable_distortionClamp hm
  set y : ℕ → α → ℝ := fun k x => F x - F x / ((k : ℝ) + 2)
  have hym : ∀ k, AEMeasurable (y k) ν := fun k =>
    hFm.aemeasurable.sub (hFm.aemeasurable.div_const _)
  have hq : ∀ k, AEStronglyMeasurable (fun x =>
      (y k x - F x)⁻¹ * (distortionClamp g (y k x) - distortionClamp g (F x)) * w x) ν :=
    fun k => ((((hym k).sub hFm.aemeasurable).inv.mul ((hgc.comp_aemeasurable (hym k)).sub
      (hgc.comp_aemeasurable hFm.aemeasurable))).mul hw.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => d x * w x) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hq ?_
    filter_upwards [hF01, hw0, hd] with x hx hx0 hxd
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hwx, mul_zero]
      exact tendsto_const_nhds
    have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
    refine ((tendsto_slope_distortion hFpos hx.2 (hxd hwx)).mul_const (w x)).congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpos : 0 < F x / ((k : ℝ) + 2) := div_pos hFpos hk
    have hle : F x / ((k : ℝ) + 2) ≤ F x := div_le_self hFpos.le (by linarith)
    have hyk : y k x ∈ Icc (0 : ℝ) 1 :=
      ⟨by simp only [y]; linarith, by simp only [y]; linarith [hx.2]⟩
    rw [distortionClamp_of_mem hyk, distortionClamp_of_mem hx, slope_def_field, div_eq_inv_mul]
  refine Integrable.mono' (hint.div_const (1 - γ)) hmeas ?_
  filter_upwards [hF01, hw0, hd] with x hx hx0 hxd
  rcases eq_or_ne (w x) 0 with hwx | hwx
  · simp only [hwx, mul_zero, norm_zero, abs_zero, zero_mul, zero_div, le_refl]
  have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
  have hb := abs_deriv_le_distortionSlope hg hm hγ0 hγ1 hFpos hx.2 (hxd hwx)
  rw [Real.norm_eq_abs, abs_mul, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Measurability of the difference quotients along increments in `V_φ`: `g ∘ G` agrees with
the measurable `distortionClamp g ∘ G` when `G` takes values in `[0, 1]`. -/
theorem aestronglyMeasurable_quot_concave (hm : MonotoneOn g (Icc 0 1))
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) {t : ℝ} {h : α →ᵇ ℝ}
    (hG : ∀ᵐ x ∂ν, F x + t * (w x * h x) ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun x => t⁻¹ * (g (F x + t * (w x * h x)) - g (F x))) ν := by
  have hgc := measurable_distortionClamp hm
  have hGm : AEStronglyMeasurable (fun x => F x + t * (w x * h x)) ν :=
    hFm.add (aestronglyMeasurable_const.mul (hw.mul h.continuous.aestronglyMeasurable))
  have hc : AEStronglyMeasurable (fun x => t⁻¹ * (distortionClamp g (F x + t * (w x * h x)) -
      distortionClamp g (F x))) ν :=
    (aemeasurable_const.mul ((hgc.comp_aemeasurable hGm.aemeasurable).sub
      (hgc.comp_aemeasurable hFm.aemeasurable))).aestronglyMeasurable
  refine hc.congr ?_
  filter_upwards [hF01, hG] with x hx hxG
  rw [distortionClamp_of_mem hxG, distortionClamp_of_mem hx]

/-- The difference quotient of the distortion functional as an integral, along an increment
in `[0, 1]`. -/
theorem inv_smul_distortionFunctional_sub_concave (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {t : ℝ} (ht : t ≠ 0) {h : α →ᵇ ℝ}
    (hG : ∀ᵐ x ∂ν, F x + t * (w x * h x) ∈ Icc (0 : ℝ) 1) :
    t⁻¹ • (distortionFunctional ν g b (F + t • weightedEmbed w h) -
      distortionFunctional ν g b F) =
      ∫ x, t⁻¹ * (g (F x + t * (w x * h x)) - g (F x)) ∂ν := by
  have hq : Integrable (fun x => t⁻¹ * (g (F x + t * (w x * h x)) - g (F x))) ν := by
    refine Integrable.mono' ((hint.mul_const ‖h‖).div_const (1 - γ))
      (aestronglyMeasurable_quot_concave hm hF01 hFm hw hG) ?_
    filter_upwards [hF01, hw0, hG] with x hx hx0 hxG
    rw [Real.norm_eq_abs]
    refine (abs_quot_le_distortionSlope hg hm hγ0 hγ1 hx hx0 ht hxG).trans ?_
    have h1 : 0 ≤ |w x| * distortionSlope g γ (F x) := by
      rcases eq_or_ne (w x) 0 with hwx | hwx
      · simp [hwx]
      have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
      exact mul_nonneg (abs_nonneg _) (distortionSlope_nonneg hm (mul_pos hγ0 hFpos)
        (by nlinarith [hx.2]))
    have h2 : |h x| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm x
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h1) (by linarith)
  have hd' : Integrable (fun x => g (F x + t * (w x * h x)) - g (F x)) ν := by
    have := hq.const_mul t
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have e : distortionFunctional ν g b (F + t • weightedEmbed w h) =
      ∫ x, ((g (F x + t * (w x * h x)) - g (F x)) + (g (F x) - b x)) ∂ν := by
    unfold distortionFunctional
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, weightedEmbed_apply, smul_eq_mul]
    ring
  rw [e, integral_add hd' hF, distortionFunctional, add_sub_cancel_right, smul_eq_mul,
    ← integral_const_mul]

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.7** (p. 29), in the library's general form:
concave distortion functionals are quasi-Hadamard differentiable (two-sided, linear derivative).
Hypotheses: `g` concave and nondecreasing on `[0, 1]`; `γ ∈ (0, 1)`; `F` a.e. strongly measurable
with values in `[0, 1]` a.e. and `g ∘ F − b` integrable; the weight `w` a.e. strongly measurable,
`w = 0` a.e. on `{F = 0}`, with `|w| · distortionSlope g γ ∘ F` integrable (KSZ15,
Assumption 2.3 (b) with `w = 1_{0 < F < 1}/ϕ`); `g` has derivative `d(x)` within `[0, 1]` at
`F(x)` for a.e. `x` with `w(x) ≠ 0` (KSZ15, Assumption 2.6 (a)). Then
`distortionFunctional ν g b` is quasi-Hadamard differentiable at `F` along `weightedEmbed w`,
for every domain `V_φ` of functions with values in `[0, 1]` `ν`-a.e. and every tangent set `C₀`,
with the continuous linear derivative
`h ↦ ∫ d(x) w(x) h(x) dν(x)` (KSZ15, (9)). See the module docstring for the comparison with the
source. -/
theorem quasiHadamardDiff_distortionFunctional_concave (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hd : ∀ᵐ x ∂ν, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x))
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, d x * (w x * h x) ∂ν) := by
  have hdw := integrable_deriv_mul_weight_concave hg hm hγ0 hγ1 hF01 hFm hw hw0 hint hd
  have hL : (fun h : α →ᵇ ℝ => ∫ x, d x * (w x * h x) ∂ν) = weightedIntegral hdw := by
    funext h
    rw [weightedIntegral_apply]
    simp only [weightedEmbed_apply, mul_assoc]
  rw [hL]
  refine ⟨(weightedIntegral hdw).continuous.continuousOn,
    ⟨fun x _ y _ => map_add _ x y, fun c x _ => map_smul _ c x⟩,
    fun t h h₀ _ ht ht0 hh hdom => ?_⟩
  have hG : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * h n x) ∈ Icc (0 : ℝ) 1 := fun n => by
    simpa [weightedEmbed_apply] using hV _ (hdom n)
  have hG' : ∀ᵐ x ∂ν, ∀ n, F x + t n * (w x * h n x) ∈ Icc (0 : ℝ) 1 := ae_all_iff.2 hG
  simp only [inv_smul_distortionFunctional_sub_concave hg hm hγ0 hγ1 hF01 hFm hw hw0 hint hF
    (ht _) (hG _)]
  rw [weightedIntegral_apply]
  simp only [weightedEmbed_apply]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (‖h₀‖ + 1) * (|w x| * distortionSlope g γ (F x)) / (1 - γ))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_quot_concave hm hF01 hFm hw (hG n)) ?_
    ((hint.const_mul _).div_const _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    filter_upwards [hF01, hw0, hG n] with x hx hx0 hxG
    rw [Real.norm_eq_abs]
    refine (abs_quot_le_distortionSlope hg hm hγ0 hγ1 hx hx0 (ht n) hxG).trans ?_
    have h1 : 0 ≤ |w x| * distortionSlope g γ (F x) := by
      rcases eq_or_ne (w x) 0 with hwx | hwx
      · simp [hwx]
      have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
      exact mul_nonneg (abs_nonneg _) (distortionSlope_nonneg hm (mul_pos hγ0 hFpos)
        (by nlinarith [hx.2]))
    have h2 : |h n x| ≤ ‖h₀‖ + 1 := by
      rw [← Real.norm_eq_abs]; exact ((h n).norm_coe_le_norm x).trans hn.le
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [mul_comm (‖h₀‖ + 1)]
    exact mul_le_mul_of_nonneg_left h2 h1
  · filter_upwards [hd, hG'] with x hxd hxG
    have hhx : Tendsto (fun n => w x * h n x) atTop (𝓝 (w x * h₀ x)) :=
      (((continuous_eval_const x : Continuous fun f : α →ᵇ ℝ => f x).tendsto h₀).comp
        hh).const_mul (w x)
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hwx, zero_mul, mul_zero, add_zero, sub_self]
      exact tendsto_const_nhds
    have hlim := (hxd hwx).hasFDerivWithinAt.lim (l := atTop) (c := fun n => (t n)⁻¹)
      (d := fun n => t n * (w x * h n x)) (v := w x * h₀ x) ?_
      (Eventually.of_forall hxG) ?_
    · simp only [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] at hlim
      convert hlim using 2
      ring
    · simpa using ht0.mul hhx
    · refine hhx.congr fun n => ?_
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ht n), one_mul]

end General

section DeltaMethod

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {ν : Measure α} {g : ℝ → ℝ} {γ : ℝ} {w F b d : α → ℝ}
  [MeasurableSpace (α →ᵇ ℝ)] [BorelSpace (α →ᵇ ℝ)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for concave distortion functionals** (Krätschmer, Schied and Zähle
(2015), Theorem 3.1, p. 31, under Assumption 2.6), through
`QuasiHadamardDirDiff.deltaMethod_sub`. Hypotheses as in
`quasiHadamardDiff_distortionFunctional_concave`, plus: `r_n → ∞`; for all large `n`,
`T_n ∈ V_φ` (values in `[0, 1]`) and `r_n(T_n − F) = w Z_n` with `Z_n : Ω_n → α →ᵇ ℝ`;
`Z_n ⇝ L` in `(α →ᵇ ℝ, ‖·‖_∞)` (Hoffmann-Jørgensen), i.e. weighted sup-norm convergence of
`r_n(T_n − F)` (KSZ15, (12)), **taken as a hypothesis**; `L` tight. Conclusions: the remainder
`r_n(ρ(T_n) − ρ(F)) − ∫ d w Z_n` tends to `0` in outer probability and
`r_n(ρ(T_n) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` with `ρ̇(h) = ∫ d w h` (KSZ15, (13)). Deviations as in
`QuasiHadamardDirDiff.deltaMethod` (Hoffmann-Jørgensen convergence, tight limit, only
`r_n → ∞`; KSZ15 ask `r_n` nondecreasing and a separable measurable support of the limit). -/
theorem distortionFunctional_concave_deltaMethod (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hd : ∀ᵐ x ∂ν, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x))
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {T : ∀ n, Ω n → α → ℝ} (hT : ∀ᶠ n in atTop, ∀ ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → α →ᵇ ℝ}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbed w (Z n ω) = r n • (T n ω - F))
    {L : Measure (α →ᵇ ℝ)} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionFunctional ν g b (T n ω) - distortionFunctional ν g b F) -
        ∫ x, d x * (w x * Z n ω x) ∂ν‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionFunctional ν g b (T n ω) -
      distortionFunctional ν g b F)) atTop (L.map fun h => ∫ x, d x * (w x * h x) ∂ν) := by
  have hφ := quasiHadamardDiff_distortionFunctional_concave hg hm hγ0 hγ1 hF01 hFm hw hw0 hint
    hd hF hV univ
  exact hφ.quasiHadamardDirDiff.deltaMethod_sub
    (fun _ _ => (continuousOn_univ.1 hφ.continuousOn).continuousAt) hr hT hZ hconv
    fun η hη => let ⟨C, hC, hL⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hL⟩

end DeltaMethod

section CDF

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.7** (p. 29) for distribution functions on
`ℝ`: `ρ_g(F) = distortionOfCDF g F` with `g` concave and nondecreasing on `[0, 1]`, at a
nondecreasing `F` with values in `[0, 1]` a.e. and `g ∘ F − 1_{[0,∞)}` integrable, along the
weight `w` (KSZ15: `w = 1_{0 < F < 1}/ϕ`; here any measurable `w` vanishing a.e. on `{F = 0}`)
with
`∫ |w| (g(γ F) − g(0))/(γ F) < ∞` (KSZ15, Assumption 2.3 (b)), and `g` differentiable within
`[0, 1]` at `F(x)` for a.e. `x` with `w(x) ≠ 0` (Assumption 2.6 (a)). The derivative is
`h ↦ ∫ g′(F(x)) w(x) h(x) dx` (KSZ15, (9)). Monotonicity of `F` is used only for its
measurability. -/
theorem quasiHadamardDiff_distortionOfCDF_concave {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {F w d : ℝ → ℝ}
    (hFmono : Monotone F) (hF01 : ∀ᵐ x, F x ∈ Icc (0 : ℝ) 1)
    (hw : AEStronglyMeasurable w volume) (hw0 : ∀ᵐ x, F x = 0 → w x = 0)
    (hint : Integrable fun x => |w x| * distortionSlope g γ (F x))
    (hd : ∀ᵐ x, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x))
    (hF : Integrable fun t => g (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {Vφ : Set (ℝ → ℝ)} (hV : ∀ G ∈ Vφ, ∀ᵐ x, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionOfCDF g) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, d x * (w x * h x)) :=
  quasiHadamardDiff_distortionFunctional_concave hg hm hγ0 hγ1 hF01
    hFmono.measurable.aestronglyMeasurable hw hw0 hint hd hF hV C₀

end CDF

section Witness

/-- The distribution function of the uniform law on `[0, 1]`, `x ↦ max(0, min(x, 1))`. -/
noncomputable def uniformCDF (x : ℝ) : ℝ := max 0 (min x 1)

theorem uniformCDF_mem (x : ℝ) : uniformCDF x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem monotone_uniformCDF : Monotone uniformCDF := fun _ _ hxy =>
  max_le_max le_rfl (min_le_min hxy le_rfl)

theorem uniformCDF_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uniformCDF x = x := by
  rw [uniformCDF, min_eq_left hx.2, max_eq_right hx.1]

/-- `√·` is not Lipschitz on `[0, 1]`, so the Lipschitz theory of
`Statistics/DistortionFunctional.lean` does not apply to the distortion `g = √·`. -/
theorem not_lipschitzOnWith_sqrt (K : NNReal) : ¬ LipschitzOnWith K Real.sqrt (Icc 0 1) := by
  intro hK
  set c : ℝ := (K : ℝ) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := by rw [hc]; linarith [K.coe_nonneg]
  have hx : (c ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩
  have h := hK.dist_le_mul _ hx _ ⟨le_rfl, zero_le_one⟩
  rw [Real.sqrt_zero, Real.sqrt_inv, Real.sqrt_sq hc0.le, Real.dist_eq, Real.dist_eq, sub_zero,
    sub_zero, abs_of_pos (inv_pos.2 hc0), abs_of_pos (by positivity)] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hc0] at h
  nlinarith

/-- The slope majorant for `g = √·`, `γ = 1/4` at `a > 0`: `distortionSlope √· (1/4) a = 2/√a`. -/
theorem distortionSlope_sqrt {a : ℝ} (ha : 0 < a) :
    distortionSlope Real.sqrt (1 / 4) a = 2 * a ^ (-(1 / 2 : ℝ)) := by
  have hs : Real.sqrt (1 / 4 * a) = 1 / 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  rw [distortionSlope, hs, Real.sqrt_zero, sub_zero, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow,
    div_eq_iff (by positivity)]
  have h2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  calc 1 / 2 * Real.sqrt a = 2 * (Real.sqrt a)⁻¹ * (1 / 4 * (Real.sqrt a * Real.sqrt a)) := by
        field_simp
        ring
    _ = 2 * (Real.sqrt a)⁻¹ * (1 / 4 * a) := by rw [h2]

/-- **Non-vacuity of `quasiHadamardDiff_distortionOfCDF_concave` beyond Lipschitz
distortions**: the power distortion `g = √·` (KSZ15's class of continuous concave distortions;
`g′(0+) = ∞`, `not_lipschitzOnWith_sqrt`) is quasi-Hadamard differentiable at the uniform
distribution function on `[0, 1]`, along the weight `w = 1_{(0,1)}`, for every domain of
functions with values in `[0, 1]` and every tangent set, with derivative
`h ↦ ∫_0^1 h(x)/(2√x) dx`. Here `γ = 1/4` and `|w| · distortionSlope √· (1/4) ∘ F = 2 x^{−1/2}`
on `(0, 1)`. -/
theorem quasiHadamardDiff_distortionOfCDF_sqrt_uniformCDF {Vφ : Set (ℝ → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ x, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionOfCDF Real.sqrt) Vφ uniformCDF
      (weightedEmbed ((Ioo (0 : ℝ) 1).indicator fun _ => 1)) C₀
      (fun h => ∫ x, 1 / (2 * Real.sqrt x) *
        ((Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * h x)) := by
  have hconc : ConcaveOn ℝ (Icc 0 1) Real.sqrt :=
    (Real.strictConcaveOn_sqrt.concaveOn).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have hmono : MonotoneOn Real.sqrt (Icc 0 1) := fun _ _ _ _ hxy => Real.sqrt_le_sqrt hxy
  have hw0 : ∀ x, uniformCDF x = 0 → (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x = 0 := by
    intro x hx
    refine indicator_of_notMem (fun hmem => ?_) _
    rw [uniformCDF_of_mem (Ioo_subset_Icc_self hmem)] at hx
    exact hmem.1.ne' hx
  refine quasiHadamardDiff_distortionOfCDF_concave hconc hmono (γ := 1 / 4) (by norm_num)
    (by norm_num) monotone_uniformCDF (Eventually.of_forall uniformCDF_mem)
    ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
    (Eventually.of_forall hw0) ?_ ?_ ?_ (fun G hG => Eventually.of_forall (hV G hG)) C₀
  · have hI : IntegrableOn (fun x : ℝ => 2 * x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)).const_mul 2
    refine (hI.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx, abs_one, one_mul,
        uniformCDF_of_mem (Ioo_subset_Icc_self hx), distortionSlope_sqrt hx.1]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero, zero_mul]
  · refine Eventually.of_forall fun x hx => ?_
    have hmem : x ∈ Ioo (0 : ℝ) 1 := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    rw [uniformCDF_of_mem (Ioo_subset_Icc_self hmem)]
    exact (Real.hasDerivAt_sqrt hmem.1.ne').hasDerivWithinAt
  · have hc : IntegrableOn (fun t : ℝ => Real.sqrt t - 1) (Icc 0 1) :=
      (Real.continuous_sqrt.sub continuous_const).continuousOn.integrableOn_Icc
    refine (hc.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rcases lt_or_ge t 0 with h0 | h0
    · have hu : uniformCDF t = 0 := by
        rw [uniformCDF, min_eq_left (by linarith), max_eq_left h0.le]
      have h1 : t ∉ Icc (0 : ℝ) 1 := fun h => (not_le.2 h0) h.1
      have h2 : t ∉ Ici (0 : ℝ) := fun h => (not_le.2 h0) h
      rw [indicator_of_notMem h1, hu, Real.sqrt_zero, indicator_of_notMem h2, sub_zero]
    · rcases le_or_gt t 1 with h1 | h1
      · rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩), uniformCDF_of_mem ⟨h0, h1⟩,
          indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
      · have hu : uniformCDF t = 1 := by
          rw [uniformCDF, min_eq_right h1.le, max_eq_right zero_le_one]
        have h2 : t ∉ Icc (0 : ℝ) 1 := fun h => (not_le.2 h1) h.2
        rw [indicator_of_notMem h2, hu, Real.sqrt_one,
          indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0), sub_self]

/-- The set of functions with values in `[0, 1]` (containing all distribution functions) is an
admissible domain in `quasiHadamardDiff_distortionOfCDF_sqrt_uniformCDF`. -/
theorem quasiHadamardDiff_distortionOfCDF_sqrt_uniformCDF_univ :
    QuasiHadamardDiff (distortionOfCDF Real.sqrt) {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1}
      uniformCDF (weightedEmbed ((Ioo (0 : ℝ) 1).indicator fun _ => 1)) univ
      (fun h => ∫ x, 1 / (2 * Real.sqrt x) *
        ((Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * h x)) :=
  quasiHadamardDiff_distortionOfCDF_sqrt_uniformCDF (fun _ hG => hG) univ

end Witness

end EmpiricalProcess
