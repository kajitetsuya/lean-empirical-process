/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpirical
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Random empirical processes: weakly continuous conditional laws

van der Vaart and Wellner (2023), §3.13.3.2 "Functions of Bounded Variation" (pp. 577–580):
Lemmas 3.13.17–3.13.19, which control the random empirical process `𝔾ₙ(θ(η̂ₙ) − θ(η₀))` and
the drift `η ↦ P θ(η)` for survival functions `θ`, under a continuous density `f` of `η₀(X₁)`
and conditional laws of `h₀(X₁)` given `η₀(X₁) = s` that are weakly continuous in `s`.

## Setting

A regular conditional law of `Y` given `X` (both real) is encoded as a Markov kernel `κ` with
`P ∘ (X, Y)⁻¹ = f(s) ds ⊗ κ(s, dy)` (`Measure.compProd`); a version of Mathlib's `condDistrib`
satisfies this. `IsWeaklyContinuousAt κ x` is continuity of `s ↦ ∫ φ dκ(s, ·)` at `x` for every
bounded continuous `φ` (`isWeaklyContinuousAt_iff_continuousAt`: continuity into
`ProbabilityMeasure`). `‖Yₜ − Y‖_∞ → 0` is `∀ ρ > 0, ∀ᶠ i, |Yᵢ − Y| ≤ ρ` almost surely.

## Main results

* Basic facts on weakly continuous kernels: `IsWeaklyContinuousAt.tendsto_integral`,
  `IsWeaklyContinuousAt.tendsto_integral_of_tendstoUniformly`, `IsWeaklyContinuousAt.map`,
  `isWeaklyContinuous_const`, `isWeaklyContinuous_deterministic`; and
  `ae_abs_le_of_isWeaklyContinuousAt` (if `|Y| ≤ M` almost surely, a weakly continuous
  version is concentrated on `[-M, M]` at points of continuity and positive density of `f`).
* The device of the proofs, the **local limit theorem**
  `tendsto_inv_mul_integral_comp_of_isWeaklyContinuousAt`:
  `tᵢ⁻¹ E Φᵢ((X − xᵢ)/tᵢ, Y) → f(x) ∫∫ Φ₀(w, y) dw κ(x, dy)`, and its special case
  `tendsto_inv_mul_integral_of_isWeaklyContinuousAt`.
* **Lemma 3.13.19** (p. 579): `tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt`.
* **Lemma 3.13.18** (p. 577): `tendsto_sup_diffQuot_survival` (Hadamard differentiability in
  sequential form, uniformly over `Θ`), from the derivative of the distribution function of
  `X + tYₜ`, `tendsto_inv_mul_integral_indicator_Ioi_sub`, and its uniform version on compacta,
  `tendsto_sup_inv_mul_integral_indicator_Ioi_sub`.
* **Lemma 3.13.17** (p. 577), case `d = 1`: `tendsto_measure_sup_empProc_survival`, through the
  library's Theorem 3.13.9 (`RandomEmpirical.tendsto_measure_sup_empProc_of_tight`). The envelope
  inequality (`abs_measureReal_Ici_sub_le`) and condition (iii)
  (`exists_sqrt_mul_integral_envelope_le`, via Lemma 3.13.19) are proved; conditions (i)–(ii)
  (the book: Lemma 3.13.14 with the uniform entropy of the convex hull of `{1_{[t, ∞)}}`,
  Corollary 2.6.12) are hypotheses here; they are discharged for an i.i.d. sample in
  `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`
  (`tendsto_measure_sup_empProc_survival_of_iid`).
* Non-vacuity (`U` uniform on `[0, 1]`, `Y = U`, deterministic conditional law, perturbed
  directions `Yₜ = (1 + t)U ≠ Y`): `tendsto_inv_mul_integral_indicator_uniform` (Lemma 3.13.19
  with `a = 1`, limit `1/2`) and
  `tendsto_diffQuot_survival_uniform` (Lemma 3.13.18, derivative `−1/2`). The example for
  Lemma 3.13.17 is in `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`.

## Deviations from the book

* Continuity of `f` and weak continuity of `κ` are needed only at the point (Lemma 3.13.19) or
  on `[a, b]` (Lemmas 3.13.17–3.13.18); the book assumes them everywhere. Convergence of the
  directions is in `L^∞(P)` rather than `ℓ^∞(𝒳)`; the index filter is arbitrary (countably
  generated) where the book takes `t ↓ 0` or sequences.
* Lemma 3.13.19: the right side of the book's display, `b ∫ g(y) E(g(Y) | X = x) f(x)`, is a
  misprint for `b E(g(Y) | X = x) f(x)`. Only the limit `b ≥ 0` matters (not each `bₜ`).
* Lemma 3.13.18: the book's proof writes `1{s ≤ η₀ + th}`; with `θ(u) = ∫ 1_{[u, ∞)} dθ` the
  identity needs `1{s < η₀ + th}` (`tendsto_sup_diffQuot_survival` uses the strict form). The
  proof here replaces the book's ramp-and-Lemma-3.13.19-in-`v` argument by the local limit
  theorem applied to `unitRamp(w + y) − unitRamp(w)`, whose `w`-integral is `y`
  (`integral_unitRamp_add_sub_unitRamp`); uniformity on compacta is by a cluster-point argument.
* Lemma 3.13.17 (**book gaps**): the density hypothesis on `η₀(X₁)` appears only in the text
  before the lemmas. The lemma is stated for `θ : ℝ^d → [0, 1]`, but its proof covers only
  `d = 1`: for `d ≥ 2` the displayed identity
  `θ(u − δ) − θ(u + δ) = ∫ 1{s − δ ≤ u ≤ s + δ} dθ(s)` holds only as `≥` (the left side is
  the mass of `{s ≥ u − δ} \ {s ≥ u + δ}`, not of the box; for `ν = δ_{(0,10)}`, `u = 0`,
  `δ = 1` the left side is `1` and the right side `0`), and Lemma 3.13.19 concerns real
  variables.
* Minor misprints in the proof of Lemma 3.13.19 (pp. 579–580): `tb − t` should be `tbₜ`;
  `x_T` should be `xₜ`; `cₜ = taₜ‖Yₜ − Y‖_∞` should be `aₜ‖Yₜ − Y‖_∞` (the interval has length
  `t cₜ`).

## Not formalized

Lemma 3.13.17 for `d ≥ 2` in the book's form (a corrected form, with hypotheses on each
coordinate of `η₀(X₁)`, is in `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti`).
Conditions (i)–(ii) of Theorem 3.13.9 in Lemma 3.13.17 and the random empirical process part of
Corollary 3.13.20 (Kendall's process) are in `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`,
by a mixture-of-indicators reduction to countable VC classes; the identification of the limit of
Kendall's process is in `EmpiricalProcess.Statistics.KendallProcess`, with the `η₀`-Brownian
sheet limit of `√n(η̂ₙ − η₀)` and the Donsker property of `{f_θ}` as hypotheses; both are
derived for `ℝ^d` in `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalBivariate`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-! ### Weakly continuous kernels -/

section Kernel

variable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [TopologicalSpace β]
  [MeasurableSpace β]

/-- A kernel `κ` is **weakly continuous at `x`** if `s ↦ κ s` is continuous at `x` for the
weak topology: `s ↦ ∫ φ dκ s` is continuous at `x` for every bounded continuous `φ`. This is
the property of the regular conditional laws `K(s, ·)` of `𝓛(Y | X = s)` assumed in van der
Vaart and Wellner (2023), Lemmas 3.13.17–3.13.19 (pp. 577–579), there for every `s`. -/
def IsWeaklyContinuousAt (κ : Kernel α β) (x : α) : Prop :=
  ∀ φ : β →ᵇ ℝ, ContinuousAt (fun s ↦ ∫ y, φ y ∂κ s) x

/-- A kernel is **weakly continuous** if it is weakly continuous at every point. -/
def IsWeaklyContinuous (κ : Kernel α β) : Prop :=
  ∀ x, IsWeaklyContinuousAt κ x

theorem IsWeaklyContinuousAt.tendsto_integral {κ : Kernel α β} {x : α}
    (hκ : IsWeaklyContinuousAt κ x) {ι : Type*} {l : Filter ι} {s : ι → α}
    (hs : Tendsto s l (𝓝 x)) (φ : β →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ y, φ y ∂κ (s i)) l (𝓝 (∫ y, φ y ∂κ x)) :=
  (hκ φ).tendsto.comp hs

/-- Weak continuity at `x` is continuity at `x` of `s ↦ κ s` as a map into the probability
measures with the topology of weak convergence (for a Markov kernel, given as a map `ν` into
`ProbabilityMeasure β` with `ν s = κ s`). -/
theorem isWeaklyContinuousAt_iff_continuousAt [OpensMeasurableSpace β] (κ : Kernel α β)
    (ν : α → ProbabilityMeasure β) (hν : ∀ s, (ν s : Measure β) = κ s) (x : α) :
    IsWeaklyContinuousAt κ x ↔ ContinuousAt ν x := by
  unfold ContinuousAt
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [hν]
  rfl

/-- A constant kernel is weakly continuous. -/
theorem isWeaklyContinuous_const (ν : Measure β) : IsWeaklyContinuous (Kernel.const α ν) :=
  fun _ _ ↦ by simpa using continuousAt_const

/-- A deterministic kernel `s ↦ δ_{h s}` with `h` continuous is weakly continuous. -/
theorem isWeaklyContinuous_deterministic [OpensMeasurableSpace β] {h : α → β}
    (hh : Measurable h) (hc : Continuous h) :
    IsWeaklyContinuous (Kernel.deterministic h hh) := by
  intro x φ
  have : (fun s ↦ ∫ y, φ y ∂Kernel.deterministic h hh s) = fun s ↦ φ (h s) := by
    funext s
    rw [Kernel.deterministic_apply, integral_dirac' _ _ φ.continuous.stronglyMeasurable]
  rw [this]
  exact (φ.continuous.comp hc).continuousAt

/-- Weak continuity is preserved by pushing the kernel forward along a continuous map: if `κ`
is weakly continuous at `x` and `g` is continuous, so is `s ↦ (κ s).map g`. (For example, a
weakly continuous conditional law of `X₁` given `η₀(X₁) = s` yields one of `h₀(X₁)` for
continuous `h₀`, as used before Corollary 3.13.20 of van der Vaart and Wellner (2023),
p. 581.) -/
theorem IsWeaklyContinuousAt.map [OpensMeasurableSpace β] {γ : Type*} [TopologicalSpace γ]
    [MeasurableSpace γ] [OpensMeasurableSpace γ] {κ : Kernel α β} {x : α}
    (hκ : IsWeaklyContinuousAt κ x) {g : β → γ} (hgm : Measurable g) (hgc : Continuous g) :
    IsWeaklyContinuousAt (κ.map g) x := by
  intro φ
  have : (fun s ↦ ∫ y, φ y ∂(κ.map g) s) =
      fun s ↦ ∫ y, (φ.compContinuous ⟨g, hgc⟩) y ∂κ s := by
    funext s
    rw [Kernel.map_apply _ hgm, integral_map hgm.aemeasurable
      φ.continuous.aestronglyMeasurable]
    rfl
  rw [this]
  exact hκ _

/-- **Weak convergence with uniformly converging integrands.** If `κ` is a Markov kernel weakly
continuous at `x`, `sᵢ → x`, `Φ` is bounded continuous and the measurable `Φᵢ` converge to `Φ`
uniformly, then `∫ Φᵢ dκ(sᵢ) → ∫ Φ dκ(x)`. -/
theorem IsWeaklyContinuousAt.tendsto_integral_of_tendstoUniformly {κ : Kernel α β}
    [IsMarkovKernel κ] [OpensMeasurableSpace β] {x : α} (hκ : IsWeaklyContinuousAt κ x)
    {ι : Type*} {l : Filter ι}
    {s : ι → α} (hs : Tendsto s l (𝓝 x)) {Φ : ι → β → ℝ} (hΦm : ∀ i, Measurable (Φ i))
    (Φ₀ : β →ᵇ ℝ) (hΦ : ∀ ε > 0, ∀ᶠ i in l, ∀ y, |Φ i y - Φ₀ y| ≤ ε) :
    Tendsto (fun i ↦ ∫ y, Φ i y ∂κ (s i)) l (𝓝 (∫ y, Φ₀ y ∂κ x)) := by
  have h0 := hκ.tendsto_integral hs Φ₀
  rw [Metric.tendsto_nhds] at h0 ⊢
  intro ε hε
  filter_upwards [h0 (ε / 2) (by positivity), hΦ (ε / 4) (by positivity)] with i hi hΦi
  have hint : Integrable (Φ i) (κ (s i)) := by
    refine Integrable.of_bound (hΦm i).aestronglyMeasurable (‖Φ₀‖ + ε / 4)
      (Eventually.of_forall fun y ↦ ?_)
    have h1 := hΦi y
    have h2 : |Φ₀ y| ≤ ‖Φ₀‖ := by simpa [Real.norm_eq_abs] using Φ₀.norm_coe_le_norm y
    rw [Real.norm_eq_abs]
    calc |Φ i y| = |(Φ i y - Φ₀ y) + Φ₀ y| := by ring_nf
      _ ≤ |Φ i y - Φ₀ y| + |Φ₀ y| := abs_add_le _ _
      _ ≤ ‖Φ₀‖ + ε / 4 := by linarith
  have hint0 : Integrable (fun y ↦ Φ₀ y) (κ (s i)) := Φ₀.integrable _
  have hdiff : |∫ y, Φ i y ∂κ (s i) - ∫ y, Φ₀ y ∂κ (s i)| ≤ ε / 4 := by
    rw [← integral_sub hint hint0]
    have := norm_integral_le_of_norm_le_const (μ := κ (s i)) (C := ε / 4)
      (f := fun y ↦ Φ i y - Φ₀ y) (Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using hΦi y)
    simpa [Real.norm_eq_abs] using this
  rw [Real.dist_eq] at hi ⊢
  calc |∫ y, Φ i y ∂κ (s i) - ∫ y, Φ₀ y ∂κ x|
      = |(∫ y, Φ i y ∂κ (s i) - ∫ y, Φ₀ y ∂κ (s i)) +
          (∫ y, Φ₀ y ∂κ (s i) - ∫ y, Φ₀ y ∂κ x)| := by ring_nf
    _ ≤ |∫ y, Φ i y ∂κ (s i) - ∫ y, Φ₀ y ∂κ (s i)| +
          |∫ y, Φ₀ y ∂κ (s i) - ∫ y, Φ₀ y ∂κ x| := abs_add_le _ _
    _ < ε := by linarith

end Kernel


/-! ### Trapezoidal bumps -/

section Trapezoid

/-- The **trapezoidal bump** equal to `1` on `[p, q]`, linear on `[p − ε, p]` and `[q, q + ε]`
and `0` outside `(p − ε, q + ε)` (for `ε > 0`). It is the continuous approximation of
indicators of intervals used in the proofs of van der Vaart and Wellner (2023),
Lemmas 3.13.18–3.13.19 (pp. 578–579). -/
noncomputable def unitTrapezoid (p q ε w : ℝ) : ℝ :=
  max 0 (min 1 (min (1 + (w - p) / ε) (1 + (q - w) / ε)))

theorem continuous_unitTrapezoid (p q ε : ℝ) : Continuous (unitTrapezoid p q ε) := by
  unfold unitTrapezoid; fun_prop

theorem unitTrapezoid_nonneg (p q ε w : ℝ) : 0 ≤ unitTrapezoid p q ε w := le_max_left _ _

theorem unitTrapezoid_le_one (p q ε w : ℝ) : unitTrapezoid p q ε w ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem unitTrapezoid_eq_one {p q ε w : ℝ} (hε : 0 < ε) (hw : w ∈ Icc p q) :
    unitTrapezoid p q ε w = 1 := by
  have h1 : 1 ≤ 1 + (w - p) / ε := le_add_of_nonneg_right (div_nonneg (by linarith [hw.1]) hε.le)
  have h2 : 1 ≤ 1 + (q - w) / ε := le_add_of_nonneg_right (div_nonneg (by linarith [hw.2]) hε.le)
  unfold unitTrapezoid
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem unitTrapezoid_eq_zero {p q ε w : ℝ} (hε : 0 < ε) (hw : w ∉ Ioo (p - ε) (q + ε)) :
    unitTrapezoid p q ε w = 0 := by
  unfold unitTrapezoid
  refine max_eq_left ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hw
  rcases hw with hw | hw
  · have : 1 + (w - p) / ε ≤ 0 := by
      rw [← le_neg_iff_add_nonpos_left, div_le_iff₀ hε]; linarith
    exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
  · have : 1 + (q - w) / ε ≤ 0 := by
      rw [← le_neg_iff_add_nonpos_left, div_le_iff₀ hε]; linarith
    exact (min_le_right _ _).trans ((min_le_right _ _).trans this)

theorem hasCompactSupport_unitTrapezoid {p q ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (unitTrapezoid p q ε) :=
  HasCompactSupport.intro (isCompact_Icc (a := p - ε) (b := q + ε)) fun _ hw ↦
    unitTrapezoid_eq_zero hε fun h ↦ hw (Ioo_subset_Icc_self h)

/-- Integral bounds for the trapezoidal bump: `q − p ≤ ∫ unitTrapezoid ≤ q − p + 2ε`. -/
theorem integral_unitTrapezoid_bounds {p q ε : ℝ} (hε : 0 < ε) (hpq : p ≤ q) :
    q - p ≤ ∫ w, unitTrapezoid p q ε w ∧ ∫ w, unitTrapezoid p q ε w ≤ q - p + 2 * ε := by
  have hint : Integrable (unitTrapezoid p q ε) :=
    (continuous_unitTrapezoid p q ε).integrable_of_hasCompactSupport
      (hasCompactSupport_unitTrapezoid hε)
  have hI1 := integral_indicator_one (μ := volume) (measurableSet_Icc (a := p) (b := q))
  have hI2 := integral_indicator_one (μ := volume)
    (measurableSet_Icc (a := p - ε) (b := q + ε))
  rw [Real.volume_real_Icc_of_le hpq] at hI1
  rw [Real.volume_real_Icc_of_le (by linarith)] at hI2
  have hint1 : Integrable ((Icc p q).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hint2 : Integrable ((Icc (p - ε) (q + ε)).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  constructor
  · rw [← hI1]
    refine integral_mono hint1 hint fun w ↦ ?_
    by_cases hw : w ∈ Icc p q
    · rw [indicator_of_mem hw, Pi.one_apply, unitTrapezoid_eq_one hε hw]
    · rw [indicator_of_notMem hw]; exact unitTrapezoid_nonneg _ _ _ _
  · have : ∫ w, unitTrapezoid p q ε w ≤ q + ε - (p - ε) := by
      rw [← hI2]
      refine integral_mono hint hint2 fun w ↦ ?_
      by_cases hw : w ∈ Icc (p - ε) (q + ε)
      · rw [indicator_of_mem hw, Pi.one_apply]; exact unitTrapezoid_le_one _ _ _ _
      · rw [indicator_of_notMem hw, unitTrapezoid_eq_zero hε fun h ↦ hw (Ioo_subset_Icc_self h)]
    linarith

/-- Rewriting the indicator of `x₀ < z ≤ x₀ + Tβ` in the rescaled variable `(z − x₀)/T`. -/
theorem indicator_Ioc_add_mul_eq {x₀ T β z : ℝ} (hT : 0 < T) :
    (Ioc x₀ (x₀ + T * β)).indicator (1 : ℝ → ℝ) z =
      (Ioc 0 β).indicator (1 : ℝ → ℝ) ((z - x₀) / T) := by
  have : z ∈ Ioc x₀ (x₀ + T * β) ↔ (z - x₀) / T ∈ Ioc 0 β := by
    simp only [mem_Ioc, lt_div_iff₀ hT, div_le_iff₀ hT, zero_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hz : z ∈ Ioc x₀ (x₀ + T * β)
  · rw [indicator_of_mem hz, indicator_of_mem (this.1 hz)]; rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz (this.2 h))]

/-- The pointwise sandwich behind van der Vaart and Wellner (2023), Lemma 3.13.19 (p. 579):
with `w' = w + O(ε)`, `β = b + O(ε)` and `g' = g₀ + O(ε)`, the product `g' 1{0 < w' ≤ β}`
differs from `g₀ · unitTrapezoid 0 b ε w` by at most `ε V(w) + 2G U(w)`, for the trapezoidal
bumps `V = unitTrapezoid (−1) (b + 2) 1` and
`U = unitTrapezoid (−ε) ε ε + unitTrapezoid (b − 2ε) (b + 2ε) ε`. -/
theorem abs_mul_indicator_sub_le {w w' β b ε g' g₀ G : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hβ : |β - b| ≤ ε) (hw : |w' - w| ≤ ε) (hg : |g' - g₀| ≤ ε)
    (hG : |g₀| ≤ G) :
    |g' * (Ioc 0 β).indicator (1 : ℝ → ℝ) w' - g₀ * unitTrapezoid 0 b ε w| ≤
      ε * unitTrapezoid (-1) (b + 2) 1 w +
        2 * G * (unitTrapezoid (-ε) ε ε w + unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w) := by
  set I : ℝ → ℝ := (Ioc 0 β).indicator (1 : ℝ → ℝ) with hI
  set T := unitTrapezoid 0 b ε w
  set V := unitTrapezoid (-1) (b + 2) 1 w
  set U := unitTrapezoid (-ε) ε ε w + unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w with hU
  rw [abs_le] at hβ hw
  have hI01 : ∀ z, 0 ≤ I z ∧ I z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ Ioc 0 β
    · simp [hI, indicator_of_mem hz]
    · simp [hI, indicator_of_notMem hz]
  have hT01 : 0 ≤ T ∧ T ≤ 1 := ⟨unitTrapezoid_nonneg _ _ _ _, unitTrapezoid_le_one _ _ _ _⟩
  have hU0 : 0 ≤ U := add_nonneg (unitTrapezoid_nonneg _ _ _ _) (unitTrapezoid_nonneg _ _ _ _)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hG
  -- `U ≥ 1` near `0` and near `b`
  have hUnear : |w| ≤ ε ∨ |w - b| ≤ 2 * ε → 1 ≤ U := by
    rintro (h | h)
    · rw [abs_le] at h
      have := unitTrapezoid_eq_one (p := -ε) (q := ε) hε ⟨h.1, h.2⟩
      linarith [unitTrapezoid_nonneg (b - 2 * ε) (b + 2 * ε) ε w]
    · rw [abs_le] at h
      have := unitTrapezoid_eq_one (p := b - 2 * ε) (q := b + 2 * ε) (w := w) hε
        ⟨by linarith, by linarith⟩
      linarith [unitTrapezoid_nonneg (-ε) ε ε w]
  -- (a) `I(w') ≤ V`
  have ha : I w' ≤ V := by
    by_cases hz : w' ∈ Ioc 0 β
    · have : V = 1 := unitTrapezoid_eq_one one_pos ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [this]; exact (hI01 _).2
    · simp only [hI, indicator_of_notMem hz]; exact unitTrapezoid_nonneg _ _ _ _
  -- (b) `|I(w') − I(w)| ≤ U`
  have hb' : |I w' - I w| ≤ U := by
    by_cases h1 : w' ∈ Ioc 0 β <;> by_cases h2 : w ∈ Ioc 0 β
    · simp [hI, indicator_of_mem h1, indicator_of_mem h2, hU0]
    · simp only [hI, indicator_of_mem h1, indicator_of_notMem h2, Pi.one_apply, sub_zero,
        abs_one]
      refine hUnear ?_
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h2
      rcases h2 with h2 | h2
      · left; rw [abs_le]; constructor <;> linarith [h1.1]
      · right; rw [abs_le]; constructor <;> linarith [h1.2]
    · simp only [hI, indicator_of_notMem h1, indicator_of_mem h2, Pi.one_apply, zero_sub,
        abs_neg, abs_one]
      refine hUnear ?_
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h1
      rcases h1 with h1 | h1
      · left; rw [abs_le]; constructor <;> linarith [h2.1]
      · right; rw [abs_le]; constructor <;> linarith [h2.2]
    · simp [hI, indicator_of_notMem h1, indicator_of_notMem h2, hU0]
  -- (c) `|I(w) − T| ≤ U`
  have hc : |I w - T| ≤ U := by
    by_cases hnear : |w| ≤ ε ∨ |w - b| ≤ 2 * ε
    · have h1 := hUnear hnear
      have h2 := hI01 w
      rw [abs_le]; constructor <;> linarith [hT01.1, hT01.2]
    · push Not at hnear
      obtain ⟨hn1, hn2⟩ := hnear
      rw [lt_abs] at hn1 hn2
      rcases hn1 with hn1 | hn1
      · rcases hn2 with hn2 | hn2
        · -- `w > b + 2ε`
          have hIw : I w = 0 := indicator_of_notMem (fun h ↦ by linarith [h.2]) _
          have hTw : T = 0 := unitTrapezoid_eq_zero hε fun h ↦ by linarith [h.2]
          rw [hIw, hTw, sub_zero, abs_zero]; exact hU0
        · -- `ε < w < b − 2ε`
          have hIw : I w = 1 := by
            rw [hI, indicator_of_mem (show w ∈ Ioc 0 β from ⟨by linarith, by linarith⟩)]
            rfl
          have hTw : T = 1 := unitTrapezoid_eq_one hε ⟨by linarith, by linarith⟩
          rw [hIw, hTw, sub_self, abs_zero]; exact hU0
      · -- `w < −ε`
        have hIw : I w = 0 := indicator_of_notMem (fun h ↦ by linarith [h.1]) _
        have hTw : T = 0 := unitTrapezoid_eq_zero hε fun h ↦ by linarith [h.1]
        rw [hIw, hTw, sub_zero, abs_zero]; exact hU0
  -- combine
  have hsplit : g' * I w' - g₀ * T = (g' - g₀) * I w' + g₀ * (I w' - I w) + g₀ * (I w - T) := by
    ring
  rw [hsplit]
  have e1 : |(g' - g₀) * I w'| ≤ ε * V := by
    rw [abs_mul, abs_of_nonneg (hI01 _).1]
    exact mul_le_mul (abs_le.2 ⟨by linarith [(abs_le.1 hg).1], (abs_le.1 hg).2⟩) ha
      (hI01 _).1 hε.le
  have e2 : |g₀ * (I w' - I w)| ≤ G * U := by
    rw [abs_mul]; exact mul_le_mul hG hb' (abs_nonneg _) hG0
  have e3 : |g₀ * (I w - T)| ≤ G * U := by
    rw [abs_mul]; exact mul_le_mul hG hc (abs_nonneg _) hG0
  calc |(g' - g₀) * I w' + g₀ * (I w' - I w) + g₀ * (I w - T)|
      ≤ |(g' - g₀) * I w'| + |g₀ * (I w' - I w)| + |g₀ * (I w - T)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
    _ ≤ ε * V + G * U + G * U := by linarith
    _ = ε * V + 2 * G * U := by ring

/-- A sandwich criterion for convergence: if for every `δ > 0` the sequence `rᵢ` is within `eᵢ`
of a sequence `sᵢ → L_s`, where `eᵢ → L_e` and `|L_s − L| + L_e < δ`, then `rᵢ → L`. -/
private theorem tendsto_of_forall_approx {ι : Type*} {l : Filter ι} {r : ι → ℝ} {L : ℝ}
    (h : ∀ δ > 0, ∃ (s e : ι → ℝ) (Ls Le : ℝ), Tendsto s l (𝓝 Ls) ∧ Tendsto e l (𝓝 Le) ∧
      (∀ᶠ i in l, |r i - s i| ≤ e i) ∧ |Ls - L| + Le < δ) :
    Tendsto r l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨s, e, Ls, Le, hs, he, hrs, hL⟩ := h (δ / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hs (δ / 4) (by positivity),
    Metric.tendsto_nhds.1 he (δ / 4) (by positivity), hrs] with i hsi hei hri
  rw [Real.dist_eq] at hsi hei ⊢
  have h1 := (abs_lt.1 hei).2
  calc |r i - L| = |(r i - s i) + (s i - Ls) + (Ls - L)| := by ring_nf
    _ ≤ |r i - s i| + |s i - Ls| + |Ls - L| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
    _ < δ := by linarith

end Trapezoid
/-! ### Local limits under a weakly continuous conditional law -/

section LocalLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {f : ℝ → ℝ} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

omit [IsProbabilityMeasure P] in
/-- **Support of a weakly continuous conditional law.** If the law of `(X, Y)` is
`f(s) ds ⊗ κ(s, dy)`, `|Y| ≤ M` almost surely, `f` is continuous at `x` with `f x > 0` and `κ`
is weakly continuous at `x`, then `κ(x, ·)` is concentrated on `[-M, M]`. (A version of the
conditional law may fail to be concentrated on `[-M, M]` on a Lebesgue-null set of `s`; weak
continuity removes this freedom at `x`.) -/
theorem ae_abs_le_of_isWeaklyContinuousAt (hX : Measurable X) (hY : Measurable Y)
    (hfm : Measurable f)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {x : ℝ} (hfx : ContinuousAt f x) (hfx0 : 0 < f x) (hκ : IsWeaklyContinuousAt κ x)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) : ∀ᵐ y ∂κ x, |y| ≤ M := by
  set B : Set ℝ := {y | M < |y|} with hB_def
  have hB : MeasurableSet B := measurableSet_lt measurable_const continuous_abs.measurable
  have h1 : ((volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ) (univ ×ˢ B) = 0 := by
    rw [← hlaw, Measure.map_apply (hX.prodMk hY) (MeasurableSet.univ.prod hB)]
    rw [ae_iff] at hYM
    refine measure_mono_null (fun ω hω ↦ ?_) hYM
    simp only [mem_preimage, mem_prod, mem_univ, true_and, hB_def, mem_ofPred_eq] at hω
    simp only [mem_ofPred_eq, not_le]
    exact hω
  rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ,
    lintegral_eq_zero_iff (κ.measurable_coe hB),
    Filter.EventuallyEq, ae_withDensity_iff hfm.ennreal_ofReal] at h1
  have hfreq : ∃ᶠ s in 𝓝 x, κ s B = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    have hV : U ∩ {s | 0 < f s} ∈ 𝓝 x :=
      Filter.inter_mem hU (hfx.eventually (lt_mem_nhds hfx0))
    have hpos := (Measure.measure_pos_of_mem_nhds (μ := volume) hV)
    by_contra hcon
    push Not at hcon
    rw [ae_iff] at h1
    refine hpos.ne' (measure_mono_null (fun s hs ↦ ?_) h1)
    simp only [mem_ofPred_eq, not_imp, Pi.zero_apply]
    exact ⟨by simpa using hs.2, hcon s hs.1⟩
  let d : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ min 1 (max 0 (|y| - M))) (by fun_prop) 1 (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _)
  have hd0 : ∀ y, 0 ≤ d y := fun y ↦ le_min zero_le_one (le_max_left _ _)
  have hdz : ∀ y, |y| ≤ M → d y = 0 := fun y hy ↦ by
    change min 1 (max 0 (|y| - M)) = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hlim : ∫ y, d y ∂κ x = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq (hκ d).tendsto tendsto_const_nhds ?_
    refine hfreq.mono fun s hs ↦ integral_eq_zero_of_ae ?_
    have : ∀ᵐ y ∂κ s, y ∉ B := measure_eq_zero_iff_ae_notMem.1 hs
    filter_upwards [this] with y hy
    simp only [hB_def, mem_ofPred_eq, not_lt] at hy
    exact hdz y hy
  have hae := (integral_eq_zero_iff_of_nonneg hd0 (d.integrable _)).1 hlim
  filter_upwards [hae] with y hy
  have hy' : min 1 (max 0 (|y| - M)) = 0 := hy
  by_contra hcon
  push Not at hcon
  have : 0 < min 1 (max 0 (|y| - M)) :=
    lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  linarith

/-- Change of variables `s = x₀ + T v` on the line. -/
theorem integral_comp_add_mul_eq (K : ℝ → ℝ) (x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, K (x₀ + T * v) = T⁻¹ * ∫ s, K s := by
  have h1 := Measure.integral_comp_mul_left (fun u ↦ K (x₀ + u)) T
  have h2 : ∫ u, K (x₀ + u) = ∫ s, K s := integral_add_left_eq_self (μ := volume) K x₀
  rw [h1, h2, abs_of_pos (inv_pos.2 hT), smul_eq_mul]

/-- **Local limit under a weakly continuous conditional law**, general form (the device of the
proof of van der Vaart and Wellner (2023), Lemma 3.13.19, p. 579: the change of variables
`s = xᵢ + tᵢv` and weak continuity of `κ` at `x`). Let the law of `(X, Y)` be
`f(s) ds ⊗ κ(s, dy)` with `|Y| ≤ M` almost surely, `f` continuous at `x` and `κ` weakly
continuous at `x`. Let `Φᵢ(w, y)` be measurable, bounded by `C` for `|y| ≤ M`, vanishing for
`|w| > R` and `|y| ≤ M` (eventually), and converging uniformly on `ℝ × [−M, M]` to `Φ₀`,
with `Φ₀(w, ·)` continuous. Then for `tᵢ ↓ 0` and `xᵢ → x`,
`tᵢ⁻¹ E Φᵢ((X − xᵢ)/tᵢ, Y) → f(x) ∫ (∫ Φ₀(w, y) dw) κ(x, dy)`.
Only continuity at the single point `x` (of `f` and of `κ`) is used. -/
theorem tendsto_inv_mul_integral_comp_of_isWeaklyContinuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {x : ℝ} (hfx : ContinuousAt f x) (hκ : IsWeaklyContinuousAt κ x)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {Φ : ι → ℝ → ℝ → ℝ} {Φ₀ : ℝ → ℝ → ℝ}
    (hΦm : ∀ i, Measurable (Function.uncurry (Φ i))) (hΦ₀m : Measurable (Function.uncurry Φ₀))
    (hΦ₀c : ∀ w, Continuous (Φ₀ w)) {C R : ℝ}
    (hC : ∀ i w y, |y| ≤ M → |Φ i w y| ≤ C) (hC₀ : ∀ w y, |y| ≤ M → |Φ₀ w y| ≤ C)
    (hR : ∀ᶠ i in l, ∀ w y, |y| ≤ M → R < |w| → Φ i w y = 0)
    (hR₀ : ∀ w y, |y| ≤ M → R < |w| → Φ₀ w y = 0)
    (hΦ : ∀ ε > 0, ∀ᶠ i in l, ∀ w y, |y| ≤ M → |Φ i w y - Φ₀ w y| ≤ ε)
    {t xs : ι → ℝ} (ht : Tendsto t l (𝓝[>] 0)) (hxs : Tendsto xs l (𝓝 x)) :
    Tendsto (fun i ↦ (t i)⁻¹ * ∫ ω, Φ i ((X ω - xs i) / t i) (Y ω) ∂P) l
      (𝓝 (f x * ∫ y, (∫ w, Φ₀ w y) ∂κ x)) := by
  -- constants
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  set c : ℝ → ℝ := fun y ↦ max (-M) (min M y) with hc_def
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc_abs : ∀ y, |c y| ≤ M := fun y ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc_id : ∀ y, |y| ≤ M → c y = y := fun y hy ↦ by
    rw [abs_le] at hy
    simp only [hc_def, min_eq_right hy.2, max_eq_right hy.1]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC₀ 0 (c 0) (hc_abs 0))
  have ht0 : Tendsto t l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin ht
  have htpos : ∀ᶠ i in l, 0 < t i := ht (self_mem_nhdsWithin)
  set μ : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (f s) with hμ
  have : IsProbabilityMeasure (μ ⊗ₘ κ) := by
    rw [← hlaw]; infer_instance
  have hmc : ∀ i (u : ℝ → ℝ), Measurable u → Measurable fun p : ℝ × ℝ ↦ Φ i (u p.1) (c p.2) :=
    fun i u hu ↦ (hΦm i).comp ((hu.comp measurable_fst).prodMk
      (hc_cont.measurable.comp measurable_snd))
  -- the representation after the change of variables `s = xᵢ + tᵢ v`
  let Fi : ι → ℝ → ℝ := fun i v ↦ f (xs i + t i * v) * ∫ y, Φ i v (c y) ∂κ (xs i + t i * v)
  have hrepr : ∀ i, 0 < t i →
      (t i)⁻¹ * ∫ ω, Φ i ((X ω - xs i) / t i) (Y ω) ∂P = ∫ v, Fi i v := by
    intro i hti
    let F : ℝ × ℝ → ℝ := fun p ↦ Φ i ((p.1 - xs i) / t i) (c p.2)
    have hFm : Measurable F := hmc i (fun s ↦ (s - xs i) / t i) (by fun_prop)
    have e1 : ∫ ω, Φ i ((X ω - xs i) / t i) (Y ω) ∂P = ∫ ω, F (X ω, Y ω) ∂P := by
      refine integral_congr_ae (hYM.mono fun ω hω ↦ ?_)
      simp only [F, hc_id _ hω]
    have hFint : Integrable F (μ ⊗ₘ κ) :=
      Integrable.of_bound hFm.aestronglyMeasurable C
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC _ _ _ (hc_abs _))
    rw [e1, ← integral_map (hX.prodMk hY).aemeasurable hFm.aestronglyMeasurable, hlaw,
      Measure.integral_compProd hFint, hμ,
      integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]
    rw [← integral_comp_add_mul_eq _ (xs i) hti]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [Fi, F]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    congr 2
    field_simp
    ring
  -- the limit integrand
  let Finf : ℝ → ℝ := fun v ↦ f x * ∫ y, Φ₀ v (c y) ∂κ x
  have hlimF : Tendsto (fun i ↦ ∫ v, Fi i v) l (𝓝 (∫ v, Finf v)) := by
    obtain ⟨r, hr0, hr⟩ : ∃ r > 0, ∀ s, dist s x < r → f s < f x + 1 :=
      Metric.eventually_nhds_iff.1 (hfx.eventually (gt_mem_nhds (lt_add_one (f x))))
    have hxr : ∀ᶠ i in l, |xs i - x| < r / 2 := by
      filter_upwards [Metric.tendsto_nhds.1 hxs (r / 2) (by positivity)] with i hi
      rwa [Real.dist_eq] at hi
    have htr : ∀ᶠ i in l, t i * (|R| + 1) < r / 2 := by
      have : Tendsto (fun i ↦ t i * (|R| + 1)) l (𝓝 0) := by
        simpa using ht0.mul_const (|R| + 1)
      filter_upwards [Metric.tendsto_nhds.1 this (r / 2) (by positivity)] with i hi
      rw [Real.dist_eq, sub_zero] at hi
      exact (le_abs_self _).trans_lt hi
    let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ (f x + 1) * C
    have hbnd : Integrable bnd volume :=
      (integrableOn_const (C := (f x + 1) * C)
        (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbnd ?_
    · refine Eventually.of_forall fun i ↦ ?_
      have hs : Measurable fun v : ℝ ↦ xs i + t i * v := by fun_prop
      have hin : StronglyMeasurable fun v ↦ ∫ y, Φ i v (c y) ∂(κ.comap _ hs) v :=
        StronglyMeasurable.integral_kernel_prod_right
          (hmc i id measurable_id).stronglyMeasurable
      exact ((hfm.comp hs).aestronglyMeasurable).mul hin.aestronglyMeasurable
    · filter_upwards [hR, hxr, htr, htpos] with i hRi hxi hti htp
      refine Eventually.of_forall fun v ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hv : |v| ≤ R
      · have hmem : v ∈ Icc (-R) R := abs_le.1 hv
        simp only [bnd, indicator_of_mem hmem]
        have hR0 : |v| ≤ |R| := hv.trans (le_abs_self _)
        have hdist : dist (xs i + t i * v) x < r := by
          rw [Real.dist_eq]
          have h1 : |t i * v| ≤ t i * (|R| + 1) := by
            rw [abs_mul, abs_of_pos htp]
            exact mul_le_mul_of_nonneg_left (by linarith) htp.le
          calc |xs i + t i * v - x| = |(xs i - x) + t i * v| := by ring_nf
            _ ≤ |xs i - x| + |t i * v| := abs_add_le _ _
            _ < r := by linarith
        have hf1 := hr _ hdist
        have hint : |∫ y, Φ i v (c y) ∂κ (xs i + t i * v)| ≤ C := by
          have := norm_integral_le_of_norm_le_const (μ := κ (xs i + t i * v)) (C := C)
            (f := fun y ↦ Φ i v (c y))
            (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hC _ _ _ (hc_abs y))
          simpa [Real.norm_eq_abs] using this
        simp only [Fi]
        rw [abs_mul, abs_of_nonneg (hf0 _)]
        exact mul_le_mul hf1.le hint (abs_nonneg _) (by linarith [hf0 x])
      · have hnmem : v ∉ Icc (-R) R := fun h ↦ hv (abs_le.2 h)
        simp only [bnd, indicator_of_notMem hnmem]
        have : ∫ y, Φ i v (c y) ∂κ (xs i + t i * v) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [Pi.zero_apply, hRi v (c y) (hc_abs y) (lt_of_not_ge hv)]
        simp only [Fi, this, mul_zero, abs_zero, le_refl]
    · refine Eventually.of_forall fun v ↦ ?_
      have hsv : Tendsto (fun i ↦ xs i + t i * v) l (𝓝 x) := by
        simpa using hxs.add (ht0.mul_const v)
      let Ψ₀ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y ↦ Φ₀ v (c y)) ((hΦ₀c v).comp hc_cont) C
        (fun y ↦ by rw [Real.norm_eq_abs]; exact hC₀ _ _ (hc_abs y))
      have huni : ∀ ε > 0, ∀ᶠ i in l, ∀ y, |Φ i v (c y) - Ψ₀ y| ≤ ε := by
        intro ε hε
        filter_upwards [hΦ ε hε] with i hi y
        exact hi v (c y) (hc_abs y)
      have hmeas : ∀ i, Measurable fun y ↦ Φ i v (c y) := fun i ↦
        (hΦm i).comp (f := fun y ↦ (v, c y)) (measurable_const.prodMk hc_cont.measurable)
      exact (hfx.tendsto.comp hsv).mul
        (hκ.tendsto_integral_of_tendstoUniformly hsv hmeas Ψ₀ huni)
  -- identification of the limit
  have hident : ∫ v, Finf v = f x * ∫ y, (∫ w, Φ₀ w y) ∂κ x := by
    have hint : Integrable (Function.uncurry fun v y ↦ Φ₀ v (c y)) (volume.prod (κ x)) := by
      have hInd : Integrable ((Icc (-R) R).indicator fun _ ↦ C) volume :=
        (integrableOn_const (C := C) (by simp [Real.volume_Icc])).integrable_indicator
          measurableSet_Icc
      refine Integrable.mono' (hInd.mul_prod (integrable_const (1 : ℝ)))
        (hΦ₀m.comp (measurable_fst.prodMk
          (hc_cont.measurable.comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, mul_one, Real.norm_eq_abs]
      by_cases hv : |p.1| ≤ R
      · rw [indicator_of_mem (show p.1 ∈ Icc (-R) R from abs_le.1 hv)]
        exact hC₀ _ _ (hc_abs _)
      · rw [indicator_of_notMem (show p.1 ∉ Icc (-R) R from fun h ↦ hv (abs_le.2 h)),
          hR₀ p.1 _ (hc_abs _) (lt_of_not_ge hv), abs_zero]
    have h1 : ∫ v, Finf v = f x * ∫ y, (∫ w, Φ₀ w (c y)) ∂κ x := by
      simp only [Finf]
      rw [integral_const_mul, integral_integral_swap hint]
    rw [h1]
    rcases (hf0 x).eq_or_lt with hfx0 | hfx0
    · rw [← hfx0, zero_mul, zero_mul]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_abs_le_of_isWeaklyContinuousAt hX hY hfm hlaw hfx hfx0 hκ hYM]
        with y hy
      rw [hc_id y hy]
  rw [hident] at hlimF
  exact hlimF.congr' (htpos.mono fun i hi ↦ (hrepr i hi).symm)

/-- **Local limit under a weakly continuous conditional law** (the first step of the proof of
van der Vaart and Wellner (2023), Lemma 3.13.19, p. 579, with the indicator replaced by a
continuous compactly supported `φ`). Let the law of `(X, Y)` be `f(s) ds ⊗ κ(s, dy)` with
`|Y| ≤ M` almost surely, `f` continuous at `x` and `κ` weakly continuous at `x`. Then for every
continuous `g`, every continuous compactly supported `φ`, `tᵢ ↓ 0`, `xᵢ → x` and `aᵢ → a`,
`tᵢ⁻¹ E[g(Y) φ((X − xᵢ)/tᵢ + aᵢY)] → f(x) ∫ g dκ(x, ·) ∫ φ`.
Only continuity at the single point `x` (of `f` and of `κ`) is used. -/
theorem tendsto_inv_mul_integral_of_isWeaklyContinuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {x : ℝ} (hfx : ContinuousAt f x) (hκ : IsWeaklyContinuousAt κ x)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {g φ : ℝ → ℝ} (hg : Continuous g)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {t xs as : ι → ℝ} {a : ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hxs : Tendsto xs l (𝓝 x)) (has : Tendsto as l (𝓝 a)) :
    Tendsto (fun i ↦ (t i)⁻¹ * ∫ ω, g (Y ω) * φ ((X ω - xs i) / t i + as i * Y ω) ∂P) l
      (𝓝 (f x * (∫ y, g y ∂κ x) * ∫ w, φ w)) := by
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  obtain ⟨G, hG⟩ : ∃ G, ∀ y, |y| ≤ M → |g y| ≤ G := by
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hg.continuousOn
    exact ⟨G, fun y hy ↦ by simpa [Real.norm_eq_abs] using hG y (abs_le.1 hy)⟩
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (by simpa using hM))
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hC' : ∀ w, |φ w| ≤ C := fun w ↦ by simpa [Real.norm_eq_abs] using hC w
  obtain ⟨R, hR⟩ : ∃ R, ∀ w, R < |w| → φ w = 0 := by
    obtain ⟨R, hR⟩ := (show IsCompact (tsupport φ) from hφc).isBounded.subset_closedBall 0
    refine ⟨R, fun w hw ↦ ?_⟩
    by_contra h
    have := hR (subset_tsupport _ h)
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hgφ : ∀ y w, |y| ≤ M → |g y * φ w| ≤ G * C := fun y w hy ↦ by
    rw [abs_mul]
    exact mul_le_mul (hG _ hy) (hC' w) (abs_nonneg _) hG0
  have hvan : ∀ (A b' w y : ℝ), |b'| ≤ A → |y| ≤ M → R + A * M < |w| → φ (w + b' * y) = 0 := by
    intro A b' w y hb' hy hw
    refine hR _ ?_
    have h1 : |b' * y| ≤ A * M := by
      rw [abs_mul]; exact mul_le_mul hb' hy (abs_nonneg _) ((abs_nonneg _).trans hb')
    have h2 : |w| ≤ |w + b' * y| + |b' * y| := by
      have := abs_sub (w + b' * y) (b' * y)
      simp only [add_sub_cancel_right] at this
      exact this
    linarith
  set A : ℝ := max |a| (|a| + 1) with hA_def
  have hAa : |a| ≤ A := le_max_left _ _
  have hAev : ∀ᶠ i in l, |as i| ≤ A := by
    filter_upwards [Metric.tendsto_nhds.1 has 1 one_pos] with i hi
    rw [Real.dist_eq] at hi
    have := abs_sub_abs_le_abs_sub (as i) a
    have : |a| + 1 ≤ A := le_max_right _ _
    linarith
  have key := tendsto_inv_mul_integral_comp_of_isWeaklyContinuousAt (l := l) hX hY hfm hf0 hlaw
    hfx hκ hYM (Φ := fun i w y ↦ g y * φ (w + as i * y)) (Φ₀ := fun w y ↦ g y * φ (w + a * y))
    (fun i ↦ by apply Continuous.measurable; fun_prop) (by apply Continuous.measurable; fun_prop)
    (fun w ↦ by fun_prop) (C := G * C) (R := R + A * M)
    (fun i w y hy ↦ hgφ _ _ hy) (fun w y hy ↦ hgφ _ _ hy)
    (by
      filter_upwards [hAev] with i hi w y hy hw
      simp only [hvan A (as i) w y hi hy hw, mul_zero])
    (fun w y hy hw ↦ by simp only [hvan A a w y hAa hy hw, mul_zero])
    (by
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
        (hφc.uniformContinuous_of_continuous hφ) (ε / (G + 1)) (by positivity)
      filter_upwards [Metric.tendsto_nhds.1 has (δ / (M + 1)) (by positivity)] with i hi
      intro w y hy
      rw [Real.dist_eq] at hi
      have hd : dist (w + as i * y) (w + a * y) < δ := by
        rw [Real.dist_eq]
        calc |w + as i * y - (w + a * y)| = |as i - a| * |y| := by
              rw [← abs_mul]; ring_nf
          _ ≤ δ / (M + 1) * M := mul_le_mul hi.le hy (abs_nonneg _) (by positivity)
          _ < δ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith
      have h2 := hδ hd
      rw [Real.dist_eq] at h2
      show |g y * φ (w + as i * y) - g y * φ (w + a * y)| ≤ ε
      rw [← mul_sub, abs_mul]
      calc |g y| * |φ (w + as i * y) - φ (w + a * y)| ≤ G * (ε / (G + 1)) :=
            mul_le_mul (hG _ hy) h2.le (abs_nonneg _) hG0
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith)
    ht hxs
  have hlim : ∫ y, (∫ w, g y * φ (w + a * y)) ∂κ x = (∫ y, g y ∂κ x) * ∫ w, φ w := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    show ∫ w, g y * φ (w + a * y) = g y * ∫ w, φ w
    rw [integral_const_mul, integral_add_right_eq_self (μ := volume) φ (a * y)]
  rw [hlim, ← mul_assoc] at key
  exact key

/-- **Lemma 3.13.19** (van der Vaart and Wellner (2023), p. 579). Let `X, Y, Yₜ` be real random
variables with:
(i) `X` has a Lebesgue density `f`, continuous at `x`;
(ii) `‖Yₜ − Y‖_∞ → 0` and `‖Y‖_∞ ≤ M < ∞`;
(iii) a regular version `κ` of `𝓛(Y | X = s)` is weakly continuous at `s = x`.
Then for every continuous `g` and all `tᵢ ↓ 0`, `xᵢ → x`, `aᵢ → a`, `bᵢ → b ≥ 0`,
`tᵢ⁻¹ E[g(Yₜ) 1{xᵢ < X + tᵢaᵢYₜ ≤ xᵢ + tᵢbᵢ}] → b E(g(Y) | X = x) f(x)`.

Hypothesis (iii) is that the joint law of `(X, Y)` is `f(s) ds ⊗ κ(s, dy)`. Deviations from the
book: continuity of `f` and weak continuity of `κ` are assumed only at the point `x` (the book
assumes both everywhere); the parameters run along an arbitrary countably generated filter
(the book: `t ↓ 0`); `bᵢ` need not be nonnegative, only its limit `b`. The right side of the
book's display reads `b ∫ g(y) E(g(Y) | X = x) f(x)`, a misprint for `b E(g(Y) | X = x) f(x)`
(the value obtained at the end of its proof). The book's proof shows `t⁻¹P(xₜ < X + taₜY < xₜ +
tcₜ) → c f(x)` (strict inequalities); the endpoints carry probability `o(t)`, so the choice of
`<` or `≤` is immaterial. -/
theorem tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {x : ℝ} (hfx : ContinuousAt f x) (hκ : IsWeaklyContinuousAt κ x)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {Yt : ι → Ω → ℝ} (hYt : ∀ i, Measurable (Yt i))
    (hYtY : ∀ ρ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂P, |Yt i ω - Y ω| ≤ ρ)
    {g : ℝ → ℝ} (hg : Continuous g) {t xs as bs : ι → ℝ} {a b : ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hxs : Tendsto xs l (𝓝 x)) (has : Tendsto as l (𝓝 a))
    (hbs : Tendsto bs l (𝓝 b)) (hb : 0 ≤ b) :
    Tendsto (fun i ↦ (t i)⁻¹ * ∫ ω, g (Yt i ω) *
        (Ioc (xs i) (xs i + t i * bs i)).indicator 1 (X ω + t i * as i * Yt i ω) ∂P) l
      (𝓝 (b * (∫ y, g y ∂κ x) * f x)) := by
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  obtain ⟨G, hG⟩ : ∃ G, ∀ y, |y| ≤ M + 1 → |g y| ≤ G := by
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := -(M + 1)) (b := M + 1)).exists_bound_of_continuousOn
      hg.continuousOn
    exact ⟨G, fun y hy ↦ by simpa [Real.norm_eq_abs] using hG y (abs_le.1 hy)⟩
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (by simp; linarith))
  set Γ : ℝ := |∫ y, g y ∂κ x| with hΓ
  set A : ℝ := |a| + 1 with hA_def
  have hA1 : 1 ≤ A := by simp [hA_def]
  have hAev : ∀ᶠ i in l, |as i| ≤ A := by
    filter_upwards [Metric.tendsto_nhds.1 has 1 one_pos] with i hi
    rw [Real.dist_eq] at hi
    have := abs_sub_abs_le_abs_sub (as i) a
    linarith
  have htpos : ∀ᶠ i in l, 0 < t i := ht self_mem_nhdsWithin
  have hUC := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(M + 1)) (b := M + 1)).uniformContinuousOn_of_continuous
      hg.continuousOn)
  have hfx0 := hf0 x
  refine tendsto_of_forall_approx fun δ hδ ↦ ?_
  set K : ℝ := f x * (2 * Γ + b + 5 + 20 * G) + 1 with hK_def
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hfx0 (by positivity)) one_pos
  set ε : ℝ := min (1 / 2) (δ / (2 * K)) with hε_def
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεK : ε * K ≤ δ / 2 := by
    have : ε ≤ δ / (2 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := hUC ε hε
  set ρ : ℝ := min (ρ₀ / 2) (min 1 (ε / A)) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρA : A * ρ ≤ ε := by
    have : ρ ≤ ε / A := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hρρ₀ : ρ < ρ₀ := (min_le_left _ _).trans_lt (by linarith)
  -- the approximating functions
  let φe : ℝ → ℝ := fun w ↦ ε * unitTrapezoid (-1) (b + 2) 1 w +
    2 * G * (unitTrapezoid (-ε) ε ε w + unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w)
  have hφe_cont : Continuous φe := by
    have := continuous_unitTrapezoid (-1) (b + 2) 1
    have := continuous_unitTrapezoid (-ε) ε ε
    have := continuous_unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε
    fun_prop
  have hφe_supp : HasCompactSupport φe := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := b + 3)) fun w hw ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hw
    have h1 : unitTrapezoid (-1) (b + 2) 1 w = 0 := unitTrapezoid_eq_zero one_pos fun h ↦ by
      rcases hw with hw | hw <;> linarith [h.1, h.2]
    have h2 : unitTrapezoid (-ε) ε ε w = 0 := unitTrapezoid_eq_zero hε fun h ↦ by
      rcases hw with hw | hw <;> linarith [h.1, h.2]
    have h3 : unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w = 0 := unitTrapezoid_eq_zero hε fun h ↦ by
      rcases hw with hw | hw <;> linarith [h.1, h.2]
    simp only [φe, h1, h2, h3]; ring
  have hint_tr : ∀ p q e : ℝ, 0 < e → Integrable (unitTrapezoid p q e) := fun p q e he ↦
    (continuous_unitTrapezoid p q e).integrable_of_hasCompactSupport
      (hasCompactSupport_unitTrapezoid he)
  have hφe_int : ∫ w, φe w ≤ ε * (b + 5) + 2 * G * (4 * ε + 6 * ε) := by
    have i1 := (integral_unitTrapezoid_bounds (p := -1) (q := b + 2) one_pos (by linarith)).2
    have i2 := (integral_unitTrapezoid_bounds (p := -ε) (q := ε) hε (by linarith)).2
    have i3 := (integral_unitTrapezoid_bounds (p := b - 2 * ε) (q := b + 2 * ε) hε (by linarith)).2
    simp only [φe]
    have j1 : Integrable (fun w ↦ ε * unitTrapezoid (-1) (b + 2) 1 w) :=
      (hint_tr _ _ _ one_pos).const_mul _
    have j2 : Integrable (fun w ↦ 2 * G * (unitTrapezoid (-ε) ε ε w +
        unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w)) :=
      ((hint_tr _ _ _ hε).add (hint_tr _ _ _ hε)).const_mul _
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_add (hint_tr _ _ _ hε) (hint_tr _ _ _ hε)]
    have : 0 ≤ 2 * G := by positivity
    have e1 : ε * ∫ w, unitTrapezoid (-1) (b + 2) 1 w ≤ ε * (b + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    have e2 : 2 * G * ((∫ w, unitTrapezoid (-ε) ε ε w) +
        ∫ w, unitTrapezoid (b - 2 * ε) (b + 2 * ε) ε w) ≤ 2 * G * (4 * ε + 6 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) this
    linarith
  have hT := integral_unitTrapezoid_bounds (p := 0) (q := b) hε hb
  refine ⟨fun i ↦ (t i)⁻¹ * ∫ ω, g (Y ω) *
      unitTrapezoid 0 b ε ((X ω - xs i) / t i + as i * Y ω) ∂P,
    fun i ↦ (t i)⁻¹ * ∫ ω, (fun _ ↦ (1 : ℝ)) (Y ω) * φe ((X ω - xs i) / t i + as i * Y ω) ∂P,
    f x * (∫ y, g y ∂κ x) * ∫ w, unitTrapezoid 0 b ε w,
    f x * (∫ y, (fun _ ↦ (1 : ℝ)) y ∂κ x) * ∫ w, φe w,
    tendsto_inv_mul_integral_of_isWeaklyContinuousAt hX hY hfm hf0 hlaw hfx hκ hYM hg
      (continuous_unitTrapezoid 0 b ε) (hasCompactSupport_unitTrapezoid hε) ht hxs has,
    tendsto_inv_mul_integral_of_isWeaklyContinuousAt hX hY hfm hf0 hlaw hfx hκ hYM
      continuous_const hφe_cont hφe_supp ht hxs has, ?_, ?_⟩
  · -- the pointwise sandwich, integrated
    filter_upwards [hAev, htpos, Metric.tendsto_nhds.1 hbs ε hε, hYtY ρ hρ] with i hAi htp hbi hYi
    rw [Real.dist_eq] at hbi
    have hgYt : ∀ᵐ ω ∂P, |g (Yt i ω)| ≤ G := by
      filter_upwards [hYM, hYi] with ω h1 h2
      refine hG _ ?_
      have := abs_sub_abs_le_abs_sub (Yt i ω) (Y ω)
      linarith
    have hgY : ∀ᵐ ω ∂P, |g (Y ω)| ≤ G := by
      filter_upwards [hYM] with ω h1
      exact hG _ (by linarith)
    have hmA : Measurable fun ω ↦ g (Yt i ω) *
        (Ioc (xs i) (xs i + t i * bs i)).indicator 1 (X ω + t i * as i * Yt i ω) :=
      (hg.measurable.comp (hYt i)).mul ((measurable_one.indicator measurableSet_Ioc).comp
        (hX.add (measurable_const.mul (hYt i))))
    have hmB : Measurable fun ω ↦ g (Y ω) * unitTrapezoid 0 b ε ((X ω - xs i) / t i + as i * Y ω) :=
      (hg.measurable.comp hY).mul ((continuous_unitTrapezoid 0 b ε).measurable.comp
        (((hX.sub measurable_const).div_const _).add (measurable_const.mul hY)))
    have hmE : Measurable fun ω ↦ (fun _ ↦ (1 : ℝ)) (Y ω) *
        φe ((X ω - xs i) / t i + as i * Y ω) :=
      measurable_const.mul (hφe_cont.measurable.comp
        (((hX.sub measurable_const).div_const _).add (measurable_const.mul hY)))
    have hIA : Integrable (fun ω ↦ g (Yt i ω) *
        (Ioc (xs i) (xs i + t i * bs i)).indicator 1 (X ω + t i * as i * Yt i ω)) P := by
      refine Integrable.of_bound hmA.aestronglyMeasurable G ?_
      filter_upwards [hgYt] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      have : |(Ioc (xs i) (xs i + t i * bs i)).indicator (1 : ℝ → ℝ)
          (X ω + t i * as i * Yt i ω)| ≤ 1 := by
        by_cases h : X ω + t i * as i * Yt i ω ∈ Ioc (xs i) (xs i + t i * bs i)
        · simp [indicator_of_mem h]
        · simp [indicator_of_notMem h]
      calc _ ≤ G * 1 := mul_le_mul hω this (abs_nonneg _) hG0
        _ = G := mul_one G
    have hIB : Integrable (fun ω ↦ g (Y ω) *
        unitTrapezoid 0 b ε ((X ω - xs i) / t i + as i * Y ω)) P := by
      refine Integrable.of_bound hmB.aestronglyMeasurable G ?_
      filter_upwards [hgY] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitTrapezoid_nonneg _ _ _ _)]
      calc _ ≤ G * 1 :=
            mul_le_mul hω (unitTrapezoid_le_one _ _ _ _) (unitTrapezoid_nonneg _ _ _ _) hG0
        _ = G := mul_one G
    have hIE : Integrable (fun ω ↦ (fun _ ↦ (1 : ℝ)) (Y ω) *
        φe ((X ω - xs i) / t i + as i * Y ω)) P := by
      obtain ⟨Cφ, hCφ⟩ := hφe_cont.bounded_above_of_compact_support hφe_supp
      refine Integrable.of_bound hmE.aestronglyMeasurable Cφ (Eventually.of_forall fun ω ↦ ?_)
      simpa using hCφ _
    have hpt : ∀ᵐ ω ∂P, |g (Yt i ω) *
        (Ioc (xs i) (xs i + t i * bs i)).indicator 1 (X ω + t i * as i * Yt i ω) -
        g (Y ω) * unitTrapezoid 0 b ε ((X ω - xs i) / t i + as i * Y ω)| ≤
        (fun _ ↦ (1 : ℝ)) (Y ω) * φe ((X ω - xs i) / t i + as i * Y ω) := by
      filter_upwards [hYM, hYi] with ω h1 h2
      have hYt1 : |Yt i ω| ≤ M + 1 := by
        have := abs_sub_abs_le_abs_sub (Yt i ω) (Y ω)
        linarith
      rw [indicator_Ioc_add_mul_eq htp]
      have heq : (X ω + t i * as i * Yt i ω - xs i) / t i =
          (X ω - xs i) / t i + as i * Yt i ω := by
        field_simp; ring
      rw [heq, one_mul]
      refine abs_mul_indicator_sub_le hε hε2 (abs_le.2 ⟨by linarith [(abs_lt.1 hbi).1],
        by linarith [(abs_lt.1 hbi).2]⟩) ?_ ?_ (hG _ (by linarith))
      · have : (X ω - xs i) / t i + as i * Yt i ω - ((X ω - xs i) / t i + as i * Y ω) =
            as i * (Yt i ω - Y ω) := by ring
        rw [this, abs_mul]
        calc |as i| * |Yt i ω - Y ω| ≤ A * ρ := mul_le_mul hAi h2 (abs_nonneg _) (by linarith)
          _ ≤ ε := hρA
      · have hd : dist (Yt i ω) (Y ω) < ρ₀ := by
          rw [Real.dist_eq]; linarith
        have := hρ₀' (Yt i ω) (abs_le.1 hYt1) (Y ω) (abs_le.1 (by linarith)) hd
        rw [Real.dist_eq] at this
        exact this.le
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 htp), ← integral_sub hIA hIB]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 htp).le
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hIA.sub hIB).abs hIE hpt)
  · -- the error budget
    have h1 : ∫ y, (fun _ ↦ (1 : ℝ)) y ∂κ x = 1 := by simp
    rw [h1, mul_one]
    have hLs : |f x * (∫ y, g y ∂κ x) * (∫ w, unitTrapezoid 0 b ε w) - b * (∫ y, g y ∂κ x) * f x|
        ≤ f x * Γ * (2 * ε) := by
      have key : ∀ IT IG : ℝ, b - 0 ≤ IT → IT ≤ b - 0 + 2 * ε →
          |f x * IG * IT - b * IG * f x| ≤ f x * |IG| * (2 * ε) := by
        intro IT IG h1 h2
        have : f x * IG * IT - b * IG * f x = f x * IG * (IT - b) := by ring
        rw [this, abs_mul, abs_mul, abs_of_nonneg hfx0]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_le]; constructor <;> linarith
      exact key _ (∫ y, g y ∂κ x) hT.1 hT.2
    have hLe : f x * ∫ w, φe w ≤ f x * (ε * (b + 5) + 2 * G * (4 * ε + 6 * ε)) :=
      mul_le_mul_of_nonneg_left hφe_int hfx0
    have : f x * Γ * (2 * ε) + f x * (ε * (b + 5) + 2 * G * (4 * ε + 6 * ε)) =
        ε * (K - 1) := by
      rw [hK_def]; ring
    calc _ ≤ f x * Γ * (2 * ε) + f x * (ε * (b + 5) + 2 * G * (4 * ε + 6 * ε)) :=
          add_le_add hLs hLe
      _ = ε * (K - 1) := this
      _ < δ := by rw [mul_sub, mul_one]; linarith

/-! ### Derivative of the distribution function of `X + tYₜ` -/

/-- The **ramp** `z ↦ min 1 (max 0 (1 + z/ε))`: `0` on `(−∞, −ε]`, `1` on `[0, ∞)`, linear in
between; the continuous function `χ_{s,u}` of the proof of van der Vaart and Wellner (2023),
Lemma 3.13.18 (p. 578), in the rescaled variable. -/
noncomputable def unitRamp (ε z : ℝ) : ℝ := min 1 (max 0 (1 + z / ε))

theorem continuous_unitRamp (ε : ℝ) : Continuous (unitRamp ε) := by
  unfold unitRamp; fun_prop

theorem unitRamp_nonneg (ε z : ℝ) : 0 ≤ unitRamp ε z := le_min zero_le_one (le_max_left _ _)

theorem unitRamp_le_one (ε z : ℝ) : unitRamp ε z ≤ 1 := min_le_left _ _

theorem unitRamp_eq_one {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) : unitRamp ε z = 1 := by
  unfold unitRamp
  rw [max_eq_right (by positivity), min_eq_left (le_add_of_nonneg_right (by positivity))]

theorem unitRamp_eq_zero {ε z : ℝ} (hε : 0 < ε) (hz : z ≤ -ε) : unitRamp ε z = 0 := by
  unfold unitRamp
  have : 1 + z / ε ≤ 0 := by
    rw [← le_neg_iff_add_nonpos_left, div_le_iff₀ hε]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

/-- Vanishing of `unitRamp(w + y) − unitRamp(w)` for `|w| > |y| + ε`. -/
theorem unitRamp_add_sub_unitRamp_eq_zero {ε w y : ℝ} (hε : 0 < ε) (hw : |y| + ε < |w|) :
    unitRamp ε (w + y) - unitRamp ε w = 0 := by
  have hy := abs_le.1 (le_refl |y|)
  rcases lt_abs.1 hw with h | h
  · rw [unitRamp_eq_one hε (by linarith [neg_abs_le y]),
      unitRamp_eq_one hε (by linarith [abs_nonneg y]), sub_self]
  · rw [unitRamp_eq_zero hε (by linarith [le_abs_self y]), unitRamp_eq_zero hε (by linarith),
      sub_self]

/-- `∫ (unitRamp(w + y) − unitRamp(w)) dw = y`. -/
theorem integral_unitRamp_add_sub_unitRamp {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ w, (unitRamp ε (w + y) - unitRamp ε w) = y := by
  set L : ℝ := |y| + ε + 1 with hL
  have hc := continuous_unitRamp ε
  have hzero : ∀ w ∉ Icc (-L) L, unitRamp ε (w + y) - unitRamp ε w = 0 := fun w hw ↦ by
    refine unitRamp_add_sub_unitRamp_eq_zero hε ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with hw | hw
    · linarith [neg_le_abs w]
    · linarith [le_abs_self w]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [abs_nonneg y]),
    intervalIntegral.integral_sub
      ((show Continuous fun w ↦ unitRamp ε (w + y) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (unitRamp ε) y]
  have hadd : (∫ w in -L + y..L + y, unitRamp ε w) - ∫ w in -L..L, unitRamp ε w =
      (∫ w in L..L + y, unitRamp ε w) - ∫ w in -L..-L + y, unitRamp ε w := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-L + y) (-L))
      (hc.intervalIntegrable (μ := volume) (-L) (L + y))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-L) L)
      (hc.intervalIntegrable (μ := volume) L (L + y))
    have h3 := intervalIntegral.integral_symm (μ := volume) (f := unitRamp ε) (-L) (-L + y)
    linarith
  have hup : ∫ w in L..L + y, unitRamp ε w = y := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) (fun w hw ↦ ?_)]
    · simp
    · refine unitRamp_eq_one hε ?_
      have := (Set.mem_uIcc.1 hw)
      rcases this with h | h
      · linarith [h.1, abs_nonneg y]
      · linarith [h.1, neg_abs_le y]
  have hlow : ∫ w in -L..-L + y, unitRamp ε w = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun w hw ↦ ?_)]
    · simp
    · refine unitRamp_eq_zero hε ?_
      rcases Set.mem_uIcc.1 hw with h | h
      · linarith [h.2, le_abs_self y]
      · linarith [h.2, abs_nonneg y]
  rw [hadd, hup, hlow, sub_zero]

/-- The pointwise sandwich for the distribution function: with `|y' − y| ≤ ε`,
`|1{0 < w + y'} − 1{0 < w} − (unitRamp(w + y) − unitRamp(w))| ≤ T₁(w + y) + T₂(w)` for the
trapezoidal bumps `T₁ = unitTrapezoid (−ε) ε ε` and `T₂ = unitTrapezoid (−ε) 0 ε`. -/
theorem abs_indicator_sub_unitRamp_le {ε w y y' : ℝ} (hε : 0 < ε) (hy : |y' - y| ≤ ε) :
    |((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (w + y') - (Ioi (0 : ℝ)).indicator 1 w) -
        (unitRamp ε (w + y) - unitRamp ε w)| ≤
      unitTrapezoid (-ε) ε ε (w + y) + unitTrapezoid (-ε) 0 ε w := by
  rw [abs_le] at hy
  have hI : ∀ z, (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) z = if 0 < z then 1 else 0 := fun z ↦ by
    by_cases h : 0 < z
    · rw [indicator_of_mem (show z ∈ Ioi 0 from h)]; split_ifs; rfl
    · rw [indicator_of_notMem (show z ∉ Ioi 0 from h)]; split_ifs; rfl
  have e1 : |(Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (w + y') - unitRamp ε (w + y)| ≤
      unitTrapezoid (-ε) ε ε (w + y) := by
    rw [hI]
    by_cases hn : |w + y| ≤ ε
    · rw [unitTrapezoid_eq_one hε (abs_le.1 hn)]
      have := unitRamp_nonneg ε (w + y); have := unitRamp_le_one ε (w + y)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rcases lt_abs.1 (lt_of_not_ge hn) with h | h
      · rw [unitRamp_eq_one hε (by linarith)]
        split_ifs with h'
        · rw [sub_self, abs_zero]; exact unitTrapezoid_nonneg _ _ _ _
        · exfalso; linarith
      · rw [unitRamp_eq_zero hε (by linarith)]
        split_ifs with h'
        · exfalso; linarith
        · rw [sub_self, abs_zero]; exact unitTrapezoid_nonneg _ _ _ _
  have e2 : |(Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) w - unitRamp ε w| ≤ unitTrapezoid (-ε) 0 ε w := by
    rw [hI]
    by_cases hn : w ∈ Icc (-ε) 0
    · rw [unitTrapezoid_eq_one hε hn]
      have := unitRamp_nonneg ε w; have := unitRamp_le_one ε w
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rw [mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with h | h
      · rw [unitRamp_eq_zero hε h.le]
        split_ifs with h'
        · exfalso; linarith
        · rw [sub_self, abs_zero]; exact unitTrapezoid_nonneg _ _ _ _
      · rw [unitRamp_eq_one hε h.le]
        split_ifs with h'
        · rw [sub_self, abs_zero]; exact unitTrapezoid_nonneg _ _ _ _
        · exfalso; linarith
  calc _ = |((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (w + y') - unitRamp ε (w + y)) -
        ((Ioi (0 : ℝ)).indicator 1 w - unitRamp ε w)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add e1 e2)

/-- Rewriting the indicator of `x₀ < z` in the rescaled variable `(z − x₀)/T`. -/
theorem indicator_Ioi_eq_div {x₀ T z : ℝ} (hT : 0 < T) :
    (Ioi x₀).indicator (1 : ℝ → ℝ) z = (Ioi 0).indicator (1 : ℝ → ℝ) ((z - x₀) / T) := by
  have : z ∈ Ioi x₀ ↔ (z - x₀) / T ∈ Ioi 0 := by
    simp only [mem_Ioi, div_pos_iff_of_pos_right hT, sub_pos]
  by_cases hz : z ∈ Ioi x₀
  · rw [indicator_of_mem hz, indicator_of_mem (this.1 hz)]; rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz (this.2 h))]

/-- **Derivative of the distribution function along a direction with weakly continuous
conditional law** (the key step of the proof of van der Vaart and Wellner (2023),
Lemma 3.13.18, p. 578). Under the hypotheses of Lemma 3.13.19
(`tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt`), for `tᵢ ↓ 0` and `sᵢ → x`,
`tᵢ⁻¹ (P(sᵢ < X + tᵢYₜ) − P(sᵢ < X)) → E(Y | X = x) f(x)`.
The book proves this (with `≤` in place of `<`, uniformly in `s` on compacta) by comparing the
indicator with the continuous ramp `χ_{s,u}` and applying Lemma 3.13.19 inside an integral over
`v ∈ [0, 1]`; here the ramp difference `unitRamp(w + y) − unitRamp(w)`, whose `w`-integral is
exactly `y`, enters the local limit theorem directly. -/
theorem tendsto_inv_mul_integral_indicator_Ioi_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {x : ℝ} (hfx : ContinuousAt f x) (hκ : IsWeaklyContinuousAt κ x)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {Yt : ι → Ω → ℝ} (hYt : ∀ i, Measurable (Yt i))
    (hYtY : ∀ ρ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂P, |Yt i ω - Y ω| ≤ ρ)
    {t ss : ι → ℝ} (ht : Tendsto t l (𝓝[>] 0)) (hss : Tendsto ss l (𝓝 x)) :
    Tendsto (fun i ↦ (t i)⁻¹ * ∫ ω, ((Ioi (ss i)).indicator 1 (X ω + t i * Yt i ω) -
        (Ioi (ss i)).indicator 1 (X ω)) ∂P) l (𝓝 ((∫ y, y ∂κ x) * f x)) := by
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  have htpos : ∀ᶠ i in l, 0 < t i := ht self_mem_nhdsWithin
  have hfx0 := hf0 x
  refine tendsto_of_forall_approx fun δ hδ ↦ ?_
  set ε : ℝ := min 1 (δ / (2 * (7 * f x + 1))) with hε_def
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ δ / (2 * (7 * f x + 1)) := min_le_right _ _
  have hint_tr : ∀ p q e : ℝ, 0 < e → Integrable (unitTrapezoid p q e) := fun p q e he ↦
    (continuous_unitTrapezoid p q e).integrable_of_hasCompactSupport
      (hasCompactSupport_unitTrapezoid he)
  have hT1 := (integral_unitTrapezoid_bounds (p := -ε) (q := ε) hε (by linarith)).2
  have hT2 := (integral_unitTrapezoid_bounds (p := -ε) (q := 0) hε (by linarith)).2
  have hcr := continuous_unitRamp ε
  have hct1 := continuous_unitTrapezoid (-ε) ε ε
  have hct2 := continuous_unitTrapezoid (-ε) 0 ε
  -- the approximation by ramps
  have hS := tendsto_inv_mul_integral_comp_of_isWeaklyContinuousAt (l := l) hX hY hfm hf0 hlaw
    hfx hκ hYM (Φ := fun _ w y ↦ unitRamp ε (w + y) - unitRamp ε w)
    (Φ₀ := fun w y ↦ unitRamp ε (w + y) - unitRamp ε w)
    (fun _ ↦ by apply Continuous.measurable; fun_prop) (by apply Continuous.measurable; fun_prop)
    (fun w ↦ by fun_prop) (C := 1) (R := M + ε)
    (fun _ w y _ ↦ by
      rw [abs_le]; constructor <;>
        linarith [unitRamp_nonneg ε (w + y), unitRamp_le_one ε (w + y), unitRamp_nonneg ε w,
          unitRamp_le_one ε w])
    (fun w y _ ↦ by
      rw [abs_le]; constructor <;>
        linarith [unitRamp_nonneg ε (w + y), unitRamp_le_one ε (w + y), unitRamp_nonneg ε w,
          unitRamp_le_one ε w])
    (Eventually.of_forall fun _ w y hy hw ↦ unitRamp_add_sub_unitRamp_eq_zero hε (by linarith))
    (fun w y hy hw ↦ unitRamp_add_sub_unitRamp_eq_zero hε (by linarith))
    (fun e he ↦ Eventually.of_forall fun w y _ ↦ by simp [he.le]) ht hss
  -- the error bound
  have hE := tendsto_inv_mul_integral_comp_of_isWeaklyContinuousAt (l := l) hX hY hfm hf0 hlaw
    hfx hκ hYM (Φ := fun _ w y ↦ unitTrapezoid (-ε) ε ε (w + y) + unitTrapezoid (-ε) 0 ε w)
    (Φ₀ := fun w y ↦ unitTrapezoid (-ε) ε ε (w + y) + unitTrapezoid (-ε) 0 ε w)
    (fun _ ↦ by apply Continuous.measurable; fun_prop) (by apply Continuous.measurable; fun_prop)
    (fun w ↦ by fun_prop) (C := 2) (R := M + 2 * ε)
    (fun _ w y _ ↦ by
      rw [abs_le]; constructor <;> linarith [unitTrapezoid_nonneg (-ε) ε ε (w + y),
        unitTrapezoid_le_one (-ε) ε ε (w + y), unitTrapezoid_nonneg (-ε) 0 ε w,
        unitTrapezoid_le_one (-ε) 0 ε w])
    (fun w y _ ↦ by
      rw [abs_le]; constructor <;> linarith [unitTrapezoid_nonneg (-ε) ε ε (w + y),
        unitTrapezoid_le_one (-ε) ε ε (w + y), unitTrapezoid_nonneg (-ε) 0 ε w,
        unitTrapezoid_le_one (-ε) 0 ε w])
    (Eventually.of_forall fun _ w y hy hw ↦ by
      have h1 := unitTrapezoid_eq_zero (p := -ε) (q := ε) (w := w + y) hε fun h ↦ by
        rcases lt_abs.1 hw with hw | hw
        · linarith [h.2, neg_abs_le y]
        · linarith [h.1, le_abs_self y]
      have h2 := unitTrapezoid_eq_zero (p := -ε) (q := 0) (w := w) hε fun h ↦ by
        rcases lt_abs.1 hw with hw | hw
        · linarith [h.2, abs_nonneg y]
        · linarith [h.1, abs_nonneg y]
      simp only [h1, h2, add_zero])
    (fun w y hy hw ↦ by
      have h1 := unitTrapezoid_eq_zero (p := -ε) (q := ε) (w := w + y) hε fun h ↦ by
        rcases lt_abs.1 hw with hw | hw
        · linarith [h.2, neg_abs_le y]
        · linarith [h.1, le_abs_self y]
      have h2 := unitTrapezoid_eq_zero (p := -ε) (q := 0) (w := w) hε fun h ↦ by
        rcases lt_abs.1 hw with hw | hw
        · linarith [h.2, abs_nonneg y]
        · linarith [h.1, abs_nonneg y]
      simp only [h1, h2, add_zero])
    (fun e he ↦ Eventually.of_forall fun w y _ ↦ by simp [he.le]) ht hss
  have hLs : ∫ y, (∫ w, (unitRamp ε (w + y) - unitRamp ε w)) ∂κ x = ∫ y, y ∂κ x :=
    integral_congr_ae (Eventually.of_forall fun y ↦ integral_unitRamp_add_sub_unitRamp hε y)
  have hLe : ∫ y, (∫ w, (unitTrapezoid (-ε) ε ε (w + y) + unitTrapezoid (-ε) 0 ε w)) ∂κ x =
      (∫ w, unitTrapezoid (-ε) ε ε w) + ∫ w, unitTrapezoid (-ε) 0 ε w := by
    have : ∀ y, ∫ w, (unitTrapezoid (-ε) ε ε (w + y) + unitTrapezoid (-ε) 0 ε w) =
        (∫ w, unitTrapezoid (-ε) ε ε w) + ∫ w, unitTrapezoid (-ε) 0 ε w := fun y ↦ by
      rw [integral_add ((hint_tr _ _ _ hε).comp_add_right y) (hint_tr _ _ _ hε),
        integral_add_right_eq_self (μ := volume) (unitTrapezoid (-ε) ε ε) y]
    simp only [this, integral_const, probReal_univ, one_smul]
  rw [hLs] at hS
  rw [hLe] at hE
  refine ⟨_, _, _, _, hS, hE, ?_, ?_⟩
  · filter_upwards [htpos, hYtY ε hε] with i htp hYi
    have hmA : Measurable fun ω ↦ (Ioi (ss i)).indicator (1 : ℝ → ℝ) (X ω + t i * Yt i ω) -
        (Ioi (ss i)).indicator 1 (X ω) :=
      ((measurable_one.indicator measurableSet_Ioi).comp
        (hX.add (measurable_const.mul (hYt i)))).sub
        ((measurable_one.indicator measurableSet_Ioi).comp hX)
    have hW : Measurable fun ω ↦ (X ω - ss i) / t i := (hX.sub measurable_const).div_const _
    have hmB : Measurable fun ω ↦
        unitRamp ε ((X ω - ss i) / t i + Y ω) - unitRamp ε ((X ω - ss i) / t i) :=
      (hcr.measurable.comp (hW.add hY)).sub (hcr.measurable.comp hW)
    have hmE : Measurable fun ω ↦ unitTrapezoid (-ε) ε ε ((X ω - ss i) / t i + Y ω) +
        unitTrapezoid (-ε) 0 ε ((X ω - ss i) / t i) :=
      (hct1.measurable.comp (hW.add hY)).add (hct2.measurable.comp hW)
    have hind : ∀ (S : Set ℝ) z, |S.indicator (1 : ℝ → ℝ) z| ≤ 1 := fun S z ↦ by
      by_cases h : z ∈ S
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    have hIA : Integrable (fun ω ↦ (Ioi (ss i)).indicator (1 : ℝ → ℝ) (X ω + t i * Yt i ω) -
        (Ioi (ss i)).indicator 1 (X ω)) P :=
      Integrable.of_bound hmA.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 := hind (Ioi (ss i)) (X ω + t i * Yt i ω)
        have h2 := hind (Ioi (ss i)) (X ω)
        exact (abs_sub _ _).trans (by linarith))
    have hIB : Integrable (fun ω ↦ unitRamp ε ((X ω - ss i) / t i + Y ω) -
        unitRamp ε ((X ω - ss i) / t i)) P :=
      Integrable.of_bound hmB.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;>
          linarith [unitRamp_nonneg ε ((X ω - ss i) / t i + Y ω),
            unitRamp_le_one ε ((X ω - ss i) / t i + Y ω), unitRamp_nonneg ε ((X ω - ss i) / t i),
            unitRamp_le_one ε ((X ω - ss i) / t i)])
    have hIE : Integrable (fun ω ↦ unitTrapezoid (-ε) ε ε ((X ω - ss i) / t i + Y ω) +
        unitTrapezoid (-ε) 0 ε ((X ω - ss i) / t i)) P :=
      Integrable.of_bound hmE.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;>
          linarith [unitTrapezoid_nonneg (-ε) ε ε ((X ω - ss i) / t i + Y ω),
            unitTrapezoid_le_one (-ε) ε ε ((X ω - ss i) / t i + Y ω),
            unitTrapezoid_nonneg (-ε) 0 ε ((X ω - ss i) / t i),
            unitTrapezoid_le_one (-ε) 0 ε ((X ω - ss i) / t i)])
    have hpt : ∀ᵐ ω ∂P, |((Ioi (ss i)).indicator (1 : ℝ → ℝ) (X ω + t i * Yt i ω) -
        (Ioi (ss i)).indicator 1 (X ω)) -
        (unitRamp ε ((X ω - ss i) / t i + Y ω) - unitRamp ε ((X ω - ss i) / t i))| ≤
        unitTrapezoid (-ε) ε ε ((X ω - ss i) / t i + Y ω) +
          unitTrapezoid (-ε) 0 ε ((X ω - ss i) / t i) := by
      filter_upwards [hYi] with ω hω
      rw [indicator_Ioi_eq_div htp, indicator_Ioi_eq_div (z := X ω) htp]
      have heq : (X ω + t i * Yt i ω - ss i) / t i = (X ω - ss i) / t i + Yt i ω := by
        field_simp; ring
      rw [heq]
      exact abs_indicator_sub_unitRamp_le hε hω
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 htp), ← integral_sub hIA hIB]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 htp).le
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae (hIA.sub hIB).abs hIE hpt)
  · rw [mul_comm (f x), sub_self, abs_zero, zero_add]
    have h7 : f x * ((∫ w, unitTrapezoid (-ε) ε ε w) + ∫ w, unitTrapezoid (-ε) 0 ε w) ≤
        f x * (7 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hfx0
    have : f x * (7 * ε) < δ := by
      rw [le_div_iff₀ (by positivity)] at hε1
      nlinarith
    linarith

omit [IsProbabilityMeasure P] in
/-- Under a weakly continuous conditional law at `s` with `f s > 0`, the conditional mean
`∫ y κ(s, dy)` is bounded by `M`. -/
theorem abs_integral_id_le_of_isWeaklyContinuousAt (hX : Measurable X) (hY : Measurable Y)
    (hfm : Measurable f)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {s : ℝ} (hfs : ContinuousAt f s) (hfs0 : 0 < f s) (hκ : IsWeaklyContinuousAt κ s)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) : |∫ y, y ∂κ s| ≤ M := by
  have hae := ae_abs_le_of_isWeaklyContinuousAt hX hY hfm hlaw hfs hfs0 hκ hYM
  have := norm_integral_le_of_norm_le_const (μ := κ s) (C := M) (f := fun y ↦ y)
    (hae.mono fun y hy ↦ by rwa [Real.norm_eq_abs])
  simpa [Real.norm_eq_abs] using this

/-- **Continuity of `s ↦ E(Y | X = s) f(s)`** at `x`, along points `sᵢ` at which `f` is
continuous and `κ` is weakly continuous (the version `∫ y κ(s, dy)` is used; it is bounded by
`M` where `f > 0`). -/
theorem tendsto_integral_id_mul_density {ι : Type*} {l : Filter ι} (hX : Measurable X)
    (hY : Measurable Y) (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {x : ℝ} (hfx : ContinuousAt f x)
    (hκx : IsWeaklyContinuousAt κ x) {ss : ι → ℝ} (hss : Tendsto ss l (𝓝 x))
    (hfs : ∀ᶠ i in l, ContinuousAt f (ss i)) (hκs : ∀ᶠ i in l, IsWeaklyContinuousAt κ (ss i)) :
    Tendsto (fun i ↦ (∫ y, y ∂κ (ss i)) * f (ss i)) l (𝓝 ((∫ y, y ∂κ x) * f x)) := by
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  have hfss : Tendsto (fun i ↦ f (ss i)) l (𝓝 (f x)) := hfx.tendsto.comp hss
  rcases (hf0 x).eq_or_lt with hfx0 | hfx0
  · rw [← hfx0, mul_zero]
    refine squeeze_zero_norm' ?_ (by simpa [← hfx0] using hfss.const_mul M)
    filter_upwards [hfs, hκs] with i hfi hκi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _)]
    rcases (hf0 (ss i)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right
        (abs_integral_id_le_of_isWeaklyContinuousAt hX hY hfm hlaw hfi h0 hκi hYM) (hf0 _)
  · refine Tendsto.mul ?_ hfss
    set c : ℝ → ℝ := fun y ↦ max (-M) (min M y) with hc_def
    have hc_id : ∀ y, |y| ≤ M → c y = y := fun y hy ↦ by
      rw [abs_le] at hy
      simp only [hc_def, min_eq_right hy.2, max_eq_right hy.1]
    let cb : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup c (by fun_prop) M
      (fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    have hcint : ∀ s, ContinuousAt f s → 0 < f s → IsWeaklyContinuousAt κ s →
        ∫ y, y ∂κ s = ∫ y, cb y ∂κ s := fun s h1 h2 h3 ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ae_abs_le_of_isWeaklyContinuousAt hX hY hfm hlaw h1 h2 h3 hYM] with y hy
      exact (hc_id y hy).symm
    rw [hcint x hfx hfx0 hκx]
    refine (hκx.tendsto_integral hss cb).congr' ?_
    filter_upwards [hfs, hκs, hfss.eventually (lt_mem_nhds hfx0)] with i hfi hκi hpos
    exact (hcint _ hfi hpos hκi).symm

/-- **Uniform version on compacta** of `tendsto_inv_mul_integral_indicator_Ioi_sub` (as used
in the proof of van der Vaart and Wellner (2023), Lemma 3.13.18, p. 578, "uniformly in `s`
ranging over compacta"): if `f` is continuous and `κ` weakly continuous at every point of a
compact `K`, then
`sup_{s ∈ K} |tᵢ⁻¹ (P(s < X + tᵢYₜ) − P(s < X)) − E(Y | X = s) f(s)| → 0`. -/
theorem tendsto_sup_inv_mul_integral_indicator_Ioi_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {K : Set ℝ} (hK : IsCompact K) (hfK : ∀ s ∈ K, ContinuousAt f s)
    (hκK : ∀ s ∈ K, IsWeaklyContinuousAt κ s)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {Yt : ι → Ω → ℝ} (hYt : ∀ i, Measurable (Yt i))
    (hYtY : ∀ ρ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂P, |Yt i ω - Y ω| ≤ ρ)
    {t : ι → ℝ} (ht : Tendsto t l (𝓝[>] 0)) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ s ∈ K, |(t i)⁻¹ * ∫ ω, ((Ioi s).indicator 1 (X ω + t i * Yt i ω) -
        (Ioi s).indicator 1 (X ω)) ∂P - (∫ y, y ∂κ s) * f s| ≤ ε := by
  intro ε hε
  set D : ι → ℝ → ℝ := fun i s ↦ (t i)⁻¹ * ∫ ω, ((Ioi s).indicator 1 (X ω + t i * Yt i ω) -
    (Ioi s).indicator 1 (X ω)) ∂P with hD
  set m : ℝ → ℝ := fun s ↦ (∫ y, y ∂κ s) * f s with hm
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  set B : Set ι := {i | ∃ s ∈ K, ε < |D i s - m s|} with hB
  have hfreq : ∃ᶠ i in l, i ∈ B := hcon.mono fun i hi ↦ by
    push Not at hi
    exact hi
  obtain ⟨i₀, s₀, hs₀K, -⟩ := hfreq.exists
  classical
  let ss : ι → ℝ := fun i ↦ if h : i ∈ B then h.choose else s₀
  have hssK : ∀ i, ss i ∈ K := fun i ↦ by
    by_cases h : i ∈ B
    · simp only [ss, h, ↓reduceDIte]; exact h.choose_spec.1
    · simp only [ss, h, ↓reduceDIte]; exact hs₀K
  have hssB : ∀ i ∈ B, ε < |D i (ss i) - m (ss i)| := fun i h ↦ by
    simp only [ss, h, ↓reduceDIte]; exact h.choose_spec.2
  have hl₁ : (l ⊓ 𝓟 B).NeBot := frequently_iff_neBot.1 hfreq
  have hmapK : map ss (l ⊓ 𝓟 B) ≤ 𝓟 K := by
    rw [le_principal_iff, mem_map]
    exact Filter.Eventually.of_forall hssK
  obtain ⟨x, hxK, hclus⟩ := hK hmapK
  set l₂ := l ⊓ 𝓟 B ⊓ comap ss (𝓝 x) with hl₂
  have hl₂ne : l₂.NeBot := by
    refine NeBot.of_map (m := ss) ?_
    rw [hl₂, Filter.push_pull, inf_comm]
    exact hclus
  have hl₂l : l₂ ≤ l := inf_le_left.trans inf_le_left
  have hss : Tendsto ss l₂ (𝓝 x) := tendsto_comap.mono_left inf_le_right
  have hD := tendsto_inv_mul_integral_indicator_Ioi_sub hX hY hfm hf0 hlaw (hfK x hxK)
    (hκK x hxK) hYM hYt (fun ρ hρ ↦ (hYtY ρ hρ).filter_mono hl₂l) (ht.mono_left hl₂l) hss
  have hm' := tendsto_integral_id_mul_density hX hY hfm hf0 hlaw hYM (hfK x hxK) (hκK x hxK)
    hss (Eventually.of_forall fun i ↦ hfK _ (hssK i)) (Eventually.of_forall fun i ↦ hκK _ (hssK i))
  have hdiff := hD.sub hm'
  rw [sub_self] at hdiff
  have hev : ∀ᶠ i in l₂, |D i (ss i) - m (ss i)| < ε := by
    have := Metric.tendsto_nhds.1 hdiff ε hε
    filter_upwards [this] with i hi
    simpa [Real.dist_eq] using hi
  have hBl₂ : ∀ᶠ i in l₂, i ∈ B :=
    (inf_le_left.trans inf_le_right : l₂ ≤ 𝓟 B) (mem_principal_self B)
  obtain ⟨i, hi1, hi2⟩ := (hev.and hBl₂).exists
  exact absurd (hssB i hi2) (not_lt.2 hi1.le)

private theorem indicator_Ioi_one_eq_ite (s u : ℝ) :
    (Ioi s).indicator (1 : ℝ → ℝ) u = if s < u then 1 else 0 := by
  simp [indicator_apply, mem_Ioi]

/-- **Lemma 3.13.18** (van der Vaart and Wellner (2023), p. 577), in sequential form: Hadamard
differentiability of `η ↦ (P θ(η) : θ ∈ Θ)` into `ℓ^∞(Θ)` at `η₀`, for `Θ` a family of
survival functions `θ(u) = ν_θ[u, ∞)` of subprobability measures `ν_θ` concentrated on a
compact interval `[a, b]`, tangentially to the directions `h₀` whose conditional law given
`η₀ = s` has a weakly continuous version. Here `X = η₀`, `Y = h₀` and `Yₜ = hᵢ` are random
variables on `(Ω, P)` (the book: functions on the sample space `𝒳` of `X₁`); the law of
`(X, Y)` is `f(s) ds ⊗ κ(s, dy)`. For `tᵢ ↓ 0` and `hᵢ → h₀` in `L^∞(P)`,
`sup_θ |tᵢ⁻¹ (P θ(η₀ + tᵢhᵢ) − P θ(η₀)) + ∫ E(h₀ | η₀ = s) f(s) dν_θ(s)| → 0`,
i.e. the derivative is `h ↦ (−∫ E(h(X₁) | η₀(X₁) = s) f(s) dθ(s) : θ ∈ Θ)` as in the book.

Deviations from the book: `f` is required continuous, and `κ` weakly continuous, only at the
points of `[a, b]` (the book: a continuous density, a weakly continuous version); convergence
`hᵢ → h₀` is in `L^∞(P)` rather than in `ℓ^∞(𝒳)` (weaker); the index filter is arbitrary
(countably generated). The book's display writes `1{s ≤ η₀ + t hₜ}` for what is
`1{s < η₀ + t hₜ}` with `θ(u) = ∫ 1_{[u, ∞)} dθ`; the two differ by `P(η₀ + t hₜ = s)`. -/
theorem tendsto_sup_diffQuot_survival {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hX : Measurable X) (hY : Measurable Y) (hfm : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s)
    (hlaw : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ)
    {a b : ℝ} (hfK : ∀ s ∈ Icc a b, ContinuousAt f s)
    (hκK : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    {M : ℝ} (hYM : ∀ᵐ ω ∂P, |Y ω| ≤ M) {Yt : ι → Ω → ℝ} (hYt : ∀ i, Measurable (Yt i))
    (hYtY : ∀ ρ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂P, |Yt i ω - Y ω| ≤ ρ)
    {t : ι → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ θ, |(t i)⁻¹ * (∫ ω, (ν θ).real (Ici (X ω + t i * Yt i ω)) ∂P -
        ∫ ω, (ν θ).real (Ici (X ω)) ∂P) + ∫ s, (∫ y, y ∂κ s) * f s ∂ν θ| ≤ ε := by
  intro ε hε
  have hU := tendsto_sup_inv_mul_integral_indicator_Ioi_sub hX hY hfm hf0 hlaw isCompact_Icc
    hfK hκK hYM hYt hYtY ht ε hε
  have htpos : ∀ᶠ i in l, 0 < t i := ht self_mem_nhdsWithin
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (fun s hs ↦ (hfK s hs).continuousWithinAt)
  filter_upwards [hU, htpos] with i hi htp θ
  set μ := ν θ with hμ
  have hμ1 : μ.real univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1 θ)
  have hae : ∀ᵐ s ∂μ, s ∈ Icc a b := measure_eq_zero_iff_ae_notMem.1 (hνab θ) |>.mono
    fun s hs ↦ not_not.1 hs
  -- the survival function through the strict indicator
  have hrep : ∀ u, μ.real (Ici u) = μ.real univ - ∫ s, (Ioi s).indicator 1 u ∂μ := by
    intro u
    have h1 : ∫ s, (Ioi s).indicator (1 : ℝ → ℝ) u ∂μ = μ.real (Iio u) := by
      rw [← integral_indicator_one measurableSet_Iio]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp [indicator_apply, mem_Iio]
    rw [h1, ← compl_Iio, measureReal_compl measurableSet_Iio]
  have hmeasG : ∀ U : Ω → ℝ, Measurable U →
      Measurable fun p : ℝ × Ω ↦ (Ioi p.1).indicator (1 : ℝ → ℝ) (U p.2) := fun U hU ↦ by
    simp only [indicator_Ioi_one_eq_ite]
    exact Measurable.ite (measurableSet_lt measurable_fst (hU.comp measurable_snd))
      measurable_const measurable_const
  have hind : ∀ s u : ℝ, |(Ioi s).indicator (1 : ℝ → ℝ) u| ≤ 1 := fun s u ↦ by
    rw [indicator_Ioi_one_eq_ite]; split_ifs <;> simp
  have hU1 : Measurable fun ω ↦ X ω + t i * Yt i ω := hX.add (measurable_const.mul (hYt i))
  have hanti : Antitone fun u ↦ μ.real (Ici u) := fun u v huv ↦
    measureReal_mono (Ici_subset_Ici.2 huv)
  have hsurv : ∀ U : Ω → ℝ, Measurable U → Integrable (fun ω ↦ μ.real (Ici (U ω))) P :=
    fun U hU ↦ Integrable.of_bound (hanti.measurable.comp hU).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans hμ1)
  -- Fubini
  let G : ℝ × Ω → ℝ := fun p ↦ (Ioi p.1).indicator (1 : ℝ → ℝ) (X p.2 + t i * Yt i p.2) -
    (Ioi p.1).indicator 1 (X p.2)
  have hGm : Measurable G := (hmeasG _ hU1).sub (hmeasG _ hX)
  have hGb : ∀ p, |G p| ≤ 2 := fun p ↦
    (abs_sub _ _).trans (by linarith [hind p.1 (X p.2 + t i * Yt i p.2), hind p.1 (X p.2)])
  have hGint : Integrable G (μ.prod P) :=
    Integrable.of_bound hGm.aestronglyMeasurable 2
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hGb p)
  have hGint' : Integrable (Function.uncurry fun ω s ↦ G (s, ω)) (P.prod μ) := by
    have := hGint.swap
    exact this
  have hdiff : ∫ ω, μ.real (Ici (X ω + t i * Yt i ω)) ∂P - ∫ ω, μ.real (Ici (X ω)) ∂P =
      -∫ s, ∫ ω, G (s, ω) ∂P ∂μ := by
    rw [← integral_sub (hsurv _ hU1) (hsurv _ hX)]
    have : ∀ ω, μ.real (Ici (X ω + t i * Yt i ω)) - μ.real (Ici (X ω)) =
        -∫ s, G (s, ω) ∂μ := fun ω ↦ by
      have hi1 : Integrable (fun s ↦ (Ioi s).indicator (1 : ℝ → ℝ) (X ω + t i * Yt i ω)) μ :=
        Integrable.of_bound ((hmeasG _ hU1).comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs]; exact hind _ _)
      have hi0 : Integrable (fun s ↦ (Ioi s).indicator (1 : ℝ → ℝ) (X ω)) μ :=
        Integrable.of_bound ((hmeasG _ hX).comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs]; exact hind _ _)
      rw [hrep, hrep]
      simp only [G]
      rw [integral_sub hi1 hi0]
      ring
    simp only [this]
    rw [integral_neg, integral_integral_swap hGint']
  -- the integrands in `s`
  set D : ℝ → ℝ := fun s ↦ (t i)⁻¹ * ∫ ω, G (s, ω) ∂P with hD_def
  set m : ℝ → ℝ := fun s ↦ (∫ y, y ∂κ s) * f s with hm_def
  have hDm : Measurable D := by
    have := (hGm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    exact measurable_const.mul this
  have hDint : Integrable D μ := by
    refine Integrable.of_bound hDm.aestronglyMeasurable ((t i)⁻¹ * 2)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 htp)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 htp).le
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 2) (f := fun ω ↦ G (s, ω))
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hGb _)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨ω₀, hω₀⟩ := hYM.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans hω₀
  have hmm : Measurable m :=
    ((StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun p : ℝ × ℝ ↦ p.2) measurable_snd.stronglyMeasurable).measurable).mul hfm
  have hmint : Integrable m μ := by
    refine Integrable.of_bound hmm.aestronglyMeasurable (M * F) ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 s)]
    have hFs : f s ≤ F := by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 s)] using hF s hs
    rcases (hf0 s).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact mul_nonneg hM ((norm_nonneg _).trans (hF s hs))
    · exact mul_le_mul (abs_integral_id_le_of_isWeaklyContinuousAt hX hY hfm hlaw (hfK s hs) h0
        (hκK s hs) hYM) hFs (hf0 s) hM
  have hfinal : (t i)⁻¹ * (∫ ω, μ.real (Ici (X ω + t i * Yt i ω)) ∂P -
      ∫ ω, μ.real (Ici (X ω)) ∂P) + ∫ s, m s ∂μ = -∫ s, (D s - m s) ∂μ := by
    rw [hdiff, integral_sub hDint hmint]
    simp only [hD_def, integral_const_mul]
    ring
  rw [hfinal, abs_neg]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := ε) (f := fun s ↦ D s - m s)
    (hae.mono fun s hs ↦ by rw [Real.norm_eq_abs]; exact hi s hs)
  rw [Real.norm_eq_abs] at this
  calc _ ≤ ε * μ.real univ := this
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hμ1 hε.le
    _ = ε := mul_one ε

end LocalLimit

/-! ### The envelope condition for survival functions (Lemma 3.13.17) -/

section Envelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {η₀ : 𝒳 → ℝ} {f : ℝ → ℝ}

theorem tendsto_inv_sqrt_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact inv_pos.2 (Real.sqrt_pos.2 this)

/-- **The local probability bound behind condition (iii) of Theorem 3.13.9 in the proof of
Lemma 3.13.17** (van der Vaart and Wellner (2023), pp. 577–578), uniformly over `s ∈ [a, b]`
and over a compact set `K` of local parameters: for every `ε > 0` there is `δ > 0` with
`√n P(s − δ/√n ≤ η₀ + h/√n ≤ s + δ/√n) ≤ ε` for all large `n`, all `s ∈ [a, b]`, `h ∈ K`.
The local parameters `h` act through `ev h : 𝒳 → ℝ`, `1`-Lipschitz in `h` for the sup-norm
(for `H = ℓ^∞(𝒳)`, `ev` is evaluation); the law of `(η₀, ev h)` is `f(s) ds ⊗ κ_h(s, dy)` with
`f` continuous and `κ_h` weakly continuous on `[a, b]`. The book obtains this from Lemma 3.13.19
with `δₙ → 0` ("for every `δₙ ↓ 0`"); the `∃ δ` form is what the library's Theorem 3.13.9
(`tendsto_measure_sup_empProc_of_tight`) uses. -/
theorem exists_sqrt_mul_measureReal_le_of_isWeaklyContinuousAt (hη₀ : Measurable η₀)
    (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) {a b : ℝ}
    (hfK : ∀ s ∈ Icc a b, ContinuousAt f s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') {K : Set H} (hK : IsCompact K)
    (hevb : ∀ h ∈ K, ∃ M, ∀ᵐ z ∂P, |ev h z| ≤ M)
    (κ : H → Kernel ℝ ℝ) [∀ h, IsMarkovKernel (κ h)]
    (hlaw : ∀ h ∈ K, P.map (fun z ↦ (η₀ z, ev h z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ h)
    (hκ : ∀ h ∈ K, ∀ s ∈ Icc a b, IsWeaklyContinuousAt (κ h) s) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc a b, ∀ h ∈ K,
      Real.sqrt n * P.real {z | s - δ * (Real.sqrt n)⁻¹ ≤ η₀ z + (Real.sqrt n)⁻¹ * ev h z ∧
        η₀ z + (Real.sqrt n)⁻¹ * ev h z ≤ s + δ * (Real.sqrt n)⁻¹} ≤ ε := by
  intro ε hε
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (fun s hs ↦ (hfK s hs).continuousWithinAt)
  set δ : ℝ := ε / (6 * (|F| + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  set Q : ℕ → ℝ × H → ℝ := fun n p ↦ Real.sqrt n * P.real {z |
    p.1 - δ * (Real.sqrt n)⁻¹ ≤ η₀ z + (Real.sqrt n)⁻¹ * ev p.2 z ∧
      η₀ z + (Real.sqrt n)⁻¹ * ev p.2 z ≤ p.1 + δ * (Real.sqrt n)⁻¹} with hQ
  suffices hsuff : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Icc a b ×ˢ K, Q n p ≤ ε by
    filter_upwards [hsuff] with n hn s hs h hh
    exact hn (s, h) ⟨hs, hh⟩
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  set B : Set ℕ := {n | ∃ p ∈ Icc a b ×ˢ K, ε < Q n p} with hB
  have hfreq : ∃ᶠ n in atTop, n ∈ B := hcon.mono fun n hn ↦ by
    push Not at hn
    exact hn
  obtain ⟨n₀, p₀, hp₀, -⟩ := hfreq.exists
  classical
  let pp : ℕ → ℝ × H := fun n ↦ if hn : n ∈ B then hn.choose else p₀
  have hppK : ∀ n, pp n ∈ Icc a b ×ˢ K := fun n ↦ by
    by_cases hn : n ∈ B
    · simp only [pp, hn, ↓reduceDIte]; exact hn.choose_spec.1
    · simp only [pp, hn, ↓reduceDIte]; exact hp₀
  have hppB : ∀ n ∈ B, ε < Q n (pp n) := fun n hn ↦ by
    simp only [pp, hn, ↓reduceDIte]; exact hn.choose_spec.2
  have hl₁ : (atTop ⊓ 𝓟 B).NeBot := frequently_iff_neBot.1 hfreq
  have hmapK : map pp (atTop ⊓ 𝓟 B) ≤ 𝓟 (Icc a b ×ˢ K) := by
    rw [le_principal_iff, mem_map]
    exact Filter.Eventually.of_forall hppK
  obtain ⟨q, hqK, hclus⟩ := (isCompact_Icc.prod hK) hmapK
  set l₂ := atTop ⊓ 𝓟 B ⊓ comap pp (𝓝 q) with hl₂
  have hl₂ne : l₂.NeBot := by
    refine NeBot.of_map (m := pp) ?_
    rw [hl₂, Filter.push_pull, inf_comm]
    exact hclus
  have hl₂l : l₂ ≤ atTop := inf_le_left.trans inf_le_left
  have hpp : Tendsto pp l₂ (𝓝 q) := tendsto_comap.mono_left inf_le_right
  have hs : Tendsto (fun n ↦ (pp n).1) l₂ (𝓝 q.1) := (continuous_fst.tendsto q).comp hpp
  have hh : Tendsto (fun n ↦ (pp n).2) l₂ (𝓝 q.2) := (continuous_snd.tendsto q).comp hpp
  obtain ⟨M, hM⟩ := hevb q.2 hqK.2
  have ht := tendsto_inv_sqrt_nhdsGT_zero.mono_left hl₂l
  have hYt : ∀ ρ > 0, ∀ᶠ n in l₂, ∀ᵐ z ∂P, |ev (pp n).2 z - ev q.2 z| ≤ ρ := by
    intro ρ hρ
    filter_upwards [Metric.tendsto_nhds.1 hh ρ hρ] with n hn
    exact Eventually.of_forall fun z ↦ (hevL _ _ z).trans hn.le
  have hlim := tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt (P := P) (l := l₂)
    hη₀ (hevm q.2) hfm hf0 (hlaw q.2 hqK.2) (hfK q.1 hqK.1) (hκ q.2 hqK.2 q.1 hqK.1) hM
    (Yt := fun n ↦ ev (pp n).2) (fun n ↦ hevm _) hYt (g := fun _ ↦ (1 : ℝ)) continuous_const
    (t := fun n : ℕ ↦ (Real.sqrt n)⁻¹) (xs := fun n ↦ (pp n).1 - 2 * δ * (Real.sqrt n)⁻¹)
    (as := fun _ ↦ 1) (bs := fun _ ↦ 3 * δ) (a := 1) (b := 3 * δ) ht
    (by
      have : Tendsto (fun n : ℕ ↦ (pp n).1 - 2 * δ * (Real.sqrt n)⁻¹) l₂
          (𝓝 (q.1 - 2 * δ * 0)) :=
        hs.sub ((tendsto_nhds_of_tendsto_nhdsWithin ht).const_mul _)
      simpa using this)
    tendsto_const_nhds tendsto_const_nhds (by positivity)
  have hfq : f q.1 ≤ |F| := by
    have := hF q.1 hqK.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] at this
    exact this.trans (le_abs_self _)
  have hlimv : 3 * δ * (∫ y, (fun _ ↦ (1 : ℝ)) y ∂κ q.2 q.1) * f q.1 < ε := by
    simp only [integral_const, probReal_univ, one_smul, mul_one]
    have h1 : 3 * δ * f q.1 ≤ 3 * δ * |F| := mul_le_mul_of_nonneg_left hfq (by positivity)
    have h2 : 3 * δ * (|F| + 1) = ε / 2 := by
      rw [hδ_def]; field_simp; ring
    nlinarith
  have hev := (hlim.eventually (gt_mem_nhds hlimv))
  have hBl₂ : ∀ᶠ n in l₂, n ∈ B :=
    (inf_le_left.trans inf_le_right : l₂ ≤ 𝓟 B) (mem_principal_self B)
  have hge1 : ∀ᶠ n in l₂, 1 ≤ n := hl₂l (eventually_ge_atTop 1)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hev.and hBl₂).and hge1).exists
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn3)
  -- the probability is at most the integral appearing in Lemma 3.13.19
  have hle : Q n (pp n) ≤ (Real.sqrt n)⁻¹⁻¹ * ∫ z, (fun _ ↦ (1 : ℝ)) (ev (pp n).2 z) *
      (Ioc ((pp n).1 - 2 * δ * (Real.sqrt n)⁻¹) ((pp n).1 - 2 * δ * (Real.sqrt n)⁻¹ +
        (Real.sqrt n)⁻¹ * (3 * δ))).indicator 1
        (η₀ z + (Real.sqrt n)⁻¹ * 1 * ev (pp n).2 z) ∂P := by
    rw [inv_inv]
    simp only [hQ, one_mul, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hsq.le
    have hU : Measurable fun z ↦ η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z :=
      hη₀.add (measurable_const.mul (hevm _))
    have hSm : MeasurableSet {z | (pp n).1 - δ * (Real.sqrt n)⁻¹ ≤
        η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z ∧
        η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z ≤ (pp n).1 + δ * (Real.sqrt n)⁻¹} :=
      (measurableSet_le measurable_const hU).inter (measurableSet_le hU measurable_const)
    rw [← integral_indicator_one hSm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ ?_) ?_
      (Eventually.of_forall fun z ↦ ?_)
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · refine Integrable.of_bound (((measurable_one.indicator measurableSet_Ioc).comp
        (hη₀.add (measurable_const.mul (hevm _)))).aestronglyMeasurable) 1
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z ∈ Ioc ((pp n).1 -
          2 * δ * (Real.sqrt n)⁻¹) ((pp n).1 - 2 * δ * (Real.sqrt n)⁻¹ +
          (Real.sqrt n)⁻¹ * (3 * δ))
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
    · by_cases hz : z ∈ {z | (pp n).1 - δ * (Real.sqrt n)⁻¹ ≤
          η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z ∧
          η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z ≤ (pp n).1 + δ * (Real.sqrt n)⁻¹}
      · rw [indicator_of_mem hz]
        have hδs : 0 < δ * (Real.sqrt n)⁻¹ := by positivity
        show (1 : ℝ) ≤ (Ioc ((pp n).1 - 2 * δ * (Real.sqrt n)⁻¹) ((pp n).1 -
          2 * δ * (Real.sqrt n)⁻¹ + (Real.sqrt n)⁻¹ * (3 * δ))).indicator 1
          (η₀ z + (Real.sqrt n)⁻¹ * ev (pp n).2 z)
        rw [indicator_of_mem]
        · rfl
        · obtain ⟨h1, h2⟩ := hz
          constructor <;> nlinarith
      · rw [indicator_of_notMem hz]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have := hppB n hn2
  have hQeq : Q n (pp n) < ε := hle.trans_lt hn1
  linarith

end Envelope

/-! ### Lemma 3.13.17 -/

section Survival

open Metric

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- For a finite measure `ν`, `ν[u, ∞) − ν[u', ∞)` is at most `ν[u − e, u + e]` when
`|u' − u| ≤ e`: the envelope inequality for survival functions `θ(u) = ν[u, ∞)` in the proof
of van der Vaart and Wellner (2023), Lemma 3.13.17 (p. 577, case `d = 1`). -/
theorem abs_measureReal_Ici_sub_le {ν : Measure ℝ} [IsFiniteMeasure ν] {u u' e : ℝ}
    (h : |u' - u| ≤ e) : |ν.real (Ici u') - ν.real (Ici u)| ≤ ν.real (Icc (u - e) (u + e)) := by
  rw [abs_le] at h
  rcases le_total u u' with huu | huu
  · have hsplit := measureReal_union (μ := ν) (s₁ := Ico u u') (s₂ := Ici u')
      (Set.disjoint_left.2 fun s hs1 hs2 ↦ absurd (mem_Ici.1 hs2) (not_le.2 hs1.2))
      measurableSet_Ici
    rw [Ico_union_Ici_eq_Ici huu] at hsplit
    have hm : ν.real (Ico u u') ≤ ν.real (Icc (u - e) (u + e)) :=
      measureReal_mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := ν) (s := Ico u u')]
  · have hsplit := measureReal_union (μ := ν) (s₁ := Ico u' u) (s₂ := Ici u)
      (Set.disjoint_left.2 fun s hs1 hs2 ↦ absurd (mem_Ici.1 hs2) (not_le.2 hs1.2))
      measurableSet_Ici
    rw [Ico_union_Ici_eq_Ici huu] at hsplit
    have hm : ν.real (Ico u' u) ≤ ν.real (Icc (u - e) (u + e)) :=
      measureReal_mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := ν) (s := Ico u' u)]

theorem measurable_measureReal_Icc_sub_add {ν : Measure ℝ} [IsFiniteMeasure ν] {e : ℝ}
    (he : 0 ≤ e) : Measurable fun u ↦ ν.real (Icc (u - e) (u + e)) := by
  have h1 : Antitone fun u ↦ ν.real (Ici u) := fun u v huv ↦
    measureReal_mono (Ici_subset_Ici.2 huv)
  have h2 : Antitone fun u ↦ ν.real (Ioi u) := fun u v huv ↦
    measureReal_mono (Ioi_subset_Ioi huv)
  have : (fun u ↦ ν.real (Icc (u - e) (u + e))) =
      fun u ↦ ν.real (Ici (u - e)) - ν.real (Ioi (u + e)) := by
    funext u
    have hsplit := measureReal_union (μ := ν) (s₁ := Icc (u - e) (u + e)) (s₂ := Ioi (u + e))
      (Set.disjoint_left.2 fun s hs1 hs2 ↦ absurd hs1.2 (not_le.2 (mem_Ioi.1 hs2)))
      measurableSet_Ioi
    rw [Icc_union_Ioi_eq_Ici (by linarith)] at hsplit
    linarith
  rw [this]
  exact (h1.measurable.comp (measurable_id.sub_const _)).sub
    (h2.measurable.comp (measurable_id.add_const _))

/-- **Condition (iii) of Theorem 3.13.9 for survival functions** (van der Vaart and Wellner
(2023), proof of Lemma 3.13.17, pp. 577–578, case `d = 1`): with the envelope
`F_{n,θ,h₀,δ}(z) = ν_θ[U − δ/√n, U + δ/√n]`, `U = η₀(z) + h₀(z)/√n`, for every compact `K` of
local parameters and `ε > 0` there is `δ > 0` with `√n P F_{n,θ,h₀,δ} ≤ ε` for all large `n`,
uniformly in `θ` and `h₀ ∈ K`. -/
theorem exists_sqrt_mul_integral_envelope_le [IsProbabilityMeasure P] {η₀ : 𝒳 → ℝ}
    (hη₀ : Measurable η₀) {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) {a b : ℝ}
    (hfK : ∀ s ∈ Icc a b, ContinuousAt f s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') {K : Set H} (hK : IsCompact K)
    (hevb : ∀ h ∈ K, ∃ M, ∀ᵐ z ∂P, |ev h z| ≤ M)
    (κ : H → Kernel ℝ ℝ) [∀ h, IsMarkovKernel (κ h)]
    (hlaw : ∀ h ∈ K, P.map (fun z ↦ (η₀ z, ev h z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ h)
    (hκ : ∀ h ∈ K, ∀ s ∈ Icc a b, IsWeaklyContinuousAt (κ h) s)
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ θ, ∀ h ∈ K,
      Real.sqrt n * ∫ z, (ν θ).real (Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h z - δ * (Real.sqrt n)⁻¹)
        (η₀ z + (Real.sqrt n)⁻¹ * ev h z + δ * (Real.sqrt n)⁻¹)) ∂P ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := exists_sqrt_mul_measureReal_le_of_isWeaklyContinuousAt hη₀ hfm hf0
    hfK hevm hevL hK hevb κ hlaw hκ ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn θ h hh
  set μ := ν θ
  set e : ℝ := δ * (Real.sqrt n)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hU : Measurable fun z ↦ η₀ z + (Real.sqrt n)⁻¹ * ev h z :=
    hη₀.add (measurable_const.mul (hevm h))
  have hμ1 : μ.real univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1 θ)
  have hae : ∀ᵐ s ∂μ, s ∈ Icc a b := measure_eq_zero_iff_ae_notMem.1 (hνab θ) |>.mono
    fun s hs ↦ not_not.1 hs
  -- Fubini
  let G : 𝒳 × ℝ → ℝ := fun p ↦ if η₀ p.1 + (Real.sqrt n)⁻¹ * ev h p.1 - e ≤ p.2 ∧
    p.2 ≤ η₀ p.1 + (Real.sqrt n)⁻¹ * ev h p.1 + e then 1 else 0
  have hGm : Measurable G := Measurable.ite
    ((measurableSet_le (hU.comp measurable_fst |>.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (hU.comp measurable_fst |>.add_const _)))
    measurable_const measurable_const
  have hG01 : ∀ p, 0 ≤ G p ∧ G p ≤ 1 := fun p ↦ by
    simp only [G]; split_ifs <;> norm_num
  have hGint : Integrable G (P.prod μ) :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG01 p).1]; exact (hG01 p).2)
  have hin : ∀ z, μ.real (Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h z - e)
      (η₀ z + (Real.sqrt n)⁻¹ * ev h z + e)) = ∫ s, G (z, s) ∂μ := fun z ↦ by
    rw [← integral_indicator_one measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [G, indicator_apply, mem_Icc, Pi.one_apply]
  have hswap : ∫ z, μ.real (Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h z - e)
      (η₀ z + (Real.sqrt n)⁻¹ * ev h z + e)) ∂P = ∫ s, ∫ z, G (z, s) ∂P ∂μ := by
    simp only [hin]
    exact integral_integral_swap hGint
  have hinner : ∀ s, ∫ z, G (z, s) ∂P = P.real {z | s - e ≤ η₀ z + (Real.sqrt n)⁻¹ * ev h z ∧
      η₀ z + (Real.sqrt n)⁻¹ * ev h z ≤ s + e} := fun s ↦ by
    have hSm : MeasurableSet {z | s - e ≤ η₀ z + (Real.sqrt n)⁻¹ * ev h z ∧
        η₀ z + (Real.sqrt n)⁻¹ * ev h z ≤ s + e} :=
      (measurableSet_le measurable_const hU).inter (measurableSet_le hU measurable_const)
    rw [← integral_indicator_one hSm]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [G, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    congr 1
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hswap, ← integral_const_mul]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := ε)
    (f := fun s ↦ Real.sqrt n * ∫ z, G (z, s) ∂P) (hae.mono fun s hs ↦ by
      rw [Real.norm_eq_abs, hinner s, abs_of_nonneg (by positivity)]
      exact hn s hs h hh)
  rw [Real.norm_eq_abs] at this
  calc _ ≤ |∫ s, Real.sqrt n * ∫ z, G (z, s) ∂P ∂μ| := le_abs_self _
    _ ≤ ε * μ.real univ := this
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hμ1 hε.le
    _ = ε := mul_one ε

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Lemma 3.13.17** (van der Vaart and Wellner (2023), p. 577), case `d = 1`, with
conditions (i)–(ii) of Theorem 3.13.9 as hypotheses. Let `Θ` be a family of survival functions
`θ(u) = ν_θ[u, ∞)` of subprobability measures `ν_θ` concentrated on `[a, b]`, let `η₀(X₁)` have
a density `f` continuous on `[a, b]`, and let the local parameters `ĥₙ` (the book's
`√n(η̂ₙ − η₀)`) be asymptotically concentrated on the compacta `𝒦`, each `h₀ ∈ ⋃ 𝒦` (acting
through `ev h₀`) having a conditional law `κ_{h₀}` of `h₀(X₁)` given `η₀(X₁) = s` that is weakly
continuous on `[a, b]`. Then `sup_θ |𝔾ₙ(θ(η₀ + n^{-1/2}ĥₙ) − θ(η₀))| → 0` in outer
probability.

What is proved here: the envelope inequality (condition of Theorem 3.13.9 with
`F_{n,θ,h₀,δ} = ν_θ[U − δ/√n, U + δ/√n]`) and condition (iii), the latter through Lemma 3.13.19
(`exists_sqrt_mul_integral_envelope_le`). Conditions (i)–(ii), which the book derives from
Lemma 3.13.14 and the uniform entropy of the convex hull of `{1_{[t, ∞)}}` (Corollary 2.6.12),
enter as the hypotheses `hi` and `hii`. For an i.i.d. sample they are proved, and the lemma
stated without them, in `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`
(`tendsto_measure_sup_empProc_survival_of_iid`).

Deviations from the book: asymptotic tightness of `ĥₙ` on the compacta `𝒦` (`htight`) replaces
`√n(η̂ₙ − η₀) ⇝` a tight limit concentrating on a `σ`-compact `H₀`; the local parameters lie in
a pseudometric space `H` acting through a `1`-Lipschitz `ev` with `ev h` essentially bounded
(`hevb`; automatic for `H = ℓ^∞(𝒳)`); the measures `ν_θ` are concentrated on the closed bounded
interval `[a, b]` (the book: an interval `(a, b)`); no independence of the sample is assumed:
`hi` and `hii` are the conditions that the book verifies for an i.i.d. sample.

Book gaps: (1) the density hypothesis on `η₀(X₁)` is stated only in the text before the lemma
(p. 577), not in the lemma; it is needed (Lemma 3.13.19). (2) The lemma is stated for
`θ : ℝ^d → [0, 1]`, but the proof covers only `d = 1`: for `d ≥ 2` the displayed identity
`θ(u − δ) − θ(u + δ) = ∫ 1{s − δ ≤ u ≤ s + δ} dθ(s)` holds only as `≥` (the left side is the
mass of `{s ≥ u − δ} \ {s ≥ u + δ}`, not of the box `[u − δ, u + δ]`; for `ν = δ_{(0,10)}`,
`u = 0`, `δ = 1` the left side is `1` and the right side `0`), and Lemma 3.13.19 is a
statement about real variables. -/
theorem tendsto_measure_sup_empProc_survival [IsProbabilityMeasure P] {η₀ : 𝒳 → ℝ}
    (hη₀ : Measurable η₀) {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) {a b : ℝ}
    (hfK : ∀ s ∈ Icc a b, ContinuousAt f s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂P, |ev h z| ≤ M)
    (κ : H → Kernel ℝ ℝ) [∀ h, IsMarkovKernel (κ h)]
    (hlaw : ∀ h ∈ ⋃₀ 𝒦, P.map (fun z ↦ (η₀ z, ev h z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ h)
    (hκ : ∀ h ∈ ⋃₀ 𝒦, ∀ s ∈ Icc a b, IsWeaklyContinuousAt (κ h) s)
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P ((fun z ↦ (ν θ).real (Ici (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z))) -
        fun z ↦ (ν θ).real (Ici (η₀ z))) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (fun z ↦ (ν θ).real (Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z -
        δ * (Real.sqrt n)⁻¹) (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z + δ * (Real.sqrt n)⁻¹)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P ((fun z ↦ (ν θ).real (Ici (η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z))) -
        fun z ↦ (ν θ).real (Ici (η₀ z))) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hsurv : ∀ θ (U : 𝒳 → ℝ), Measurable U →
      Integrable (fun z ↦ (ν θ).real (Ici (U z))) P := fun θ U hU ↦ by
    have hanti : Antitone fun u ↦ (ν θ).real (Ici u) := fun u v huv ↦
      measureReal_mono (Ici_subset_Ici.2 huv)
    refine Integrable.of_bound (hanti.measurable.comp hU).aestronglyMeasurable
      ((ν θ).real univ) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  refine RandomEmpirical.tendsto_measure_sup_empProc_of_tight
    (f := fun n θ h z ↦ (ν θ).real (Ici (η₀ z + (Real.sqrt n)⁻¹ * ev h z)))
    (f₀ := fun θ z ↦ (ν θ).real (Ici (η₀ z)))
    (fun n θ h ↦ hsurv θ _ (hη₀.add (measurable_const.mul (hevm h))))
    (fun θ ↦ hsurv θ _ hη₀) h𝒦 htight
    (F := fun n θ h₀ δ z ↦ (ν θ).real (Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z -
      δ * (Real.sqrt n)⁻¹) (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z + δ * (Real.sqrt n)⁻¹)))
    (fun n θ h₀ _ δ h hd z ↦ ?_) (fun n θ h₀ _ δ ↦ ?_) hi hii (fun K hK ε hε ↦ ?_) hx
  · refine abs_measureReal_Ici_sub_le ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hevL h h₀ z).trans hd.le)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  · rcases le_or_gt 0 (δ * (Real.sqrt n)⁻¹) with he | he
    · refine Integrable.of_bound ((measurable_measureReal_Icc_sub_add (ν := ν θ) he).comp
        (hη₀.add (measurable_const.mul (hevm h₀)))).aestronglyMeasurable ((ν θ).real univ)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    · have : ∀ z, Icc (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z - δ * (Real.sqrt n)⁻¹)
          (η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z + δ * (Real.sqrt n)⁻¹) = ∅ := fun z ↦
        Icc_eq_empty (by linarith)
      simp only [this, measureReal_empty]
      exact integrable_zero _ _ _
  · have hK' : IsCompact K := h𝒦 K hK
    obtain ⟨δ, hδ, hev⟩ := exists_sqrt_mul_integral_envelope_le hη₀ hfm hf0 hfK hevm hevL hK'
      (fun h hh ↦ hevb h ⟨K, hK, hh⟩) κ (fun h hh ↦ hlaw h ⟨K, hK, hh⟩)
      (fun h hh ↦ hκ h ⟨K, hK, hh⟩) ν hν1 hνab ε hε
    exact ⟨δ, hδ, hev.mono fun n hn θ h₀ hh₀ ↦ hn θ h₀ hh₀⟩

end Survival

/-! ### Non-vacuity: the uniform law with `Y = X` -/

section Examples

/-- The joint law of `(U, U)` for `U` uniform on `[0, 1]`: Lebesgue density `1_{[0,1]}` and
the deterministic (weakly continuous) conditional law `δ_s` of `Y = U` given `U = s`. -/
theorem map_diag_uniform_eq_compProd :
    (volume.restrict (Icc (0 : ℝ) 1)).map (fun ω ↦ (ω, ω)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) ⊗ₘ
        Kernel.deterministic id measurable_id := by
  rw [Measure.compProd_deterministic]
  have : (fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) =
      (Icc (0 : ℝ) 1).indicator 1 := by
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp [indicator_of_mem hs]
    · simp [indicator_of_notMem hs]
  rw [this, withDensity_indicator_one measurableSet_Icc]
  rfl

theorem isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

theorem continuousAt_indicator_Icc_zero_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun u ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) u) s := by
  refine (continuousAt_const (y := (1 : ℝ))).congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [indicator_of_mem (Ioo_subset_Icc_self hu)]; rfl

/-- The perturbed directions `Yₜ = (1 + t)U` converge to `U` in `L^∞` on `[0, 1]`. -/
theorem eventually_ae_abs_one_add_mul_sub_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂(volume.restrict (Icc (0 : ℝ) 1)),
      |(1 + t) * ω - ω| ≤ ρ := by
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
  have : (1 + t) * ω - ω = t * ω := by ring
  rw [this, abs_of_nonneg (mul_nonneg ht.1.le hω.1)]
  nlinarith [ht.1, ht.2, hω.1, hω.2]

/-- **Non-vacuity of Lemma 3.13.19** (`tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt`):
for `X = Y = U` uniform on `[0, 1]`, `Yₜ = (1 + t)U ≠ Y`, `g(y) = y`, `x = 1/2`, `a = 1`,
`b = 1`: `t⁻¹ E[Yₜ 1{1/2 < U + tYₜ ≤ 1/2 + t}] → 1/2`. -/
theorem tendsto_inv_mul_integral_indicator_uniform :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ ω in Icc (0 : ℝ) 1,
      ((1 + t) * ω) * (Ioc (1 / 2) (1 / 2 + t * 1)).indicator 1 (ω + t * 1 * ((1 + t) * ω)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  have h := tendsto_inv_mul_integral_indicator_of_isWeaklyContinuousAt
    (P := volume.restrict (Icc (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ)) (X := id) (Y := id)
    measurable_id measurable_id
    ((measurable_one.indicator measurableSet_Icc)) (fun s ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) s) map_diag_uniform_eq_compProd
    (continuousAt_indicator_Icc_zero_one (s := 1 / 2) ⟨by norm_num, by norm_num⟩)
    (isWeaklyContinuous_deterministic measurable_id continuous_id _) (M := 1)
    ((ae_restrict_mem measurableSet_Icc).mono fun ω hω ↦ by
      simp only [id]; exact abs_le.2 ⟨by linarith [hω.1], hω.2⟩)
    (Yt := fun t ω ↦ (1 + t) * ω) (fun _ ↦ measurable_const.mul measurable_id)
    (fun ρ hρ ↦ eventually_ae_abs_one_add_mul_sub_le hρ)
    (g := id) continuous_id (t := id) (xs := fun _ ↦ 1 / 2) (as := fun _ ↦ 1)
    (bs := fun _ ↦ 1) (a := 1) (b := 1) tendsto_id tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds zero_le_one
  convert h using 2
  all_goals try rfl
  rw [Kernel.deterministic_apply, integral_dirac,
    indicator_of_mem (show (1 / 2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)]
  simp

/-- **Non-vacuity of Lemma 3.13.18** (`tendsto_sup_diffQuot_survival`): for `X = Y = U`
uniform on `[0, 1]`, the directions `Yₜ = (1 + t)U → U`, and the single survival function
`θ = 1_{(−∞, 1/2]}` (of `ν = δ_{1/2}`, concentrated on `[1/4, 3/4]`), the difference quotients
`t⁻¹(P θ(U + tYₜ) − P θ(U))` converge to `−E(U | U = 1/2) f(1/2) = −1/2`. -/
theorem tendsto_diffQuot_survival_uniform :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |t⁻¹ * ((∫ ω in Icc (0 : ℝ) 1,
          (Measure.dirac (1 / 2 : ℝ)).real (Ici (ω + t * ((1 + t) * ω)))) -
        ∫ ω in Icc (0 : ℝ) 1, (Measure.dirac (1 / 2 : ℝ)).real (Ici ω)) + 1 / 2| ≤ ε := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  intro ε hε
  have h := tendsto_sup_diffQuot_survival
    (P := volume.restrict (Icc (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ)) (X := id) (Y := id)
    measurable_id measurable_id
    ((measurable_one.indicator measurableSet_Icc)) (fun s ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) s) map_diag_uniform_eq_compProd (a := 1 / 4) (b := 3 / 4)
    (fun s hs ↦ continuousAt_indicator_Icc_zero_one
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s _ ↦ isWeaklyContinuous_deterministic measurable_id continuous_id s) (M := 1)
    ((ae_restrict_mem measurableSet_Icc).mono fun ω hω ↦ by
      simp only [id]; exact abs_le.2 ⟨by linarith [hω.1], hω.2⟩)
    (Yt := fun t ω ↦ (1 + t) * ω) (fun _ ↦ measurable_const.mul measurable_id)
    (fun ρ hρ ↦ eventually_ae_abs_one_add_mul_sub_le hρ)
    (t := id) tendsto_id (Θ := Unit) (fun _ ↦ Measure.dirac (1 / 2 : ℝ))
    (fun _ ↦ by simp)
    (fun _ ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp only [indicator_apply, mem_compl_iff, mem_Icc, not_and_or, not_le]
      norm_num) ε hε
  filter_upwards [h] with t ht
  have := ht ()
  convert this using 3
  all_goals try rfl
  rw [integral_dirac, Kernel.deterministic_apply, integral_dirac,
    indicator_of_mem (show (1 / 2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)]
  simp

end Examples

end EmpiricalProcess
