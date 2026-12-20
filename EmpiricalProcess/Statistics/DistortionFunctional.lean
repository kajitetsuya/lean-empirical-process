/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuasiHadamardBootstrap

/-!
# Quasi-Hadamard differentiability of distortion functionals and AVaR

E. Beutner and H. Zähle, *A modified functional delta method and its application to the
estimation of risk functionals*, J. Multivariate Anal. 101 (2010), 2452–2463 (BZ10), and
V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15);
the bootstrap paper E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of
quasi-Hadamard differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), is
cited only for context. Definitions and encodings as in `Statistics/QuasiHadamard.lean` and
`Statistics/QuasiHadamardBootstrap.lean`. The case `g = id` is the mean, `meanOfCDF` and
`quasiHadamardDiff_meanOfCDF` there (`distortionOfCDF_id`).

## Setting and encoding

The distortion risk functional of a distribution function `F` with distortion `g` is
`ρ_g(F) = −∫ x dg(F(x)) = ∫_{−∞}^0 g(F) − ∫_0^∞ (1 − g(F)) = ∫ (g(F(t)) − 1_{t ≥ 0}) dt`
(BZ10, (1)–(2), p. 2453; KSZ15, (3), p. 27). The library works with the general form
`distortionFunctional ν g b F = ∫ (g(F(x)) − b(x)) dν(x)` on any measure space `α` with a
topology (the reference function `b` and the measure `ν` are arbitrary; `F : α → ℝ` is any
function), and `distortionOfCDF g F` is the case `α = ℝ`, `ν` Lebesgue, `b = 1_{[0,∞)}`.
Increments are encoded as in `quasiHadamardDiff_meanOfCDF`: `weightedEmbed w`, `h ↦ w h` on
`α →ᵇ ℝ`, with an integrable weight `w`, i.e. the normed space `C_w` of increments `V = w h`
with `‖V‖ = ‖V/w‖_∞ = ‖h‖_∞` (BZ10, p. 2454: `C_λ`, `‖V‖_λ = ‖V φ_λ‖_∞`, `w = φ_λ⁻¹`; KSZ15,
p. 28: weight `ϕ`, `w = 1/ϕ`; BZ10, p. 2455, notes that any weight with `∫ 1/ϕ < ∞` works).

## Main declarations

* `quasiHadamardDirDiff_distortionFunctional` — for a Lipschitz `g` whose one-sided directional
  derivatives `D(x, v) = lim_{s ↓ 0} (g(F(x) + s v) − g(F(x)))/s` exist for `ν`-a.e. `x`, the
  distortion functional is quasi-Hadamard *directionally* differentiable at every `F` with
  `g ∘ F − b` integrable and `F` a.e. strongly measurable, with any domain `V_φ`, tangentially
  to every `C₀ ⊆ C_w`, with the (in general nonlinear) derivative `h ↦ ∫ D(x, w(x) h(x)) dν(x)`.
  `quasiHadamardDirDiff_distortionFunctional_of_oneSided`: the same from right and left
  derivatives `g′₊, g′₋` at `F(x)` (piecewise `C¹` or concave Lipschitz `g`).
* `quasiHadamardTwoSidedDiff_distortionFunctional` — the two-sided notion of BZ10,
  Definition 2.1, from two-sided limits.
* `quasiHadamardDiff_distortionFunctional`, `quasiHadamardDiff_distortionFunctional_deriv` — the
  linear derivative `h ↦ ∫ g′(F(x)) w(x) h(x) dν(x)` when `g` is differentiable at `F(x)` for
  `ν`-a.e. `x` (KSZ15, Assumption 2.6 (a), p. 29; BZ10, Theorem 2.2 (b)).
  `quasiHadamardDiff_distortionOfCDF_polyWeight` is BZ10, Theorem 2.2, with their weight.
* AVaR: `avarDistortion p u = min(u/p, 1)` (BZ10, Example 2.3 and (6); KSZ15, (4)), with level
  `p ∈ (0, ∞)` (BZ: `α ∈ (0, 1)`; for a distribution function only `p ∈ (0, 1]` is
  meaningful). `quasiHadamardDirDiff_avar` (directional, always; derivative built from
  `avarDeriv`), `quasiHadamardDiff_avar` (linear when `{x | F(x) = p}` is Lebesgue-null), and the
  converse `not_quasiHadamardTwoSidedDiff_avar`: if `{F = p, w ≠ 0}` has positive measure, the
  constant direction is tangent and the domain contains the line `F + t w`, there is no
  two-sided (hence no linear) quasi-Hadamard derivative.
* Delta methods: `distortionFunctional_deltaMethod` and `avar_deltaMethod`, through
  `QuasiHadamardDirDiff.deltaMethod_sub`, with the weighted weak convergence of the normalized
  estimator `Z_n` (`w Z_n = r_n(T_n − F)`) taken as a hypothesis.

## Generality relative to the sources

* BZ10, Theorem 2.2 (pp. 2454–2455), assumes (a) `g` continuous, piecewise differentiable with
  `g′ ≤ M`, and (b) `F` takes each value `d` at which `g` is not differentiable at most once, and
  uses `w = (1 + |t|)^{−λ}`, `λ > 1`. Here `g` is `K`-Lipschitz (implied by (a) for the
  nondecreasing distortions of BZ10); no monotonicity, normalization `g(0) = 0`, `g(1) = 1` or
  piecewise differentiability is needed; any integrable weight is allowed; the domain `V_φ` is
  arbitrary (no restriction to distribution functions); and without (b) the directional result
  still holds, with a nonlinear derivative. The linear result asks that `g` be differentiable at
  `F(x)` for a.e. `x` (KSZ15, Assumption 2.6 (a)). Two caveats in comparing with (b): (i) here
  `g` is a function on `ℝ`, so where `F` takes the values `0` or `1` on a set of positive
  measure (always, for a distribution function with support bounded below or above), `g` must
  be extended past `[0, 1]` so as to be differentiable at `0` and `1` (e.g. linearly with slopes
  `g′(0+)`, `g′(1−)`); (ii) (b) implies the a.e. condition when `g` has at most countably many
  points of non-differentiability in `(0, 1)` (as for piecewise differentiable `g`) and the
  measure is atomless (Lebesgue), since then `F` takes those values on a countable set.
* KSZ15, Theorem 2.7 (p. 29), allows concave `g` with unbounded `g′` near `0`, under the weight
  condition of Assumption 2.6 (b). Non-Lipschitz `g` is not covered here; concave
  nondecreasing `g` with unbounded derivative near `0` is treated in
  `Literature/QuasiHadamardRisk.lean` (`quasiHadamardDiff_distortionFunctional_concave`).

## Deviations and what is not formalized

* As in `Statistics/QuasiHadamardBootstrap.lean`, the increments `h_n` range over bounded
  *continuous* functions: in BZ10 only the limit direction is continuous (`V_n ∈ D_λ` càdlàg),
  and KSZ15 allow discontinuous limit directions (`C_{ϕ,F₀}`). The proofs here use continuity of
  `h_n` only for measurability. `Literature/WeightedEmpiricalDF.lean` removes the restriction:
  the same results along any bounded measurable evaluation, e.g. the bounded measurable functions
  `BoundedMeasurable α` (`quasiHadamardDirDiff_distortionFunctional_eval`,
  `distortionFunctional_deltaMethod_eval`), which covers the empirical distribution function.
* The identification of `distortionOfCDF (avarDistortion p) F` with
  `AVaR_p(F) = −(1/p) ∫_0^p F^←(u) du`, `p ∈ (0, 1)`, and of `distortionOfCDF g F` with
  `−∫ x dg(F(x))`, is standard and not formalized.
* For AVaR, linearity is governed by flat parts of `F` at level `p` (`{F = p}` not null, i.e. a
  non-unique `p`-quantile), not by atoms: an atom of `F` that jumps over level `p` is harmless.
  `quasiHadamardDiff_avar` and `not_quasiHadamardTwoSidedDiff_avar` characterize the linear case.
* Here weak convergence of `Z_n` in `C_w` is a hypothesis of the delta methods. The weighted
  Donsker theorem (BZ10, Theorem A.1; KSZ15, Example 3.3) is proved in
  `Literature/WeightedEmpiricalDF.lean` (`isDonsker_weightedIndicatorClass`), with the delta
  method at the empirical distribution function (`distortionOfCDF_empiricalCDF_deltaMethod`,
  `distortionOfCDF_empiricalCDF_weakConv_gaussian`). The bootstrap for these
  functionals (BZ16, Examples 4.5–4.6 and Section 5.3) is not specialized here; in the linear
  case `QuasiHadamardDiff.conditionalDeltaMethod_of_continuous` applies directly.
* `quasiHadamardDiff_avar` assumes `{F = p}` null; the sharper condition `{F = p, w ≠ 0}` null
  of the converse is not shown to suffice for linearity.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

section General

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {ν : Measure α}

/-- The distortion functional `∫ (g(F(x)) − b(x)) dν(x)` (Bochner integral, `0` if not
integrable). With `α = ℝ`, `ν` Lebesgue and `b = 1_{[0,∞)}` this is the distortion risk measure
`ρ_g(F) = ∫_{−∞}^0 g(F) − ∫_0^∞ (1 − g(F))` of Beutner and Zähle (2010), (2), p. 2453
(`distortionOfCDF`). The general `α`, `ν`, `b` are the library's. -/
noncomputable def distortionFunctional (ν : Measure α) (g : ℝ → ℝ) (b F : α → ℝ) : ℝ :=
  ∫ x, (g (F x) - b x) ∂ν

/-- Difference quotients of a `K`-Lipschitz function in two directions differ by at most
`K |u − v|` (also for `t = 0`, where both vanish). -/
theorem abs_distortion_quot_sub_le {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (a t u v : ℝ) :
    |t⁻¹ * (g (a + t * u) - g a) - t⁻¹ * (g (a + t * v) - g a)| ≤ K * |u - v| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [inv_zero, zero_mul, sub_self, abs_zero]; positivity
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_inv]
  have h1 := hg.dist_le_mul (a + t * u) (a + t * v)
  rw [Real.dist_eq, Real.dist_eq, show a + t * u - (a + t * v) = t * (u - v) by ring,
    abs_mul] at h1
  have htp : 0 < |t| := abs_pos.2 ht
  calc |t|⁻¹ * |g (a + t * u) - g (a + t * v)| ≤ |t|⁻¹ * (K * (|t| * |u - v|)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 htp.le)
    _ = K * |u - v| := by field_simp

/-- Pointwise convergence of difference quotients along perturbed directions: if the
quotients converge along `𝓝[S] 0` in each fixed direction, they converge along `t_n → 0` in `S`
and directions `v_n → v₀` (for a Lipschitz `g`, Gateaux and Hadamard directional derivatives
agree). -/
theorem tendsto_distortion_quot {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {S : Set ℝ}
    {a : ℝ} {D : ℝ → ℝ}
    (hD : ∀ v, Tendsto (fun s => s⁻¹ * (g (a + s * v) - g a)) (𝓝[S] 0) (𝓝 (D v)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[S] 0)) {v : ℕ → ℝ} {v₀ : ℝ}
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => (t n)⁻¹ * (g (a + t n * v n) - g a)) atTop (𝓝 (D v₀)) := by
  refine ((hD v₀).comp ht).congr_dist ?_
  have hv' : Tendsto (fun n => (K : ℝ) * |v n - v₀|) atTop (𝓝 0) := by
    have := ((hv.sub_const v₀).abs).const_mul (K : ℝ)
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hv'
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_distortion_quot_sub_le hg a (t n) (v n) v₀

/-- The limit of difference quotients of a `K`-Lipschitz function is `K`-Lipschitz in the
direction and vanishes at `0`. -/
theorem lipschitzWith_of_tendsto_distortion_quot {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {S : Set ℝ} [(𝓝[S] (0 : ℝ)).NeBot] {a : ℝ} {D : ℝ → ℝ}
    (hD : ∀ v, Tendsto (fun s => s⁻¹ * (g (a + s * v) - g a)) (𝓝[S] 0) (𝓝 (D v))) :
    LipschitzWith K D ∧ D 0 = 0 := by
  refine ⟨LipschitzWith.of_dist_le_mul fun u v => ?_, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq]
    exact le_of_tendsto' ((hD u).sub (hD v)).abs fun s => abs_distortion_quot_sub_le hg a s u v
  · refine tendsto_nhds_unique (hD 0) ?_
    simp only [mul_zero, add_zero, sub_self]
    exact tendsto_const_nhds

/-- Measurability of the quotients `x ↦ (g(F(x) + t w(x) h(x)) − g(F(x)))/t`. -/
theorem aestronglyMeasurable_distortion_quot {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {w F : α → ℝ} (hw : AEStronglyMeasurable w ν) (hFm : AEStronglyMeasurable F ν) (t : ℝ)
    (h : α →ᵇ ℝ) :
    AEStronglyMeasurable (fun x => t⁻¹ * (g (F x + t * (w x * h x)) - g (F x))) ν := by
  have h1 : AEStronglyMeasurable (fun x => F x + t * (w x * h x)) ν :=
    hFm.add (aestronglyMeasurable_const.mul (hw.mul h.continuous.aestronglyMeasurable))
  exact aestronglyMeasurable_const.mul ((hg.continuous.comp_aestronglyMeasurable h1).sub
    (hg.continuous.comp_aestronglyMeasurable hFm))

variable {g : ℝ → ℝ} {K : ℝ≥0} {w F b : α → ℝ} {S : Set ℝ} {D : α → ℝ → ℝ}

/-- Measurability of the derivative integrand `x ↦ D(x, w(x) h(x))` (no measurability of `D`
is assumed: the integrand is an a.e. limit of difference quotients). -/
theorem aestronglyMeasurable_distortionDeriv (hg : LipschitzWith K g)
    (hw : AEStronglyMeasurable w ν) (hFm : AEStronglyMeasurable F ν) [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) (h : α →ᵇ ℝ) :
    AEStronglyMeasurable (fun x => D x (w x * h x)) ν := by
  obtain ⟨s, hs⟩ := (𝓝[S] (0 : ℝ)).exists_seq_tendsto
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => aestronglyMeasurable_distortion_quot hg hw hFm (s n) h)
    (hD.mono fun x hx => (hx _).comp hs)

/-- Integrability of the derivative integrand, with `|D(x, w h)| ≤ K |w(x)| ‖h‖_∞`. -/
theorem integrable_distortionDeriv (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) (h : α →ᵇ ℝ) :
    Integrable (fun x => D x (w x * h x)) ν := by
  refine Integrable.mono' ((hw.norm.mul_const ‖h‖).const_mul (K : ℝ))
    (aestronglyMeasurable_distortionDeriv hg hw.aestronglyMeasurable hFm hD h) ?_
  filter_upwards [hD] with x hx
  obtain ⟨hL, h0⟩ := lipschitzWith_of_tendsto_distortion_quot hg hx
  have := hL.dist_le_mul (w x * h x) 0
  rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (abs_nonneg _)) K.2)

/-- **The core convergence** behind the quasi-Hadamard differentiability of distortion
functionals: dominated convergence for the difference quotients, with the majorant
`K |w| (‖h₀‖_∞ + 1)` (the argument of Beutner and Zähle (2010), proof of Theorem 2.2,
(10)–(11), p. 2455, with the mean value theorem replaced by the Lipschitz bound). -/
theorem tendsto_integral_distortion_quot (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[S] 0)) {h : ℕ → α →ᵇ ℝ} {h₀ : α →ᵇ ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => ∫ x, (t n)⁻¹ * (g (F x + t n * (w x * h n x)) - g (F x)) ∂ν) atTop
      (𝓝 (∫ x, D x (w x * h₀ x) ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (K : ℝ) * (‖w x‖ * (‖h₀‖ + 1)))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_distortion_quot hg hw.aestronglyMeasurable hFm (t n) (h n)) ?_
    ((hw.norm.mul_const _).const_mul _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    refine Eventually.of_forall fun x => ?_
    have := abs_distortion_quot_sub_le hg (F x) (t n) (w x * h n x) 0
    simp only [mul_zero, add_zero, sub_self, sub_zero] at this
    rw [abs_mul (w x)] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((h n).norm_coe_le_norm x |>.trans hn.le) (abs_nonneg _)) K.2)
  · filter_upwards [hD] with x hx
    exact tendsto_distortion_quot hg hx ht
      ((((continuous_eval_const x : Continuous fun f : α →ᵇ ℝ => f x).tendsto h₀).comp hh).const_mul
        (w x))

/-- The difference quotient of the distortion functional as an integral, when `g ∘ F − b` is
integrable (Beutner and Zähle (2010), (10), p. 2455). -/
theorem inv_smul_distortionFunctional_sub (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν) (t : ℝ)
    (h : α →ᵇ ℝ) :
    t⁻¹ • (distortionFunctional ν g b (F + t • weightedEmbed w h) -
      distortionFunctional ν g b F) =
      ∫ x, t⁻¹ * (g (F x + t * (w x * h x)) - g (F x)) ∂ν := by
  have hd : Integrable (fun x => g (F x + t * (w x * h x)) - g (F x)) ν := by
    refine Integrable.mono' (((hw.norm.mul_const ‖h‖).const_mul |t|).const_mul (K : ℝ)) ?_ ?_
    · exact (hg.continuous.comp_aestronglyMeasurable (hFm.add (aestronglyMeasurable_const.mul
        (hw.aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)))).sub
        (hg.continuous.comp_aestronglyMeasurable hFm)
    · refine Eventually.of_forall fun x => ?_
      have := hg.dist_le_mul (F x + t * (w x * h x)) (F x)
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (abs_nonneg _)) (abs_nonneg _)) K.2)
  have e : distortionFunctional ν g b (F + t • weightedEmbed w h) =
      ∫ x, ((g (F x + t * (w x * h x)) - g (F x)) + (g (F x) - b x)) ∂ν := by
    unfold distortionFunctional
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, weightedEmbed_apply, smul_eq_mul]
    ring
  rw [e, integral_add hd hF, distortionFunctional, add_sub_cancel_right, smul_eq_mul,
    ← integral_const_mul]

/-- Continuity of the derivative `h ↦ ∫ D(x, w(x) h(x)) dν(x)` on all of `(α →ᵇ ℝ, ‖·‖_∞)`
(each `D(x, ·)` is `K`-Lipschitz). -/
theorem continuous_distortionDeriv (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) :
    Continuous fun h : α →ᵇ ℝ => ∫ x, D x (w x * h x) ∂ν := by
  refine continuous_iff_continuousAt.2 fun h₀ => continuousAt_of_dominated
    (bound := fun x => (K : ℝ) * (‖w x‖ * (‖h₀‖ + 1)))
    (Eventually.of_forall fun h =>
      aestronglyMeasurable_distortionDeriv hg hw.aestronglyMeasurable hFm hD h) ?_
    ((hw.norm.mul_const _).const_mul _) ?_
  · filter_upwards [(continuous_norm.tendsto h₀).eventually (gt_mem_nhds (lt_add_one ‖h₀‖))]
      with h hh
    filter_upwards [hD] with x hx
    obtain ⟨hL, h0⟩ := lipschitzWith_of_tendsto_distortion_quot hg hx
    have := hL.dist_le_mul (w x * h x) 0
    rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((h.norm_coe_le_norm x).trans hh.le) (abs_nonneg _)) K.2)
  · filter_upwards [hD] with x hx
    exact ((lipschitzWith_of_tendsto_distortion_quot hg hx).1.continuous.comp
      (continuous_const.mul (continuous_eval_const x :
        Continuous fun f : α →ᵇ ℝ => f x))).continuousAt

/-- Convergence of the difference quotients of the distortion functional along increments
`t_n → 0` within any set `S` (`S = (0, ∞)`: directional; `S = ℝ ∖ {0}`: two-sided). -/
theorem tendsto_inv_smul_distortionFunctional_sub (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[S] 0)) {h : ℕ → α →ᵇ ℝ} {h₀ : α →ᵇ ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (t n)⁻¹ • (distortionFunctional ν g b (F + t n • weightedEmbed w (h n)) -
      distortionFunctional ν g b F)) atTop (𝓝 (∫ x, D x (w x * h₀ x) ∂ν)) := by
  simp only [inv_smul_distortionFunctional_sub hg hw hFm hF]
  exact tendsto_integral_distortion_quot hg hw hFm hD ht hh

/-- **Distortion functionals are quasi-Hadamard directionally differentiable** (the library's
generalization of Beutner and Zähle (2010), Theorem 2.2, pp. 2454–2455, and of Krätschmer,
Schied and Zähle (2015), Theorem 2.7, p. 29, for Lipschitz `g`). Let `g` be `K`-Lipschitz, `w`
integrable, `F` a.e. strongly measurable with `g ∘ F − b` integrable, and suppose that for
`ν`-a.e. `x` and every `v` the limit `D(x, v) = lim_{s ↓ 0} (g(F(x) + s v) − g(F(x)))/s`
exists. Then `distortionFunctional ν g b` is quasi-Hadamard directionally differentiable at `F`
(domain `V_φ` arbitrary) along `weightedEmbed w`, tangentially to every `C₀`, with the
continuous and in general nonlinear derivative `h ↦ ∫ D(x, w(x) h(x)) dν(x)`. No condition on
the points where `g` is not differentiable is needed (compare BZ10, Theorem 2.2 (b); KSZ15,
Assumption 2.6 (a)). -/
theorem quasiHadamardDirDiff_distortionFunctional (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[>] 0)
      (𝓝 (D x v)))
    (Vφ : Set (α → ℝ)) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardDirDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, D x (w x * h x) ∂ν) :=
  ⟨(continuous_distortionDeriv hg hw hFm hD).continuousOn, fun _ _ _ _ ht ht0 hh _ =>
    tendsto_inv_smul_distortionFunctional_sub hg hw hFm hF hD
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht⟩) hh⟩

/-- **Two-sided version** (Beutner and Zähle (2010), Definition 2.1, p. 2454, increments
`h_n ∈ ℝ ∖ {0}`): as `quasiHadamardDirDiff_distortionFunctional`, with two-sided limits
`D(x, v) = lim_{s → 0, s ≠ 0} (g(F(x) + s v) − g(F(x)))/s`. -/
theorem quasiHadamardTwoSidedDiff_distortionFunctional (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[≠] 0)
      (𝓝 (D x v)))
    (Vφ : Set (α → ℝ)) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardTwoSidedDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, D x (w x * h x) ∂ν) :=
  ⟨(continuous_distortionDeriv hg hw hFm hD).continuousOn, fun _ _ _ _ ht ht0 hh _ =>
    tendsto_inv_smul_distortionFunctional_sub hg hw hFm hF hD
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun n => ht n⟩) hh⟩

/-- Difference quotients of a function differentiable at `a`, along `a + s v`, `s → 0`. -/
theorem tendsto_distortion_quot_of_hasDerivAt {a d : ℝ} (hd : HasDerivAt g d a) (v : ℝ) :
    Tendsto (fun s => s⁻¹ * (g (a + s * v) - g a)) (𝓝[≠] 0) (𝓝 (d * v)) := by
  have h1 : HasDerivAt (fun s : ℝ => a + s * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a
  have h2 : HasDerivAt g d (a + 0 * v) := by simpa using hd
  have := (h2.comp (0 : ℝ) h1).tendsto_slope_zero
  simpa [Function.comp_def, smul_eq_mul] using this

/-- **Distortion functionals are quasi-Hadamard differentiable** (linear derivative; Beutner and
Zähle (2010), Theorem 2.2, pp. 2454–2455; Krätschmer, Schied and Zähle (2015), Theorem 2.7,
p. 29, for Lipschitz `g`): if `g` is `K`-Lipschitz and has derivative `d(x)` at `F(x)` for
`ν`-a.e. `x` (KSZ15, Assumption 2.6 (a); BZ10's (b), that `F` takes each value at which `g` is
not differentiable at most once, implies it when `g` has countably many such values and `ν` is
atomless, provided `g`, a function on `ℝ`, is differentiable at `0` and `1` wherever `F` takes
these values on a set of positive measure, e.g. after a linear extension past `[0, 1]`), then
`distortionFunctional ν g b` is `QuasiHadamardDiff` at `F` along `weightedEmbed w`, any domain,
any tangent set, with derivative `h ↦ ∫ d(x) w(x) h(x) dν(x)` (BZ10, (8): `V ↦ ∫ g′(F) V`). -/
theorem quasiHadamardDiff_distortionFunctional (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν) {d : α → ℝ}
    (hd : ∀ᵐ x ∂ν, HasDerivAt g (d x) (F x)) (Vφ : Set (α → ℝ)) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, d x * (w x * h x) ∂ν) := by
  have hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[≠] 0)
      (𝓝 (d x * v)) := hd.mono fun x hx => tendsto_distortion_quot_of_hasDerivAt hx
  have hint := integrable_distortionDeriv (D := fun x v => d x * v) hg hw hFm hD
  refine (quasiHadamardTwoSidedDiff_and_isLinearOn_iff).1
    ⟨quasiHadamardTwoSidedDiff_distortionFunctional (D := fun x v => d x * v) hg hw hFm hF hD Vφ
      C₀, fun h _ h' _ => ?_, fun c h _ => ?_⟩
  · rw [← integral_add (hint h) (hint h')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    ring
  · rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- `QuasiHadamardDiff` with the derivative `h ↦ ∫ g′(F(x)) w(x) h(x) dν(x)` when `g` is
differentiable at `F(x)` for `ν`-almost every `x` (the form of KSZ15, (9), p. 29, and BZ10, (8),
p. 2454). -/
theorem quasiHadamardDiff_distortionFunctional_deriv (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) (hd : ∀ᵐ x ∂ν, DifferentiableAt ℝ g (F x))
    (Vφ : Set (α → ℝ)) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, deriv g (F x) * (w x * h x) ∂ν) :=
  quasiHadamardDiff_distortionFunctional hg hw hFm hF (hd.mono fun _ hx => hx.hasDerivAt) Vφ C₀

/-- One-sided difference quotients from one-sided derivatives: if `g` has right derivative `dR`
and left derivative `dL` at `a`, then `(g(a + s v) − g(a))/s → dR v` (`v ≥ 0`), `dL v` (`v < 0`)
as `s ↓ 0`. -/
theorem tendsto_distortion_quot_of_hasDerivWithinAt {a dR dL : ℝ}
    (hR : HasDerivWithinAt g dR (Ici a) a) (hL : HasDerivWithinAt g dL (Iic a) a) (v : ℝ) :
    Tendsto (fun s => s⁻¹ * (g (a + s * v) - g a)) (𝓝[>] 0)
      (𝓝 (if 0 ≤ v then dR * v else dL * v)) := by
  have hc : Tendsto (fun s : ℝ => a + s * v) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun s : ℝ => a + s * v) (𝓝 0) (𝓝 (a + 0 * v)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : ∀ d : ℝ, ∀ T : Set ℝ, Tendsto (slope g a) (𝓝[T] a) (𝓝 d) →
      (∀ s : ℝ, 0 < s → a + s * v ∈ T) →
      Tendsto (fun s => s⁻¹ * (g (a + s * v) - g a)) (𝓝[>] 0) (𝓝 (d * v)) := by
    intro d T hT hmem
    have h1 : Tendsto (fun s : ℝ => a + s * v) (𝓝[>] 0) (𝓝[T] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hc, eventually_mem_nhdsWithin.mono fun s hs => hmem s hs⟩
    rw [mul_comm d v]
    refine ((hT.comp h1).const_mul v).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    field_simp
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [ite_eq_right (not_le.2 hv)]
    exact key dL (Iio a) ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio a) (lt_irrefl a)).1
      (hL.mono Iio_subset_Iic_self)) fun s hs => by
        show a + s * v < a; nlinarith
  · simp only [mul_zero, add_zero, sub_self, le_refl, ite_true]
    exact tendsto_const_nhds
  · rw [ite_eq_left hv.le]
    exact key dR (Ioi a) ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).1
      (hR.mono Ioi_subset_Ici_self)) fun s hs => by
        show a < a + s * v; nlinarith

/-- **Distortion functionals with one-sided derivatives are quasi-Hadamard directionally
differentiable**: if `g` is `K`-Lipschitz with right derivative `g′₊(F(x))` and left derivative
`g′₋(F(x))` at `F(x)` for `ν`-a.e. `x` (e.g. `g` concave and Lipschitz, or continuous and
piecewise `C¹` with bounded derivative as in BZ10, Theorem 2.2 (a)), the derivative is
`h ↦ ∫ (g′₊(F) w h if w h ≥ 0, g′₋(F) w h otherwise)`, nonlinear when `g` has a kink at `F(x)`
for `x` in a set of positive measure. -/
theorem quasiHadamardDirDiff_distortionFunctional_of_oneSided (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {gR gL : ℝ → ℝ}
    (hR : ∀ᵐ x ∂ν, HasDerivWithinAt g (gR (F x)) (Ici (F x)) (F x))
    (hL : ∀ᵐ x ∂ν, HasDerivWithinAt g (gL (F x)) (Iic (F x)) (F x))
    (Vφ : Set (α → ℝ)) (C₀ : Set (α →ᵇ ℝ)) :
    QuasiHadamardDirDiff (distortionFunctional ν g b) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, (if 0 ≤ w x * h x then gR (F x) * (w x * h x)
        else gL (F x) * (w x * h x)) ∂ν) :=
  quasiHadamardDirDiff_distortionFunctional (D := fun x v => if 0 ≤ v then gR (F x) * v
      else gL (F x) * v) hg hw hFm hF
    (by filter_upwards [hR, hL] with x hxR hxL
        exact tendsto_distortion_quot_of_hasDerivWithinAt hxR hxL) Vφ C₀

end General

section DeltaMethod

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {ν : Measure α} {g : ℝ → ℝ} {K : ℝ≥0} {w F b : α → ℝ} {D : α → ℝ → ℝ}
  [MeasurableSpace (α →ᵇ ℝ)] [BorelSpace (α →ᵇ ℝ)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for distortion functionals** (Beutner and Zähle (2010), Theorem 2.5,
p. 2456; Krätschmer, Schied and Zähle (2015), Theorem 3.1, p. 31), for the directional
derivative of `quasiHadamardDirDiff_distortionFunctional`, through
`QuasiHadamardDirDiff.deltaMethod_sub`. Hypotheses as there, plus: `r_n → ∞`; for all large `n`,
`r_n(T_n − F) = w Z_n` with `Z_n : Ω_n → α →ᵇ ℝ`; `Z_n ⇝ L` in `(α →ᵇ ℝ, ‖·‖_∞)`
(Hoffmann-Jørgensen), i.e. weighted sup-norm convergence of `r_n(T_n − F)`, **taken as a
hypothesis**; `L` tight. For the empirical distribution function, whose increments jump, use
`distortionOfCDF_empiricalCDF_deltaMethod` in `Literature/WeightedEmpiricalDF.lean`, which
proves the weighted Donsker theorem (BZ10, Theorem A.1).
Conclusions: the remainder tends to `0` in outer probability and
`r_n(ρ(T_n) − ρ(F)) ⇝ L ∘ φ′⁻¹` with the possibly nonlinear `φ′`. Deviations as in
`QuasiHadamardDirDiff.deltaMethod` (Hoffmann-Jørgensen convergence, tight limit, only
`r_n → ∞`) and continuous increments (module docstring; bounded measurable increments:
`distortionFunctional_deltaMethod_eval`). -/
theorem distortionFunctional_deltaMethod (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[>] 0)
      (𝓝 (D x v)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {T : ∀ n, Ω n → α → ℝ} {Z : ∀ n, Ω n → α →ᵇ ℝ}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbed w (Z n ω) = r n • (T n ω - F))
    {L : Measure (α →ᵇ ℝ)} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionFunctional ν g b (T n ω) - distortionFunctional ν g b F) -
        ∫ x, D x (w x * Z n ω x) ∂ν‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionFunctional ν g b (T n ω) -
      distortionFunctional ν g b F)) atTop (L.map fun h => ∫ x, D x (w x * h x) ∂ν) :=
  (quasiHadamardDirDiff_distortionFunctional hg hw hFm hF hD univ univ).deltaMethod_sub
    (fun _ _ => (continuous_distortionDeriv hg hw hFm hD).continuousAt) hr
    (Eventually.of_forall fun _ _ => trivial) hZ hconv
    fun η hη => let ⟨C, hC, hL⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hL⟩

end DeltaMethod

section CDF

/-- The distortion risk functional of a distribution function `F` on `ℝ`:
`ρ_g(F) = ∫ (g(F(t)) − 1_{t ≥ 0}) dt = ∫_{−∞}^0 g(F) − ∫_0^∞ (1 − g(F))` (Beutner and Zähle
(2010), (2), p. 2453; Krätschmer, Schied and Zähle (2015), (3), p. 27). Defined for all
`F : ℝ → ℝ`. -/
noncomputable def distortionOfCDF (g F : ℝ → ℝ) : ℝ :=
  distortionFunctional volume g (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) F

/-- With `g = id`, the distortion functional is minus the mean (`meanOfCDF`), whose
quasi-Hadamard differentiability is `quasiHadamardDiff_meanOfCDF`. -/
theorem distortionOfCDF_id (F : ℝ → ℝ) : distortionOfCDF id F = -meanOfCDF F := by
  unfold distortionOfCDF distortionFunctional meanOfCDF
  rw [← integral_neg]
  congr 1
  funext t
  simp

/-- The AVaR distortion `u ↦ min(u/p, 1)`, defined on all of `ℝ` (Beutner and Zähle (2010),
Example 2.3, p. 2455, `g(x) = (x/α) ∧ 1`; Krätschmer, Schied and Zähle (2015), (4), p. 27).
For `p ∈ (0, 1)` and a distribution function `F`, `distortionOfCDF (avarDistortion p) F` is
`AVaR_p(F) = (1/p) ∫_0^p VaR_a(F) da` (BZ10, (6), p. 2454; this identification is not
formalized). For a distribution function only `p ∈ (0, 1]` is meaningful (for `p > 1` the
distortion does not reach `1` on `[0, 1]`); at `p = 1` the extension `min(u, 1)` has a kink at
`u = 1`, so use `g = id` (`distortionOfCDF_id`) when `F` reaches `1`. -/
noncomputable def avarDistortion (p u : ℝ) : ℝ := min (u / p) 1

/-- `avarDistortion p` is `1/p`-Lipschitz. -/
theorem lipschitzWith_avarDistortion {p : ℝ} (hp : 0 < p) :
    LipschitzWith (Real.toNNReal p⁻¹) (avarDistortion p) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hp.le), Real.dist_eq, Real.dist_eq]
  unfold avarDistortion
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hp,
    div_eq_inv_mul]

/-- The one-sided directional derivative of `avarDistortion p` at `u` in direction `v`:
`v/p` below the kink, `0` above it, and `min(v, 0)/p` at the kink `u = p`. -/
noncomputable def avarDeriv (p u v : ℝ) : ℝ :=
  if u < p then v / p else if p < u then 0 else min v 0 / p

/-- `avarDeriv` is the right-sided directional derivative of `avarDistortion`. -/
theorem tendsto_avarDistortion_quot {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    Tendsto (fun s => s⁻¹ * (avarDistortion p (u + s * v) - avarDistortion p u)) (𝓝[>] 0)
      (𝓝 (avarDeriv p u v)) := by
  have hc : Tendsto (fun s : ℝ => u + s * v) (𝓝[>] 0) (𝓝 u) := by
    have : Tendsto (fun s : ℝ => u + s * v) (𝓝 0) (𝓝 (u + 0 * v)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy u p with hu | rfl | hu
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), u + s * v < p := hc.eventually (gt_mem_nhds hu)
    rw [avarDeriv, ite_eq_left hu]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    unfold avarDistortion
    rw [min_eq_left ((div_le_one hp).2 hs.le), min_eq_left ((div_le_one hp).2 hu.le)]
    field_simp
    ring
  · rw [avarDeriv, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
    unfold avarDistortion
    rw [div_self hp.ne', min_self]
    rcases le_or_gt v 0 with hv | hv
    · rw [min_eq_left hv, min_eq_left ((div_le_one hp).2 (by nlinarith))]
      field_simp
      ring
    · rw [min_eq_right hv.le, min_eq_right ((one_le_div hp).2 (by nlinarith))]
      simp
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p < u + s * v := hc.eventually (lt_mem_nhds hu)
    rw [avarDeriv, ite_eq_right (not_lt.2 hu.le), ite_eq_left hu]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with s hs
    unfold avarDistortion
    rw [min_eq_right ((one_le_div hp).2 hs.le), min_eq_right ((one_le_div hp).2 hu.le)]
    simp

/-- `avarDistortion p` is differentiable off the kink `p`. -/
theorem hasDerivAt_avarDistortion {p u : ℝ} (hp : 0 < p) (hu : u ≠ p) :
    HasDerivAt (avarDistortion p) (if u < p then p⁻¹ else 0) u := by
  rcases lt_or_gt_of_ne hu with hu | hu
  · rw [ite_eq_left hu]
    have := (hasDerivAt_id u).div_const p
    rw [one_div] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with y hy
    simp only [avarDistortion, id]
    exact min_eq_left ((div_le_one hp).2 hy.le)
  · rw [ite_eq_right (not_lt.2 hu.le)]
    refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with y hy
    exact min_eq_right ((one_le_div hp).2 hy.le)

/-- **AVaR is quasi-Hadamard directionally differentiable** at every a.e. strongly measurable
`F` with `avarDistortion p ∘ F − 1_{[0,∞)}` integrable, tangentially to `C_w⟨C_w⟩` for any
integrable `w`, any domain, with derivative `h ↦ ∫ avarDeriv p (F x) (w x h x) dx`, that is
`(1/p) (∫_{F < p} w h + ∫_{F = p} min(w h, 0))`. This covers distribution functions with a flat
part at level `p`, excluded by Beutner and Zähle (2010), Theorem 2.2 (b), and Krätschmer, Schied
and Zähle (2015), Assumption 2.6 (a). Meaningful for distribution functions when
`p ∈ (0, 1]`. -/
theorem quasiHadamardDirDiff_avar {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (hw : Integrable w)
    {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun t => avarDistortion p (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (Vφ : Set (ℝ → ℝ)) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDirDiff (distortionOfCDF (avarDistortion p)) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, avarDeriv p (F x) (w x * h x)) :=
  quasiHadamardDirDiff_distortionFunctional (lipschitzWith_avarDistortion hp) hw hFm hF
    (Eventually.of_forall fun x v => tendsto_avarDistortion_quot hp (F x) v) Vφ C₀

/-- **AVaR is quasi-Hadamard differentiable** (linear derivative `h ↦ (1/p) ∫_{F < p} w h`)
when `{x | F(x) = p}` is Lebesgue-null, i.e. for a distribution function, the `p`-quantile is
unique (Beutner and Zähle (2010), Theorem 2.2 with Example 2.3, whose (b) asks that `F` take
the value `p` at most once). By `not_quasiHadamardTwoSidedDiff_avar` the condition is necessary
when `w ≠ 0` a.e. on `{F = p}`, the constant direction is tangent and the domain contains
`F + t w` (e.g. `V_φ = univ`, `C₀ = univ`). Meaningful for distribution functions when
`p ∈ (0, 1]`. -/
theorem quasiHadamardDiff_avar {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (hw : Integrable w)
    {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun t => avarDistortion p (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hFp : volume {x | F x = p} = 0) (Vφ : Set (ℝ → ℝ)) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionOfCDF (avarDistortion p)) Vφ F (weightedEmbed w) C₀
      (fun h => ∫ x, (if F x < p then p⁻¹ else 0) * (w x * h x)) :=
  quasiHadamardDiff_distortionFunctional (lipschitzWith_avarDistortion hp) hw hFm hF
    ((measure_eq_zero_iff_ae_notMem.1 hFp).mono fun _ hx => hasDerivAt_avarDistortion hp hx)
    Vφ C₀

/-- `avarDeriv p u v + avarDeriv p u (−v) = −(|v|/p) 1_{u = p}`: the defect of linearity of
the AVaR directional derivative sits at the kink. -/
theorem avarDeriv_add_neg (p u v : ℝ) :
    avarDeriv p u v + avarDeriv p u (-v) =
      -({u' : ℝ | u' = p}.indicator (fun _ => |v| / p) u) := by
  unfold avarDeriv
  by_cases hlt : u < p
  · simp only [hlt, ite_true, indicator, mem_ofPred_eq, hlt.ne, ite_false, neg_zero]
    ring
  by_cases hgt : p < u
  · simp [hlt, hgt, indicator, hgt.ne']
  · have hu : u = p := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
    subst hu
    simp only [lt_irrefl, ite_false, indicator, mem_ofPred_eq, ite_true]
    rcases le_or_gt 0 v with hv | hv
    · rw [min_eq_right hv, min_eq_left (neg_nonpos.2 hv), abs_of_nonneg hv]
      ring
    · rw [min_eq_left hv.le, min_eq_right (neg_nonneg.2 hv.le), abs_of_neg hv]
      ring

/-- **AVaR is not two-sided quasi-Hadamard differentiable at a flat part** (the library's
converse to `quasiHadamardDiff_avar`): if `{x | F(x) = p, w(x) ≠ 0}` has positive Lebesgue
measure, the constant direction `1` lies in the tangent set `C₀` and the domain `V_φ` contains
the line `F + t w` (`t ∈ ℝ`; e.g. `V_φ = univ`, `C₀ = univ`), there is no two-sided
quasi-Hadamard derivative (Beutner and Zähle (2010), Definition 2.1) tangentially to
`C₀⟨C_w⟩`, for any candidate `φ′` (a fortiori none that is linear). The functions `F + t w` are
in general not distribution functions; the failure for a domain of distribution functions is
not formalized. Proof: along the constant direction `1` with `t_n = ±1/(n+1)` the two one-sided
limits differ by `(1/p) ∫_{F = p} |w| > 0`. -/
theorem not_quasiHadamardTwoSidedDiff_avar {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (hw : Integrable w)
    {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun t => avarDistortion p (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hFp : volume ({x | F x = p} ∩ {x | w x ≠ 0}) ≠ 0) {Vφ : Set (ℝ → ℝ)}
    {C₀ : Set (ℝ →ᵇ ℝ)} (hC : BoundedContinuousFunction.const ℝ 1 ∈ C₀)
    (hdom : ∀ t : ℝ, F + t • weightedEmbed w (BoundedContinuousFunction.const ℝ 1) ∈ Vφ)
    (φ' : (ℝ →ᵇ ℝ) → ℝ) :
    ¬ QuasiHadamardTwoSidedDiff (distortionOfCDF (avarDistortion p)) Vφ F (weightedEmbed w)
      C₀ φ' := by
  intro hd
  have hdir := quasiHadamardDirDiff_avar hp hw hFm hF univ univ
  set ρ := distortionOfCDF (avarDistortion p) with hρ
  set D : (ℝ →ᵇ ℝ) → ℝ := fun h => ∫ x, avarDeriv p (F x) (w x * h x) with hD
  set e : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 1 with he
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := hd.tendsto _ (fun _ => e) e hC (fun n => (hpos n).ne') ht tendsto_const_nhds
    (fun _ => hdom _)
  have h2 := hdir.tendsto _ (fun _ => e) e trivial hpos ht tendsto_const_nhds (fun _ => trivial)
  have h3 := hd.tendsto (fun n => -(1 / ((n : ℝ) + 1))) (fun _ => e) e hC
    (fun n => neg_ne_zero.2 (hpos n).ne') (by simpa using ht.neg) tendsto_const_nhds
    (fun _ => hdom _)
  have h4 := hdir.tendsto _ (fun _ => -e) (-e) trivial hpos ht tendsto_const_nhds
    (fun _ => trivial)
  have hq : ∀ n : ℕ, (-(1 / ((n : ℝ) + 1)))⁻¹ •
      (ρ (F + (-(1 / ((n : ℝ) + 1))) • weightedEmbed w e) - ρ F) =
      -((1 / ((n : ℝ) + 1))⁻¹ • (ρ (F + (1 / ((n : ℝ) + 1)) • weightedEmbed w (-e)) - ρ F)) :=
    fun n => by rw [map_neg, smul_neg, neg_smul, inv_neg, neg_smul]
  simp only [hq] at h3
  have e1 : φ' e = D e := tendsto_nhds_unique h1 h2
  have e2 : φ' e = -D (-e) := tendsto_nhds_unique h3 h4.neg
  have hint := integrable_distortionDeriv (S := Ioi 0) (lipschitzWith_avarDistortion hp) hw hFm
    (Eventually.of_forall fun x v => tendsto_avarDistortion_quot hp (F x) v)
  set f : ℝ → ℝ := {x | F x = p}.indicator fun x => |w x| / p with hf
  have hfx : ∀ x, avarDeriv p (F x) (w x * e x) + avarDeriv p (F x) (w x * (-e) x) = -f x :=
    fun x => by
      have := avarDeriv_add_neg p (F x) (w x)
      simp only [he, BoundedContinuousFunction.coe_neg, Pi.neg_apply,
        BoundedContinuousFunction.const_apply, mul_one, mul_neg, hf, indicator,
        mem_ofPred_eq] at this ⊢
      exact this
  have hfint : Integrable f := by
    refine ((hint e).add (hint (-e))).neg.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply, Pi.add_apply, hfx, neg_neg]
  have hsum : ∫ x, f x = 0 := by
    have : D e + D (-e) = -∫ x, f x := by
      rw [hD, ← integral_add (hint e) (hint (-e)), ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall hfx)
    linarith
  have hsupp : Function.support f = {x | F x = p} ∩ {x | w x ≠ 0} := by
    ext x
    simp only [Function.mem_support, hf, indicator, mem_inter_iff, mem_ofPred_eq]
    by_cases hx : F x = p
    · simp [hx, hp.ne']
    · simp [hx]
  have hnn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x => by
    simp only [Pi.zero_apply, hf, indicator]
    split_ifs
    · exact div_nonneg (abs_nonneg _) hp.le
    · exact le_rfl
  have := (integral_pos_iff_support_of_nonneg_ae hnn hfint).2
    (by rw [hsupp]; exact pos_iff_ne_zero.2 hFp)
  linarith

/-- **Beutner and Zähle (2010), Theorem 2.2** (pp. 2454–2455), with their weight
`φ_λ⁻¹ = (1 + |t|)^{−λ}`, `λ > 1`: for a `K`-Lipschitz `g` (their (a)) and an a.e. strongly
measurable `F` with `g ∘ F − 1_{[0,∞)}` integrable and `g` differentiable at `F(x)` for a.e. `x`
(in place of their (b); see the module docstring for the comparison, including the extension of
`g` past `[0, 1]`), `ρ_g` is quasi-Hadamard differentiable at `F` tangentially to `C_λ⟨C_λ⟩`
(any domain) with derivative `V ↦ ∫ g′(F(t)) V(t) dt`, here
`h ↦ ∫ g′(F(t)) (1 + |t|)^{−λ} h(t) dt`. Increments are continuous; see the module docstring
(and `quasiHadamardDiff_distortionFunctional_eval` for bounded measurable increments). -/
theorem quasiHadamardDiff_distortionOfCDF_polyWeight {lam : ℝ} (hlam : 1 < lam) {g : ℝ → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun t => g (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (F x)) (Vφ : Set (ℝ → ℝ)) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionOfCDF g) Vφ F (weightedEmbed fun t : ℝ => (1 + ‖t‖) ^ (-lam))
      C₀ (fun h => ∫ x, deriv g (F x) * ((1 + ‖x‖) ^ (-lam) * h x)) :=
  quasiHadamardDiff_distortionFunctional_deriv hg (integrable_polyWeight hlam) hFm hF hd Vφ C₀

/-- `quasiHadamardDiff_distortionOfCDF_polyWeight` for a nondecreasing `F` (a distribution
function), which is measurable. -/
theorem quasiHadamardDiff_distortionOfCDF_polyWeight_of_monotone {lam : ℝ} (hlam : 1 < lam)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {F : ℝ → ℝ} (hFmono : Monotone F)
    (hF : Integrable fun t => g (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (F x)) (Vφ : Set (ℝ → ℝ)) (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (distortionOfCDF g) Vφ F (weightedEmbed fun t : ℝ => (1 + ‖t‖) ^ (-lam))
      C₀ (fun h => ∫ x, deriv g (F x) * ((1 + ‖x‖) ^ (-lam) * h x)) :=
  quasiHadamardDiff_distortionOfCDF_polyWeight hlam hg hFmono.measurable.aestronglyMeasurable hF
    hd Vφ C₀

end CDF

section AVaRDeltaMethod

variable [MeasurableSpace (ℝ →ᵇ ℝ)] [BorelSpace (ℝ →ᵇ ℝ)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for AVaR** (Beutner and Zähle (2010), Theorem 2.5 with Example 2.3;
Krätschmer, Schied and Zähle (2015), Theorem 3.1), for the directional derivative of
`quasiHadamardDirDiff_avar`, hence also at levels `p` where `F` is flat: if `r_n → ∞`,
`r_n(T_n − F) = w Z_n` for all large `n`, and `Z_n ⇝ L` in `(ℝ →ᵇ ℝ, ‖·‖_∞)` with `L` tight (the
weighted sup-norm convergence is a hypothesis), then `r_n(ρ(T_n) − ρ(F)) ⇝ L ∘ φ′⁻¹` with
`φ′(h) = ∫ avarDeriv p (F x) (w x h x) dx`, and the remainder tends to `0` in outer probability.
At a flat part `φ′` is nonlinear, so a Gaussian `L` gives a non-Gaussian limit. -/
theorem avar_deltaMethod {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (hw : Integrable w)
    {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun t => avarDistortion p (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {T : ∀ n, Ω n → ℝ → ℝ} {Z : ∀ n, Ω n → ℝ →ᵇ ℝ}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbed w (Z n ω) = r n • (T n ω - F))
    {L : Measure (ℝ →ᵇ ℝ)} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionOfCDF (avarDistortion p) (T n ω) -
          distortionOfCDF (avarDistortion p) F) -
        ∫ x, avarDeriv p (F x) (w x * Z n ω x)‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionOfCDF (avarDistortion p) (T n ω) -
      distortionOfCDF (avarDistortion p) F)) atTop
      (L.map fun h => ∫ x, avarDeriv p (F x) (w x * h x)) :=
  distortionFunctional_deltaMethod (lipschitzWith_avarDistortion hp) hw hFm hF
    (Eventually.of_forall fun x v => tendsto_avarDistortion_quot hp (F x) v) hr hZ hconv hcpt

end AVaRDeltaMethod

end EmpiricalProcess
