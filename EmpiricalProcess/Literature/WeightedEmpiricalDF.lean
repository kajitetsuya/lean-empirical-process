/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.QuasiHadamardRisk
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.Donsker.Sequential

/-!
# Distortion functionals at the empirical distribution function

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15), and
E. Beutner and H. Zähle, *A modified functional delta method and its application to the
estimation of risk functionals*, J. Multivariate Anal. 101 (2010), 2452–2463 (BZ10). Definitions
and encodings as in `Statistics/QuasiHadamard.lean`, `Statistics/DistortionFunctional.lean` and
`Literature/QuasiHadamardRisk.lean` (`distortionFunctional`, `distortionOfCDF`,
`QuasiHadamardDirDiff`, `QuasiHadamardDiff`); `IsDonsker`, `canonLaw`, `canonSample` as in
`Donsker/Predicates.lean`; `WeakConv` is Hoffmann-Jørgensen weak convergence.

## The problem

The quasi-Hadamard results of `Statistics/DistortionFunctional.lean` and
`Literature/QuasiHadamardRisk.lean` take increments `w h` with `h` bounded and *continuous*
(`weightedEmbed w` on `α →ᵇ ℝ`), so their delta methods do not apply to the empirical
distribution function `𝔽ₙ`, which jumps. KSZ15 (p. 28) work with the càdlàg spaces `D_{ϕ,F₀}` and
`C_{ϕ,F₀}`, whose members may jump. This file removes the restriction.

## Main declarations

**1. Increments with jumps.** `IsBoundedEval ν e`: a linear map `e : E₀ → (α → ℝ)` from a normed
space with `|e(h)(x)| ≤ ‖h‖` and `ν`-a.e. strongly measurable values; `weightedEmbedOf w e`,
`h ↦ w e(h)`. The model case is `E₀ = BoundedMeasurable α = B_m(α)`, the bounded measurable
functions with the sup norm (a closed submodule of `ℓ^∞(α)`,
`isClosed_boundedMeasurableSubmodule`), with `e = boundedMeasurableEval α`
(`isBoundedEval_boundedMeasurableEval`); `α →ᵇ ℝ` with its coercion is another instance (not
stated). Along any bounded measurable evaluation:
* `quasiHadamardDirDiff_distortionFunctional_eval`, `..._TwoSidedDiff_..._eval`,
  `quasiHadamardDiff_distortionFunctional_eval`, `..._of_oneSided_eval` (Lipschitz `g`; the
  generalizations of `quasiHadamardDirDiff_distortionFunctional` and its variants), and
  `distortionFunctional_deltaMethod_eval`;
* `quasiHadamardDiff_distortionFunctional_concave_eval` (concave `g` with possibly unbounded
  derivative at `0`, KSZ15, Theorem 2.7, p. 29) and `distortionFunctional_concave_deltaMethod_eval`.
The proofs are those of the continuous case (dominated convergence); continuity of `h` was used
there only for measurability, which `IsBoundedEval` provides. Here `α` need not carry a topology.

**2. Weighted empirical process.** `weightedIndicator φ t x = φ(t) (1_{x ≤ t} − 1_{0 ≤ t})`,
`weightedIndicatorClass φ`, `empiricalCDF n ω` (`𝔽ₙ` of the first `n` coordinates),
`weightedEmpProc P φ n ω = φ √n (𝔽ₙ − F) ∈ B_m(ℝ)`, `F = cdf P`.
* `exists_weakConv_weightedEmpProc`: if `weightedIndicatorClass φ` is `P`-Donsker and `φ` is
  measurable, then `weightedEmpProc P φ ⇝ L` in `B_m(ℝ)` for a tight Borel probability `L`; that
  is, `√n (𝔽ₙ − F)` converges in the weighted sup norm `‖v‖_φ = ‖v φ‖_∞`.
* `isDonsker_weightedIndicatorClass` (**the weighted Donsker theorem**, proved): for a
  right-continuous weight `φ ≥ 0` and a measurable envelope `G ∈ L₂(P)` of the class,
  `weightedIndicatorClass φ` is `P`-Donsker. Each half `{f_t : t < 0}`, `{f_t : t ≥ 0}` is
  VC-subgraph and pointwise measurable, so the uniform-entropy theorem applies
  (`isDonskerL2_of_vc`, van der Vaart and Wellner (2023), Theorem 2.5.2 with Theorem 2.6.8), and
  `IsDonskerL2.union` joins the halves. `isDonsker_weightedIndicatorClass_of_integrable_sq` is
  the form of KSZ15, Example 3.3, p. 32 (`∫ φ² dF < ∞`, continuous, nonincreasing on `(−∞, 0]`,
  nondecreasing on `[0, ∞)`, envelope `φ` by `abs_weightedIndicator_le`); KSZ15 derive it from
  Shorack and Wellner (1986), Theorem 6.2.1, and BZ10, Theorem A.1, p. 2462, treat
  `φ = (1 + |t|)^λ` the same way; these are cited for provenance only.

**3. Delta method at `𝔽ₙ`.**
* `distortionOfCDF_empiricalCDF_deltaMethod` (Lipschitz `g`, directional derivative),
  `distortionOfCDF_empiricalCDF_deltaMethod_of_integrable_sq` (KSZ15's conditions),
  `avar_empiricalCDF_deltaMethod`,
  `distortionOfCDF_empiricalCDF_concave_deltaMethod` (concave `g`): remainder `→ 0` in outer
  probability and `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ L ∘ ρ̇⁻¹`.
* Normal limit: `distortionOfCDF_empiricalCDF_weakConv_gaussian` (`g` differentiable at `F(x)`
  for a.e. `x`): `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ N(0, Var_P ψ)`,
  `ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx` (`iicKernelIntegral`), via Fubini
  (`integral_mul_empiricalCDF_sub`) and the central limit theorem
  (`weakConv_inv_sqrt_mul_sum_sub_gaussianReal`); `avar_empiricalCDF_weakConv_gaussian`.
* Non-vacuity, with every hypothesis (including the Donsker property) verified:
  `avar_empiricalCDF_weakConv_gaussian_unitUniform` (normal limit of the empirical AVaR at level
  `1/2` under the uniform law on `[0, 1]`, `φ(t) = (1 + |t|)²`; the variance is `5/48`,
  `variance_iicKernelIntegral_avar_unitUniform` in `Literature/DistortionAsymptoticVariance.lean`);
  `concave_empiricalCDF_deltaMethod_negExpLaw` (the concave delta method for `g(u) = u^{3/4}`,
  whose derivative is unbounded at `0`, under the law of `−E`, `E` standard
  exponential, with `φ(t) = e^{|t|/3}`); and the degenerate `avar_empiricalCDF_deltaMethod_dirac`
  (`P = δ₀`, `isDonsker_dirac_weightedIndicatorClass`).

## Conventions and deviations

* Sample: the coordinates of `(ℝ^ℕ, P^ℕ)` (`canonLaw P`, `canonSample`), rate `√n`.
  `distortionOfCDF g F = ∫ (g(F(t)) − 1_{t ≥ 0}) dt` (BZ10, (2), p. 2453; KSZ15, (3), p. 27).
* The weight enters as `w = 1/φ` (KSZ15's `‖v‖_ϕ = ‖v ϕ‖_∞`, p. 28). KSZ15 print `ϕ` as
  nondecreasing on `(−∞, 0]` and nonincreasing on `[0, ∞)`; with `ϕ ≥ 1` and `∫ 1/ϕ < ∞`
  (their Remark 2.13 (iv), p. 31) the intended shape is the reverse, used here.
* The tangent space `B_m(ℝ)` (all bounded measurable functions, sup norm after weighting) is
  larger than KSZ15's `D_{ϕ,F₀}` (càdlàg, vanishing outside `[F₀^→(0), F₀^←(1)]`), and the
  differentiability holds tangentially to all of it (no analogue of `C_{ϕ,F₀}` is needed).
  Weak convergence is Hoffmann-Jørgensen convergence in `B_m(ℝ)` with its Borel σ-field, not
  KSZ15's convergence for the projection σ-field (p. 31); no measurability of
  `ρ_g(𝔽ₙ)` is needed (KSZ15, proof of Theorem 3.1, p. 32).
* In the delta method at `𝔽ₙ` the weight `φ` need only be measurable and positive with
  `∫ 1/φ < ∞`, given the Donsker property; that property needs only right-continuity of `φ` and
  an `L₂(P)` envelope (`isDonsker_weightedIndicatorClass`); continuity, `φ ≥ 1` and the
  monotonicity are used only to take `φ` itself as the envelope.
* Differentiability of `g`: the linear results (`quasiHadamardDiff_distortionFunctional_eval`,
  `distortionOfCDF_empiricalCDF_weakConv_gaussian`) ask that `g` be differentiable at `F(x)` for
  a.e. `x`, including where `F(x) ∈ {0, 1}`; for a law with support bounded below or above this
  is a condition at `0` or `1` (e.g. after extending `g` past `[0, 1]`), stronger than KSZ15,
  Assumption 2.6 (a), p. 29, which concerns only `x ∈ (F₀^→(0), F₀^←(1))`. The concave results
  use derivatives within `[0, 1]` (one-sided at `1`), and `F > 0` a.e.
* Concave case: KSZ15 restrict increments to `[F₀^→(0), F₀^←(1)]`; here the weight `1/φ` must
  vanish a.e. on `{F = 0}`, which for `w = 1/φ > 0` forces `F > 0` a.e. (hypothesis of
  `distortionOfCDF_empiricalCDF_concave_deltaMethod`). Allowing `w = 1_{F > 0}/φ` would need the
  delta method with `√n (𝔽ₙ − F) = w Zₙ` only almost surely; not formalized.
* `ψ` is centred at `0` (`1_{0 ≤ x}`) rather than at its mean; the variance is unaffected.

The limit `L` is identified as the law of the weighted `F`-Brownian bridge (centred Gaussian
coordinate process with covariance `φ(s) φ(t) (F(s ∧ t) − F(s) F(t))`) in
`Literature/WeightedBrownianBridge.lean`.

## Not formalized

* General
  law-invariant risk measures (KSZ15, Theorem 2.4; its finite-family case is
  `quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval` in
  `Literature/QuasiHadamardRiskDirectional.lean`; that file also contains the concave delta
  method at `𝔽ₙ` without differentiability of `g`) and strong laws (KSZ15, Theorem 3.6).
* The bootstrap at `𝔽ₙ` is treated elsewhere (E. Beutner and H. Zähle, *Functional delta-method
  for the bootstrap of quasi-Hadamard differentiable functionals*, Electron. J. Stat. 10 (2016),
  1181–1222): Efron's bootstrap in outer probability in `Literature/DistortionBootstrap.lean`,
  almost surely in `Literature/DistortionBootstrapAS.lean`; their Corollary 4.2 (ii) and the
  Bayesian and exchangeable bootstrap (Theorem 5.2 (b)) in
  `Literature/DistortionBootstrapExchangeable.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### Increments along an evaluation map -/

section Eval

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α}

/-- A linear map `e : E₀ → (α → ℝ)` from a normed space into the functions on `α` is a
**bounded measurable evaluation** for `ν` if `|e(h)(x)| ≤ ‖h‖` for all `h`, `x`, and every
`e(h)` is `ν`-a.e. strongly measurable. (The library's device. The model example is the
coercion of the bounded measurable functions `BoundedMeasurable α`,
`isBoundedEval_boundedMeasurableEval`; the coercion of `α →ᵇ ℝ` for a topological `α` with
`OpensMeasurableSpace α` is another, not stated as a lemma.) -/
structure IsBoundedEval (ν : Measure α) (e : E₀ →ₗ[ℝ] (α → ℝ)) : Prop where
  abs_le : ∀ h x, |e h x| ≤ ‖h‖
  aestronglyMeasurable : ∀ h, AEStronglyMeasurable (e h) ν

/-- The increments `V = w e(h)`: the linear map `h ↦ (x ↦ w(x) e(h)(x))` (the library's
encoding; `weightedEmbed w` is the case `E₀ = α →ᵇ ℝ`, `e` the coercion). -/
noncomputable def weightedEmbedOf (w : α → ℝ) (e : E₀ →ₗ[ℝ] (α → ℝ)) : E₀ →ₗ[ℝ] (α → ℝ) where
  toFun h x := w x * e h x
  map_add' g h := by
    funext x
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' c g := by
    funext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [MeasurableSpace α] in
theorem weightedEmbedOf_apply (w : α → ℝ) (e : E₀ →ₗ[ℝ] (α → ℝ)) (h : E₀) (x : α) :
    weightedEmbedOf w e h x = w x * e h x := rfl

variable {e : E₀ →ₗ[ℝ] (α → ℝ)}

/-- `|e(h)(x) − e(h')(x)| ≤ ‖h − h'‖`. -/
theorem IsBoundedEval.abs_sub_le (he : IsBoundedEval ν e) (h h' : E₀) (x : α) :
    |e h x - e h' x| ≤ ‖h - h'‖ := by
  have := he.abs_le (h - h') x
  rwa [map_sub, Pi.sub_apply] at this

/-- Each evaluation `h ↦ e(h)(x)` is continuous (`1`-Lipschitz). -/
theorem IsBoundedEval.continuous_apply (he : IsBoundedEval ν e) (x : α) :
    Continuous fun h => e h x :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun h h' => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact he.abs_sub_le h h' x)

/-- The continuous linear functional `h ↦ ∫ w e(h) dν` for an integrable `w`, of norm at most
`∫ |w| dν` (the analogue of `weightedIntegral`). -/
noncomputable def weightedIntegralOf (he : IsBoundedEval ν e) {w : α → ℝ} (hw : Integrable w ν) :
    E₀ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ x, w x * e h x ∂ν
      map_add' := fun g h => by
        have hi : ∀ h : E₀, Integrable (fun x => w x * e h x) ν := fun h =>
          hw.mul_bdd (he.aestronglyMeasurable h) (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]; exact he.abs_le h x)
        rw [← integral_add (hi g) (hi h)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    (∫ x, ‖w x‖ ∂ν) fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ x, w x * e h x ∂ν‖ ≤ ∫ x, ‖w x‖ * ‖h‖ ∂ν := by
            refine norm_integral_le_of_norm_le (hw.norm.mul_const _)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul, Real.norm_eq_abs (e h x)]
            exact mul_le_mul_of_nonneg_left (he.abs_le h x) (norm_nonneg _)
        _ = (∫ x, ‖w x‖ ∂ν) * ‖h‖ := integral_mul_const _ _

theorem weightedIntegralOf_apply (he : IsBoundedEval ν e) {w : α → ℝ} (hw : Integrable w ν)
    (h : E₀) : weightedIntegralOf he hw h = ∫ x, w x * e h x ∂ν := rfl

end Eval

/-! ### The space of bounded measurable functions -/

section BoundedMeasurable

variable (α : Type*) [MeasurableSpace α]

/-- The bounded measurable functions on `α`, as a submodule of `ℓ^∞(α)` with the sup norm. -/
def boundedMeasurableSubmodule : Submodule ℝ (LInf α) where
  carrier := {f | Measurable (f : α → ℝ)}
  add_mem' {f g} hf hg := by
    show Measurable (⇑(f + g) : α → ℝ)
    rw [FunLike.coe_add]
    exact hf.add hg
  zero_mem' := by
    show Measurable (⇑(0 : LInf α) : α → ℝ)
    rw [FunLike.coe_zero]
    exact measurable_const
  smul_mem' c f hf := by
    show Measurable (⇑(c • f) : α → ℝ)
    rw [FunLike.coe_smul]
    exact hf.const_smul c

/-- The normed space `B_m(α)` of bounded measurable functions `α → ℝ` with the sup norm (the
library's tangent space for increments with jumps). -/
abbrev BoundedMeasurable := ↥(boundedMeasurableSubmodule α)

/-- The coercion `B_m(α) → (α → ℝ)` as a linear map. -/
noncomputable def boundedMeasurableEval : BoundedMeasurable α →ₗ[ℝ] (α → ℝ) where
  toFun h x := (h : LInf α) x
  map_add' g h := by
    funext x
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
  map_smul' c g := by
    funext x
    simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

variable {α}

theorem boundedMeasurableEval_apply (h : BoundedMeasurable α) (x : α) :
    boundedMeasurableEval α h x = (h : LInf α) x := rfl

theorem measurable_boundedMeasurableEval (h : BoundedMeasurable α) :
    Measurable (boundedMeasurableEval α h) := h.2

/-- The coercion of `B_m(α)` is a bounded measurable evaluation, for every measure. -/
theorem isBoundedEval_boundedMeasurableEval (ν : Measure α) :
    IsBoundedEval ν (boundedMeasurableEval α) :=
  ⟨fun h x => abs_apply_le_norm (h : LInf α) x,
    fun h => (measurable_boundedMeasurableEval h).aestronglyMeasurable⟩

/-- `B_m(α)` is closed in `ℓ^∞(α)` (a uniform limit of measurable functions is measurable). -/
theorem isClosed_boundedMeasurableSubmodule :
    IsClosed (boundedMeasurableSubmodule α : Set (LInf α)) := by
  refine IsSeqClosed.isClosed fun f f₀ hf hlim => ?_
  show Measurable (f₀ : α → ℝ)
  exact measurable_of_tendsto_metrizable (f := fun n => (f n : α → ℝ)) hf
    (tendsto_pi_nhds.2 fun x => ((continuous_apply_linf x).tendsto f₀).comp hlim)

end BoundedMeasurable

/-! ### Lipschitz distortions along a bounded measurable evaluation -/

section Lipschitz

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ℝ → ℝ} {K : ℝ≥0} {w F b : α → ℝ} {S : Set ℝ}
  {D : α → ℝ → ℝ}

/-- Measurability of the quotients `x ↦ (g(F(x) + t w(x) e(h)(x)) − g(F(x)))/t`. -/
theorem aestronglyMeasurable_distortion_quot_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : AEStronglyMeasurable w ν) (hFm : AEStronglyMeasurable F ν)
    (t : ℝ) (h : E₀) :
    AEStronglyMeasurable (fun x => t⁻¹ * (g (F x + t * (w x * e h x)) - g (F x))) ν := by
  have h1 : AEStronglyMeasurable (fun x => F x + t * (w x * e h x)) ν :=
    hFm.add (aestronglyMeasurable_const.mul (hw.mul (he.aestronglyMeasurable h)))
  exact aestronglyMeasurable_const.mul ((hg.continuous.comp_aestronglyMeasurable h1).sub
    (hg.continuous.comp_aestronglyMeasurable hFm))

/-- Measurability of the derivative integrand `x ↦ D(x, w(x) e(h)(x))`. -/
theorem aestronglyMeasurable_distortionDeriv_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : AEStronglyMeasurable w ν) (hFm : AEStronglyMeasurable F ν)
    [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) (h : E₀) :
    AEStronglyMeasurable (fun x => D x (w x * e h x)) ν := by
  obtain ⟨s, hs⟩ := (𝓝[S] (0 : ℝ)).exists_seq_tendsto
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => aestronglyMeasurable_distortion_quot_eval he hg hw hFm (s n) h)
    (hD.mono fun x hx => (hx _).comp hs)

/-- `|D(x, w e(h))| ≤ K |w(x)| M` a.e. when `‖h‖ ≤ M`. -/
theorem abs_distortionDeriv_eval_le (he : IsBoundedEval ν e) (hg : LipschitzWith K g)
    [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) {M : ℝ} {h : E₀} (hM : ‖h‖ ≤ M) :
    ∀ᵐ x ∂ν, ‖D x (w x * e h x)‖ ≤ K * (‖w x‖ * M) := by
  filter_upwards [hD] with x hx
  obtain ⟨hL, h0⟩ := lipschitzWith_of_tendsto_distortion_quot hg hx
  have := hL.dist_le_mul (w x * e h x) 0
  rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((he.abs_le h x).trans hM) (abs_nonneg _)) K.2)

/-- Integrability of the derivative integrand. -/
theorem integrable_distortionDeriv_eval (he : IsBoundedEval ν e) (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν) [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) (h : E₀) :
    Integrable (fun x => D x (w x * e h x)) ν :=
  Integrable.mono' ((hw.norm.mul_const ‖h‖).const_mul (K : ℝ))
    (aestronglyMeasurable_distortionDeriv_eval he hg hw.aestronglyMeasurable hFm hD h)
    (abs_distortionDeriv_eval_le he hg hD le_rfl)

/-- **The core convergence** (dominated convergence with the majorant `K |w| (‖h₀‖ + 1)`, as in
`tendsto_integral_distortion_quot`), for increments along a bounded measurable evaluation. -/
theorem tendsto_integral_distortion_quot_eval (he : IsBoundedEval ν e) (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[S] 0)) {h : ℕ → E₀} {h₀ : E₀}
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => ∫ x, (t n)⁻¹ * (g (F x + t n * (w x * e (h n) x)) - g (F x)) ∂ν) atTop
      (𝓝 (∫ x, D x (w x * e h₀ x) ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (K : ℝ) * (‖w x‖ * (‖h₀‖ + 1)))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_distortion_quot_eval he hg hw.aestronglyMeasurable hFm (t n) (h n))
    ?_ ((hw.norm.mul_const _).const_mul _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    refine Eventually.of_forall fun x => ?_
    have := abs_distortion_quot_sub_le hg (F x) (t n) (w x * e (h n) x) 0
    simp only [mul_zero, add_zero, sub_self, sub_zero] at this
    rw [abs_mul (w x)] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((he.abs_le (h n) x).trans hn.le) (abs_nonneg _)) K.2)
  · filter_upwards [hD] with x hx
    exact tendsto_distortion_quot hg hx ht
      ((((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x))

/-- The difference quotient of the distortion functional as an integral. -/
theorem inv_smul_distortionFunctional_sub_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) (t : ℝ) (h : E₀) :
    t⁻¹ • (distortionFunctional ν g b (F + t • weightedEmbedOf w e h) -
      distortionFunctional ν g b F) =
      ∫ x, t⁻¹ * (g (F x + t * (w x * e h x)) - g (F x)) ∂ν := by
  have hd : Integrable (fun x => g (F x + t * (w x * e h x)) - g (F x)) ν := by
    refine Integrable.mono' (((hw.norm.mul_const ‖h‖).const_mul |t|).const_mul (K : ℝ)) ?_ ?_
    · exact (hg.continuous.comp_aestronglyMeasurable (hFm.add (aestronglyMeasurable_const.mul
        (hw.aestronglyMeasurable.mul (he.aestronglyMeasurable h))))).sub
        (hg.continuous.comp_aestronglyMeasurable hFm)
    · refine Eventually.of_forall fun x => ?_
      have := hg.dist_le_mul (F x + t * (w x * e h x)) (F x)
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he.abs_le h x) (abs_nonneg _)) (abs_nonneg _)) K.2)
  have ee : distortionFunctional ν g b (F + t • weightedEmbedOf w e h) =
      ∫ x, ((g (F x + t * (w x * e h x)) - g (F x)) + (g (F x) - b x)) ∂ν := by
    unfold distortionFunctional
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, weightedEmbedOf_apply, smul_eq_mul]
    ring
  rw [ee, integral_add hd hF, distortionFunctional, add_sub_cancel_right, smul_eq_mul,
    ← integral_const_mul]

/-- Continuity of the derivative `h ↦ ∫ D(x, w(x) e(h)(x)) dν(x)` on all of `E₀`. -/
theorem continuous_distortionDeriv_eval (he : IsBoundedEval ν e) (hg : LipschitzWith K g)
    (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν) [(𝓝[S] (0 : ℝ)).NeBot]
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v))) :
    Continuous fun h : E₀ => ∫ x, D x (w x * e h x) ∂ν := by
  refine continuous_iff_continuousAt.2 fun h₀ => continuousAt_of_dominated
    (bound := fun x => (K : ℝ) * (‖w x‖ * (‖h₀‖ + 1)))
    (Eventually.of_forall fun h =>
      aestronglyMeasurable_distortionDeriv_eval he hg hw.aestronglyMeasurable hFm hD h) ?_
    ((hw.norm.mul_const _).const_mul _) ?_
  · filter_upwards [(continuous_norm.tendsto h₀).eventually (gt_mem_nhds (lt_add_one ‖h₀‖))]
      with h hh
    exact abs_distortionDeriv_eval_le he hg hD hh.le
  · filter_upwards [hD] with x hx
    exact ((lipschitzWith_of_tendsto_distortion_quot hg hx).1.continuous.comp
      (continuous_const.mul (he.continuous_apply x))).continuousAt

/-- Convergence of the difference quotients along `t_n → 0` within `S`. -/
theorem tendsto_inv_smul_distortionFunctional_sub_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[S] 0)
      (𝓝 (D x v)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[S] 0)) {h : ℕ → E₀} {h₀ : E₀}
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (t n)⁻¹ •
      (distortionFunctional ν g b (F + t n • weightedEmbedOf w e (h n)) -
        distortionFunctional ν g b F)) atTop (𝓝 (∫ x, D x (w x * e h₀ x) ∂ν)) := by
  simp only [inv_smul_distortionFunctional_sub_eval he hg hw hFm hF]
  exact tendsto_integral_distortion_quot_eval he hg hw hFm hD ht hh

/-- **Distortion functionals are quasi-Hadamard directionally differentiable along any bounded
measurable evaluation** (the library's generalization of
`quasiHadamardDirDiff_distortionFunctional` from bounded continuous to bounded measurable
increments, e.g. `E₀ = B_m(α)`, which contains jump functions). Hypotheses as in
`quasiHadamardDirDiff_distortionFunctional`, with `α` only a measurable space (no topology).
Derivative `h ↦ ∫ D(x, w(x) e(h)(x)) dν(x)`, continuous on all of `E₀`. -/
theorem quasiHadamardDirDiff_distortionFunctional_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[>] 0)
      (𝓝 (D x v)))
    (Vφ : Set (α → ℝ)) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, D x (w x * e h x) ∂ν) :=
  ⟨(continuous_distortionDeriv_eval he hg hw hFm hD).continuousOn, fun _ _ _ _ ht ht0 hh _ =>
    tendsto_inv_smul_distortionFunctional_sub_eval he hg hw hFm hF hD
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht⟩) hh⟩

/-- **Two-sided version** (Beutner and Zähle (2010), Definition 2.1) along a bounded measurable
evaluation. -/
theorem quasiHadamardTwoSidedDiff_distortionFunctional_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[≠] 0)
      (𝓝 (D x v)))
    (Vφ : Set (α → ℝ)) (C₀ : Set E₀) :
    QuasiHadamardTwoSidedDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, D x (w x * e h x) ∂ν) :=
  ⟨(continuous_distortionDeriv_eval he hg hw hFm hD).continuousOn, fun _ _ _ _ ht ht0 hh _ =>
    tendsto_inv_smul_distortionFunctional_sub_eval he hg hw hFm hF hD
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun n => ht n⟩) hh⟩

/-- **Linear derivative** along a bounded measurable evaluation: if `g` is `K`-Lipschitz with
derivative `d(x)` at `F(x)` for `ν`-a.e. `x` (Krätschmer, Schied and Zähle (2015),
Assumption 2.6 (a), p. 29, which however asks this only for `F(x) ∈ (0, 1)`; here also at the
values `0`, `1` if `F` takes them on a set of positive measure), the distortion functional is
`QuasiHadamardDiff` at `F` along `weightedEmbedOf w e`, any domain, any tangent set, with
derivative `h ↦ ∫ d w e(h) dν`. -/
theorem quasiHadamardDiff_distortionFunctional_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {d : α → ℝ}
    (hd : ∀ᵐ x ∂ν, HasDerivAt g (d x) (F x)) (Vφ : Set (α → ℝ)) (C₀ : Set E₀) :
    QuasiHadamardDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, d x * (w x * e h x) ∂ν) := by
  have hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[≠] 0)
      (𝓝 (d x * v)) := hd.mono fun x hx => tendsto_distortion_quot_of_hasDerivAt hx
  have hint := integrable_distortionDeriv_eval (D := fun x v => d x * v) he hg hw hFm hD
  refine (quasiHadamardTwoSidedDiff_and_isLinearOn_iff).1
    ⟨quasiHadamardTwoSidedDiff_distortionFunctional_eval (D := fun x v => d x * v) he hg hw hFm
      hF hD Vφ C₀, fun h _ h' _ => ?_, fun c h _ => ?_⟩
  · rw [← integral_add (hint h) (hint h')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_add, Pi.add_apply]
    ring
  · rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- One-sided derivatives (`g′₊`, `g′₋` at `F(x)`) along a bounded measurable evaluation: the
directional derivative `h ↦ ∫ (g′₊(F) w e(h) if w e(h) ≥ 0, g′₋(F) w e(h) otherwise)`. -/
theorem quasiHadamardDirDiff_distortionFunctional_of_oneSided_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {gR gL : ℝ → ℝ}
    (hR : ∀ᵐ x ∂ν, HasDerivWithinAt g (gR (F x)) (Ici (F x)) (F x))
    (hL : ∀ᵐ x ∂ν, HasDerivWithinAt g (gL (F x)) (Iic (F x)) (F x))
    (Vφ : Set (α → ℝ)) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, (if 0 ≤ w x * e h x then gR (F x) * (w x * e h x)
        else gL (F x) * (w x * e h x)) ∂ν) :=
  quasiHadamardDirDiff_distortionFunctional_eval (D := fun x v => if 0 ≤ v then gR (F x) * v
      else gL (F x) * v) he hg hw hFm hF
    (by filter_upwards [hR, hL] with x hxR hxL
        exact tendsto_distortion_quot_of_hasDerivWithinAt hxR hxL) Vφ C₀

variable [MeasurableSpace E₀] [BorelSpace E₀]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for Lipschitz distortion functionals along a bounded measurable
evaluation** (Beutner and Zähle (2010), Theorem 2.5, p. 2456; Krätschmer, Schied and Zähle
(2015), Theorem 3.1, p. 31), through `QuasiHadamardDirDiff.deltaMethod_sub`. Hypotheses as in
`quasiHadamardDirDiff_distortionFunctional_eval`, plus: `r_n → ∞`; for all large `n`,
`r_n(T_n − F) = w e(Z_n)` with `Z_n : Ω_n → E₀`; `Z_n ⇝ L` in `E₀` (Hoffmann-Jørgensen); `L`
tight. With `E₀ = B_m(α)` this covers estimators `T_n` with jumps, such as the empirical
distribution function. -/
theorem distortionFunctional_deltaMethod_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν)
    (hD : ∀ᵐ x ∂ν, ∀ v, Tendsto (fun s => s⁻¹ * (g (F x + s * v) - g (F x))) (𝓝[>] 0)
      (𝓝 (D x v)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {T : ∀ n, Ω n → α → ℝ} {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf w e (Z n ω) = r n • (T n ω - F))
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionFunctional ν g b (T n ω) - distortionFunctional ν g b F) -
        ∫ x, D x (w x * e (Z n ω) x) ∂ν‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionFunctional ν g b (T n ω) -
      distortionFunctional ν g b F)) atTop (L.map fun h => ∫ x, D x (w x * e h x) ∂ν) :=
  (quasiHadamardDirDiff_distortionFunctional_eval he hg hw hFm hF hD univ univ).deltaMethod_sub
    (fun _ _ => (continuous_distortionDeriv_eval he hg hw hFm hD).continuousAt) hr
    (Eventually.of_forall fun _ _ => trivial) hZ hconv
    fun η hη => let ⟨C, hC, hL⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hL⟩

end Lipschitz

/-! ### Concave distortions along a bounded measurable evaluation -/

section Concave

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ℝ → ℝ} {γ : ℝ} {w F b d : α → ℝ}

/-- Measurability of the difference quotients along increments with values in `[0, 1]`. -/
theorem aestronglyMeasurable_quot_concave_eval (he : IsBoundedEval ν e)
    (hm : MonotoneOn g (Icc 0 1)) (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1)
    (hFm : AEStronglyMeasurable F ν) (hw : AEStronglyMeasurable w ν) {t : ℝ} {h : E₀}
    (hG : ∀ᵐ x ∂ν, F x + t * (w x * e h x) ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun x => t⁻¹ * (g (F x + t * (w x * e h x)) - g (F x))) ν := by
  have hgc := measurable_distortionClamp hm
  have hGm : AEStronglyMeasurable (fun x => F x + t * (w x * e h x)) ν :=
    hFm.add (aestronglyMeasurable_const.mul (hw.mul (he.aestronglyMeasurable h)))
  have hc : AEStronglyMeasurable (fun x => t⁻¹ * (distortionClamp g (F x + t * (w x * e h x)) -
      distortionClamp g (F x))) ν :=
    (aemeasurable_const.mul ((hgc.comp_aemeasurable hGm.aemeasurable).sub
      (hgc.comp_aemeasurable hFm.aemeasurable))).aestronglyMeasurable
  refine hc.congr ?_
  filter_upwards [hF01, hG] with x hx hxG
  rw [distortionClamp_of_mem hxG, distortionClamp_of_mem hx]

omit [MeasurableSpace α] in
/-- `0 ≤ |w| · distortionSlope g γ ∘ F` a.e. on the relevant set. -/
theorem abs_mul_distortionSlope_nonneg (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {x : α} (hx : F x ∈ Icc (0 : ℝ) 1) (hx0 : F x = 0 → w x = 0) :
    0 ≤ |w x| * distortionSlope g γ (F x) := by
  rcases eq_or_ne (w x) 0 with hwx | hwx
  · simp [hwx]
  have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
  exact mul_nonneg (abs_nonneg _) (distortionSlope_nonneg hm (mul_pos hγ0 hFpos)
    (by nlinarith [hx.2]))

/-- The difference quotient of the distortion functional as an integral, along an increment
with values in `[0, 1]`. -/
theorem inv_smul_distortionFunctional_sub_concave_eval (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {t : ℝ} (ht : t ≠ 0) {h : E₀}
    (hG : ∀ᵐ x ∂ν, F x + t * (w x * e h x) ∈ Icc (0 : ℝ) 1) :
    t⁻¹ • (distortionFunctional ν g b (F + t • weightedEmbedOf w e h) -
      distortionFunctional ν g b F) =
      ∫ x, t⁻¹ * (g (F x + t * (w x * e h x)) - g (F x)) ∂ν := by
  have hq : Integrable (fun x => t⁻¹ * (g (F x + t * (w x * e h x)) - g (F x))) ν := by
    refine Integrable.mono' ((hint.mul_const ‖h‖).div_const (1 - γ))
      (aestronglyMeasurable_quot_concave_eval he hm hF01 hFm hw hG) ?_
    filter_upwards [hF01, hw0, hG] with x hx hx0 hxG
    rw [Real.norm_eq_abs]
    refine (abs_quot_le_distortionSlope hg hm hγ0 hγ1 hx hx0 ht hxG).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (he.abs_le h x)
      (abs_mul_distortionSlope_nonneg hm hγ0 hγ1 hx hx0)) (by linarith)
  have hd' : Integrable (fun x => g (F x + t * (w x * e h x)) - g (F x)) ν := by
    refine (hq.const_mul t).congr (Eventually.of_forall fun x => ?_)
    simp only [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have ee : distortionFunctional ν g b (F + t • weightedEmbedOf w e h) =
      ∫ x, ((g (F x + t * (w x * e h x)) - g (F x)) + (g (F x) - b x)) ∂ν := by
    unfold distortionFunctional
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, weightedEmbedOf_apply, smul_eq_mul]
    ring
  rw [ee, integral_add hd' hF, distortionFunctional, add_sub_cancel_right, smul_eq_mul,
    ← integral_const_mul]

/-- **Concave distortion functionals are quasi-Hadamard differentiable along any bounded
measurable evaluation** (the library's generalization of
`quasiHadamardDiff_distortionFunctional_concave`, i.e. of Krätschmer, Schied and Zähle (2015),
Theorem 2.7, p. 29, from bounded continuous to bounded measurable increments; with
`E₀ = B_m(ℝ)` the tangent space contains jump functions, as KSZ15's `C_{ϕ,F₀}` and `D_{ϕ,F₀}`,
p. 28, do). Hypotheses as in `quasiHadamardDiff_distortionFunctional_concave`, with `α` only a
measurable space. Two-sided, with the continuous linear derivative `h ↦ ∫ d w e(h) dν`. -/
theorem quasiHadamardDiff_distortionFunctional_concave_eval (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hd : ∀ᵐ x ∂ν, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x))
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, d x * (w x * e h x) ∂ν) := by
  have hdw := integrable_deriv_mul_weight_concave hg hm hγ0 hγ1 hF01 hFm hw hw0 hint hd
  have hL : (fun h : E₀ => ∫ x, d x * (w x * e h x) ∂ν) = weightedIntegralOf he hdw := by
    funext h
    rw [weightedIntegralOf_apply]
    simp only [mul_assoc]
  rw [hL]
  refine ⟨(weightedIntegralOf he hdw).continuous.continuousOn,
    ⟨fun x _ y _ => map_add _ x y, fun c x _ => map_smul _ c x⟩,
    fun t h h₀ _ ht ht0 hh hdom => ?_⟩
  have hG : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := fun n => by
    simpa [weightedEmbedOf_apply] using hV _ (hdom n)
  have hG' : ∀ᵐ x ∂ν, ∀ n, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := ae_all_iff.2 hG
  simp only [inv_smul_distortionFunctional_sub_concave_eval he hg hm hγ0 hγ1 hF01 hFm hw hw0
    hint hF (ht _) (hG _)]
  rw [weightedIntegralOf_apply]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (‖h₀‖ + 1) * (|w x| * distortionSlope g γ (F x)) / (1 - γ))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_quot_concave_eval he hm hF01 hFm hw (hG n)) ?_
    ((hint.const_mul _).div_const _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    filter_upwards [hF01, hw0, hG n] with x hx hx0 hxG
    rw [Real.norm_eq_abs]
    refine (abs_quot_le_distortionSlope hg hm hγ0 hγ1 hx hx0 (ht n) hxG).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [mul_comm (‖h₀‖ + 1)]
    exact mul_le_mul_of_nonneg_left ((he.abs_le (h n) x).trans hn.le)
      (abs_mul_distortionSlope_nonneg hm hγ0 hγ1 hx hx0)
  · filter_upwards [hd, hG'] with x hxd hxG
    have hhx : Tendsto (fun n => w x * e (h n) x) atTop (𝓝 (w x * e h₀ x)) :=
      (((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x)
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hwx, zero_mul, mul_zero, add_zero, sub_self]
      exact tendsto_const_nhds
    have hlim := (hxd hwx).hasFDerivWithinAt.lim (l := atTop) (c := fun n => (t n)⁻¹)
      (d := fun n => t n * (w x * e (h n) x)) (v := w x * e h₀ x) ?_
      (Eventually.of_forall hxG) ?_
    · simp only [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] at hlim
      convert hlim using 2
      ring
    · simpa using ht0.mul hhx
    · refine hhx.congr fun n => ?_
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ht n), one_mul]

variable [MeasurableSpace E₀] [BorelSpace E₀]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for concave distortion functionals along a bounded measurable
evaluation** (Krätschmer, Schied and Zähle (2015), Theorem 3.1, p. 31, under Assumption 2.6),
through `QuasiHadamardDirDiff.deltaMethod_sub`; the generalization of
`distortionFunctional_concave_deltaMethod` to increments `w e(Z_n)` with `Z_n ∈ E₀`, e.g.
`E₀ = B_m(ℝ)`, so that jumping estimators such as the empirical distribution function are
covered. Hypotheses as in `quasiHadamardDiff_distortionFunctional_concave_eval`, plus `r_n → ∞`,
`T_n ∈ V_φ` and `r_n(T_n − F) = w e(Z_n)` for all large `n`, `Z_n ⇝ L` in `E₀`
(Hoffmann-Jørgensen), `L` tight. -/
theorem distortionFunctional_concave_deltaMethod_eval (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hd : ∀ᵐ x ∂ν, w x ≠ 0 → HasDerivWithinAt g (d x) (Icc 0 1) (F x))
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {T : ∀ n, Ω n → α → ℝ} (hT : ∀ᶠ n in atTop, ∀ ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf w e (Z n ω) = r n • (T n ω - F))
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionFunctional ν g b (T n ω) - distortionFunctional ν g b F) -
        ∫ x, d x * (w x * e (Z n ω) x) ∂ν‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionFunctional ν g b (T n ω) -
      distortionFunctional ν g b F)) atTop (L.map fun h => ∫ x, d x * (w x * e h x) ∂ν) := by
  have hφ := quasiHadamardDiff_distortionFunctional_concave_eval he hg hm hγ0 hγ1 hF01 hFm hw
    hw0 hint hd hF hV univ
  exact hφ.quasiHadamardDirDiff.deltaMethod_sub
    (fun _ _ => (continuousOn_univ.1 hφ.continuousOn).continuousAt) hr hT hZ hconv
    fun η hη => let ⟨C, hC, hL⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hL⟩

end Concave

/-! ### The weighted empirical process in `B_m(ℝ)` -/

section WeightedEmpirical

open ProbabilityTheory

/-- The weighted half-line indicator `f_t(x) = φ(t) (1_{x ≤ t} − 1_{0 ≤ t})`: for `t < 0` this is
`φ(t) 1_{x ≤ t}`, for `t ≥ 0` it is `−φ(t) 1_{x > t}`. The empirical process at `f_t` is
`φ(t) √n (𝔽ₙ(t) − F(t))` (`empProc_weightedIndicator`). The centring by `1_{0 ≤ t}` (the library's
choice) makes `|f_t| ≤ φ` for a weight `φ` that is nonincreasing on `(−∞, 0]` and nondecreasing
on `[0, ∞)` (`abs_weightedIndicator_le`), so that the class has the envelope `φ`. -/
noncomputable def weightedIndicator (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  φ t * ((Iic t).indicator (fun _ => (1 : ℝ)) x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t)

/-- The class `{f_t : t ∈ ℝ}` of weighted half-line indicators. -/
noncomputable def weightedIndicatorClass (φ : ℝ → ℝ) : Set (ℝ → ℝ) := range (weightedIndicator φ)

/-- `f_t` as a member of `weightedIndicatorClass φ`. -/
noncomputable def weightedIndicatorFn (φ : ℝ → ℝ) (t : ℝ) : weightedIndicatorClass φ :=
  ⟨_, t, rfl⟩

theorem measurable_weightedIndicator (φ : ℝ → ℝ) (t : ℝ) :
    Measurable (weightedIndicator φ t) :=
  measurable_const.mul ((measurable_const.indicator measurableSet_Iic).sub measurable_const)

/-- **The envelope `φ`**: `|f_t(x)| ≤ φ(x)` for a nonnegative weight that is nonincreasing on
`(−∞, 0]` and nondecreasing on `[0, ∞)`. -/
theorem abs_weightedIndicator_le {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0)) (t x : ℝ) :
    |weightedIndicator φ t x| ≤ φ x := by
  unfold weightedIndicator
  by_cases ht : 0 ≤ t
  · by_cases hx : x ≤ t
    · simp [indicator, hx, ht, hφ0 x]
    · push Not at hx
      simp only [indicator, mem_Iic, not_le.2 hx, mem_Ici, ht, ite_true, ite_false, zero_sub,
        mul_neg, mul_one, abs_neg, abs_of_nonneg (hφ0 t)]
      exact hmono ht (ht.trans hx.le) hx.le
  · push Not at ht
    by_cases hx : x ≤ t
    · simp only [indicator, mem_Iic, hx, mem_Ici, not_le.2 ht, ite_true, ite_false, sub_zero,
        mul_one, abs_of_nonneg (hφ0 t)]
      exact hanti (mem_Iic.2 (hx.trans ht.le)) (mem_Iic.2 ht.le) hx
    · simp [indicator, hx, not_le.2 ht, hφ0 x]

/-- The empirical distribution function `𝔽ₙ(t) = n⁻¹ #{i < n : ωᵢ ≤ t}` of the first `n`
coordinates of `ω` (`0` for `n = 0`). -/
noncomputable def empiricalCDF (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)

theorem measurable_empiricalCDF (n : ℕ) (ω : ℕ → ℝ) : Measurable (empiricalCDF n ω) := by
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun (i : Fin n) t => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)) fun i _ => ?_)
  have e : (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)) =
      (Ici (ω i)).indicator fun _ => (1 : ℝ) := by
    funext t
    simp only [indicator, mem_Iic, mem_Ici]
  rw [e]
  exact measurable_const.indicator measurableSet_Ici

theorem empiricalCDF_mem_Icc (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    empiricalCDF n ω t ∈ Icc (0 : ℝ) 1 := by
  have h1 : ∀ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) ∈ Icc (0 : ℝ) 1 :=
    fun i => by by_cases h : ω i ∈ Iic t <;> simp [h]
  have hs0 : 0 ≤ ∑ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) :=
    Finset.sum_nonneg fun i _ => (h1 i).1
  have hsn : ∑ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h1 i).2
      _ = n := by simp
  rw [empiricalCDF]
  refine ⟨mul_nonneg (by positivity) hs0, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_one]
    exact hsn

/-- The weighted empirical process `t ↦ φ(t) √n (𝔽ₙ(t) − F(t))`, `F` the distribution function
of `P`, as a function. -/
noncomputable def weightedEmpProcFun (P : Measure ℝ) (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (empiricalCDF n ω t - cdf P t))

open Classical in
/-- **The weighted empirical process** `Zₙ = φ √n (𝔽ₙ − F)` as an element of `B_m(ℝ)` (when it
is bounded and measurable, which holds for measurable `φ` under the pointwise finiteness that is
part of `IsDonsker`, `coe_weightedEmpProc`; `0` otherwise, the library's encoding). Then
`r_n(𝔽ₙ − F) = w Zₙ` with `r_n = √n`, `w = 1/φ`, i.e. `‖Zₙ‖ = ‖√n (𝔽ₙ − F)‖_φ`. -/
noncomputable def weightedEmpProc (P : Measure ℝ) (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (weightedEmpProcFun P φ n ω)) : ℝ → ℝ) then ⟨_, h⟩ else 0

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The empirical process at `f_t` is `φ(t) √n (𝔽ₙ(t) − F(t))`. -/
theorem empProc_weightedIndicator (φ : ℝ → ℝ) {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    empProc P (weightedIndicator φ t) y =
      φ t * (Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i) -
        cdf P t)) := by
  have hint : ∫ z, weightedIndicator φ t z ∂P =
      φ t * (cdf P t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) := by
    unfold weightedIndicator
    rw [integral_const_mul, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_const _), integral_indicator_const _ measurableSet_Iic, integral_const,
      smul_eq_mul, mul_one, ← cdf_eq_real]
    simp
  rw [empProc, hint]
  simp only [weightedIndicator]
  have e : ∀ i, φ t * ((Iic t).indicator (fun _ => (1 : ℝ)) (y i) -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) -
      φ t * (cdf P t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      φ t * ((Iic t).indicator (fun _ => (1 : ℝ)) (y i) - cdf P t) := fun i => by ring
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
    rw [← hr] at hs hsq ⊢
    rw [← hsq]
    field_simp

/-- Reindexing `ℓ^∞(weightedIndicatorClass φ) → ℓ^∞(ℝ)`, `z ↦ (t ↦ z(f_t))`, maps the
empirical process to the weighted empirical process. -/
theorem lInfPrecomp_empProcLInfOf {φ : ℝ → ℝ}
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ)) (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    lInfPrecomp (weightedIndicatorFn φ)
      (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) t =
      weightedEmpProcFun P φ n ω t := by
  rw [lInfPrecomp_apply, empProcLInfOf_apply]
  exact empProc_weightedIndicator P φ _ t

/-- For measurable `φ`, under pointwise finiteness, `Zₙ` is the reindexed empirical process. -/
theorem coe_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ)) (n : ℕ) (ω : ℕ → ℝ) :
    (weightedEmpProc P φ n ω : LInf ℝ) =
      lInfPrecomp (weightedIndicatorFn φ)
        (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) := by
  set z := lInfPrecomp (weightedIndicatorFn φ)
    (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))
  have hz : ∀ t, linfOfFun (weightedEmpProcFun P φ n ω) t = z t := fun t => by
    rw [linfOfFun_apply (M := ‖z‖) (fun s => ?_) t, lInfPrecomp_empProcLInfOf]
    rw [← lInfPrecomp_empProcLInfOf P hB n ω s]
    exact abs_apply_le_norm z s
  have hm : Measurable (⇑(linfOfFun (weightedEmpProcFun P φ n ω)) : ℝ → ℝ) := by
    have e : (⇑(linfOfFun (weightedEmpProcFun P φ n ω)) : ℝ → ℝ) =
        weightedEmpProcFun P φ n ω := by
      funext t
      rw [hz, lInfPrecomp_empProcLInfOf]
    rw [e]
    exact hφ.mul (measurable_const.mul ((measurable_empiricalCDF n ω).sub
      (monotone_cdf P).measurable))
  unfold weightedEmpProc
  simp only [hm, ↓reduceDIte]
  ext t
  exact hz t

/-- The values of `Zₙ`: `Zₙ(t) = φ(t) √n (𝔽ₙ(t) − F(t))`. -/
theorem weightedEmpProc_apply {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ)) (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) t = weightedEmpProcFun P φ n ω t := by
  rw [boundedMeasurableEval_apply, coe_weightedEmpProc P hφ hB, lInfPrecomp_empProcLInfOf]

/-- **Weighted Donsker theorem in `B_m(ℝ)`, from the Donsker property of the weighted class.**
If `weightedIndicatorClass φ` is `P`-Donsker (van der Vaart and Wellner (2023), p. 130:
`𝔾ₙ ⇝` a tight Borel law in `ℓ^∞(𝓕)`) and `φ` is measurable, then the weighted empirical
process `Zₙ = φ √n (𝔽ₙ − F)` converges weakly (Hoffmann-Jørgensen) in `B_m(ℝ)` with the sup
norm, i.e. `√n (𝔽ₙ − F) ⇝` in the weighted sup norm `‖v‖_φ = ‖v φ‖_∞`, to a tight Borel
probability law `L` on `B_m(ℝ)`. Proof: the reindexing `z ↦ (t ↦ z(f_t))` is `1`-Lipschitz
(continuous mapping, `WeakConv.map`), `B_m(ℝ)` is closed in `ℓ^∞(ℝ)` and contains every `Zₙ`,
so the limit is carried by `B_m(ℝ)` (portmanteau) and the convergence passes to the subspace
(Theorem 1.3.10, p. 22, `weakConv_subtype_iff`). The Donsker property holds under
`∫ φ² dF < ∞` for a continuous weight `φ ≥ 0`, nonincreasing on `(−∞, 0]` and nondecreasing on
`[0, ∞)` (`isDonsker_weightedIndicatorClass_of_integrable_sq`), and more generally under
`isDonsker_weightedIndicatorClass`. -/
theorem exists_weakConv_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L := by
  obtain ⟨hB, ν, hν, htight, hconv⟩ := hDon
  set S : Set (LInf ℝ) := (boundedMeasurableSubmodule ℝ : Set (LInf ℝ)) with hS
  have hSc : IsClosed S := isClosed_boundedMeasurableSubmodule
  set Ψ : LInf (weightedIndicatorClass φ) → LInf ℝ := lInfPrecomp (weightedIndicatorFn φ)
  have hΨ : Continuous Ψ := continuous_lInfPrecomp _
  have h1 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (ν.map Ψ) := by
    have := hconv.map hΨ
    refine this.congr_of_eventually_eq (Eventually.of_forall fun n ω => ?_)
    exact (coe_weightedEmpProc P hφ hB n ω).symm
  have : IsProbabilityMeasure (ν.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν
  have hSmeas : MeasurableSet S := hSc.measurableSet
  have hS1 : ν.map Ψ S = 1 := by
    refine le_antisymm prob_le_one ?_
    have := h1.limsup_measure_le_of_isClosed hSc
    have e : ∀ n : ℕ, (canonLaw P) {ω | (weightedEmpProc P φ n ω : LInf ℝ) ∈ S} = 1 :=
      fun n => by
        have : {ω | (weightedEmpProc P φ n ω : LInf ℝ) ∈ S} = univ :=
          eq_univ_of_forall fun ω => (weightedEmpProc P φ n ω).2
        rw [this, measure_univ]
    simp only [e, limsup_const] at this
    exact this
  have hpath : ∀ᵐ z ∂(ν.map Ψ), z ∈ S := by
    rw [ae_iff, ← compl_def, prob_compl_eq_one_sub hSmeas, hS1, tsub_self]
  set L : Measure (BoundedMeasurable ℝ) := (ν.map Ψ).comap Subtype.val with hL
  have hmapL : L.map Subtype.val = ν.map Ψ :=
    (map_comap_subtypeVal hSmeas (ν.map Ψ)).trans (Measure.restrict_eq_self_of_ae_mem hpath)
  have hLp : IsProbabilityMeasure L := by
    constructor
    have := congrArg (fun m : Measure (LInf ℝ) => m univ) hmapL
    simp only [measure_univ] at this
    rwa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at this
  refine ⟨L, hLp, fun η hη => ?_, ?_⟩
  · obtain ⟨K, hK, hKS, hKc⟩ := exists_isCompact_subset_measure_compl_le hSc
      (isTight_map_of_continuous htight hΨ) hpath η hη
    refine ⟨Subtype.val ⁻¹' K, hSc.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
    rw [← preimage_compl,
      ← Measure.map_apply measurable_subtypeVal hK.isClosed.measurableSet.compl,
      hmapL]
    exact hKc
  · have e2 : L.map (Subtype.val : S → LInf ℝ) = ν.map Ψ := hmapL
    exact (weakConv_subtype_iff (D₀ := S)).2 (by rw [e2]; exact h1)

end WeightedEmpirical

/-! ### The weighted Donsker theorem -/

section WeightedDonsker

/-- Half-lines `(−∞, a]` form a chain, hence a VC class. -/
theorem isVCClass_range_Iic_real : IsVCClass (range (Iic : ℝ → Set ℝ)) :=
  isVCClass_of_isChain (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    · exact Or.inl (Iic_subset_Iic.2 h)
    · exact Or.inr (Iic_subset_Iic.2 h))

/-- Half-lines `(−∞, a)` form a chain, hence a VC class. -/
theorem isVCClass_range_Iio_real : IsVCClass (range (Iio : ℝ → Set ℝ)) :=
  isVCClass_of_isChain (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    · exact Or.inl (Iio_subset_Iio h)
    · exact Or.inr (Iio_subset_Iio h))

/-- The negative half `{f_t : t < 0}` of the weighted class is VC-subgraph for `φ ≥ 0`: the
subgraph of `φ(t) 1_{x ≤ t}` is `{s < 0} ∪ ({x ≤ t} ∩ {s < φ(t)})`. -/
theorem isVCClass_subgraph_weightedIndicator_Iio {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t) :
    IsVCClass (subgraph '' (weightedIndicator φ '' Iio 0)) := by
  have h := (isVCClass_singleton {p : ℝ × ℝ | p.2 < 0}).union
    ((isVCClass_range_Iic_real.preimage Prod.fst).inter
      (isVCClass_range_Iio_real.preimage Prod.snd))
  refine h.mono ?_
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨_, rfl, _, ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, _, ⟨_, ⟨φ t, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have ht' : ¬ (0 ≤ t) := not_le.2 ht
  have := hφ0 t
  ext p
  simp only [subgraph, weightedIndicator, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage,
    mem_Iic, mem_Iio, indicator, mem_Ici, ht', ite_false, sub_zero]
  by_cases hx : p.1 ≤ t <;> simp [hx]
  intro h
  linarith

/-- The nonnegative half `{f_t : t ≥ 0}` of the weighted class is VC-subgraph for `φ ≥ 0`: the
subgraph of `−φ(t) 1_{x > t}` is `{s < 0} ∩ ({x ≤ t} ∪ {s < −φ(t)})`. -/
theorem isVCClass_subgraph_weightedIndicator_Ici {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t) :
    IsVCClass (subgraph '' (weightedIndicator φ '' Ici 0)) := by
  have h := (isVCClass_singleton {p : ℝ × ℝ | p.2 < 0}).inter
    ((isVCClass_range_Iic_real.preimage Prod.fst).union
      (isVCClass_range_Iio_real.preimage Prod.snd))
  refine h.mono ?_
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨_, rfl, _, ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, _, ⟨_, ⟨-φ t, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have ht' : (0 : ℝ) ≤ t := ht
  have := hφ0 t
  ext p
  simp only [subgraph, weightedIndicator, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage,
    mem_Iic, mem_Iio, indicator, mem_Ici, ht', ite_true]
  by_cases hx : p.1 ≤ t <;> simp [hx]
  intro h
  linarith

/-- `f_{q_m}(x) → f_t(x)` along `q_m ↓ t` (strictly from the right) for a right-continuous `φ`. -/
theorem tendsto_weightedIndicator_of_tendsto {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContinuousWithinAt φ (Ioi t) t) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 t))
    (hgt : ∀ m, t < q m) (x : ℝ) :
    Tendsto (fun m => weightedIndicator φ (q m) x) atTop (𝓝 (weightedIndicator φ t x)) := by
  unfold weightedIndicator
  refine (hφ.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall hgt⟩)).mul
    (Tendsto.sub ?_ ?_)
  · by_cases hx : x ≤ t
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [indicator, hx, hx.trans (hgt m).le]
    · push Not at hx
      have hev : ∀ᶠ m in atTop, q m < x := hq.eventually (gt_mem_nhds hx)
      refine tendsto_const_nhds.congr' (hev.mono fun m hm => ?_)
      simp [indicator, not_le.2 hm, not_le.2 hx]
  · by_cases ht : 0 ≤ t
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [indicator, ht, ht.trans (hgt m).le]
    · push Not at ht
      have hev : ∀ᶠ m in atTop, q m < 0 := hq.eventually (gt_mem_nhds ht)
      refine tendsto_const_nhds.congr' (hev.mono fun m hm => ?_)
      simp [indicator, not_le.2 hm, not_le.2 ht]

/-- Rationals `q_m ↓ t` strictly inside `(t, b)`. -/
theorem exists_rat_seq_tendsto_of_lt {t b : ℝ} (htb : t < b) :
    ∃ q : ℕ → ℚ, Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) ∧ ∀ m, t < q m ∧ (q m : ℝ) < b := by
  have : ∀ m : ℕ, ∃ r : ℚ, t < r ∧ (r : ℝ) < min b (t + 1 / (m + 1)) := fun m =>
    exists_rat_btwn (lt_min htb (lt_add_of_pos_right t (by positivity)))
  choose q hq using this
  refine ⟨q, ?_, fun m => ⟨(hq m).1, (hq m).2.trans_le (min_le_left _ _)⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add t)
    (fun m => (hq m).1.le) (fun m => ((hq m).2.trans_le (min_le_right _ _)).le)

/-- Pointwise measurability of `{f_t : t ∈ S}` for a right-continuous `φ` and a set `S` that
contains a right neighbourhood `[t, b)` of each of its points: rational `t` suffice. -/
theorem isPointwiseMeasurable_weightedIndicator_image {φ : ℝ → ℝ}
    (hφ : ∀ t, ContinuousWithinAt φ (Ioi t) t) {S : Set ℝ}
    (hS : ∀ t ∈ S, ∃ b, t < b ∧ Ico t b ⊆ S) :
    IsPointwiseMeasurable (weightedIndicator φ '' S) := by
  refine ⟨?_, weightedIndicator φ '' (S ∩ range ((↑) : ℚ → ℝ)), image_mono inter_subset_left,
    ((countable_range _).mono inter_subset_right).image _, ?_⟩
  · rintro _ ⟨t, -, rfl⟩; exact measurable_weightedIndicator φ t
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨b, htb, hsub⟩ := hS t ht
    obtain ⟨q, hq, hqb⟩ := exists_rat_seq_tendsto_of_lt htb
    exact ⟨fun m => weightedIndicator φ (q m),
      fun m => ⟨q m, ⟨hsub ⟨(hqb m).1.le, (hqb m).2⟩, q m, rfl⟩, rfl⟩,
      tendsto_weightedIndicator_of_tendsto (hφ t) hq (fun m => (hqb m).1)⟩

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **The weighted Donsker theorem** (the library's general form): for a weight `φ ≥ 0` that is
right-continuous, and a measurable envelope `G ∈ L₂(P)` with `|f_t| ≤ G` for all `t`,
`weightedIndicatorClass φ` is `P`-Donsker, i.e. `φ √n (𝔽ₙ − F)` converges weakly in `ℓ^∞` to a
tight limit. Proof: each half `{f_t : t < 0}`, `{f_t : t ≥ 0}` is VC-subgraph (a Boolean
combination of chains of half-planes) and pointwise measurable (rational `t`, right-continuity),
hence Donsker by the uniform-entropy theorem (van der Vaart and Wellner (2023), Theorem 2.5.2,
p. 192, with the `P F² < ∞` case of Theorem 2.6.8, p. 207, `isDonskerL2_of_vc`); finite unions of
Donsker classes are Donsker (`IsDonskerL2.union`). No continuity of `φ` from the left, no
monotonicity and no lower bound `φ ≥ 1` are needed beyond the envelope.
`isDonsker_weightedIndicatorClass_of_integrable_sq` is the form of Krätschmer, Schied and Zähle
(2015), Example 3.3, p. 32, which there is derived from Shorack and Wellner (1986),
Theorem 6.2.1 (cited for provenance; not checked against a local copy). -/
theorem isDonsker_weightedIndicatorClass {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ} (hGm : Measurable G)
    (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) :
    IsDonsker P (weightedIndicatorClass φ) := by
  have henv : ∀ (S : Set ℝ), ∀ f ∈ weightedIndicator φ '' S, ∀ z, |f z| ≤ G z := by
    rintro S _ ⟨t, -, rfl⟩ z; exact hG t z
  have hm : ∀ (S : Set ℝ), ∀ f ∈ weightedIndicator φ '' S, Measurable f := by
    rintro S _ ⟨t, -, rfl⟩; exact measurable_weightedIndicator φ t
  have hA : IsDonskerL2 P (weightedIndicator φ '' Iio 0) := by
    obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := P)
      (isPointwiseMeasurable_weightedIndicator_image hφr (S := Iio 0) fun t ht =>
      ⟨0, ht, fun x hx => hx.2⟩) (henv _) hG2
    exact isDonskerL2_of_vc (isVCClass_subgraph_weightedIndicator_Iio hφ0) (hm _) hGm (henv _)
      hG2 hsep
  have hB : IsDonskerL2 P (weightedIndicator φ '' Ici 0) := by
    obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := P)
      (isPointwiseMeasurable_weightedIndicator_image hφr (S := Ici 0) fun t (ht : (0 : ℝ) ≤ t) =>
      ⟨t + 1, by linarith, fun x hx => le_trans ht hx.1⟩) (henv _) hG2
    exact isDonskerL2_of_vc (isVCClass_subgraph_weightedIndicator_Ici hφ0) (hm _) hGm (henv _)
      hG2 hsep
  have hU : weightedIndicatorClass φ =
      weightedIndicator φ '' Iio 0 ∪ weightedIndicator φ '' Ici 0 := by
    rw [← image_union, Iio_union_Ici, image_univ]; rfl
  have : Nonempty (weightedIndicatorClass φ) := ⟨weightedIndicatorFn φ 0⟩
  rw [hU] at this ⊢
  exact (hA.union hB).isDonsker (fun f hf => hf.elim (hm _ f) (hm _ f))
    (hG2.integrable one_le_two) fun f hf => hf.elim (henv _ f) (henv _ f)

/-- **The weighted Donsker theorem under `∫ φ² dF < ∞`** (Krätschmer, Schied and Zähle (2015),
Example 3.3, p. 32; Beutner and Zähle (2010), Theorem A.1, p. 2462, for `φ = (1 + |t|)^λ`): for a
continuous weight `φ ≥ 0` that is nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` with
`∫ φ² dP < ∞`, `weightedIndicatorClass φ` is `P`-Donsker (envelope `φ`,
`abs_weightedIndicator_le`). KSZ15 also ask `φ ≥ 1`, not needed here. KSZ15, p. 28, print the
weight as nondecreasing on `(−∞, 0]` and nonincreasing on `[0, ∞)`; with `φ ≥ 1` and their
Remark 2.13 (iv), p. 31 (`∫ 1/φ < ∞`), the intended shape is the one used here. -/
theorem isDonsker_weightedIndicatorClass_of_integrable_sq {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ t, 0 ≤ φ t) (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) P) :
    IsDonsker P (weightedIndicatorClass φ) :=
  isDonsker_weightedIndicatorClass P hφ0 (fun _ => hφc.continuousWithinAt) hφc.measurable
    ((memLp_two_iff_integrable_sq hφc.measurable.aestronglyMeasurable).2 hφ2)
    (abs_weightedIndicator_le hφ0 hanti hmono)

end WeightedDonsker

/-! ### The delta method at the empirical distribution function -/

section EmpiricalDeltaMethod

open ProbabilityTheory

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- `√n → ∞`. -/
theorem tendsto_sqrt_natCast_atTop_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- `√n (𝔽ₙ − F) = w Zₙ` with `w = 1/φ`, for a measurable weight without zeros. -/
theorem weightedEmbedOf_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ)) (n : ℕ) (ω : ℕ → ℝ) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ) (weightedEmpProc P φ n ω) =
      Real.sqrt n • (empiricalCDF n ω - ⇑(cdf P)) := by
  funext t
  rw [weightedEmbedOf_apply, weightedEmpProc_apply P hφ hB, weightedEmpProcFun, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hφ0 t), one_mul]

/-- **The delta method for Lipschitz distortion risk measures at the empirical distribution
function** (Beutner and Zähle (2010), Theorem 2.5, p. 2456, with Theorem A.1, p. 2462;
Krätschmer, Schied and Zähle (2015), Theorem 3.1, p. 31, with Example 3.3, p. 32). Let
`X₁, X₂, …` be i.i.d. with law `P` and distribution function `F` (the canonical sample under
`canonLaw P`), `𝔽ₙ` their empirical distribution function, and `φ` a measurable weight with
`φ > 0` and `∫ 1/φ dx < ∞`, such that `weightedIndicatorClass φ` is `P`-Donsker. Let `g` be
`K`-Lipschitz with `g ∘ F − 1_{[0,∞)}` integrable and one-sided directional derivatives
`D(x, v)` at `F(x)` for a.e. `x` (`quasiHadamardDirDiff_distortionFunctional_eval`). Then there
is a tight Borel probability law `L` on `B_m(ℝ)` with `Zₙ = φ √n (𝔽ₙ − F) ⇝ L`, the remainder
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) − ∫ D(x, Zₙ(x)/φ(x)) dx` tends to `0` in outer probability, and
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ L ∘ ρ̇⁻¹` with `ρ̇(h) = ∫ D(x, h(x)/φ(x)) dx`
(`ρ_g = distortionOfCDF g`). No continuity, monotonicity or lower bound `φ ≥ 1` of the weight is
used here; those (with `∫ φ² dF < ∞`) enter only through the Donsker property
(`isDonsker_weightedIndicatorClass`, `distortionOfCDF_empiricalCDF_deltaMethod_of_integrable_sq`).
-/
theorem distortionOfCDF_empiricalCDF_deltaMethod {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {D : ℝ → ℝ → ℝ}
    (hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (D x v))) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hcpt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  obtain ⟨hB, -⟩ := hDon
  have := distortionFunctional_deltaMethod_eval (isBoundedEval_boundedMeasurableEval volume) hg
    hw (monotone_cdf P).measurable.aestronglyMeasurable hF hD tendsto_sqrt_natCast_atTop_atTop
    (T := fun n ω => empiricalCDF n ω) (Eventually.of_forall fun n ω =>
      weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) hconv hcpt
  exact ⟨L, hL, hcpt, hconv, this⟩

/-- `distortionOfCDF_empiricalCDF_deltaMethod` under the conditions of Krätschmer, Schied and
Zähle (2015), Example 3.3, p. 32, with the Donsker property supplied by
`isDonsker_weightedIndicatorClass_of_integrable_sq`: a continuous weight `φ > 0` (KSZ15:
`φ ≥ 1`), nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ φ² dF < ∞` and
`∫ 1/φ dx < ∞`. -/
theorem distortionOfCDF_empiricalCDF_deltaMethod_of_integrable_sq
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφpos : ∀ t, 0 < φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) P) {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {D : ℝ → ℝ → ℝ}
    (hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (D x v))) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) :=
  distortionOfCDF_empiricalCDF_deltaMethod P hφc.measurable hφpos
    (isDonsker_weightedIndicatorClass_of_integrable_sq P hφc (fun t => (hφpos t).le) hanti hmono
      hφ2) hg hw hF hD

/-- **AVaR at the empirical distribution function** (Beutner and Zähle (2010), Theorem 2.5 with
Example 2.3; Krätschmer, Schied and Zähle (2015), Theorem 3.1 with Example 3.3 and
Remark 2.13 (iv)): `√n (AVaR_p(𝔽ₙ) − AVaR_p(F)) ⇝ L ∘ ρ̇⁻¹` with the directional derivative
`ρ̇(h) = ∫ avarDeriv p (F x) (h(x)/φ(x)) dx` (nonlinear when `F` is flat at level `p`), under
`IsDonsker P (weightedIndicatorClass φ)` and `∫ 1/φ < ∞`. -/
theorem avar_empiricalCDF_deltaMethod {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => avarDistortion p (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion p) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion p) (cdf P))) atTop
        (L.map fun h => ∫ x, avarDeriv p (cdf P x) ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hcpt, hZ, -, hconv⟩ := distortionOfCDF_empiricalCDF_deltaMethod P hφ hφ0 hDon
    (lipschitzWith_avarDistortion hp) hw hF
    (Eventually.of_forall fun x v => tendsto_avarDistortion_quot hp (cdf P x) v)
  exact ⟨L, hL, hcpt, hZ, hconv⟩

/-- **The delta method for concave distortion risk measures at the empirical distribution
function** (Krätschmer, Schied and Zähle (2015), Theorem 3.1, p. 31, under Assumption 2.6, with
Example 3.3, p. 32). As `distortionOfCDF_empiricalCDF_deltaMethod`, for `g` concave and
nondecreasing on `[0, 1]` with possibly unbounded derivative at `0`: `γ ∈ (0, 1)`,
`∫ (1/φ) (g(γ F) − g(0))/(γ F) dx < ∞` (KSZ15, Assumption 2.3 (b), p. 28), `g` differentiable
within `[0, 1]` at `F(x)` for a.e. `x` with derivative `d(x)` (Assumption 2.6 (a)), and
`g ∘ F − 1_{[0,∞)}` integrable. Linear limit `L ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`.
Deviation: the weight `1/φ` must vanish a.e. where `F = 0`, so `F > 0` a.e. is assumed (the
support of `P` is unbounded below); KSZ15 instead restrict increments to
`[F^→(0), F^←(1)]`, which here would need the delta method with `r_n(T_n − F) = w Zₙ` only
almost surely (`𝔽ₙ = 0` on `{F = 0}` only almost surely), not formalized. -/
theorem distortionOfCDF_empiricalCDF_concave_deltaMethod {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x)) {d : ℝ → ℝ}
    (hd : ∀ᵐ x, HasDerivWithinAt g (d x) (Icc 0 1) (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hcpt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  obtain ⟨hB, -⟩ := hDon
  have := distortionFunctional_concave_deltaMethod_eval (b := (Ici (0 : ℝ)).indicator fun _ => 1)
    (isBoundedEval_boundedMeasurableEval volume) hg hm hγ0 hγ1
    (Eventually.of_forall fun x => ⟨cdf_nonneg P x, cdf_le_one P x⟩)
    (monotone_cdf P).measurable.aestronglyMeasurable hφ.inv.aestronglyMeasurable
    (hFpos.mono fun x hx h0 => absurd h0 hx) hint (hd.mono fun x hx _ => hx) hF
    (Vφ := {G | ∀ x, G x ∈ Icc (0 : ℝ) 1}) (fun G hG => Eventually.of_forall hG)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => empiricalCDF_mem_Icc n ω) (Eventually.of_forall fun n ω =>
      weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) hconv hcpt
  exact ⟨L, hL, hcpt, hconv, this⟩

end EmpiricalDeltaMethod

/-! ### Non-vacuity -/

section Witness

open ProbabilityTheory

/-- Every `f_t` vanishes at `0`. -/
theorem weightedIndicator_apply_zero (φ : ℝ → ℝ) (t : ℝ) : weightedIndicator φ t 0 = 0 := by
  unfold weightedIndicator
  by_cases ht : 0 ≤ t <;> simp [indicator, ht]

/-- **The weighted class is Donsker under a point mass at `0`**, for every weight `φ ≥ 0` that
is nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` (neither measurability of `φ` nor a
moment condition is needed: all members vanish at `0`, and the empirical process is `0` almost
surely). Proof through `IsDonskerL2.isDonsker` with the envelope `φ`. -/
theorem isDonsker_dirac_weightedIndicatorClass {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0)) :
    IsDonsker (Measure.dirac (0 : ℝ)) (weightedIndicatorClass φ) := by
  have hFm : ∀ f ∈ weightedIndicatorClass φ, Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact measurable_weightedIndicator φ t
  have hzero : ∀ f ∈ weightedIndicatorClass φ, f 0 = 0 := by
    rintro _ ⟨t, rfl⟩
    exact weightedIndicator_apply_zero φ t
  have hae : ∀ f : ℝ → ℝ, f =ᵐ[Measure.dirac (0 : ℝ)] fun _ => f 0 := fun f => ae_eq_dirac f
  have : Nonempty (weightedIndicatorClass φ) := ⟨weightedIndicatorFn φ 0⟩
  have hGi : Integrable φ (Measure.dirac (0 : ℝ)) := (integrable_const (φ 0)).congr (hae φ).symm
  have hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ φ z := by
    rintro _ ⟨t, rfl⟩ z
    exact abs_weightedIndicator_le hφ0 hanti hmono t z
  refine IsDonskerL2.isDonsker ⟨fun f _ => (memLp_const (f 0)).ae_eq (hae f).symm,
    fun ε hε => ⟨{weightedIndicator φ 0}, ?_, fun f hf => ⟨weightedIndicator φ 0, ?_, ?_⟩⟩,
    fun x hx η _ => ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩⟩ hFm hGi hG
  · intro f hf
    rw [Finset.coe_singleton, mem_singleton_iff] at hf
    exact hf ▸ ⟨0, rfl⟩
  · exact Finset.mem_singleton_self _
  · have h0 : f - weightedIndicator φ 0 =ᵐ[Measure.dirac (0 : ℝ)] 0 := by
      refine (hae _).trans (Eventually.of_forall fun _ => ?_)
      simp [hzero f hf, weightedIndicator_apply_zero]
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hε
  · refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null (t := ⋃ i : Fin n, {ω : ℕ → ℝ | ω i ≠ 0}) ?_
      (measure_iUnion_null fun i => ?_)
    · intro ω hω
      simp only [mem_iUnion, mem_ofPred_eq]
      by_contra hall
      push Not at hall
      obtain ⟨f, -, g, -, -, hfg⟩ := hω
      have : empProc (Measure.dirac (0 : ℝ)) (f - g) (fun i : Fin n => canonSample i ω) = 0 := by
        rw [empProc, integral_dirac]
        simp only [canonSample, hall, sub_self, Finset.sum_const_zero, mul_zero]
      rw [this, abs_zero] at hfg
      exact absurd hfg (not_lt.2 hx.le)
    · have := Measure.map_apply (μ := canonLaw (Measure.dirac (0 : ℝ)))
        (measurable_canonSample (i : ℕ)) (measurableSet_singleton (0 : ℝ)).compl
      rw [map_canonSample, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl] at this
      simp only [indicator, mem_compl_iff, mem_singleton_iff, not_true_eq_false,
        ite_false] at this
      exact this.symm

/-- The distribution function of the point mass at `0` is `1_{[0,∞)}`. -/
theorem cdf_dirac_zero (t : ℝ) :
    cdf (Measure.dirac (0 : ℝ)) t = (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases ht : 0 ≤ t <;> simp [indicator, ht]

/-- **Non-vacuity of `avar_empiricalCDF_deltaMethod`**, with every hypothesis (including the
Donsker property) verified: the point mass `P = δ₀`, the weight `φ(t) = (1 + |t|)²` (so
`∫ 1/φ < ∞`) and the level `p = 1/2`. The conclusion is the delta method at the empirical
distribution function. The example is degenerate (`𝔽ₙ = F` almost surely), but it shows that the
hypotheses are jointly satisfiable. -/
theorem avar_empiricalCDF_deltaMethod_dirac :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw (Measure.dirac (0 : ℝ)))
        (weightedEmpProc (Measure.dirac 0) fun t => (1 + |t|) ^ 2) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw (Measure.dirac (0 : ℝ))) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf (Measure.dirac 0)))) atTop
        (L.map fun h => ∫ x, avarDeriv (1 / 2) (cdf (Measure.dirac 0) x)
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  have hφc : Continuous fun t : ℝ => (1 + |t|) ^ 2 := by fun_prop
  have hpos : ∀ t : ℝ, 0 < (1 + |t|) ^ 2 := fun t => by positivity
  have hanti : AntitoneOn (fun t : ℝ => (1 + |t|) ^ 2) (Iic 0) := fun a ha b hb hab => by
    simp only [mem_Iic] at ha hb
    have : |b| ≤ |a| := by rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hmono : MonotoneOn (fun t : ℝ => (1 + |t|) ^ 2) (Ici 0) := fun a ha b hb hab => by
    simp only [mem_Ici] at ha hb
    have : |a| ≤ |b| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw : Integrable fun t : ℝ => ((1 + |t|) ^ 2)⁻¹ := by
    refine (integrable_polyWeight (lam := 2) one_lt_two).congr (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hF : Integrable fun t => avarDistortion (1 / 2) (cdf (Measure.dirac (0 : ℝ)) t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
    refine (integrable_zero ℝ ℝ volume).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.zero_apply, cdf_dirac_zero]
    by_cases ht : 0 ≤ t <;> simp [indicator, ht, avarDistortion]
  exact avar_empiricalCDF_deltaMethod (Measure.dirac 0) (by norm_num) hφc.measurable hpos
    (isDonsker_dirac_weightedIndicatorClass (fun t => (hpos t).le) hanti hmono)
    hw hF

end Witness

/-! ### The normal limit in the differentiable case -/

section GaussianLimit

open ProbabilityTheory

/-- The kernel `k(y, x) = 1_{y ≤ x} − 1_{0 ≤ x}` is dominated by `1_{[min(y,0), max(y,0))}(x)`;
`∫ k(y, x) dP(y) = F(x) − 1_{0 ≤ x}`. -/
theorem abs_iicKernel_le (x y : ℝ) :
    |(Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x| ≤
      (Ico (min y 0) (max y 0)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hyx : y ≤ x <;> by_cases hx : 0 ≤ x
  · simp only [indicator, mem_Iic, hyx, mem_Ici, hx, ite_true, sub_self, abs_zero]
    split_ifs <;> norm_num
  · have hm : x ∈ Ico (min y 0) (max y 0) :=
      ⟨min_le_of_left_le hyx, lt_max_of_lt_right (not_le.1 hx)⟩
    simp [indicator, hyx, hx, hm]
  · have hm : x ∈ Ico (min y 0) (max y 0) :=
      ⟨min_le_of_right_le hx, lt_max_of_lt_left (not_le.1 hyx)⟩
    simp [indicator, hyx, hx, hm]
  · simp only [indicator, mem_Iic, hyx, mem_Ici, hx, ite_false, sub_self, abs_zero]
    split_ifs <;> norm_num

theorem measurable_iicKernel :
    Measurable fun p : ℝ × ℝ => (Iic p.2).indicator (fun _ => (1 : ℝ)) p.1 -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.2 := by
  have e : (fun p : ℝ × ℝ => (Iic p.2).indicator (fun _ => (1 : ℝ)) p.1) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun _ => (1 : ℝ) := by
    funext p
    simp only [indicator, mem_Iic, mem_ofPred_eq]
  have h1 : Measurable fun p : ℝ × ℝ => (Iic p.2).indicator (fun _ => (1 : ℝ)) p.1 := by
    rw [e]
    exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
  exact h1.sub ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)

/-- `∫ 1_{[min(y,0), max(y,0))} dx = |y|`. -/
theorem integral_indicator_Ico_min_max (y : ℝ) :
    ∫ x, (Ico (min y 0) (max y 0)).indicator (fun _ => (1 : ℝ)) x = |y| := by
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 min_le_max), max_sub_min_eq_abs]
  simp

/-- Indicators of bounded intervals are Lebesgue integrable. -/
theorem integrable_indicator_Ico_one (a b : ℝ) :
    Integrable ((Ico a b).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp [Real.volume_Ico]))

variable {c : ℝ → ℝ} {C : ℝ}

/-- The pointwise bound `|c(x) k(y, x)| ≤ C 1_{[min(y,0), max(y,0))}(x)`. -/
theorem abs_mul_iicKernel_le (hC : ∀ x, |c x| ≤ C) (x y : ℝ) :
    |c x * ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x)| ≤
      C * (Ico (min y 0) (max y 0)).indicator (fun _ => (1 : ℝ)) x := by
  rw [abs_mul]
  exact mul_le_mul (hC x) (abs_iicKernel_le x y) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

/-- `x ↦ c(x) k(y, x)` is integrable for bounded measurable `c`. -/
theorem integrable_mul_iicKernel (hc : Measurable c) (hC : ∀ x, |c x| ≤ C) (y : ℝ) :
    Integrable fun x => c x * ((Iic x).indicator (fun _ => (1 : ℝ)) y -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x) :=
  Integrable.mono' ((integrable_indicator_Ico_one _ _).const_mul C)
    ((hc.mul (measurable_iicKernel.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_mul_iicKernel_le hC x y)

/-- The function `ψ_c(y) = ∫ c(x) (1_{y ≤ x} − 1_{0 ≤ x}) dx`, so that
`∫ c (G − 1_{[0,∞)}) dx = ∫ ψ_c dQ` for the distribution function `G` of a law `Q` with a finite
first moment (`integral_mul_cdf_sub_eq`). With `c = g′ ∘ F` it is the influence function of
`ρ_g` at `F` (centred at `0` instead of at its mean; the library's normalization). -/
noncomputable def iicKernelIntegral (c : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, c x * ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x)

theorem stronglyMeasurable_mul_iicKernel (hc : Measurable c) :
    StronglyMeasurable (Function.uncurry fun (y x : ℝ) => c x *
      ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x)) :=
  ((hc.comp measurable_snd).mul measurable_iicKernel).stronglyMeasurable

theorem measurable_iicKernelIntegral (hc : Measurable c) : Measurable (iicKernelIntegral c) :=
  (stronglyMeasurable_mul_iicKernel hc).integral_prod_right.measurable

/-- `|ψ_c(y)| ≤ C |y|`. -/
theorem abs_iicKernelIntegral_le (hC : ∀ x, |c x| ≤ C) (y : ℝ) :
    |iicKernelIntegral c y| ≤ C * |y| := by
  rw [iicKernelIntegral, ← Real.norm_eq_abs, ← integral_indicator_Ico_min_max,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_Ico_one _ _).const_mul C)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_iicKernel_le hC x y

variable (P : Measure ℝ) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `ψ_c ∈ L₂(P)` when `P` has a finite second moment. -/
theorem memLp_iicKernelIntegral (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hX2 : MemLp id 2 P) : MemLp (iicKernelIntegral c) 2 P :=
  (hX2.const_mul C).of_le (measurable_iicKernelIntegral hc).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_mul]
      exact (abs_iicKernelIntegral_le hC y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg y)))

/-- **Fubini**: if `∫ |y| dP < ∞`, then `x ↦ c(x) (F(x) − 1_{0 ≤ x})` is integrable and
`∫ c(x) (F(x) − 1_{0 ≤ x}) dx = ∫ ψ_c dP`. -/
theorem integrable_mul_cdf_sub_and_eq (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hX1 : Integrable id P) :
    Integrable (fun x => c x * (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => 1) x)) ∧
    ∫ x, c x * (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => 1) x) =
      ∫ y, iicKernelIntegral c y ∂P := by
  set f : ℝ → ℝ → ℝ := fun y x => c x *
    ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x) with hf
  have hfi : Integrable (Function.uncurry f) (P.prod volume) := by
    refine (integrable_prod_iff (stronglyMeasurable_mul_iicKernel hc).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun y => integrable_mul_iicKernel hc hC y, ?_⟩
    refine Integrable.mono' ((hX1.norm.const_mul C))
      ((stronglyMeasurable_mul_iicKernel hc).norm.integral_prod_right'.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), id,
      Real.norm_eq_abs, ← integral_indicator_Ico_min_max, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_indicator_Ico_one _ _).const_mul C)
      (Eventually.of_forall fun x => ?_)
    exact (Real.norm_eq_abs _).le.trans (abs_mul_iicKernel_le hC x y)
  have hin : ∀ x, ∫ y, f y x ∂P = c x * (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => 1) x) :=
    fun x => by
      simp only [hf]
      rw [integral_const_mul, integral_sub ((integrable_const (1 : ℝ)).indicator
        measurableSet_Iic) (integrable_const _), integral_indicator_const _ measurableSet_Iic,
        integral_const, smul_eq_mul, mul_one, ← cdf_eq_real]
      simp
  refine ⟨hfi.integral_prod_right.congr (Eventually.of_forall fun x => hin x), ?_⟩
  calc ∫ x, c x * (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => 1) x)
      = ∫ x, ∫ y, f y x ∂P := integral_congr_ae (Eventually.of_forall fun x => (hin x).symm)
    _ = ∫ y, (∫ x, f y x) ∂P := (integral_integral_swap hfi).symm
    _ = ∫ y, iicKernelIntegral c y ∂P := rfl

/-- The linearized statistic at the empirical distribution function:
`∫ c (𝔽ₙ − F) dx = n⁻¹ ∑ᵢ ψ_c(Xᵢ) − ∫ ψ_c dP` for `n ≥ 1`. -/
theorem integral_mul_empiricalCDF_sub (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hX1 : Integrable id P) {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    ∫ x, c x * (empiricalCDF n ω x - cdf P x) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, iicKernelIntegral c (ω i) - ∫ y, iicKernelIntegral c y ∂P := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hm, hmeq⟩ := integrable_mul_cdf_sub_and_eq P hc hC hX1
  have hk : ∀ i : Fin n, Integrable fun x => c x * ((Iic x).indicator (fun _ => (1 : ℝ)) (ω i) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) x) := fun i => integrable_mul_iicKernel hc hC (ω i)
  have e : (fun x => c x * (empiricalCDF n ω x - cdf P x)) = fun x =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, c x * ((Iic x).indicator (fun _ => (1 : ℝ)) (ω i) -
        (Ici (0 : ℝ)).indicator (fun _ => 1) x) -
      c x * (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => 1) x) := by
    funext x
    rw [empiricalCDF, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e, integral_sub ((integrable_finsetSum _ fun i _ => hk i).const_mul _) hm,
    integral_const_mul, integral_finsetSum _ fun i _ => hk i, hmeq]
  rfl

/-- **The central limit theorem for `𝔾ₙ h`** on the canonical sample, in the library's weak
convergence: `n^{-1/2} (∑_{k<n} h(Xₖ) − n P h) ⇝ N(0, Var_P h)` for measurable `h ∈ L₂(P)`
(Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub` with `weakConv_iff_tendstoInDistribution`,
as in the proof of `map_sub_eq_gaussianReal_of_weakConv`). -/
theorem weakConv_inv_sqrt_mul_sum_sub_gaussianReal {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] {h : 𝒳 → ℝ} (hhm : Measurable h)
    (hh2 : MemLp h 2 Q) :
    WeakConv (fun _ : ℕ => canonLaw Q)
      (fun n ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, h (ω k) - n * ∫ y, h y ∂Q)) atTop
      (gaussianReal 0 (Var[h; Q]).toNNReal) := by
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => h (ω k) with hY
  have hY2 : MemLp (Y 0) 2 (canonLaw Q) := by
    have : MemLp h 2 ((canonLaw Q).map (canonSample 0)) := by rw [map_canonSample]; exact hh2
    exact this.comp_of_map (measurable_canonSample 0).aemeasurable
  have hind : iIndepFun Y (canonLaw Q) :=
    (iIndepFun_canonSample Q).comp (fun _ => h) (fun _ => hhm)
  have hid : ∀ k, IdentDistrib (Y k) (Y 0) (canonLaw Q) (canonLaw Q) := fun k =>
    (identDistrib_canonSample Q k).comp hhm
  have hvar : Var[Y 0; canonLaw Q] = Var[h; Q] := by
    have := variance_map (μ := canonLaw Q) (Y := canonSample 0) hhm.aemeasurable
      (measurable_canonSample 0).aemeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hint : (canonLaw Q)[Y 0] = ∫ y, h y ∂Q := by
    have := integral_map (μ := canonLaw Q) (measurable_canonSample 0).aemeasurable
      hhm.aestronglyMeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 Var[Y 0; canonLaw Q].toNNReal) HasLaw.id hY2 hind hid
  have hmeas : ∀ n : ℕ, Measurable fun ω : ℕ → 𝒳 =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * (canonLaw Q)[Y 0]) := fun n =>
    ((Finset.measurable_sum _ fun k _ => hhm.comp (measurable_pi_apply k)).sub_const _).const_mul _
  have hw1 := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => canonLaw Q) hmeas
    measurable_id).2 hclt
  rw [Measure.map_id, hvar, hint] at hw1
  exact hw1

/-- **Asymptotic normality of distortion risk measures at the empirical distribution function**
(Beutner and Zähle (2010), Theorem 2.5 with Remark 2.6, p. 2456; Krätschmer, Schied and
Zähle (2015), Theorem 3.1 with Example 3.3, p. 32): under the hypotheses of
`distortionOfCDF_empiricalCDF_deltaMethod` with `g` differentiable at `F(x)` for a.e. `x`
(including where `F(x) ∈ {0, 1}`; stronger than KSZ15, Assumption 2.6 (a)), and
`∫ |y| dP < ∞`, `ψ ∈ L₂(P)` for `ψ = iicKernelIntegral (g′ ∘ F)` (both hold when
`∫ y² dP < ∞`, `memLp_iicKernelIntegral`),
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ N(0, Var_P ψ)`, `ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx`.
Proof: the remainder of the delta method tends to `0` in outer probability; the linear term
`∫ g′(F) √n (𝔽ₙ − F) dx` equals `n^{-1/2} ∑ᵢ (ψ(Xᵢ) − P ψ)` by Fubini
(`integral_mul_empiricalCDF_sub`), which is asymptotically normal by the central limit theorem;
then Lemma 1.10.2 (i) of van der Vaart and Wellner (2023), p. 57
(`WeakConv.of_distTendstoOuterProb`). In particular the limit `L ∘ ρ̇⁻¹` of
`distortionOfCDF_empiricalCDF_deltaMethod` is this normal law (`WeakConv.unique`, not stated). -/
theorem distortionOfCDF_empiricalCDF_weakConv_gaussian {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) (hX1 : Integrable id P)
    (hψ : MemLp (iicKernelIntegral fun x => deriv g (cdf P x)) 2 P) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
      (gaussianReal 0 (Var[iicKernelIntegral (fun x => deriv g (cdf P x)); P]).toNNReal) := by
  set c : ℝ → ℝ := fun x => deriv g (cdf P x) with hcdef
  have hc : Measurable c := (measurable_deriv g).comp (monotone_cdf P).measurable
  have hC : ∀ x, |c x| ≤ K := fun x => by
    rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg
  have hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (c x * v)) := hd.mono fun x hx v =>
    (tendsto_distortion_quot_of_hasDerivAt hx.hasDerivAt v).mono_left
      (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne')
  obtain ⟨L, -, -, -, hrem, -⟩ :=
    distortionOfCDF_empiricalCDF_deltaMethod P hφ hφ0 hDon hg hw hF hD
  obtain ⟨hB, -⟩ := hDon
  have hX := weakConv_inv_sqrt_mul_sum_sub_gaussianReal P (measurable_iicKernelIntegral hc) hψ
  refine hX.of_distTendstoOuterProb fun ε hε => (hrem ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have hlin : ∫ x, c x * ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x) =
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, iicKernelIntegral c (ω k) -
        n * ∫ y, iicKernelIntegral c y ∂P) := by
    have e1 : ∀ x, c x * ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x) =
        Real.sqrt n * (c x * (empiricalCDF n ω x - cdf P x)) := fun x => by
      have := congrFun (weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) x
      rw [weightedEmbedOf_apply] at this
      rw [this, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    simp only [e1]
    rw [integral_const_mul, integral_mul_empiricalCDF_sub P hc hC hX1 hn ω,
      Finset.sum_range (fun k => iicKernelIntegral c (ω k))]
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
    rw [← hr] at hs hsq ⊢
    rw [← hsq]
    field_simp
  rw [hlin, Real.dist_eq, abs_sub_comm, Real.norm_eq_abs]

end GaussianLimit

/-! ### AVaR: asymptotic normality at a unique quantile -/

section AVaRGaussian

open ProbabilityTheory

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Asymptotic normality of the empirical AVaR** (Beutner and Zähle (2010), Theorem 2.5 with
Example 2.3 and Remark 2.6; Krätschmer, Schied and Zähle (2015), Theorem 3.1 with Example 3.3):
if `{x | F(x) = p}` is Lebesgue-null (a unique `p`-quantile), then under the hypotheses of
`avar_empiricalCDF_deltaMethod`, `∫ |y| dP < ∞` and `ψ ∈ L₂(P)`,
`√n (AVaR_p(𝔽ₙ) − AVaR_p(F)) ⇝ N(0, Var_P ψ)` with
`ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx`, `g = avarDistortion p`, so that
`g′(F(x)) = p⁻¹ 1_{F(x) < p}` for a.e. `x`. -/
theorem avar_empiricalCDF_weakConv_gaussian {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => avarDistortion p (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hFp : volume {x | cdf P x = p} = 0) (hX1 : Integrable id P)
    (hψ : MemLp (iicKernelIntegral fun x => deriv (avarDistortion p) (cdf P x)) 2 P) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion p) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion p) (cdf P))) atTop
      (gaussianReal 0
        (Var[iicKernelIntegral (fun x => deriv (avarDistortion p) (cdf P x)); P]).toNNReal) :=
  distortionOfCDF_empiricalCDF_weakConv_gaussian P hφ hφ0 hDon (lipschitzWith_avarDistortion hp)
    hw hF ((measure_eq_zero_iff_ae_notMem.1 hFp).mono fun _ hx =>
      (hasDerivAt_avarDistortion hp hx).differentiableAt) hX1 hψ

end AVaRGaussian

/-! ### Non-vacuity: the uniform law -/

section UniformWitness

open ProbabilityTheory

/-- The uniform law on `[0, 1]`, `λ` restricted to `[0, 1]`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform]⟩

/-- The distribution function of `unitUniform` is `uniformCDF`. -/
theorem cdf_unitUniform (x : ℝ) : cdf unitUniform x = uniformCDF x := by
  have e : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [cdf_eq_real, measureReal_def, unitUniform, Measure.restrict_apply measurableSet_Iic, e,
    Real.volume_Icc, sub_zero, uniformCDF]
  rcases le_total (min x 1) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]

theorem uniformCDF_eq_half_iff (x : ℝ) : uniformCDF x = 1 / 2 ↔ x = 1 / 2 := by
  unfold uniformCDF
  constructor
  · intro h
    rcases le_total x 1 with h1 | h1
    · rw [min_eq_left h1] at h
      rcases le_total x 0 with h0 | h0
      · rw [max_eq_left h0] at h; norm_num at h
      · rwa [max_eq_right h0] at h
    · rw [min_eq_right h1, max_eq_right zero_le_one] at h; norm_num at h
  · rintro rfl; norm_num

/-- `x ↦ (1 + |x|)²` is continuous, positive, nonincreasing on `(−∞, 0]` and nondecreasing on
`[0, ∞)`, with `∫ ((1 + |x|)²)⁻¹ dx < ∞`. -/
theorem polySqWeight_props :
    Continuous (fun t : ℝ => (1 + |t|) ^ 2) ∧ (∀ t : ℝ, 0 < (1 + |t|) ^ 2) ∧
      AntitoneOn (fun t : ℝ => (1 + |t|) ^ 2) (Iic 0) ∧
      MonotoneOn (fun t : ℝ => (1 + |t|) ^ 2) (Ici 0) ∧
      Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) := by
  refine ⟨by fun_prop, fun t => by positivity, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_,
    ?_⟩
  · simp only [mem_Iic] at ha hb
    have : |b| ≤ |a| := by rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · simp only [mem_Ici] at ha hb
    have : |a| ≤ |b| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine (integrable_polyWeight (lam := 2) one_lt_two).congr (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]

/-- **Non-vacuity of `avar_empiricalCDF_weakConv_gaussian`** for the uniform law on `[0, 1]`,
the weight `φ(t) = (1 + |t|)²` and the level `p = 1/2`: every hypothesis (Donsker property,
integrability, unique quantile, moments) is verified, so `√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F))`
is asymptotically normal. (The variance is `5/48`: `variance_iicKernelIntegral_avar_unitUniform`
in `Literature/DistortionAsymptoticVariance.lean`.) -/
theorem avar_empiricalCDF_weakConv_gaussian_unitUniform :
    WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
      (gaussianReal 0 (Var[iicKernelIntegral
        (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x)); unitUniform]).toNNReal) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hbd : ∀ᵐ x ∂unitUniform, ‖x‖ ≤ 1 := by
    filter_upwards [show ∀ᵐ x ∂unitUniform, x ∈ Icc (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hX2 : MemLp id 2 unitUniform :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1 hbd
  have hc : Measurable fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x) :=
    (measurable_deriv _).comp (monotone_cdf _).measurable
  have hC : ∀ x, |deriv (avarDistortion (1 / 2)) (cdf unitUniform x)| ≤
      ((Real.toNNReal (1 / 2)⁻¹ : ℝ≥0) : ℝ) := fun x => by
    rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz (lipschitzWith_avarDistortion hp)
  have hφ2 : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ 2) unitUniform :=
    by unfold unitUniform; exact (hφc.pow 2).integrableOn_Icc
  have hF : Integrable fun t => avarDistortion (1 / 2) (cdf unitUniform t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
    refine Integrable.mono' ((integrable_indicator_iff (s := Icc (0 : ℝ) 1) measurableSet_Icc).2
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])))
      ((((continuous_id.div_const _).min continuous_const).measurable.comp
        (monotone_cdf _).measurable).sub
        (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [cdf_unitUniform, Real.norm_eq_abs]
    unfold uniformCDF avarDistortion
    by_cases h0 : t < 0
    · simp [indicator, not_le.2 h0, max_eq_left (min_le_of_left_le h0.le)]
    by_cases h1 : 1 < t
    · have : (0 : ℝ) ≤ t := (zero_le_one.trans h1.le)
      simp [indicator, this, min_eq_right h1.le]
      split_ifs <;> norm_num
    push Not at h0 h1
    have hm : max 0 (min t 1) = t := by rw [min_eq_left h1, max_eq_right h0]
    rw [hm, indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩),
      indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
    have : min (t / (1 / 2)) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have hFp : volume {x | cdf unitUniform x = 1 / 2} = 0 := by
    have : {x | cdf unitUniform x = 1 / 2} = {1 / 2} := by
      ext x
      simp only [mem_ofPred_eq, cdf_unitUniform, uniformCDF_eq_half_iff, mem_singleton_iff]
    rw [this, measure_singleton]
  exact avar_empiricalCDF_weakConv_gaussian unitUniform hp hφc.measurable hpos
    (isDonsker_weightedIndicatorClass_of_integrable_sq unitUniform hφc (fun t => (hpos t).le)
      hanti hmono hφ2) hw hF hFp (hX2.integrable one_le_two)
    (memLp_iicKernelIntegral unitUniform hc hC hX2)

end UniformWitness

/-! ### Non-vacuity: a concave distortion with unbounded derivative at `0` -/

section ConcaveWitness

open ProbabilityTheory

/-- `x ↦ exp(−c|x|)` is Lebesgue integrable for `c > 0` (dominated by a multiple of
`(1 + |x|)^{−2}`, since `exp y ≥ 1 + y²/2` for `y ≥ 0`). -/
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ => Real.exp (-(c * |x|)) := by
  set K : ℝ := 2 * max 1 (2 / c ^ 2) with hK
  refine Integrable.mono' ((integrable_polyWeight (lam := 2) one_lt_two).const_mul K)
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    Real.rpow_neg (by positivity), Real.rpow_two, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg x))
  have hm1 : 1 ≤ max 1 (2 / c ^ 2) := le_max_left _ _
  have hm2 : 2 / c ^ 2 ≤ max 1 (2 / c ^ 2) := le_max_right _ _
  have hc2 : 0 < c ^ 2 := by positivity
  have hx2 : |x| ^ 2 ≤ max 1 (2 / c ^ 2) * ((c * |x|) ^ 2 / 2) := by
    rw [mul_pow, show max 1 (2 / c ^ 2) * (c ^ 2 * |x| ^ 2 / 2) =
      (max 1 (2 / c ^ 2) * c ^ 2 / 2) * |x| ^ 2 by ring]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [le_div_iff₀ two_pos, one_mul, ← div_le_iff₀ hc2]
    exact hm2
  have h1 : (1 + |x|) ^ 2 ≤ 2 * (1 + |x| ^ 2) := by nlinarith [sq_nonneg (|x| - 1)]
  have hpos : 0 ≤ c * |x| := mul_nonneg hc.le (abs_nonneg x)
  calc (1 + |x|) ^ 2 ≤ 2 * (1 + |x| ^ 2) := h1
    _ ≤ 2 * (max 1 (2 / c ^ 2) * (1 + c * |x| + (c * |x|) ^ 2 / 2)) := by
        have : 1 ≤ max 1 (2 / c ^ 2) * 1 := by rw [mul_one]; exact hm1
        nlinarith [mul_nonneg (le_trans zero_le_one hm1) hpos]
    _ ≤ K * Real.exp (c * |x|) := by
        rw [hK, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
          (le_trans zero_le_one hm1)) two_pos.le

/-- The law of `−E`, `E` standard exponential: density `eˣ` on `(−∞, 0]`. -/
noncomputable def negExpLaw : Measure ℝ :=
  (volume.restrict (Iic 0)).withDensity fun x => ENNReal.ofReal (Real.exp x)

theorem negExpLaw_Iic (c : ℝ) :
    negExpLaw (Iic c) = ENNReal.ofReal (Real.exp (min c 0)) := by
  rw [negExpLaw, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Iic, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic _)
      (Eventually.of_forall fun x => (Real.exp_pos x).le), integral_exp_Iic]

instance : IsProbabilityMeasure negExpLaw := by
  constructor
  rw [negExpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic _)
      (Eventually.of_forall fun x => (Real.exp_pos x).le), integral_exp_Iic, Real.exp_zero,
    ENNReal.ofReal_one]

/-- The distribution function of `negExpLaw` is `x ↦ exp(min(x, 0))`. -/
theorem cdf_negExpLaw (x : ℝ) : cdf negExpLaw x = Real.exp (min x 0) := by
  rw [cdf_eq_real, measureReal_def, negExpLaw_Iic, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The hypotheses of the concave delta method verified for the witness
`concave_empiricalCDF_deltaMethod_negExpLaw`: the weight `φ(t) = e^{|t|/3}` is continuous,
positive, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ 1/φ < ∞` and
`∫ φ² dP < ∞` for `P = negExpLaw`; `F > 0`; `g(u) = u^{3/4}` is concave and nondecreasing on
`[0, 1]` with derivative `(3/4) F(x)^{−1/4}` at `F(x)`; KSZ15's integrability condition holds with
`γ = 1/2`; and `g ∘ F − 1_{[0,∞)}` is integrable. -/
theorem negExpLaw_concave_data :
    Continuous (fun t : ℝ => Real.exp (|t| / 3)) ∧ (∀ t : ℝ, 0 < Real.exp (|t| / 3)) ∧
      AntitoneOn (fun t : ℝ => Real.exp (|t| / 3)) (Iic 0) ∧
      MonotoneOn (fun t : ℝ => Real.exp (|t| / 3)) (Ici 0) ∧
      Integrable (fun t : ℝ => (Real.exp (|t| / 3))⁻¹) ∧
      Integrable (fun x : ℝ => Real.exp (|x| / 3) ^ 2) negExpLaw ∧
      (∀ x, 0 < cdf negExpLaw x) ∧
      ConcaveOn ℝ (Icc 0 1) (fun u : ℝ => u ^ (3 / 4 : ℝ)) ∧
      MonotoneOn (fun u : ℝ => u ^ (3 / 4 : ℝ)) (Icc 0 1) ∧
      (∀ᵐ x, HasDerivWithinAt (fun u : ℝ => u ^ (3 / 4 : ℝ))
        (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) (Icc 0 1) (cdf negExpLaw x)) ∧
      Integrable (fun x => |(Real.exp (|x| / 3))⁻¹| *
        distortionSlope (fun u : ℝ => u ^ (3 / 4 : ℝ)) (1 / 2) (cdf negExpLaw x)) ∧
      Integrable (fun t => (cdf negExpLaw t) ^ (3 / 4 : ℝ) -
        (Ici (0 : ℝ)).indicator (fun _ => 1) t) := by
  set φ : ℝ → ℝ := fun t => Real.exp (|t| / 3) with hφdef
  have hφc : Continuous φ := by fun_prop
  have hφpos : ∀ t, 0 < φ t := fun t => Real.exp_pos _
  have hanti : AntitoneOn φ (Iic 0) := fun a ha b hb hab => by
    simp only [mem_Iic] at ha hb
    simp only [hφdef]
    exact Real.exp_le_exp.2 (by rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith)
  have hmono : MonotoneOn φ (Ici 0) := fun a ha b hb hab => by
    simp only [mem_Ici] at ha hb
    simp only [hφdef]
    exact Real.exp_le_exp.2 (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith)
  have hinvφ : ∀ x, (φ x)⁻¹ = Real.exp (-((1 / 3) * |x|)) := fun x => by
    rw [hφdef, ← Real.exp_neg]; ring_nf
  have hw : Integrable fun t => (φ t)⁻¹ := by
    simp only [hinvφ]; exact integrable_exp_neg_mul_abs (by norm_num)
  have hF0 : ∀ x, 0 < cdf negExpLaw x := fun x => by rw [cdf_negExpLaw]; exact Real.exp_pos _
  -- `∫ φ² dP < ∞`
  have hφ2 : Integrable (fun x => φ x ^ 2) negExpLaw := by
    rw [negExpLaw, integrable_withDensity_iff (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Integrable.mono' ((integrable_exp_neg_mul_abs (c := 1 / 3) (by norm_num)).restrict)
      (((hφc.pow 2).measurable.mul
        Real.measurable_exp.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, hφdef, ← Real.exp_natCast_mul,
      ← Real.exp_add, abs_of_pos (Real.exp_pos _), abs_of_nonpos hx]
    exact Real.exp_le_exp.2 (by push_cast; linarith [show x ≤ 0 from hx])
  -- the distortion
  have hg : ConcaveOn ℝ (Icc 0 1) fun u : ℝ => u ^ (3 / 4 : ℝ) :=
    ((Real.strictConcaveOn_rpow (by norm_num) (by norm_num)).concaveOn).subset Icc_subset_Ici_self
      (convex_Icc 0 1)
  have hm : MonotoneOn (fun u : ℝ => u ^ (3 / 4 : ℝ)) (Icc 0 1) :=
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by norm_num)).mono Icc_subset_Ici_self
  have hd : ∀ᵐ x, HasDerivWithinAt (fun u : ℝ => u ^ (3 / 4 : ℝ))
      (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) (Icc 0 1) (cdf negExpLaw x) :=
    Eventually.of_forall fun x =>
      (Real.hasDerivAt_rpow_const (Or.inl (hF0 x).ne')).hasDerivWithinAt
  -- `∫ (1/φ) (g(γ F) − g(0))/(γ F) dx < ∞` with `γ = 1/2`
  have hint : Integrable fun x => |(φ x)⁻¹| *
      distortionSlope (fun u : ℝ => u ^ (3 / 4 : ℝ)) (1 / 2) (cdf negExpLaw x) := by
    refine Integrable.mono' ((integrable_exp_neg_mul_abs (c := 1 / 12) (by norm_num)).const_mul
      ((1 / 2 : ℝ) ^ (-(1 / 4) : ℝ))) ?_ (Eventually.of_forall fun x => ?_)
    · have : Measurable fun x => distortionSlope (fun u : ℝ => u ^ (3 / 4 : ℝ)) (1 / 2)
          (cdf negExpLaw x) := by
        unfold distortionSlope
        have hc := (monotone_cdf negExpLaw).measurable
        fun_prop
      exact (((hφc.inv₀ fun t => (hφpos t).ne').abs).measurable.mul this).aestronglyMeasurable
    have hapos : 0 < 1 / 2 * cdf negExpLaw x := mul_pos (by norm_num) (hF0 x)
    have hslope : distortionSlope (fun u : ℝ => u ^ (3 / 4 : ℝ)) (1 / 2) (cdf negExpLaw x) =
        (1 / 2 * cdf negExpLaw x) ^ (-(1 / 4) : ℝ) := by
      show ((1 / 2 * cdf negExpLaw x) ^ (3 / 4 : ℝ) - (0 : ℝ) ^ (3 / 4 : ℝ)) /
        (1 / 2 * cdf negExpLaw x) = _
      rw [Real.zero_rpow (by norm_num), sub_zero, ← Real.rpow_sub_one hapos.ne']
      norm_num
    have hval : (1 / 2 * cdf negExpLaw x) ^ (-(1 / 4) : ℝ) =
        (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(min x 0) / 4) := by
      rw [Real.mul_rpow (by norm_num) (hF0 x).le, cdf_negExpLaw, ← Real.exp_mul]
      ring_nf
    have hc0 : 0 < (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.norm_eq_abs, abs_mul, abs_abs, hinvφ, hslope, hval,
      abs_of_pos (Real.exp_pos (-((1 / 3) * |x|))),
      abs_of_pos (mul_pos hc0 (Real.exp_pos (-(min x 0) / 4)))]
    have hmin : -(min x 0) ≤ |x| := by
      rcases le_total x 0 with h | h
      · rw [min_eq_left h, abs_of_nonpos h]
      · rw [min_eq_right h, abs_of_nonneg h]; linarith
    calc Real.exp (-((1 / 3) * |x|)) * ((1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) *
          Real.exp (-(min x 0) / 4))
        = (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(min x 0) / 4 + -((1 / 3) * |x|)) := by
          rw [Real.exp_add]; ring
      _ ≤ (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-((1 / 12) * |x|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0.le
          linarith
  -- `g ∘ F − 1_{[0,∞)}` integrable
  have hF : Integrable fun t => (cdf negExpLaw t) ^ (3 / 4 : ℝ) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
    refine Integrable.mono' (integrable_exp_neg_mul_abs (c := 3 / 4) (by norm_num))
      ((((monotone_cdf _).measurable.pow_const _).sub
        (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [cdf_negExpLaw, Real.norm_eq_abs, ← Real.exp_mul]
    rcases le_or_gt 0 t with h | h
    · rw [min_eq_right h, indicator_of_mem (show t ∈ Ici (0 : ℝ) from h)]
      simp only [zero_mul, Real.exp_zero, sub_self, abs_zero]
      exact (Real.exp_pos _).le
    · rw [min_eq_left h.le, indicator_of_notMem (show t ∉ Ici (0 : ℝ) from not_le.2 h),
        sub_zero, abs_of_pos (Real.exp_pos _), abs_of_neg h]
      exact Real.exp_le_exp.2 (by linarith)
  exact ⟨hφc, hφpos, hanti, hmono, hw, hφ2, hF0, hg, hm, hd, hint, hF⟩

/-- **Non-vacuity of `distortionOfCDF_empiricalCDF_concave_deltaMethod`** with every hypothesis
verified (including the Donsker property): `P` the law of `−E`, `E` standard exponential
(`F(x) = e^{min(x,0)} > 0`), the concave distortion `g(u) = u^{3/4}` (derivative unbounded at
`0`, so `g` is not Lipschitz), `γ = 1/2`, the weight `φ(t) = e^{|t|/3}` (`∫ φ² dF < ∞`,
`∫ 1/φ < ∞`), and `d(x) = (3/4) F(x)^{−1/4}`. The integrability condition of KSZ15,
Assumption 2.3 (b), reduces to `∫ e^{−|x|/12} dx < ∞`. -/
theorem concave_empiricalCDF_deltaMethod_negExpLaw :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw negExpLaw) (fun n ω => Real.sqrt n *
        (distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (empiricalCDF n ω) -
          distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (cdf negExpLaw))) atTop
        (L.map fun h => ∫ x, (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) *
          ((Real.exp (|x| / 3))⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨hφc, hφpos, hanti, hmono, -, hφ2, hF0, hg, hm, hd, hint, hF⟩ :=
    negExpLaw_concave_data
  obtain ⟨L, hL, -, -, -, hconv⟩ := distortionOfCDF_empiricalCDF_concave_deltaMethod negExpLaw
    hφc.measurable hφpos
    (isDonsker_weightedIndicatorClass_of_integrable_sq negExpLaw hφc (fun t => (hφpos t).le)
      hanti hmono hφ2) hg hm (by norm_num) (by norm_num)
    (Eventually.of_forall fun x => (hF0 x).ne') hint hd hF
  exact ⟨L, hL, hconv⟩

end ConcaveWitness

end EmpiricalProcess
