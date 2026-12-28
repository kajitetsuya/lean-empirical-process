/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianLipschitz
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Gaussian concentration with the sharp constant

van der Vaart and Wellner (2023), Lemma A.2.2 (p. 604), second inequality, and Proposition A.2.1
(Borell's inequality, p. 603), second inequality, for finite Gaussian vectors, with the book's
constant. For an `L`-Lipschitz function `F` of a standard Gaussian vector `X` in a
finite-dimensional real inner product space `E`,
`E exp(r (F(X) − E F(X))) ≤ exp(r² L² / 2)` for all real `r`, hence
`P(F(X) − E F(X) ≥ t) ≤ exp(−t²/(2L²))` for `t ≥ 0`.

## Main results

* `integral_inner_mul_eq_integral_fderiv`: **Gaussian integration by parts** in `E`,
  `E[⟪v, X⟫ h(X)] = E[Dh(X) v]` for bounded differentiable `h` with bounded derivative.
* `integral_mul_sub_integral_mul_integral_eq`: the **Gaussian covariance identity**
  `Cov(f(X), g(X)) = ∫₀¹ (π/2) cos(πt/2) E[Df(sin(πt/2) X + cos(πt/2) Y)(∇g(X))] dt`
  (`Y` an independent copy of `X`), for bounded differentiable `f`, `g` with bounded derivatives.
* `integral_mul_exp_sub_le`: `Cov(G(X), e^{r G(X)}) ≤ r L² E e^{r G(X)}` for `r ≥ 0`.
* `integral_exp_mul_sub_integral_le_of_abs_le`: the sharp moment generating function bound for
  bounded differentiable `G` with `‖DG‖ ≤ L`.
* `lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp`: the sharp bound for every
  `L`-Lipschitz `F` (**Lemma A.2.2**, moment generating function form);
  `hasSubgaussianMGF_sub_integral_of_lipschitzWith_sharp` (variance proxy `L²`), and the tail
  bounds `measure_le_sub_integral_le_of_lipschitzWith_sharp`,
  `measure_sub_integral_le_neg_le_of_lipschitzWith_sharp`,
  `measure_le_abs_sub_integral_le_of_lipschitzWith_sharp` (**Lemma A.2.2, second inequality**,
  and its two-sided form).
* `lintegral_exp_mul_vmax_sub_le_sharp`, `measure_le_abs_vmax_sub_le_sharp`,
  `measure_le_abs_vmax_abs_sub_le_sharp`: Borell's inequality for `maxᵢ Xᵢ` and `maxᵢ |Xᵢ|`,
  `X = Aξ`, with row norms `∑ₖ Aᵢₖ² ≤ σ²`: `P(|max − E max| ≥ t) ≤ 2 exp(−t²/(2σ²))`.
* `borellInequality`: the hypothesis `GaussianComparison.BorellInequality` (Proposition A.2.1,
  second inequality, finite index set, book's constant) holds;
  `borellInequalityWith_of_one_le`: so does `GaussianConcentration.BorellInequalityWith c` for
  every `c ≥ 1`.

## Method

The book (pp. 604–605) differentiates `t ↦ E exp(r P_t f(Z))` along the Ornstein–Uhlenbeck
semigroup `P_t`, using the integration-by-parts formula `−E f A g = E⟪∇f, ∇g⟫` for its generator
`A`, which it does not prove. Here no semigroup is used. Gaussian integration by parts in a unit
direction `e` is reduced to the one-dimensional Stein identity
(`GaussianComparison.integral_mul_eq_integral_deriv_gaussianReal`) through the orthogonal map of
`E × E` exchanging the `e`-components of two independent copies (`measurePreserving_swapAlong`).
The covariance identity follows from the interpolation `g(X) − g(Y) = ∫ Dg(Z_θ)(W_θ) dθ` along the
rotation `(Z_θ, W_θ) = (X sin θ + Y cos θ, X cos θ − Y sin θ)` (as in the Maurey–Pisier argument
of `GaussianConcentration`), rotation invariance, and integration by parts in `W_θ`. Applied to
`G` and `e^{r G}` it gives `H'(r) ≤ r L² H(r)` for the moment generating function `H` of the
centered `G`, so `r ↦ H(r) e^{−r² L²/2}` is antitone on `[0, ∞)` and `H(r) ≤ e^{r² L²/2}`. The
book's reduction to smooth functions is done in two steps: bounded Lipschitz functions are smoothed
by convolution (`GaussianLipschitz.exists_differentiable_lipschitzWith_approx`), and a general
Lipschitz function is truncated at `±n` (still `L`-Lipschitz), with dominated convergence for the
means and Fatou's lemma for the moment generating functions.

## Deviations from the book

* **Generality.** Any finite-dimensional real inner product space `E` (the book: `ℝ^d`), any
  Lipschitz constant `L` (the book: `‖f‖_Lip ≤ 1`, the same up to scaling), and tail events
  `≥ t` rather than `> t` (stronger). Lemma A.2.2 does not quantify `λ`; `λ > 0` is implicit
  (as in Proposition A.2.1), and both inequalities fail for `λ < 0`. Here `t ≥ 0`.
* **Proof.** Covariance identity and integration by parts instead of the Ornstein–Uhlenbeck
  semigroup (see Method); nothing is taken as a hypothesis.
* **Finite index sets.** Proposition A.2.1 is proved here for maxima of finite Gaussian vectors;
  countable index sets are treated in `EmpiricalProcess.BorellTISSharp`.

## Not in this file

The first inequality of Lemma A.2.2 and of Proposition A.2.1 (deviations from the median,
`P(f(Z) − med f(Z) > λ) ≤ ½ exp(−λ²/2)`), which rest on the Gaussian isoperimetric inequality
(Corollary A.2.12), are in `EmpiricalProcess.Probability.GaussianIsoperimetry`, with the
isoperimetric inequality proved in dimension one and taken as a hypothesis in higher dimensions.
-/

namespace EmpiricalProcess
namespace GaussianConcentrationSharp

open MeasureTheory ProbabilityTheory Real Set Filter
open GaussianConcentration GaussianComparison GaussianLipschitz
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Exchanging the components of a pair along a unit vector -/

/-- Exchange of the `e`-components of `(w, u)`:
`(w + (⟪e, u⟫ − ⟪e, w⟫) e, u + (⟪e, w⟫ − ⟪e, u⟫) e)`.
For a unit vector `e` this is an orthogonal involution of `E × E`. -/
def swapAlong (e : E) (p : E × E) : E × E :=
  (p.1 + (⟪e, p.2⟫_ℝ - ⟪e, p.1⟫_ℝ) • e, p.2 + (⟪e, p.1⟫_ℝ - ⟪e, p.2⟫_ℝ) • e)

/-- `swapAlong` as a linear map of the `L²` product. -/
noncomputable def swapAlongLin (e : E) : WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap ∘ₗ
    ((LinearMap.fst ℝ E E + ((innerₛₗ ℝ e) ∘ₗ LinearMap.snd ℝ E E
        - (innerₛₗ ℝ e) ∘ₗ LinearMap.fst ℝ E E).smulRight e).prod
      (LinearMap.snd ℝ E E + ((innerₛₗ ℝ e) ∘ₗ LinearMap.fst ℝ E E
        - (innerₛₗ ℝ e) ∘ₗ LinearMap.snd ℝ E E).smulRight e)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `swapAlongLin` acts as `swapAlong`. -/
lemma swapAlongLin_apply (e : E) (z : WithLp 2 (E × E)) :
    swapAlongLin e z = WithLp.toLp 2 (swapAlong e (WithLp.ofLp z)) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a unit vector `e`, `swapAlongLin e` preserves the inner product of the `L²` product. -/
lemma inner_swapAlongLin {e : E} (he : ‖e‖ = 1) (z w : WithLp 2 (E × E)) :
    inner ℝ (swapAlongLin e z) (swapAlongLin e w) = inner ℝ z w := by
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp only [swapAlongLin_apply, WithLp.prod_inner_apply, swapAlong, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, he2]
  rw [real_inner_comm (WithLp.ofLp z).1 e, real_inner_comm (WithLp.ofLp z).2 e]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a unit vector `e`, `swapAlong e` preserves `N(0, I_E) ⊗ N(0, I_E)`. -/
theorem measurePreserving_swapAlong [FiniteDimensional ℝ E] [BorelSpace E] {e : E}
    (he : ‖e‖ = 1) :
    MeasurePreserving (swapAlong e) ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := by
  let R : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
    ((swapAlongLin e).isometryOfInner (inner_swapAlongLin he)).toLinearIsometryEquiv rfl
  have hR : ∀ z, R z = swapAlongLin e z := fun _ => rfl
  have hrot : swapAlong e = WithLp.ofLp ∘ R ∘ WithLp.toLp 2 := by
    funext p; simp [hR, swapAlongLin_apply]
  have mt : Measurable (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) :=
    (MeasurableEquiv.toLp 2 (E × E)).measurable
  have mo : Measurable (WithLp.ofLp : WithLp 2 (E × E) → E × E) :=
    (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  have mR : Measurable R := R.continuous.measurable
  refine ⟨by rw [hrot]; exact mo.comp (mR.comp mt), ?_⟩
  rw [hrot, ← Measure.map_map mo (mR.comp mt), ← Measure.map_map mR mt,
    map_toLp_prod_stdGaussian, stdGaussian_map R, ← map_toLp_prod_stdGaussian,
    Measure.map_map mo mt]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : E × E → E × E) = id := by funext p; rfl
  rw [this, Measure.map_id]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a unit vector `e`, `⟪e, X⟫ ~ N(0, 1)` when `X ~ N(0, I_E)`. -/
lemma map_inner_stdGaussian [FiniteDimensional ℝ E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun u => ⟪e, u⟫_ℝ) = gaussianReal 0 1 := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ e)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, he]
    at hmap
  simpa using hmap

/-! ### Gaussian integration by parts in `E` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Change of variables along a measure-preserving map, for a measurable integrand. -/
lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) {f : β → ℝ}
    (hf : Measurable f) : ∫ x, f (T x) ∂μ = ∫ y, f y ∂ν := by
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable]

/-- `N(0, 1)` has a first moment. -/
lemma integrable_id_gaussianReal_std : Integrable (fun b : ℝ => b) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
    rw [ENNReal.coe_one] at this
    exact this)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Gaussian integration by parts in a unit direction.** If `h : E → ℝ` is differentiable,
bounded, with bounded derivative, and `‖e‖ = 1`, then for `X ~ N(0, I_E)`,
`E[⟪e, X⟫ h(X)] = E[Dh(X) e]`. -/
theorem integral_inner_mul_eq_integral_fderiv_of_norm_eq_one [FiniteDimensional ℝ E]
    [BorelSpace E] {h : E → ℝ} (hd : Differentiable ℝ h) {M K : ℝ} (hM : ∀ x, |h x| ≤ M)
    (hK : ∀ x, ‖fderiv ℝ h x‖ ≤ K) {e : E} (he : ‖e‖ = 1) :
    ∫ w, ⟪e, w⟫_ℝ * h w ∂stdGaussian E = ∫ w, fderiv ℝ h w e ∂stdGaussian E := by
  set γ := stdGaussian E
  set μ2 := γ.prod γ
  have hS := measurePreserving_swapAlong (E := E) he
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hhc : Continuous h := hd.continuous
  set φ : E × E → ℝ := fun p => ⟪e, p.1⟫_ℝ * h p.1 with hφ
  set ψ : E × E → ℝ := fun p => fderiv ℝ h p.1 e with hψ
  have hφm : Measurable φ := by
    have : Continuous φ := by simp only [hφ]; fun_prop
    exact this.measurable
  have hψm : Measurable ψ := (measurable_fderiv_apply_const ℝ h e).comp measurable_fst
  have hφi : Integrable φ μ2 := by
    refine Integrable.mono' ((integrable_norm_stdGaussian.const_mul M).comp_fst γ)
      hφm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [hφ, Real.norm_eq_abs, abs_mul]
    have h1 : |⟪e, p.1⟫_ℝ| ≤ ‖p.1‖ := by
      have := abs_real_inner_le_norm e p.1
      rwa [he, one_mul] at this
    calc |⟪e, p.1⟫_ℝ| * |h p.1| ≤ ‖p.1‖ * M :=
          mul_le_mul h1 (hM _) (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖p.1‖ := by ring
  have hψi : Integrable ψ μ2 :=
    Integrable.of_bound hψm.aestronglyMeasurable K (ae_of_all _ fun p => by
      simp only [hψ]
      refine ((fderiv ℝ h p.1).le_opNorm e).trans ?_
      rw [he, mul_one]; exact hK _)
  have hφSi : Integrable (fun p => φ (swapAlong e p)) μ2 :=
    (hS.integrable_comp hφm.aestronglyMeasurable).2 hφi
  have hψSi : Integrable (fun p => ψ (swapAlong e p)) μ2 :=
    (hS.integrable_comp hψm.aestronglyMeasurable).2 hψi
  -- the one-dimensional step
  have hinner : ∀ w : E, ∫ u, φ (swapAlong e (w, u)) ∂γ = ∫ u, ψ (swapAlong e (w, u)) ∂γ := by
    intro w
    set a := ⟪e, w⟫_ℝ
    set k : ℝ → ℝ := fun b => h (w + (b - a) • e) with hk
    set k' : ℝ → ℝ := fun b => fderiv ℝ h (w + (b - a) • e) e with hk'
    have hkd : ∀ b, HasDerivAt k (k' b) b := fun b => by
      have h1 : HasDerivAt (fun b : ℝ => w + (b - a) • e) e b := by
        have := ((hasDerivAt_id b).sub_const a).smul_const e
        simpa using this.const_add w
      exact (hd _).hasFDerivAt.comp_hasDerivAt b h1
    have hkc : Continuous k := by simp only [hk]; fun_prop
    have hk'm : Measurable k' :=
      (measurable_fderiv_apply_const ℝ h e).comp (by fun_prop)
    have e1 : ∀ u, φ (swapAlong e (w, u)) = ⟪e, u⟫_ℝ * k ⟪e, u⟫_ℝ := fun u => by
      simp only [hφ, hk, swapAlong, inner_add_right, real_inner_smul_right, he2]
      congr 1; ring
    have e2 : ∀ u, ψ (swapAlong e (w, u)) = k' ⟪e, u⟫_ℝ := fun u => rfl
    have hmi : Measurable fun u : E => ⟪e, u⟫_ℝ := by fun_prop
    simp_rw [e1, e2]
    rw [← integral_map hmi.aemeasurable (f := fun b => b * k b)
        (by fun_prop : Continuous fun b => b * k b).aestronglyMeasurable,
      ← integral_map hmi.aemeasurable hk'm.aestronglyMeasurable, map_inner_stdGaussian he]
    refine integral_mul_eq_integral_deriv_gaussianReal hkd ?_ ?_ ?_
    · exact Integrable.of_bound hkc.aestronglyMeasurable M (ae_of_all _ fun b => by
        rw [Real.norm_eq_abs]; exact hM _)
    · refine Integrable.mono' (integrable_id_gaussianReal_std.norm.const_mul M)
        (by fun_prop : Continuous fun b => b * k b).aestronglyMeasurable
        (ae_of_all _ fun b => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    · exact Integrable.of_bound hk'm.aestronglyMeasurable K (ae_of_all _ fun b => by
        refine ((fderiv ℝ h _).le_opNorm e).trans ?_
        rw [he, mul_one]; exact hK _)
  calc ∫ w, ⟪e, w⟫_ℝ * h w ∂γ = ∫ p, φ p ∂μ2 :=
        (integral_comp_of_measurePreserving measurePreserving_fst
          (f := fun w => ⟪e, w⟫_ℝ * h w) (by fun_prop)).symm
    _ = ∫ p, φ (swapAlong e p) ∂μ2 := (integral_comp_of_measurePreserving hS hφm).symm
    _ = ∫ w, ∫ u, φ (swapAlong e (w, u)) ∂γ ∂γ := integral_prod _ hφSi
    _ = ∫ w, ∫ u, ψ (swapAlong e (w, u)) ∂γ ∂γ := by simp_rw [hinner]
    _ = ∫ p, ψ (swapAlong e p) ∂μ2 := (integral_prod _ hψSi).symm
    _ = ∫ p, ψ p ∂μ2 := integral_comp_of_measurePreserving hS hψm
    _ = ∫ w, fderiv ℝ h w e ∂γ :=
        integral_comp_of_measurePreserving measurePreserving_fst
          (measurable_fderiv_apply_const ℝ h e)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Gaussian integration by parts** (Stein's identity in `E`). If `h : E → ℝ` is
differentiable, bounded, with bounded derivative, then for every `v : E` and `X ~ N(0, I_E)`,
`E[⟪v, X⟫ h(X)] = E[Dh(X) v]`. -/
theorem integral_inner_mul_eq_integral_fderiv [FiniteDimensional ℝ E] [BorelSpace E]
    {h : E → ℝ} (hd : Differentiable ℝ h) {M K : ℝ} (hM : ∀ x, |h x| ≤ M)
    (hK : ∀ x, ‖fderiv ℝ h x‖ ≤ K) (v : E) :
    ∫ w, ⟪v, w⟫_ℝ * h w ∂stdGaussian E = ∫ w, fderiv ℝ h w v ∂stdGaussian E := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hve : v = ‖v‖ • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h1 := integral_inner_mul_eq_integral_fderiv_of_norm_eq_one hd hM hK he
  calc ∫ w, ⟪v, w⟫_ℝ * h w ∂stdGaussian E = ∫ w, ‖v‖ * (⟪e, w⟫_ℝ * h w) ∂stdGaussian E := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only
        conv_lhs => rw [hve]
        rw [real_inner_smul_left]; ring
    _ = ∫ w, ‖v‖ * fderiv ℝ h w e ∂stdGaussian E := by rw [integral_const_mul, h1,
        integral_const_mul]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        show ‖v‖ * fderiv ℝ h w e = fderiv ℝ h w v
        rw [← smul_eq_mul, ← map_smul, ← hve]

/-! ### The Gaussian covariance identity -/

attribute [local instance] isProbabilityMeasure_restrict_Ioc_zero_one

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Measurability of `a ↦ ∇g(u a)`, through an orthonormal basis. -/
lemma measurable_gradient_comp [FiniteDimensional ℝ E] [BorelSpace E] (g : E → ℝ)
    {α : Type*} [MeasurableSpace α] {u : α → E} (hu : Measurable u) :
    Measurable fun a => gradient g (u a) := by
  set b := stdOrthonormalBasis ℝ E
  have e : (fun a => gradient g (u a)) = fun a => ∑ i, fderiv ℝ g (u a) (b i) • b i := by
    funext a
    conv_lhs => rw [← b.sum_repr' (gradient g (u a))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_fderiv_apply_const ℝ g (b i)).comp hu).smul_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient has the norm of the derivative. -/
lemma norm_gradient_eq [CompleteSpace E] (g : E → ℝ) (z : E) :
    ‖gradient g z‖ = ‖fderiv ℝ g z‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Gaussian covariance identity.** Let `f, g : E → ℝ` be differentiable, bounded, with
bounded derivatives, and let `X, Y` be independent `N(0, I_E)` vectors. Then
`Cov(f(X), g(X)) = ∫₀¹ (π/2) cos(πt/2) E[Df(sin(πt/2) X + cos(πt/2) Y)(∇g(X))] dt`.

(With `ρ = sin(πt/2)`, `(X, ρX + √(1 − ρ²) Y)` is a standard Gaussian pair with correlation `ρ`;
the identity is the interpolation form of the Ornstein–Uhlenbeck covariance representation.) -/
theorem integral_mul_sub_integral_mul_integral_eq [FiniteDimensional ℝ E] [BorelSpace E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) {Mf Kf Mg Kg : ℝ}
    (hMf : ∀ x, |f x| ≤ Mf) (hKf : ∀ x, ‖fderiv ℝ f x‖ ≤ Kf)
    (hMg : ∀ x, |g x| ≤ Mg) (hKg : ∀ x, ‖fderiv ℝ g x‖ ≤ Kg) :
    ∫ x, f x * g x ∂stdGaussian E - (∫ x, f x ∂stdGaussian E) * ∫ x, g x ∂stdGaussian E
      = ∫ t in Ioc (0 : ℝ) 1, π / 2 * Real.cos (π / 2 * t) *
          ∫ q, fderiv ℝ f (Real.sin (π / 2 * t) • q.1 + Real.cos (π / 2 * t) • q.2)
            (gradient g q.1) ∂((stdGaussian E).prod (stdGaussian E)) := by
  set γ := stdGaussian E
  set μ2 := γ.prod γ
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set R : ℝ → E × E → E × E :=
    fun t => rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) with hR
  set D : (E × E) × ℝ → ℝ :=
    fun q => f q.1.1 * (π / 2 * fderiv ℝ g (R q.2 q.1).1 (R q.2 q.1).2) with hD
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hKf0 : 0 ≤ Kf := (norm_nonneg _).trans (hKf 0)
  have hKg0 : 0 ≤ Kg := (norm_nonneg _).trans (hKg 0)
  -- step 1: the covariance as an integral over the pair
  have h1 : ∫ x, f x * g x ∂γ - (∫ x, f x ∂γ) * ∫ x, g x ∂γ
      = ∫ p, f p.1 * (g p.1 - g p.2) ∂μ2 := by
    have ha : ∫ p, f p.1 * g p.1 ∂μ2 = ∫ x, f x * g x ∂γ :=
      integral_comp_of_measurePreserving measurePreserving_fst
        (f := fun x => f x * g x) (hfc.mul hgc).measurable
    have hb : ∫ p, f p.1 * g p.2 ∂μ2 = (∫ x, f x ∂γ) * ∫ x, g x ∂γ := integral_prod_mul f g
    have hia : Integrable (fun p : E × E => f p.1 * g p.1) μ2 :=
      Integrable.of_bound
        ((hfc.comp continuous_fst).mul (hgc.comp continuous_fst)).aestronglyMeasurable
        (Mf * Mg) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMf _) (hMg _) (abs_nonneg _) hMf0)
    have hib : Integrable (fun p : E × E => f p.1 * g p.2) μ2 :=
      Integrable.of_bound
        ((hfc.comp continuous_fst).mul (hgc.comp continuous_snd)).aestronglyMeasurable
        (Mf * Mg) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMf _) (hMg _) (abs_nonneg _) hMf0)
    simp_rw [mul_sub]
    rw [integral_sub hia hib, ha, hb]
  -- step 2: the interpolation path
  have h2 : ∀ p : E × E, f p.1 * (g p.1 - g p.2) = ∫ t, D (p, t) ∂ν := fun p => by
    obtain ⟨x, y⟩ := p
    rw [sub_eq_integral_fderiv_rotate hg hKg x y, ← integral_const_mul]
  -- step 3: Fubini
  have hDm : Measurable D :=
    ((hfc.comp (continuous_fst.comp continuous_fst)).measurable).mul
      ((measurable_fderiv_apply g continuous_rotate_interpolation.fst.measurable
        continuous_rotate_interpolation.snd.measurable).const_mul _)
  have hbd : Integrable (fun p : E × E => ‖p.1‖ + ‖p.2‖) μ2 :=
    (integrable_norm_stdGaussian.comp_fst γ).add (integrable_norm_stdGaussian.comp_snd γ)
  have hDi : Integrable D (μ2.prod ν) := by
    refine Integrable.mono' (((hbd.const_mul Kg).const_mul (π / 2)).const_mul Mf |>.comp_fst ν)
      hDm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [hD, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
    refine mul_le_mul (hMf _) (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      hMf0
    exact abs_fderiv_rotate_le hKg (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) q.1
  have h3 : ∫ p, ∫ t, D (p, t) ∂ν ∂μ2 = ∫ t, ∫ p, D (p, t) ∂μ2 ∂ν :=
    integral_integral_swap hDi
  -- step 4: rotation and integration by parts, for each `t`
  have h4 : ∀ t, ∫ p, D (p, t) ∂μ2 = π / 2 * Real.cos (π / 2 * t) *
      ∫ q, fderiv ℝ f (Real.sin (π / 2 * t) • q.1 + Real.cos (π / 2 * t) • q.2)
        (gradient g q.1) ∂μ2 := by
    intro t
    set s := Real.sin (π / 2 * t)
    set c := Real.cos (π / 2 * t)
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    set Φ : E × E → ℝ := fun q => f (s • q.1 + c • q.2) * (π / 2 * fderiv ℝ g q.1 q.2)
      with hΦ
    have hΦm : Measurable Φ :=
      (hfc.comp (by fun_prop : Continuous fun q : E × E => s • q.1 + c • q.2)).measurable.mul
        ((measurable_fderiv_apply g measurable_fst measurable_snd).const_mul _)
    have hinv : ∀ p : E × E, s • (R t p).1 + c • (R t p).2 = p.1 := fun p => by
      simp only [hR, rotate]
      calc s • (s • p.1 + c • p.2) + c • (c • p.1 - s • p.2) = (s ^ 2 + c ^ 2) • p.1 := by
            module
        _ = p.1 := by rw [hsc, one_smul]
    have hDΦ : ∀ p, D (p, t) = Φ (R t p) := fun p => by
      simp only [hD, hΦ, hinv]
    have hΦi : Integrable Φ μ2 := by
      refine Integrable.mono'
        ((((integrable_norm_stdGaussian.comp_snd γ).const_mul Kg).const_mul (π / 2)).const_mul
          Mf) hΦm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      simp only [hΦ, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      refine mul_le_mul (hMf _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity) hMf0
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ g q.1).le_opNorm q.2).trans
        (mul_le_mul_of_nonneg_right (hKg _) (norm_nonneg _))
    have hΨm : Measurable fun q : E × E => fderiv ℝ f (s • q.1 + c • q.2) (gradient g q.1) :=
      measurable_fderiv_apply f (by fun_prop) (measurable_gradient_comp g measurable_fst)
    have hΨi : Integrable (fun q : E × E => fderiv ℝ f (s • q.1 + c • q.2) (gradient g q.1))
        μ2 :=
      Integrable.of_bound hΨm.aestronglyMeasurable (Kf * Kg) (ae_of_all _ fun q => by
        refine ((fderiv ℝ f _).le_opNorm _).trans ?_
        rw [norm_gradient_eq]
        exact mul_le_mul (hKf _) (hKg _) (norm_nonneg _) hKf0)
    have hin : ∀ z, ∫ w, Φ (z, w) ∂γ
        = π / 2 * c * ∫ w, fderiv ℝ f (s • z + c • w) (gradient g z) ∂γ := by
      intro z
      set h : E → ℝ := fun w => f (s • z + c • w) with hh
      have hhd : ∀ w, HasFDerivAt h (c • fderiv ℝ f (s • z + c • w)) w := fun w => by
        have h1 : HasFDerivAt (fun w : E => s • z + c • w) (c • ContinuousLinearMap.id ℝ E) w :=
          ((hasFDerivAt_id w).const_smul c).const_add (s • z)
        exact ((hf _).hasFDerivAt.comp w h1).congr_fderiv (by ext v; simp)
      have hdiff : Differentiable ℝ h := fun w => (hhd w).differentiableAt
      have hfd : ∀ w, fderiv ℝ h w = c • fderiv ℝ f (s • z + c • w) := fun w => (hhd w).fderiv
      have hK : ∀ w, ‖fderiv ℝ h w‖ ≤ |c| * Kf := fun w => by
        rw [hfd, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hKf _) (abs_nonneg _)
      have hibp := integral_inner_mul_eq_integral_fderiv hdiff (fun w => hMf _) hK (gradient g z)
      calc ∫ w, Φ (z, w) ∂γ = ∫ w, π / 2 * (⟪gradient g z, w⟫_ℝ * h w) ∂γ := by
            refine integral_congr_ae (ae_of_all _ fun w => ?_)
            simp only [hΦ, hh, gradient, InnerProductSpace.toDual_symm_apply]
            ring
        _ = π / 2 * ∫ w, fderiv ℝ h w (gradient g z) ∂γ := by rw [integral_const_mul, hibp]
        _ = _ := by
            simp_rw [hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [integral_const_mul]
            ring
    calc ∫ p, D (p, t) ∂μ2 = ∫ p, Φ (R t p) ∂μ2 := integral_congr_ae (ae_of_all _ hDΦ)
      _ = ∫ q, Φ q ∂μ2 :=
        integral_comp_of_measurePreserving (measurePreserving_rotate hsc) hΦm
      _ = ∫ z, ∫ w, Φ (z, w) ∂γ ∂γ := integral_prod _ hΦi
      _ = ∫ z, π / 2 * c * ∫ w, fderiv ℝ f (s • z + c • w) (gradient g z) ∂γ ∂γ := by
          simp_rw [hin]
      _ = _ := by rw [integral_const_mul, ← integral_prod _ hΨi]
  calc ∫ x, f x * g x ∂γ - (∫ x, f x ∂γ) * ∫ x, g x ∂γ
      = ∫ p, f p.1 * (g p.1 - g p.2) ∂μ2 := h1
    _ = ∫ p, ∫ t, D (p, t) ∂ν ∂μ2 := integral_congr_ae (ae_of_all _ h2)
    _ = ∫ t, ∫ p, D (p, t) ∂μ2 ∂ν := h3
    _ = _ := integral_congr_ae (ae_of_all _ h4)

/-- `∫₀¹ (π/2) cos(πt/2) dt = 1`. -/
lemma integral_Ioc_pi_div_two_mul_cos : ∫ t in Ioc (0 : ℝ) 1, π / 2 * Real.cos (π / 2 * t) = 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (π / 2 * t)) (π / 2 * Real.cos (π / 2 * t)) t := by
    intro t _
    have hθ : HasDerivAt (fun t : ℝ => π / 2 * t) (π / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (π / 2)
    exact ((Real.hasDerivAt_sin _).comp t hθ).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => π / 2 * Real.cos (π / 2 * t)).intervalIntegrable
      0 1)]
  simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Covariance inequality for the exponential.** If `G : E → ℝ` is differentiable, bounded,
with `‖DG‖ ≤ L`, and `r ≥ 0`, then for `X ~ N(0, I_E)`,
`Cov(G(X), e^{r G(X)}) ≤ r L² E e^{r G(X)}`. -/
theorem integral_mul_exp_sub_le [FiniteDimensional ℝ E] [BorelSpace E] {G : E → ℝ}
    (hG : Differentiable ℝ G) {M L : ℝ} (hM : ∀ x, |G x| ≤ M) (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, G x * Real.exp (r * G x) ∂stdGaussian E
        - (∫ x, G x ∂stdGaussian E) * ∫ x, Real.exp (r * G x) ∂stdGaussian E
      ≤ r * L ^ 2 * ∫ x, Real.exp (r * G x) ∂stdGaussian E := by
  set γ := stdGaussian E
  set μ2 := γ.prod γ
  set g : E → ℝ := fun x => Real.exp (r * G x) with hgdef
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hGc := hG.continuous
  have hgd : ∀ x, HasFDerivAt g (Real.exp (r * G x) • (r • fderiv ℝ G x)) x := fun x =>
    ((hG x).hasFDerivAt.const_mul r).exp
  have hgD : Differentiable ℝ g := fun x => (hgd x).differentiableAt
  have hgle : ∀ x, g x ≤ Real.exp (r * M) := fun x =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hr)
  have hgM : ∀ x, |g x| ≤ Real.exp (r * M) := fun x => by
    rw [abs_of_pos (Real.exp_pos _)]; exact hgle x
  have hnfg : ∀ x, ‖fderiv ℝ g x‖ ≤ g x * (r * L) := fun x => by
    rw [(hgd x).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL x) hr) (Real.exp_pos _).le
  have hgK : ∀ x, ‖fderiv ℝ g x‖ ≤ Real.exp (r * M) * (r * L) := fun x =>
    (hnfg x).trans (mul_le_mul_of_nonneg_right (hgle x) (by positivity))
  rw [integral_mul_sub_integral_mul_integral_eq hG hgD hM hL hgM hgK]
  set H := ∫ x, g x ∂γ
  have hH0 : 0 ≤ H := integral_nonneg fun x => (Real.exp_pos _).le
  -- the inner bound, for each `t`
  have hgi : Integrable (fun q : E × E => g q.1) μ2 :=
    Integrable.of_bound (hgD.continuous.comp continuous_fst).aestronglyMeasurable
      (Real.exp (r * M)) (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hgM _)
  have hin : ∀ t : ℝ, ∫ q, fderiv ℝ G (Real.sin (π / 2 * t) • q.1 + Real.cos (π / 2 * t) • q.2)
      (gradient g q.1) ∂μ2 ≤ r * L ^ 2 * H := by
    intro t
    set s := Real.sin (π / 2 * t)
    set c := Real.cos (π / 2 * t)
    have hΨm : Measurable fun q : E × E => fderiv ℝ G (s • q.1 + c • q.2) (gradient g q.1) :=
      measurable_fderiv_apply G (by fun_prop) (measurable_gradient_comp g measurable_fst)
    have hpt : ∀ q : E × E, fderiv ℝ G (s • q.1 + c • q.2) (gradient g q.1)
        ≤ r * L ^ 2 * g q.1 := fun q => by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ G _).le_opNorm _).trans ?_
      rw [norm_gradient_eq]
      calc ‖fderiv ℝ G (s • q.1 + c • q.2)‖ * ‖fderiv ℝ g q.1‖ ≤ L * (g q.1 * (r * L)) :=
            mul_le_mul (hL _) (hnfg _) (norm_nonneg _) hL0
        _ = r * L ^ 2 * g q.1 := by ring
    have hΨi : Integrable (fun q : E × E => fderiv ℝ G (s • q.1 + c • q.2) (gradient g q.1))
        μ2 :=
      Integrable.of_bound hΨm.aestronglyMeasurable (L * (Real.exp (r * M) * (r * L)))
        (ae_of_all _ fun q => by
          refine ((fderiv ℝ G _).le_opNorm _).trans ?_
          rw [norm_gradient_eq]
          exact mul_le_mul (hL _) (hgK _) (norm_nonneg _) hL0)
    calc _ ≤ ∫ q, r * L ^ 2 * g q.1 ∂μ2 := integral_mono hΨi (hgi.const_mul _) hpt
      _ = r * L ^ 2 * H := by
          rw [integral_const_mul]
          congr 1
          exact integral_comp_of_measurePreserving measurePreserving_fst
            hgD.continuous.measurable
  -- integrate in `t`
  set Fi : ℝ → ℝ := fun t => π / 2 * Real.cos (π / 2 * t) *
    ∫ q, fderiv ℝ G (Real.sin (π / 2 * t) • q.1 + Real.cos (π / 2 * t) • q.2)
      (gradient g q.1) ∂μ2 with hFi
  have hc : 0 ≤ r * L ^ 2 * H := by positivity
  by_cases hint : Integrable Fi (volume.restrict (Ioc (0 : ℝ) 1))
  · have hbi : Integrable (fun t : ℝ => π / 2 * Real.cos (π / 2 * t) * (r * L ^ 2 * H))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Integrable.of_bound (by fun_prop : Continuous fun t : ℝ =>
          π / 2 * Real.cos (π / 2 * t) * (r * L ^ 2 * H)).aestronglyMeasurable
        (π / 2 * (r * L ^ 2 * H)) (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2),
            abs_of_nonneg hc]
          calc π / 2 * |Real.cos (π / 2 * t)| * (r * L ^ 2 * H)
              ≤ π / 2 * 1 * (r * L ^ 2 * H) := by
                gcongr; exact Real.abs_cos_le_one _
            _ = π / 2 * (r * L ^ 2 * H) := by ring)
    calc ∫ t in Ioc (0 : ℝ) 1, Fi t
        ≤ ∫ t in Ioc (0 : ℝ) 1, π / 2 * Real.cos (π / 2 * t) * (r * L ^ 2 * H) := by
          refine integral_mono_ae hint hbi ((ae_restrict_iff' measurableSet_Ioc).2
            (ae_of_all _ fun t ht => ?_))
          have hcos : 0 ≤ Real.cos (π / 2 * t) := by
            refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
            · have : 0 ≤ π / 2 * t := mul_nonneg (by positivity) ht.1.le
              linarith [Real.pi_pos]
            · have : π / 2 * t ≤ π / 2 * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity)
              linarith
          exact mul_le_mul_of_nonneg_left (hin t) (by positivity)
      _ = r * L ^ 2 * H := by
          rw [integral_mul_const, integral_Ioc_pi_div_two_mul_cos, one_mul]
  · rw [integral_undef hint]; exact hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `exp ∘ φ` is integrable for a bounded measurable `φ` and a finite measure. -/
lemma integrable_exp_comp_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {φ : α → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    Integrable (fun x => Real.exp (φ x)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp hφ).aestronglyMeasurable (Real.exp B)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x)))

/-! ### The sharp moment generating function bound -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The sharp bound for bounded `G` with bounded derivative and `r ≥ 0` (the Herbst-type
differential inequality for the moment generating function). -/
theorem integral_exp_mul_sub_integral_le_of_abs_le_of_nonneg [FiniteDimensional ℝ E]
    [BorelSpace E] {G : E → ℝ} (hG : Differentiable ℝ G) {M L : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, Real.exp (r * (G x - ∫ y, G y ∂stdGaussian E)) ∂stdGaussian E
      ≤ Real.exp (r ^ 2 * L ^ 2 / 2) := by
  set γ := stdGaussian E
  set m := ∫ y, G y ∂γ
  set G0 : E → ℝ := fun x => G x - m with hG0
  have hGc := hG.continuous
  have hGi : Integrable G γ := Integrable.of_bound hGc.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hG0d : Differentiable ℝ G0 := hG.sub_const m
  have hG0L : ∀ x, ‖fderiv ℝ G0 x‖ ≤ L := fun x => by
    rw [hG0, fderiv_sub_const]; exact hL x
  have hG0M : ∀ x, |G0 x| ≤ M + |m| := fun x => (abs_sub _ _).trans (by linarith [hM x])
  have hG0i : ∫ x, G0 x ∂γ = 0 := by
    rw [integral_sub hGi (integrable_const m), integral_const]; simp [m]
  have hexpi : ∀ a : ℝ, Integrable (fun x => Real.exp (a * G0 x)) γ := fun a =>
    integrable_exp_comp_of_abs_le (hG0d.continuous.const_mul a |>.measurable) (B := |a| * (M + |m|))
      fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG0M x) (abs_nonneg _)
  set H : ℝ → ℝ := mgf G0 γ with hHdef
  have hset : integrableExpSet G0 γ = univ := eq_univ_of_forall hexpi
  have hH : ∀ a, HasDerivAt H (∫ x, G0 x * Real.exp (a * G0 x) ∂γ) a := fun a =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; exact mem_univ a)
  have hHle : ∀ a, 0 ≤ a → ∫ x, G0 x * Real.exp (a * G0 x) ∂γ ≤ a * L ^ 2 * H a := by
    intro a ha
    have h := integral_mul_exp_sub_le hG0d hG0M hG0L ha
    rw [hG0i, zero_mul, sub_zero] at h
    exact h
  set e : ℝ → ℝ := fun a => Real.exp (-(a ^ 2 * L ^ 2 / 2)) with he
  have hed : ∀ a, HasDerivAt e (e a * (-(a * L ^ 2))) a := fun a => by
    have h1 : HasDerivAt (fun a : ℝ => -(a ^ 2 * L ^ 2 / 2)) (-(a * L ^ 2)) a :=
      (((hasDerivAt_pow 2 a).mul_const (L ^ 2)).div_const 2).neg.congr_deriv (by norm_num; ring)
    exact h1.exp
  set u : ℝ → ℝ := fun a => H a * e a with hu
  have hud : ∀ a, HasDerivAt u ((∫ x, G0 x * Real.exp (a * G0 x) ∂γ) * e a
      + H a * (e a * (-(a * L ^ 2)))) a := fun a => (hH a).mul (hed a)
  have hanti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun a _ => (hud a).continuousAt.continuousWithinAt)
      (fun a _ => (hud a).differentiableAt.differentiableWithinAt) fun a ha => ?_
    rw [interior_Ici, mem_Ioi] at ha
    rw [(hud a).deriv]
    have h1 := hHle a ha.le
    have h2 : 0 < e a := Real.exp_pos _
    have : (∫ x, G0 x * Real.exp (a * G0 x) ∂γ) * e a + H a * (e a * (-(a * L ^ 2)))
        = e a * (∫ x, G0 x * Real.exp (a * G0 x) ∂γ - a * L ^ 2 * H a) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
  have hu0 : u 0 = 1 := by simp [hu, he, hHdef]
  have hur : u r ≤ 1 := hu0 ▸ hanti (mem_Ici.2 le_rfl) hr hr
  have hHr : H r = ∫ x, Real.exp (r * (G x - m)) ∂γ := rfl
  rw [← hHr]
  have h3 : H r = u r * Real.exp (r ^ 2 * L ^ 2 / 2) := by
    simp only [hu, he, mul_assoc, ← Real.exp_add]
    simp
  rw [h3]
  calc u r * Real.exp (r ^ 2 * L ^ 2 / 2) ≤ 1 * Real.exp (r ^ 2 * L ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hur (Real.exp_pos _).le
    _ = _ := one_mul _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Sharp Gaussian concentration, bounded smooth case**: for `G` differentiable, bounded,
with `‖DG‖ ≤ L`, `E exp(r (G(X) − E G(X))) ≤ exp(r² L² / 2)` for every real `r`. -/
theorem integral_exp_mul_sub_integral_le_of_abs_le [FiniteDimensional ℝ E] [BorelSpace E]
    {G : E → ℝ} (hG : Differentiable ℝ G) {M L : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (r : ℝ) :
    ∫ x, Real.exp (r * (G x - ∫ y, G y ∂stdGaussian E)) ∂stdGaussian E
      ≤ Real.exp (r ^ 2 * L ^ 2 / 2) := by
  rcases le_total 0 r with hr | hr
  · exact integral_exp_mul_sub_integral_le_of_abs_le_of_nonneg hG hM hL hr
  · have h := integral_exp_mul_sub_integral_le_of_abs_le_of_nonneg (G := fun x => -G x) hG.neg
      (fun x => by rw [abs_neg]; exact hM x)
      (fun x => by rw [fderiv_fun_neg, norm_neg]; exact hL x) (neg_nonneg.2 hr)
    rw [integral_neg, neg_sq] at h
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) h
    simp only
    ring_nf

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The `lintegral` form of `integral_exp_mul_sub_integral_le_of_abs_le`. -/
theorem lintegral_exp_mul_sub_integral_le_of_abs_le [FiniteDimensional ℝ E] [BorelSpace E]
    {G : E → ℝ} (hG : Differentiable ℝ G) {M L : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (G x - ∫ y, G y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * L ^ 2 / 2)) := by
  set m := ∫ y, G y ∂stdGaussian E
  have hi : Integrable (fun x => Real.exp (r * (G x - m))) (stdGaussian E) :=
    integrable_exp_comp_of_abs_le ((hG.continuous.sub continuous_const).const_mul r).measurable
      (B := |r| * (M + |m|)) fun x => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hM x]))
          (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (integral_exp_mul_sub_integral_le_of_abs_le hG hM hL r)

/-! ### Lipschitz functions -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The sharp bound for a bounded Lipschitz function (smoothing by convolution). -/
theorem lintegral_exp_mul_sub_integral_le_of_lipschitzWith_of_abs_le [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * L ^ 2 / 2)) := by
  set γ := stdGaussian E
  set c := r ^ 2 * (L : ℝ) ^ 2 / 2
  have hFi := integrable_stdGaussian_of_lipschitzWith hF
  have key : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))) ∂γ
        ≤ ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) := by
    intro ε hε
    obtain ⟨G, hGd, hGL, hGF⟩ := exists_differentiable_lipschitzWith_approx hF hε
    have hGi := integrable_stdGaussian_of_lipschitzWith hGL
    have hfd : ∀ x, ‖fderiv ℝ G x‖ ≤ L := fun x => norm_fderiv_le_of_lipschitz ℝ hGL
    have hGM : ∀ x, |G x| ≤ M + L * ε := fun x => by
      have h1 := hGF x
      have h2 := hM x
      have := abs_sub_abs_le_abs_sub (G x) (F x)
      linarith
    have hint : |∫ y, F y ∂γ - ∫ y, G y ∂γ| ≤ L * ε := by
      rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const ((L : ℝ) * ε))
        (ae_of_all _ fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hGF x
    have hpt : ∀ x, r * (F x - ∫ y, F y ∂γ)
        ≤ 2 * |r| * L * ε + r * (G x - ∫ y, G y ∂γ) := by
      intro x
      have h1 : |(F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)| ≤ 2 * (L * ε) := by
        have h2 := hGF x
        rw [abs_sub_comm] at h2
        calc |(F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)|
            = |(F x - G x) - (∫ y, F y ∂γ - ∫ y, G y ∂γ)| := by ring_nf
          _ ≤ |F x - G x| + |∫ y, F y ∂γ - ∫ y, G y ∂γ| := abs_sub _ _
          _ ≤ 2 * (L * ε) := by linarith
      have h3 : r * ((F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)) ≤ |r| * (2 * (L * ε)) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      nlinarith
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))) ∂γ
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) *
            ENNReal.ofReal (Real.exp (r * (G x - ∫ y, G y ∂γ))) ∂γ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hpt x))
      _ = ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (r * (G x - ∫ y, G y ∂γ))) ∂γ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) * ENNReal.ofReal (Real.exp c) := by
          gcongr
          exact lintegral_exp_mul_sub_integral_le_of_abs_le hGd hGM hfd r
      _ = ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp c))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Truncation at `±n` is bounded by `n`. -/
lemma abs_max_neg_min_le {n a : ℝ} (hn : 0 ≤ n) : |max (-n) (min n a)| ≤ n := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Truncation at `±n` does not increase the absolute value. -/
lemma abs_max_neg_min_le_abs {n a : ℝ} (hn : 0 ≤ n) : |max (-n) (min n a)| ≤ |a| := by
  rw [abs_le]
  refine ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg a]) (neg_abs_le a)),
    max_le (by linarith [abs_nonneg a]) ((min_le_right _ _).trans (le_abs_self a))⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Sharp Gaussian concentration for Lipschitz functions** (vdV&W (2023), Lemma A.2.2,
p. 604, moment generating function form). If `F : E → ℝ` is `L`-Lipschitz and
`X ~ N(0, I_E)`, then `E exp(r (F(X) − E F(X))) ≤ exp(r² L² / 2)` for every real `r`.

The constant `1/2` is the book's and cannot be improved (`F` linear). The book proves the bound
with the Ornstein–Uhlenbeck semigroup; here it follows from the covariance inequality
`integral_mul_exp_sub_le` for bounded smooth functions, smoothing by convolution, and truncation
at `±n` with Fatou's lemma (see the module docstring). -/
theorem lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * L ^ 2 / 2)) := by
  set γ := stdGaussian E
  set Fn : ℕ → E → ℝ := fun n x => max (-(n : ℝ)) (min (n : ℝ) (F x)) with hFn
  have hFnL : ∀ n, LipschitzWith L (Fn n) := fun n => (hF.const_min _).const_max _
  have hFnM : ∀ n x, |Fn n x| ≤ n := fun n x => abs_max_neg_min_le (Nat.cast_nonneg n)
  have hFnabs : ∀ n x, |Fn n x| ≤ |F x| := fun n x => abs_max_neg_min_le_abs (Nat.cast_nonneg n)
  have hFnlim : ∀ x, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)) := fun x =>
    tendsto_atTop_of_eventually_const (i₀ := ⌈|F x|⌉₊) fun n hn => by
      have h1 : |F x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp only [hFn]
      rw [min_eq_right ((le_abs_self _).trans h1),
        max_eq_right (by linarith [neg_abs_le (F x)])]
  have hFi := integrable_stdGaussian_of_lipschitzWith hF
  have hE : Tendsto (fun n => ∫ y, Fn n y ∂γ) atTop (𝓝 (∫ y, F y ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x => |F x|)
      (fun n => (hFnL n).continuous.aestronglyMeasurable) hFi.abs
      (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFnabs n x)
      (ae_of_all _ hFnlim)
  set f : ℕ → E → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (Real.exp (r * (Fn n x - ∫ y, Fn n y ∂γ))) with hf
  have hfm : ∀ n, AEMeasurable (f n) γ := fun n => by
    have := (hFnL n).continuous
    exact (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x =>
      Real.exp (r * (Fn n x - ∫ y, Fn n y ∂γ)))).measurable.aemeasurable
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))))) := fun x =>
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (((hFnlim x).sub hE).const_mul r))
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))) ∂γ
      = ∫⁻ x, liminf (fun n => f n x) atTop ∂γ :=
        lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂γ) atTop := lintegral_liminf_le' hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
        lintegral_exp_mul_sub_integral_le_of_lipschitzWith_of_abs_le (hFnL n) (hFnM n) r)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The sharp Lipschitz bound in Mathlib's form: `F(X) − E F(X)` has a sub-Gaussian moment
generating function with variance proxy `L²`. -/
theorem hasSubgaussianMGF_sub_integral_of_lipschitzWith_sharp [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂stdGaussian E) (L ^ 2) (stdGaussian E) :=
  hasSubgaussianMGF_of_lintegral_exp_le
    (hF.continuous.sub continuous_const).measurable.aemeasurable _ fun t => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp hF t
      convert h using 3
      push_cast
      ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Upper tail, sharp constant** (vdV&W (2023), Lemma A.2.2, p. 604): for `F` `L`-Lipschitz
and `t ≥ 0`, `P(F(X) − E F(X) ≥ t) ≤ exp(−t²/(2L²))`. -/
theorem measure_le_sub_integral_le_of_lipschitzWith_sharp [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ F x - ∫ y, F y ∂stdGaussian E}
      ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_le_of_lintegral_exp_le hX (K := L ^ 2 / 2) (by positivity)
    (fun r _ => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp hF r
      convert h using 3; ring) ht
  convert this using 4
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Lower tail, sharp constant**: `P(F(X) − E F(X) ≤ −t) ≤ exp(−t²/(2L²))` for `t ≥ 0`. -/
theorem measure_sub_integral_le_neg_le_of_lipschitzWith_sharp [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | F x - ∫ y, F y ∂stdGaussian E ≤ -t}
      ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * L ^ 2)))) := by
  have h := measure_le_sub_integral_le_of_lipschitzWith_sharp hF.neg ht
  refine le_of_eq_of_le (congrArg _ ?_) h
  ext x
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
  constructor <;> intro hx <;> linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Two-sided concentration, sharp constant** (vdV&W (2023), Lemma A.2.2, p. 604, for `F`
and `−F`): `P(|F(X) − E F(X)| ≥ t) ≤ 2 exp(−t²/(2L²))` for `t ≥ 0`. -/
theorem measure_le_abs_sub_integral_le_of_lipschitzWith_sharp [FiniteDimensional ℝ E]
    [BorelSpace E] {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ |F x - ∫ y, F y ∂stdGaussian E|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_abs_le_of_lintegral_exp_le hX (K := L ^ 2 / 2) (by positivity)
    (fun r => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp hF r
      convert h using 3; ring) ht
  convert this using 4
  ring

/-! ### The maximum of a Gaussian vector; Borell's inequality -/

section Maximum

open GaussianApprox

variable {κ : Type*} [Fintype κ] {p : ℕ}

/-- `z ↦ maxᵢ (A z)ᵢ` is `σ`-Lipschitz on `EuclideanSpace ℝ κ` if the rows of `A` have
Euclidean norms at most `σ`. -/
lemma lipschitzWith_vmax_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) :
    LipschitzWith σ.toNNReal (fun z : EuclideanSpace ℝ κ => vmax (A *ᵥ WithLp.ofLp z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have key : ∀ u v : EuclideanSpace ℝ κ,
      vmax (A *ᵥ WithLp.ofLp u) ≤ vmax (A *ᵥ WithLp.ofLp v) + σ * dist u v := by
    intro u v
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h := abs_mulVec_ofLp_le A hσ hA (u - v) i
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, ← dist_eq_norm, Pi.sub_apply] at h
    have := le_vmax (A *ᵥ WithLp.ofLp v) i
    linarith [le_abs_self ((A *ᵥ WithLp.ofLp u) i - (A *ᵥ WithLp.ofLp v) i)]
  rw [Real.dist_eq, Real.coe_toNNReal _ hσ, abs_le]
  constructor
  · have := key y x
    rw [dist_comm] at this
    linarith
  · have := key x y
    linarith

/-- **Moment generating function of the maximum of a Gaussian vector, sharp constant.** For
`X = Aξ` with `ξ ~ N(0, I)` on `ℝ^κ` and rows `∑ₖ Aᵢₖ² ≤ σ²`,
`E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(r² σ² / 2)` for every real `r`. -/
theorem lintegral_exp_mul_vmax_sub_le_sharp [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)))
        ∂gaussPi κ
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * σ ^ 2 / 2)) := by
  rw [lintegral_gaussPi_eq, integral_gaussPi_eq]
  have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp
    (lipschitzWith_vmax_mulVec A (abs_nonneg σ) (fun i => by rw [sq_abs]; exact hA i)) r
  rwa [Real.coe_toNNReal _ (abs_nonneg σ), sq_abs] at h

/-- **Borell's inequality for the maximum of a Gaussian vector, sharp constant**
(vdV&W (2023), Proposition A.2.1, second inequality, p. 603, finite index set, for `maxᵢ Xᵢ`):
for `X = Aξ` with rows `∑ₖ Aᵢₖ² ≤ σ²` and `t ≥ 0`,
`P(|maxᵢ Xᵢ − E maxᵢ Xᵢ| ≥ t) ≤ 2 exp(−t² / (2σ²))`. -/
theorem measure_le_abs_vmax_sub_le_sharp [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussPi κ {x | t ≤ |vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
  have hX : AEMeasurable (fun x => vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)
      (gaussPi κ) :=
    ((continuous_vmax.comp (continuous_mulVec A)).sub continuous_const).measurable.aemeasurable
  have := measure_le_abs_le_of_lintegral_exp_le hX (K := σ ^ 2 / 2) (by positivity) (fun r => by
    have h := lintegral_exp_mul_vmax_sub_le_sharp A hA r
    convert h using 3; ring) ht
  convert this using 4
  ring

/-- **Borell's inequality for `‖X‖ = maxᵢ |Xᵢ|`, sharp constant** (vdV&W (2023),
Proposition A.2.1, second inequality, p. 603, finite index set): for `X = Aξ` with row norms
`∑ₖ Aᵢₖ² ≤ σ²` and `t ≥ 0`, `P(|‖X‖ − E‖X‖| ≥ t) ≤ 2 exp(−t² / (2σ²))`. -/
theorem measure_le_abs_vmax_abs_sub_le_sharp [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussPi κ {x | t ≤ |vmax (fun i => |(A *ᵥ x) i|)
        - ∫ y, vmax (fun i => |(A *ᵥ y) i|) ∂gaussPi κ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
  have h := measure_le_abs_vmax_sub_le_sharp (stackNeg A) (sum_stackNeg_sq_le A hA) ht
  simp_rw [vmax_stackNeg_mulVec] at h
  exact h

/-- **Borell's inequality with the book's constant** (vdV&W (2023), Proposition A.2.1, second
inequality, p. 603, finite index set, for `maxᵢ Xᵢ`): the hypothesis
`GaussianComparison.BorellInequality` holds. -/
theorem borellInequality : BorellInequality := by
  intro n m A σ hσ hA l hl
  have h := measure_le_abs_vmax_sub_le_sharp A hA hl.le
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (le_of_eq ?_)
  rw [neg_div]

/-- `BorellInequalityWith c` holds for every `c ≥ 1`; `c = 1` is the book's constant. -/
theorem borellInequalityWith_of_one_le {c : ℝ} (hc : 1 ≤ c) : BorellInequalityWith c :=
  (borellInequality_iff_borellInequalityWith_one.1 borellInequality).mono one_pos hc

end Maximum

/-! ### Non-vacuity -/

section Examples

open GaussianApprox

/-- The sharp Lipschitz bound applies to the Euclidean norm on `ℝ²` (`1`-Lipschitz, not
differentiable at the origin, unbounded). -/
example (t : ℝ) (ht : 0 ≤ t) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {x | t ≤ |‖x‖ - ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * (1 : ℝ≥0) ^ 2)))) :=
  measure_le_abs_sub_integral_le_of_lipschitzWith_sharp (F := fun x => ‖x‖)
    lipschitzWith_one_norm ht

/-- The sharp bound is attained by a linear functional: for `F = id` on `ℝ` (`L = 1`) the
moment generating function of `N(0, 1)` is exactly `exp(r²/2)`, so the constant `1/2` cannot
be improved. -/
example (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (x - ∫ y, y ∂stdGaussian ℝ))) ∂stdGaussian ℝ
      = ENNReal.ofReal (Real.exp (r ^ 2 * (1 : ℝ≥0) ^ 2 / 2)) := by
  have h := lintegral_exp_dual_stdGaussian (E := ℝ) (ContinuousLinearMap.id ℝ ℝ) r
  have h0 : ∫ y, y ∂stdGaussian ℝ = 0 := by simp
  have e1 : (fun x : ℝ => ENNReal.ofReal (Real.exp (r * (x - 0))))
      = fun y => ENNReal.ofReal (Real.exp (r * ContinuousLinearMap.id ℝ ℝ y)) := by
    funext x; simp
  rw [h0, e1, h, ContinuousLinearMap.norm_id]
  simp

/-- Borell's inequality with the book's constant for the maximum of three i.i.d. standard
normals. -/
example : (gaussPi (Fin 3)).real
    {x | 1 ≤ |vmax ((1 : Matrix (Fin (2 + 1)) (Fin 3) ℝ) *ᵥ x)
      - ∫ y, vmax ((1 : Matrix (Fin (2 + 1)) (Fin 3) ℝ) *ᵥ y) ∂gaussPi (Fin 3)|}
    ≤ 2 * Real.exp (-1 ^ 2 / (2 * 1 ^ 2)) :=
  borellInequality 2 3 1 1 one_pos (sum_one_apply_sq_le 3) 1 one_pos

end Examples

end GaussianConcentrationSharp
end EmpiricalProcess
