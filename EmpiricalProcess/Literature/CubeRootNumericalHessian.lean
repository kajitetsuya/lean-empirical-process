/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapA11

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemmas A.1, A.3 on one probability space, and Lemma 1

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 3.1 (Lemma 1, p. 2210), and its
Supplemental Material (online appendix; Lemmas A.1 and A.3, pp. 1–3; proof of Lemma 1, pp. 11–12).

Theorem 1, display (10), in the form
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance` takes
i.i.d. data `X i : Ω → 𝒳` on one probability space `(Ω, μ)`, and the consistency and rate of
`θ̂ₙ` and the consistency of `H̃ₙ` as hypotheses. This file supplies them:

## Main declarations

* `outerLIntegral_comp_sample_le`, `outerLIntegral_comp_bootSample_le`: an outer expectation of a
  functional of the sample (and of the bootstrap draw) on `Ω` is at most the outer expectation
  under the product law, so the maximal inequalities can be stated on the canonical space.
* `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`: **Lemmas A.1 and A.3** on `(Ω, μ)`:
  `θ̂ₙ →_P θ₀` and `rₙ(θ̂ₙ − θ₀) = O_P(1)` from Condition CRA (i)–(iii), with Pollard's maximal
  inequality on the canonical product space as hypothesis.
* `ndHessian`: the numerical derivative estimator `H̃ₙ^{ND}` of Section 3.1 for `d = 1`,
  `−(M̂ₙ(θ̂ₙ + 2εₙ) − 2M̂ₙ(θ̂ₙ) + M̂ₙ(θ̂ₙ − 2εₙ))/(4εₙ²)`.
* `abs_taylor_two_le_of_hasDerivAt`, `abs_ndHessian_add_le`: the second-order Taylor bound and
  the deterministic part of the second difference.
* `tendstoOuterProb_ndHessian`: **Lemma 1** (p. 2210) for `d = 1`: `H̃ₙ^{ND} →_P H₀` if
  `εₙ → 0` and `rₙεₙ → ∞`.

## Deviations

* Lemma 1 is proved here for `d = 1` (`E = ℝ`); the estimator for `d > 1` and its consistency
  are in `EmpiricalProcess.Literature.CubeRootNumericalHessianMulti`
  (`tendstoOuterProb_ndHessianMatrix`). Condition CRA (ii) enters with scalar
  derivatives, and Condition CRA (iii) only through Pollard's local maximal inequality (`hmax`,
  `hmom`), as in Lemma A.3. Conditions CRA (i), (iv) and (v) are not used.
* The paper's Lemma 1 assumes Condition CRA and `rₙ(θ̂ₙ − θ₀) = O_P(1)`; the second-derivative
  hypotheses here are the uniform convergence `D²Mₙ → D²M₀` on a ball and continuity of `D²M₀` at
  `θ₀` (Condition CRA (ii)). Lemma 1 here needs neither `rₙ∂Mₙ(θ₀) = o(1)`, nor positive
  definiteness of `H₀`, nor twice differentiability of `M₀`: `D²M₀` need only be the uniform
  limit of `D²Mₙ`, continuous at `θ₀`.

## Literature input

Pollard's maximal inequality (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4
(1989), 341–354, Theorem 4.2), in the form used in the online appendix (pp. 1, 4–5), enters as
explicit hypotheses (`hmax0`, `hmax`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Transfer of outer expectations to the canonical space -/

section Transfer

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The outer expectation on `Ω` of a functional of the sample `(X₁, …, Xₙ)` is at most its outer
expectation under the law `Pⁿ` of the sample. -/
theorem outerLIntegral_comp_sample_le {P : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) {n : ℕ}
    (hlaw : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    (φ : (Fin n → 𝒳) → ℝ≥0∞) :
    outerLIntegral μ (fun ω => φ fun i => X i ω) ≤ outerLIntegral (Measure.pi fun _ => P) φ := by
  rw [← hlaw]
  exact outerLIntegral_comp_le (measurable_pi_iff.mpr fun (i : Fin n) => hX i) φ

/-- The outer expectation on `Ω × W` of a functional of the sample and an independent draw `w ∼ ν`
is at most its outer expectation under `Pⁿ ⊗ ν`. -/
theorem outerLIntegral_comp_bootSample_le {P : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) {n : ℕ}
    (hlaw : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {W : Type*} [MeasurableSpace W] (ν : Measure W) [SFinite ν]
    (φ : (Fin n → 𝒳) × W → ℝ≥0∞) :
    outerLIntegral (μ.prod ν) (fun p => φ ((fun i => X i p.1), p.2)) ≤
      outerLIntegral ((Measure.pi fun _ => P).prod ν) φ := by
  have hXn : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.mpr fun (i : Fin n) => hX i
  have hmap : (μ.prod ν).map (Prod.map (fun ω (i : Fin n) => X i ω) id) =
      (Measure.pi fun _ => P).prod ν := by
    rw [← Measure.map_prod_map μ ν hXn measurable_id, hlaw, Measure.map_id]
  rw [← hmap]
  exact outerLIntegral_comp_le (hXn.prodMap measurable_id) φ

end Transfer

/-! ### Lemmas A.1 and A.3 on one probability space -/

section Rate

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemmas A.1 and A.3** (online appendix, pp. 1–3) **for i.i.d. data on one probability
space**: with `X i ∼ P` i.i.d. on `(Ω, μ)`, `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)` and an estimator `θ̂ₙ`
that maximizes `M̂ₙ` over `Θ` up to `o_P(rₙ⁻²)` (`hnear`), `θ̂ₙ → θ₀` in outer probability and
`rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`.

These are the hypotheses `hθhat` and `hrate` of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`. The
proof is that of `weakConv_estimator_argmax_of_CRA` (Lemma A.1 by
`tendsto_measure_dist_of_uniform_sub`, Lemma A.3 by `boundedOuterProb_rate_of_expansion`) for the
constant family `μₙ = μ`. Hypotheses: Condition CRA (i) (`hdet`, `hwsep`, `hmom0`), (ii) (`hDM`,
`hD2M`, `hD2unif`, `hD2cont`, `hD1`, `hcoer`) and (iii) (`hmom`); **Pollard's maximal
inequality** (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989),
341–354, Theorem 4.2) for the classes `𝓜ₙ` and `𝒟ₙ^δ`, on the canonical space `𝒳ⁿ` (`hmax0`,
`hmax`), as in `weakConv_estimator_argmax_of_CRA_iid`. Measurability of `θ̂ₙ` is not needed.

Non-vacuity: `condWeakConvOuterProb_ermBootstrap_argmax` applies it to empirical risk
minimization (`EmpiricalProcess.Literature.CubeRootExamplesBootstrap`). -/
theorem tendstoOuterProb_and_boundedOuterProb_of_CRA_iid (P : Measure 𝒳)
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {K0 A0 C A : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)}) atTop (𝓝 0)) :
    TendstoOuterProb μ θhat atTop (fun _ => θ0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖ := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hrpos := hr.eventually_gt_atTop 0
  set Mhat : ℕ → Ω → E → ℝ := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω) with hMhat
  set M : ℕ → E → ℝ := fun n θ => ∫ z, m n θ z ∂P with hM
  have hmax0' : ∀ᶠ n in atTop, outerLIntegral ((fun _ : ℕ => μ) n)
      (fun ω => ⨆ θ ∈ Θ, ENNReal.ofReal |Mhat n ω θ - M n θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)) :=
    hmax0.mono fun n hn => (outerLIntegral_comp_sample_le hX (hlawn n)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|)).trans
      hn
  have hmax' : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral ((fun _ : ℕ => μ) n) (fun ω => MEstimators.locSup
        (fun θ => Mhat n ω θ - M n θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt (e n δ / n)) :=
    hmax.mono fun n hn δ hδ hδη => (outerLIntegral_comp_sample_le hX (hlawn n)
      (fun x => MEstimators.locSup (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ)).trans (hn δ hδ hδη)
  have hosc := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
  have hH := tendsto_norm_add_neg_of_tendstoUniformly hη hD2unif
  have hnq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop := by
    refine (tendsto_pow_atTop (three_ne_zero)).comp hr |>.congr' ?_
    filter_upwards [hrq] with n hn
    exact hn.symm
  -- Lemma A.1
  have hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (fun _ : ℕ => μ) n {ω | ∃ θ ∈ Θ, ε < |Mhat n ω θ - M n θ|}) atTop
        (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_lt_of_maximal hmax0' hq hmom0 hnq hε) (fun _ => zero_le)
      fun n => measure_mono fun ω ⟨θ, hθ, hlt⟩ => ?_
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2 hlt |>.trans_le
      (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) => ENNReal.ofReal |Mhat n ω θ - M n θ|) θ hθ)
  have hcons0 := fun δ (hδ : (0 : ℝ) < δ) => tendsto_measure_dist_of_uniform_sub
    (μ := fun _ : ℕ => μ) (Mhat := Mhat) (Mn := M) hstoch hdet hθ0 hwsep hθhatΘ
    (tendsto_near_of_near_rate (μ := fun _ : ℕ => μ) hr hnear) hδ
  refine ⟨fun δ hδ => hcons0 δ hδ, ?_⟩
  have hcons : MEstimators.TendstoZeroOuterProb (fun _ : ℕ => μ)
      fun n ω => ‖θhat n ω - θ0‖ := by
    intro ε hε
    simpa only [abs_norm, dist_eq_norm] using hcons0 ε hε
  -- Lemma A.3
  exact boundedOuterProb_rate_of_expansion (μ := fun _ : ℕ => μ) hη hr hDM hD2M hosc hH hκ
    hcoer hD1 hrq hq hmax' hmom (boundedOuterProb_of_near hθ0 hrpos hnear) hcons

end Rate

/-! ### Lemma 1: the numerical derivative estimator of `H₀` (`d = 1`) -/

section NumericalDerivative

/-- The numerical derivative estimator of Section 3.1 (p. 2210) for `d = 1`:
`H̃^{ND} = −(M(θ + 2ε) − 2M(θ) + M(θ − 2ε))/(4ε²)` (the paper's
`−(4ε²)⁻¹[M(θ + e₁ε + e₁ε) − M(θ + e₁ε − e₁ε) − M(θ − e₁ε + e₁ε) + M(θ − e₁ε − e₁ε)]`). -/
noncomputable def ndHessian (M : ℝ → ℝ) (θ ε : ℝ) : ℝ :=
  -(M (θ + 2 * ε) - 2 * M θ + M (θ - 2 * ε)) / (4 * ε ^ 2)

/-- **Second-order Taylor bound in one variable**: if `f' = f′` and `f'' = f′′` on `ball x₀ ρ`
and `|f''(x) − f''(x₀)| ≤ C` there, then
`|f(x) − f(x₀) − f'(x₀)(x − x₀) − ½ f''(x₀)(x − x₀)²| ≤ C(x − x₀)²` on the ball (the scalar form
of `abs_taylor_two_le`). -/
theorem abs_taylor_two_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {x0 ρ C : ℝ}
    (hf : ∀ x ∈ ball x0 ρ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ ball x0 ρ, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ ball x0 ρ, |f'' x - f'' x0| ≤ C) {x : ℝ} (hx : x ∈ ball x0 ρ) :
    |f x - f x0 - f' x0 * (x - x0) - 1 / 2 * f'' x0 * (x - x0) ^ 2| ≤ C * (x - x0) ^ 2 := by
  have hρ : 0 < ρ := pos_of_mem_ball hx
  have h0 : x0 ∈ ball x0 ρ := mem_ball_self hρ
  have hC0 : 0 ≤ C := by simpa using hC x0 h0
  have hlt : |x - x0| < ρ := by rw [← Real.dist_eq]; exact hx
  have hsub : closedBall x0 |x - x0| ⊆ ball x0 ρ := closedBall_subset_ball hlt
  -- the first derivative
  have hk : ∀ y ∈ ball x0 ρ, |f' y - f' x0 - f'' x0 * (y - x0)| ≤ C * |y - x0| := by
    intro y hy
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := ball x0 ρ)
      (f := fun y => f' y - f'' x0 * y) (f' := fun y => f'' y - f'' x0)
      (fun z hz => (((hf' z hz).sub ((hasDerivAt_id z).const_mul (f'' x0))).congr_deriv
        (by simp)).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hC z hz) (convex_ball x0 ρ) h0 hy
    simp only [Real.norm_eq_abs] at h
    calc |f' y - f' x0 - f'' x0 * (y - x0)| = |f' y - f'' x0 * y - (f' x0 - f'' x0 * x0)| := by
          ring_nf
      _ ≤ C * |y - x0| := h
  -- the function
  set g : ℝ → ℝ := fun y => f y - f' x0 * (y - x0) - 1 / 2 * f'' x0 * (y - x0) ^ 2 with hgdef
  have hg : ∀ y ∈ ball x0 ρ, HasDerivAt g (f' y - f' x0 - f'' x0 * (y - x0)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => y - x0) 1 y := (hasDerivAt_id y).sub_const x0
    have h2 := ((hf y hy).sub (h1.const_mul (f' x0))).sub ((h1.pow 2).const_mul (1 / 2 * f'' x0))
    refine h2.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hbound : ∀ y ∈ closedBall x0 |x - x0|, ‖f' y - f' x0 - f'' x0 * (y - x0)‖ ≤
      C * |x - x0| := by
    intro y hy
    rw [Real.norm_eq_abs]
    refine (hk y (hsub hy)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← Real.dist_eq]; exact hy
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := closedBall x0 |x - x0|)
    (f := g) (fun y hy => (hg y (hsub hy)).hasDerivWithinAt) hbound
    (convex_closedBall x0 |x - x0|) (mem_closedBall_self (abs_nonneg _))
    (by rw [mem_closedBall, Real.dist_eq])
  have heq : g x - g x0 = f x - f x0 - f' x0 * (x - x0) - 1 / 2 * f'' x0 * (x - x0) ^ 2 := by
    simp only [hgdef, sub_self]
    ring
  rw [← heq, ← Real.norm_eq_abs]
  calc ‖g x - g x0‖ ≤ C * |x - x0| * ‖x - x0‖ := hmv
    _ = C * (x - x0) ^ 2 := by rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- **The deterministic part of Lemma 1**: if `|θ − x₀| ≤ ε`, `3ε < ρ` and the second derivative
of `f` oscillates by at most `C` on `ball x₀ ρ`, then `|H̃^{ND}(f, θ, ε) + f''(x₀)| ≤ 3C`. -/
theorem abs_ndHessian_add_le {f f' f'' : ℝ → ℝ} {x0 ρ C : ℝ}
    (hf : ∀ x ∈ ball x0 ρ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ ball x0 ρ, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ ball x0 ρ, |f'' x - f'' x0| ≤ C) {θ ε : ℝ} (hε : 0 < ε) (hθ : |θ - x0| ≤ ε)
    (hρ : 3 * ε < ρ) : |ndHessian f θ ε + f'' x0| ≤ 3 * C := by
  have hmem : ∀ y, |y - x0| ≤ 3 * ε → y ∈ ball x0 ρ := fun y hy => by
    rw [mem_ball, Real.dist_eq]; linarith
  rw [abs_le] at hθ
  have hm1 := hmem (θ + 2 * ε) (by rw [abs_le]; constructor <;> linarith)
  have hm0 := hmem θ (by rw [abs_le]; constructor <;> linarith)
  have hm2 := hmem (θ - 2 * ε) (by rw [abs_le]; constructor <;> linarith)
  have hC0 : 0 ≤ C := by simpa using hC x0 (mem_ball_self (by linarith))
  set R : ℝ → ℝ := fun y => f y - f x0 - f' x0 * (y - x0) - 1 / 2 * f'' x0 * (y - x0) ^ 2
    with hRdef
  have h1 := abs_taylor_two_le_of_hasDerivAt hf hf' hC hm1
  have h0 := abs_taylor_two_le_of_hasDerivAt hf hf' hC hm0
  have h2 := abs_taylor_two_le_of_hasDerivAt hf hf' hC hm2
  have hid : f (θ + 2 * ε) - 2 * f θ + f (θ - 2 * ε) - 4 * ε ^ 2 * f'' x0 =
      R (θ + 2 * ε) - 2 * R θ + R (θ - 2 * ε) := by
    simp only [hRdef]; ring
  have hsum : |f (θ + 2 * ε) - 2 * f θ + f (θ - 2 * ε) - 4 * ε ^ 2 * f'' x0| ≤
      12 * C * ε ^ 2 := by
    rw [hid]
    have ht : |R (θ + 2 * ε) - 2 * R θ + R (θ - 2 * ε)| ≤
        |R (θ + 2 * ε)| + 2 * |R θ| + |R (θ - 2 * ε)| := by
      have := abs_add_le (R (θ + 2 * ε) - 2 * R θ) (R (θ - 2 * ε))
      have := abs_sub (R (θ + 2 * ε)) (2 * R θ)
      rw [abs_mul, abs_two] at this
      linarith
    have hq : (θ + 2 * ε - x0) ^ 2 + 2 * (θ - x0) ^ 2 + (θ - 2 * ε - x0) ^ 2 ≤ 12 * ε ^ 2 := by
      nlinarith
    calc _ ≤ |R (θ + 2 * ε)| + 2 * |R θ| + |R (θ - 2 * ε)| := ht
      _ ≤ C * (θ + 2 * ε - x0) ^ 2 + 2 * (C * (θ - x0) ^ 2) + C * (θ - 2 * ε - x0) ^ 2 := by
          gcongr
      _ = C * ((θ + 2 * ε - x0) ^ 2 + 2 * (θ - x0) ^ 2 + (θ - 2 * ε - x0) ^ 2) := by ring
      _ ≤ C * (12 * ε ^ 2) := mul_le_mul_of_nonneg_left hq hC0
      _ = 12 * C * ε ^ 2 := by ring
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  have heq : ndHessian f θ ε + f'' x0 =
      -(f (θ + 2 * ε) - 2 * f θ + f (θ - 2 * ε) - 4 * ε ^ 2 * f'' x0) / (4 * ε ^ 2) := by
    unfold ndHessian; field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hε2, div_le_iff₀ hε2]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma 1** (p. 2210; proof in the online appendix, pp. 11–12) **for `d = 1`**: the numerical
derivative estimator `H̃ₙ^{ND} = −(M̂ₙ(θ̂ₙ + 2εₙ) − 2M̂ₙ(θ̂ₙ) + M̂ₙ(θ̂ₙ − 2εₙ))/(4εₙ²)` is
consistent for `H₀ = −M₀''(θ₀)` if `rₙ(θ̂ₙ − θ₀) = O_P(1)`, `εₙ → 0` and `rₙεₙ → ∞`.

Hypotheses: Condition CRA (ii) in scalar form (`Mₙ` has derivatives `DMₙ`, `D²Mₙ` on
`ball θ₀ η`, `D²Mₙ → D²M₀` uniformly there and `D²M₀` is continuous at `θ₀`); the part of
Condition CRA (iii) used in Lemma A.3: **Pollard's maximal inequality** (D. Pollard,
*Asymptotics via empirical processes*, Statist. Sci. 4 (1989), 341–354, Theorem 4.2) in the form
`E* sup_{|θ − θ₀| < δ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| ≤ C √(eₙ(δ)/n)` (`hmax`, literature input)
with `qₙ eₙ(δ) ≤ Aδ` (`hmom`) and `nqₙ = rₙ³`; and the rate `hrate` (Lemma A.3). The paper
assumes all of Condition CRA; parts (i), (iv) and (v) are not used, nor are
`rₙ∂Mₙ(θ₀) = o(1)`, positive definiteness of `H₀` or twice differentiability of `M₀` (`D²M₀`
need only be the uniform limit of `D²Mₙ`, continuous at `θ₀`). `M̂ₙ` and `θ̂ₙ` need not be
measurable (outer probabilities). Here `θ̂ₙ` is any estimator with the rate; it need not
maximize `M̂ₙ`.

Proof (the online appendix splits at `θ₀` and bounds a variance; the argument here is direct):
on `{|θ̂ₙ − θ₀| ≤ εₙ}`, the three evaluation points lie within `3εₙ` of `θ₀`; the deterministic
part is within `3 sup |D²Mₙ − D²Mₙ(θ₀)|` of `−D²Mₙ(θ₀)` (`abs_ndHessian_add_le`), and
the stochastic part is at most
`εₙ⁻² sup_{|θ − θ₀| < 4εₙ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| = O_P((rₙεₙ)^{−3/2})` by the maximal
inequality.

Non-vacuity: `condWeakConvOuterProb_ermBootstrap_argmax` uses it for empirical risk minimization
(`EmpiricalProcess.Literature.CubeRootExamplesBootstrap`). -/
theorem tendstoOuterProb_ndHessian {θ0 η : ℝ} (hη : 0 < η) {r q : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {M DM D2M : ℕ → ℝ → ℝ} {D2M0 : ℝ → ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, |D2M n θ - D2M0 θ| ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    {Mhat : ℕ → Ω → ℝ → ℝ} {C A : ℝ} {e : ℕ → ℝ → ℝ}
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral μ (fun ω => MEstimators.locSup (fun θ => Mhat n ω θ - M n θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {θhat : ℕ → Ω → ℝ}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n => r n * ε n) atTop atTop) :
    TendstoOuterProb μ (fun n ω => ndHessian (Mhat n ω) (θhat n ω) (ε n)) atTop
      fun _ => -D2M0 θ0 := by
  intro t ht
  -- equicontinuity of the second derivatives at `θ₀`
  obtain ⟨ρ1, hρ1, hc⟩ := Metric.continuousAt_iff.1 hD2cont (t / 36) (by positivity)
  set ρ := min ρ1 η with hρdef
  have hρ : 0 < ρ := lt_min hρ1 hη
  have hosc : ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 ρ, |D2M n θ - D2M n θ0| ≤ t / 12 := by
    filter_upwards [hD2unif (t / 36) (by positivity)] with n hn θ hθ
    have hθη : θ ∈ ball θ0 η := ball_subset_ball (min_le_right _ _) hθ
    have hθ1 : dist θ θ0 < ρ1 := lt_of_lt_of_le hθ (min_le_left _ _)
    have h1 := hn θ hθη
    have h2 := hn θ0 (mem_ball_self hη)
    have h3 : |D2M0 θ - D2M0 θ0| < t / 36 := by rw [← Real.dist_eq]; exact hc hθ1
    calc |D2M n θ - D2M n θ0| = |(D2M n θ - D2M0 θ) + (D2M0 θ - D2M0 θ0) -
          (D2M n θ0 - D2M0 θ0)| := by ring_nf
      _ ≤ |D2M n θ - D2M0 θ| + |D2M0 θ - D2M0 θ0| + |D2M n θ0 - D2M0 θ0| := by
          have := abs_sub ((D2M n θ - D2M0 θ) + (D2M0 θ - D2M0 θ0)) (D2M n θ0 - D2M0 θ0)
          have := abs_add_le (D2M n θ - D2M0 θ) (D2M0 θ - D2M0 θ0)
          linarith
      _ ≤ t / 12 := by linarith
  have hlim0 : ∀ᶠ n in atTop, |D2M n θ0 - D2M0 θ0| ≤ t / 4 :=
    (hD2unif (t / 4) (by positivity)).mono fun n hn => hn θ0 (mem_ball_self hη)
  -- the two exceptional events
  set B1 : ℕ → Set Ω := fun n => {ω | ε n < |θhat n ω - θ0|} with hB1
  set B2 : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (t / 2 * ε n ^ 2) <
    MEstimators.locSup (fun θ => Mhat n ω θ - M n θ) (fun θ => ‖θ - θ0‖) θ0 (4 * ε n)}
    with hB2
  have hsmall : ∀ᶠ n in atTop, 3 * ε n < ρ ∧ 4 * ε n < η := by
    have h1 : Tendsto (fun n => 4 * ε n) atTop (𝓝 0) := by simpa using hε0.const_mul 4
    filter_upwards [h1.eventually (gt_mem_nhds hρ), h1.eventually (gt_mem_nhds hη), hεpos]
      with n hn1 hn2 hn3
    exact ⟨by linarith, hn2⟩
  have hsub : ∀ᶠ n in atTop,
      {ω | t < dist (ndHessian (Mhat n ω) (θhat n ω) (ε n)) (-D2M0 θ0)} ⊆ B1 n ∪ B2 n := by
    filter_upwards [hosc, hlim0, hsmall, hεpos] with n hosc' hlim' hsm hεn
    intro ω hω
    by_contra hcon
    simp only [hB1, hB2, mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hω
    obtain ⟨hθ, hW⟩ := hcon
    set W : ℝ → ℝ := fun θ => Mhat n ω θ - M n θ with hWdef
    set θh := θhat n ω
    have hWb : ∀ y, |y - θ0| ≤ 3 * ε n → |W y - W θ0| ≤ t / 2 * ε n ^ 2 := by
      intro y hy
      have hlt : ‖y - θ0‖ < 4 * ε n := by rw [Real.norm_eq_abs]; linarith
      have h := (MEstimators.ofReal_le_locSup (W := W) (d := fun θ => ‖θ - θ0‖) (θ0 := θ0)
        hlt).trans hW
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    rw [abs_le] at hθ
    have hw1 := hWb (θh + 2 * ε n) (by rw [abs_le]; constructor <;> linarith)
    have hw0 := hWb θh (by rw [abs_le]; constructor <;> linarith)
    have hw2 := hWb (θh - 2 * ε n) (by rw [abs_le]; constructor <;> linarith)
    have hdet := abs_ndHessian_add_le (f := M n) (x0 := θ0) (ρ := ρ) (θ := θh)
        (fun θ hθ' => hDM n θ (ball_subset_ball (min_le_right _ _) hθ'))
        (fun θ hθ' => hD2M n θ (ball_subset_ball (min_le_right _ _) hθ')) hosc' hεn
        (abs_le.2 ⟨by linarith, by linarith⟩) hsm.1
    have hsplit : ndHessian (Mhat n ω) θh (ε n) = ndHessian (M n) θh (ε n) -
        ((W (θh + 2 * ε n) - W θ0) - 2 * (W θh - W θ0) + (W (θh - 2 * ε n) - W θ0)) /
          (4 * ε n ^ 2) := by
      simp only [ndHessian, hWdef]
      field_simp
      ring
    have hε2 : 0 < 4 * ε n ^ 2 := by positivity
    have hstoch : |((W (θh + 2 * ε n) - W θ0) - 2 * (W θh - W θ0) + (W (θh - 2 * ε n) - W θ0)) /
        (4 * ε n ^ 2)| ≤ t / 2 := by
      rw [abs_div, abs_of_pos hε2, div_le_iff₀ hε2]
      rw [abs_le] at hw1 hw0 hw2 ⊢
      constructor <;> nlinarith
    rw [Real.dist_eq, sub_neg_eq_add, hsplit] at hω
    have := abs_sub (ndHessian (M n) θh (ε n) + D2M n θ0) (((W (θh + 2 * ε n) - W θ0) -
      2 * (W θh - W θ0) + (W (θh - 2 * ε n) - W θ0)) / (4 * ε n ^ 2))
    have h4 : |ndHessian (M n) θh (ε n) - ((W (θh + 2 * ε n) - W θ0) - 2 * (W θh - W θ0) +
        (W (θh - 2 * ε n) - W θ0)) / (4 * ε n ^ 2) + D2M0 θ0| ≤
        |ndHessian (M n) θh (ε n) + D2M n θ0 - ((W (θh + 2 * ε n) - W θ0) -
          2 * (W θh - W θ0) + (W (θh - 2 * ε n) - W θ0)) / (4 * ε n ^ 2)| +
          |D2M n θ0 - D2M0 θ0| := by
      have := abs_sub (ndHessian (M n) θh (ε n) + D2M n θ0 - ((W (θh + 2 * ε n) - W θ0) -
        2 * (W θh - W θ0) + (W (θh - 2 * ε n) - W θ0)) / (4 * ε n ^ 2)) (D2M n θ0 - D2M0 θ0)
      ring_nf at this ⊢
      linarith
    linarith
  -- `P(B1) → 0` from the rate
  have hB1lim : Tendsto (fun n => μ (B1 n)) atTop (𝓝 0) := by
    refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
    obtain ⟨K, hK⟩ := hrate e he
    filter_upwards [hK, hrε.eventually_ge_atTop K, hr.eventually_gt_atTop 0] with n hn hKn hrn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    change ε n < |θhat n ω - θ0| at hω
    simp only [mem_ofPred_eq, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hrn.le (abs_nonneg _))]
    calc K ≤ r n * ε n := hKn
      _ < r n * |θhat n ω - θ0| := mul_lt_mul_of_pos_left hω hrn
  -- `P(B2) → 0` from the maximal inequality
  have hB2lim : Tendsto (fun n => μ (B2 n)) atTop (𝓝 0) := by
    set C' := max C 0
    set A' := max A 0
    set u : ℕ → ℝ := fun n => 2 * C' / t * Real.sqrt (4 * A' / (r n * ε n) ^ 3) with hudef
    have hu : Tendsto u atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 4 * A' / (r n * ε n) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop three_ne_zero).comp hrε)
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (2 * C' / t)
      simpa [Real.sqrt_zero] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hu) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hmax, hmom, hrq, hq, hsmall, hεpos, hr.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n hmaxn hmomn hrqn hqn hsm hεn hrn hn0
    have hc : 0 < t / 2 * ε n ^ 2 := by positivity
    have hδ : 0 < 4 * ε n := by positivity
    refine (measure_lt_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 hc).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (hmaxn _ hδ hsm.2) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have he : e n (4 * ε n) / n ≤ 4 * A' * ε n / r n ^ 3 := by
      rw [div_le_div_iff₀ hn0' (by positivity), ← hrqn]
      have h1 : q n * e n (4 * ε n) ≤ A' * (4 * ε n) :=
        (hmomn _ hδ hsm.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
      nlinarith
    have hsq : Real.sqrt (4 * A' * ε n / r n ^ 3) =
        Real.sqrt (4 * A' / (r n * ε n) ^ 3) * ε n ^ 2 := by
      have hε4 : (4 * A' * ε n / r n ^ 3) = 4 * A' / (r n * ε n) ^ 3 * (ε n ^ 2) ^ 2 := by
        field_simp
      rw [hε4, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    calc C * Real.sqrt (e n (4 * ε n) / n) / (t / 2 * ε n ^ 2)
        ≤ C' * Real.sqrt (4 * A' * ε n / r n ^ 3) / (t / 2 * ε n ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hc.le
          calc C * Real.sqrt (e n (4 * ε n) / n) ≤ C' * Real.sqrt (e n (4 * ε n) / n) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
            _ ≤ C' * Real.sqrt (4 * A' * ε n / r n ^ 3) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (le_max_right _ _)
      _ = u n := by
          rw [hsq, hudef]
          field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hB1lim.add hB2lim) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with n hn
  exact (measure_mono hn).trans (measure_union_le _ _)

end NumericalDerivative

end CubeRoot

end EmpiricalProcess
