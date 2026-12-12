/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapConditional
import EmpiricalProcess.Statistics.ArgmaxLimits
import EmpiricalProcess.Bracketing.L2Aux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemmas A.1–A.3 and A.6 from Condition CRA

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix;
Theorem 1 is proved through Lemmas A.1–A.10, pp. 1–9). Condition CRA is stated on p. 2209.

`EmpiricalProcess.CubeRoot.weakConv_estimator_argmax` and
`EmpiricalProcess.CubeRoot.condWeakConvOuterProb_reshapedBootstrap_argmax` prove displays (9) and
(10) of Theorem 1 from the high-level conditions of the proof. This file derives the conditions
of display (9) that Lemmas A.1–A.3 provide from Condition CRA, and proves Lemma A.6.

## Main declarations

* `abs_taylor_two_le`: the expansion (A.2) (p. 2): for `f` with Fréchet derivatives `f'`, `f''`
  on `ball θ₀ ρ` and `‖f''(θ) − f''(θ₀)‖ ≤ C` there,
  `|f(θ) − f(θ₀) − f'(θ₀)(θ − θ₀) − ½ f''(θ₀)(θ − θ₀, θ − θ₀)| ≤ C‖θ − θ₀‖²`.
* `eventually_abs_localize_sub_quad_le`: **Lemma A.2** (p. 2), `Qₙ → Q₀` uniformly on compacta,
  from the derivative conditions of Condition CRA (ii)
  (`exists_eventually_norm_sub_le_of_uniform` and
  `tendsto_norm_add_neg_of_tendstoUniformly` turn the paper's form into the one used).
* `tendsto_measure_lt_of_maximal`: the maximal-inequality step of Lemmas A.1 and A.6, from a
  bound `E* Xₙ ≤ C √(eₙ/n)` and Condition CRA (i).
* `tendsto_measure_dist_of_uniform_sub`: **Lemma A.1** (p. 1), consistency of `θ̂ₙ`.
* `boundedOuterProb_rate_of_expansion`: **Lemma A.3** (p. 3), `rₙ(θ̂ₙ − θ₀) = O_P(1)`, through
  the rate theorem of van der Vaart and Wellner (2023), Theorem 3.2.5 (p. 397),
  `MEstimators.boundedOuterProb_rate_mul_dist_general`.
* `weakConv_estimator_argmax_of_CRA`: **Theorem 1, display (9)**, from Condition CRA with
  Lemmas A.1–A.3 proved here and Lemmas A.4–A.5 as a hypothesis; with Lemmas A.4–A.5 also
  proved (i.i.d. data) it is `weakConv_estimator_argmax_of_CRA_iid`
  (`EmpiricalProcess.Literature.CubeRootBootstrapFidi`).
* `tendsto_measure_norm_reshape_sub`: **Lemma A.6** (p. 6), consistency of `θ̃*ₙ − θ̂ₙ`.
* `eventually_abs_localize_sub_quad_le_example`: non-vacuity of Lemma A.2 with an
  `n`-dependent criterion and a nonzero first derivative at `θ₀`.
* `tendsto_measure_dist_of_uniform_sub_example`, `boundedOuterProb_rate_of_expansion_example`
  (the rate attained) and `tendsto_measure_norm_reshape_sub_example`: non-vacuity of
  Lemmas A.1, A.3 and A.6.

## The literature input: Pollard's maximal inequality

Every stochastic statement of Lemmas A.1, A.3, A.6 and A.8 rests on Pollard (1989),
*Asymptotics via empirical processes*, Statist. Sci. 4, 341–354, Theorem 4.2: for a uniformly
manageable class with envelope `F`, `E* sup_f |ℙₙ f − P f| ≤ C √(E[F(z)²]/n)`, with `C`
depending only on the manageability bound. Manageability is not defined in this library, so the
inequality enters, for the classes of Condition CRA, as hypotheses on the model (`hmax0`,
`hmax`), in the form used in the online appendix (pp. 1, 4–5):
`E* sup_Θ |M̂ₙ − Mₙ| ≤ K₀ √(E[m̄ₙ(z)²]/n)` for the class `𝓜ₙ` with envelope `m̄ₙ`
(Condition CRA (i)), and
`E* sup_{‖θ − θ₀‖ < δ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| ≤ C √(E[d̄ₙ^δ(z)²]/n)` for the classes
`𝒟ₙ^δ` with envelopes `d̄ₙ^δ` (Condition CRA (iii)). Both hold under Condition CRA by
Pollard's theorem, which also requires his measurability (permissibility) condition on the
classes; the paper leaves it implicit. For a countable class, the library's
`lintegral_empiricalSup_le_uniformEntropy` (van der Vaart and Wellner (2023), Theorem 2.14.1,
p. 330) gives a bound of the same form, `E‖𝔾ₙ‖_𝓕 ≤ 2(1 + K J(2, 𝓕 | F))‖F‖_{P,2}`, with the
uniform entropy integral in place of manageability; that route is not carried out here.
The moment parts of Condition CRA (i) and (iii), `qₙ E[m̄ₙ(z)²] = O(1)` and
`qₙ sup_{δ' ≤ δ} E[d̄ₙ^{δ'}(z)²/δ'] = O(1)`, and `nqₙ = rₙ³` are hypotheses in the paper's form.

## Deviations (the library's own conventions)

* `Θ` lies in a real normed space `E` (the paper: `ℝᵈ`; display (9) uses a proper space).
  Second derivatives are continuous bilinear forms; `H₀ = −D²M₀(θ₀)` is positive definite in the
  coercive form `H₀(h, h) ≥ 2κ‖h‖²` (in `ℝᵈ` equivalent, with `2κ = λ_min(H₀)`). Symmetry of
  the Hessian comes from the symmetry of second Fréchet derivatives.
* Condition CRA (ii) is used only through first and second Fréchet derivatives on a ball,
  uniform convergence of `D²Mₙ` on it and continuity of `D²M₀` at `θ₀`; continuity of `D²Mₙ`
  on the ball is not needed beyond the asymptotic equicontinuity it implies, and `D²M₀` need
  not be given as the second derivative of `M₀` (any uniform limit continuous at `θ₀`).
* In Lemma A.3 the linear term `Ċₙ‖θ − θ₀‖` of (A.2) is not absorbed into the drift constants
  as on p. 3 but moved into the modulus (centring `M̄ₙ(θ) = Mₙ(θ) − Ċₙ‖θ − θ₀‖`); then
  `rₙĊₙ → 0` makes `φₙ(δ) = √δ + rₙ^{1/2}δ` satisfy the rate condition of Theorem 3.2.5. The
  constant of (A.2) is `C̈ₙ` in place of `½C̈ₙ`.
* Near maximization, consistency and `O_P(1)` are in the library's outer-probability forms
  (`MEstimators.BoundedOuterProb`, `MEstimators.TendstoZeroOuterProb`, and events
  `μ*(∃ θ ∈ Θ, M̂ₙ(θ̂ₙ) + ε rₙ⁻² < M̂ₙ(θ)) → 0`); no measurability is assumed.
* In Lemma A.6, `H` need not be symmetric, and data and bootstrap draw live on one probability
  space (the paper's statements are under the joint law).

## Not formalized

* **Lemmas A.9, A.10** (the bootstrap analogues of Lemmas A.4–A.5): they remain hypotheses of
  the theorem for display (10). Lemmas A.4–A.5 themselves, the hypothesis `hconv` of display
  (9), are derived from Condition CRA (iii)–(v) for i.i.d. data in
  `EmpiricalProcess.Literature.CubeRootBootstrapFidi` (`weakConv_localize_of_CRA`, and display
  (9) as `weakConv_estimator_argmax_of_CRA_iid`) through Theorem 2.11.24 for changing classes.
* **Lemma A.8** (rate of `θ̃*ₙ − θ̂ₙ`) is in `EmpiricalProcess.Literature.CubeRootBootstrapA8`
  (`boundedOuterProb_rate_reshape_sub`, with the bootstrap form of Pollard's inequality as a
  hypothesis), together with the reduction of the conditional tightness hypothesis of display
  (10) to its joint `O_P(1)`. Display (10) is not derived from Condition CRA, because
  Lemmas A.9–A.10 are not.
* The examples of Section 4 are not in this file. Maximum score (Section 4.1) is in
  `EmpiricalProcess.Literature.CubeRootMaxScoreMulti` and its companions, panel maximum score
  (Section 4.2) in `EmpiricalProcess.Literature.CubeRootPanelMaxScore`, conditional maximum score
  (Section 4.3, display (9)) in `EmpiricalProcess.Literature.CubeRootCondMaxScore`. For
  empirical risk minimization with `d = 1` (Section 4.4),
  Condition CRA is verified from primitive conditions, with display (9), in
  `EmpiricalProcess.Literature.CubeRootExamples` (`weakConv_ermEstimator_argmax`).
* The Gaussian identification of `G₀` (covariance kernel `C₀` of Condition CRA (iv)) and Lemmas
  1–2 (numerical-derivative estimator of `H₀`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### A second-order Taylor bound -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The expansion (A.2)** (online appendix, p. 2), for a function on a real normed space: if
`f` has Fréchet derivatives `f'` and `f''` on `ball θ₀ ρ` and `‖f''(θ) − f''(θ₀)‖ ≤ C` there,
then for `θ` in the ball
`|f(θ) − f(θ₀) − f'(θ₀)(θ − θ₀) − ½ f''(θ₀)(θ − θ₀, θ − θ₀)| ≤ C‖θ − θ₀‖²`.
Compared with the paper's (A.2): the linear term `f'(θ₀)(θ − θ₀)` is kept exactly (the paper
bounds it by `Ċₙ‖θ − θ₀‖`), which is stronger; the constant is `C` in place of `½C̈ₙ` (two
applications of the mean value inequality), which suffices for its use. -/
theorem abs_taylor_two_le {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {θ0 : E} {ρ C : ℝ} (hf : ∀ θ ∈ ball θ0 ρ, HasFDerivAt f (f' θ) θ)
    (hf' : ∀ θ ∈ ball θ0 ρ, HasFDerivAt f' (f'' θ) θ)
    (hC : ∀ θ ∈ ball θ0 ρ, ‖f'' θ - f'' θ0‖ ≤ C) {θ : E} (hθ : θ ∈ ball θ0 ρ) :
    |f θ - f θ0 - f' θ0 (θ - θ0) - 1 / 2 * f'' θ0 (θ - θ0) (θ - θ0)| ≤
      C * ‖θ - θ0‖ ^ 2 := by
  have hρ : 0 < ρ := pos_of_mem_ball hθ
  have h0 : θ0 ∈ ball θ0 ρ := mem_ball_self hρ
  have hC0 : 0 ≤ C := by simpa using hC θ0 h0
  have hsym : ∀ v w, f'' θ0 v w = f'' θ0 w v :=
    second_derivative_symmetric_of_eventually
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hf) (hf' θ0 h0)
  set g : E → ℝ := fun y => f y - f' θ0 (y - θ0) - 1 / 2 * f'' θ0 (y - θ0) (y - θ0) with hgdef
  set g' : E → E →L[ℝ] ℝ := fun y => f' y - f' θ0 - f'' θ0 (y - θ0) with hg'def
  have hg : ∀ y ∈ ball θ0 ρ, HasFDerivAt g (g' y) y := by
    intro y hy
    have hsub : HasFDerivAt (fun y : E => y - θ0) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const θ0
    have h1 : HasFDerivAt (fun y => f' θ0 (y - θ0)) ((f' θ0).comp (ContinuousLinearMap.id ℝ E))
        y := (f' θ0).hasFDerivAt.comp y hsub
    have h2 := (f'' θ0).hasFDerivAt_of_bilinear hsub hsub
    have h3 := ((hf y hy).sub h1).sub (h2.const_mul (1 / 2))
    refine h3.congr_fderiv ?_
    ext k
    simp [hg'def]
    rw [hsym k y, hsym k θ0]
    ring
  have hlt : ‖θ - θ0‖ < ρ := mem_ball_iff_norm.1 hθ
  have hsubset : closedBall θ0 ‖θ - θ0‖ ⊆ ball θ0 ρ := closedBall_subset_ball hlt
  have hbound : ∀ y ∈ closedBall θ0 ‖θ - θ0‖, ‖g' y‖ ≤ C * ‖θ - θ0‖ := by
    intro y hy
    have h := (convex_ball θ0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
      (f := f') (f' := f'') (φ := f'' θ0) (fun x hx => (hf' x hx).hasFDerivWithinAt) hC h0
      (hsubset hy)
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) hC0)
  have hmv := (convex_closedBall θ0 ‖θ - θ0‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := g) (fun y hy => (hg y (hsubset hy)).hasFDerivWithinAt) hbound
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  have heq : g θ - g θ0 =
      f θ - f θ0 - f' θ0 (θ - θ0) - 1 / 2 * f'' θ0 (θ - θ0) (θ - θ0) := by
    simp only [hgdef, sub_self, map_zero, mul_zero]
    ring
  rw [← heq, ← Real.norm_eq_abs]
  calc ‖g θ - g θ0‖ ≤ C * ‖θ - θ0‖ * ‖θ - θ0‖ := hmv
    _ = C * ‖θ - θ0‖ ^ 2 := by ring

end Taylor

/-! ### Lemma A.2 -/

section LemmaA2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The localized drift as a second-order expansion at one `n`. -/
theorem abs_localize_sub_quad_le {Θ : Set E} {θ0 : E} {ρ C r : ℝ} (hint : ball θ0 ρ ⊆ Θ)
    {M : E → ℝ} {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 ρ, HasFDerivAt M (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 ρ, HasFDerivAt DM (D2M θ) θ)
    (hC : ∀ θ ∈ ball θ0 ρ, ‖D2M θ - D2M θ0‖ ≤ C) (H : E →L[ℝ] E →L[ℝ] ℝ) (hr : 0 < r)
    {s : E} (hs : ‖s‖ < r * ρ) :
    |localize Θ r θ0 M s - (-(1 / 2) * H s s)| ≤
      r * ‖DM θ0‖ * ‖s‖ + (1 / 2 * ‖D2M θ0 + H‖ + C) * ‖s‖ ^ 2 := by
  set t : ℝ := r⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hr
  have hrt : r * t = 1 := mul_inv_cancel₀ hr.ne'
  have hnorm : ‖t • s‖ = t * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hmem : θ0 + t • s ∈ ball θ0 ρ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hnorm]
    calc t * ‖s‖ < t * (r * ρ) := mul_lt_mul_of_pos_left hs ht0
      _ = ρ := by rw [← mul_assoc, mul_comm t r, hrt, one_mul]
  have hT := abs_taylor_two_le hDM hD2M hC hmem
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, smul_apply,
    hnorm] at hT
  have hloc : localize Θ r θ0 M s = r ^ 2 * (M (θ0 + t • s) - M θ0) := by
    unfold localize
    rw [indicator_of_mem (hint hmem)]
  rw [hloc]
  set A := M (θ0 + t • s) - M θ0
  have hsplit : r ^ 2 * A - -(1 / 2) * H s s =
      r ^ 2 * (A - t * DM θ0 s - 1 / 2 * (t * (t * D2M θ0 s s))) + r * DM θ0 s +
        1 / 2 * (D2M θ0 + H) s s := by
    simp only [add_apply]
    have h1 : r ^ 2 * (t * DM θ0 s) = r * DM θ0 s := by
      rw [sq, mul_assoc, ← mul_assoc r t, hrt, one_mul]
    have h2 : r ^ 2 * (t * (t * D2M θ0 s s)) = D2M θ0 s s := by
      rw [sq, show r * r * (t * (t * D2M θ0 s s)) = (r * t) * (r * t) * D2M θ0 s s by ring,
        hrt, one_mul, one_mul]
    linear_combination h1 + 1 / 2 * h2
  rw [hsplit]
  have h1 : |r ^ 2 * (A - t * DM θ0 s - 1 / 2 * (t * (t * D2M θ0 s s)))| ≤ C * ‖s‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc r ^ 2 * |A - t * DM θ0 s - 1 / 2 * (t * (t * D2M θ0 s s))|
        ≤ r ^ 2 * (C * (t * ‖s‖) ^ 2) := mul_le_mul_of_nonneg_left hT (sq_nonneg r)
      _ = C * ((r * t) ^ 2 * ‖s‖ ^ 2) := by ring
      _ = C * ‖s‖ ^ 2 := by rw [hrt]; ring
  have h2 : |r * DM θ0 s| ≤ r * ‖DM θ0‖ * ‖s‖ := by
    rw [abs_mul, abs_of_pos hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans
      ((DM θ0).le_opNorm s)) hr.le
  have h3 : |1 / 2 * (D2M θ0 + H) s s| ≤ 1 / 2 * ‖D2M θ0 + H‖ * ‖s‖ ^ 2 := by
    have hb : |(D2M θ0 + H) s s| ≤ ‖D2M θ0 + H‖ * ‖s‖ * ‖s‖ :=
      (Real.norm_eq_abs _).symm.le.trans ((D2M θ0 + H).le_opNorm₂ s s)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  calc |r ^ 2 * (A - t * DM θ0 s - 1 / 2 * (t * (t * D2M θ0 s s))) + r * DM θ0 s +
        1 / 2 * (D2M θ0 + H) s s|
      ≤ |r ^ 2 * (A - t * DM θ0 s - 1 / 2 * (t * (t * D2M θ0 s s)))| + |r * DM θ0 s| +
        |1 / 2 * (D2M θ0 + H) s s| := abs_add_three _ _ _
    _ ≤ C * ‖s‖ ^ 2 + r * ‖DM θ0‖ * ‖s‖ + 1 / 2 * ‖D2M θ0 + H‖ * ‖s‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Lemma A.2** (online appendix, p. 2), in the asymptotic form used by its proof. Suppose
`θ₀` is interior to `Θ` (`ball θ₀ η ⊆ Θ`), each `Mₙ` has first and second Fréchet derivatives
`DMₙ`, `D²Mₙ` on `ball θ₀ η`, `rₙ → ∞`, `rₙ‖DMₙ(θ₀)‖ → 0`, `‖D²Mₙ(θ₀) + H₀‖ → 0`, and the second
derivatives are asymptotically equicontinuous at `θ₀` (`hosc`). Then
`Qₙ(s) = rₙ²(Mₙ(θ₀ + s/rₙ) − Mₙ(θ₀)) 1{θ₀ + s/rₙ ∈ Θ}` converges to `Q₀(s) = −½ s′H₀s` uniformly
on `{‖s‖ ≤ R}`.

Condition CRA (ii) (p. 2209) implies `hosc` and `hH` with `H₀ = −∂²M₀(θ₀)`
(`exists_eventually_norm_sub_le_of_uniform`, `tendsto_norm_add_neg_of_tendstoUniformly`); the
paper's proof uses exactly these consequences, through the expansion (A.2), here
`abs_taylor_two_le` (with the constant `C̈ₙ` in place of the paper's `½C̈ₙ`). Positive
definiteness of `H₀` and continuity of the derivatives are not needed. -/
theorem eventually_abs_localize_sub_quad_le {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {M : ℕ → E → ℝ} {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 ρ,
      ‖D2M n θ - D2M n θ0‖ ≤ ε)
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hH : Tendsto (fun n => ‖D2M n θ0 + H‖) atTop (𝓝 0))
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : E, ‖s‖ ≤ R →
      |localize Θ (r n) θ0 (M n) s - (-(1 / 2) * H s s)| ≤ ε := by
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set ε1 := ε / (3 * (R' ^ 2 + 1)) with hε1
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨ρ, hρ, hoscρ⟩ := hosc ε1 hε1
  set ρ' := min ρ η
  have hρ' : 0 < ρ' := lt_min hρ hη
  have hRr : Tendsto (fun n => R' / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [hr.eventually_gt_atTop 0, hRr.eventually (gt_mem_nhds hρ'), hoscρ,
    hH.eventually (ge_mem_nhds hε1),
    hD1.eventually (ge_mem_nhds (show 0 < ε / (3 * (R' + 1)) by positivity))]
    with n hrn hRn hon hHn hDn s hs
  have hsR : ‖s‖ ≤ R' := hs.trans (le_max_left _ _)
  have hsρ : ‖s‖ < r n * ρ' := by
    rw [div_lt_iff₀ hrn] at hRn
    linarith
  have hball : ball θ0 ρ' ⊆ ball θ0 η := ball_subset_ball (min_le_right _ _)
  have key := abs_localize_sub_quad_le (hball.trans hint)
    (fun θ hθ => hDM n θ (hball hθ)) (fun θ hθ => hD2M n θ (hball hθ))
    (fun θ hθ => hon θ (ball_subset_ball (min_le_left _ _) hθ)) H hrn hsρ
  refine key.trans ?_
  have hs2 : ‖s‖ ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsR 2
  have hA : r n * ‖DM n θ0‖ * ‖s‖ ≤ ε / 3 := by
    have h0 : 0 ≤ r n * ‖DM n θ0‖ := by positivity
    calc r n * ‖DM n θ0‖ * ‖s‖ ≤ ε / (3 * (R' + 1)) * (R' + 1) :=
          mul_le_mul hDn (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp
  have hB : (1 / 2 * ‖D2M n θ0 + H‖ + ε1) * ‖s‖ ^ 2 ≤ 2 * ε / 3 := by
    calc (1 / 2 * ‖D2M n θ0 + H‖ + ε1) * ‖s‖ ^ 2 ≤ (1 / 2 * ε1 + ε1) * (R' ^ 2 + 1) := by
          gcongr; linarith
      _ = ε / 2 := by simp only [ε1]; field_simp; ring
      _ ≤ 2 * ε / 3 := by linarith
  linarith

/-- Condition CRA (ii) gives the equicontinuity hypothesis of
`eventually_abs_localize_sub_quad_le`: if the second derivatives `D²Mₙ` converge to `D²M₀`
uniformly on `ball θ₀ η` and `D²M₀` is continuous at `θ₀`, they are asymptotically
equicontinuous at `θ₀`. -/
theorem exists_eventually_norm_sub_le_of_uniform {θ0 : E} {η : ℝ} (hη : 0 < η)
    {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hcont : ContinuousAt D2M0 θ0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 ρ, ‖D2M n θ - D2M n θ0‖ ≤ ε := by
  obtain ⟨ρ1, hρ1, hc⟩ := Metric.continuousAt_iff.1 hcont (ε / 3) (by positivity)
  refine ⟨min ρ1 η, lt_min hρ1 hη, ?_⟩
  filter_upwards [hunif (ε / 3) (by positivity)] with n hn θ hθ
  have hθη : θ ∈ ball θ0 η := ball_subset_ball (min_le_right _ _) hθ
  have hθ1 : dist θ θ0 < ρ1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have h1 := hn θ hθη
  have h2 := hn θ0 (mem_ball_self hη)
  have h3 : ‖D2M0 θ - D2M0 θ0‖ < ε / 3 := by rw [← dist_eq_norm]; exact hc hθ1
  have h4 : D2M n θ - D2M n θ0 =
      (D2M n θ - D2M0 θ) + (D2M0 θ - D2M0 θ0) - (D2M n θ0 - D2M0 θ0) := by abel
  rw [h4]
  have h5 := norm_sub_le ((D2M n θ - D2M0 θ) + (D2M0 θ - D2M0 θ0)) (D2M n θ0 - D2M0 θ0)
  have h6 := norm_add_le (D2M n θ - D2M0 θ) (D2M0 θ - D2M0 θ0)
  linarith

/-- Condition CRA (ii) gives `‖D²Mₙ(θ₀) + H₀‖ → 0` for `H₀ = −D²M₀(θ₀)`. -/
theorem tendsto_norm_add_neg_of_tendstoUniformly {θ0 : E} {η : ℝ} (hη : 0 < η)
    {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε) :
    Tendsto (fun n => ‖D2M n θ0 + -D2M0 θ0‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_norm, ← sub_eq_add_neg]
  exact (hn θ0 (mem_ball_self hη)).trans_lt (half_lt_self hε)

end LemmaA2

/-! ### Outer integrals: a constant shift -/

/-- `E*[a (T + b)] ≤ a (E*T + b)` for a probability measure and constants `a, b ∈ [0, ∞]`. -/
private theorem outerLIntegral_mul_add_le {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (T : Ω' → ℝ≥0∞) (a b : ℝ≥0∞) :
    outerLIntegral ν (fun ω => a * (T ω + b)) ≤ a * (outerLIntegral ν T + b) := by
  have hm : Measurable fun ω => measurableCover ν T ω + b :=
    (measurable_measurableCover ν T).add_const b
  rw [outerLIntegral_eq_lintegral_measurableCover (μ := ν) T]
  refine (outerLIntegral_le_lintegral (hm.const_mul a)
    (fun ω => by gcongr; exact le_measurableCover ν T ω)).trans_eq ?_
  rw [lintegral_const_mul _ hm, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]

/-! ### Lemma A.1 -/

section LemmaA1

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **The maximal-inequality step of Lemmas A.1 and A.6** (online appendix, pp. 1 and 6). If
`E* Xₙ ≤ C √(eₙ/n)` (Pollard (1989), Theorem 4.2, for `Xₙ = sup_Θ |M̂ₙ − Mₙ|` and
`eₙ = E[m̄ₙ(z)²]` the second moment of the envelope), `qₙ eₙ ≤ A` (Condition CRA (i)) and
`nqₙ → ∞`, then `Xₙ → 0` in outer probability. -/
theorem tendsto_measure_lt_of_maximal [∀ n, IsFiniteMeasure (μ n)] {X : ∀ n, Ω n → ℝ≥0∞}
    {C A : ℝ} {e q : ℕ → ℝ}
    (hmax : ∀ᶠ n in atTop,
      outerLIntegral (μ n) (X n) ≤ ENNReal.ofReal (C * Real.sqrt (e n / n)))
    (hq : ∀ᶠ n in atTop, 0 < q n) (hmom : ∀ᶠ n in atTop, q n * e n ≤ A)
    (hnq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ENNReal.ofReal ε < X n ω}) atTop (𝓝 0) := by
  set A' := max A 0
  set C' := max C 0
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C' * Real.sqrt (A' / ((n : ℝ) * q n))) /
      ENNReal.ofReal ε) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => A' / ((n : ℝ) * q n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnq
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul C'
    rw [Real.sqrt_zero, mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    simpa using ENNReal.Tendsto.div_const h3 (Or.inr (ENNReal.ofReal_pos.2 hε).ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmax, hq, hmom, eventually_gt_atTop 0] with n hn hqn hmn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine (measure_lt_le_outerLIntegral_div (μ n) (X n) (ENNReal.ofReal_pos.2 hε).ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right (hn.trans
      (ENNReal.ofReal_le_ofReal ?_)) _)
  have he : e n / n ≤ A' / (n * q n) := by
    rw [div_le_div_iff₀ hn0' (by positivity)]
    have : q n * e n ≤ A' := hmn.trans (le_max_left _ _)
    nlinarith
  calc C * Real.sqrt (e n / n) ≤ C' * Real.sqrt (e n / n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ C' * Real.sqrt (A' / (n * q n)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (le_max_right _ _)

/-- **Lemma A.1** (online appendix, p. 1): consistency of `θ̂ₙ`. If
`sup_Θ |M̂ₙ − Mₙ| → 0` in outer probability (`hstoch`; from Pollard's maximal inequality and
Condition CRA (i), `tendsto_measure_lt_of_maximal`), `sup_Θ |Mₙ − M₀| → 0` (Condition CRA (i)),
`M₀` has a well-separated maximum at `θ₀ ∈ Θ` (Condition CRA (i):
`sup_{Θ ∖ Θ₀^δ} M₀ < M₀(θ₀)` for every `δ > 0`) and `M̂ₙ(θ̂ₙ) ≥ sup_Θ M̂ₙ − o_P(1)`, then
`θ̂ₙ → θ₀` in outer probability. `Θ` is any subset of a pseudometric space.

Non-vacuity: `tendsto_measure_dist_of_uniform_sub_example`. -/
theorem tendsto_measure_dist_of_uniform_sub {E : Type*} [PseudoMetricSpace E] {Θ : Set E}
    {Mhat : ∀ n, Ω n → E → ℝ} {Mn : ℕ → E → ℝ} {M0 : E → ℝ}
    (hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ, ε < |Mhat n ω θ - Mn n θ|}) atTop (𝓝 0))
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |Mn n θ - M0 θ| ≤ ε)
    {θ0 : E} (hθ0 : θ0 ∈ Θ)
    (hsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {θhat : ∀ n, Ω n → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mhat n ω (θhat n ω) + ε < Mhat n ω θ}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {ω | δ < dist (θhat n ω) θ0}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hsepc⟩ := hsep δ hδ
  have hsum := (hnear (c / 4) (by positivity)).add (hstoch (c / 8) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hdet (c / 8) (by positivity)] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon hω
  have h1 := hsepc _ (hθhatΘ n ω) hω.le
  have h2 := hcon.1 θ0 hθ0
  have h3 := abs_le.1 (hcon.2 _ (hθhatΘ n ω))
  have h4 := abs_le.1 (hcon.2 θ0 hθ0)
  have h5 := abs_le.1 (hn _ (hθhatΘ n ω))
  have h6 := abs_le.1 (hn θ0 hθ0)
  linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

end LemmaA1

/-! ### Lemma A.3 -/

section LemmaA3

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x²(√(1/x) + √x/x) = 2x√x` for `x > 0`. -/
private theorem sq_mul_sqrt_inv_add {x : ℝ} (hx : 0 < x) :
    x ^ 2 * (Real.sqrt (1 / x) + Real.sqrt x * (1 / x)) = 2 * (x * Real.sqrt x) := by
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hxu : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  rw [one_div, Real.sqrt_inv]
  set u := Real.sqrt x
  rw [hxu]
  field_simp
  ring

/-- `√(x/y³) = √x/(y√y)` for `y > 0`. -/
private theorem sqrt_div_cube {x y : ℝ} (hy : 0 < y) :
    Real.sqrt (x / y ^ 3) = Real.sqrt x / (y * Real.sqrt y) := by
  rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ y ^ 3),
    show y ^ 3 = y ^ 2 * y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]

/-- **Lemma A.3** (online appendix, p. 3): `rₙ(θ̂ₙ − θ₀) = O_P(1)`, from consistency and near
maximization at rate `rₙ⁻²`, under the parts of Condition CRA (ii)–(iii) that its proof uses.

* Condition CRA (ii) enters through first and second Fréchet derivatives `DMₙ`, `D²Mₙ` of the
  deterministic criteria `Mₙ` on `ball θ₀ η`, `rₙ‖DMₙ(θ₀)‖ → 0`, `‖D²Mₙ(θ₀) + H₀‖ → 0`,
  asymptotic equicontinuity of `D²Mₙ` at `θ₀` (`exists_eventually_norm_sub_le_of_uniform`),
  and positive definiteness of `H₀` in the coercive form `H₀(h, h) ≥ 2κ‖h‖²`, `κ > 0` (in
  `ℝᵈ` equivalent to positive definiteness, with `2κ = λ_min(H₀)`).
* Condition CRA (iii) enters through the modulus bound of its proof: Pollard (1989),
  Theorem 4.2, applied to the uniformly manageable class `𝒟ₙ^δ` gives
  `E* sup_{‖θ − θ₀‖ < δ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| ≤ C √(E[d̄ₙ^δ(z)²]/n)`; this is
  `hmax`, with `eₙ(δ) = E[d̄ₙ^δ(z)²]`. Condition CRA (iii) is `qₙ eₙ(δ) ≤ A δ` (`hmom`), and
  `nqₙ = rₙ³` (`hrq`). One `η` serves both radii: take `η` the smaller of the radii of
  Condition CRA (ii) and (iii).
* `hnear` only asks `(rₙ²(M̂ₙ(θ₀) − M̂ₙ(θ̂ₙ)))⁺ = O*_P(1)`, weaker than the paper's
  `M̂ₙ(θ̂ₙ) ≥ sup_Θ M̂ₙ − o_P(rₙ⁻²)` (`boundedOuterProb_of_near`); a harmless generalization.

The proof is the general rate theorem `MEstimators.boundedOuterProb_rate_mul_dist_general`
(van der Vaart and Wellner (2023), Theorem 3.2.5, p. 397) with normalizer `sₙ = 2rₙ^{3/2}`,
`φₙ(δ) = √δ + rₙ^{1/2}δ`, centring `M̄ₙ(θ) = Mₙ(θ) − ‖DMₙ(θ₀)‖‖θ − θ₀‖`, whose drift is at most
`−(κ/2)‖θ − θ₀‖²` near `θ₀` by the expansion (A.2) (`abs_taylor_two_le`); the linear term,
which the paper absorbs into its constants `c_{n,K}(δ)`, is moved into the modulus.

Non-vacuity: `boundedOuterProb_rate_of_expansion_example`, where the rate is attained
(`rₙ|θ̂ₙ − θ₀| = 1`). -/
theorem boundedOuterProb_rate_of_expansion [∀ n, IsProbabilityMeasure (μ n)] {θ0 : E} {η : ℝ}
    (hη : 0 < η) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {M : ℕ → E → ℝ} {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 ρ,
      ‖D2M n θ - D2M n θ0‖ ≤ ε)
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hH : Tendsto (fun n => ‖D2M n θ0 + H‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {Mhat : ∀ n, Ω n → E → ℝ} {C A : ℝ} {q : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => MEstimators.locSup (fun θ => Mhat n ω θ - M n θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {θhat : ∀ n, Ω n → E}
    (hnear : MEstimators.BoundedOuterProb μ fun n ω =>
      max 0 (r n ^ 2 * (Mhat n ω θ0 - Mhat n ω (θhat n ω))))
    (hcons : MEstimators.TendstoZeroOuterProb μ fun n ω => ‖θhat n ω - θ0‖) :
    MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θhat n ω - θ0‖ := by
  obtain ⟨ρ, hρ, hoscρ⟩ := hosc (κ / 4) (by positivity)
  set ρ' := min ρ η with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ hη
  have hρη : ρ' ≤ η := min_le_right _ _
  set Cd : ℕ → ℝ := fun n => ‖DM n θ0‖
  set B : ℝ := max C 0 * Real.sqrt (max A 0)
  have hB : 0 ≤ B := by positivity
  have hrpos := hr.eventually_gt_atTop 0
  refine MEstimators.boundedOuterProb_rate_mul_dist_general μ Mhat
    (fun n _ θ => M n θ - Cd n * ‖θ - θ0‖) (fun _ _ θ => ‖θ - θ0‖) (fun _ => θ0)
    (Eventually.of_forall fun _ _ _ => norm_nonneg _) θhat r
    (fun n => 2 * (r n * Real.sqrt (r n))) (fun n δ => Real.sqrt δ + Real.sqrt (r n) * δ)
    (α := 1) (c := κ / 2) (C := 2 * B + 2) (η0 := ENNReal.ofReal ρ') (by norm_num)
    (by positivity) (by positivity) hrpos
    (hrpos.mono fun n hn => by have := Real.sqrt_pos.2 hn; positivity) ?_ ?_ ?_ ?_ hnear ?_
  · -- the drift
    filter_upwards [hoscρ, hH.eventually (ge_mem_nhds (show 0 < κ / 2 by positivity))]
      with n hon hHn ω θ hθ
    have hθρ : ‖θ - θ0‖ < ρ' := (ENNReal.ofReal_lt_ofReal_iff hρ').1 hθ
    have hball : ball θ0 ρ' ⊆ ball θ0 η := ball_subset_ball hρη
    have hT := abs_taylor_two_le (fun θ hθ => hDM n θ (hball hθ))
      (fun θ hθ => hD2M n θ (hball hθ))
      (fun θ hθ => hon θ (ball_subset_ball (min_le_left _ _) hθ))
      (mem_ball_iff_norm.2 hθρ)
    set h := θ - θ0
    have h1 : DM n θ0 h ≤ Cd n * ‖h‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((DM n θ0).le_opNorm h))
    have h2 : (D2M n θ0 + H) h h ≤ κ / 2 * ‖h‖ ^ 2 := by
      have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        ((D2M n θ0 + H).le_opNorm₂ h h))
      calc (D2M n θ0 + H) h h ≤ ‖D2M n θ0 + H‖ * ‖h‖ * ‖h‖ := this
        _ = ‖D2M n θ0 + H‖ * ‖h‖ ^ 2 := by ring
        _ ≤ κ / 2 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hHn (sq_nonneg _)
    have h3 := hcoer h
    have h4 : (D2M n θ0 + H) h h = D2M n θ0 h h + H h h := by
      simp only [add_apply]
    have h5 := (abs_le.1 hT).2
    simp only [sub_self, norm_zero, mul_zero, sub_zero]
    nlinarith
  · -- the modulus
    filter_upwards [hmax, hmom, hrq, hq, hrpos, hD1.eventually (ge_mem_nhds one_pos),
      eventually_gt_atTop 0] with n hmn hmomn hrqn hqn hrn hD1n hn0 δ hδr hδρ
    have hδ : 0 < δ := lt_trans (one_div_pos.2 hrn) hδr
    have hδη : δ < η := ((ENNReal.ofReal_lt_ofReal_iff hρ').1 hδρ).trans_le hρη
    have hsr : 0 < Real.sqrt (r n) := Real.sqrt_pos.2 hrn
    -- pointwise: the linear term enters the modulus additively
    have hpt : ∀ ω, MEstimators.locSup (fun θ => Mhat n ω θ - (M n θ - Cd n * ‖θ - θ0‖))
        (fun θ => ‖θ - θ0‖) θ0 δ ≤
        MEstimators.locSup (fun θ => Mhat n ω θ - M n θ) (fun θ => ‖θ - θ0‖) θ0 δ +
          ENNReal.ofReal (Cd n * δ) := by
      intro ω
      refine iSup₂_le fun θ hθ => ?_
      have hle : |Mhat n ω θ - (M n θ - Cd n * ‖θ - θ0‖) -
          (Mhat n ω θ0 - (M n θ0 - Cd n * ‖θ0 - θ0‖))| ≤
          |Mhat n ω θ - M n θ - (Mhat n ω θ0 - M n θ0)| + Cd n * δ := by
        rw [sub_self, norm_zero, mul_zero, sub_zero]
        have hCd : 0 ≤ Cd n := norm_nonneg _
        have : Cd n * ‖θ - θ0‖ ≤ Cd n * δ := mul_le_mul_of_nonneg_left hθ.le hCd
        calc _ = |(Mhat n ω θ - M n θ - (Mhat n ω θ0 - M n θ0)) + Cd n * ‖θ - θ0‖| := by
              congr 1; ring
          _ ≤ |Mhat n ω θ - M n θ - (Mhat n ω θ0 - M n θ0)| + |Cd n * ‖θ - θ0‖| :=
              abs_add_le _ _
          _ ≤ _ := by
              rw [abs_of_nonneg (mul_nonneg hCd (norm_nonneg _))]
              linarith
      calc ENNReal.ofReal |Mhat n ω θ - (M n θ - Cd n * ‖θ - θ0‖) -
            (Mhat n ω θ0 - (M n θ0 - Cd n * ‖θ0 - θ0‖))|
          ≤ ENNReal.ofReal (|Mhat n ω θ - M n θ - (Mhat n ω θ0 - M n θ0)| + Cd n * δ) :=
            ENNReal.ofReal_le_ofReal hle
        _ ≤ ENNReal.ofReal |Mhat n ω θ - M n θ - (Mhat n ω θ0 - M n θ0)| +
            ENNReal.ofReal (Cd n * δ) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add (MEstimators.ofReal_le_locSup (W := fun θ =>
            Mhat n ω θ - M n θ) (d := fun θ => ‖θ - θ0‖) (θ0 := θ0) hθ) le_rfl
    -- the maximal inequality in rate form
    have hmaxδ : C * Real.sqrt (e n δ / n) ≤ B * Real.sqrt δ / (r n * Real.sqrt (r n)) := by
      have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have he : e n δ / n ≤ max A 0 * δ / r n ^ 3 := by
        rw [← hrqn, div_le_div_iff₀ hn0' (by positivity)]
        have := (hmomn δ hδ hδη).trans (mul_le_mul_of_nonneg_right (le_max_left A 0) hδ.le)
        nlinarith
      calc C * Real.sqrt (e n δ / n) ≤ max C 0 * Real.sqrt (max A 0 * δ / r n ^ 3) :=
            mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
              (le_max_right _ _)
        _ = B * Real.sqrt δ / (r n * Real.sqrt (r n)) := by
            rw [sqrt_div_cube hrn, Real.sqrt_mul (le_max_right A 0)]
            ring
    calc outerLIntegral (μ n) (fun ω => ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
          MEstimators.locSup (fun θ => Mhat n ω θ - (M n θ - Cd n * ‖θ - θ0‖))
            (fun θ => ‖θ - θ0‖) θ0 δ)
        ≤ outerLIntegral (μ n) (fun ω => ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
          (MEstimators.locSup (fun θ => Mhat n ω θ - M n θ) (fun θ => ‖θ - θ0‖) θ0 δ +
            ENNReal.ofReal (Cd n * δ))) :=
          outerLIntegral_mono fun ω => by gcongr; exact hpt ω
      _ ≤ ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
          (ENNReal.ofReal (B * Real.sqrt δ / (r n * Real.sqrt (r n))) +
            ENNReal.ofReal (Cd n * δ)) :=
          (outerLIntegral_mul_add_le _ _ _ _).trans (by
            gcongr
            exact (hmn δ hδ hδη).trans (ENNReal.ofReal_le_ofReal hmaxδ))
      _ = ENNReal.ofReal (2 * (r n * Real.sqrt (r n)) *
          (B * Real.sqrt δ / (r n * Real.sqrt (r n)) + Cd n * δ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * B + 2) * (Real.sqrt δ + Real.sqrt (r n) * δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrs : r n * Real.sqrt (r n) ≠ 0 := by positivity
          have hlin : r n * Cd n ≤ 1 := hD1n
          have hsδ : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
          have hexp : 2 * (r n * Real.sqrt (r n)) *
              (B * Real.sqrt δ / (r n * Real.sqrt (r n)) + Cd n * δ) =
              2 * B * Real.sqrt δ + 2 * Real.sqrt (r n) * (r n * Cd n) * δ := by
            field_simp
          rw [hexp]
          have : Real.sqrt (r n) * (r n * Cd n) * δ ≤ Real.sqrt (r n) * δ := by
            have := mul_le_mul_of_nonneg_left hlin hsr.le
            nlinarith
          nlinarith [mul_nonneg hB (mul_nonneg hsr.le hδ.le)]
  · -- the scaling bound
    filter_upwards [hrpos] with n hrn t ht
    rw [Real.rpow_one]
    have hst : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    rw [Real.sqrt_mul (by linarith)]
    have h1r : 0 ≤ Real.sqrt (1 / r n) := Real.sqrt_nonneg _
    nlinarith [Real.sqrt_nonneg (r n)]
  · -- the rate condition
    filter_upwards [hrpos] with n hrn
    rw [sq_mul_sqrt_inv_add hrn]
  · -- consistency
    intro e he
    refine (MEstimators.eventually_le_ofReal_of_tendsto (hcons (ρ' / 8) (by positivity))
      he).mono fun n hn => le_trans (measure_mono ?_) hn
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hω
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith

end LemmaA3

/-! ### Display (9) from Condition CRA and Lemmas A.4–A.5 -/

section Display9

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Near maximization at rate `rₙ⁻²` gives `Mₙ(θ̂ₙ) ≥ Mₙ(θ₀) − O_P(rₙ⁻²)` in the form of the rate
theorem, `(rₙ²(Mₙ(θ₀) − Mₙ(θ̂ₙ)))⁺ = O*_P(1)`, when `θ₀ ∈ Θ`. -/
theorem boundedOuterProb_of_near [∀ n, IsFiniteMeasure (μ n)] {Θ : Set E} {θ0 : E}
    (hθ0 : θ0 ∈ Θ) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {Mhat : ∀ n, Ω n → E → ℝ}
    {θhat : ∀ n, Ω n → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mhat n ω (θhat n ω) + ε / r n ^ 2 < Mhat n ω θ}) atTop (𝓝 0)) :
    MEstimators.BoundedOuterProb μ fun n ω =>
      max 0 (r n ^ 2 * (Mhat n ω θ0 - Mhat n ω (θhat n ω))) := by
  intro ε hε
  refine ⟨1, ((MEstimators.eventually_le_ofReal_of_tendsto (hnear 1 one_pos) hε).and hr).mono
    fun n hn => le_trans (measure_mono fun ω hω => ?_) hn.1⟩
  simp only [mem_ofPred_eq] at hω ⊢
  have h1 : 1 < r n ^ 2 * (Mhat n ω θ0 - Mhat n ω (θhat n ω)) := by
    rw [abs_of_nonneg (le_max_left _ _)] at hω
    rcases max_cases 0 (r n ^ 2 * (Mhat n ω θ0 - Mhat n ω (θhat n ω))) with h | h
    · rw [h.1] at hω; linarith
    · rw [h.1] at hω; exact hω
  refine ⟨θ0, hθ0, ?_⟩
  have hr2 : 0 < r n ^ 2 := by have := hn.2; positivity
  have : 1 / r n ^ 2 < Mhat n ω θ0 - Mhat n ω (θhat n ω) := by
    rw [div_lt_iff₀ hr2]; linarith
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Near maximization at rate `rₙ⁻²` with `rₙ → ∞` gives near maximization at rate `o_P(1)`. -/
theorem tendsto_near_of_near_rate {Θ : Set E} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Mhat : ∀ n, Ω n → E → ℝ} {θhat : ∀ n, Ω n → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mhat n ω (θhat n ω) + ε / r n ^ 2 < Mhat n ω θ}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ, Mhat n ω (θhat n ω) + ε < Mhat n ω θ}) atTop (𝓝 0) := by
  have hr2 : Tendsto (fun n => 1 / r n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear 1 one_pos)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hr2.eventually (ge_mem_nhds hε)] with n hn
  refine measure_mono fun ω ⟨θ, hθ, hlt⟩ => ⟨θ, hθ, by linarith⟩

/-- **Theorem 1, display (9)** (p. 2210) **from Condition CRA**, with Lemmas A.1–A.3 proved
and Lemmas A.4–A.5 as the hypothesis `hconv`:
`rₙ(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`, `H₀ = −D²M₀(θ₀)`.

The data are `(Ωₙ, μₙ)`, `M̂ₙ` the sample criterion, `Mₙ` its deterministic counterpart.
Hypotheses, by source:
* Condition CRA (i): `hdet` (`sup_Θ |Mₙ − M₀| → 0`), `hsep` (well-separated maximum of `M₀` at
  `θ₀`), and, through Pollard (1989), Theorem 4.2, for the uniformly manageable class `𝓜ₙ`
  with envelope `m̄ₙ`: `hmax0` (`E* sup_Θ |M̂ₙ − Mₙ| ≤ K₀ √(E[m̄ₙ(z)²]/n)`, with
  `e0 n = E[m̄ₙ(z)²]`) and `hmom0` (`qₙ E[m̄ₙ(z)²] = O(1)`).
* Condition CRA (ii): `ball θ₀ η ⊆ Θ`; derivatives `DMₙ`, `D²Mₙ` of `Mₙ` on `ball θ₀ η`;
  `hD2unif` (`sup_{ball} ‖D²Mₙ − D²M₀‖ → 0`), `hD2cont` (continuity of `D²M₀` at `θ₀`), `hD1`
  (`rₙ‖DMₙ(θ₀)‖ → 0`), `hcoer` (positive definiteness of `H₀`, coercive form).
* Condition CRA (iii), through Pollard (1989), Theorem 4.2, for the classes `𝒟ₙ^δ`: `hmax`
  and `hmom` as in `boundedOuterProb_rate_of_expansion`; `nqₙ = rₙ³` (`hrq`).
* Lemmas A.4–A.5 (Conditions CRA (iii)–(v)), not derived in this theorem: `hconv`, convergence
  of `Ĝₙ = rₙ²((M̂ₙ − Mₙ)(θ₀ + s/rₙ) − (M̂ₙ − Mₙ)(θ₀))1{·}` in `ℓ^∞(K)` for every compact `K`.
  For i.i.d. data they are derived from Condition CRA (iii)–(v) in `weakConv_localize_of_CRA`,
  which gives `weakConv_estimator_argmax_of_CRA_iid`.
* Theorem 1: `hnear`, `M̂ₙ(θ̂ₙ) ≥ sup_Θ M̂ₙ − o_P(rₙ⁻²)`.
* The argmax theorem (`hpath`, `hltight`, "easily verified", p. 2216).

Proof: Lemma A.1 (`tendsto_measure_dist_of_uniform_sub`, with
`tendsto_measure_lt_of_maximal`), Lemma A.3 (`boundedOuterProb_rate_of_expansion`), Lemma A.2
(`eventually_abs_localize_sub_quad_le`) and Theorem 3.2.10 of van der Vaart and Wellner (2023)
in the form `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`. The space is proper (the paper:
`ℝᵈ`).

One `η` serves as the radius of Condition CRA (ii) and of Condition CRA (iii): take `η` the
smaller of the two.

Non-vacuity: no example is given here. Lemmas A.1–A.3 have examples
(`tendsto_measure_dist_of_uniform_sub_example`, `boundedOuterProb_rate_of_expansion_example`);
an instance with a nondegenerate limit needs `hconv`, i.e. Lemmas A.4–A.5 for a concrete
model; Lemma A.4 has a nondegenerate example (`weakConv_coordVec_localize_of_CRA_example`), Lemma
A.5 does not. -/
theorem weakConv_estimator_argmax_of_CRA [∀ n, IsProbabilityMeasure (μ n)] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {M : ℕ → E → ℝ} {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |M n θ - M0 θ| ≤ ε)
    (hsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {Mhat : ∀ n, Ω n → E → ℝ} {K0 A0 C A : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ n)
      (fun ω => ⨆ θ ∈ Θ, ENNReal.ofReal |Mhat n ω θ - M n θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => MEstimators.locSup (fun θ => Mhat n ω θ - M n θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (s : K),
      GK K n ω s = localize Θ (r n) θ0 (Mhat n ω - M n) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (G0K K)))
    {θhat : ∀ n, Ω n → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mhat n ω (θhat n ω) + ε / r n ^ 2 < Mhat n ω θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2M0 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2M0 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2M0 θ0) (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun n ω => r n • (θhat n ω - θ0)) atTop (P.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hrpos := hr.eventually_gt_atTop 0
  have hosc := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
  have hH := tendsto_norm_add_neg_of_tendstoUniformly hη hD2unif
  have hnq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop := by
    refine (tendsto_pow_atTop (three_ne_zero)).comp hr |>.congr' ?_
    filter_upwards [hrq] with n hn
    exact hn.symm
  -- Lemma A.1
  have hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ, ε < |Mhat n ω θ - M n θ|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_lt_of_maximal hmax0 hq hmom0 hnq hε) (fun _ => zero_le)
      fun n => measure_mono fun ω ⟨θ, hθ, hlt⟩ => ?_
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2 hlt |>.trans_le
      (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) => ENNReal.ofReal |Mhat n ω θ - M n θ|) θ hθ)
  have hcons : MEstimators.TendstoZeroOuterProb μ fun n ω => ‖θhat n ω - θ0‖ := by
    intro ε hε
    simpa only [abs_norm, dist_eq_norm] using tendsto_measure_dist_of_uniform_sub hstoch hdet
      hθ0 hsep hθhatΘ (tendsto_near_of_near_rate hr hnear) hε
  -- Lemma A.3
  have hrate := boundedOuterProb_rate_of_expansion hη hr hDM hD2M hosc hH hκ hcoer hD1 hrq hq
    hmax hmom (boundedOuterProb_of_near hθ0 hrpos hnear) hcons
  -- the argmax theorem with Lemma A.2
  refine ArgmaxLimits.weakConv_localCrit_argmax_add_drift (θc := fun _ => θ0)
    (Eventually.of_forall fun _ => hθ0) (hrpos.mono fun n hn => hn.ne')
    (hrpos.mono fun n hn => by positivity) (M := Mhat) (Mbar := M) hGK hG0K hG0Km hconv
    (fun K hK => bddAbove_quad_of_isCompact hK (abs_quad_le _)) (fun K hK ε hε => ?_)
    (Eventually.of_forall hθhatΘ) hnear
    (ArgmaxLimits.tight_smul_sub_of_boundedOuterProb (hrpos.mono fun n hn => hn.le) hrate)
    hslm hpath hltight
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [eventually_abs_localize_sub_quad_le hη hint hr hDM hD2M hosc hH hD1 R hε]
    with n hn s hs
  exact hn s (hR s hs)

end Display9

/-! ### Lemma A.6 -/

section LemmaA6

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma A.6** (online appendix, p. 6): consistency of the reshaped bootstrap estimator,
`θ̃*ₙ − θ̂ₙ → 0` in outer probability. Here `(Ωₙ, μₙ)` carries data and bootstrap draw jointly,
`M̂*ₙ`, `M̂ₙ` are the bootstrap and sample criteria and
`M̃*ₙ = M̂*ₙ − M̂ₙ − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (`reshape`). If `sup_Θ |M̂*ₙ − M̂ₙ| → 0` in outer
probability (`hstoch`; the paper obtains it
from Pollard (1989), Theorem 4.2, and Condition CRA (i), as in `tendsto_measure_lt_of_maximal`),
`H̃ₙ → H` in outer probability with `H(h, h) ≥ 2κ‖h‖²` (`κ > 0`; the paper: `H` symmetric
positive definite; symmetry is not used), `θ̂ₙ ∈ Θ` and `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(1)`, then
`θ̃*ₙ − θ̂ₙ → 0` in outer probability.

Non-vacuity: `tendsto_measure_norm_reshape_sub_example`. -/
theorem tendsto_measure_norm_reshape_sub {Θ : Set E} {Mstar Mhat : ∀ n, Ω n → E → ℝ}
    (hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ, ε < |Mstar n ω θ - Mhat n ω θ|}) atTop (𝓝 0))
    {Ht : ∀ n, Ω n → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖Ht n ω - H‖}) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {θhat θt : ∀ n, Ω n → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ) (hθtΘ : ∀ n ω, θt n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω) + ε <
        reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) θ}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {ω | δ < ‖θt n ω - θhat n ω‖}) atTop (𝓝 0) := by
  set c := κ * δ ^ 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hsum := ((hnear (c / 4) (by positivity)).add (hstoch (c / 8) (by positivity))).add
    (hH κ hκ)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon hω
  set h := θt n ω - θhat n ω
  have h1 := hcon.1.1 (θhat n ω) (hθhatΘ n ω)
  have h3 := abs_le.1 (hcon.1.2 _ (hθtΘ n ω))
  have h4 := abs_le.1 (hcon.1.2 _ (hθhatΘ n ω))
  have hq : κ * ‖h‖ ^ 2 ≤ Ht n ω h h := by
    have hb := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((Ht n ω - H).le_opNorm₂ h h))
    have : Ht n ω h h = H h h - (H - Ht n ω) h h := by
      simp only [sub_apply]; ring
    have hb' : |(H - Ht n ω) h h| ≤ ‖Ht n ω - H‖ * ‖h‖ * ‖h‖ := by
      rw [← norm_neg (Ht n ω - H), neg_sub]
      exact (Real.norm_eq_abs _).symm.le.trans ((H - Ht n ω).le_opNorm₂ h h)
    have := hcoer h
    nlinarith [abs_le.1 hb', hcon.2, norm_nonneg h, sq_nonneg ‖h‖]
  have hδh : δ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ hδ.le hω.le 2
  simp only [reshape, quadDrift, sub_self, map_zero, mul_zero, add_zero] at h1
  nlinarith [h3.1, h3.2, h4.1, h4.2]

end LemmaA6

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of Lemma A.2** (`eventually_abs_localize_sub_quad_le`) with a genuinely
`n`-dependent criterion: on `E = ℝ`, `Θ = ℝ`, `θ₀ = 0`, `rₙ = n + 1`,
`Mₙ(θ) = −θ²/2 + θ/(n+1)²` (so `DMₙ(0) = 1/(n+1)² ≠ 0` and `rₙ DMₙ(0) → 0`), `H₀ = 1`: all
hypotheses hold, and the localized drift `rₙ²(Mₙ(s/rₙ) − Mₙ(0)) = −s²/2 + s/(n+1)` converges to
`−s²/2` uniformly on compacta. -/
theorem eventually_abs_localize_sub_quad_le_example (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, ‖s‖ ≤ R →
      |localize univ ((n : ℝ) + 1) 0 (fun θ => -(1 / 2) * θ ^ 2 + θ / ((n : ℝ) + 1) ^ 2) s -
        (-(1 / 2) * (s * s))| ≤ ε := by
  have hmul : ∀ a : ℝ, ‖ContinuousLinearMap.mul ℝ ℝ a‖ = ‖a‖ :=
    ContinuousLinearMap.opNorm_mul_apply ℝ ℝ
  have key := eventually_abs_localize_sub_quad_le (E := ℝ) (Θ := univ) (θ0 := 0) one_pos
    (subset_univ _) (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (M := fun n θ => -(1 / 2) * θ ^ 2 + θ / ((n : ℝ) + 1) ^ 2)
    (DM := fun n θ => ContinuousLinearMap.mul ℝ ℝ (-θ + 1 / ((n : ℝ) + 1) ^ 2))
    (D2M := fun _ _ => -ContinuousLinearMap.mul ℝ ℝ) ?_ ?_ ?_
    (H := ContinuousLinearMap.mul ℝ ℝ) ?_ ?_ R hε
  · simpa using key
  · intro n θ _
    have hd : HasDerivAt (fun θ : ℝ => -(1 / 2) * θ ^ 2 + θ / ((n : ℝ) + 1) ^ 2)
        (-θ + 1 / ((n : ℝ) + 1) ^ 2) θ := by
      have := ((hasDerivAt_pow 2 θ).const_mul (-(1 / 2))).add
        ((hasDerivAt_id' θ).div_const (((n : ℝ) + 1) ^ 2))
      exact this.congr_deriv (by norm_num; ring)
    convert hd.hasFDerivAt using 1
    ext
    simp
  · intro n θ _
    have := (ContinuousLinearMap.mul ℝ ℝ).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).neg.add_const (1 / ((n : ℝ) + 1) ^ 2))
    have heq : (ContinuousLinearMap.mul ℝ ℝ).comp (-ContinuousLinearMap.id ℝ ℝ) =
        -ContinuousLinearMap.mul ℝ ℝ := by
      ext
      simp
    exact this.congr_fderiv heq
  · intro ε hε
    exact ⟨1, one_pos, Eventually.of_forall fun n θ _ => by simp; positivity⟩
  · simp
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    rw [hmul, neg_zero, zero_add, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp

end Example

/-! ### Non-vacuity of Lemmas A.1, A.3 and A.6 -/

section Examples

private theorem tendsto_dirac_of_eventually_empty {A : ℕ → Set Unit}
    (h : ∀ᶠ n in atTop, A n = ∅) :
    Tendsto (fun n => (Measure.dirac ()) (A n)) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (h.mono fun n hn => by
    show 0 = Measure.dirac () (A n)
    rw [hn, measure_empty])

private theorem one_div_succ_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- **Non-vacuity of Lemma A.1** (`tendsto_measure_dist_of_uniform_sub`): on `E = ℝ`,
`Θ = ℝ`, `θ₀ = 0`, `M₀(θ) = −θ²`, `Mₙ(θ) = M̂ₙ(θ) = −θ² + 1/(n+1)` (deterministic data) and the
near maximizer `θ̂ₙ = 1/(n+1)` (not an exact maximizer), all hypotheses hold. -/
theorem tendsto_measure_dist_of_uniform_sub_example {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.dirac ()) {_ω : Unit | δ < dist (1 / ((n : ℝ) + 1)) 0})
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_measure_dist_of_uniform_sub (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (E := ℝ) (Θ := univ)
    (Mhat := fun n _ θ => -θ ^ 2 + 1 / ((n : ℝ) + 1))
    (Mn := fun n θ => -θ ^ 2 + 1 / ((n : ℝ) + 1)) (M0 := fun θ => -θ ^ 2) ?_ ?_ (mem_univ 0)
    ?_ (θhat := fun n _ => 1 / ((n : ℝ) + 1)) (fun _ _ => mem_univ _) ?_ hδ
  · intro ε hε
    refine tendsto_dirac_of_eventually_empty (Eventually.of_forall fun n => ?_)
    ext ω
    simp [not_lt.2 hε.le]
  · intro ε hε
    filter_upwards [hinv.eventually (ge_mem_nhds hε)] with n hn θ _
    rw [show -θ ^ 2 + 1 / ((n : ℝ) + 1) - -θ ^ 2 = 1 / ((n : ℝ) + 1) by ring,
      abs_of_pos (by positivity)]
    exact hn
  · intro δ hδ
    refine ⟨δ ^ 2, by positivity, fun θ _ h => ?_⟩
    rw [Real.dist_eq, sub_zero] at h
    have h2 : δ ^ 2 ≤ |θ| ^ 2 := pow_le_pow_left₀ hδ.le h 2
    rw [sq_abs] at h2
    nlinarith
  · intro ε hε
    have hsq : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using hinv.pow 2
    refine tendsto_dirac_of_eventually_empty ((hsq.eventually (ge_mem_nhds hε)).mono
      fun n hn => ?_)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro θ _
    nlinarith [sq_nonneg θ]

/-- **Non-vacuity of Lemma A.3** (`boundedOuterProb_rate_of_expansion`), with the rate
attained: on `E = ℝ`, `θ₀ = 0`, `η = 1`, `rₙ = n + 1`, `Mₙ(θ) = −θ²/2` (`H₀ = 1`, `κ = 1/2`),
the criterion `M̂ₙ(θ) = −θ²/2 + (n+1)^{−3/2} √|θ|`, whose modulus is exactly of the cube-root
order (`hmax` with `C = 1`, `eₙ(δ) = δn/(n+1)³`, `qₙ = (n+1)³/n`, `A = 1`), and
`θ̂ₙ = 1/(n+1)`. The conclusion is about `rₙ|θ̂ₙ − θ₀| = 1`. -/
theorem boundedOuterProb_rate_of_expansion_example :
    MEstimators.BoundedOuterProb (fun _ : ℕ => Measure.dirac ())
      fun n (_ : Unit) => ((n : ℝ) + 1) * ‖1 / ((n : ℝ) + 1) - 0‖ := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  set a : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) with ha
  have hgap : ∀ n : ℕ, a n * Real.sqrt |1 / ((n : ℝ) + 1)| = (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hx : (0 : ℝ) < n + 1 := by positivity
    rw [abs_of_pos (by positivity), ha, one_div (((n : ℝ) + 1)), Real.sqrt_inv]
    set u := Real.sqrt ((n : ℝ) + 1) with hu
    have hu0 : 0 < u := Real.sqrt_pos.2 hx
    have hxu : (n : ℝ) + 1 = u ^ 2 := (Real.sq_sqrt hx.le).symm
    rw [hxu]
    field_simp
    rw [← hu, hxu]
    ring
  refine boundedOuterProb_rate_of_expansion (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (E := ℝ) (θ0 := 0) (η := 1) one_pos
    (r := fun n => (n : ℝ) + 1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (M := fun _ θ => -(1 / 2) * θ ^ 2) (DM := fun _ θ => ContinuousLinearMap.mul ℝ ℝ (-θ))
    (D2M := fun _ _ => -ContinuousLinearMap.mul ℝ ℝ) ?_ ?_ ?_
    (H := ContinuousLinearMap.mul ℝ ℝ) ?_ (κ := 1 / 2) (by norm_num) ?_ ?_
    (Mhat := fun n _ θ => -(1 / 2) * θ ^ 2 + a n * Real.sqrt |θ|) (C := 1) (A := 1)
    (q := fun n => ((n : ℝ) + 1) ^ 3 / n) (e := fun n δ => δ * n / ((n : ℝ) + 1) ^ 3)
    ?_ ?_ ?_ ?_ (θhat := fun n _ => 1 / ((n : ℝ) + 1)) ?_ ?_
  · intro n θ _
    have hd : HasDerivAt (fun θ : ℝ => -(1 / 2) * θ ^ 2) (-θ) θ :=
      ((hasDerivAt_pow 2 θ).const_mul (-(1 / 2))).congr_deriv (by norm_num; ring)
    convert hd.hasFDerivAt using 1
    ext
    simp
  · intro n θ _
    have := (ContinuousLinearMap.mul ℝ ℝ).hasFDerivAt.comp θ (hasFDerivAt_id θ).neg
    have heq : (ContinuousLinearMap.mul ℝ ℝ).comp (-ContinuousLinearMap.id ℝ ℝ) =
        -ContinuousLinearMap.mul ℝ ℝ := by
      ext
      simp
    exact this.congr_fderiv heq
  · intro ε hε
    exact ⟨1, one_pos, Eventually.of_forall fun n θ _ => by simp; positivity⟩
  · simp
  · intro h
    show 2 * (1 / 2) * ‖h‖ ^ 2 ≤ h * h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  · simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn δ hδ _
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hx : (0 : ℝ) < n + 1 := by positivity
    have hloc : ∀ ω : Unit, MEstimators.locSup
        (fun θ => (-(1 / 2) * θ ^ 2 + a n * Real.sqrt |θ|) - -(1 / 2) * θ ^ 2)
        (fun θ => ‖θ - 0‖) 0 δ ≤ ENNReal.ofReal (a n * Real.sqrt δ) := by
      intro ω
      refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hθ' : |θ| < δ := by simpa using hθ
      have ha0 : 0 ≤ a n := by rw [ha]; positivity
      show |(-(1 / 2) * θ ^ 2 + a n * Real.sqrt |θ| - -(1 / 2) * θ ^ 2) -
        (-(1 / 2) * (0 : ℝ) ^ 2 + a n * Real.sqrt |(0 : ℝ)| - -(1 / 2) * (0 : ℝ) ^ 2)| ≤
        a n * Real.sqrt δ
      rw [show (-(1 / 2) * θ ^ 2 + a n * Real.sqrt |θ| - -(1 / 2) * θ ^ 2) -
        (-(1 / 2) * (0 : ℝ) ^ 2 + a n * Real.sqrt |(0 : ℝ)| - -(1 / 2) * (0 : ℝ) ^ 2) =
        a n * Real.sqrt |θ| by simp, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθ'.le) ha0
    refine (outerLIntegral_le_lintegral measurable_const hloc).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    have key : a n * Real.sqrt δ = 1 * Real.sqrt (δ * n / ((n : ℝ) + 1) ^ 3 / n) := by
      rw [one_mul, show δ * n / ((n : ℝ) + 1) ^ 3 / n = δ / ((n : ℝ) + 1) ^ 3 by
        field_simp, sqrt_div_cube hx, ha]
      ring
    exact ENNReal.ofReal_le_ofReal key.le
  · filter_upwards [eventually_gt_atTop 0] with n hn δ _ _
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have key : ((n : ℝ) + 1) ^ 3 / n * (δ * n / ((n : ℝ) + 1) ^ 3) = δ := by field_simp
    show ((n : ℝ) + 1) ^ 3 / n * (δ * n / ((n : ℝ) + 1) ^ 3) ≤ 1 * δ
    rw [key, one_mul]
  · intro ε hε
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    have hle : -(1 / 2) * (0 : ℝ) ^ 2 + a n * Real.sqrt |0| -
        (-(1 / 2) * (1 / ((n : ℝ) + 1)) ^ 2 + a n * Real.sqrt |1 / ((n : ℝ) + 1)|) ≤ 0 := by
      rw [hgap]
      simp only [abs_zero, Real.sqrt_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      nlinarith [sq_nonneg (1 / ((n : ℝ) + 1))]
    have : {ω : Unit | (0 : ℝ) < |max 0 (((n : ℝ) + 1) ^ 2 *
        (-(1 / 2) * (0 : ℝ) ^ 2 + a n * Real.sqrt |0| -
        (-(1 / 2) * (1 / ((n : ℝ) + 1)) ^ 2 + a n * Real.sqrt |1 / ((n : ℝ) + 1)|)))|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle), abs_zero]
    refine le_trans (le_of_eq (measure_mono_null (fun ω hω => ?_) measure_empty)) zero_le
    rw [this] at hω
    exact hω
  · intro ε hε
    refine tendsto_dirac_of_eventually_empty ((hinv.eventually (ge_mem_nhds hε)).mono
      fun n hn => ?_)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, sub_zero,
      Real.norm_eq_abs]
    rw [abs_abs, abs_of_pos (by positivity)]
    exact hn

/-- **Non-vacuity of Lemma A.6** (`tendsto_measure_norm_reshape_sub`): on `E = ℝ`, `Θ = ℝ`,
`M̂ₙ = 0`, `M̂*ₙ(θ) = sin θ/(n+1)`, `H̃ₙ = 1 + 1/(n+1)`, `H = 1`, `κ = 1/2`, `θ̂ₙ = 0` and the
near maximizer `θ̃*ₙ = 1/(n+1)`, all hypotheses hold. -/
theorem tendsto_measure_norm_reshape_sub_example {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.dirac ()) {_ω : Unit | δ < ‖1 / ((n : ℝ) + 1) - 0‖})
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ = 1 := ContinuousLinearMap.opNorm_mul ℝ ℝ
  have happ : ∀ (c x y : ℝ), (c • ContinuousLinearMap.mul ℝ ℝ) x y = c * (x * y) :=
    fun _ _ _ => rfl
  refine tendsto_measure_norm_reshape_sub (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (E := ℝ) (Θ := univ)
    (Mstar := fun n _ θ => Real.sin θ / ((n : ℝ) + 1)) (Mhat := fun _ _ _ => 0) ?_
    (Ht := fun n _ => (1 + 1 / ((n : ℝ) + 1)) • ContinuousLinearMap.mul ℝ ℝ)
    (H := ContinuousLinearMap.mul ℝ ℝ) ?_ (κ := 1 / 2) (by norm_num) ?_
    (θhat := fun _ _ => 0) (θt := fun n _ => 1 / ((n : ℝ) + 1)) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) ?_ hδ
  · intro ε hε
    refine tendsto_dirac_of_eventually_empty ((hinv.eventually (ge_mem_nhds hε)).mono
      fun n hn => ?_)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt,
      sub_zero]
    intro θ _
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    refine le_trans ?_ hn
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) (by positivity)
  · intro ε hε
    refine tendsto_dirac_of_eventually_empty ((hinv.eventually (ge_mem_nhds hε)).mono
      fun n hn => ?_)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, hmul, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact hn
  · intro h
    show 2 * (1 / 2) * ‖h‖ ^ 2 ≤ h * h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  · intro ε hε
    have h3 : Tendsto (fun n : ℕ => 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hinv.const_mul 3
    refine tendsto_dirac_of_eventually_empty ((h3.eventually (ge_mem_nhds hε)).mono
      fun n hn => ?_)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro θ _
    simp only [reshape, quadDrift, sub_zero, happ]
    set c := 1 / ((n : ℝ) + 1) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := one_div_succ_le_one n
    have hsb : ∀ x, |Real.sin x / ((n : ℝ) + 1)| ≤ c := fun x => by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), hc]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (by positivity)
    have hs1 := (abs_le.1 (hsb θ)).2
    have hs2 := (abs_le.1 (hsb c)).1
    have hq1 : 0 ≤ (1 + c) * (θ * θ) := mul_nonneg (by linarith) (mul_self_nonneg θ)
    have hq2 : (1 + c) * (c * c) ≤ 2 * c := by nlinarith
    nlinarith

end Examples

end CubeRoot

end EmpiricalProcess
