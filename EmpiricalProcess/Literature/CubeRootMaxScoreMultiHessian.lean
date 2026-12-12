/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootIndexCriterion
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: `H_MS` and identification

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (pp. 2211–2212) and Theorem 1,
display (9) (p. 2210); Supplemental Material, Condition MS and Corollary MS (pp. 14–17).

`weakConv_msVecEstimator_argmax` (display (9) for the maximum score estimator, `d ≥ 1`) takes the
smoothness of `M_MS`, the positive definiteness of `H_MS = −D²M_MS(θ₀)` and the uniqueness of the
maximizer `θ₀` as hypotheses, as the paper's Condition MS (iv) does. This file derives them from
a signed conditional density `κ(v, t) = (2P(y = 1 | x₁ = t, x₂ = v) − 1) f_{x₁|x₂}(t | v)`
(`HasSignedIndexDensity`), through the general results of
`EmpiricalProcess.Literature.CubeRootIndexCriterion`:

* `D²M_MS(θ)(h, k) = −E[∂ₜκ(x₂, −⟪x₂, θ⟫)⟪x₂, h⟫⟪x₂, k⟫]`, i.e. the formula
  `H_MS = E[η_MS(x₂) x₂x₂′]` of Corollary MS (p. 15), with `η_MS(v) = ∂ₜκ(v, −⟪v, θ₀⟫)`
  (`= 2 f_{u|x₁x₂}(0 | ·) f_{x₁|x₂}(−⟪x₂, θ₀⟫ | x₂)` by `hasDerivAt_twoMul_sub_one_mul`);
* `θ₀` is the unique maximizer of `M_MS` when `κ(v, ·)` has the sign of `t + ⟪v, θ₀⟫`
  (strictly near `−⟪v, θ₀⟫`) and the law of `x₂` is not concentrated on a hyperplane; the sign
  condition follows from `Median(u | x) = 0` by the separate lemma
  `signedDensity_sign_of_median`.

## Main declarations

* `weakConv_msVecEstimator_argmax_of_signedDensity`: **Theorem 1, display (9), for maximum
  score with `d ≥ 1`**, with the smoothness part of Condition MS (iv) and the uniqueness of `θ₀`
  replaced by conditions on `κ`; positive definiteness of `H_MS = −indexHess Q κ' θ₀` is assumed,
  as in Condition MS (iv).
* `weakConv_msVecEstimator_argmax_of_signedDensity_of_pos`: the same with positive definiteness
  and the strict sign condition derived from `η_MS > 0` and the support condition.
* `msVecSignedDensity`, `hasSignedIndexDensity_msVecExample`, `indexRegular_msVecExample`: the
  concrete law with `d = 2` of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`
  satisfies them, with `κ(v, t) = (2t − 1) 1(0 ≤ t ≤ 1)`.
* `weakConv_msVecExample_argmax_of_signedDensity`: non-vacuity of both forms: display (9) for
  that law, with no hypotheses and without computing `M_MS`.

## Deviations

* The paper's Condition MS (iv) assumes `M_MS` is `S_M ≥ 2` times continuously differentiable
  near `θ₀` and `H_MS` positive definite. Here the smoothness is derived from: `κ(v, ·)`
  integrable with `E ∫|κ(x₂, t)| dt < ∞`; `κ(v, ·)` differentiable on the band
  `|t + ⟪v, θ₀⟫| < η‖v‖`, with `|κ|` and `|κ'|` bounded there and `κ'(v, ·)` continuous at
  `−⟪v, θ₀⟫`; and `E‖x₂‖² < ∞` (as in Condition MS (ii)). This is an alternative primitive
  replacement for the smoothness in Condition MS (iv), neither weaker nor stronger than the
  paper's conditions: Condition MS (i)–(ii) ask only for `S_F ≥ 1` derivatives of the
  conditional distribution functions, which do not give the band condition, while the band
  condition does not need the global smoothness of `F_{u|x₁x₂}`.
* Positive definiteness of `H_MS` is assumed in the main form, as in the paper; the `_of_pos`
  form derives it from `η_MS > 0` almost everywhere and the support condition, which is
  narrower than positive definiteness.
* The uniqueness of `θ₀` (asserted without proof on p. 16) is proved from a sign condition on
  `κ`. That the sign condition follows from `Median(u | x) = 0`, and that
  `η_MS = 2 f_{u|x₁x₂}(0 | ·) f_{x₁|x₂}(−⟪x₂, θ₀⟫ | x₂)`, are the separate lemmas
  `signedDensity_sign_of_median` and `hasDerivAt_twoMul_sub_one_mul`; the theorems here take `κ`,
  `κ'` and the sign conditions abstractly.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Display (9) with Condition MS (iv) derived -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1, display (9), for the maximum score estimator with `d ≥ 1`, with the smoothness
in Condition MS (iv) derived** (Section 4.1, p. 2212; Corollary MS, p. 15): as
`weakConv_msVecEstimator_argmax`, with `n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ½ s′H_MS s}`, but
with the smoothness of `M_MS` and the uniqueness of `θ₀` replaced by conditions on a signed
conditional density `κ(v, t) = E[2y − 1 | x₁ = t, x₂ = v] f(v, t)` (`hκ`) with derivative `κ'`
near `−⟪v, θ₀⟫` (`hreg`, `hκc`), and here `H_MS = −indexHess Q κ' θ₀`,
`H_MS(h, k) = E[κ'(x₂, −⟪x₂, θ₀⟫)⟪x₂, h⟫⟪x₂, k⟫]` (`indexHess_apply`), `Q` the law of `x₂`.

**Conditions** beyond those of `weakConv_msVecEstimator_argmax` (`hd`, `hfm`, `hf0`, `hfB`,
`hx2`, `hfc`, `Θ` compact and convex with `ball θ₀ η ⊆ Θ`, the limit process and near
maximization): `hreg` (`IndexRegular`: measurability, integrability, the derivative `κ'` and
bounds on the band `|t + ⟪v, θ₀⟫| < η‖v‖`, `E‖x₂‖² < ∞`); `hκc` (continuity of `κ'(v, ·)` at
`−⟪v, θ₀⟫`); `hpd` (`H_MS` positive definite, Condition MS (iv)); `hspan` (the law of `x₂` is
not concentrated on a hyperplane, Condition MS (ii)); `hsign`, `hstrict` (`κ(v, ·)` has the sign
of `t + ⟪v, θ₀⟫`, strictly near `−⟪v, θ₀⟫` for `v ≠ 0`; by `signedDensity_sign_of_median` this
follows from `Median(u | x) = 0`).

**Literature input.** None.

**Non-vacuity.** `weakConv_msVecExample_argmax_of_signedDensity` (through
`weakConv_msVecEstimator_argmax_of_signedDensity_of_pos`). -/
theorem weakConv_msVecEstimator_argmax_of_signedDensity (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' : ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hreg : IndexRegular (P.map fun z : Bool × ℝ × E => z.2.2) κ κ' θ0 η Bκ Bκ')
    (hκc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    (hpd : ∀ h : E, h ≠ 0 → indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 h h < 0)
    (hspan : ∀ h : E, h ≠ 0 → (P.map fun z : Bool × ℝ × E => z.2.2) {v | ⟪v, h⟫ ≠ 0} ≠ 0)
    (hsign : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2),
      (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧ (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t))
    (hstrict : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), v ≠ 0 → ∃ ρ > 0,
      (∀ t ∈ Ioo (-⟪v, θ0⟫ - ρ) (-⟪v, θ0⟫), κ v t < 0) ∧
      (∀ t ∈ Ioo (-⟪v, θ0⟫) (-⟪v, θ0⟫ + ρ), 0 < κ v t))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hM : ∀ θ, ∫ z, msCritVec θ z ∂P = ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q := fun θ => by
    rw [msCritVec_eq_indexCrit]
    exact integral_indexCrit_eq hκ hx2m hreg.measurable θ
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂P) = fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q :=
    funext hM
  have hDM : ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (indexGrad Q κ θ) θ := fun θ hθ => by
    rw [hMfun]; exact hasFDerivAt_integral_indexTail hreg hθ
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P :=
    fun θ _ hne => by
      rw [hM, hM]
      exact integral_indexTail_lt hreg.measurable hreg.integrable hreg.integrable_abs hsign
        hstrict (hspan _ (sub_ne_zero.2 hne))
  exact weakConv_msVecEstimator_argmax P hd hfm hf0 hfB hx2 hΘ hΘc hη hint hfc hDM
    (fun θ hθ => hasFDerivAt_indexGrad hreg hθ) (continuousAt_indexHess hreg hη hκc)
    hpd huniq hG0m hG0c hG0 hslm hsl hθhatΘ hnear

/-- **Display (9) for maximum score with `d ≥ 1`, positive definiteness from `η_MS > 0`**: as
`weakConv_msVecEstimator_argmax_of_signedDensity`, with the positive definiteness of `H_MS` and
the strict sign condition replaced by `η_MS(v) = κ'(v, −⟪v, θ₀⟫) > 0` for almost every `v ≠ 0`
(`hψ`); with the support condition `hspan` this gives `hpd` (`indexHess_neg_of_pos`), and with
the weak sign condition it gives `hstrict` (`ae_strict_sign_of_pos`). The condition `hψ` is
narrower than the positive definiteness of `H_MS` assumed in Condition MS (iv).

**Literature input.** None.

**Non-vacuity.** `weakConv_msVecExample_argmax_of_signedDensity`. -/
theorem weakConv_msVecEstimator_argmax_of_signedDensity_of_pos (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' : ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hreg : IndexRegular (P.map fun z : Bool × ℝ × E => z.2.2) κ κ' θ0 η Bκ Bκ')
    (hκc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    (hψ : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), v ≠ 0 → 0 < κ' v (-⟪v, θ0⟫))
    (hspan : ∀ h : E, h ≠ 0 → (P.map fun z : Bool × ℝ × E => z.2.2) {v | ⟪v, h⟫ ≠ 0} ≠ 0)
    (hsign : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2),
      (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧ (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) :=
  weakConv_msVecEstimator_argmax_of_signedDensity P hd hfm hf0 hfB hx2 hΘ hΘc hη hint hfc hκ
    hreg hκc (fun _ hh => indexHess_neg_of_pos hreg hη hψ hspan hh) hspan hsign
    (ae_strict_sign_of_pos hreg hη hψ hsign) hG0m hG0c hG0 hslm hsl hθhatΘ hnear

end General

/-! ### Non-vacuity: the concrete law with `d = 2` -/

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **The signed density `E[2y − 1 | x₁ = t] f(t)` of `ermExample`**:
`E[(2y − 1) h(x)] = ∫ h(t)(2t − 1) 1(0 ≤ t ≤ 1) dt` for bounded measurable `h`
(`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`). -/
theorem integral_boolSign_mul_ermExample {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ t, |h t| ≤ 1) :
    ∫ w, boolSign w.1 * h w.2 ∂ermExample =
      ∫ t, h t * (Icc (0 : ℝ) 1).indicator (fun t => 2 * t - 1) t := by
  have hbm : Measurable fun w : Bool × ℝ => boolSign w.1 :=
    (Measurable.of_discrete (f := boolSign)).comp measurable_fst
  have hgm : Measurable fun w : Bool × ℝ => boolSign w.1 * h w.2 :=
    hbm.mul (hm.comp measurable_snd)
  have hgi : Integrable (fun w : Bool × ℝ => boolSign w.1 * h w.2) ermExample :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have : |boolSign w.1| = 1 := by cases w.1 <;> simp [boolSign]
      rw [this, one_mul]; exact hb _)
  have hle1 : (unitWithDensity fun x => x).map (Prod.mk true) ≤ ermExample :=
    Measure.le_add_right le_rfl
  have hle2 : (unitWithDensity fun x => 1 - x).map (Prod.mk false) ≤ ermExample :=
    Measure.le_add_left le_rfl
  rw [ermExample, integral_add_measure (hgi.mono_measure hle1) (hgi.mono_measure hle2),
    integral_map measurable_prodMk_left.aemeasurable hgm.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hgm.aestronglyMeasurable]
  simp only [boolSign_true, boolSign_false, one_mul, neg_one_mul, integral_neg]
  have hwd : ∀ g : ℝ → ℝ, Measurable g → ∀ k : ℝ → ℝ,
      ∫ x, k x ∂unitWithDensity g = ∫ x in Icc (0 : ℝ) 1, (g x).toNNReal • k x := by
    intro g hg k
    exact integral_withDensity_eq_integral_smul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun x => (g x).toNNReal) (measurable_real_toNNReal.comp hg) k
  rw [hwd (fun x => x) measurable_id h, hwd (fun x => 1 - x) (measurable_const.sub measurable_id) h]
  have hbI : ∀ g : ℝ → ℝ, Measurable g → (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) →
      IntegrableOn (fun x => g x * h x) (Icc (0 : ℝ) 1) := by
    intro g hg hgb
    refine Measure.integrableOn_of_bounded (M := 1) (measure_Icc_lt_top.ne)
      (hg.mul hm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g x| * |h x| ≤ 1 * 1 := mul_le_mul (hgb x hx) (hb x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 : ∫ x in Icc (0 : ℝ) 1, (x.toNNReal : ℝ≥0) • h x =
      ∫ x in Icc (0 : ℝ) 1, x * h x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp [NNReal.smul_def, Real.coe_toNNReal _ hx.1]
  have h2 : ∫ x in Icc (0 : ℝ) 1, ((1 - x).toNNReal : ℝ≥0) • h x =
      ∫ x in Icc (0 : ℝ) 1, (1 - x) * h x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp [NNReal.smul_def, Real.coe_toNNReal _ (sub_nonneg.2 hx.2)]
  rw [h1, h2, ← sub_eq_add_neg, ← integral_sub
    (hbI (fun x => x) measurable_id fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2)
    (hbI (fun x => 1 - x) (measurable_const.sub measurable_id) fun x hx => by
      rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; linarith [hx.1])]
  have h3 : (fun t => h t * (Icc (0 : ℝ) 1).indicator (fun t => 2 * t - 1) t) =
      (Icc (0 : ℝ) 1).indicator fun t => h t * (2 * t - 1) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  rw [h3, integral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  ring

/-- The signed conditional density of `msVecExample`, `κ(v, t) = (2t − 1) 1(0 ≤ t ≤ 1)`
(`P(y = 1 | x) = x₁`, `x₁ ~ Uniform[0, 1]` independent of `x₂`). -/
noncomputable def msVecSignedDensity (_v : E2) (t : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun t => 2 * t - 1) t

theorem measurable_msVecSignedDensity : Measurable (Function.uncurry msVecSignedDensity) :=
  (((measurable_id.const_mul 2).sub_const 1).indicator measurableSet_Icc).comp measurable_snd

theorem integrable_msVecSignedDensity (v : E2) : Integrable (msVecSignedDensity v) := by
  unfold msVecSignedDensity
  exact ((continuous_const.mul continuous_id).sub continuous_const).integrableOn_Icc
    |>.integrable_indicator measurableSet_Icc

theorem abs_msVecSignedDensity_le (v : E2) (t : ℝ) : |msVecSignedDensity v t| ≤ 1 := by
  unfold msVecSignedDensity
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht, abs_le]; constructor <;> linarith [ht.1, ht.2]
  · rw [indicator_of_notMem ht]; norm_num

/-- **The signed conditional density of the model**: `msVecExample` has signed conditional
density `msVecSignedDensity` for `w = 2y − 1`. -/
theorem hasSignedIndexDensity_msVecExample :
    HasSignedIndexDensity msVecExample (fun z => boolSign z.1) (fun z => z.2.1)
      (fun z => z.2.2) msVecSignedDensity := by
  intro g hg hg1
  beta_reduce
  have hbm : Measurable fun z : Bool × ℝ × E2 => boolSign z.1 :=
    (Measurable.of_discrete (f := boolSign)).comp measurable_fst
  have hgm1 : Measurable fun z : Bool × ℝ × E2 => boolSign z.1 * g (z.2.2, z.2.1) :=
    hbm.mul (hg.comp measurable_x2x1)
  have hΦ : Measurable fun v : E2 => ∫ t, g (v, t) * msVecSignedDensity v t :=
    ((hg.mul measurable_msVecSignedDensity).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
  rw [integral_msVecExample hgm1 (fun j => Integrable.of_bound
      (hgm1.comp (measurable_msVecEmbed _)).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        simp only [msVecEmbed, Real.norm_eq_abs, abs_mul]
        have : |boolSign w.1| = 1 := by cases w.1 <;> simp [boolSign]
        rw [this, one_mul]; exact hg1 _)),
    integral_msVecExample (g := fun z => ∫ t, g (z.2.2, t) * msVecSignedDensity z.2.2 t)
      (hΦ.comp (measurable_snd.comp measurable_snd)) (fun j => by
      simp only [msVecEmbed]; exact integrable_const _)]
  simp only [msVecEmbed, integral_const, probReal_univ, one_smul]
  rw [integral_boolSign_mul_ermExample (h := fun t => g (msVecBasis 0, t))
      (hg.comp (measurable_const.prodMk measurable_id)) (fun t => hg1 _),
    integral_boolSign_mul_ermExample (h := fun t => g (msVecBasis 1, t))
      (hg.comp (measurable_const.prodMk measurable_id)) (fun t => hg1 _)]
  rfl

/-- Almost every `x₂` under `msVecExample` is one of the two basis vectors. -/
theorem ae_map_x2_msVecExample :
    ∀ᵐ v ∂(msVecExample.map fun z : Bool × ℝ × E2 => z.2.2),
      v = msVecBasis 0 ∨ v = msVecBasis 1 := by
  have hx2m : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
  have hS : MeasurableSet {v : E2 | v = msVecBasis 0 ∨ v = msVecBasis 1} :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  rw [ae_map_iff hx2m.aemeasurable hS, ae_iff]
  have hS' : MeasurableSet {z : Bool × ℝ × E2 | ¬(z.2.2 = msVecBasis 0 ∨
      z.2.2 = msVecBasis 1)} := (hS.preimage hx2m).compl
  rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_msVecEmbed _) hS',
    Measure.map_apply (measurable_msVecEmbed _) hS']
  have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
      ¬(z.2.2 = msVecBasis 0 ∨ z.2.2 = msVecBasis 1)} = ∅ := fun j => by
    ext w; fin_cases j <;> simp [msVecEmbed]
  rw [e, e]; simp

/-- Integrals against the law of `x₂` under `msVecExample`. -/
theorem integral_map_x2_msVecExample {φ : E2 → ℝ} (hφ : Measurable φ) :
    ∫ v, φ v ∂(msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) =
      2⁻¹ * φ (msVecBasis 0) + 2⁻¹ * φ (msVecBasis 1) := by
  have hx2m : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
  rw [integral_map hx2m.aemeasurable hφ.aestronglyMeasurable,
    integral_msVecExample (g := fun z => φ z.2.2) (hφ.comp hx2m) (fun j => by
      simp only [msVecEmbed]; exact integrable_const _)]
  simp [msVecEmbed]

/-- The law of `x₂` charges every set containing a basis vector. -/
theorem map_x2_msVecExample_ne_zero {S : Set E2} (hS : MeasurableSet S) {j : Fin 2}
    (hj : msVecBasis j ∈ S) : (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) S ≠ 0 := by
  have hx2m : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
  rw [Measure.map_apply hx2m hS, msVecExample, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.map_apply (measurable_msVecEmbed _) (hS.preimage hx2m),
    Measure.map_apply (measurable_msVecEmbed _) (hS.preimage hx2m)]
  have e : msVecEmbed (msVecBasis j) ⁻¹' ((fun z : Bool × ℝ × E2 => z.2.2) ⁻¹' S) = univ := by
    ext w
    simp only [mem_preimage, msVecEmbed, mem_univ, iff_true]
    exact hj
  fin_cases j
  · simp only [Fin.zero_eta] at e
    rw [e, measure_univ]
    simp
  · simp only [Fin.mk_one] at e
    rw [e, measure_univ]
    simp

/-- **The regularity conditions for the model** (`θ₀ = −(b₀ + b₁)/2`, `η = 1/2`): on the band
`|t − 1/2| < 1/2`, `κ(v, t) = 2t − 1` with derivative `κ' = 2`. -/
theorem indexRegular_msVecExample :
    IndexRegular (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) msVecSignedDensity
      (fun _ _ => 2) msVecTheta0 2⁻¹ 1 2 := by
  have hae := ae_map_x2_msVecExample
  have hval : ∀ v : E2, (v = msVecBasis 0 ∨ v = msVecBasis 1) →
      ⟪v, msVecTheta0⟫ = -2⁻¹ ∧ ‖v‖ = 1 := by
    rintro v (rfl | rfl) <;> exact ⟨inner_basis_msVecTheta0 _, msVecBasis.orthonormal.1 _⟩
  refine ⟨measurable_msVecSignedDensity, measurable_const,
    Eventually.of_forall integrable_msVecSignedDensity,
    (integrable_const (∫ t, |msVecSignedDensity 0 t|)).congr
      (Eventually.of_forall fun v => rfl), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hae] with v hv t ht
    obtain ⟨h1, h2⟩ := hval v hv
    rw [h1, h2, mul_one, abs_lt] at ht
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hd : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with s hs
    simp [msVecSignedDensity, indicator_of_mem (Ioo_subset_Icc_self hs)]
  · exact Eventually.of_forall fun v t _ => abs_msVecSignedDensity_le v t
  · exact Eventually.of_forall fun v t _ => by norm_num
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hae] with v hv
    rw [(hval v hv).2, one_pow]

/-- `−D²M_MS(θ₀)(s, s) = ‖s‖²` for the model (`H_MS = I`), from the Hessian formula. -/
theorem indexHess_msVecExample (s : E2) :
    indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) msVecTheta0
      s s = -‖s‖ ^ 2 := by
  rw [indexHess_apply indexRegular_msVecExample (mem_ball_self (by norm_num)),
    integral_map_x2_msVecExample (by fun_prop), msVec_norm_sq_eq_sum_inner_basis,
    Fin.sum_univ_two]
  ring

/-- **Non-vacuity of `weakConv_msVecEstimator_argmax_of_signedDensity`**: for the concrete law
`msVecExample` (`d = 2`), with the exact maximum score estimator over
`Θ = {‖θ − θ₀‖ ≤ 1/2}`, display (9) holds with `H_MS = I` obtained from the Hessian formula and
the identification of `θ₀` from the sign of `κ`, with no hypotheses (the population criterion
`M_MS` is not computed). -/
theorem weakConv_msVecExample_argmax_of_signedDensity :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ Measurable sl ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => msVecExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (msVecEstimator (Θ := closedBall msVecTheta0 2⁻¹)
            (nonempty_closedBall.2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)) n x -
            msVecTheta0)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  refine ⟨Ω', inferInstance, P', sl, hP', hslm, ?_⟩
  set θ0 := msVecTheta0
  set Q := msVecExample.map fun z : Bool × ℝ × E2 => z.2.2 with hQ
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hae := ae_map_x2_msVecExample
  have hval : ∀ v : E2, (v = msVecBasis 0 ∨ v = msVecBasis 1) → -⟪v, θ0⟫ = 2⁻¹ := by
    rintro v (rfl | rfl) <;> rw [inner_basis_msVecTheta0] <;> norm_num
  -- almost every `x₂` is a basis vector, where `f` is continuous at `1/2`
  have hfc : ∀ᵐ z ∂msVecExample, ContinuousAt (msVecDensity z.2.2) (-⟪z.2.2, θ0⟫) := by
    have hx2m : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
    have hae' := (ae_map_iff hx2m.aemeasurable
      ((measurableSet_singleton _).union (measurableSet_singleton _))).1 hae
    filter_upwards [hae'] with z hz
    rw [hval _ hz]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  have hspan : ∀ h : E2, h ≠ 0 → Q {v | ⟪v, h⟫ ≠ 0} ≠ 0 := by
    intro h hh
    have hS : MeasurableSet {v : E2 | ⟪v, h⟫ ≠ 0} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage (by fun_prop)
    by_contra hzero
    have h0 : ⟪msVecBasis 0, h⟫ = 0 := by
      by_contra hne; exact map_x2_msVecExample_ne_zero hS (j := 0) hne hzero
    have h1 : ⟪msVecBasis 1, h⟫ = 0 := by
      by_contra hne; exact map_x2_msVecExample_ne_zero hS (j := 1) hne hzero
    have := msVec_norm_sq_eq_sum_inner_basis h
    rw [Fin.sum_univ_two, h0, h1] at this
    exact hh (norm_eq_zero.1 (by nlinarith [norm_nonneg h]))
  have hsign : ∀ᵐ v ∂Q, (∀ t, t < -⟪v, θ0⟫ → msVecSignedDensity v t ≤ 0) ∧
      (∀ t, -⟪v, θ0⟫ < t → 0 ≤ msVecSignedDensity v t) := by
    filter_upwards [hae] with v hv
    rw [hval v hv]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · unfold msVecSignedDensity
      by_cases hI : t ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hI]; linarith
      · rw [indicator_of_notMem hI]
    · unfold msVecSignedDensity
      by_cases hI : t ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hI]; linarith
      · rw [indicator_of_notMem hI]
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess Q (fun _ _ => 2) θ0 s s / 2 <
        G0 ω (sl ω) + indexHess Q (fun _ _ => 2) θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [indexHess_msVecExample, indexHess_msVecExample]
    have := h s hs
    linarith
  exact weakConv_msVecEstimator_argmax_of_signedDensity_of_pos msVecExample
    hasMsCondDensity_msVecExample measurable_msVecDensity msVecDensity_nonneg
    msVecDensity_le_one integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹)
    (convex_closedBall θ0 2⁻¹) hη ball_subset_closedBall hfc
    hasSignedIndexDensity_msVecExample indexRegular_msVecExample
    (Eventually.of_forall fun v => continuousAt_const)
    (Eventually.of_forall fun v _ => by norm_num) hspan hsign hG0m hG0c (hcov ▸ hG0)
    hslm hsl' (fun n x => msVecEstimator_mem _ n x)
    (fun ε hε => tendsto_near_msVecEstimator msVecExample _ hε)

end Example

end CubeRoot

end EmpiricalProcess
