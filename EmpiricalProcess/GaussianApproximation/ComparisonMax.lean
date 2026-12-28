/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianComparison
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian comparison for maxima and the Gaussian multiplier bootstrap

Literature target L4 (continued from `EmpiricalProcess.GaussianApproximation.Basic`). Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK15] V. Chernozhukov, D. Chetverikov and K. Kato (2015), Comparison and anti-concentration
  bounds for maxima of Gaussian random vectors, *Probab. Theory Related Fields* 162, 47–70
  (not read here; cited through [CCK17], reference [20]).
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked in [CCK17]: §4 (multiplier bootstrap setup, `S_n^{eX}`, `Σ̂`), p. 2318;
Theorem 4.1, p. 2318, and Remark 4.1 (hyperrectangles), p. 2319; Lemma A.1 (Nazarov), p. 2323;
the smooth maximum (21), p. 2325; proof of Lemma 5.1, Step 2, pp. 2330–2331 (smoothing of
indicators of rectangles); proof of Theorem 4.1, (38)–(39) and the displays after them, p. 2342.
[CCK14], Lemma 4.3, p. 1586 (derivative bounds of `g ∘ F_β`).

A centered Gaussian vector is represented as `X = Aξ` with `ξ` standard normal on `ℝ^κ`
(`GaussianComparison.gaussPi`), covariance `Σˣ = A Aᵀ`; every centered Gaussian vector has this
form. Rectangles are `{x ≤ y}` (coordinatewise); `y = (t, …, t)` gives `{max_j xⱼ ≤ t}`.

## Main results

1. **Two-sided Gaussian interpolation** (`abs_integral_comp_mulVec_sub_le`): if `F` has bounded
   first and second partials and `|∑ᵢⱼ (Σʸ − Σˣ)ᵢⱼ ∂ᵢ∂ⱼF| ≤ K`, then
   `|E F(X) − E F(Y)| ≤ K/2` (Slepian–Stein interpolation, the device of [CCK15], Theorem 1).
2. **Smooth comparison for the smooth max** (`abs_integral_comp_softMax_sub_le`):
   `|E g(F_β(X − y)) − E g(F_β(Y − y))| ≤ Δ (‖g''‖/2 + β‖g'‖)` with
   `Δ = max |Σˣⱼₖ − Σʸⱼₖ|`, exactly the bound quoted in [CCK17], p. 2342.
3. **Smoothing reduction** (`abs_measureReal_rect_sub_le`): for *arbitrary* probability laws
   `μ`, `ν` on `ℝᵖ`, closeness of the smooth functionals plus anti-concentration of `ν` gives
   closeness on rectangles. This is the step shared by the CLT, the comparison and the bootstrap.
4. **Gaussian comparison on rectangles**: `abs_gaussian_rect_sub_le` (explicit, all `β, e`),
   `abs_gaussian_rect_sub_le_of_phi` (`β = φ log p`, `e = 1/φ`), `abs_gaussian_rect_sub_le_rate`
   (optimized: `(c₂/2 + c₁ + 2) (L² Δ log p)^{1/3}` under the linear anti-concentration
   `P(Y ≤ y + a) − P(Y ≤ y) ≤ L a`), and the final forms
   `abs_gaussian_rect_sub_le_nazarov` (`C Δ^{1/3} (log p)^{2/3}`, stated with the hypothesis
   `GaussianApprox.NazarovInequality`, which is proved: unconditional forms, with explicit
   constants, are in `EmpiricalProcess.GaussianApproximation.NazarovCorollaries`) and
   `abs_gaussian_rect_sub_le_union` (elementary, `(p² Δ log p / (2πb))^{1/3}`).
5. **Gaussian multiplier bootstrap**: for data `X₁, …, Xₙ` and i.i.d. `N(0,1)` multipliers,
   `S^e = n^{-1/2} ∑ eᵢ Xᵢ` is, given the data, `Mξ` with `M Mᵀ = Σ̂ = n⁻¹ ∑ XᵢXᵢᵀ`
   (`multiplierMatrix_mulVec`, `multiplierMatrix_mul_transpose`); hence the bootstrap error is
   bounded by the comparison bound in `Δ̂ = max |Σ̂ⱼₖ − Σⱼₖ|`:
   `abs_multiplier_rect_sub_le_of_phi`, `abs_multiplier_rect_sub_le_rate`,
   `abs_multiplier_rect_sub_le_nazarov` ([CCK17], Theorem 4.1 / Remark 4.1 for rectangles).
6. Gaussian laws: `isGaussian_gaussPi`, `isGaussian_map_mulVec`, `variance_mulVec_apply`, and the
   anti-concentration bounds `rect_increment_mulVec_le_union` (proved) and
   `rect_increment_mulVec_le_nazarov` (from `NazarovInequality`).

## Deviations and conventions (the library's own)

* Smoothing uses `smoothStep e c u = 1 − s((u + c)/e)` with Mathlib's `Real.smoothTransition` `s`;
  the constants `stepC₁ = sup |s'|`, `stepC₂ = sup |s''|` are universal but not computed.
  [CCK17] uses an unspecified `C²` step `g₀`; only the form of the constants differs.
* The comparison needs anti-concentration only for `Y`; the variance lower bound `b` enters
  only through it. Anti-concentration is a hypothesis with a general linear modulus `L`, so
  the rate is `(L² Δ log p)^{1/3}`; Nazarov's `L = C √(log p)` gives [CCK17]'s
  `Δ^{1/3} (log p)^{2/3}`, the union bound gives a polynomial-in-`p` rate. Nazarov's inequality
  is proved in `EmpiricalProcess.Probability.Nazarov`; the results here that take
  `NazarovInequality` as a hypothesis are instantiated in
  `EmpiricalProcess.GaussianApproximation.NazarovCorollaries`.
* `log p ≥ 1` (e.g. `p ≥ 3`) is assumed in the optimized forms to absorb `‖g''‖/2` into
  `log p`; the explicit form `abs_gaussian_rect_sub_le` has no such restriction.
* [CCK17] requires `g ∈ C²`; here `g`, `g'` need only be differentiable with bounded
  derivatives. The bootstrap data are not required to be centered: [CCK17]'s centered statistic
  `n^{-1/2} ∑ eᵢ(Xᵢ − X̄)` is the special case of the data `Xᵢ − X̄`.
* The bootstrap theorems are deterministic in the data: they compute the law of
  `n^{-1/2} ∑ eᵢ Xᵢ` under `gaussPi` with the data fixed. Identifying this with the conditional
  law given the data uses independence of the multipliers from the data and is not formalized;
  the event `{Δ̂ ≤ Δₙ}` is left to the user.

## Not formalized

* The high-dimensional CLT for sums of independent non-Gaussian vectors ([CCK17], Lemma 5.1,
  Theorem 2.1, Proposition 2.1): the Slepian–Stein / leave-one-out bound on
  `|E g(F_β(S_n^X)) − E g(F_β(S_n^Y))|` with truncation is not done. Once such a bound is
  available for a law `μ` of `S_n^X`, `abs_measureReal_rect_sub_le` converts it into a bound on
  rectangles with no further work.
* The high-probability bounds on `Δ̂` under moment conditions ([CCK17], Proposition 4.1,
  Corollary 4.2, via maximal inequalities in Lemmas E.1–E.4), and simple/sparsely convex sets.
-/

namespace EmpiricalProcess
namespace GaussianComparisonMax

open MeasureTheory ProbabilityTheory Real Set Filter GaussianComparison GaussianApprox
open scoped ENNReal NNReal Topology Matrix ContDiff

/-! ### Two-sided Gaussian interpolation -/

section Interpolation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {F : (ι → ℝ) → ℝ}

-- Overlap note: this repeats the derivative computation inside
-- `GaussianComparison.BddSecondDeriv.integral_le_of_mul_transpose_eq_zero` (stated there only
-- inside the proof); it is restated here so as not to edit that file.
/-- The derivative of the Gaussian interpolation `θ ↦ E F(cos θ · Aξ + sin θ · Bξ)` for
`A Bᵀ = 0`: it is `sin θ cos θ · E ∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF(·)`. (The same computation as in
`GaussianComparison.BddSecondDeriv.integral_le_of_mul_transpose_eq_zero`, stated as a lemma.) -/
theorem hasDerivAt_integral_interp [DecidableEq ι] [DecidableEq κ] (h : BddSecondDeriv F)
    {A B : Matrix ι κ ℝ} (hAB : A * B.transpose = 0) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ x, F ((Real.cos θ • A + Real.sin θ • B) *ᵥ x) ∂gaussPi κ)
      (Real.sin θ * Real.cos θ * ∫ x, ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j *
        h.D2 i j ((Real.cos θ • A + Real.sin θ • B) *ᵥ x) ∂gaussPi κ) θ := by
  set Δ := B * B.transpose - A * A.transpose
  let Mθ : ℝ → Matrix ι κ ℝ := fun θ => Real.cos θ • A + Real.sin θ • B
  let Nθ : ℝ → Matrix ι κ ℝ := fun θ => (-Real.sin θ) • A + Real.cos θ • B
  have hpath : ∀ x θ, HasDerivAt (fun θ => Mθ θ *ᵥ x) (Nθ θ *ᵥ x) θ := by
    intro x θ
    have e : ∀ θ, Mθ θ *ᵥ x = Real.cos θ • (A *ᵥ x) + Real.sin θ • (B *ᵥ x) := fun θ => by
      simp [Mθ, Matrix.add_mulVec, Matrix.smul_mulVec]
    have e' : Nθ θ *ᵥ x = (-Real.sin θ) • (A *ᵥ x) + Real.cos θ • (B *ᵥ x) := by
      simp [Nθ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec]
    simp only [e, e']
    exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)
  have hFpath : ∀ x θ, HasDerivAt (fun θ => F (Mθ θ *ᵥ x))
      (∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) θ := fun x θ =>
    ((h.hasFDerivAt _).comp_hasDerivAt θ (hpath x θ)).congr_deriv (sum_smul_prj_apply _ _)
  have hC1 : ∀ i, 0 ≤ h.C1 := fun i => (abs_nonneg _).trans (h.abs_D1_le i 0)
  set bound : (κ → ℝ) → ℝ := fun x => ∑ i, h.C1 * ∑ k, (|A i k| + |B i k|) * |x k|
  have hbound_int : Integrable bound (gaussPi κ) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_sum_mul_abs_coord (fun k => |A i k| + |B i k|)).const_mul _
  have hbound : ∀ x θ, ‖∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i‖ ≤ bound x := by
    intro x θ
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (h.abs_D1_le i _) ?_ (abs_nonneg _) (hC1 i)
    refine (abs_mulVec_apply_le _ x i).trans (Finset.sum_le_sum fun k _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simp only [Nθ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hmeasD : AEStronglyMeasurable
      (fun x => ∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (gaussPi κ) :=
    (continuous_finsetSum _ fun i _ =>
      ((h.continuous_D1 i).comp (continuous_mulVec _)).mul
        ((continuous_apply i).comp (continuous_mulVec _))).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussPi κ)
    (F := fun θ x => F (Mθ θ *ᵥ x))
    (F' := fun θ x => ∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (x₀ := θ)
    (s := univ) Filter.univ_mem
    (Eventually.of_forall fun θ' =>
      (h.continuous.comp (continuous_mulVec _)).aestronglyMeasurable)
    (h.integrable_comp _) hmeasD (ae_of_all _ fun x θ' _ => hbound x θ') hbound_int
    (ae_of_all _ fun x θ' _ => hFpath x θ')
  refine this.2.congr_deriv ?_
  have hint : ∀ i, Integrable (fun x => h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (gaussPi κ) :=
    fun i => (integrable_mulVec_apply _ i).bdd_mul
      ((h.continuous_D1 i).comp (continuous_mulVec _)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.abs_D1_le i _)
  rw [integral_finsetSum _ fun i _ => hint i]
  have hrot : Nθ θ * (Mθ θ).transpose = (Real.sin θ * Real.cos θ) • Δ :=
    mul_transpose_rotation hAB θ
  simp_rw [h.integral_D1_mul, hrot]
  have hI : ∀ i, ∫ x, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ
      = ∑ j, Δ i j * ∫ x, h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ := fun i => by
    rw [integral_finsetSum _ fun j _ => (h.integrable_D2_comp _ i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hI2 : ∫ x, ∑ i, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ
      = ∑ i, ∫ x, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ :=
    integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (h.integrable_D2_comp _ i j).const_mul _
  change _ = Real.sin θ * Real.cos θ * ∫ x, ∑ i, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ
  rw [hI2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hI i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- One-sided quantitative interpolation bound: if `∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF ≥ −K`
everywhere and `A Bᵀ = 0`, then `E F(Aξ) ≤ E F(Bξ) + K/2`. -/
theorem integral_le_add_of_mul_transpose_eq_zero [DecidableEq ι] [DecidableEq κ]
    (h : BddSecondDeriv F) {A B : Matrix ι κ ℝ} (hAB : A * B.transpose = 0) {K : ℝ}
    (hK : ∀ z, -K ≤ ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z) :
    ∫ x, F (A *ᵥ x) ∂gaussPi κ ≤ ∫ x, F (B *ᵥ x) ∂gaussPi κ + K / 2 := by
  set Δ := B * B.transpose - A * A.transpose
  set φ : ℝ → ℝ := fun θ => ∫ x, F ((Real.cos θ • A + Real.sin θ • B) *ᵥ x) ∂gaussPi κ
  set E : ℝ → ℝ := fun θ => ∫ x, ∑ i, ∑ j, Δ i j *
    h.D2 i j ((Real.cos θ • A + Real.sin θ • B) *ᵥ x) ∂gaussPi κ
  have hE : ∀ θ, -K ≤ E θ := fun θ => by
    have : ∫ _x, -K ∂gaussPi κ ≤ E θ :=
      integral_mono (integrable_const _)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (h.integrable_D2_comp _ i j).const_mul _) fun x => hK _
    simpa using this
  have hψ : ∀ θ, HasDerivAt (fun θ => φ θ + K / 2 * Real.sin θ ^ 2)
      (Real.sin θ * Real.cos θ * (E θ + K)) θ := fun θ => by
    have h1 := hasDerivAt_integral_interp h hAB θ
    have h2 := ((Real.hasDerivAt_sin θ).pow 2).const_mul (K / 2)
    convert h1.add h2 using 1
    simp only [E, Δ]
    push_cast
    ring
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hmono : MonotoneOn (fun θ => φ θ + K / 2 * Real.sin θ ^ 2) (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ => (hψ θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψ θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hψ θ).deriv]
    refine mul_nonneg (mul_nonneg ?_ ?_) (by linarith [hE θ])
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have := hmono (left_mem_Icc.2 hpi) (right_mem_Icc.2 hpi) hpi
  simpa [φ] using this

/-- **Two-sided quantitative Gaussian interpolation.** Let `X = Aξ`, `Y = Bη` be centered
Gaussian vectors in `ℝ^ι` (`ξ`, `η` standard normal on `ℝ^κ₁`, `ℝ^κ₂`). If `F` has bounded first
and second partial derivatives and `|∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF| ≤ K` everywhere, then
`|E F(X) − E F(Y)| ≤ K / 2`. This is the interpolation bound behind [CCK15], Theorem 1 (cited
in [CCK17], proof of Theorem 4.1, p. 2342); the general form is the library's own. -/
theorem abs_integral_comp_mulVec_sub_le {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] [DecidableEq ι] [DecidableEq κ₁] [DecidableEq κ₂] (h : BddSecondDeriv F)
    (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) {K : ℝ}
    (hK : ∀ z, |∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z| ≤ K) :
    |∫ x, F (A *ᵥ x) ∂gaussPi κ₁ - ∫ x, F (B *ᵥ x) ∂gaussPi κ₂| ≤ K / 2 := by
  -- The `fromCols` lift to independent representations repeats the one in
  -- `GaussianComparison.BddSecondDeriv.integral_comp_mulVec_le`.
  set A' : Matrix ι (κ₁ ⊕ κ₂) ℝ := Matrix.fromCols A 0
  set B' : Matrix ι (κ₁ ⊕ κ₂) ℝ := Matrix.fromCols 0 B
  have hA : ∀ x, A' *ᵥ x = A *ᵥ fun k => x (Sum.inl k) := fun x => by
    simp [A', Function.comp_def]
  have hB : ∀ x, B' *ᵥ x = B *ᵥ fun k => x (Sum.inr k) := fun x => by
    simp [B', Function.comp_def]
  have hAB : A' * B'.transpose = 0 := by
    simp [A', B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hBA : B' * A'.transpose = 0 := by
    simp [A', B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hAA : A' * A'.transpose = A * A.transpose := by
    simp [A', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hBB : B' * B'.transpose = B * B.transpose := by
    simp [B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have k1 := integral_le_add_of_mul_transpose_eq_zero h hAB (K := K) (fun z => by
    rw [hAA, hBB]; exact neg_le_of_abs_le (hK z))
  have k2 := integral_le_add_of_mul_transpose_eq_zero h hBA (K := K) (fun z => by
    rw [hAA, hBB]
    have e : ∑ i, ∑ j, (A * A.transpose - B * B.transpose) i j * h.D2 i j z
        = -∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply]; ring
    rw [e]; exact neg_le_neg (le_of_abs_le (hK z)))
  simp only [hA, hB] at k1 k2
  rw [integral_comp_restrict_inl (g := fun y => F (A *ᵥ y))
      (h.continuous.comp (continuous_mulVec A)),
    integral_comp_restrict_inr (g := fun y => F (B *ᵥ y))
      (h.continuous.comp (continuous_mulVec B))] at k1 k2
  rw [abs_le]; constructor <;> linarith

end Interpolation

/-! ### The shifted smooth maximum composed with a smooth function -/

section SoftMaxComp

variable {p : ℕ} [NeZero p] {β : ℝ} {g g₁ g₂ : ℝ → ℝ}

lemma continuous_softMax (hβ : β ≠ 0) : Continuous (softMax (p := p) β) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_softMax hβ z).continuousAt

lemma hasFDerivAt_softMax_sub (hβ : β ≠ 0) (y z : Fin p → ℝ) :
    HasFDerivAt (fun w => softMax β (w - y)) (∑ k, softMaxWeight β (z - y) k • prj k) z := by
  have := (hasFDerivAt_softMax hβ (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

lemma hasFDerivAt_softMaxWeight_sub (hβ : β ≠ 0) (y z : Fin p → ℝ) (i : Fin p) :
    HasFDerivAt (fun w => softMaxWeight β (w - y) i)
      ((β * softMaxWeight β (z - y) i) •
        (prj i - ∑ k, softMaxWeight β (z - y) k • prj k)) z := by
  have := (hasFDerivAt_softMaxWeight hβ (z - y) i).comp z ((hasFDerivAt_id z).sub_const y)
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

omit [NeZero p] in
/-- The algebraic identity behind `∂ⱼ∂ᵢ(g ∘ F_β) = g''(F_β) πᵢπⱼ + g'(F_β) β wᵢⱼ`. -/
lemma sum_D2_mul_eq (a b : ℝ) (r v : Fin p → ℝ) (i : Fin p) :
    ∑ j, (a * (r i * r j) + b * (β * softMaxW r i j)) * v j
      = b * ((β * r i) * (v i - ∑ k, r k * v k)) + r i * (a * ∑ k, r k * v k) := by
  have key : ∀ j, (a * (r i * r j) + b * (β * softMaxW r i j)) * v j
      = (a * r i - b * β * r i) * (r j * v j) + (if i = j then b * β * r i * v j else 0) := by
    intro j; unfold softMaxW; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- The test function `z ↦ g(F_β(z − y))` has bounded first and second partial derivatives
when `g'` and `g''` are bounded by `M₁` and `M₂`: `∂ᵢ = g'(F_β) πᵢ`,
`∂ⱼ∂ᵢ = g''(F_β) πᵢ πⱼ + g'(F_β) β wᵢⱼ` ([CCK14], proof of Lemma 4.3, p. 1586, with the shift
`y` of [CCK17], p. 2325). -/
-- `compSoftMaxBdd` generalizes `GaussianComparison.softMaxBdd` (the case `g = id`, `y = 0`).
noncomputable def compSoftMaxBdd (hβ : 0 < β) (y : Fin p → ℝ)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) {M₁ M₂ : ℝ}
    (hM₁ : ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∀ t, |g₂ t| ≤ M₂) :
    BddSecondDeriv (fun z : Fin p → ℝ => g (softMax β (z - y))) where
  D1 i z := g₁ (softMax β (z - y)) * softMaxWeight β (z - y) i
  D2 i j z := g₂ (softMax β (z - y)) * (softMaxWeight β (z - y) i * softMaxWeight β (z - y) j)
    + g₁ (softMax β (z - y)) * (β * softMaxW (softMaxWeight β (z - y)) i j)
  C1 := M₁
  C2 := M₂ + M₁ * β
  hasFDerivAt z := by
    refine ((hg _).comp_hasFDerivAt z (hasFDerivAt_softMax_sub hβ.ne' y z)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [Finset.mul_sum, mul_assoc]
  hasFDerivAt_D1 i z := by
    have hA := (hg₁ _).comp_hasFDerivAt z (hasFDerivAt_softMax_sub hβ.ne' y z)
    have hB := hasFDerivAt_softMaxWeight_sub hβ.ne' y z i
    refine (hA.mul hB).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [sum_smul_prj_apply, sum_D2_mul_eq]
    simp [Finset.mul_sum]
  abs_D1_le i z := by
    rw [abs_mul, abs_of_nonneg (softMaxWeight_nonneg β _ i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (softMaxWeight_le_one β _ i)).trans (hM₁ _)
  abs_D2_le i j z := by
    have h0 := softMaxWeight_nonneg β (z - y)
    have h1 := softMaxWeight_le_one β (z - y)
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (h0 i) (h0 j))]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by nlinarith [h0 i, h0 j, h1 i, h1 j])).trans (hM₂ _)
    · rw [abs_mul, abs_mul, abs_of_pos hβ]
      refine mul_le_mul (hM₁ _) ?_ (by positivity) hM₁0
      exact mul_le_of_le_one_right hβ.le (abs_softMaxW_le_one h0 h1 i j)

/-- [CCK14], Lemma 4.3, inequality (18), p. 1586, for the shifted test function:
`∑ᵢⱼ |∂ᵢ∂ⱼ g(F_β(z − y))| ≤ M₂ + 2 M₁ β`. -/
theorem sum_abs_compSoftMaxBdd_D2_le (hβ : 0 < β) (y : Fin p → ℝ)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) {M₁ M₂ : ℝ}
    (hM₁ : ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∀ t, |g₂ t| ≤ M₂) (z : Fin p → ℝ) :
    ∑ i, ∑ j, |(compSoftMaxBdd hβ y hg hg₁ hM₁ hM₂).D2 i j z| ≤ M₂ + 2 * M₁ * β := by
  change ∑ i, ∑ j, |g₂ (softMax β (z - y)) * (softMaxWeight β (z - y) i *
    softMaxWeight β (z - y) j) + g₁ (softMax β (z - y)) *
      (β * softMaxW (softMaxWeight β (z - y)) i j)| ≤ _
  set r := softMaxWeight β (z - y)
  have h0 : ∀ j, 0 ≤ r j := softMaxWeight_nonneg β _
  have h1 : ∑ j, r j = 1 := sum_softMaxWeight β _
  set a := g₁ (softMax β (z - y))
  set b := g₂ (softMax β (z - y))
  have hb : ∀ j k, |b * (r j * r k) + a * (β * softMaxW r j k)|
      ≤ M₂ * (r j * r k) + M₁ * β * |softMaxW r j k| := by
    intro j k
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
      exact mul_le_mul_of_nonneg_right (hM₂ _) (mul_nonneg (h0 j) (h0 k))
    · rw [abs_mul, abs_mul, abs_of_pos hβ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₁ _) hβ.le)
        (abs_nonneg _)
  have hW := sum_abs_softMaxW_le h0 h1
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  calc _ ≤ ∑ j, ∑ k, (M₂ * (r j * r k) + M₁ * β * |softMaxW r j k|) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hb j k
    _ = M₂ * ((∑ j, r j) * ∑ k, r k) + M₁ * β * ∑ j, ∑ k, |softMaxW r j k| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul_sum]
    _ ≤ M₂ + 2 * M₁ * β := by
        rw [h1, mul_one, mul_one]
        nlinarith [mul_nonneg hM₁0 hβ.le]

/-- **Smooth Gaussian comparison for the smooth maximum** ([CCK17], proof of Theorem 4.1,
p. 2342, the display after (39), there derived from the proof of [CCK15], Theorem 1): for
centered Gaussian vectors `X = Aξ`, `Y = Bη` in `ℝᵖ` with `|Σˣⱼₖ − Σʸⱼₖ| ≤ Δ`, and `g` with
`|g'| ≤ M₁`, `|g''| ≤ M₂`,
`|E g(F_β(X − y)) − E g(F_β(Y − y))| ≤ Δ (M₂/2 + β M₁)`.
Deviation: [CCK17] assumes `g ∈ C²(ℝ)`; here `g`, `g'` need only be differentiable with bounded
derivatives `g₁`, `g₂`. -/
theorem abs_integral_comp_softMax_sub_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (hβ : 0 < β) (y : Fin p → ℝ)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) {M₁ M₂ : ℝ}
    (hM₁ : ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∀ t, |g₂ t| ≤ M₂)
    (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ) :
    |∫ x, g (softMax β (A *ᵥ x - y)) ∂gaussPi κ₁ - ∫ x, g (softMax β (B *ᵥ x - y)) ∂gaussPi κ₂|
      ≤ Δ * (M₂ / 2 + β * M₁) := by
  set h := compSoftMaxBdd hβ y hg hg₁ hM₁ hM₂
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  have hK : ∀ z, |∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z|
      ≤ Δ * (M₂ + 2 * M₁ * β) := by
    intro z
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, ∑ j, |(B * B.transpose - A * A.transpose) i j * h.D2 i j z|
        ≤ ∑ i, ∑ j, Δ * |h.D2 i j z| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [Matrix.sub_apply, abs_sub_comm]; exact hΔ i j
      _ = Δ * ∑ i, ∑ j, |h.D2 i j z| := by simp only [Finset.mul_sum]
      _ ≤ Δ * (M₂ + 2 * M₁ * β) :=
          mul_le_mul_of_nonneg_left (sum_abs_compSoftMaxBdd_D2_le hβ y hg hg₁ hM₁ hM₂ z) hΔ0
  have := abs_integral_comp_mulVec_sub_le h A B hK
  calc _ ≤ Δ * (M₂ + 2 * M₁ * β) / 2 := this
    _ = Δ * (M₂ / 2 + β * M₁) := by ring

end SoftMaxComp

/-! ### A smooth step function -/

section Step

lemma deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv smoothTransition t = 0 := by
  rcases not_and_or.1 (show ¬ (0 ≤ t ∧ t ≤ 1) from ht) with h | h
  · have : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with u hu
      exact smoothTransition.zero_of_nonpos hu.le
    rw [this.deriv_eq, deriv_const]
  · have : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with u hu
      exact smoothTransition.one_of_one_le hu.le
    rw [this.deriv_eq, deriv_const]

lemma deriv_deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv (deriv smoothTransition) t = 0 := by
  have : deriv smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
    exact deriv_smoothTransition_eq_zero hu
  rw [this.deriv_eq, deriv_const]

lemma contDiff_smoothTransition : ContDiff ℝ ∞ smoothTransition :=
  smoothTransition.contDiff

lemma contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv smoothTransition) :=
  (contDiff_infty_iff_deriv.1 contDiff_smoothTransition).2

lemma exists_abs_le_of_eq_zero_off {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t ∉ Icc (0 : ℝ) 1, f t = 0) : ∃ C, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [h0 t ht, abs_zero]; exact le_max_right _ _

lemma exists_bound_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ t, |deriv smoothTransition t| ≤ C :=
  exists_abs_le_of_eq_zero_off (contDiff_smoothTransition.continuous_deriv (by simp))
    fun _ ht => deriv_smoothTransition_eq_zero ht

lemma exists_bound_deriv_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ t, |deriv (deriv smoothTransition) t| ≤ C :=
  exists_abs_le_of_eq_zero_off (contDiff_deriv_smoothTransition.continuous_deriv (by simp))
    fun _ ht => deriv_deriv_smoothTransition_eq_zero ht

/-- `sup |s'|` for Mathlib's smooth transition `s = Real.smoothTransition` (a universal constant;
its value is not computed here). -/
noncomputable def stepC₁ : ℝ := exists_bound_deriv_smoothTransition.choose

/-- `sup |s''|` for `s = Real.smoothTransition` (a universal constant, not computed here). -/
noncomputable def stepC₂ : ℝ := exists_bound_deriv_deriv_smoothTransition.choose

lemma stepC₁_nonneg : 0 ≤ stepC₁ := exists_bound_deriv_smoothTransition.choose_spec.1
lemma stepC₂_nonneg : 0 ≤ stepC₂ := exists_bound_deriv_deriv_smoothTransition.choose_spec.1

/-- The smooth step `u ↦ 1 − s((u + c)/e)`: for `e > 0` it equals `1` for `u + c ≤ 0` and `0`
for `u + c ≥ e`; its values lie in `[0, 1]`. The library's choice of smoothing (any `C²` step
works). -/
noncomputable def smoothStep (e c u : ℝ) : ℝ := 1 - smoothTransition ((u + c) / e)

/-- The derivative of `smoothStep e c`. -/
noncomputable def stepD1 (e c u : ℝ) : ℝ := -(deriv smoothTransition ((u + c) / e) / e)

/-- The second derivative of `smoothStep e c`. -/
noncomputable def stepD2 (e c u : ℝ) : ℝ :=
  -(deriv (deriv smoothTransition) ((u + c) / e) / e / e)

lemma hasDerivAt_smoothStep (e c u : ℝ) : HasDerivAt (smoothStep e c) (stepD1 e c u) u := by
  have hs : HasDerivAt smoothTransition (deriv smoothTransition ((u + c) / e)) ((u + c) / e) :=
    ((contDiff_infty_iff_deriv.1 contDiff_smoothTransition).1 _).hasDerivAt
  have := (hs.comp u (((hasDerivAt_id u).add_const c).div_const e)).const_sub 1
  have e1 : smoothStep e c = fun x => 1 - (smoothTransition ∘ fun x => (id x + c) / e) x := rfl
  rw [e1]
  refine this.congr_deriv ?_
  simp only [stepD1]; ring

lemma hasDerivAt_smoothStepD1 (e c u : ℝ) : HasDerivAt (stepD1 e c) (stepD2 e c u) u := by
  have hs : HasDerivAt (deriv smoothTransition)
      (deriv (deriv smoothTransition) ((u + c) / e)) ((u + c) / e) :=
    ((contDiff_infty_iff_deriv.1 contDiff_deriv_smoothTransition).1 _).hasDerivAt
  have := ((hs.comp u (((hasDerivAt_id u).add_const c).div_const e)).div_const e).neg
  convert this using 1
  · funext u; simp [stepD1]
  · simp only [stepD2]; ring

lemma abs_stepD1_le {e : ℝ} (he : 0 < e) (c u : ℝ) : |stepD1 e c u| ≤ stepC₁ / e := by
  rw [stepD1, abs_neg, abs_div, abs_of_pos he]
  exact div_le_div_of_nonneg_right (exists_bound_deriv_smoothTransition.choose_spec.2 _) he.le

lemma abs_stepD2_le {e : ℝ} (he : 0 < e) (c u : ℝ) : |stepD2 e c u| ≤ stepC₂ / e ^ 2 := by
  rw [stepD2, abs_neg, abs_div, abs_div, abs_of_pos he, div_div, ← sq]
  exact div_le_div_of_nonneg_right (exists_bound_deriv_deriv_smoothTransition.choose_spec.2 _)
    (by positivity)

lemma smoothStep_nonneg (e c u : ℝ) : 0 ≤ smoothStep e c u := by
  unfold smoothStep; linarith [smoothTransition.le_one ((u + c) / e)]

lemma smoothStep_le_one (e c u : ℝ) : smoothStep e c u ≤ 1 := by
  unfold smoothStep; linarith [smoothTransition.nonneg ((u + c) / e)]

lemma smoothStep_eq_one {e c u : ℝ} (he : 0 < e) (h : u + c ≤ 0) : smoothStep e c u = 1 := by
  unfold smoothStep
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h he.le)]; ring

lemma smoothStep_eq_zero {e c u : ℝ} (he : 0 < e) (h : e ≤ u + c) : smoothStep e c u = 0 := by
  unfold smoothStep
  rw [smoothTransition.one_of_one_le ((one_le_div he).2 h)]; ring

lemma continuous_smoothStep (e c : ℝ) : Continuous (smoothStep e c) :=
  continuous_const.sub (smoothTransition.continuous.comp
    ((continuous_id.add continuous_const).div_const e))

end Step

/-! ### From smooth comparison to rectangles -/

section Smoothing

variable {p : ℕ} [NeZero p]

/-- **Smoothing step for rectangles** ([CCK17], proof of Lemma 5.1, Step 2, pp. 2330–2331, and
proof of Theorem 4.1, p. 2342). Let `μ`, `ν` be probability measures on `ℝᵖ`, `β, e > 0`, and
`y ∈ ℝᵖ`, `a = β⁻¹ log p + e`. If the smooth functionals `w ↦ smoothStep e c (F_β(w − y))`
have `μ`- and `ν`-integrals within `D` of each other for the two shifts `c = −β⁻¹ log p` and
`c = e`, and `ν` gives mass at most `ρ` to the two rectangle increments
`{w ≤ y + a} \ {w ≤ y}` and `{w ≤ y} \ {w ≤ y − a}`, then
`|μ(w ≤ y) − ν(w ≤ y)| ≤ D + ρ`. No Gaussianity is used: this is the reduction used for the
CLT as well as for the Gaussian comparison and the bootstrap. Only `ν` needs to anti-concentrate.
-/
theorem abs_measureReal_rect_sub_le (μ ν : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (y : Fin p → ℝ) {D ρ : ℝ}
    (hD₁ : |∫ w, smoothStep e (-(Real.log p / β)) (softMax β (w - y)) ∂μ
      - ∫ w, smoothStep e (-(Real.log p / β)) (softMax β (w - y)) ∂ν| ≤ D)
    (hD₂ : |∫ w, smoothStep e e (softMax β (w - y)) ∂μ
      - ∫ w, smoothStep e e (softMax β (w - y)) ∂ν| ≤ D)
    (hρ₁ : ν.real {w | ∀ j, w j ≤ y j + (Real.log p / β + e)}
      - ν.real {w | ∀ j, w j ≤ y j} ≤ ρ)
    (hρ₂ : ν.real {w | ∀ j, w j ≤ y j}
      - ν.real {w | ∀ j, w j ≤ y j - (Real.log p / β + e)} ≤ ρ) :
    |μ.real {w | ∀ j, w j ≤ y j} - ν.real {w | ∀ j, w j ≤ y j}| ≤ D + ρ := by
  set a := Real.log p / β + e
  set S : (Fin p → ℝ) → Set (Fin p → ℝ) := fun y => {w | ∀ j, w j ≤ y j}
  have hS : ∀ y, MeasurableSet (S y) := fun y => measurableSet_le_all y
  set h : ℝ → (Fin p → ℝ) → ℝ := fun c w => smoothStep e c (softMax β (w - y))
  have hcont : ∀ c, Continuous (h c) := fun c =>
    (continuous_smoothStep e c).comp ((continuous_softMax hβ.ne').comp
      (continuous_id.sub continuous_const))
  have hint : ∀ c (m : Measure (Fin p → ℝ)) [IsProbabilityMeasure m], Integrable (h c) m :=
    fun c m _ => Integrable.of_bound (hcont c).aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_nonneg _ _ _)]
        exact smoothStep_le_one _ _ _)
  have hind : ∀ y (m : Measure (Fin p → ℝ)) [IsProbabilityMeasure m],
      Integrable ((S y).indicator (1 : (Fin p → ℝ) → ℝ)) m :=
    fun y m _ => (integrable_const (1 : ℝ)).indicator (hS y)
  have hreal : ∀ y (m : Measure (Fin p → ℝ)),
      m.real (S y) = ∫ w, (S y).indicator (1 : (Fin p → ℝ) → ℝ) w ∂m :=
    fun y m => (integral_indicator_one (hS y)).symm
  have hle : ∀ (f g : (Fin p → ℝ) → ℝ), (∀ w, f w ≤ g w) → ∀ (m : Measure (Fin p → ℝ))
      [IsProbabilityMeasure m], Integrable f m → Integrable g m → ∫ w, f w ∂m ≤ ∫ w, g w ∂m :=
    fun f g hfg m _ hf hg => integral_mono hf hg hfg
  -- the four pointwise comparisons
  set c₁ := -(Real.log p / β)
  have P1 : ∀ w, (S y).indicator 1 w ≤ h c₁ w := by
    intro w
    by_cases hw : w ∈ S y
    · rw [Set.indicator_of_mem hw]
      refine le_of_eq (smoothStep_eq_one he ?_).symm
      have := softMax_le hβ (w - y) (c := 0) fun j => by
        simp only [Pi.sub_apply]; linarith [hw j]
      simp only [c₁]; linarith
    · rw [Set.indicator_of_notMem hw]; exact smoothStep_nonneg _ _ _
  have P2 : ∀ w, h c₁ w ≤ (S (fun j => y j + a)).indicator 1 w := by
    intro w
    by_cases hw : w ∈ S (fun j => y j + a)
    · rw [Set.indicator_of_mem hw]; exact smoothStep_le_one _ _ _
    · rw [Set.indicator_of_notMem hw]
      obtain ⟨j, hj⟩ := not_forall.1 hw
      refine le_of_eq (smoothStep_eq_zero he ?_)
      have := le_softMax hβ (w - y) j
      simp only [Pi.sub_apply] at this
      simp only [c₁, a] at hj ⊢; linarith [not_le.1 hj]
  have P3 : ∀ w, h e w ≤ (S y).indicator 1 w := by
    intro w
    by_cases hw : w ∈ S y
    · rw [Set.indicator_of_mem hw]; exact smoothStep_le_one _ _ _
    · rw [Set.indicator_of_notMem hw]
      obtain ⟨j, hj⟩ := not_forall.1 hw
      refine le_of_eq (smoothStep_eq_zero he ?_)
      have := le_softMax hβ (w - y) j
      simp only [Pi.sub_apply] at this
      linarith [not_le.1 hj]
  have P4 : ∀ w, (S (fun j => y j - a)).indicator 1 w ≤ h e w := by
    intro w
    by_cases hw : w ∈ S (fun j => y j - a)
    · rw [Set.indicator_of_mem hw]
      refine le_of_eq (smoothStep_eq_one he ?_).symm
      have := softMax_le hβ (w - y) (c := -a) fun j => by
        have := hw j; simp only [Pi.sub_apply]; linarith
      simp only [a] at this; linarith
    · rw [Set.indicator_of_notMem hw]; exact smoothStep_nonneg _ _ _
  have hD₁' := abs_le.1 hD₁
  have hD₂' := abs_le.1 hD₂
  have u1 := hle _ _ P1 μ (hind y μ) (hint c₁ μ)
  have u2 := hle _ _ P2 ν (hint c₁ ν) (hind _ ν)
  have l1 := hle _ _ P3 μ (hint e μ) (hind y μ)
  have l2 := hle _ _ P4 ν (hind _ ν) (hint e ν)
  rw [← hreal] at u1 u2 l1 l2
  have r1 := hρ₁
  have r2 := hρ₂
  change ν.real (S (fun j => y j + a)) - ν.real (S y) ≤ ρ at r1
  change ν.real (S y) - ν.real (S (fun j => y j - a)) ≤ ρ at r2
  change |μ.real (S y) - ν.real (S y)| ≤ D + ρ
  rw [abs_le]; constructor <;> linarith

end Smoothing

/-! ### Gaussian comparison for rectangles and maxima -/

section Main

variable {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
  [DecidableEq κ₂]

omit [NeZero p] in
lemma real_map_mulVec_rect {κ : Type*} [Fintype κ] (M : Matrix (Fin p) κ ℝ)
    (y : Fin p → ℝ) :
    ((gaussPi κ).map fun x => M *ᵥ x).real {w | ∀ j, w j ≤ y j}
      = (gaussPi κ).real {x | ∀ j, (M *ᵥ x) j ≤ y j} :=
  map_measureReal_apply (continuous_mulVec M).measurable (measurableSet_le_all y)

/-- **Gaussian comparison for rectangles, explicit form.** Let `X = Aξ`, `Y = Bη` be centered
Gaussian vectors in `ℝᵖ` with `|Σˣⱼₖ − Σʸⱼₖ| ≤ Δ` for all `j, k` (`Σˣ = A Aᵀ`, `Σʸ = B Bᵀ`). For
every `β, e > 0` and `y ∈ ℝᵖ`, if the rectangle increments of `Y` of width
`a = β⁻¹ log p + e` have probability at most `ρ`, then
`|P(X ≤ y) − P(Y ≤ y)| ≤ Δ (c₂ / (2e²) + β c₁ / e) + ρ`,
where `c₁ = stepC₁`, `c₂ = stepC₂` are universal constants (bounds on the first two derivatives
of the smooth step; the library's own constants, not computed). This is [CCK17], proof of
Theorem 4.1, p. 2342 (the display after (39), with `φ = β / log p`), without the optimization
in `β`. Only `Y` is required to anti-concentrate; no lower bound on variances is assumed here. -/
theorem abs_gaussian_rect_sub_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ) {β e : ℝ} (hβ : 0 < β)
    (he : 0 < e) (y : Fin p → ℝ) {ρ : ℝ}
    (hρ : ∀ y' : Fin p → ℝ,
      (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j + (Real.log p / β + e)}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j} ≤ ρ) :
    |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ Δ * (stepC₂ / (2 * e ^ 2) + β * stepC₁ / e) + ρ := by
  set μ := (gaussPi κ₁).map fun x => A *ᵥ x
  set ν := (gaussPi κ₂).map fun x => B *ᵥ x
  have hsm : ∀ c, |∫ w, smoothStep e c (softMax β (w - y)) ∂μ
      - ∫ w, smoothStep e c (softMax β (w - y)) ∂ν|
      ≤ Δ * (stepC₂ / (2 * e ^ 2) + β * stepC₁ / e) := by
    intro c
    have hc : Continuous fun w : Fin p → ℝ => smoothStep e c (softMax β (w - y)) :=
      (continuous_smoothStep e c).comp ((continuous_softMax hβ.ne').comp
        (continuous_id.sub continuous_const))
    rw [integral_map (continuous_mulVec A).measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map (continuous_mulVec B).measurable.aemeasurable hc.aestronglyMeasurable]
    have := abs_integral_comp_softMax_sub_le hβ y (hasDerivAt_smoothStep e c)
      (hasDerivAt_smoothStepD1 e c)
      (abs_stepD1_le he c) (abs_stepD2_le he c) A B hΔ
    calc _ ≤ Δ * (stepC₂ / e ^ 2 / 2 + β * (stepC₁ / e)) := this
      _ = _ := by ring
  have hinc : ∀ y' : Fin p → ℝ, ν.real {w | ∀ j, w j ≤ y' j + (Real.log p / β + e)}
      - ν.real {w | ∀ j, w j ≤ y' j} ≤ ρ := by
    intro y'
    have h1 := real_map_mulVec_rect B fun j => y' j + (Real.log p / β + e)
    have h2 := real_map_mulVec_rect B y'
    beta_reduce at h1
    rw [h1, h2]
    exact hρ y'
  have key := abs_measureReal_rect_sub_le μ ν hβ he y (hsm _) (hsm _) (hinc y)
    (by simpa only [sub_add_cancel] using hinc fun j => y j - (Real.log p / β + e))
  rwa [real_map_mulVec_rect, real_map_mulVec_rect] at key

/-- **Gaussian comparison for rectangles with a free smoothing parameter.** If `log p ≥ 1` and
`Y = Bη` satisfies the linear anti-concentration bound `P(Y ≤ y' + a) − P(Y ≤ y') ≤ L a` for all
`y'` and `a > 0`, then for every `φ > 0`,
`|P(X ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁) Δ log p · φ² + 2L/φ`.
This is [CCK17], p. 2342, the display with `φ = β / log p` (there `L = C √(log p)` by Nazarov's
inequality, Lemma A.1). -/
theorem abs_gaussian_rect_sub_le_of_phi (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    {Δ : ℝ} (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j + a}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j} ≤ L * a)
    {φ : ℝ} (hφ : 0 < φ) (y : Fin p → ℝ) :
    |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁) * (Δ * Real.log p) * φ ^ 2 + 2 * L / φ := by
  have hlp : 0 < Real.log p := by linarith
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  have ha : Real.log p / (φ * Real.log p) + 1 / φ = 2 / φ := by
    field_simp; ring
  have := abs_gaussian_rect_sub_le A B hΔ (β := φ * Real.log p) (e := 1 / φ) (by positivity)
    (by positivity) y (ρ := L * (2 / φ)) (fun y' => by rw [ha]; exact hL y' _ (by positivity))
  refine this.trans ?_
  have e1 : Δ * (stepC₂ / (2 * (1 / φ) ^ 2) + φ * Real.log p * stepC₁ / (1 / φ))
      = Δ * φ ^ 2 * (stepC₂ / 2 + Real.log p * stepC₁) := by
    field_simp
  rw [e1]
  have h2 : stepC₂ / 2 ≤ stepC₂ / 2 * Real.log p :=
    le_mul_of_one_le_right (by linarith [stepC₂_nonneg]) hlog
  have h3 : Δ * φ ^ 2 * (stepC₂ / 2 + Real.log p * stepC₁)
      ≤ Δ * φ ^ 2 * (stepC₂ / 2 * Real.log p + Real.log p * stepC₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ Δ * φ ^ 2 * (stepC₂ / 2 * Real.log p + Real.log p * stepC₁) + L * (2 / φ) := by
        linarith
    _ = _ := by ring

/-- **Gaussian comparison for rectangles, optimized rate.** Under the hypotheses of
`abs_gaussian_rect_sub_le_of_phi` (which force `L ≥ 0`),
`|P(X ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (L² Δ log p)^{1/3}`.
With `L = C √(log p)` (Nazarov's inequality, `GaussianApprox.NazarovInequality`) this is
`C' Δ^{1/3} (log p)^{2/3}`: [CCK17], (39), p. 2342, and Remark 4.1, p. 2319. The general `L`
also covers the union bound `L = p / √(2π b)`
(`GaussianApprox.gaussian_rectangle_increment_le`). -/
theorem abs_gaussian_rect_sub_le_rate (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    {Δ : ℝ} (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j + a}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y' j} ≤ L * a)
    (y : Fin p → ℝ) :
    |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (L ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) := by
  set D := |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
  have hL0 : 0 ≤ L := by
    have h := hL 0 1 one_pos
    have hm : (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ (0 : Fin p → ℝ) j}
        ≤ (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ (0 : Fin p → ℝ) j + 1} :=
      measureReal_mono fun x hx j => (hx j).trans (by simp)
    linarith
  set K₀ := stepC₂ / 2 + stepC₁
  have hK₀ : 0 ≤ K₀ := by have := stepC₁_nonneg; have := stepC₂_nonneg; positivity
  have hlp : 0 < Real.log p := by linarith
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  set X := Δ * Real.log p
  have hX : 0 ≤ X := by positivity
  set u := X ^ (3⁻¹ : ℝ)
  set w := L ^ (3⁻¹ : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hX _
  have hw : 0 ≤ w := Real.rpow_nonneg hL0 _
  have hu3 : u ^ 3 = X := by
    have := Real.rpow_inv_natCast_pow (n := 3) hX (by norm_num); simpa using this
  have hw3 : w ^ 3 = L := by
    have := Real.rpow_inv_natCast_pow (n := 3) hL0 (by norm_num); simpa using this
  have htarget : (L ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) = w ^ 2 * u := by
    rw [mul_assoc, Real.mul_rpow (by positivity) hX, one_div]
    congr 1
    rw [← hw3, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul]
    have := Real.pow_rpow_inv_natCast (x := w ^ 2) (n := 3) (by positivity) (by norm_num)
    simpa using this
  rw [htarget]
  have hb : ∀ δ : ℝ, 0 < δ → D ≤ K₀ * u * (w + δ) ^ 2 + 2 * w ^ 2 * (u + δ) := by
    intro δ hδ
    have hφ : 0 < (w + δ) / (u + δ) := by positivity
    have := abs_gaussian_rect_sub_le_of_phi A B hΔ hlog hL hφ y
    refine this.trans (add_le_add ?_ ?_)
    · change K₀ * X * ((w + δ) / (u + δ)) ^ 2 ≤ K₀ * u * (w + δ) ^ 2
      rw [← hu3, div_pow, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK₀
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : u ^ 2 ≤ (u + δ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ u * (w + δ) ^ 2)]
    · rw [← hw3, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have : w ^ 3 ≤ w ^ 2 * (w + δ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * (u + δ))]
  have hcont : Continuous fun δ : ℝ => K₀ * u * (w + δ) ^ 2 + 2 * w ^ 2 * (u + δ) := by
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hb δ hδ)
  calc D ≤ _ := this
    _ = (K₀ + 2) * (w ^ 2 * u) := by ring

end Main

/-! ### The Gaussian multiplier bootstrap -/

section Bootstrap

variable {n p : ℕ} [NeZero p] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The multiplier matrix `(Xᵢⱼ / √n)ⱼᵢ`: for multipliers `e = (e₁, …, eₙ)`,
`M e = n^{-1/2} ∑ᵢ eᵢ Xᵢ`. Applied to the centered data `Xᵢ − X̄` this is the Gaussian
multiplier statistic `S_n^{eX}` of [CCK17], §4, p. 2318, and `M Mᵀ` is their `Σ̂`. -/
noncomputable def multiplierMatrix (X : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  fun j i => X i j / √n

omit [NeZero p] in
lemma multiplierMatrix_mulVec (X : Fin n → Fin p → ℝ) (e : Fin n → ℝ) (j : Fin p) :
    (multiplierMatrix X *ᵥ e) j = (√n)⁻¹ * ∑ i, e i * X i j := by
  rw [mulVec_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [multiplierMatrix]; ring

omit [NeZero p] in
/-- The conditional covariance of the multiplier statistic is the empirical second-moment matrix
`Σ̂ⱼₖ = n⁻¹ ∑ᵢ Xᵢⱼ Xᵢₖ`. -/
lemma multiplierMatrix_mul_transpose (X : Fin n → Fin p → ℝ) (j k : Fin p) :
    (multiplierMatrix X * (multiplierMatrix X).transpose) j k
      = (n : ℝ)⁻¹ * ∑ i, X i j * X i k := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multiplierMatrix, Matrix.transpose_apply]
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- **Gaussian multiplier bootstrap for rectangles, explicit form** (the reduction
"bootstrap error ≤ comparison bound in `Δ̂`"). Fix data `X₁, …, Xₙ ∈ ℝᵖ` and let
`S^e = n^{-1/2} ∑ᵢ eᵢ Xᵢ` with `e₁, …, eₙ` i.i.d. `N(0,1)` independent of the data; conditional
on the data, `S^e` is centered Gaussian with covariance `Σ̂ = n⁻¹ ∑ᵢ Xᵢ Xᵢᵀ`. If `Y = Bη` has
covariance `Σ = B Bᵀ` with `max |Σ̂ⱼₖ − Σⱼₖ| ≤ Δ̂` and anti-concentrates as in
`abs_gaussian_rect_sub_le_of_phi`, then for every `φ > 0` and `y`,
`|P_e(S^e ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁) Δ̂ log p · φ² + 2L/φ`.
The statement is deterministic in the data; reading it as a statement about the conditional
law given the data uses independence of the multipliers from the data, which is not formalized
here. [CCK17], proof of Theorem 4.1, (39), p. 2342. -/
theorem abs_multiplier_rect_sub_le_of_phi (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ)
    {Δ : ℝ} (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y' j + a}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y' j} ≤ L * a)
    {φ : ℝ} (hφ : 0 < φ) (y : Fin p → ℝ) :
    |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁) * (Δ * Real.log p) * φ ^ 2 + 2 * L / φ := by
  have := abs_gaussian_rect_sub_le_of_phi (multiplierMatrix X) B
    (fun j k => by rw [multiplierMatrix_mul_transpose]; exact hΔ j k) hlog hL hφ y
  simpa only [multiplierMatrix_mulVec] using this

/-- **Gaussian multiplier bootstrap for rectangles, rate form** ([CCK17], Theorem 4.1 with
Remark 4.1, p. 2319, and (39), p. 2342): with `L` as above,
`|P_e(S^e ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (L² Δ̂ log p)^{1/3}`; with Nazarov's
`L = C √(log p)` this is `C' Δ̂^{1/3} (log p)^{2/3}`. On an event `{Δ̂ ≤ Δₙ}` this bounds the
bootstrap error `ρ^{MB}_n(A^{re})`, conditionally on the data. The step from moment conditions
to a high-probability bound on `Δ̂` (Proposition 4.1 / Corollary 4.2) is not formalized. -/
theorem abs_multiplier_rect_sub_le_rate (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ)
    {Δ : ℝ} (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y' j + a}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y' j} ≤ L * a)
    (y : Fin p → ℝ) :
    |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (L ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) := by
  have := abs_gaussian_rect_sub_le_rate (multiplierMatrix X) B
    (fun j k => by rw [multiplierMatrix_mul_transpose]; exact hΔ j k) hlog hL y
  simpa only [multiplierMatrix_mulVec] using this

end Bootstrap

/-! ### Anti-concentration of `Y = Bη` from Gaussian laws -/

section AntiConcentration

variable {κ : Type*} [Fintype κ]

/-- The standard Gaussian product measure `gaussPi κ` is Gaussian in Mathlib's sense. -/
lemma isGaussian_gaussPi : IsGaussian (gaussPi κ) := by
  have h := map_pi_eq_stdGaussian (ι := κ)
  have e : gaussPi κ = (stdGaussian (EuclideanSpace ℝ κ)).map
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℝ)) := by
    rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℝ)) ∘ WithLp.toLp 2) = id := by
      funext x; rfl
    rw [hid, Measure.map_id]
  rw [e]
  infer_instance

/-- The law of `Mξ` is Gaussian. -/
lemma isGaussian_map_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι κ ℝ) :
    IsGaussian ((gaussPi κ).map fun x => M *ᵥ x) := by
  have := isGaussian_gaussPi (κ := κ)
  have e : (fun x : κ → ℝ => M *ᵥ x) = ⇑(Matrix.mulVecLin M).toContinuousLinearMap := by
    funext x; simp
  rw [e]
  infer_instance

/-- `Var (Mξ)ⱼ = ∑ₖ Mⱼₖ² = (M Mᵀ)ⱼⱼ`. -/
lemma variance_mulVec_apply {ι : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : ι) :
    Var[fun x => (M *ᵥ x) j; gaussPi κ] = ∑ k, M j k ^ 2 := by
  have h := variance_sum_pi (μ := fun _ : κ => gaussianReal 0 1)
    (X := fun k (t : ℝ) => M j k * t) (fun k => (memLp_id_gaussianReal 2).const_mul _)
  have e : (∑ k, fun z : κ → ℝ => M j k * z k) = fun x => (M *ᵥ x) j := by
    funext x; simp [mulVec_apply_eq_sum]
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun t : ℝ => M j k * t) = fun t => M j k * id t from rfl, variance_const_mul,
    variance_id_gaussianReal]
  simp

lemma integral_map_mulVec_coord {ι : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : ι) :
    ∫ w, w j ∂((gaussPi κ).map fun x => M *ᵥ x) = 0 := by
  rw [integral_map (continuous_mulVec M).measurable.aemeasurable
    (continuous_apply j).aestronglyMeasurable]
  exact integral_mulVec_apply_eq_zero M j

lemma variance_map_mulVec_coord {ι : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : ι) :
    Var[fun w => w j; (gaussPi κ).map fun x => M *ᵥ x] = ∑ k, M j k ^ 2 := by
  rw [variance_map (continuous_apply j).measurable.aemeasurable
    (continuous_mulVec M).measurable.aemeasurable]
  exact variance_mulVec_apply M j

variable {p : ℕ}

/-- **Union-bound anti-concentration for `Y = Bη`** (the library's own weak substitute for
Nazarov's inequality, via `GaussianApprox.gaussian_rectangle_increment_le`): if every
coordinate variance `∑ₖ Bⱼₖ²` is at least `b > 0`, then `P(Y ≤ y + a) − P(Y ≤ y)
≤ (p / √(2π b)) a`. This makes the hypothesis `hL` of `abs_gaussian_rect_sub_le_rate`
dischargeable without any literature input (with a rate polynomial in `p`). -/
theorem rect_increment_mulVec_le_union (B : Matrix (Fin p) κ ℝ) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) (y : Fin p → ℝ) (a : ℝ) (ha : 0 < a) :
    (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j + a}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j} ≤ p / √(2 * π * b) * a := by
  have := isGaussian_map_mulVec B
  have h := gaussian_rectangle_increment_le ((gaussPi κ).map fun x => B *ᵥ x) hb
    (fun j => by rw [variance_map_mulVec_coord]; exact hvar j) y ha.le
  have h1 := real_map_mulVec_rect B fun j => y j + a
  have h2 := real_map_mulVec_rect B y
  beta_reduce at h1
  rw [h1, h2] at h
  calc _ ≤ (p : ℝ) * (a / √(2 * π * b)) := h
    _ = _ := by ring

/-- **Nazarov anti-concentration for `Y = Bη`**, from the hypothesis
`GaussianApprox.NazarovInequality` ([CCK17], Lemma A.1, p. 2323): for every `b > 0` there is
`C` such that for `p ≥ 3` and `∑ₖ Bⱼₖ² ≥ b` for all `j`,
`P(Y ≤ y + a) − P(Y ≤ y) ≤ C √(log p) · a`. -/
-- The index types are quantified in `Type` (universe 0) because they sit under `∃ C`; the
-- universe-polymorphic statements are `abs_gaussian_rect_sub_le_rate` and its relatives.
theorem rect_increment_mulVec_le_nazarov (hN : NazarovInequality) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ), 3 ≤ p → ∀ (κ : Type) [Fintype κ] (B : Matrix (Fin p) κ ℝ),
      (∀ j, b ≤ ∑ k, B j k ^ 2) → ∀ (y : Fin p → ℝ) (a : ℝ), 0 < a →
        (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j + a}
          - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j} ≤ C * √(Real.log p) * a := by
  obtain ⟨C, hC⟩ := hN b hb
  refine ⟨max C 0, le_max_right _ _, fun p hp κ _ B hvar y a ha => ?_⟩
  have hG := isGaussian_map_mulVec B
  have h := hC p hp _ hG (integral_map_mulVec_coord B)
    (fun j => by rw [variance_map_mulVec_coord]; exact hvar j) y a ha
  have h1 := real_map_mulVec_rect B fun j => y j + a
  have h2 := real_map_mulVec_rect B y
  beta_reduce at h1
  rw [h1, h2] at h
  calc _ ≤ C * a * √(Real.log p) := h
    _ ≤ max C 0 * a * √(Real.log p) := by
        gcongr; exact le_max_left _ _
    _ = _ := by ring

lemma one_le_log_of_three_le {p : ℕ} (hp : 3 ≤ p) : 1 ≤ Real.log p := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- **Gaussian comparison for maxima/rectangles, final form** ([CCK17], (39), p. 2342, and
Remark 4.1, p. 2319), conditional on `NazarovInequality`: for every `b > 0`
there is `C` such that for `p ≥ 3`, centered Gaussian `X = Aξ`, `Y = Bη` in `ℝᵖ` with
`Var Yⱼ ≥ b` for all `j` and `max_{j,k} |Σˣⱼₖ − Σʸⱼₖ| ≤ Δ`,
for every `y`, `|P(X ≤ y) − P(Y ≤ y)| ≤ C (Δ (log p)²)^{1/3} = C Δ^{1/3} (log p)^{2/3}`.
Only `Y` needs variances bounded below; `X` may be degenerate. -/
theorem abs_gaussian_rect_sub_le_nazarov (hN : NazarovInequality) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], 3 ≤ p → ∀ (κ₁ κ₂ : Type) [Fintype κ₁] [Fintype κ₂]
      [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ),
      (∀ j, b ≤ ∑ k, B j k ^ 2) → ∀ Δ : ℝ,
      (∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ) → ∀ y : Fin p → ℝ,
      |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
          - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
        ≤ C * (Δ * Real.log p ^ 2) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := rect_increment_mulVec_le_nazarov hN hb
  refine ⟨(stepC₂ / 2 + stepC₁ + 2) * (C ^ 2) ^ (1 / 3 : ℝ),
    fun p _ hp κ₁ κ₂ _ _ _ _ A B hvar Δ hΔ y => ?_⟩
  have hlog := one_le_log_of_three_le hp
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  have := abs_gaussian_rect_sub_le_rate A B hΔ hlog (L := C * √(Real.log p))
    (hC p hp κ₂ B hvar) y
  refine this.trans (le_of_eq ?_)
  have e : (C * √(Real.log p)) ^ 2 * Δ * Real.log p = C ^ 2 * (Δ * Real.log p ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [e, Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- **Gaussian multiplier bootstrap for rectangles, final form** ([CCK17], Theorem 4.1 and
Remark 4.1, p. 2319), conditional on `NazarovInequality`: for every `b > 0` there is `C` such
that for `p ≥ 3`, data `X₁, …, Xₙ ∈ ℝᵖ`, and `Y = Bη` with `Var Yⱼ ≥ b`,
for every `y`, `|P_e(n^{-1/2} ∑ eᵢ Xᵢ ≤ y) − P(Y ≤ y)| ≤ C (Δ̂ (log p)²)^{1/3}` whenever
`max_{j,k} |n⁻¹ ∑ᵢ XᵢⱼXᵢₖ − Σʸⱼₖ| ≤ Δ̂`. -/
theorem abs_multiplier_rect_sub_le_nazarov (hN : NazarovInequality) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ (n p : ℕ) [NeZero p], 3 ≤ p → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ),
      (∀ j, b ≤ ∑ k, B j k ^ 2) → ∀ Δ : ℝ,
      (∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ) →
      ∀ y : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
          - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
        ≤ C * (Δ * Real.log p ^ 2) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC⟩ := abs_gaussian_rect_sub_le_nazarov hN hb
  refine ⟨C, fun n p _ hp κ _ _ X B hvar Δ hΔ y => ?_⟩
  have := hC p hp (Fin n) κ (multiplierMatrix X) B hvar Δ
    (fun j k => by rw [multiplierMatrix_mul_transpose]; exact hΔ j k) y
  simpa only [multiplierMatrix_mulVec] using this

end AntiConcentration

/-- **Gaussian comparison for rectangles, elementary union-bound form**: with the
union-bound anti-concentration `rect_increment_mulVec_le_union`, for `log p ≥ 1`,
`Var Yⱼ = ∑ₖ Bⱼₖ² ≥ b > 0` and `max |Σˣⱼₖ − Σʸⱼₖ| ≤ Δ`,
`|P(X ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (p² Δ log p / (2π b))^{1/3}`.
The dependence on `p` is polynomial instead of the `(log p)^{2/3}` of [CCK17]; this is the
library's own weaker form. -/
theorem abs_gaussian_rect_sub_le_union {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ) {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * ((p / √(2 * π * b)) ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) :=
  abs_gaussian_rect_sub_le_rate A B hΔ hlog (rect_increment_mulVec_le_union B hb hvar) y

/-- **Gaussian multiplier bootstrap for rectangles, elementary union-bound form**: with
`Σ̂ = n⁻¹ ∑ᵢ XᵢXᵢᵀ`, `max |Σ̂ⱼₖ − Σʸⱼₖ| ≤ Δ̂`, `Var Yⱼ ≥ b > 0` and `log p ≥ 1`,
`|P_e(n^{-1/2} ∑ eᵢ Xᵢ ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (p² Δ̂ log p / (2π b))^{1/3}`
(the library's own weaker, polynomial-in-`p` form). -/
theorem abs_multiplier_rect_sub_le_union {n p : ℕ} [NeZero p] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * ((p / √(2 * π * b)) ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) :=
  abs_multiplier_rect_sub_le_rate X B hΔ hlog (rect_increment_mulVec_le_union B hb hvar) y

/-- Non-vacuity: the unconditional comparison applies to `Y` standard normal in `ℝ³`
(`B = I`, `b = 1`) and any centered Gaussian `X = Aξ`. -/
example {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix (Fin 3) κ ℝ) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - ((1 : Matrix (Fin 3) (Fin 3) ℝ)
      * (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose) i j| ≤ Δ) (y : Fin 3 → ℝ) :
    |(gaussPi κ).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi (Fin 3)).real {x | ∀ j, ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * ((3 / √(2 * π * 1)) ^ 2 * Δ * Real.log 3) ^ (1 / 3 : ℝ) := by
  have := abs_gaussian_rect_sub_le_union A (1 : Matrix (Fin 3) (Fin 3) ℝ) one_pos
    (fun j => by simp [Matrix.one_apply]) hΔ (one_le_log_of_three_le le_rfl) y
  simpa using this


end GaussianComparisonMax
end EmpiricalProcess
