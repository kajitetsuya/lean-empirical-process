/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap

/-!
# Cattaneo, Jansson and Nagasawa (2020): the approximate MSE of `H̃ₙ^MS` (Lemma MS (ii))

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (the estimator `H̃ₙ^MS`,
p. 2212), and its Supplemental Material, Section A.2 (Condition K and Lemma MS, pp. 15–16;
proof of Lemma MS (ii), pp. 18–19).

The data are i.i.d. copies of `z = (y, x₁, x₂)`, `y ∈ Bool` (`2y − 1 = boolSign y`), `x₁ ∈ ℝ`,
`x₂` in a finite-dimensional real inner product space `E` (the paper: `ℝᵈ`). With
`K̇ₕ(a) = K̇(a/h)/h²`, the estimator of `H_MS` is
`H̃^MS(θ) = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′` (`msKernelHess`) at `θ = θ̂ₙ`, and its
leading term is `H̄ₙ^MS = H̃^MS(θ₀)`. Lemma MS (ii) states that, under Condition MS with
`S_F ≥ 3`, `S_M ≥ 4` and Condition K, `H̃ₙ^MS(k, l) = H̄ₙ^MS(k, l) + o_P(hₙ² + 1/√(nhₙ³)) +
O_P(n^{−1/3})`, the `O_P(n^{−1/3})` term not depending on `hₙ`, and
`E[(H̄ₙ^MS(k, l) − H_MS(k, l))²] = hₙ⁴B_kl² + V_kl/(nhₙ³) + o(hₙ⁴ + 1/(nhₙ³))`.

The smoothness is stated through the signed conditional density
`κ(v, t) = E[2y − 1 | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)` (`HasSignedIndexDensity`): a third-order
expansion of `κ(v, ·)` at the band centre `t₀(v) = −⟪v, θ₀⟫` with coefficients `a₁, a₂, a₃` and a
bounded modulus (`MsKappaTaylorThree`). Then `H_MS(u, w) = E[a₁(x₂)⟪x₂, u⟫⟪x₂, w⟫]`
(`a₁ = η_MS`), `B(u, w) = −(1/6) E[a₃(x₂)⟪x₂, u⟫⟪x₂, w⟫] ∫ s³K̇(s) ds` and
`V(u, w) = E[f(x₂, t₀(x₂))(⟪x₂, u⟫⟪x₂, w⟫)²] ∫ K̇²`; with `u = eₖ`, `w = eₗ` these are the
paper's `H_kl^MS`, `B_kl` and `V_kl` (see `MsKappaTaylorThree` for the coefficients in the
paper's notation `F₀^{(i,j)}`).

## Main declarations

* `MsKappaTaylorThree`, `MsKappaTaylorThree.hasDerivAt`, `integral_a1_mul_eq_neg_indexHess`:
  the expansion, and `E[a₁ ⟪x₂, u⟫⟪x₂, w⟫] = −indexHess Q κ′ θ₀ (u, w)`.
* `abs_integral_taylorThree_mul_kernel_sub_le`: the expansion integrated against `K̇`.
* `integral_msKernelWeight_mul_eq`: the mean of an entry at any `θ` through `κ`.
* `eventually_abs_integral_msKernelWeight_mul_sub_le`: the mean of `H̃^MS(θ₀ + δ)` is
  `H_MS + h²B + (linear in δ) + o(h²)` uniformly in `‖δ‖ ≤ C/rₙ` (p. 19, first display).
* `tendsto_pow_three_mul_integral_msKernelWeight_sq`: `h³ E(summand)² → V` (p. 19).
* `integral_sq_sampleAvg_sub_eq`: the mean squared error of an i.i.d. average.
* `tendsto_msKernelHess_mse`: **Lemma MS (ii), the approximate MSE** of `H̄ₙ^MS`.
* `tendsto_measure_msKernelMean_sub_linear`: the expected part of `H̃ₙ^MS − H̄ₙ^MS` is linear
  in `θ̂ₙ − θ₀` with an `hₙ`-free coefficient, up to `o_P(hₙ²)`, under the paper's `nhₙ³ → ∞`.
* `tendsto_measure_msKernelHess_sub_div`: `H̃ₙ^MS − H̄ₙ^MS = o_P(hₙ²)` under `rₙhₙ^{9/2} → ∞`.
* `tendsto_msKernelHess_mse_msVecExample`: non-vacuity, a law with `d = 2` and the biweight
  kernel, with `V = 15/14 > 0`.

## Deviations

* **Smoothness.** Condition MS (i)–(ii) with `S_F ≥ 3` is replaced by the expansion
  `MsKappaTaylorThree` of `κ` at the band centre with a bounded modulus; under Condition MS with
  `S_F ≥ 3` (bounded derivatives and the median condition) this expansion holds, but that
  implication is not formalized. The paper's `S_M ≥ 4` (smoothness of `M_MS`) is not used.
  The conditional density `f` of `x₁` given `x₂` is assumed bounded, jointly measurable and
  continuous at `t₀(x₂)` for almost every `x₂` (for `V`); positivity is not used.
* **Moments.** `E‖x₂‖⁵ < ∞` (the paper: `E‖x₂‖⁶ < ∞`). The fifth moment is needed only for
  the expansion uniform in `δ`; the MSE at `θ₀` uses it only through that expansion at `δ = 0`
  (the bias at `θ₀` alone needs `E‖x₂‖²`, the variance `E‖x₂‖⁴`).
* **Kernel.** Condition K (i)–(ii) are used (`∫ |s|ʲ|K̇(s)| ds < ∞` for `j ≤ 3`, `K̇ ∈ L²`,
  `∫ K̇ = 0`, `∫ sK̇ = −1`, `∫ s²K̇ = 0`); Condition K (iii) enters only the approximation
  `tendsto_measure_msKernelHess_sub_div`.
* **Bandwidth.** The MSE expansion holds for every `hₙ ↓ 0` (the paper's `nhₙ³ → ∞` only makes
  the right side vanish). The approximation `H̃ₙ^MS = H̄ₙ^MS + o_P(hₙ²)` is proved under
  `rₙhₙ^{9/2} → ∞` (for `rₙ = n^{1/3}`: `hₙ ≫ n^{−2/27}`), stronger than the paper's
  `nhₙ³ → ∞` and excluding the AMSE-optimal `hₙ ∝ n^{−1/7}`: the paper bounds the centred
  remainder `R_n^MS = o_P(1/√(nhₙ³))` by Pollard (1989, Theorem 4.2) for the kernel class
  `{K̇ₕ(x₁ + ⟪x₂, θ⟫) x₂x₂′ : ‖θ − θ₀‖ ≤ Cn^{−1/3}}`, which needs a uniform entropy
  (manageability) bound for that class. Condition K (iii) controls the increments only relative
  to `θ₀` (`|K̇(s′) − K̇(s)| ≤ K̄(s)|s′ − s|` with `s` at `θ₀`), which does not give brackets or a
  Lipschitz parametrization. Classes `{K̇(a + b·)}` are of VC type when `K̇` has bounded
  variation, but Condition K (i)–(iii) do not obviously give bounded variation (`K̄ ∈ L²` does
  not give `K̄ ∈ L¹`). The manageability bound is therefore not formalized, and whether it holds
  under Condition K alone is not settled here.

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### A third-order expansion against the kernel derivative -/

section RealLemmas

/-- `(a + b)³ ≤ 4(a³ + b³)` for `a, b ≥ 0`. -/
theorem add_pow_three_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

private lemma integral_four_terms {f g k l : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hk : Integrable k) (hl : Integrable l) (a b c d : ℝ) :
    (∫ s, a * f s + b * g s + c * k s + d * l s) =
      a * (∫ s, f s) + b * (∫ s, g s) + c * (∫ s, k s) + d * ∫ s, l s := by
  have i1 : Integrable (fun s => a * f s + b * g s) := (hf.const_mul a).add (hg.const_mul b)
  have i2 : Integrable (fun s => a * f s + b * g s + c * k s) := i1.add (hk.const_mul c)
  rw [integral_add i2 (hl.const_mul d), integral_add i1 (hk.const_mul c),
    integral_add (hf.const_mul a) (hg.const_mul b)]
  simp only [integral_const_mul]

/-- **Kernel moments of a cubic**: if `∫ K̇ = 0`, `∫ s K̇(s) ds = −1`, `∫ s² K̇(s) ds = 0` and
`μ₃ = ∫ s³ K̇(s) ds`, then for `h ≠ 0`
`h⁻¹ ∫ p(d + hs) K̇(s) ds = −a₁ − a₂ d − a₃ d²/2 + a₃ h² μ₃/6`, where
`p(w) = a₀ + a₁ w + a₂ w²/2 + a₃ w³/6`. -/
theorem integral_cubic_mul_kernel {Kd : ℝ → ℝ} (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKdu2 : Integrable fun s => s ^ 2 * Kd s)
    (hKdu3 : Integrable fun s => s ^ 3 * Kd s) (hK0 : ∫ s, Kd s = 0)
    (hK1 : ∫ s, s * Kd s = -1) (hK2 : ∫ s, s ^ 2 * Kd s = 0) (a0 a1 a2 a3 d : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    (∫ s, (a0 + a1 * (d + h * s) + a2 * (d + h * s) ^ 2 / 2 + a3 * (d + h * s) ^ 3 / 6) *
        Kd s) / h =
      -a1 - a2 * d - a3 * d ^ 2 / 2 + a3 * h ^ 2 * (∫ s, s ^ 3 * Kd s) / 6 := by
  set α0 := a0 + a1 * d + a2 * d ^ 2 / 2 + a3 * d ^ 3 / 6
  set α1 := a1 * h + a2 * d * h + a3 * d ^ 2 * h / 2
  set α2 := a2 * h ^ 2 / 2 + a3 * d * h ^ 2 / 2
  set α3 := a3 * h ^ 3 / 6
  have e : ∀ s, (a0 + a1 * (d + h * s) + a2 * (d + h * s) ^ 2 / 2 + a3 * (d + h * s) ^ 3 / 6) *
      Kd s = α0 * Kd s + α1 * (s * Kd s) + α2 * (s ^ 2 * Kd s) + α3 * (s ^ 3 * Kd s) := by
    intro s; ring
  simp_rw [e]
  rw [integral_four_terms hKd1 hKdu hKdu2 hKdu3 α0 α1 α2 α3, hK0, hK1, hK2]
  field_simp
  ring

/-- **A third-order expansion against the kernel derivative**: if
`|φ(c + w) − (φ(c) + a₁w + a₂w²/2 + a₃w³/6)| ≤ ω(|w|)|w|³` for all `w`, with `0 ≤ ω ≤ M`
measurable and nondecreasing on `[0, ∞)`, and `K̇` has the moments of Condition K (ii), then for
`h > 0` and all `d`
`|h⁻¹ ∫ φ(c + d + hs) K̇(s) ds − (−a₁ − a₂d − a₃d²/2 + a₃h²μ₃/6)|
  ≤ 4M|d|³ h⁻¹ ∫|K̇| + 4h² ∫ ω(|d| + h|s|) |s|³ |K̇(s)| ds`. -/
theorem abs_integral_taylorThree_mul_kernel_sub_le {φ : ℝ → ℝ} (hφm : Measurable φ)
    {c a1 a2 a3 M : ℝ} {ω : ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ τ, 0 ≤ ω τ)
    (hωM : ∀ τ, ω τ ≤ M) (hωmono : MonotoneOn ω (Ici 0))
    (hexp : ∀ w, |φ (c + w) - (φ c + a1 * w + a2 * w ^ 2 / 2 + a3 * w ^ 3 / 6)| ≤
      ω |w| * |w| ^ 3)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKdu2 : Integrable fun s => s ^ 2 * Kd s)
    (hKdu3 : Integrable fun s => s ^ 3 * Kd s) (hK0 : ∫ s, Kd s = 0)
    (hK1 : ∫ s, s * Kd s = -1) (hK2 : ∫ s, s ^ 2 * Kd s = 0) {h : ℝ} (hh : 0 < h) (d : ℝ) :
    Integrable (fun s => φ (c + d + h * s) * Kd s) ∧
    |(∫ s, φ (c + d + h * s) * Kd s) / h -
        (-a1 - a2 * d - a3 * d ^ 2 / 2 + a3 * h ^ 2 * (∫ s, s ^ 3 * Kd s) / 6)| ≤
      4 * M * |d| ^ 3 / h * (∫ s, |Kd s|) +
        4 * h ^ 2 * ∫ s, ω (|d| + h * |s|) * (|s| ^ 3 * |Kd s|) := by
  have hM : 0 ≤ M := (hω0 0).trans (hωM 0)
  set p : ℝ → ℝ := fun w => φ c + a1 * w + a2 * w ^ 2 / 2 + a3 * w ^ 3 / 6 with hp
  set R : ℝ → ℝ := fun w => φ (c + w) - p w with hR
  have hpm : Measurable p := by fun_prop
  have hRm : Measurable R := (hφm.comp (measurable_const.add measurable_id)).sub hpm
  have hpt : ∀ s, |R (d + h * s)| ≤
      4 * M * |d| ^ 3 + 4 * h ^ 3 * (ω (|d| + h * |s|) * |s| ^ 3) := by
    intro s
    have h1 := hexp (d + h * s)
    have hle : |d + h * s| ≤ |d| + h * |s| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos hh]
    have hω1 : ω |d + h * s| ≤ ω (|d| + h * |s|) :=
      hωmono (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (by positivity)) hle
    have hc := add_pow_three_le_four_mul (abs_nonneg d) (by positivity : 0 ≤ h * |s|)
    calc |R (d + h * s)| ≤ ω |d + h * s| * |d + h * s| ^ 3 := by
          simpa [hR, hp, add_assoc] using h1
      _ ≤ ω (|d| + h * |s|) * (|d| + h * |s|) ^ 3 :=
          mul_le_mul hω1 (pow_le_pow_left₀ (abs_nonneg _) hle 3) (by positivity) (hω0 _)
      _ ≤ ω (|d| + h * |s|) * (4 * (|d| ^ 3 + (h * |s|) ^ 3)) :=
          mul_le_mul_of_nonneg_left hc (hω0 _)
      _ = 4 * ω (|d| + h * |s|) * |d| ^ 3 + 4 * h ^ 3 * (ω (|d| + h * |s|) * |s| ^ 3) := by
          ring
      _ ≤ 4 * M * |d| ^ 3 + 4 * h ^ 3 * (ω (|d| + h * |s|) * |s| ^ 3) := by
          gcongr; exact hωM _
  have hωsm : Measurable fun s => ω (|d| + h * |s|) :=
    hωm.comp (measurable_const.add (measurable_const.mul continuous_abs.measurable))
  have hG2 : Integrable fun s => ω (|d| + h * |s|) * (|s| ^ 3 * |Kd s|) := by
    refine (hKdu3.abs.const_mul M).mono' (hωsm.mul (((continuous_abs.measurable).pow_const 3).mul
      (continuous_abs.measurable.comp hKdm))).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hω0 (|d| + h * |s|); positivity), abs_mul,
      abs_pow]
    exact mul_le_mul_of_nonneg_right (hωM _) (by positivity)
  have hG : Integrable fun s => (4 * M * |d| ^ 3) * |Kd s| +
      4 * h ^ 3 * (ω (|d| + h * |s|) * (|s| ^ 3 * |Kd s|)) :=
    (hKd1.abs.const_mul _).add (hG2.const_mul _)
  have hRK : Integrable fun s => R (d + h * s) * Kd s := by
    refine hG.mono' ((hRm.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
      hKdm).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |R (d + h * s)| * |Kd s|
        ≤ (4 * M * |d| ^ 3 + 4 * h ^ 3 * (ω (|d| + h * |s|) * |s| ^ 3)) * |Kd s| :=
          mul_le_mul_of_nonneg_right (hpt s) (abs_nonneg _)
      _ = _ := by ring
  have hpK : Integrable fun s => p (d + h * s) * Kd s := by
    have e : (fun s => p (d + h * s) * Kd s) = fun s =>
        (φ c + a1 * d + a2 * d ^ 2 / 2 + a3 * d ^ 3 / 6) * Kd s +
          (a1 * h + a2 * d * h + a3 * d ^ 2 * h / 2) * (s * Kd s) +
          (a2 * h ^ 2 / 2 + a3 * d * h ^ 2 / 2) * (s ^ 2 * Kd s) +
          (a3 * h ^ 3 / 6) * (s ^ 3 * Kd s) := by
      funext s; simp only [hp]; ring
    rw [e]
    exact (((hKd1.const_mul _).add (hKdu.const_mul _)).add (hKdu2.const_mul _)).add
      (hKdu3.const_mul _)
  have hsplit : ∀ s, φ (c + d + h * s) * Kd s = p (d + h * s) * Kd s + R (d + h * s) * Kd s :=
    fun s => by simp only [hR, add_assoc]; ring
  have hint : Integrable fun s => φ (c + d + h * s) * Kd s := by
    simp_rw [hsplit]; exact hpK.add hRK
  refine ⟨hint, ?_⟩
  have hpoly := integral_cubic_mul_kernel hKd1 hKdu hKdu2 hKdu3 hK0 hK1 hK2 (φ c) a1 a2 a3 d
    hh.ne'
  have hpoly' : (∫ s, p (d + h * s) * Kd s) / h =
      -a1 - a2 * d - a3 * d ^ 2 / 2 + a3 * h ^ 2 * (∫ s, s ^ 3 * Kd s) / 6 := by
    rw [← hpoly]
  simp_rw [hsplit]
  rw [integral_add hpK hRK, add_div, hpoly', add_sub_cancel_left, abs_div, abs_of_pos hh,
    div_le_iff₀ hh]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∫ s, |R (d + h * s) * Kd s| ≤ ∫ s, ((4 * M * |d| ^ 3) * |Kd s| +
      4 * h ^ 3 * (ω (|d| + h * |s|) * (|s| ^ 3 * |Kd s|))) := by
    refine integral_mono hRK.abs hG fun s => ?_
    rw [abs_mul]
    calc |R (d + h * s)| * |Kd s|
        ≤ (4 * M * |d| ^ 3 + 4 * h ^ 3 * (ω (|d| + h * |s|) * |s| ^ 3)) * |Kd s| :=
          mul_le_mul_of_nonneg_right (hpt s) (abs_nonneg _)
      _ = _ := by ring
  refine hb.trans (le_of_eq ?_)
  rw [integral_add (hKd1.abs.const_mul _) (hG2.const_mul _), integral_const_mul,
    integral_const_mul]
  field_simp

end RealLemmas

/-! ### The mean of an entry through the signed density -/

section Mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `|⟪v, u⟫⟪v, w⟫| ≤ ‖v‖²‖u‖‖w‖`. -/
theorem abs_inner_mul_inner_le (v u w : E) : |⟪v, u⟫ * ⟪v, w⟫| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := by
  rw [abs_mul]
  calc |⟪v, u⟫| * |⟪v, w⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
        mul_le_mul (abs_real_inner_le_norm v u) (abs_real_inner_le_norm v w) (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

omit [InnerProductSpace ℝ E] in
/-- Lower powers of the norm are integrable under a finite measure. -/
theorem integrable_norm_pow_of_integrable_norm_pow {Q : Measure E} [IsFiniteMeasure Q] {m k : ℕ}
    (hkm : k ≤ m)
    (hm : Integrable (fun v => ‖v‖ ^ m) Q) : Integrable (fun v => ‖v‖ ^ k) Q := by
  refine (hm.add (integrable_const 1)).mono' ((continuous_norm.measurable.pow_const k)
    |>.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases le_total ‖v‖ 1 with h1 | h1
  · have : ‖v‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg v) h1
    have : 0 ≤ ‖v‖ ^ m := by positivity
    show ‖v‖ ^ k ≤ ‖v‖ ^ m + 1
    linarith
  · have : ‖v‖ ^ k ≤ ‖v‖ ^ m := pow_le_pow_right₀ h1 hkm
    show ‖v‖ ^ k ≤ ‖v‖ ^ m + 1
    linarith

/-- **The mean of an entry of the kernel Hessian estimator at any `θ`** (Supplemental Material,
p. 17): with the signed conditional density `κ` of `HasSignedIndexDensity`,
`E[(2y − 1) K̇ₕ(x₁ + ⟪x₂, θ⟫) ⟪x₂, u⟫⟪x₂, w⟫]
  = E[h⁻¹ ∫ κ(x₂, −⟪x₂, θ⟫ + hs) K̇(s) ds ⟪x₂, u⟫⟪x₂, w⟫]`,
the second expectation over the law `Q` of `x₂`. -/
theorem integral_msKernelWeight_mul_eq {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P) {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) {Bκ : ℝ} (hκB : ∀ v t, |κ v t| ≤ Bκ)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd) {h : ℝ} (hn : 0 < h)
    (θ u w : E) :
    ∫ z, msKernelWeight Kd h θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P =
      ∫ v, (∫ s, κ v (-⟪v, θ⟫ + h * s) * Kd s) / h * (⟪v, u⟫ * ⟪v, w⟫)
        ∂(P.map fun z : Bool × ℝ × E => z.2.2) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hi0 : Measurable fun v : E => ⟪v, θ⟫ :=
    (continuous_id.inner continuous_const).measurable
  set cuw : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, w⟫ with hcuw
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := fun v => abs_inner_mul_inner_le v u w
  set A : E → ℝ := fun v => (∫ s, κ v (-⟪v, θ⟫ + h * s) * Kd s) / h with hA
  have hAm : Measurable A := by
    have hj : Measurable (Function.uncurry fun v s => κ v (-⟪v, θ⟫ + h * s) * Kd s) := by
      refine (hκm.comp (measurable_fst.prodMk ((hi0.comp measurable_fst).neg.add
        (measurable_const.mul measurable_snd)))).mul (hKdm.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable.div_const _
  set g : E × ℝ → ℝ := fun p => cuw p.1 / h ^ 2 * Kd ((p.2 + ⟪p.1, θ⟫) / h) with hg
  have hgm : Measurable g := (hcm.comp measurable_fst).div_const _ |>.mul
    (hKdm.comp ((measurable_snd.add (hi0.comp measurable_fst)).div_const _))
  have hlhs : ∀ z : Bool × ℝ × E, msKernelWeight Kd h θ z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) =
      boolSign z.1 * g (z.2.2, z.2.1) := fun z => by
    simp only [msKernelWeight, hg, hcuw]
    ring
  have hFi : Integrable (fun z : Bool × ℝ × E => cuw z.2.2 / h ^ 2) P := by
    refine ((hx2.mul_const (‖u‖ * ‖w‖)).div_const (h ^ 2)).mono'
      ((hcm.comp hx2m).div_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
    exact div_le_div_of_nonneg_right (hcb _) (by positivity)
  have hgi : Integrable (fun z : Bool × ℝ × E => g (z.2.2, z.2.1)) P :=
    integrable_kernel_mul hd hB hfB (hcm.div_const _) hFi hKdm hKd1 θ hn
  have hKt : ∀ a : ℝ, Integrable fun t => Kd ((t + a) / h) := fun a =>
    (hKd1.comp_div hn.ne').comp_add_right a
  have hgκ : ∀ v : E, Integrable fun t => g (v, t) * κ v t := by
    intro v
    refine (((hKt ⟪v, θ⟫).const_mul (cuw v / h ^ 2)).abs.mul_const Bκ).mono'
      ((hgm.comp (measurable_const.prodMk measurable_id)).mul
        (hκm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
  have hint_abs : ∀ v : E, ∫ t, |g (v, t) * κ v t| ≤
      |cuw v| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
    intro v
    have hb : ∫ t, |cuw v / h ^ 2 * Kd ((t + ⟪v, θ⟫) / h)| * Bκ =
        |cuw v| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
      rw [integral_mul_const, integral_eq_mul_integral_affine _ hn (-⟪v, θ⟫)]
      have e : ∀ s, |cuw v / h ^ 2 * Kd ((-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h)| =
          |cuw v| / h ^ 2 * |Kd s| := fun s => by
        rw [show (-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h = s by field_simp; ring, abs_mul,
          abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
      simp_rw [e]
      rw [integral_const_mul]
      ring
    rw [← hb]
    refine integral_mono (hgκ v).abs (((hKt _).const_mul _).abs.mul_const _) fun t => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
  have hgκi : Integrable (fun z : Bool × ℝ × E => ∫ t, |g (z.2.2, t) * κ z.2.2 t|) P := by
    have hjm : Measurable (Function.uncurry fun (z : Bool × ℝ × E) t =>
        |g (z.2.2, t) * κ z.2.2 t|) :=
      continuous_abs.measurable.comp
        ((hgm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)).mul
          (hκm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)))
    refine ((hx2.mul_const (‖u‖ * ‖w‖ / h ^ 2 * Bκ * (h * ∫ s, |Kd s|)))).mono'
      hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => abs_nonneg _)]
    refine (hint_abs _).trans (le_of_eq_of_le rfl ?_)
    have hBκ : 0 ≤ Bκ := (abs_nonneg _).trans (hκB 0 0)
    have hI : 0 ≤ h * ∫ s, |Kd s| := mul_nonneg hn.le (integral_nonneg fun s => abs_nonneg _)
    calc |cuw z.2.2| / h ^ 2 * Bκ * (h * ∫ s, |Kd s|)
        ≤ ‖z.2.2‖ ^ 2 * (‖u‖ * ‖w‖) / h ^ 2 * Bκ * (h * ∫ s, |Kd s|) := by
          gcongr; exact hcb _
      _ = _ := by ring
  have hext := HasSignedIndexDensity.integral_eq_of_integrable hκ
    ((measurable_of_countable boolSign).comp measurable_fst) (fun z => (abs_boolSign z.1).le)
    (measurable_fst.comp measurable_snd) hx2m hκm hgm hgi
    (Eventually.of_forall fun z => hgκ z.2.2) hgκi
  have hinner : ∀ v : E, ∫ t, g (v, t) * κ v t = A v * cuw v := by
    intro v
    rw [integral_eq_mul_integral_affine _ hn (-⟪v, θ⟫)]
    have e1 : ∀ s, g (v, -⟪v, θ⟫ + h * s) * κ v (-⟪v, θ⟫ + h * s) =
        cuw v / h ^ 2 * (κ v (-⟪v, θ⟫ + h * s) * Kd s) := fun s => by
      simp only [hg]
      rw [show (-⟪v, θ⟫ + h * s + ⟪v, θ⟫) / h = s by field_simp; ring]
      ring
    simp_rw [e1]
    rw [integral_const_mul]
    simp only [hA]
    field_simp
  rw [integral_congr_ae (Eventually.of_forall hlhs), hext]
  simp_rw [hinner]
  rw [hQ]
  exact (integral_map hx2m.aemeasurable (hAm.mul hcm).aestronglyMeasurable).symm

end Mean

/-! ### The third-order expansion of the signed density and the bias -/

section Bias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **A third-order expansion of the signed conditional density at the band centre**, the
smoothness used for Lemma MS (ii): for `Q`-almost every `v`, with `t₀(v) = −⟪v, θ₀⟫`,
`|κ(v, t₀ + w) − (κ(v, t₀) + a₁(v) w + a₂(v) w²/2 + a₃(v) w³/6)| ≤ ω(v, |w|) |w|³` for all `w`,
where the coefficients are measurable and bounded by `M`, and the modulus `ω` is jointly
measurable, `0 ≤ ω ≤ M`, nondecreasing in `τ ≥ 0`, and `ω(v, τ) → 0` as `τ ↓ 0` for
`Q`-almost every `v`.

With `κ(v, t) = (1 − 2F_{u|x₁x₂}(−t − ⟪v, θ₀⟫ | t, v)) f_{x₁|x₂}(t | v)`, the coefficients are
`aⱼ(v) = ∂ₜʲκ(v, t₀)`: `a₁ = η_MS = −2F₀^{(1,1)}`, `a₂ = −2F₀^{(2,1)} − 4F₀^{(1,2)}` and
`a₃ = −2F₀^{(3,1)} − 6F₀^{(2,2)} − 6F₀^{(1,3)}` in the notation `F₀^{(i,j)}` of the Supplemental
Material (p. 15; the median condition gives `F₀^{(0,j)} = f^{(j−1)}/2` and kills the terms with
`i = 0`). Under Condition MS (i)–(ii) with `S_F ≥ 3` (bounded derivatives) the expansion
holds with a bounded modulus that tends to zero; that implication is not formalized here. The
median condition is essential: with `S_F = 3`, `κ(v, ·)` is in general only `C²` (its factor
`f_{x₁|x₂}` is only `C²`), and the third-order expansion holds because the other factor
`1 − 2F_{u|x₁x₂}(−(t − t₀) | t, v)` vanishes at `t = t₀`. -/
structure MsKappaTaylorThree (Q : Measure E) (κ : E → ℝ → ℝ) (θ0 : E) (a1 a2 a3 : E → ℝ)
    (ω : E → ℝ → ℝ) (M : ℝ) : Prop where
  measurable_a1 : Measurable a1
  measurable_a2 : Measurable a2
  measurable_a3 : Measurable a3
  measurable_ω : Measurable (Function.uncurry ω)
  abs_a1_le : ∀ v, |a1 v| ≤ M
  abs_a2_le : ∀ v, |a2 v| ≤ M
  abs_a3_le : ∀ v, |a3 v| ≤ M
  ω_nonneg : ∀ v τ, 0 ≤ ω v τ
  ω_le : ∀ v τ, ω v τ ≤ M
  ω_mono : ∀ v, MonotoneOn (ω v) (Ici 0)
  tendsto_ω : ∀ᵐ v ∂Q, Tendsto (ω v) (𝓝[≥] 0) (𝓝 0)
  expansion : ∀ᵐ v ∂Q, ∀ w, |κ v (-⟪v, θ0⟫ + w) -
    (κ v (-⟪v, θ0⟫) + a1 v * w + a2 v * w ^ 2 / 2 + a3 v * w ^ 3 / 6)| ≤ ω v |w| * |w| ^ 3

omit [BorelSpace E] in
theorem MsKappaTaylorThree.nonneg {Q : Measure E} {κ : E → ℝ → ℝ} {θ0 : E} {a1 a2 a3 : E → ℝ}
    {ω : E → ℝ → ℝ} {M : ℝ} (hT : MsKappaTaylorThree Q κ θ0 a1 a2 a3 ω M) : 0 ≤ M :=
  (hT.ω_nonneg 0 0).trans (hT.ω_le 0 0)

/-- **The mean of `H̃^MS(θ₀ + δ)`, uniformly in `‖δ‖ ≤ C/rₙ`** (Supplemental Material, p. 19,
first display of the proof of Lemma MS (ii)): under a third-order expansion of `κ`
(`MsKappaTaylorThree`) and Condition K (i)–(ii),
`E[(2y − 1) K̇ₕ(x₁ + ⟪x₂, θ₀ + δ⟫) ⟪x₂, u⟫⟪x₂, w⟫]
  = −E[a₁ ⟪x₂, u⟫⟪x₂, w⟫] + E[a₂ ⟪x₂, δ⟫⟪x₂, u⟫⟪x₂, w⟫] + h² μ₃/6 E[a₃ ⟪x₂, u⟫⟪x₂, w⟫] + o(h²)`
uniformly over `‖δ‖ ≤ C/rₙ`, when `hₙ → 0` and `rₙhₙ → ∞` (for `rₙ = n^{1/3}`: `nhₙ³ → ∞`).
Here `μ₃ = ∫ s³ K̇(s) ds`. In the paper's notation (with the minus sign of `H̃^MS`) this is
`H̆ₙ^MS(θ₀ + δ) = H_MS + hₙ²B + 4E[F₀^{(1,2)} x₂x₂′ x₂′δ] + 2E[F₀^{(2,1)} x₂x₂′ x₂′δ] + o(hₙ²)`;
the `δ = 0` case is the bias expansion `E H̄ₙ^MS − H_MS = hₙ²B + o(hₙ²)`.

Conditions: as in `tendsto_integral_msKernelWeight_mul` for the representation (bounded
conditional density of `x₁`, `|κ| ≤ B_κ`), with `E‖x₂‖⁵ < ∞` (the paper: `E‖x₂‖⁶ < ∞`) and the
kernel moments `∫ sʲ |K̇(s)| ds < ∞` for `j ≤ 3`, `∫ K̇ = 0`, `∫ s K̇ = −1`, `∫ s² K̇ = 0`
(Condition K (i)–(ii)). -/
theorem eventually_abs_integral_msKernelWeight_mul_sub_le {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx5 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 5) P)
    {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) {Bκ : ℝ} (hκB : ∀ v t, |κ v t| ≤ Bκ)
    {θ0 : E} {a1 a2 a3 : E → ℝ} {ω : E → ℝ → ℝ} {M : ℝ}
    (hT : MsKappaTaylorThree (P.map fun z : Bool × ℝ × E => z.2.2) κ θ0 a1 a2 a3 ω M)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKdu2 : Integrable fun s => s ^ 2 * Kd s)
    (hKdu3 : Integrable fun s => s ^ 3 * Kd s) (hK0 : ∫ s, Kd s = 0)
    (hK1 : ∫ s, s * Kd s = -1) (hK2 : ∫ s, s ^ 2 * Kd s = 0)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hrh : Tendsto (fun n => r n * h n) atTop atTop) {C : ℝ} (hC : 0 ≤ C) (u w : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ δ : E, ‖δ‖ ≤ C / r n →
      |∫ z, msKernelWeight Kd (h n) (θ0 + δ) z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P -
        (-(∫ v, a1 v * (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E => z.2.2)) +
          (∫ v, a2 v * ⟪v, δ⟫ * (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E => z.2.2)) +
          h n ^ 2 * (∫ s, s ^ 3 * Kd s) / 6 *
            ∫ v, a3 v * (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E => z.2.2))| ≤
        ε * h n ^ 2 := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have hM := hT.nonneg
  have hQ5 : Integrable (fun v : E => ‖v‖ ^ 5) Q :=
    (integrable_map_measure (by fun_prop) hx2m.aemeasurable).2 hx5
  have hQk : ∀ k, k ≤ 5 → Integrable (fun v : E => ‖v‖ ^ k) Q := fun k hk =>
    integrable_norm_pow_of_integrable_norm_pow hk hQ5
  have hx2P : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P :=
    (integrable_map_measure (f := fun z : Bool × ℝ × E => z.2.2) (g := fun v : E => ‖v‖ ^ 2)
      (by fun_prop) hx2m.aemeasurable).1 (hQk 2 (by norm_num))
  set cuw : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, w⟫ with hcuw
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  set cu := ‖u‖ * ‖w‖ with hcu
  have hcu0 : 0 ≤ cu := by positivity
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * cu := fun v => abs_inner_mul_inner_le v u w
  set I0 := ∫ s, |Kd s| with hI0
  have hI0n : 0 ≤ I0 := integral_nonneg fun s => abs_nonneg _
  set I3 := ∫ s, |s| ^ 3 * |Kd s| with hI3
  have hKa3 : Integrable fun s => |s| ^ 3 * |Kd s| := by
    refine hKdu3.abs.congr (Eventually.of_forall fun s => ?_)
    simp [abs_mul, abs_pow]
  set μ3 := ∫ s, s ^ 3 * Kd s with hμ3
  set m4 := ∫ v, ‖v‖ ^ 4 ∂Q with hm4
  set m5 := ∫ v, ‖v‖ ^ 5 ∂Q with hm5
  -- `rₙ → ∞`
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hrh
    filter_upwards [hrh.eventually_ge_atTop 0, hh.eventually (gt_mem_nhds one_pos)] with n h1 h2
    have hn := hh0 n
    refine (le_div_self h1 hn h2.le).trans (le_of_eq ?_)
    field_simp
  -- the modulus term
  set J : ℕ → E → ℝ := fun n v =>
    ∫ s, ω v (‖v‖ * C / r n + h n * |s|) * (|s| ^ 3 * |Kd s|) with hJ
  have hJm : ∀ n, Measurable (J n) := by
    intro n
    have hj : Measurable (Function.uncurry fun (v : E) (s : ℝ) =>
        ω v (‖v‖ * C / r n + h n * |s|) * (|s| ^ 3 * |Kd s|)) := by
      refine (hT.measurable_ω.comp (measurable_fst.prodMk ((((continuous_norm.measurable.comp
        measurable_fst).mul_const C).div_const _).add (measurable_const.mul
          (continuous_abs.measurable.comp measurable_snd))))).mul ?_
      exact ((continuous_abs.measurable.comp measurable_snd).pow_const 3).mul
        (continuous_abs.measurable.comp (hKdm.comp measurable_snd))
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have hωint : ∀ v (g : ℝ → ℝ), Measurable g →
      Integrable fun s => ω v (g s) * (|s| ^ 3 * |Kd s|) := by
    intro v g hg
    refine (hKa3.const_mul M).mono' ((hT.measurable_ω.comp (measurable_const.prodMk hg)).mul
      (((continuous_abs.measurable).pow_const 3).mul
        (continuous_abs.measurable.comp hKdm))).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    have h0 := hT.ω_nonneg v (g s)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hT.ω_le v (g s)) (by positivity)
  have hJb : ∀ n v, 0 ≤ J n v ∧ J n v ≤ M * I3 := by
    intro n v
    refine ⟨integral_nonneg fun s => mul_nonneg (hT.ω_nonneg _ _) (by positivity), ?_⟩
    rw [hI3, ← integral_const_mul]
    refine integral_mono (hωint v _ (by fun_prop)) (hKa3.const_mul M) fun s => ?_
    exact mul_le_mul_of_nonneg_right (hT.ω_le _ _) (by positivity)
  have hJt : Tendsto (fun n => ∫ v, ‖v‖ ^ 2 * J n v ∂Q) atTop (𝓝 0) := by
    have h0 : ∫ v, ‖v‖ ^ 2 * (0 : ℝ) ∂Q = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖ ^ 2 * (M * I3))
      (fun n => ((continuous_norm.measurable.pow_const 2).mul (hJm n)).aestronglyMeasurable)
      ((hQk 2 (by norm_num)).mul_const _) (fun n => Eventually.of_forall fun v => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (hJb n v).1]
      exact mul_le_mul_of_nonneg_left (hJb n v).2 (by positivity)
    · filter_upwards [hT.tendsto_ω] with v hv
      refine Tendsto.const_mul _ ?_
      have h00 : ∫ s, (0 : ℝ) * (|s| ^ 3 * |Kd s|) = 0 := by simp
      rw [← h00]
      refine tendsto_integral_of_dominated_convergence (fun s => M * (|s| ^ 3 * |Kd s|))
        (fun n => (hωint v _ (by fun_prop)).aestronglyMeasurable) (hKa3.const_mul M)
        (fun n => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
      · have h0 := hT.ω_nonneg v (‖v‖ * C / r n + h n * |s|)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hT.ω_le _ _) (by positivity)
      · refine Tendsto.mul_const _ (hv.comp ?_)
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Tendsto (fun n => ‖v‖ * C / r n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hr
          have h2 : Tendsto (fun n => h n * |s|) atTop (𝓝 0) := by
            simpa using hh.mul_const |s|
          simpa using h1.add h2
        · filter_upwards [hr.eventually_gt_atTop 0] with n hn
          have := hh0 n
          simp only [mem_Ici]
          positivity
  -- the bound and its limit
  set L : ℕ → ℝ := fun n => cu * (4 * M * C ^ 3 * I0 / (r n * h n) ^ 3 * m5 +
    4 * ∫ v, ‖v‖ ^ 2 * J n v ∂Q + M * C ^ 2 / (2 * (r n * h n) ^ 2) * m4) with hL
  have hLt : Tendsto L atTop (𝓝 0) := by
    have hi3 : Tendsto (fun n => 1 / (r n * h n) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hrh)
    have hi2 : Tendsto (fun n => 1 / (r n * h n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hrh)
    have := ((hi3.const_mul (4 * M * C ^ 3 * I0 * m5)).add (hJt.const_mul 4)).add
      (hi2.const_mul (M * C ^ 2 / 2 * m4))
    have := this.const_mul cu
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [hL]
    field_simp
  filter_upwards [hLt.eventually (gt_mem_nhds hε), hr.eventually_gt_atTop 0] with n hLn hr0
  intro δ hδ
  have hn := hh0 n
  rw [integral_msKernelWeight_mul_eq hd hB hfB hx2P hκ hκm hκB hKdm hKd1 hn (θ0 + δ) u w]
  -- integrability
  set A : E → ℝ := fun v => (∫ s, κ v (-⟪v, θ0 + δ⟫ + h n * s) * Kd s) / h n with hA
  have hi0 : Measurable fun v : E => ⟪v, θ0 + δ⟫ :=
    (continuous_id.inner continuous_const).measurable
  have hAm : Measurable A := by
    have hj : Measurable (Function.uncurry fun v s =>
        κ v (-⟪v, θ0 + δ⟫ + h n * s) * Kd s) := by
      refine (hκm.comp (measurable_fst.prodMk ((hi0.comp measurable_fst).neg.add
        (measurable_const.mul measurable_snd)))).mul (hKdm.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable.div_const _
  have hAb : ∀ v, |A v| ≤ Bκ * I0 / h n := by
    intro v
    simp only [hA]
    rw [abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    refine abs_integral_le_integral_abs.trans ?_
    rw [hI0, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => abs_nonneg _)
      (hKd1.abs.const_mul _) (Eventually.of_forall fun s => ?_)
    show |κ v (-⟪v, θ0 + δ⟫ + h n * s) * Kd s| ≤ Bκ * |Kd s|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hκB _ _) (abs_nonneg _)
  have hAc : Integrable (fun v => A v * cuw v) Q := by
    refine ((hQk 2 (by norm_num)).mul_const (Bκ * I0 / h n * cu)).mono'
      (hAm.mul hcm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |A v| * |cuw v| ≤ Bκ * I0 / h n * (‖v‖ ^ 2 * cu) :=
          mul_le_mul (hAb v) (hcb v) (abs_nonneg _) ((abs_nonneg _).trans (hAb v))
      _ = _ := by ring
  have hbd : ∀ (a : E → ℝ), Measurable a → (∀ v, |a v| ≤ M) →
      Integrable (fun v => a v * cuw v) Q := by
    intro a ham hab
    refine ((hQk 2 (by norm_num)).mul_const (M * cu)).mono' (ham.mul hcm).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |a v| * |cuw v| ≤ M * (‖v‖ ^ 2 * cu) :=
          mul_le_mul (hab v) (hcb v) (abs_nonneg _) hM
      _ = _ := by ring
  have hi1 := hbd a1 hT.measurable_a1 hT.abs_a1_le
  have hi3 := hbd a3 hT.measurable_a3 hT.abs_a3_le
  have hiδ : Measurable fun v : E => ⟪v, δ⟫ := (continuous_id.inner continuous_const).measurable
  have hi2 : Integrable (fun v => a2 v * ⟪v, δ⟫ * cuw v) Q := by
    refine ((hQk 3 (by norm_num)).mul_const (M * ‖δ‖ * cu)).mono'
      ((hT.measurable_a2.mul hiδ).mul hcm).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a2 v| * |⟪v, δ⟫| * |cuw v| ≤ M * (‖v‖ * ‖δ‖) * (‖v‖ ^ 2 * cu) :=
          mul_le_mul (mul_le_mul (hT.abs_a2_le v) (abs_real_inner_le_norm v δ) (abs_nonneg _)
            hM) (hcb v) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set ti : E → ℝ := fun v => -(a1 v * cuw v) + a2 v * ⟪v, δ⟫ * cuw v +
    h n ^ 2 * μ3 / 6 * (a3 v * cuw v) with hti
  have htii : Integrable ti Q := ((hi1.neg.add hi2).add (hi3.const_mul _))
  have htarget : -(∫ v, a1 v * cuw v ∂Q) + (∫ v, a2 v * ⟪v, δ⟫ * cuw v ∂Q) +
      h n ^ 2 * μ3 / 6 * ∫ v, a3 v * cuw v ∂Q = ∫ v, ti v ∂Q := by
    have e1 := integral_add (μ := Q) (f := fun v => -(a1 v * cuw v) + a2 v * ⟪v, δ⟫ * cuw v)
      (g := fun v => h n ^ 2 * μ3 / 6 * (a3 v * cuw v)) (hi1.neg.add hi2) (hi3.const_mul _)
    have e2 := integral_add (μ := Q) (f := fun v => -(a1 v * cuw v))
      (g := fun v => a2 v * ⟪v, δ⟫ * cuw v) hi1.neg hi2
    rw [hti, e1, e2, integral_neg, integral_const_mul]
  rw [htarget, ← integral_sub hAc htii]
  -- the pointwise bound
  set bnd : E → ℝ := fun v => cu * (4 * M * C ^ 3 * I0 / (r n ^ 3 * h n) * ‖v‖ ^ 5) +
    cu * 4 * h n ^ 2 * (‖v‖ ^ 2 * J n v) + cu * (M * C ^ 2 / (2 * r n ^ 2)) * ‖v‖ ^ 4 with hbnd
  have hJi : Integrable (fun v => ‖v‖ ^ 2 * J n v) Q := by
    refine ((hQk 2 (by norm_num)).mul_const (M * I3)).mono'
      ((continuous_norm.measurable.pow_const 2).mul (hJm n)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hJb n v).1]
    exact mul_le_mul_of_nonneg_left (hJb n v).2 (by positivity)
  have hbndi : Integrable bnd Q :=
    (((hQk 5 le_rfl).const_mul _).const_mul _ |>.add (hJi.const_mul _)).add
      ((hQk 4 (by norm_num)).const_mul _)
  have hpt : ∀ᵐ v ∂Q, |A v * cuw v - ti v| ≤ bnd v := by
    filter_upwards [hT.expansion] with v hv
    set d := -⟪v, δ⟫ with hddef
    have hdv : |d| ≤ ‖v‖ * C / r n := by
      rw [hddef, abs_neg]
      refine (abs_real_inner_le_norm v δ).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hδ (norm_nonneg v)
    have hpt0 : ∀ s, -⟪v, θ0 + δ⟫ + h n * s = -⟪v, θ0⟫ + d + h n * s := fun s => by
      rw [hddef, inner_add_right]; ring
    have hφm : Measurable (κ v) := hκm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨-, hE⟩ := abs_integral_taylorThree_mul_kernel_sub_le hφm
      (hT.measurable_ω.comp (measurable_const.prodMk measurable_id)) (hT.ω_nonneg v)
      (hT.ω_le v) (hT.ω_mono v) hv hKdm hKd1 hKdu hKdu2 hKdu3 hK0 hK1 hK2 hn d
    have hAeq : A v = (∫ s, κ v (-⟪v, θ0⟫ + d + h n * s) * Kd s) / h n := by
      simp only [hA, hpt0]
    rw [← hAeq] at hE
    have hJle : ∫ s, ω v (|d| + h n * |s|) * (|s| ^ 3 * |Kd s|) ≤ J n v := by
      refine integral_mono (hωint v _ (by fun_prop)) (hωint v _ (by fun_prop)) fun s => ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine hT.ω_mono v (mem_Ici.2 (by positivity)) (mem_Ici.2 ?_) (by linarith)
      have := hh0 n
      positivity
    have hd3 : |d| ^ 3 ≤ (‖v‖ * C / r n) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdv 3
    have hd2 : d ^ 2 ≤ (‖v‖ * C / r n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdv 2
    set T := -a1 v - a2 v * d - a3 v * d ^ 2 / 2 + a3 v * h n ^ 2 * μ3 / 6 with hT'
    have hdiff : A v * cuw v - ti v = (A v - T) * cuw v - a3 v * d ^ 2 / 2 * cuw v := by
      simp only [hti, hT', hddef]; ring
    have h3 : |a3 v * d ^ 2 / 2| ≤ M * (‖v‖ * C / r n) ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul (hT.abs_a3_le v) hd2 (sq_nonneg _) hM)
        (by norm_num)
    have hAT : |A v - T| ≤ 4 * M * (‖v‖ * C / r n) ^ 3 / h n * I0 + 4 * h n ^ 2 * J n v := by
      have e1 : 4 * M * |d| ^ 3 / h n * I0 ≤ 4 * M * (‖v‖ * C / r n) ^ 3 / h n * I0 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd3 (by positivity)) hn.le) hI0n
      have e2 : 4 * h n ^ 2 * ∫ s, ω v (|d| + h n * |s|) * (|s| ^ 3 * |Kd s|) ≤
          4 * h n ^ 2 * J n v := mul_le_mul_of_nonneg_left hJle (by positivity)
      exact hE.trans (add_le_add e1 e2)
    rw [hdiff]
    have hc := hcb v
    calc |(A v - T) * cuw v - a3 v * d ^ 2 / 2 * cuw v|
        ≤ |(A v - T) * cuw v| + |a3 v * d ^ 2 / 2 * cuw v| := abs_sub _ _
      _ = |A v - T| * |cuw v| + |a3 v * d ^ 2 / 2| * |cuw v| := by
          rw [abs_mul (A v - T) (cuw v), abs_mul (a3 v * d ^ 2 / 2) (cuw v)]
      _ ≤ (4 * M * (‖v‖ * C / r n) ^ 3 / h n * I0 + 4 * h n ^ 2 * J n v) * (‖v‖ ^ 2 * cu) +
          M * (‖v‖ * C / r n) ^ 2 / 2 * (‖v‖ ^ 2 * cu) :=
          add_le_add (mul_le_mul hAT hc (abs_nonneg _) ((abs_nonneg _).trans hAT))
            (mul_le_mul h3 hc (abs_nonneg _) ((abs_nonneg _).trans h3))
      _ = bnd v := by
          simp only [hbnd]
          field_simp
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae (hAc.sub htii).abs hbndi hpt).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_right hLn.le (by positivity)))
  have f1 := integral_add (μ := Q)
    (f := fun v => cu * (4 * M * C ^ 3 * I0 / (r n ^ 3 * h n) * ‖v‖ ^ 5) +
      cu * 4 * h n ^ 2 * (‖v‖ ^ 2 * J n v))
    (g := fun v => cu * (M * C ^ 2 / (2 * r n ^ 2)) * ‖v‖ ^ 4)
    ((((hQk 5 le_rfl).const_mul _).const_mul _).add (hJi.const_mul _))
    ((hQk 4 (by norm_num)).const_mul _)
  have f2 := integral_add (μ := Q)
    (f := fun v => cu * (4 * M * C ^ 3 * I0 / (r n ^ 3 * h n) * ‖v‖ ^ 5))
    (g := fun v => cu * 4 * h n ^ 2 * (‖v‖ ^ 2 * J n v))
    (((hQk 5 le_rfl).const_mul _).const_mul _) (hJi.const_mul _)
  rw [hbnd, f1, f2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  simp only [hL, hm4, hm5]
  field_simp

end Bias

/-! ### The variance of an entry -/

section Variance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- **The conditional density identity for nonnegative integrable functions**:
`E g(x₂, x₁) = E ∫ g(x₂, t) f(x₂, t) dt` for measurable `g ≥ 0` with `g(x₂, x₁)` integrable. -/
theorem HasMsCondDensity.integral_eq_of_nonneg {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ v t, 0 ≤ f v t) {g : E × ℝ → ℝ} (hgm : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hgi : Integrable (fun z : Bool × ℝ × E => g (z.2.2, z.2.1)) P) :
    ∫ z, g (z.2.2, z.2.1) ∂P = ∫ z, (∫ t, g (z.2.2, t) * f z.2.2 t) ∂P := by
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hjm : Measurable (Function.uncurry fun (z : Bool × ℝ × E) (t : ℝ) =>
      g (z.2.2, t) * f z.2.2 t) :=
    (hgm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)).mul
      (hfm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd))
  have hL : ∫⁻ z, ENNReal.ofReal (g (z.2.2, z.2.1)) ∂P =
      ∫⁻ z, (∫⁻ t, ENNReal.ofReal (g (z.2.2, t) * f z.2.2 t)) ∂P := by
    rw [hd _ hgm.ennreal_ofReal]
    refine lintegral_congr fun z => lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (hg0 _)]
  have hfin : ∫⁻ z, (∫⁻ t, ENNReal.ofReal (g (z.2.2, t) * f z.2.2 t)) ∂P < ∞ := by
    rw [← hL]; exact hgi.lintegral_lt_top
  have hinm : Measurable fun z : Bool × ℝ × E =>
      ∫⁻ t, ENNReal.ofReal (g (z.2.2, t) * f z.2.2 t) :=
    hjm.ennreal_ofReal.lintegral_prod_right'
  have hae := ae_lt_top hinm hfin.ne
  have hF0 : ∀ z : Bool × ℝ × E, 0 ≤ ∫ t, g (z.2.2, t) * f z.2.2 t := fun z =>
    integral_nonneg fun t => mul_nonneg (hg0 _) (hf0 _ _)
  have hFm : Measurable fun z : Bool × ℝ × E => ∫ t, g (z.2.2, t) * f z.2.2 t :=
    hjm.stronglyMeasurable.integral_prod_right.measurable
  have hR : ∫⁻ z, ENNReal.ofReal (∫ t, g (z.2.2, t) * f z.2.2 t) ∂P =
      ∫⁻ z, (∫⁻ t, ENNReal.ofReal (g (z.2.2, t) * f z.2.2 t)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    have hmz : Measurable fun t => g (z.2.2, t) * f z.2.2 t :=
      (hgm.comp (measurable_const.prodMk measurable_id)).mul
        (hfm.comp (measurable_const.prodMk measurable_id))
    have hiz : Integrable (fun t => g (z.2.2, t) * f z.2.2 t) := by
      refine ⟨hmz.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∀ t, ‖g (z.2.2, t) * f z.2.2 t‖ₑ = ENNReal.ofReal (g (z.2.2, t) * f z.2.2 t) :=
        fun t => by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hg0 _) (hf0 _ _))]
      simp_rw [e]
      exact hz
    exact ofReal_integral_eq_lintegral_ofReal hiz
      (Eventually.of_forall fun t => mul_nonneg (hg0 _) (hf0 _ _))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hg0 _)
      hgi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable,
    hL, hR]

/-- **The variance step of Lemma MS (ii)** (Supplemental Material, p. 19):
`hₙ³ E[(K̇ₕₙ(x₁ + ⟪x₂, θ₀⟫) ⟪x₂, u⟫⟪x₂, w⟫)²] → E[f(x₂, −⟪x₂, θ₀⟫) (⟪x₂, u⟫⟪x₂, w⟫)²] ∫ K̇²`
(with the factor `(2y − 1)² = 1`), when the conditional density `f` of `x₁` given `x₂` is
bounded, jointly measurable and continuous at `−⟪x₂, θ₀⟫` for almost every `x₂`,
`E‖x₂‖⁴ < ∞`, `K̇ ∈ L²` and `hₙ ↓ 0`. For `u = eₖ`, `w = eₗ` the limit is the paper's
`V_kl = E[f_{x₁|x₂}(−x₂′θ₀ | x₂) x₂ₖ² x₂ₗ²] ∫ K̇(u)² du`. -/
theorem tendsto_pow_three_mul_integral_msKernelWeight_sq {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ v t, 0 ≤ f v t) {B : ℝ}
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {θ0 : E} (hfc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫))
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u w : E) :
    Tendsto (fun n => h n ^ 3 *
        ∫ z, (msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 ∂P) atTop
      (𝓝 ((∫ v, f v (-⟪v, θ0⟫) * (⟪v, u⟫ * ⟪v, w⟫) ^ 2
        ∂(P.map fun z : Bool × ℝ × E => z.2.2)) * ∫ s, Kd s ^ 2)) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ := (continuous_id.inner continuous_const).measurable
  set cuw : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, w⟫ with hcuw
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  set cu := ‖u‖ * ‖w‖ with hcu
  have hcb2 : ∀ v, cuw v ^ 2 ≤ ‖v‖ ^ 4 * cu ^ 2 := fun v => by
    have h1 := abs_inner_mul_inner_le v u w
    have h2 : cuw v ^ 2 ≤ (‖v‖ ^ 2 * cu) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc cuw v ^ 2 ≤ (‖v‖ ^ 2 * cu) ^ 2 := h2
      _ = ‖v‖ ^ 4 * cu ^ 2 := by ring
  have hQ4 : Integrable (fun v : E => ‖v‖ ^ 4) Q :=
    (integrable_map_measure (by fun_prop) hx2m.aemeasurable).2 hx4
  set IK := ∫ s, Kd s ^ 2 with hIK
  -- the inner integral after the change of variables
  set G : ℕ → E → ℝ := fun n v => ∫ s, Kd s ^ 2 * f v (-⟪v, θ0⟫ + h n * s) with hG
  have hGm : ∀ n, Measurable (G n) := by
    intro n
    have hj : Measurable (Function.uncurry fun (v : E) (s : ℝ) =>
        Kd s ^ 2 * f v (-⟪v, θ0⟫ + h n * s)) :=
      ((hKdm.comp measurable_snd).pow_const 2).mul (hfm.comp (measurable_fst.prodMk
        ((hi0.comp measurable_fst).neg.add (measurable_const.mul measurable_snd))))
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have hGb : ∀ n v, 0 ≤ G n v ∧ G n v ≤ B * IK := by
    intro n v
    refine ⟨integral_nonneg fun s => mul_nonneg (sq_nonneg _) (hf0 _ _), ?_⟩
    rw [hIK, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun s =>
      mul_nonneg (sq_nonneg _) (hf0 _ _)) (hKd2.const_mul B) (Eventually.of_forall fun s => ?_)
    show Kd s ^ 2 * f v (-⟪v, θ0⟫ + h n * s) ≤ B * Kd s ^ 2
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hfB _ _) (sq_nonneg _)
  -- Step 1: the exact identity `h³ E(Wc)² = E[c² G]`
  have hstep : ∀ n, h n ^ 3 *
      ∫ z, (msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 ∂P =
      ∫ v, cuw v ^ 2 * G n v ∂Q := by
    intro n
    have hn := hh0 n
    set g : E × ℝ → ℝ := fun p => cuw p.1 ^ 2 / h n ^ 4 * Kd ((p.2 + ⟪p.1, θ0⟫) / h n) ^ 2
      with hg
    have hgm : Measurable g := ((hcm.comp measurable_fst).pow_const 2).div_const _ |>.mul
      ((hKdm.comp ((measurable_snd.add (hi0.comp measurable_fst)).div_const _)).pow_const 2)
    have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; positivity
    have hlhs : ∀ z : Bool × ℝ × E,
        (msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 = g (z.2.2, z.2.1) :=
      fun z => by
        have hb : boolSign z.1 ^ 2 = 1 := by cases z.1 <;> simp [boolSign]
        simp only [msKernelWeight, hg, hcuw]
        rw [show (boolSign z.1 * (Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h n) / h n ^ 2) *
            (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 = boolSign z.1 ^ 2 *
            ((⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ^ 2 / h n ^ 4 * Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h n) ^ 2)
          by field_simp, hb, one_mul]
    have hgi : Integrable (fun z : Bool × ℝ × E => g (z.2.2, z.2.1)) P := by
      have hL2 := (memLp_msKernelWeight_mul_and_le hd hB hfB hx4 hKdm hKd2 hn θ0 u w).1
      have := (memLp_two_iff_integrable_sq hL2.aestronglyMeasurable).1 hL2
      exact this.congr (Eventually.of_forall hlhs)
    rw [integral_congr_ae (Eventually.of_forall hlhs),
      HasMsCondDensity.integral_eq_of_nonneg hd hfm hf0 hgm hg0 hgi, hQ,
      integral_map (f := fun v => cuw v ^ 2 * G n v) hx2m.aemeasurable
        (((hcm.pow_const 2).mul (hGm n)).aestronglyMeasurable),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_eq_mul_integral_affine _ hn (-⟪z.2.2, θ0⟫)]
    have e : ∀ s, g (z.2.2, -⟪z.2.2, θ0⟫ + h n * s) * f z.2.2 (-⟪z.2.2, θ0⟫ + h n * s) =
        cuw z.2.2 ^ 2 / h n ^ 4 * (Kd s ^ 2 * f z.2.2 (-⟪z.2.2, θ0⟫ + h n * s)) := fun s => by
      simp only [hg]
      rw [show (-⟪z.2.2, θ0⟫ + h n * s + ⟪z.2.2, θ0⟫) / h n = s by field_simp; ring]
      ring
    simp_rw [e]
    rw [integral_const_mul]
    simp only [hG]
    field_simp
  -- Step 2: dominated convergence
  simp_rw [hstep]
  have hlim : (∫ v, f v (-⟪v, θ0⟫) * cuw v ^ 2 ∂Q) * IK =
      ∫ v, cuw v ^ 2 * (f v (-⟪v, θ0⟫) * IK) ∂Q := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    ring
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖ ^ 4 * cu ^ 2 * (B * IK))
    (fun n => ((hcm.pow_const 2).mul (hGm n)).aestronglyMeasurable)
    ((hQ4.mul_const _).mul_const _) (fun n => Eventually.of_forall fun v => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hGb n v).1]
    exact mul_le_mul (hcb2 v) (hGb n v).2 (hGb n v).1 (by positivity)
  · filter_upwards [hfc] with v hv
    refine Tendsto.const_mul _ ?_
    rw [hIK, ← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence (fun s => B * Kd s ^ 2)
      (fun n => ((hKdm.pow_const 2).mul ((hfm.comp (measurable_const.prodMk
        (measurable_const.add (measurable_const.mul measurable_id)))))).aestronglyMeasurable)
      (hKd2.const_mul B) (fun n => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 _ _)), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hfB _ _) (sq_nonneg _)
    · have ht : Tendsto (fun n => -⟪v, θ0⟫ + h n * s) atTop (𝓝 (-⟪v, θ0⟫)) := by
        simpa using tendsto_const_nhds.add (hh.mul_const s)
      have := (hv.tendsto.comp ht).const_mul (Kd s ^ 2)
      rw [mul_comm (f v (-⟪v, θ0⟫))]
      exact this

end Variance

/-! ### The mean squared error of a sample average -/

section SampleMSE

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}

/-- **The mean squared error of an i.i.d. sample average**: for `g ∈ L²(P)` and `c ∈ ℝ`,
`E(n⁻¹ ∑ᵢ g(Xᵢ) − c)² = (E g − c)² + (E g² − (E g)²)/n`. -/
theorem integral_sq_sampleAvg_sub_eq (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {g : Z → ℝ} (hg : MemLp g 2 P) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) - c) ^ 2 ∂μ =
      (∫ z, g z ∂P - c) ^ 2 + (∫ z, g z ^ 2 ∂P - (∫ z, g z ∂P) ^ 2) / n := by
  set ρ := Measure.pi fun _ : Fin n => P
  have hsm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  set T : (Fin n → Z) → ℝ := fun y => (n : ℝ)⁻¹ * ∑ i, g (y i) with hT
  have hcoord : ∀ i : Fin n, MemLp (fun y : Fin n → Z => g (y i)) 2 ρ := fun i =>
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hT2 : MemLp T 2 ρ := (memLp_finsetSum Finset.univ fun i _ => hcoord i).const_mul _
  have hTc2 : MemLp (fun y => T y - c) 2 ρ := hT2.sub (memLp_const c)
  have hmap : ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) - c) ^ 2 ∂μ =
      ∫ y, (T y - c) ^ 2 ∂ρ := by
    rw [show ρ = μ.map (fun ω (i : Fin n) => X i ω) from (hlawn n).symm,
      integral_map hsm.aemeasurable]
    rw [hlawn n]
    exact hTc2.integrable_sq.aestronglyMeasurable
  have hmean : ∫ y, T y ∂ρ = ∫ z, g z ∂P := by
    simp only [hT]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hcoord i).integrable one_le_two]
    simp only [ρ]
    have : ∀ i : Fin n, ∫ y : Fin n → Z, g (y i) ∂Measure.pi (fun _ : Fin n => P) =
        ∫ z, g z ∂P := fun i =>
      integral_comp_eval (μ := fun _ : Fin n => P) (i := i) hg.aestronglyMeasurable
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hvar : variance T ρ = (∫ z, g z ^ 2 ∂P - (∫ z, g z ∂P) ^ 2) / n := by
    have hsum : variance (fun y : Fin n → Z => ∑ i, g (y i)) ρ = n * variance g P := by
      have := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => g) (fun _ => hg)
      have hf : (∑ i : Fin n, fun y : Fin n → Z => (fun _ => g : Fin n → Z → ℝ) i (y i)) =
          fun y : Fin n → Z => ∑ i, g (y i) := by
        funext y; simp [Finset.sum_apply]
      rw [hf] at this
      rw [this]
      simp
    rw [hT, variance_const_mul, hsum, variance_eq_sub hg]
    have e : P[g ^ 2] = ∫ z, g z ^ 2 ∂P := rfl
    rw [e]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hvc := variance_eq_sub hTc2
  rw [variance_sub_const hT2.aestronglyMeasurable, hvar] at hvc
  rw [hmap]
  have e1 : ρ[(fun y => T y - c) ^ 2] = ∫ y, (T y - c) ^ 2 ∂ρ := rfl
  have e2 : ρ[fun y => T y - c] = ∫ z, g z ∂P - c := by
    rw [integral_sub (hT2.integrable one_le_two) (integrable_const c), hmean, integral_const]
    simp
  rw [e1, e2] at hvc
  linarith

end SampleMSE

/-! ### Lemma MS (ii): the approximate mean squared error -/

section LemmaMSii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [BorelSpace E] in
/-- The coefficient `a₁` of `MsKappaTaylorThree` is the derivative of `κ(v, ·)` at the band
centre, so it is `η_MS(v) = ∂ₜκ(v, −⟪v, θ₀⟫)`. -/
theorem MsKappaTaylorThree.hasDerivAt {Q : Measure E} {κ : E → ℝ → ℝ} {θ0 : E}
    {a1 a2 a3 : E → ℝ} {ω : E → ℝ → ℝ} {M : ℝ}
    (hT : MsKappaTaylorThree Q κ θ0 a1 a2 a3 ω M) :
    ∀ᵐ v ∂Q, HasDerivAt (κ v) (a1 v) (-⟪v, θ0⟫) := by
  have hM := hT.nonneg
  filter_upwards [hT.expansion] with v hv
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun w => κ v (-⟪v, θ0⟫ + w) - κ v (-⟪v, θ0⟫) - w • a1 v) =O[𝓝 0]
      fun w : ℝ => w ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * M) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with w hw
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    have h1 := hv w
    have hw2 : |w| ^ 3 ≤ |w| ^ 2 := pow_le_pow_of_le_one (abs_nonneg w) hw.le (by norm_num)
    have hw3 : |w| ^ 3 = |w ^ 3| := (abs_pow w 3).symm
    have hw4 : |w| ^ 2 = w ^ 2 := sq_abs w
    have hωw := hT.ω_le v |w|
    have hω0 := hT.ω_nonneg v |w|
    have ha2 := hT.abs_a2_le v
    have ha3 := hT.abs_a3_le v
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sq_nonneg w)]
    have e : κ v (-⟪v, θ0⟫ + w) - κ v (-⟪v, θ0⟫) - w * a1 v =
        (κ v (-⟪v, θ0⟫ + w) - (κ v (-⟪v, θ0⟫) + a1 v * w + a2 v * w ^ 2 / 2 +
          a3 v * w ^ 3 / 6)) + a2 v * w ^ 2 / 2 + a3 v * w ^ 3 / 6 := by ring
    rw [e]
    have b1 : |a2 v * w ^ 2 / 2| ≤ M * w ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg w), abs_two]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 (sq_nonneg w))
        (by norm_num)
    have b2 : |a3 v * w ^ 3 / 6| ≤ M * w ^ 2 / 6 := by
      rw [abs_div, abs_mul, ← hw3, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [← hw4]
      exact mul_le_mul ha3 hw2 (by positivity) hM
    have b0 : ω v |w| * |w| ^ 3 ≤ M * w ^ 2 := by
      rw [← hw4]
      exact mul_le_mul hωw hw2 (by positivity) hM
    calc |(κ v (-⟪v, θ0⟫ + w) - (κ v (-⟪v, θ0⟫) + a1 v * w + a2 v * w ^ 2 / 2 +
          a3 v * w ^ 3 / 6)) + a2 v * w ^ 2 / 2 + a3 v * w ^ 3 / 6|
        ≤ |κ v (-⟪v, θ0⟫ + w) - (κ v (-⟪v, θ0⟫) + a1 v * w + a2 v * w ^ 2 / 2 +
          a3 v * w ^ 3 / 6)| + |a2 v * w ^ 2 / 2| + |a3 v * w ^ 3 / 6| := abs_add_three _ _ _
      _ ≤ M * w ^ 2 + M * w ^ 2 / 2 + M * w ^ 2 / 6 := by linarith
      _ ≤ 2 * M * w ^ 2 := by nlinarith [sq_nonneg w]
  refine hO.trans_isLittleO ?_
  simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2) : (fun x : ℝ => x ^ 2) =o[𝓝 0]
    fun x => x)

/-- **`H_MS` through the expansion coefficient**: if `κ′(v, ·)` is the derivative of `κ(v, ·)` at
the band centre for almost every `v` (as in `IndexRegular`), then
`H_MS(u, w) = −indexHess Q κ′ θ₀ (u, w) = E[a₁(x₂) ⟪x₂, u⟫⟪x₂, w⟫]`. -/
theorem integral_a1_mul_eq_neg_indexHess [FiniteDimensional ℝ E] {Q : Measure E}
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {a1 a2 a3 : E → ℝ} {ω : E → ℝ → ℝ} {M : ℝ}
    (hT : MsKappaTaylorThree Q κ θ0 a1 a2 a3 ω M)
    (hκ'm : Measurable (Function.uncurry κ'))
    (hderiv : ∀ᵐ v ∂Q, HasDerivAt (κ v) (κ' v (-⟪v, θ0⟫)) (-⟪v, θ0⟫))
    (hmom : Integrable (fun v => ‖v‖ ^ 2) Q) (u w : E) :
    ∫ v, a1 v * (⟪v, u⟫ * ⟪v, w⟫) ∂Q = -indexHess Q κ' θ0 u w := by
  have hae : ∀ᵐ v ∂Q, κ' v (-⟪v, θ0⟫) = a1 v := by
    filter_upwards [hderiv, hT.hasDerivAt] with v h1 h2
    exact h1.unique h2
  have hM := hT.nonneg
  have hint : Integrable (fun v => (-κ' v (-⟪v, θ0⟫)) • innerRankOne v) Q := by
    refine Integrable.mono' (hmom.const_mul M)
      ((measurable_inner_neg_comp hκ'm θ0).neg.aestronglyMeasurable.smul
        continuous_innerRankOne.aestronglyMeasurable) ?_
    filter_upwards [hae] with v hv
    rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg, hv]
    exact mul_le_mul_of_nonneg_right (hT.abs_a1_le v) (by positivity)
  have hint2 : Integrable (fun v => ((-κ' v (-⟪v, θ0⟫)) • innerRankOne v) u) Q :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).integrable_comp hint
  rw [indexHess, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hint2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with v hv
  simp [innerRankOne_apply, hv]

/-- `|aX + bY| ≤ (a + b)(|X| + |Y|)` for `a, b ≥ 0`. -/
theorem abs_mul_add_mul_le {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * X + b * Y| ≤ (a + b) * (|X| + |Y|) := by
  calc |a * X + b * Y| ≤ a * |X| + b * |Y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (a + b) * (|X| + |Y|) := by nlinarith [abs_nonneg X, abs_nonneg Y]

/-- **Lemma MS (ii), the approximate mean squared error** (Cattaneo, Jansson and Nagasawa (2020),
Supplemental Material, p. 16, with the proof on pp. 18–19): for the leading term
`H̄ₙ^MS = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ₀⟫) x₂ᵢx₂ᵢ′` (`msKernelHess` at `θ₀`), entrywise
along `(u, w)` (the paper: `(eₖ, eₗ)`),
`E[(H̄ₙ^MS(u, w) − H_MS(u, w))²] = hₙ⁴ B(u, w)² + V(u, w)/(nhₙ³) + o(hₙ⁴ + 1/(nhₙ³))`,
stated as the convergence of the ratio of the remainder to `hₙ⁴ + 1/(nhₙ³)` to zero, with
`H_MS(u, w) = E[a₁(x₂)⟪x₂, u⟫⟪x₂, w⟫]` (`= −indexHess Q κ′ θ₀ (u, w)`,
`integral_a1_mul_eq_neg_indexHess`), the bias constant
`B(u, w) = −(1/6) E[a₃(x₂)⟪x₂, u⟫⟪x₂, w⟫] ∫ s³ K̇(s) ds` (the paper's
`B_kl = E[(F₀^{(1,3)} + F₀^{(2,2)} + F₀^{(3,1)}/3)(x₂) x₂ₖx₂ₗ] ∫ u³K̇(u) du`, since
`a₃ = −2F₀^{(3,1)} − 6F₀^{(2,2)} − 6F₀^{(1,3)}`) and the variance constant
`V(u, w) = E[f(x₂, −⟪x₂, θ₀⟫)(⟪x₂, u⟫⟪x₂, w⟫)²] ∫ K̇²` (the paper's
`V_kl = 2E[F₀^{(0,1)}(x₂) x₂ₖ²x₂ₗ²] ∫ K̇²`).

**Conditions.** Data: `Xᵢ` i.i.d. with law `P` (`hlawn`). Density: a conditional density `f`
of `x₁` given `x₂`, jointly measurable, `0 ≤ f ≤ B`, continuous at `−⟪x₂, θ₀⟫` for almost every
`x₂` (Condition MS (ii)); the signed density `κ` (`hκ`) with `|κ| ≤ B_κ` and the third-order
expansion `MsKappaTaylorThree` at the band centre (implied by Condition MS (i)–(ii) with
`S_F ≥ 3`; the paper's `S_M ≥ 4` is not used). Moments: `E‖x₂‖⁵ < ∞` (the paper:
`E‖x₂‖⁶ < ∞`); the bias at `θ₀` needs only `E‖x₂‖²` and the variance `E‖x₂‖⁴`, and the fifth
moment enters only because the bias is taken from the `δ`-uniform expansion
`eventually_abs_integral_msKernelWeight_mul_sub_le` at `δ = 0`. Kernel: `K̇` measurable with
`∫ |s|ʲ |K̇(s)| ds < ∞` for `j ≤ 3`, `K̇ ∈ L²`,
`∫ K̇ = 0`, `∫ s K̇ = −1`, `∫ s² K̇ = 0` (Condition K (i)–(ii); Condition K (iii) is not used).
Bandwidth: `hₙ > 0`, `hₙ → 0`. The paper's condition `nhₙ³ → ∞` is not needed for the
expansion (it makes the right side tend to zero).

**Deviation.** The paper states the expansion for an approximation `H̄ₙ^MS` of `H̃ₙ^MS`; its
relation to the feasible `H̃ₙ^MS` is `tendsto_measure_msKernelHess_sub_div`. The expansion
conditions on `κ` are stated directly (`MsKappaTaylorThree`) instead of through `F_{u|x₁x₂}`,
`F_{x₁|x₂}` and `S_F ≥ 3`.

**Literature input.** None.

**Non-vacuity.** `tendsto_msKernelHess_mse_msVecExample`. -/
theorem tendsto_msKernelHess_mse (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ v t, 0 ≤ f v t) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (hx5 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 5) P) {θ0 : E}
    (hfc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (f v) (-⟪v, θ0⟫))
    {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) {Bκ : ℝ} (hκB : ∀ v t, |κ v t| ≤ Bκ)
    {a1 a2 a3 : E → ℝ} {ω : E → ℝ → ℝ} {M : ℝ}
    (hT : MsKappaTaylorThree (P.map fun z : Bool × ℝ × E => z.2.2) κ θ0 a1 a2 a3 ω M)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKdu2 : Integrable fun s => s ^ 2 * Kd s)
    (hKdu3 : Integrable fun s => s ^ 3 * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1) (hK2 : ∫ s, s ^ 2 * Kd s = 0)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P) (u w : E) :
    Tendsto (fun n : ℕ =>
      ((∫ ω, (msKernelHess Kd (h n) θ0 (fun i : Fin n => X i ω) u w -
          ∫ v, a1 v * (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E => z.2.2)) ^ 2 ∂μ) -
        h n ^ 4 * (-(∫ s, s ^ 3 * Kd s) / 6 *
          ∫ v, a3 v * (⟪v, u⟫ * ⟪v, w⟫) ∂(P.map fun z : Bool × ℝ × E => z.2.2)) ^ 2 -
        ((∫ v, f v (-⟪v, θ0⟫) * (⟪v, u⟫ * ⟪v, w⟫) ^ 2 ∂(P.map fun z : Bool × ℝ × E => z.2.2)) *
          ∫ s, Kd s ^ 2) / (n * h n ^ 3)) /
        (h n ^ 4 + 1 / (n * h n ^ 3))) atTop (𝓝 0) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hQ5 : Integrable (fun v : E => ‖v‖ ^ 5) Q :=
    (integrable_map_measure (by fun_prop) hx2m.aemeasurable).2 hx5
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P :=
    (integrable_map_measure (f := fun z : Bool × ℝ × E => z.2.2) (g := fun v : E => ‖v‖ ^ 4)
      (by fun_prop) hx2m.aemeasurable).1
      (integrable_norm_pow_of_integrable_norm_pow (by norm_num) hQ5)
  set H := ∫ v, a1 v * (⟪v, u⟫ * ⟪v, w⟫) ∂Q with hH
  set μ3 := ∫ s, s ^ 3 * Kd s with hμ3
  set A3 := ∫ v, a3 v * (⟪v, u⟫ * ⟪v, w⟫) ∂Q with hA3
  set V := (∫ v, f v (-⟪v, θ0⟫) * (⟪v, u⟫ * ⟪v, w⟫) ^ 2 ∂Q) * ∫ s, Kd s ^ 2 with hV
  set g : ℕ → Bool × ℝ × E → ℝ := fun n z =>
    msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) with hg
  set m : ℕ → ℝ := fun n => ∫ z, g n z ∂P with hm
  set s2 : ℕ → ℝ := fun n => ∫ z, g n z ^ 2 ∂P with hs2
  -- the exact mean squared error
  have hmse : ∀ n : ℕ, 0 < n →
      ∫ ω, (msKernelHess Kd (h n) θ0 (fun i : Fin n => X i ω) u w - H) ^ 2 ∂μ =
        (m n + H) ^ 2 + (s2 n - m n ^ 2) / n := by
    intro n hn
    have hL2 := (memLp_msKernelWeight_mul_and_le hd hB hfB hx4 hKdm hKd2 (hh0 n) θ0 u w).1
    have := integral_sq_sampleAvg_sub_eq hX hlawn hL2 (-H) hn
    rw [sub_neg_eq_add] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [msKernelHess_apply]
    ring
  -- the bias
  have hbias : Tendsto (fun n => (m n + H) / h n ^ 2) atTop (𝓝 (μ3 / 6 * A3)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrh : Tendsto (fun n => (h n)⁻¹ ^ 2 * h n) atTop atTop := by
      have h1 : Tendsto (fun n => (h n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
          ⟨hh, Eventually.of_forall fun n => hh0 n⟩)
      refine h1.congr fun n => ?_
      have := (hh0 n).ne'
      field_simp
    have hev := eventually_abs_integral_msKernelWeight_mul_sub_le hd hB hfB hx5 hκ hκm hκB hT
      hKdm hKd1 hKdu hKdu2 hKdu3 hK0 hK1 hK2 hh0 hh hrh le_rfl u w (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn 0 (by simp)
    simp only [add_zero, inner_zero_right, mul_zero, zero_mul, integral_zero] at h1
    have hn0 := hh0 n
    rw [Real.dist_eq]
    have e : (m n + H) / h n ^ 2 - μ3 / 6 * A3 =
        (∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P -
          (-H + h n ^ 2 * μ3 / 6 * A3)) / h n ^ 2 := by
      simp only [hm, hg]
      field_simp
      ring
    have hp := pow_pos hn0 2
    rw [e, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    rw [← hH, ← hμ3, ← hA3] at h1
    have := mul_pos hε hp
    linarith
  -- the variance
  have hvar : Tendsto (fun n => h n ^ 3 * s2 n) atTop (𝓝 V) :=
    tendsto_pow_three_mul_integral_msKernelWeight_sq hd hfm hf0 hfB hx4 hfc hKdm hKd2 hh0 hh u w
  have hmlim : Tendsto m atTop (𝓝 (-H)) := by
    have := (hbias.mul ((hh.pow 2))).sub_const H
    simp only [zero_pow two_ne_zero, mul_zero, zero_sub] at this
    refine this.congr fun n => ?_
    have := (hh0 n).ne'
    field_simp
    ring
  have hm3 : Tendsto (fun n => h n ^ 3 * m n ^ 2) atTop (𝓝 0) := by
    have := (hh.pow 3).mul (hmlim.pow 2)
    simpa using this
  -- the squeeze
  set Bk := -μ3 / 6 * A3 with hBk
  have hX1 : Tendsto (fun n => ((m n + H) / h n ^ 2) ^ 2 - Bk ^ 2) atTop (𝓝 0) := by
    have := (hbias.pow 2).sub_const (Bk ^ 2)
    rw [show (μ3 / 6 * A3) ^ 2 - Bk ^ 2 = 0 by rw [hBk]; ring] at this
    exact this
  have hY1 : Tendsto (fun n => h n ^ 3 * s2 n - h n ^ 3 * m n ^ 2 - V) atTop (𝓝 0) := by
    have := (hvar.sub hm3).sub_const V
    simpa using this
  have hsum := (hX1.abs.add hY1.abs)
  simp only [abs_zero, add_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 := hh0 n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hmse n hn, Real.norm_eq_abs]
  set a := h n ^ 4 with ha
  set b := 1 / (n * h n ^ 3) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have e : (m n + H) ^ 2 + (s2 n - m n ^ 2) / n - h n ^ 4 * Bk ^ 2 - V / (n * h n ^ 3) =
      a * (((m n + H) / h n ^ 2) ^ 2 - Bk ^ 2) +
        b * (h n ^ 3 * s2 n - h n ^ 3 * m n ^ 2 - V) := by
    simp only [ha, hb]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < a + b), div_le_iff₀ (by positivity),
    mul_comm _ (a + b)]
  exact abs_mul_add_mul_le ha0.le hb0.le

end LemmaMSii

/-! ### The feasible estimator and its leading term -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **The expected part of the remainder is linear in `θ̂ₙ − θ₀` up to `o_P(hₙ²)`**
(Supplemental Material, p. 19: `S_n^MS = (4E[F₀^{(1,2)} x₂x₂′ x₂′] + 2E[F₀^{(2,1)} x₂x₂′ x₂′])
(θ̂ₙ − θ₀) + o_P(hₙ²)`, with a coefficient that does not depend on `hₙ`): with
`H̆(θ)(u, w) = −E[(2y − 1) K̇ₕ(x₁ + ⟪x₂, θ⟫) ⟪x₂, u⟫⟪x₂, w⟫]` evaluated at the estimate,
`(H̆(θ̂ₙ) − H̆(θ₀) + E[a₂(x₂)⟪x₂, θ̂ₙ − θ₀⟫⟪x₂, u⟫⟪x₂, w⟫]) / hₙ² → 0` in outer probability,
whenever `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`, `hₙ → 0` and `rₙhₙ → ∞` (for `rₙ = n^{1/3}`: `nhₙ³ → ∞`,
the paper's condition). Here `a₂ = −2F₀^{(2,1)} − 4F₀^{(1,2)}` (`MsKappaTaylorThree`). The
estimator `θ̂ₙ` need not be measurable. -/
theorem tendsto_measure_msKernelMean_sub_linear {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx5 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 5) P)
    {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) {Bκ : ℝ} (hκB : ∀ v t, |κ v t| ≤ Bκ)
    {θ0 : E} {a1 a2 a3 : E → ℝ} {ω : E → ℝ → ℝ} {M : ℝ}
    (hT : MsKappaTaylorThree (P.map fun z : Bool × ℝ × E => z.2.2) κ θ0 a1 a2 a3 ω M)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKdu2 : Integrable fun s => s ^ 2 * Kd s)
    (hKdu3 : Integrable fun s => s ^ 3 * Kd s) (hK0 : ∫ s, Kd s = 0)
    (hK1 : ∫ s, s * Kd s = -1) (hK2 : ∫ s, s ^ 2 * Kd s = 0)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hrh : Tendsto (fun n => r n * h n) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (u w : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε <
      |(-(∫ z, msKernelWeight Kd (h n) (θhat n ω) z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) +
          (∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) +
          ∫ v, a2 v * ⟪v, θhat n ω - θ0⟫ * (⟪v, u⟫ * ⟪v, w⟫)
            ∂(P.map fun z : Bool × ℝ × E => z.2.2)) / h n ^ 2|}) atTop (𝓝 0) := by
  refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
  obtain ⟨K, hK⟩ := hrate e he
  set C := max K 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hev := eventually_abs_integral_msKernelWeight_mul_sub_le hd hB hfB hx5 hκ hκm hκB hT
    hKdm hKd1 hKdu hKdu2 hKdu3 hK0 hK1 hK2 hh0 hh hrh hC u w (half_pos hε)
  have hr : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hrh.eventually_gt_atTop 0] with n hn
    exact pos_of_mul_pos_left hn (hh0 n).le
  filter_upwards [hev, hK, hr] with n hn hKn hr0
  refine (measure_mono fun ω hω => ?_).trans hKn
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_lt] at hcon
  have hδ : ‖θhat n ω - θ0‖ ≤ C / r n := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact (le_abs_self _).trans (hcon.trans (le_max_left _ _))
  have h1 := hn (θhat n ω - θ0) hδ
  have h0 := hn 0 (by simpa using div_nonneg hC hr0.le)
  rw [add_sub_cancel] at h1
  simp only [add_zero, inner_zero_right, mul_zero, zero_mul, integral_zero] at h0
  have hp := pow_pos (hh0 n) 2
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hω
  have := mul_pos hε hp
  have ht := abs_sub_le_iff.1 h1
  have ht0 := abs_sub_le_iff.1 h0
  rw [lt_abs] at hω
  rcases hω with hω | hω <;> linarith

/-- **The feasible estimator and its leading term**: if `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` and
`rₙ hₙ^{9/2} → ∞`, then `(H̃ₙ^MS − H̄ₙ^MS)(u, w) = o_P(hₙ²)`, where `H̃ₙ^MS` is the kernel
Hessian estimator at `θ̂ₙ` and `H̄ₙ^MS` the same at `θ₀` (Supplemental Material, pp. 17–19).
Together with `tendsto_msKernelHess_mse` this gives the approximation part of Lemma MS (ii),
`H̃ₙ^MS = H̄ₙ^MS + o_P(hₙ² + 1/√(nhₙ³)) + O_P(rₙ⁻¹)`, in the stronger form
`H̃ₙ^MS = H̄ₙ^MS + o_P(hₙ²)`
(the `O_P(rₙ⁻¹)` term is then `o_P(hₙ²)` as well).

**Deviation.** The paper reaches the approximation under `nhₙ³ → ∞` alone, using Pollard
(1989, Theorem 4.2) for the centred remainder `R_n^MS = o_P(1/√(nhₙ³))` (a manageability bound for
the kernel class with the `K̄`-based envelope). Here the remainder is bounded pathwise by
Condition K (iii) (`abs_sampleAvg_msKernelWeight_sub_le_of_bounds`), which gives
`O_P(rₙ⁻¹hₙ^{−5/2})` and needs the stronger bandwidth condition `rₙ hₙ^{9/2} → ∞` (for
`rₙ = n^{1/3}`: `hₙ ≫ n^{−2/27}`; it excludes the AMSE-optimal `hₙ ∝ n^{−1/7}`). The paper's
structure of the expected part of the remainder (linear in `θ̂ₙ − θ₀`, with an `hₙ`-free
coefficient, up to `o_P(hₙ²)`) holds under the paper's condition:
`tendsto_measure_msKernelMean_sub_linear`. -/
theorem tendsto_measure_msKernelHess_sub_div (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {Kd Kbar : ℝ → ℝ} (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n)
    (hrh : Tendsto (fun n => r n * (h n ^ 4 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θ0 : E} {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (u w : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε <
      |(msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w -
        msKernelHess Kd (h n) θ0 (fun i : Fin n => X i ω) u w) / h n ^ 2|}) atTop (𝓝 0) := by
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hn4m : Measurable fun v : E => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  have hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P := by
    refine (hx4.add (integrable_const 1)).mono' (hn2m.comp hx2m).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show ‖z.2.2‖ ^ 2 ≤ ‖z.2.2‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖z.2.2‖ ^ 2 - 1)]
  obtain ⟨cu, hcu⟩ : ∃ c : ℝ, ‖u‖ * ‖w‖ = c := ⟨_, rfl⟩
  have hcu0 : 0 ≤ cu := by rw [← hcu]; positivity
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ, B * (∫ s, Kbar s ^ 2) * (∫ z, ‖z.2.2‖ ^ 2 ∂P) = a := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [← hAdef]
    exact mul_nonneg (mul_nonneg hB (integral_nonneg fun s => sq_nonneg _))
      (integral_nonneg fun z => by positivity)
  obtain ⟨m4, hm4⟩ : ∃ a : ℝ, (∫ z, ‖z.2.2‖ ^ 4 ∂P) = a := ⟨_, rfl⟩
  have hm40 : 0 ≤ m4 := by rw [← hm4]; exact integral_nonneg fun z => by positivity
  refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
  have hδ0 : 0 < e / 3 := by positivity
  obtain ⟨K, hK⟩ := hrate (e / 3) hδ0
  set C := max K 1 + A / (e / 3) + m4 / (e / 3) with hCdef
  have hq1 : 0 ≤ A / (e / 3) := by positivity
  have hq2 : 0 ≤ m4 / (e / 3) := by positivity
  have hC1 : 1 ≤ C := by linarith [le_max_right K 1]
  have hCK : K ≤ C := by linarith [le_max_left K 1]
  have hC0 : 0 < C := by linarith
  have hCa : A / C ≤ e / 3 := by
    rw [div_le_iff₀ hC0]
    have h1 : A = A / (e / 3) * (e / 3) := by field_simp
    nlinarith [le_max_right K 1]
  have hCb : m4 / C ≤ e / 3 := by
    rw [div_le_iff₀ hC0]
    have h1 : m4 = m4 / (e / 3) * (e / 3) := by field_simp
    nlinarith [le_max_right K 1]
  have E4 : ∀ᶠ n in atTop, cu * C ^ 2 / ε + 1 ≤ r n * (h n ^ 4 * Real.sqrt (h n)) :=
    hrh.eventually_ge_atTop _
  filter_upwards [hK, eventually_gt_atTop 0, E4] with n h1 h2 h4
  have hn0 : 0 < h n := hh0 n
  have hsq : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 hn0
  have hD : 0 < h n ^ 4 * Real.sqrt (h n) := by positivity
  have hr0 : 0 < r n := by
    have : 0 < cu * C ^ 2 / ε + 1 := by positivity
    exact pos_of_mul_pos_left (lt_of_lt_of_le this h4) hD.le
  have hbnd : cu * C ^ 2 / (r n * (h n ^ 2 * Real.sqrt (h n))) / h n ^ 2 ≤ ε := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : cu * C ^ 2 / ε ≤ r n * (h n ^ 4 * Real.sqrt (h n)) := by linarith
    rw [div_le_iff₀ hε] at this
    have e1 : r n * (h n ^ 2 * Real.sqrt (h n)) * h n ^ 2 = r n * (h n ^ 4 * Real.sqrt (h n)) := by
      ring
    rw [e1]
    nlinarith
  have hmA2 := measure_lt_sampleAvg_kbar_le hd hB hfB hx2 hKbarm hKbar2 hn0 θ0 hX hlawn hC0 h2
  rw [hAdef] at hmA2
  have hmA3 := measure_lt_sampleAvg_le_ofReal hX hlawn (hn4m.comp hx2m)
    (fun z => pow_nonneg (norm_nonneg _) 4) hx4 h2 hC0
  have hm4' : ∫ z, ((fun v : E => ‖v‖ ^ 4) ∘ fun z : Bool × ℝ × E => z.2.2) z ∂P = m4 := hm4
  rw [hm4'] at hmA3
  set A1 := {ω | K < |r n * ‖θhat n ω - θ0‖|} with hA1
  set A2 := {ω | C * h n < (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖(X i ω).2.2‖ ^ 2 * Kbar (((X i ω).2.1 + ⟪(X i ω).2.2, θ0⟫) / h n) ^ 2} with hA2
  set A3 := {ω | C < (n : ℝ)⁻¹ * ∑ i : Fin n, ((fun v : E => ‖v‖ ^ 4) ∘
    fun z : Bool × ℝ × E => z.2.2) (X i ω)} with hA3
  have hsub : {ω | ε < |(msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w -
      msKernelHess Kd (h n) θ0 (fun i : Fin n => X i ω) u w) / h n ^ 2|} ⊆ A1 ∪ A2 ∪ A3 := by
    intro ω hω
    by_contra hcon
    simp only [hA1, hA2, hA3, mem_union, not_or, mem_ofPred_eq, not_lt,
      Function.comp_apply] at hcon
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := hcon
    have hθ : ‖θhat n ω - θ0‖ ≤ C / r n := by
      rw [le_div_iff₀ hr0, mul_comm]
      exact (le_abs_self _).trans (ha1.trans hCK)
    have hTdiff := abs_sampleAvg_msKernelWeight_sub_le_of_bounds hKbar hsq
      (Real.sq_sqrt hn0.le).symm (θhat n ω) θ0 u w (fun i : Fin n => X i ω) hr0 hθ ha2 ha3
    rw [hcu] at hTdiff
    rw [mem_ofPred_eq, msKernelHess_apply, msKernelHess_apply] at hω
    have hp := pow_pos hn0 2
    rw [abs_div, abs_of_pos hp] at hω
    have e2 : -((n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) (θhat n ω) (X i ω) *
          (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫)) -
        -((n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) θ0 (X i ω) *
          (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫)) =
        -((n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) (θhat n ω) (X i ω) *
          (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) θ0 (X i ω) *
          (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫)) := by ring
    rw [e2, abs_neg] at hω
    have := div_le_div_of_nonneg_right hTdiff hp.le
    linarith
  calc μ {ω | ε < |(msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w -
        msKernelHess Kd (h n) θ0 (fun i : Fin n => X i ω) u w) / h n ^ 2|}
      ≤ μ (A1 ∪ A2 ∪ A3) := measure_mono hsub
    _ ≤ μ A1 + μ A2 + μ A3 := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
        gcongr
        · exact hmA2.trans (ENNReal.ofReal_le_ofReal hCa)
        · exact hmA3.trans (ENNReal.ofReal_le_ofReal hCb)
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) hδ0.le]
        ring_nf

end Approximation

/-! ### Non-vacuity: the law with `d = 2` and the biweight kernel -/

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The biweight kernel derivative is `(15/4)(s³ − s)` on `[−1, 1]` and `0` off it. -/
theorem biweightDeriv_eq_indicator :
    biweightDeriv = (Icc (-1 : ℝ) 1).indicator fun s => 15 / 4 * (s ^ 3 - s) := by
  funext s
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hs]
    simp only [biweightDeriv, unitClamp_of_mem hs]
  · rw [indicator_of_notMem hs, biweightDeriv_eq_zero hs]

theorem integrable_pow_mul_biweightDeriv (k : ℕ) :
    Integrable fun s => s ^ k * biweightDeriv s := by
  have hc : Continuous fun s => s ^ k * biweightDeriv s :=
    (continuous_pow k).mul continuous_biweightDeriv
  have hs : HasCompactSupport fun s => s ^ k * biweightDeriv s :=
    hasCompactSupport_of_eq_zero_off_Icc fun _ hu => by
      rw [biweightDeriv_eq_zero hu, mul_zero]
  exact hc.integrable_of_hasCompactSupport hs

theorem integral_sq_mul_biweightDeriv : ∫ s, s ^ 2 * biweightDeriv s = 0 := by
  have e : (fun s => s ^ 2 * biweightDeriv s) =
      (Icc (-1 : ℝ) 1).indicator fun s => 15 / 4 * (s ^ 5 - s ^ 3) := by
    rw [biweightDeriv_eq_indicator]
    funext s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs, indicator_of_mem hs]; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuous_pow 5).intervalIntegrable _ _)
      ((continuous_pow 3).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num

/-- `∫ K̇² = 15/7` for the biweight kernel. -/
theorem integral_biweightDeriv_sq : ∫ s, biweightDeriv s ^ 2 = 15 / 7 := by
  have e : (fun s => biweightDeriv s ^ 2) =
      (Icc (-1 : ℝ) 1).indicator fun s => 225 / 16 * (s ^ 6 - 2 * s ^ 4 + s ^ 2) := by
    rw [biweightDeriv_eq_indicator]
    funext s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs, indicator_of_mem hs]; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]; norm_num
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
  have i1 := intervalIntegral.integral_add (μ := volume) (a := -1) (b := 1)
    (f := fun x : ℝ => x ^ 6 - 2 * x ^ 4) (g := fun x : ℝ => x ^ 2)
    (((continuous_pow 6).sub ((continuous_pow 4).const_mul 2)).intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_sub (μ := volume) (a := -1) (b := 1)
    (f := fun x : ℝ => x ^ 6) (g := fun x : ℝ => 2 * x ^ 4)
    ((continuous_pow 6).intervalIntegrable _ _)
    (((continuous_pow 4).const_mul 2).intervalIntegrable _ _)
  rw [i1, i2, intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

theorem integrable_norm_x2_pow_five_msVecExample :
    Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 5) msVecExample := by
  have hm : Measurable fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 5 :=
    (measurable_snd.comp measurable_snd).norm.pow_const 5
  have hint : ∀ j : Fin 2, Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 5)
      (ermExample.map (msVecEmbed (msVecBasis j))) := fun j =>
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_msVecEmbed _).aemeasurable).2 (by
        simp only [Function.comp_def, msVecEmbed]; exact integrable_const _)
  exact (hint 0).smul_measure_nnreal.add_measure (hint 1).smul_measure_nnreal

/-- The modulus `ω(τ) = 8 · 1(τ > 1/2)` of the expansion for `msVecExample`. -/
noncomputable def msVecModulus (_v : E2) (τ : ℝ) : ℝ := (Ioi (2⁻¹ : ℝ)).indicator 8 τ

/-- **The third-order expansion for the model**: at the band centre `1/2`,
`κ(v, 1/2 + w) = 2w` for `|w| ≤ 1/2` and `0` otherwise, so `MsKappaTaylorThree` holds with
`a₁ = 2`, `a₂ = a₃ = 0` and `ω = 8 · 1(τ > 1/2)`. -/
theorem msKappaTaylorThree_msVecExample :
    MsKappaTaylorThree (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) msVecSignedDensity
      msVecTheta0 (fun _ => 2) (fun _ => 0) (fun _ => 0) msVecModulus 8 := by
  have hind : ∀ τ, (Ioi (2⁻¹ : ℝ)).indicator (8 : ℝ → ℝ) τ = if 2⁻¹ < τ then 8 else 0 :=
    fun τ => by simp [indicator, mem_Ioi]
  refine ⟨measurable_const, measurable_const, measurable_const, ?_, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num, fun v τ => ?_, fun v τ => ?_, fun v => ?_, ?_,
    ?_⟩
  · exact (measurable_const.indicator measurableSet_Ioi).comp measurable_snd
  · simp only [msVecModulus, hind]; split_ifs <;> norm_num
  · simp only [msVecModulus, hind]; split_ifs <;> norm_num
  · intro a _ b _ hab
    simp only [msVecModulus, hind]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · norm_num
    · exact le_rfl
  · refine Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))] with τ hτ
    simp only [msVecModulus, hind]
    split_ifs with h
    · exact absurd hτ (not_lt.2 h.le)
    · rfl
  · filter_upwards [ae_map_x2_msVecExample] with v hv w
    have h0 : -⟪v, msVecTheta0⟫ = 2⁻¹ := by
      rcases hv with rfl | rfl <;> rw [inner_basis_msVecTheta0] <;> norm_num
    rw [h0]
    have hc : msVecSignedDensity v 2⁻¹ = 0 := by
      simp only [msVecSignedDensity]
      rw [indicator_of_mem (by norm_num : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1)]
      norm_num
    rw [hc]
    simp only [msVecModulus, hind, zero_mul, zero_div, add_zero, zero_add]
    by_cases hw : |w| ≤ 2⁻¹
    · have hmem : 2⁻¹ + w ∈ Icc (0 : ℝ) 1 := by
        rw [abs_le] at hw; constructor <;> linarith [hw.1, hw.2]
      simp only [msVecSignedDensity]
      simp only [indicator_of_mem hmem, not_lt.2 hw, ite_false]
      norm_num
      ring
    · rw [not_le] at hw
      have hmem : 2⁻¹ + w ∉ Icc (0 : ℝ) 1 := by
        intro h
        rcases le_or_gt 0 w with h' | h'
        · rw [abs_of_nonneg h'] at hw; linarith [h.2]
        · rw [abs_of_neg h'] at hw; linarith [h.1]
      simp only [msVecSignedDensity]
      simp only [indicator_of_notMem hmem, hw, ite_true]
      rw [zero_sub, abs_neg, abs_mul, abs_two]
      have h4 : (1 : ℝ) / 4 ≤ |w| ^ 2 := by nlinarith [abs_nonneg w]
      nlinarith [abs_nonneg w]

/-- **Non-vacuity of Lemma MS (ii)** (`tendsto_msKernelHess_mse`): for the law `msVecExample`
(`d = 2`; `x₂` a standard basis vector `b₀`, `b₁` of `ℝ²` with probability `1/2` each,
`x₁ ~ Uniform[0, 1]` independent, `P(y = 1 | x) = x₁`, `θ₀ = −(b₀ + b₁)/2`), the biweight kernel
derivative and any bandwidths `hₙ ↓ 0`, the leading term `H̄ₙ^MS` of the kernel Hessian
estimator satisfies, for the entry `(b₀, b₀)` (where `H_MS(b₀, b₀) = 1`),
`E[(H̄ₙ^MS(b₀, b₀) − 1)²] = (15/14)/(nhₙ³) + o(hₙ⁴ + 1/(nhₙ³))`: the variance constant is
`V = E[f(x₂, 1/2)⟪x₂, b₀⟫⁴] ∫ K̇² = (1/2)(15/7) = 15/14 > 0`, and the bias constant vanishes
(`κ` is linear near the band centre, so `a₃ = 0`). The data are the coordinates of the canonical
i.i.d. sequence. -/
theorem tendsto_msKernelHess_mse_msVecExample {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      ((∫ ω, (msKernelHess biweightDeriv (h n) msVecTheta0 (fun i : Fin n => ω i)
          (msVecBasis 0) (msVecBasis 0) - 1) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => msVecExample)) - 15 / 14 / (n * h n ^ 3)) /
        (h n ^ 4 + 1 / (n * h n ^ 3))) atTop (𝓝 0) := by
  have hT := msKappaTaylorThree_msVecExample
  have hfc : ∀ᵐ v ∂(msVecExample.map fun z : Bool × ℝ × E2 => z.2.2),
      ContinuousAt (msVecDensity v) (-⟪v, msVecTheta0⟫) := by
    filter_upwards [ae_map_x2_msVecExample] with v hv
    have h0 : -⟪v, msVecTheta0⟫ = 2⁻¹ := by
      rcases hv with rfl | rfl <;> rw [inner_basis_msVecTheta0] <;> norm_num
    rw [h0]
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hmem] with s hs
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self hs)]
  have h := tendsto_msKernelHess_mse msVecExample hasMsCondDensity_msVecExample
    measurable_msVecDensity msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_pow_five_msVecExample hfc hasSignedIndexDensity_msVecExample
    measurable_msVecSignedDensity abs_msVecSignedDensity_le hT
    continuous_biweightDeriv.measurable integrable_biweightDeriv integrable_mul_biweightDeriv
    (integrable_pow_mul_biweightDeriv 2) (integrable_pow_mul_biweightDeriv 3)
    integrable_biweightDeriv_sq integral_biweightDeriv integral_mul_biweightDeriv
    integral_sq_mul_biweightDeriv hh0 hh (fun i => measurable_pi_apply i)
    (fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n) (msVecBasis 0) (msVecBasis 0)
  have hH : ∫ v, (fun _ => (2 : ℝ)) v * (⟪v, msVecBasis 0⟫ * ⟪v, msVecBasis 0⟫)
      ∂(msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) = 1 := by
    rw [integral_map_x2_msVecExample (by fun_prop), msVec_inner_basis_basis,
      msVec_inner_basis_basis]
    norm_num
  have hV : ∫ v, msVecDensity v (-⟪v, msVecTheta0⟫) *
      (⟪v, msVecBasis 0⟫ * ⟪v, msVecBasis 0⟫) ^ 2
      ∂(msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) = 2⁻¹ := by
    rw [integral_map_x2_msVecExample (by
      refine (measurable_msVecDensity.comp (measurable_id.prodMk ?_)).mul (by fun_prop)
      exact (continuous_id.inner continuous_const).measurable.neg),
      msVec_inner_basis_basis, msVec_inner_basis_basis, inner_basis_msVecTheta0,
      inner_basis_msVecTheta0]
    simp [msVecDensity, indicator_of_mem (show (2⁻¹ : ℝ) ∈ Icc 0 1 by norm_num)]
  rw [hH, hV, integral_biweightDeriv_sq] at h
  simp only [zero_mul, integral_zero, mul_zero, zero_pow two_ne_zero, sub_zero] at h
  refine h.congr fun n => ?_
  norm_num

end Example

end CubeRoot

end EmpiricalProcess
