/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootWeightedIndexSeq
import EmpiricalProcess.Literature.CubeRootPanelMaxScore

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.3: conditional maximum score

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.3 (p. 2213), Theorem 1, display (9)
(p. 2210), and its Supplemental Material, Section A.4 (Condition CMS and Corollary CMS, p. 22;
proof on pp. 22–24).

In the dynamic panel model `Y_t = 1(X_t′β₀ + Y_{t−1}γ₀ + α + u_t ≥ 0)`, `t = 1, 2, 3`, of Honoré
and Kyriazidou (2000), with `(β₀′, γ₀)′ = (1, θ₀′)′`, the data are
`z = ((Y₁, Y₂, x₁, x₂), w)` with `x₁ = X₁₂ − X₁₁`, `x₂ = ((X₂₂ − X₂₁)′, Y₃ − Y₀)′` in a
finite-dimensional real inner product space `E`, and `w = X₂ − X₃` in a real normed space `F`
(the paper: `ℝᵈ`; `d = dim F` is meaningful only for finite-dimensional `F`, since
`Module.finrank` is `0` otherwise, but the proofs do not use finite dimensionality). The
conditional maximum score estimator approximately maximizes `M̂ₙ` for

`m_n^CMS(z, θ) = y 1(x₁ + ⟪x₂, θ⟫ ≥ 0) Kₙ(w)`, `y = Y₂ − Y₁`, `Kₙ(w) = κ(w/bₙ)/bₙᵈ`
(`cmsCrit`), `d = dim F`.

It is the `n`-dependent weighted index criterion with weight `wₙ = y Kₙ(w)` and `qₙ = bₙᵈ`, so
display (9) follows from `weakConv_indexEstimator_argmax_seq`
(`EmpiricalProcess.Literature.CubeRootWeightedIndexSeq`), with `rₙ = (nbₙᵈ)^{1/3}` as stated in
Corollary CMS (`qₙ = bₙᵈ`).

## Main declarations

* `cmsKernel`, `cmsWeight`, `cmsX1`, `cmsX2`, `cmsCrit`.
* `mul_abs_cmsWeight_le`: `qₙ|wₙ| ≤ sup|κ|`, the bound behind Condition CRA (v) (p. 24).
* `weakConv_cmsEstimator_argmax`: **Theorem 1, display (9), for the conditional maximum score
  estimator**.

## What is verified and what is assumed

Verified (for the tilted criterion, as in `weakConv_indexEstimator_argmax_seq`): uniform
manageability and Pollard's inequality for every `n` (Condition CRA (i), (iii)), the first part
of Condition CRA (v) from `bₙᵈKₙ ≤ sup|κ|`, the moment bound of (iii), the Lipschitz part of (v)
and the covariance limit (iv), from bounded kernel-weighted conditional densities. The moment
bound of (i), `bₙᵈ E[y² Kₙ(w)²] ≤ A₀`, is assumed.

Assumed, in the form used: the weighted conditional densities `ψₙ` of `√(bₙᵈ) y Kₙ(w)` and `φₙ`
of `√|y Kₙ(w)|` given `(x₁, x₂)` (bounded, `ψₙ` converging locally uniformly at the index), and
`bₙᵈ E[y² Kₙ(w)²] ≤ A₀`. They follow under Condition CMS together with a bound on, and
continuity at `w = 0` of, the conditional density of `w` given `(x₁, x₂)`, which the paper's
change of variables `w = bₙv` (pp. 23–24) uses implicitly; they are not derived here. The population
parts of Condition CRA (i)–(ii) (`Mₙ → M₀`, the derivatives of `Mₙ`, `rₙ∂Mₙ(θ₀) → 0`) are
hypotheses; the paper derives them from Condition CMS (iv)–(v) through the representation
`Mₙ(θ) = ∫ ϕ_CMS(vbₙ; θ) κ(v) dv` and a kernel of order `P` with `nbₙ^{d+3P} → 0`, which is not
formalized here. The kernel need only be bounded and measurable.

## Kernel Hessian and identification

`cmsKernelHess` and `tendstoOuterProb_cmsKernelHess_cmsExample_of_rate` give kernel-Hessian
consistency for the independent localization model under verified joint bandwidths.
General varying-signed-density bias and the identification of `θ₀` (Honoré and Kyriazidou
(2000), Lemmas 6–7) remain open.

See also `condWeakConvOuterProb_cmsBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrap`) for display (10), under the
additional bandwidth condition `log n / (nbₙᵈ)^{1/3} → 0`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The criterion -/

section Criterion

/-- The kernel weight `Kₙ(w) = κ(w/b)/bᵈ`, `d = dim F` (`Module.finrank`, which is `0` for an
infinite-dimensional `F`). -/
noncomputable def cmsKernel (κ : F → ℝ) (b : ℝ) (w : F) : ℝ :=
  κ (b⁻¹ • w) / b ^ Module.finrank ℝ F

/-- The weight `y Kₙ(w)` of a conditional maximum score observation `z = ((Y₁, Y₂, x₁, x₂), w)`,
`y = Y₂ − Y₁`. -/
noncomputable def cmsWeight (κ : F → ℝ) (b : ℝ) (z : (Bool × Bool × ℝ × E) × F) : ℝ :=
  pmsY z.1 * cmsKernel κ b z.2

/-- The regressor `x₁` of a conditional maximum score observation. -/
def cmsX1 (z : (Bool × Bool × ℝ × E) × F) : ℝ := pmsX1 z.1

/-- The regressor `x₂` of a conditional maximum score observation. -/
def cmsX2 (z : (Bool × Bool × ℝ × E) × F) : E := pmsX2 z.1

/-- **The conditional maximum score criterion**
`m_n^CMS(z, θ) = y 1(x₁ + ⟪x₂, θ⟫ ≥ 0) Kₙ(w)` (Section 4.3, p. 2213), for bandwidth `b`. -/
noncomputable def cmsCrit (κ : F → ℝ) (b : ℝ) (θ : E) (z : (Bool × Bool × ℝ × E) × F) : ℝ :=
  indexCrit (cmsWeight κ b) cmsX1 cmsX2 θ z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **`qₙ|wₙ| ≤ sup|κ|`** for `qₙ = bᵈ`, `b > 0`: `bᵈ |y κ(w/b)/bᵈ| = |y||κ(w/b)| ≤ sup|κ|`
(the bound `qₙd̄ₙ ≤ sup|κ|` of the Supplemental Material, p. 24). -/
theorem mul_abs_cmsWeight_le {κ : F → ℝ} {Kκ : ℝ} (hκ : ∀ u, |κ u| ≤ Kκ) {b : ℝ} (hb : 0 < b)
    (z : (Bool × Bool × ℝ × E) × F) :
    b ^ Module.finrank ℝ F * |cmsWeight κ b z| ≤ Kκ := by
  have hbd : 0 < b ^ Module.finrank ℝ F := pow_pos hb _
  rw [cmsWeight, cmsKernel, abs_mul, abs_div, abs_of_pos hbd, ← mul_assoc,
    mul_comm (b ^ _), mul_assoc, mul_div_cancel₀ _ hbd.ne']
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_pmsY_le_one _)).trans (hκ _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_cmsWeight {κ : F → ℝ} (hκ : Measurable κ) (b : ℝ) :
    Measurable (cmsWeight (E := E) κ b) :=
  (measurable_pmsY.comp measurable_fst).mul
    ((hκ.comp (measurable_const_smul b⁻¹ |>.comp measurable_snd)).div_const _)

omit [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace F] in
theorem measurable_cmsX1 : Measurable (cmsX1 (E := E) (F := F)) :=
  measurable_pmsX1.comp measurable_fst

omit [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace F] in
theorem measurable_cmsX2 : Measurable (cmsX2 (E := E) (F := F)) :=
  measurable_pmsX2.comp measurable_fst

end Criterion

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-! ### Display (9) -/

section Display9

/-- **Theorem 1, display (9), for the conditional maximum score estimator** (Cattaneo, Jansson
and Nagasawa (2020), Section 4.3, p. 2213, and Corollary CMS of the Supplemental Material,
p. 22; `qₙ = bₙᵈ`, `rₙ = (nbₙᵈ)^{1/3}`): for a bounded measurable kernel `κ`, bandwidths
`bₙ > 0` with `nbₙᵈ → ∞`, and any approximate maximizer `θ̂ₙ ∈ Θ` of
`M̂ₙ(θ) = n⁻¹∑ᵢ yᵢ 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0) Kₙ(wᵢ)` (up to `o_P(rₙ⁻²)`),
`(nbₙᵈ)^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`, the almost surely unique maximizer of `s ↦ G₀(s) − ½ s′H₀s`,
`H₀ = −D²M₀(θ₀)`, with `G₀` a centred Gaussian process with covariance
`C(s, t) = E[ψ(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]`, where `ψ` is the locally uniform limit of
the weighted densities `ψₙ` of `√(bₙᵈ) y Kₙ(w)` (the form `C_CMS` of Corollary CMS, p. 22, after
the change of variables). The conditions are those of `weakConv_indexEstimator_argmax_seq` for
`wₙ = y Kₙ(w)`, `qₙ = bₙᵈ`, except `qₙ|wₙ| ≤ sup|κ|` and `nqₙ = rₙ³`, which are derived
(`mul_abs_cmsWeight_le`); see the module docstring for what is assumed.

**Literature input.** None.

**Non-vacuity.** `weakConv_cmsExample_argmax`
(`EmpiricalProcess.Literature.CubeRootCondMaxScoreExample`): a law with `d = 1`, the uniform
kernel and `bₙ = (n + 1)^{−1/2} → 0`, with a constructed limit process. -/
theorem weakConv_cmsEstimator_argmax (P : Measure ((Bool × Bool × ℝ × E) × F))
    [IsProbabilityMeasure P] {κ : F → ℝ} (hκm : Measurable κ) {Kκ : ℝ}
    (hκ : ∀ u, |κ u| ≤ Kκ) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hnb : Tendsto (fun n : ℕ => (n : ℝ) * b n ^ Module.finrank ℝ F) atTop atTop)
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ F * ∫ z, cmsWeight κ (b n) z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt cmsX1 cmsX2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖cmsX2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ F) * cmsWeight κ (b n) z) cmsX1 cmsX2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |cmsWeight κ (b n) z|) cmsX1 cmsX2
      (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪cmsX2 z, θ0⟫| < ρ → |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, cmsCrit κ (b n) θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) * ‖DM n θ0‖)
      atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P cmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → (Bool × Bool × ℝ × E) × F) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, cmsCrit κ (b n) (θhat n x) (x i) +
          ε / (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, cmsCrit κ (b n) θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop
      (P'.map sl) := by
  set q : ℕ → ℝ := fun n => b n ^ Module.finrank ℝ F with hqdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * q n) ^ (1 / 3 : ℝ) with hrdef
  have hq : ∀ n, 0 < q n := fun n => pow_pos (hb n) _
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (by have := hq n; positivity) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnb
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hq n; positivity)]
    norm_num
  exact weakConv_indexEstimator_argmax_seq P (w := fun n => cmsWeight κ (b n))
    (fun n => measurable_cmsWeight hκm (b n)) measurable_cmsX1 measurable_cmsX2 hq hr0 hr hrq
    (fun n z => mul_abs_cmsWeight_le hκ (hb n) z) hmom0 hd hfB hx2i hψ hψm hψ0 hψB hφ hφ0 hφB
    hΘ hΘc hη hint hψc hdet hwsep hDM hD2M hD2unif hD2c hD1 hpd hG0m hG0c hG0 hslm hsl hθhatΘ
    hnear

end Display9

end CubeRoot

end EmpiricalProcess
