/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionBootstrapAS

/-!
# The asymptotic variance of distortion risk measures

E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*,
Risks 6 (2018), 96 (BZ18): the variance `σ_F²` defined before Theorem 1 (p. 3; also (3), p. 2,
after Stigler (1974)), and Theorem 1, (4)–(5) (p. 3). Definitions and encodings as in
`Literature/WeightedEmpiricalDF.lean` (`empiricalCDF`, `iicKernelIntegral`, `unitUniform`),
`Literature/DistortionBootstrap.lean` (Efron's bootstrap `bootEmpiricalCDF`, `unifLaw`, `dBL`)
and `Statistics/DistortionFunctional.lean` (`distortionOfCDF`, `avarDistortion`).

## The problem

The library's normal limits for `ρ_g(𝔽ₙ) = distortionOfCDF g 𝔽ₙ`
(`distortionOfCDF_empiricalCDF_weakConv_gaussian`, and the bootstrap versions) have the variance
`Var_P ψ` of the influence function `ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx`. BZ18 write the
limit as `N(0, σ_F²)` with
`σ_F² = ∫∫ g′(F(x₀)) Γ(x₀, x₁) g′(F(x₁)) dx₀ dx₁`, `Γ(x₀, x₁) = F(x₀ ∧ x₁)(1 − F(x₀ ∨ x₁))`,
the covariance function of the `F`-Brownian bridge. This file proves that the two agree and
restates the limits with `σ_F²`, with a non-degenerate example.

## Main declarations

* `cdfBridgeCov F x₀ x₁ = F(x₀ ∧ x₁)(1 − F(x₀ ∨ x₁))`; `integral_indicator_sub_cdf_mul`: it is the
  covariance of `1_{X ≤ x₀}` and `1_{X ≤ x₁}`.
* `variance_iicKernelIntegral_eq`: for bounded measurable `c` and `∫ y² dP < ∞`,
  `(x₀, x₁) ↦ c(x₀) Γ(x₀, x₁) c(x₁)` is integrable on `ℝ²` and
  `Var_P ψ_c = ∫ (∫ c(x₀) Γ(x₀, x₁) c(x₁) dx₁) dx₀` (Fubini on `P ⊗ λ ⊗ λ`).
* `distortionAsymVar g F` (BZ18's `σ_F²`) and `variance_iicKernelIntegral_eq_distortionAsymVar`
  (Lipschitz `g`), `distortionAsymVar_nonneg`.
* Limits with `N(0, σ_F²)`: `distortionOfCDF_empiricalCDF_weakConv_asymVar` (the central limit
  theorem, BZ18, (4)), `distortionOfCDF_empiricalCDF_bootstrap_asymVar` (Efron's bootstrap in
  outer probability) and `distortionOfCDF_empiricalCDF_bootstrap_ae_asymVar` (Efron's bootstrap
  almost surely, BZ18, (5), scheme S1, for every Lipschitz `g` strictly differentiable at `F(x)`
  for a.e. `x`).
* Non-degenerate example: for `AVaR_{1/2}` under the uniform law on `[0, 1]`,
  `ψ(y) = −2 min(y, 1/2)` on `[0, ∞)` (`iicKernelIntegral_avar_unitUniform`), and
  `σ_F² = Var ψ = 5/48` (`variance_iicKernelIntegral_avar_unitUniform`,
  `distortionAsymVar_avar_unitUniform`); `avar_empiricalCDF_asymVar_unitUniform` verifies every
  hypothesis and gives the three limits `N(0, 5/48)`.

## Conventions and deviations

* The double integral is iterated, `∫ (∫ … dx₁) dx₀`, and the integrand is shown to be integrable
  on `ℝ²` (so the order does not matter). BZ18 state it without these details.
* `σ_F²` is defined with `deriv g`; where `g` is not differentiable `deriv g = 0`, and the
  hypotheses ask differentiability at `F(x)` for a.e. `x`, as in the library's normal limits
  (including where `F(x) ∈ {0, 1}`, see `Literature/WeightedEmpiricalDF.lean`).
* The moment hypothesis is `∫ y² dP < ∞`, used for Fubini; under the weight hypotheses of the
  bootstrap theorems it is derived (`memLp_id_of_weightedIndicator_le`). It also follows from
  `∫ φ² dF < ∞` and `∫ 1/φ < ∞` for a weight function in BZ18's sense (`φ ≥ 1` continuous,
  nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, p. 6), since `φ` is then an envelope
  of the weighted class; it does not follow for a general continuous `φ ≥ 1` (which may dip to
  `1` on short intervals). BZ18, Theorem 1 (p. 3), is stated for any continuous `φ ≥ 1` but is
  derived from their Corollary 1 (p. 8), which assumes a weight function.
* AVaR is the library's lower-tail `avarDistortion p`; BZ18's upper-tail `R_α` is related by
  `X ↦ −X`, `α = 1 − p` (see `Literature/DistortionBootstrap.lean`).

## Positivity of `σ_F²`

Only `σ_F² ≥ 0` is proved here; positivity is characterized in
`Literature/DistortionAsymVarPos.lean` (`distortionAsymVar_pos_iff`): for nondecreasing
Lipschitz `g` and `∫ y² dP < ∞`, `σ_F² > 0` if and only if `g′ ∘ F ≠ 0` on a subset of
`{0 < F < 1}` of positive Lebesgue measure; for AVaR at level `p ∈ (0, 1]`, if and only if `F`
takes a value in `(0, p)`.

## Not formalized

* The limit `L` of `φ √n (𝔽ₙ − F)` itself is identified with the law of the weighted
  `F`-Brownian bridge in `Literature/WeightedBrownianBridge.lean` (with its image under the linear
  derivative shown to be `N(0, σ_F²)`); a direct Fubini computation of that variance under `L`
  is not formalized.
* Dependent data (the second summand of BZ18's `Γ` for β-mixing data, Theorem 3) and collective
  risks (`σ_{p,F}²`, Theorem 2).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

section Covariance

/-- The covariance function `Γ(x₀, x₁) = F(x₀ ∧ x₁) (1 − F(x₀ ∨ x₁))` of the `F`-Brownian
bridge. -/
noncomputable def cdfBridgeCov (F : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ := F (min x₀ x₁) * (1 - F (max x₀ x₁))

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- `F(x₀ ∧ x₁) − F(x₀) F(x₁) = Γ(x₀, x₁)` (for any function `F`). -/
theorem sub_mul_eq_cdfBridgeCov (F : ℝ → ℝ) (x₀ x₁ : ℝ) :
    F (min x₀ x₁) - F x₀ * F x₁ = cdfBridgeCov F x₀ x₁ := by
  unfold cdfBridgeCov
  rcases le_total x₀ x₁ with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

/-- **The covariance of half-line indicators**:
`∫ (1_{y ≤ x₀} − F(x₀)) (1_{y ≤ x₁} − F(x₁)) dP(y) = Γ(x₀, x₁)`. -/
theorem integral_indicator_sub_cdf_mul (x₀ x₁ : ℝ) :
    ∫ y, ((Iic x₀).indicator (fun _ => (1 : ℝ)) y - cdf P x₀) *
      ((Iic x₁).indicator (fun _ => (1 : ℝ)) y - cdf P x₁) ∂P = cdfBridgeCov (cdf P) x₀ x₁ := by
  have hi : ∀ x : ℝ, Integrable ((Iic x).indicator fun _ => (1 : ℝ)) P := fun x =>
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hI : ∀ x : ℝ, ∫ y, (Iic x).indicator (fun _ => (1 : ℝ)) y ∂P = cdf P x := fun x => by
    rw [integral_indicator_const _ measurableSet_Iic, cdf_eq_real, smul_eq_mul, mul_one]
  have e : (fun y => ((Iic x₀).indicator (fun _ => (1 : ℝ)) y - cdf P x₀) *
      ((Iic x₁).indicator (fun _ => (1 : ℝ)) y - cdf P x₁)) = fun y =>
      ((Iic (min x₀ x₁)).indicator (fun _ => (1 : ℝ)) y -
        cdf P x₁ * (Iic x₀).indicator (fun _ => (1 : ℝ)) y) -
        (cdf P x₀ * (Iic x₁).indicator (fun _ => (1 : ℝ)) y - cdf P x₀ * cdf P x₁) := by
    funext y
    by_cases h0 : y ≤ x₀ <;> by_cases h1 : y ≤ x₁ <;> simp [indicator, h0, h1] <;> ring
  have hc : ∀ (k x : ℝ), Integrable (fun y => k * (Iic x).indicator (fun _ => (1 : ℝ)) y) P :=
    fun k x => (hi x).const_mul k
  have h1 : Integrable (fun y => (Iic (min x₀ x₁)).indicator (fun _ => (1 : ℝ)) y -
      cdf P x₁ * (Iic x₀).indicator (fun _ => (1 : ℝ)) y) P := (hi _).sub (hc _ _)
  have h2 : Integrable (fun y => cdf P x₀ * (Iic x₁).indicator (fun _ => (1 : ℝ)) y -
      cdf P x₀ * cdf P x₁) P := (hc _ _).sub (integrable_const _)
  rw [e, integral_sub h1 h2, integral_sub (hi _) (hc _ _), integral_sub (hc _ _)
      (integrable_const _), integral_const_mul, integral_const_mul, hI, hI, hI, integral_const,
    probReal_univ, one_smul, ← sub_mul_eq_cdfBridgeCov]
  ring

variable {c : ℝ → ℝ} {C : ℝ}

/-- `x ↦ F(x) − 1_{0 ≤ x}` is Lebesgue integrable when `∫ |y| dP < ∞`. -/
theorem integrable_cdf_sub_indicator (hX1 : Integrable id P) :
    Integrable fun x => cdf P x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x := by
  have := (integrable_mul_cdf_sub_and_eq P (c := fun _ => (1 : ℝ)) (C := 1) measurable_const
    (fun _ => by simp) hX1).1
  simpa using this

omit [IsProbabilityMeasure P] in
/-- `|1_{y ≤ x} − F(x)| ≤ 1_{[min(y,0), max(y,0))}(x) + |F(x) − 1_{0 ≤ x}|`. -/
theorem abs_indicator_sub_cdf_le (x y : ℝ) :
    |(Iic x).indicator (fun _ => (1 : ℝ)) y - cdf P x| ≤
      (Ico (min y 0) (max y 0)).indicator (fun _ => (1 : ℝ)) x +
        |cdf P x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x| := by
  have e : (Iic x).indicator (fun _ => (1 : ℝ)) y - cdf P x =
      ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x) -
        (cdf P x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (abs_iicKernel_le x y) le_rfl)

private lemma measurable_iic_product {c : ℝ → ℝ} (hc : Measurable c)
    {m : ℝ → ℝ → ℝ} (hmm : Measurable fun p : ℝ × ℝ => m p.1 p.2) :
    Measurable fun q : ℝ × (ℝ × ℝ) => c q.2.1 * m q.1 q.2.1 * (c q.2.2 * m q.1 q.2.2) := by
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ) => c q.2.1 * m q.1 q.2.1 :=
    (hc.comp (measurable_fst.comp measurable_snd)).mul
      (hmm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun q : ℝ × (ℝ × ℝ) => c q.2.2 * m q.1 q.2.2 :=
    (hc.comp (measurable_snd.comp measurable_snd)).mul
      (hmm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact h1.mul h2

/-- **The asymptotic variance as a double integral of the Brownian bridge covariance**: for a
bounded measurable `c` and a law `P` with `∫ y² dP < ∞`, the function
`(x₀, x₁) ↦ c(x₀) Γ(x₀, x₁) c(x₁)` is Lebesgue integrable on `ℝ²` and
`Var_P ψ_c = ∫∫ c(x₀) Γ(x₀, x₁) c(x₁) dx₁ dx₀`, `ψ_c = iicKernelIntegral c`,
`Γ(x₀, x₁) = F(x₀ ∧ x₁)(1 − F(x₀ ∨ x₁))`. Proof: `ψ_c(y) − P ψ_c = ∫ c(x) (1_{y ≤ x} − F(x)) dx`,
so `(ψ_c(y) − P ψ_c)²` is an integral over `ℝ²`; Fubini on `P ⊗ λ ⊗ λ` (dominated by
`C² (1_{[min(y,0), max(y,0))} + |F − 1_{[0,∞)}|)^{⊗ 2}`, whose integral is
`C² (|y| + ∫ |F − 1_{[0,∞)}|)²`), and `integral_indicator_sub_cdf_mul`. -/
theorem variance_iicKernelIntegral_eq (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hX2 : MemLp id 2 P) :
    Integrable (fun z : ℝ × ℝ => c z.1 * cdfBridgeCov (cdf P) z.1 z.2 * c z.2)
      (volume.prod volume) ∧
    Var[iicKernelIntegral c; P] = ∫ x₀, ∫ x₁, c x₀ * cdfBridgeCov (cdf P) x₀ x₁ * c x₁ := by
  have hX1 : Integrable id P := hX2.integrable one_le_two
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set a : ℝ → ℝ := fun x => cdf P x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x with ha
  have hai : Integrable a := integrable_cdf_sub_indicator P hX1
  have ham : Measurable a :=
    (monotone_cdf P).measurable.sub (measurable_const.indicator measurableSet_Ici)
  set m : ℝ → ℝ → ℝ := fun y x => (Iic x).indicator (fun _ => (1 : ℝ)) y - cdf P x with hm
  set B : ℝ → ℝ → ℝ := fun y x =>
    C * ((Ico (min y 0) (max y 0)).indicator (fun _ => (1 : ℝ)) x + |a x|) with hB
  have hB0 : ∀ y x, 0 ≤ B y x := fun y x =>
    mul_nonneg hC0 (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
  have hmB : ∀ y x, |c x * m y x| ≤ B y x := fun y x => by
    rw [abs_mul]
    exact mul_le_mul (hC x) (abs_indicator_sub_cdf_le P x y) (abs_nonneg _) hC0
  have hmm : Measurable fun p : ℝ × ℝ => m p.1 p.2 := by
    have e : (fun p : ℝ × ℝ => (Iic p.2).indicator (fun _ => (1 : ℝ)) p.1) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun _ => (1 : ℝ) := by
      funext p
      simp only [indicator, mem_Iic, mem_ofPred_eq]
    have h1 : Measurable fun p : ℝ × ℝ => (Iic p.2).indicator (fun _ => (1 : ℝ)) p.1 := by
      rw [e]
      exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
    exact h1.sub ((monotone_cdf P).measurable.comp measurable_snd)
  have hBm : Measurable fun p : ℝ × ℝ => B p.1 p.2 := by
    have e : (fun p : ℝ × ℝ => (Ico (min p.1 0) (max p.1 0)).indicator (fun _ => (1 : ℝ)) p.2) =
        {p : ℝ × ℝ | min p.1 0 ≤ p.2 ∧ p.2 < max p.1 0}.indicator fun _ => (1 : ℝ) := by
      funext p
      simp only [indicator, mem_Ico, mem_ofPred_eq]
    have h1 : Measurable fun p : ℝ × ℝ =>
        (Ico (min p.1 0) (max p.1 0)).indicator (fun _ => (1 : ℝ)) p.2 := by
      rw [e]
      exact measurable_const.indicator ((measurableSet_le (measurable_fst.min measurable_const)
        measurable_snd).inter (measurableSet_lt measurable_snd
          (measurable_fst.max measurable_const)))
    exact measurable_const.mul (h1.add (continuous_abs.measurable.comp (ham.comp measurable_snd)))
  have hBi : ∀ y, Integrable (B y) := fun y =>
    ((integrable_indicator_Ico_one _ _).add hai.abs).const_mul C
  have hBint : ∀ y, ∫ x, B y x = C * (|y| + ∫ x, |a x|) := fun y => by
    simp only [hB]
    rw [integral_const_mul, integral_add (integrable_indicator_Ico_one _ _) hai.abs,
      integral_indicator_Ico_min_max]
  set A := ∫ x, |a x| with hA
  have hBfm : Measurable fun q : ℝ × (ℝ × ℝ) => B q.1 q.2.1 * B q.1 q.2.2 :=
    (hBm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hBm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hBf : Integrable (fun q : ℝ × (ℝ × ℝ) => B q.1 q.2.1 * B q.1 q.2.2)
      (P.prod (volume.prod volume)) := by
    refine (integrable_prod_iff hBfm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => (hBi y).mul_prod (hBi y), ?_⟩
    have e : (fun y => ∫ z, ‖B y z.1 * B y z.2‖ ∂(volume.prod volume)) = fun y =>
        C ^ 2 * id y ^ 2 + (2 * C ^ 2 * A) * |id y| + C ^ 2 * A ^ 2 := by
      funext y
      have : (fun z : ℝ × ℝ => ‖B y z.1 * B y z.2‖) = fun z => B y z.1 * B y z.2 := by
        funext z
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hB0 _ _) (hB0 _ _))]
      rw [this, integral_prod_mul (B y) (B y), hBint, id, ← sq_abs y]
      ring
    rw [e]
    exact ((hX2.integrable_sq.const_mul _).add (hX1.abs.const_mul _)).add (integrable_const _)
  set H : ℝ → ℝ × ℝ → ℝ := fun y z => c z.1 * m y z.1 * (c z.2 * m y z.2) with hH
  have hHm : Measurable (Function.uncurry H) := measurable_iic_product (m := m) hc hmm
  have hHi : Integrable (Function.uncurry H) (P.prod (volume.prod volume)) := by
    refine hBf.mono' hHm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hH, Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_mul (hmB _ _) (hmB _ _) (abs_nonneg _) (hB0 _ _)
  have hinner : ∀ z : ℝ × ℝ, ∫ y, H y z ∂P = c z.1 * cdfBridgeCov (cdf P) z.1 z.2 * c z.2 :=
    fun z => by
      have e : (fun y => H y z) = fun y => (c z.1 * c z.2) * (m y z.1 * m y z.2) := by
        funext y; simp only [hH]; ring
      rw [e, integral_const_mul]
      simp only [hm]
      rw [integral_indicator_sub_cdf_mul]
      ring
  have hGi : Integrable (fun z : ℝ × ℝ => c z.1 * cdfBridgeCov (cdf P) z.1 z.2 * c z.2)
      (volume.prod volume) :=
    hHi.integral_prod_right.congr (ae_of_all _ fun z => hinner z)
  refine ⟨hGi, ?_⟩
  have hψy : ∀ y, iicKernelIntegral c y - ∫ y', iicKernelIntegral c y' ∂P =
      ∫ x, c x * m y x := fun y => by
    obtain ⟨h1, h2⟩ := integrable_mul_cdf_sub_and_eq P hc hC hX1
    rw [← h2, iicKernelIntegral, ← integral_sub (integrable_mul_iicKernel hc hC y) h1]
    congr 1
    funext x
    simp only [hm]
    ring
  rw [variance_eq_integral (measurable_iicKernelIntegral hc).aemeasurable]
  have hsq : ∀ y, (iicKernelIntegral c y - ∫ y', iicKernelIntegral c y' ∂P) ^ 2 =
      ∫ z, H y z ∂(volume.prod volume) := fun y => by
    rw [hψy, sq, ← integral_prod_mul (fun x => c x * m y x) (fun x => c x * m y x)]
  simp only [hsq]
  rw [integral_integral_swap hHi]
  simp only [hinner]
  exact integral_prod _ hGi

end Covariance


/-! ### The normal limits with the variance of Beutner and Zähle -/

section AsymVar

/-- **The asymptotic variance of a distortion risk measure** at a distribution function `F`
(Beutner and Zähle (2018), `σ_F²` before Theorem 1, p. 3; Stigler (1974)):
`σ_F² = ∫∫ g′(F(x₀)) Γ(x₀, x₁) g′(F(x₁)) dx₁ dx₀`, `Γ = cdfBridgeCov F`. -/
noncomputable def distortionAsymVar (g F : ℝ → ℝ) : ℝ :=
  ∫ x₀, ∫ x₁, deriv g (F x₀) * cdfBridgeCov F x₀ x₁ * deriv g (F x₁)

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- For a Lipschitz `g` and `∫ y² dP < ∞`, the variance `Var_P ψ` of the influence function
`ψ = iicKernelIntegral (g′ ∘ F)` is `σ_F²` (`variance_iicKernelIntegral_eq`); in particular
`σ_F² ≥ 0`. -/
theorem variance_iicKernelIntegral_eq_distortionAsymVar {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hX2 : MemLp id 2 P) :
    Var[iicKernelIntegral (fun x => deriv g (cdf P x)); P] = distortionAsymVar g (cdf P) :=
  (variance_iicKernelIntegral_eq P ((measurable_deriv g).comp (monotone_cdf P).measurable)
    (fun x => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg) hX2).2

theorem distortionAsymVar_nonneg {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hX2 : MemLp id 2 P) : 0 ≤ distortionAsymVar g (cdf P) := by
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar P hg hX2]
  exact variance_nonneg _ _

/-- **Asymptotic normality of distortion risk measures with the variance of Beutner and
Zähle** (BZ18, Theorem 1, (4), p. 3, there for AVaR; Beutner and Zähle (2010), Theorem 2.5
with Remark 2.6; Stigler (1974)): under the hypotheses of
`distortionOfCDF_empiricalCDF_weakConv_gaussian` with `∫ y² dP < ∞` in place of its two moment
conditions, `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ N(0, σ_F²)`,
`σ_F² = ∫∫ g′(F(x₀)) F(x₀ ∧ x₁)(1 − F(x₀ ∨ x₁)) g′(F(x₁)) dx₁ dx₀` (`distortionAsymVar`). -/
theorem distortionOfCDF_empiricalCDF_weakConv_asymVar {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) (hX2 : MemLp id 2 P) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
      (gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal) := by
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar P hg hX2]
  exact distortionOfCDF_empiricalCDF_weakConv_gaussian P hφ hφ0 hDon hg hw hF hd
    (hX2.integrable one_le_two)
    (memLp_iicKernelIntegral P ((measurable_deriv g).comp (monotone_cdf P).measurable)
      (fun x => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg) hX2)

/-- **Efron's bootstrap for distortion risk measures, in outer probability, with the limit
`N(0, σ_F²)`** (the in-outer-probability form of BZ18, Theorem 1, (5), scheme S1): under the
hypotheses of `distortionOfCDF_empiricalCDF_bootstrap_gaussian`, the statistic satisfies
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ N(0, σ_F²)` and the conditional law of `√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))`
converges to `N(0, σ_F²)` in outer probability. `∫ y² dP < ∞` follows from the weight
hypotheses (`memLp_id_of_weightedIndicator_le`). -/
theorem distortionOfCDF_empiricalCDF_bootstrap_asymVar {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
      (gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
      dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
        (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
        (gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal)}) atTop (𝓝 0) := by
  have hX2 := memLp_id_of_weightedIndicator_le P hφ0 hw hG2 hG
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  refine ⟨distortionOfCDF_empiricalCDF_weakConv_asymVar P
    (measurable_of_continuousWithinAt_Ioi hφr) hφ0 hDon hg hw hF hd hX2, ?_⟩
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar P hg hX2]
  exact distortionOfCDF_empiricalCDF_bootstrap_gaussian P hφ0 hφr hGm hG2 hG hg hw hF hd

/-- **Efron's bootstrap for distortion risk measures, almost surely, with the limit
`N(0, σ_F²)`** (BZ18, Theorem 1, (5), p. 3, scheme S1, for every Lipschitz distortion strictly
differentiable at `F(x)` for a.e. `x`): under the hypotheses of
`distortionOfCDF_empiricalCDF_bootstrap_ae`, for `P^ℕ`-a.e. data sequence the conditional law of
`√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converges to `N(0, σ_F²)` for `d_BL`. Proof: the limit `L ∘ ρ̇⁻¹` of
`distortionOfCDF_empiricalCDF_bootstrap_ae` is the limit of `√n (ρ_g(𝔽ₙ) − ρ_g(F))`
(`distortionOfCDF_empiricalCDF_bootstrap`, the two laws `L` agree by `WeakConv.unique`), which is
`N(0, σ_F²)` (`distortionOfCDF_empiricalCDF_weakConv_asymVar`). -/
theorem distortionOfCDF_empiricalCDF_bootstrap_ae_asymVar {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x)) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
      Real.sqrt n * (distortionOfCDF g (bootEmpiricalCDF n ω I) -
        distortionOfCDF g (empiricalCDF n ω)))
      (gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal)) atTop (𝓝 0) := by
  have hX2 := memLp_id_of_weightedIndicator_le P hφ0 hw hG2 hG
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  obtain ⟨L, hL, -, hconv, hae⟩ :=
    distortionOfCDF_empiricalCDF_bootstrap_ae P hφ0 hφr hGm hG2 hG hg hw hF hd
  obtain ⟨L', hL', -, hconv', hstat, -⟩ := distortionOfCDF_empiricalCDF_bootstrap P hφ0 hφr hGm
    hG2 hG hg hw hF (hd.mono fun _ hx => hx.hasDerivAt)
  have : IsProbabilityMeasure L := hL
  have : IsProbabilityMeasure L' := hL'
  have hLL : L = L' := hconv.unique hconv'
  have hgauss := distortionOfCDF_empiricalCDF_weakConv_asymVar P
    (measurable_of_continuousWithinAt_Ioi hφr) hφ0 hDon hg hw hF
    (hd.mono fun _ hx => hx.hasDerivAt.differentiableAt) hX2
  rw [hLL, hstat.unique hgauss] at hae
  exact hae

end AsymVar


/-! ### A non-degenerate example: AVaR at level `1/2` under the uniform law -/

section UniformExample

/-- `g′(F(x)) = 2 · 1_{x < 1/2}` for a.e. `x`, for `g = avarDistortion (1/2)` and the uniform
distribution function on `[0, 1]`. -/
theorem deriv_avarDistortion_cdf_unitUniform_ae :
    (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x)) =ᵐ[volume]
      (Iio (1 / 2 : ℝ)).indicator fun _ => (2 : ℝ) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 / 2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hne] with x hx
  have hF : cdf unitUniform x ≠ 1 / 2 := fun h =>
    hx ((uniformCDF_eq_half_iff x).1 (by rwa [cdf_unitUniform] at h))
  rw [(hasDerivAt_avarDistortion (by norm_num) hF).deriv, cdf_unitUniform]
  unfold uniformCDF
  by_cases h : x < 1 / 2
  · have h1 : max 0 (min x 1) < 1 / 2 :=
      max_lt (by norm_num) ((min_le_left _ _).trans_lt h)
    simp only [h1, ite_true, indicator_of_mem (show x ∈ Iio (1 / 2 : ℝ) from h)]
    norm_num
  · have h1 : ¬ max 0 (min x 1) < 1 / 2 := by
      push Not at h ⊢
      exact le_max_of_le_right (le_min h (by norm_num))
    simp only [h1, ite_false, indicator_of_notMem (show x ∉ Iio (1 / 2 : ℝ) from h)]

/-- **The influence function of `AVaR_{1/2}` under the uniform law**: `ψ(y) = −2 min(y, 1/2)`
for `y ≥ 0`. -/
theorem iicKernelIntegral_avar_unitUniform {y : ℝ} (hy : 0 ≤ y) :
    iicKernelIntegral (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x)) y =
      -2 * min y (1 / 2) := by
  unfold iicKernelIntegral
  have e : ∀ x : ℝ, (Iio (1 / 2 : ℝ)).indicator (fun _ => (2 : ℝ)) x *
      ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x) =
      -2 * (Ico 0 (min y (1 / 2))).indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases h0 : 0 ≤ x
    · by_cases hyx : y ≤ x
      · have : x ∉ Ico 0 (min y (1 / 2)) := fun h => absurd ((min_le_left _ _).trans hyx)
          (not_le.2 h.2)
        rw [indicator_of_notMem this, indicator_of_mem (show y ∈ Iic x from hyx),
          indicator_of_mem (show x ∈ Ici (0 : ℝ) from h0)]
        ring
      · push Not at hyx
        by_cases hx : x < 1 / 2
        · have : x ∈ Ico 0 (min y (1 / 2)) := ⟨h0, lt_min hyx hx⟩
          rw [indicator_of_mem this, indicator_of_mem (show x ∈ Iio (1 / 2 : ℝ) from hx),
            indicator_of_notMem (show y ∉ Iic x from not_le.2 hyx),
            indicator_of_mem (show x ∈ Ici (0 : ℝ) from h0)]
          ring
        · have : x ∉ Ico 0 (min y (1 / 2)) := fun h => hx (h.2.trans_le (min_le_right _ _))
          rw [indicator_of_notMem this, indicator_of_notMem (show x ∉ Iio (1 / 2 : ℝ) from hx)]
          ring
    · push Not at h0
      have hyx : y ∉ Iic x := not_le.2 (h0.trans_le hy)
      have : x ∉ Ico 0 (min y (1 / 2)) := fun h => absurd h.1 (not_le.2 h0)
      rw [indicator_of_notMem this, indicator_of_notMem hyx,
        indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le.2 h0)]
      ring
  have hcong : ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
      ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x) =
      ∫ x, (Iio (1 / 2 : ℝ)).indicator (fun _ => (2 : ℝ)) x *
        ((Iic x).indicator (fun _ => (1 : ℝ)) y - (Ici (0 : ℝ)).indicator (fun _ => 1) x) :=
    integral_congr_ae (deriv_avarDistortion_cdf_unitUniform_ae.mono fun x hx => by
      simp only [hx])
  rw [hcong, funext e, integral_const_mul, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (le_min hy (by norm_num)), smul_eq_mul, mul_one, sub_zero]

/-- **The asymptotic variance of the empirical `AVaR_{1/2}` under the uniform law on `[0, 1]`**:
`Var ψ = Var(2 min(U, 1/2)) = 5/48`. -/
theorem variance_iicKernelIntegral_avar_unitUniform :
    Var[iicKernelIntegral (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x));
      unitUniform] = 5 / 48 := by
  have hae : iicKernelIntegral (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x))
      =ᵐ[unitUniform] fun y => -2 * min y (1 / 2) := by
    unfold unitUniform
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact iicKernelIntegral_avar_unitUniform hy.1
  have hfm : Measurable fun y : ℝ => -2 * min y (1 / 2) :=
    measurable_const.mul (measurable_id.min measurable_const)
  have hbd : ∀ᵐ y ∂unitUniform, ‖-2 * min y (1 / 2)‖ ≤ 1 := by
    unfold unitUniform
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [min_le_right y (1 / 2)]
    · nlinarith [le_min hy.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have hm : MemLp (fun y : ℝ => -2 * min y (1 / 2)) 2 unitUniform :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 hbd
  rw [variance_congr hae, variance_eq_sub hm]
  have hint : ∀ f : ℝ → ℝ, ∫ y, f y ∂unitUniform = ∫ y in (0 : ℝ)..1, f y := fun f => by
    rw [unitUniform, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous fun y : ℝ => -2 * min y (1 / 2) := by fun_prop
  have hlo : Set.EqOn (fun y : ℝ => -2 * min y (1 / 2)) (fun y => -2 * y)
      (uIcc 0 (1 / 2)) := fun y hy => by
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [min_eq_left hy.2]
  have hhi : Set.EqOn (fun y : ℝ => -2 * min y (1 / 2)) (fun _ => -1)
      (uIcc (1 / 2) 1) := fun y hy => by
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [min_eq_right hy.1]
    norm_num
  have h1 : ∫ y, -2 * min y (1 / 2) ∂unitUniform = -3 / 4 := by
    rw [hint, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_congr hlo, intervalIntegral.integral_congr hhi,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  have h2 : ∫ y, ((fun y : ℝ => -2 * min y (1 / 2)) ^ 2) y ∂unitUniform = 2 / 3 := by
    have hc2 : Continuous fun y : ℝ => ((fun y : ℝ => -2 * min y (1 / 2)) ^ 2) y := by
      simp only [Pi.pow_apply]; fun_prop
    have hlo2 : Set.EqOn (fun y : ℝ => ((fun y : ℝ => -2 * min y (1 / 2)) ^ 2) y)
        (fun y => 4 * y ^ 2) (uIcc 0 (1 / 2)) := fun y hy => by
      simp only [Pi.pow_apply, hlo hy]
      ring
    have hhi2 : Set.EqOn (fun y : ℝ => ((fun y : ℝ => -2 * min y (1 / 2)) ^ 2) y)
        (fun _ => 1) (uIcc (1 / 2) 1) := fun y hy => by
      simp only [Pi.pow_apply, hhi hy]
      norm_num
    rw [hint, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_congr hlo2, intervalIntegral.integral_congr hhi2,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    norm_num
  rw [h2, h1]
  norm_num

/-- `σ_F² = 5/48` for `AVaR_{1/2}` under the uniform law on `[0, 1]` (BZ18's double-integral
form, `distortionAsymVar`); in particular the limit law is not degenerate. -/
theorem distortionAsymVar_avar_unitUniform :
    distortionAsymVar (avarDistortion (1 / 2)) (cdf unitUniform) = 5 / 48 := by
  have hX2 : MemLp id 2 unitUniform := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    unfold unitUniform
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le, id]
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar unitUniform
    (lipschitzWith_avarDistortion (by norm_num : (0 : ℝ) < 1 / 2)) hX2]
  exact variance_iicKernelIntegral_avar_unitUniform

/-- **Non-degenerate non-vacuity: the empirical `AVaR_{1/2}` under the uniform law on `[0, 1]`
and its Efron bootstrap**, with the weight `φ(t) = (1 + |t|)²` (envelope `G = φ`): every
hypothesis of `distortionOfCDF_empiricalCDF_bootstrap_asymVar` and
`distortionOfCDF_empiricalCDF_bootstrap_ae_asymVar` is verified and `σ_F² = 5/48`, so
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ N(0, 5/48)`, the conditional law of
`√n (AVaR_{1/2}(𝔽*ₙ) − AVaR_{1/2}(𝔽ₙ))` converges to `N(0, 5/48)` in outer probability, and
almost surely. -/
theorem avar_empiricalCDF_asymVar_unitUniform :
    WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
      (gaussianReal 0 (5 / 48 : ℝ).toNNReal) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
      dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (bootEmpiricalCDF n ω I) -
          distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
        (gaussianReal 0 (5 / 48 : ℝ).toNNReal)}) atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂canonLaw unitUniform, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
      Real.sqrt n * (distortionOfCDF (avarDistortion (1 / 2)) (bootEmpiricalCDF n ω I) -
        distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
      (gaussianReal 0 (5 / 48 : ℝ).toNNReal)) atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hae := measure_eq_zero_iff_ae_notMem.1 hFp
  have h1 := distortionOfCDF_empiricalCDF_bootstrap_asymVar unitUniform hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
    (lipschitzWith_avarDistortion hp) hw hF
    (hae.mono fun _ hx => (hasDerivAt_avarDistortion hp hx).differentiableAt)
  have h2 := distortionOfCDF_empiricalCDF_bootstrap_ae_asymVar unitUniform hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
    (lipschitzWith_avarDistortion hp) hw hF
    (hae.mono fun _ hx => hasStrictDerivAt_avarDistortion hp hx)
  rw [distortionAsymVar_avar_unitUniform] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end UniformExample

end EmpiricalProcess
