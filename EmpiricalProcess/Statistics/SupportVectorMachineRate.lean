/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators
import EmpiricalProcess.Statistics.SupportVectorMachineMargin

/-!
# Rates of convergence for support vector machines

van der Vaart and Wellner (2023), §3.4.12, the rate discussion after Lemma 3.4.30
(pp. 466–467): a support vector machine `θ̂ₙ` (approximately) minimizes the penalized empirical
hinge risk `ℙₙ m_θ + λ̂ₙ² J(θ)²` over a class of classifiers, and Theorem 3.4.6 is applied with
`θₙ,₀ = θ₀` (the Bayes classifier), an approximation `θₙ` of `θ₀`, and the discrepancy
`d²(θ, θ₀) = P(m_θ − m_θ₀)`. Lemma 3.4.29 turns the rate for `d(θ̂ₙ, θ₀)` into the same rate for the
root of the excess classification risk, and its margin bound reduces the modulus of
Theorem 3.4.6 to the modulus (3.4.31).

## Main results

* `shiftModSup_le_svmModSup`: the modulus of Theorem 3.4.6 for the SVM is bounded by the
  modulus (3.4.31), a supremum over `{θ : λJ(θ) < δ, ‖m_θ − m_θ₀‖²_{P,2} ≤ ρ(δ)}` with
  `ρ(δ) = 5Bδ² + 18 C^{1/(ϰ+1)} δ^{2ϰ/(ϰ+1)}` (Lemma 3.4.29's margin bound).
* `svm_rate`: **the rate theorem for support vector machines** (p. 466). With the bias
  condition `P(m_{θₙ} − m_θ₀) ≤ δₙ²` (the second term of (3.4.33)) and the rate condition
  `φₙ(δₙ) ≲ √n δₙ²` for a bound `φₙ` of the modulus (3.4.31),
  `max(d(θ̂ₙ, θ₀), λ̂ₙ J(θ̂ₙ)) = O*_P(δₙ + λ̂ₙ J(θₙ))`.
* `svm_classification_rate`: the same rate for `(P ℓ_θ̂ₙ − P ℓ_θ₀)^{1/2}`, the root of the
  excess classification risk (p. 466).

## Generality and encodings

* The data `Zₙ : Ωₙ → (𝒳 × {−1, 1})ⁿ` are arbitrary (no independence is used in the deduction;
  it enters only through the modulus bound `φₙ`, which is a hypothesis); the measures `Prₙ` are
  finite; `θ̂ₙ` is an arbitrary map; the classifier sets `Sₙ` are arbitrary sets of measurable
  functions; the penalty `J ≥ 0` is arbitrary (the book: the RKHS norm). The smoothing
  parameters `λ̂ₙ` may be random, as in Theorem 3.4.6.
* The margin bound of Lemma 3.4.29 needs a sup-norm bound on `θ − θ₀`. It is required only on
  the penalty-localized sets: `λₙJ(θ) < δ` must imply `|θ − θ₀| ≤ Bₙ(δ)`, with `Bₙ(δ)` allowed to
  grow with `δ`. This covers the book's localized bound `Bₙ(δ) = (δ/λₙ) sup_x √K(x, x) + 1` from
  (3.4.32) (`abs_featureFun_le`); a uniform bound is the special case `Bₙ(δ) = B`. Where the
  book bounds `‖θ − θ₀‖_∞` inside the modulus without a sup-norm restriction on `Sₙ` (for
  example with intercepts, via Lemma 3.4.30), that bound must be supplied through `Bₙ` here.
* `θ̂ₙ` is a near-minimizer in the sense of Theorem 3.4.6: `ℙₙ m_θ̂ + λ̂²J(θ̂)² ≤
  ℙₙ m_{θₙ} + λ̂²J(θₙ)² + O*_P(δₙ²)`. The book's "`O*_P`" statements are the event bound of
  `penalized_rate`.
* The book's modulus is bounded by an expectation; here, as in `penalized_rate`, by an outer
  integral over events `Eₙ` with `Prₙ(Eₙᶜ) → 0`, with the one-sided shifted form of
  Theorem 3.4.6 (constant `c < 1`).

## Not formalized

* The bound of the modulus (3.4.31) by entropy integrals (Theorem 2.14.17 for the classes
  `{m_θ}`), and the choice of `δₙ`, `λₙ`, `θₙ` in Examples 3.4.35–3.4.37; these depend on entropy
  bounds for RKHS balls (Theorems 2.7.4, 2.7.16) and on Gaussian-process facts. They enter
  `svm_rate` through the hypotheses `hmod`, `hφ`, `hrate` and `hbias`. A bias bound of the form
  `hbias` is supplied by Lemma 3.4.34 (`hingeExcess_smoothClassifier_le`). The RKHS of the
  series kernel of Example 3.4.37 is identified in `ReproducingKernelSeries.lean`. Parts of
  these steps are proved elsewhere: the localization radius and the entropy transfer
  `{θ} → {m_θ}` of (3.4.31) in `SupportVectorMachineEntropy.lean`; the modulus bound of
  Example 3.4.37 and its rate inequalities (`hφ` with `α = 3/2`, `hrate`) in
  `SupportVectorMachineSeries.lean`; the deterministic steps of Examples 3.4.35–3.4.36 in
  `SupportVectorMachineKernelExamples.lean`.
* There is no non-vacuity example for `svm_rate` with a random, nondegenerate estimator; the
  deduction is that of `penalized_rate`, whose non-vacuity is `penalized_rate_nonvacuous`.
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
open SievedMEstimators MEstimators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The empirical hinge risk `ℙₙ m_θ = n⁻¹ ∑ᵢ (1 − Yᵢθ(Xᵢ))⁺`. -/
noncomputable def empHingeRisk {n : ℕ} (Z : Fin n → 𝒳 × Bool) (θ : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, hingeLoss θ (Z i)

/-- The excess hinge risk `d²(θ, θ₀) = P m_θ − P m_θ₀`, `P = μ ⊗ κ`. -/
noncomputable def hingeExcessRisk (μ : Measure 𝒳) (κ : Kernel 𝒳 Bool) (θ : 𝒳 → ℝ) : ℝ :=
  ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)

/-- The excess classification risk `P ℓ_θ − P ℓ_θ₀`. -/
noncomputable def zeroOneExcessRisk (μ : Measure 𝒳) (κ : Kernel 𝒳 Bool) (θ : 𝒳 → ℝ) : ℝ :=
  ∫ z, signZeroOneLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, signZeroOneLoss (bayesRule κ) z ∂(μ ⊗ₘ κ)

/-- The radius `ρ(δ) = 5Bδ² + 18 C^{1/(ϰ+1)} (δ²)^{ϰ/(ϰ+1)}` of the margin bound. -/
noncomputable def marginRadius (B C kap δ : ℝ) : ℝ :=
  5 * B * δ ^ 2 + 18 * C ^ (1 / (kap + 1)) * (δ ^ 2) ^ (kap / (kap + 1))

/-- The modulus (3.4.31) (p. 466) in the one-sided shifted form of Theorem 3.4.6:
`sup {s (W(θ) − W(θ₁) − cδ²) : θ ∈ S, λJ(θ) < δ, ‖m_θ − m_θ₀‖²_{P,2} ≤ ρ(δ)}⁺`. -/
noncomputable def svmModSup (μ : Measure 𝒳) (κ : Kernel 𝒳 Bool) (S : Set (𝒳 → ℝ))
    (J : (𝒳 → ℝ) → ℝ) (lam c s B C kap : ℝ) (W : (𝒳 → ℝ) → ℝ) (θ1 : 𝒳 → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : 𝒳 → ℝ) (_ : θ ∈ S ∧ lam * J θ < δ ∧
      ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤ marginRadius B C kap δ),
    ENNReal.ofReal (s * (W θ - W θ1 - c * δ ^ 2))

theorem hingeExcessRisk_nonneg (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    0 ≤ hingeExcessRisk μ κ θ := by
  rw [hingeExcessRisk, integral_hingeLoss_sub_eq μ κ hθ hθi]
  exact integral_nonneg fun x => hingeExcess_nonneg (condProb_mem κ x).1 (condProb_mem κ x).2 _

/-- **The modulus reduction** (p. 466): if the classifiers with `λJ(θ) < δ` satisfy
`|θ − θ₀| ≤ B` (the book: `B = δ/λ · sup √K + 1` by (3.4.32)), then under the margin condition
the localization `d(θ, θ₀) < δ` of Theorem 3.4.6 implies the localization
`‖m_θ − m_θ₀‖²_{P,2} ≤ ρ(δ)` of (3.4.31), so the modulus of Theorem 3.4.6 is at most (3.4.31). -/
theorem shiftModSup_le_svmModSup (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {S : Set (𝒳 → ℝ)} (J : (𝒳 → ℝ) → ℝ) (lam : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    {δ : ℝ} (hS : ∀ θ ∈ S, Measurable θ ∧ (lam * J θ < δ → ∀ x, |θ x - bayesRule κ x| ≤ B))
    {C kap : ℝ} (hC : 0 < C) (hk : 0 < kap)
    (hmargin : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| ≤ t} ≤ C * t ^ kap)
    (c s : ℝ) (W : (𝒳 → ℝ) → ℝ) (θ1 : 𝒳 → ℝ) :
    shiftModSup S (fun θ => Real.sqrt (hingeExcessRisk μ κ θ)) J lam c s W θ1 δ ≤
      svmModSup μ κ S J lam c s B C kap W θ1 δ := by
  unfold shiftModSup svmModSup
  refine iSup₂_le fun θ hθ => ?_
  obtain ⟨hθS, hd, hJ⟩ := hθ
  obtain ⟨hθm, hθB'⟩ := hS θ hθS
  have hθB := hθB' hJ
  have hδ : 0 < δ := lt_of_le_of_lt (Real.sqrt_nonneg _) hd
  have he0 := hingeExcessRisk_nonneg μ κ hθm (integrable_of_abs_sub_bayesRule_le μ κ hθm hθB)
  have he : hingeExcessRisk μ κ θ < δ ^ 2 := (Real.sqrt_lt' hδ).1 hd
  have hm := integral_sq_hingeLoss_sub_le_margin μ κ hθm hθB hC hk hmargin
  have hρ : ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
      marginRadius B C kap δ := by
    refine hm.trans ?_
    unfold marginRadius
    change 5 * B * hingeExcessRisk μ κ θ +
      18 * C ^ (1 / (kap + 1)) * hingeExcessRisk μ κ θ ^ (kap / (kap + 1)) ≤ _
    have h1 : 5 * B * hingeExcessRisk μ κ θ ≤ 5 * B * δ ^ 2 :=
      mul_le_mul_of_nonneg_left he.le (by positivity)
    have h2 : hingeExcessRisk μ κ θ ^ (kap / (kap + 1)) ≤ (δ ^ 2) ^ (kap / (kap + 1)) :=
      Real.rpow_le_rpow he0 he.le (by positivity)
    have h3 : 0 ≤ 18 * C ^ (1 / (kap + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  exact le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ lam * J θ < δ ∧
      ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) ≤
        marginRadius B C kap δ) => ENNReal.ofReal (s * (W θ - W θ1 - c * δ ^ 2)))
    θ ⟨hθS, hJ, hρ⟩ le_rfl

/-- **Rate theorem for support vector machines** (p. 466: Theorem 3.4.6 with `θₙ,₀ = θ₀` and
`d²(θ, θ₀) = P(m_θ − m_θ₀)`, the modulus bounded through Lemma 3.4.29). Let the classifier sets
`Sₙ` consist of measurable `θ` with `|θ − θ₀| ≤ Bₙ(δ)` whenever `λₙJ(θ) < δ` (the modulus
(3.4.31) at radius `δ` then uses `Bₙ(δ)`), let the margin condition `μ(|η − 1/2| ≤ t) ≤ C t^ϰ`
hold, let `θ̂ₙ ∈ Sₙ` be a near-minimizer of the penalized empirical
hinge risk `ℙₙ m_θ + λ̂ₙ² J(θ)²` relative to an approximation `θₙ` of `θ₀` with bias
`P(m_{θₙ} − m_θ₀) ≤ δₙ²`, and let `φₙ` bound the modulus (3.4.31) with
`φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`α < 2`) and `φₙ(δₙ) ≤ C' sₙ δₙ²`. Then
`max(d(θ̂ₙ, θ₀), λ̂ₙ J(θ̂ₙ)) = O*_P(δₙ + λ̂ₙ J(θₙ))` on `{λ̂ₙ ≥ λₙ, d(θ̂ₙ, θ₀) > δ̄ₙ}`. -/
theorem svm_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Pr : ∀ n, Measure (Ω n))
    [∀ n, IsFiniteMeasure (Pr n)] (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] (Z : ∀ n, Ω n → Fin n → 𝒳 × Bool) (S : ℕ → Set (𝒳 → ℝ))
    (J : (𝒳 → ℝ) → ℝ) (hJ : ∀ θ, 0 ≤ J θ) (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n)
    (B : ℕ → ℝ → ℝ) (hB0 : ∀ n δ', 0 ≤ B n δ')
    (hS : ∀ n, ∀ θ ∈ S n, Measurable θ ∧
      ∀ δ', lam n * J θ < δ' → ∀ x, |θ x - bayesRule κ x| ≤ B n δ')
    {C kap : ℝ} (hC : 0 < C) (hk : 0 < kap)
    (hmargin : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| ≤ t} ≤ C * t ^ kap)
    (θ1 : ℕ → 𝒳 → ℝ) (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n)
    (lamh : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n)) (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    {c α C' : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hα : α < 2) (hC' : 0 ≤ C')
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hbias : ∀ᶠ n in atTop, hingeExcessRisk μ κ (θ1 n) ≤ δ n ^ 2)
    (hE : Tendsto (fun n => Pr n (E n)ᶜ) atTop (𝓝 0))
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (Pr n) ((E n).indicator fun ω =>
      svmModSup μ κ (S n) J (lam n) c (s n) (B n δ') C kap
        (fun θ => -empHingeRisk (Z n ω) θ + ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ)) (θ1 n) δ') ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C' * s n * δ n ^ 2)
    (hnear : BoundedOuterProb Pr fun n ω => max 0
      (((-empHingeRisk (Z n ω) (θ1 n) - lamh n ω ^ 2 * J (θ1 n) ^ 2) -
        (-empHingeRisk (Z n ω) (θh n ω) - lamh n ω ^ 2 * J (θh n ω) ^ 2)) / δ n ^ 2)) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      Pr n {ω | lam n ≤ lamh n ω ∧ δbar n < Real.sqrt (hingeExcessRisk μ κ (θh n ω)) ∧
        R * (δ n + lamh n ω * J (θ1 n)) <
          max (Real.sqrt (hingeExcessRisk μ κ (θh n ω))) (lamh n ω * J (θh n ω))} ≤
        ENNReal.ofReal ε := by
  refine penalized_rate Pr S (fun _ => bayesRule κ) θ1 θh hθh
    (fun n ω θ => -empHingeRisk (Z n ω) θ)
    (fun _ _ θ => -∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ))
    (fun _ _ θ => Real.sqrt (hingeExcessRisk μ κ θ)) (fun _ _ θ => J θ) (fun _ _ θ => hJ θ)
    lam hlam lamh E δbar δ s φ hc0 hc1 hα hC' hδ hs ?_ ?_ hE ?_ hφ hrate hnear
  · refine Eventually.of_forall fun n ω θ hθ _ => ?_
    obtain ⟨hθm, hθB'⟩ := hS n θ hθ
    have hθB := hθB' (lam n * J θ + 1) (by linarith)
    have he0 := hingeExcessRisk_nonneg μ κ hθm (integrable_of_abs_sub_bayesRule_le μ κ hθm hθB)
    rw [Real.sq_sqrt he0, hingeExcessRisk]
    linarith
  · filter_upwards [hbias] with n hn ω
    rw [hingeExcessRisk] at hn
    linarith
  · filter_upwards [hmod] with n hn δ' hδ'
    refine le_trans (outerLIntegral_mono fun ω => indicator_le_indicator ?_) (hn δ' hδ')
    have := shiftModSup_le_svmModSup μ κ J (lam n) (hB0 n δ')
      (fun θ hθ => ⟨(hS n θ hθ).1, (hS n θ hθ).2 δ'⟩) hC hk hmargin c (s n)
      (fun θ => -empHingeRisk (Z n ω) θ + ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ)) (θ1 n)
    simpa only [sub_neg_eq_add] using this

/-- The root of the excess classification risk is at most `d(θ, θ₀)` (Lemma 3.4.29). -/
theorem sqrt_zeroOneExcessRisk_le (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    Real.sqrt (zeroOneExcessRisk μ κ θ) ≤ Real.sqrt (hingeExcessRisk μ κ θ) :=
  Real.sqrt_le_sqrt (integral_signZeroOneLoss_sub_le_hingeLoss_sub μ κ hθ hθi)

/-- **The classification rate of support vector machines** (p. 466): under the hypotheses of
`svm_rate`, the root of the excess classification risk `(P ℓ_θ̂ₙ − P ℓ_θ₀)^{1/2}` satisfies the
same bound, `max((P ℓ_θ̂ₙ − P ℓ_θ₀)^{1/2}, λ̂ₙ J(θ̂ₙ)) = O*_P(δₙ + λ̂ₙ J(θₙ))`. -/
theorem svm_classification_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (Pr n)] (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] (Z : ∀ n, Ω n → Fin n → 𝒳 × Bool)
    (S : ℕ → Set (𝒳 → ℝ)) (J : (𝒳 → ℝ) → ℝ) (hJ : ∀ θ, 0 ≤ J θ) (lam : ℕ → ℝ)
    (hlam : ∀ n, 0 ≤ lam n) (B : ℕ → ℝ → ℝ) (hB0 : ∀ n δ', 0 ≤ B n δ')
    (hS : ∀ n, ∀ θ ∈ S n, Measurable θ ∧
      ∀ δ', lam n * J θ < δ' → ∀ x, |θ x - bayesRule κ x| ≤ B n δ')
    {C kap : ℝ} (hC : 0 < C) (hk : 0 < kap)
    (hmargin : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| ≤ t} ≤ C * t ^ kap)
    (θ1 : ℕ → 𝒳 → ℝ) (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n)
    (lamh : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n)) (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    {c α C' : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hα : α < 2) (hC' : 0 ≤ C')
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hbias : ∀ᶠ n in atTop, hingeExcessRisk μ κ (θ1 n) ≤ δ n ^ 2)
    (hE : Tendsto (fun n => Pr n (E n)ᶜ) atTop (𝓝 0))
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (Pr n) ((E n).indicator fun ω =>
      svmModSup μ κ (S n) J (lam n) c (s n) (B n δ') C kap
        (fun θ => -empHingeRisk (Z n ω) θ + ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ)) (θ1 n) δ') ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C' * s n * δ n ^ 2)
    (hnear : BoundedOuterProb Pr fun n ω => max 0
      (((-empHingeRisk (Z n ω) (θ1 n) - lamh n ω ^ 2 * J (θ1 n) ^ 2) -
        (-empHingeRisk (Z n ω) (θh n ω) - lamh n ω ^ 2 * J (θh n ω) ^ 2)) / δ n ^ 2)) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      Pr n {ω | lam n ≤ lamh n ω ∧ δbar n < Real.sqrt (zeroOneExcessRisk μ κ (θh n ω)) ∧
        R * (δ n + lamh n ω * J (θ1 n)) <
          max (Real.sqrt (zeroOneExcessRisk μ κ (θh n ω))) (lamh n ω * J (θh n ω))} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := svm_rate Pr μ κ Z S J hJ lam hlam B hB0 hS hC hk hmargin θ1 θh hθh lamh E
    δbar δ s φ hc0 hc1 hα hC' hδ hs hbias hE hmod hφ hrate hnear ε hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  obtain ⟨h1, h2, h3⟩ := hω
  obtain ⟨hθm, hθB'⟩ := hS n _ (hθh n ω)
  have hθB := hθB' (lam n * J (θh n ω) + 1) (by linarith)
  have hle := sqrt_zeroOneExcessRisk_le μ κ hθm (integrable_of_abs_sub_bayesRule_le μ κ hθm hθB)
  exact ⟨h1, lt_of_lt_of_le h2 hle, lt_of_lt_of_le h3 (max_le_max hle le_rfl)⟩

end EmpiricalProcess.SupportVectorMachines
