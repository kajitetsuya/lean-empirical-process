/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Support vector machines: hinge loss and the kernel reduction

van der Vaart and Wellner (2023), §3.4.12 "Support Vector Machines" (pp. 460–473). A support
vector machine is a penalized empirical risk minimizer for the hinge loss
`m_θ(x, y) = (1 − yθ(x))⁺`, `y ∈ {−1, 1}`; classification is by the sign of `θ`, with the
classification loss `ℓ_θ(x, y) = 1_{yθ(x) < 0} + 1_{y = −1, θ(x) = 0}`. Labels are encoded by
`Bool` (`true ↦ 1`, `false ↦ −1`).

## Main results

* `isLeast_softMargin_hinge`, `hinge_le_softMargin`: the soft-margin program reduces to
  (3.4.27): the minimum over the slack variables of `∑ ξᵢ` subject to `ξᵢ ≥ 0`,
  `ξᵢ ≥ 1 − Yᵢ fᵢ` is attained at `ξᵢ = (1 − Yᵢ fᵢ)⁺` (p. 461).
* `inner_starProjection_feature`, `norm_starProjection_le`, `mem_of_isMinOn_featureCrit`: the
  projection step in the proof of the last assertion of **Lemma 3.4.28** (p. 462), for an
  arbitrary feature map `Φ : 𝒳 → H` into a Hilbert space: the criterion
  `n⁻¹ ∑ ℓᵢ(⟨Φ(Xᵢ), β⟩) + λ‖β‖²` does not increase under the orthogonal projection onto
  `H₀ = cl span Φ(𝒳)`, and every minimizer lies in `H₀` when `λ > 0`.
* `hingeRisk_bayesSign_le`, `zeroOneRisk_bayesSign_le`, `zeroOneRisk_sub_le_hingeRisk_sub`,
  `hingeRisk_sub_eq_of_abs_le_one`, `hingeSq_eq_of_abs_le_one`: **Lemma 3.4.29** pointwise, for
  the conditional risks given `X = x` (`η = P(Y = 1 | X = x)`).
* `integral_compProd_bool`: conditioning on the input (p. 464): for `P = μ ⊗ κ`,
  `∫ f dP = ∫ (η f(·, 1) + (1 − η) f(·, −1)) dμ`.
* `integral_signZeroOneLoss_bayes_le`, `integral_hingeLoss_bayes_le`,
  `integral_signZeroOneLoss_sub_le_hingeLoss_sub`, `integral_hingeLoss_sub_eq_of_abs_le_one`,
  `integral_sq_hingeLoss_sub_eq_of_abs_le_one`: **Lemma 3.4.29** first assertion and (iii).

## Generality relative to the book

* Lemma 3.4.28: no reproducing-kernel structure is needed for the projection argument (any
  feature map into any Hilbert space; arbitrary losses `ℓᵢ`); the existence of the RKHS and
  parts (i)–(v) are in `ReproducingKernelFeature.lean` and `ReproducingKernelExistence.lean`.
* Lemma 3.4.29: the joint law is `μ ⊗ κ` for an arbitrary Markov kernel `κ` from inputs to labels
  (every law on `𝒳 × {−1, 1}` with marginal `μ` has this form when a regular conditional law
  exists); the minimization of `P m_θ` is over all measurable `μ`-integrable `θ` (without
  integrability the Bochner integral is `0` and the statement fails).

## Continued elsewhere

* Lemma 3.4.28 (i)–(iii) for the space of a feature map, the identification of the two
  optimization problems over `H` and over the RKHS, and (3.4.32):
  `ReproducingKernelFeature.lean`.
* The margin-condition bound of Lemma 3.4.29, its parts (i)–(ii) and Lemma 3.4.30:
  `SupportVectorMachineMargin.lean`. Lemma 3.4.34: `SupportVectorMachineBias.lean`. The rate
  theorem for SVMs (pp. 466–467): `SupportVectorMachineRate.lean`.
* The existence of a feature map for every symmetric nonnegative-definite kernel and
  Lemma 3.4.28 (iv)–(v): `ReproducingKernelExistence.lean`. The RKHS of the series kernel of
  Example 3.4.37: `ReproducingKernelSeries.lean`.

## Not formalized

* The rate computations of Examples 3.4.35–3.4.37 (they need entropy bounds for RKHS balls and
  Gaussian-process facts).
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### The soft-margin program (p. 461) -/

/-- **Soft margin = hinge** (p. 461, before (3.4.27)): for any slack `ξᵢ ≥ 0` with
`ξᵢ ≥ 1 − Yᵢ fᵢ`, `∑ (1 − Yᵢ fᵢ)⁺ ≤ ∑ ξᵢ`. -/
theorem hinge_le_softMargin {n : ℕ} (Y f ξ : Fin n → ℝ) (hξ0 : ∀ i, 0 ≤ ξ i)
    (hξ : ∀ i, 1 - Y i * f i ≤ ξ i) : ∑ i, max 0 (1 - Y i * f i) ≤ ∑ i, ξ i :=
  Finset.sum_le_sum fun i _ => max_le (hξ0 i) (hξ i)

/-- **The soft-margin program reduces to the hinge criterion** (3.4.27) (p. 461): the least
value of `∑ ξᵢ` over slack variables with `ξᵢ ≥ 0` and `ξᵢ ≥ 1 − Yᵢ fᵢ` is `∑ (1 − Yᵢ fᵢ)⁺`,
attained at `ξᵢ = (1 − Yᵢ fᵢ)⁺`. -/
theorem isLeast_softMargin_hinge {n : ℕ} (Y f : Fin n → ℝ) :
    IsLeast {v | ∃ ξ : Fin n → ℝ, (∀ i, 0 ≤ ξ i) ∧ (∀ i, 1 - Y i * f i ≤ ξ i) ∧
      v = ∑ i, ξ i} (∑ i, max 0 (1 - Y i * f i)) :=
  ⟨⟨fun i => max 0 (1 - Y i * f i), fun _ => le_max_left _ _, fun _ => le_max_right _ _, rfl⟩,
    fun _ ⟨ξ, h0, h1, hv⟩ => hv ▸ hinge_le_softMargin Y f ξ h0 h1⟩

/-! ### Lemma 3.4.28: projection onto the span of the features (p. 462) -/

section Representer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {𝒳 : Type*}

/-- The closed linear span `H₀` of the features `Φ(𝒳)`. -/
noncomputable def featureSpan (Φ : 𝒳 → H) : Submodule ℝ H :=
  (Submodule.span ℝ (range Φ)).topologicalClosure

instance (Φ : 𝒳 → H) : (featureSpan Φ).HasOrthogonalProjection := by
  have : CompleteSpace (featureSpan Φ) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

omit [CompleteSpace H] in
theorem feature_mem_featureSpan (Φ : 𝒳 → H) (x : 𝒳) : Φ x ∈ featureSpan Φ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self x))

/-- The features do not see the component orthogonal to `H₀`: `⟨Φ(x), Pβ⟩ = ⟨Φ(x), β⟩`. -/
theorem inner_starProjection_feature (Φ : 𝒳 → H) (x : 𝒳) (β : H) :
    ⟪Φ x, (featureSpan Φ).starProjection β⟫ = ⟪Φ x, β⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (feature_mem_featureSpan Φ x)]

omit [CompleteSpace H] in
/-- Pythagoras for the projection onto `H₀`: `‖β‖² = ‖Pβ‖² + ‖β − Pβ‖²`. -/
theorem norm_sq_eq_starProjection (K : Submodule ℝ H) [K.HasOrthogonalProjection] (β : H) :
    ‖β‖ ^ 2 = ‖K.starProjection β‖ ^ 2 + ‖β - K.starProjection β‖ ^ 2 := by
  have horth : ⟪K.starProjection β, β - K.starProjection β⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem β)
      (K.sub_starProjection_mem_orthogonal β)
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at this
  nlinarith [this]

omit [CompleteSpace H] in
theorem norm_starProjection_le (K : Submodule ℝ H) [K.HasOrthogonalProjection] (β : H) :
    ‖K.starProjection β‖ ≤ ‖β‖ := by
  have h := norm_sq_eq_starProjection K β
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖β - K.starProjection β‖])

/-- The feature criterion `n⁻¹ ∑ ℓᵢ(⟨Φ(Xᵢ), β⟩) + λ‖β‖²` (Lemma 3.4.28, p. 462). -/
noncomputable def featureCrit {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) (ℓ : Fin n → ℝ → ℝ)
    (lam : ℝ) (β : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ℓ i ⟪Φ (X i), β⟫ + lam * ‖β‖ ^ 2

/-- The criterion does not increase under the projection onto `H₀` (`λ ≥ 0`). -/
theorem featureCrit_starProjection_le {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳)
    (ℓ : Fin n → ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (β : H) :
    featureCrit Φ X ℓ lam ((featureSpan Φ).starProjection β) ≤ featureCrit Φ X ℓ lam β := by
  unfold featureCrit
  simp only [inner_starProjection_feature]
  have h := norm_starProjection_le (featureSpan Φ) β
  have : ‖(featureSpan Φ).starProjection β‖ ^ 2 ≤ ‖β‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

/-- **The projection step in the proof of the last assertion of Lemma 3.4.28** (p. 462): for
`λ > 0`
every minimizer over `H` of `n⁻¹ ∑ ℓᵢ(⟨Φ(Xᵢ), β⟩) + λ‖β‖²` lies in the closed span `H₀` of the
features. The losses `ℓᵢ` are arbitrary. -/
theorem mem_of_isMinOn_featureCrit {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) (ℓ : Fin n → ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {β : H} (hmin : ∀ β', featureCrit Φ X ℓ lam β ≤
      featureCrit Φ X ℓ lam β') : β ∈ featureSpan Φ := by
  by_contra hβ
  set P := (featureSpan Φ).starProjection β
  have hne : β - P ≠ 0 := fun h => hβ (by
    rw [← Submodule.starProjection_eq_self_iff]; exact (sub_eq_zero.1 h).symm)
  have hpos : 0 < ‖β - P‖ ^ 2 := by positivity
  have hpy := norm_sq_eq_starProjection (featureSpan Φ) β
  have h := hmin P
  unfold featureCrit at h
  simp only [P, inner_starProjection_feature] at h
  nlinarith

end Representer


/-! ### Lemma 3.4.29, pointwise (pp. 464–465) -/

section Pointwise

/-- The conditional hinge risk `η(1 − θ)⁺ + (1 − η)(1 + θ)⁺` given `X = x`, with
`η = P(Y = 1 | X = x)` (p. 464). -/
noncomputable def hingeRisk (η θ : ℝ) : ℝ := η * max 0 (1 - θ) + (1 - η) * max 0 (1 + θ)

/-- The conditional classification risk `η 1_{θ < 0} + (1 − η) 1_{θ ≥ 0}` (p. 464). -/
noncomputable def zeroOneRisk (η θ : ℝ) : ℝ :=
  η * (if θ < 0 then 1 else 0) + (1 - η) * (if 0 ≤ θ then 1 else 0)

/-- The Bayes classifier `θ₀ = 2·1_{η > 1/2} − 1` (Lemma 3.4.29). -/
noncomputable def bayesSign (η : ℝ) : ℝ := if 1 / 2 < η then 1 else -1

theorem abs_bayesSign (η : ℝ) : |bayesSign η| = 1 := by
  unfold bayesSign; split_ifs <;> norm_num

/-- The hinge risk dominates the linear function `1 + θ(1 − 2η)`. -/
theorem one_add_mul_le_hingeRisk {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (θ : ℝ) :
    1 + θ * (1 - 2 * η) ≤ hingeRisk η θ := by
  unfold hingeRisk
  have a := le_max_right 0 (1 - θ)
  have b := le_max_right 0 (1 + θ)
  nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1 - η)]

/-- For `|θ| ≤ 1` the hinge risk is linear: `1 + θ(1 − 2η)`. -/
theorem hingeRisk_eq_of_abs_le_one (η : ℝ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    hingeRisk η θ = 1 + θ * (1 - 2 * η) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  unfold hingeRisk
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **Lemma 3.4.29** (hinge part, pointwise): `θ₀ = bayesSign η` minimizes the conditional hinge
risk. -/
theorem hingeRisk_bayesSign_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (θ : ℝ) :
    hingeRisk η (bayesSign η) ≤ hingeRisk η θ := by
  have hl := one_add_mul_le_hingeRisk h0 h1 θ
  have hb := hingeRisk_eq_of_abs_le_one η (abs_bayesSign η).le
  rw [hb]
  unfold bayesSign at *
  split_ifs with hη
  · by_cases hθ : θ ≤ 1
    · nlinarith
    · unfold hingeRisk
      have := le_max_right 0 (1 + θ)
      have := le_max_left 0 (1 - θ)
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - η)]
  · by_cases hθ : -1 ≤ θ
    · nlinarith
    · unfold hingeRisk
      have := le_max_right 0 (1 - θ)
      have := le_max_left 0 (1 + θ)
      nlinarith [mul_le_mul_of_nonneg_left this h0]

/-- **Lemma 3.4.29** (classification part, pointwise): `θ₀ = bayesSign η` minimizes the
conditional classification risk (for every real `η`). -/
theorem zeroOneRisk_bayesSign_le (η θ : ℝ) :
    zeroOneRisk η (bayesSign η) ≤ zeroOneRisk η θ := by
  unfold zeroOneRisk bayesSign
  split_ifs <;> linarith

/-- **Lemma 3.4.29** (comparison, pointwise; p. 464): the excess classification risk is at most
the excess hinge risk. -/
theorem zeroOneRisk_sub_le_hingeRisk_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (θ : ℝ) :
    zeroOneRisk η θ - zeroOneRisk η (bayesSign η) ≤
      hingeRisk η θ - hingeRisk η (bayesSign η) := by
  have hmin := hingeRisk_bayesSign_le h0 h1 θ
  have hl := one_add_mul_le_hingeRisk h0 h1 θ
  have hb := hingeRisk_eq_of_abs_le_one η (abs_bayesSign η).le
  rw [hb] at hmin ⊢
  unfold zeroOneRisk bayesSign at *
  split_ifs at * <;> nlinarith

/-- **Lemma 3.4.29 (iii)**, first identity, pointwise: for `|θ| ≤ 1`,
`hingeRisk(θ) − hingeRisk(θ₀) = |θ − θ₀| |1 − 2η|`. -/
theorem hingeRisk_sub_eq_of_abs_le_one (η : ℝ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    hingeRisk η θ - hingeRisk η (bayesSign η) = |θ - bayesSign η| * |1 - 2 * η| := by
  rw [hingeRisk_eq_of_abs_le_one η hθ, hingeRisk_eq_of_abs_le_one η (abs_bayesSign η).le,
    ← abs_mul]
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  unfold bayesSign
  split_ifs with hη
  · rw [abs_of_nonneg (by nlinarith)]; ring
  · rw [abs_of_nonneg (by nlinarith)]; ring

/-- The conditional second moment of `m_θ − m_θ₀`:
`η((1 − θ)⁺ − (1 − θ₀)⁺)² + (1 − η)((1 + θ)⁺ − (1 + θ₀)⁺)²`. -/
noncomputable def hingeSq (η θ θ0 : ℝ) : ℝ :=
  η * (max 0 (1 - θ) - max 0 (1 - θ0)) ^ 2 + (1 - η) * (max 0 (1 + θ) - max 0 (1 + θ0)) ^ 2

/-- **Lemma 3.4.29 (iii)**, second identity, pointwise: for `|θ| ≤ 1`, the conditional second
moment of `m_θ − m_θ₀` is `(θ − θ₀)²`. -/
theorem hingeSq_eq_of_abs_le_one (η : ℝ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    hingeSq η θ (bayesSign η) = (θ - bayesSign η) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_bayesSign η).le
  unfold hingeSq
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

end Pointwise

/-! ### Lemma 3.4.29, integrated -/

section Integrated

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The label `true ↦ 1`, `false ↦ −1`. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- The hinge loss `m_θ(x, y) = (1 − yθ(x))⁺` (p. 463). -/
noncomputable def hingeLoss (θ : 𝒳 → ℝ) (z : 𝒳 × Bool) : ℝ := max 0 (1 - sgnB z.2 * θ z.1)

/-- The classification loss `ℓ_θ(x, y) = 1_{yθ(x) < 0} + 1_{y = −1, θ(x) = 0}` (p. 463). -/
noncomputable def signZeroOneLoss (θ : 𝒳 → ℝ) (z : 𝒳 × Bool) : ℝ :=
  if z.2 then (if θ z.1 < 0 then 1 else 0) else (if 0 ≤ θ z.1 then 1 else 0)

/-- The conditional probability `η(x) = κ(x){1}` of the label `1`. -/
noncomputable def condProb (κ : Kernel 𝒳 Bool) (x : 𝒳) : ℝ := (κ x {true}).toReal

theorem condProb_mem (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] (x : 𝒳) :
    0 ≤ condProb κ x ∧ condProb κ x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold condProb
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 prob_le_one |>.trans
      (by simp)⟩

theorem measurable_condProb (κ : Kernel 𝒳 Bool) : Measurable (condProb κ) :=
  (κ.measurable_coe (measurableSet_singleton true)).ennreal_toReal

/-- **Conditioning on the input** (p. 464): for `P = μ ⊗ κ` and `P`-integrable `f`,
`∫ f dP = ∫ (η f(·, 1) + (1 − η) f(·, −1)) dμ`, `η = condProb κ`. -/
theorem integral_compProd_bool (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {f : 𝒳 × Bool → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    ∫ z, f z ∂(μ ⊗ₘ κ) =
      ∫ x, (condProb κ x * f (x, true) + (1 - condProb κ x) * f (x, false)) ∂μ := by
  rw [Measure.integral_compProd hf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, smul_eq_mul]
  have hc : (κ x).real {false} = 1 - (κ x).real {true} := by
    rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      measureReal_compl (measurableSet_singleton true), probReal_univ]
  rw [hc, condProb, measureReal_def]

/-- A function of `(x, y)` bounded by an integrable function of `x` is `μ ⊗ κ`-integrable. -/
theorem integrable_compProd_of_le (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {f : 𝒳 × Bool → ℝ} (hf : Measurable f) {g : 𝒳 → ℝ}
    (hg : Integrable g μ) (hfg : ∀ x y, |f (x, y)| ≤ g x) : Integrable f (μ ⊗ₘ κ) := by
  have hg' : Integrable (g ∘ Prod.fst) (μ ⊗ₘ κ) := by
    refine Integrable.comp_measurable ?_ measurable_fst
    rw [← Measure.fst, Measure.fst_compProd]; exact hg
  exact hg'.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => by
    simpa [Real.norm_eq_abs] using hfg z.1 z.2)

theorem measurable_hingeLoss {θ : 𝒳 → ℝ} (hθ : Measurable θ) : Measurable (hingeLoss θ) := by
  unfold hingeLoss
  have hs : Measurable fun z : 𝒳 × Bool => sgnB z.2 :=
    (measurable_from_top (f := sgnB)).comp measurable_snd
  exact measurable_const.max (measurable_const.sub (hs.mul (hθ.comp measurable_fst)))

theorem measurable_signZeroOneLoss {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Measurable (signZeroOneLoss θ) := by
  unfold signZeroOneLoss
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ?_ ?_
  · exact Measurable.ite (measurableSet_lt (hθ.comp measurable_fst) measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const (hθ.comp measurable_fst))
      measurable_const measurable_const

omit [MeasurableSpace 𝒳] in
theorem abs_hingeLoss_le (θ : 𝒳 → ℝ) (x : 𝒳) (y : Bool) :
    |hingeLoss θ (x, y)| ≤ 1 + |θ x| := by
  unfold hingeLoss
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ?_
  have : |sgnB y * θ x| = |θ x| := by
    rw [abs_mul]; cases y <;> simp [sgnB]
  linarith [neg_abs_le (sgnB y * θ x)]

omit [MeasurableSpace 𝒳] in
theorem abs_signZeroOneLoss_le (θ : 𝒳 → ℝ) (x : 𝒳) (y : Bool) :
    |signZeroOneLoss θ (x, y)| ≤ 1 := by
  unfold signZeroOneLoss; split_ifs <;> norm_num

theorem integrable_hingeLoss (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    Integrable (hingeLoss θ) (μ ⊗ₘ κ) :=
  integrable_compProd_of_le μ κ (measurable_hingeLoss hθ) ((integrable_const 1).add hθi.abs)
    fun x y => abs_hingeLoss_le θ x y

theorem integrable_signZeroOneLoss (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Integrable (signZeroOneLoss θ) (μ ⊗ₘ κ) :=
  integrable_compProd_of_le μ κ (measurable_signZeroOneLoss hθ) (integrable_const 1)
    fun x y => abs_signZeroOneLoss_le θ x y

/-- `P m_θ = ∫ hingeRisk(η, θ) dμ` (p. 464). -/
theorem integral_hingeLoss (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) = ∫ x, hingeRisk (condProb κ x) (θ x) ∂μ := by
  rw [integral_compProd_bool μ κ (integrable_hingeLoss μ κ hθ hθi)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hingeLoss, hingeRisk, sgnB, ite_true, Bool.false_eq_true, ite_false, one_mul]
  ring_nf

/-- `P ℓ_θ = ∫ zeroOneRisk(η, θ) dμ` (p. 464). -/
theorem integral_signZeroOneLoss (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    ∫ z, signZeroOneLoss θ z ∂(μ ⊗ₘ κ) = ∫ x, zeroOneRisk (condProb κ x) (θ x) ∂μ := by
  rw [integral_compProd_bool μ κ (integrable_signZeroOneLoss μ κ hθ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [signZeroOneLoss, zeroOneRisk, ite_true, Bool.false_eq_true, ite_false]

/-- The Bayes classifier `θ₀ = bayesSign ∘ η`. -/
noncomputable def bayesRule (κ : Kernel 𝒳 Bool) (x : 𝒳) : ℝ := bayesSign (condProb κ x)

theorem measurable_bayesRule (κ : Kernel 𝒳 Bool) : Measurable (bayesRule κ) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_condProb κ)) measurable_const
    measurable_const

theorem integrable_bayesRule (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool) :
    Integrable (bayesRule κ) μ :=
  (integrable_const 1).mono' (measurable_bayesRule κ).aestronglyMeasurable
    (ae_of_all _ fun x => by simp [Real.norm_eq_abs, bayesRule, abs_bayesSign])

theorem integrable_hingeRisk (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    Integrable (fun x => hingeRisk (condProb κ x) (θ x)) μ := by
  have h := integrable_hingeLoss μ κ hθ hθi
  refine ((integrable_const 2).add (hθi.abs.const_mul 2)).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold hingeRisk
    exact ((measurable_condProb κ).mul (measurable_const.max (measurable_const.sub hθ))).add
      ((measurable_const.sub (measurable_condProb κ)).mul
        (measurable_const.max (measurable_const.add hθ))) |>.aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := condProb_mem κ x
    simp only [Pi.add_apply]
    unfold hingeRisk
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have a : max 0 (1 - θ x) ≤ 1 + |θ x| := max_le (by positivity) (by linarith [neg_abs_le (θ x)])
    have b : max 0 (1 + θ x) ≤ 1 + |θ x| := max_le (by positivity) (by linarith [le_abs_self (θ x)])
    nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (by linarith :
      0 ≤ 1 - condProb κ x), abs_nonneg (θ x)]

theorem integrable_zeroOneRisk (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    Integrable (fun x => zeroOneRisk (condProb κ x) (θ x)) μ := by
  refine (integrable_const 1).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold zeroOneRisk
    exact ((measurable_condProb κ).mul (Measurable.ite (measurableSet_lt hθ measurable_const)
      measurable_const measurable_const)).add ((measurable_const.sub (measurable_condProb κ)).mul
      (Measurable.ite (measurableSet_le measurable_const hθ) measurable_const
        measurable_const)) |>.aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := condProb_mem κ x
    unfold zeroOneRisk
    rw [Real.norm_eq_abs]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **Lemma 3.4.29** (p. 464): the Bayes classifier `θ₀ = 2·1_{η > 1/2} − 1` minimizes the
hinge risk `P m_θ` over all measurable `μ`-integrable `θ`. -/
theorem integral_hingeLoss_bayes_le (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) (hθi : Integrable θ μ) :
    ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤ ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) := by
  rw [integral_hingeLoss μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ),
    integral_hingeLoss μ κ hθ hθi]
  exact integral_mono (integrable_hingeRisk μ κ (measurable_bayesRule κ)
    (integrable_bayesRule μ κ)) (integrable_hingeRisk μ κ hθ hθi) fun x =>
      hingeRisk_bayesSign_le (condProb_mem κ x).1 (condProb_mem κ x).2 (θ x)

/-- **Lemma 3.4.29** (p. 464): the Bayes classifier minimizes the classification risk `P ℓ_θ`
over all measurable `θ`. -/
theorem integral_signZeroOneLoss_bayes_le (μ : Measure 𝒳) [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool)
    [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ) :
    ∫ z, signZeroOneLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤ ∫ z, signZeroOneLoss θ z ∂(μ ⊗ₘ κ) := by
  rw [integral_signZeroOneLoss μ κ (measurable_bayesRule κ), integral_signZeroOneLoss μ κ hθ]
  exact integral_mono (integrable_zeroOneRisk μ κ (measurable_bayesRule κ))
    (integrable_zeroOneRisk μ κ hθ) fun x =>
      zeroOneRisk_bayesSign_le (condProb κ x) (θ x)

/-- **Lemma 3.4.29** (p. 464): `P ℓ_θ − P ℓ_θ₀ ≤ P m_θ − P m_θ₀`. -/
theorem integral_signZeroOneLoss_sub_le_hingeLoss_sub (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hθi : Integrable θ μ) :
    ∫ z, signZeroOneLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, signZeroOneLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤
      ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_signZeroOneLoss μ κ (measurable_bayesRule κ), integral_signZeroOneLoss μ κ hθ,
    integral_hingeLoss μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ),
    integral_hingeLoss μ κ hθ hθi,
    ← integral_sub (integrable_zeroOneRisk μ κ hθ)
      (integrable_zeroOneRisk μ κ (measurable_bayesRule κ)),
    ← integral_sub (integrable_hingeRisk μ κ hθ hθi)
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))]
  exact integral_mono ((integrable_zeroOneRisk μ κ hθ).sub
    (integrable_zeroOneRisk μ κ (measurable_bayesRule κ)))
    ((integrable_hingeRisk μ κ hθ hθi).sub
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ)))
    fun x => zeroOneRisk_sub_le_hingeRisk_sub (condProb_mem κ x).1 (condProb_mem κ x).2 (θ x)

/-- **Lemma 3.4.29 (iii)**, first identity (p. 464): if `θ` takes values in `[−1, 1]`,
`P(m_θ − m_θ₀) = P[|θ − θ₀| |1 − 2η|]`. -/
theorem integral_hingeLoss_sub_eq_of_abs_le_one (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hθ1 : ∀ x, |θ x| ≤ 1) :
    ∫ z, hingeLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) =
      ∫ x, |θ x - bayesRule κ x| * |1 - 2 * condProb κ x| ∂μ := by
  have hθi : Integrable θ μ := (integrable_const 1).mono' hθ.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hθ1 x)
  rw [integral_hingeLoss μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ),
    integral_hingeLoss μ κ hθ hθi, ← integral_sub (integrable_hingeRisk μ κ hθ hθi)
      (integrable_hingeRisk μ κ (measurable_bayesRule κ) (integrable_bayesRule μ κ))]
  exact integral_congr_ae (ae_of_all _ fun x => hingeRisk_sub_eq_of_abs_le_one _ (hθ1 x))

/-- **Lemma 3.4.29 (iii)**, second identity (p. 464): if `θ` takes values in `[−1, 1]`,
`‖m_θ − m_θ₀‖²_{P,2} = ‖θ − θ₀‖²_{μ,2}`. -/
theorem integral_sq_hingeLoss_sub_eq_of_abs_le_one (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] {θ : 𝒳 → ℝ} (hθ : Measurable θ)
    (hθ1 : ∀ x, |θ x| ≤ 1) :
    ∫ z, (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 ∂(μ ⊗ₘ κ) =
      ∫ x, (θ x - bayesRule κ x) ^ 2 ∂μ := by
  have hm : Measurable fun z => (hingeLoss θ z - hingeLoss (bayesRule κ) z) ^ 2 :=
    ((measurable_hingeLoss hθ).sub (measurable_hingeLoss (measurable_bayesRule κ))).pow_const 2
  rw [integral_compProd_bool μ κ (integrable_compProd_of_le μ κ hm (integrable_const 16)
    fun x y => ?_)]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h := hingeSq_eq_of_abs_le_one (condProb κ x) (hθ1 x)
    unfold hingeSq at h
    simp only [hingeLoss, sgnB, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
      sub_neg_eq_add, bayesRule]
    rw [← h]
  · have h1 := abs_hingeLoss_le θ x y
    have h2 := abs_hingeLoss_le (bayesRule κ) x y
    have hb : |bayesRule κ x| = 1 := abs_bayesSign _
    have hθx := hθ1 x
    rw [abs_of_nonneg (sq_nonneg _)]
    have h3 : |hingeLoss θ (x, y) - hingeLoss (bayesRule κ) (x, y)| ≤ 4 := by
      have := abs_sub (hingeLoss θ (x, y)) (hingeLoss (bayesRule κ) (x, y))
      linarith
    nlinarith [sq_abs (hingeLoss θ (x, y) - hingeLoss (bayesRule κ) (x, y)),
      abs_nonneg (hingeLoss θ (x, y) - hingeLoss (bayesRule κ) (x, y))]

end Integrated


/-! ### Non-vacuity -/

section NonVacuity

/-- **Non-vacuity of the integrated Lemma 3.4.29**: with one input and the label `1` almost
surely (`η = 1`, `θ₀ = 1`), the classifier `θ = 0` has excess hinge risk
`P(m_θ − m_θ₀) = |θ − θ₀| |1 − 2η| = 1`, computed by
`integral_hingeLoss_sub_eq_of_abs_le_one`. -/
theorem hingeLoss_excess_nonvacuous :
    ∫ z, hingeLoss (fun _ : Unit => (0 : ℝ)) z ∂(Measure.dirac () ⊗ₘ
        Kernel.const Unit (Measure.dirac true)) -
      ∫ z, hingeLoss (bayesRule (Kernel.const Unit (Measure.dirac true))) z
        ∂(Measure.dirac () ⊗ₘ Kernel.const Unit (Measure.dirac true)) = 1 := by
  rw [integral_hingeLoss_sub_eq_of_abs_le_one _ _ measurable_const (fun _ => by simp),
    integral_dirac]
  simp [bayesRule, bayesSign, condProb]
  norm_num

/-- **Non-vacuity of `mem_of_isMinOn_featureCrit`** (trivial example): its minimization
hypothesis holds for the zero losses and `β = 0`; the conclusion `0 ∈ H₀` is then trivial. -/
theorem featureCrit_zero_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒳 : Type*} {n : ℕ} (Φ : 𝒳 → H) (X : Fin n → 𝒳) {lam : ℝ} (hlam : 0 ≤ lam) (β : H) :
    featureCrit Φ X (fun _ _ => 0) lam 0 ≤ featureCrit Φ X (fun _ _ => 0) lam β := by
  simp only [featureCrit, Finset.sum_const_zero, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
  positivity

end NonVacuity

end EmpiricalProcess.SupportVectorMachines
