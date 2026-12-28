/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationBayes
import EmpiricalProcess.Maximal.UniformEntropyVariance
import EmpiricalProcess.Symmetrization.HoffmannJorgensenApps

/-!
# Theorem 3.4.23 under a uniform entropy condition

van der Vaart and Wellner (2023), §3.4.11, Theorem 3.4.23 (p. 459). The theorem is stated under
either a bracketing or a uniform entropy integral; the library's `classification_rate` covers the
bracketing case. This file proves the uniform-entropy case: the modulus of continuity of the
proof is bounded by Theorem 2.14.2 (the library's
`lintegral_empiricalSup_le_of_uniformEntropy_variance`, for countable classes) instead of
Theorem 2.14.17.

## Main results

* `outerLIntegral_sample_empProcSup_le_uniformEntropy`: **Theorem 2.14.2 for an i.i.d.
  sequence** on an arbitrary probability space: for a countable class `𝓕` of measurable
  functions with `|f| ≤ 1` and `‖f‖_{P,2} ≤ ρ`, `E* ‖𝔾ₙ‖_𝓕 ≤ 4 Φ (1 + 8 Φ/(ρ² √n))` with
  `Φ = ρ + K J(2ρ, 𝓕 | 1)`.
* `boundedOuterProb_sieve_rate_uniformEntropy_radius`: **Theorem 3.4.1 under a uniform entropy
  bound with a nonlinear radius**, the uniform-entropy counterpart of
  `boundedOuterProb_sieve_rate_bracketing_radius`.
* `eLpNorm_zeroOneLoss_sub_le`: `‖m_θ − m_θ₀‖_{P,2} ≤ Q(θ ≠ θ₀)^{1/2}`.
* `classification_rate_uniformEntropy`: **Theorem 3.4.23, uniform-entropy version**, for a
  countable model, with a margin function `g` and the excess-risk identity as in
  `classification_rate`.
* `classification_rate_uniformEntropy_bayes`: the same for `P = μ ⊗ κ` and the Bayes classifier
  with the book's margin condition (no margin function or excess-risk hypothesis).
* `uniformEntropyIntegral_le_of_subset_finset`: `J(δ, 𝓕 | F) ≤ δ (log (1 + |s|))^{1/2}` for a
  subclass of a finite class `s`.
* `classification_rate_uniformEntropy_finite`: the hypotheses of
  `classification_rate_uniformEntropy_bayes` discharged for every finite class.
* `classification_rate_uniformEntropy_nonvacuous`: the example of
  `classification_rate_erm_nonvacuous` (all four classifiers on `{0, 1}`, the empirical risk
  minimizer), with every hypothesis of the uniform-entropy version discharged.

## Hypotheses compared with the book

* The book's "given suitable measurability" is replaced by countability of the model `S` (the
  library's Theorem 2.14.2 is for countable classes). The estimator `θ̂ₙ` need not be measurable.
* The uniform entropy integral enters, as in the book, through its value on the localized
  classes `{m_θ₀ − m_θ : θ ∈ S, P(m_θ − m_θ₀) < δ²}` with the envelope `1`, at the `L₂` radius
  `ρ(δ) ≍ δ^{ϰ/(ϰ+1)}`, through a bound `ψₙ(δ) ≥ ρ(δ) + K J(2ρ(δ))` (`K` the library's constant
  of Theorem 2.14.2). The book's condition on the classifiers implies one on the loss
  differences, since `|m_θ − m_θ'| = |θ − θ'|/2` for `±1`-valued classifiers; this comparison of
  uniform entropy integrals is not formalized here.
* The modulus is `80 ψₙ(δ)(1 + ψₙ(δ)/(ρ(δ)² √n))`, which dominates the bound of Theorem 2.14.2,
  so the rate arithmetic of the bracketing case applies unchanged.

## Example 3.4.24

Example 3.4.24 (VC classes), with the uniform entropy integral of the loss differences of a VC
class bounded by `δ √(V log(1/δ))` and the rate `(log n/n)^{(ϰ+1)/(ϰ+2)}`, is
`classification_rate_vc`.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SievedMEstimators
open SupportVectorMachines (condProb)

/-! ### Theorem 2.14.2 for an i.i.d. sequence -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem eLpNorm_one_two (P : Measure 𝒳) [IsProbabilityMeasure P] :
    eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P = 1 := by
  rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero P)]
  simp

/-- **Theorem 2.14.2** (p. 331) for an i.i.d. sequence `X₀, X₁, …` with law `P` on an arbitrary
probability space, envelope `1`: for a countable class `𝓕` of measurable functions with
`|f| ≤ 1` and `‖f‖_{P,2} ≤ ρ` (`ρ > 0`), and `n ≥ 1`,
`E* ‖𝔾ₙ‖_𝓕 ≤ 4 Φ (1 + 8 Φ/(ρ² √n))`, `Φ = ρ + K J(2ρ, 𝓕 | 1)`, at `(X₀, …, X_{n−1})`. -/
theorem outerLIntegral_sample_empProcSup_le_uniformEntropy [IsProbabilityMeasure Pr]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f) (h1 : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal ρ) {n : ℕ} (hn : 0 < n) :
    outerLIntegral Pr (fun ω => empProcSup P 𝓕 fun i : Fin n => X i ω) ≤
      4 * (ENNReal.ofReal ρ + rademacherConst * uniformEntropyIntegral 𝓕 (fun _ => 1) (2 * ρ)) *
        (1 + 8 * (ENNReal.ofReal ρ + rademacherConst *
          uniformEntropyIntegral 𝓕 (fun _ => 1) (2 * ρ)) /
            ENNReal.ofReal (ρ ^ 2 * Real.sqrt n)) := by
  have hmeas : Measurable fun y : Fin n → 𝒳 =>
      ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y := by
    refine measurable_const.mul ?_
    have heq : empiricalSup P 𝓕 n = fun y =>
        (ENNReal.ofReal (Real.sqrt n))⁻¹ * empProcSup P 𝓕 y := by
      funext y
      rw [empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P 𝓕 hn y, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simpa using hn) ENNReal.ofReal_ne_top, one_mul]
    rw [heq]
    exact measurable_const.mul (measurable_empProcSup (P := P) hc hm n)
  have h2142 := lintegral_empiricalSup_le_of_uniformEntropy_variance P hc hm measurable_const
    (fun f hf z => by simpa using h1 f hf z) (fun z => by simp) (by rw [eLpNorm_one_two]; simp)
    hρ (fun f hf => by rw [eLpNorm_one_two, mul_one]; exact hvar f hf) hn
  rw [eLpNorm_one_two, mul_one, mul_one] at h2142
  calc outerLIntegral Pr (fun ω => empProcSup P 𝓕 fun i : Fin n => X i ω)
      ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P 𝓕) :=
        outerLIntegral_sample_le hX hind hlaw n _
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
          ∂(Measure.pi fun _ : Fin n => P) :=
        outerLIntegral_le_lintegral hmeas fun y =>
          (empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P 𝓕 hn y).le
    _ ≤ _ := h2142

end Transfer

/-! ### Theorem 3.4.1 under a uniform entropy bound -/

section Radius

variable {Θ : Type*}

/-- The bound of Theorem 2.14.2 is dominated by the bracketing-form modulus: if `Φ ≤ ψ`, then
`4 Φ (1 + 8 Φ/D) ≤ 80 ψ (1 + ψ/D)`. -/
private theorem uniformEntropy_bound_le_ofReal {Φ : ℝ≥0∞} {ψ D : ℝ} (hψ : 0 ≤ ψ) (hD : 0 < D)
    (hΦ : Φ ≤ ENNReal.ofReal ψ) :
    4 * Φ * (1 + 8 * Φ / ENNReal.ofReal D) ≤ ENNReal.ofReal (80 * ψ * (1 + ψ / D)) := by
  refine le_trans ?_ (bracketing_bound_le_ofReal hψ hD hΦ)
  have h1 : 1 + 8 * Φ / ENNReal.ofReal D ≤ 8 * (1 + Φ / ENNReal.ofReal D) := by
    rw [mul_add, mul_one, mul_div_assoc]
    gcongr
    norm_num
  calc 4 * Φ * (1 + 8 * Φ / ENNReal.ofReal D)
      ≤ 4 * Φ * (8 * (1 + Φ / ENNReal.ofReal D)) := by gcongr
    _ = 32 * Φ * (1 + Φ / ENNReal.ofReal D) := by ring
    _ ≤ ((80 : NNReal) : ℝ≥0∞) * Φ * (1 + Φ / ENNReal.ofReal D) := by
        gcongr
        norm_num

/-- **Theorem 3.4.1 under a uniform entropy bound, with a nonlinear radius** (§3.4.2 with
Theorem 2.14.2; the form used for the uniform-entropy case of Theorem 3.4.23, p. 459). The
setting is that of `boundedOuterProb_sieve_rate_bracketing_radius`, with the bracketing
condition replaced by: the sieves `Sₙ` are countable, the differences `m_{n,θ} − m_{n,θₙ,₀}`
(`θ ∈ Sₙ`) are measurable and bounded by `1`, `dₙ(θ) < δ` (`δ > δₙ`) implies
`‖m_{n,θ} − m_{n,θₙ,₀}‖_{P,2} ≤ ρₙ(δ)`, and
`ρₙ(δ) + K J(2ρₙ(δ), 𝓜ₙ,δ | 1) ≤ ψₙ(δ)` for `δ > δₙ`, `𝓜ₙ,δ` the localized class and `K` the
constant of Theorem 2.14.2. With `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)` (`β < 2`, `β < 1 + γ`),
`ρₙ(tδₙ) ≥ t^γ ρₙ(δₙ)`, `ψₙ(δₙ) ≤ C₀√n δₙ²` and `ψₙ(δₙ) ≤ C₁ ρₙ(δₙ)²√n`, and the drift,
discrepancy and near-maximization conditions of Theorem 3.4.1, `dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ)`. -/
theorem boundedOuterProb_sieve_rate_uniformEntropy_radius {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P)
    (m : ℕ → Θ → 𝒳 → ℝ) (S : ℕ → Set Θ) (hSc : ∀ n, (S n).Countable) (θ0 θ1 : ℕ → Θ)
    (hint : ∀ᶠ n in atTop, (∀ θ ∈ S n, Integrable (m n θ) P) ∧ Integrable (m n (θ0 n)) P)
    (θh : ℕ → Ω → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (d : ℕ → Θ → ℝ)
    (hd : ∀ n θ, 0 ≤ d n θ) (δbar δ : ℕ → ℝ) (ψ ρ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ')
    {β γ C₀ C₁ : ℝ} (hβ : β < 2) (hβγ : β < 1 + γ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hρ : ∀ᶠ n in atTop, ∀ δ', δ n ≤ δ' → 0 < ρ n δ')
    (hB : ∀ᶠ n in atTop, ∀ θ ∈ S n, Measurable (fun z => m n θ z - m n (θ0 n) z) ∧
      (∀ z, |m n θ z - m n (θ0 n) z| ≤ 1) ∧
      ∀ δ', δ n < δ' → d n θ < δ' →
        eLpNorm (fun z => m n θ z - m n (θ0 n) z) 2 P ≤ ENNReal.ofReal (ρ n δ'))
    (hue : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → ENNReal.ofReal (ρ n δ') + rademacherConst *
      uniformEntropyIntegral ((fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'})
        (fun _ => 1) (2 * ρ n δ') ≤ ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hρs : ∀ᶠ n in atTop, ∀ t, 1 < t → t ^ γ * ρ n (δ n) ≤ ρ n (t * δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hrate' : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₁ * ρ n (δ n) ^ 2 * Real.sqrt n)
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ θ ∈ S n, δbar n < d n θ →
      ∫ z, m n θ z ∂P - ∫ z, m n (θ0 n) z ∂P ≤ -d n θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∫ z, m n (θ0 n) z ∂P - ∫ z, m n (θ1 n) z ∂P ≤ δ n ^ 2)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, m n (θ1 n) (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θh n ω) (X i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω => d n (θh n ω) / δ n := by
  refine boundedOuterProb_sieve_rate (fun _ => Pr) S θ0 θ1 θh hθh
    (fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)) (fun n _ θ => ∫ z, m n θ z ∂P)
    (fun n ω θ => d n θ) (fun n _ θ => hd n θ) δbar δ (fun n => Real.sqrt n)
    (fun n δ' => 80 * ψ n δ' * (1 + ψ n δ' / (ρ n δ' ^ 2 * Real.sqrt n)))
    (α := max β (2 * β - 2 * γ)) (max_lt hβ (by linarith))
    (C := 80 * C₀ * (1 + C₁)) (by positivity) h1 hδ ?_ hδbar (hdrift.mono fun n h _ => h)
    (hdisc.mono fun n h _ => h) ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hue, hδ, hB, hint, hρ, eventually_ge_atTop 1] with n hun hδn hBn hin hρn hn
    intro δ' hδ'
    have hn0 : 0 < n := hn
    have hρ' : 0 < ρ n δ' := hρn δ' hδ'.le
    set F := (fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'} with hF
    have hset : {θ | θ ∈ S n ∧ d n θ < δ' ∧ (0 : ℝ) * (fun _ : Θ => (0 : ℝ)) θ < δ'} =
        {θ | θ ∈ S n ∧ d n θ < δ'} := by
      ext θ; simp [hδn.trans hδ']
    have hFc : F.Countable :=
      ((hSc n).mono (show {θ | θ ∈ S n ∧ d n θ < δ'} ⊆ S n from fun _ hθ => hθ.1)).image _
    have hFm : ∀ f ∈ F, Measurable f := by
      rintro f ⟨θ, ⟨hθS, -⟩, rfl⟩; exact (hBn θ hθS).1
    have hF1 : ∀ f ∈ F, ∀ z, |f z| ≤ 1 := by
      rintro f ⟨θ, ⟨hθS, -⟩, rfl⟩; exact (hBn θ hθS).2.1
    have hFv : ∀ f ∈ F, eLpNorm f 2 P ≤ ENNReal.ofReal (ρ n δ') := by
      rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩; exact (hBn θ hθS).2.2 δ' hδ' hθd
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    calc outerLIntegral Pr (fun ω => ENNReal.ofReal (Real.sqrt n) *
          penLocSup (S n) (d n) (fun _ => 0) 0
          (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω) - ∫ z, m n θ z ∂P) (θ0 n) δ')
        ≤ outerLIntegral Pr (fun ω => empProcSup P F fun i : Fin n => X i ω) := by
          refine outerLIntegral_mono fun ω => ?_
          have := ofReal_sqrt_mul_penLocSup_le P (m n) (S n) hin.1 (d n) (fun _ => 0) 0 (θ0 n)
            hin.2 (fun i : Fin n => X i ω) δ'
          rwa [hset] at this
      _ ≤ 4 * (ENNReal.ofReal (ρ n δ') + rademacherConst *
            uniformEntropyIntegral F (fun _ => 1) (2 * ρ n δ')) *
            (1 + 8 * (ENNReal.ofReal (ρ n δ') + rademacherConst *
              uniformEntropyIntegral F (fun _ => 1) (2 * ρ n δ')) /
                ENNReal.ofReal (ρ n δ' ^ 2 * Real.sqrt n)) :=
          outerLIntegral_sample_empProcSup_le_uniformEntropy hX hind hlaw hFc hFm hF1 hρ' hFv hn0
      _ ≤ _ := uniformEntropy_bound_le_ofReal (hψ0 n δ') (by positivity) (hun δ' hδ')
  · filter_upwards [hψ, hρs, hρ, hδ, eventually_ge_atTop 1] with n hψn hρsn hρn hδn hn
    intro t ht
    exact bracketing_modulus_scaling (hψ0 n _) (hψ0 n _) (hρn _ le_rfl)
      (Real.sqrt_pos.2 (by exact_mod_cast hn)) ht (hψn t ht) (hρsn t ht)
  · filter_upwards [hrate, hrate', hρ, eventually_ge_atTop 1] with n hrn hrn' hρn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hD : 0 < ρ n (δ n) ^ 2 * Real.sqrt n := by
      have := hρn (δ n) le_rfl; positivity
    have hp := hψ0 n (δ n)
    have h1 : ψ n (δ n) / (ρ n (δ n) ^ 2 * Real.sqrt n) ≤ C₁ := by
      rw [div_le_iff₀ hD]; linarith
    have h2 : 80 * ψ n (δ n) * (1 + ψ n (δ n) / (ρ n (δ n) ^ 2 * Real.sqrt n)) ≤
        80 * ψ n (δ n) * (1 + C₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 80 * ψ n (δ n) * (1 + C₁) ≤ 80 * (C₀ * Real.sqrt n * δ n ^ 2) * (1 + C₁) := by
      gcongr
    nlinarith

end Radius

/-! ### Theorem 3.4.23, uniform-entropy version -/

section Classification

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem abs_neg_zeroOneLoss_sub (θ θ0 : X → Bool) (z : X × Bool) :
    |-zeroOneLoss θ z - -zeroOneLoss θ0 z| = if θ z.1 = θ0 z.1 then 0 else 1 := by
  rw [show -zeroOneLoss θ z - -zeroOneLoss θ0 z = -(zeroOneLoss θ z - zeroOneLoss θ0 z) by ring,
    abs_neg, abs_zeroOneLoss_sub]

/-- `‖m_θ − m_θ₀‖_{P,2} = Q(θ ≠ θ₀)^{1/2}` (p. 458), as an upper bound; `Q` the law of `X`. -/
theorem eLpNorm_zeroOneLoss_sub_le (P : Measure (X × Bool)) [IsFiniteMeasure P]
    {θ θ0 : X → Bool} (hθ : Measurable θ) (hθ0 : Measurable θ0) :
    eLpNorm (fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) 2 P ≤
      ENNReal.ofReal (Real.sqrt ((P.map Prod.fst).real {x | θ x ≠ θ0 x})) := by
  set A := {x | θ x ≠ θ0 x} with hA
  have hAm : MeasurableSet A := (measurableSet_eq_fun hθ hθ0).compl
  have hpt : ∀ z, ‖-zeroOneLoss θ z - -zeroOneLoss θ0 z‖ ≤
      ‖(Prod.fst ⁻¹' A).indicator (fun _ => (1 : ℝ)) z‖ := by
    intro z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg_zeroOneLoss_sub]
    by_cases h : θ z.1 = θ0 z.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact abs_nonneg _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from h)]; simp
  calc eLpNorm (fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) 2 P
      ≤ eLpNorm ((Prod.fst ⁻¹' A).indicator fun _ => (1 : ℝ)) 2 P :=
        eLpNorm_mono (((measurable_zeroOneLoss hθ).neg).sub
          (measurable_zeroOneLoss hθ0).neg).aestronglyMeasurable hpt
    _ = ‖(1 : ℝ)‖ₑ * P (Prod.fst ⁻¹' A) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const (measurable_fst hAm).nullMeasurableSet two_ne_zero
          ENNReal.ofNat_ne_top
    _ = _ := by
        rw [eNorm_one, one_mul, ← Measure.map_apply measurable_fst hAm, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), ofReal_measureReal]
        norm_num

/-- **Theorem 3.4.23** (rate of convergence, classification; p. 459), **uniform-entropy
version**, as a corollary of Theorem 3.4.1 through
`boundedOuterProb_sieve_rate_uniformEntropy_radius` and Lemma 3.4.22. The setting and the
hypotheses are those of `classification_rate` (i.i.d. `(Xᵢ, Yᵢ)` with law `P`, a margin function
`g` with the excess-risk identity and Tsybakov's condition `Q(g < t) ≤ K t^ϰ`, a near-minimizer
`θ̂ₙ ∈ S`), except that the model `S` is countable and the bracketing condition is replaced by
the uniform entropy condition: with `ρ(δ) = (2 (2 (2K)^{1/ϰ} δ²)^{ϰ/(ϰ+1)})^{1/2}` and
`𝓜_δ = {m_θ₀ − m_θ : θ ∈ S, P(m_θ − m_θ₀) < δ²}`, for `δ > δₙ`,
`ρ(δ) + K₂ J(2ρ(δ), 𝓜_δ | 1) ≤ ψₙ(δ)`, `K₂` the constant of Theorem 2.14.2. With
`ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)` (`t > 1`, `β < 2`, `β < 1 + ϰ/(ϰ+1)`), `ψₙ(δₙ) ≤ C₀ √n δₙ²` and
`0 < δₙ ≤ 1`, `P(m_θ̂ₙ − m_θ₀) = O*_P(δₙ²)`. -/
theorem classification_rate_uniformEntropy {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {P : Measure (X × Bool)} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : ProbabilityTheory.iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = P) (S : Set (X → Bool)) (hSc : S.Countable)
    (hSm : ∀ θ ∈ S, Measurable θ)
    (θ0 : X → Bool) (hθ0 : θ0 ∈ S) (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S)
    (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (P.map Prod.fst))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → (P.map Prod.fst).real {x | g x < t} ≤ K * t ^ κ)
    (hexcess : ∀ θ ∈ S, ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P =
      ∫ x in {x | θ x ≠ θ0 x}, g x ∂(P.map Prod.fst))
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + κ / (κ + 1)) (hC₀ : 0 ≤ C₀)
    (hue : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      ENNReal.ofReal (Real.sqrt (2 * (2 * (2 * K) ^ (1 / κ) * δ' ^ 2) ^ (κ / (κ + 1)))) +
        rademacherConst * uniformEntropyIntegral
          ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) ''
            {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) < δ'})
          (fun _ => 1)
          (2 * Real.sqrt (2 * (2 * (2 * K) ^ (1 / κ) * δ' ^ 2) ^ (κ / (κ + 1)))) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) / δ n := by
  set Q := P.map Prod.fst with hQ
  set γ := κ / (κ + 1) with hγ
  set cK := 2 * (2 * K) ^ (1 / κ) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by linarith)]; linarith
  set ρ : ℕ → ℝ → ℝ := fun _ δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set E : (X → Bool) → ℝ := fun θ => ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P
    with hE
  have hE0 : ∀ θ ∈ S, 0 ≤ E θ := fun θ hθ => by
    simp only [hE]; rw [hexcess θ hθ]; exact setIntegral_nonneg
      (measurableSet_eq_fun (hSm θ hθ) (hSm θ0 hθ0)).compl fun x _ => hg0 x
  have hint : ∀ θ ∈ S, Integrable (fun z => -zeroOneLoss θ z) P := fun θ hθ =>
    (Integrable.of_bound (measurable_zeroOneLoss (hSm θ hθ)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_zeroOneLoss_le θ z)).neg
  refine boundedOuterProb_sieve_rate_uniformEntropy_radius hZ hind hlaw
    (fun _ θ z => -zeroOneLoss θ z) (fun _ => S) (fun _ => hSc) (fun _ => θ0) (fun _ => θ0)
    (Eventually.of_forall fun _ => ⟨hint, hint θ0 hθ0⟩) θh hθh (fun _ θ => Real.sqrt (E θ))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ => -1) δ ψ ρ hψ0 (γ := γ)
    (C₁ := C₀ / (2 * cK ^ γ)) hβ hβγ hC₀ (by positivity) ?hρ ?hB hue hψ ?hρs hrate ?hrate'
    (Eventually.of_forall fun _ => hθ0) hδ ?hδbar ?hdrift ?hdisc ?hnear
  case hρ =>
    filter_upwards [hδ] with n hδn δ' hδ'
    have : 0 < δ' := hδn.trans_le hδ'
    exact Real.sqrt_pos.2 (by positivity)
  case hB =>
    refine Eventually.of_forall fun n θ hθ => ⟨?_, fun z => ?_, fun δ' _ hd => ?_⟩
    · exact ((measurable_zeroOneLoss (hSm θ hθ)).neg).sub
        (measurable_zeroOneLoss (hSm θ0 hθ0)).neg
    · rw [abs_neg_zeroOneLoss_sub]; split_ifs <;> norm_num
    · refine (eLpNorm_zeroOneLoss_sub_le P (hSm θ hθ) (hSm θ0 hθ0)).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      have hEθ := hE0 θ hθ
      have hEd : E θ ≤ δ' ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (E θ) := Real.sqrt_nonneg _
        have := pow_le_pow_left₀ h0 hd.le 2
        rwa [Real.sq_sqrt hEθ] at this
      have hmeas := tsybakov_measureReal_le Q hg hg0 hK hκ hT (A := {x | θ x ≠ θ0 x})
        (measurableSet_eq_fun (hSm θ hθ) (hSm θ0 hθ0)).compl hgi.integrableOn
      have hEq : E θ = ∫ x in {x | θ x ≠ θ0 x}, g x ∂Q := hexcess θ hθ
      rw [← hEq] at hmeas
      have : (cK * E θ) ^ γ ≤ (cK * δ' ^ 2) ^ γ :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hEd hcK0.le) hγ0
      have hpos : 0 ≤ (cK * δ' ^ 2) ^ γ := by positivity
      linarith
  case hρs =>
    refine Eventually.of_forall fun n t ht => le_of_eq ?_
    simp only [hρ]
    exact (sqrt_two_mul_rpow_scale hcK0.le (by linarith)).symm
  case hrate' =>
    filter_upwards [hrate, hδ, hδ1] with n hrn hδn hδ1n
    simp only [hρ]
    rw [Real.sq_sqrt (by positivity), Real.mul_rpow hcK0.le (by positivity)]
    have hδ2 : δ n ^ 2 ≤ (δ n ^ 2) ^ γ := by
      have h := Real.rpow_le_rpow_of_exponent_ge (x := δ n ^ 2) (by positivity)
        (by nlinarith) hγ1
      rwa [Real.rpow_one] at h
    have hcγ : 0 < cK ^ γ := Real.rpow_pos_of_pos hcK0 _
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have : C₀ / (2 * cK ^ γ) * (2 * (cK ^ γ * (δ n ^ 2) ^ γ)) * Real.sqrt n =
        C₀ * Real.sqrt n * (δ n ^ 2) ^ γ := by
      field_simp
    rw [this]
    calc ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2 := hrn
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
  case hδbar =>
    filter_upwards [hδ] with n hn
    linarith
  case hdrift =>
    refine Eventually.of_forall fun n θ hθ _ => le_of_eq ?_
    rw [Real.sq_sqrt (hE0 θ hθ), integral_neg, integral_neg]
    simp only [hE]
    ring
  case hdisc =>
    exact hδ.mono fun n _ => by simp only [sub_self]; positivity
  case hnear =>
    refine hnear.of_abs_le_mul zero_le_one fun n ω => le_of_eq ?_
    rw [one_mul]
    congr 3
    simp only [Finset.sum_neg_distrib]
    ring

/-- **Theorem 3.4.23, uniform-entropy version, with the Bayes classifier**: for `P = μ ⊗ κ`, the
margin function `|2η − 1|` and the excess-risk identity are constructed
(`integral_zeroOneLoss_sub_bayesClassifier`) and the margin condition is the book's
`μ(|η − 1/2| < t) ≤ C t^ϰ`. The other hypotheses are those of
`classification_rate_uniformEntropy` with `K = C 2^{−ϰ}`. -/
theorem classification_rate_uniformEntropy_bayes {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSc : S.Countable) (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + kap / (kap + 1)) (hC₀ : 0 ≤ C₀)
    (hue : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      ENNReal.ofReal
          (Real.sqrt (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1)))) +
        rademacherConst * uniformEntropyIntegral
          ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss (bayesClassifier κ) z) ''
            {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
              ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'})
          (fun _ => 1)
          (2 * Real.sqrt
            (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1)))) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / δ n := by
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  refine classification_rate_uniformEntropy hZ hind hlaw S hSc hSm (bayesClassifier κ) hθ0 θh
    hθh (bayesMargin κ) (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (by rw [hfst]; exact integrable_bayesMargin μ κ) (K := C / 2 ^ kap) (by positivity) hkap
    (fun t ht => by rw [hfst]; exact measureReal_bayesMargin_lt_le μ κ hT ht)
    (fun θ hθ => by rw [hfst]; exact integral_zeroOneLoss_sub_bayesClassifier μ κ (hSm θ hθ))
    δ ψ hψ0 hβ hβγ hC₀ hue hψ hrate hδ hδ1 hnear

/-! ### Finite classes and non-vacuity -/

omit [MeasurableSpace X] in
/-- The uniform entropy integral of a subclass of a finite class `s`:
`J(δ, 𝓕 | F) ≤ δ (log (1 + |s|))^{1/2}`, since every packing number is at most `|s|`. -/
theorem uniformEntropyIntegral_le_of_subset_finset {𝒳 : Type*} [MeasurableSpace 𝒳]
    {𝓕 : Set (𝒳 → ℝ)} (s : Finset (𝒳 → ℝ)) (h : 𝓕 ⊆ s) (F : 𝒳 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    uniformEntropyIntegral 𝓕 F δ ≤
      ENNReal.ofReal (δ * Real.sqrt (Real.log (1 + s.card))) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun _ => ?_
  unfold sampleEntropyIntegral
  calc ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
        ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕)
      ≤ ∫⁻ _u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (s.card : ℝ≥0∞) := by
        refine lintegral_mono fun u => youngInv_mono _ ?_
        have hle : lpPackingNumber 2 (empiricalMeasure y)
            ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕 ≤ s.card :=
          iSup_le fun S => iSup_le fun hS => iSup_le fun _ =>
            (Set.encard_le_encard (hS.trans h)).trans (by rw [Set.encard_coe_eq_coe_finsetCard])
        exact_mod_cast hle
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          youngInv_psiExp (by norm_num) (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast,
          mul_comm, ← ENNReal.ofReal_mul hδ, Real.sqrt_eq_rpow]

/-- **Theorem 3.4.23, uniform-entropy version, for a finite class**: the hypotheses of
`classification_rate_uniformEntropy_bayes` hold for every finite set `s` of measurable
classifiers containing the Bayes classifier, with `δₙ = n^{−(ϰ+1)/(2(ϰ+2))}` and
`ψₙ(δ) = ρ(δ)(1 + 2K₂ (log (1 + |s|))^{1/2})`; the conclusion is the rate of
`classification_rate_finite`, here obtained through Theorem 2.14.2 instead of bracketing. -/
theorem classification_rate_uniformEntropy_finite {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (s : Finset (X → Bool))
    (hsm : ∀ θ ∈ s, Measurable θ) (hθ0 : bayesClassifier κ ∈ s) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ s) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          ((n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
        (n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2))) := by
  classical
  set γ := kap / (kap + 1) with hγ
  set cK := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; linarith
  set ρ : ℝ → ℝ := fun δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set K₂ : ℝ := (rademacherConst : ℝ) with hK₂
  have hK₂0 : 0 ≤ K₂ := NNReal.coe_nonneg _
  set c := 1 + 2 * K₂ * Real.sqrt (Real.log (1 + s.card)) with hc
  have hc0 : 0 ≤ c := by positivity
  set δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2))) with hδdef
  have hδpos : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set D : (X → Bool) → X × Bool → ℝ :=
    fun θ z => -zeroOneLoss θ z - -zeroOneLoss (bayesClassifier κ) z with hD
  refine classification_rate_uniformEntropy_bayes μ κ hZ hind hlaw (↑s) s.countable_toSet hsm
    hθ0 θh hθh hC hkap hT δ (fun _ δ' => ρ δ' * c)
    (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) hc0) (β := γ)
    (C₀ := Real.sqrt (2 * cK ^ γ) * c) (by linarith) (by linarith) (by positivity) ?_ ?_ ?_
    hδpos ?_ hnear
  · refine Eventually.of_forall fun n δ' _ => ?_
    have hρ0 : 0 ≤ ρ δ' := Real.sqrt_nonneg _
    have hsub : D '' {θ | θ ∈ (↑s : Set (X → Bool)) ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'} ⊆ ↑(s.image D) := by
      rintro f ⟨θ, hθ, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem D hθ.1)
    have hJ := uniformEntropyIntegral_le_of_subset_finset (s.image D) hsub (fun _ => 1)
      (by positivity : (0 : ℝ) ≤ 2 * ρ δ')
    have hlog : Real.sqrt (Real.log (1 + (s.image D).card)) ≤
        Real.sqrt (Real.log (1 + s.card)) := by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
      have : ((s.image D).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_image_le
      linarith
    calc ENNReal.ofReal (ρ δ') + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral
          (D '' {θ | θ ∈ (↑s : Set (X → Bool)) ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
            ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'}) (fun _ => 1) (2 * ρ δ')
        ≤ ENNReal.ofReal (ρ δ') + ENNReal.ofReal K₂ *
            ENNReal.ofReal (2 * ρ δ' * Real.sqrt (Real.log (1 + s.card))) := by
          rw [hK₂, ENNReal.ofReal_coe_nnreal]
          gcongr
          exact hJ.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hlog (by positivity)))
      _ = ENNReal.ofReal (ρ δ' * c) := by
          rw [← ENNReal.ofReal_mul hK₂0, ← ENNReal.ofReal_add hρ0 (by positivity)]
          congr 1
          rw [hc]; ring
  · refine Eventually.of_forall fun n t ht => le_of_eq ?_
    simp only [hρ]
    rw [sqrt_two_mul_rpow_scale hcK0.le (by linarith)]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_of_eq ?_
    simp only [hρ, hδdef]
    rw [Real.mul_rpow hcK0.le (by positivity), finiteClassRate_rpow_eq hkap hn1,
      show 2 * (cK ^ γ * (Real.sqrt n * (n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ 2) =
        (2 * cK ^ γ) * (Real.sqrt n * (n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- **Non-vacuity of `classification_rate_uniformEntropy_bayes`** (through
`classification_rate_uniformEntropy_finite`): the model of `classification_rate_erm_nonvacuous`
(inputs uniform on `{0, 1}`, `η(1) = 3/4`, `η(0) = 1/4`, all four classifiers, i.i.d.
observations on the infinite product space, the empirical risk minimizer). Every hypothesis of
the uniform-entropy version of Theorem 3.4.23 is discharged, and the excess risk is
`O*_P(n^{−2/3})`. -/
theorem classification_rate_uniformEntropy_nonvacuous :
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel)
      fun n (ω : ℕ → Bool × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifier Finset.univ Finset.univ_nonempty
            fun i : Fin n => ω i) z ∂(coinInputLaw ⊗ₘ coinLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier coinLabelKernel) z
            ∂(coinInputLaw ⊗ₘ coinLabelKernel)) /
          (n : ℝ) ^ (-((1 : ℝ) + 1) / (2 * (1 + 2))) := by
  have hZ : ∀ i, Measurable fun ω : ℕ → Bool × Bool => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → Bool × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel)
      (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel).map
      (fun ω : ℕ → Bool × Bool => ω i) = coinInputLaw ⊗ₘ coinLabelKernel :=
    fun i => Measure.infinitePi_map_eval _ i
  have hsm : ∀ θ ∈ (Finset.univ : Finset (Bool → Bool)), Measurable θ :=
    fun θ _ => measurable_of_countable θ
  have hθ0 : bayesClassifier coinLabelKernel ∈ (Finset.univ : Finset (Bool → Bool)) :=
    Finset.mem_univ _
  have hnear := boundedOuterProb_ermClassifier_near
    (Pr := Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel)
    (Z := fun i (ω : ℕ → Bool × Bool) => ω i) Finset.univ ⟨_, hθ0⟩ hθ0
    (fun n : ℕ => ((n : ℝ) ^ (-((1 : ℝ) + 1) / (2 * (1 + 2)))) ^ 2) fun _ => sq_nonneg _
  exact classification_rate_uniformEntropy_finite coinInputLaw coinLabelKernel hZ hind hlaw
    Finset.univ hsm hθ0
    (fun n (ω : ℕ → Bool × Bool) => ermClassifier Finset.univ ⟨_, hθ0⟩ fun i : Fin n => ω i)
    (fun n ω => ermClassifier_mem _ _ _) (C := 4) (kap := 1) (by norm_num) one_pos
    measureReal_coin_margin_le hnear

end Classification

end EmpiricalProcess.RateApplications
