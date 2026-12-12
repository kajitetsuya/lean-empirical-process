/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalHoeffding

/-!
# Lemma 1.13.2 for bounded continuous test functions

van der Vaart and Wellner (2023), Lemma 1.13.2 (p. 78): if `Xₙ` converges in conditional
distribution given `𝓑ₙ` to `L`, in probability, then the conditional laws `Lₙ = L(Xₙ | 𝓑ₙ)`
converge weakly in the sense of Markov kernels to the constant kernel `L`:
`∫∫ f(y) Lₙ(dy | ω) Z(ω) dP(ω) → ∫ f dL · ∫ Z dP` for every `f ∈ C_b(D)` and every bounded
random variable `Z`.

The bounded Lipschitz case is `CondWeakConvOuterProb.tendsto_integral_mul`
(`Weak.ConditionalWeakConvergence`). The book passes to all of `C_b(D)` "by approximation, as in
the portmanteau theorem". Here that step is the change-of-measure lemma
`tendsto_integral_mul_of_lipschitz_weight` (`Weak.ConditionalHoeffding`) applied on `Ω × D` with
the probability measures `P ⊗ Lₙ`, the coordinate map `(ω, y) ↦ y` and the weight
`(ω, y) ↦ Z(ω) + c`, `c` large enough that the weight is at least `1`.

## Main declarations

* `CondWeakConvOuterProb.tendsto_integral_mul_of_kernel`: **Lemma 1.13.2** for Markov kernels
  and bounded continuous `f`.

## Deviations

* The conditional laws are Markov kernels `κₙ : Kernel Ω D` (the book: `D` Polish, where the
  conditional laws can be taken to be Markov kernels, p. 78); `D` is any pseudometric space
  with its Borel σ-field (no Polishness), and the convergence is the library's
  `CondWeakConvOuterProb`.
* `Z` is measurable and bounded (the book: a bounded random variable).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {κ : ℕ → Kernel Ω D} [∀ n, IsMarkovKernel (κ n)] {L : Measure D} [IsProbabilityMeasure L]

/-- The integral of `f(y) (Z(ω) + c)` under `μ ⊗ₘ κ`, for bounded continuous `f` and bounded
measurable `Z`. -/
theorem integral_compProd_mul_add_const {κ' : Kernel Ω D} [IsMarkovKernel κ'] (f : D →ᵇ ℝ)
    {Z : Ω → ℝ} (hZ : Measurable Z) {CZ : ℝ} (hCZ : ∀ ω, |Z ω| ≤ CZ) (c : ℝ) :
    ∫ q, f q.2 * (Z q.1 + c) ∂(μ ⊗ₘ κ') = ∫ ω, (∫ y, f y ∂κ' ω) * (Z ω + c) ∂μ := by
  rw [Measure.integral_compProd]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact integral_mul_const (Z ω + c) (fun y => f y)
  · refine Integrable.of_bound (C := ‖f‖ * (CZ + |c|))
      ((f.continuous.measurable.comp measurable_snd).mul
        ((hZ.comp measurable_fst).add_const c)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) ((norm_add_le _ _).trans (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hCZ q.1])) (norm_nonneg _)
      (norm_nonneg _)

/-- **Lemma 1.13.2** (p. 78) for Markov kernels and bounded continuous test functions: if
`d_BL(κₙ(ω), L) →P* 0`, then `∫∫ f dκₙ(ω) Z(ω) dμ(ω) → ∫ f dL · ∫ Z dμ` for every
`f ∈ C_b(D)` and every bounded measurable `Z`, i.e. `κₙ` converges weakly in the sense of Markov
kernels to the constant kernel `L`. -/
theorem CondWeakConvOuterProb.tendsto_integral_mul_of_kernel
    (h : CondWeakConvOuterProb μ (fun n ω => κ n ω) atTop L) (f : D →ᵇ ℝ) {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZb : ∃ C, ∀ ω, |Z ω| ≤ C) :
    Tendsto (fun n => ∫ ω, (∫ y, f y ∂κ n ω) * Z ω ∂μ) atTop
      (𝓝 ((∫ y, f y ∂L) * ∫ ω, Z ω ∂μ)) := by
  obtain ⟨CZ, hCZ⟩ := hZb
  have := nonempty_of_isProbabilityMeasure μ
  have hCZ0 : 0 ≤ CZ := (abs_nonneg _).trans (hCZ (Classical.arbitrary _))
  -- the claim for the weight `Z + c` with `c = CZ + 1` and for the constant weight `c`
  have key : ∀ (W : Ω → ℝ), Measurable W → (∀ ω, |W ω| ≤ CZ) →
      Tendsto (fun n => ∫ ω, (∫ y, f y ∂κ n ω) * (W ω + (CZ + 1)) ∂μ) atTop
        (𝓝 ((∫ y, f y ∂L) * ∫ ω, (W ω + (CZ + 1)) ∂μ)) := by
    intro W hW hWb
    set c : ℝ := CZ + 1
    set Λ : Measure D := ENNReal.ofReal (∫ ω, (W ω + c) ∂μ) • L
    have hΛ : ∀ g : D → ℝ, ∫ y, g y ∂Λ = (∫ ω, (W ω + c) ∂μ) * ∫ y, g y ∂L := fun g => by
      have h0 : 0 ≤ ∫ ω, (W ω + c) ∂μ := integral_nonneg fun ω => show 0 ≤ W ω + c by
        have := neg_abs_le (W ω); linarith [hWb ω]
      rw [integral_smul_measure, ENNReal.toReal_ofReal h0, smul_eq_mul]
    have : IsFiniteMeasure Λ := ⟨by
      simp only [Λ, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hV1 : ∀ q : Ω × D, 1 ≤ W q.1 + c := fun q => by
      have := neg_abs_le (W q.1); linarith [hWb q.1]
    have hVC : ∀ q : Ω × D, W q.1 + c ≤ 2 * CZ + 1 := fun q => by
      have := le_abs_self (W q.1); linarith [hWb q.1]
    have hlip := tendsto_integral_mul_of_lipschitz_weight (ν := fun n => μ ⊗ₘ κ n)
      (Z := fun _ q => q.2) (fun _ => measurable_snd) (V := fun _ q => W q.1 + c)
      (fun _ => (hW.comp measurable_fst).add_const c) (fun _ => hV1) (fun _ => hVC) (Λ := Λ)
      (fun g ⟨K, hK⟩ => by
        simp_rw [integral_compProd_mul_add_const g hW hWb c, hΛ, mul_comm (∫ ω, (W ω + c) ∂μ)]
        refine h.tendsto_integral_mul ⟨‖g‖, fun x => (Real.norm_eq_abs _).symm ▸
          g.norm_coe_le_norm x⟩ ⟨K, hK⟩ (fun n => ?_) (hW.add_const c).aestronglyMeasurable
          ⟨CZ + |c|, fun ω => (abs_add_le _ _).trans (by linarith [hWb ω])⟩
        exact ((g.continuous.measurable.comp measurable_snd).stronglyMeasurable
          |>.integral_kernel_prod_right' (κ := κ n)).aestronglyMeasurable) f
    simp_rw [integral_compProd_mul_add_const f hW hWb c, hΛ] at hlip
    rwa [mul_comm]
  have h1 := key Z hZ hCZ
  have h2 := key (fun _ => 0) measurable_const (fun _ => by simpa using hCZ0)
  have hsub := h1.sub h2
  have hint : ∀ n, ∫ ω, (∫ y, f y ∂κ n ω) * (Z ω + (CZ + 1)) ∂μ -
      ∫ ω, (∫ y, f y ∂κ n ω) * ((fun _ : Ω => (0 : ℝ)) ω + (CZ + 1)) ∂μ =
        ∫ ω, (∫ y, f y ∂κ n ω) * Z ω ∂μ := fun n => by
    have hb : ∀ ω, |∫ y, f y ∂κ n ω| ≤ ‖f‖ := fun ω =>
      abs_integral_le_of_abs_le fun x => (Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm x
    have hm : StronglyMeasurable fun ω => ∫ y, f y ∂κ n ω :=
      (f.continuous.measurable.comp measurable_snd).stronglyMeasurable
        |>.integral_kernel_prod_right' (κ := κ n)
    have hi : ∀ W : Ω → ℝ, Measurable W → (∃ C, ∀ ω, |W ω| ≤ C) →
        Integrable (fun ω => (∫ y, f y ∂κ n ω) * W ω) μ := fun W hW ⟨C, hC⟩ =>
      Integrable.of_bound (C := ‖f‖ * C) (hm.aestronglyMeasurable.mul hW.aestronglyMeasurable)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb ω) (hC ω) (abs_nonneg _) (norm_nonneg _))
    rw [← integral_sub (hi _ (hZ.add_const _) ⟨CZ + |CZ + 1|, fun ω =>
        (abs_add_le _ _).trans (by linarith [hCZ ω])⟩)
      (hi _ measurable_const ⟨|0 + (CZ + 1)|, fun _ => le_rfl⟩)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hlim : (∫ y, f y ∂L) * ∫ ω, (Z ω + (CZ + 1)) ∂μ -
      (∫ y, f y ∂L) * ∫ ω, ((fun _ : Ω => (0 : ℝ)) ω + (CZ + 1)) ∂μ =
        (∫ y, f y ∂L) * ∫ ω, Z ω ∂μ := by
    have hZi : Integrable Z μ := Integrable.of_bound (C := CZ) hZ.aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).symm ▸ hCZ ω)
    rw [integral_add hZi (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, zero_add]
    ring
  rw [hlim] at hsub
  exact hsub.congr hint

/-- Non-vacuity of `CondWeakConvOuterProb.tendsto_integral_mul_of_kernel` with a non-constant
kernel and weight: `Ω = Bool` with the uniform law, `κₙ(ω) = δ_{c(ω)/(n+1)}` with `c(true) = 1`,
`c(false) = 2`, and `Z = 1_{true}`. Then `κₙ → δ₀` conditionally, and for every bounded continuous
`f`, `E[f(c/(n+1)) Z] → f(0) E Z`. -/
example (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, (∫ y, f y ∂(Kernel.ofFunOfCountable fun b : Bool =>
      Measure.dirac ((if b then 1 else 2) * (1 / ((n : ℝ) + 1)))) ω) *
        (fun b : Bool => if b then (1 : ℝ) else 0) ω
        ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false))
    atTop (𝓝 ((∫ y, f y ∂Measure.dirac 0) * ∫ ω, (fun b : Bool => if b then (1 : ℝ) else 0) ω
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false))) := by
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  set x : ℕ → Bool → ℝ := fun n b => (if b then 1 else 2) * (1 / ((n : ℝ) + 1)) with hxdef
  have happ : ∀ n b, (Kernel.ofFunOfCountable fun b : Bool => Measure.dirac (x n b)) b =
      Measure.dirac (x n b) := fun _ _ => rfl
  have : ∀ n, IsMarkovKernel (Kernel.ofFunOfCountable fun b : Bool => Measure.dirac (x n b)) :=
    fun n => ⟨fun b => by rw [happ]; infer_instance⟩
  have hx : ∀ b, Tendsto (fun n => x n b) atTop (𝓝 0) := fun b => by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (if b then (1 : ℝ) else 2)
    rw [mul_zero] at this
    exact this
  refine CondWeakConvOuterProb.tendsto_integral_mul_of_kernel
    (κ := fun n => Kernel.ofFunOfCountable fun b : Bool => Measure.dirac (x n b)) ?_ f
    (measurable_of_countable _) ⟨1, fun b => by cases b <;> simp⟩
  refine condWeakConvOuterProb_of_forall_lipschitz isTightMeasureSet_singleton
    fun g _ ⟨K, hK⟩ => ?_
  simp only [happ, integral_dirac]
  intro ε hε
  have hev : ∀ᶠ n in atTop, ∀ b, dist (g (x n b)) (g 0) < ε := eventually_all.2 fun b =>
    Metric.tendsto_nhds.1 ((hK.continuous.tendsto 0).comp (hx b)) ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  have : {ω : Bool | ε < dist (g (x n ω)) (g 0)} = ∅ :=
    eq_empty_of_forall_notMem fun ω h => absurd (hn ω) (not_lt.2 (le_of_lt h))
  rw [this, measure_empty]

end EmpiricalProcess
