/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalWeakConvergence
import EmpiricalProcess.Weak.Metrization

/-!
# Hoeffding's trick, part (ii) (Lemma 1.13.4 (ii))

van der Vaart and Wellner (2023), Lemma 1.13.4 (ii) (p. 79), in the random-law formulation of
`Weak.ConditionalWeakConvergence`.

## Setting

Let `Xₙ, Yₙ` be maps into a metric space `D` that are conditionally independent given `𝓑ₙ`
and have the same conditional law `κₙ(ω)` given `𝓑ₙ`. Display (1.13.3) and the equality of
conditional laws give `E f(Xₙ) g(Yₙ) = E[∫ f dκₙ · ∫ g dκₙ]` for bounded measurable `f, g`.
The book assumes `(Xₙ, Yₙ) ⇝ L₁ × L₂` and concludes `L₁ = L₂` and `Xₙ | 𝓑ₙ ⇝ L₁` in
probability.

## Main declarations

* `condWeakConvOuterProb_of_tendsto_integral_mul_self`: **Lemma 1.13.4 (ii)** for random laws:
  if `E[∫ f dκₙ · ∫ g dκₙ] → ∫ f dL₁ · ∫ g dL₂` for all bounded Lipschitz `f, g`, then
  `L₁ = L₂` and `d_BL(κₙ, L₁) → 0` in outer probability.
* `condWeakConvOuterProb_of_weakConv_prod`: **Lemma 1.13.4 (ii)** in the book's form: if
  `E f(Xₙ) g(Yₙ) = E[∫ f dκₙ · ∫ g dκₙ]` for bounded Lipschitz `f, g` (conditional independence
  and equal conditional laws, display (1.13.3)) and `(Xₙ, Yₙ) ⇝ L₁ × L₂`, then `L₁ = L₂` and
  `κₙ → L₁` conditionally in outer probability.

## Deviations

* The limit `L₁` is assumed tight (`IsTightMeasureSet {L₁}`) instead of separable, as in
  Theorem 1.13.1 (ii) ⇒ (i) in `Weak.ConditionalWeakConvergence`, on which the proof relies.
  For complete `D` the separable form is
  `condWeakConvOuterProb_of_weakConv_prod_of_isSeparable` (`Weak.SeparableLimits`).
* The book's hypothesis `(Xₙ, Yₙ) ⇝ L₁ × L₂` is used only through bounded Lipschitz products
  `f(x) g(y)`; the random-law form takes exactly this as its hypothesis.
* Measurability of `ω ↦ ∫ f dκₙ(ω)` for bounded Lipschitz `f` is assumed (it holds for Markov
  kernels).
* A single random law `κₙ(ω)` serves as the common conditional law of `Xₙ` and `Yₙ`. This is a
  regular conditional distribution, which need not exist on a general metric space `D`; the
  book works with conditional expectations `E[· | 𝓑ₙ]`.
* The book's conditional independence and equal conditional laws are replaced by the moment
  identity `hXY` for bounded Lipschitz `f, g`. Nothing in the statement ties `κₙ` to `𝓑ₙ`.

## Elsewhere

Part (i) of Lemma 1.13.4 and the closing "in particular" equivalence are in
`Weak.ConditionalHoeffding`; part (ii) with a separable limit on an arbitrary pseudometric space
is in `Weak.ConditionalCompletion`. Example 1.13.5 is in `Weak.RandomProjectionLimit` (`p = 1`)
and `Weak.RandomProjectionGeneral` (every `p`), Problem 1.13.2 (i)–(ii) in
`Weak.GaussianCovarianceMixture`, Problem 1.13.2 (iii) in `Weak.GaussianCovarianceBlocks`;
Problem 1.13.1 is in `Weak.ConditionalIndependenceTrick`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D]

/-- Bounded Lipschitz functions with equal integrals under two Borel probability measures: the
measures are equal (through `d_BL`). -/
theorem eq_of_forall_lipschitz_integral_eq [BorelSpace D] {L₁ L₂ : Measure D}
    [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (h : ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      ∫ x, f x ∂L₁ = ∫ x, f x ∂L₂) : L₁ = L₂ := by
  refine (dBL_eq_zero_iff L₁ L₂).1 (le_antisymm ?_ (dBL_nonneg _ _))
  have : Nonempty (BL1 D) :=
    ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
  refine ciSup_le fun f => ?_
  rw [h f ⟨1, f.2.1⟩ ⟨1, f.2.2⟩, sub_self, abs_zero]

/-- **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79), for random laws. Let `κₙ(ω)` be random
probability measures on `D` with `ω ↦ ∫ f dκₙ(ω)` a.e. strongly measurable for bounded Lipschitz
`f`, and `L₁, L₂` Borel probability measures with `L₁` tight. If
`E[∫ f dκₙ · ∫ g dκₙ] → ∫ f dL₁ · ∫ g dL₂` for all bounded Lipschitz `f, g` (the book:
`E f(Xₙ) g(Yₙ) → ∫ f dL₁ ∫ g dL₂`, from `(Xₙ, Yₙ) ⇝ L₁ × L₂`), then `L₁ = L₂` and
`d_BL(κₙ, L₁) → 0` in outer probability. The proof is the book's: `L₁ = L₂` by symmetry, and
`E(∫ f dκₙ − ∫ f dL₁)² → 0`. -/
theorem condWeakConvOuterProb_of_tendsto_integral_mul_self [IsProbabilityMeasure μ]
    [BorelSpace D] {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (hL₁ : IsTightMeasureSet {L₁})
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    (h : ∀ f g : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      Tendsto (fun n => ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ) atTop
        (𝓝 ((∫ x, f x ∂L₁) * ∫ y, g y ∂L₂))) :
    L₁ = L₂ ∧ CondWeakConvOuterProb μ κ atTop L₁ := by
  have h1b : ∃ C, ∀ x : D, |(fun _ : D => (1 : ℝ)) x| ≤ C := ⟨1, fun _ => by simp⟩
  have h1l : ∃ K, LipschitzWith K (fun _ : D => (1 : ℝ)) := ⟨0, LipschitzWith.const 1⟩
  -- the means converge to both `∫ f dL₁` and `∫ f dL₂`
  have hmean : ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      Tendsto (fun n => ∫ ω, ∫ x, f x ∂κ n ω ∂μ) atTop (𝓝 (∫ x, f x ∂L₁)) ∧
        Tendsto (fun n => ∫ ω, ∫ x, f x ∂κ n ω ∂μ) atTop (𝓝 (∫ x, f x ∂L₂)) := by
    intro f hfb hfl
    have ha := h f (fun _ => 1) hfb hfl h1b h1l
    have hb := h (fun _ => 1) f h1b h1l hfb hfl
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at ha hb
    exact ⟨ha, hb⟩
  have heq : ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      ∫ x, f x ∂L₁ = ∫ x, f x ∂L₂ := fun f hfb hfl =>
    tendsto_nhds_unique (hmean f hfb hfl).1 (hmean f hfb hfl).2
  have hL : L₁ = L₂ := eq_of_forall_lipschitz_integral_eq heq
  refine ⟨hL, condWeakConvOuterProb_of_forall_lipschitz hL₁ fun f hfb hfl => ?_⟩
  -- convergence in quadratic mean, then in outer probability
  obtain ⟨C, hC⟩ := hfb
  set U : ℕ → Ω → ℝ := fun n ω => ∫ x, f x ∂κ n ω with hU
  set a : ℝ := ∫ x, f x ∂L₁ with ha
  have hUb : ∀ n ω, |U n ω| ≤ C := fun n ω => abs_integral_le_of_abs_le hC
  have hUi : ∀ n, Integrable (U n) μ := fun n =>
    (integrable_const C).mono' (hm n f ⟨C, hC⟩ hfl)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hUb n ω)
  have hUUi : ∀ n, Integrable (fun ω => U n ω * U n ω) μ := fun n =>
    (integrable_const (C * C)).mono' ((hm n f ⟨C, hC⟩ hfl).mul (hm n f ⟨C, hC⟩ hfl))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hUb n ω) (hUb n ω) (abs_nonneg _) ((abs_nonneg _).trans (hUb n ω)))
  have hsq : ∀ n, ∫ ω, (U n ω - a) ^ 2 ∂μ =
      (∫ ω, U n ω * U n ω ∂μ) + (-(2 * a)) * (∫ ω, U n ω ∂μ) + a ^ 2 := by
    intro n
    have e : (fun ω => (U n ω - a) ^ 2) =
        fun ω => (U n ω * U n ω + (-(2 * a)) * U n ω) + a ^ 2 := funext fun ω => by ring
    have i1 : Integrable (fun ω => U n ω * U n ω + (-(2 * a)) * U n ω) μ :=
      (hUUi n).add ((hUi n).const_mul _)
    have i2 : Integrable (fun ω => (-(2 * a)) * U n ω) μ := (hUi n).const_mul _
    rw [e, integral_add i1 (integrable_const _), integral_add (hUUi n) i2, integral_const_mul]
    simp
  have hlim : Tendsto (fun n => ∫ ω, (U n ω - a) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hff := h f f ⟨C, hC⟩ hfl ⟨C, hC⟩ hfl
    rw [← heq f ⟨C, hC⟩ hfl] at hff
    have := (hff.add ((hmean f ⟨C, hC⟩ hfl).1.const_mul (-(2 * a)))).add
      (tendsto_const_nhds (x := a ^ 2))
    simp only [hsq]
    convert this using 2
    rw [← ha]; ring
  -- Chebyshev
  intro ε hε
  have hcheb : ∀ n, μ.real {ω | ε < dist (U n ω) a} ≤ (∫ ω, (U n ω - a) ^ 2 ∂μ) / ε ^ 2 := by
    intro n
    have hnn : 0 ≤ᵐ[μ] fun ω => (U n ω - a) ^ 2 := Eventually.of_forall fun ω => sq_nonneg _
    have hint : Integrable (fun ω => (U n ω - a) ^ 2) μ :=
      (integrable_const ((C + |a|) ^ 2)).mono'
        (((hm n f ⟨C, hC⟩ hfl).sub aestronglyMeasurable_const).pow 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          have : |U n ω - a| ≤ C + |a| := (abs_sub _ _).trans (by linarith [hUb n ω])
          exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    have hm' := mul_meas_ge_le_integral_of_nonneg hnn hint (ε ^ 2)
    have hsub : {ω | ε < dist (U n ω) a} ⊆ {ω | ε ^ 2 ≤ (U n ω - a) ^ 2} := by
      intro ω hω
      have hω' : ε < |U n ω - a| := hω
      simp only [mem_ofPred_eq]
      rw [← sq_abs (U n ω - a)]
      exact pow_le_pow_left₀ hε.le hω'.le 2
    have hmono : μ.real {ω | ε < dist (U n ω) a} ≤ μ.real {ω | ε ^ 2 ≤ (U n ω - a) ^ 2} :=
      measureReal_mono hsub
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hreal : Tendsto (fun n => μ.real {ω | ε < dist (U n ω) a}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.div_const (ε ^ 2)) (fun n => measureReal_nonneg) hcheb
  have := (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ _) ENNReal.zero_ne_top).1
    (by simpa [measureReal_def] using hreal)
  exact this

/-- **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79), in the book's form. Let `Xₙ, Yₙ` be
measurable maps into `D` whose joint moments satisfy `E f(Xₙ) g(Yₙ) = E[∫ f dκₙ · ∫ g dκₙ]` for
all bounded Lipschitz `f, g`; this holds when `κₙ` is a version of the conditional law of both
`Xₙ` and `Yₙ` given `𝓑ₙ` and `Xₙ ⊥⊥ Yₙ | 𝓑ₙ` (display (1.13.3)). If `(Xₙ, Yₙ) ⇝ L₁ × L₂` in
`D × D` and `L₁` is tight, then `L₁ = L₂` and `d_BL(κₙ, L₁) → 0` in outer probability. -/
theorem condWeakConvOuterProb_of_weakConv_prod [IsProbabilityMeasure μ] [BorelSpace D]
    {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (hL₁ : IsTightMeasureSet {L₁})
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂)) :
    L₁ = L₂ ∧ CondWeakConvOuterProb μ κ atTop L₁ := by
  refine condWeakConvOuterProb_of_tendsto_integral_mul_self hL₁ hm fun f g hfb hfl hgb hgl => ?_
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  obtain ⟨Kf, hKf⟩ := hfl
  obtain ⟨Kg, hKg⟩ := hgl
  have hcont : Continuous fun p : D × D => f p.1 * g p.2 :=
    (hKf.continuous.comp continuous_fst).mul (hKg.continuous.comp continuous_snd)
  have hbd : ∀ p : D × D, ‖f p.1 * g p.2‖ ≤ Cf * Cg := fun p => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf p.1))
  set F : D × D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (Cf * Cg) hbd
  have hlim := hw F
  have hint : ∫ p, F p ∂(L₁.prod L₂) = (∫ x, f x ∂L₁) * ∫ y, g y ∂L₂ :=
    integral_prod_mul (μ := L₁) (ν := L₂) f g
  rw [hint] at hlim
  refine hlim.congr fun n => ?_
  have hmeas : Measurable fun ω => F (X n ω, Y n ω) :=
    ((hKf.continuous.measurable.comp (hX n)).mul (hKg.continuous.measurable.comp (hY n)))
  rw [outerExp_eq_integral (isBoundedMap_comp F fun ω => (X n ω, Y n ω)) hmeas]
  exact hXY n f g ⟨Cf, hCf⟩ ⟨Kf, hKf⟩ ⟨Cg, hCg⟩ ⟨Kg, hKg⟩

end EmpiricalProcess
