/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CompositionMap
import EmpiricalProcess.Literature.WeightedEmpiricalDF
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# The Stieltjes integral maps (van der Vaart and Wellner (2023), §3.10.5.1)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5 "Examples", p. 527 (conventions) and §3.10.5.1 "Wilcoxon Statistic", pp. 527–528:
Lemma 3.10.18 (p. 528). Examples 3.10.19 and 3.10.20 are in
`Statistics/StieltjesExamples.lean`, with the empirical input discharged in
`Statistics/DeltaMethodExamplesCLT.lean`, the limit laws in
`Statistics/DeltaMethodExamplesCov.lean`, and the remaining parts of Example 3.10.19 in
`Statistics/WilcoxonLimit.lean`.

## Encoding

* Functions live on all of `ℝ`, in `ℓ^∞(ℝ)` (`LInf ℝ`, uniform norm), instead of `D[a, b]`. A
  cadlag function on `[a, b]` is encoded by its constant extension (`A(a)` on `(−∞, a]`, `A(b)` on
  `[b, ∞)`), which preserves the uniform norm and the total variation; for such functions the
  integrals below over `ℝ` and over `(−∞, t]` are the book's `∫_{(a, b]}` and `∫_{(a, t]}`. The
  book's `D[−∞, ∞]` is covered directly.
* The Stieltjes integral `stieltjesInt s f D = ∫_s f dD` is the integral against Mathlib's
  Stieltjes vector measure of a function `D` of bounded variation
  (`BoundedVariationOn.vectorMeasure`, which gives mass `D(b+) − D(a+)` to `(a, b]`; for a
  right-continuous `D` this is the Lebesgue–Stieltjes measure). The maps are
  `φ(A, B) = ∫_ℝ A dB` (`stieltjesMap`) and `ψ(A, B)(t) = ∫_{(−∞, t]} A dB`
  (`stieltjesProcMap`, with values in `ℓ^∞(ℝ)`).
* The domain `stieltjesDom M` is the set of pairs with `A` Borel measurable and
  `∫ |dB| ≤ M` (`eVariationOn B univ ≤ M`): the book's `D[a, b] × BV_M[a, b]` with the cadlag
  requirements dropped.
* The derivative `∫ A dβ` for `β` not of bounded variation is defined by integration by parts
  (the book's convention), `ibpDeriv lc A τ β = A(τ) β(τ) − A(−∞) β(−∞) − ∫_{cutSet τ} β(x∓) dA`,
  where `cutSet τ` is `ℝ` (`τ = ⊤`) or `(−∞, t]` (`τ = t`), `A(τ)`, `β(τ)` are the values at the
  right end (`endVal`: the limit at `∞`, or the right limit at `t`), and `β(x−)` is used for a
  right-continuous `A` (`lc = false`) and `β(x+)` for a left-continuous `A` (`lc = true`).
  `stieltjesInt_eq_ibpDeriv` proves that this is `∫ A dβ` when `β` is of bounded variation
  (through Mathlib's integration-by-parts formulas).
* The tangent set is `stieltjesTangent = stepClosure × regLInf`: integrands in the uniform
  closure of the step functions (the span of the indicators of `ℝ`, `(−∞, r]`, `(−∞, r)`),
  integrators in the bounded regulated functions (one-sided limits everywhere, limits at `±∞`,
  `IsRegulated`). The two spaces coincide (`stepClosure_eq_regLInf`), so the tangent set is
  regulated × regulated; the measurability of the one-sided limit functions used by the
  derivative is derived (`measurable_sideLim_of_mem_regLInf`).

## Main declarations

* **Lemma 3.10.18**: `hadamardDiff_stieltjesMap` (for `φ`) and `hadamardDiff_stieltjesProcMap`
  (for `ψ`): Hadamard differentiability at `(A, B)` on `stieltjesDom M`, tangentially to
  `stieltjesTangent`, with derivative `(α, β) ↦ ∫ A dβ + ∫ α dB` (`stieltjesDerivAt`).
* Steps of the proof: `exists_stieltjesInt_sub_le_of_mem_stepClosure` (the book's partition
  argument: integrands near a step function), `abs_vectorMeasure_sub_le` (Stieltjes masses of
  the generating sets are within `2 ‖D − D'‖`), `stieltjesInt_eq_ibpDeriv` (integration by
  parts), `abs_ibpDeriv_le`, `ibpDeriv_add`, `ibpDeriv_smul` (continuity and linearity of the
  derivative), `stieltjes_expansion` (a variant of the book's display),
  `eVariationOn_le_of_tendsto` (the integrator at the point has variation at most `M`, by lower
  semicontinuity), `stieltjes_eventually_le` (the uniform estimate in the range `τ`, which gives
  both `φ` and `ψ`).
* The tangent set: `stepClosure_eq_regLInf` (the uniform closure of the step functions is the
  space of bounded regulated functions: `mem_stepClosure_of_isRegulated`, regulated functions are
  uniform limits of step functions, and `isClosed_regLInf`, through
  `exists_tendsto_of_tendsto_linf`); `mem_stieltjesTangent_of_isRegulated` (pairs of bounded
  regulated functions, in particular of cadlag functions with limits at `±∞`, lie in
  `stieltjesTangent`; hence the book's tangent set `D[a, b] × D[a, b]` is covered);
  `mem_stepClosure_of_bv` (through the monotone case `linfOfFun_mem_stepClosure_of_monotone`),
  `mul_mem_stepClosure`, `BoundedVariationOn.isRegulated`, `isRegulated_of_continuous`.
* Distribution functions: `boundedVariationOn_cdfLInf`, `eVariationOn_cdfLInf_le`,
  `sideLim_cdfLInf`, `cdfLInf_mem_stieltjesTangent`.
* Non-vacuity examples: `φ` and `ψ` at pairs of distribution functions, and `ψ` with the
  left-continuous, discontinuous integrand `1_{(−∞, 0]}`.

## Deviations and generality

* The integrand `A` at the point of differentiability is of bounded variation and either
  right-continuous (the book: `A ∈ D[a, b]` with `∫ |dA| < ∞`) or left-continuous
  (`lc = true`; not in the book's statement, but used by the book in Example 3.10.20, where the
  integrand `1/H̄`, `H̄` a survival function, is left-continuous). No hypothesis is put on the
  integrator `B` at the point (the book: `B ∈ BV_M[a, b]`): `∫ |dB| ≤ M` follows from the
  perturbations in the domain (`eVariationOn_le_of_tendsto`).
* Perturbed integrands need only be Borel measurable and perturbed integrators need only have
  total variation at most `M` (no cadlag requirement).
* The tangent set contains the book's (`mem_stieltjesTangent_of_isRegulated`).
* Measurability uses the library's `boundedMeasurableSubmodule`.
* The process map takes values in `ℓ^∞(ℝ)` (the book: `D[a, b]`), with the same uniform norm.
* The reduction from `D[a, b]` to functions on `ℝ` by constant extension is described above and
  is not stated as a separate theorem.

## Not formalized

* The statement for `D[a, b]` with the domain restricted to functions constant outside `[a, b]`
  as a separate theorem (it is the restriction of the theorems here to a smaller domain).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

section StieltjesInt

/-- The **Stieltjes integral** `∫_s f dD` of `f : ℝ → ℝ` over `s ⊆ ℝ` with respect to `D : ℝ → ℝ`
of bounded variation: the integral against Mathlib's Stieltjes vector measure of `D`
(`BoundedVariationOn.vectorMeasure`, which gives mass `D(b+) − D(a+)` to `(a, b]`); `0` if `D` is
not of bounded variation. -/
noncomputable def stieltjesInt (s : Set ℝ) (f D : ℝ → ℝ) : ℝ := by
  classical exact if hD : BoundedVariationOn D univ then ∫ᵛ x in s, f x ∂• hD.vectorMeasure else 0

theorem stieltjesInt_of_bv {s : Set ℝ} {f D : ℝ → ℝ} (hD : BoundedVariationOn D univ) :
    stieltjesInt s f D = ∫ᵛ x in s, f x ∂• hD.vectorMeasure := by
  simp [stieltjesInt, hD]

/-- Bounded measurable functions are integrable against the Stieltjes measure of a function of
bounded variation. -/
theorem integrable_restrict_vectorMeasure {s : Set ℝ} (hs : MeasurableSet s) {f D : ℝ → ℝ}
    (hD : BoundedVariationOn D univ) (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    (hD.vectorMeasure.restrict s).Integrable f := by
  change MeasureTheory.Integrable f (hD.vectorMeasure.restrict s).variation
  rw [VectorMeasure.variation_restrict hs]
  exact Integrable.of_bound hf.aestronglyMeasurable c
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)

/-- Additivity of the Stieltjes integral in the integrand (bounded measurable integrands). -/
theorem stieltjesInt_add {s : Set ℝ} (hs : MeasurableSet s) {f g D : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {c d : ℝ} (hfc : ∀ x, |f x| ≤ c) (hgd : ∀ x, |g x| ≤ d) :
    stieltjesInt s (f + g) D = stieltjesInt s f D + stieltjesInt s g D := by
  by_cases hD : BoundedVariationOn D univ
  · simp only [stieltjesInt_of_bv hD]
    exact VectorMeasure.integral_add (integrable_restrict_vectorMeasure hs hD hf hfc)
      (integrable_restrict_vectorMeasure hs hD hg hgd)
  · simp [stieltjesInt, hD]

/-- Homogeneity of the Stieltjes integral in the integrand. -/
theorem stieltjesInt_smul (s : Set ℝ) (c : ℝ) (f D : ℝ → ℝ) :
    stieltjesInt s (c • f) D = c * stieltjesInt s f D := by
  by_cases hD : BoundedVariationOn D univ
  · simp only [stieltjesInt_of_bv hD]
    rw [VectorMeasure.integral_smul, smul_eq_mul]
  · simp [stieltjesInt, hD]

/-- Subtractivity of the Stieltjes integral in the integrand. -/
theorem stieltjesInt_sub {s : Set ℝ} (hs : MeasurableSet s) {f g D : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {c d : ℝ} (hfc : ∀ x, |f x| ≤ c) (hgd : ∀ x, |g x| ≤ d) :
    stieltjesInt s (f - g) D = stieltjesInt s f D - stieltjesInt s g D := by
  by_cases hD : BoundedVariationOn D univ
  · simp only [stieltjesInt_of_bv hD]
    exact VectorMeasure.integral_sub (integrable_restrict_vectorMeasure hs hD hf hfc)
      (integrable_restrict_vectorMeasure hs hD hg hgd)
  · simp [stieltjesInt, hD]

/-- **Bound for the Stieltjes integral**: `|∫_s f dD| ≤ sup |f| · ∫ |dD|`. -/
theorem abs_stieltjesInt_le (s : Set ℝ) {f D : ℝ → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    |stieltjesInt s f D| ≤ c * (eVariationOn D univ).toReal := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  by_cases hD : BoundedVariationOn D univ
  · rw [stieltjesInt_of_bv hD, ← Real.norm_eq_abs]
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (C := c)
      fun x _ => by rw [Real.norm_eq_abs]; exact hc x).trans ?_
    have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    have h2 : hD.vectorMeasure.variation.real s ≤ (eVariationOn D univ).toReal := by
      refine (measureReal_mono (subset_univ s)).trans ?_
      rw [measureReal_def]
      exact ENNReal.toReal_mono hD hD.variation_vectorMeasure_univ_le
    calc c * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          hD.vectorMeasure.variation.real s
        ≤ c * 1 * hD.vectorMeasure.variation.real s := by gcongr
      _ ≤ c * (eVariationOn D univ).toReal := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hc0
  · rw [show stieltjesInt s f D = 0 by simp [stieltjesInt, hD], abs_zero]
    exact mul_nonneg hc0 ENNReal.toReal_nonneg

/-- The Stieltjes integral of an indicator is the Stieltjes measure of the set. -/
theorem stieltjesInt_indicator {E s : Set ℝ} (hE : MeasurableSet E) (hs : MeasurableSet s)
    {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) :
    stieltjesInt s (E.indicator 1) D = hD.vectorMeasure (s ∩ E) := by
  rw [stieltjesInt_of_bv hD, VectorMeasure.setIntegral_indicator hs hE]
  rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, VectorMeasure.setIntegral_const]
  simp

theorem boundedVariationOn_const (c : ℝ) : BoundedVariationOn (fun _ : ℝ => c) univ := by
  have : eVariationOn (fun _ : ℝ => c) univ = 0 :=
    eVariationOn.constant_on (by simp [Set.Subsingleton])
  simp [BoundedVariationOn, this]

/-- Bounded antitone functions are of bounded variation. -/
theorem boundedVariationOn_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : BoundedVariationOn f univ := by
  have h : BoundedVariationOn (fun x => -f x) univ :=
    (hf.neg.monotoneOn univ).boundedVariationOn (C := C) fun x _ => by rw [abs_neg]; exact hC x
  simpa [Function.comp_def] using (LipschitzWith.id.neg).comp_boundedVariationOn h

end StieltjesInt

section StepFunctions

/-- The sets generating the step functions: `ℝ`, the half-lines `(−∞, r]` and `(−∞, r)`. -/
def IsStepSet (E : Set ℝ) : Prop :=
  E = univ ∨ (∃ r, E = Iic r) ∨ ∃ r, E = Iio r

theorem IsStepSet.measurableSet {E : Set ℝ} (hE : IsStepSet E) : MeasurableSet E := by
  rcases hE with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact MeasurableSet.univ
  · exact measurableSet_Iic
  · exact measurableSet_Iio

/-- The integration ranges of the Stieltjes maps: `cutSet t = (−∞, t]` for `t ∈ ℝ` and
`cutSet ⊤ = ℝ`. -/
def cutSet (τ : WithTop ℝ) : Set ℝ :=
  {x | (x : WithTop ℝ) ≤ τ}

@[simp] theorem cutSet_top : cutSet ⊤ = univ := by
  ext x; simp [cutSet]

@[simp] theorem cutSet_coe (t : ℝ) : cutSet t = Iic t := by
  ext x; simp [cutSet]

theorem measurableSet_cutSet (τ : WithTop ℝ) : MeasurableSet (cutSet τ) := by
  induction τ using WithTop.recTopCoe with
  | top => rw [cutSet_top]; exact MeasurableSet.univ
  | coe t => rw [cutSet_coe]; exact measurableSet_Iic

theorem IsStepSet.cutSet_inter {E : Set ℝ} (hE : IsStepSet E) (τ : WithTop ℝ) :
    IsStepSet (cutSet τ ∩ E) := by
  induction τ using WithTop.recTopCoe with
  | top => rw [cutSet_top, univ_inter]; exact hE
  | coe t =>
    rw [cutSet_coe]
    rcases hE with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inr (Or.inl ⟨t, inter_univ _⟩)
    · exact Or.inr (Or.inl ⟨min t r, Iic_inter_Iic⟩)
    · rcases le_or_gt r t with h | h
      · refine Or.inr (Or.inr ⟨r, ?_⟩)
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Iio]
        constructor
        · exact fun hx => hx.2
        · exact fun hx => ⟨(hx.trans_le h).le, hx⟩
      · refine Or.inr (Or.inl ⟨t, ?_⟩)
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Iio]
        constructor
        · exact fun hx => hx.1
        · exact fun hx => ⟨hx, hx.trans_lt h⟩

/-- The indicator of a set as an element of `ℓ^∞(ℝ)`. -/
noncomputable def indLInf (E : Set ℝ) : LInf ℝ :=
  linfOfFun (E.indicator 1)

theorem coe_indLInf (E : Set ℝ) : ⇑(indLInf E) = E.indicator 1 := by
  funext x
  refine linfOfFun_apply (M := 1) (fun y => ?_) x
  by_cases hy : y ∈ E <;> simp [hy]

/-- The **step functions**: the linear span of the indicators of `ℝ`, `(−∞, r]` and `(−∞, r)` in
`ℓ^∞(ℝ)`. -/
noncomputable def stepSpan : Submodule ℝ (LInf ℝ) :=
  Submodule.span ℝ {f | ∃ E, IsStepSet E ∧ f = indLInf E}

/-- The **uniform closure of the step functions**; the tangent set of the integrand in
Lemma 3.10.18. -/
noncomputable def stepClosure : Submodule ℝ (LInf ℝ) :=
  stepSpan.topologicalClosure

theorem stepSpan_le_measurable : stepSpan ≤ boundedMeasurableSubmodule ℝ := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨E, hE, rfl⟩
  change Measurable (⇑(indLInf E))
  rw [coe_indLInf]
  exact measurable_one.indicator hE.measurableSet

/-- The elements of `stepClosure` are Borel measurable (`boundedMeasurableSubmodule`). -/
theorem stepClosure_le_measurable : stepClosure ≤ boundedMeasurableSubmodule ℝ :=
  Submodule.topologicalClosure_minimal _ stepSpan_le_measurable
    isClosed_boundedMeasurableSubmodule

theorem measurable_of_mem_stepClosure {f : LInf ℝ} (hf : f ∈ stepClosure) :
    Measurable (⇑f : ℝ → ℝ) :=
  stepClosure_le_measurable hf

end StepFunctions

section Integrator

/-- Limits of two bounded functions along a nontrivial filter differ by at most the uniform
distance. -/
theorem abs_sub_le_norm_of_tendsto {l : Filter ℝ} [l.NeBot] {D D' : LInf ℝ} {a b : ℝ}
    (ha : Tendsto (⇑D) l (𝓝 a)) (hb : Tendsto (⇑D') l (𝓝 b)) : |a - b| ≤ ‖D - D'‖ :=
  le_of_tendsto (ha.sub hb).abs (Eventually.of_forall fun x => abs_apply_sub_le D D' x)

/-- The Stieltjes measures of a step set under two integrators of bounded variation differ by at
most twice their uniform distance. -/
theorem abs_vectorMeasure_sub_le {E : Set ℝ} (hE : IsStepSet E) {D D' : LInf ℝ}
    (hD : BoundedVariationOn (⇑D) univ) (hD' : BoundedVariationOn (⇑D') univ) :
    |hD.vectorMeasure E - hD'.vectorMeasure E| ≤ 2 * ‖D - D'‖ := by
  have hbot := abs_sub_le_norm_of_tendsto hD.tendsto_atBot_limUnder hD'.tendsto_atBot_limUnder
  have key : ∀ a b a' b' : ℝ, |a - a'| ≤ ‖D - D'‖ → |b - b'| ≤ ‖D - D'‖ →
      |(a - b) - (a' - b')| ≤ 2 * ‖D - D'‖ := fun a b a' b' h1 h2 => by
    calc |(a - b) - (a' - b')| = |(a - a') - (b - b')| := by ring_nf
      _ ≤ |a - a'| + |b - b'| := abs_sub _ _
      _ ≤ 2 * ‖D - D'‖ := by linarith
  rcases hE with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [hD.vectorMeasure_univ, hD'.vectorMeasure_univ]
    exact key _ _ _ _ (abs_sub_le_norm_of_tendsto hD.tendsto_atTop_limUnder
      hD'.tendsto_atTop_limUnder) hbot
  · rw [hD.vectorMeasure_Iic, hD'.vectorMeasure_Iic]
    exact key _ _ _ _ (abs_sub_le_norm_of_tendsto (hD.tendsto_rightLim r)
      (hD'.tendsto_rightLim r)) hbot
  · rw [hD.vectorMeasure_Iio, hD'.vectorMeasure_Iio]
    exact key _ _ _ _ (abs_sub_le_norm_of_tendsto (hD.tendsto_leftLim r)
      (hD'.tendsto_leftLim r)) hbot

/-- **Step functions as integrands**: for a step function `σ` there is `C` such that
`|∫_{cutSet τ} σ dD − ∫_{cutSet τ} σ dD'| ≤ C ‖D − D'‖` for all integrators `D, D'` of bounded
variation and all ranges `τ`. -/
theorem exists_stieltjesInt_sub_le_of_mem_stepSpan {σ : LInf ℝ} (hσ : σ ∈ stepSpan) :
    ∃ C, ∀ (τ : WithTop ℝ) (D D' : LInf ℝ), BoundedVariationOn (⇑D) univ →
      BoundedVariationOn (⇑D') univ →
      |stieltjesInt (cutSet τ) σ D - stieltjesInt (cutSet τ) σ D'| ≤ C * ‖D - D'‖ := by
  induction hσ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨E, hE, rfl⟩ := hf
    refine ⟨2, fun τ D D' hD hD' => ?_⟩
    rw [coe_indLInf, stieltjesInt_indicator hE.measurableSet (measurableSet_cutSet τ) hD,
      stieltjesInt_indicator hE.measurableSet (measurableSet_cutSet τ) hD']
    exact abs_vectorMeasure_sub_le (hE.cutSet_inter τ) hD hD'
  | zero =>
    refine ⟨0, fun τ D D' _ _ => ?_⟩
    have h0 : ∀ D : ℝ → ℝ, stieltjesInt (cutSet τ) (⇑(0 : LInf ℝ)) D = 0 := fun D => by
      rw [FunLike.coe_zero, show (0 : ℝ → ℝ) = (0 : ℝ) • (0 : ℝ → ℝ) by simp, stieltjesInt_smul,
        zero_mul]
    rw [h0, h0]; simp
  | add f g hf hg ihf ihg =>
    obtain ⟨C₁, h₁⟩ := ihf
    obtain ⟨C₂, h₂⟩ := ihg
    refine ⟨C₁ + C₂, fun τ D D' hD hD' => ?_⟩
    have mf := stepSpan_le_measurable hf
    have mg := stepSpan_le_measurable hg
    have hadd : ∀ D : ℝ → ℝ, stieltjesInt (cutSet τ) (⇑(f + g)) D =
        stieltjesInt (cutSet τ) f D + stieltjesInt (cutSet τ) g D := fun D => by
      rw [FunLike.coe_add]
      exact stieltjesInt_add (measurableSet_cutSet τ) mf mg (abs_apply_le_norm f)
        (abs_apply_le_norm g)
    rw [hadd, hadd]
    have := h₁ τ D D' hD hD'
    have := h₂ τ D D' hD hD'
    calc |stieltjesInt (cutSet τ) f D + stieltjesInt (cutSet τ) g D -
          (stieltjesInt (cutSet τ) f D' + stieltjesInt (cutSet τ) g D')|
        = |(stieltjesInt (cutSet τ) f D - stieltjesInt (cutSet τ) f D') +
          (stieltjesInt (cutSet τ) g D - stieltjesInt (cutSet τ) g D')| := by ring_nf
      _ ≤ |stieltjesInt (cutSet τ) f D - stieltjesInt (cutSet τ) f D'| +
          |stieltjesInt (cutSet τ) g D - stieltjesInt (cutSet τ) g D'| := abs_add_le _ _
      _ ≤ (C₁ + C₂) * ‖D - D'‖ := by linarith
  | smul c f hf ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨|c| * C, fun τ D D' hD hD' => ?_⟩
    rw [FunLike.coe_smul, stieltjesInt_smul, stieltjesInt_smul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h τ D D' hD hD') (abs_nonneg c)

/-- **The analytic core of Lemma 3.10.18** (the book's partition argument): for `α` in the
uniform closure of the step functions and `ε > 0` there is `C` such that
`|∫_{cutSet τ} α dD − ∫_{cutSet τ} α dD'| ≤ ε (∫|dD| + ∫|dD'|) + C ‖D − D'‖` for all integrators
of bounded variation and all ranges `τ`. -/
theorem exists_stieltjesInt_sub_le_of_mem_stepClosure {α : LInf ℝ} (hα : α ∈ stepClosure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ (τ : WithTop ℝ) (D D' : LInf ℝ), BoundedVariationOn (⇑D) univ →
      BoundedVariationOn (⇑D') univ →
      |stieltjesInt (cutSet τ) α D - stieltjesInt (cutSet τ) α D'| ≤
        ε * ((eVariationOn (⇑D) univ).toReal + (eVariationOn (⇑D') univ).toReal) +
          C * ‖D - D'‖ := by
  have hcl : α ∈ closure (stepSpan : Set (LInf ℝ)) := hα
  obtain ⟨σ, hσ, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨C, hC⟩ := exists_stieltjesInt_sub_le_of_mem_stepSpan hσ
  refine ⟨C, fun τ D D' hD hD' => ?_⟩
  have mα := measurable_of_mem_stepClosure hα
  have mσ := stepSpan_le_measurable hσ
  have hασ : ∀ x, |(α - σ) x| ≤ ε := fun x => by
    have := abs_apply_le_norm (α - σ) x
    rw [← dist_eq_norm] at this
    linarith
  have hsplit : ∀ D : ℝ → ℝ, stieltjesInt (cutSet τ) α D =
      stieltjesInt (cutSet τ) (⇑(α - σ)) D + stieltjesInt (cutSet τ) σ D := fun D => by
    rw [FunLike.coe_sub, stieltjesInt_sub (measurableSet_cutSet τ) mα mσ (abs_apply_le_norm α)
      (abs_apply_le_norm σ)]
    ring
  rw [hsplit, hsplit]
  have h1 := abs_stieltjesInt_le (cutSet τ) (D := ⇑D) hασ
  have h2 := abs_stieltjesInt_le (cutSet τ) (D := ⇑D') hασ
  have h3 := hC τ D D' hD hD'
  have e1 : |stieltjesInt (cutSet τ) (⇑(α - σ)) D + stieltjesInt (cutSet τ) σ D -
        (stieltjesInt (cutSet τ) (⇑(α - σ)) D' + stieltjesInt (cutSet τ) σ D')| ≤
      |stieltjesInt (cutSet τ) (⇑(α - σ)) D| + |stieltjesInt (cutSet τ) (⇑(α - σ)) D'| +
        |stieltjesInt (cutSet τ) σ D - stieltjesInt (cutSet τ) σ D'| := by
    have := abs_add_le (stieltjesInt (cutSet τ) (⇑(α - σ)) D -
      stieltjesInt (cutSet τ) (⇑(α - σ)) D')
      (stieltjesInt (cutSet τ) σ D - stieltjesInt (cutSet τ) σ D')
    have := abs_sub (stieltjesInt (cutSet τ) (⇑(α - σ)) D)
      (stieltjesInt (cutSet τ) (⇑(α - σ)) D')
    calc _ = |stieltjesInt (cutSet τ) (⇑(α - σ)) D - stieltjesInt (cutSet τ) (⇑(α - σ)) D' +
          (stieltjesInt (cutSet τ) σ D - stieltjesInt (cutSet τ) σ D')| := by ring_nf
      _ ≤ _ := by linarith
  linarith

end Integrator

section StepClosureMembers

theorem IsStepSet.inter {E F : Set ℝ} (hE : IsStepSet E) (hF : IsStepSet F) :
    IsStepSet (E ∩ F) := by
  have key : ∀ r s : ℝ, IsStepSet (Iic r ∩ Iio s) := fun r s => by
    rcases le_or_gt s r with h | h
    · refine Or.inr (Or.inr ⟨s, ?_⟩)
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Iio]
      exact ⟨fun hx => hx.2, fun hx => ⟨(hx.trans_le h).le, hx⟩⟩
    · refine Or.inr (Or.inl ⟨r, ?_⟩)
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Iio]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.trans_lt h⟩⟩
  rcases hE with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rwa [univ_inter]
  · rcases hF with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [inter_univ]; exact Or.inr (Or.inl ⟨r, rfl⟩)
    · exact Or.inr (Or.inl ⟨min r s, Iic_inter_Iic⟩)
    · exact key r s
  · rcases hF with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [inter_univ]; exact Or.inr (Or.inr ⟨r, rfl⟩)
    · rw [inter_comm]; exact key s r
    · exact Or.inr (Or.inr ⟨min r s, Iio_inter_Iio⟩)

theorem indLInf_mul (E F : Set ℝ) : indLInf E * indLInf F = indLInf (E ∩ F) := by
  refine lp.ext (funext fun x => ?_)
  rw [FunLike.coe_mul, Pi.mul_apply, coe_indLInf, coe_indLInf, coe_indLInf]
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;> simp [hE, hF]

/-- The step functions form an algebra. -/
theorem mul_mem_stepSpan {f g : LInf ℝ} (hf : f ∈ stepSpan) (hg : g ∈ stepSpan) :
    f * g ∈ stepSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨E, hE, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨F, hF, rfl⟩ := hg
      rw [indLInf_mul]
      exact Submodule.subset_span ⟨_, hE.inter hF, rfl⟩
    | zero => rw [mul_zero]; exact stepSpan.zero_mem
    | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact stepSpan.add_mem h₁ h₂
    | smul c g _ h => rw [mul_smul_comm]; exact stepSpan.smul_mem c h
  | zero => rw [zero_mul]; exact stepSpan.zero_mem
  | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact stepSpan.add_mem h₁ h₂
  | smul c f _ h => rw [smul_mul_assoc]; exact stepSpan.smul_mem c h

/-- The uniform closure of the step functions is closed under multiplication. -/
theorem mul_mem_stepClosure {f g : LInf ℝ} (hf : f ∈ stepClosure) (hg : g ∈ stepClosure) :
    f * g ∈ stepClosure := by
  have hf' : f ∈ closure (stepSpan : Set (LInf ℝ)) := hf
  have hg' : g ∈ closure (stepSpan : Set (LInf ℝ)) := hg
  exact map_mem_closure₂ continuous_mul hf' hg' fun a ha b hb => mul_mem_stepSpan ha hb

theorem indLInf_mem_stepSpan {E : Set ℝ} (hE : IsStepSet E) : indLInf E ∈ stepSpan :=
  Submodule.subset_span ⟨E, hE, rfl⟩

/-- The indicator of an upper set of `ℝ` (`∅`, `ℝ`, `[a, ∞)` or `(a, ∞)`) is a step function. -/
theorem indLInf_mem_stepSpan_of_isUpperSet {U : Set ℝ} (hU : IsUpperSet U) :
    indLInf U ∈ stepSpan := by
  have huniv := indLInf_mem_stepSpan (E := univ) (Or.inl rfl)
  by_cases hne : U.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]
    have : indLInf ∅ = 0 := lp.ext (funext fun x => by rw [coe_indLInf, FunLike.coe_zero]; simp)
    rw [this]
    exact stepSpan.zero_mem
  by_cases hbdd : BddBelow U
  swap
  · have : U = univ := eq_univ_of_forall fun x => by
      obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.1 hbdd x
      exact hU hux.le hu
    rw [this]
    exact huniv
  have hle : ∀ x ∈ U, sInf U ≤ x := fun x hx => csInf_le hbdd hx
  have hgt : ∀ x, sInf U < x → x ∈ U := fun x hx => by
    obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx
    exact hU hux.le hu
  by_cases ha : sInf U ∈ U
  · have hUe : U = Ici (sInf U) := by
      ext x
      exact ⟨fun hx => hle x hx, fun hx => hU hx ha⟩
    have : indLInf (Ici (sInf U)) = indLInf univ - indLInf (Iio (sInf U)) := by
      refine lp.ext (funext fun x => ?_)
      rw [FunLike.coe_sub, Pi.sub_apply, coe_indLInf, coe_indLInf, coe_indLInf]
      by_cases hx : sInf U ≤ x
      · simp [hx, not_lt.2 hx]
      · simp [hx, not_le.1 hx]
    rw [hUe, this]
    exact stepSpan.sub_mem huniv (indLInf_mem_stepSpan (Or.inr (Or.inr ⟨_, rfl⟩)))
  · have hUe : U = Ioi (sInf U) := by
      ext x
      refine ⟨fun hx => lt_of_le_of_ne (hle x hx) fun h => ha (h ▸ hx), fun hx => hgt x hx⟩
    have : indLInf (Ioi (sInf U)) = indLInf univ - indLInf (Iic (sInf U)) := by
      refine lp.ext (funext fun x => ?_)
      rw [FunLike.coe_sub, Pi.sub_apply, coe_indLInf, coe_indLInf, coe_indLInf]
      by_cases hx : sInf U < x
      · simp [hx, not_le.2 hx]
      · simp [hx, not_lt.1 hx]
    rw [hUe, this]
    exact stepSpan.sub_mem huniv (indLInf_mem_stepSpan (Or.inr (Or.inl ⟨_, rfl⟩)))

/-- Counting lemma for the level-set approximation of a monotone function. -/
theorem sum_Icc_ite_le_floor {N : ℕ} {y : ℝ} (hy : 0 ≤ y) (hyN : y ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (if (k : ℝ) ≤ y then (1 : ℝ) else 0) = ⌊y⌋₊ := by
  rw [Finset.sum_boole]
  have hfl : ⌊y⌋₊ ≤ N := Nat.floor_le_of_le hyN
  have : Finset.filter (fun k : ℕ => (k : ℝ) ≤ y) (Finset.Icc 1 N) = Finset.Icc 1 ⌊y⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans hfl⟩, (Nat.le_floor_iff hy).1 h2⟩
  rw [this, Nat.card_Icc]
  simp

/-- **Monotone bounded functions are uniform limits of step functions.** -/
theorem linfOfFun_mem_stepClosure_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {K : ℝ}
    (hK : ∀ x, |f x| ≤ K) : linfOfFun f ∈ stepClosure := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  change linfOfFun f ∈ closure (stepSpan : Set (LInf ℝ))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  set N : ℕ := ⌈2 * K / δ⌉₊
  set σ : LInf ℝ := (-K) • indLInf univ +
    δ • ∑ k ∈ Finset.Icc 1 N, indLInf {x | -K + k * δ ≤ f x} with hσdef
  have hmem : σ ∈ stepSpan := by
    refine stepSpan.add_mem (stepSpan.smul_mem _ (indLInf_mem_stepSpan (Or.inl rfl)))
      (stepSpan.smul_mem _ (Submodule.sum_mem _ fun k _ => ?_))
    exact indLInf_mem_stepSpan_of_isUpperSet fun a b hab ha => ha.trans (hf hab)
  have hσ : ∀ x, σ x = -K + δ * ⌊(f x + K) / δ⌋₊ := fun x => by
    have hy : 0 ≤ (f x + K) / δ := div_nonneg (by linarith [neg_abs_le (f x), hK x]) hδ0.le
    have hyN : (f x + K) / δ ≤ N := by
      refine le_trans ?_ (Nat.le_ceil _)
      exact div_le_div_of_nonneg_right (by linarith [le_abs_self (f x), hK x]) hδ0.le
    rw [hσdef, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, coe_indLInf, smul_eq_mul, smul_eq_mul,
      ← sum_Icc_ite_le_floor hy hyN]
    simp only [indicator_univ, Pi.one_apply, mul_one, coe_indLInf]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : -K + k * δ ≤ f x
    · have : (k : ℝ) ≤ (f x + K) / δ := by rw [le_div_iff₀ hδ0]; linarith
      simp [indicator, this]
      linarith
    · have : ¬ (k : ℝ) ≤ (f x + K) / δ := by rw [le_div_iff₀ hδ0]; linarith
      simp [indicator, this]
      linarith [not_le.1 hk]
  refine ⟨σ, hmem, ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le hδ0.le fun x => ?_).trans_lt (half_lt_self hε)
  have hy : 0 ≤ (f x + K) / δ := div_nonneg (by linarith [neg_abs_le (f x), hK x]) hδ0.le
  rw [FunLike.coe_sub, Pi.sub_apply, linfOfFun_apply hK, hσ, Real.norm_eq_abs]
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one ((f x + K) / δ)
  have e : f x + K = δ * ((f x + K) / δ) := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- **Functions of bounded variation are uniform limits of step functions** (through the Jordan
decomposition `f = V_f − (V_f − f)` into monotone functions, `V_f` the variation from `0`). -/
theorem linfOfFun_mem_stepClosure_of_bv {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) {K : ℝ}
    (hK : ∀ x, |f x| ≤ K) : linfOfFun f ∈ stepClosure := by
  set p := variationOnFromTo f univ 0
  set V := (eVariationOn f univ).toReal
  have hpm : Monotone p := monotoneOn_univ.1
    (variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn (mem_univ 0))
  have hqm : Monotone (p - f) := monotoneOn_univ.1
    (variationOnFromTo.sub_self_monotoneOn hf.locallyBoundedVariationOn (mem_univ 0))
  have hpb : ∀ x, |p x| ≤ V := fun x => variationOnFromTo.abs_le_eVariationOn hf
  have hqb : ∀ x, |(p - f) x| ≤ V + K := fun x => by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hpb x) (hK x))
  have : linfOfFun f = linfOfFun p - linfOfFun (p - f) := by
    refine lp.ext (funext fun x => ?_)
    rw [FunLike.coe_sub, Pi.sub_apply, linfOfFun_apply hK, linfOfFun_apply hpb,
      linfOfFun_apply hqb, Pi.sub_apply]
    ring
  rw [this]
  exact stepClosure.sub_mem (linfOfFun_mem_stepClosure_of_monotone hpm hpb)
    (linfOfFun_mem_stepClosure_of_monotone hqm hqb)

theorem mem_stepClosure_of_bv {f : LInf ℝ} (hf : BoundedVariationOn (⇑f) univ) :
    f ∈ stepClosure := by
  rw [← linfOfFun_coe_LInf f]
  exact linfOfFun_mem_stepClosure_of_bv hf (abs_apply_le_norm f)

end StepClosureMembers

section RegulatedFunctions

/-- **Regulated functions** on `ℝ` with limits at `±∞`: one-sided limits everywhere and limits at
`−∞` and `+∞`. Cadlag functions with limits at `±∞` (the space `D[−∞, ∞]`, and `D[a, b]` extended
constantly outside `[a, b]`) are regulated. -/
structure IsRegulated (f : ℝ → ℝ) : Prop where
  left : ∀ x, ∃ a, Tendsto f (𝓝[<] x) (𝓝 a)
  right : ∀ x, ∃ a, Tendsto f (𝓝[>] x) (𝓝 a)
  atBot : ∃ a, Tendsto f atBot (𝓝 a)
  atTop : ∃ a, Tendsto f atTop (𝓝 a)

theorem indLInf_apply (E : Set ℝ) (x : ℝ) : indLInf E x = E.indicator 1 x := by
  rw [coe_indLInf]

/-- **Regulated functions are uniform limits of step functions** (the partition argument behind
the proof of Lemma 3.10.18, for a cadlag `α`): every bounded regulated function lies in
`stepClosure`. -/
theorem mem_stepClosure_of_isRegulated {f : LInf ℝ} (hf : IsRegulated (⇑f : ℝ → ℝ)) :
    f ∈ stepClosure := by
  change f ∈ closure (stepSpan : Set (LInf ℝ))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set e := ε / 2 with he
  have he0 : 0 < e := half_pos hε
  set P : ℝ → Prop := fun x => ∃ σ ∈ stepSpan, ∀ y ≤ x, |f y - σ y| ≤ e with hP
  have hgen : ∀ {E : Set ℝ}, IsStepSet E → indLInf E ∈ stepSpan := fun hE =>
    indLInf_mem_stepSpan hE
  have hIic : ∀ r, indLInf (Iic r) ∈ stepSpan := fun r => hgen (Or.inr (Or.inl ⟨r, rfl⟩))
  have hIio : ∀ r, indLInf (Iio r) ∈ stepSpan := fun r => hgen (Or.inr (Or.inr ⟨r, rfl⟩))
  have huniv : indLInf univ ∈ stepSpan := hgen (Or.inl rfl)
  -- the truncation `σ 1_{(−∞, x]}`
  have htrunc : ∀ σ x, σ ∈ stepSpan → σ * indLInf (Iic x) ∈ stepSpan := fun σ x hσ =>
    mul_mem_stepSpan hσ (hIic x)
  have htrunc_apply : ∀ (σ : LInf ℝ) x y, (σ * indLInf (Iic x)) y =
      if y ≤ x then σ y else 0 := fun σ x y => by
    rw [FunLike.coe_mul, Pi.mul_apply, indLInf_apply]
    by_cases h : y ≤ x <;> simp [h]
  have hdown : ∀ x y, y ≤ x → P x → P y := fun x y hyx ⟨σ, hσ, h⟩ =>
    ⟨σ, hσ, fun z hz => h z (hz.trans hyx)⟩
  -- start at `−∞`
  have hstart : ∃ N, P N := by
    obtain ⟨a, ha⟩ := hf.atBot
    obtain ⟨N, hN⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.1 ha) e he0)
    refine ⟨N, a • indLInf univ, stepSpan.smul_mem a huniv, fun y hy => ?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, indLInf_apply, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    have := hN y hy
    rw [Real.dist_eq] at this
    exact this.le
  -- extension to the right of `x`
  have hext : ∀ x, P x → ∃ δ > 0, ∀ z, z < x + δ → P z := by
    intro x ⟨σ, hσ, h⟩
    obtain ⟨b, hb⟩ := hf.right x
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 hb) e he0)
    refine ⟨δ, hδ, fun z hz => ?_⟩
    rcases le_or_gt z x with hzx | hzx
    · exact hdown x z hzx ⟨σ, hσ, h⟩
    refine ⟨σ * indLInf (Iic x) + b • (indLInf (Iic z) - indLInf (Iic x)),
      stepSpan.add_mem (htrunc σ x hσ)
        (stepSpan.smul_mem b (stepSpan.sub_mem (hIic z) (hIic x))), fun y hy => ?_⟩
    rw [FunLike.coe_add, Pi.add_apply, htrunc_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
      Pi.sub_apply, smul_eq_mul]
    simp only [indLInf_apply]
    by_cases hyx : y ≤ x
    · simp [hyx, hy, h y hyx]
    · have hyx' : x < y := lt_of_not_ge hyx
      have hmem : y ∈ Metric.ball x δ ∩ Ioi x := ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hyx')]; linarith, hyx'⟩
      have := hδb hmem
      simp only [Real.dist_eq] at this
      simp [hyx, hy]
      exact this.le
  -- closure from the left at `x`
  have hleft : ∀ x, (∀ y, y < x → P y) → P x := by
    intro x hx
    obtain ⟨c, hc⟩ := hf.left x
    obtain ⟨δ, hδ, hδc⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 hc) e he0)
    obtain ⟨σ, hσ, h⟩ := hx (x - δ / 2) (by linarith)
    refine ⟨σ * indLInf (Iic (x - δ / 2)) + c • (indLInf (Iio x) - indLInf (Iic (x - δ / 2))) +
      f x • (indLInf (Iic x) - indLInf (Iio x)),
      stepSpan.add_mem (stepSpan.add_mem (htrunc σ _ hσ)
        (stepSpan.smul_mem c (stepSpan.sub_mem (hIio x) (hIic _))))
        (stepSpan.smul_mem _ (stepSpan.sub_mem (hIic x) (hIio x))), fun y hy => ?_⟩
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, htrunc_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
      Pi.sub_apply, smul_eq_mul, smul_eq_mul]
    simp only [indLInf_apply]
    by_cases h1 : y ≤ x - δ / 2
    · have h2 : y < x := by linarith
      simp [h1, h2, h2.le, h y h1]
    · rcases hy.lt_or_eq with h2 | rfl
      · have hmem : y ∈ Metric.ball x δ ∩ Iio x := ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 h2)]; linarith, h2⟩
        have := hδc hmem
        simp only [Real.dist_eq] at this
        simp [h1, h2, h2.le]
        exact this.le
      · simp [h1, he0.le]
  -- every `x` is reached
  have hall : ∀ x, P x := by
    by_contra hcon
    simp only [not_forall] at hcon
    obtain ⟨x₁, hx₁⟩ := hcon
    obtain ⟨N, hN⟩ := hstart
    set S := {x | P x}
    have hSne : S.Nonempty := ⟨N, hN⟩
    have hSbdd : BddAbove S := ⟨x₁, fun y hy => by
      by_contra hlt
      exact hx₁ (hdown y x₁ (not_le.1 hlt).le hy)⟩
    have hPs : P (sSup S) := hleft _ fun y hy => by
      obtain ⟨y', hy', hyy'⟩ := exists_lt_of_lt_csSup hSne hy
      exact hdown y' y hyy'.le hy'
    obtain ⟨δ, hδ, hδP⟩ := hext _ hPs
    have : sSup S + δ / 2 ∈ S := hδP _ (by linarith)
    have := le_csSup hSbdd this
    linarith
  -- finish at `+∞`
  obtain ⟨d, hd⟩ := hf.atTop
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd) e he0)
  obtain ⟨σ, hσ, h⟩ := hall N'
  refine ⟨σ * indLInf (Iic N') + d • (indLInf univ - indLInf (Iic N')),
    stepSpan.add_mem (htrunc σ N' hσ) (stepSpan.smul_mem d (stepSpan.sub_mem huniv (hIic N'))),
    ?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le he0.le fun y => ?_).trans_lt (half_lt_self hε)
  rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, htrunc_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul]
  simp only [indLInf_apply]
  by_cases hy : y ≤ N'
  · simp [hy, h y hy]
  · have := hN' y (not_le.1 hy).le
    rw [Real.dist_eq] at this
    simp [hy]
    exact this.le

/-- The one-sided limits of a measurable function with one-sided limits everywhere are Borel
measurable (limits of `x ↦ f(x ∓ 1/(n + 1))`). -/
theorem measurable_leftLim_of_left {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, ∃ a, Tendsto f (𝓝[<] x) (𝓝 a)) : Measurable (leftLim f) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x => f (x - 1 / ((n : ℝ) + 1)))
    (fun n => hm.comp (measurable_id.sub_const _)) (tendsto_pi_nhds.2 fun x => ?_)
  obtain ⟨a, ha⟩ := hf x
  rw [leftLim_eq_of_tendsto ha]
  refine ha.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  · exact Eventually.of_forall fun n => by
      simp only [mem_Iio, sub_lt_self_iff]; positivity

theorem measurable_rightLim_of_right {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, ∃ a, Tendsto f (𝓝[>] x) (𝓝 a)) : Measurable (rightLim f) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x => f (x + 1 / ((n : ℝ) + 1)))
    (fun n => hm.comp (measurable_id.add_const _)) (tendsto_pi_nhds.2 fun x => ?_)
  obtain ⟨a, ha⟩ := hf x
  rw [rightLim_eq_of_tendsto ha]
  refine ha.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  · exact Eventually.of_forall fun n => by
      simp only [mem_Ioi, lt_add_iff_pos_right]; positivity

end RegulatedFunctions

section Regulated

/-- The filter at the right end of `cutSet τ`: `atTop` for `τ = ⊤` and `𝓝[>] t` for `τ = t`. -/
noncomputable def endFilter (τ : WithTop ℝ) : Filter ℝ :=
  WithTop.recTopCoe atTop (fun t => 𝓝[>] t) τ

@[simp] theorem endFilter_top : endFilter ⊤ = atTop := rfl

@[simp] theorem endFilter_coe (t : ℝ) : endFilter t = 𝓝[>] t := rfl

instance endFilter_neBot (τ : WithTop ℝ) : (endFilter τ).NeBot := by
  induction τ using WithTop.recTopCoe with
  | top => rw [endFilter_top]; infer_instance
  | coe t => rw [endFilter_coe]; infer_instance

/-- The value of `f` at the right end of `cutSet τ`: `f(∞) = lim_{x → ∞} f(x)` for `τ = ⊤` and the
right limit `f(t+)` for `τ = t`. -/
noncomputable def endVal (f : ℝ → ℝ) (τ : WithTop ℝ) : ℝ :=
  limUnder (endFilter τ) f

theorem IsRegulated.endLim {f : ℝ → ℝ} (hf : IsRegulated f) (τ : WithTop ℝ) :
    ∃ a, Tendsto f (endFilter τ) (𝓝 a) := by
  induction τ using WithTop.recTopCoe with
  | top => exact hf.atTop
  | coe t => exact hf.right t

/-- The one-sided limit `x ↦ f(x+)` (`lc = true`) or `x ↦ f(x−)` (`lc = false`). -/
noncomputable def sideLim (lc : Bool) (f : ℝ → ℝ) : ℝ → ℝ :=
  bif lc then rightLim f else leftLim f

@[simp] theorem sideLim_true (f : ℝ → ℝ) : sideLim true f = rightLim f := rfl

@[simp] theorem sideLim_false (f : ℝ → ℝ) : sideLim false f = leftLim f := rfl

theorem leftLim_add_of_exists {f g : ℝ → ℝ} {x : ℝ} (hf : ∃ a, Tendsto f (𝓝[<] x) (𝓝 a))
    (hg : ∃ a, Tendsto g (𝓝[<] x) (𝓝 a)) : leftLim (f + g) x = leftLim f x + leftLim g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have h : Tendsto (f + g) (𝓝[<] x) (𝓝 (a + b)) := ha.add hb
  rw [leftLim_eq_of_tendsto h, leftLim_eq_of_tendsto ha, leftLim_eq_of_tendsto hb]

theorem rightLim_add_of_exists {f g : ℝ → ℝ} {x : ℝ} (hf : ∃ a, Tendsto f (𝓝[>] x) (𝓝 a))
    (hg : ∃ a, Tendsto g (𝓝[>] x) (𝓝 a)) : rightLim (f + g) x = rightLim f x + rightLim g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have h : Tendsto (f + g) (𝓝[>] x) (𝓝 (a + b)) := ha.add hb
  rw [rightLim_eq_of_tendsto h, rightLim_eq_of_tendsto ha, rightLim_eq_of_tendsto hb]

theorem leftLim_smul_of_exists {f : ℝ → ℝ} {x : ℝ} (c : ℝ)
    (hf : ∃ a, Tendsto f (𝓝[<] x) (𝓝 a)) : leftLim (c • f) x = c * leftLim f x := by
  obtain ⟨a, ha⟩ := hf
  have h : Tendsto (c • f) (𝓝[<] x) (𝓝 (c * a)) := ha.const_smul c
  rw [leftLim_eq_of_tendsto h, leftLim_eq_of_tendsto ha]

theorem rightLim_smul_of_exists {f : ℝ → ℝ} {x : ℝ} (c : ℝ)
    (hf : ∃ a, Tendsto f (𝓝[>] x) (𝓝 a)) : rightLim (c • f) x = c * rightLim f x := by
  obtain ⟨a, ha⟩ := hf
  have h : Tendsto (c • f) (𝓝[>] x) (𝓝 (c * a)) := ha.const_smul c
  rw [rightLim_eq_of_tendsto h, rightLim_eq_of_tendsto ha]

theorem limUnder_add_of_exists {l : Filter ℝ} [l.NeBot] {f g : ℝ → ℝ}
    (hf : ∃ a, Tendsto f l (𝓝 a)) (hg : ∃ a, Tendsto g l (𝓝 a)) :
    limUnder l (f + g) = limUnder l f + limUnder l g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have h : Tendsto (f + g) l (𝓝 (a + b)) := ha.add hb
  rw [h.limUnder_eq, ha.limUnder_eq, hb.limUnder_eq]

theorem limUnder_smul_of_exists {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ} (c : ℝ)
    (hf : ∃ a, Tendsto f l (𝓝 a)) : limUnder l (c • f) = c * limUnder l f := by
  obtain ⟨a, ha⟩ := hf
  have h : Tendsto (c • f) l (𝓝 (c * a)) := ha.const_smul c
  rw [h.limUnder_eq, ha.limUnder_eq]

theorem IsRegulated.add {f g : ℝ → ℝ} (hf : IsRegulated f) (hg : IsRegulated g) :
    IsRegulated (f + g) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hf.left x
    obtain ⟨b, hb⟩ := hg.left x
    exact ⟨a + b, ha.add hb⟩
  · obtain ⟨a, ha⟩ := hf.right x
    obtain ⟨b, hb⟩ := hg.right x
    exact ⟨a + b, ha.add hb⟩
  · obtain ⟨a, ha⟩ := hf.atBot
    obtain ⟨b, hb⟩ := hg.atBot
    exact ⟨a + b, ha.add hb⟩
  · obtain ⟨a, ha⟩ := hf.atTop
    obtain ⟨b, hb⟩ := hg.atTop
    exact ⟨a + b, ha.add hb⟩

theorem IsRegulated.smul {f : ℝ → ℝ} (hf : IsRegulated f) (c : ℝ) : IsRegulated (c • f) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hf.left x
    exact ⟨c * a, ha.const_mul c⟩
  · obtain ⟨a, ha⟩ := hf.right x
    exact ⟨c * a, ha.const_mul c⟩
  · obtain ⟨a, ha⟩ := hf.atBot
    exact ⟨c * a, ha.const_mul c⟩
  · obtain ⟨a, ha⟩ := hf.atTop
    exact ⟨c * a, ha.const_mul c⟩

theorem IsRegulated.sideLim_add {f g : ℝ → ℝ} (hf : IsRegulated f) (hg : IsRegulated g)
    (lc : Bool) : sideLim lc (f + g) = sideLim lc f + sideLim lc g := by
  cases lc
  · exact funext fun x => leftLim_add_of_exists (hf.left x) (hg.left x)
  · exact funext fun x => rightLim_add_of_exists (hf.right x) (hg.right x)

theorem IsRegulated.sideLim_smul {f : ℝ → ℝ} (hf : IsRegulated f) (c : ℝ) (lc : Bool) :
    sideLim lc (c • f) = c • sideLim lc f := by
  cases lc
  · exact funext fun x => leftLim_smul_of_exists c (hf.left x)
  · exact funext fun x => rightLim_smul_of_exists c (hf.right x)

/-- Functions of bounded variation are regulated. -/
theorem BoundedVariationOn.isRegulated {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    IsRegulated f :=
  ⟨fun x => ⟨_, hf.tendsto_leftLim x⟩, fun x => ⟨_, hf.tendsto_rightLim x⟩,
    ⟨_, hf.tendsto_atBot_limUnder⟩, ⟨_, hf.tendsto_atTop_limUnder⟩⟩

/-- **The bounded regulated functions** (one-sided limits everywhere, limits at `±∞`), as a
submodule of `ℓ^∞(ℝ)`; the tangent set of the integrator in Lemma 3.10.18. It equals
`stepClosure` (`stepClosure_eq_regLInf`), contains the functions of bounded variation
(`BoundedVariationOn.isRegulated`), the cadlag functions with limits at `±∞`, and the continuous
functions with limits at `±∞` (`isRegulated_of_continuous`). -/
def regLInf : Submodule ℝ (LInf ℝ) where
  carrier := {f | IsRegulated (⇑f : ℝ → ℝ)}
  add_mem' := by
    intro f g hf hg
    simp only [mem_ofPred_eq, FunLike.coe_add] at hf hg ⊢
    exact hf.add hg
  zero_mem' := by
    simp only [mem_ofPred_eq, FunLike.coe_zero]
    exact BoundedVariationOn.isRegulated (boundedVariationOn_const 0)
  smul_mem' := by
    intro c f hf
    simp only [mem_ofPred_eq, FunLike.coe_smul] at hf ⊢
    exact hf.smul c

theorem mem_regLInf {f : LInf ℝ} : f ∈ regLInf ↔ IsRegulated (⇑f : ℝ → ℝ) := Iff.rfl

/-- The one-sided-limit functions of an element of `regLInf` are Borel measurable. -/
theorem measurable_sideLim_of_mem_regLInf {f : LInf ℝ} (hf : f ∈ regLInf) (lc : Bool) :
    Measurable (sideLim lc ⇑f) := by
  have hr : IsRegulated (⇑f : ℝ → ℝ) := hf
  have hm := measurable_of_mem_stepClosure (mem_stepClosure_of_isRegulated hr)
  cases lc
  · exact measurable_leftLim_of_left hm hr.left
  · exact measurable_rightLim_of_right hm hr.right

/-- Continuous functions with limits at `±∞` are regulated. -/
theorem isRegulated_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hbot : ∃ a, Tendsto f atBot (𝓝 a)) (htop : ∃ a, Tendsto f atTop (𝓝 a)) : IsRegulated f :=
  ⟨fun x => ⟨f x, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
    fun x => ⟨f x, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩, hbot, htop⟩

/-- **Limits pass to uniform limits**: if `u_n → f` in `ℓ^∞(ℝ)` and each `u_n` has a limit along
a nontrivial filter `l`, so does `f`. -/
theorem exists_tendsto_of_tendsto_linf {l : Filter ℝ} [l.NeBot] {u : ℕ → LInf ℝ} {f : LInf ℝ}
    (hu : Tendsto u atTop (𝓝 f)) (hl : ∀ n, ∃ a, Tendsto (⇑(u n)) l (𝓝 a)) :
    ∃ a, Tendsto (⇑f) l (𝓝 a) := by
  choose a ha using hl
  have hcau : CauchySeq a := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    refine (abs_sub_le_norm_of_tendsto (ha m) (ha n)).trans_lt ?_
    rw [← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨b, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hb (ε / 3) (by positivity)
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  filter_upwards [Metric.tendsto_nhds.1 (ha (max N₁ N₂)) (ε / 3) (by positivity)] with x hx
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq] at hx h2 ⊢
  have h3 := abs_apply_sub_le (u (max N₁ N₂)) f x
  have t1 := abs_sub_le (f x) (u (max N₁ N₂) x) b
  have t2 := abs_sub_le (u (max N₁ N₂) x) (a (max N₁ N₂)) b
  have t0 := abs_sub_comm (f x) (u (max N₁ N₂) x)
  linarith

theorem isClosed_regLInf : IsClosed (regLInf : Set (LInf ℝ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  have hr : ∀ n, IsRegulated (⇑(u n) : ℝ → ℝ) := fun n => hu n
  exact ⟨fun x => exists_tendsto_of_tendsto_linf hlim fun n => (hr n).left x,
    fun x => exists_tendsto_of_tendsto_linf hlim fun n => (hr n).right x,
    exists_tendsto_of_tendsto_linf hlim fun n => (hr n).atBot,
    exists_tendsto_of_tendsto_linf hlim fun n => (hr n).atTop⟩

theorem boundedVariationOn_indLInf {E : Set ℝ} (hE : IsStepSet E) :
    BoundedVariationOn (⇑(indLInf E)) univ := by
  have hb : ∀ x, |E.indicator (1 : ℝ → ℝ) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ E <;> simp [hx]
  rw [coe_indLInf]
  rcases hE with rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [indicator_univ]; exact boundedVariationOn_const 1
  · refine boundedVariationOn_of_antitone (fun a b hab => ?_) hb
    simp only [indicator_apply, mem_Iic, Pi.one_apply]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num
  · refine boundedVariationOn_of_antitone (fun a b hab => ?_) hb
    simp only [indicator_apply, mem_Iio, Pi.one_apply]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

theorem stepSpan_le_regLInf : stepSpan ≤ regLInf := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨E, hE, rfl⟩
  exact BoundedVariationOn.isRegulated (boundedVariationOn_indLInf hE)

/-- **The uniform closure of the step functions is the space of bounded regulated functions.**
Hence the tangent set `stieltjesTangent` of Lemma 3.10.18 is regulated × regulated. -/
theorem stepClosure_eq_regLInf : stepClosure = regLInf :=
  le_antisymm (Submodule.topologicalClosure_minimal _ stepSpan_le_regLInf isClosed_regLInf)
    fun _ hf => mem_stepClosure_of_isRegulated hf

theorem abs_le_of_tendsto_of_abs_le {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ} {a c : ℝ}
    (ha : Tendsto f l (𝓝 a)) (hc : ∀ x, |f x| ≤ c) : |a| ≤ c :=
  le_of_tendsto ha.abs (Eventually.of_forall hc)

theorem abs_limUnder_le {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ} {c : ℝ}
    (hf : ∃ a, Tendsto f l (𝓝 a)) (hc : ∀ x, |f x| ≤ c) : |limUnder l f| ≤ c := by
  obtain ⟨a, ha⟩ := hf
  rw [ha.limUnder_eq]
  exact abs_le_of_tendsto_of_abs_le ha hc

theorem IsRegulated.abs_sideLim_le {f : ℝ → ℝ} (hf : IsRegulated f) {c : ℝ}
    (hc : ∀ x, |f x| ≤ c) (lc : Bool) (x : ℝ) : |sideLim lc f x| ≤ c := by
  cases lc
  · obtain ⟨a, ha⟩ := hf.left x
    rw [sideLim_false, leftLim_eq_of_tendsto ha]
    exact abs_le_of_tendsto_of_abs_le ha hc
  · obtain ⟨a, ha⟩ := hf.right x
    rw [sideLim_true, rightLim_eq_of_tendsto ha]
    exact abs_le_of_tendsto_of_abs_le ha hc

end Regulated

section IntegrationByParts

/-- The derivative of `B ↦ ∫_{cutSet τ} A dB` in the direction `β`, defined through **integration
by parts** (the book's convention for `∫ A dβ` when `β` is not of bounded variation):
`A(τ) β(τ) − A(−∞) β(−∞) − ∫_{cutSet τ} β(x∓) dA(x)`, with `A(τ)`, `β(τ)` the values at the right
end of the range (`endVal`), and `β(x−)` for a right-continuous integrand `A` (`lc = false`),
`β(x+)` for a left-continuous one (`lc = true`). -/
noncomputable def ibpDeriv (lc : Bool) (A : ℝ → ℝ) (τ : WithTop ℝ) (β : ℝ → ℝ) : ℝ :=
  endVal A τ * endVal β τ - limUnder atBot A * limUnder atBot β -
    stieltjesInt (cutSet τ) (sideLim lc β) A

theorem lsmul_flip_real :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  ext; simp

/-- **Integration by parts** (Mathlib's `setIntegral_rightLim_vectorMeasure_eq_sub` and
`setIntegral_leftLim_vectorMeasure_eq_sub`): for `A` and `D` of bounded variation with `A`
right-continuous (`lc = false`) or left-continuous (`lc = true`),
`∫_{cutSet τ} A dD = ibpDeriv lc A τ D`. -/
theorem stieltjesInt_eq_ibpDeriv {lc : Bool} {A D : ℝ → ℝ} (hA : BoundedVariationOn A univ)
    (hAc : ∀ x, sideLim (!lc) A x = A x) (hD : BoundedVariationOn D univ) (τ : WithTop ℝ) :
    stieltjesInt (cutSet τ) A D = ibpDeriv lc A τ D := by
  have hbound : (hA.bilinear_comp hD (ContinuousLinearMap.lsmul ℝ ℝ)).vectorMeasure (cutSet τ) =
      endVal A τ * endVal D τ - limUnder atBot A * limUnder atBot D := by
    have hbot : limUnder atBot (fun x => (ContinuousLinearMap.lsmul ℝ ℝ (A x)) (D x)) =
        limUnder atBot A * limUnder atBot D := by
      have := hA.tendsto_atBot_limUnder.mul hD.tendsto_atBot_limUnder
      simpa using this.limUnder_eq
    induction τ using WithTop.recTopCoe with
    | top =>
      rw [cutSet_top, BoundedVariationOn.vectorMeasure_univ, hbot]
      have := hA.tendsto_atTop_limUnder.mul hD.tendsto_atTop_limUnder
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at this ⊢
      rw [this.limUnder_eq]
      rfl
    | coe t =>
      rw [cutSet_coe, BoundedVariationOn.vectorMeasure_Iic, hbot]
      have := (hA.tendsto_rightLim t).mul (hD.tendsto_rightLim t)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [rightLim_eq_of_tendsto this, endVal, endVal, endFilter_coe,
        (hA.tendsto_rightLim t).limUnder_eq, (hD.tendsto_rightLim t).limUnder_eq]
  rw [stieltjesInt_of_bv hD, ibpDeriv, stieltjesInt_of_bv hA, ← hbound]
  cases lc
  · have h1 : (∫ᵛ x in cutSet τ, A x ∂• hD.vectorMeasure) =
        ∫ᵛ x in cutSet τ, rightLim A x ∂• hD.vectorMeasure := by
      simp only [Bool.not_false, sideLim_true] at hAc
      simp_rw [hAc]
    rw [h1, hA.setIntegral_rightLim_vectorMeasure_eq_sub hD, lsmul_flip_real, sideLim_false]
  · have h1 : (∫ᵛ x in cutSet τ, A x ∂• hD.vectorMeasure) =
        ∫ᵛ x in cutSet τ, leftLim A x ∂• hD.vectorMeasure := by
      simp only [Bool.not_true, sideLim_false] at hAc
      simp_rw [hAc]
    rw [h1, hA.setIntegral_leftLim_vectorMeasure_eq_sub hD, lsmul_flip_real, sideLim_true]

variable {A : LInf ℝ} {lc : Bool}

/-- **Continuity of the integration-by-parts derivative**: for `A` of bounded variation and
`β ∈ regLInf`, `|ibpDeriv lc A τ β| ≤ (2 ‖A‖ + ∫|dA|) ‖β‖`. -/
theorem abs_ibpDeriv_le (hA : BoundedVariationOn (⇑A) univ) {β : LInf ℝ} (hβ : β ∈ regLInf)
    (τ : WithTop ℝ) :
    |ibpDeriv lc A τ β| ≤ (2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal) * ‖β‖ := by
  have hAr := BoundedVariationOn.isRegulated hA
  have hβr : IsRegulated (⇑β : ℝ → ℝ) := hβ
  have e1 := abs_limUnder_le (hAr.endLim τ) (abs_apply_le_norm A)
  have e2 := abs_limUnder_le (hβr.endLim τ) (abs_apply_le_norm β)
  have e3 := abs_limUnder_le hAr.atBot (abs_apply_le_norm A)
  have e4 := abs_limUnder_le hβr.atBot (abs_apply_le_norm β)
  have e5 := abs_stieltjesInt_le (cutSet τ) (D := ⇑A)
    (hβr.abs_sideLim_le (abs_apply_le_norm β) lc)
  have hβ0 := norm_nonneg β
  have hA0 := norm_nonneg A
  have p1 : |endVal A τ * endVal β τ| ≤ ‖A‖ * ‖β‖ := by
    rw [abs_mul]; exact mul_le_mul e1 e2 (abs_nonneg _) hA0
  have p2 : |limUnder atBot (⇑A) * limUnder atBot (⇑β)| ≤ ‖A‖ * ‖β‖ := by
    rw [abs_mul]; exact mul_le_mul e3 e4 (abs_nonneg _) hA0
  unfold ibpDeriv
  calc |endVal A τ * endVal β τ - limUnder atBot (⇑A) * limUnder atBot (⇑β) -
        stieltjesInt (cutSet τ) (sideLim lc ⇑β) A|
      ≤ |endVal A τ * endVal β τ| + |limUnder atBot (⇑A) * limUnder atBot (⇑β)| +
        |stieltjesInt (cutSet τ) (sideLim lc ⇑β) A| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by nlinarith

/-- Additivity of the integration-by-parts derivative on `regLInf`. -/
theorem ibpDeriv_add {β γ : LInf ℝ} (hβ : β ∈ regLInf) (hγ : γ ∈ regLInf) (τ : WithTop ℝ) :
    ibpDeriv lc A τ (⇑(β + γ)) = ibpDeriv lc A τ β + ibpDeriv lc A τ γ := by
  have hβr : IsRegulated (⇑β : ℝ → ℝ) := hβ
  have hγr : IsRegulated (⇑γ : ℝ → ℝ) := hγ
  simp only [ibpDeriv, endVal, FunLike.coe_add]
  rw [limUnder_add_of_exists (hβr.endLim τ) (hγr.endLim τ),
    limUnder_add_of_exists hβr.atBot hγr.atBot, hβr.sideLim_add hγr,
    stieltjesInt_add (measurableSet_cutSet τ) (measurable_sideLim_of_mem_regLInf hβ lc)
      (measurable_sideLim_of_mem_regLInf hγ lc) (hβr.abs_sideLim_le (abs_apply_le_norm β) lc)
      (hγr.abs_sideLim_le (abs_apply_le_norm γ) lc)]
  ring

/-- Homogeneity of the integration-by-parts derivative on `regLInf`. -/
theorem ibpDeriv_smul {β : LInf ℝ} (hβ : β ∈ regLInf) (c : ℝ) (τ : WithTop ℝ) :
    ibpDeriv lc A τ (⇑(c • β)) = c * ibpDeriv lc A τ β := by
  have hβr : IsRegulated (⇑β : ℝ → ℝ) := hβ
  simp only [ibpDeriv, endVal, FunLike.coe_smul]
  rw [limUnder_smul_of_exists c (hβr.endLim τ), limUnder_smul_of_exists c hβr.atBot,
    hβr.sideLim_smul, stieltjesInt_smul]
  ring

theorem ibpDeriv_sub {β γ : LInf ℝ} (hβ : β ∈ regLInf) (hγ : γ ∈ regLInf) (τ : WithTop ℝ) :
    ibpDeriv lc A τ (⇑(β - γ)) = ibpDeriv lc A τ β - ibpDeriv lc A τ γ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ γ, ibpDeriv_add hβ (regLInf.smul_mem _ hγ),
    ibpDeriv_smul hγ]
  ring

end IntegrationByParts

section Lemma31018

/-- The **Wilcoxon-type map** `φ(A, B) = ∫ A dB` (integral over `ℝ`) on `ℓ^∞(ℝ) × ℓ^∞(ℝ)`. -/
noncomputable def stieltjesMap (p : LInf ℝ × LInf ℝ) : ℝ :=
  stieltjesInt univ p.1 p.2

/-- The **process map** `ψ(A, B)(t) = ∫_{(−∞, t]} A dB` on `ℓ^∞(ℝ) × ℓ^∞(ℝ)` (`linfOfFun`; it is
bounded on the domain `stieltjesDom M`). -/
noncomputable def stieltjesProcMap (p : LInf ℝ × LInf ℝ) : LInf ℝ :=
  linfOfFun fun t => stieltjesInt (Iic t) p.1 p.2

/-- The domain of Lemma 3.10.18: Borel measurable integrands and integrators of total variation
at most `M` (the book's `D[a, b] × BV_M[a, b]`, see the module docstring). -/
def stieltjesDom (M : ℝ) : Set (LInf ℝ × LInf ℝ) :=
  {p | Measurable (⇑p.1 : ℝ → ℝ) ∧ eVariationOn (⇑p.2) univ ≤ ENNReal.ofReal M}

/-- The derivative of Lemma 3.10.18 at `(A, B)` over the range `cutSet τ`:
`(α, β) ↦ ∫ A dβ + ∫ α dB`, the first integral by parts (`ibpDeriv`). -/
noncomputable def stieltjesDerivAt (lc : Bool) (A B : ℝ → ℝ) (τ : WithTop ℝ)
    (h : LInf ℝ × LInf ℝ) : ℝ :=
  ibpDeriv lc A τ h.2 + stieltjesInt (cutSet τ) h.1 B

/-- The tangent set of Lemma 3.10.18: integrands in the uniform closure of the step functions,
integrators in `regLInf`. -/
noncomputable def stieltjesTangent : Set (LInf ℝ × LInf ℝ) :=
  (stepClosure : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))

variable {A B : LInf ℝ} {lc : Bool}

theorem stieltjesDerivAt_add {p q : LInf ℝ × LInf ℝ} (hp : p ∈ stieltjesTangent)
    (hq : q ∈ stieltjesTangent) (τ : WithTop ℝ) :
    stieltjesDerivAt lc A B τ (p + q) =
      stieltjesDerivAt lc A B τ p + stieltjesDerivAt lc A B τ q := by
  simp only [stieltjesDerivAt, Prod.fst_add, Prod.snd_add]
  rw [ibpDeriv_add hp.2 hq.2, FunLike.coe_add,
    stieltjesInt_add (measurableSet_cutSet τ) (measurable_of_mem_stepClosure hp.1)
      (measurable_of_mem_stepClosure hq.1) (abs_apply_le_norm p.1) (abs_apply_le_norm q.1)]
  ring

theorem stieltjesDerivAt_smul {p : LInf ℝ × LInf ℝ} (hp : p ∈ stieltjesTangent) (c : ℝ)
    (τ : WithTop ℝ) : stieltjesDerivAt lc A B τ (c • p) = c * stieltjesDerivAt lc A B τ p := by
  simp only [stieltjesDerivAt, Prod.smul_fst, Prod.smul_snd]
  rw [ibpDeriv_smul hp.2, FunLike.coe_smul, stieltjesInt_smul]
  ring

theorem stieltjesDerivAt_sub {p q : LInf ℝ × LInf ℝ} (hp : p ∈ stieltjesTangent)
    (hq : q ∈ stieltjesTangent) (τ : WithTop ℝ) :
    stieltjesDerivAt lc A B τ (p - q) =
      stieltjesDerivAt lc A B τ p - stieltjesDerivAt lc A B τ q := by
  simp only [stieltjesDerivAt, Prod.fst_sub, Prod.snd_sub]
  rw [ibpDeriv_sub hp.2 hq.2, FunLike.coe_sub,
    stieltjesInt_sub (measurableSet_cutSet τ) (measurable_of_mem_stepClosure hp.1)
      (measurable_of_mem_stepClosure hq.1) (abs_apply_le_norm p.1) (abs_apply_le_norm q.1)]
  ring

theorem sub_mem_stieltjesTangent {p q : LInf ℝ × LInf ℝ} (hp : p ∈ stieltjesTangent)
    (hq : q ∈ stieltjesTangent) : p - q ∈ stieltjesTangent :=
  ⟨stepClosure.sub_mem hp.1 hq.1, regLInf.sub_mem hp.2 hq.2⟩

/-- The constant of continuity of the derivative of Lemma 3.10.18. -/
theorem abs_stieltjesDerivAt_le (hA : BoundedVariationOn (⇑A) univ) {p : LInf ℝ × LInf ℝ}
    (hp : p ∈ stieltjesTangent) (τ : WithTop ℝ) :
    |stieltjesDerivAt lc A B τ p| ≤
      (2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal + (eVariationOn (⇑B) univ).toReal) * ‖p‖ := by
  have h1 := abs_ibpDeriv_le (lc := lc) hA hp.2 τ
  have h2 := abs_stieltjesInt_le (cutSet τ) (D := ⇑B) (abs_apply_le_norm p.1)
  have n1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have n2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have c1 : 0 ≤ 2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal := by positivity
  have c2 : 0 ≤ (eVariationOn (⇑B) univ).toReal := ENNReal.toReal_nonneg
  unfold stieltjesDerivAt
  calc |ibpDeriv lc (⇑A) τ ⇑p.2 + stieltjesInt (cutSet τ) (⇑p.1) ⇑B|
      ≤ |ibpDeriv lc (⇑A) τ ⇑p.2| + |stieltjesInt (cutSet τ) (⇑p.1) ⇑B| := abs_add_le _ _
    _ ≤ (2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal) * ‖p‖ +
        ‖p.1‖ * (eVariationOn (⇑B) univ).toReal := by
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left n2 c1)
    _ ≤ _ := by nlinarith

/-- **The expansion in the proof of Lemma 3.10.18**: with `A_s = A + s α'` and `B_s = B + s β'`,
`s⁻¹ (∫ A_s dB_s − ∫ A dB) − (∫ A dβ + ∫ α dB)` equals
`∫ A d(β' − β) + ∫ (α' − α) dB_s + (∫ α dB_s − ∫ α dB)`. -/
theorem stieltjes_expansion (hA : BoundedVariationOn (⇑A) univ)
    (hAc : ∀ x, sideLim (!lc) (⇑A) x = A x) (hB : BoundedVariationOn (⇑B) univ) {s : ℝ} (hs : s ≠ 0)
    {α β α' β' : LInf ℝ} (hα : α ∈ stepClosure) (hβ : β ∈ regLInf)
    (hmeas : Measurable (⇑(A + s • α') : ℝ → ℝ)) (hBV : BoundedVariationOn (⇑(B + s • β')) univ)
    (τ : WithTop ℝ) :
    s⁻¹ * (stieltjesInt (cutSet τ) (⇑(A + s • α')) (⇑(B + s • β')) -
        stieltjesInt (cutSet τ) A B) - stieltjesDerivAt lc A B τ (α, β) =
      ibpDeriv lc A τ (⇑(β' - β)) + stieltjesInt (cutSet τ) (⇑(α' - α)) (⇑(B + s • β')) +
        (stieltjesInt (cutSet τ) α (⇑(B + s • β')) - stieltjesInt (cutSet τ) α B) := by
  have hmA : A ∈ (boundedMeasurableSubmodule ℝ) := BoundedVariationOn.measurable hA
  have hmAs : A + s • α' ∈ (boundedMeasurableSubmodule ℝ) := hmeas
  have hα'e : α' = s⁻¹ • ((A + s • α') - A) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hmα' : Measurable (⇑α' : ℝ → ℝ) := by
    have : α' ∈ (boundedMeasurableSubmodule ℝ) := by
      rw [hα'e]
      exact (boundedMeasurableSubmodule ℝ).smul_mem _
        ((boundedMeasurableSubmodule ℝ).sub_mem hmAs hmA)
    exact this
  have hrB : B ∈ regLInf := BoundedVariationOn.isRegulated hB
  have hrBs : B + s • β' ∈ regLInf := BoundedVariationOn.isRegulated hBV
  have hβ'e : β' = s⁻¹ • ((B + s • β') - B) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hrβ' : β' ∈ regLInf := by
    rw [hβ'e]; exact regLInf.smul_mem _ (regLInf.sub_mem hrBs hrB)
  have hmα := measurable_of_mem_stepClosure hα
  have hms : MeasurableSet (cutSet τ) := measurableSet_cutSet τ
  -- the integrand splits
  have e1 : stieltjesInt (cutSet τ) (⇑(A + s • α')) (⇑(B + s • β')) =
      stieltjesInt (cutSet τ) A (⇑(B + s • β')) +
        s * stieltjesInt (cutSet τ) α' (⇑(B + s • β')) := by
    rw [FunLike.coe_add, stieltjesInt_add hms (BoundedVariationOn.measurable hA)
      (show Measurable (⇑(s • α') : ℝ → ℝ) by rw [FunLike.coe_smul]; exact hmα'.const_smul s)
      (abs_apply_le_norm A) (abs_apply_le_norm (s • α')), FunLike.coe_smul, stieltjesInt_smul]
  -- integration by parts in the integrator
  have e2 : stieltjesInt (cutSet τ) A (⇑(B + s • β')) =
      stieltjesInt (cutSet τ) A B + s * ibpDeriv lc A τ β' := by
    rw [stieltjesInt_eq_ibpDeriv hA hAc hBV, stieltjesInt_eq_ibpDeriv hA hAc hB,
      ← ibpDeriv_smul hrβ', ← ibpDeriv_add hrB (regLInf.smul_mem _ hrβ')]
  rw [e1, e2, ibpDeriv_sub hrβ' hβ, FunLike.coe_sub,
    stieltjesInt_sub hms hmα' hmα (abs_apply_le_norm α') (abs_apply_le_norm α), stieltjesDerivAt]
  field_simp
  ring

/-- **The integrator inherits the variation bound**: if `(A, B) + t_n h_n ∈ stieltjesDom M` with
`t_n → 0` and `h_n` convergent, then `∫ |dB| ≤ M` (lower semicontinuity of the total variation
under pointwise convergence, `eVariationOn.lowerSemicontinuous_aux`). -/
theorem eVariationOn_le_of_tendsto {M : ℝ} {t : ℕ → ℝ} {h : ℕ → LInf ℝ × LInf ℝ}
    {h₀ : LInf ℝ × LInf ℝ} (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hdom : ∀ n, (A, B) + t n • h n ∈ stieltjesDom M) :
    eVariationOn (⇑B) univ ≤ ENNReal.ofReal M := by
  have hconv : Tendsto (fun n => B + t n • (h n).2) atTop (𝓝 B) := by
    have := (tendsto_const_nhds (x := B)).add
      (ht0.smul ((continuous_snd.tendsto h₀).comp hh))
    simpa using this
  by_contra hlt
  obtain ⟨n, hn⟩ := (eVariationOn.lowerSemicontinuous_aux (s := univ)
    (F := fun n => (⇑(B + t n • (h n).2) : ℝ → ℝ)) (p := atTop)
    (fun x _ => tendsto_apply_of_tendsto_linf hconv x) (not_le.1 hlt)).exists
  have hdn := hdom n
  simp only [stieltjesDom, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd] at hdn
  exact absurd hdn.2 (not_le.2 hn)

/-- **The uniform estimate of Lemma 3.10.18**: along `t_n → 0`, `t_n ≠ 0`, and
`h_n → h₀ ∈ stieltjesTangent` with `(A, B) + t_n h_n ∈ stieltjesDom M`, the difference quotients
of `(A, B) ↦ ∫_{cutSet τ} A dB` converge to the derivative uniformly in the range `τ`. -/
theorem stieltjes_eventually_le (hA : BoundedVariationOn (⇑A) univ)
    (hAc : ∀ x, sideLim (!lc) (⇑A) x = A x) {M : ℝ}
    {t : ℕ → ℝ} {h : ℕ → LInf ℝ × LInf ℝ} {h₀ : LInf ℝ × LInf ℝ} (h₀D : h₀ ∈ stieltjesTangent)
    (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hdom : ∀ n, (A, B) + t n • h n ∈ stieltjesDom M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ τ : WithTop ℝ,
      |(t n)⁻¹ * (stieltjesInt (cutSet τ) (⇑((A, B) + t n • h n).1) (⇑((A, B) + t n • h n).2) -
        stieltjesInt (cutSet τ) A B) - stieltjesDerivAt lc A B τ h₀| ≤ ε := by
  have hB : BoundedVariationOn (⇑B) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_of_tendsto ht0 hh hdom)
  obtain ⟨α, β⟩ := h₀
  obtain ⟨hα, hβ⟩ := h₀D
  set M' := max M 0 with hM'
  set vB := (eVariationOn (⇑B) univ).toReal with hvB
  set CA := 2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal with hCA
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  have hCA0 : 0 ≤ CA := by positivity
  set ε' := ε / (4 * (M' + vB + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'b : ε' * (M' + vB) ≤ ε / 4 := by
    rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨C, hC⟩ := exists_stieltjesInt_sub_le_of_mem_stepClosure hα hε'0
  have hh1 : Tendsto (fun n => ‖(h n).1 - α‖) atTop (𝓝 0) := by
    simpa using (((continuous_fst.tendsto _).comp hh).sub_const α).norm
  have hh2 : Tendsto (fun n => ‖(h n).2 - β‖) atTop (𝓝 0) := by
    simpa using (((continuous_snd.tendsto _).comp hh).sub_const β).norm
  have hh3 : Tendsto (fun n => |t n| * ‖(h n).2‖) atTop (𝓝 0) := by
    simpa using ht0.abs.mul ((continuous_snd.tendsto _).comp hh).norm
  have hg : Tendsto (fun n => CA * ‖(h n).2 - β‖ + M' * ‖(h n).1 - α‖ +
      |C| * (|t n| * ‖(h n).2‖)) atTop (𝓝 0) := by
    simpa using ((hh2.const_mul CA).add (hh1.const_mul M')).add (hh3.const_mul |C|)
  filter_upwards [hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with n hn τ
  have hdn := hdom n
  simp only [stieltjesDom, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd] at hdn ⊢
  have hBV : BoundedVariationOn (⇑(B + t n • (h n).2)) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdn.2
  have hvBn : (eVariationOn (⇑(B + t n • (h n).2)) univ).toReal ≤ M' :=
    ENNReal.toReal_le_of_le_ofReal hM'0 (hdn.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  rw [stieltjes_expansion hA hAc hB (ht n) hα hβ hdn.1 hBV τ]
  have hrBn : B + t n • (h n).2 ∈ regLInf := BoundedVariationOn.isRegulated hBV
  have hβ'e : (h n).2 = (t n)⁻¹ • ((B + t n • (h n).2) - B) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht n), one_smul]
  have hrβ' : (h n).2 ∈ regLInf := by
    rw [hβ'e]
    exact regLInf.smul_mem _ (regLInf.sub_mem hrBn (BoundedVariationOn.isRegulated hB))
  have b1 := abs_ibpDeriv_le (lc := lc) hA (regLInf.sub_mem hrβ' hβ) τ
  have b2 := abs_stieltjesInt_le (cutSet τ) (D := ⇑(B + t n • (h n).2))
    (abs_apply_le_norm ((h n).1 - α))
  have b3 := hC τ (B + t n • (h n).2) B hBV hB
  have hnB : ‖B + t n • (h n).2 - B‖ = |t n| * ‖(h n).2‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [hnB] at b3
  have q1 : ‖(h n).1 - α‖ * (eVariationOn (⇑(B + t n • (h n).2)) univ).toReal ≤
      M' * ‖(h n).1 - α‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvBn (norm_nonneg _)
  have q2 : ε' * ((eVariationOn (⇑(B + t n • (h n).2)) univ).toReal + vB) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) hε'0.le).trans hε'b
  have q3 : C * (|t n| * ‖(h n).2‖) ≤ |C| * (|t n| * ‖(h n).2‖) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  calc _ ≤ |ibpDeriv lc (⇑A) τ ⇑((h n).2 - β)| +
        |stieltjesInt (cutSet τ) (⇑((h n).1 - α)) ⇑(B + t n • (h n).2)| +
        |stieltjesInt (cutSet τ) ⇑α ⇑(B + t n • (h n).2) - stieltjesInt (cutSet τ) ⇑α ⇑B| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ ε := by nlinarith

/-- **Lemma 3.10.18 for `φ`** (van der Vaart and Wellner (2023), p. 528): for `A` of bounded
variation, right-continuous (`lc = false`, the book's case) or left-continuous (`lc = true`), and
`B` of bounded variation, the map `φ(A, B) = ∫ A dB` on the domain
`stieltjesDom M` (measurable integrands, integrators of total variation `≤ M`) is Hadamard
differentiable at `(A, B)` tangentially to `stieltjesTangent`, with derivative
`(α, β) ↦ ∫ A dβ + ∫ α dB` (the first integral by parts, `ibpDeriv`). -/
theorem hadamardDiff_stieltjesMap (hA : BoundedVariationOn (⇑A) univ)
    (hAc : ∀ x, sideLim (!lc) (⇑A) x = A x) (M : ℝ) :
    HadamardDiff stieltjesMap (stieltjesDom M) (A, B) stieltjesTangent
      (stieltjesDerivAt lc A B ⊤) where
  continuousOn := by
    refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
    set K := 2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal + (eVariationOn (⇑B) univ).toReal
    have hK : 0 ≤ K := by positivity
    refine ⟨ε / (K + 1), by positivity, fun q hq hqp => ?_⟩
    rw [Real.dist_eq, ← stieltjesDerivAt_sub hq hp]
    refine (abs_stieltjesDerivAt_le hA (sub_mem_stieltjesTangent hq hp) ⊤).trans_lt ?_
    rw [← dist_eq_norm]
    calc K * dist q p ≤ K * (ε / (K + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  isLinearOn := ⟨fun p hp q hq => stieltjesDerivAt_add hp hq ⊤,
    fun c p hp => by rw [stieltjesDerivAt_smul hp c ⊤, smul_eq_mul]⟩
  tendsto := by
    intro t h h₀ h₀D ht ht0 hh hdom
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (stieltjes_eventually_le hA hAc h₀D ht ht0 hh hdom (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn ⊤
    rw [cutSet_top] at this
    rw [Real.dist_eq, smul_eq_mul]
    exact this.trans_lt (half_lt_self hε)

/-- **Lemma 3.10.18 for `ψ`** (van der Vaart and Wellner (2023), p. 528): under the hypotheses of
`hadamardDiff_stieltjesMap`, the process map `ψ(A, B)(t) = ∫_{(−∞, t]} A dB` into `ℓ^∞(ℝ)` is
Hadamard differentiable at `(A, B)` tangentially to `stieltjesTangent`, with derivative
`(α, β) ↦ (t ↦ ∫_{(−∞, t]} A dβ + ∫_{(−∞, t]} α dB)`. -/
theorem hadamardDiff_stieltjesProcMap (hA : BoundedVariationOn (⇑A) univ)
    (hAc : ∀ x, sideLim (!lc) (⇑A) x = A x) (M : ℝ) :
    HadamardDiff stieltjesProcMap (stieltjesDom M) (A, B) stieltjesTangent
      (fun p => linfOfFun fun t : ℝ => stieltjesDerivAt lc A B t p) := by
  set K := 2 * ‖A‖ + (eVariationOn (⇑A) univ).toReal + (eVariationOn (⇑B) univ).toReal
  have hK : 0 ≤ K := by positivity
  have happ : ∀ p ∈ stieltjesTangent, ∀ t : ℝ,
      (linfOfFun fun t : ℝ => stieltjesDerivAt lc A B t p) t = stieltjesDerivAt lc A B t p :=
    fun p hp t => linfOfFun_apply
      (fun t : ℝ => abs_stieltjesDerivAt_le (B := B) hA hp (t : WithTop ℝ)) t
  refine ⟨?_, ⟨fun p hp q hq => ?_, fun c p hp => ?_⟩, ?_⟩
  · refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
    refine ⟨ε / (K + 1), by positivity, fun q hq hqp => ?_⟩
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (C := K * dist q p) (by positivity) fun t => ?_).trans_lt ?_
    · rw [FunLike.coe_sub, Pi.sub_apply, happ q hq, happ p hp, Real.norm_eq_abs,
        ← stieltjesDerivAt_sub hq hp, dist_eq_norm]
      exact abs_stieltjesDerivAt_le hA (sub_mem_stieltjesTangent hq hp) t
    · calc K * dist q p ≤ K * (ε / (K + 1)) := by gcongr
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  · refine lp.ext (funext fun t => ?_)
    rw [FunLike.coe_add, Pi.add_apply, happ _ (⟨stepClosure.add_mem hp.1 hq.1,
      regLInf.add_mem hp.2 hq.2⟩ : p + q ∈ stieltjesTangent), happ p hp, happ q hq]
    exact stieltjesDerivAt_add hp hq t
  · refine lp.ext (funext fun t => ?_)
    rw [FunLike.coe_smul, Pi.smul_apply, happ _ (⟨stepClosure.smul_mem c hp.1,
      regLInf.smul_mem c hp.2⟩ : c • p ∈ stieltjesTangent), happ p hp, smul_eq_mul]
    exact stieltjesDerivAt_smul hp c t
  · intro t h h₀ h₀D ht ht0 hh hdom
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (stieltjes_eventually_le hA hAc h₀D ht ht0 hh hdom (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
    have hdn := hdom n
    have hθ : ∀ y : ℝ, (stieltjesProcMap (A, B)) y = stieltjesInt (Iic y) A B := fun y =>
      linfOfFun_apply (M := ‖A‖ * (eVariationOn (⇑B) univ).toReal)
        (fun y => abs_stieltjesInt_le _ (abs_apply_le_norm A)) y
    have hθn : ∀ y : ℝ, (stieltjesProcMap ((A, B) + t n • h n)) y =
        stieltjesInt (Iic y) (⇑((A, B) + t n • h n).1) (⇑((A, B) + t n • h n).2) := fun y =>
      linfOfFun_apply (M := ‖((A, B) + t n • h n).1‖ *
        (eVariationOn (⇑((A, B) + t n • h n).2) univ).toReal)
        (fun y => abs_stieltjesInt_le _ (abs_apply_le_norm _)) y
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      hθ, hθn, happ h₀ h₀D, smul_eq_mul, Real.norm_eq_abs]
    have := hN n hn x
    rwa [cutSet_coe] at this

end Lemma31018

section TangentSet

/-- **The book's tangent set is contained in `stieltjesTangent`**: pairs of bounded regulated
functions (in particular of cadlag functions with limits at `±∞`) lie in the tangent set of
Lemma 3.10.18. -/
theorem mem_stieltjesTangent_of_isRegulated {α β : LInf ℝ} (hα : IsRegulated (⇑α : ℝ → ℝ))
    (hβ : IsRegulated (⇑β : ℝ → ℝ)) : (α, β) ∈ stieltjesTangent :=
  ⟨mem_stepClosure_of_isRegulated hα, hβ⟩

end TangentSet

section DistributionFunctions

open ProbabilityTheory

theorem coe_cdfLInf (P : Measure ℝ) : ⇑(cdfLInf P) = cdf P :=
  funext (cdfLInf_apply P)

/-- The total variation of a monotone function with values in `[c, d]` is at most `d − c`. -/
theorem eVariationOn_univ_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {c d : ℝ}
    (hc : ∀ x, c ≤ f x) (hd : ∀ x, f x ≤ d) : eVariationOn f univ ≤ ENNReal.ofReal (d - c) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ => ?_
  rw [(hf.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hc p.1, hd p.2])

/-- A distribution function has total variation at most `1`. -/
theorem eVariationOn_cdfLInf_le (P : Measure ℝ) : eVariationOn (⇑(cdfLInf P)) univ ≤ 1 := by
  rw [coe_cdfLInf]
  simpa using eVariationOn_univ_le_of_monotone (cdf P).mono (cdf_nonneg P) (cdf_le_one P)

theorem boundedVariationOn_cdfLInf (P : Measure ℝ) : BoundedVariationOn (⇑(cdfLInf P)) univ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (eVariationOn_cdfLInf_le P)

/-- Distribution functions are right-continuous (the hypothesis of Lemma 3.10.18 with
`lc = false`). -/
theorem sideLim_cdfLInf (P : Measure ℝ) (x : ℝ) :
    sideLim (!false) (⇑(cdfLInf P)) x = cdfLInf P x := by
  simp only [Bool.not_false, sideLim_true, coe_cdfLInf]
  exact (cdf P).rightLim_eq x

/-- Pairs of distribution functions lie in the tangent set of Lemma 3.10.18. -/
theorem cdfLInf_mem_stieltjesTangent (P Q : Measure ℝ) :
    (cdfLInf P, cdfLInf Q) ∈ stieltjesTangent :=
  ⟨mem_stepClosure_of_bv (boundedVariationOn_cdfLInf P),
    BoundedVariationOn.isRegulated (boundedVariationOn_cdfLInf Q)⟩

end DistributionFunctions

theorem coe_indLInf_Iic (r : ℝ) :
    ⇑(indLInf (Iic r)) = fun y => if y ≤ r then (1 : ℝ) else 0 := by
  funext y
  rw [coe_indLInf]
  by_cases hy : y ≤ r <;> simp [hy]

/-- A step at `r` that is closed on the left, `y ↦ (y ≤ r ? c : d)`, is left-continuous. -/
theorem leftLim_ite_le {c d r : ℝ} (x : ℝ) :
    leftLim (fun y : ℝ => if y ≤ r then c else d) x = if x ≤ r then c else d := by
  by_cases hx : x ≤ r
  · simp only [hx, ↓reduceIte]
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [(le_of_lt hy).trans hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (not_le.1 hx)] with y hy
    simp only [not_le.2 hy.1, ↓reduceIte]

/-! ### Non-vacuity -/

section NonVacuity

/-- Non-vacuity of `hadamardDiff_stieltjesMap` in the book's setting (right-continuous
integrand): `φ(F, G) = ∫ F dG` at two distribution functions, on integrators of variation `≤ 1`. -/
example (P Q : Measure ℝ) :
    HadamardDiff stieltjesMap (stieltjesDom 1) (cdfLInf P, cdfLInf Q) stieltjesTangent
      (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤) :=
  hadamardDiff_stieltjesMap (boundedVariationOn_cdfLInf P) (sideLim_cdfLInf P) 1

/-- Non-vacuity of `hadamardDiff_stieltjesProcMap` (right-continuous integrand). -/
example (P Q : Measure ℝ) :
    HadamardDiff stieltjesProcMap (stieltjesDom 1) (cdfLInf P, cdfLInf Q) stieltjesTangent
      (fun p => linfOfFun fun t : ℝ => stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) t p) :=
  hadamardDiff_stieltjesProcMap (boundedVariationOn_cdfLInf P) (sideLim_cdfLInf P) 1

/-- Non-vacuity of `hadamardDiff_stieltjesProcMap` with a left-continuous integrand
(`lc = true`): the indicator of `(−∞, 0]`, which is left- but not right-continuous at `0`. -/
example (Q : Measure ℝ) :
    HadamardDiff stieltjesProcMap (stieltjesDom 1) (indLInf (Iic 0), cdfLInf Q) stieltjesTangent
      (fun p => linfOfFun fun t : ℝ =>
        stieltjesDerivAt true (indLInf (Iic 0)) (cdfLInf Q) t p) := by
  have hc := coe_indLInf_Iic 0
  refine hadamardDiff_stieltjesProcMap (boundedVariationOn_indLInf (Or.inr (Or.inl ⟨0, rfl⟩)))
    (fun x => ?_) 1
  rw [Bool.not_true, sideLim_false, hc]
  exact leftLim_ite_le x

end NonVacuity

end EmpiricalProcess
