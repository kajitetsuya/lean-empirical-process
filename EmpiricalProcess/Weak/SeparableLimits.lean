/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.UlamTight
import EmpiricalProcess.Weak.ConditionalHoeffding

/-!
# Separable limits on complete spaces: Example 1.4.6, Theorem 1.13.1, Lemma 1.13.4

van der Vaart and Wellner (2023), Example 1.4.6 (p. 31), Theorem 1.13.1 (p. 76) and Lemma 1.13.4
(p. 79) assume **separable** limit laws. The library's versions (`Weak.ProductConvergence`,
`Weak.ConditionalWeakConvergence`, `Weak.ConditionalMore`, `Weak.ConditionalHoeffding`) assume
tight limits. On a complete metric space the two coincide by Ulam's theorem
(`isTightMeasureSet_singleton_of_isSeparable`, `isTight_of_isSeparable`), and this file states the
results with the book's hypothesis.

A Borel probability measure `L` is *separable* if `L(Sᶜ) = 0` for a separable set `S` (outer
measure; `S` need not be measurable).

## Main declarations

* `weakConv_prod_of_asymptoticallyIndependent_of_isSeparable`: **Example 1.4.6**.
* `condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable`,
  `condWeakConvOuterProb_iff_condExp_of_isSeparable`: **Theorem 1.13.1, (i) ⇔ (ii)**.
* `weakConv_prod_of_condWeakConvOuterProb_of_isSeparable`: **Lemma 1.13.4 (i)**.
* `condWeakConvOuterProb_of_weakConv_prod_of_isSeparable`: **Lemma 1.13.4 (ii)**.
* `condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable`: **Lemma 1.13.4**, the closing
  "in particular".

## Deviations

* The space (or spaces) carrying the limit laws are assumed complete. The book reduces a general
  metric space to its completion ("Because we can work within the completion of D, it is no loss
  of generality to assume that L is tight", proof of Theorem 1.13.1, p. 77; likewise for
  Example 1.4.6). That reduction is in `Weak.ConditionalCompletion` for Theorem 1.13.1 and
  Lemma 1.13.4 (ii); for Example 1.4.6, Lemma 1.13.4 (i) and the closing "in particular" it is
  not formalized, so for an incomplete space these still need tight limits.
* All other hypotheses and deviations are those of the underlying tight-limit theorems (random
  laws in place of conditional laws, measurable maps, a Borel product σ-field, and so on); see
  their docstrings.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

section Example146

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D E : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [BorelSpace (D × E)] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E}

/-- **Example 1.4.6** (asymptotic independence, p. 31), with the book's separable limits on
complete spaces: if `Xα ⇝ L₁` and `Yα ⇝ L₂` with `L₁`, `L₂` separable and
`E* f(Xα) g(Yα) − E* f(Xα) E* g(Yα) → 0` for all bounded continuous `f` and `g`, then
`(Xα, Yα) ⇝ L₁ × L₂`. The book allows incomplete `D` and `E` (through their completions) and
tests asymptotic independence on bounded nonnegative Lipschitz `f, g` only. -/
theorem weakConv_prod_of_asymptoticallyIndependent_of_isSeparable [CompleteSpace D]
    [CompleteSpace E] {L₁ : Measure D} {L₂ : Measure E} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂] {S₁ : Set D} (hS₁ : IsSeparable S₁) (hL₁ : L₁ S₁ᶜ = 0)
    {S₂ : Set E} (hS₂ : IsSeparable S₂) (hL₂ : L₂ S₂ᶜ = 0)
    (hX : WeakConv μ X l L₁) (hY : WeakConv μ Y l L₂)
    (hind : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), Tendsto (fun i => (outerExp (μ i) fun ω =>
      f (X i ω) * g (Y i ω)) - (outerExp (μ i) fun ω => f (X i ω)) *
        outerExp (μ i) fun ω => g (Y i ω)) l (𝓝 0)) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L₁.prod L₂) :=
  weakConv_prod_of_asymptoticallyIndependent (isTight_of_isSeparable L₁ hS₁ hL₁)
    (isTight_of_isSeparable L₂ hS₂ hL₂) hX hY hind

/-- Non-vacuity of `weakConv_prod_of_asymptoticallyIndependent_of_isSeparable`: constant maps
`Xα = a`, `Yα = b` with Dirac limits concentrated on separable singletons. -/
example (a b : ℝ) : WeakConv (fun _ : ℕ => Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (a, b))
    atTop ((Measure.dirac a).prod (Measure.dirac b)) := by
  have hc : ∀ c : ℝ, WeakConv (fun _ : ℕ => Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => c)
      atTop (Measure.dirac c) := fun c f => by
    simp only [outerExp_const, integral_dirac]
    exact tendsto_const_nhds
  refine weakConv_prod_of_asymptoticallyIndependent_of_isSeparable (S₁ := {a})
    (countable_singleton a).isSeparable (by simp) (S₂ := {b}) (countable_singleton b).isSeparable
    (by simp) (hc a) (hc b) fun f g => ?_
  simp only [outerExp_const, sub_self]
  exact tendsto_const_nhds

end Example146

section Theorem1131

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [CompleteSpace D] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {κ : ι → Ω → Measure D} {L : Measure D}

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76), for random laws, an arbitrary filter and the book's
separable limit `L` on a complete space: `d_BL(κᵢ, L) →P* 0` iff `∫ f dκᵢ →P* ∫ f dL` for every
bounded Lipschitz `f`. From `condWeakConvOuterProb_iff_forall_lipschitz` and Ulam's theorem. -/
theorem condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable
    [∀ i ω, IsProbabilityMeasure (κ i ω)] [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L :=
  condWeakConvOuterProb_iff_forall_lipschitz (isTightMeasureSet_singleton_of_isSeparable hS hLS)

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76) in the book's form, for the book's separable limit `L`
on a complete space: if `κᵢ` is a version of the conditional law of `Xᵢ` given `mᵢ` (tested on
bounded Lipschitz functions, `hκX`), then `d_BL(L(Xᵢ | mᵢ), L) →P* 0` iff
`E(f(Xᵢ) | mᵢ) → ∫ f dL` in probability for every bounded Lipschitz `f`. See
`condWeakConvOuterProb_iff_condExp` for the remaining hypotheses. -/
theorem condWeakConvOuterProb_iff_condExp_of_isSeparable [∀ i ω, IsProbabilityMeasure (κ i ω)]
    [IsProbabilityMeasure L] {S : Set D} (hS : IsSeparable S) (hLS : L Sᶜ = 0)
    {m : ι → MeasurableSpace Ω} {X : ι → Ω → D}
    (hκX : ∀ i (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (fun ω => ∫ x, f x ∂κ i ω) =ᵐ[μ] μ[fun ω => f (X i ω) | m i]) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i => μ[fun ω => f (X i ω) | m i]) l fun _ => ∫ x, f x ∂L :=
  condWeakConvOuterProb_iff_condExp (isTightMeasureSet_singleton_of_isSeparable hS hLS) hκX

-- Non-vacuity of `condWeakConvOuterProb_iff_condExp_of_isSeparable`: no separate example. Its
-- separability hypotheses are those of the example below, and the version hypothesis `hκX`
-- is that of `condWeakConvOuterProb_iff_condExp` (`Weak.ConditionalWeakConvergence`).

/-- Non-vacuity of `condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable`: on an arbitrary
complete metric space (not necessarily separable), the constant random law `δ_a` and the limit
`δ_a`, concentrated on the separable set `{a}`; both sides hold. -/
example {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : E) :
    CondWeakConvOuterProb (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => Measure.dirac a) atTop
      (Measure.dirac a) := by
  refine (condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable (S := {a})
    (countable_singleton a).isSeparable (by simp)).2 fun f _ _ => tendstoOuterProb_const _

end Theorem1131

section Lemma1134

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompleteSpace D]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

/-- **Lemma 1.13.4 (i)** (Hoeffding's trick, p. 79), with the book's separable limits on complete
spaces: if `κₙ → L₁` and `κ₂ₙ → L₂` conditionally in outer probability and `Xₙ, Yₙ` satisfy the
conditional-independence identity `hXY`, then `(Xₙ, Yₙ) ⇝ L₁ × L₂`. See
`weakConv_prod_of_condWeakConvOuterProb` for the remaining hypotheses. -/
theorem weakConv_prod_of_condWeakConvOuterProb_of_isSeparable [BorelSpace (D × E)]
    {κ : ℕ → Ω → Measure D} {κ₂ : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    [∀ n ω, IsProbabilityMeasure (κ₂ n ω)] {L₁ : Measure D} {L₂ : Measure E}
    [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S₁ : Set D} (hS₁ : IsSeparable S₁)
    (hL₁ : L₁ S₁ᶜ = 0) {S₂ : Set E} (hS₂ : IsSeparable S₂) (hL₂ : L₂ S₂ᶜ = 0)
    (hκ : CondWeakConvOuterProb μ κ atTop L₁) (hκ₂ : CondWeakConvOuterProb μ κ₂ atTop L₂)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    (hm₂ : ∀ n (g : E → ℝ), (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      AEStronglyMeasurable (fun ω => ∫ y, g y ∂κ₂ n ω) μ)
    {X : ℕ → Ω → D} {Y : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f : D → ℝ) (g : E → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ y, |g y| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ₂ n ω ∂μ) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂) :=
  weakConv_prod_of_condWeakConvOuterProb (isTightMeasureSet_singleton_of_isSeparable hS₁ hL₁)
    (isTightMeasureSet_singleton_of_isSeparable hS₂ hL₂) hκ hκ₂ hm hm₂ hX hY hXY

/-- **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79), with the book's separable limit `L₁` on a
complete space: if `Xₙ, Yₙ` have the common random law `κₙ` and satisfy the
conditional-independence identity `hXY`, and `(Xₙ, Yₙ) ⇝ L₁ × L₂`, then `L₁ = L₂` and
`κₙ → L₁` conditionally in outer probability. See `condWeakConvOuterProb_of_weakConv_prod` for
the remaining hypotheses (separability of `L₂` is not needed). -/
theorem condWeakConvOuterProb_of_weakConv_prod_of_isSeparable
    {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S : Set D}
    (hS : IsSeparable S) (hL₁ : L₁ Sᶜ = 0)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂)) :
    L₁ = L₂ ∧ CondWeakConvOuterProb μ κ atTop L₁ :=
  condWeakConvOuterProb_of_weakConv_prod (isTightMeasureSet_singleton_of_isSeparable hS hL₁) hm
    hX hY hXY hw

/-- **Lemma 1.13.4**, the closing "in particular" (p. 79), with the book's separable limit on a
complete space: if `Xₙ, Yₙ` have the common random law `κₙ` and satisfy the
conditional-independence identity `hXY`, then `κₙ → L` conditionally in outer probability if and
only if `(Xₙ, Yₙ) ⇝ L × L`. See `condWeakConvOuterProb_iff_weakConv_prod` for the remaining
hypotheses. -/
theorem condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable {κ : ℕ → Ω → Measure D}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure D} [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0) [BorelSpace (D × D)]
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ) :
    CondWeakConvOuterProb μ κ atTop L ↔
      WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L.prod L) :=
  condWeakConvOuterProb_iff_weakConv_prod (isTightMeasureSet_singleton_of_isSeparable hS hLS) hm
    hX hY hXY

/-- Non-vacuity of `weakConv_prod_of_condWeakConvOuterProb_of_isSeparable`: deterministic
`Xₙ = c`, `Yₙ = d` with conditional laws `δ_c`, `δ_d`, concentrated on separable singletons. -/
example (c d : ℝ) : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => (c, d)) atTop ((Measure.dirac c).prod (Measure.dirac d)) := by
  have hc : ∀ (D : Type) [PseudoMetricSpace D] [MeasurableSpace D] (L : Measure D),
      CondWeakConvOuterProb (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => L) atTop L := by
    intro D _ _ L
    rw [condWeakConvOuterProb_iff]
    intro ε hε
    have h0 : dBL L L = 0 := by simp [dBL]
    simp [h0, not_lt.2 hε.le]
  exact weakConv_prod_of_condWeakConvOuterProb_of_isSeparable (X := fun _ _ => c)
    (Y := fun _ _ => d) (μ := Measure.dirac ()) (κ := fun _ _ => Measure.dirac c)
    (κ₂ := fun _ _ => Measure.dirac d) (S₁ := {c}) (countable_singleton c).isSeparable
    (by simp) (S₂ := {d}) (countable_singleton d).isSeparable (by simp) (hc ℝ _) (hc ℝ _)
    (fun _ _ _ _ => aestronglyMeasurable_const) (fun _ _ _ _ => aestronglyMeasurable_const)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun n f g _ _ _ _ => by simp)

/-- Non-vacuity of `condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable` and of
`condWeakConvOuterProb_of_weakConv_prod_of_isSeparable`: deterministic `Xₙ = Yₙ = c` with
conditional law `δ_c`, concentrated on the separable set `{c}`; both sides hold, and the
second theorem returns `δ_c = δ_c` with conditional convergence. -/
example (c : ℝ) : (CondWeakConvOuterProb (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) =>
      Measure.dirac c) atTop (Measure.dirac c) ↔
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (c, c)) atTop
      ((Measure.dirac c).prod (Measure.dirac c))) ∧
    (Measure.dirac c = Measure.dirac c ∧ CondWeakConvOuterProb (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => Measure.dirac c) atTop (Measure.dirac c)) := by
  have hiff := condWeakConvOuterProb_iff_weakConv_prod_of_isSeparable (X := fun _ _ => c)
    (Y := fun _ _ => c) (μ := Measure.dirac ()) (κ := fun _ _ => Measure.dirac c) (S := {c})
    (L := Measure.dirac c) (countable_singleton c).isSeparable (by simp)
    (fun _ _ _ _ => aestronglyMeasurable_const) (fun _ => measurable_const)
    (fun _ => measurable_const) (fun n f g _ _ _ _ => by simp)
  have hcw : CondWeakConvOuterProb (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => Measure.dirac c) atTop (Measure.dirac c) := by
    rw [condWeakConvOuterProb_iff]
    intro ε hε
    have h0 : dBL (Measure.dirac c) (Measure.dirac c) = 0 := by simp [dBL]
    simp [h0, not_lt.2 hε.le]
  refine ⟨hiff, condWeakConvOuterProb_of_weakConv_prod_of_isSeparable (X := fun _ _ => c)
    (Y := fun _ _ => c) (μ := Measure.dirac ()) (κ := fun _ _ => Measure.dirac c) (S := {c})
    (L₁ := Measure.dirac c) (L₂ := Measure.dirac c) (countable_singleton c).isSeparable
    (by simp) (fun _ _ _ _ => aestronglyMeasurable_const) (fun _ => measurable_const)
    (fun _ => measurable_const) (fun n f g _ _ _ _ => by simp) (hiff.1 hcw)⟩

end Lemma1134

end EmpiricalProcess
