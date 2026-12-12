/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Signed
import EmpiricalProcess.Outer.Product

/-!
# Measurable covers of maps with bounded differences (Problem 2.15.1)

van der Vaart and Wellner (2023), §2.15, Problem 2.15.1 (printed p. 375), used on p. 365 to
apply the bounded difference inequality to the (possibly nonmeasurable) norm `‖𝔾ₙ‖_F`.

## Main results

* `erealCover_comp_fst_ae_eq`: a coordinate projection is perfect for the extended-real
  measurable covers `erealCover` (**Lemma 1.2.5**, p. 10, for extended-real maps; the library
  proves it for `[0, ∞]`-valued maps as `measurableCover_comp_fst_ae_eq`).
* `erealCover_comp_involutive_ae_eq`: the measurable cover commutes with a measure-preserving
  measurable involution, `(T ∘ σ)* = T* ∘ σ` almost surely.
* `erealCover_le_add_of_abs_sub_le`: **Problem 2.15.1**. If `T : 𝒳 × 𝒴 → ℝ` is an arbitrary map
  with `|T(x, y) − T(x, z)| ≤ c` for all `x, y, z`, then its measurable cover `T*` for `P × Q`
  satisfies `T*(x, y) ≤ T*(x, z) + c` for `P × Q × Q`-almost every `(x, y, z)`;
  `erealCover_abs_toReal_sub_le`: the book's two-sided form, `T*(x, y) ≤ T*(x, z) + c` and
  `T*(x, z) ≤ T*(x, y) + c` almost surely, hence `|T*(x, y) − T*(x, z)| ≤ c` where both values
  are finite.

The proof is the book's hint: `T*` is also the cover of `(x, y, z) ↦ T(x, y)` under `P × Q × Q`
(perfectness), and the covers of `T₁(x, y, z) = T(x, y)` and `T₂(x, y, z) = T(x, z)` satisfy
`T₁* ≤ T₂* + c`. The cover of `T₂` is identified with `T* ∘ (x, y, z) ↦ (x, z)` through the
measure-preserving swap of the last two coordinates. The cover is extended-real valued
(`EmpiricalProcess.Outer.Signed`), so the conclusion is stated in one-sided form, which avoids
`∞ − ∞`; the book takes `T*` real valued.

## Use

The resulting extension of Theorem 2.15.1 to arbitrary classes (p. 365), with the bounded
difference inequality under the almost-sure condition of Proposition 2.15.3, is
`EmpiricalProcess.Maximal.BoundedDifferenceOuter`.
-/

namespace EmpiricalProcess.BoundedDifferenceCover

open MeasureTheory Set Filter

section Perfect

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- **Lemma 1.2.5** (p. 10) for extended-real maps: a coordinate projection on a product of a
finite measure and a probability measure is perfect, `(T ∘ π₁)* = T* ∘ π₁` almost surely. -/
theorem erealCover_comp_fst_ae_eq [IsFiniteMeasure μ₁] [IsProbabilityMeasure μ₂]
    (T : Ω₁ → EReal) :
    erealCover (μ₁.prod μ₂) (T ∘ Prod.fst) =ᵐ[μ₁.prod μ₂] (erealCover μ₁ T) ∘ Prod.fst := by
  have hTm := measurable_erealCover μ₁ T
  refine (erealCover_ae_le (hTm.comp measurable_fst)
    (Eventually.of_forall fun p => le_erealCover μ₁ T p.1)).antisymm ?_
  set W := erealCover (μ₁.prod μ₂) (T ∘ Prod.fst) with hW
  have hWm : Measurable W := measurable_erealCover _ _
  have hE : MeasurableSet {p : Ω₁ × Ω₂ | W p < erealCover μ₁ T p.1} :=
    measurableSet_lt hWm (hTm.comp measurable_fst)
  have h0 : ∀ y : Ω₂, μ₁ ((fun x => (x, y)) ⁻¹'
      {p : Ω₁ × Ω₂ | W p < erealCover μ₁ T p.1}) = 0 := by
    intro y
    have h := erealCover_ae_le (μ := μ₁) (T := T) (U := fun x => W (x, y))
      (hWm.comp measurable_prodMk_right)
      (Eventually.of_forall fun x => le_erealCover (μ₁.prod μ₂) (T ∘ Prod.fst) (x, y))
    rw [Filter.EventuallyLE, ae_iff] at h
    simpa [not_le] using h
  have hnull : (μ₁.prod μ₂) {p : Ω₁ × Ω₂ | W p < erealCover μ₁ T p.1} = 0 := by
    rw [Measure.prod_apply_symm hE, lintegral_congr h0, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
  exact not_lt.1 hp

end Perfect

section Involution

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The measurable cover commutes with a measure-preserving measurable involution `σ`:
`(T ∘ σ)* = T* ∘ σ` almost surely. -/
theorem erealCover_comp_involutive_ae_eq [IsFiniteMeasure μ] {σ : α → α}
    (hσ : MeasurePreserving σ μ μ) (hinv : Function.Involutive σ) (T : α → EReal) :
    erealCover μ (T ∘ σ) =ᵐ[μ] erealCover μ T ∘ σ := by
  have hTm := measurable_erealCover μ T
  refine (erealCover_ae_le (hTm.comp hσ.measurable)
    (Eventually.of_forall fun a => le_erealCover μ T (σ a))).antisymm ?_
  set W := erealCover μ (T ∘ σ) with hW
  have hWm : Measurable W := measurable_erealCover _ _
  have h1 : erealCover μ T ≤ᵐ[μ] W ∘ σ :=
    erealCover_ae_le (hWm.comp hσ.measurable) (Eventually.of_forall fun a => by
      have := le_erealCover μ (T ∘ σ) (σ a)
      simp only [Function.comp, hinv a] at this ⊢
      exact this)
  filter_upwards [hσ.quasiMeasurePreserving.ae h1] with a ha
  simp only [Function.comp, hinv a] at ha ⊢
  exact ha

end Involution

section Problem1

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {P : Measure 𝒳} {Q : Measure 𝒴} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The swap `((x, y), z) ↦ ((x, z), y)` of the last two coordinates. -/
def swapLast (q : (𝒳 × 𝒴) × 𝒴) : (𝒳 × 𝒴) × 𝒴 := ((q.1.1, q.2), q.1.2)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
theorem swapLast_involutive : Function.Involutive (swapLast (𝒳 := 𝒳) (𝒴 := 𝒴)) := fun _ => rfl

/-- The swap of the last two coordinates preserves `P × Q × Q`. -/
theorem measurePreserving_swapLast :
    MeasurePreserving (swapLast (𝒳 := 𝒳) (𝒴 := 𝒴)) ((P.prod Q).prod Q) ((P.prod Q).prod Q) := by
  have h1 := measurePreserving_prodAssoc P Q Q
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (P.prod (Q.prod Q)) (P.prod (Q.prod Q)) :=
    (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := Q) (ν := Q))
  have h3 := (measurePreserving_prodAssoc P Q Q).symm
  have := h3.comp (h2.comp h1)
  convert this using 1
  funext q
  rfl

/-- **Problem 2.15.1** (p. 375): let `T : 𝒳 × 𝒴 → ℝ` be an arbitrary map with
`|T(x, y) − T(x, z)| ≤ c` for all `x ∈ 𝒳`, `y, z ∈ 𝒴`. Then the measurable cover `T*` of `T`
for `P × Q` satisfies `T*(x, y) ≤ T*(x, z) + c` for `P × Q × Q`-almost every `(x, y, z)`.
(The cover `erealCover` is extended-real valued; the two-sided form is
`erealCover_abs_toReal_sub_le`.) -/
theorem erealCover_le_add_of_abs_sub_le (T : 𝒳 × 𝒴 → ℝ) {c : ℝ}
    (hT : ∀ x y z, |T (x, y) - T (x, z)| ≤ c) :
    ∀ᵐ q ∂((P.prod Q).prod Q),
      erealCover (P.prod Q) (fun p => (T p : EReal)) q.1 ≤
        (c : EReal) + erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2) := by
  set μ := (P.prod Q).prod Q with hμ
  set Tc : 𝒳 × 𝒴 → EReal := fun p => (T p : EReal) with hTc
  set T1 : (𝒳 × 𝒴) × 𝒴 → EReal := Tc ∘ Prod.fst with hT1
  set T2 : (𝒳 × 𝒴) × 𝒴 → EReal := T1 ∘ swapLast with hT2
  have hσ := measurePreserving_swapLast (P := P) (Q := Q)
  -- `T₁ ≤ c + T₂` pointwise, hence for the covers
  have hle : ∀ q, T1 q ≤ ((fun _ => c) q : EReal) + T2 q := by
    rintro ⟨⟨x, y⟩, z⟩
    simp only [hT1, hT2, hTc, Function.comp, swapLast]
    rw [← EReal.coe_add]
    have h := hT x y z
    have h' := le_abs_self (T (x, y) - T (x, z))
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have h1 : erealCover μ T1 ≤ᵐ[μ] erealCover μ (fun q => ((fun _ => c) q : EReal) + T2 q) :=
    erealCover_mono_ae (Eventually.of_forall hle)
  have h2 := erealCover_add_ae_eq_of_measurable (μ := μ) (S := fun _ => c) measurable_const T2
  -- the covers of `T₁` and `T₂`
  have h3 : erealCover μ T1 =ᵐ[μ] erealCover (P.prod Q) Tc ∘ Prod.fst :=
    erealCover_comp_fst_ae_eq Tc
  have h4 : erealCover μ T2 =ᵐ[μ] erealCover μ T1 ∘ swapLast :=
    erealCover_comp_involutive_ae_eq hσ swapLast_involutive T1
  have h5 : ∀ᵐ q ∂μ, erealCover μ T1 (swapLast q) = erealCover (P.prod Q) Tc (swapLast q).1 :=
    hσ.quasiMeasurePreserving.ae h3
  filter_upwards [h1, h2, h3, h4, h5] with q e1 e2 e3 e4 e5
  simp only [Function.comp] at e3 e4
  rw [e2, e4, e5] at e1
  rw [← e3]
  exact e1

/-- **Problem 2.15.1**, two-sided form: under the hypotheses of
`erealCover_le_add_of_abs_sub_le`, for `P × Q × Q`-almost every `((x, y), z)`, both
`T*(x, y) ≤ c + T*(x, z)` and `T*(x, z) ≤ c + T*(x, y)`, and if both values are finite then
`|T*(x, y) − T*(x, z)| ≤ c`. The second inequality is the first one pulled back along the
measure-preserving swap of `y` and `z`. -/
theorem erealCover_abs_toReal_sub_le (T : 𝒳 × 𝒴 → ℝ) {c : ℝ}
    (hT : ∀ x y z, |T (x, y) - T (x, z)| ≤ c) :
    ∀ᵐ q ∂((P.prod Q).prod Q),
      erealCover (P.prod Q) (fun p => (T p : EReal)) q.1 ≤
          (c : EReal) + erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2) ∧
        erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2) ≤
          (c : EReal) + erealCover (P.prod Q) (fun p => (T p : EReal)) q.1 ∧
        (erealCover (P.prod Q) (fun p => (T p : EReal)) q.1 ≠ ⊤ →
          erealCover (P.prod Q) (fun p => (T p : EReal)) q.1 ≠ ⊥ →
          erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2) ≠ ⊤ →
          erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2) ≠ ⊥ →
          |(erealCover (P.prod Q) (fun p => (T p : EReal)) q.1).toReal -
            (erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2)).toReal| ≤ c) := by
  have h := erealCover_le_add_of_abs_sub_le (P := P) (Q := Q) T hT
  have h' := (measurePreserving_swapLast (P := P) (Q := Q)).quasiMeasurePreserving.ae h
  filter_upwards [h, h'] with q h1 h2
  simp only [swapLast] at h2
  refine ⟨h1, h2, fun ha1 ha2 hb1 hb2 => ?_⟩
  set a := erealCover (P.prod Q) (fun p => (T p : EReal)) q.1
  set b := erealCover (P.prod Q) (fun p => (T p : EReal)) (q.1.1, q.2)
  rw [← EReal.coe_toReal ha1 ha2, ← EReal.coe_toReal hb1 hb2, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1 h2
  rw [abs_le]; constructor <;> linarith

end Problem1

end EmpiricalProcess.BoundedDifferenceCover
