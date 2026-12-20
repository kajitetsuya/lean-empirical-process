/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Transform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Symmetrization

van der Vaart and Wellner (2023), §2.3.1, Lemma 2.3.1 (p. 172), with `Φ(x) = x`. General convex
nondecreasing `Φ` is in `EmpiricalProcess.Symmetrization.Desymmetrization`.

As on p. 172, the sample `X₁, …, Xₙ` is the coordinate projection on the product space
`(𝒳ⁿ, Pⁿ)`, and the Rademacher signs live on a separate factor: the symmetrized process is
defined on `(𝒳ⁿ, Pⁿ) × ({±1}ⁿ, uniform)`. Signs are represented by `Bool` (`true ↦ 1`,
`false ↦ −1`), so the sign space is finite and discrete. This is the canonical choice of the
book's auxiliary factor `(Z, 𝒞, Q)`; since the signs take finitely many values, each on a set of
mass `2⁻ⁿ`, the outer expectation does not depend on that choice.

## Main declarations

* `empiricalSup P F n x = ‖ℙₙ − P‖_𝓕 = sup_{f ∈ 𝓕} |n⁻¹ ∑ (f(xᵢ) − P f)|`.
* `symmetrizedSup F n (x, e) = ‖ℙₙ°‖_𝓕 = sup_{f ∈ 𝓕} |n⁻¹ ∑ eᵢ f(xᵢ)|`.
* `rademacherMeasure n`: the uniform probability on `{±1}ⁿ`.
* `outerLIntegral_empiricalSup_le`: **Lemma 2.3.1** with `Φ(x) = x`:
  `E*‖ℙₙ − P‖_𝓕 ≤ 2 E*‖ℙₙ°‖_𝓕`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The sign `±1` encoded by a Boolean. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl

/-- `‖ℙₙ − P‖_𝓕` at the sample `x`. -/
noncomputable def empiricalSup (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (x : Fin n → 𝒳) :
    ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P)‖ₑ

/-- `‖ℙₙ°‖_𝓕` at the sample `x` and signs `e`. -/
noncomputable def symmetrizedSup (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (p : (Fin n → 𝒳) × (Fin n → Bool)) :
    ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * f (p.1 i)‖ₑ

/-- The uniform probability on `{±1}ⁿ`. -/
noncomputable def rademacherMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • Measure.count

instance (n : ℕ) : IsProbabilityMeasure (rademacherMeasure n) := by
  constructor
  rw [rademacherMeasure, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp [Fintype.card_bool, ENNReal.inv_mul_cancel]

/-! ### Swapping coordinates of two independent samples -/

/-- Exchange `xᵢ` and `yᵢ` for the coordinates with `eᵢ = −1` (p. 173). -/
def swapBySign {n : ℕ} (e : Fin n → Bool) (p : (Fin n → 𝒳) × (Fin n → 𝒳)) :
    (Fin n → 𝒳) × (Fin n → 𝒳) :=
  (fun i => if e i then p.1 i else p.2 i, fun i => if e i then p.2 i else p.1 i)

omit [MeasurableSpace 𝒳] in
theorem swapBySign_involutive {n : ℕ} (e : Fin n → Bool) :
    Function.Involutive (swapBySign (𝒳 := 𝒳) e) := by
  intro p
  ext i <;> by_cases h : e i <;> simp [swapBySign, h]

/-- `swapBySign e` preserves `Pⁿ ⊗ Pⁿ`: it is a coordinatewise swap under the identification
`(𝒳ⁿ, Pⁿ) × (𝒳ⁿ, Pⁿ) ≅ ((𝒳 × 𝒳)ⁿ, (P ⊗ P)ⁿ)`. -/
theorem measurePreserving_swapBySign (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (e : Fin n → Bool) :
    MeasurePreserving (swapBySign e) ((Measure.pi fun _ : Fin n => P).prod
      (Measure.pi fun _ : Fin n => P)) ((Measure.pi fun _ : Fin n => P).prod
      (Measure.pi fun _ : Fin n => P)) := by
  set A := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 𝒳 (Fin n) with hA
  have hAm := measurePreserving_arrowProdEquivProdArrow 𝒳 𝒳 (Fin n) (fun _ => P) (fun _ => P)
  set g : (Fin n → 𝒳 × 𝒳) → (Fin n → 𝒳 × 𝒳) := fun z i =>
    (if e i then id else Prod.swap) (z i)
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin n => P.prod P)
      (Measure.pi fun _ : Fin n => P.prod P) := by
    refine measurePreserving_pi (fun _ => P.prod P) (fun _ => P.prod P)
      (f := fun i => if e i then id else Prod.swap) fun i => ?_
    by_cases h : e i
    · simp only [h, ite_true]
      exact MeasurePreserving.id _
    · simp only [h]
      exact Measure.measurePreserving_swap
  have hcomp := (hAm.comp hg).comp hAm.symm
  convert hcomp using 1
  ext p i <;> by_cases h : e i <;> simp [swapBySign, g, h,
    MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-! ### The proof of Lemma 2.3.1 -/

/-- `sup_{f ∈ 𝓕} |n⁻¹ ∑ eᵢ (f(xᵢ) − f(yᵢ))|` for two samples and fixed signs. -/
noncomputable def diffSup (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (e : Fin n → Bool)
    (p : (Fin n → 𝒳) × (Fin n → 𝒳)) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (p.1 i) - f (p.2 i))‖ₑ

omit [MeasurableSpace 𝒳] in
/-- Exchanging coordinates turns the difference of samples into its signed version. -/
theorem diffSup_comp_swapBySign (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (e : Fin n → Bool) :
    diffSup 𝓕 n (fun _ => true) ∘ swapBySign e = diffSup 𝓕 n e := by
  funext p
  simp only [Function.comp_apply, diffSup, swapBySign, boolSign_true, one_mul]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : e i <;> simp [h]

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- First step of the proof of Lemma 2.3.1 (p. 172): for a fixed sample `x`,
`‖ℙₙ − P‖_𝓕 ≤ E*_Y sup_f |n⁻¹ ∑ (f(xᵢ) − f(Yᵢ))|` with `Y` an independent copy. -/
theorem empiricalSup_le_outerLIntegral {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {n : ℕ} (x : Fin n → 𝒳) :
    empiricalSup P 𝓕 n x ≤
      outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => diffSup 𝓕 n (fun _ => true) (x, y)) := by
  refine iSup₂_le fun f hf => ?_
  set Pn := Measure.pi fun _ : Fin n => P
  have hint : ∀ i, Integrable (fun y : Fin n → 𝒳 => f (y i)) Pn := fun i =>
    ((measurePreserving_eval (μ := fun _ : Fin n => P) i).integrable_comp
      (h𝓕m f hf).aestronglyMeasurable).2 (h𝓕i f hf)
  have heval : ∀ i, ∫ y, f (y i) ∂Pn = ∫ y, f y ∂P := fun i => by
    rw [← (measurePreserving_eval (μ := fun _ : Fin n => P) i).map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (h𝓕m f hf).aestronglyMeasurable).symm
  have hint' : ∀ i, Integrable (fun y : Fin n → 𝒳 => f (x i) - f (y i)) Pn := fun i =>
    (integrable_const _).sub (hint i)
  have hkey : (n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P) =
      ∫ y, (n : ℝ)⁻¹ * ∑ i, (f (x i) - f (y i)) ∂Pn := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint' i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_const _) (hint i), integral_const, heval i]
    simp
  rw [hkey]
  calc ‖∫ y, (n : ℝ)⁻¹ * ∑ i, (f (x i) - f (y i)) ∂Pn‖ₑ
      ≤ ∫⁻ y, ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - f (y i))‖ₑ ∂Pn := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, diffSup 𝓕 n (fun _ => true) (x, y) ∂Pn := by
        refine lintegral_mono fun y => le_iSup₂_of_le f hf ?_
        simp only [boolSign_true, one_mul]
        exact le_rfl
    _ ≤ _ := lintegral_le_outerLIntegral _ _

/-- **Lemma 2.3.1** (symmetrization, p. 172) with `Φ(x) = x`: for every class `𝓕` of measurable,
`P`-integrable functions and every `n`,
`E*‖ℙₙ − P‖_𝓕 ≤ 2 E*‖ℙₙ°‖_𝓕`,
where the left outer expectation is for `Pⁿ` and the right one for `Pⁿ × (uniform signs)`, as on
p. 172. The book states the lemma for every nondecreasing convex `Φ` as
`E*Φ(‖ℙₙ − P‖_𝓕) ≤ E*Φ(2‖ℙₙ°‖_𝓕)` and says it is used mostly with `Φ(x) = x` (p. 172), for
instance in the proofs of Theorems 2.4.3 and 2.5.2. For `Φ(x) = x` the right sides agree, since
`E*(2S) = 2 E*S` (`outerLIntegral_const_mul`). The book's `P f` presupposes integrability, which
is assumed here. -/
theorem outerLIntegral_empiricalSup_le {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) ≤
      2 * outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (symmetrizedSup 𝓕 n) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set μ₂ := Pn.prod Pn
  set D := diffSup 𝓕 n (fun _ => true)
  set S := symmetrizedSup 𝓕 n
  -- Fubini (Lemma 1.2.6)
  have h1 : outerLIntegral Pn (empiricalSup P 𝓕 n) ≤ outerLIntegral μ₂ D :=
    (outerLIntegral_mono fun x => empiricalSup_le_outerLIntegral P h𝓕m h𝓕i x).trans
      (outer_outer_le_outerLIntegral_prod D)
  -- invariance under sign changes
  have h2 : ∀ e : Fin n → Bool, outerLIntegral μ₂ D = outerLIntegral μ₂ (diffSup 𝓕 n e) :=
    fun e => by
      rw [← diffSup_comp_swapBySign 𝓕 e, outerLIntegral_comp_involutive
        (measurePreserving_swapBySign P e) (swapBySign_involutive e)]
  -- averaging over the signs, and Fubini again
  have h3 : outerLIntegral μ₂ D ≤ outerLIntegral (ρ.prod μ₂) fun q => diffSup 𝓕 n q.1 q.2 := by
    calc outerLIntegral μ₂ D = ∫⁻ e, outerLIntegral μ₂ D ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, outerLIntegral μ₂ (diffSup 𝓕 n e) ∂ρ := lintegral_congr h2
      _ ≤ outerLIntegral ρ (fun e => outerLIntegral μ₂ (diffSup 𝓕 n e)) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ _ := outer_outer_le_outerLIntegral_prod (fun q => diffSup 𝓕 n q.1 q.2)
  -- the triangle inequality separates the two samples
  have h4 : ∀ q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)),
      diffSup 𝓕 n q.1 q.2 ≤ S (q.2.1, q.1) + S (q.2.2, q.1) := by
    rintro ⟨e, x, y⟩
    refine iSup₂_le fun f hf => ?_
    calc ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i))‖ₑ
        = ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (x i) -
            (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (y i)‖ₑ := by
          congr 1
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          simp only [mul_sub]
      _ ≤ ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (x i)‖ₑ +
            ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (y i)‖ₑ := enorm_sub_le
      _ ≤ S (x, e) + S (y, e) := add_le_add (le_iSup₂_of_le f hf le_rfl)
          (le_iSup₂_of_le f hf le_rfl)
  -- perfectness of coordinate projections (Lemma 1.2.5), after rearranging the factors
  set E₁ : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) ≃ᵐ
      ((Fin n → 𝒳) × (Fin n → Bool)) × (Fin n → 𝒳) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)) with hE₁
  have hE₁ : MeasurePreserving E₁ (ρ.prod μ₂) ((Pn.prod ρ).prod Pn) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id Pn))).comp
      (measurePreserving_prodAssoc ρ Pn Pn).symm
  set E₀ : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) ≃ᵐ
      (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm with hE₀
  have hE₀ : MeasurePreserving E₀ (ρ.prod μ₂) (ρ.prod μ₂) :=
    (MeasurePreserving.id ρ).prod Measure.measurePreserving_swap
  have hX : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) => S (q.2.1, q.1)) =
        (S ∘ Prod.fst) ∘ E₁ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₁ hE₁, outerLIntegral_comp_fst]
  have hY : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) => S (q.2.2, q.1)) =
        (fun q => S (q.2.1, q.1)) ∘ E₀ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₀ hE₀, hX]
  calc outerLIntegral Pn (empiricalSup P 𝓕 n) ≤ outerLIntegral μ₂ D := h1
    _ ≤ outerLIntegral (ρ.prod μ₂) fun q => diffSup 𝓕 n q.1 q.2 := h3
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1) + S (q.2.2, q.1)) :=
        outerLIntegral_mono h4
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) +
          outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) := outerLIntegral_add_le _ _
    _ = 2 * outerLIntegral (Pn.prod ρ) S := by rw [hX, hY, two_mul]

end EmpiricalProcess
