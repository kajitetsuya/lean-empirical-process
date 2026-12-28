/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Permanence
import EmpiricalProcess.Probability.BorellTISSharp

/-!
# Lemma 2.10.18 for suprema of Gaussian processes

van der Vaart and Wellner (2023), Lemma 2.10.18 (p. 287), concerns `Yᵢ = ‖Zᵢ‖_{Tᵢ}` for
separable Gaussian processes `Z₁, …, Zₘ`. Distribution-free forms are in
`Donsker.Permanence` (`exists_lintegral_sup_le_of_tail`, `exists_lintegral_sup_le_of_tail'`),
where the concentration (2.10.19) of each `Yᵢ` around a centre is a hypothesis. Here that
hypothesis is discharged by Borell's inequality with the sharp constant
(Proposition A.2.1, second inequality, p. 603;
`BorellTISSharp.measure_le_abs_iSup_abs_sub_le_sharp`), centered at the mean, for Gaussian
processes on countable index sets with a.s. bounded sample paths.

## Main declarations

* `exists_lintegral_sup_iSup_abs_le_of_isGaussianProcess`: **Lemma 2.10.18** in the book's
  form, `E maxᵢ ‖Zᵢ‖ ≤ K (maxᵢ E ‖Zᵢ‖ + √(log m) maxᵢ σᵢ)`, with a universal `K`.
* `exists_lintegral_sup_iSup_abs_le_of_isGaussianProcess'`: the sharper form
  `E maxᵢ ‖Zᵢ‖ ≤ maxᵢ E ‖Zᵢ‖ + (C₁ + C₂ √(log(1 + m))) maxᵢ σᵢ`.

## Deviations

* The index sets are countable, with `‖Zᵢ‖ = supₜ |Zᵢ,ₜ|` a.s. finite, in place of separable
  processes (a separable process has the supremum of a countable subprocess).
* `σᵢ > 0` with `Var Zᵢ,ₜ ≤ σᵢ²` in place of `σᵢ = ‖σ(Zᵢ,ₜ)‖_{Tᵢ}`; any positive upper bound is
  allowed. The case `σᵢ = 0` would follow by applying the result with `σᵢ = ε` and letting
  `ε ↓ 0`, a limiting step not carried out here.
* The processes need not be mean-zero (the book assumes "separable, mean-zero Gaussian
  processes"); the sharp Borell inequality used here holds for non-centered processes, so the
  statements are more general.
* The concentration is about the mean rather than a median (the book's (2.10.19) uses a
  median); the constants are universal either way.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Borell's inequality in the form of the tail hypothesis of `exists_lintegral_sup_le_of_tail`:
for a Gaussian process on a countable index set with a.s. bounded paths and `Var Zₜ ≤ σ²`,
`σ > 0`, the supremum `‖Z‖ = supₜ |Zₜ|` satisfies `P(x < |‖Z‖ − E‖Z‖|) ≤ 2 e^{−x²/(2σ²)}`
(vdV&W (2023), Proposition A.2.1, second inequality, p. 603). -/
theorem measure_lt_abs_iSup_abs_sub_integral_le_subGaussianTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Type*} [Countable T] [Nonempty T]
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∀ t, Var[Z t; P] ≤ σ ^ 2) (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |Z t ω|))
    {x : ℝ} (hx : 0 < x) :
    P {ω | x < |(⨆ t, |Z t ω|) - ∫ ω', ⨆ t, |Z t ω'| ∂P|} ≤
      subGaussianTail (ENNReal.ofReal σ) x := by
  have h := BorellTISSharp.measure_le_abs_iSup_abs_sub_le_sharp hZ hvar hbdd hx.le
  have hne : ENNReal.ofReal σ ≠ 0 := by simpa using hσ
  rw [subGaussianTail, ENNReal.toReal_ofReal hσ.le, neg_div]
  simp only [hne, ↓reduceIte]
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **Lemma 2.10.18, general form** (p. 287) for suprema of Gaussian processes: there are
universal constants `C₁, C₂` such that for Gaussian processes `Z₁, …, Zₘ` on countable index
sets with a.s. bounded sample paths and `Var Zᵢ,ₜ ≤ σᵢ²`, `σᵢ > 0`,
`E maxᵢ ‖Zᵢ‖ ≤ maxᵢ E ‖Zᵢ‖ + (C₁ + C₂ √(log(1 + m))) maxᵢ σᵢ`, `‖Zᵢ‖ = supₜ |Zᵢ,ₜ|`. -/
theorem exists_lintegral_sup_iSup_abs_le_of_isGaussianProcess' :
    ∃ C₁ C₂ : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type*} (I : Finset ι) {T : ι → Type*} [∀ i, Countable (T i)] [∀ i, Nonempty (T i)]
      (Z : ∀ i, T i → Ω → ℝ) (σ : ι → ℝ),
      (∀ i ∈ I, IsGaussianProcess (Z i) P) → (∀ i ∈ I, 0 < σ i) →
      (∀ i ∈ I, ∀ t, Var[Z i t; P] ≤ σ i ^ 2) →
      (∀ i ∈ I, ∀ᵐ ω ∂P, BddAbove (range fun t => |Z i t ω|)) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (⨆ t, |Z i t ω|)) ∂P ≤
        I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (⨆ t, |Z i t ω|) ∂P) +
          (C₁ + C₂ * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card)))) *
            I.sup fun i => ENNReal.ofReal (σ i) := by
  obtain ⟨C₁, C₂, h⟩ := exists_lintegral_sup_le_of_tail
  refine ⟨C₁, C₂, fun {Ω} _ P _ {ι} I {T} _ _ Z σ hZ hσ hvar hbdd => ?_⟩
  exact h P I (fun i ω => ⨆ t, |Z i t ω|) (fun i => ∫ ω, ⨆ t, |Z i t ω| ∂P)
    (fun i => ENNReal.ofReal (σ i))
    (fun i hi => (BorellTIS.integrable_iSup_abs_of_ae_bddAbove (hZ i hi) (hvar i hi)
      (hbdd i hi)).aemeasurable)
    fun i hi x hx => measure_lt_abs_iSup_abs_sub_integral_le_subGaussianTail (hZ i hi) (hσ i hi)
      (hvar i hi) (hbdd i hi) hx

/-- **Lemma 2.10.18** (p. 287) in the book's form, for suprema of Gaussian processes: there is a
universal constant `K` such that for Gaussian processes `Z₁, …, Zₘ` on countable index sets with
a.s. bounded sample paths and `Var Zᵢ,ₜ ≤ σᵢ²`, `σᵢ > 0`,
`E maxᵢ ‖Zᵢ‖ ≤ K (maxᵢ E ‖Zᵢ‖ + √(log m) maxᵢ σᵢ)`, `‖Zᵢ‖ = supₜ |Zᵢ,ₜ|`. -/
theorem exists_lintegral_sup_iSup_abs_le_of_isGaussianProcess :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type*} (I : Finset ι) {T : ι → Type*} [∀ i, Countable (T i)] [∀ i, Nonempty (T i)]
      (Z : ∀ i, T i → Ω → ℝ) (σ : ι → ℝ),
      (∀ i ∈ I, IsGaussianProcess (Z i) P) → (∀ i ∈ I, 0 < σ i) →
      (∀ i ∈ I, ∀ t, Var[Z i t; P] ≤ σ i ^ 2) →
      (∀ i ∈ I, ∀ᵐ ω ∂P, BddAbove (range fun t => |Z i t ω|)) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (⨆ t, |Z i t ω|)) ∂P ≤
        K * (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (⨆ t, |Z i t ω|) ∂P) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) * I.sup fun i => ENNReal.ofReal (σ i)) := by
  obtain ⟨K, h⟩ := exists_lintegral_sup_le_of_tail'
  refine ⟨K, fun {Ω} _ P _ {ι} I {T} _ _ Z σ hZ hσ hvar hbdd => ?_⟩
  exact h P I (fun i ω => ⨆ t, |Z i t ω|) (fun i => ∫ ω, ⨆ t, |Z i t ω| ∂P)
    (fun i => ENNReal.ofReal (σ i))
    (fun i hi => (BorellTIS.integrable_iSup_abs_of_ae_bddAbove (hZ i hi) (hvar i hi)
      (hbdd i hi)).aemeasurable)
    fun i hi x hx => measure_lt_abs_iSup_abs_sub_integral_le_subGaussianTail (hZ i hi) (hσ i hi)
      (hvar i hi) (hbdd i hi) hx

end EmpiricalProcess
