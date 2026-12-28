/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EssentialSupremum
import EmpiricalProcess.BernoulliProcess.LaplaceCountable

/-!
# Concentration for the essential supremum of an arbitrary Bernoulli family

This is a locally derived essential-supremum extension of Bednorz and Latała
(2014), *On the boundedness of Bernoulli processes*, Ann. Math. 180, pp. 1167
and 1176, Theorem 2.5. A measurable real AE upper envelope is structural
finiteness, not an assumed integrability or concentration conclusion.
Countable measurable-union extraction constructs a countable subfamily and
the existing native countable-family theorem applies to that subfamily.

The original family need not be countable or jointly measurable. All means,
exponential integrals and event probabilities concern a real essential least
upper bound, or an AE-equivalent representative. No equality with an arbitrary
uncountable pointwise supremum is asserted. The paper's median constants are
`4` and `16`; Laplace `4` and mean-tail `16` are existing proved refinements,
not optimality assertions.
-/

namespace EmpiricalProcess.BernoulliProcess

open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I τ : Type*}

private theorem essential_subfamily (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W) :
    ∃ C : Set τ, C.Countable ∧ t0 ∈ C ∧
      W =ᵐ[signFamilyMeasure I] seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t) ∧
      ∀ᵐ ω ∂signFamilyMeasure I,
        BddAbove (Set.range fun t : C ↦ a t + signSeriesOn e (y t) ω) := by
  obtain ⟨C, S, hC, ht0, _, hS, hSR, _⟩ := exists_measurable_isAEEssSup
    (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω)
    (fun t ↦ measurable_const.add (measurable_signSeriesOn e (y t))) t0 U hU hbound
  have : Countable C := hC.to_subtype
  refine ⟨C, hC, ht0, (hW.ae_eq hS).trans hSR, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun t : C ↦ hbound t)] with ω hω
  refine ⟨U ω, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hω t

private theorem measureReal_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hfg : f =ᵐ[μ] g) (p : ℝ → Prop) :
    μ.real {ω | p (f ω)} = μ.real {ω | p (g ω)} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hfg] with ω hω
  simp only [hω]

/-- Proper integrability of ANY representative of the arbitrary-family
essential supremum. This locally derived form of Bednorz–Latała (2014),
Theorem 2.5, p. 1176, uses a structural real AE envelope and derives the
countable representing subfamily; it does not assume an integrable supremum. -/
theorem integrable_seriesEssentialSupOn (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W) :
    Integrable W (signFamilyMeasure I) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  exact (integrable_seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd (fun t ↦ hy2 t) (fun t ↦ hyσ t)).congr hWR.symm

/-- Proper centered exponential integrability and Laplace bound with constant
`4` for any representative of the arbitrary-family essential supremum.
This is a derived essential-supremum extension of Bednorz–Latała (2014),
Theorem 2.5, p. 1176; the displayed constant is an existing refinement. -/
theorem integral_exp_mul_seriesEssentialSupOn_sub_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W)
    (l : ℝ) :
    Integrable (fun ω ↦ exp (l * (W ω - ∫ ω', W ω' ∂signFamilyMeasure I)))
      (signFamilyMeasure I) ∧
    ∫ ω, exp (l * (W ω - ∫ ω', W ω' ∂signFamilyMeasure I)) ∂signFamilyMeasure I ≤
      exp (4 * l ^ 2 * σ ^ 2) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  let R := seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t)
  have h := integral_exp_mul_seriesShiftedSupOn_sub_le e (fun t : C ↦ a t)
    (fun t : C ↦ y t) hbdd (fun t ↦ hy2 t) (fun t ↦ hyσ t) l
  have hm : (∫ ω, W ω ∂signFamilyMeasure I) = ∫ ω, R ω ∂signFamilyMeasure I :=
    integral_congr_ae hWR
  rw [hm]
  have heq : (fun ω ↦ exp (l * (W ω - ∫ ω', R ω' ∂signFamilyMeasure I)))
      =ᵐ[signFamilyMeasure I]
      (fun ω ↦ exp (l * (R ω - ∫ ω', R ω' ∂signFamilyMeasure I))) := by
    filter_upwards [hWR] with ω hω
    rw [hω]
  exact ⟨h.1.congr heq.symm, (integral_congr_ae heq).le.trans h.2⟩

/-- Existence of a measurable, properly integrable essential supremum with
proper centered exponential moments, for an arbitrary nonempty Bernoulli
family under structural finiteness and a uniform square radius. This is a
locally derived essential-supremum form of Bednorz–Latała (2014), pp. 1167
and 1176, Theorem 2.5, rather than an unqualified pointwise-supremum assertion. -/
theorem exists_seriesEssentialSupOn (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    ∃ W : (I → Bool) → ℝ, Measurable W ∧
      IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W ∧
      Integrable W (signFamilyMeasure I) ∧ ∀ l : ℝ,
        Integrable (fun ω ↦ exp (l * (W ω - ∫ ω', W ω' ∂signFamilyMeasure I)))
          (signFamilyMeasure I) ∧
        ∫ ω, exp (l * (W ω - ∫ ω', W ω' ∂signFamilyMeasure I)) ∂signFamilyMeasure I ≤
          exp (4 * l ^ 2 * σ ^ 2) := by
  obtain ⟨_, W, _, _, hm, hW, _, _⟩ := exists_measurable_isAEEssSup
    (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω)
    (fun t ↦ measurable_const.add (measurable_signSeriesOn e (y t))) t0 U hU hbound
  exact ⟨W, hm, hW, integrable_seriesEssentialSupOn e a y t0 U hU hbound hy2 hyσ W hW,
    fun l ↦ integral_exp_mul_seriesEssentialSupOn_sub_le e a y t0 U hU hbound hy2 hyσ W hW l⟩

/-- Upper mean-centered tail for any representative of an arbitrary-family
essential supremum. This derived form of Bednorz–Latała (2014), Theorem 2.5,
p. 1176, retains the existing proved denominator `16`. -/
theorem measureReal_seriesEssentialSupOn_sub_ge_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W) :
    (signFamilyMeasure I).real {ω | u ≤ W ω - ∫ ω', W ω' ∂signFamilyMeasure I} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  let R := seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t)
  have hm : (∫ ω, W ω ∂signFamilyMeasure I) = ∫ ω, R ω ∂signFamilyMeasure I :=
    integral_congr_ae hWR
  rw [hm, measureReal_of_ae_eq hWR (fun z ↦ u ≤ z - ∫ ω, R ω ∂signFamilyMeasure I)]
  exact measureReal_seriesShiftedSupOn_sub_ge_le e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd hσ hu (fun t ↦ hy2 t) (fun t ↦ hyσ t)

/-- Lower mean-centered essential-supremum tail, a locally derived form of
Bednorz–Latała (2014), Theorem 2.5, p. 1176, with denominator `16`. -/
theorem measureReal_seriesEssentialSupOn_sub_le_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W) :
    (signFamilyMeasure I).real {ω | W ω - ∫ ω', W ω' ∂signFamilyMeasure I ≤ -u} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  let R := seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t)
  have hm : (∫ ω, W ω ∂signFamilyMeasure I) = ∫ ω, R ω ∂signFamilyMeasure I :=
    integral_congr_ae hWR
  rw [hm, measureReal_of_ae_eq hWR (fun z ↦ z - ∫ ω, R ω ∂signFamilyMeasure I ≤ -u)]
  exact measureReal_seriesShiftedSupOn_sub_le_le e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd hσ hu (fun t ↦ hy2 t) (fun t ↦ hyσ t)

/-- Two-sided mean-centered essential-supremum tail with denominator `16`,
derived from the countable form of Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measureReal_abs_seriesEssentialSupOn_sub_ge_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W) :
    (signFamilyMeasure I).real {ω | u ≤ |W ω - ∫ ω', W ω' ∂signFamilyMeasure I|} ≤
      2 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  let R := seriesShiftedSupOn e (fun t : C ↦ a t) (fun t : C ↦ y t)
  have hm : (∫ ω, W ω ∂signFamilyMeasure I) = ∫ ω, R ω ∂signFamilyMeasure I :=
    integral_congr_ae hWR
  rw [hm, measureReal_of_ae_eq hWR (fun z ↦ u ≤ |z - ∫ ω, R ω ∂signFamilyMeasure I|)]
  exact measureReal_abs_seriesShiftedSupOn_sub_ge_le e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd hσ hu (fun t ↦ hy2 t) (fun t ↦ hyσ t)

/-- The paper's median constants `4` and `16` for an arbitrary-family
essential-supremum representative, with its actual median half-probabilities.
This is a locally derived extension of Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measureReal_abs_seriesEssentialSupOn_sub_median_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ u m : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W)
    (hm₁ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | m ≤ W ω})
    (hm₂ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | W ω ≤ m}) :
    (signFamilyMeasure I).real {ω | u ≤ |W ω - m|} ≤ 4 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  rw [measureReal_of_ae_eq hWR (fun z ↦ u ≤ |z - m|)]
  exact measureReal_abs_seriesShiftedSupOn_sub_median_le e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd hσ hu (fun t ↦ hy2 t) (fun t ↦ hyσ t)
    (hm₁.trans_eq (measureReal_of_ae_eq hWR (fun z ↦ m ≤ z)))
    (hm₂.trans_eq (measureReal_of_ae_eq hWR (fun z ↦ z ≤ m)))

/-- Mean–median distance for any essential-supremum representative, derived
from the countable native form of Bednorz–Latała (2014), Theorem 2.5, p. 1176.
The explicit `sqrt(16σ² log2)` refines its universal-constant statement. -/
theorem abs_median_sub_integral_seriesEssentialSupOn_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ) (t0 : τ) (U : (I → Bool) → ℝ) (hU : Measurable U)
    (hbound : ∀ t, (fun ω ↦ a t + signSeriesOn e (y t) ω) ≤ᵐ[signFamilyMeasure I] U)
    {σ m : ℝ} (hσ : 0 < σ) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (W : (I → Bool) → ℝ)
    (hW : IsAEEssSup (signFamilyMeasure I) (fun t ω ↦ a t + signSeriesOn e (y t) ω) W)
    (hm₁ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | m ≤ W ω})
    (hm₂ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | W ω ≤ m}) :
    |m - ∫ ω, W ω ∂signFamilyMeasure I| ≤ √(16 * σ ^ 2 * Real.log 2) := by
  obtain ⟨C, hC, ht0, hWR, hbdd⟩ := essential_subfamily e a y t0 U hU hbound W hW
  have : Countable C := hC.to_subtype
  have : Nonempty C := ⟨⟨t0, ht0⟩⟩
  rw [integral_congr_ae hWR]
  exact abs_median_sub_integral_seriesShiftedSupOn_le e (fun t : C ↦ a t) (fun t : C ↦ y t)
    hbdd hσ (fun t ↦ hy2 t) (fun t ↦ hyσ t)
    (hm₁.trans_eq (measureReal_of_ae_eq hWR (fun z ↦ m ≤ z)))
    (hm₂.trans_eq (measureReal_of_ae_eq hWR (fun z ↦ z ≤ m)))

end EmpiricalProcess.BernoulliProcess
