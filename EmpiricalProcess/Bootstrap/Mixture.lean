/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Uniform laws on finite index sets

For a map `f : W → B` from a finite type, `unifLaw f` is the law of `f w` when `w` is drawn
uniformly from `W`, i.e. the finite mixture `(card W)⁻¹ ∑_w δ_{f w}` of point masses. Conditionally
on the data, the law of a bootstrap statistic is of this form, with `W` the set of index vectors
of the resample (van der Vaart and Wellner 2023, §3.7.1, pp. 492–493).

## Main declarations

* `unifLaw f`: the measure `(card W)⁻¹ • ∑ w, dirac (f w)`.
* `isProbabilityMeasure_unifLaw`: it is a probability measure when `W` is nonempty.
* `integral_unifLaw`: `∫ g d(unifLaw f) = (card W)⁻¹ • ∑ w, g (f w)`.
* `charFun_unifLaw`: its characteristic function.
-/

namespace EmpiricalProcess

open MeasureTheory Complex
open scoped RealInnerProductSpace

variable {W B : Type*} [Fintype W] [MeasurableSpace B]

/-- The law of `f w` for `w` uniform on the finite type `W`: the mixture
`(card W)⁻¹ • ∑ w, dirac (f w)` of point masses. -/
noncomputable def unifLaw (f : W → B) : Measure B :=
  ((Fintype.card W : ENNReal)⁻¹) • ∑ w, Measure.dirac (f w)

theorem unifLaw_univ [Nonempty W] (f : W → B) : unifLaw f Set.univ = 1 := by
  simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- `unifLaw f` is a probability measure when `W` is nonempty. -/
theorem isProbabilityMeasure_unifLaw [Nonempty W] (f : W → B) :
    IsProbabilityMeasure (unifLaw f) :=
  ⟨unifLaw_univ f⟩

/-- **Integral against a uniform law**: `∫ g d(unifLaw f) = (card W)⁻¹ • ∑ w, g (f w)`, for every
function `g` (point masses need only measurable singletons). -/
theorem integral_unifLaw [MeasurableSingletonClass B] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (f : W → B) (g : B → G) :
    ∫ x, g x ∂unifLaw f = (Fintype.card W : ℝ)⁻¹ • ∑ w, g (f w) := by
  have hint : ∀ w ∈ (Finset.univ : Finset W), Integrable g (Measure.dirac (f w)) := fun w _ =>
    (integrable_const (g (f w))).congr (ae_eq_dirac g).symm
  rw [unifLaw, integral_smul_measure, integral_finsetSum_measure hint]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The characteristic function of a uniform law on a real inner product space. -/
theorem charFun_unifLaw {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (f : W → B) (t : B) :
    charFun (unifLaw f) t = (Fintype.card W : ℂ)⁻¹ * ∑ w, exp (⟪f w, t⟫ * I) := by
  rw [charFun_apply, integral_unifLaw, Complex.real_smul]
  push_cast
  rfl

end EmpiricalProcess
