/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Reduction
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The bounded difference inequality

van der Vaart and Wellner (2023), §2.15.1 "Bounded Difference Inequality" (printed pp. 364–366).

## Main results

* `BoundedDifference.integral_exp_mul_sub_le`, `BoundedDifference.hasSubgaussianMGF`: the Laplace
  transform bound `E e^{λ(T − ET)} ≤ exp(λ² ∑ cᵢ²/8)` in the proof of **Proposition 2.15.3**
  (p. 365), for a measurable `T` on a finite product `∏ᵢ Eᵢ` of probability spaces (heterogeneous
  coordinate spaces) with bounded differences `cᵢ` (2.15.2).
* `BoundedDifference.measureReal_sub_integral_ge_le`, `measureReal_sub_integral_le_neg_le`:
  **Proposition 2.15.3** (McDiarmid's inequality), both tails, on the product space;
  `measureReal_abs_sub_integral_ge_le` the two-sided bound.
* `BoundedDifference.measureReal_comp_sub_integral_ge_le`: Proposition 2.15.3 for independent
  random variables `X₁, …, Xₙ` on an arbitrary probability space, as in the book.
* `BoundedDifference.measureReal_abs_iSup_empProc_sub_ge_le`,
  `measureReal_abs_iSup_abs_empProc_sub_ge_le`: **Theorem 2.15.1** (p. 365) for countable classes:
  if `f(x) − f(x') ≤ c` for all `f ∈ F` and `x, x'`, then `sup_F 𝔾ₙ f` and `‖𝔾ₙ‖_F` satisfy
  `Pⁿ(|Z − EZ| ≥ t) ≤ 2 exp(−2t²/c²)` (the book: `c = 1`);
  `measure_integral_iSup_empProc_add_lt_le` the one-sided form
  `Pⁿ(sup_F 𝔾ₙ f > E sup_F 𝔾ₙ f + ct) ≤ e^{−2t²}` for every `n` and `c ≥ 0`.
* `BoundedDifference.HasBoundedDifferences.abs_sub_le_sum`: a function with bounded differences
  `cᵢ` has oscillation at most `∑ cᵢ` (used for integrability).

Problem 2.15.2 (Hoeffding's lemma, p. 375) is Mathlib's `hasSubgaussianMGF_of_mem_Icc`, which is
used here for the one-coordinate step.

## Proof

The book's proof uses the Doob martingale `Tᵢ = E(T | X₁..Xᵢ) − E(T | X₁..X_{i−1})`. Here the
same argument is run as an induction on the number of coordinates through the product structure:
writing `x = (x₀, y)`, the function `g(x₀) = ∫ T(x₀, y) dy` has range at most `c₀` (Hoeffding's
lemma applies to it) and, for each `x₀`, `y ↦ T(x₀, y)` has bounded differences
`(c₁, …, c_{n−1})` (induction hypothesis). This avoids conditional expectations; no
measurability beyond measurability of `T` is needed.

## Deviations and conventions (the library's own)

* Bounded differences (2.15.2) are encoded as `HasBoundedDifferences T c`: `|T x − T y| ≤ cᵢ`
  whenever `x` and `y` agree off coordinate `i`. This is (2.15.2) for every `x`, not almost
  every `x`; the almost-everywhere form of Proposition 2.15.3 is
  `EmpiricalProcess.Maximal.BoundedDifferenceAE`.
* The coordinates are indexed by `Fin n`.
* Theorem 2.15.1 is proved here for countable classes, where the suprema are measurable and
  `E* = E`. The book's version for arbitrary classes, through measurable covers (Problem 2.15.1,
  `EmpiricalProcess.Probability.BoundedDifferenceCover`) and the almost-everywhere form of
  Proposition 2.15.3, is `EmpiricalProcess.Maximal.BoundedDifferenceOuter`; the hypothesis
  `BoundedDifferenceSupBound` of `EmpiricalProcess.Statistics.ModelSelection` (stated for all
  classes, with outer expectations) is discharged in
  `EmpiricalProcess.Maximal.BoundedDifferenceSupBound`. Its countable-class case is also
  `EmpiricalProcess.ModelSelectionConcentration.boundedDifferenceSupBound_countable`.
* The range condition of Theorem 2.15.1 is `f x − f x' ≤ c` for a general `c` (book: `c = 1`).
  The two-sided statements assume `n ≥ 1` and `c > 0`, which their proofs use; the one-sided
  `measure_integral_iSup_empProc_add_lt_le` holds for every `n` and `c ≥ 0`.
-/

namespace EmpiricalProcess.BoundedDifference

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

universe u

/-! ### Bounded differences -/

section Defs

variable {n : ℕ} {E : Fin n → Type u}

/-- The bounded difference condition (2.15.2) (p. 365): changing the `i`-th coordinate changes
`T` by at most `c i`. Encoded with pairs of points that agree off coordinate `i`. -/
def HasBoundedDifferences (T : (∀ i, E i) → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ i (x y : ∀ i, E i), (∀ j, j ≠ i → x j = y j) → |T x - T y| ≤ c i

theorem HasBoundedDifferences.nonneg {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ}
    (hc : HasBoundedDifferences T c) (x : ∀ i, E i) (i : Fin n) : 0 ≤ c i :=
  le_trans (abs_nonneg _) (hc i x x fun _ _ => rfl)

theorem HasBoundedDifferences.neg {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ}
    (hc : HasBoundedDifferences T c) : HasBoundedDifferences (fun x => -T x) c := by
  intro i x y h
  rw [show -T x - -T y = -(T x - T y) by ring, abs_neg]
  exact hc i x y h

end Defs

section Insert

variable {n : ℕ} {E : Fin (n + 1) → Type u}

/-- Inserting the same first coordinate into tuples that agree off `j` gives tuples that agree
off `succAbove 0 j`. -/
theorem insertNth_agree {a : E 0} {y y' : ∀ j, E (Fin.succAbove 0 j)} {j : Fin n}
    (h : ∀ k, k ≠ j → y k = y' k) :
    ∀ k, k ≠ Fin.succAbove 0 j → Fin.insertNth 0 a y k = Fin.insertNth 0 a y' k := by
  intro k hk
  rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k', rfl⟩
  · simp
  · simp only [Fin.insertNth_apply_succAbove]
    exact h k' fun h' => hk (by rw [h'])

/-- Inserting different first coordinates into the same tuple gives tuples that agree off `0`. -/
theorem insertNth_agree_zero (a a' : E 0) (y : ∀ j, E (Fin.succAbove 0 j)) :
    ∀ k, k ≠ 0 → Fin.insertNth 0 a y k = Fin.insertNth 0 a' y k := by
  intro k hk
  rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k', rfl⟩
  · exact absurd rfl hk
  · simp only [Fin.insertNth_apply_succAbove]

theorem HasBoundedDifferences.insertNth {T : (∀ i, E i) → ℝ} {c : Fin (n + 1) → ℝ}
    (hc : HasBoundedDifferences T c) (a : E 0) :
    HasBoundedDifferences (fun y : ∀ j, E (Fin.succAbove 0 j) => T (Fin.insertNth 0 a y))
      (fun j => c (Fin.succAbove 0 j)) :=
  fun _ _ _ h => hc _ _ _ (insertNth_agree h)

end Insert

/-- A function with bounded differences `cᵢ` has oscillation at most `∑ᵢ cᵢ`. -/
theorem HasBoundedDifferences.abs_sub_le_sum :
    ∀ {n : ℕ} {E : Fin n → Type u} {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ},
      HasBoundedDifferences T c → ∀ x y, |T x - T y| ≤ ∑ i, c i
  | 0, E, T, c, _, x, y => by
    rw [Subsingleton.elim x y]; simp
  | n + 1, E, T, c, hc, x, y => by
    have hx := Fin.insertNth_self_removeNth 0 x
    have hy := Fin.insertNth_self_removeNth 0 y
    have h1 : |T (Fin.insertNth 0 (x 0) (Fin.removeNth 0 x)) -
        T (Fin.insertNth 0 (y 0) (Fin.removeNth 0 x))| ≤ c 0 :=
      hc 0 _ _ (insertNth_agree_zero _ _ _)
    have h2 := HasBoundedDifferences.abs_sub_le_sum (hc.insertNth (y 0))
      (Fin.removeNth 0 x) (Fin.removeNth 0 y)
    rw [hx, hy] at *
    rw [Fin.sum_univ_succAbove _ 0]
    calc |T x - T y| ≤ |T x - T (Fin.insertNth 0 (y 0) (Fin.removeNth 0 x))| +
          |T (Fin.insertNth 0 (y 0) (Fin.removeNth 0 x)) - T y| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [hy] at h2
        exact add_le_add (by rw [hx] at h1; exact h1) h2

/-! ### The Laplace transform bound -/

section Laplace

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- A measurable function bounded by `C` is integrable for a finite measure, and so is
`exp (t (T − m))`. -/
private theorem integrable_exp_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : α → ℝ} (hT : Measurable T) {C : ℝ} (hC : ∀ x, |T x| ≤ C)
    (t m : ℝ) : Integrable (fun x => exp (t * (T x - m))) μ := by
  refine (integrable_const (exp (|t| * (C + |m|)))).mono'
    ((measurable_const.mul (hT.sub measurable_const)).exp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hC x) le_rfl)

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : α → ℝ} (hT : Measurable T) {C : ℝ} (hC : ∀ x, |T x| ≤ C) :
    Integrable T μ :=
  (integrable_const C).mono' hT.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- A function with bounded differences is bounded (the coordinate spaces are nonempty). -/
theorem HasBoundedDifferences.exists_abs_le (P : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (P i)] {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ}
    (hc : HasBoundedDifferences T c) : ∃ C, ∀ x, |T x| ≤ C := by
  have : ∀ i, Nonempty (E i) := fun i => nonempty_of_isProbabilityMeasure (P i)
  let x₀ : ∀ i, E i := fun i => Classical.arbitrary _
  refine ⟨|T x₀| + ∑ i, c i, fun x => ?_⟩
  have := hc.abs_sub_le_sum x x₀
  calc |T x| = |(T x - T x₀) + T x₀| := by ring_nf
    _ ≤ |T x - T x₀| + |T x₀| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Proposition 2.15.3** (p. 365), the Laplace transform bound of its proof: for a measurable
`T` on a finite product of probability spaces with bounded differences `cᵢ`,
`E e^{λ(T − ET)} ≤ exp(λ² ∑ᵢ cᵢ²/8)` for every real `λ`. -/
theorem integral_exp_mul_sub_le :
    ∀ {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)] (P : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (P i)] {T : (∀ i, E i) → ℝ}, Measurable T →
      ∀ {c : Fin n → ℝ}, HasBoundedDifferences T c → ∀ t : ℝ,
      ∫ x, exp (t * (T x - ∫ y, T y ∂Measure.pi P)) ∂Measure.pi P ≤
        exp (t ^ 2 * (∑ i, c i ^ 2) / 8)
  | 0, E, _, P, _, T, _, c, _, t => by
    have h : ∀ x : ∀ i, E i, T x - ∫ y, T y ∂Measure.pi P = 0 := fun x => by
      have : (fun y => T y) = fun _ => T x := funext fun y => by rw [Subsingleton.elim y x]
      rw [this, integral_const]; simp
    simp [h]
  | n + 1, E, _, P, _, T, hT, c, hc, t => by
    classical
    set ν := Measure.pi fun j => P (Fin.succAbove 0 j)
    have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
    have hmp := (measurePreserving_piFinSuccAbove P 0).symm
    set e := MeasurableEquiv.piFinSuccAbove E 0
    obtain ⟨C, hC⟩ := hc.exists_abs_le P
    have he : ∀ p : E 0 × ∀ j, E (Fin.succAbove 0 j), e.symm p = Fin.insertNth 0 p.1 p.2 :=
      fun p => rfl
    have hTe : Measurable fun p => T (e.symm p) := hT.comp e.symm.measurable
    have hT' : ∀ a, Measurable fun y => T (Fin.insertNth 0 a y) := fun a =>
      hTe.comp measurable_prodMk_left
    set g : E 0 → ℝ := fun a => ∫ y, T (Fin.insertNth 0 a y) ∂ν with hg
    have hgm : Measurable g := by
      have := hTe.stronglyMeasurable.integral_prod_right' (ν := ν)
      exact this.measurable
    -- the integral of `T` is the integral of `g`
    have hint : ∫ y, T y ∂Measure.pi P = ∫ a, g a ∂(P 0) := by
      rw [← hmp.integral_comp' (g := T),
        integral_prod _ (integrable_of_abs_le hTe fun p => hC _)]
      rfl
    -- `g` has range at most `c 0`
    have hrange : ∀ a a', g a - g a' ≤ c 0 := fun a a' => by
      simp only [hg]
      rw [← integral_sub (integrable_of_abs_le (hT' a) fun y => hC _)
        (integrable_of_abs_le (hT' a') fun y => hC _)]
      calc ∫ y, (T (Fin.insertNth 0 a y) - T (Fin.insertNth 0 a' y)) ∂ν ≤ ∫ _y, c 0 ∂ν :=
            integral_mono (((integrable_of_abs_le (hT' a) fun y => hC _).sub
              (integrable_of_abs_le (hT' a') fun y => hC _)))
              (integrable_const _) fun y =>
              (le_abs_self _).trans (hc 0 _ _ (insertNth_agree_zero _ _ _))
        _ = c 0 := by rw [integral_const, probReal_univ, one_smul]
    have : Nonempty (E 0) := nonempty_of_isProbabilityMeasure (P 0)
    have hgC : ∀ a, |g a| ≤ C := fun a => by
      simp only [hg]
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := C)
        (f := fun y => T (Fin.insertNth 0 a y))
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact hC (Fin.insertNth 0 a y))
      rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
    have hbdd : BddBelow (range g) := ⟨-C, by
      rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hgC a)).1⟩
    set L := ⨅ a, g a
    have hIcc : ∀ a, g a ∈ Icc L (L + c 0) := fun a => by
      refine ⟨ciInf_le hbdd a, ?_⟩
      have : g a - c 0 ≤ L := le_ciInf fun a' => by linarith [hrange a a']
      linarith
    have hne : ∀ i, Nonempty (E i) := fun i => nonempty_of_isProbabilityMeasure (P i)
    have hc0 : 0 ≤ c 0 := hc.nonneg (fun i => Classical.arbitrary _) 0
    -- Hoeffding's lemma for `g`
    have hH := hasSubgaussianMGF_of_mem_Icc (μ := P 0) hgm.aemeasurable
      (Filter.Eventually.of_forall hIcc)
    have hmgf := hH.mgf_le t
    simp only [mgf] at hmgf
    have hpar : (((‖L + c 0 - L‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 = t ^ 2 * c 0 ^ 2 / 8 := by
      simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
        Real.norm_eq_abs, abs_of_nonneg hc0, NNReal.coe_ofNat]
      ring
    rw [hpar] at hmgf
    -- the induction hypothesis on each section
    have hIH : ∀ a, ∫ y, exp (t * (T (Fin.insertNth 0 a y) - g a)) ∂ν ≤
        exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) := fun a => by
      have h := integral_exp_mul_sub_le (fun j => P (Fin.succAbove 0 j)) (hT' a)
        (hc.insertNth a) t
      convert h using 1
    set m := ∫ y, T y ∂Measure.pi P
    rw [← hmp.integral_comp' (g := fun x => exp (t * (T x - m))),
      integral_prod _ (integrable_exp_of_abs_le hTe (fun p => hC _) t m)]
    have hsplit : ∀ a, ∫ y, exp (t * (T (e.symm (a, y)) - m)) ∂ν =
        exp (t * (g a - m)) * ∫ y, exp (t * (T (Fin.insertNth 0 a y) - g a)) ∂ν := fun a => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [he]
      rw [← exp_add]; ring_nf
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun a =>
      hsplit a))) ?_
    calc ∫ a, exp (t * (g a - m)) * ∫ y, exp (t * (T (Fin.insertNth 0 a y) - g a)) ∂ν ∂(P 0)
        ≤ ∫ a, exp (t * (g a - m)) * exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) ∂(P 0) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => ?_)
            ((integrable_exp_of_abs_le hgm hgC t m).mul_const _)
            (Filter.Eventually.of_forall fun a => ?_)
          · exact mul_nonneg (exp_pos _).le (integral_nonneg fun y => (exp_pos _).le)
          · exact mul_le_mul_of_nonneg_left (hIH a) (exp_pos _).le
      _ = (∫ a, exp (t * (g a - m)) ∂(P 0)) *
            exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) := integral_mul_const _ _
      _ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) := by
          gcongr
          rw [hint]; exact hmgf
      _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [← exp_add, Fin.sum_univ_succAbove _ 0]; ring_nf

variable (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]

/-- **Proposition 2.15.3** (p. 365) in sub-Gaussian form: `T − ET` has a sub-Gaussian moment
generating function with variance proxy `∑ᵢ cᵢ²/4`. -/
theorem hasSubgaussianMGF {T : (∀ i, E i) → ℝ} (hT : Measurable T) {c : Fin n → ℝ}
    (hc : HasBoundedDifferences T c) :
    HasSubgaussianMGF (fun x => T x - ∫ y, T y ∂Measure.pi P)
      (∑ i, c i ^ 2 / 4).toNNReal (Measure.pi P) where
  integrable_exp_mul t := by
    obtain ⟨C, hC⟩ := hc.exists_abs_le P
    exact integrable_exp_of_abs_le hT hC t _
  mgf_le t := by
    have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
    simp only [mgf, Real.coe_toNNReal _ hS]
    refine (integral_exp_mul_sub_le P hT hc t).trans (le_of_eq ?_)
    congr 1
    rw [← Finset.sum_div]; ring

/-- **Proposition 2.15.3** (p. 365, McDiarmid's inequality), upper tail:
`P(T − ET ≥ t) ≤ exp(−2t²/∑ᵢ cᵢ²)` for `t ≥ 0`. (When `∑ cᵢ² = 0` the right side is `1`.) -/
theorem measureReal_sub_integral_ge_le {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : HasBoundedDifferences T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  refine ((hasSubgaussianMGF P hT hc).measure_ge_le ht).trans (le_of_eq ?_)
  have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
  rw [Real.coe_toNNReal _ hS, ← Finset.sum_div]
  congr 1
  rcases eq_or_ne (∑ i, c i ^ 2) 0 with h | h
  · simp [h]
  · field_simp; ring

/-- **Proposition 2.15.3** (p. 365), lower tail: `P(T − ET ≤ −t) ≤ exp(−2t²/∑ᵢ cᵢ²)`. -/
theorem measureReal_sub_integral_le_neg_le {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : HasBoundedDifferences T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  refine le_trans (le_of_eq ?_) (measureReal_sub_integral_ge_le P hT.neg hc.neg ht)
  congr 1
  ext x
  simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg]
  constructor <;> intro h <;> linarith

/-- **Proposition 2.15.3** (p. 365), two-sided: `P(|T − ET| ≥ t) ≤ 2 exp(−2t²/∑ᵢ cᵢ²)`. -/
theorem measureReal_abs_sub_integral_ge_le {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : HasBoundedDifferences T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | t ≤ |T x - ∫ y, T y ∂Measure.pi P|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hsub : {x | t ≤ |T x - ∫ y, T y ∂Measure.pi P|} ⊆
      {x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ∪ {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  calc _ ≤ (Measure.pi P).real ({x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ∪
        {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (measureReal_sub_integral_ge_le P hT hc ht)
          (measureReal_sub_integral_le_neg_le P hT hc ht)

end Laplace

/-- **Proposition 2.15.3** (p. 365) for independent random variables: if `X₁, …, Xₙ` are
independent random elements of measurable spaces `Eᵢ` on a probability space and `T` is a
measurable function with bounded differences `cᵢ`, then
`P(T(X) − E T(X) ≥ t) ≤ exp(−2t²/∑ᵢ cᵢ²)` for `t ≥ 0`. -/
theorem measureReal_comp_sub_integral_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
    {X : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {T : (∀ i, E i) → ℝ} (hT : Measurable T) {c : Fin n → ℝ} (hc : HasBoundedDifferences T c)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ T (fun i => X i ω) - ∫ ω', T (fun i => X i ω') ∂μ} ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hY : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
  have : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  have h := measureReal_sub_integral_ge_le (fun i => μ.map (X i)) hT hc ht
  rw [← hmap] at h
  have hint : ∫ y, T y ∂μ.map (fun ω i => X i ω) = ∫ ω, T (fun i => X i ω) ∂μ :=
    integral_map hY.aemeasurable hT.aestronglyMeasurable
  rw [hint] at h
  have hmeas : MeasurableSet {x : ∀ i, E i | t ≤ T x - ∫ ω, T (fun i => X i ω) ∂μ} :=
    measurableSet_le measurable_const (hT.sub measurable_const)
  rw [measureReal_def, Measure.map_apply hY hmeas] at h
  exact h

/-! ### Theorem 2.15.1: the empirical process -/

section Sup

variable {n : ℕ} {E : Fin n → Type u}

/-- A supremum of functions with common bounded differences `cᵢ`, uniformly bounded above, has
bounded differences `cᵢ`. -/
theorem hasBoundedDifferences_ciSup {ι : Type*} {φ : ι → (∀ i, E i) → ℝ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hφ : ∀ k, HasBoundedDifferences (φ k) c) {B : ℝ}
    (hB : ∀ k x, φ k x ≤ B) :
    HasBoundedDifferences (fun x => ⨆ k, φ k x) c := by
  intro i x y h
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : ∀ z : ∀ i, E i, (⨆ k, φ k z) = 0 := fun z => Real.iSup_of_isEmpty _
    simp only [h0, sub_self, abs_zero]
    exact hc i
  have hbx : BddAbove (range fun k => φ k x) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k x⟩
  have hby : BddAbove (range fun k => φ k y) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k y⟩
  have h1 : (⨆ k, φ k x) ≤ (⨆ k, φ k y) + c i := ciSup_le fun k => by
    have := (abs_le.1 (hφ k i x y h)).2
    linarith [le_ciSup hby k]
  have h2 : (⨆ k, φ k y) ≤ (⨆ k, φ k x) + c i := ciSup_le fun k => by
    have := (abs_le.1 (hφ k i x y h)).1
    linarith [le_ciSup hbx k]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem HasBoundedDifferences.abs {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ}
    (hc : HasBoundedDifferences T c) : HasBoundedDifferences (fun x => |T x|) c :=
  fun i x y h => (abs_abs_sub_abs_le_abs_sub _ _).trans (hc i x y h)

end Sup

section EmpProc

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- A measurable function with range at most `c` is integrable, and `f x − P f ≤ c`. -/
private theorem sub_integral_le {f : 𝒳 → ℝ} (hf : Measurable f) {c : ℝ}
    (hr : ∀ x x', f x - f x' ≤ c) (x : 𝒳) : f x - ∫ z, f z ∂P ≤ c ∧ -c ≤ f x - ∫ z, f z ∂P := by
  have hfi : Integrable f P := integrable_of_abs_le hf (C := |f x| + c) fun z => by
    have h1 := hr z x; have h2 := hr x z
    rw [abs_le]; constructor <;> cases abs_le.1 (le_refl |f x|) <;> linarith [le_abs_self (f x),
      neg_abs_le (f x)]
  have hl : ∫ z, (f x - c) ∂P ≤ ∫ z, f z ∂P :=
    integral_mono (integrable_const _) hfi fun z => by have := hr x z; linarith
  have hu : ∫ z, f z ∂P ≤ ∫ z, (f x + c) ∂P :=
    integral_mono hfi (integrable_const _) fun z => by have := hr z x; linarith
  simp only [integral_const, probReal_univ, one_smul] at hl hu
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- The empirical process of a function with range at most `c` has bounded differences
`c/√n` in the sample. -/
theorem hasBoundedDifferences_empProc {f : 𝒳 → ℝ} {c : ℝ} (hr : ∀ x x', f x - f x' ≤ c) :
    HasBoundedDifferences (fun y : Fin n → 𝒳 => empProc P f y) (fun _ => c / √n) := by
  intro i x y h
  unfold empProc
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [show f (x i) - ∫ z, f z ∂P - (f (y i) - ∫ z, f z ∂P) = f (x i) - f (y i) by ring,
      abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    show _ ≤ (√n)⁻¹ * c
    gcongr
    exact abs_le.2 ⟨by linarith [hr (y i) (x i)], hr (x i) (y i)⟩
  · intro j _ hj; rw [h j hj]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bounds `|𝔾ₙ f| ≤ √n c` for a measurable `f` with range at most `c`. -/
theorem abs_empProc_le {f : 𝒳 → ℝ} (hf : Measurable f) {c : ℝ} (hr : ∀ x x', f x - f x' ≤ c)
    (y : Fin n → 𝒳) : |empProc P f y| ≤ √n * c := by
  unfold empProc
  have hs : |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ n * c := by
    calc |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ ∑ i, |f (y i) - ∫ z, f z ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ =>
          abs_le.2 ⟨(sub_integral_le hf hr (y i)).2, (sub_integral_le hf hr (y i)).1⟩
      _ = n * c := by simp
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (√n)⁻¹ * |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ (√n)⁻¹ * (n * c) := by gcongr
    _ = √n * c := by
        rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

omit [IsProbabilityMeasure P] in
private theorem measurable_empProc' {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun y : Fin n → 𝒳 => empProc P f y := by
  unfold empProc
  have hsum : Measurable fun y : Fin n → 𝒳 => ∑ i, (f (y i) - ∫ z, f z ∂P) :=
    Finset.measurable_fun_sum _ fun i _ => (hf.comp (measurable_pi_apply i)).sub_const _
  exact hsum.const_mul (√(n : ℝ))⁻¹

private theorem sum_sq_div_sqrt (hn : 0 < n) (c : ℝ) :
    ∑ _i : Fin n, (c / √n) ^ 2 = c ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- **Theorem 2.15.1** (p. 365), the supremum, for a countable class: if every `f ∈ F` is
measurable with `f x − f x' ≤ c` (`c > 0`; the book: `c = 1`), then for `n ≥ 1`, `t ≥ 0`,
`Pⁿ(|sup_F 𝔾ₙ f − E sup_F 𝔾ₙ f| ≥ t) ≤ 2 exp(−2t²/c²)`. -/
theorem measureReal_abs_iSup_empProc_sub_ge_le {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {y | t ≤ |(⨆ g : F, empProc P (g : 𝒳 → ℝ) y) -
        ∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂Measure.pi fun _ : Fin n => P|} ≤
      2 * exp (-2 * t ^ 2 / c ^ 2) := by
  have : Countable F := hF.to_subtype
  have hT : Measurable fun y : Fin n → 𝒳 => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y :=
    Measurable.iSup fun g => measurable_empProc' (hFm g g.2)
  have hbd : HasBoundedDifferences (fun y : Fin n → 𝒳 => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
      (fun _ => c / √n) :=
    hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun g => hasBoundedDifferences_empProc (hr g g.2))
      (B := √n * c) fun g y => (le_abs_self _).trans (abs_empProc_le (hFm g g.2) (hr g g.2) y)
  have h := measureReal_abs_sub_integral_ge_le (fun _ : Fin n => P) hT hbd ht
  rwa [sum_sq_div_sqrt hn] at h

/-- **Theorem 2.15.1** (p. 365), the norm `‖𝔾ₙ‖_F = sup_F |𝔾ₙ f|`, for a countable class: under
the hypotheses of `measureReal_abs_iSup_empProc_sub_ge_le`,
`Pⁿ(|‖𝔾ₙ‖_F − E‖𝔾ₙ‖_F| ≥ t) ≤ 2 exp(−2t²/c²)`. -/
theorem measureReal_abs_iSup_abs_empProc_sub_ge_le {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {y | t ≤ |(⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) -
        ∫ y', (⨆ g : F, |empProc P (g : 𝒳 → ℝ) y'|) ∂Measure.pi fun _ : Fin n => P|} ≤
      2 * exp (-2 * t ^ 2 / c ^ 2) := by
  have : Countable F := hF.to_subtype
  have hT : Measurable fun y : Fin n → 𝒳 => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| :=
    Measurable.iSup fun g => continuous_abs.measurable.comp
      (measurable_empProc' (P := P) (n := n) (hFm g g.2))
  have hbd : HasBoundedDifferences (fun y : Fin n → 𝒳 => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|)
      (fun _ => c / √n) :=
    hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun g => (hasBoundedDifferences_empProc (hr g g.2)).abs)
      (B := √n * c) fun g y => abs_empProc_le (hFm g g.2) (hr g g.2) y
  have h := measureReal_abs_sub_integral_ge_le (fun _ : Fin n => P) hT hbd ht
  rwa [sum_sq_div_sqrt hn] at h

/-- **Theorem 2.15.1** (p. 365), one-sided, for a countable class and in the shape of the
hypothesis `BoundedDifferenceSupBound` of `EmpiricalProcess.Statistics.ModelSelection` (there
stated for every class with outer expectations): if every `f ∈ F` is measurable with
`f x − f x' ≤ c` (`c ≥ 0`), then for every `n` and `t ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f > E sup_F 𝔾ₙ f + c t) ≤ e^{−2t²}`. -/
theorem measure_integral_iSup_empProc_add_lt_le {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 ≤ c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂Measure.pi fun _ : Fin n => P) + c * t <
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤ ENNReal.ofReal (exp (-2 * t ^ 2)) := by
  have : Countable F := hF.to_subtype
  set T : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hTdef
  have hT : Measurable T := Measurable.iSup fun g => measurable_empProc' (hFm g g.2)
  have hbd : HasBoundedDifferences T (fun _ => c / √n) :=
    hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun g => hasBoundedDifferences_empProc (hr g g.2))
      (B := √n * c) fun g y => (le_abs_self _).trans (abs_empProc_le (hFm g g.2) (hr g g.2) y)
  set m := ∫ y, T y ∂Measure.pi fun _ : Fin n => P
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: the sample space is a point and the event is empty
    subst hn
    have hconst : ∀ y : Fin 0 → 𝒳, T y = m := fun y => by
      have h0 : ∀ y' : Fin 0 → 𝒳, T y' = T y := fun y' => by rw [Subsingleton.elim y' y]
      show T y = ∫ y', T y' ∂Measure.pi fun _ : Fin 0 => P
      rw [integral_congr_ae (Filter.Eventually.of_forall h0), integral_const, probReal_univ,
        one_smul]
    refine le_trans (le_of_eq ?_) bot_le
    refine measure_eq_zero_iff_ae_notMem.2 (Filter.Eventually.of_forall fun y hy => ?_)
    simp only [mem_ofPred_eq] at hy
    change m + _ < T y at hy
    rw [hconst y] at hy
    nlinarith [mul_nonneg hc ht]
  rcases hc.eq_or_lt with hc0 | hcpos
  · -- `c = 0`: `T` is constant
    subst hc0
    have hosc := hbd.abs_sub_le_sum
    have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure P
    have hconst : ∀ y, T y = m := fun y => by
      have h0 : ∀ y', T y' = T y := fun y' => by
        have := hosc y' y; simp at this; linarith [abs_nonneg (T y' - T y)]
      show T y = ∫ y', T y' ∂Measure.pi fun _ : Fin n => P
      rw [integral_congr_ae (Filter.Eventually.of_forall h0), integral_const, probReal_univ,
        one_smul]
    refine le_trans (le_of_eq ?_) bot_le
    refine measure_eq_zero_iff_ae_notMem.2 (Filter.Eventually.of_forall fun y hy => ?_)
    simp only [mem_ofPred_eq] at hy
    change m + _ < T y at hy
    rw [hconst y] at hy
    linarith
  have h := measureReal_sub_integral_ge_le (fun _ : Fin n => P) hT hbd
    (mul_nonneg hcpos.le ht)
  rw [sum_sq_div_sqrt hn, mul_pow, show -2 * (c ^ 2 * t ^ 2) / c ^ 2 = -2 * t ^ 2 by
    field_simp] at h
  have hmeas : MeasurableSet {y | t * c ≤ T y - m} :=
    measurableSet_le measurable_const (hT.sub measurable_const)
  calc (Measure.pi fun _ : Fin n => P) {y | m + c * t < T y}
      ≤ (Measure.pi fun _ : Fin n => P) {y | c * t ≤ T y - m} :=
        measure_mono fun y hy => by simp only [mem_ofPred_eq] at hy ⊢; linarith
    _ = ENNReal.ofReal ((Measure.pi fun _ : Fin n => P).real {y | c * t ≤ T y - m}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (exp (-2 * t ^ 2)) := ENNReal.ofReal_le_ofReal h

end EmpProc

end EmpiricalProcess.BoundedDifference
