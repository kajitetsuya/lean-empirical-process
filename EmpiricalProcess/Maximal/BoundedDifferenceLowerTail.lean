/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.BoundedDifferenceOuter

/-!
# The lower tail in the bounded difference inequality for arbitrary classes

van der Vaart and Wellner (2023), §2.15.1, **Theorem 2.15.1** (printed pp. 364–365): for a class
`F` of measurable functions with `|f(x) − f(y)| ≤ 1`, the book states
`P*(|‖𝔾ₙ‖_F − E*‖𝔾ₙ‖_F| ≥ t) ≤ 2 exp(−2t²)` and the same for `Z = sup_F 𝔾ₙ f`. The upper tail
`P*(Z ≥ E*Z + t) ≤ exp(−2t²)` and the two-sided bound for the measurable cover `Z*` are in
`EmpiricalProcess.Maximal.BoundedDifferenceOuter`. This file treats the lower tail of `Z` itself.

## The book's two-sided statement fails for nonmeasurable `Z`

`lowerTail_counterexample`, `lowerTail_counterexample_norm`: on `𝒳 = Bool × ℝ` with the
countable–cocountable σ-algebra and the probability measure `P` that is `0` on countable and `1` on
cocountable sets, let `N = {true} × ℝ` (neither countable nor cocountable, so `P*(N) = P*(Nᶜ) = 1`)
and `F = {1_{a} : a ∈ N}` (measurable, range `1`, `P 1_{a} = 0`). For `n = 1`,
`Z = sup_F 𝔾₁ f = ‖𝔾₁‖_F = 1_N(X₁)`, so `E*Z = P*(N) = 1` and
`P*(Z ≤ E*Z − 1) = P*(Nᶜ) = 1 > 2e^{−2}`. Hence the lower half of the book's display, with `P*`
and centring at `E*Z`, is false for uncountable classes; it holds for countable classes
(`EmpiricalProcess.BoundedDifference.measureReal_abs_iSup_empProc_sub_ge_le`) and for the cover
`Z*`.

## Correct forms for arbitrary classes

* `measure_le_innerExp_sub_le`: centring at the inner expectation `E_*Z = −E*(−Z)`,
  `P*ⁿ(Z ≤ E_*Z − t) ≤ exp(−2t²/c²)` (outer probability, i.e. the lower tail of the minorant
  `Z_*`); `measure_tails_le`: both tails together,
  `P*ⁿ(Z ≥ E*Z + t or Z ≤ E_*Z − t) ≤ 2 exp(−2t²/c²)`.
* `innerMeasure_le_outerExp_sub_le`: centring at `E*Z` with inner probability,
  `P_*ⁿ(Z ≤ E*Z − t) ≤ exp(−2t²/c²)`.
* The same for `Z = sup_F 𝔾ₙ f` and `Z = ‖𝔾ₙ‖_F`: `measure_le_innerExp_sub_iSup_empProc_le`,
  `measure_iSup_empProc_tails_le`, `innerMeasure_iSup_empProc_le_outerExp_sub_le` and their `abs`
  versions.

All hold for general bounded maps `Z` on `𝒳ⁿ` with bounded differences `c/√n` (`n ≥ 1`); the
range condition on `F` is `f x − f x' ≤ c` (book: `c = 1`).
-/

namespace EmpiricalProcess.BoundedDifferenceOuter

open MeasureTheory ProbabilityTheory Real Set Filter
open EmpiricalProcess.BoundedDifference EmpiricalProcess.BoundedDifferenceCover
open scoped ENNReal NNReal

universe u

section LowerTail

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

private theorem sum_sq_div_sqrt_fin (hn : 0 < n) (c : ℝ) :
    ∑ _i : Fin n, (c / √n) ^ 2 = c ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- The lower tail centered at the inner expectation: for a bounded map `Z` on `𝒳ⁿ` with bounded
differences `c/√n` (`n ≥ 1`), `P*ⁿ(Z ≤ E_*Z − t) ≤ exp(−2t²/c²)` for `t ≥ 0`, with `Pⁿ` applied
to the possibly nonmeasurable event as an outer measure. -/
theorem measure_le_innerExp_sub_le (Z : (Fin n → 𝒳) → ℝ) {B : ℝ} (hB : ∀ y, |Z y| ≤ B)
    {c : ℝ} (hZ : HasBoundedDifferences Z (fun _ => c / √n)) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {y | Z y ≤ innerExp (Measure.pi fun _ : Fin n => P) Z - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) := by
  have h := measure_outerExp_add_le_le (P := P) (fun y => -Z y) (B := B)
    (fun y => by rw [abs_neg]; exact hB y) hZ.neg hn ht
  refine le_of_eq_of_le ?_ h
  congr 1
  ext y
  simp only [mem_ofPred_eq, innerExp]
  constructor <;> intro h <;> linarith

/-- Both tails with outer probability, the lower one centered at the inner expectation:
`P*ⁿ(Z ≥ E*Z + t or Z ≤ E_*Z − t) ≤ 2 exp(−2t²/c²)`. -/
theorem measure_tails_le (Z : (Fin n → 𝒳) → ℝ) {B : ℝ} (hB : ∀ y, |Z y| ≤ B)
    {c : ℝ} (hZ : HasBoundedDifferences Z (fun _ => c / √n)) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
        {y | outerExp (Measure.pi fun _ : Fin n => P) Z + t ≤ Z y ∨
          Z y ≤ innerExp (Measure.pi fun _ : Fin n => P) Z - t} ≤
      ENNReal.ofReal (2 * exp (-2 * t ^ 2 / c ^ 2)) := by
  rw [ofPred_or, two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact (measure_union_le _ _).trans (add_le_add (measure_outerExp_add_le_le Z hB hZ hn ht)
    (measure_le_innerExp_sub_le Z hB hZ hn ht))

/-- The lower tail centered at the outer expectation, with inner probability: every measurable
subset of `{Z ≤ E*Z − t}` has `Pⁿ`-measure at most `exp(−2t²/c²)`, i.e.
`P_*ⁿ(Z ≤ E*Z − t) ≤ exp(−2t²/c²)`. On a measurable subset `A` of the event the measurable cover
satisfies `Z* ≤ E*Z − t` almost surely (the map equal to `E*Z − t` on `A` and to `Z*` off `A` is a
measurable majorant of `Z`), and the lower tail of `Z*` applies. -/
theorem innerMeasure_le_outerExp_sub_le (Z : (Fin n → 𝒳) → ℝ) {B : ℝ} (hB : ∀ y, |Z y| ≤ B)
    {c : ℝ} (hZ : HasBoundedDifferences Z (fun _ => c / √n)) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    innerMeasure (Measure.pi fun _ : Fin n => P)
        {y | Z y ≤ outerExp (Measure.pi fun _ : Fin n => P) Z - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set C := erealCover μ (fun y => (Z y : EReal)) with hC
  set E := outerExp μ Z with hEdef
  have hE : E = ∫ y, (C y).toReal ∂μ := outerExp_eq_integral_erealCover ⟨B, hB⟩
  have h := measureReal_sub_integral_le_neg_le_of_ae (fun _ : Fin n => P)
    (measurable_toReal_erealCover _ _)
    (aeBoundedDifferences_toReal_erealCover (fun _ : Fin n => P) Z hB hZ) ht
  rw [sum_sq_div_sqrt_fin hn] at h
  have hmeas : MeasurableSet {y | (C y).toReal - ∫ y', (C y').toReal ∂μ ≤ -t} :=
    measurableSet_le ((measurable_toReal_erealCover _ _).sub measurable_const) measurable_const
  refine iSup₂_le fun A hA => iSup_le fun hAsub => ?_
  set U : (Fin n → 𝒳) → EReal := A.piecewise (fun _ => ((E - t : ℝ) : EReal)) C with hU
  have hUm : Measurable U :=
    Measurable.piecewise hA measurable_const (measurable_erealCover _ _)
  have hZU : ∀ y, (Z y : EReal) ≤ U y := fun y => by
    by_cases hy : y ∈ A
    · rw [hU, piecewise_eq_of_mem _ _ _ hy]
      exact EReal.coe_le_coe_iff.2 (hAsub hy)
    · rw [hU, piecewise_eq_of_notMem _ _ _ hy]
      exact le_erealCover μ (fun y => (Z y : EReal)) y
  have hCU : C ≤ᵐ[μ] U := erealCover_ae_le hUm (Eventually.of_forall hZU)
  have hCB : ∀ᵐ y ∂μ, C y ≤ (B : EReal) :=
    erealCover_ae_le measurable_const (Eventually.of_forall fun y =>
      EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hB y)))
  obtain ⟨N, hN0, hN⟩ : ∃ N, μ N = 0 ∧ ∀ y ∉ N, C y ≤ U y ∧ C y ≤ (B : EReal) :=
    ⟨{y | ¬ (C y ≤ U y ∧ C y ≤ (B : EReal))}, ae_iff.1 (hCU.and hCB), fun y hy => not_not.1 hy⟩
  have hsub : A ⊆ {y | (C y).toReal - ∫ y', (C y').toReal ∂μ ≤ -t} ∪ N := by
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inr hyN
    left
    obtain ⟨h1, h2⟩ := hN y hyN
    rw [hU, piecewise_eq_of_mem _ _ _ hy] at h1
    have hle : (Z y : EReal) ≤ C y := le_erealCover μ (fun y => (Z y : EReal)) y
    have hne : C y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) h2
    have hne' : C y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    rw [← EReal.coe_toReal hne hne', EReal.coe_le_coe_iff] at h1
    simp only [mem_ofPred_eq]
    rw [← hE]; linarith
  calc μ A ≤ μ ({y | (C y).toReal - ∫ y', (C y').toReal ∂μ ≤ -t} ∪ N) := measure_mono hsub
    _ ≤ μ {y | (C y).toReal - ∫ y', (C y').toReal ∂μ ≤ -t} + μ N := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | (C y).toReal - ∫ y', (C y').toReal ∂μ ≤ -t}) := by
        rw [hN0, add_zero, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) := ENNReal.ofReal_le_ofReal h

/-- **Theorem 2.15.1** (p. 365), lower tail of the supremum for an arbitrary class, centered at the
inner expectation: `P*ⁿ(sup_F 𝔾ₙ f ≤ E_* sup_F 𝔾ₙ f − t) ≤ exp(−2t²/c²)`. -/
theorem measure_le_innerExp_sub_iSup_empProc_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | ⨆ g : F, empProc P (g : 𝒳 → ℝ) y ≤ innerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_le_innerExp_sub_le _ (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), lower tail of the norm for an arbitrary class, centered at the
inner expectation: `P*ⁿ(‖𝔾ₙ‖_F ≤ E_*‖𝔾ₙ‖_F − t) ≤ exp(−2t²/c²)`. -/
theorem measure_le_innerExp_sub_iSup_abs_empProc_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| ≤ innerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_le_innerExp_sub_le _
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), both tails of the supremum for an arbitrary class with outer
probability, in the corrected form
`P*ⁿ(sup_F 𝔾ₙ f ≥ E* sup_F 𝔾ₙ f + t or sup_F 𝔾ₙ f ≤ E_* sup_F 𝔾ₙ f − t) ≤ 2 exp(−2t²/c²)`
(the book centres both tails at `E*`, which fails: `lowerTail_counterexample`). -/
theorem measure_iSup_empProc_tails_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) + t ≤
              ⨆ g : F, empProc P (g : 𝒳 → ℝ) y ∨
          ⨆ g : F, empProc P (g : 𝒳 → ℝ) y ≤ innerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) - t} ≤
      ENNReal.ofReal (2 * exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_tails_le _ (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), both tails of the norm for an arbitrary class with outer
probability, in the corrected form
`P*ⁿ(‖𝔾ₙ‖_F ≥ E*‖𝔾ₙ‖_F + t or ‖𝔾ₙ‖_F ≤ E_*‖𝔾ₙ‖_F − t) ≤ 2 exp(−2t²/c²)`. -/
theorem measure_iSup_abs_empProc_tails_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) + t ≤
              ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| ∨
          ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| ≤ innerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) - t} ≤
      ENNReal.ofReal (2 * exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_tails_le _ (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), lower tail of the supremum for an arbitrary class centered at the
outer expectation, with inner probability: `P_*ⁿ(sup_F 𝔾ₙ f ≤ E* sup_F 𝔾ₙ f − t) ≤ exp(−2t²/c²)`.
-/
theorem innerMeasure_iSup_empProc_le_outerExp_sub_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    innerMeasure (Measure.pi fun _ : Fin n => P)
      {y | ⨆ g : F, empProc P (g : 𝒳 → ℝ) y ≤ outerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  innerMeasure_le_outerExp_sub_le _ (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), lower tail of the norm for an arbitrary class centered at the
outer expectation, with inner probability: `P_*ⁿ(‖𝔾ₙ‖_F ≤ E*‖𝔾ₙ‖_F − t) ≤ exp(−2t²/c²)`. -/
theorem innerMeasure_iSup_abs_empProc_le_outerExp_sub_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    innerMeasure (Measure.pi fun _ : Fin n => P)
      {y | ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| ≤ outerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) - t} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  innerMeasure_le_outerExp_sub_le _
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).1 hn ht

end LowerTail

/-- Non-vacuity: the hypotheses of the corrected two-sided Theorem 2.15.1 hold for the
uncountable class of all indicators `1{x ≤ s}`, `s ∈ ℝ`, under any law `P` on `ℝ` (`c = 1`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
              empProc P (g : ℝ → ℝ) y) + t ≤
              ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
                empProc P (g : ℝ → ℝ) y ∨
          ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
              empProc P (g : ℝ → ℝ) y ≤ innerExp (Measure.pi fun _ : Fin n => P)
            (fun y => ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
              empProc P (g : ℝ → ℝ) y) - t} ≤
      ENNReal.ofReal (2 * exp (-2 * t ^ 2 / 1 ^ 2)) := by
  refine measure_iSup_empProc_tails_le ?_ one_pos ?_ hn ht
  · rintro _ ⟨s, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨s, rfl⟩ x x'
    simp only [indicator]
    split_ifs <;> norm_num

/-! ### The countable–cocountable space -/

/-- A type synonym of `α` carrying the countable–cocountable σ-algebra: the measurable sets are
the countable sets and their complements. -/
def CocountableSpace (α : Type*) : Type _ := α

namespace CocountableSpace

variable {α : Type*}

instance : MeasurableSpace (CocountableSpace α) where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, (f i).Countable
    · exact Or.inl (countable_iUnion h)
    · obtain ⟨i, hi⟩ := not_forall.1 h
      exact Or.inr (((hf i).resolve_left hi).mono (compl_subset_compl.2 (subset_iUnion f i)))

theorem measurableSet_iff {s : Set (CocountableSpace α)} :
    MeasurableSet s ↔ s.Countable ∨ sᶜ.Countable := Iff.rfl

theorem measurableSet_singleton (a : CocountableSpace α) : MeasurableSet ({a} : Set _) :=
  Or.inl (countable_singleton a)

instance [h : Uncountable α] : Uncountable (CocountableSpace α) := h

open Classical in
/-- The measure on the countable–cocountable σ-algebra that is `0` on countable sets and `1` on
cocountable sets (a probability measure when `α` is uncountable). -/
noncomputable def zeroOne : Measure (CocountableSpace α) :=
  Measure.ofMeasurable (fun s _ => if s.Countable then 0 else 1) (by simp) (by
    intro f hf hdisj
    by_cases h : ∀ i, (f i).Countable
    · simp [countable_iUnion h, h]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hci : (f i)ᶜ.Countable := (hf i).resolve_left hi
      have hj : ∀ j, j ≠ i → (f j).Countable := fun j hji =>
        hci.mono fun x hx => Set.disjoint_left.1 (hdisj hji) hx
      have hU : ¬ (⋃ j, f j).Countable := fun hc => hi (hc.mono (subset_iUnion f i))
      rw [tsum_eq_single i (fun j hji => by simp [hj j hji])]
      simp [hi, hU])

open Classical in
theorem zeroOne_apply_of_measurableSet {s : Set (CocountableSpace α)} (hs : MeasurableSet s) :
    zeroOne s = if s.Countable then 0 else 1 :=
  Measure.ofMeasurable_apply s hs

theorem zeroOne_singleton (a : CocountableSpace α) : zeroOne ({a} : Set _) = 0 := by
  rw [zeroOne_apply_of_measurableSet (measurableSet_singleton a)]
  simp [countable_singleton a]

/-- An uncountable set, measurable or not, has `zeroOne`-outer measure `1`. -/
theorem zeroOne_of_not_countable {s : Set (CocountableSpace α)} (hs : ¬ s.Countable) :
    zeroOne s = 1 := by
  have h : ¬ (toMeasurable zeroOne s).Countable := fun hc => hs (hc.mono (subset_toMeasurable _ _))
  rw [← measure_toMeasurable s, zeroOne_apply_of_measurableSet (measurableSet_toMeasurable _ _)]
  simp [h]

instance [Uncountable α] : IsProbabilityMeasure (zeroOne : Measure (CocountableSpace α)) :=
  ⟨zeroOne_of_not_countable not_countable_univ⟩

end CocountableSpace

/-! ### The counterexample -/

open CocountableSpace

/-- The sample space `Bool × ℝ` of the counterexample, with the countable–cocountable σ-algebra. -/
abbrev LowerTailSpace : Type := CocountableSpace (Bool × ℝ)

/-- The identity `Bool × ℝ → LowerTailSpace`. -/
def toLowerTailSpace (p : Bool × ℝ) : LowerTailSpace := p

/-- The set `N = {true} × ℝ`: neither countable nor cocountable. -/
def lowerTailSet : Set LowerTailSpace :=
  {p | Prod.fst (show Bool × ℝ from p) = true}

theorem not_countable_lowerTailSet : ¬ lowerTailSet.Countable := by
  intro h
  have hinj : Function.Injective (toLowerTailSpace ∘ fun r : ℝ => (true, r)) :=
    fun r r' hr => (Prod.mk.inj hr).2
  have := h.preimage hinj
  exact not_countable_univ (by convert this; ext r; exact ⟨fun _ => rfl, fun _ => trivial⟩)

theorem not_countable_compl_lowerTailSet : ¬ lowerTailSetᶜ.Countable := by
  intro h
  have hinj : Function.Injective (toLowerTailSpace ∘ fun r : ℝ => (false, r)) :=
    fun r r' hr => (Prod.mk.inj hr).2
  have := h.preimage hinj
  exact not_countable_univ (by
    convert this; ext r; exact ⟨fun _ => Bool.false_ne_true, fun _ => trivial⟩)

/-- The class `F = {1_{a} : a ∈ N}` of the counterexample. -/
noncomputable def lowerTailClass : Set (LowerTailSpace → ℝ) :=
  (fun a => ({a} : Set LowerTailSpace).indicator fun _ => (1 : ℝ)) '' lowerTailSet

theorem empProc_indicator_singleton_lowerTail (a : LowerTailSpace) (y : Fin 1 → LowerTailSpace) :
    empProc zeroOne (({a} : Set LowerTailSpace).indicator fun _ => (1 : ℝ)) y =
      ({a} : Set LowerTailSpace).indicator (fun _ => (1 : ℝ)) (y 0) := by
  have hint : ∫ z, ({a} : Set LowerTailSpace).indicator (fun _ => (1 : ℝ)) z ∂zeroOne =
      0 := by
    rw [integral_indicator_const _ (measurableSet_singleton a), measureReal_def,
      zeroOne_singleton]
    simp
  simp only [empProc, hint, sub_zero, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
    Fin.sum_univ_one]

/-- `sup_F 𝔾₁ f = 1_N(y₀)` in the counterexample. -/
theorem iSup_empProc_lowerTailClass (y : Fin 1 → LowerTailSpace) :
    ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y =
      ((fun y : Fin 1 → LowerTailSpace => y 0) ⁻¹' lowerTailSet).indicator
        (fun _ => (1 : ℝ)) y := by
  classical
  have hval : ∀ g : lowerTailClass, ∃ a ∈ lowerTailSet,
      empProc zeroOne (g : LowerTailSpace → ℝ) y =
        ({a} : Set LowerTailSpace).indicator (fun _ => (1 : ℝ)) (y 0) := by
    rintro ⟨g, a, ha, rfl⟩
    exact ⟨a, ha, empProc_indicator_singleton_lowerTail a y⟩
  have hbdd : BddAbove (range fun g : lowerTailClass =>
      empProc zeroOne (g : LowerTailSpace → ℝ) y) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨a, -, ha⟩ := hval g
    simp only [ha, indicator_apply, mem_singleton_iff]
    split_ifs <;> norm_num
  have hne : Nonempty lowerTailClass := by
    exact ⟨⟨_, toLowerTailSpace (true, 0), rfl, rfl⟩⟩
  apply le_antisymm
  · refine ciSup_le fun g => ?_
    obtain ⟨a, ha, hg⟩ := hval g
    rw [hg]
    by_cases h : y 0 = a
    · rw [indicator_of_mem (show y 0 ∈ ({a} : Set LowerTailSpace) by
          rw [h]; exact mem_singleton a),
        indicator_of_mem (show y ∈ (fun y : Fin 1 → LowerTailSpace => y 0) ⁻¹'
          lowerTailSet by simp only [mem_preimage]; rw [h]; exact ha)]
    · rw [indicator_of_notMem (by exact h)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases hy : y 0 ∈ lowerTailSet
    · rw [indicator_of_mem (by exact hy)]
      have hg : (({y 0} : Set LowerTailSpace).indicator fun _ => (1 : ℝ)) ∈
          lowerTailClass := ⟨y 0, hy, rfl⟩
      refine le_trans ?_ (le_ciSup hbdd ⟨_, hg⟩)
      rw [empProc_indicator_singleton_lowerTail, indicator_of_mem (mem_singleton _)]
    · rw [indicator_of_notMem (by exact hy)]
      obtain ⟨g⟩ := hne
      refine le_trans ?_ (le_ciSup hbdd g)
      obtain ⟨a, -, ha⟩ := hval g
      rw [ha]
      exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- `‖𝔾₁‖_F = sup_F 𝔾₁ f` in the counterexample (all values are `0` or `1`). -/
theorem iSup_abs_empProc_lowerTailClass (y : Fin 1 → LowerTailSpace) :
    ⨆ g : lowerTailClass, |empProc zeroOne (g : LowerTailSpace → ℝ) y| =
      ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y := by
  congr 1
  ext ⟨g, a, ha, rfl⟩
  rw [empProc_indicator_singleton_lowerTail]
  exact abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem pi_preimage_eval (s : Set LowerTailSpace) :
    (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      ((fun y : Fin 1 → LowerTailSpace => y 0) ⁻¹' s) = zeroOne s := by
  have h := (measurePreserving_funUnique (zeroOne : Measure LowerTailSpace)
    (Fin 1)).measure_preimage_equiv s
  convert h using 2 <;> rfl

private theorem lowerTail_counterexample_core (Z : (Fin 1 → LowerTailSpace) → ℝ)
    (hZ : Z = ((fun y : Fin 1 → LowerTailSpace => y 0) ⁻¹' lowerTailSet).indicator
      (fun _ => (1 : ℝ))) :
    outerExp (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace)) Z = 1 ∧
    (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | Z y ≤ outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z - 1} = 1 ∧
    ¬ (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | 1 ≤ |Z y - outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z|} ≤
        ENNReal.ofReal (2 * exp (-2 * 1 ^ 2)) := by
  have hE : outerExp (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace)) Z =
      1 := by
    rw [hZ, outerExp_indicator, pi_preimage_eval, zeroOne_of_not_countable
      not_countable_lowerTailSet, ENNReal.toReal_one]
  have hset : {y | Z y ≤ outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z - 1} =
      (fun y : Fin 1 → LowerTailSpace => y 0) ⁻¹' lowerTailSetᶜ := by
    ext y
    rw [hE, hZ]
    by_cases hy : y 0 ∈ lowerTailSet
    · simp [hy]
    · simp [hy]
  have hlow : (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | Z y ≤ outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z - 1} = 1 := by
    rw [hset, pi_preimage_eval, zeroOne_of_not_countable not_countable_compl_lowerTailSet]
  refine ⟨hE, hlow, fun h => ?_⟩
  have hsub : {y | Z y ≤ outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z - 1} ⊆
      {y | 1 ≤ |Z y - outerExp (Measure.pi fun _ : Fin 1 => zeroOne) Z|} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [abs_sub_comm]
    exact (by linarith : 1 ≤ outerExp _ Z - Z y).trans (le_abs_self _)
  have h1 := (measure_mono hsub).trans h
  rw [hlow] at h1
  have h2 : 2 * exp (-2 * 1 ^ 2) < 1 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    have h3 : exp (-2 * 1 ^ 2) * exp 2 = 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (-2 * 1 ^ 2 : ℝ)]
  have := (ENNReal.one_le_ofReal).1 h1
  linarith

/-- **The two-sided display of Theorem 2.15.1 (p. 365) fails for uncountable classes.** In the
counterexample (`n = 1`, `𝒳 = Bool × ℝ` with the countable–cocountable σ-algebra and the `0–1`
measure `P`, `F = {1_{a} : a ∈ N}`, `N = {true} × ℝ`), every `f ∈ F` is measurable with
`|f(x) − f(x')| ≤ 1`, `Z = sup_F 𝔾₁ f` has `E*Z = 1` and `P*(Z ≤ E*Z − 1) = 1`, so
`P*(|Z − E*Z| ≥ 1) ≤ 2e^{−2}` is false. -/
theorem lowerTail_counterexample :
    (∀ f ∈ lowerTailClass, Measurable f) ∧
    (∀ f ∈ lowerTailClass, ∀ x x', |f x - f x'| ≤ 1) ∧
    outerExp (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      (fun y => ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y) = 1 ∧
    (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y ≤
        outerExp (Measure.pi fun _ : Fin 1 => zeroOne)
          (fun y => ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y)
          - 1} = 1 ∧
    ¬ (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | 1 ≤ |(⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y) -
        outerExp (Measure.pi fun _ : Fin 1 => zeroOne)
          (fun y => ⨆ g : lowerTailClass, empProc zeroOne (g : LowerTailSpace → ℝ) y)|}
        ≤ ENNReal.ofReal (2 * exp (-2 * 1 ^ 2)) := by
  refine ⟨?_, ?_, lowerTail_counterexample_core _ (funext iSup_empProc_lowerTailClass)⟩
  · rintro _ ⟨a, -, rfl⟩
    exact measurable_const.indicator (measurableSet_singleton a)
  · rintro _ ⟨a, -, rfl⟩ x x'
    classical
    simp only [indicator_apply, mem_singleton_iff]
    split_ifs <;> norm_num

/-- The two-sided display of Theorem 2.15.1 (p. 365) for the norm `‖𝔾ₙ‖_F` fails in the same
counterexample: `P*(|‖𝔾₁‖_F − E*‖𝔾₁‖_F| ≥ 1) = 1 > 2e^{−2}`. -/
theorem lowerTail_counterexample_norm :
    ¬ (Measure.pi fun _ : Fin 1 => (zeroOne : Measure LowerTailSpace))
      {y | 1 ≤ |(⨆ g : lowerTailClass, |empProc zeroOne (g : LowerTailSpace → ℝ) y|) -
        outerExp (Measure.pi fun _ : Fin 1 => zeroOne)
          (fun y => ⨆ g : lowerTailClass,
            |empProc zeroOne (g : LowerTailSpace → ℝ) y|)|}
        ≤ ENNReal.ofReal (2 * exp (-2 * 1 ^ 2)) :=
  (lowerTail_counterexample_core _ (funext fun y => (iSup_abs_empProc_lowerTailClass y).trans
    (iSup_empProc_lowerTailClass y))).2.2

end EmpiricalProcess.BoundedDifferenceOuter

