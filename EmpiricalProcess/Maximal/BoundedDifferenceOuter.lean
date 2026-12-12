/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.BoundedDifferenceAE
import EmpiricalProcess.Probability.BoundedDifferenceCover

/-!
# The bounded difference inequality for arbitrary classes

van der Vaart and Wellner (2023), §2.15.1, **Theorem 2.15.1** (printed p. 365) for an arbitrary
(possibly uncountable) class `F` of measurable functions, where `sup_F 𝔾ₙ f` and `‖𝔾ₙ‖_F` need
not be measurable. As indicated on p. 365, the measurable cover `T*` of such a map `T` satisfies
the bounded difference condition (2.15.2) almost surely under `Pⁿ⁺¹` (Problem 2.15.1), and the
almost-sure form of Proposition 2.15.3 applies to it.

## Main results

* `erealCover_comp_measurableEquiv_ae_eq`: the measurable cover commutes with a
  measure-preserving measurable equivalence.
* `erealCover_le_add_update`: for a map `T` on a finite product `∏ⱼ Eⱼ` of probability spaces
  with bounded differences `cᵢ` (2.15.2), its measurable cover `T*` satisfies
  `T*(x) ≤ cᵢ + T*(x with xᵢ replaced by a)` and the reverse inequality for
  `(∏ⱼ Pⱼ) × Pᵢ`-almost every `(x, a)` (Problem 2.15.1 transported to coordinate `i`).
* `aeBoundedDifferences_toReal_erealCover`: if `T` is moreover bounded, the real cover
  `x ↦ (T*(x)).toReal` satisfies the almost-sure bounded difference condition of
  Proposition 2.15.3 with the same constants.
* `measureReal_abs_coverSup_sub_ge_le`, `measureReal_abs_coverNorm_sub_ge_le`:
  **Theorem 2.15.1** for an arbitrary class: with `Z = sup_F 𝔾ₙ f` or `Z = ‖𝔾ₙ‖_F` and `Z*` its
  (real) measurable cover, `Pⁿ(|Z* − E*Z| ≥ t) ≤ 2 exp(−2t²/c²)`, where `E*Z = E Z*`
  (`integral_coverSup_eq_outerExp`) and `f x − f x' ≤ c` on `F` (the book: `c = 1`).
* `measure_outerExp_add_le_iSup_empProc_le`, `measure_outerExp_add_le_iSup_abs_empProc_le`: the
  upper tail with the outer probability of the possibly nonmeasurable event,
  `P*ⁿ(Z ≥ E*Z + t) ≤ exp(−2t²/c²)`.

## Conventions

* The book states Theorem 2.15.1 with `P*` and `E*`. Here the two-sided bound is stated for the
  measurable cover `Z*` (a measurable random variable, so both tails make sense), and the upper
  tail for `Z` itself with outer probability. The lower tail of `Z` itself with `P*` and centring
  at `E*Z`, as in the book's two-sided display, is false for uncountable classes; the
  counterexample and the correct forms (centring at the inner expectation `E_*Z`, or inner
  probability) are in `EmpiricalProcess.Maximal.BoundedDifferenceLowerTail`.
* The range condition is `f x − f x' ≤ c` with a general `c > 0` (book: `c = 1`); members of `F`
  are measurable (as in the book), the class is arbitrary.
-/

namespace EmpiricalProcess.BoundedDifferenceOuter

open MeasureTheory ProbabilityTheory Real Set Filter
open EmpiricalProcess.BoundedDifference EmpiricalProcess.BoundedDifferenceCover
open scoped ENNReal NNReal

universe u

/-! ### Covers and measure-preserving equivalences -/

section Equiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The measurable cover commutes with a measure-preserving measurable equivalence `e`:
`(T ∘ e)* = T* ∘ e` almost surely. -/
theorem erealCover_comp_measurableEquiv_ae_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (T : β → EReal) :
    erealCover μ (T ∘ e) =ᵐ[μ] erealCover ν T ∘ e := by
  have hTm := measurable_erealCover ν T
  refine (erealCover_ae_le (hTm.comp e.measurable)
    (Eventually.of_forall fun a => le_erealCover ν T (e a))).antisymm ?_
  set W := erealCover μ (T ∘ e) with hW
  have hWm : Measurable W := measurable_erealCover _ _
  have h1 : erealCover ν T ≤ᵐ[ν] W ∘ e.symm :=
    erealCover_ae_le (hWm.comp e.symm.measurable) (Eventually.of_forall fun b => by
      have := le_erealCover μ (T ∘ e) (e.symm b)
      simpa [Function.comp] using this)
  filter_upwards [he.quasiMeasurePreserving.ae h1] with a ha
  simp only [Function.comp, MeasurableEquiv.symm_apply_apply] at ha
  exact ha

end Equiv

/-! ### Problem 2.15.1 at coordinate `i` of a finite product -/

section Coordinate

variable {n : ℕ} {E : Fin (n + 1) → Type u} [∀ i, MeasurableSpace (E i)]
  (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]

/-- **Problem 2.15.1** (p. 375) at coordinate `i` of a finite product of probability spaces: if
`T` changes by at most `cᵢ` when coordinate `i` changes, its measurable cover `T*` satisfies
`T*(x) ≤ cᵢ + T*(x with xᵢ replaced by a)` and `T*(x with xᵢ replaced by a) ≤ cᵢ + T*(x)` for
`(∏ⱼ Pⱼ) × Pᵢ`-almost every `(x, a)`. -/
theorem erealCover_le_add_update (T : (∀ j, E j) → ℝ) (i : Fin (n + 1)) {c : ℝ}
    (hc : ∀ x y : ∀ j, E j, (∀ j, j ≠ i → x j = y j) → |T x - T y| ≤ c) :
    ∀ᵐ p ∂(Measure.pi P).prod (P i),
      erealCover (Measure.pi P) (fun x => (T x : EReal)) p.1 ≤
          (c : EReal) + erealCover (Measure.pi P) (fun x => (T x : EReal))
            (Function.update p.1 i p.2) ∧
        erealCover (Measure.pi P) (fun x => (T x : EReal)) (Function.update p.1 i p.2) ≤
          (c : EReal) + erealCover (Measure.pi P) (fun x => (T x : EReal)) p.1 := by
  classical
  set ν := Measure.pi fun j => P (i.succAbove j) with hνdef
  have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
  set e' : (∀ j, E j) ≃ᵐ (∀ j, E (i.succAbove j)) × E i :=
    (MeasurableEquiv.piFinSuccAbove E i).trans MeasurableEquiv.prodComm with he'def
  have he' : MeasurePreserving e' (Measure.pi P) (ν.prod (P i)) :=
    (Measure.measurePreserving_swap (μ := P i) (ν := ν)).comp
      (measurePreserving_piFinSuccAbove P i)
  have hsymm : ∀ (r : ∀ j, E (i.succAbove j)) (a : E i), e'.symm (r, a) = Fin.insertNth i a r :=
    fun _ _ => rfl
  have hfst : ∀ x, (e' x).1 = Fin.removeNth i x := fun _ => rfl
  set C := erealCover (Measure.pi P) (fun x => (T x : EReal)) with hC
  set T' : (∀ j, E (i.succAbove j)) × E i → ℝ := fun q => T (e'.symm q) with hT'
  have hT'c : ∀ r y z, |T' (r, y) - T' (r, z)| ≤ c := fun r y z => by
    refine hc _ _ fun j hj => ?_
    simp only [hsymm]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp
  have hprob := erealCover_abs_toReal_sub_le (P := ν) (Q := P i) T' hT'c
  -- the cover of `T'` is the cover of `T` transported
  have hcov : erealCover (ν.prod (P i)) (fun q => (T' q : EReal)) =ᵐ[ν.prod (P i)]
      C ∘ e'.symm :=
    erealCover_comp_measurableEquiv_ae_eq e'.symm he'.symm (fun x => (T x : EReal))
  have hΨ := he'.prod (MeasurePreserving.id (P i))
  -- pull back the cover identity at `e' x` and at `((e' x).1, a)`
  have hA : ∀ᵐ p ∂(Measure.pi P).prod (P i),
      erealCover (ν.prod (P i)) (fun q => (T' q : EReal)) (e' p.1) = C (e'.symm (e' p.1)) :=
    (he'.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_fst).ae hcov
  have hB : ∀ᵐ p ∂(Measure.pi P).prod (P i),
      erealCover (ν.prod (P i)) (fun q => (T' q : EReal)) ((e' p.1).1, p.2) =
        C (e'.symm ((e' p.1).1, p.2)) :=
    ((Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_swapLast (P := ν) (Q := P i)).quasiMeasurePreserving).comp
      hΨ.quasiMeasurePreserving).ae hcov
  filter_upwards [hΨ.quasiMeasurePreserving.ae hprob, hA, hB] with p h1 hA hB
  simp only [Prod.map_fst, Prod.map_snd, id] at h1
  rw [hA, hB, MeasurableEquiv.symm_apply_apply, hsymm, hfst, Fin.insertNth_removeNth] at h1
  exact ⟨h1.1, h1.2.1⟩

end Coordinate

/-! ### The cover satisfies the almost-sure bounded difference condition -/

section Cover

/-- Two extended reals, neither `⊥`, the first finite, within `c` of each other in both
directions: their real parts differ by at most `c`. -/
theorem abs_toReal_sub_le_of_le_add {a b : EReal} {c : ℝ} (ha : a ≠ ⊥) (ha' : a ≠ ⊤)
    (hb : b ≠ ⊥) (hab : a ≤ (c : EReal) + b) (hba : b ≤ (c : EReal) + a) :
    |a.toReal - b.toReal| ≤ c := by
  have hb' : b ≠ ⊤ := by
    intro h
    rw [h] at hba
    rw [← EReal.coe_toReal ha' ha, ← EReal.coe_add] at hba
    exact absurd hba (not_le.2 (EReal.coe_lt_top _))
  rw [← EReal.coe_toReal ha' ha, ← EReal.coe_toReal hb' hb, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hab hba
  rw [abs_le]; constructor <;> linarith

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]

/-- For a bounded map `T` with bounded differences `cᵢ` (2.15.2) on a finite product of
probability spaces (no measurability), the real measurable cover `x ↦ (T*(x)).toReal` is
measurable and satisfies the almost-sure bounded difference condition of Proposition 2.15.3 with
the same constants (the remark on p. 365 with Problem 2.15.1). -/
theorem aeBoundedDifferences_toReal_erealCover (T : (∀ i, E i) → ℝ) {B : ℝ}
    (hB : ∀ x, |T x| ≤ B) {c : Fin n → ℝ} (hc : HasBoundedDifferences T c) :
    AEBoundedDifferences P
      (fun x => (erealCover (Measure.pi P) (fun x => (T x : EReal)) x).toReal) c := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    intro i
    set C := erealCover (Measure.pi P) (fun x => (T x : EReal)) with hC
    have hCB : ∀ᵐ x ∂Measure.pi P, C x ≤ (B : EReal) :=
      erealCover_ae_le measurable_const (Eventually.of_forall fun x =>
        EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hB x)))
    have hbot : ∀ x, C x ≠ ⊥ := fun x => ne_bot_of_le_ne_bot (EReal.coe_ne_bot (T x))
      (le_erealCover (Measure.pi P) (fun x => (T x : EReal)) x)
    filter_upwards [erealCover_le_add_update P T i (hc i),
      Measure.quasiMeasurePreserving_fst.ae hCB] with p hp hpB
    refine abs_toReal_sub_le_of_le_add (hbot _) (ne_top_of_le_ne_top (EReal.coe_ne_top B) hpB)
      (hbot _) hp.1 hp.2

/-- The real measurable cover of a bounded map is measurable. -/
theorem measurable_toReal_erealCover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → EReal) : Measurable fun x => (erealCover μ T x).toReal :=
  (measurable_erealCover μ T).ereal_toReal

end Cover

/-! ### Theorem 2.15.1 for arbitrary classes -/

section EmpProc

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- A supremum of functions bounded in absolute value by `B ≥ 0` is bounded in absolute value by
`B` (`0` for an empty index). -/
theorem abs_iSup_le_of_abs_le {ι : Type*} {φ : ι → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k, |φ k| ≤ B) : |⨆ k, φ k| ≤ B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty, abs_zero]; exact hB0
  have hbdd : BddAbove (range φ) := ⟨B, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hB k)⟩
  rw [abs_le]
  refine ⟨?_, ciSup_le fun k => (le_abs_self _).trans (hB k)⟩
  obtain ⟨k⟩ := hι
  exact (abs_le.1 (hB k)).1.trans (le_ciSup hbdd k)

/-- `sup_F 𝔾ₙ f` has bounded differences `c/√n` and is bounded by `√n c`. -/
theorem hasBoundedDifferences_and_abs_le_iSup_empProc {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ}
    (hc : 0 ≤ c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c) :
    HasBoundedDifferences (fun y : Fin n → 𝒳 => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
        (fun _ => c / √n) ∧
      ∀ y : Fin n → 𝒳, |⨆ g : F, empProc P (g : 𝒳 → ℝ) y| ≤ √n * c :=
  ⟨hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun g => hasBoundedDifferences_empProc (hr g g.2))
      (B := √n * c) fun g y => (le_abs_self _).trans (abs_empProc_le (hFm g g.2) (hr g g.2) y),
    fun y => abs_iSup_le_of_abs_le (by positivity) fun g => abs_empProc_le (hFm g g.2) (hr g g.2) y⟩

/-- `‖𝔾ₙ‖_F = sup_F |𝔾ₙ f|` has bounded differences `c/√n` and is bounded by `√n c`. -/
theorem hasBoundedDifferences_and_abs_le_iSup_abs_empProc {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ}
    (hc : 0 ≤ c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c) :
    HasBoundedDifferences (fun y : Fin n → 𝒳 => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|)
        (fun _ => c / √n) ∧
      ∀ y : Fin n → 𝒳, |(⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|)| ≤ √n * c :=
  ⟨hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun g => (hasBoundedDifferences_empProc (hr g g.2)).abs)
      (B := √n * c) fun g y => abs_empProc_le (hFm g g.2) (hr g g.2) y,
    fun y => abs_iSup_le_of_abs_le (by positivity) fun g => by
      rw [abs_abs]; exact abs_empProc_le (hFm g g.2) (hr g g.2) y⟩

private theorem sum_sq_div_sqrt' (hn : 0 < n) (c : ℝ) :
    ∑ _i : Fin n, (c / √n) ^ 2 = c ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- The general form behind Theorem 2.15.1: for a bounded map `Z` on `𝒳ⁿ` with bounded
differences `c/√n` and its real measurable cover `Z*`,
`Pⁿ(|Z* − E Z*| ≥ t) ≤ 2 exp(−2t²/c²)`. -/
theorem measureReal_abs_cover_sub_ge_le (Z : (Fin n → 𝒳) → ℝ) {B : ℝ} (hB : ∀ y, |Z y| ≤ B)
    {c : ℝ} (hZ : HasBoundedDifferences Z (fun _ => c / √n)) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {y | t ≤
        |(erealCover (Measure.pi fun _ : Fin n => P) (fun y => (Z y : EReal)) y).toReal -
          ∫ y', (erealCover (Measure.pi fun _ : Fin n => P) (fun y => (Z y : EReal)) y').toReal
            ∂Measure.pi fun _ : Fin n => P|} ≤
      2 * exp (-2 * t ^ 2 / c ^ 2) := by
  have h := measureReal_abs_sub_integral_ge_le_of_ae (fun _ : Fin n => P)
    (measurable_toReal_erealCover _ _)
    (aeBoundedDifferences_toReal_erealCover (fun _ : Fin n => P) Z hB hZ) ht
  rwa [sum_sq_div_sqrt' hn] at h

/-- The general one-sided form with outer probability: for a bounded map `Z` on `𝒳ⁿ` with bounded
differences `c/√n` (`c > 0`, `n ≥ 1`), `P*ⁿ(Z ≥ E*Z + t) ≤ exp(−2t²/c²)` for `t ≥ 0`, with `Pⁿ`
applied to the possibly nonmeasurable event as an outer measure. -/
theorem measure_outerExp_add_le_le (Z : (Fin n → 𝒳) → ℝ) {B : ℝ} (hB : ∀ y, |Z y| ≤ B)
    {c : ℝ} (hZ : HasBoundedDifferences Z (fun _ => c / √n)) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {y | outerExp (Measure.pi fun _ : Fin n => P) Z + t ≤ Z y} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) := by
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set C := erealCover μ (fun y => (Z y : EReal)) with hC
  have hE : outerExp μ Z = ∫ y, (C y).toReal ∂μ :=
    outerExp_eq_integral_erealCover ⟨B, hB⟩
  have hCB : ∀ᵐ y ∂μ, C y ≤ (B : EReal) :=
    erealCover_ae_le measurable_const (Eventually.of_forall fun y =>
      EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hB y)))
  obtain ⟨N, hN0, hN⟩ : ∃ N, μ N = 0 ∧ ∀ y ∉ N, C y ≤ (B : EReal) :=
    ⟨{y | ¬ C y ≤ (B : EReal)}, ae_iff.1 hCB, fun y hy => not_not.1 hy⟩
  have h := measureReal_sub_integral_ge_le_of_ae (fun _ : Fin n => P)
    (measurable_toReal_erealCover _ _)
    (aeBoundedDifferences_toReal_erealCover (fun _ : Fin n => P) Z hB hZ) ht
  rw [sum_sq_div_sqrt' hn] at h
  have hsub : {y | outerExp μ Z + t ≤ Z y} ⊆
      {y | t ≤ (C y).toReal - ∫ y', (C y').toReal ∂μ} ∪ N := by
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inr hyN
    left
    simp only [mem_ofPred_eq] at hy ⊢
    have hle : (Z y : EReal) ≤ C y := le_erealCover μ (fun y => (Z y : EReal)) y
    have hne : C y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) (hN y hyN)
    have hne' : C y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    rw [← EReal.coe_toReal hne hne', EReal.coe_le_coe_iff] at hle
    rw [← hE]; linarith
  have hmeas : MeasurableSet {y | t ≤ (C y).toReal - ∫ y', (C y').toReal ∂μ} :=
    measurableSet_le measurable_const
      ((measurable_toReal_erealCover _ _).sub measurable_const)
  calc μ {y | outerExp μ Z + t ≤ Z y}
      ≤ μ ({y | t ≤ (C y).toReal - ∫ y', (C y').toReal ∂μ} ∪ N) := measure_mono hsub
    _ ≤ μ {y | t ≤ (C y).toReal - ∫ y', (C y').toReal ∂μ} + μ N := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | t ≤ (C y).toReal - ∫ y', (C y').toReal ∂μ}) := by
        rw [hN0, add_zero, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) := ENNReal.ofReal_le_ofReal h

/-- `E*Z = E Z*` for `Z = sup_F 𝔾ₙ f` (a bounded map), with `Z*` the real measurable cover. -/
theorem integral_coverSup_eq_outerExp {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) {c : ℝ}
    (hc : 0 ≤ c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c) :
    ∫ y, (erealCover (Measure.pi fun _ : Fin n => P)
        (fun y => ((⨆ g : F, empProc P (g : 𝒳 → ℝ) y : ℝ) : EReal)) y).toReal
        ∂(Measure.pi fun _ : Fin n => P) =
      outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) :=
  (outerExp_eq_integral_erealCover ⟨_,
    (hasBoundedDifferences_and_abs_le_iSup_empProc (P := P) (n := n) hFm hc hr).2⟩).symm

/-- **Theorem 2.15.1** (p. 365), the supremum, for an arbitrary class `F` of measurable
functions with `f x − f x' ≤ c` (`c > 0`; the book: `c = 1`): with `Z = sup_F 𝔾ₙ f` and `Z*` its
(real) measurable cover for `Pⁿ`, for `n ≥ 1` and `t ≥ 0`,
`Pⁿ(|Z* − E Z*| ≥ t) ≤ 2 exp(−2t²/c²)`, where `E Z* = E*Z` (`integral_coverSup_eq_outerExp`).
For a countable class `Z* = Z` almost surely and this is
`BoundedDifference.measureReal_abs_iSup_empProc_sub_ge_le`. -/
theorem measureReal_abs_coverSup_sub_ge_le {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {y | t ≤
        |(erealCover (Measure.pi fun _ : Fin n => P)
            (fun y => ((⨆ g : F, empProc P (g : 𝒳 → ℝ) y : ℝ) : EReal)) y).toReal -
          ∫ y', (erealCover (Measure.pi fun _ : Fin n => P)
            (fun y => ((⨆ g : F, empProc P (g : 𝒳 → ℝ) y : ℝ) : EReal)) y').toReal
            ∂Measure.pi fun _ : Fin n => P|} ≤
      2 * exp (-2 * t ^ 2 / c ^ 2) :=
  measureReal_abs_cover_sub_ge_le _ (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), the norm `‖𝔾ₙ‖_F = sup_F |𝔾ₙ f|`, for an arbitrary class:
with `Z*` the real measurable cover of `‖𝔾ₙ‖_F`, `Pⁿ(|Z* − E Z*| ≥ t) ≤ 2 exp(−2t²/c²)`. -/
theorem measureReal_abs_coverNorm_sub_ge_le {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {y | t ≤
        |(erealCover (Measure.pi fun _ : Fin n => P)
            (fun y => ((⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| : ℝ) : EReal)) y).toReal -
          ∫ y', (erealCover (Measure.pi fun _ : Fin n => P)
            (fun y => ((⨆ g : F, |empProc P (g : 𝒳 → ℝ) y| : ℝ) : EReal)) y').toReal
            ∂Measure.pi fun _ : Fin n => P|} ≤
      2 * exp (-2 * t ^ 2 / c ^ 2) :=
  measureReal_abs_cover_sub_ge_le _
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), upper tail of the supremum for an arbitrary class, with outer
probability and outer expectation: `P*ⁿ(sup_F 𝔾ₙ f ≥ E* sup_F 𝔾ₙ f + t) ≤ exp(−2t²/c²)`. -/
theorem measure_outerExp_add_le_iSup_empProc_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) + t ≤ ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_outerExp_add_le_le _ (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_empProc hFm hc.le hr).1 hn ht

/-- **Theorem 2.15.1** (p. 365), upper tail of the norm for an arbitrary class, with outer
probability and outer expectation: `P*ⁿ(‖𝔾ₙ‖_F ≥ E*‖𝔾ₙ‖_F + t) ≤ exp(−2t²/c²)`. -/
theorem measure_outerExp_add_le_iSup_abs_empProc_le {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {c : ℝ} (hc : 0 < c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|) + t ≤
        ⨆ g : F, |empProc P (g : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / c ^ 2)) :=
  measure_outerExp_add_le_le _ (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).2
    (hasBoundedDifferences_and_abs_le_iSup_abs_empProc hFm hc.le hr).1 hn ht

end EmpProc

/-! ### Non-vacuity -/

/-- The hypotheses of the arbitrary-class Theorem 2.15.1 hold for the uncountable class of all
indicators `1{x ≤ s}`, `s ∈ ℝ`, under any law `P` on `ℝ` (range bound `c = 1`), giving
`P*ⁿ(sup_s 𝔾ₙ 1{· ≤ s} ≥ E* sup_s 𝔾ₙ 1{· ≤ s} + t) ≤ exp(−2t²)`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
          (fun y => ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
            empProc P (g : ℝ → ℝ) y) + t ≤
        ⨆ g : ↥(range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))),
          empProc P (g : ℝ → ℝ) y} ≤
      ENNReal.ofReal (exp (-2 * t ^ 2 / 1 ^ 2)) := by
  refine measure_outerExp_add_le_iSup_empProc_le ?_ one_pos ?_ hn ht
  · rintro _ ⟨s, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨s, rfl⟩ x x'
    simp only [indicator]
    split_ifs <;> norm_num

end EmpiricalProcess.BoundedDifferenceOuter
