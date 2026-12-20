/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.InnerCoverFubini
import EmpiricalProcess.Outer.Real

/-!
# Measurable covers of extended-real maps

van der Vaart and Wellner (2023), §1.2, pp. 6–9, for maps into the extended real line `EReal`.

## Covers and minorants

`erealCover μ T` is a minimal measurable majorant `T*` (Lemma 1.2.1, p. 6) of an arbitrary map
`T : Ω → EReal`: it is measurable, `T ≤ T*` everywhere (`le_erealCover`), and `T* ≤ U` almost
surely for every measurable `U` with `T ≤ U` almost surely (`erealCover_ae_le`, finite measure).
The construction is the library's own: `T*(ω)` is the supremum of the rationals `q` such that
`ω` lies in the measurable hull of `{T > q}` (the book uses `arctan` and a minimizing sequence).
`erealMinorant μ T = −(−T)*` is the maximal measurable minorant `T_*`, exactly the book's
definition (p. 7).

Arithmetic is Mathlib's `EReal` arithmetic: `⊤ + ⊥ = ⊥`, hence `⊤ − ⊤ = ⊥` and `⊥ − ⊥ = ⊥`,
and `0 · (±∞) = 0`. The book's Lemma 1.2.2 holds "provided the statement is well-defined"; here
every statement is either unconditional under these conventions or carries the hypothesis that
the relevant maps are real-valued (finite), as stated in each docstring. Where the book's
expression is undefined (e.g. `S* = T* = ⊤` in (iii)), the Lean statement holds there with
Mathlib's value of the undefined expression (`⊤ − ⊤ = ⊥`), so it is vacuous at such points rather
than false.

## Main declarations

* `erealCover`, `erealMinorant`; `measurable_erealCover`, `le_erealCover`, `erealCover_ae_le`
  (**Lemma 1.2.1** (i), (ii)); the duals `erealMinorant_le`, `ae_le_erealMinorant`.
* **Lemma 1.2.2** (p. 7) for extended-real maps:
  (i) `erealCover_add_ae_le`, `erealCover_add_ae_eq_of_measurable`;
  (ii) `erealCover_sub_ae_ge`; (iii) `erealCover_sub_le_abs`, `max_erealCover_sub_le_abs`;
  (v) `erealCover_mul_ae_le`; (vii) `erealCover_abs_ae_eq_sup_neg`,
  `erealCover_abs_ae_eq_sup_neg_minorant`, `erealCover_abs_ae_eq`;
  (vi) `erealCover_indicator_ae_eq`; (viii) `erealCover_sup_ae_eq`; (ix) `erealCover_inf_ae_le`,
  `erealCover_inf_ae_eq_of_measurable`; the final assertion
  `measure_lt_eq_measure_lt_erealCover`. Part (iv) (`(ST)* = S 1{S>0} T* + S 1{S<0} T_*` for
  measurable `S`) is not formalized for extended-real maps; part (v) is proved without it.
* Comparison with the `[0, ∞]` covers of `Outer/Basic.lean`: `erealCover_coe_ae_eq`,
  `erealMinorant_coe_ae_eq`.
* `E*T = E T*` for the real outer expectation of `Outer/Real.lean` (bounded `T`):
  `outerExp_eq_integral_erealCover`, `innerExp_eq_integral_erealMinorant`.
* **Lemma 1.2.3** (p. 8), signed forms: (i) `outerExp_indicator`, and the variant
  `innerExp_indicator` of its second part; (iii) `erealCover_add_erealMinorant_compl_ae_eq_one`.
  Part (ii) is in `Outer/Basic.lean` for `[0, ∞]`-valued maps only; no signed form is given here.
* **Lemma 1.2.4** (p. 9) for extended-real maps: `erealCover_ae_le_of_absolutelyContinuous`,
  `exists_erealCover_of_dominated`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### The cover and the minorant -/

open scoped Classical in
/-- A minimal measurable majorant `T*` of an extended-real map (Lemma 1.2.1, p. 6): the supremum
of the rationals `q` with `ω` in the measurable hull of `{T > q}` (the library's construction). -/
noncomputable def erealCover (μ : Measure Ω) (T : Ω → EReal) : Ω → EReal := fun ω =>
  ⨆ q : ℚ, if ω ∈ toMeasurable μ {ω | ((q : ℝ) : EReal) < T ω} then ((q : ℝ) : EReal) else ⊥

/-- The maximal measurable minorant `T_* = −(−T)*` (p. 7). -/
noncomputable def erealMinorant (μ : Measure Ω) (T : Ω → EReal) : Ω → EReal := fun ω =>
  -erealCover μ (fun ω => -T ω) ω

theorem measurable_erealCover (μ : Measure Ω) (T : Ω → EReal) :
    Measurable (erealCover μ T) :=
  Measurable.iSup fun _ => Measurable.ite (measurableSet_toMeasurable _ _) measurable_const
    measurable_const

/-- **Lemma 1.2.1 (i)** (p. 6): `T ≤ T*` everywhere. -/
theorem le_erealCover (μ : Measure Ω) (T : Ω → EReal) (ω : Ω) : T ω ≤ erealCover μ T ω := by
  by_contra h
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 h)
  refine absurd hq1 (not_lt.2 (le_iSup_of_le q ?_))
  simp only [subset_toMeasurable μ _ (show ω ∈ {ω | ((q : ℝ) : EReal) < T ω} from hq2),
    ↓reduceIte, le_refl]

/-- **Lemma 1.2.1 (ii)** (p. 6): `T* ≤ U` almost surely for every measurable `U` with `T ≤ U`
almost surely (finite measure). -/
theorem erealCover_ae_le [IsFiniteMeasure μ] {T U : Ω → EReal} (hU : Measurable U)
    (h : T ≤ᵐ[μ] U) : erealCover μ T ≤ᵐ[μ] U := by
  set N := toMeasurable μ {ω | U ω < T ω} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact measure_mono_null (fun ω hω => not_le.2 hω) (ae_iff.1 h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      ω ∈ toMeasurable μ {ω | ((q : ℝ) : EReal) < T ω} →
        ω ∈ {ω | ((q : ℝ) : EReal) < U ω} ∪ N := by
    intro q
    have hB : MeasurableSet ({ω | ((q : ℝ) : EReal) < U ω} ∪ N) :=
      (measurableSet_lt measurable_const hU).union hNm
    have hsub : {ω | ((q : ℝ) : EReal) < T ω} ⊆ {ω | ((q : ℝ) : EReal) < U ω} ∪ N := by
      intro ω hω
      by_cases hUT : U ω < T ω
      · exact Or.inr (subset_toMeasurable μ _ hUT)
      · exact Or.inl (lt_of_lt_of_le hω (not_lt.1 hUT))
    have := measure_toMeasurable_diff_eq_zero (μ := μ) hB hsub
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) this
    simp only [Classical.not_imp, mem_ofPred_eq] at hω
    exact ⟨hω.1, hω.2⟩
  have hall := ae_all_iff.2 hq
  have hNc : ∀ᵐ ω ∂μ, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hall, hNc] with ω hω hωN
  refine iSup_le fun q => ?_
  split_ifs with hm
  · rcases hω q hm with h1 | h1
    · exact le_of_lt h1
    · exact absurd h1 hωN
  · exact bot_le

theorem measurable_erealMinorant (μ : Measure Ω) (T : Ω → EReal) :
    Measurable (erealMinorant μ T) :=
  (measurable_erealCover μ _).neg

/-- `T_* ≤ T` everywhere. -/
theorem erealMinorant_le (μ : Measure Ω) (T : Ω → EReal) (ω : Ω) :
    erealMinorant μ T ω ≤ T ω :=
  EReal.neg_le.2 (le_erealCover μ (fun ω => -T ω) ω)

/-- `V ≤ T_*` almost surely for every measurable `V` with `V ≤ T` almost surely (finite
measure). -/
theorem ae_le_erealMinorant [IsFiniteMeasure μ] {T V : Ω → EReal} (hV : Measurable V)
    (h : V ≤ᵐ[μ] T) : V ≤ᵐ[μ] erealMinorant μ T := by
  have h' : (fun ω => -T ω) ≤ᵐ[μ] fun ω => -V ω := by
    filter_upwards [h] with ω hω
    exact EReal.neg_le_neg_iff.2 hω
  filter_upwards [erealCover_ae_le hV.neg h'] with ω hω
  exact EReal.le_neg.1 hω

theorem erealMinorant_le_erealCover (μ : Measure Ω) (T : Ω → EReal) (ω : Ω) :
    erealMinorant μ T ω ≤ erealCover μ T ω :=
  (erealMinorant_le μ T ω).trans (le_erealCover μ T ω)

/-- `(−T)* = −T_*`. -/
theorem erealCover_neg (μ : Measure Ω) (T : Ω → EReal) :
    erealCover μ (fun ω => -T ω) = fun ω => -erealMinorant μ T ω := by
  ext ω
  simp [erealMinorant]

/-- Uniqueness up to null sets. -/
theorem erealCover_ae_eq_of [IsFiniteMeasure μ] {T V : Ω → EReal} (hV : Measurable V)
    (hTV : ∀ ω, T ω ≤ V ω) (hmin : V ≤ᵐ[μ] erealCover μ T) : erealCover μ T =ᵐ[μ] V :=
  (erealCover_ae_le hV (Eventually.of_forall hTV)).antisymm hmin

theorem erealCover_mono_ae [IsFiniteMeasure μ] {S T : Ω → EReal} (h : S ≤ᵐ[μ] T) :
    erealCover μ S ≤ᵐ[μ] erealCover μ T :=
  erealCover_ae_le (measurable_erealCover μ T)
    (h.trans (Eventually.of_forall (le_erealCover μ T)))

theorem erealCover_ae_eq_of_measurable [IsFiniteMeasure μ] {T : Ω → EReal} (hT : Measurable T) :
    erealCover μ T =ᵐ[μ] T :=
  (erealCover_ae_le hT (Eventually.of_forall fun _ => le_rfl)).antisymm
    (Eventually.of_forall (le_erealCover μ T))

theorem erealMinorant_ae_eq_of_measurable [IsFiniteMeasure μ] {T : Ω → EReal}
    (hT : Measurable T) : erealMinorant μ T =ᵐ[μ] T :=
  EventuallyLE.antisymm (Eventually.of_forall (erealMinorant_le μ T))
    (ae_le_erealMinorant hT (Eventually.of_forall fun _ => le_rfl))

/-! ### Lemma 1.2.2 for extended-real maps -/

/-- **Lemma 1.2.2 (i)** (p. 7), inequality: `(S + T)* ≤ S* + T*`, for arbitrary `S, T : Ω → EReal`
(Mathlib's convention `⊤ + ⊥ = ⊥` makes the statement unconditional). -/
theorem erealCover_add_ae_le [IsFiniteMeasure μ] (S T : Ω → EReal) :
    erealCover μ (fun ω => S ω + T ω) ≤ᵐ[μ] fun ω => erealCover μ S ω + erealCover μ T ω :=
  erealCover_ae_le ((measurable_erealCover μ S).add (measurable_erealCover μ T))
    (Eventually.of_forall fun ω => add_le_add (le_erealCover μ S ω) (le_erealCover μ T ω))

/-- **Lemma 1.2.2 (i)** (p. 7), equality for measurable `S`: `(S + T)* = S + T*`, for a
measurable real-valued (finite) `S` and arbitrary `T : Ω → EReal`. -/
theorem erealCover_add_ae_eq_of_measurable [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    (T : Ω → EReal) :
    erealCover μ (fun ω => (S ω : EReal) + T ω) =ᵐ[μ]
      fun ω => (S ω : EReal) + erealCover μ T ω := by
  set W := erealCover μ (fun ω => (S ω : EReal) + T ω) with hW
  have hS' : Measurable fun ω => (S ω : EReal) := measurable_coe_real_ereal.comp hS
  have hVm : Measurable fun ω => W ω - S ω := (measurable_erealCover μ _).add hS'.neg
  have hTV : ∀ ω, T ω ≤ W ω - S ω := fun ω =>
    calc T ω = (S ω : EReal) + T ω - S ω := EReal.add_sub_cancel_left.symm
      _ ≤ W ω - S ω :=
        EReal.sub_le_sub (le_erealCover μ (fun ω => (S ω : EReal) + T ω) ω) le_rfl
  refine (erealCover_ae_le (hS'.add (measurable_erealCover μ T))
    (Eventually.of_forall fun ω => add_le_add le_rfl (le_erealCover μ T ω))).antisymm ?_
  filter_upwards [erealCover_ae_le (μ := μ) hVm (Eventually.of_forall hTV)] with ω hω
  calc (S ω : EReal) + erealCover μ T ω ≤ S ω + (W ω - S ω) := add_le_add le_rfl hω
    _ = W ω := by rw [add_comm, EReal.sub_add_cancel]

/-- **Lemma 1.2.2 (ii)** (p. 7): `(S − T)* ≥ S* − T*`, for arbitrary `S : Ω → EReal` and
real-valued (finite) `T`. (The book allows extended-real `T` where the difference is defined;
the finiteness of `T` is the library's hypothesis, used for `(S − T) + T = S`.) -/
theorem erealCover_sub_ae_ge [IsFiniteMeasure μ] (S : Ω → EReal) (T : Ω → ℝ) :
    (fun ω => erealCover μ S ω - erealCover μ (fun ω => (T ω : EReal)) ω) ≤ᵐ[μ]
      erealCover μ (fun ω => S ω - T ω) := by
  have h := erealCover_ae_le (μ := μ) (T := S)
    ((measurable_erealCover μ (fun ω => S ω - T ω)).add
      (measurable_erealCover μ fun ω => (T ω : EReal)))
    (Eventually.of_forall fun ω =>
      calc S ω = S ω - T ω + T ω := EReal.sub_add_cancel.symm
        _ ≤ _ := add_le_add (le_erealCover μ (fun ω => S ω - T ω) ω)
          (le_erealCover μ (fun ω => (T ω : EReal)) ω))
  filter_upwards [h] with ω hω
  exact EReal.sub_le_of_le_add hω

/-- **Lemma 1.2.2 (iii)** (p. 7), one half: `S* − T* ≤ |S − T|*`, for real-valued `S, T` (the
book allows extended-real `S`, `T` where defined; the finiteness is the library's hypothesis). -/
theorem erealCover_sub_le_abs [IsFiniteMeasure μ] (S T : Ω → ℝ) :
    (fun ω => erealCover μ (fun ω => (S ω : EReal)) ω - erealCover μ (fun ω => (T ω : EReal)) ω)
      ≤ᵐ[μ] erealCover μ (fun ω => ((|S ω - T ω| : ℝ) : EReal)) := by
  have h1 := erealCover_sub_ae_ge (μ := μ) (fun ω => (S ω : EReal)) T
  have h2 := erealCover_mono_ae (μ := μ) (S := fun ω => (S ω : EReal) - T ω)
    (T := fun ω => ((|S ω - T ω| : ℝ) : EReal)) (Eventually.of_forall fun ω => by
      show (S ω : EReal) - T ω ≤ ((|S ω - T ω| : ℝ) : EReal)
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact le_abs_self _)
  exact h1.trans h2

/-- **Lemma 1.2.2 (iii)** (p. 7): `|S* − T*| ≤ |S − T|*` for real-valued `S, T`, with the
absolute value of the extended real `a − b` written `max (a − b) (b − a)`. This agrees with
`|a − b|` whenever `a − b` is defined (not `∞ − ∞` or `−∞ + ∞`); where `S* = T* = ∞` the
book's left side is undefined and the left side here is `−∞` (Mathlib's `⊤ − ⊤ = ⊥`). The book
allows extended-real `S`, `T` where defined; the finiteness is the library's hypothesis. -/
theorem max_erealCover_sub_le_abs [IsFiniteMeasure μ] (S T : Ω → ℝ) :
    (fun ω => max
      (erealCover μ (fun ω => (S ω : EReal)) ω - erealCover μ (fun ω => (T ω : EReal)) ω)
      (erealCover μ (fun ω => (T ω : EReal)) ω - erealCover μ (fun ω => (S ω : EReal)) ω))
      ≤ᵐ[μ] erealCover μ (fun ω => ((|S ω - T ω| : ℝ) : EReal)) := by
  have h2 := erealCover_sub_le_abs (μ := μ) T S
  simp_rw [abs_sub_comm (T _) (S _)] at h2
  filter_upwards [erealCover_sub_le_abs (μ := μ) S T, h2] with ω h1 h2
  exact max_le h1 h2

/-- **Lemma 1.2.2 (viii)** (p. 7): `(S ∨ T)* = S* ∨ T*`. -/
theorem erealCover_sup_ae_eq [IsFiniteMeasure μ] (S T : Ω → EReal) :
    erealCover μ (fun ω => max (S ω) (T ω)) =ᵐ[μ]
      fun ω => max (erealCover μ S ω) (erealCover μ T ω) := by
  refine (erealCover_ae_le ((measurable_erealCover μ S).max (measurable_erealCover μ T))
    (Eventually.of_forall fun ω =>
      max_le_max (le_erealCover μ S ω) (le_erealCover μ T ω))).antisymm ?_
  filter_upwards [erealCover_mono_ae (μ := μ) (S := S) (T := fun ω => max (S ω) (T ω))
      (Eventually.of_forall fun ω => le_max_left _ _),
    erealCover_mono_ae (μ := μ) (S := T) (T := fun ω => max (S ω) (T ω))
      (Eventually.of_forall fun ω => le_max_right _ _)] with ω h1 h2
  exact max_le h1 h2

/-- **Lemma 1.2.2 (ix)** (p. 7), inequality: `(S ∧ T)* ≤ S* ∧ T*`. -/
theorem erealCover_inf_ae_le [IsFiniteMeasure μ] (S T : Ω → EReal) :
    erealCover μ (fun ω => min (S ω) (T ω)) ≤ᵐ[μ]
      fun ω => min (erealCover μ S ω) (erealCover μ T ω) :=
  erealCover_ae_le ((measurable_erealCover μ S).min (measurable_erealCover μ T))
    (Eventually.of_forall fun ω => min_le_min (le_erealCover μ S ω) (le_erealCover μ T ω))

/-- **Lemma 1.2.2 (ix)** (p. 7), equality for measurable `S`: `(S ∧ T)* = S ∧ T*`. -/
theorem erealCover_inf_ae_eq_of_measurable [IsFiniteMeasure μ] {S : Ω → EReal}
    (hS : Measurable S) (T : Ω → EReal) :
    erealCover μ (fun ω => min (S ω) (T ω)) =ᵐ[μ] fun ω => min (S ω) (erealCover μ T ω) := by
  set W := erealCover μ (fun ω => min (S ω) (T ω)) with hW
  have hWm : Measurable W := measurable_erealCover μ _
  set W' : Ω → EReal := fun ω => if W ω < S ω then W ω else ⊤ with hW'
  have hW'm : Measurable W' := Measurable.ite (measurableSet_lt hWm hS) hWm measurable_const
  have hTW' : ∀ ω, T ω ≤ W' ω := by
    intro ω
    simp only [hW']
    split_ifs with h
    · have h1 : min (S ω) (T ω) ≤ W ω := le_erealCover μ (fun ω => min (S ω) (T ω)) ω
      rcases le_total (S ω) (T ω) with h3 | h3
      · rw [min_eq_left h3] at h1
        exact absurd h (not_lt.2 h1)
      · rwa [min_eq_right h3] at h1
    · exact le_top
  refine (erealCover_ae_le (hS.min (measurable_erealCover μ T))
    (Eventually.of_forall fun ω => min_le_min le_rfl (le_erealCover μ T ω))).antisymm ?_
  filter_upwards [erealCover_ae_le (μ := μ) hW'm (Eventually.of_forall hTW')] with ω hω
  simp only [hW'] at hω
  split_ifs at hω with h
  · exact (min_le_right _ _).trans hω
  · exact (min_le_left _ _).trans (not_lt.1 h)

/-- **Lemma 1.2.2 (vii)** (p. 7), first equality: `|T|* = T* ∨ (−T)*`, with `|T| = T ∨ −T`. -/
theorem erealCover_abs_ae_eq_sup_neg [IsFiniteMeasure μ] (T : Ω → EReal) :
    erealCover μ (fun ω => max (T ω) (-T ω)) =ᵐ[μ]
      fun ω => max (erealCover μ T ω) (erealCover μ (fun ω => -T ω) ω) :=
  erealCover_sup_ae_eq T fun ω => -T ω

/-- **Lemma 1.2.2 (vii)** (p. 7), second equality: `|T|* = T* ∨ (−T_*)`. -/
theorem erealCover_abs_ae_eq_sup_neg_minorant [IsFiniteMeasure μ] (T : Ω → EReal) :
    erealCover μ (fun ω => max (T ω) (-T ω)) =ᵐ[μ]
      fun ω => max (erealCover μ T ω) (-erealMinorant μ T ω) := by
  simpa [erealCover_neg] using erealCover_abs_ae_eq_sup_neg (μ := μ) T

/-- **Lemma 1.2.2 (vii)** (p. 7), third equality: `|T|* = |T*| ∨ |T_*|`, with `|x| = x ∨ −x`. -/
theorem erealCover_abs_ae_eq [IsFiniteMeasure μ] (T : Ω → EReal) :
    erealCover μ (fun ω => max (T ω) (-T ω)) =ᵐ[μ]
      fun ω => max (max (erealCover μ T ω) (-erealCover μ T ω))
        (max (erealMinorant μ T ω) (-erealMinorant μ T ω)) := by
  filter_upwards [erealCover_abs_ae_eq_sup_neg_minorant (μ := μ) T] with ω hω
  rw [hω]
  have hab := erealMinorant_le_erealCover μ T ω
  have hn : -erealCover μ T ω ≤ -erealMinorant μ T ω := EReal.neg_le_neg_iff.2 hab
  refine le_antisymm (max_le_max (le_max_left _ _) (le_max_right _ _)) ?_
  exact max_le (max_le (le_max_left _ _) (hn.trans (le_max_right _ _)))
    (max_le (hab.trans (le_max_left _ _)) (le_max_right _ _))

/-- The right side of **Lemma 1.2.2 (v)** (p. 7), as a function of `a = S*`, `a' = S_*`,
`b = T*`, `b' = T_*`: `a b 1{a > 0, b > 0} + a b' 1{a < 0, b' > 0} + a' b 1{a' > 0, b < 0} +
a' b' 1{a' < 0, b' < 0}`. -/
noncomputable def mulCoverBound (a a' b b' : EReal) : EReal :=
  ((if 0 < a ∧ 0 < b then a * b else 0) + (if a < 0 ∧ 0 < b' then a * b' else 0)) +
    ((if 0 < a' ∧ b < 0 then a' * b else 0) + (if a' < 0 ∧ b' < 0 then a' * b' else 0))

theorem measurable_mulCoverBound {f f' g g' : Ω → EReal} (hf : Measurable f)
    (hf' : Measurable f') (hg : Measurable g) (hg' : Measurable g') :
    Measurable fun ω => mulCoverBound (f ω) (f' ω) (g ω) (g' ω) := by
  unfold mulCoverBound
  refine ((Measurable.ite ?_ (hf.mul hg) measurable_const).add
    (Measurable.ite ?_ (hf.mul hg') measurable_const)).add
    ((Measurable.ite ?_ (hf'.mul hg) measurable_const).add
    (Measurable.ite ?_ (hf'.mul hg') measurable_const))
  · exact (measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const hg)
  · exact (measurableSet_lt hf measurable_const).inter (measurableSet_lt measurable_const hg')
  · exact (measurableSet_lt measurable_const hf').inter (measurableSet_lt hg measurable_const)
  · exact (measurableSet_lt hf' measurable_const).inter (measurableSet_lt hg' measurable_const)

theorem mul_le_mulCoverBound {s t a a' b b' : EReal} (ha' : a' ≤ s) (ha : s ≤ a)
    (hb' : b' ≤ t) (hb : t ≤ b) : s * t ≤ mulCoverBound a a' b b' := by
  unfold mulCoverBound
  have hA : 0 ≤ (if 0 < a ∧ 0 < b then a * b else 0) := by
    split_ifs with h
    · exact EReal.mul_nonneg h.1.le h.2.le
    · exact le_rfl
  have hD : 0 ≤ (if a' < 0 ∧ b' < 0 then a' * b' else 0) := by
    split_ifs with h
    · exact EReal.mul_nonneg_iff.2 (Or.inr ⟨h.1.le, h.2.le⟩)
    · exact le_rfl
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · -- `s, t ≥ 0`: the second and third terms vanish
    have hB : (if a < 0 ∧ 0 < b' then a * b' else 0) = 0 :=
      ite_eq_right fun h => absurd (hs.trans ha) (not_le.2 h.1)
    have hC : (if 0 < a' ∧ b < 0 then a' * b else 0) = 0 :=
      ite_eq_right fun h => absurd (ht.trans hb) (not_le.2 h.2)
    rw [hB, hC, add_zero, zero_add]
    by_cases hab : 0 < a ∧ 0 < b
    · rw [ite_eq_left hab]
      calc s * t ≤ a * b := mul_le_mul ha hb ht (hs.trans ha)
        _ ≤ a * b + _ := le_add_of_nonneg_right hD
    · rw [ite_eq_right hab, zero_add]
      have h0 : s * t = 0 := by
        rcases not_and_or.1 hab with h | h
        · rw [le_antisymm (ha.trans (not_lt.1 h)) hs, zero_mul]
        · rw [le_antisymm (hb.trans (not_lt.1 h)) ht, mul_zero]
      rw [h0]
      exact hD
  · -- `s ≥ 0 > t`: the second term vanishes
    have hB : (if a < 0 ∧ 0 < b' then a * b' else 0) = 0 :=
      ite_eq_right fun h => absurd (hs.trans ha) (not_le.2 h.1)
    rw [hB, add_zero]
    by_cases hc : 0 < a' ∧ b < 0
    · have hA0 : (if 0 < a ∧ 0 < b then a * b else 0) = 0 :=
        ite_eq_right fun h => absurd hc.2 (not_lt.2 h.2.le)
      rw [ite_eq_left hc, hA0, zero_add]
      calc s * t ≤ s * b := mul_le_mul_of_nonneg_left hb hs
        _ ≤ a' * b := EReal.mul_le_mul_of_nonpos_right ha' hc.2.le
        _ ≤ a' * b + _ := le_add_of_nonneg_right hD
    · rw [ite_eq_right hc, zero_add]
      exact (mul_nonpos_of_nonneg_of_nonpos hs ht.le).trans (add_nonneg hA hD)
  · -- `s < 0 ≤ t`: the third term vanishes
    have hC : (if 0 < a' ∧ b < 0 then a' * b else 0) = 0 :=
      ite_eq_right fun h => absurd (ha'.trans hs.le) (not_le.2 h.1)
    rw [hC, zero_add]
    by_cases hbb : a < 0 ∧ 0 < b'
    · have hA0 : (if 0 < a ∧ 0 < b then a * b else 0) = 0 :=
        ite_eq_right fun h => absurd hbb.1 (not_lt.2 h.1.le)
      have hD0 : (if a' < 0 ∧ b' < 0 then a' * b' else 0) = 0 :=
        ite_eq_right fun h => absurd hbb.2 (not_lt.2 h.2.le)
      rw [ite_eq_left hbb, hA0, hD0, zero_add, add_zero]
      calc s * t ≤ a * t := mul_le_mul_of_nonneg_right ha ht
        _ ≤ a * b' := by
          rw [mul_comm a t, mul_comm a b']
          exact EReal.mul_le_mul_of_nonpos_right hb' hbb.1.le
    · rw [ite_eq_right hbb, add_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg hs.le ht).trans (add_nonneg hA hD)
  · -- `s, t < 0`: the second and third terms vanish and the fourth is active
    have hB : (if a < 0 ∧ 0 < b' then a * b' else 0) = 0 :=
      ite_eq_right fun h => absurd (hb'.trans ht.le) (not_le.2 h.2)
    have hC : (if 0 < a' ∧ b < 0 then a' * b else 0) = 0 :=
      ite_eq_right fun h => absurd (ha'.trans hs.le) (not_le.2 h.1)
    have hd : a' < 0 ∧ b' < 0 := ⟨ha'.trans_lt hs, hb'.trans_lt ht⟩
    rw [hB, hC, add_zero, zero_add, ite_eq_left hd]
    calc s * t ≤ a' * t := EReal.mul_le_mul_of_nonpos_right ha' ht.le
      _ ≤ a' * b' := by
        rw [mul_comm a' t, mul_comm a' b']
        exact EReal.mul_le_mul_of_nonpos_right hb' hd.1.le
      _ ≤ _ + a' * b' := le_add_of_nonneg_left hA

/-- **Lemma 1.2.2 (v)** (p. 7): `(S T)* ≤ S* T* 1{S* > 0, T* > 0} + S* T_* 1{S* < 0, T_* > 0} +
S_* T* 1{S_* > 0, T* < 0} + S_* T_* 1{S_* < 0, T_* < 0}`, for arbitrary `S, T : Ω → EReal`
(Mathlib's `0 · (±∞) = 0`). No sum `∞ − ∞` arises: the first and fourth terms are `≥ 0`, the
second and third `≤ 0`; the second (needing `S* < 0 < T_*`) is nonzero only when the first and
fourth vanish, likewise the third (needing `T* < 0 < S_*`), and the second and third are not
both nonzero since `S_* ≤ S*`. The proof is the library's
own: the right side is a measurable majorant of `S T` pointwise (the book instead appeals to
part (iv) and "a number of simple inequalities"). -/
theorem erealCover_mul_ae_le [IsFiniteMeasure μ] (S T : Ω → EReal) :
    erealCover μ (fun ω => S ω * T ω) ≤ᵐ[μ] fun ω =>
      mulCoverBound (erealCover μ S ω) (erealMinorant μ S ω) (erealCover μ T ω)
        (erealMinorant μ T ω) :=
  erealCover_ae_le (measurable_mulCoverBound (measurable_erealCover μ S)
    (measurable_erealMinorant μ S) (measurable_erealCover μ T) (measurable_erealMinorant μ T))
    (Eventually.of_forall fun ω => mul_le_mulCoverBound (erealMinorant_le μ S ω)
      (le_erealCover μ S ω) (erealMinorant_le μ T ω) (le_erealCover μ T ω))

/-! ### Comparison with the `[0, ∞]` covers -/

/-- For a `[0, ∞]`-valued map, the extended-real cover is the `[0, ∞]` cover of
`Outer/Basic.lean`, almost surely. -/
theorem erealCover_coe_ae_eq [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) :
    erealCover μ (fun ω => (T ω : EReal)) =ᵐ[μ] fun ω => (measurableCover μ T ω : EReal) := by
  refine (erealCover_ae_le (measurable_coe_ennreal_ereal.comp (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω => EReal.coe_ennreal_le_coe_ennreal_iff.2
      (le_measurableCover μ T ω))).antisymm ?_
  have hV : Measurable fun ω => (erealCover μ (fun ω => (T ω : EReal)) ω).toENNReal :=
    (measurable_erealCover μ _).ereal_toENNReal
  have hTV : ∀ ω, T ω ≤ (erealCover μ (fun ω => (T ω : EReal)) ω).toENNReal := fun ω => by
    have := EReal.toENNReal_le_toENNReal (le_erealCover μ (fun ω => (T ω : EReal)) ω)
    rwa [EReal.toENNReal_coe] at this
  filter_upwards [measurableCover_ae_le (μ := μ) hV (Eventually.of_forall hTV)] with ω hω
  have h0 : 0 ≤ erealCover μ (fun ω => (T ω : EReal)) ω :=
    (EReal.coe_ennreal_nonneg (T ω)).trans (le_erealCover μ (fun ω => (T ω : EReal)) ω)
  calc (measurableCover μ T ω : EReal)
      ≤ ((erealCover μ (fun ω => (T ω : EReal)) ω).toENNReal : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 hω
    _ = erealCover μ (fun ω => (T ω : EReal)) ω := EReal.coe_toENNReal h0

/-- For a `[0, ∞]`-valued map, the extended-real minorant `−(−T)*` is the `[0, ∞]` minorant of
`Outer/InnerCoverFubini.lean`, almost surely. -/
theorem erealMinorant_coe_ae_eq [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) :
    erealMinorant μ (fun ω => (T ω : EReal)) =ᵐ[μ]
      fun ω => (measurableMinorant μ T ω : EReal) := by
  refine EventuallyLE.antisymm ?_ (ae_le_erealMinorant
    (measurable_coe_ennreal_ereal.comp (measurable_measurableMinorant μ T))
    (Eventually.of_forall fun ω => EReal.coe_ennreal_le_coe_ennreal_iff.2
      (measurableMinorant_le μ T ω)))
  have hW : Measurable fun ω => (erealMinorant μ (fun ω => (T ω : EReal)) ω).toENNReal :=
    (measurable_erealMinorant μ _).ereal_toENNReal
  have hWT : ∀ ω, (erealMinorant μ (fun ω => (T ω : EReal)) ω).toENNReal ≤ T ω := fun ω => by
    have := EReal.toENNReal_le_toENNReal (erealMinorant_le μ (fun ω => (T ω : EReal)) ω)
    rwa [EReal.toENNReal_coe] at this
  filter_upwards [ae_le_measurableMinorant (μ := μ) hW (Eventually.of_forall hWT)] with ω hω
  calc erealMinorant μ (fun ω => (T ω : EReal)) ω
      ≤ ((erealMinorant μ (fun ω => (T ω : EReal)) ω).toENNReal : EReal) := by
        rw [EReal.coe_toENNReal_eq_max]
        exact le_max_right _ _
    _ ≤ (measurableMinorant μ T ω : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hω

omit [MeasurableSpace Ω] in
/-- The extended-real indicator is the coercion of the `[0, ∞]` indicator. -/
theorem indicator_one_ereal_eq (B : Set Ω) :
    (B.indicator fun _ => (1 : EReal)) =
      fun ω => ((B.indicator (fun _ => (1 : ℝ≥0∞)) ω : ℝ≥0∞) : EReal) := by
  ext ω
  by_cases h : ω ∈ B <;> simp [h]

/-- **Lemma 1.2.2 (vi)** (p. 7): `(1{T > c})* = 1{T* > c}` almost surely, for `c ∈ ℝ` and
arbitrary `T : Ω → EReal`. -/
theorem erealCover_indicator_ae_eq [IsFiniteMeasure μ] (T : Ω → EReal) (c : ℝ) :
    erealCover μ ({ω | (c : EReal) < T ω}.indicator fun _ => (1 : EReal)) =ᵐ[μ]
      {ω | (c : EReal) < erealCover μ T ω}.indicator fun _ => (1 : EReal) := by
  have hTm := measurable_erealCover μ T
  have hset : MeasurableSet {ω | (c : EReal) < erealCover μ T ω} :=
    measurableSet_lt measurable_const hTm
  refine (erealCover_ae_le (measurable_const.indicator hset)
    (Eventually.of_forall fun ω => indicator_le_indicator_of_subset
      (show {x | (c : EReal) < T x} ⊆ {x | (c : EReal) < erealCover μ T x} from by
        intro x hx
        exact lt_of_lt_of_le hx (le_erealCover μ T x))
      (fun _ => zero_le_one) ω)).antisymm ?_
  set W := erealCover μ ({ω | (c : EReal) < T ω}.indicator fun _ => (1 : EReal)) with hW
  have hWm : Measurable W := measurable_erealCover μ _
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω =>
    (indicator_nonneg (fun _ _ => zero_le_one) ω).trans (le_erealCover μ _ ω)
  set V : Ω → EReal := fun ω => if 1 ≤ W ω then erealCover μ T ω
    else min (erealCover μ T ω) c with hV
  have hVm : Measurable V :=
    Measurable.ite (measurableSet_le measurable_const hWm) hTm (hTm.min measurable_const)
  have hTV : ∀ ω, T ω ≤ V ω := by
    intro ω
    simp only [hV]
    split_ifs with h
    · exact le_erealCover μ T ω
    · refine le_min (le_erealCover μ T ω) ?_
      by_contra hc
      have h1 : ({ω | (c : EReal) < T ω}.indicator fun _ => (1 : EReal)) ω ≤ W ω :=
        le_erealCover μ _ ω
      rw [indicator_of_mem (show ω ∈ {ω | (c : EReal) < T ω} from not_le.1 hc)] at h1
      exact h h1
  filter_upwards [erealCover_ae_le (μ := μ) hVm (Eventually.of_forall hTV)] with ω hω
  simp only [hV] at hω
  split_ifs at hω with h
  · refine le_trans ?_ h
    by_cases h' : ω ∈ {ω | (c : EReal) < erealCover μ T ω}
    · rw [indicator_of_mem h']
    · rw [indicator_of_notMem h']
      exact zero_le_one
  · rw [indicator_of_notMem (show ω ∉ {ω | (c : EReal) < erealCover μ T ω} from
      not_lt.2 (hω.trans (min_le_right _ _)))]
    exact hW0 ω

/-- The final assertion of **Lemma 1.2.2** (p. 7): `P*(T > c) = P(T* > c)` for `c ∈ ℝ` and
arbitrary `T : Ω → EReal` (`μ` applied to a non-measurable set is the outer measure). -/
theorem measure_lt_eq_measure_lt_erealCover [IsFiniteMeasure μ] (T : Ω → EReal) (c : ℝ) :
    μ {ω | (c : EReal) < T ω} = μ {ω | (c : EReal) < erealCover μ T ω} := by
  have hset : MeasurableSet {ω | (c : EReal) < erealCover μ T ω} :=
    measurableSet_lt measurable_const (measurable_erealCover μ T)
  have h := erealCover_indicator_ae_eq (μ := μ) T c
  rw [indicator_one_ereal_eq, indicator_one_ereal_eq] at h
  have h' : measurableCover μ ({ω | (c : EReal) < T ω}.indicator fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
      {ω | (c : EReal) < erealCover μ T ω}.indicator fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [h, erealCover_coe_ae_eq (μ := μ)
      ({ω | (c : EReal) < T ω}.indicator fun _ => (1 : ℝ≥0∞))] with ω h1 h2
    rw [h2] at h1
    exact EReal.coe_ennreal_injective h1
  rw [measure_eq_outerLIntegral_indicator, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae h', lintegral_indicator_const hset, one_mul]

/-! ### `E*T = E T*` for the real outer expectation -/

/-- An extended real between two reals: its `toReal` lies between them. -/
theorem ereal_le_toReal_and_toReal_le {x : EReal} {a b : ℝ} (ha : (a : EReal) ≤ x)
    (hb : x ≤ b) : a ≤ x.toReal ∧ x.toReal ≤ b := by
  induction x using EReal.rec with
  | bot => exact absurd ha (not_le.2 (EReal.bot_lt_coe a))
  | top => exact absurd hb (not_le.2 (EReal.coe_lt_top b))
  | coe x => exact ⟨by simpa using ha, by simpa using hb⟩

/-- The identity `E*T = E T*` of **Lemma 1.2.1** (p. 6), restricted to bounded real `T` (the book
states it whenever `E T*` exists), for the real outer expectation `outerExp` of
`Outer/Real.lean` (the setting of the book's Definition 1.3.3). -/
theorem outerExp_eq_integral_erealCover [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : IsBoundedMap T) :
    outerExp μ T = ∫ ω, (erealCover μ (fun ω => (T ω : EReal)) ω).toReal ∂μ := by
  obtain ⟨M, hM⟩ := hT.le
  obtain ⟨m, hm⟩ := hT.ge
  set C := erealCover μ (fun ω => (T ω : EReal)) with hC
  have hCm : Measurable C := measurable_erealCover μ _
  have hmC : ∀ ω, (m : EReal) ≤ C ω := fun ω =>
    (EReal.coe_le_coe_iff.2 (hm ω)).trans (le_erealCover μ (fun ω => (T ω : EReal)) ω)
  have hCM : C ≤ᵐ[μ] fun _ => (M : EReal) :=
    erealCover_ae_le measurable_const (Eventually.of_forall fun ω => EReal.coe_le_coe_iff.2 (hM ω))
  -- the truncation `min C M` is an everywhere-majorant of `T`, a.s. equal to `C`
  set U : Ω → ℝ := fun ω => (min (C ω) (M : EReal)).toReal with hU
  have hUm : Measurable U := (hCm.min measurable_const).ereal_toReal
  have hUb : ∀ ω, m ≤ U ω ∧ U ω ≤ M := fun ω =>
    ereal_le_toReal_and_toReal_le (le_min (hmC ω) (EReal.coe_le_coe_iff.2 ((hm ω).trans (hM ω))))
      (min_le_right _ _)
  have hbd : ∀ {f : Ω → ℝ}, Measurable f → (∀ᵐ ω ∂μ, m ≤ f ω ∧ f ω ≤ M) → Integrable f μ :=
    fun hf hfb => (integrable_const (max |m| |M|)).mono' hf.aestronglyMeasurable
      (hfb.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [neg_abs_le m, le_max_left |m| |M|, h.1]
        · linarith [le_abs_self M, le_max_right |m| |M|, h.2])
  have hUi : Integrable U μ := hbd hUm (Eventually.of_forall hUb)
  have hTU : T ≤ U := fun ω =>
    (ereal_le_toReal_and_toReal_le (le_min (le_erealCover μ (fun ω => (T ω : EReal)) ω)
      (EReal.coe_le_coe_iff.2 (hM ω))) (min_le_right _ _)).1
  have hUC : U =ᵐ[μ] fun ω => (C ω).toReal := by
    filter_upwards [hCM] with ω hω
    simp only [hU, min_eq_left hω]
  have hCi : Integrable (fun ω => (C ω).toReal) μ :=
    hUi.congr hUC
  refine le_antisymm ?_ ?_
  · exact (outerExp_le_integral ⟨_, fun ω => (abs_le.2 ⟨by
        linarith [neg_abs_le m, le_max_left |m| |M|, hm ω], by
        linarith [le_abs_self M, le_max_right |m| |M|, hM ω]⟩ : |T ω| ≤ max |m| |M|)⟩
      hUm hUi hTU).trans_eq (integral_congr_ae hUC)
  · refine le_outerExp hT fun V hV hVi hTV => integral_mono_ae hCi hVi ?_
    filter_upwards [erealCover_ae_le (μ := μ) (measurable_coe_real_ereal.comp hV)
      (Eventually.of_forall fun ω => EReal.coe_le_coe_iff.2 (hTV ω))] with ω hω
    exact (ereal_le_toReal_and_toReal_le (hmC ω) hω).2

/-- `E_* T = E T_*` for the real inner expectation `innerExp` of `Outer/Real.lean` and a
bounded real map `T`. -/
theorem innerExp_eq_integral_erealMinorant [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : IsBoundedMap T) :
    innerExp μ T = ∫ ω, (erealMinorant μ (fun ω => (T ω : EReal)) ω).toReal ∂μ := by
  rw [innerExp, outerExp_eq_integral_erealCover hT.neg, ← integral_neg]
  congr 1
  ext ω
  simp [erealMinorant]

/-! ### Lemma 1.2.3, signed forms -/

/-- **Lemma 1.2.3 (i)**, first part (p. 8), with the real outer expectation: `E* 1_B = P*(B)`. -/
theorem outerExp_indicator [IsProbabilityMeasure μ] (B : Set Ω) :
    outerExp μ (B.indicator fun _ => (1 : ℝ)) = (μ B).toReal := by
  have hb : IsBoundedMap (B.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
    by_cases h : ω ∈ B <;> simp [h]⟩
  rw [outerExp_eq_toReal_outerLIntegral hb (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω),
    measure_eq_outerLIntegral_indicator μ B]
  congr 2
  ext ω
  by_cases h : ω ∈ B <;> simp [h]

/-- A variant of **Lemma 1.2.3 (i)**, second part (p. 8): the book states `P_*(B) = E (1_B)_*`
(for `[0, ∞]`-valued maps in `Outer/InnerCoverFubini.lean`); with the inner expectation
`E_* T = −E*(−T)`, `E_* 1_B = P_*(B)`. -/
theorem innerExp_indicator [IsProbabilityMeasure μ] (B : Set Ω) :
    innerExp μ (B.indicator fun _ => (1 : ℝ)) = (innerMeasure μ B).toReal := by
  have hb : IsBoundedMap (Bᶜ.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
    by_cases h : ω ∈ B <;> simp [h]⟩
  have heq : (fun ω => -B.indicator (fun _ => (1 : ℝ)) ω) =
      fun ω => Bᶜ.indicator (fun _ => (1 : ℝ)) ω + -1 := by
    ext ω
    by_cases h : ω ∈ B <;> simp [h]
  rw [innerExp, heq, outerExp_add_const hb, outerExp_indicator, innerMeasure_eq_measure_univ_sub,
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  ring

/-- **Lemma 1.2.3 (iii)** (p. 8) for the extended-real covers: `(1_B)* + (1_{Ω−B})_* = 1`
almost surely, with `T_* = −(−T)*`. -/
theorem erealCover_add_erealMinorant_compl_ae_eq_one [IsFiniteMeasure μ] (B : Set Ω) :
    (fun ω => erealCover μ (B.indicator fun _ => (1 : EReal)) ω +
      erealMinorant μ (Bᶜ.indicator fun _ => (1 : EReal)) ω) =ᵐ[μ] fun _ => 1 := by
  rw [indicator_one_ereal_eq, indicator_one_ereal_eq]
  filter_upwards [erealCover_coe_ae_eq (μ := μ) (B.indicator fun _ => (1 : ℝ≥0∞)),
    erealMinorant_coe_ae_eq (μ := μ) (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)),
    measurableCover_add_measurableMinorant_compl_ae_eq_one (μ := μ) B] with ω h1 h2 h3
  rw [h1, h2, ← EReal.coe_ennreal_add, h3, EReal.coe_ennreal_one]

/-! ### Lemma 1.2.4 for extended-real maps -/

/-- **Lemma 1.2.4** (p. 9), core, for extended-real maps: the cover `T*` for a finite measure
`P₀` is a measurable cover for every `P ≪ P₀`. -/
theorem erealCover_ae_le_of_absolutelyContinuous {P₀ P : Measure Ω} [IsFiniteMeasure P₀]
    (hP : P ≪ P₀) {T U : Ω → EReal} (hU : Measurable U) (h : T ≤ᵐ[P] U) :
    erealCover P₀ T ≤ᵐ[P] U := by
  classical
  set N := toMeasurable P {ω | U ω < T ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact measure_mono_null (fun ω hω => not_le.2 hω) (ae_iff.1 h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set W : Ω → EReal := fun ω => if ω ∈ N then ⊤ else U ω with hW
  have hWm : Measurable W := Measurable.ite hNm measurable_const hU
  have hTW : ∀ ω, T ω ≤ W ω := by
    intro ω
    simp only [hW]
    split_ifs with hω
    · exact le_top
    · exact not_lt.1 fun h' => hω (subset_toMeasurable P _ h')
  have h0 : erealCover P₀ T ≤ᵐ[P₀] W := erealCover_ae_le hWm (Eventually.of_forall hTW)
  filter_upwards [hP.ae_le h0, measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2
  simpa [hW, h2] using h1

/-- **Lemma 1.2.4** (p. 9) for extended-real maps: for a family `Ps` (the book's `𝒫`) of
measures dominated by an s-finite measure `ν` (the book: probability measures dominated by a
σ-finite measure), there is a measurable `T* : Ω → EReal` with (i) `T* ≥ T` and (ii) `T* ≤ U`
`P`-a.s. for every measurable `U` with `U ≥ T` `P`-a.s., for every `P ∈ Ps`. It is the cover
for the finite measure `ν.toFinite`. -/
theorem exists_erealCover_of_dominated (Ps : Set (Measure Ω)) (ν : Measure Ω) [SFinite ν]
    (hdom : ∀ P ∈ Ps, P ≪ ν) (T : Ω → EReal) :
    ∃ Tstar : Ω → EReal, Measurable Tstar ∧ (∀ ω, T ω ≤ Tstar ω) ∧
      ∀ P ∈ Ps, ∀ U : Ω → EReal, Measurable U → T ≤ᵐ[P] U → Tstar ≤ᵐ[P] U :=
  ⟨erealCover ν.toFinite T, measurable_erealCover _ T, le_erealCover _ T,
    fun P hP _ hU h => erealCover_ae_le_of_absolutelyContinuous
      ((hdom P hP).trans (absolutelyContinuous_toFinite ν)) hU h⟩

end EmpiricalProcess
