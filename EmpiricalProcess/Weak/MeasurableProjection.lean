/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BallHilbert

/-!
# Measurable processes with Suslin index set: Example 1.7.5

van der Vaart and Wellner (2023), Example 1.7.5 (p. 47).

## Main declarations

* `HasMeasurableProjections Ω T`: the measurable projection property (projections of product
  measurable subsets of `Ω × T` are universally measurable), a literature hypothesis (the
  measurable projection theorem); `hasMeasurableProjections_of_countable`: it holds for
  countable `T`.
* `nullMeasurable_iSup_abs`: the supremum `sup_s |Y(ω, s)|` of a jointly measurable process is
  measurable for every completion (the "Suslin" paragraph of Example 1.7.5).
* `nullMeasurable_norm_sub_of_hasMeasurableProjections`: **Example 1.7.5, first claim**:
  `ω ↦ ‖X(ω) − z‖_T` is measurable for the `P`-completion, for every measurable `z`.
* `measurableLInf T`: `ℓ^∞_m(T)`; `measurable_ballSigma_measurableLInf`,
  `measurable_ballSigma_measurableLInf_of_complete`: **Example 1.7.5, second claim** (ball
  measurability into `ℓ^∞_m(T)`, for the completion, or outright if `(Ω, 𝒜, P)` is complete).

## Conventions and deviations

* The book assumes `T` a Borel subset of a Polish space (first paragraph) or `S` a Suslin space
  (second paragraph) and uses the measurable projection theorem; here the conclusion of that
  theorem is the explicit hypothesis `HasMeasurableProjections`, so the results hold for any
  measurable index space with this property.
* "Measurable for the `P`-completion" is Mathlib's `NullMeasurable` (equivalently, measurability
  from `NullMeasurableSpace Ω P`). In the second paragraph the book's process
  `(s, ω) ↦ X(φ(s), ω)` is a general jointly measurable `Y(ω, s)` with bounded `|Y(ω, ·)|`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- **The measurable projection property** of a pair of measurable spaces `(Ω, 𝒜)` and `T`: the
projection on `Ω` of every product measurable subset of `Ω × T` belongs to the `P`-completion of
`𝒜` for every probability measure `P` on `(Ω, 𝒜)` (it is universally measurable).

This is a hypothesis from the literature, not proved here. By the measurable projection theorem
it holds whenever `T` is a Polish space with its Borel σ-field (Cohn (1980), *Measure Theory*,
p. 281, as cited in the footnote to Example 1.7.5 of van der Vaart and Wellner (2023), p. 47).
It then also holds for a Borel subset `T` of a Polish space `Y` (a product measurable subset of
`Ω × T` is product measurable in `Ω × Y`) and for a Suslin space `T`, a continuous image of a
Polish space `Y` (pull the set back to `Ω × Y`; the projection is unchanged). It holds
trivially for a countable `T` with measurable singletons
(`hasMeasurableProjections_of_countable`). -/
def HasMeasurableProjections (Ω T : Type*) [MeasurableSpace Ω] [MeasurableSpace T] : Prop :=
  ∀ (P : Measure Ω), IsProbabilityMeasure P → ∀ A : Set (Ω × T), MeasurableSet A →
    NullMeasurableSet (Prod.fst '' A) P

/-- **Non-vacuity of `HasMeasurableProjections`**: for a countable `T` with measurable
singletons the projection of a product measurable set is the countable union of its sections,
hence measurable. -/
theorem hasMeasurableProjections_of_countable {Ω T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T] :
    HasMeasurableProjections Ω T := by
  intro P _ A hA
  have : Prod.fst '' A = ⋃ t : T, (fun ω => (ω, t)) ⁻¹' A := by
    ext ω
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_iUnion,
      mem_preimage]
  rw [this]
  exact (MeasurableSet.iUnion fun t => measurable_prodMk_right hA).nullMeasurableSet

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The supremum of a jointly measurable process over a Suslin index set is measurable for the
completion** (the second paragraph of Example 1.7.5, p. 47, in a general form): if `(Ω, S)` has
the measurable projection property and `(ω, s) ↦ Y(ω, s)` is jointly measurable with bounded
`s ↦ |Y(ω, s)|`, then `ω ↦ sup_s |Y(ω, s)|` is `P`-measurable for every probability measure `P`.
The book's situation is `Y(ω, s) = X(φ(s), ω)` for an arbitrary `φ : S → T` and a Suslin space
`S`; the supremum over `φ(S)` is the supremum over `S`. -/
theorem nullMeasurable_iSup_abs {S : Type*} [MeasurableSpace S]
    (hproj : HasMeasurableProjections Ω S) {Y : Ω → S → ℝ}
    (hY : Measurable fun p : Ω × S => Y p.1 p.2) (hbdd : ∀ ω, BddAbove (range fun s => |Y ω s|))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    NullMeasurable (fun ω => ⨆ s, |Y ω s|) P := by
  have key : ∀ c : ℝ, NullMeasurableSet ((fun ω => ⨆ s, |Y ω s|) ⁻¹' Ioi c) P := by
    intro c
    rcases isEmpty_or_nonempty S with hS | hS
    · simp only [Real.iSup_of_isEmpty]
      by_cases hc : c < 0
      · have : (fun _ : Ω => (0 : ℝ)) ⁻¹' Ioi c = univ := by ext; simp [hc]
        rw [this]; exact MeasurableSet.univ.nullMeasurableSet
      · have : (fun _ : Ω => (0 : ℝ)) ⁻¹' Ioi c = ∅ := by ext; simp; linarith
        rw [this]; exact MeasurableSet.empty.nullMeasurableSet
    have heq : (fun ω => ⨆ s, |Y ω s|) ⁻¹' Ioi c =
        Prod.fst '' {p : Ω × S | c < |Y p.1 p.2|} := by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right,
        exists_eq_right]
      exact lt_ciSup_iff (hbdd ω)
    rw [heq]
    exact hproj P inferInstance _
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hY))
  exact measurable_of_Ioi (δ := NullMeasurableSpace Ω P) (f := fun ω => ⨆ s, |Y ω s|) key

/-- **Example 1.7.5, first claim** (p. 47): if `(Ω, T)` has the measurable projection property
(for instance `T` a Borel subset of a Polish space) and `X : Ω → ℓ^∞(T)` is a measurable process
(`(ω, t) ↦ X(t, ω)` jointly measurable), then `ω ↦ ‖X(ω) − z‖_T` is measurable for the
`P`-completion of `𝒜`, for every probability measure `P` and every `z ∈ ℓ^∞(T)` with measurable
`t ↦ z(t)`. As in the book, `{ω : ‖X(ω) − z‖_T > c}` is the projection of the product measurable
set `{(ω, t) : |X(t, ω) − z(t)| > c}`. -/
theorem nullMeasurable_norm_sub_of_hasMeasurableProjections {T : Type*} [MeasurableSpace T]
    (hproj : HasMeasurableProjections Ω T) {X : Ω → LInf T}
    (hX : Measurable fun p : Ω × T => X p.1 p.2) {z : LInf T} (hz : Measurable fun t => z t)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    NullMeasurable (fun ω => ‖X ω - z‖) P := by
  have h := nullMeasurable_iSup_abs hproj (Y := fun ω t => X ω t - z t)
    (hX.sub (hz.comp measurable_snd)) (fun ω => ?_) P
  · convert h using 2 with ω
    rw [lp.norm_eq_ciSup]
    simp [Real.norm_eq_abs]
  · exact ⟨‖X ω - z‖, by rintro _ ⟨t, rfl⟩; exact abs_apply_sub_le (X ω) z t⟩

/-- `ℓ^∞_m(T)` (Example 1.7.5, p. 47): the bounded real functions on a measurable space `T` that
are measurable. -/
def measurableLInf (T : Type*) [MeasurableSpace T] : Set (LInf T) :=
  {z | Measurable fun t => z t}

/-- **Example 1.7.5, second claim, for the completion** (p. 47): under the measurable projection
property, a measurable process `X` with bounded sample paths is ball measurable as a map into
`ℓ^∞_m(T)` when `Ω` carries the `P`-completion of `𝒜` (`NullMeasurableSpace Ω P`). -/
theorem measurable_ballSigma_measurableLInf {T : Type*} [MeasurableSpace T]
    (hproj : HasMeasurableProjections Ω T) {X : Ω → LInf T}
    (hX : Measurable fun p : Ω × T => X p.1 p.2) (P : Measure Ω) [IsProbabilityMeasure P] :
    @Measurable (NullMeasurableSpace Ω P) (measurableLInf T) _ (ballSigma (measurableLInf T))
      (fun ω => ⟨X ω, hX.comp measurable_prodMk_left⟩) := by
  refine measurable_iff_comap_le.2 ?_
  rw [ballSigma_eq_iSup_comap_dist, MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have h := nullMeasurable_norm_sub_of_hasMeasurableProjections hproj hX s.2 P
  have hfun : ((fun x : measurableLInf T => dist x s) ∘
      fun ω : NullMeasurableSpace Ω P => (⟨X ω, hX.comp measurable_prodMk_left⟩ :
        measurableLInf T)) = fun ω : NullMeasurableSpace Ω P => ‖X ω - s‖ := by
    ext ω
    simp [Subtype.dist_eq, dist_eq_norm]
  rw [hfun]
  exact h

/-- **Example 1.7.5, second claim** (p. 47): if `(Ω, 𝒜, P)` is complete (every `P`-null-measurable
set is measurable) and `(Ω, T)` has the measurable projection property (for instance `T` a Borel
subset of a Polish space), then every measurable process `X` with bounded sample paths is a ball
measurable map into `ℓ^∞_m(T)`. -/
theorem measurable_ballSigma_measurableLInf_of_complete {T : Type*} [MeasurableSpace T]
    (hproj : HasMeasurableProjections Ω T) {X : Ω → LInf T}
    (hX : Measurable fun p : Ω × T => X p.1 p.2) (P : Measure Ω) [IsProbabilityMeasure P]
    (hcomplete : ∀ A : Set Ω, NullMeasurableSet A P → MeasurableSet A) :
    Measurable[_, ballSigma (measurableLInf T)]
      (fun ω => (⟨X ω, hX.comp measurable_prodMk_left⟩ : measurableLInf T)) :=
  fun _ hs => hcomplete _ (measurable_ballSigma_measurableLInf hproj hX P hs)

/-- **Non-vacuity of Example 1.7.5**: for a countable index set with measurable singletons the
measurable projection property holds (`hasMeasurableProjections_of_countable`), so the
conclusion applies, for instance, to the jointly measurable process `X(t, ω) = 1{t = 0}` on
`T = ℕ`. -/
example (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → LInf ℕ}
    (hX : Measurable fun p : Ω × ℕ => X p.1 p.2) :
    NullMeasurable (fun ω => ‖X ω - 0‖) P :=
  nullMeasurable_norm_sub_of_hasMeasurableProjections hasMeasurableProjections_of_countable hX
    (by simp) P

end EmpiricalProcess
