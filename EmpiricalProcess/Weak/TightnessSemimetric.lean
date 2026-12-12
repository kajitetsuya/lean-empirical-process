/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BoundedFunctions

/-!
# Theorem 1.5.7 for an arbitrary semimetric given as a function

van der Vaart and Wellner (2023), Theorem 1.5.7 and Addendum 1.5.8 (p. 36).

The sufficiency half of Theorem 1.5.7 in `Weak.LInfty` (`asymptoticallyTight_of_equicontinuous`)
takes the semimetric of `T` as a `PseudoMetricSpace` instance. Here the semimetric is an
arbitrary function `d : T → T → ℝ`, and the triangle inequality is weakened to the relaxed form
`d(s, u) ≤ C (d(s, t) + d(u, t))` for some `C > 0` (with `t` the centre of the two distances);
no symmetry, nonnegativity or `d(t, t) = 0` is required. Total boundedness is stated as the
existence of finite `ε`-nets `S` with `∀ t, ∃ s ∈ S, d(t, s) < ε`. A semimetric satisfies these
with `C = 1`, and so does the square of a semimetric with `C = 2` (for instance the variance
semimetric `Var_P(f − g) = ρ_P(f, g)²` of p. 139).

## Main results

* `partitionCondition_of_net_equicontinuous`: total boundedness and asymptotic uniform
  `d`-equicontinuity give the finite-approximation condition (1.5.5) of Theorem 1.5.6.
* `asymptoticallyTight_of_net_equicontinuous`: **Theorem 1.5.7, sufficiency** (p. 36), for such a
  `d`.
* `asymptoticallyTight_iff_exists_net_equicontinuous`: **Theorem 1.5.7** (p. 36) in this form,
  both directions (necessity is `exists_pseudoMetric_of_asymptoticallyTight`, whose semimetric
  satisfies the hypotheses with `C = 1`).

Addendum 1.5.8 (p. 36), first statement, is `ae_uniformContinuous_of_weakConv` in
`Weak.Marginals`, already for an arbitrary `d : T → T → ℝ`; the second statement is
`asymptoticallyEquicontinuous_of_weakConv` in `Weak.BoundedFunctions`.

## Deviations

* The book's semimetric `ρ` is replaced by any `d` with the relaxed triangle inequality above;
  this is more general (the book's statement is the case `C = 1` with a semimetric).
* Asymptotic uniform equicontinuity is the book's definition (p. 36), "for all `ε, η > 0` some
  `δ > 0` has `limsup_α P*(…) < η`", with the distance `d` in place of `ρ`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

section General

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **Condition (1.5.5) from total boundedness and equicontinuity** (proof of Theorem 1.5.7,
p. 36): if `d : T → T → ℝ` satisfies the relaxed triangle inequality
`d(s, u) ≤ C (d(s, t) + d(u, t))` with `C > 0`, `T` has finite `d`-nets at every radius and `Xα`
is asymptotically uniformly `d`-equicontinuous in probability, then the finite-approximation
condition (1.5.5) of Theorem 1.5.6 holds, with the cover by the `d`-balls of radius `δ/(2C)`
around a net. -/
theorem partitionCondition_of_net_equicontinuous (d : T → T → ℝ) {C : ℝ} (hC : 0 < C)
    (htri : ∀ s t u, d s u ≤ C * (d s t + d u t))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s < ε)
    (haec : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η) :
    PartitionCondition μ X l := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := haec ε η hε hη
  have hr : 0 < δ / (2 * C) := by positivity
  obtain ⟨S, hS⟩ := hnet (δ / (2 * C)) hr
  let e := S.equivFin
  refine ⟨S.card, fun j => {t | d t (e.symm j) < δ / (2 * C)}, fun t => ?_,
    lt_of_le_of_lt ?_ hlim⟩
  · obtain ⟨s, hs, hts⟩ := hS t
    exact ⟨e ⟨s, hs⟩, by simpa using hts⟩
  · refine limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    refine ⟨s, t, ?_, hst⟩
    have hs' : d s (e.symm j) < δ / (2 * C) := hs
    have ht' : d t (e.symm j) < δ / (2 * C) := ht
    calc d s t ≤ C * (d s (e.symm j) + d t (e.symm j)) := htri _ _ _
      _ < C * (δ / (2 * C) + δ / (2 * C)) := by
          exact mul_lt_mul_of_pos_left (add_lt_add hs' ht') hC
      _ = δ := by field_simp; ring

/-- **Theorem 1.5.7, sufficiency** (p. 36), for an arbitrary `d : T → T → ℝ` with the relaxed
triangle inequality `d(s, u) ≤ C (d(s, t) + d(u, t))`, `C > 0`: if `T` has finite `d`-nets at
every radius, every coordinate `Xα(t)` is asymptotically tight and `Xα` is asymptotically
uniformly `d`-equicontinuous in probability, then `Xα` is asymptotically tight in `ℓ^∞(T)`.
The book's statement is the case of a semimetric (`C = 1`). -/
theorem asymptoticallyTight_of_net_equicontinuous (d : T → T → ℝ) {C : ℝ} (hC : 0 < C)
    (htri : ∀ s t u, d s u ≤ C * (d s t + d u t))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s < ε)
    (hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (haec : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η) :
    AsymptoticallyTight μ X l :=
  asymptoticallyTight_of_partition hcoord
    (partitionCondition_of_net_equicontinuous d hC htri hnet haec)

/-- A totally bounded pseudometric space has finite nets in the form used above. -/
theorem exists_finset_dist_lt_of_totallyBounded [PseudoMetricSpace T]
    (hT : TotallyBounded (univ : Set T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset T, ∀ t, ∃ s ∈ S, dist t s < ε := by
  classical
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT ε hε
  refine ⟨hu.toFinset, fun t => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
  exact ⟨s, hu.mem_toFinset.2 hs, hts⟩

/-- **Theorem 1.5.7** (p. 36), for semimetrics given as functions: a net `Xα : Ωα → ℓ^∞(T)` is
asymptotically tight if and only if every coordinate is asymptotically tight and there are a
function `d : T → T → ℝ` and `C > 0` with the relaxed triangle inequality
`d(s, u) ≤ C (d(s, t) + d(u, t))`, finite `d`-nets at every radius, and asymptotic uniform
`d`-equicontinuity in probability. Necessity produces a semimetric with `C = 1`
(`exists_pseudoMetric_of_asymptoticallyTight`). -/
theorem asymptoticallyTight_iff_exists_net_equicontinuous :
    AsymptoticallyTight μ X l ↔ (∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      ∃ (d : T → T → ℝ) (C : ℝ), 0 < C ∧ (∀ s t u, d s u ≤ C * (d s t + d u t)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s < ε) ∧
        ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
          limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
            ENNReal.ofReal η := by
  constructor
  · intro h
    obtain ⟨hcoord, m, htb, heq⟩ := asymptoticallyTight_iff_equicontinuous.1 h
    let _ := m
    refine ⟨hcoord, dist, 1, one_pos, fun s t u => ?_,
      fun ε hε => exists_finset_dist_lt_of_totallyBounded htb hε, heq⟩
    rw [one_mul]
    exact dist_triangle_right s u t
  · rintro ⟨hcoord, d, C, hC, htri, hnet, haec⟩
    exact asymptoticallyTight_of_net_equicontinuous d hC htri hnet hcoord haec

end General

end EmpiricalProcess
