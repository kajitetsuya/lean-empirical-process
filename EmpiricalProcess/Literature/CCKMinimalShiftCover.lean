/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKPopulationNet

/-!
# Minimal strict internal covers of a CCK shift

CCK (2016), p. 3635, defines N_B(eta) using strict error and centers
inside the class. The extended count here is zero on the empty class
and infinity if no finite cover exists. Labels are permitted; a shift
on functions must be compatible with labels representing the same function.
-/

namespace EmpiricalProcess.CCKMinimalShiftCover

noncomputable section

open Set Function

/-- CCK (2016), p. 3635, minimal STRICT internal shift-cover count, in
label form. Infinity means no finite list covers. The empty index has
count zero, even at a nonpositive radius. No boundedness of the shift is
inferred from source (A)--(C). A functional on functions requires label
compatibility; surjective reindexing invariance is proved below. -/
def shiftCoveringNumber {T : Type*} (c : T → ℝ) (η : ℝ) : ℕ∞ := by
  classical
  exact if h : ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η
    then Nat.find h else ⊤

/-- The infinite case of N_B in CCK (2016), p. 3635, is exactly the
absence of a finite strict internal witness; finite complexity is explicit. -/
theorem shiftCoveringNumber_eq_top_iff {T : Type*} (c : T → ℝ) (η : ℝ) :
    shiftCoveringNumber c η = ⊤ ↔
      ¬ ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η := by
  classical
  unfold shiftCoveringNumber
  split <;> simp_all

/-- Finite attainment of CCK (2016), p. 3635, strict shift count. The
finite-cover premise is not deduced from source (A)--(C). -/
theorem exists_strictShiftCover_of_ne_top {T : Type*} (c : T → ℝ) (η : ℝ)
    (hfin : shiftCoveringNumber c η ≠ ⊤) :
    ∃ m : ℕ, shiftCoveringNumber c η = m ∧
      ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η := by
  classical
  by_cases h : ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η
  · exact ⟨Nat.find h, by simp only [shiftCoveringNumber, dite_eq_left h], Nat.find_spec h⟩
  · exact (hfin ((shiftCoveringNumber_eq_top_iff c η).2 h)).elim

/-- Minimality of N_B in CCK (2016), p. 3635: every strict internal
witness bounds the count. A closed witness at this radius is insufficient. -/
theorem shiftCoveringNumber_le {T : Type*} {c : T → ℝ} {η : ℝ} {m : ℕ}
    (centers : Fin m → T) (hc : ∀ t, ∃ j, |c t - c (centers j)| < η) :
    shiftCoveringNumber c η ≤ m := by
  classical
  have h : ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η :=
    ⟨m, centers, hc⟩
  simp only [shiftCoveringNumber, dite_eq_left h]
  exact_mod_cast Nat.find_min' h ⟨centers, hc⟩

/-- The empty-class convention extending CCK (2016), p. 3635: the strict
shift count is zero, at every real radius. -/
theorem shiftCoveringNumber_eq_zero_of_isEmpty {T : Type*} [IsEmpty T]
    (c : T → ℝ) (η : ℝ) : shiftCoveringNumber c η = 0 := by
  have h := shiftCoveringNumber_le (c := c) (η := η)
    (fun j : Fin 0 => Fin.elim0 j) (fun t => isEmptyElim t)
  exact le_antisymm h bot_le

/-- Positivity of CCK (2016), p. 3635, strict shift count on nonempty
classes. This also includes infinity; no finite zero-center cover exists. -/
theorem shiftCoveringNumber_pos {T : Type*} [Nonempty T] (c : T → ℝ) (η : ℝ) :
    0 < shiftCoveringNumber c η := by
  classical
  by_cases h : ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η
  · simp only [shiftCoveringNumber, dite_eq_left h]
    have hp : 0 < Nat.find h := by
      apply Nat.pos_of_ne_zero
      intro hz
      obtain ⟨centers, hc⟩ := Nat.find_spec h
      obtain ⟨j, _⟩ := hc (Classical.arbitrary T)
      have : Fin 0 := hz ▸ j
      exact Fin.elim0 this
    exact_mod_cast hp
  · rw [(shiftCoveringNumber_eq_top_iff c η).2 h]
    simp

/-- On a nonempty class a nonpositive radius admits no STRICT cover,
the endpoint convention extending CCK (2016), p. 3635. -/
theorem shiftCoveringNumber_eq_top_of_nonpos {T : Type*} [Nonempty T]
    (c : T → ℝ) {η : ℝ} (hη : η ≤ 0) : shiftCoveringNumber c η = ⊤ := by
  apply (shiftCoveringNumber_eq_top_iff c η).2
  rintro ⟨m, centers, hc⟩
  obtain ⟨j, hj⟩ := hc (Classical.arbitrary T)
  exact (not_lt_of_ge ((abs_nonneg _).trans' hη)) hj

/-- Strict-cover radius monotonicity for CCK (2016), p. 3635: increasing
the radius cannot increase N_B. No fixed-radius class-restriction
monotonicity is asserted, because centers must be internal. -/
theorem shiftCoveringNumber_antitone {T : Type*} (c : T → ℝ) :
    Antitone (shiftCoveringNumber c) := by
  intro η η' hη
  by_cases hfin : shiftCoveringNumber c η ≠ ⊤
  · obtain ⟨m, hm, centers, hc⟩ := exists_strictShiftCover_of_ne_top c η hfin
    rw [hm]
    apply shiftCoveringNumber_le centers
    intro t
    obtain ⟨j, hj⟩ := hc t
    exact ⟨j, hj.trans_le hη⟩
  · simp only [ne_eq, not_not] at hfin
    rw [hfin]
    exact le_top

/-- The finite native shift count of CCK (2016), p. 3635, is attained
by a strict internal list of its own toNat size. Finiteness prevents a
conversion of infinity into a spurious finite complexity. -/
theorem exists_strictShiftCover_toNat {T : Type*} (c : T → ℝ) (η : ℝ)
    (hfin : shiftCoveringNumber c η ≠ ⊤) :
    ∃ centers : Fin (shiftCoveringNumber c η).toNat → T,
      ∀ t, ∃ j, |c t - c (centers j)| < η := by
  obtain ⟨m, hm, centers, hc⟩ := exists_strictShiftCover_of_ne_top c η hfin
  have hn : (shiftCoveringNumber c η).toNat = m := by simp only [hm, ENat.toNat_natCast]
  rw [hn]
  exact ⟨centers, hc⟩

/-- Surjective reindexing preserves the strict internal count in CCK
(2016), p. 3635. Thus duplicate labels do not affect a shift that is
already a well-defined functional on the represented objects. -/
theorem shiftCoveringNumber_comp_surjective {T U : Type*} (c : T → ℝ)
    (g : U → T) (hg : Surjective g) (η : ℝ) :
    shiftCoveringNumber (c ∘ g) η = shiftCoveringNumber c η := by
  classical
  apply le_antisymm
  · by_cases hfin : shiftCoveringNumber c η ≠ ⊤
    · obtain ⟨m, hm, centers, hc⟩ := exists_strictShiftCover_of_ne_top c η hfin
      rw [hm]
      let centersU : Fin m → U := fun j => (hg (centers j)).choose
      apply shiftCoveringNumber_le centersU
      intro u
      obtain ⟨j, hj⟩ := hc (g u)
      refine ⟨j, ?_⟩
      simpa only [Function.comp_apply, centersU, (hg (centers j)).choose_spec] using hj
    · simp only [ne_eq, not_not] at hfin
      rw [hfin]
      exact le_top
  · by_cases hfin : shiftCoveringNumber (c ∘ g) η ≠ ⊤
    · obtain ⟨m, hm, centers, hc⟩ := exists_strictShiftCover_of_ne_top (c ∘ g) η hfin
      rw [hm]
      apply shiftCoveringNumber_le (g ∘ centers)
      intro t
      obtain ⟨u, rfl⟩ := hg t
      exact hc u
    · simp only [ne_eq, not_not] at hfin
      rw [hfin]
      exact le_top


/-- Finiteness of CCK (2016), p. 3635, strict shift count on a nonempty
class forces positive radius. Nonpositive radii are not converted to
finite zero complexity. -/
theorem pos_of_shiftCoveringNumber_ne_top {T : Type*} [Nonempty T]
    (c : T → ℝ) {η : ℝ} (hfinite : shiftCoveringNumber c η ≠ ⊤) : 0 < η := by
  by_contra h
  exact hfinite (shiftCoveringNumber_eq_top_of_nonpos c (le_of_not_gt h))

/-- A strict finite witness bounds the natural value of native N_B,
CCK (2016), p. 3635. The witness itself proves finiteness. -/
theorem shiftCoveringNumber_toNat_le {T : Type*} {c : T → ℝ} {η : ℝ} {m : ℕ}
    (centers : Fin m → T) (hc : ∀ t, ∃ j, |c t - c (centers j)| < η) :
    (shiftCoveringNumber c η).toNat ≤ m := by
  classical
  have h : ∃ m : ℕ, ∃ centers : Fin m → T, ∀ t, ∃ j, |c t - c (centers j)| < η :=
    ⟨m, centers, hc⟩
  simp only [shiftCoveringNumber, dite_eq_left h, ENat.toNat_natCast]
  exact Nat.find_min' h ⟨centers, hc⟩

/-- A label-compatible shift defines a genuine functional on the range
of represented functions, with exactly the same strict N_B count. This
identifies the indexed count with CCK (2016), p. 3635, functional convention,
without assuming an injective parametrization. -/
theorem exists_shiftOnRange {T X : Type*} {f : T → X} {c : T → ℝ}
    (hcompat : ∀ s t, f s = f t → c s = c t) (η : ℝ) :
    ∃ B : range f → ℝ, (∀ t, B ⟨f t, mem_range_self t⟩ = c t) ∧
      shiftCoveringNumber B η = shiftCoveringNumber c η := by
  classical
  let B : range f → ℝ := fun x => c x.property.choose
  have hB : ∀ t, B ⟨f t, mem_range_self t⟩ = c t := by
    intro t
    exact hcompat _ t (show f (mem_range_self t).choose = f t from
      (mem_range_self t).choose_spec)
  let g : T → range f := fun t => ⟨f t, mem_range_self t⟩
  have hg : Surjective g := by
    rintro ⟨x, t, rfl⟩
    exact ⟨t, rfl⟩
  have heq : B ∘ g = c := funext hB
  refine ⟨B, hB, ?_⟩
  have h := shiftCoveringNumber_comp_surjective B g hg η
  rw [heq] at h
  exact h.symm

end

end EmpiricalProcess.CCKMinimalShiftCover
