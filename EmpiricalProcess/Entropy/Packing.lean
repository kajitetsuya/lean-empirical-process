/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Data.Set.Card

/-!
# Packing numbers in `L_r(Q)`

van der Vaart and Wellner (2023), Definition 2.2.3 (p. 147) for the semimetric of `L_r(Q)` on a
class of functions (a semimetric for `r ≥ 1`; the definition makes sense for any `r`), as used in
§2.6: `D(ε, 𝓕, L_r(Q))` is the largest number of functions in `𝓕`
whose pairwise `L_r(Q)`-distances exceed `ε` (strictly). For a class of sets `𝒞` the distance is
that of the indicators, so `‖1_C − 1_D‖_{Q,r} = Q(C △ D)^{1/r}` (`eLpNorm_indicator_sub_indicator`).

Packing numbers bound covering numbers, `N(ε) ≤ D(ε)` (p. 147); results are stated for packing
numbers.

## Main declarations

* `lpPackingNumber r Q ε 𝓕 : ℕ∞`, `setPackingNumber r Q ε 𝒞 : ℕ∞`.
* `lpPackingNumber_le_of_forall_finset`: to bound a packing number it suffices to bound the
  sizes of finite separated subsets.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

variable {α : Type*} [MeasurableSpace α]

/-- The packing number `D(ε, 𝓕, L_r(Q))`: the supremum of the cardinalities of subsets of `𝓕`
whose pairwise `L_r(Q)`-distances exceed `ε`. -/
noncomputable def lpPackingNumber (r : ℝ≥0∞) (Q : Measure α) (ε : ℝ≥0∞) (𝓕 : Set (α → ℝ)) :
    ℕ∞ :=
  ⨆ (S : Set (α → ℝ)) (_ : S ⊆ 𝓕) (_ : S.Pairwise fun f g => ε < eLpNorm (f - g) r Q),
    S.encard

/-- The packing number of a class of sets in `L_r(Q)`, through indicators. -/
noncomputable def setPackingNumber (r : ℝ≥0∞) (Q : Measure α) (ε : ℝ≥0∞) (𝒞 : Set (Set α)) :
    ℕ∞ :=
  lpPackingNumber r Q ε ((fun C : Set α => C.indicator (1 : α → ℝ)) '' 𝒞)

theorem lpPackingNumber_anti {r : ℝ≥0∞} {Q : Measure α} {𝓕 : Set (α → ℝ)} {ε δ : ℝ≥0∞}
    (h : ε ≤ δ) : lpPackingNumber r Q δ 𝓕 ≤ lpPackingNumber r Q ε 𝓕 :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hS =>
    ⟨hS.mono' fun _ _ hfg => lt_of_le_of_lt h hfg, le_rfl⟩

theorem lpPackingNumber_mono {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞} {𝓕 𝓖 : Set (α → ℝ)}
    (h : 𝓕 ⊆ 𝓖) : lpPackingNumber r Q ε 𝓕 ≤ lpPackingNumber r Q ε 𝓖 :=
  iSup_mono fun _ => iSup_mono' fun hS => ⟨hS.trans h, le_rfl⟩

/-- A bound on all finite separated subsets bounds the packing number. -/
theorem lpPackingNumber_le_of_forall_finset {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞}
    {𝓕 : Set (α → ℝ)} {M : ℕ}
    (h : ∀ S : Finset (α → ℝ), (S : Set (α → ℝ)) ⊆ 𝓕 →
      (S : Set (α → ℝ)).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) → S.card ≤ M) :
    lpPackingNumber r Q ε 𝓕 ≤ M := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  by_contra hlt
  push Not at hlt
  -- `S` has a finite subset of size `M + 1`
  obtain ⟨T, hTS, hTcard⟩ : ∃ T : Finset (α → ℝ), (T : Set (α → ℝ)) ⊆ S ∧ T.card = M + 1 := by
    rcases S.finite_or_infinite with hfin | hinf
    · have hc : (M + 1 : ℕ∞) ≤ S.encard := Order.add_one_le_of_lt hlt
      rw [hfin.encard_eq_coe_toFinset_card] at hc
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (n := M + 1)
        (by exact_mod_cast hc)
      exact ⟨T, fun x hx => hfin.mem_toFinset.1 (hT hx), hTc⟩
    · obtain ⟨T, hT, hTc⟩ := hinf.exists_subset_card_eq (M + 1)
      exact ⟨T, hT, hTc⟩
  have := h T (hTS.trans hS) (hsep.mono hTS)
  omega

/-- A finite packing number is attained by a separated subset. -/
theorem exists_separated_encard_eq_lpPackingNumber {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞}
    {𝓕 : Set (α → ℝ)} (h : lpPackingNumber r Q ε 𝓕 ≠ ⊤) :
    ∃ S ⊆ 𝓕, S.Pairwise (fun f g => ε < eLpNorm (f - g) r Q) ∧
      S.encard = lpPackingNumber r Q ε 𝓕 := by
  set N := lpPackingNumber r Q ε 𝓕 with hN
  by_contra hne
  push Not at hne
  have hle : ∀ S ⊆ 𝓕, S.Pairwise (fun f g => ε < eLpNorm (f - g) r Q) → S.encard ≤ N :=
    fun S hS hsep => le_iSup₂_of_le S hS (le_iSup_of_le hsep le_rfl)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · apply hne ∅ (empty_subset _) (pairwise_empty _)
    rw [← hn, h0, encard_empty, Nat.cast_zero]
  have hlt : ∀ S ⊆ 𝓕, S.Pairwise (fun f g => ε < eLpNorm (f - g) r Q) →
      S.encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
    intro S hS hsep
    have h1 : S.encard < (n : ℕ∞) := by
      rw [hn]; exact lt_of_le_of_ne (hle S hS hsep) (hne S hS hsep)
    have hfin : S.encard ≠ ⊤ := ne_top_of_lt h1
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
    rw [← hm] at h1 ⊢
    exact_mod_cast Nat.le_sub_one_of_lt (by exact_mod_cast h1)
  have : N ≤ ((n - 1 : ℕ) : ℕ∞) :=
    iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => hlt S hS hsep
  rw [← hn] at this
  have := (Nat.cast_le (α := ℕ∞)).1 this
  omega

/-- **A finite packing number gives a finite net** (p. 147: `N(ε) ≤ D(ε)`): a maximal
`ε`-separated subset `S ⊆ 𝓕` is finite and every member of `𝓕` is within `ε` of it. -/
theorem exists_finite_net_of_lpPackingNumber_ne_top {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞}
    {𝓕 : Set (α → ℝ)} (h : lpPackingNumber r Q ε 𝓕 ≠ ⊤) :
    ∃ S : Finset (α → ℝ), (S : Set (α → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r Q ≤ ε := by
  classical
  obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber h
  have hfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ h)
  refine ⟨hfin.toFinset, by simpa using hS, fun f hf => ?_⟩
  by_contra hfar
  push Not at hfar
  have hfar' : ∀ g ∈ S, ε < eLpNorm (f - g) r Q := fun g hg =>
    hfar g (hfin.mem_toFinset.2 hg)
  have hfS : f ∉ S := fun hfS => by
    have := hfar' f hfS
    simp at this
  have hsep' : (insert f S).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) := by
    refine Set.pairwise_insert.2 ⟨hsep, fun g hg _ => ⟨hfar' g hg, ?_⟩⟩
    rw [eLpNorm_sub_comm]
    exact hfar' g hg
  have hle : (insert f S).encard ≤ lpPackingNumber r Q ε 𝓕 :=
    le_iSup₂_of_le (insert f S) (insert_subset hf hS) (le_iSup_of_le hsep' le_rfl)
  rw [encard_insert_of_notMem hfS, hcard] at hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hn] at hle
  have := (Nat.cast_le (α := ℕ∞)).1 (by exact_mod_cast hle : ((n + 1 : ℕ) : ℕ∞) ≤ n)
  omega

omit [MeasurableSpace α] in
/-- `|1_C − 1_D| = 1_{C △ D}`. -/
theorem abs_indicator_sub_indicator (C D : Set α) (x : α) :
    |C.indicator (1 : α → ℝ) x - D.indicator (1 : α → ℝ) x| = (C ∆ D).indicator 1 x := by
  by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;>
    simp [Set.indicator, hc, hd, Set.mem_symmDiff]

/-- `‖1_C − 1_D‖_{Q,r} = Q(C △ D)^{1/r}` (proof of Theorem 2.6.4, p. 201). -/
theorem eLpNorm_indicator_sub_indicator {C D : Set α} (hC : MeasurableSet C)
    (hD : MeasurableSet D) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) (Q : Measure α) :
    eLpNorm (C.indicator (1 : α → ℝ) - D.indicator 1) r Q = Q (C ∆ D) ^ (1 / r.toReal) := by
  have h1 : eLpNorm (C.indicator (1 : α → ℝ) - D.indicator 1) r Q =
      eLpNorm ((C ∆ D).indicator fun _ => (1 : ℝ)) r Q := by
    refine eLpNorm_congr_norm_ae
      ((measurable_one.indicator hC).sub (measurable_one.indicator hD)).aestronglyMeasurable
      (measurable_const.indicator (hC.symmDiff hD)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_indicator_sub_indicator]
    by_cases hx : x ∈ C ∆ D <;> simp [Set.indicator, hx]
  rw [h1, eLpNorm_indicator_const (hC.symmDiff hD).nullMeasurableSet hr0 hrtop]
  simp

end EmpiricalProcess
