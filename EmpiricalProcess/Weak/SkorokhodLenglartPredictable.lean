/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingaleContinuous
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Lenglart's inequality in continuous time with a predictable dominating process

van der Vaart and Wellner (2023), §1.14.2.4, p. 103: Lenglart's inequality
`P(sup_{t ≤ τ} X_t ≥ ε) ≤ η / ε + P(A_τ ≥ η)` for a process `X` that is Lenglart-dominated by a
predictable nondecreasing process `A` (the book cites Jacod and Shiryaev (1987), Lemma I.3.30(a)),
in continuous time and with a dominating process that may jump.

## Main declarations

* `IsFiniteStoppingTime ℱ σ`: `σ : Ω → ℝ≥0` is a stopping time with finitely many values.
* `IsLevelAnnounceable ℱ μ A`: the stopping-time property of a predictable nondecreasing process
  that Lenglart's inequality uses. From every stopping time `σ`, the first time `R` at which
  `A − A_σ` reaches a level `η > 0` is predictable, so it is announced by stopping times
  `Rₖ ↑ R` with `Rₖ < R`; in terms of stopping times with finitely many values this reads: for
  `σ ≤ σ'` and `γ > 0` there is a stopping time `σ ≤ ρ ≤ σ'` with finitely many values such
  that `P(A_ρ − A_σ ≥ η) ≤ γ` and `P(ρ < σ', A_{σ'} − A_σ < η) ≤ γ`.
* `measure_exists_mem_le_le_of_isLevelAnnounceable`: **Lenglart's inequality** (p. 103) with the
  sup over any finite set of times in `[σ, τ]`, for a process Lenglart-dominated by `A − A_σ` at
  the stopping times with finitely many values between `σ` and `τ`.
* `measure_exists_mem_le_sq_sub_le_of_isLevelAnnounceable` and
  `measure_lt_abs_sub_le_of_isLevelAnnounceable`: the martingale forms, for a square-integrable
  martingale `X` with compensator `A` (`X² − A` a martingale), in sup form and in the increment
  form used in the proof of Theorem 1.14.27.
* `isLevelAnnounceable_of_deterministic`: a deterministic nondecreasing process (with jumps) is
  level-announceable for every filtration.
* `isLevelAnnounceable_of_continuous`: an adapted process with almost surely nondecreasing and
  continuous paths is level-announceable, so the inequality contains
  `measure_lt_abs_sub_le_of_continuous_compensator`.

## Conventions and deviations

* **Predictability.** Mathlib has the predictable σ-algebra but no predictable stopping times,
  announcing sequences or Doob–Meyer decomposition. Predictability of `A` therefore enters as the
  explicit hypothesis `IsLevelAnnounceable`, which is exactly the property the proof of Jacod and
  Shiryaev (1987), Lemma I.3.30(a), uses. It holds for every right-continuous, nondecreasing
  process `A` that is predictable relative to `ℱ` (the filtration here is arbitrary, whereas
  Jacod and Shiryaev take filtrations right-continuous, I.1.2). The predictable σ-field of `ℱ`
  equals that of the right-continuous filtration `ℱ₊`, so the argument runs in `ℱ₊`:
  `B = A − A^σ` is predictable, the début `R` of `{B ≥ η}` is predictable by Jacod and
  Shiryaev (1987), Proposition I.2.13 (its graph lies in the set by right-continuity), and it has
  an announcing sequence `Rₖ` of `ℱ₊`-stopping times by Jacod and Shiryaev (1987), I.2.16.
  Rounding `Rₖ ∨ σ` up to the next point strictly above it of a fine finite grid gives an
  `ℱ`-stopping time, since `{ρ ≤ g} = {Rₖ ∨ σ < g} ∈ ℱ_g`; capping at `σ'` gives `ρ`. This
  derivation is not formalized; the hypothesis is proved here for deterministic and for
  continuous processes.
* **Stopping times with finitely many values.** Domination, the stopping times and the sup are
  over stopping times with finitely many values and finite sets of times, as in
  `EmpiricalProcess.Weak.SkorokhodMartingaleContinuous`. The sup over all `t ≤ τ` for cadlag
  `X` follows by taking finite sets increasing to a dense set; that monotone limit is not
  formalized.
* **Integrability.** The integrability of `A_τ − A_σ` is assumed; Jacod and Shiryaev do not need
  it, because an announcing sequence gives `A_{Rₖ} ≤ η` almost surely, whereas for stopping times
  with finitely many values the bound holds only outside an event of small probability, on which
  the integrability controls `A`. For martingales with compensators it holds automatically.
* **Base time.** The inequality is stated from a base stopping time `σ` (domination by
  `A − A_σ`); `σ = 0` gives the book's display.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 m0}

/-! ### Stopping times with finitely many values and level announceability -/

section Defs

/-- `σ : Ω → ℝ≥0` is a **stopping time with finitely many values** for `ℱ`. -/
def IsFiniteStoppingTime (ℱ : Filtration ℝ≥0 m0) (σ : Ω → ℝ≥0) : Prop :=
  IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (range σ).Finite

/-- **Level announceability**, the stopping-time property of a predictable nondecreasing process
used in Lenglart's inequality (Jacod and Shiryaev (1987), proof of Lemma I.3.30(a)): for stopping
times `σ ≤ σ'` with finitely many values, every level `η > 0` and every `γ > 0`, there is a
stopping time `ρ` with finitely many values and `σ ≤ ρ ≤ σ'` that stops before `A − A_σ` reaches
`η` (`P(A_ρ − A_σ ≥ η) ≤ γ`) and stops early only if the level is reached by `σ'`
(`P(ρ < σ', A_{σ'} − A_σ < η) ≤ γ`).

Every right-continuous, nondecreasing `A` that is predictable relative to `ℱ` has this
property: the predictable σ-field of `ℱ` equals that of `ℱ₊`; the first time `A − A_σ` reaches
`η` is a predictable time (Jacod and Shiryaev (1987), Proposition I.2.13, for the
right-continuous `ℱ₊`) and has an announcing sequence of `ℱ₊`-stopping times (Jacod and
Shiryaev (1987), I.2.16), which is rounded up to the next point strictly above it of fine finite
grids, giving `ℱ`-stopping times. See the module docstring. -/
def IsLevelAnnounceable (ℱ : Filtration ℝ≥0 m0) (μ : Measure Ω) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ σ σ' : Ω → ℝ≥0, IsFiniteStoppingTime ℱ σ → IsFiniteStoppingTime ℱ σ' →
    (∀ ω, σ ω ≤ σ' ω) → ∀ η : ℝ, 0 < η → ∀ γ : ℝ≥0∞, 0 < γ →
      ∃ ρ : Ω → ℝ≥0, IsFiniteStoppingTime ℱ ρ ∧ (∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ' ω) ∧
        μ {ω | η ≤ A (ρ ω) ω - A (σ ω) ω} ≤ γ ∧
        μ {ω | ρ ω < σ' ω ∧ A (σ' ω) ω - A (σ ω) ω < η} ≤ γ

theorem isFiniteStoppingTime_const (c : ℝ≥0) : IsFiniteStoppingTime ℱ (fun _ : Ω => c) :=
  ⟨isStoppingTime_coe_iff.2 fun _ => MeasurableSet.const _, finite_range_const⟩

theorem IsFiniteStoppingTime.measurableSet_lt {σ : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ)
    (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | σ ω < t} := by
  have : {ω | σ ω < t} = ⋃ v ∈ hσ.2.toFinset.filter (· < t), {ω | σ ω = v} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Set.Finite.mem_toFinset, mem_range,
      exists_prop]
    exact ⟨fun h => ⟨σ ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩, fun ⟨v, ⟨_, hv⟩, h⟩ => h ▸ hv⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun v hv =>
    ℱ.mono (Finset.mem_filter.1 hv).2.le _ (measurableSet_eq_of_isStoppingTime_coe hσ.1 hσ.2 v)

theorem IsFiniteStoppingTime.min {σ σ' : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ)
    (hσ' : IsFiniteStoppingTime ℱ σ') :
    IsFiniteStoppingTime ℱ (fun ω => Min.min (σ ω) (σ' ω)) := by
  refine ⟨isStoppingTime_coe_iff.2 fun t => ?_, ?_⟩
  · have : {ω | Min.min (σ ω) (σ' ω) ≤ t} = {ω | σ ω ≤ t} ∪ {ω | σ' ω ≤ t} := by
      ext ω; simp
    rw [this]
    exact (isStoppingTime_coe_iff.1 hσ.1 t).union (isStoppingTime_coe_iff.1 hσ'.1 t)
  · refine (hσ.2.union hσ'.2).subset (range_subset_iff.2 fun ω => ?_)
    rcases _root_.min_choice (σ ω) (σ' ω) with h | h <;> rw [h]
    · exact Or.inl ⟨ω, rfl⟩
    · exact Or.inr ⟨ω, rfl⟩

end Defs

/-! ### The first time of a finite set at which a property holds -/

section Hit

open Classical in
/-- The first `t ∈ F` with `t ≤ s'` and `p t`, or `s'` if there is none. -/
noncomputable def firstFinsetHit (F : Finset ℝ≥0) (p : ℝ≥0 → Prop) (s' : ℝ≥0) : ℝ≥0 :=
  if h : (F.filter fun t => t ≤ s' ∧ p t).Nonempty then
    (F.filter fun t => t ≤ s' ∧ p t).min' h
  else s'

variable {F : Finset ℝ≥0} {p : ℝ≥0 → Prop} {s' : ℝ≥0}

theorem firstFinsetHit_le : firstFinsetHit F p s' ≤ s' := by
  classical
  unfold firstFinsetHit
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.1
  · exact le_rfl

theorem firstFinsetHit_eq_or :
    firstFinsetHit F p s' = s' ∨ (firstFinsetHit F p s' ∈ F ∧ p (firstFinsetHit F p s')) := by
  classical
  unfold firstFinsetHit
  split_ifs with h
  · have := Finset.mem_filter.1 (Finset.min'_mem _ h)
    exact Or.inr ⟨this.1, this.2.2⟩
  · exact Or.inl rfl

theorem firstFinsetHit_le_of_mem {t : ℝ≥0} (ht : t ∈ F) (h1 : t ≤ s') (h2 : p t) :
    firstFinsetHit F p s' ≤ t := by
  classical
  have hmem : t ∈ F.filter fun t => t ≤ s' ∧ p t := Finset.mem_filter.2 ⟨ht, h1, h2⟩
  unfold firstFinsetHit
  split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact absurd ⟨t, hmem⟩ h

theorem firstFinsetHit_le_iff {t : ℝ≥0} :
    firstFinsetHit F p s' ≤ t ↔ s' ≤ t ∨ ∃ g ∈ F, g ≤ t ∧ g ≤ s' ∧ p g := by
  constructor
  · intro h
    rcases firstFinsetHit_eq_or (F := F) (p := p) (s' := s') with h' | ⟨hF, hp⟩
    · exact Or.inl (h' ▸ h)
    · exact Or.inr ⟨_, hF, h, firstFinsetHit_le, hp⟩
  · rintro (h | ⟨g, hg, hgt, hgs, hp⟩)
    · exact firstFinsetHit_le.trans h
    · exact (firstFinsetHit_le_of_mem hg hgs hp).trans hgt

/-- **The first hitting time in a finite set is a stopping time**: if `ρ` is a stopping time with
finitely many values and the event `p_t` is `ℱ_t`-measurable for every `t`, then the first
`t ∈ F` with `t ≤ ρ` and `p_t` (or `ρ`) is a stopping time with finitely many values. -/
theorem isFiniteStoppingTime_firstFinsetHit {P : ℝ≥0 → Ω → Prop}
    (hP : ∀ t, MeasurableSet[ℱ t] {ω | P t ω}) {ρ : Ω → ℝ≥0} (hρ : IsFiniteStoppingTime ℱ ρ)
    (F : Finset ℝ≥0) :
    IsFiniteStoppingTime ℱ (fun ω => firstFinsetHit F (fun t => P t ω) (ρ ω)) := by
  classical
  refine ⟨isStoppingTime_coe_iff.2 fun t => ?_, ?_⟩
  · have hset : {ω | firstFinsetHit F (fun t => P t ω) (ρ ω) ≤ t} =
        {ω | ρ ω ≤ t} ∪ ⋃ g ∈ F.filter (· ≤ t), ({ω | ρ ω < g}ᶜ ∩ {ω | P g ω}) := by
      ext ω
      simp only [mem_ofPred_eq, firstFinsetHit_le_iff, mem_union, mem_iUnion, Finset.mem_filter,
        mem_inter_iff, mem_compl_iff, not_lt, exists_prop]
      constructor
      · rintro (h | ⟨g, hg, hgt, hgs, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨g, ⟨hg, hgt⟩, hgs, hp⟩
      · rintro (h | ⟨g, ⟨hg, hgt⟩, hgs, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨g, hg, hgt, hgs, hp⟩
    rw [hset]
    refine (isStoppingTime_coe_iff.1 hρ.1 t).union (Finset.measurableSet_biUnion _ fun g hg => ?_)
    have hgt := (Finset.mem_filter.1 hg).2
    exact ℱ.mono hgt _ ((hρ.measurableSet_lt g).compl.inter (hP g))
  · refine (F.finite_toSet.union hρ.2).subset (range_subset_iff.2 fun ω => ?_)
    rcases firstFinsetHit_eq_or (F := F) (p := fun t => P t ω) (s' := ρ ω) with h | ⟨h, -⟩
    · rw [h]; exact Or.inr ⟨ω, rfl⟩
    · exact Or.inl h

end Hit

/-! ### Lenglart's inequality -/

section Lenglart

variable [IsProbabilityMeasure μ]

/-- **Lenglart's inequality** (p. 103; Jacod and Shiryaev (1987), Lemma I.3.30(a)) in continuous
time, for a predictable dominating process in the form `IsLevelAnnounceable`. Let `σ ≤ τ ≤ T` be
stopping times with finitely many values, and let `Z` be a process with `{σ ≤ t, Z_t ≥ ε}`
`ℱ_t`-measurable that is Lenglart-dominated by `A − A_σ` between `σ` and `τ`:
`∫⁻ (Z_κ)⁺ ≤ ∫⁻ (A_κ − A_σ)⁺` for every stopping time `σ ≤ κ ≤ τ` with finitely many values.
If `A` is almost surely nondecreasing, level-announceable, and `A_τ − A_σ` is integrable, then
for every finite set `F` of times, `ε > 0` and `η > 0`,
`P(∃ t ∈ F, σ ≤ t ≤ τ, Z_t ≥ ε) ≤ η / ε + P(A_τ − A_σ ≥ η)`.

The book's display is the case `σ = 0` (with `A_0 = 0` and `Z = M²`). Deviations: sup over a
finite set (any finite set; the full sup for cadlag `Z` is a monotone limit, not formalized),
stopping times with finitely many values, and the integrability of `A_τ − A_σ` (see the module
docstring). No sign condition on `Z` and no right-continuity are needed. -/
theorem measure_exists_mem_le_le_of_isLevelAnnounceable {Z A : ℝ≥0 → Ω → ℝ}
    {σ τ : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ) (hτ : IsFiniteStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω)
    (hZ : ∀ (t : ℝ≥0) (ε : ℝ), MeasurableSet[ℱ t] {ω | σ ω ≤ t ∧ ε ≤ Z t ω})
    (hdom : ∀ κ : Ω → ℝ≥0, IsFiniteStoppingTime ℱ κ → (∀ ω, σ ω ≤ κ ω) → (∀ ω, κ ω ≤ τ ω) →
      ∫⁻ ω, ENNReal.ofReal (Z (κ ω) ω) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal (A (κ ω) ω - A (σ ω) ω) ∂μ)
    (hAm : ∀ᵐ ω ∂μ, Monotone fun t => A t ω) (hann : IsLevelAnnounceable ℱ μ A)
    (hAi : Integrable (fun ω => A (τ ω) ω - A (σ ω) ω) μ) (F : Finset ℝ≥0) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    μ {ω | ∃ t ∈ F, σ ω ≤ t ∧ t ≤ τ ω ∧ ε ≤ Z t ω} ≤
      ENNReal.ofReal (η / ε) + μ {ω | η ≤ A (τ ω) ω - A (σ ω) ω} := by
  classical
  set E := {ω | ∃ t ∈ F, σ ω ≤ t ∧ t ≤ τ ω ∧ ε ≤ Z t ω} with hE
  set B := {ω | η ≤ A (τ ω) ω - A (σ ω) ω} with hB
  set D : Ω → ℝ := fun ω => A (τ ω) ω - A (σ ω) ω with hD
  have hDfin : ∫⁻ ω, ENNReal.ofReal (D ω) ∂μ ≠ ∞ := hAi.lintegral_lt_top.ne
  -- the bound with an additional slack `ζ`
  have hstep : ∀ ζ : ℝ, 0 < ζ →
      μ E ≤ ENNReal.ofReal ((η + ζ) / ε) + ENNReal.ofReal ζ + μ B := by
    intro ζ hζ
    obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hDfin
      (ENNReal.ofReal_pos.2 hζ).ne'
    obtain ⟨δ', hδ'0, hδ'δ⟩ := exists_between hδ
    set γ : ℝ≥0∞ := min δ' (ENNReal.ofReal ζ) with hγ
    have hγ0 : 0 < γ := lt_min hδ'0 (ENNReal.ofReal_pos.2 hζ)
    obtain ⟨ρ, hρ, hρle, hρ1, hρ2⟩ := hann σ τ hσ hτ hστ η hη γ hγ0
    set κ : Ω → ℝ≥0 := fun ω => firstFinsetHit F (fun t => σ ω ≤ t ∧ ε ≤ Z t ω) (ρ ω) with hκ
    have hκst : IsFiniteStoppingTime ℱ κ :=
      isFiniteStoppingTime_firstFinsetHit (P := fun t ω => σ ω ≤ t ∧ ε ≤ Z t ω)
        (fun t => hZ t ε) hρ F
    have hκρ : ∀ ω, κ ω ≤ ρ ω := fun ω => firstFinsetHit_le
    have hσκ : ∀ ω, σ ω ≤ κ ω := fun ω => by
      rcases firstFinsetHit_eq_or (F := F) (p := fun t => σ ω ≤ t ∧ ε ≤ Z t ω) (s' := ρ ω)
        with h | ⟨-, h⟩
      · rw [show κ ω = ρ ω from h]; exact (hρle ω).1
      · exact h.1
    -- the measurable event of a hit before `ρ`
    set E1 := ⋃ t ∈ F, ({ω | ρ ω < t}ᶜ ∩ {ω | σ ω ≤ t ∧ ε ≤ Z t ω}) with hE1
    have hE1m : MeasurableSet E1 := Finset.measurableSet_biUnion _ fun t _ =>
      ℱ.le t _ ((hρ.measurableSet_lt t).compl.inter (hZ t ε))
    have hE1Z : ∀ ω ∈ E1, ε ≤ Z (κ ω) ω := by
      intro ω hω
      simp only [hE1, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt,
        exists_prop] at hω
      obtain ⟨t, ht, htρ, hσt, hZt⟩ := hω
      rcases firstFinsetHit_eq_or (F := F) (p := fun t => σ ω ≤ t ∧ ε ≤ Z t ω) (s' := ρ ω)
        with h | ⟨-, h⟩
      · have hle : κ ω ≤ t :=
          firstFinsetHit_le_of_mem (p := fun t => σ ω ≤ t ∧ ε ≤ Z t ω) ht htρ ⟨hσt, hZt⟩
        have : κ ω = t := le_antisymm hle (by rw [show κ ω = ρ ω from h]; exact htρ)
        rw [this]; exact hZt
      · exact h.2
    have hmarkov : ENNReal.ofReal ε * μ E1 ≤ ∫⁻ ω, ENNReal.ofReal (Z (κ ω) ω) ∂μ := by
      rw [← lintegral_indicator_const hE1m]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ E1
      · rw [indicator_of_mem hω]; exact ENNReal.ofReal_le_ofReal (hE1Z ω hω)
      · rw [indicator_of_notMem hω]; exact bot_le
    set bad := {ω | η ≤ A (ρ ω) ω - A (σ ω) ω} with hbad
    have hbadδ : μ (toMeasurable μ bad) < δ := by
      rw [measure_toMeasurable]
      exact (hρ1.trans (min_le_left _ _)).trans_lt hδ'δ
    have hchain : ∫⁻ ω, ENNReal.ofReal (Z (κ ω) ω) ∂μ ≤
        ENNReal.ofReal η + ENNReal.ofReal ζ := by
      calc ∫⁻ ω, ENNReal.ofReal (Z (κ ω) ω) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (A (κ ω) ω - A (σ ω) ω) ∂μ :=
            hdom κ hκst hσκ fun ω => (hκρ ω).trans (hρle ω).2
        _ ≤ ∫⁻ ω, (ENNReal.ofReal η +
              (toMeasurable μ bad).indicator (fun ω => ENNReal.ofReal (D ω)) ω) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hAm] with ω hω
            by_cases hb : ω ∈ bad
            · rw [indicator_of_mem (subset_toMeasurable μ bad hb)]
              refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
              have := hω ((hκρ ω).trans (hρle ω).2)
              simp only [hD]
              linarith
            · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
              have := hω (hκρ ω)
              simp only [hbad, mem_ofPred_eq, not_le] at hb
              linarith
        _ = ENNReal.ofReal η + ∫⁻ ω in toMeasurable μ bad, ENNReal.ofReal (D ω) ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator (measurableSet_toMeasurable _ _)]
        _ ≤ ENNReal.ofReal η + ENNReal.ofReal ζ := add_le_add le_rfl (hδs _ hbadδ).le
    have hE1b : μ E1 ≤ ENNReal.ofReal ((η + ζ) / ε) := by
      rw [ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le
        (Or.inl (by simpa using hε)) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
        ENNReal.ofReal_add hη.le hζ.le]
      exact hmarkov.trans hchain
    set E2 := {ω | ρ ω < τ ω ∧ A (τ ω) ω - A (σ ω) ω < η} with hE2
    have hcover : E ⊆ E1 ∪ E2 ∪ B := by
      rintro ω ⟨t, ht, hσt, htτ, hZt⟩
      by_cases htρ : t ≤ ρ ω
      · left; left
        simp only [hE1, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt,
          exists_prop]
        exact ⟨t, ht, htρ, hσt, hZt⟩
      · by_cases hb : η ≤ A (τ ω) ω - A (σ ω) ω
        · right; exact hb
        · left; right; exact ⟨(not_le.1 htρ).trans_le htτ, not_le.1 hb⟩
    calc μ E ≤ μ E1 + μ E2 + μ B :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal ((η + ζ) / ε) + ENNReal.ofReal ζ + μ B :=
          add_le_add (add_le_add hE1b (hρ2.trans (min_le_right _ _))) le_rfl
  -- let the slack tend to zero
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((η + 1 / ((n : ℝ) + 1)) / ε) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) + μ B) atTop
      (𝓝 (ENNReal.ofReal (η / ε) + ENNReal.ofReal 0 + μ B)) := by
    refine ((ENNReal.tendsto_ofReal ?_).add (ENNReal.tendsto_ofReal h0)).add tendsto_const_nhds
    simpa using (h0.const_add η).div_const ε
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hstep _ (by positivity)

/-- **Lenglart's inequality for square-integrable martingales** (the display on p. 103), in sup
form over a finite set and from a base stopping time: let `X` be a square-integrable martingale
and `A` an almost surely nondecreasing, level-announceable process with `X² − A` a martingale
(the compensator property of the predictable quadratic variation `⟨X⟩`). For stopping times
`σ ≤ τ` with finitely many values, a finite set `F` of times, `ε > 0` and `η > 0`,
`P(∃ t ∈ F, σ ≤ t ≤ τ, (X_t − X_σ)² ≥ ε) ≤ η / ε + P(A_τ − A_σ ≥ η)`.

With `σ = 0` this is the book's display for the martingale `X − X_0`. The compensator may jump;
compare `measure_lt_abs_sub_le_of_continuous_compensator` (continuous compensators). -/
theorem measure_exists_mem_le_sq_sub_le_of_isLevelAnnounceable {X A : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hX2 : ∀ t, MemLp (X t) 2 μ)
    (hY : Martingale (fun t ω => X t ω ^ 2 - A t ω) ℱ μ)
    (hAm : ∀ᵐ ω ∂μ, Monotone fun t => A t ω) (hann : IsLevelAnnounceable ℱ μ A)
    {σ τ : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ) (hτ : IsFiniteStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) (F : Finset ℝ≥0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    μ {ω | ∃ t ∈ F, σ ω ≤ t ∧ t ≤ τ ω ∧ ε ≤ (X t ω - X (σ ω) ω) ^ 2} ≤
      ENNReal.ofReal (η / ε) + μ {ω | η ≤ A (τ ω) ω - A (σ ω) ω} := by
  classical
  obtain ⟨T, hT⟩ := hτ.2.bddAbove
  have hτT : ∀ ω, τ ω ≤ T := fun ω => hT ⟨ω, rfl⟩
  have hAi : ∀ t, Integrable (A t) μ := fun t => by
    have : A t = fun ω => X t ω ^ 2 - (X t ω ^ 2 - A t ω) := funext fun ω => by ring
    rw [this]
    exact (hX2 t).integrable_sq.sub (hY.integrable t)
  refine measure_exists_mem_le_le_of_isLevelAnnounceable
    (Z := fun t ω => (X t ω - X (σ ω) ω) ^ 2)
    hσ hτ hστ (fun t ε => ?_) (fun κ hκ hσκ hκτ => ?_) hAm hann
    ((integrable_apply_of_finite_range hAi hτ.1 hτ.2).sub
      (integrable_apply_of_finite_range hAi hσ.1 hσ.2)) F hε hη
  · -- measurability of the events
    have : {ω | σ ω ≤ t ∧ ε ≤ (X t ω - X (σ ω) ω) ^ 2} =
        ⋃ v ∈ hσ.2.toFinset.filter (· ≤ t),
          ({ω | σ ω = v} ∩ {ω | ε ≤ (X t ω - X v ω) ^ 2}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_range, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨σ ω, ⟨⟨ω, rfl⟩, h1⟩, rfl, h2⟩
      · rintro ⟨v, ⟨-, hv⟩, rfl, h⟩
        exact ⟨hv, h⟩
    rw [this]
    refine Finset.measurableSet_biUnion _ fun v hv => ?_
    have hvt := (Finset.mem_filter.1 hv).2
    refine (ℱ.mono hvt _ (measurableSet_eq_of_isStoppingTime_coe hσ.1 hσ.2 v)).inter ?_
    exact measurableSet_le measurable_const
      ((((hX.stronglyAdapted t).measurable).sub
        ((hX.stronglyAdapted v).measurable.mono (ℱ.mono hvt) le_rfl)).pow_const 2)
  · -- Lenglart domination through the isometry
    have hiso := integral_sq_sub_eq_integral_sub_of_martingale hX hX2 hY hσ.1 hκ.1 hσ.2 hκ.2
      hσκ (fun ω => (hκτ ω).trans (hτT ω))
    have hsq : Integrable (fun ω => (X (κ ω) ω - X (σ ω) ω) ^ 2) μ :=
      ((memLp_apply_of_finite_range hX2 hκ.1 hκ.2).sub
        (memLp_apply_of_finite_range hX2 hσ.1 hσ.2)).integrable_sq
    have hAκ : Integrable (fun ω => A (κ ω) ω - A (σ ω) ω) μ :=
      (integrable_apply_of_finite_range hAi hκ.1 hκ.2).sub
        (integrable_apply_of_finite_range hAi hσ.1 hσ.2)
    refine le_of_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun ω => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hAκ
        (by filter_upwards [hAm] with ω hω; exact sub_nonneg.2 (hω (hσκ ω))), hiso]

/-- **Lenglart's inequality for increments** (p. 103) with a level-announceable (predictable)
compensator, which may jump: for a square-integrable martingale `X`, an almost surely
nondecreasing, level-announceable `A` with `X² − A` a martingale, stopping times `σ ≤ σ'` with
finitely many values, `r > 0` and `η > 0`,
`P(|X_{σ'} − X_σ| > r) ≤ η / r² + P(A_{σ'} − A_σ ≥ η)`. This is the form used in the proof of
Theorem 1.14.27 (p. 104). -/
theorem measure_lt_abs_sub_le_of_isLevelAnnounceable {X A : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hX2 : ∀ t, MemLp (X t) 2 μ)
    (hY : Martingale (fun t ω => X t ω ^ 2 - A t ω) ℱ μ)
    (hAm : ∀ᵐ ω ∂μ, Monotone fun t => A t ω) (hann : IsLevelAnnounceable ℱ μ A)
    {σ σ' : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ) (hσ' : IsFiniteStoppingTime ℱ σ')
    (hle : ∀ ω, σ ω ≤ σ' ω) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    μ {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤
      ENNReal.ofReal (η / r ^ 2) + μ {ω | η ≤ A (σ' ω) ω - A (σ ω) ω} := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (measure_exists_mem_le_sq_sub_le_of_isLevelAnnounceable hX hX2 hY hAm hann hσ hσ' hle
      hσ'.2.toFinset (pow_pos hr 2) hη)
  refine ⟨σ' ω, by simp, hle ω, le_rfl, ?_⟩
  rw [← sq_abs (X (σ' ω) ω - X (σ ω) ω)]
  exact pow_le_pow_left₀ hr.le (le_of_lt hω) 2

end Lenglart

/-! ### Sufficient conditions for level announceability -/

section Sufficient

/-- **A deterministic nondecreasing process is level-announceable**, for every filtration and
every measure, whatever its jumps: from `σ`, stop at the largest value `w ≥ σ` of `σ'` with
`a_w − a_σ < η` (or at `σ`), which is known at time `σ`. Both events of `IsLevelAnnounceable`
are then empty. -/
theorem isLevelAnnounceable_of_deterministic {a : ℝ≥0 → ℝ} (ha : Monotone a) :
    IsLevelAnnounceable ℱ μ (fun t _ => a t) := by
  classical
  intro σ σ' hσ hσ' hle η hη γ _
  set S : ℝ≥0 → Finset ℝ≥0 := fun v =>
    insert v (hσ'.2.toFinset.filter fun w => v ≤ w ∧ a w - a v < η) with hS
  set ψ : ℝ≥0 → ℝ≥0 := fun v => (S v).max' (Finset.insert_nonempty _ _) with hψ
  have hvψ : ∀ v, v ≤ ψ v := fun v => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hψa : ∀ v, a (ψ v) - a v < η := fun v => by
    rcases Finset.mem_insert.1 ((S v).max'_mem (Finset.insert_nonempty _ _)) with h | h
    · have h' : ψ v = v := h
      rw [h', sub_self]
      exact hη
    · exact (Finset.mem_filter.1 h).2.2
  have hψσ' : ∀ ω, a (σ' ω) - a (σ ω) < η → σ' ω ≤ ψ (σ ω) := fun ω h =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨by simp, hle ω, h⟩))
  refine ⟨fun ω => min (σ' ω) (ψ (σ ω)), ⟨?_, ?_⟩,
    fun ω => ⟨le_min (hle ω) (hvψ _), min_le_left _ _⟩, ?_, ?_⟩
  · refine isStoppingTime_coe_iff.2 fun t => ?_
    have : {ω | min (σ' ω) (ψ (σ ω)) ≤ t} =
        {ω | σ' ω ≤ t} ∪ ⋃ v ∈ hσ.2.toFinset.filter (fun v => ψ v ≤ t), {ω | σ ω = v} := by
      ext ω
      simp only [mem_ofPred_eq, min_le_iff, mem_union, mem_iUnion, Finset.mem_filter,
        Set.Finite.mem_toFinset, mem_range, exists_prop]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨σ ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
      · rintro (h | ⟨v, ⟨-, hv⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr hv
    rw [this]
    refine (isStoppingTime_coe_iff.1 hσ'.1 t).union
      (Finset.measurableSet_biUnion _ fun v hv => ?_)
    exact ℱ.mono ((hvψ v).trans (Finset.mem_filter.1 hv).2) _
      (measurableSet_eq_of_isStoppingTime_coe hσ.1 hσ.2 v)
  · refine (hσ'.2.union (hσ.2.image ψ)).subset (range_subset_iff.2 fun ω => ?_)
    rcases min_choice (σ' ω) (ψ (σ ω)) with h | h <;> rw [h]
    · exact Or.inl ⟨ω, rfl⟩
    · exact Or.inr ⟨σ ω, ⟨ω, rfl⟩, rfl⟩
  · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
    have h1 := ha (min_le_right (σ' ω) (ψ (σ ω)))
    have h2 := hψa (σ ω)
    simp only [mem_ofPred_eq] at hω
    linarith
  · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
    obtain ⟨h1, h2⟩ := hω
    have := hψσ' ω h2
    exact absurd (min_eq_left this ▸ h1) (lt_irrefl _)

/-- The value of a measurable process at a stopping time with finitely many values is
measurable. -/
theorem measurable_apply_of_isFiniteStoppingTime {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, Measurable (A t)) {σ : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ) :
    Measurable fun ω => A (σ ω) ω := by
  classical
  have : (fun ω => A (σ ω) ω) =
      fun ω => ∑ v ∈ hσ.2.toFinset, {ω | σ ω = v}.indicator (A v) ω := by
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [indicator_of_mem (show ω ∈ {ω' | σ ω' = σ ω} from rfl)]
    · intro b _ hb
      exact indicator_of_notMem (show ω ∉ {ω | σ ω = b} from fun h => hb (Eq.symm h)) _
    · intro h
      exact absurd (by simp) h
  rw [this]
  exact Finset.measurable_fun_sum _ fun v _ =>
    (hA v).indicator (ℱ.le v _ (measurableSet_eq_of_isStoppingTime_coe hσ.1 hσ.2 v))

/-- **An adapted process with almost surely nondecreasing and continuous paths is
level-announceable** (for a finite measure). From `σ`, stop at the first time of a fine finite
grid at which `A − A_σ` reaches `η − κ`: by continuity the overshoot is eventually below `κ`, so
`A_ρ − A_σ < η` outside an event of small probability, and an early stop forces
`η − κ ≤ A_{σ'} − A_σ`, an event of small probability on `{A_{σ'} − A_σ < η}` for small `κ`.
Together with `measure_lt_abs_sub_le_of_isLevelAnnounceable` this recovers
`measure_lt_abs_sub_le_of_continuous_compensator` for `η > 0`. -/
theorem isLevelAnnounceable_of_continuous [IsFiniteMeasure μ] {A : ℝ≥0 → Ω → ℝ}
    (hAad : StronglyAdapted ℱ A)
    (hA : ∀ᵐ ω ∂μ, Monotone (fun t => A t ω) ∧ Continuous (fun t => A t ω)) :
    IsLevelAnnounceable ℱ μ A := by
  classical
  intro σ σ' hσ hσ' hle η hη γ hγ
  obtain ⟨T, hT⟩ := hσ'.2.bddAbove
  have hσ'T : ∀ ω, σ' ω ≤ T := fun ω => hT ⟨ω, rfl⟩
  have hAm : ∀ t, Measurable (A t) := fun t => (hAad t).measurable.mono (ℱ.le t) le_rfl
  have hAσ := measurable_apply_of_isFiniteStoppingTime hAm hσ
  have hAσ' := measurable_apply_of_isFiniteStoppingTime hAm hσ'
  -- step 1: the level `η − κ` with `P(η − κ ≤ A_{σ'} − A_σ < η)` small
  set S : ℕ → Set Ω := fun j => {ω | η - η / (j + 2) ≤ A (σ' ω) ω - A (σ ω) ω ∧
    A (σ' ω) ω - A (σ ω) ω < η} with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (measurableSet_le measurable_const (hAσ'.sub hAσ)).inter
      (measurableSet_lt (hAσ'.sub hAσ) measurable_const)
  have hSanti : Antitone S := fun i j hij ω hω => by
    refine ⟨le_trans ?_ hω.1, hω.2⟩
    have hi : (0 : ℝ) < i + 2 := by positivity
    have hij' : (i : ℝ) + 2 ≤ j + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have : η / (j + 2) ≤ η / (i + 2) := div_le_div_of_nonneg_left hη.le hi hij'
    linarith
  have hSinter : (⋂ j, S j) = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    simp only [mem_iInter] at hω
    have hlt := (hω 0).2
    set d := A (σ' ω) ω - A (σ ω) ω
    obtain ⟨j, hj⟩ := exists_nat_gt (η / (η - d))
    have hpos : 0 < η - d := by linarith
    have h1 := (hω j).1
    have hj2 : η / (η - d) < (j : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ hpos] at hj2
    have : η / ((j : ℝ) + 2) < η - d := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hSlim : Tendsto (fun j => μ (S j)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hSm j).nullMeasurableSet) hSanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hSinter, measure_empty] at this
  obtain ⟨j, hj⟩ := (hSlim.eventually (gt_mem_nhds hγ)).exists
  set κ : ℝ := η / (j + 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκη : κ < η := by
    rw [hκ, div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  -- step 2: stop at the first grid time with an increase of `η − κ`
  set G : ℕ → Finset ℝ≥0 := fun m => hσ.2.toFinset ∪ hσ'.2.toFinset ∪
    (Finset.range (m + 1)).image fun i : ℕ => T * i / (m + 1) with hG
  have hσG : ∀ m ω, σ ω ∈ G m := fun m ω => by
    simp only [hG, Finset.mem_union, Set.Finite.mem_toFinset, mem_range]
    exact Or.inl (Or.inl ⟨ω, rfl⟩)
  have hσ'G : ∀ m ω, σ' ω ∈ G m := fun m ω => by
    simp only [hG, Finset.mem_union, Set.Finite.mem_toFinset, mem_range]
    exact Or.inl (Or.inr ⟨ω, rfl⟩)
  set ρ : ℕ → Ω → ℝ≥0 := fun m ω =>
    firstGridIncrease (G m) (fun t => A t ω) (η - κ) (σ ω) (σ' ω) with hρ
  have hρst : ∀ m, IsFiniteStoppingTime ℱ (ρ m) := fun m =>
    ⟨isStoppingTime_firstGridIncrease hAad hσ.1 hσ'.1 hσ.2 hle (hσ'G m) (η - κ),
      (G m).finite_toSet.subset (range_subset_iff.2 fun ω =>
        firstGridIncrease_mem (hσ'G m ω))⟩
  set bad : ℕ → Set Ω := fun m => {ω | η ≤ A (ρ m ω) ω - A (σ ω) ω} with hbad
  have hbadm : ∀ m, MeasurableSet (bad m) := fun m =>
    measurableSet_le measurable_const
      ((measurable_apply_of_isFiniteStoppingTime hAm (hρst m)).sub hAσ)
  have hbadlim : Tendsto (fun m => μ (bad m)) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      (A := ∅) MeasurableSet.empty hbadm ?_
    · rwa [measure_empty] at this
    filter_upwards [hA] with ω hω
    have huc : UniformContinuousOn (fun t => A t ω) (Iic T) :=
      (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hω.2.continuousOn
    obtain ⟨δ₀, hδ₀, hδw⟩ := Metric.uniformContinuousOn_iff.1 huc κ hκ0
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (T : ℝ) / δ₀)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd : 2 * (T : ℝ) / ((n : ℝ) + 1) < δ₀ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ₀] at hN
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      nlinarith
    have hover := max_sub_sub_lt_of_firstGridIncrease (a := fun t => A t ω) (hle ω) (hσG n ω)
      (hσ'T ω) (sub_nonneg.2 hκη.le) hκ0 (d := 2 * (T : ℝ) / ((n : ℝ) + 1))
      (fun x hx hxT => by
        obtain ⟨i, hi, hix, hid⟩ := exists_uniformGrid_lt T n hx hxT
        exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), hix, hid⟩)
      fun u v hu hv huv => by
        have := hδw u hu v hv (by rw [NNReal.dist_eq]; linarith)
        rwa [Real.dist_eq] at this
    simp only [hbad, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have := le_max_left (A (ρ n ω) ω - A (σ ω) ω - (η - κ)) 0
    linarith
  obtain ⟨m, hm⟩ := (hbadlim.eventually (gt_mem_nhds hγ)).exists
  refine ⟨ρ m, hρst m, fun ω => ⟨le_firstGridIncrease (hle ω), firstGridIncrease_le⟩, hm.le,
    le_trans (measure_mono_ae ?_) hj.le⟩
  filter_upwards [hA] with ω hω hmem
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨?_, h2⟩
  rcases firstGridIncrease_eq_or (G := G m) (a := fun t => A t ω) (η := η - κ) (s := σ ω)
    (s' := σ' ω) with h | h
  · exact absurd (show ρ m ω = σ' ω from h ▸ rfl) (ne_of_lt h1)
  · have := hω.1 (firstGridIncrease_le (G := G m) (a := fun t => A t ω) (η := η - κ)
      (s := σ ω) (s' := σ' ω))
    simp only at h this
    simp only [hκ] at h ⊢
    linarith

end Sufficient

end EmpiricalProcess
