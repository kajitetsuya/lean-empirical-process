/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Outer integrals and measurable majorants

van der Vaart and Wellner (2023), §1.2, pp. 6–9, for maps into `[0, ∞]`.

For an arbitrary map `T : Ω → [0, ∞]` the *outer integral* is
`E*T = inf {E U : U ≥ T, U measurable}` (p. 6). The *minimal measurable majorant* (measurable
cover) `T*` is a measurable `T* ≥ T` with `T* ≤ U` almost surely for every measurable `U` with
`U ≥ T` almost surely (Lemma 1.2.1), and `E*T = E T*`. Outer probabilities are Mathlib's outer
measure: `μ B` for an arbitrary set `B` is the infimum over measurable supersets.

The inner integral `E_*T` of a `[0, ∞]`-valued map is Mathlib's `lintegral`, the supremum of the
integrals of measurable simple functions below `T`.

The book treats maps into the extended real line; for `[0, ∞]`-valued maps the question whether
`E U` exists does not arise. The construction of `T*` here uses the measurable hulls
`toMeasurable μ {T > q}` for rational `q` instead of the book's `arctan` argument. The
minimality (ii) is stated for a finite measure, which covers the book's probability space; an
s-finite measure would suffice.

## Main declarations

* `outerLIntegral μ T`, `measurableCover μ T`.
* `measurable_measurableCover`, `le_measurableCover`, `measurableCover_ae_le`:
  **Lemma 1.2.1** (i), (ii); `outerLIntegral_eq_lintegral_measurableCover`: `E*T = E T*`.
* `measurableCover_ae_eq_of`: uniqueness up to null sets; `outerLIntegral_of_measurable`,
  `outerLIntegral_mono`, `lintegral_le_outerLIntegral` (`E_* ≤ E*`).
* Lemma 1.2.2 for `[0, ∞]`-valued maps: (i) `measurableCover_add_ae_le`,
  `measurableCover_add_ae_eq_of_measurable`; (iv) `measurableCover_mul_ae_eq_of_measurable`
  (measurable finite `S ≥ 0`); (vi) `measurableCover_indicator_ae_eq`; (viii)
  `measurableCover_sup_ae_eq`; (ix) `measurableCover_inf_ae_le`,
  `measurableCover_inf_ae_eq_of_measurable`; the final assertion
  `measure_lt_eq_measure_lt_measurableCover`. Parts (ii), (iii), (v), (vii) involve differences,
  signs or absolute values and concern extended-real maps; they are in
  `EmpiricalProcess.Outer.Signed`, with (i), (vi), (viii), (ix) for extended-real maps.
* **Lemma 1.2.3** (i), first part (`P*(B) = E* 1_B`): `measure_eq_outerLIntegral_indicator`;
  (ii): `measurableCover_indicator_one_ae_eq_of`, `measurableCover_indicator_one_ae_eq`. The
  second part of (i) (`P_*(B) = E_* 1_B`) and part (iii) involve inner covers and are not
  formalized here.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S T U : Ω → ℝ≥0∞}

/-- The outer integral `E*T = inf {∫ U : U ≥ T measurable}` (p. 6). -/
noncomputable def outerLIntegral (μ : Measure Ω) (T : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (U : Ω → ℝ≥0∞) (_ : Measurable U) (_ : ∀ ω, T ω ≤ U ω), ∫⁻ ω, U ω ∂μ

/-- A minimal measurable majorant `T*` (Lemma 1.2.1), built from the measurable hulls of the
level sets `{T > q}`, `q` rational. -/
noncomputable def measurableCover (μ : Measure Ω) (T : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ := fun ω =>
  ⨆ q : ℚ, (toMeasurable μ {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T ω}).indicator
    (fun _ => ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)) ω

theorem measurable_measurableCover (μ : Measure Ω) (T : Ω → ℝ≥0∞) :
    Measurable (measurableCover μ T) :=
  Measurable.iSup fun _ => measurable_const.indicator (measurableSet_toMeasurable _ _)

/-- **Lemma 1.2.1 (i)** (p. 6): `T ≤ T*` everywhere. -/
theorem le_measurableCover (μ : Measure Ω) (T : Ω → ℝ≥0∞) (ω : Ω) :
    T ω ≤ measurableCover μ T ω := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨q, -, hrq, hqT⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hr
  refine hrq.le.trans (le_iSup_of_le q ?_)
  rw [indicator_of_mem (subset_toMeasurable μ _ (show ω ∈ {ω | _ < T ω} from hqT))]

/-- The measurable hull of `s` lies, up to a null set, in every measurable superset of `s`
(finite measure). -/
theorem measure_toMeasurable_diff_eq_zero [IsFiniteMeasure μ] {s B : Set Ω}
    (hB : MeasurableSet B) (hsB : s ⊆ B) : μ (toMeasurable μ s \ B) = 0 := by
  have h1 : μ (toMeasurable μ s) = μ (toMeasurable μ s ∩ B) + μ (toMeasurable μ s \ B) :=
    (measure_inter_add_sdiff _ hB).symm
  have h2 : μ (toMeasurable μ s) ≤ μ (toMeasurable μ s ∩ B) := by
    rw [measure_toMeasurable]
    exact measure_mono fun x hx => ⟨subset_toMeasurable μ s hx, hsB hx⟩
  have hfin : μ (toMeasurable μ s ∩ B) ≠ ⊤ := measure_ne_top _ _
  have := h1.symm.le.trans h2
  have h3 : μ (toMeasurable μ s ∩ B) + μ (toMeasurable μ s \ B) ≤
      μ (toMeasurable μ s ∩ B) + 0 := by
    simpa using this
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).1 h3) bot_le

/-- **Lemma 1.2.1 (ii)** (p. 6): `T* ≤ U` almost surely for every measurable `U` with `T ≤ U` almost
surely (finite measure). -/
theorem measurableCover_ae_le [IsFiniteMeasure μ] (hU : Measurable U) (h : T ≤ᵐ[μ] U) :
    measurableCover μ T ≤ᵐ[μ] U := by
  set N := toMeasurable μ {ω | U ω < T ω} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact measure_mono_null (fun ω hω => not_le.2 hω) (ae_iff.1 h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  -- for each rational level, the hull lies in `{q < U} ∪ N` up to a null set
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      ω ∈ toMeasurable μ {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T ω} →
        ω ∈ {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < U ω} ∪ N := by
    intro q
    have hB : MeasurableSet ({ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < U ω} ∪ N) :=
      (measurableSet_lt measurable_const hU).union hNm
    have hsub : {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T ω} ⊆
        {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < U ω} ∪ N := by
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
  by_cases hm : ω ∈ toMeasurable μ {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T ω}
  · rw [indicator_of_mem hm]
    rcases hω q hm with h1 | h1
    · exact le_of_lt h1
    · exact absurd h1 hωN
  · rw [indicator_of_notMem hm]
    exact zero_le

theorem lintegral_le_outerLIntegral (μ : Measure Ω) (T : Ω → ℝ≥0∞) :
    ∫⁻ ω, T ω ∂μ ≤ outerLIntegral μ T :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun hTU => lintegral_mono hTU

theorem outerLIntegral_le_lintegral (hU : Measurable U) (hTU : ∀ ω, T ω ≤ U ω) :
    outerLIntegral μ T ≤ ∫⁻ ω, U ω ∂μ :=
  iInf_le_of_le U (iInf_le_of_le hU (iInf_le (fun _ => ∫⁻ ω, U ω ∂μ) hTU))

/-- `E*T = E T*` (Lemma 1.2.1, p. 6). For any other `T*` satisfying (i) and (ii) the same holds,
since it equals `measurableCover μ T` almost surely (`measurableCover_ae_eq_of`). -/
theorem outerLIntegral_eq_lintegral_measurableCover [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) :
    outerLIntegral μ T = ∫⁻ ω, measurableCover μ T ω ∂μ := by
  refine le_antisymm (outerLIntegral_le_lintegral (measurable_measurableCover μ T)
    (le_measurableCover μ T)) ?_
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
  exact lintegral_mono_ae (measurableCover_ae_le hU (Eventually.of_forall hTU))

/-- The outer integral of a measurable map is its integral. -/
theorem outerLIntegral_of_measurable (hT : Measurable T) :
    outerLIntegral μ T = ∫⁻ ω, T ω ∂μ :=
  le_antisymm (outerLIntegral_le_lintegral hT fun _ => le_rfl) (lintegral_le_outerLIntegral μ T)

theorem outerLIntegral_mono (h : ∀ ω, S ω ≤ T ω) : outerLIntegral μ S ≤ outerLIntegral μ T :=
  le_iInf fun _ => le_iInf fun hU => le_iInf fun hTU =>
    outerLIntegral_le_lintegral hU fun ω => (h ω).trans (hTU ω)

/-- Uniqueness of the measurable cover up to null sets: a measurable majorant `V` of `T` that is
almost surely below every measurable almost-sure majorant equals `T*` almost surely. -/
theorem measurableCover_ae_eq_of [IsFiniteMeasure μ] {V : Ω → ℝ≥0∞} (hV : Measurable V)
    (hTV : ∀ ω, T ω ≤ V ω) (hmin : V ≤ᵐ[μ] measurableCover μ T) :
    measurableCover μ T =ᵐ[μ] V :=
  (measurableCover_ae_le hV (Eventually.of_forall hTV)).antisymm hmin

/-- `T*` is almost surely below every measurable almost-sure majorant, in particular the cover of
any larger map (monotonicity of covers). -/
theorem measurableCover_mono_ae [IsFiniteMeasure μ] (h : S ≤ᵐ[μ] T) :
    measurableCover μ S ≤ᵐ[μ] measurableCover μ T :=
  measurableCover_ae_le (measurable_measurableCover μ T)
    (h.trans (Eventually.of_forall (le_measurableCover μ T)))

theorem measurableCover_ae_eq_of_measurable [IsFiniteMeasure μ] (hT : Measurable T) :
    measurableCover μ T =ᵐ[μ] T :=
  measurableCover_ae_le hT (Eventually.of_forall fun _ => le_rfl)
    |>.antisymm (Eventually.of_forall (le_measurableCover μ T))

/-! ### Lemma 1.2.2 for `[0, ∞]`-valued maps -/

/-- **Lemma 1.2.2 (i)** (p. 7), inequality: `(S + T)* ≤ S* + T*`. -/
theorem measurableCover_add_ae_le [IsFiniteMeasure μ] :
    measurableCover μ (S + T) ≤ᵐ[μ] measurableCover μ S + measurableCover μ T :=
  measurableCover_ae_le ((measurable_measurableCover μ S).add (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω => add_le_add (le_measurableCover μ S ω)
      (le_measurableCover μ T ω))

/-- **Lemma 1.2.2 (i)** (p. 7), equality for measurable `S`: `(S + T)* = S + T*`. -/
theorem measurableCover_add_ae_eq_of_measurable [IsFiniteMeasure μ] (hS : Measurable S) :
    measurableCover μ (S + T) =ᵐ[μ] S + measurableCover μ T := by
  set W := measurableCover μ (S + T)
  have hW : Measurable W := measurable_measurableCover μ _
  -- `T ≤ W − S` where `S` is finite
  set W' : Ω → ℝ≥0∞ := fun ω => if S ω = ⊤ then ⊤ else W ω - S ω with hW'
  have hW'm : Measurable W' :=
    Measurable.ite (measurableSet_eq_fun hS measurable_const) measurable_const (hW.sub hS)
  have hTW' : ∀ ω, T ω ≤ W' ω := by
    intro ω
    simp only [hW']
    split_ifs with h
    · exact le_top
    · exact ENNReal.le_sub_of_add_le_left h (le_measurableCover μ (S + T) ω)
  have hT' := measurableCover_ae_le (μ := μ) hW'm (Eventually.of_forall hTW')
  refine (measurableCover_ae_le (hS.add (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω => add_le_add le_rfl (le_measurableCover μ T ω))).antisymm ?_
  filter_upwards [hT'] with ω hω
  simp only [Pi.add_apply, hW'] at hω ⊢
  split_ifs at hω with h
  · have : W ω = ⊤ := by
      have := le_measurableCover μ (S + T) ω
      simp only [Pi.add_apply, h, top_add] at this
      exact top_le_iff.1 this
    exact le_top.trans_eq this.symm
  · have hSW : S ω ≤ W ω := le_self_add.trans (le_measurableCover μ (S + T) ω)
    calc S ω + measurableCover μ T ω ≤ S ω + (W ω - S ω) := add_le_add le_rfl hω
      _ = W ω := add_tsub_cancel_of_le hSW

/-- **Lemma 1.2.2 (iv)** (p. 7) for a measurable finite-valued `S ≥ 0`: `(S T)* = S T*`. -/
theorem measurableCover_mul_ae_eq_of_measurable [IsFiniteMeasure μ] {S : Ω → ℝ≥0}
    (hS : Measurable S) :
    measurableCover μ (fun ω => (S ω : ℝ≥0∞) * T ω) =ᵐ[μ]
      fun ω => (S ω : ℝ≥0∞) * measurableCover μ T ω := by
  set W := measurableCover μ (fun ω => (S ω : ℝ≥0∞) * T ω)
  have hW : Measurable W := measurable_measurableCover μ _
  have hS' : Measurable fun ω => (S ω : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hS
  set W' : Ω → ℝ≥0∞ := fun ω => if S ω = 0 then ⊤ else W ω / S ω with hW'
  have hW'm : Measurable W' :=
    Measurable.ite (measurableSet_eq_fun hS measurable_const) measurable_const (hW.div hS')
  have hTW' : ∀ ω, T ω ≤ W' ω := by
    intro ω
    simp only [hW']
    split_ifs with h
    · exact le_top
    · rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast h)) (Or.inl ENNReal.coe_ne_top),
        mul_comm]
      exact le_measurableCover μ (fun ω => (S ω : ℝ≥0∞) * T ω) ω
  have hT' := measurableCover_ae_le (μ := μ) hW'm (Eventually.of_forall hTW')
  refine (measurableCover_ae_le (hS'.mul (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω =>
      mul_le_mul_of_nonneg_left (le_measurableCover μ T ω) zero_le)).antisymm ?_
  filter_upwards [hT'] with ω hω
  simp only [hW'] at hω
  split_ifs at hω with h
  · simp [h]
  · calc (S ω : ℝ≥0∞) * measurableCover μ T ω ≤ S ω * (W ω / S ω) := by gcongr
      _ = W ω := ENNReal.mul_div_cancel (by exact_mod_cast h) ENNReal.coe_ne_top

/-- **Lemma 1.2.2 (viii)** (p. 7): `(S ∨ T)* = S* ∨ T*`. -/
theorem measurableCover_sup_ae_eq [IsFiniteMeasure μ] :
    measurableCover μ (S ⊔ T) =ᵐ[μ] measurableCover μ S ⊔ measurableCover μ T := by
  refine (measurableCover_ae_le ((measurable_measurableCover μ S).sup
    (measurable_measurableCover μ T)) (Eventually.of_forall fun ω =>
      sup_le_sup (le_measurableCover μ S ω) (le_measurableCover μ T ω))).antisymm ?_
  filter_upwards [measurableCover_mono_ae (μ := μ) (S := S) (T := S ⊔ T)
      (Eventually.of_forall fun ω => le_sup_left),
    measurableCover_mono_ae (μ := μ) (S := T) (T := S ⊔ T)
      (Eventually.of_forall fun ω => le_sup_right)] with ω h1 h2
  exact sup_le h1 h2

/-- **Lemma 1.2.2 (ix)** (p. 7), inequality: `(S ∧ T)* ≤ S* ∧ T*`. -/
theorem measurableCover_inf_ae_le [IsFiniteMeasure μ] :
    measurableCover μ (S ⊓ T) ≤ᵐ[μ] measurableCover μ S ⊓ measurableCover μ T :=
  measurableCover_ae_le ((measurable_measurableCover μ S).inf (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω => inf_le_inf (le_measurableCover μ S ω)
      (le_measurableCover μ T ω))

/-- **Lemma 1.2.2 (ix)** (p. 7), equality for measurable `S`: `(S ∧ T)* = S ∧ T*`. -/
theorem measurableCover_inf_ae_eq_of_measurable [IsFiniteMeasure μ] (hS : Measurable S) :
    measurableCover μ (S ⊓ T) =ᵐ[μ] S ⊓ measurableCover μ T := by
  set W := measurableCover μ (S ⊓ T)
  have hW : Measurable W := measurable_measurableCover μ _
  set W' : Ω → ℝ≥0∞ := fun ω => if W ω < S ω then W ω else ⊤ with hW'
  have hW'm : Measurable W' :=
    Measurable.ite (measurableSet_lt hW hS) hW measurable_const
  have hTW' : ∀ ω, T ω ≤ W' ω := by
    intro ω
    simp only [hW']
    split_ifs with h
    · have h1 : (S ⊓ T) ω ≤ W ω := le_measurableCover μ _ ω
      have h2 : (S ⊓ T) ω < S ω := lt_of_le_of_lt h1 h
      simp only [Pi.inf_apply] at h1 h2
      rcases le_total (S ω) (T ω) with h3 | h3
      · rw [inf_eq_left.2 h3] at h2
        exact absurd h2 (lt_irrefl _)
      · rwa [inf_eq_right.2 h3] at h1
    · exact le_top
  have hT' := measurableCover_ae_le (μ := μ) hW'm (Eventually.of_forall hTW')
  refine (measurableCover_ae_le (hS.inf (measurable_measurableCover μ T))
    (Eventually.of_forall fun ω => inf_le_inf le_rfl (le_measurableCover μ T ω))).antisymm ?_
  filter_upwards [hT'] with ω hω
  simp only [hW', Pi.inf_apply] at hω ⊢
  split_ifs at hω with h
  · exact inf_le_right.trans hω
  · exact inf_le_left.trans (not_lt.1 h)

/-! ### Outer probabilities (Lemma 1.2.3) and Lemma 1.2.2 (vi) -/

/-- **Lemma 1.2.3 (i)**, first part (p. 8): the outer probability is the outer integral of the
indicator,
`P*(B) = E* 1_B`. -/
theorem measure_eq_outerLIntegral_indicator (μ : Measure Ω) (B : Set Ω) :
    μ B = outerLIntegral μ (B.indicator fun _ => (1 : ℝ≥0∞)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hBU => ?_
    calc μ B ≤ μ {ω | 1 ≤ U ω} := measure_mono fun ω hω => by
          have := hBU ω
          rwa [indicator_of_mem hω] at this
      _ = 1 * μ {ω | 1 ≤ U ω} := (one_mul _).symm
      _ ≤ ∫⁻ ω, U ω ∂μ := mul_meas_ge_le_lintegral₀ hU.aemeasurable 1
  · calc outerLIntegral μ (B.indicator fun _ => (1 : ℝ≥0∞))
        ≤ ∫⁻ ω, (toMeasurable μ B).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          refine outerLIntegral_le_lintegral
            (measurable_const.indicator (measurableSet_toMeasurable μ B)) fun ω => ?_
          exact indicator_le_indicator_of_subset (subset_toMeasurable μ B) (fun _ => zero_le) ω
      _ = μ B := by
          rw [lintegral_indicator_const (measurableSet_toMeasurable μ B), one_mul,
            measure_toMeasurable]

/-- **Lemma 1.2.3 (ii)** (p. 8): for any measurable `B' ⊇ B` with `P(B') = P*(B)`,
`(1_B)* = 1_{B'}` almost surely. -/
theorem measurableCover_indicator_one_ae_eq_of [IsFiniteMeasure μ] {B B' : Set Ω}
    (hB' : MeasurableSet B') (hBB' : B ⊆ B') (hμ : μ B' = μ B) :
    measurableCover μ (B.indicator fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
      B'.indicator fun _ => (1 : ℝ≥0∞) := by
  have hm : Measurable (B'.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB'
  have hle := measurableCover_ae_le (μ := μ) hm (Eventually.of_forall fun ω =>
    indicator_le_indicator_of_subset hBB' (fun _ => zero_le) ω)
  have hint : ∫⁻ ω, measurableCover μ (B.indicator fun _ => (1 : ℝ≥0∞)) ω ∂μ = μ B := by
    rw [← outerLIntegral_eq_lintegral_measurableCover, ← measure_eq_outerLIntegral_indicator]
  refine ae_eq_of_ae_le_of_lintegral_le hle (by rw [hint]; exact measure_ne_top _ _)
    hm.aemeasurable ?_
  rw [hint, lintegral_indicator_const hB', one_mul, hμ]

/-- **Lemma 1.2.3 (ii)** (p. 8), existence: the measurable hull `B* = toMeasurable μ B` satisfies
`P(B*) = P*(B)` and `(1_B)* = 1_{B*}` almost surely. -/
theorem measurableCover_indicator_one_ae_eq [IsFiniteMeasure μ] (B : Set Ω) :
    measurableCover μ (B.indicator fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
      (toMeasurable μ B).indicator fun _ => (1 : ℝ≥0∞) :=
  measurableCover_indicator_one_ae_eq_of (measurableSet_toMeasurable μ B)
    (subset_toMeasurable μ B) (measure_toMeasurable B)

/-- **Lemma 1.2.2 (vi)** (p. 7) for `[0, ∞]`-valued maps: `(1{T > c})* = 1{T* > c}` almost
surely, for `c ∈ [0, ∞]` (the book's `c ∈ ℝ`; negative `c` is trivial for `T ≥ 0`). -/
theorem measurableCover_indicator_ae_eq [IsFiniteMeasure μ] (c : ℝ≥0∞) :
    measurableCover μ ({ω | c < T ω}.indicator fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
      {ω | c < measurableCover μ T ω}.indicator fun _ => (1 : ℝ≥0∞) := by
  have hTm := measurable_measurableCover μ T
  have hset : MeasurableSet {ω | c < measurableCover μ T ω} :=
    measurableSet_lt measurable_const hTm
  have hle : measurableCover μ ({ω | c < T ω}.indicator fun _ => (1 : ℝ≥0∞)) ≤ᵐ[μ]
      {ω | c < measurableCover μ T ω}.indicator fun _ => (1 : ℝ≥0∞) :=
    measurableCover_ae_le (measurable_const.indicator hset)
      (Eventually.of_forall fun ω => indicator_le_indicator_of_subset
        (show {x | c < T x} ⊆ {x | c < measurableCover μ T x} from by
          intro x hx
          exact lt_of_lt_of_le hx (le_measurableCover μ T x))
        (fun _ => zero_le) ω)
  refine hle.antisymm ?_
  set W := measurableCover μ ({ω | c < T ω}.indicator fun _ => (1 : ℝ≥0∞)) with hW
  have hWm : Measurable W := measurable_measurableCover μ _
  set V : Ω → ℝ≥0∞ := fun ω => if 1 ≤ W ω then measurableCover μ T ω
    else min (measurableCover μ T ω) c with hV
  have hVm : Measurable V :=
    Measurable.ite (measurableSet_le measurable_const hWm) hTm (hTm.min measurable_const)
  have hTV : ∀ ω, T ω ≤ V ω := by
    intro ω
    simp only [hV]
    split_ifs with h
    · exact le_measurableCover μ T ω
    · refine le_min (le_measurableCover μ T ω) ?_
      by_contra hc
      have h1 : ({ω | c < T ω}.indicator fun _ => (1 : ℝ≥0∞)) ω ≤ W ω :=
        le_measurableCover μ _ ω
      rw [indicator_of_mem (show ω ∈ {ω | c < T ω} from not_le.1 hc)] at h1
      exact h h1
  filter_upwards [measurableCover_ae_le (μ := μ) hVm (Eventually.of_forall hTV)] with ω hω
  simp only [hV] at hω
  split_ifs at hω with h
  · calc ({ω | c < measurableCover μ T ω}.indicator fun _ => (1 : ℝ≥0∞)) ω ≤ 1 :=
          indicator_le (fun _ _ => le_rfl) ω
      _ ≤ W ω := h
  · rw [indicator_of_notMem]
    · exact zero_le
    · exact not_lt.2 (hω.trans (min_le_right _ _))

/-- The final assertion of **Lemma 1.2.2** (p. 7): `P*(T > c) = P(T* > c)`, for `c ∈ [0, ∞]`. -/
theorem measure_lt_eq_measure_lt_measurableCover [IsFiniteMeasure μ] (c : ℝ≥0∞) :
    μ {ω | c < T ω} = μ {ω | c < measurableCover μ T ω} := by
  have hset : MeasurableSet {ω | c < measurableCover μ T ω} :=
    measurableSet_lt measurable_const (measurable_measurableCover μ T)
  rw [measure_eq_outerLIntegral_indicator, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae (measurableCover_indicator_ae_eq c), lintegral_indicator_const hset,
    one_mul]

end EmpiricalProcess
