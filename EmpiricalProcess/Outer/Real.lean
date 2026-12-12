/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Transform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Outer and inner expectations of real-valued maps

van der Vaart and Wellner (2023), §1.2, p. 6: for an arbitrary map `T : Ω → ℝ` on a probability
space, the outer expectation is `E*T = inf {E U : U ≥ T, U measurable, E U exists}` and the inner
expectation is `E_* T = −E*(−T)`.

Here the infimum is over measurable, integrable `U ≥ T` (`outerExp`). For bounded `T`, which is
the case used for weak convergence (Definition 1.3.3), this agrees with the book's definition:
a measurable `U ≥ T` whose expectation exists can be replaced by `min U M` with `M` a bound for
`T`; since `−C ≤ T ≤ min U M ≤ M` for a lower bound `−C`, this is integrable, and it has no
larger expectation. For bounded `T ≥ 0` the outer expectation
is the one of `EmpiricalProcess.Outer.Basic` (`outerExp_eq_toReal_outerLIntegral`).

## Main declarations

* `outerExp μ T`, `innerExp μ T`.
* `outerExp_le_integral`, `le_outerExp`, `outerExp_eq_integral` (measurable maps),
  `outerExp_mono`, `outerExp_add_const`, `outerExp_add_le`, `innerExp_le_outerExp`,
  `outerExp_le_of_le_const`, `const_le_innerExp`, `outerExp_eq_toReal_outerLIntegral`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The outer expectation `E*T = inf {E U : U ≥ T measurable and integrable}` (p. 6). It agrees
with the book's `E*T` for bounded `T` (every lemma here assumes `IsBoundedMap`); for `T` not
bounded above the set is empty and the value is the junk `0`, where the book has `+∞`. -/
noncomputable def outerExp (μ : Measure Ω) (T : Ω → ℝ) : ℝ :=
  sInf ((fun U : Ω → ℝ => ∫ ω, U ω ∂μ) '' {U | Measurable U ∧ Integrable U μ ∧ T ≤ U})

/-- The inner expectation `E_* T = −E*(−T)` (p. 6). -/
noncomputable def innerExp (μ : Measure Ω) (T : Ω → ℝ) : ℝ := -outerExp μ (fun ω => -T ω)

/-- A map with a constant upper bound on a finite measure space has an integrable measurable
majorant, the constant. -/
theorem majorants_nonempty [IsFiniteMeasure μ] {T : Ω → ℝ} {M : ℝ} (hM : ∀ ω, T ω ≤ M) :
    ((fun U : Ω → ℝ => ∫ ω, U ω ∂μ) '' {U | Measurable U ∧ Integrable U μ ∧ T ≤ U}).Nonempty :=
  ⟨_, ⟨fun _ => M, ⟨measurable_const, integrable_const M, hM⟩, rfl⟩⟩

/-- On a probability space, a map with a constant lower bound has majorant integrals bounded
below. -/
theorem majorants_bddBelow [IsProbabilityMeasure μ] {T : Ω → ℝ} {m : ℝ} (hm : ∀ ω, m ≤ T ω) :
    BddBelow ((fun U : Ω → ℝ => ∫ ω, U ω ∂μ) '' {U | Measurable U ∧ Integrable U μ ∧ T ≤ U}) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨U, ⟨-, hUi, hTU⟩, rfl⟩
  calc m = ∫ _, m ∂μ := by simp
    _ ≤ ∫ ω, U ω ∂μ := integral_mono (integrable_const m) hUi fun ω => (hm ω).trans (hTU ω)

omit [MeasurableSpace Ω] in
/-- A bounded real map: `|T| ≤ C` everywhere. -/
def IsBoundedMap (T : Ω → ℝ) : Prop := ∃ C : ℝ, ∀ ω, |T ω| ≤ C

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.le {T : Ω → ℝ} (h : IsBoundedMap T) : ∃ M, ∀ ω, T ω ≤ M :=
  let ⟨C, hC⟩ := h; ⟨C, fun ω => (le_abs_self _).trans (hC ω)⟩

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.ge {T : Ω → ℝ} (h : IsBoundedMap T) : ∃ m, ∀ ω, m ≤ T ω :=
  let ⟨C, hC⟩ := h; ⟨-C, fun ω => neg_le_of_abs_le (hC ω)⟩

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.neg {T : Ω → ℝ} (h : IsBoundedMap T) : IsBoundedMap fun ω => -T ω :=
  let ⟨C, hC⟩ := h; ⟨C, fun ω => by rw [abs_neg]; exact hC ω⟩

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.add {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    IsBoundedMap fun ω => S ω + T ω :=
  let ⟨C, hC⟩ := hS
  let ⟨D, hD⟩ := hT
  ⟨C + D, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.add_const {T : Ω → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    IsBoundedMap fun ω => T ω + c :=
  hT.add ⟨|c|, fun _ => le_rfl⟩

omit [MeasurableSpace Ω] in
theorem isBoundedMap_comp {α : Type*} [TopologicalSpace α] (f : BoundedContinuousFunction α ℝ)
    (X : Ω → α) : IsBoundedMap fun ω => f (X ω) :=
  ⟨‖f‖, fun ω => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm (X ω)⟩

variable [IsProbabilityMeasure μ]

theorem outerExp_le_integral {T U : Ω → ℝ} (hT : IsBoundedMap T) (hU : Measurable U)
    (hUi : Integrable U μ) (hTU : T ≤ U) : outerExp μ T ≤ ∫ ω, U ω ∂μ :=
  let ⟨_, hm⟩ := hT.ge; csInf_le (majorants_bddBelow hm) ⟨U, ⟨hU, hUi, hTU⟩, rfl⟩

theorem le_outerExp {T : Ω → ℝ} (hT : IsBoundedMap T) {c : ℝ}
    (h : ∀ U : Ω → ℝ, Measurable U → Integrable U μ → T ≤ U → c ≤ ∫ ω, U ω ∂μ) :
    c ≤ outerExp μ T := by
  obtain ⟨M, hM⟩ := hT.le
  refine le_csInf (majorants_nonempty hM) ?_
  rintro _ ⟨U, ⟨hU, hUi, hTU⟩, rfl⟩
  exact h U hU hUi hTU

/-- The outer expectation of a measurable bounded map is its expectation. -/
theorem outerExp_eq_integral {T : Ω → ℝ} (hT : IsBoundedMap T) (hTm : Measurable T) :
    outerExp μ T = ∫ ω, T ω ∂μ := by
  obtain ⟨C, hC⟩ := hT
  have hTi : Integrable T μ := (integrable_const C).mono' hTm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  refine le_antisymm (outerExp_le_integral ⟨C, hC⟩ hTm hTi le_rfl) ?_
  exact le_outerExp ⟨C, hC⟩ fun U _ hUi hTU => integral_mono hTi hUi hTU

theorem outerExp_mono {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) (h : S ≤ T) :
    outerExp μ S ≤ outerExp μ T :=
  le_outerExp hT fun _ hU hUi hTU => outerExp_le_integral hS hU hUi (h.trans hTU)

theorem outerExp_add_const {T : Ω → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    outerExp μ (fun ω => T ω + c) = outerExp μ T + c := by
  have hTc := hT.add_const c
  refine le_antisymm ?_ ?_
  · have : outerExp μ (fun ω => T ω + c) - c ≤ outerExp μ T := by
      refine le_outerExp hT fun U hU hUi hTU => ?_
      have h := outerExp_le_integral hTc (hU.add_const c) (hUi.add (integrable_const c))
        (fun ω => by simp only; linarith [hTU ω])
      rw [integral_add hUi (integrable_const c)] at h
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
      linarith
    linarith
  · have : outerExp μ T + c ≤ outerExp μ (fun ω => T ω + c) := by
      refine le_outerExp hTc fun U hU hUi hTU => ?_
      have h := outerExp_le_integral hT (hU.sub_const c) (hUi.sub (integrable_const c))
        (fun ω => by simp only; linarith [hTU ω])
      rw [integral_sub hUi (integrable_const c)] at h
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
      linarith
    exact this

/-- Subadditivity: `E*(S + T) ≤ E*S + E*T`. -/
theorem outerExp_add_le {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    outerExp μ (fun ω => S ω + T ω) ≤ outerExp μ S + outerExp μ T := by
  have hST := hS.add hT
  have : outerExp μ (fun ω => S ω + T ω) - outerExp μ T ≤ outerExp μ S := by
    refine le_outerExp hS fun U hU hUi hSU => ?_
    have : outerExp μ (fun ω => S ω + T ω) - ∫ ω, U ω ∂μ ≤ outerExp μ T := by
      refine le_outerExp hT fun V hV hVi hTV => ?_
      have h := outerExp_le_integral hST (hU.add hV) (hUi.add hVi)
        (fun ω => add_le_add (hSU ω) (hTV ω))
      simp only [Pi.add_apply] at h
      rw [integral_add hUi hVi] at h
      linarith
    linarith
  linarith

theorem outerExp_const (c : ℝ) : outerExp μ (fun _ => c) = c := by
  rw [outerExp_eq_integral (μ := μ) ⟨|c|, fun _ => le_rfl⟩ measurable_const]
  simp

theorem outerExp_le_of_le_const {T : Ω → ℝ} (hT : IsBoundedMap T) {M : ℝ} (hM : ∀ ω, T ω ≤ M) :
    outerExp μ T ≤ M := by
  have := outerExp_le_integral (μ := μ) hT measurable_const (integrable_const M) hM
  simpa using this

theorem const_le_outerExp {T : Ω → ℝ} (hT : IsBoundedMap T) {m : ℝ} (hm : ∀ ω, m ≤ T ω) :
    m ≤ outerExp μ T := by
  refine le_outerExp hT fun U _ hUi hTU => ?_
  calc m = ∫ _, m ∂μ := by simp
    _ ≤ ∫ ω, U ω ∂μ := integral_mono (integrable_const m) hUi fun ω => (hm ω).trans (hTU ω)

/-- `E_* T ≤ E* T`. -/
theorem innerExp_le_outerExp {T : Ω → ℝ} (hT : IsBoundedMap T) : innerExp μ T ≤ outerExp μ T := by
  have h := outerExp_add_le (μ := μ) hT hT.neg
  have h0 : outerExp μ (fun ω => T ω + -T ω) = 0 := by
    simp only [add_neg_cancel]; exact outerExp_const 0
  rw [h0] at h
  unfold innerExp
  linarith

theorem innerExp_eq_integral {T : Ω → ℝ} (hT : IsBoundedMap T) (hTm : Measurable T) :
    innerExp μ T = ∫ ω, T ω ∂μ := by
  rw [innerExp, outerExp_eq_integral hT.neg hTm.neg, integral_neg, neg_neg]

theorem innerExp_mono {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) (h : S ≤ T) :
    innerExp μ S ≤ innerExp μ T := by
  unfold innerExp
  exact neg_le_neg (outerExp_mono hT.neg hS.neg fun ω => neg_le_neg (h ω))

/-- For bounded `T ≥ 0`, the real outer expectation is the `[0, ∞]`-valued one. -/
theorem outerExp_eq_toReal_outerLIntegral {T : Ω → ℝ} (hT : IsBoundedMap T) (hT0 : ∀ ω, 0 ≤ T ω) :
    outerExp μ T = (outerLIntegral μ fun ω => ENNReal.ofReal (T ω)).toReal := by
  obtain ⟨M, hM⟩ := hT.le
  set C := measurableCover μ fun ω => ENNReal.ofReal (T ω)
  have hCm : Measurable C := measurable_measurableCover μ _
  have hCM : C ≤ᵐ[μ] fun _ => ENNReal.ofReal M :=
    measurableCover_ae_le measurable_const
      (Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (hM ω))
  have hCfin : ∫⁻ ω, C ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal M ∂μ) ?_ (lintegral_mono_ae hCM)
    simp
  refine le_antisymm ?_ ?_
  · -- the truncated cover is an integrable majorant
    set U : Ω → ℝ := fun ω => (min (C ω) (ENNReal.ofReal M)).toReal
    have hUm : Measurable U := (hCm.min measurable_const).ennreal_toReal
    have hUb : ∀ ω, U ω ≤ M := fun ω => by
      have hM0 : 0 ≤ M := (hT0 ω).trans (hM ω)
      calc U ω ≤ (ENNReal.ofReal M).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
        _ = M := ENNReal.toReal_ofReal hM0
    have hU0 : ∀ ω, 0 ≤ U ω := fun ω => ENNReal.toReal_nonneg
    have hUi : Integrable U μ := (integrable_const M).mono' hUm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hU0 ω)]; exact hUb ω)
    have hTU : T ≤ U := fun ω => by
      have h1 : ENNReal.ofReal (T ω) ≤ min (C ω) (ENNReal.ofReal M) :=
        le_min (le_measurableCover μ (fun ω => ENNReal.ofReal (T ω)) ω)
          (ENNReal.ofReal_le_ofReal (hM ω))
      calc T ω = (ENNReal.ofReal (T ω)).toReal := (ENNReal.toReal_ofReal (hT0 ω)).symm
        _ ≤ U ω := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (min_le_right _ _)) h1
    refine (outerExp_le_integral hT hUm hUi hTU).trans ?_
    rw [integral_toReal (hCm.min measurable_const).aemeasurable
      (Eventually.of_forall fun ω => lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top),
      outerLIntegral_eq_lintegral_measurableCover]
    exact ENNReal.toReal_mono hCfin (lintegral_mono fun ω => min_le_left _ _)
  · refine le_outerExp hT fun U hU hUi hTU => ?_
    have hU0 : ∀ ω, 0 ≤ U ω := fun ω => (hT0 ω).trans (hTU ω)
    refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg hU0) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hUi (Eventually.of_forall hU0)]
    exact outerLIntegral_le_lintegral (ENNReal.measurable_ofReal.comp hU)
      fun ω => ENNReal.ofReal_le_ofReal (hTU ω)

end EmpiricalProcess
